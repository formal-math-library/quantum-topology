import Canon.ClassicalLanglands.CoarseModuli
import Canon.Lemmas.StatementNotions.ModuliSpace.AffineLine
import Canon.Lemmas.StatementNotions.ModuliSpace.ScaledFunction
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for coarse moduli spaces

A scheme is the coarse moduli space of the stack it represents, coarse moduli spaces are unique,
and neither of a point and the spectrum of the dual numbers is a coarse moduli space of the stack
represented by the other, although they have the same geometric points.
Two isomorphic objects may not be sent to different points, nor two objects that are not isomorphic
to the same geometric point: functions up to units have no coarse moduli space, although the point is
universal for them.
The affine line is universal for itself as a single family, but its points are not objects then.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace CoarseModuliSanity

/-- A scheme is the coarse moduli space of the stack that it represents. -/
theorem isCoarseModuliSpace_forget {B : Scheme.{u}} (X : Over B) :
    (Over.forget X).IsCoarseModuliSpace X (fun y => y.hom) where
  naturality f := Over.w f
  universal N r hr := ⟨r (Over.mk (𝟙 X)),
    fun y => hr (Over.homMk y.hom : y ⟶ Over.mk (𝟙 X)), fun h hh => by
      simpa using hh (Over.mk (𝟙 X))⟩
  exists_lift K _ _ b p := ⟨Over.mk p, Iso.refl _, Category.id_comp _⟩
  nonempty_iso K _ _ b x y _ _ h :=
    let e : x.left.left ≅ y.left.left := (asIso x.hom).trans (asIso y.hom).symm
    ⟨CostructuredArrow.isoMk (Over.isoMk e ((Category.assoc _ _ _).trans
      ((congrArg (x.hom ≫ ·) h).symm.trans (IsIso.hom_inv_id_assoc _ _))))
      ((Category.assoc _ _ _).trans ((congrArg (x.hom ≫ ·) (IsIso.inv_hom_id y.hom)).trans
        (Category.comp_id _)))⟩

/-- Two coarse moduli spaces of a stack are isomorphic compatibly with the maps. -/
theorem exists_iso {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
    {M M' : Over B} {q : ∀ y, π.obj y ⟶ M} {q' : ∀ y, π.obj y ⟶ M'}
    (h : π.IsCoarseModuliSpace M q) (h' : π.IsCoarseModuliSpace M' q') :
    ∃ e : M ≅ M', ∀ y, q y ≫ e.hom = q' y := by
  obtain ⟨a, ha, -⟩ := h.universal M' q' h'.naturality
  obtain ⟨b, hb, -⟩ := h'.universal M q h.naturality
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact (h.universal M q h.naturality).unique (fun y => by rw [← Category.assoc, ha, hb])
      (fun y => Category.comp_id _)
  · exact (h'.universal M' q' h'.naturality).unique (fun y => by rw [← Category.assoc, hb, ha])
      (fun y => Category.comp_id _)

/-- The rational point. -/
abbrev pt : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

/-- The spectrum of the dual numbers over the rational numbers. -/
abbrev dual : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))

/-- The reduced point of the dual numbers. -/
def section₀ : pt ⟶ dual :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)

/-- The structure map of the dual numbers, as a map over the base. -/
def structureMap : dual ⟶ pt := Over.homMk dual.hom (Category.comp_id _)

/-- The structure map has no inverse: `ε` is no rational number. -/
theorem structureMap_comp_ne_id (h : pt ⟶ dual) : structureMap ≫ h ≠ 𝟙 dual := by
  intro hh
  let g : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (DualNumber ℚ)) := h.left
  let φ := Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  have h1 : φ ≫ CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hφ]
    exact congrArg CommaMorphism.left hh
  have h2 : algebraMap ℚ (DualNumber ℚ) (φ.hom DualNumber.eps) = DualNumber.eps :=
    ConcreteCategory.congr_hom h1 DualNumber.eps
  have h3 := congrArg TrivSqZeroExt.snd h2
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h3

/-- A point is no coarse moduli space of the stack represented by the dual numbers. -/
theorem not_isCoarseModuliSpace_pt :
    ¬ (Over.forget dual).IsCoarseModuliSpace pt (fun y => y.hom ≫ structureMap) := fun h => by
  obtain ⟨g, hg, -⟩ := h.universal dual (fun y => y.hom) (fun f => Over.w f)
  exact structureMap_comp_ne_id g (by simpa using hg (Over.mk (𝟙 dual)))

/-- The dual numbers are no coarse moduli space of a point: maps out of them are not determined
by their value at the point. -/
theorem not_isCoarseModuliSpace_dual :
    ¬ (Over.forget pt).IsCoarseModuliSpace dual (fun y => y.hom ≫ section₀) := fun h => by
  have hs : section₀ ≫ structureMap = 𝟙 pt := by
    ext1
    exact Over.w section₀
  exact structureMap_comp_ne_id section₀ <| (h.universal dual (fun y => y.hom ≫ section₀)
    fun f => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ section₀) (Over.w f))).unique
      (fun y => (Category.assoc _ _ _).trans (congrArg (y.hom ≫ ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ section₀) hs).trans (Category.id_comp _)))))
      (fun y => Category.comp_id _)

/-- Two copies of the base. -/
abbrev double (B : Scheme.{u}) : Over B := Over.mk (coprod.desc (𝟙 B) (𝟙 B))

/-- The points of the base, each listed twice, with an arrow between its copies. -/
abbrev twice (B : Scheme.{u}) : Over (Over.mk (𝟙 B)) × Fin 2 ⥤ Over B :=
  CategoryTheory.Prod.fst (Over (Over.mk (𝟙 B))) (Fin 2) ⋙ Over.forget _

/-- The two copies of a point go to the two copies of the base. -/
def toDouble (B : Scheme.{u}) (y : Over (Over.mk (𝟙 B)) × Fin 2) :
    (twice B).obj y ⟶ double B :=
  y.1.hom ≫ if y.2 = 0 then
      (Over.homMk coprod.inl (coprod.inl_desc (𝟙 B) (𝟙 B)) : Over.mk (𝟙 B) ⟶ double B)
    else Over.homMk coprod.inr (coprod.inr_desc (𝟙 B) (𝟙 B))

/-- Objects with an arrow between them may not have different images, although the two copies of the base then
have the universal property and their geometric points come from objects. -/
theorem not_isCoarseModuliSpace_double (B : Scheme.{u}) [Nonempty B] :
    ¬ (twice B).IsCoarseModuliSpace (double B) (toDouble B) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty B›
  have e := congrArg (fun g => CommaMorphism.left g) (h.naturality
    ((𝟙 (Over.mk (𝟙 (Over.mk (𝟙 B)))), homOfLE (Fin.zero_le 1)) :
      (Over.mk (𝟙 (Over.mk (𝟙 B))), (0 : Fin 2)) ⟶ (Over.mk (𝟙 (Over.mk (𝟙 B))), 1)))
  simp [toDouble, twice] at e
  exact Set.disjoint_left.mp (isCompl_range_inl_inr B B).disjoint ⟨x, rfl⟩
    ⟨x, congr(($e) x)⟩

open StatementNotions in
/-- The affine line is no coarse moduli space of itself as a single family: its points are not
objects. -/
theorem not_isCoarseModuliSpace_affineLine (k : Type u) [Field k] :
    ¬ (Functor.fromPUnit (affineLine k)).IsCoarseModuliSpace (affineLine k) (fun _ => 𝟙 _) := fun h =>
  have ⟨_, e, _⟩ := h.exists_lift (AlgebraicClosure k)
    (Spec.map (CommRingCat.ofHom (algebraMap k _))) (Over.mkIdTerminal.from _ ≫ affinePoint 0)
  (isEmpty_affineLine_iso _).false e

open StatementNotions ScaledFunction in
/-- The point is no coarse moduli space of the functions up to units: the functions `0` and `1` on a
geometric point are not isomorphic, but have the same image. -/
theorem not_isCoarseModuliSpace_toPoint (k : Type u) [Field k] :
    ¬ (toBase (k := k) (ι := PUnit)).IsCoarseModuliSpace (toPoint k PUnit).pt
      (fun y => (toPoint k PUnit).ι.app y) := fun h => by
  let K := AlgebraicClosure k
  let b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let f (c : Γ(Spec (CommRingCat.of K), ⊤)) :
      CostructuredArrow (toBase (k := k) (ι := PUnit)) (Over.mk b) :=
    CostructuredArrow.mk (Y := fieldPoint b fun _ => c) (𝟙 (Over.mk b))
  have hf (c) : IsIso (f c).hom := inferInstanceAs (IsIso (𝟙 (Over.mk b)))
  obtain ⟨e⟩ := h.nonempty_iso K b (f 0) (f 1) (Over.mkIdTerminal.hom_ext _ _)
  exact (one_ne_zero : (1 : Γ(Spec (CommRingCat.of K), ⊤)) ≠ 0)
    ((map_one (pullFunction e.hom.left.map)).symm.trans
      ((e.hom.left.pull_val ⟨⟩).trans (mul_zero _)))

end CoarseModuliSanity

end
