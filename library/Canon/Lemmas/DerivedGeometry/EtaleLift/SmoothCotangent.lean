import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentMaps
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.FiniteProjectiveRetract
import Canon.Lemmas.DerivedGeometry.EtaleLift.FreeSquareZero
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothLifts
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Mathlib.RingTheory.RingHom.Smooth

/-!
# The cotangent complex of a smooth map is finitely generated projective

Maps out of a cotangent complex `L` of a smooth map `A ⟶ B` are given by a map out of `A` and a
compatible map out of `π₀ B`.  A free module `F` of finite rank over `B` maps onto `L` so that the
map of square-zero extensions is surjective on `π₀` with a square-zero kernel, so by the formal
smoothness of `π₀ B` over `π₀ A` the identity of `L` lifts to `F`, and `L` is a retract of `F`.

## Main results

* `DerivedGeometry.Cotangent.isFiniteProjective_of_isSmooth`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat SSet

noncomputable section

namespace InfinityCat

section nerve

variable {D : Type (u + 1)} [Category.{u} D]

/-- Maps in the homotopy category of a nerve with one morphism below them are equal. -/
theorem eq_of_indexFunctor_id
    {x y : ((truncation 2).obj (nerve D : SSet.{u + 1})).HomotopyCategory} (a b : x ⟶ y)
    (h : (indexFunctor (𝟙 (nerve D : SSet.{u + 1}))).map a =
      (indexFunctor (𝟙 (nerve D : SSet.{u + 1}))).map b) : a = b := by
  obtain ⟨x, rfl⟩ : ∃ w, x = Truncated.HomotopyCategory.mk w := ⟨x.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ w, y = Truncated.HomotopyCategory.mk w := ⟨y.as.as, rfl⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq (E := (nerve D : SSet.{u + 1})) a
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq (E := (nerve D : SSet.{u + 1})) b
  exact congrArg (fun e : Edge _ _ => Truncated.HomotopyCategory.homMk e.toTruncated)
    (nerve.homEquiv.injective
      ((indexFunctor_map _ a).symm.trans (h.trans (indexFunctor_map _ b))))

/-- Every morphism is below a map in the homotopy category of a nerve. -/
theorem exists_indexFunctor_id_eq
    {x y : ((truncation 2).obj (nerve D : SSet.{u + 1})).HomotopyCategory}
    (g : (indexFunctor (𝟙 (nerve D : SSet.{u + 1}))).obj x ⟶
      (indexFunctor (𝟙 (nerve D : SSet.{u + 1}))).obj y) :
    ∃ a : x ⟶ y, (indexFunctor (𝟙 (nerve D : SSet.{u + 1}))).map a = g := by
  obtain ⟨x, rfl⟩ : ∃ w, x = Truncated.HomotopyCategory.mk w := ⟨x.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ w, y = Truncated.HomotopyCategory.mk w := ⟨y.as.as, rfl⟩
  exact ⟨Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm g).toTruncated,
    (indexFunctor_map _ _).trans (nerve.homEquiv.apply_symm_apply g)⟩

end nerve

/-- **Right inverses from classifying arrows.**  If maps out of `L` are given by pairs of a start
and an end and the end of `r : F ⟶ L` lifts along every arrow, then `r` has a right inverse. -/
theorem exists_rightInverse_of_lifts {P Q T R : Type*} [Category P] [Category Q] [Category T]
    [Category R] {G : P ⥤ Q} {S E : Q ⥤ T} {η : S ⟶ E} {π : T ⥤ R} {x : Q} {L F : P}
    {n : x ⟶ G.obj L}
    (hn : ∀ Y, (∀ (a : S.obj x ⟶ S.obj (G.obj Y)) (b : π.obj (E.obj x) ⟶ π.obj (E.obj (G.obj Y))),
        π.map (η.app x) ≫ b = π.map a ≫ π.map (η.app (G.obj Y)) →
          ∃ v : L ⟶ Y, S.map (n ≫ G.map v) = a ∧ π.map (E.map (n ≫ G.map v)) = b) ∧
      ∀ v v' : L ⟶ Y, S.map (n ≫ G.map v) = S.map (n ≫ G.map v') →
        π.map (E.map (n ≫ G.map v)) = π.map (E.map (n ≫ G.map v')) → v = v')
    (r : F ⟶ L) [IsIso (S.map (G.map r))]
    (hlift : ∀ (a : π.obj (S.obj x) ⟶ π.obj (E.obj (G.obj F)))
      (b' : π.obj (E.obj x) ⟶ π.obj (E.obj (G.obj L))),
      π.map (η.app x) ≫ b' = a ≫ π.map (E.map (G.map r)) →
        ∃ b, π.map (η.app x) ≫ b = a ∧ b ≫ π.map (E.map (G.map r)) = b') :
    ∃ i : L ⟶ F, i ≫ r = 𝟙 L := by
  let a := S.map n ≫ inv (S.map (G.map r))
  obtain ⟨b, hb, hb'⟩ := hlift (π.map a ≫ π.map (η.app (G.obj F))) (π.map (E.map n)) (by
    simp only [← π.map_comp, Category.assoc, a]
    rw [← η.naturality n, ← η.naturality (G.map r), IsIso.inv_hom_id_assoc])
  obtain ⟨i, hi, hi'⟩ := (hn F).1 a b hb
  refine ⟨i, (hn L).2 _ _ ?_ ?_⟩ <;>
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, G.map_comp, ← Category.assoc,
      S.map_comp, E.map_comp, π.map_comp]
  · rw [← S.map_comp, hi]
    simp [a]
  · rw [← π.map_comp, ← E.map_comp, hi', hb']

end InfinityCat

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- **Formally smooth maps lift through square-zero surjections.** -/
theorem exists_lift_of_formallySmooth {A B E E' : CommAlgCat.{u} k} (f : A ⟶ B)
    (hf : f.hom.toRingHom.FormallySmooth) (q : E ⟶ E') (hq : Function.Surjective q.hom)
    (hq' : ∀ x y, q.hom x = 0 → q.hom y = 0 → x * y = 0) (a : A ⟶ E) (b' : B ⟶ E')
    (h : f ≫ b' = a ≫ q) : ∃ b : B ⟶ E, f ≫ b = a ∧ b ≫ q = b' := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  let : Algebra A E := a.hom.toRingHom.toAlgebra
  let : Algebra A E' := (a ≫ q).hom.toRingHom.toAlgebra
  have : Algebra.FormallySmooth A B := hf
  let g : E →ₐ[A] E' := { q.hom.toRingHom with commutes' := fun _ => rfl }
  let β : B →ₐ[A] E' :=
    { b'.hom.toRingHom with commutes' := fun x => congrArg (fun φ => φ.hom x) h }
  have hker : IsNilpotent (RingHom.ker (g : E →+* E')) := ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => (Ideal.mem_bot).2 (hq' x y hx hy)⟩
  let c : B →ₐ[A] E := Algebra.FormallySmooth.liftOfSurjective β g hq hker
  have hc : ∀ x, c (f.hom x) = a.hom x := c.commutes
  refine ⟨CommAlgCat.ofHom { c.toRingHom with commutes' := fun x => ?_ }, ?_, ?_⟩
  · change c (algebraMap k B x) = algebraMap k E x
    rw [← f.hom.commutes, hc, a.hom.commutes]
  · exact CommAlgCat.hom_ext (AlgHom.ext hc)
  · exact CommAlgCat.hom_ext
      (AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply β g hq hker))

namespace animatedAlgebras

/-- Maps into `π₀` of square-zero surjections lift along maps formally smooth on `π₀`. -/
theorem exists_lift_piZero {x y z w : (animatedAlgebras k) _⦋0⦌} (e : Edge x y) (e' : Edge z w)
    (he : (piZeroMap e.edge).Smooth) (hs : Function.Surjective (piZeroMap e'.edge))
    (hk : ∀ a b, piZeroMap e'.edge a = 0 → piZeroMap e'.edge b = 0 → a * b = 0)
    (a : (hoFunctor.map (piZero k)).toFunctor.obj (hoObj x) ⟶
      (hoFunctor.map (piZero k)).toFunctor.obj (hoObj z))
    (b' : (hoFunctor.map (piZero k)).toFunctor.obj (hoObj y) ⟶
      (hoFunctor.map (piZero k)).toFunctor.obj (hoObj w))
    (h : (hoFunctor.map (piZero k)).toFunctor.map
        (Truncated.HomotopyCategory.homMk e.toTruncated) ≫ b' =
      a ≫ (hoFunctor.map (piZero k)).toFunctor.map
        (Truncated.HomotopyCategory.homMk e'.toTruncated)) :
    ∃ b, (hoFunctor.map (piZero k)).toFunctor.map
        (Truncated.HomotopyCategory.homMk e.toTruncated) ≫ b = a ∧
      b ≫ (hoFunctor.map (piZero k)).toFunctor.map
        (Truncated.HomotopyCategory.homMk e'.toTruncated) = b' := by
  let Φ := indexFunctor (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
  have hΦ : ∀ {s t : (animatedAlgebras k) _⦋0⦌} (d : Edge s t),
      Φ.map ((hoFunctor.map (piZero k)).toFunctor.map
        (Truncated.HomotopyCategory.homMk d.toTruncated)) = nerve.homEquiv (d.map (piZero k)) :=
    fun d => indexFunctor_map _ _
  let P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop :=
    fun φ => Function.Surjective φ ∧ ∀ a b, φ a = 0 → φ b = 0 → a * b = 0
  have hP : RingHom.RespectsIso P := by
    refine ⟨fun φ i hφ => ⟨i.surjective.comp hφ.1, fun a b ha hb => hφ.2 a b
        (i.injective (ha.trans (map_zero i).symm)) (i.injective (hb.trans (map_zero i).symm))⟩,
      fun φ i hφ => ⟨hφ.1.comp i.surjective, fun a b ha hb => i.injective ?_⟩⟩
    rw [map_mul, map_zero]
    exact hφ.2 _ _ ha hb
  obtain ⟨hq, hq'⟩ := (homEquiv_map_piZero_iff (P := P) hP e').2 ⟨hs, hk⟩
  obtain ⟨c, hc, hc'⟩ := exists_lift_of_formallySmooth (nerve.homEquiv (e.map (piZero k)))
    ((homEquiv_map_piZero_iff RingHom.Smooth.respectsIso e).2 he).formallySmooth
    (nerve.homEquiv (e'.map (piZero k))) hq hq' (Φ.map a) (Φ.map b')
    (((congrArg (· ≫ Φ.map b') (hΦ e)).symm.trans (Φ.map_comp _ _).symm).trans
      ((congrArg Φ.map h).trans ((Φ.map_comp _ _).trans (congrArg (Φ.map a ≫ ·) (hΦ e')))))
  obtain ⟨b, hb⟩ := exists_indexFunctor_id_eq
    (x := (hoFunctor.map (piZero k)).toFunctor.obj (hoObj y))
    (y := (hoFunctor.map (piZero k)).toFunctor.obj (hoObj z)) c
  refine ⟨b, eq_of_indexFunctor_id _ _ ?_, eq_of_indexFunctor_id _ _ ?_⟩
  · exact (Φ.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (hΦ e) hb).trans hc)
  · exact (Φ.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hb (hΦ e')).trans hc')

end animatedAlgebras

namespace Cotangent

variable {Sq : animatedModules k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k)}
  (hSq : Sq ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) = squareZeroTriangle k)

/-- The ends of the first edge of a triangle are its first two vertices. -/
theorem triangleFirstEdge_arrowEnd (C : SSet.{u + 1}) (i : Fin 2) :
    triangleFirstEdge C ≫ arrowEnd C i =
      SSet.evalAt C (SSet.stdSimplex.obj₀Equiv.symm i.castSucc) := by
  refine (SSet.pre_app_comp_evalAt _ C _).trans (congrArg (SSet.evalAt C) ?_)
  exact SSet.stdSimplex.ext _ _ fun j => by fin_cases i <;> rfl

include hSq in
/-- The first edge of the square-zero triangle ends in the square-zero extension. -/
theorem algebraTriangles_one :
    Sq ≫ triangleFirstEdge (animatedAlgebras k) ≫ arrowEnd (animatedAlgebras k) 1 =
      animatedModules.trivialSquareZero k := by
  have : Mono (animatedAlgebras.ι k) :=
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _).mono
  rw [triangleFirstEdge_arrowEnd, ← cancel_mono (animatedAlgebras.ι k), Category.assoc,
    algebraTriangles_evalAt hSq]
  exact squareZeroTriangle_vertex_one k

include hSq in
/-- The first edge of the square-zero triangle starts at the algebra. -/
theorem algebraTriangles_firstEdge_zero :
    Sq ≫ triangleFirstEdge (animatedAlgebras k) ≫ arrowEnd (animatedAlgebras k) 0 =
      animatedModules.toAlgebra k := by
  rw [triangleFirstEdge_arrowEnd]
  exact algebraTriangles_zero hSq

variable {K : Type u} [Field K] [CharZero K]

/-- **The cotangent complex of a smooth map is finitely generated projective.** -/
theorem isFiniteProjective_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated K))
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle K) U) _⦋0⦌, IsStronglyInitial x)
    {f : (animatedAlgebraMaps K) _⦋0⦌}
    (hf : animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f)))
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    animatedModules.IsFiniteProjective (derivationsOf.pair d) := by
  have := animatedAlgebras.quasicategory K
  have : SSet.Quasicategory (animatedModules K) := inferInstanceAs (SSet.Quasicategory
    (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialModuleCat K))).obj
      SSet.infinityCategoryOfSpaces.{u}) _ : SSet.{u + 1}))
  obtain ⟨Sq, hSq⟩ := exists_squareZeroAlgebraTriangles (k := K)
  obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (topTriangle f))
  obtain ⟨n, hn⟩ :=
    exists_sectionClass hSq (animatedAlgebras.liftsArrowMaps_of_isSmooth hT f hf) hx hd
  obtain ⟨m, r, hr, hs, hk⟩ := exists_edge_free_surjective hu hd
    (RingHom.FiniteType.of_finitePresentation hf.2.finitePresentation)
  let G := (hoFunctor.map Sq).toFunctor ⋙
    (hoFunctor.map (triangleFirstEdge (animatedAlgebras K))).toFunctor
  have hiso : IsIso ((hoFunctor.map (arrowEnd (animatedAlgebras K) 0)).toFunctor.map
      (G.map (Truncated.HomotopyCategory.homMk r.toTruncated))) := by
    change IsIso (homotopyHom (r.map
      (Sq ≫ triangleFirstEdge (animatedAlgebras K) ≫ arrowEnd (animatedAlgebras K) 0)))
    rw [algebraTriangles_firstEdge_zero hSq, hr]
    exact Iso.isIso_hom (eqToIso (congrArg homotopyObj (animatedModules.toAlgebra_free m _)))
  let h₀ := MapEdge.component (evalHomotopy (animatedAlgebras K) (𝟙 _))
    (ι₀_evalHomotopy (C := animatedAlgebras K) (𝟙 _))
    (ι₁_evalHomotopy (C := animatedAlgebras K) (𝟙 _)) f
  have hedge : h₀.edge = SSet.yonedaEquiv (SSet.homOfVertex f) :=
    (component_evalHomotopy f).trans (ihomEdge_eq_yonedaEquiv_homOfVertex f)
  let r' := ((r.map Sq).map (triangleFirstEdge (animatedAlgebras K))).map
    (arrowEnd (animatedAlgebras K) 1)
  have hr' : r'.edge = (r.map (animatedModules.trivialSquareZero K)).edge :=
    congrArg (fun φ => φ.app (op ⦋1⦌) r.edge) (algebraTriangles_one hSq)
  obtain ⟨i, hi⟩ := exists_rightInverse_of_lifts (G := G)
    (S := (hoFunctor.map (arrowEnd (animatedAlgebras K) 0)).toFunctor)
    (E := (hoFunctor.map (arrowEnd (animatedAlgebras K) 1)).toFunctor)
    (η := arrowHom (animatedAlgebras K))
    (π := (hoFunctor.map (animatedAlgebras.piZero K)).toFunctor) (x := hoObj f) (n := n) hn
    (Truncated.HomotopyCategory.homMk r.toTruncated) fun a b' hab => by
      refine animatedAlgebras.exists_lift_piZero h₀ r' ?_ ?_ ?_ a b' hab
      · rw [hedge]; exact hf.2
      · rw [hr']; exact hs
      · rw [hr']; exact hk
  obtain ⟨i, rfl⟩ := TwoCells.exists_homMk_eq i
  refine animatedModules.isFiniteProjective_of_retract i r ?_ hr hi
  let F := (hoFunctor.map (animatedModules.toAlgebra K)).toFunctor
  have h := ((F.map_comp _ _).symm.trans (congrArg F.map hi)).trans (F.map_id _)
  change homotopyHom (i.map (animatedModules.toAlgebra K)) ≫
    homotopyHom (r.map (animatedModules.toAlgebra K)) = 𝟙 _ at h
  rw [hr] at h
  exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.id_comp _)

end Cotangent

end DerivedGeometry

end
