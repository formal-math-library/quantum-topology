import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentStrictPowers
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionBaseChange

/-!
# The fibre powers of a map of prestacks as a functor on finite sets

The fibre powers of a map `f : X ⟶ Y` of prestacks are defined for all finite sets.  They have the
two properties by which strict powers over `Y` are powers in the infinity-category of prestacks
over `Y`.

## Main definitions and results

* `DerivedGeometry.fibrePowers f`: the functor, with its maps `fibrePowers.toBase f` to `Y`.
* `DerivedGeometry.fibrePowers.fibration_toBase`, `DerivedGeometry.fibrePowers.existsUnique_sHom`:
  the two properties.
* `DerivedGeometry.Prestack.isInvertibleEdge_of_section`: sections of trivial fibrations are
  equivalences.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite InfinityCat
  CoherentNerve HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

section Strict

variable {X Y : SSet.{u}}

/-- Tuples of `n` simplices with a common image, together with that image, also for `n = 0`. -/
def tuples (f : X ⟶ Y) (n : ℕ) : SSet.{u} where
  obj m := {p : Y.obj m × (Fin n → X.obj m) // ∀ a, f.app m (p.2 a) = p.1}
  map φ := ↾fun p ↦ ⟨(Y.map φ p.1.1, fun a ↦ X.map φ (p.1.2 a)), fun a ↦ by
    dsimp only
    rw [NatTrans.naturality_apply f φ, p.2 a]⟩
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
    · exact Functor.map_id_apply Y _ _
    · exact Functor.map_id_apply X _ _
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
    · exact Functor.map_comp_apply Y _ _ _
    · exact Functor.map_comp_apply X _ _ _

/-- The common image of a tuple, as a map to `Y`. -/
def tuples.image (f : X ⟶ Y) (n : ℕ) : tuples f n ⟶ Y where
  app _ := ↾fun p ↦ p.1.1
  naturality _ _ _ := rfl

/-- The empty tuples over `Y` are the simplices of `Y`. -/
instance tuples.isIso_image_zero (f : X ⟶ Y) : IsIso (tuples.image f 0) :=
  have (m : SimplexCategoryᵒᵖ) : IsIso ((tuples.image f 0).app m) := (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ Subtype.ext (Prod.ext h (funext fun a ↦ Fin.elim0 a)),
      fun y ↦ ⟨⟨(y, fun a ↦ Fin.elim0 a), fun a ↦ Fin.elim0 a⟩, rfl⟩⟩
  NatIso.isIso_of_isIso_app (tuples.image f 0)

/-- The tuples of a left fibration form a left fibration. -/
theorem tuples.leftFibrations_image {f : X ⟶ Y} (hf : leftFibrations f) (n : ℕ) :
    leftFibrations (tuples.image f n) := by
  cases n with
  | zero => exact fun _ _ _ _ ↦ inferInstance
  | succ n => exact leftFibrations_fibrePowerObj_image hf ⦋n⦌

end Strict

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y)

/-- The fibre powers of `f : X ⟶ Y`, as a functor on finite sets; the power of the empty set is
`Y`. -/
def fibrePowers : FintypeCat.Skeleton.{u + 2}ᵒᵖ ⥤ Prestack k where
  obj a := ⟨Over.mk (tuples.image (Prestack.Hom.points (Prestack.pathReplacement.proj f))
      a.unop.len ≫ Y.proj), leftHornInclusions.rlp.comp_mem _ _
        (tuples.leftFibrations_image (Prestack.leftFibrations_pathReplacement_proj f) _) Y.property⟩
  map θ := ObjectProperty.homMk (Over.homMk
    { app := fun _ ↦ ↾fun p ↦ ⟨(p.1.1, fun i ↦ p.1.2 (θ.unop ⟨i⟩).down), fun _ ↦ p.2 _⟩
      naturality := fun _ _ _ ↦ rfl } rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps of the fibre powers to `Y`. -/
def fibrePowers.toBase : fibrePowers f ⟶ (Functor.const _).obj Y where
  app a := ObjectProperty.homMk (Over.homMk (tuples.image _ a.unop.len) rfl)
  naturality _ _ _ := rfl

/-- Restricted along `[n] ↦ {0, …, n}` the fibre powers are the Čech nerve. -/
theorem fibrePowers.simplexToFin_comp : simplexToFin.op ⋙ fibrePowers f = cechNerve f := rfl

/-- Composition with the map to `Y` of the power of the point is a Kan fibration. -/
theorem fibrePowers.fibration_toBase (T : Prestack k) : Fibration (eHomWhiskerLeft SSet T
    ((fibrePowers.toBase f).app (op (FintypeCat.Skeleton.mk 1)))) := by
  have h := mapOver.fibration_postcomp (C := animatedAlgebras k) (p := Y.proj) Y.property
    (tuples.leftFibrations_image (Prestack.leftFibrations_pathReplacement_proj f) 1) rfl T.proj
  refine ⟨((HomotopicalAlgebra.fibrations SSet.{u + 1}).arrow_mk_iso_iff ?_).2 h.mem⟩
  refine Arrow.isoMk (overSHomIsoMapOver T.obj ((fibrePowers f).obj _).obj)
    (overSHomIsoMapOver T.obj Y.obj) ?_
  ext
  rfl

/-- The spaces of maps into the fibre powers are the strict fibre products, over the maps to `Y`, of
those into the power of the point. -/
theorem fibrePowers.existsUnique_sHom (n : ℕ) (T : Prestack k) (d : SimplexCategoryᵒᵖ)
    (z : (sHom T Y).obj d)
    (w : ULift.{u + 2} (Fin n) →
      (sHom T ((fibrePowers f).obj (op (FintypeCat.Skeleton.mk 1)))).obj d)
    (hw : ∀ i, sComp (w i) (constSimplex ((fibrePowers.toBase f).app _) d) = z) :
    ∃! x : (sHom T ((fibrePowers f).obj (op (FintypeCat.Skeleton.mk n)))).obj d,
      sComp x (constSimplex ((fibrePowers.toBase f).app _) d) = z ∧
        ∀ i, sComp x (constSimplex ((fibrePowers f).map (point n i).op) d) = w i := by
  have hv (i : ULift.{u + 2} (Fin n)) (m : SimplexCategoryᵒᵖ) (θ : d ⟶ m) (t : T.points.obj m) :
      ((w i).1.app m θ t).1.1 = z.1.app m θ t :=
    congrArg (fun s : (sHom T Y).obj d ↦ s.1.app m θ t) (hw i)
  let x : (sHom T ((fibrePowers f).obj (op (FintypeCat.Skeleton.mk n)))).obj d :=
    ⟨{ app := fun m θ ↦ ↾fun t ↦
        ⟨(z.1.app m θ t, fun a ↦ ((w ⟨a⟩).1.app m θ t).1.2 (0 : Fin 1)),
          fun a ↦ (((w ⟨a⟩).1.app m θ t).2 (0 : Fin 1)).trans (hv ⟨a⟩ m θ t)⟩
       naturality := fun φ θ ↦ ConcreteCategory.hom_ext _ _ fun t ↦
        Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (z.1.naturality φ θ) t)
          (funext fun a ↦ congrArg (fun q ↦ q.1.2 (0 : Fin 1))
            (ConcreteCategory.congr_hom ((w ⟨a⟩).1.naturality φ θ) t))) }, z.2⟩
  refine ⟨x, ⟨rfl, fun i ↦ ?_⟩, fun y hy ↦ ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun θ ↦
      ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext (hv i m θ t).symm
        (funext fun a ↦ ?_))))
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun θ ↦
      ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))))
    · exact congrArg (fun s : (sHom T Y).obj d ↦ s.1.app m θ t) hy.1
    · exact congrArg (fun s : (sHom T ((fibrePowers f).obj (op (FintypeCat.Skeleton.mk 1)))).obj d ↦
        (s.1.app m θ t).1.2 (0 : Fin 1)) (hy.2 ⟨a⟩)

omit f in
/-- A section of a trivial fibration of prestacks is invertible in the infinity-category of
prestacks. -/
theorem Prestack.isInvertibleEdge_of_section {p : Y ⟶ X}
    (hp : trivialFibrations (Prestack.Hom.points p)) {i : X ⟶ Y} (hip : i ≫ p = 𝟙 X) :
    IsInvertibleEdge (morphismEdge i) := by
  obtain ⟨H, h₀, h₁, h, -⟩ := MarkedPair.exists_homotopy_section hp
    (i := Prestack.Hom.points i) (congrArg Prestack.Hom.points hip)
  obtain ⟨s, hs₁, hs₀⟩ := exists_sHomEdge_of_mapOverHomotopy (f := 𝟙 X) (g := i ≫ p)
    (CartesianMonoidalCategory.fst X.points Δ[1]) rfl (ι₀_fst _)
    ((ι₁_fst _).trans (congrArg Prestack.Hom.points hip).symm)
  obtain ⟨t, ht₁, ht₀⟩ := exists_sHomEdge_of_mapOverHomotopy (f := 𝟙 Y) (g := p ≫ i) H
    (by
      have e := congrArg (· ≫ X.proj) h
      simp only [Category.assoc] at e
      rw [Prestack.Hom.points_proj] at e
      exact e) h₀ h₁
  obtain ⟨e, he, ⟨h⟩⟩ := exists_invStruct_of_homotopies i p s hs₁ hs₀ t ht₁ ht₀
  exact isInvertibleEdge_of_edge_eq he ⟨h.inv, h.inv, ⟨h.homInvId⟩, ⟨h.invHomId⟩⟩

end DerivedGeometry
