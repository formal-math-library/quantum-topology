import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.RowPresentationInvariance

/-!
# The diagonal preserves degreewise weak homotopy equivalences

A map of bisimplicial sets which is a weak homotopy equivalence in each degree is a monomorphism
into its mapping cylinder followed by a retraction.  The retraction has as a section the inclusion
of the target, again a monomorphism and a weak homotopy equivalence in each degree, so the
diagonal of the map is a weak homotopy equivalence.

## Main results

* `CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map`: the diagonal of a degreewise weak
  homotopy equivalence is a weak homotopy equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismProgram.Bisimplicial

variable {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

variable (W) in
/-- The cylinders on the degrees. -/
noncomputable abbrev cylinders : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  W ⋙ tensorRight Δ[1]

variable (W) in
/-- The ends `1` of the cylinders. -/
noncomputable def endOne : W ⟶ cylinders W where
  app _ := SSet.ι₁
  naturality _ _ _ := rfl

variable (W) in
/-- The ends `0` of the cylinders. -/
noncomputable def endZero : W ⟶ cylinders W where
  app _ := SSet.ι₀
  naturality _ _ _ := rfl

variable (W) in
/-- The projections of the cylinders. -/
noncomputable def projection : cylinders W ⟶ W where
  app a := fst (W.obj a) Δ[1]
  naturality _ _ _ := rfl

/-- The diagonal of a map which is a weak homotopy equivalence in each degree is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_diag_map (α : W ⟶ Z) (h : ∀ a, IsWeakEquivalence (α.app a)) :
    IsWeakEquivalence (diag.map α) := by
  let inl := pushout.inl (endOne W) α
  let inr := pushout.inr (endOne W) α
  let r : pushout (endOne W) α ⟶ Z :=
    pushout.desc (projection W ≫ α) (𝟙 Z) (by ext a l x; rfl)
  have hr : inr ≫ r = 𝟙 Z := pushout.inr_desc _ _ _
  have hsr : (endZero W ≫ inl) ≫ r = α := by
    rw [Category.assoc, show inl ≫ r = projection W ≫ α from pushout.inl_desc _ _ _]
    rfl
  have sq a : IsPushout (SSet.ι₁ : W.obj a ⟶ _) (α.app a) (inl.app a) (inr.app a) :=
    (IsPushout.of_hasPushout (endOne W) α).map ((evaluation _ SSet.{u}).obj a)
  have : ∀ a, Mono (inr.app a) := fun a ↦
    mono_of_mono_fac (show inr.app a ≫ r.app a = 𝟙 (Z.obj a) from NatTrans.congr_app hr a)
  have hinr a : IsWeakEquivalence (inr.app a) :=
    have : Mono (SSet.ι₁ : W.obj a ⟶ W.obj a ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
    isWeakEquivalence_inr_of_isPushout (sq a) (isWeakEquivalence_ι₁ _)
  have hs a : IsWeakEquivalence ((endZero W ≫ inl).app a) := by
    refine ((hinr a).of_comp_left (?_ : IsWeakEquivalence (inr.app a ≫ r.app a))).of_comp_right ?_
    · rw [← NatTrans.comp_app, hr]
      exact isWeakEquivalence_id _
    · rw [← NatTrans.comp_app, hsr]
      exact h a
  have : ∀ a, Mono ((endZero W ≫ inl).app a) := fun a ↦ by
    have : ∀ l, Mono (((endZero W ≫ inl).app a).app l) := fun l ↦ by
      -- the coordinate at the first vertex separates the end `0` from the end `1`
      let f : (W.obj a ⊗ Δ[1]).obj l ⟶ Option ((W.obj a).obj l) :=
        ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 0 then some z.1 else none
      obtain ⟨d, hd, -⟩ := ((sq a).map ((evaluation _ (Type u)).obj l)).exists_desc f
        (↾fun _ ↦ none) (by
          refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
          exact if_neg (t := some w) (show ¬ ((1 : Fin 2) = 0) by decide))
      refine (mono_iff_injective _).2 fun x y e ↦ Option.some_injective _ ?_
      have key : ∀ w, d (((endZero W ≫ inl).app a).app l w) = some w := fun w ↦
        (ConcreteCategory.congr_hom hd _).trans (if_pos (e := none) (show (0 : Fin 2) = 0 from rfl))
      exact (key x).symm.trans ((congrArg (fun z ↦ d z) e).trans (key y))
    exact NatTrans.mono_of_mono_app _
  have hdr : IsWeakEquivalence (diag.map r) :=
    (isWeakEquivalence_diag_map_of_mono inr hinr).of_comp_left (by
      rw [← Functor.map_comp, hr, diag.map_id]
      exact isWeakEquivalence_id _)
  rw [← hsr, Functor.map_comp]
  exact (isWeakEquivalence_diag_map_of_mono _ hs).comp hdr

end CobordismProgram.Bisimplicial
