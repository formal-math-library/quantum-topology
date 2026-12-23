import Canon.AlgebraicTopology.Spectrum.Tate.Basic
import Mathlib.Data.ZMod.Defs

namespace EquivariantObjectWidening

open CategoryTheory Limits Simplicial SSet

/-- The cyclic group of order `2`. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The simplicial set `BC₂ ⊔ Λ[2, 1]`: the classifying space of `C₂` beside the inner horn. -/
noncomputable abbrev target : SSet.{0} := nerve (SingleObj C₂) ⨿ (Λ[2, 1] : SSet.{0})

/-- The instance: the inclusion `BC₂ ⟶ BC₂ ⊔ Λ[2, 1]`, a `C₂`-equivariant object of
`BC₂ ⊔ Λ[2, 1]`. -/
noncomputable def obj : SSet.EquivariantObject C₂ target :=
  coprod.inl

/-- The vertex `0` of the inner horn `Λ[2, 1]`. -/
def hornVertex : (Λ[2, 1] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩

/-- The retraction `BC₂ ⊔ Λ[2, 1] ⟶ Λ[2, 1]`: constant at the vertex `0` on `BC₂`, the identity
on `Λ[2, 1]`. -/
noncomputable def toHorn : target ⟶ (Λ[2, 1] : SSet.{0}) :=
  coprod.desc (const hornVertex) (𝟙 _)

/-- The retraction `BC₂ ⊔ Λ[2, 1] ⟶ BC₂`: the identity on `BC₂`, constant on `Λ[2, 1]`. -/
noncomputable def toBC₂ : target ⟶ nerve (SingleObj C₂) :=
  coprod.desc (𝟙 _) (const (ComposableArrows.mk₀ (SingleObj.star C₂)))

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend
to `Δ[2]`, and the image of the top simplex would have all three vertices. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{0}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{0}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- Our reading of the source's standing assumption fails in Lean: `BC₂ ⊔ Λ[2, 1]` is not a quasi-category (an inner
horn of `Λ[2, 1]` would be filled in the coproduct and retracted onto `Λ[2, 1]`). -/
theorem not_quasicategory_target : ¬ target.Quasicategory := by
  intro h
  refine not_quasicategory_horn ⟨fun n i σ₀ h0 hn => ?_⟩
  obtain ⟨σ, hσ⟩ := h.hornFilling' (σ₀ ≫ coprod.inr) h0 hn
  refine ⟨σ ≫ toHorn, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, toHorn, coprod.inr_desc, Category.comp_id]

/-- The object is a section of `BC₂ ⊔ Λ[2, 1] ⟶ BC₂`. -/
theorem obj_comp_toBC₂ : obj ≫ toBC₂ = 𝟙 _ :=
  coprod.inl_desc _ _

/-- The object is no constant map. -/
theorem obj_ne_const (x : target _⦋0⦌) : obj ≠ const x := by
  intro h
  have h1 : obj ≫ toBC₂ = const x ≫ toBC₂ := by rw [h]
  rw [obj_comp_toBC₂, const_comp] at h1
  have hy : toBC₂.app _ x = ComposableArrows.mk₀ (SingleObj.star C₂) :=
    ComposableArrows.ext₀ rfl
  rw [hy] at h1
  let g : SingleObj.star C₂ ⟶ SingleObj.star C₂ := (Multiplicative.ofAdd (1 : ZMod 2) : C₂)
  let b : Δ[1] ⟶ nerve (SingleObj C₂) := yonedaEquiv.symm (ComposableArrows.mk₁ g)
  have h2 : b = const (ComposableArrows.mk₀ (SingleObj.star C₂)) :=
    ((Category.comp_id b).symm.trans (congrArg (b ≫ ·) h1)).trans (comp_const _ _)
  have h3 := congrArg (fun φ : Δ[1] ⟶ nerve (SingleObj C₂) => ((yonedaEquiv φ).hom : C₂)) h2
  change (Multiplicative.ofAdd 1 : C₂) = 1 at h3
  exact absurd h3 (by decide)

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed in
/-- The printed case, in universe `0`: for a group `G : Type` and a quasi-category `C : QCat.{0}`,
there is a bijection between the `G`-equivariant
objects of `C` and the vertices of `C^{BG} = localSystems BG C`, the objects of `Fun(BG, C)`
(stated as `Nonempty (_ ≃ _)`: only that a bijection exists; `G : Type`, `C : QCat.{0}`). -/
theorem printed_case (G : Type) [Group G] (C : QCat.{0}) :
    Nonempty (SSet.EquivariantObject G C.obj ≃
      (localSystems (nerve (SingleObj G)) C).obj _⦋0⦌) :=
  ⟨((ρ_ (nerve (SingleObj G))).homCongr (Iso.refl C.obj)).symm.trans
    (((ihom.adjunction (nerve (SingleObj G))).homEquiv _ _).trans
      ((((stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm).homCongr
        (Iso.refl _)).trans yonedaEquiv))⟩

end EquivariantObjectWidening
