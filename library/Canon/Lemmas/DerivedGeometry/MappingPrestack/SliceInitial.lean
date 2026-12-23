import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# CoCartesian arrows out of a point are initial among the arrows over theirs

An arrow `c` out of a point `s` that is coCartesian for an inner fibration `p` is strongly initial
among the arrows out of `s` whose images lie in a set `P`, as soon as the image of `c` is strongly
initial in `P`: a boundary of arrows is filled below, and the filler is lifted along `c`.

## Main results

* `InfinityCat.LeftLocalization.sliceLift`: a family of arrows out of a point.
* `InfinityCat.LeftLocalization.isStronglyInitial_preimage_sliceMap`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S T Z : SSet.{u}}

/-- The start of the evaluation of a family of arrows. -/
theorem lift_const_whiskerLeft_sliceEval {s : S _⦋0⦌} (h : Z ⟶ slice s) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ (Δ[1] ◁ h) ≫ sliceEval s =
      SSet.const s := by
  have e := h ≫= endIncl_zero_sliceEval s
  rw [SSet.comp_const] at e
  rw [← e, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const,
    Category.comp_id]

/-- A homotopy that starts at the constant map at `s`, as a family of arrows out of `s`. -/
def sliceLift {s : S _⦋0⦌} (F : Δ[1] ⊗ Z ⟶ S)
    (hF : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ F = SSet.const s) :
    Z ⟶ slice s :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (MonoidalClosed.curry F) (by
    dsimp only [arrowSource, SSet.evalAt]
    rw [SSet.comp_const, comp_lift_assoc, SSet.comp_const, Category.comp_id, ← hF]
    conv_lhs => rw [← MonoidalClosed.uncurry_curry F]
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp])

/-- The evaluation of the family of arrows of a homotopy. -/
theorem whiskerLeft_sliceLift_sliceEval {s : S _⦋0⦌} (F : Δ[1] ⊗ Z ⟶ S)
    (hF : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ F = SSet.const s) :
    (Δ[1] ◁ sliceLift F hF) ≫ sliceEval s = F := by
  rw [sliceEval, ← MonoidalClosed.uncurry_natural_left, sliceLift, pullback.lift_snd,
    MonoidalClosed.uncurry_curry]

/-- Families of arrows out of a point are equal when their evaluations are. -/
theorem slice_hom_ext {s : S _⦋0⦌} {h h' : Z ⟶ slice s}
    (e : (Δ[1] ◁ h) ≫ sliceEval s = (Δ[1] ◁ h') ≫ sliceEval s) : h = h' := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  apply MonoidalClosed.uncurry_injective
  rwa [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]

/-- **CoCartesian arrows are initial over their images.** -/
theorem isStronglyInitial_preimage_sliceMap (p : S ⟶ T) [SSet.InnerFibration p] {s : S _⦋0⦌}
    (c : (slice s) _⦋0⦌) (hc : IsCoCartesianEdge p (sliceEdge c).edge)
    (P : Set ((slice (p.app _ s)) _⦋0⦌))
    (hcP : (sliceMap p s).app _ c ∈ P)
    (h : IsStronglyInitial (X := (fullSubcomplex _ P : SSet.{u}))
      ⟨(sliceMap p s).app _ c, (vertex_mem_fullSubcomplex_iff _).2 hcP⟩) :
    IsStronglyInitial (X := (fullSubcomplex (slice s) {a | (sliceMap p s).app _ a ∈ P} : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hcP⟩ := by
  intro n σ hσ
  let σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ slice s := σ ≫ (fullSubcomplex (slice s) _).ι
  have hσv : ∀ y : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, (σ₀ ≫ sliceMap p s).app _ y ∈ P := fun y ↦ by
    have hy := (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2
    exact hy
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcomplex _ P : SSet.{u}) :=
    SSet.Subcomplex.lift (σ₀ ≫ sliceMap p s) (range_le_fullSubcomplex _ hσv)
  obtain ⟨τ', hτ'⟩ := h n σ' (Subtype.ext
    (congrArg ((sliceMap p s).app _) (congrArg Subtype.val hσ)))
  have hτσ : ∂Δ[n + 1].ι ≫ τ' ≫ (fullSubcomplex _ P).ι = σ₀ ≫ sliceMap p s := by
    rw [reassoc_of% hτ', SSet.Subcomplex.lift_ι]
  let g : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ S := (Δ[1] ◁ σ₀) ≫ sliceEval s
  let v : Δ[1] ⊗ (Δ[n + 1] : SSet.{u}) ⟶ T :=
    (Δ[1] ◁ (τ' ≫ (fullSubcomplex _ P).ι)) ≫ sliceEval (p.app _ s)
  have hvert : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun b ↦ by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨l, hlg, hlw, -⟩ := exists_lift_homotopy_zero (p := p) ∂Δ[n + 1] hvert g
    (SSet.const s) v
    (by rw [SSet.comp_const]; exact lift_const_whiskerLeft_sliceEval σ₀)
    (by
      rw [Category.assoc, ← sliceMap_sliceEval, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← hτσ, MonoidalCategory.whiskerLeft_comp_assoc])
    (by
      rw [SSet.const_comp]
      exact (lift_const_whiskerLeft_sliceEval _).symm)
    (fun m b hb hbA ↦ by
      have hs : Function.Surjective (SSet.stdSimplex.asOrderHom b) := by
        by_contra h'
        exact hbA h'
      have hv : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hvert _⟩ :
          (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 := by
        obtain ⟨l, hl⟩ := hs 0
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
        refine le_antisymm ?_ (Fin.zero_le _)
        exact ((SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le l)).trans hl.le
      rw [hv]
      convert hc using 1
      change (sliceEval s).app _ _ = (sliceEval s).app _ _
      refine congrArg ((sliceEval s).app _) (Prod.ext rfl ?_)
      change σ₀.app _ ((∂Δ[n + 1] : SSet.{u}).map _ (boundaryVertex n 0)) = (slice s).σ 0 c
      rw [NatTrans.naturality_apply]
      refine Eq.trans ?_ (congrArg ((slice s).σ 0) (congrArg Subtype.val hσ))
      exact congrArg (fun f ↦ (slice s).map f (σ₀.app _ (boundaryVertex n 0)))
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
  have hτv : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      (sliceLift l (by rw [hlw])).app _ b ∈ {a | (sliceMap p s).app _ a ∈ P} := fun b ↦ by
    have e : (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ sliceLift l (by rw [hlw]) = σ₀ :=
      slice_hom_ext (by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval, hlg])
    change (sliceMap p s).app _ ((sliceLift l _).app _ b) ∈ P
    rw [show (sliceLift l _).app _ b = σ₀.app _ ⟨b, hvert b⟩ from
      congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ slice s ↦ f.app _ ⟨b, hvert b⟩) e]
    exact hσv ⟨b, hvert b⟩
  refine ⟨SSet.Subcomplex.lift (sliceLift l (by rw [hlw])) (range_le_fullSubcomplex _ hτv), ?_⟩
  rw [← cancel_mono (fullSubcomplex (slice s) _).ι, Category.assoc, SSet.Subcomplex.lift_ι]
  exact slice_hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval, hlg])

end InfinityCat.LeftLocalization
