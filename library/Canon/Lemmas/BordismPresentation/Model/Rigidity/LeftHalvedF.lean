/-
The halves of the surface `(1 ⊗ m) ≫ m` of the left Frobeniusator.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.GluePieces

/-!
# The halves of the middle surface of the left mate

The gluing of `1 ⊗ m` and `m` is a chain of a cylinder, the second pair of pants and the pair of
pants of `1 ⊗ m`, so it is halved along four arcs, each through one of four real points of the
incoming end.

## Main definitions

* `BordismPresentation.Rigidity.leftAnchor`: the four points.

## Main results

* `BordismPresentation.Rigidity.exists_isHalved_leftF`: the halving.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk)
open BordismPresentation.Model (glueSet sumSet segmentSet isRealSet_segmentSet)

noncomputable section

namespace BordismPresentation.Rigidity

/-- Four real points of three circles, one on each arc of the left Frobeniusator. -/
def leftAnchor : Fin 4 → (circle.sum (circle.sum circle)).carrier :=
  ![Sum.inl (realPoint 0), Sum.inl (realPoint 1), Sum.inr (Sum.inl (realPoint 1)),
    Sum.inr (Sum.inr (realPoint 1))]

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- **The halves of `(1 ⊗ m) ≫ m`** halve it along arcs through the four anchors of its incoming
end. -/
theorem exists_isHalved_leftF (hs : IsStandardPants W ι) :
    ∃ arc : Fin 4 → Set (glue (BordismB.sum (cylinder circle) W) W).carrier,
      IsHalved (glue (BordismB.sum (cylinder circle) W) W)
        (fun b => glueSet (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b)) (pantsHalf ι b))
        arc ∧
      ∀ k, glueL (BordismB.sum (cylinder circle) W) W
        ((BordismB.sum (cylinder circle) W).inCollar (halfLineMk 0, leftAnchor k)) ∈ arc k := by
  let f := BordismB.sum (cylinder circle) W
  let E := endsSet (glue f W) ∪ seamSet f W
  let inC : (cylinder circle).carrier → f.carrier := Sum.inl
  let inW : W.carrier → f.carrier := Sum.inr
  let c₁ : circle.carrier → (glue f W).carrier := fun v =>
    glueL f W (f.outCollar (halfLineMk 0, Sum.inl v))
  let c₂ : circle.carrier → (glue f W).carrier := fun v =>
    glueL f W (f.outCollar (halfLineMk 0, Sum.inr v))
  let σ₁ : Fin 2 ⊕ Empty → Fin 2 := Sum.elim id Empty.elim
  let σ₃ : Fin 2 ⊕ Unit → Fin 3 := Sum.elim ![0, 2] fun _ => 1
  have hσ₁ : Bijective σ₁ := by unfold σ₁; decide
  have hσ₃ : Bijective σ₃ := by unfold σ₃; decide
  let H₁ : Bool → Set (glue f W).carrier := fun b => glueL f W '' (inC '' segmentSet (halfCircle b))
  let H₂ : Bool → Set (glue f W).carrier := fun b => glueR f W '' pantsHalf ι b
  let H₃ : Bool → Set (glue f W).carrier := fun b => glueL f W '' (inW '' pantsHalf ι b)
  have h₁ : IsHalvedIn E H₁ fun k => glueL f W '' (inC '' cylinderArc (σ₁ k)) :=
    ((isHalvedIn_cylinder.reindex hσ₁).sumInl (f₂ := W)).glueL (g := W)
  have h₂ : IsHalvedIn E H₂ fun k => glueR f W '' pantsArc ι k :=
    (isHalvedIn_pants hs).glueR (f := f)
  have h₃ : IsHalvedIn E H₃ fun k => glueL f W '' (inW '' pantsArc ι (σ₃ k)) :=
    (((isHalvedIn_pants hs).reindex hσ₃).sumInr (f₁ := cylinder circle)).glueL (g := W)
  have hL : Injective (glueL f W) := injective_glueInl f W
  have hinC : Injective inC := Sum.inl_injective
  have hinW : Injective inW := Sum.inr_injective
  have hc : ∀ y, glueL f W (f.outCollar (halfLineMk 0, y)) ∈ E := fun y => .inr ⟨y, rfl⟩
  have hcont₁ : Continuous c₁ := (continuous_seam f W).comp continuous_inl
  have hcont₂ : Continuous c₂ := (continuous_seam f W).comp continuous_inr
  have hinj₁ : Injective c₁ := (injective_seam f W).comp Sum.inl_injective
  have hinj₂ : Injective c₂ := (injective_seam f W).comp Sum.inr_injective
  have hW := fun b => isRealSet_pantsHalf hs b
  have hm₁ : ∀ b v, (c₁ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₁ v ∈ H₁ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨(seam_mem_image_glueR_iff _).trans ((hW b).inCollar_mem _ _),
      hL.mem_set_image.trans (hinC.mem_set_image.trans
        ((isRealSet_segmentSet (halfCircle b)).outCollar_mem _ v))⟩
  have hm₂ : ∀ b v, (c₂ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₂ v ∈ H₃ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨(seam_mem_image_glueR_iff _).trans ((hW b).inCollar_mem _ _),
      hL.mem_set_image.trans (hinW.mem_set_image.trans ((hW b).outCollar_mem _ v))⟩
  have h₂₁ : ∀ b b', H₂ b ∩ H₁ b' ⊆ range c₁ := by
    rintro b b' x ⟨hx, hx'⟩
    obtain ⟨y, ⟨p, -, hp⟩, -, rfl⟩ := exists_seam_of_mem_images hx' hx
    rcases y with v | v
    exacts [⟨v, rfl⟩, absurd hp Sum.inl_ne_inr]
  have h₂₃ : ∀ b b', H₂ b ∩ H₃ b' ⊆ range c₂ := by
    rintro b b' x ⟨hx, hx'⟩
    obtain ⟨y, ⟨p, -, hp⟩, -, rfl⟩ := exists_seam_of_mem_images hx' hx
    rcases y with v | v
    exacts [absurd hp Sum.inr_ne_inl, ⟨v, rfl⟩]
  have h₁₃ : ∀ b b', Disjoint (H₁ b) (H₃ b') := fun b b' => disjoint_image_of_injective hL <|
    disjoint_left.2 fun _ h h' =>
      Exists.elim h fun _ h => Exists.elim h' fun _ h' => Sum.inl_ne_inr (h.2.trans h'.2.symm)
  obtain ⟨e, he, -, k₁, -, k₂, k₂'⟩ := h₁.chain₃ h₂ h₃ hcont₁ hinj₁ (fun v => hc _) hm₁ hcont₂
    hinj₂ (fun v => hc _) hm₂ h₂₁ h₂₃ h₁₃
    (fun i => ⟨(seam_mem_image_glueR_iff _).2 (pants_inl_mem_pantsArc hs i),
      mem_image_of_mem _ (mem_image_of_mem inC (cylinder_end_mem_cylinderArc i).2)⟩)
    fun i => ⟨(seam_mem_image_glueR_iff _).2 (pants_inr_mem_pantsArc hs i),
      mem_image_of_mem _ (mem_image_of_mem inW (pants_out_mem_pantsArc hs i))⟩
  let τ : Fin 4 → (Fin 3 ⊕ Empty) ⊕ Unit :=
    ![.inl (.inl 0), .inl (.inl 1), .inr (), .inl (.inl 2)]
  refine ⟨fun k => e (τ k), (he.reindex (σ := τ) (by unfold τ; decide)).isHalved (fun b => ?_)
    (fun x => ?_) ?_, fun k => ?_⟩
  · show H₂ b ∪ H₁ b ∪ H₃ b = _
    rw [sumSet_eq]
    refine Eq.trans ?_ (congrArg (· ∪ _) (image_union (glueL f W) _ _).symm)
    rw [union_comm (H₂ b), union_right_comm]
    rfl
  · constructor
    · rintro ⟨⟨h | ⟨y, rfl⟩, h₁'⟩, h₂'⟩
      · exact h
      · rcases y with v | v
        exacts [absurd ⟨v, rfl⟩ h₁', absurd ⟨v, rfl⟩ h₂']
    · intro h
      refine ⟨⟨.inl h, ?_⟩, ?_⟩ <;> rintro ⟨v, rfl⟩ <;>
        exact disjoint_left.1 disjoint_endsSet_seamSet h ⟨_, rfl⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases glue_cases f W z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rcases p with c | p
      · exact (halfCircle_union.symm.subset (mem_univ _)).imp
          (fun h => .inl ⟨Sum.inl c, h, rfl⟩) fun h => .inl ⟨Sum.inl c, h, rfl⟩
      · exact (pantsHalf_union.symm.subset (mem_univ p)).imp
          (fun h => .inl ⟨Sum.inr p, h, rfl⟩) fun h => .inl ⟨Sum.inr p, h, rfl⟩
    · exact (pantsHalf_union.symm.subset (mem_univ q)).imp
        (fun h => .inr (mem_image_of_mem _ h)) fun h => .inr (mem_image_of_mem _ h)
  · fin_cases k
    · exact k₁ 0 (mem_image_of_mem _ (mem_image_of_mem inC (cylinder_end_mem_cylinderArc 0).1))
    · exact k₁ 1 (mem_image_of_mem _ (mem_image_of_mem inC (cylinder_end_mem_cylinderArc 1).1))
    · exact k₂' () (mem_image_of_mem _ (mem_image_of_mem inW (pants_inl_mem_pantsArc hs 1)))
    · exact k₂ 1 (mem_image_of_mem _ (mem_image_of_mem inW (pants_inr_mem_pantsArc hs 1)))

end BordismPresentation.Rigidity
