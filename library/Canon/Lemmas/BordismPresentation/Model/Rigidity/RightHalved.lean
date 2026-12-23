/-
The two surfaces of the right Frobeniusator are halved.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.GluePieces
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfClosed

/-!
# Halvings for the right Frobeniusator

With a standard pair of pants `W` the surfaces `(W ⊔ 1) ≫ W` and
`((W* ⊔ 1) ≫ a ≫ (1 ⊔ W)) ≫ 1` are halved along four arcs through four common points of the
three circles.  The first is a chain of three pieces, the second is isomorphic to a chain of a
cylinder, two pairs of pants and a cylinder.

## Main definitions

* `BordismPresentation.Rigidity.rightAnchor`: the four points.

## Main results

* `exists_isHalved_rightF`, `exists_isHalved_rightS`: the halvings.
-/

open scoped Manifold ContDiff
open Set Function BordismB Manifold BallCut
open Oriented Oriented.CobBicat
open BordismPresentation.Model
  (IsRealSet glueSet sumSet segmentSet companionSet isRealSet_segmentSet)

noncomputable section

namespace BordismPresentation.Rigidity

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The four anchors on the three circles. -/
def rightAnchor : Fin 4 → ((circle.sum circle).sum circle).carrier :=
  ![.inl (.inl (realPoint 0)), .inl (.inl (realPoint 1)), .inl (.inr (realPoint 1)),
    .inr (realPoint 1)]

/-- **`(W ⊔ 1) ≫ W` is halved** along four arcs through the anchors. -/
theorem exists_isHalved_rightF (hs : IsStandardPants W ι) :
    ∃ arc : Fin 4 → Set (glue (BordismB.sum W (cylinder circle)) W).carrier,
      IsHalved (glue (BordismB.sum W (cylinder circle)) W)
        (fun b => glueSet (sumSet (pantsHalf ι b) (segmentSet (halfCircle b))) (pantsHalf ι b))
        arc ∧
      ∀ k, glueL (BordismB.sum W (cylinder circle)) W
        ((BordismB.sum W (cylinder circle)).inCollar (halfLineMk 0, rightAnchor k)) ∈ arc k := by
  let f := BordismB.sum W (cylinder circle)
  let E := endsSet (glue f W) ∪ seamSet f W
  let s : (circle.sum circle).carrier → (glue f W).carrier :=
    fun y => glueL f W (f.outCollar (halfLineMk 0, y))
  let c₁ : circle.carrier → (glue f W).carrier := fun v => s (.inl v)
  let c₂ : circle.carrier → (glue f W).carrier := fun v => s (.inr v)
  let σ₁ : Fin 2 ⊕ Unit → Fin 3 := Sum.elim ![0, 2] fun _ => 1
  let σ₃ : Fin 2 ⊕ Empty → Fin 2 := Sum.elim id Empty.elim
  let H₁ : Bool → Set (glue f W).carrier :=
    fun b => glueL f W '' (Sum.inl '' pantsHalf ι b)
  let H₂ : Bool → Set (glue f W).carrier := fun b => glueR f W '' pantsHalf ι b
  let H₃ : Bool → Set (glue f W).carrier :=
    fun b => glueL f W '' (Sum.inr '' segmentSet (halfCircle b))
  have hm := fun b => isRealSet_pantsHalf hs b
  have hc := fun b => isRealSet_segmentSet (halfCircle b)
  have hseamE : ∀ y, s y ∈ E := fun y => .inr ⟨y, rfl⟩
  have hs₂ : ∀ b y, s y ∈ H₂ b ↔ y ∈ halfCircles b := fun b y =>
    (seam_mem_image_glueR_iff y).trans ((hm b).inCollar_mem _ y)
  have hm₁ : ∀ b v, (c₁ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₁ v ∈ H₁ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨hs₂ b _, ((injective_glueInl f W).mem_set_image).trans
      ((Sum.inl_injective.mem_set_image).trans ((hm b).outCollar_mem _ v))⟩
  have hm₂ : ∀ b v, (c₂ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₂ v ∈ H₃ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨hs₂ b _, ((injective_glueInl f W).mem_set_image).trans
      ((Sum.inr_injective.mem_set_image).trans ((hc b).outCollar_mem _ v))⟩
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
  have h₁₃ : ∀ b b', Disjoint (H₁ b) (H₃ b') := fun b b' => by
    refine disjoint_image_of_injective (injective_glueInl f W) (disjoint_left.2 ?_)
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact Sum.inr_ne_inl hq
  obtain ⟨e, he, k₂, k₁, k₁', k₃, -⟩ := IsHalvedIn.chain₃ (E := E) (H₁ := H₁) (H₂ := H₂)
    (H₃ := H₃) (c₁ := c₁) (c₂ := c₂)
    ((((isHalvedIn_pants hs).sumInl (f₂ := cylinder circle)).glueL (g := W)).reindex (σ := σ₁)
      (by unfold σ₁; decide))
    ((isHalvedIn_pants hs).glueR (f := f))
    (((isHalvedIn_cylinder.sumInr (f₁ := W)).glueL (g := W)).reindex (σ := σ₃)
      (by unfold σ₃; decide))
    ((continuous_seam f W).comp continuous_inl)
    ((injective_seam f W).comp Sum.inl_injective) (fun v => hseamE _) hm₁
    ((continuous_seam f W).comp continuous_inr)
    ((injective_seam f W).comp Sum.inr_injective) (fun v => hseamE _) hm₂ h₂₁ h₂₃ h₁₃
    (fun i => ⟨(seam_mem_image_glueR_iff _).2 (pants_inl_mem_pantsArc hs i),
      mem_image_of_mem _ ⟨_, pants_out_mem_pantsArc hs i, rfl⟩⟩)
    (fun i => ⟨(seam_mem_image_glueR_iff _).2 (pants_inr_mem_pantsArc hs i),
      mem_image_of_mem _ ⟨_, (cylinder_end_mem_cylinderArc i).2, rfl⟩⟩)
  let σ : Fin 4 → (Fin 3 ⊕ Unit) ⊕ Empty :=
    ![.inl (.inl 0), .inl (.inr ()), .inl (.inl 1), .inl (.inl 2)]
  refine ⟨e ∘ σ,
    (he.reindex (σ := σ) (by unfold σ; decide)).isHalved (fun b => ?_) (fun x => ?_) ?_,
    fun k => ?_⟩
  · show H₂ b ∪ H₁ b ∪ H₃ b = glueSet _ _
    have hsum : glueL f W '' sumSet (pantsHalf ι b) (segmentSet (halfCircle b)) = H₁ b ∪ H₃ b :=
      (congrArg (glueL f W '' ·) (sumSet_eq _ _)).trans (image_union _ _ _)
    rw [glueSet, hsum]
    simp only [H₂]
    ac_rfl
  · constructor
    · rintro ⟨⟨h | ⟨y, rfl⟩, h₁⟩, h₂⟩
      · exact h
      · rcases y with v | v
        exacts [(h₁ ⟨v, rfl⟩).elim, (h₂ ⟨v, rfl⟩).elim]
    · intro h
      refine ⟨⟨.inl h, ?_⟩, ?_⟩ <;> rintro ⟨v, rfl⟩ <;>
        exact disjoint_left.1 disjoint_endsSet_seamSet h ⟨_, rfl⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases glue_cases f W z with ⟨p | p, rfl⟩ | ⟨q, rfl⟩
    · exact (pantsHalf_union.symm.subset (mem_univ p)).imp
        (fun h => .inl ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩)
        fun h => .inl ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩
    · exact (halfCircle_union.symm.subset (mem_univ (cylinderDiffeomorph circle p).2)).imp
        (fun h => .inl ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩)
        fun h => .inl ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩
    · exact (pantsHalf_union.symm.subset (mem_univ q)).imp
        (fun h => .inr (mem_image_of_mem _ h)) fun h => .inr (mem_image_of_mem _ h)
  · fin_cases k
    exacts [k₁ 0 (mem_image_of_mem _ ⟨_, pants_inl_mem_pantsArc hs 0, rfl⟩),
      k₁' () (mem_image_of_mem _ ⟨_, pants_inl_mem_pantsArc hs 1, rfl⟩),
      k₁ 1 (mem_image_of_mem _ ⟨_, pants_inr_mem_pantsArc hs 1, rfl⟩),
      k₃ 1 (mem_image_of_mem _ ⟨_, (cylinder_end_mem_cylinderArc 1).1, rfl⟩)]

/-- Reversing a bordism keeps halved pieces. -/
theorem IsHalvedIn.reversed {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {H : Bool → Set S.carrier} {κ : Type*} {e : κ → Set S.carrier}
    (h : IsHalvedIn (endsSet S) H e) : IsHalvedIn (endsSet (BordismB.reverse S)) H e :=
  h.congr fun _ _ _ => Or.comm

/-- **`((W* ⊔ 1) ≫ a ≫ (1 ⊔ W)) ≫ 1` is halved** along four arcs through the anchors. -/
theorem exists_isHalved_rightS (hs : IsStandardPants W ι) :
    ∃ e : Fin 4 → Set (glue (glue (BordismB.sum (BordismB.reverse W) (cylinder circle))
        (glue (companion (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle))) (BordismB.sum (cylinder circle) W)))
        (cylinder (circle.sum circle))).carrier,
      IsHalved (glue (glue (BordismB.sum (BordismB.reverse W) (cylinder circle))
          (glue (companion (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
            (CobBicat.of circle))) (BordismB.sum (cylinder circle) W)))
          (cylinder (circle.sum circle)))
        (fun b => glueSet (glueSet (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))
          (glueSet (companionSet (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
            (CobBicat.of circle)) {x | Sum.elim (· ∈ halfCircles b) (· ∈ halfCircle b) x})
            (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b))))
          (segmentSet (halfCircles b))) e ∧
      ∀ k, glueL _ (cylinder (circle.sum circle))
        (glueL (BordismB.sum (BordismB.reverse W) (cylinder circle)) _
          ((BordismB.sum (BordismB.reverse W) (cylinder circle)).outCollar
            (halfLineMk 0, rightAnchor k))) ∈ e k := by
  let R := BordismB.sum (BordismB.reverse W) (cylinder circle)
  let φ := Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)
  let W' := BordismB.readIn (BordismB.sum (cylinder circle) W) φ
  let E := endsSet (glue R W') ∪ seamSet R W'
  let s : ((circle.sum circle).sum circle).carrier → (glue R W').carrier :=
    fun y => glueL R W' (R.outCollar (halfLineMk 0, y))
  let c₁ : circle.carrier → (glue R W').carrier := fun v => s (.inl (.inl v))
  let c₂ : circle.carrier → (glue R W').carrier := fun v => s (.inl (.inr v))
  let c₃ : circle.carrier → (glue R W').carrier := fun v => s (.inr v)
  let σ₃ : Fin 2 ⊕ Unit → Fin 3 := Sum.elim ![0, 1] fun _ => 2
  let σ₄ : Fin 2 ⊕ Empty → Fin 2 := Sum.elim id Empty.elim
  let H₁ : Bool → Set (glue R W').carrier :=
    fun b => glueR R W' '' (Sum.inl '' segmentSet (halfCircle b))
  let H₂ : Bool → Set (glue R W').carrier :=
    fun b => glueL R W' '' (Sum.inl '' pantsHalf ι b)
  let H₃ : Bool → Set (glue R W').carrier :=
    fun b => glueR R W' '' (Sum.inr '' pantsHalf ι b)
  let H₄ : Bool → Set (glue R W').carrier :=
    fun b => glueL R W' '' (Sum.inr '' segmentSet (halfCircle b))
  have hm := fun b => isRealSet_pantsHalf hs b
  have hc := fun b => isRealSet_segmentSet (halfCircle b)
  have hseamE : ∀ y, s y ∈ E := fun y => .inr ⟨y, rfl⟩
  have hm₁ : ∀ b v, (c₁ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₁ v ∈ H₁ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨((injective_glueInl R W').mem_set_image).trans
      ((Sum.inl_injective.mem_set_image).trans ((hm b).inCollar_mem _ (Sum.inl v))),
      (seam_mem_image_glueR_iff _).trans
        ((Sum.inl_injective.mem_set_image).trans ((hc b).inCollar_mem _ v))⟩
  have hm₂ : ∀ b v, (c₂ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₂ v ∈ H₃ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨((injective_glueInl R W').mem_set_image).trans
      ((Sum.inl_injective.mem_set_image).trans ((hm b).inCollar_mem _ (Sum.inr v))),
      (seam_mem_image_glueR_iff _).trans
        ((Sum.inr_injective.mem_set_image).trans ((hm b).inCollar_mem _ (Sum.inl v)))⟩
  have hm₃ : ∀ b v, (c₃ v ∈ H₃ b ↔ v ∈ halfCircle b) ∧ (c₃ v ∈ H₄ b ↔ v ∈ halfCircle b) :=
    fun b v => ⟨(seam_mem_image_glueR_iff _).trans
      ((Sum.inr_injective.mem_set_image).trans ((hm b).inCollar_mem _ (Sum.inr v))),
      ((injective_glueInl R W').mem_set_image).trans
        ((Sum.inr_injective.mem_set_image).trans ((hc b).outCollar_mem _ v))⟩
  have h₂₁ : ∀ b b', H₂ b ∩ H₁ b' ⊆ range c₁ := by
    rintro b b' x ⟨hx, hx'⟩
    obtain ⟨y, ⟨p, -, hp⟩, ⟨q, -, hq⟩, rfl⟩ := exists_seam_of_mem_images hx hx'
    rcases y with (v | v) | v
    exacts [⟨v, rfl⟩, absurd hq Sum.inl_ne_inr, absurd hp Sum.inl_ne_inr]
  have h₂₃ : ∀ b b', H₂ b ∩ H₃ b' ⊆ range c₂ := by
    rintro b b' x ⟨hx, hx'⟩
    obtain ⟨y, ⟨p, -, hp⟩, ⟨q, -, hq⟩, rfl⟩ := exists_seam_of_mem_images hx hx'
    rcases y with (v | v) | v
    exacts [absurd hq Sum.inr_ne_inl, ⟨v, rfl⟩, absurd hp Sum.inl_ne_inr]
  have h₃₄ : ∀ b b', H₃ b ∩ H₄ b' ⊆ range c₃ := by
    rintro b b' x ⟨hx, hx'⟩
    obtain ⟨y, ⟨p, -, hp⟩, -, rfl⟩ := exists_seam_of_mem_images hx' hx
    rcases y with (v | v) | v
    exacts [absurd hp Sum.inr_ne_inl, absurd hp Sum.inr_ne_inl, ⟨v, rfl⟩]
  have h₁₃ : ∀ b b', Disjoint (H₁ b) (H₃ b') := fun b b' => by
    refine disjoint_image_of_injective (injective_glueInr R W') (disjoint_left.2 ?_)
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact Sum.inr_ne_inl hq
  have h₂₄ : ∀ b b', Disjoint (H₂ b) (H₄ b') := fun b b' => by
    refine disjoint_image_of_injective (injective_glueInl R W') (disjoint_left.2 ?_)
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact Sum.inr_ne_inl hq
  have h₁₄ : ∀ b b', Disjoint (H₁ b) (H₄ b') := fun b b' => disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, ⟨p, -, hp⟩, ⟨q, -, hq⟩, rfl⟩ := exists_seam_of_mem_images hx' hx
    rcases y with (v | v) | v
    exacts [Sum.inr_ne_inl hp, Sum.inr_ne_inl hp, Sum.inl_ne_inr hq]
  obtain ⟨e, he, k₀, k₁, k₂, k₃⟩ := IsHalvedIn.chain₄ (E := E) (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)
    (H₄ := H₄) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    ((((isHalvedIn_cylinder.sumInl (f₂ := W)).readIn φ).glueR (f := R)).reindex (σ := σ₄)
      (by unfold σ₄; decide))
    (((isHalvedIn_pants hs).reversed.sumInl (f₂ := cylinder circle)).glueL (g := W'))
    (((((isHalvedIn_pants hs).sumInr (f₁ := cylinder circle))).readIn φ).glueR (f := R)
      |>.reindex (σ := σ₃) (by unfold σ₃; decide))
    (((isHalvedIn_cylinder.sumInr (f₁ := BordismB.reverse W)).glueL (g := W')).reindex (σ := σ₄)
      (by unfold σ₄; decide))
    ((continuous_seam R W').comp (continuous_inl.comp continuous_inl))
    ((injective_seam R W').comp (Sum.inl_injective.comp Sum.inl_injective)) (fun v => hseamE _) hm₁
    ((continuous_seam R W').comp (continuous_inl.comp continuous_inr))
    ((injective_seam R W').comp (Sum.inl_injective.comp Sum.inr_injective)) (fun v => hseamE _) hm₂
    ((continuous_seam R W').comp continuous_inr)
    ((injective_seam R W').comp Sum.inr_injective) (fun v => hseamE _) hm₃
    h₂₁ h₂₃ h₃₄ h₁₃ h₁₄ h₂₄
    (fun i => ⟨mem_image_of_mem _ ⟨_, pants_inl_mem_pantsArc hs i, rfl⟩,
      (seam_mem_image_glueR_iff _).2 ⟨_, (cylinder_end_mem_cylinderArc i).1, rfl⟩⟩)
    (fun i => ⟨mem_image_of_mem _ ⟨_, pants_inr_mem_pantsArc hs i, rfl⟩,
      (seam_mem_image_glueR_iff _).2 ⟨_, pants_inl_mem_pantsArc hs i, rfl⟩⟩)
    (fun i => ⟨(seam_mem_image_glueR_iff _).2 ⟨W.inCollar (halfLineMk 0, Sum.inr (realPoint i)),
        by fin_cases i; exacts [pants_inr_mem_pantsArc hs 0, pants_inr_mem_pantsArc hs 1], rfl⟩,
      mem_image_of_mem _ ⟨_, (cylinder_end_mem_cylinderArc i).2, rfl⟩⟩)
  have hhalved : IsHalved (glue R W')
      (fun b => glueSet (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))
        (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b))) e := by
    refine he.isHalved (fun b => ?_) (fun x => ?_) ?_
    · have hL : glueL R W' '' sumSet (pantsHalf ι b) (segmentSet (halfCircle b)) = H₂ b ∪ H₄ b :=
        (congrArg (glueL R W' '' ·) (sumSet_eq _ _)).trans (image_union _ _ _)
      have hR : glueR R W' '' sumSet (segmentSet (halfCircle b)) (pantsHalf ι b) = H₁ b ∪ H₃ b :=
        (congrArg (glueR R W' '' ·) (sumSet_eq _ _)).trans (image_union _ _ _)
      refine Eq.trans ?_ (congrArg₂ (· ∪ ·) hL hR).symm
      show H₂ b ∪ H₁ b ∪ H₃ b ∪ H₄ b = (H₂ b ∪ H₄ b) ∪ (H₁ b ∪ H₃ b)
      ac_rfl
    · constructor
      · rintro ⟨⟨⟨h | ⟨y, rfl⟩, h₁⟩, h₂⟩, h₃⟩
        · exact h
        · rcases y with (v | v) | v
          exacts [(h₁ ⟨v, rfl⟩).elim, (h₂ ⟨v, rfl⟩).elim, (h₃ ⟨v, rfl⟩).elim]
      · intro h
        refine ⟨⟨⟨.inl h, ?_⟩, ?_⟩, ?_⟩ <;> rintro ⟨v, rfl⟩ <;>
          exact disjoint_left.1 disjoint_endsSet_seamSet h ⟨_, rfl⟩
    · refine eq_univ_of_forall fun z => ?_
      rcases glue_cases R W' z with ⟨p | p, rfl⟩ | ⟨p | p, rfl⟩
      · exact (pantsHalf_union.symm.subset (mem_univ p)).imp
          (fun h => .inl ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inl ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩
      · exact (halfCircle_union.symm.subset (mem_univ (cylinderDiffeomorph circle p).2)).imp
          (fun h => .inl ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inl ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩
      · exact (halfCircle_union.symm.subset (mem_univ (cylinderDiffeomorph circle p).2)).imp
          (fun h => .inr ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inr ⟨_, (show Sum.inl p ∈ sumSet _ _ from h), rfl⟩
      · exact (pantsHalf_union.symm.subset (mem_univ p)).imp
          (fun h => .inr ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩)
          fun h => .inr ⟨_, (show Sum.inr p ∈ sumSet _ _ from h), rfl⟩
  refine exists_isHalved_source φ (X := CobBicat.of (circle.sum (circle.sum circle)))
    (X' := CobBicat.of ((circle.sum circle).sum circle)) (Y := CobBicat.of (circle.sum circle))
    (BordismB.sum (cylinder circle) W)
    (RM := fun b => {x | Sum.elim (· ∈ halfCircle b) (· ∈ halfCircles b) x})
    (RM' := fun b => {x | Sum.elim (· ∈ halfCircles b) (· ∈ halfCircle b) x})
    (fun b x => ?_) (fun b => (isRealSet_reverse (hm b)).sum (hc b))
    (fun b => (hc b).sum (hm b)) hhalved rightAnchor fun k => ?_
  · rcases x with (v | v) | v <;> rfl
  · fin_cases k
    exacts [k₀, k₁, k₂, k₃]

end BordismPresentation.Rigidity
