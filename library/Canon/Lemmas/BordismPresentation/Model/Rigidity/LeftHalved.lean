/-
The source surface of the left mate is halved.
-/
import Canon.Lemmas.BordismPresentation.Model.RealTriangle
import Canon.Lemmas.BordismPresentation.Model.Rigidity.LeftHalvedF

/-!
# The source of the left mate is halved

The source of the left mate is, up to the absorption of the associativity cylinder and of the
last cylinder, the gluing of `1 ⊔ Δ` and `m ⊔ 1` along three circles: a chain of a cylinder, two
pairs of pants and a cylinder.  So its halves are discs along four arcs, each through one of four
named points of the circles.

## Main results

* `exists_isHalved_leftSource`: the halving.
-/

open scoped Manifold ContDiff
open Set Function BordismB Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Model (IsRealSet glueSet sumSet segmentSet isRealSet_segmentSet endSum
  companionSet)

noncomputable section

namespace BordismPresentation.Rigidity

variable {V : BordismB (circle.sum circle) circle} {ι : V.carrier → ℂ}

/-- The associativity diffeomorphism of three circles, backwards. -/
abbrev circleAssocSymm : Tight ((CobBicat.of circle).sum ((CobBicat.of circle).sum
    (CobBicat.of circle))) (((CobBicat.of circle).sum (CobBicat.of circle)).sum
      (CobBicat.of circle)) :=
  (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)).symm

/-- `1 ⊔ Δ` followed by `m ⊔ 1` read in through the associativity is halved. -/
theorem exists_isHalved_leftChain (hs : IsStandardPants V ι) :
    ∃ e : Fin 4 → Set (glue (BordismB.sum (cylinder circle) (BordismB.reverse V))
        (BordismB.readIn (BordismB.sum V (cylinder circle)) circleAssocSymm)).carrier,
      IsHalved (glue (BordismB.sum (cylinder circle) (BordismB.reverse V))
        (BordismB.readIn (BordismB.sum V (cylinder circle)) circleAssocSymm))
        (fun b => glueSet
          (sumSet (segmentSet (halfCircle b))
            (show Set (BordismB.reverse V).carrier from pantsHalf ι b))
          (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))) e ∧
      ∀ k, glueL (BordismB.sum (cylinder circle) (BordismB.reverse V))
        (BordismB.readIn (BordismB.sum V (cylinder circle)) circleAssocSymm)
        ((BordismB.sum (cylinder circle) (BordismB.reverse V)).outCollar
          (halfLineMk 0, leftAnchor k)) ∈ e k := by
  let R : BordismB (circle.sum circle) (circle.sum (circle.sum circle)) :=
    BordismB.sum (cylinder circle) (BordismB.reverse V)
  let W : BordismB (circle.sum (circle.sum circle)) (circle.sum circle) :=
    BordismB.readIn (BordismB.sum V (cylinder circle)) circleAssocSymm
  let σ : (circle.sum (circle.sum circle)).carrier → (glue R W).carrier := fun y =>
    glueL R W (R.outCollar (halfLineMk 0, y))
  have hσ : Continuous σ := continuous_seam R W
  have hσi : Injective σ := injective_seam R W
  have hseg := isRealSet_segmentSet (M := circle)
  have hpants := isRealSet_pantsHalf hs
  have hrev : IsHalvedIn (endsSet (BordismB.reverse V))
      (fun b => (show Set (BordismB.reverse V).carrier from pantsHalf ι b))
      (fun k => (show Set (BordismB.reverse V).carrier from pantsArc ι k)) :=
    (isHalvedIn_pants hs).congr fun _ _ _ => or_comm
  have hcyl : IsHalvedIn (endsSet (cylinder circle)) (fun b => segmentSet (halfCircle b))
      (cylinderArc ∘ (Sum.elim id Empty.elim : Fin 2 ⊕ Empty → Fin 2)) :=
    isHalvedIn_cylinder.reindex (by decide)
  have h₁ := (hcyl.sumInl (f₂ := BordismB.reverse V)).glueL (g := W)
  have h₂ := (((isHalvedIn_pants hs).sumInl (f₂ := cylinder circle)).readIn
    circleAssocSymm).glueR (f := R)
  have h₃ := ((hrev.reindex (σ := (Sum.elim ![0, 1] fun _ => 2 : Fin 2 ⊕ Unit → Fin 3))
    (by decide)).sumInr (f₁ := cylinder circle)).glueL (g := W)
  have h₄ := ((hcyl.sumInr (f₁ := V)).readIn circleAssocSymm).glueR (f := R)
  -- the circles
  have hL : ∀ (p : R.carrier) (A : Set R.carrier), glueL R W p ∈ glueL R W '' A ↔ p ∈ A :=
    fun p A => (injective_glueInl R W).mem_set_image
  have hR : ∀ (y : (circle.sum (circle.sum circle)).carrier) (B : Set W.carrier),
      σ y ∈ glueR R W '' B ↔ W.inCollar (halfLineMk 0, y) ∈ B :=
    fun y B => seam_mem_image_glueR_iff y
  refine Exists.elim (h₁.chain₄ h₂ h₃ h₄
    (c₁ := fun v => σ (Sum.inl v)) (c₂ := fun v => σ (Sum.inr (Sum.inl v)))
    (c₃ := fun v => σ (Sum.inr (Sum.inr v)))
    (hσ.comp continuous_inl) (hσi.comp Sum.inl_injective) (fun v => .inr ⟨_, rfl⟩)
    (fun b v => ⟨(hR _ _).trans (Sum.inl_injective.mem_set_image.trans
        ((hpants b).inCollar_mem _ (Sum.inl v))),
      (hL _ _).trans (Sum.inl_injective.mem_set_image.trans ((hseg _).outCollar_mem _ v))⟩)
    (hσ.comp (continuous_inr.comp continuous_inl))
    (hσi.comp (Sum.inr_injective.comp Sum.inl_injective)) (fun v => .inr ⟨_, rfl⟩)
    (fun b v => ⟨(hR _ _).trans (Sum.inl_injective.mem_set_image.trans
        ((hpants b).inCollar_mem _ (Sum.inr v))),
      (hL _ _).trans (Sum.inr_injective.mem_set_image.trans
        ((hpants b).inCollar_mem _ (Sum.inl v)))⟩)
    (hσ.comp (continuous_inr.comp continuous_inr))
    (hσi.comp (Sum.inr_injective.comp Sum.inr_injective)) (fun v => .inr ⟨_, rfl⟩)
    (fun b v => ⟨(hL _ _).trans (Sum.inr_injective.mem_set_image.trans
        ((hpants b).inCollar_mem _ (Sum.inr v))),
      (hR _ _).trans (Sum.inr_injective.mem_set_image.trans ((hseg _).inCollar_mem _ v))⟩)
    ?_ ?_ ?_ (fun b b' => disjoint_image_of_injective (injective_glueInl R W)
      (disjoint_image_inl_image_inr)) ?_
    (fun b b' => disjoint_image_of_injective (injective_glueInr R W)
      (disjoint_image_inl_image_inr))
    ?_ ?_ ?_) fun e ⟨he, he₀, he₁, he₂, he₃⟩ => ?_
  · rintro b b' z ⟨hz, hz'⟩
    obtain ⟨y, h, -, rfl⟩ := exists_seam_of_mem_images hz' hz
    rcases y with v | v
    exacts [⟨v, rfl⟩, absurd h.choose_spec.2 Sum.inl_ne_inr]
  · rintro b b' z ⟨hz, hz'⟩
    obtain ⟨y, h, h', rfl⟩ := exists_seam_of_mem_images hz' hz
    rcases y with v | v | v
    exacts [absurd h.choose_spec.2 Sum.inr_ne_inl, ⟨v, rfl⟩, absurd h'.choose_spec.2 Sum.inl_ne_inr]
  · rintro b b' z ⟨hz, hz'⟩
    obtain ⟨y, h, h', rfl⟩ := exists_seam_of_mem_images hz hz'
    rcases y with v | v | v
    exacts [absurd h.choose_spec.2 Sum.inr_ne_inl, absurd h'.choose_spec.2 Sum.inr_ne_inl,
      ⟨v, rfl⟩]
  · refine fun b b' => disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨y, h, h', rfl⟩ := exists_seam_of_mem_images hz hz'
    rcases y with v | v | v
    exacts [Sum.inr_ne_inl h'.choose_spec.2, Sum.inl_ne_inr h.choose_spec.2,
      Sum.inl_ne_inr h.choose_spec.2]
  · exact fun i => ⟨(hR _ _).2 ⟨_, pants_inl_mem_pantsArc hs i, rfl⟩,
      (hL _ _).2 ⟨_, (cylinder_end_mem_cylinderArc i).2, rfl⟩⟩
  · exact fun i => ⟨(hR _ _).2 ⟨_, pants_inr_mem_pantsArc hs i, rfl⟩,
      (hL _ _).2 ⟨_, pants_inl_mem_pantsArc hs i, rfl⟩⟩
  · intro i
    refine ⟨(hL _ _).2 ?_, (hR _ _).2 ⟨_, (cylinder_end_mem_cylinderArc i).1, rfl⟩⟩
    fin_cases i
    exacts [⟨_, pants_inr_mem_pantsArc hs 0, rfl⟩, ⟨_, pants_inr_mem_pantsArc hs 1, rfl⟩]
  · refine ⟨e, he.isHalved (fun b => ?_) (fun z => ?_) ?_, ?_⟩
    · refine Eq.trans ?_ (congrArg₂ (· ∪ ·)
        ((congrArg (glueL R W '' ·) (sumSet_eq _ _)).trans (image_union _ _ _))
        ((congrArg (glueR R W '' ·) (sumSet_eq _ _)).trans (image_union _ _ _))).symm
      ac_rfl
    · constructor
      · rintro ⟨⟨⟨h | ⟨y, rfl⟩, h₁'⟩, h₂'⟩, h₃'⟩
        · exact h
        · rcases y with v | v | v
          exacts [absurd ⟨v, rfl⟩ h₁', absurd ⟨v, rfl⟩ h₂', absurd ⟨v, rfl⟩ h₃']
      · intro h
        have hn : ∀ y, σ y ≠ z := fun y hy =>
          disjoint_left.1 (disjoint_endsSet_seamSet (f := R) (g := W)) h ⟨y, hy⟩
        exact ⟨⟨⟨.inl h, fun ⟨v, hv⟩ => hn _ hv⟩, fun ⟨v, hv⟩ => hn _ hv⟩, fun ⟨v, hv⟩ => hn _ hv⟩
    · refine eq_univ_of_forall fun z => ?_
      have hc := fun c => halfCircle_union.symm.subset (mem_univ (cylinderDiffeomorph circle c).2)
      have hp := fun p => (pantsHalf_union (ι := ι)).symm.subset (mem_univ p)
      rcases glue_cases R W z with ⟨p | p, rfl⟩ | ⟨p | p, rfl⟩
      exacts [(hc p).imp (fun h => .inl ⟨_, h, rfl⟩) fun h => .inl ⟨_, h, rfl⟩,
        (hp p).imp (fun h => .inl ⟨_, h, rfl⟩) fun h => .inl ⟨_, h, rfl⟩,
        (hp p).imp (fun h => .inr ⟨_, h, rfl⟩) fun h => .inr ⟨_, h, rfl⟩,
        (hc p).imp (fun h => .inr ⟨_, h, rfl⟩) fun h => .inr ⟨_, h, rfl⟩]
    · intro k
      fin_cases k
      exacts [he₀, he₁, he₂, he₃]

/-- **The source of the left mate is halved**, with the anchors on the four arcs. -/
theorem exists_isHalved_leftSource (hs : IsStandardPants V ι) :
    ∃ e : Fin 4 → Set (glue (glue (BordismB.sum (cylinder circle) (BordismB.reverse V))
        (glue (BordismB.ofDiffeo circleAssocSymm.1 circleAssocSymm.2)
          (BordismB.sum V (cylinder circle)))) (cylinder (circle.sum circle))).carrier,
      IsHalved (glue (glue (BordismB.sum (cylinder circle) (BordismB.reverse V))
        (glue (BordismB.ofDiffeo circleAssocSymm.1 circleAssocSymm.2)
          (BordismB.sum V (cylinder circle)))) (cylinder (circle.sum circle)))
        (fun b => glueSet (glueSet
          (sumSet (segmentSet (halfCircle b))
            (show Set (BordismB.reverse V).carrier from pantsHalf ι b))
          (glueSet (companionSet circleAssocSymm
              (endSum (halfCircle b) (endSum (halfCircle b) (halfCircle b))))
            (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))))
          (segmentSet (halfCircles b))) e ∧
      ∀ k, glueL _ (cylinder (circle.sum circle))
        (glueL (BordismB.sum (cylinder circle) (BordismB.reverse V))
          (glue (BordismB.ofDiffeo circleAssocSymm.1 circleAssocSymm.2)
            (BordismB.sum V (cylinder circle)))
          ((BordismB.sum (cylinder circle) (BordismB.reverse V)).outCollar
            (halfLineMk 0, leftAnchor k))) ∈ e k := by
  obtain ⟨e, he, hx⟩ := exists_isHalved_leftChain hs
  have hseg : ∀ b, IsRealSet (halfCircle b) (halfCircle b) (cylinder circle)
      (segmentSet (halfCircle b)) := fun b => isRealSet_segmentSet _
  exact exists_isHalved_source (Y := (CobBicat.of circle).sum (CobBicat.of circle))
    circleAssocSymm (BordismB.sum V (cylinder circle))
    (RM := fun b => endSum (M := circle.sum circle) (M' := circle)
      (endSum (halfCircle b) (halfCircle b)) (halfCircle b))
    (RA := halfCircles) (fun b y => by rcases y with v | v | v <;> rfl)
    (fun b => (hseg b).sum (isRealSet_reverse (isRealSet_pantsHalf hs b)))
    (fun b => (isRealSet_pantsHalf hs b).sum (hseg b)) he leftAnchor hx

end BordismPresentation.Rigidity
