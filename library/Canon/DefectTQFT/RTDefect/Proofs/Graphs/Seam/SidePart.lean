/-
The part of a larger sheet given by a planar network of a piece of it.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue

/-!
# Parts from pieces of sheets

A planar network on one world sheet, placed in another by a map which is regular and injective on
it, is a local part there.  Chosen ribbons which end at bottom bases are left out and their ends
become the slots.

## Main definitions

* `FieldTheoryResults.RTDefect.IsPlacedPiece`: networks placed regularly.
* `FieldTheoryResults.RTDefect.pieceKind`: kinds carried along.
* `FieldTheoryResults.RTDefect.sidePart`: the part.

## Main results

* `FieldTheoryResults.RTDefect.image_sidePart`: its points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open DefectTQFT.FRS
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

/-- The planar network is placed by `φ` regularly, its squares positively inside. -/
structure IsPlacedPiece (H : Network X) (φ : X.carrier → Y.carrier) : Prop where
  /-- The ribbons lie in the slice. -/
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (H.strand r s).2 = 0
  /-- They are framed vertically. -/
  framing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, H.framing r s = (0, 1)
  /-- They run from top bases to bottom bases. -/
  upward : ∀ c top, ∀ b ∈ H.graph.legs c top, b.2 = !top
  /-- The map is injective on the network. -/
  injOn : InjOn φ H.trace
  /-- It is smooth there. -/
  smooth : ∀ x ∈ H.trace, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x
  /-- It is an immersion there. -/
  immersion : ∀ x ∈ H.trace, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x)
  /-- It carries the squares inside. -/
  interior : ∀ c, ∀ q ∈ unitSquare, φ (H.plaque c q) ∈ (𝓡∂ 2).interior Y.carrier
  /-- It keeps the orientation at the squares. -/
  positive : ∀ c, ∀ q ∈ unitSquare,
    X.orientation.PreservesAt Y.orientation φ (H.plaque c q)

variable {H : Network X} {φ : X.carrier → Y.carrier}

omit [RightRigidCategory C] in
/-- The velocity of the image of a curve. -/
theorem mfderivWithin_comp_curve {f : ℝ → X.carrier} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s)
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (f s)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (φ ∘ f) (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (f s) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1) :=
  DFunLike.congr_fun (mfderiv_comp_mfderivWithin s hφ hf
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt) (1 : ℝ)

omit [RightRigidCategory C] in
/-- The derivative of the image of a square. -/
theorem squareDeriv_comp {g : ℝ × ℝ → X.carrier} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g unitSquare q)
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (g q)) (v : ℝ × ℝ) :
    squareDeriv (φ ∘ g) q v = mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (g q) (squareDeriv g q v) :=
  DFunLike.congr_fun (mfderiv_comp_mfderivWithin q hφ hg
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q
      hq).uniqueMDiffWithinAt) v

/-- The core of a ribbon is smooth. -/
theorem contMDiffOn_fst_strand (H : Network X) (r : Fin H.graph.ribbons) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => (H.strand r s).1) (Icc 0 1) :=
  contMDiff_fst.comp_contMDiffOn (H.strand_contMDiffOn r)

/-- A base of the unit interval. -/
theorem level_mem_unit (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

namespace IsPlacedPiece

variable (h : IsPlacedPiece H φ)
include h

/-- A ribbon is its core in the slice. -/
theorem strand_eq (r : Fin H.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    H.strand r s = ((H.strand r s).1, (0 : ℝ)) :=
  Prod.ext rfl (h.slice r s hs)

/-- The velocity of a ribbon lies in the slice. -/
theorem curveVelocity_eq (r : Fin H.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (H.strand r) s =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (H.strand r u).1) (Icc 0 1) s 1, 0) := by
  rw [← curveVelocity_slice hs
    ((contMDiffOn_fst_strand H r s hs).mdifferentiableWithinAt (by simp))]
  unfold curveVelocity
  rw [mfderivWithin_congr (f₁ := H.strand r) (fun u hu => h.strand_eq r hu) (h.strand_eq r hs)]
  rfl

/-- The image of a core is smooth. -/
theorem contMDiffOn_core (r : Fin H.graph.ribbons) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => φ (H.strand r s).1) (Icc 0 1) := fun s hs =>
  (h.smooth _ (Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))).comp_contMDiffWithinAt s
    (contMDiffOn_fst_strand H r s hs)

/-- The image of a core is regular. -/
theorem core_regular (r : Fin H.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => φ (H.strand r u).1) (Icc 0 1) s 1 :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  have hmem : (H.strand r s).1 ∈ H.trace := Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)
  rw [show (fun u => φ (H.strand r u).1) = φ ∘ fun u => (H.strand r u).1 from rfl,
    mfderivWithin_comp_curve hs ((contMDiffOn_fst_strand H r s hs).mdifferentiableWithinAt
      (by simp)) ((h.smooth _ hmem).mdifferentiableAt (by simp))]
  intro h0
  have hli := H.framing_independent r s hs
  rw [h.curveVelocity_eq r hs, h.framing r s hs] at hli
  refine hli.ne_zero 0 (Prod.ext ?_ rfl)
  exact h.immersion _ hmem (h0.trans (map_zero _).symm)

/-- **An attached end stays attached in the image.** -/
theorem attached {c : Fin H.graph.coupons} {top : Bool} {b : Fin H.graph.ribbons × Bool} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (ha : IsAttachedAt (H.strand b.1) (H.framing b.1) (H.plaque c) b.2 top x) :
    φ (H.strand b.1 (level b.2)).1 = φ (H.plaque c (x, level top)) ∧
      LeavesAt (φ ∘ H.plaque c) top x
        (-outward b.2 • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => φ (H.strand b.1 u).1) (Icc 0 1)
          (level b.2) 1 : EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨hp, ⟨a, β, hβ, hv⟩, -⟩ := ha
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare := ⟨hx, level_mem_unit top⟩
  have hp1 : (H.strand b.1 (level b.2)).1 = H.plaque c (x, level top) := congrArg Prod.fst hp
  have hmem : H.plaque c (x, level top) ∈ H.trace :=
    Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
  refine ⟨congrArg φ hp1, a, β, hβ, ?_⟩
  rw [h.curveVelocity_eq b.1 (level_mem_unit b.2)] at hv
  have hv1 := congrArg Prod.fst hv
  rw [show (fun u => φ (H.strand b.1 u).1) = φ ∘ fun u => (H.strand b.1 u).1 from rfl,
    mfderivWithin_comp_curve (level_mem_unit b.2)
      ((contMDiffOn_fst_strand H b.1 _ (level_mem_unit b.2)).mdifferentiableWithinAt (by simp))
      (by rw [hp1]; exact (h.smooth _ hmem).mdifferentiableAt (by simp)),
    squareDeriv_comp hq ((H.plaque_contMDiffOn c _ hq).mdifferentiableWithinAt (by simp))
      ((h.smooth _ hmem).mdifferentiableAt (by simp)),
    squareDeriv_comp hq ((H.plaque_contMDiffOn c _ hq).mdifferentiableWithinAt (by simp))
      ((h.smooth _ hmem).mdifferentiableAt (by simp))]
  have key : ∀ (p p' : X.carrier) (w : EuclideanSpace ℝ (Fin 2)), p = p' →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p w : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p' w := by
    rintro p _ w rfl
    rfl
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => -outward b.2 • w)
    (key _ _ _ hp1)).trans ?_
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (H.plaque c (x, level top))
  exact ((L.map_smul _ _).symm.trans (congrArg L hv1)).trans
    ((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _)))

end IsPlacedPiece

/-- The direction at the end of a chosen ribbon. -/
def slotVec (H : Network X) (φ : X.carrier → Y.carrier) (r : Fin H.graph.ribbons) :
    EuclideanSpace ℝ (Fin 2) :=
  -outward true • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => φ (H.strand r u).1) (Icc 0 1)
    (level true) 1 : EuclideanSpace ℝ (Fin 2))

open Classical in
/-- The name of a ribbon in the part: a slot or an inner ribbon. -/
def sideLeg {n : ℕ} (e : Fin n → Fin H.graph.ribbons) (r : Fin H.graph.ribbons) :
    {r : Fin H.graph.ribbons // r ∉ range e} ⊕ Fin n :=
  if hr : r ∈ range e then .inr hr.choose else .inl ⟨r, hr⟩

/-- The ribbon of a name. -/
theorem sideLeg_spec {n : ℕ} (e : Fin n → Fin H.graph.ribbons) (r : Fin H.graph.ribbons) :
    Sum.elim Subtype.val e (sideLeg e r) = r := by
  unfold sideLeg
  split_ifs with hr
  exacts [hr.choose_spec, rfl]

/-- A name stands for one ribbon. -/
theorem sideLeg_eq_iff {n : ℕ} {e : Fin n → Fin H.graph.ribbons} (he : Function.Injective e)
    (r : Fin H.graph.ribbons) (l : {r : Fin H.graph.ribbons // r ∉ range e} ⊕ Fin n) :
    sideLeg e r = l ↔ r = Sum.elim Subtype.val e l := by
  constructor
  · rintro rfl
    exact (sideLeg_spec e r).symm
  · rintro rfl
    rcases l with ⟨r, hr⟩ | j
    · exact dif_neg hr
    · exact (dif_pos (mem_range_self j)).trans
        (congrArg Sum.inr (he (mem_range_self j).choose_spec))

/-- The legs at a base have the colours of their names. -/
theorem IsPlacedPiece.baseColour_eq (h : IsPlacedPiece H φ) {n : ℕ}
    (e : Fin n → Fin H.graph.ribbons) (c : Fin H.graph.coupons) (top : Bool) :
    H.graph.baseColour H.colouring.ribbon c top =
      tensorList (((H.graph.legs c top).map fun b => sideLeg e b.1).map
        (Sum.elim (fun r => H.colouring.ribbon r.1) fun j => H.colouring.ribbon (e j))) := by
  refine congrArg tensorList ((List.map_congr_left fun b hb => ?_).trans List.map_map.symm)
  have hb2 := h.upward c top b hb
  have hup : H.graph.upward b (!top) = true := by
    simp [RibbonGraphB.upward, hb2, H.dir_eq]
  rw [legColour, if_pos hup, Function.comp_apply]
  refine (congrArg H.colouring.ribbon (sideLeg_spec e b.1).symm).trans ?_
  generalize sideLeg e b.1 = l
  cases l <;> rfl

/-- **The part of a placed piece**, the chosen ribbons `e` left out with their ends as slots. -/
def sidePart (h : IsPlacedPiece H φ) (κ : Fin H.graph.coupons → CouponKind Y) {n : ℕ}
    (e : Fin n → Fin H.graph.ribbons) (he : Function.Injective e)
    (hend : ∀ j, ∃ c, (e j, true) ∈ H.graph.legs c false)
    (hstart : ∀ j c, (e j, false) ∉ H.graph.legs c true) :
    LocalPart Y n (fun j => φ (H.strand (e j) (level true)).1)
      (fun j => slotVec H φ (e j)) (fun _ => false) (fun j => H.colouring.ribbon (e j)) where
  Coupon := Fin H.graph.coupons
  Inner := {r : Fin H.graph.ribbons // r ∉ range e}
  fintypeInner := Fintype.ofFinite _
  colour r := H.colouring.ribbon r.1
  kind := κ
  plaque c := φ ∘ H.plaque c
  core r s := φ (H.strand r.1 s).1
  legs c top := (H.graph.legs c top).map fun b : Fin H.graph.ribbons × Bool => sideLeg e b.1
  morph c := Arrow.mk (H.colouring.coupon c)
  morph_left c := h.baseColour_eq e c false
  morph_right c := h.baseColour_eq e c true
  plaque_smooth c q hq := (h.smooth _ (Or.inl (mem_iUnion.2
    ⟨c, mem_image_of_mem _ hq⟩))).comp_contMDiffWithinAt q (H.plaque_contMDiffOn c q hq)
  plaque_interior := h.interior
  plaque_positive c q hq := by
    have hg := (H.plaque_contMDiffOn c q hq).mdifferentiableWithinAt (by simp)
    have hφ := (h.smooth _ (Or.inl (mem_iUnion.2
      ⟨c, mem_image_of_mem _ hq⟩))).mdifferentiableAt (by simp)
    rw [squareDeriv_comp hq hg hφ, squareDeriv_comp hq hg hφ]
    exact (isPositivePair_mfderiv_iff (h.positive c q hq)).2 (H.plaque_positive c q hq)
  plaque_injective c c' q hq q' hq' heq := H.plaque_injective c c' q hq q' hq'
    (h.injOn (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
      (Or.inl (mem_iUnion.2 ⟨c', mem_image_of_mem _ hq'⟩)) heq)
  core_smooth r := h.contMDiffOn_core r.1
  core_regular r s hs := h.core_regular r.1 hs
  core_injective r r' s hs s' hs' heq := by
    have h1 := h.injOn (Or.inr (mem_iUnion.2 ⟨r.1, mem_image_of_mem _ hs⟩))
      (Or.inr (mem_iUnion.2 ⟨r'.1, mem_image_of_mem _ hs'⟩)) heq
    obtain ⟨h2, h3⟩ := H.strand_injective r.1 r'.1 s hs s' hs'
      (Prod.ext h1 ((h.slice _ s hs).trans (h.slice _ s' hs').symm))
    exact ⟨Subtype.ext h2, h3⟩
  core_plaque r c s hs q hq heq := by
    have h1 := h.injOn (Or.inr (mem_iUnion.2 ⟨r.1, mem_image_of_mem _ hs⟩))
      (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)) heq
    obtain ⟨e', top, hmem, hlev, hq2⟩ :=
      H.strand_plaque r.1 c s hs q hq (Prod.ext h1 (h.slice _ s hs))
    refine ⟨top, List.mem_map.2 ⟨_, hmem, (sideLeg_eq_iff he _ (.inl r)).2 rfl⟩, ?_, hq2⟩
    rw [hlev, show e' = !top from h.upward c top _ hmem]
  core_slot r j s hs heq := by
    have h1 := h.injOn (Or.inr (mem_iUnion.2 ⟨r.1, mem_image_of_mem _ hs⟩))
      (Or.inr (mem_iUnion.2 ⟨e j, mem_image_of_mem _ (level_mem_unit true)⟩)) heq
    exact r.2 ⟨j, (H.strand_injective r.1 (e j) s hs _ (level_mem_unit true)
      (Prod.ext h1 ((h.slice _ s hs).trans (h.slice _ _ (level_mem_unit true)).symm))).1.symm⟩
  legs_nodup c top := (H.graph.legs_nodup c top).map_on fun b hb b' hb' heq => by
    have h1 := (sideLeg_spec e b.1).symm.trans ((congrArg _ heq).trans (sideLeg_spec e b'.1))
    exact Prod.ext h1 ((h.upward c top b hb).trans (h.upward c top b' hb').symm)
  legs_unique c c' top x hx hx' := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', hb', heq⟩ := List.mem_map.1 hx'
    have h1 := (sideLeg_spec e b'.1).symm.trans ((congrArg _ heq).trans (sideLeg_spec e b.1))
    obtain rfl : b' = b := Prod.ext h1 ((h.upward c' top b' hb').trans (h.upward c top b hb).symm)
    by_contra hne
    exact H.graph.legs_disjoint c top c' top (fun e' => hne (congrArg Prod.fst e')) hb hb'
  legs_out c top j hj := by
    obtain ⟨⟨r, e'⟩, hb, heq⟩ := List.mem_map.1 hj
    obtain rfl : r = e j := (sideLeg_eq_iff he r (.inr j)).1 heq
    cases top
    · rfl
    · obtain rfl : e' = false := h.upward c true _ hb
      exact absurd hb (hstart j c)
  slot_leg j := by
    obtain ⟨c, hc⟩ := hend j
    exact ⟨c, List.mem_map.2 ⟨_, hc, (sideLeg_eq_iff he _ (.inr j)).2 rfl⟩⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := H.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    obtain ⟨hb, hx⟩ := List.of_mem_zip hbx
    have hb2 := h.upward c top b hb
    obtain ⟨hpt, hleave⟩ := h.attached (Ioo_subset_Icc_self (h2 x hx)) (h3.2 hbx)
    obtain ⟨r, e'⟩ := b
    obtain rfl : e' = !top := hb2
    have hspec := sideLeg_spec e r
    cases hl : sideLeg e r with
    | inl r' =>
      rw [hl] at hspec
      obtain rfl : r'.1 = r := hspec
      exact LeavesAt.isAttachedAt hleave (f := fun s => φ (H.strand r'.1 s).1)
        (((h.contMDiffOn_core r'.1) _ (level_mem_unit _)).mdifferentiableWithinAt (by simp))
        hpt one_pos (one_smul ℝ _).symm
    | inr j =>
      rw [hl] at hspec
      obtain rfl : e j = r := hspec
      cases top
      · exact ⟨hpt, hleave⟩
      · exact absurd hb (hstart j c)

/-- **The points of the part** are the images of the squares and of the other ribbons. -/
theorem image_sidePart (h : IsPlacedPiece H φ) (κ : Fin H.graph.coupons → CouponKind Y) {n : ℕ}
    (e : Fin n → Fin H.graph.ribbons) (he : Function.Injective e)
    (hend : ∀ j, ∃ c, (e j, true) ∈ H.graph.legs c false)
    (hstart : ∀ j c, (e j, false) ∉ H.graph.legs c true) :
    (sidePart h κ e he hend hstart).image = φ '' ((⋃ c, H.plaque c '' unitSquare) ∪
      ⋃ r ∈ (range e)ᶜ, (fun s => (H.strand r s).1) '' Icc 0 1) := by
  simp only [LocalPart.image, sidePart, image_union, image_iUnion, image_image, iUnion_subtype]
  rfl

end FieldTheoryResults.RTDefect
