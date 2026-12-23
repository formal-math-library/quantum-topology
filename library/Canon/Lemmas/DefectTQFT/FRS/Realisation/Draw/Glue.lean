/-
Networks glued from parts in discs and segments between them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# Gluing local parts along segments

A network in the slice is given by parts in small regions, each with coupons, inner ribbons and
slots at the bases of its coupons, and by segments, which join the slots.  All ribbons run upwards
through the coupons and are framed vertically.

## Main definitions

* `DefectTQFT.FRS.LocalPart X n pt vec out col`: parts with `n` slots.
* `DefectTQFT.FRS.Gluing X`: parts with segments joining their slots.
* `DefectTQFT.FRS.Gluing.network`: the glued network.

## Main results

* `DefectTQFT.FRS.Gluing.trace_network`: its points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The velocity of a curve of the slice. -/
theorem curveVelocity_slice {f : ℝ → X} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s) :
    curveVelocity (fun s => (f s, (0 : ℝ))) s =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1, 0) := by
  unfold curveVelocity
  erw [(hf.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt]
  rfl

/-- A non-zero vector of the slice and the vertical one are independent. -/
theorem linearIndependent_slice {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    LinearIndependent ℝ ![((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  have h2' : b = 0 := by simpa using h2
  refine ⟨?_, h2'⟩
  simp only [Prod.fst_add, Prod.smul_fst, h2', zero_smul, add_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_right hv

/-- The velocity `v` leaves the square `g` across its base at `x`. -/
def LeavesAt (g : ℝ × ℝ → X) (top : Bool) (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ a : ℝ, ∃ β > 0, v = a • squareDeriv g (x, level top) (1, 0) +
    (β * outward top) • squareDeriv g (x, level top) (0, 1)

/-- A slice curve which ends on a base and leaves it there is attached to it. -/
theorem LeavesAt.isAttachedAt {g : ℝ × ℝ → X} {top e : Bool} {x : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (h : LeavesAt g top x v) {f : ℝ → X}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) (level e))
    (he : f (level e) = g (x, level top)) {c : ℝ} (hc : 0 < c)
    (hv : -outward e • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) (level e) 1 :
      EuclideanSpace ℝ (Fin 2)) = c • v) :
    IsAttachedAt (fun s => (f s, (0 : ℝ))) (fun _ => (0, 1)) g e top x := by
  obtain ⟨a, β, hβ, rfl⟩ := h
  refine ⟨by simp only [he], ⟨c * a, c * β, mul_pos hc hβ, ?_⟩, rfl⟩
  rw [curveVelocity_slice (by cases e <;> simp [level]) hf]
  refine Prod.ext (hv.trans ?_) (smul_zero _)
  rw [smul_add, smul_smul, smul_smul, mul_assoc]

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable (X) in
/-- A part with `n` slots: the slot `j` lies at `pt j` on a top base (`out j`) or a bottom base,
with a ribbon of colour `col j` which leaves it in the direction `vec j`. -/
structure LocalPart (n : ℕ) (pt : Fin n → X.carrier) (vec : Fin n → EuclideanSpace ℝ (Fin 2))
    (out : Fin n → Bool) (col : Fin n → C) where
  /-- The coupons. -/
  Coupon : Type
  [fintypeCoupon : Fintype Coupon]
  /-- The inner ribbons. -/
  Inner : Type
  [fintypeInner : Fintype Inner]
  /-- Their colours. -/
  colour : Inner → C
  /-- The kinds of the coupons. -/
  kind : Coupon → CouponKind X
  /-- The squares. -/
  plaque : Coupon → ℝ × ℝ → X.carrier
  /-- The cores of the inner ribbons. -/
  core : Inner → ℝ → X.carrier
  /-- The legs at the bases. -/
  legs : Coupon → Bool → List (Inner ⊕ Fin n)
  /-- The morphisms. -/
  morph : Coupon → Arrow C
  morph_left : ∀ c, (morph c).left = tensorList ((legs c false).map (Sum.elim colour col))
  morph_right : ∀ c, (morph c).right = tensorList ((legs c true).map (Sum.elim colour col))
  plaque_smooth : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (plaque c) unitSquare
  plaque_interior : ∀ c, ∀ q ∈ unitSquare, plaque c q ∈ (𝓡∂ 2).interior X.carrier
  plaque_positive : ∀ c, ∀ q ∈ unitSquare, IsPositivePair X.orientation
    (plaque c q) (squareDeriv (plaque c) q (1, 0)) (squareDeriv (plaque c) q (0, 1))
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    plaque c q = plaque c' q' → c = c' ∧ q = q'
  core_smooth : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (core r) (Icc 0 1)
  core_regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (core r) (Icc 0 1) s 1 ≠ 0
  core_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    core r s = core r' s' → r = r' ∧ s = s'
  core_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, core r s = plaque c q →
    ∃ top, Sum.inl r ∈ legs c top ∧ s = level (!top) ∧ q.2 = level top
  core_slot : ∀ r j, ∀ s ∈ Icc (0 : ℝ) 1, core r s ≠ pt j
  legs_nodup : ∀ c top, (legs c top).Nodup
  legs_unique : ∀ c c' top x, x ∈ legs c top → x ∈ legs c' top → c = c'
  legs_out : ∀ c top j, Sum.inr j ∈ legs c top → top = out j
  slot_leg : ∀ j, ∃ c, Sum.inr j ∈ legs c (out j)
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun l x => Sum.elim
      (fun r => IsAttachedAt (fun s => (core r s, (0 : ℝ))) (fun _ => (0, 1)) (plaque c) (!top)
        top x)
      (fun j => pt j = plaque c (x, level top) ∧ LeavesAt (plaque c) top x (vec j)) l)
      (legs c top) xs

instance LocalPart.instFintypeCoupon {n : ℕ} {pt : Fin n → X.carrier}
    {vec : Fin n → EuclideanSpace ℝ (Fin 2)} {out : Fin n → Bool} {col : Fin n → C}
    (L : LocalPart X n pt vec out col) : Fintype L.Coupon :=
  L.fintypeCoupon

instance LocalPart.instFintypeInner {n : ℕ} {pt : Fin n → X.carrier}
    {vec : Fin n → EuclideanSpace ℝ (Fin 2)} {out : Fin n → Bool} {col : Fin n → C}
    (L : LocalPart X n pt vec out col) : Fintype L.Inner :=
  L.fintypeInner

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col)

/-- The points of a part. -/
def image : Set X.carrier :=
  (⋃ c, L.plaque c '' unitSquare) ∪ ⋃ r, L.core r '' Icc 0 1

theorem plaque_mem_image (c : L.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    L.plaque c q ∈ L.image :=
  Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)

theorem core_mem_image (r : L.Inner) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : L.core r s ∈ L.image :=
  Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- A slot lies on the base of its coupon. -/
theorem exists_pt_eq (j : Fin n) : ∃ c, Sum.inr j ∈ L.legs c (out j) ∧
    ∃ x ∈ Ioo (0 : ℝ) 1, pt j = L.plaque c (x, level (out j)) := by
  obtain ⟨c, hc⟩ := L.slot_leg j
  obtain ⟨xs, -, hxs, hf⟩ := L.legs_attached c (out j)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hc
  rw [List.forall₂_iff_get] at hf
  have hi' : i < xs.length := hf.1 ▸ hi
  have := hf.2 i hi hi'
  simp only [List.get_eq_getElem, he, Sum.elim_inr] at this
  exact ⟨c, hc, xs[i], hxs _ (List.getElem_mem hi'), this.1⟩

theorem pt_mem_image (j : Fin n) : pt j ∈ L.image := by
  obtain ⟨c, -, x, hx, he⟩ := L.exists_pt_eq j
  rw [he]
  refine L.plaque_mem_image c ⟨Ioo_subset_Icc_self hx, ?_⟩
  cases out j <;> simp [level]

end LocalPart

variable (X) in
/-- Parts with segments which join their slots.  A segment begins at a slot on a top base and
ends at one on a bottom base. -/
structure Gluing where
  /-- The places of the parts. -/
  Place : Type
  [fintypePlace : Fintype Place]
  /-- The numbers of slots. -/
  size : Place → ℕ
  /-- The places of the slots. -/
  pt : ∀ i, Fin (size i) → X.carrier
  /-- The directions at the slots. -/
  vec : ∀ i, Fin (size i) → EuclideanSpace ℝ (Fin 2)
  /-- The slots on top bases. -/
  out : ∀ i, Fin (size i) → Bool
  /-- The colours at the slots. -/
  col : ∀ i, Fin (size i) → C
  /-- The parts. -/
  part : ∀ i, LocalPart X (size i) (pt i) (vec i) (out i) (col i)
  /-- The segments. -/
  Seg : Type
  [fintypeSeg : Fintype Seg]
  /-- Their cores. -/
  seg : Seg → ℝ → X.carrier
  /-- Their colours. -/
  segColour : Seg → C
  /-- The segment at a slot. -/
  slot : ∀ i, Fin (size i) → Seg
  slot_unique : ∀ i i' j j', slot i j = slot i' j' → out i j = out i' j' →
    (⟨i, j⟩ : Σ i, Fin (size i)) = ⟨i', j'⟩
  slot_point : ∀ i j, seg (slot i j) (level (!out i j)) = pt i j
  slot_velocity : ∀ i j, ∃ c > (0 : ℝ), -outward (!out i j) •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg (slot i j)) (Icc 0 1) (level (!out i j)) 1 :
      EuclideanSpace ℝ (Fin 2)) = c • vec i j
  slot_colour : ∀ i j, segColour (slot i j) = col i j
  seg_smooth : ∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (seg σ) (Icc 0 1)
  seg_regular : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (seg σ) (Icc 0 1) s 1 ≠ 0
  seg_injective : ∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    seg σ s = seg σ' s' → σ = σ' ∧ s = s'
  apart : ∀ i i', i ≠ i' → Disjoint (part i).image (part i').image
  seg_part : ∀ i σ, ∀ s ∈ Icc (0 : ℝ) 1, seg σ s ∈ (part i).image →
    ∃ j, slot i j = σ ∧ s = level (!out i j)

instance Gluing.instFintypePlace (W : Gluing X) : Fintype W.Place :=
  W.fintypePlace

instance Gluing.instFintypeSeg (W : Gluing X) : Fintype W.Seg :=
  W.fintypeSeg

namespace Gluing

variable (W : Gluing X)

/-- The coupons of all parts. -/
abbrev Coupon : Type := Σ i, (W.part i).Coupon

/-- The inner ribbons and the segments. -/
abbrev Ribbon : Type := (Σ i, (W.part i).Inner) ⊕ W.Seg

/-- The number of a coupon. -/
def couponEquiv : W.Coupon ≃ Fin (Fintype.card W.Coupon) := Fintype.equivFin _

/-- The number of a ribbon. -/
def ribbonEquiv : W.Ribbon ≃ Fin (Fintype.card W.Ribbon) := Fintype.equivFin _

/-- The colour of a ribbon. -/
def colour : W.Ribbon → C := Sum.elim (fun r => (W.part r.1).colour r.2) W.segColour

/-- The core of a ribbon. -/
def core : W.Ribbon → ℝ → X.carrier := Sum.elim (fun r => (W.part r.1).core r.2) W.seg

/-- The ribbon at a leg of a part. -/
def leg (i : W.Place) : (W.part i).Inner ⊕ Fin (W.size i) → W.Ribbon :=
  Sum.elim (fun r => .inl ⟨i, r⟩) fun j => .inr (W.slot i j)

theorem colour_leg (i : W.Place) (l : (W.part i).Inner ⊕ Fin (W.size i)) :
    W.colour (W.leg i l) = Sum.elim (W.part i).colour (W.col i) l := by
  cases l with
  | inl r => rfl
  | inr j => exact W.slot_colour i j

theorem leg_injOn {i i' : W.Place} {c : (W.part i).Coupon} {c' : (W.part i').Coupon} {top : Bool}
    {l : (W.part i).Inner ⊕ Fin (W.size i)} {l' : (W.part i').Inner ⊕ Fin (W.size i')}
    (hl : l ∈ (W.part i).legs c top) (hl' : l' ∈ (W.part i').legs c' top)
    (h : W.leg i l = W.leg i' l') :
    (⟨i, l⟩ : Σ i, (W.part i).Inner ⊕ Fin (W.size i)) = ⟨i', l'⟩ := by
  rcases l with r | j <;> rcases l' with r' | j' <;> simp only [leg, Sum.elim_inl, Sum.elim_inr,
    reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    rw [eq_of_heq h]
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (W.slot_unique i i' j j' h
      (((W.part i).legs_out c top j hl).symm.trans ((W.part i').legs_out c' top j' hl')))
    rw [eq_of_heq h]

/-- The ribbon graph of a gluing. -/
def graph : RibbonGraphB where
  ribbons := Fintype.card W.Ribbon
  coupons := Fintype.card W.Coupon
  dir _ := true
  annular _ := false
  legs c top := ((W.part (W.couponEquiv.symm c).1).legs (W.couponEquiv.symm c).2 top).map
    fun l => (W.ribbonEquiv (W.leg _ l), !top)
  legs_nodup c top := by
    refine ((W.part _).legs_nodup _ top).map_on fun l hl l' hl' h => ?_
    simpa using W.leg_injOn hl hl' (W.ribbonEquiv.injective (Prod.mk.inj h).1)
  legs_disjoint c top c' top' hne z hz hz' := by
    obtain ⟨⟨i, c⟩, rfl⟩ := W.couponEquiv.surjective c
    obtain ⟨⟨i', c'⟩, rfl⟩ := W.couponEquiv.surjective c'
    rw [Equiv.symm_apply_apply] at hz hz'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
    obtain ⟨l', hl', he⟩ := List.mem_map.1 hz'
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain rfl : top' = top := by simpa using h2
    obtain ⟨rfl, hll⟩ := Sigma.mk.inj_iff.1 (W.leg_injOn hl' hl (W.ribbonEquiv.injective h1))
    rw [eq_of_heq hll] at hl'
    rw [(W.part i').legs_unique c c' top' l hl hl'] at hne
    exact hne rfl
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

theorem graph_legs (i : W.Place) (c : (W.part i).Coupon) (top : Bool) :
    W.graph.legs (W.couponEquiv ⟨i, c⟩) top =
      ((W.part i).legs c top).map fun l => (W.ribbonEquiv (W.leg i l), !top) := by
  show List.map _ _ = _
  rw [Equiv.symm_apply_apply]

/-- The colours of a base. -/
theorem baseColour_eq (c : Fin W.graph.coupons) (top : Bool) :
    W.graph.baseColour (fun r => W.colour (W.ribbonEquiv.symm r)) c top =
      tensorList (((W.part (W.couponEquiv.symm c).1).legs (W.couponEquiv.symm c).2 top).map
        (Sum.elim (W.part _).colour (W.col _))) := by
  refine congrArg tensorList ?_
  show ((List.map _ _).map _) = _
  refine List.map_map.trans (List.map_congr_left fun l _ => ?_)
  simp only [Function.comp_apply, legColour, upward, graph, Equiv.symm_apply_apply]
  rw [← W.colour_leg]
  cases top <;> simp

theorem plaque_couponEquiv_symm (i : W.Place) (c : (W.part i).Coupon) :
    (W.part (W.couponEquiv.symm (W.couponEquiv ⟨i, c⟩)).1).plaque
      (W.couponEquiv.symm (W.couponEquiv ⟨i, c⟩)).2 = (W.part i).plaque c := by
  rw [Equiv.symm_apply_apply]

/-- The glued network. -/
def network : Network X where
  graph := W.graph
  colouring :=
    { ribbon := fun r => W.colour (W.ribbonEquiv.symm r)
      coupon := fun c =>
        eqToHom ((W.baseColour_eq c false).trans ((W.part _).morph_left _).symm) ≫
          ((W.part (W.couponEquiv.symm c).1).morph (W.couponEquiv.symm c).2).hom ≫
          eqToHom (((W.part _).morph_right _).trans (W.baseColour_eq c true).symm) }
  kind c := (W.part (W.couponEquiv.symm c).1).kind (W.couponEquiv.symm c).2
  strand r s := (W.core (W.ribbonEquiv.symm r) s, 0)
  framing _ _ := (0, 1)
  plaque c := (W.part (W.couponEquiv.symm c).1).plaque (W.couponEquiv.symm c).2
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := by
    refine ContMDiffOn.prodMk ?_ contMDiffOn_const
    cases W.ribbonEquiv.symm r with
    | inl r => exact (W.part r.1).core_smooth r.2
    | inr σ => exact W.seg_smooth σ
  framing_continuousOn r := by
    have hc : ContinuousOn (W.core (W.ribbonEquiv.symm r)) (Icc 0 1) := by
      cases W.ribbonEquiv.symm r with
      | inl r => exact ((W.part r.1).core_smooth r.2).continuousOn
      | inr σ => exact (W.seg_smooth σ).continuousOn
    have h1 : ContinuousOn (fun s : ℝ => (⟨W.core (W.ribbonEquiv.symm r) s, 0⟩ :
        TangentBundle (𝓡∂ 2) X.carrier)) (Icc 0 1) :=
      (Bundle.contMDiff_zeroSection ℝ (fun x : X.carrier => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn hc
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
      (h1.prodMk (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  framing_independent r s hs := by
    generalize W.ribbonEquiv.symm r = i
    have hv : ∀ f : ℝ → X.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) →
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 ≠ 0 → LinearIndependent ℝ
          ![curveVelocity (fun s => (f s, (0 : ℝ))) s,
            ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] := by
      intro f hf hne
      rw [curveVelocity_slice hs ((hf s hs).mdifferentiableWithinAt (by simp))]
      exact linearIndependent_slice hne
    cases i with
    | inl r => exact hv _ ((W.part r.1).core_smooth r.2) ((W.part r.1).core_regular r.2 s hs)
    | inr σ => exact hv _ (W.seg_smooth σ) (W.seg_regular σ s hs)
  plaque_contMDiffOn c := (W.part _).plaque_smooth _
  plaque_interior c := (W.part _).plaque_interior _
  plaque_positive c := (W.part _).plaque_positive _
  plaque_injective c c' q hq q' hq' h := by
    obtain ⟨⟨i, a⟩, rfl⟩ := W.couponEquiv.surjective c
    obtain ⟨⟨i', a'⟩, rfl⟩ := W.couponEquiv.surjective c'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    obtain rfl : i = i' := by
      by_contra hne
      exact (W.apart i i' hne).notMem_of_mem_left ((W.part i).plaque_mem_image a hq)
        (h ▸ (W.part i').plaque_mem_image a' hq')
    obtain ⟨rfl, h2⟩ := (W.part i).plaque_injective a a' q hq q' hq' h
    exact ⟨rfl, h2⟩
  strand_injective r r' s hs s' hs' h := by
    obtain ⟨i, rfl⟩ := W.ribbonEquiv.surjective r
    obtain ⟨i', rfl⟩ := W.ribbonEquiv.surjective r'
    simp only [Prod.mk.injEq, and_true, Equiv.symm_apply_apply] at h
    rcases i with ⟨i, a⟩ | σ <;> rcases i' with ⟨i', a'⟩ | σ' <;>
      simp only [core, Sum.elim_inl, Sum.elim_inr] at h
    · obtain rfl : i = i' := by
        by_contra hne
        exact (W.apart i i' hne).notMem_of_mem_left ((W.part i).core_mem_image a hs)
          (h ▸ (W.part i').core_mem_image a' hs')
      obtain ⟨rfl, h2⟩ := (W.part i).core_injective a a' s hs s' hs' h
      exact ⟨rfl, h2⟩
    · obtain ⟨j, rfl, rfl⟩ := W.seg_part i σ' s' hs' (h ▸ (W.part i).core_mem_image a hs)
      exact absurd (h.trans (W.slot_point i j)) ((W.part i).core_slot a j s hs)
    · obtain ⟨j, rfl, rfl⟩ := W.seg_part i' σ s hs (h ▸ (W.part i').core_mem_image a' hs')
      exact absurd (h.symm.trans (W.slot_point i' j)) ((W.part i').core_slot a' j s' hs')
    · obtain ⟨rfl, h2⟩ := W.seg_injective σ σ' s hs s' hs' h
      exact ⟨rfl, h2⟩
  strand_plaque r c s hs q hq h := by
    obtain ⟨i, rfl⟩ := W.ribbonEquiv.surjective r
    obtain ⟨⟨i', c⟩, rfl⟩ := W.couponEquiv.surjective c
    simp only [Prod.mk.injEq, and_true, Equiv.symm_apply_apply] at h
    rw [W.plaque_couponEquiv_symm] at h
    rw [show W.graph.legs (W.couponEquiv ⟨i', c⟩) = fun top =>
      ((W.part i').legs c top).map fun l => (W.ribbonEquiv (W.leg i' l), !top) from
        funext fun top => W.graph_legs i' c top]
    rcases i with ⟨i, a⟩ | σ <;> simp only [core, Sum.elim_inl, Sum.elim_inr] at h
    · obtain rfl : i = i' := by
        by_contra hne
        exact (W.apart i i' hne).notMem_of_mem_left ((W.part i).core_mem_image a hs)
          (h ▸ (W.part i').plaque_mem_image c hq)
      obtain ⟨top, ht, hse, hq2⟩ := (W.part i).core_plaque a c s hs q hq h
      exact ⟨!top, top, List.mem_map.2 ⟨.inl a, ht, rfl⟩, hse, hq2⟩
    · obtain ⟨j, rfl, rfl⟩ := W.seg_part i' σ s hs (h ▸ (W.part i').plaque_mem_image c hq)
      obtain ⟨c₀, hc₀, x, hx, he⟩ := (W.part i').exists_pt_eq j
      obtain ⟨rfl, hq'⟩ := (W.part i').plaque_injective c₀ c _
        ⟨Ioo_subset_Icc_self hx, by cases W.out i' j <;> simp [level]⟩ q hq
        (he.symm.trans ((W.slot_point i' j).symm.trans h))
      exact ⟨_, W.out i' j, List.mem_map.2 ⟨.inr j, hc₀, rfl⟩, rfl, by rw [← hq']⟩
  legs_attached c top := by
    obtain ⟨⟨i, c⟩, rfl⟩ := W.couponEquiv.surjective c
    obtain ⟨xs, h1, h2, h3⟩ := (W.part i).legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [W.graph_legs]
    refine List.forall₂_map_left_iff.2 ?_
    rw [W.plaque_couponEquiv_symm]
    rw [List.forall₂_iff_get] at h3 ⊢
    refine ⟨h3.1, fun m hm hm' => ?_⟩
    have hl := List.get_mem ((W.part i).legs c top) ⟨m, hm⟩
    have hx := h3.2 m hm hm'
    revert hl hx
    generalize ((W.part i).legs c top).get ⟨m, hm⟩ = l
    generalize xs.get ⟨m, hm'⟩ = x
    rintro hl hx
    rcases l with r | j
    · simpa [core, leg] using hx
    · obtain ⟨hp, hv⟩ := hx
      obtain ⟨t, ht, htv⟩ := W.slot_velocity i j
      have htop := (W.part i).legs_out c top j hl
      subst htop
      simpa [core, leg] using hv.isAttachedAt (f := W.seg (W.slot i j)) (e := !W.out i j)
        (((W.seg_smooth _) _ (by cases W.out i j <;> simp [level])).mdifferentiableWithinAt
          (by simp)) ((W.slot_point i j).trans hp) ht htv

theorem network_plaque (i : W.Place) (c : (W.part i).Coupon) :
    W.network.plaque (W.couponEquiv ⟨i, c⟩) = (W.part i).plaque c := by
  show (W.part _).plaque _ = _
  rw [Equiv.symm_apply_apply]

theorem network_kind (i : W.Place) (c : (W.part i).Coupon) :
    W.network.kind (W.couponEquiv ⟨i, c⟩) = (W.part i).kind c := by
  show (W.part _).kind _ = _
  rw [Equiv.symm_apply_apply]

theorem network_strand (r : W.Ribbon) (s : ℝ) :
    W.network.strand (W.ribbonEquiv r) s = (W.core r s, 0) := by
  show (W.core _ s, (0 : ℝ)) = _
  rw [Equiv.symm_apply_apply]

theorem network_colour (r : W.Ribbon) :
    W.network.colouring.ribbon (W.ribbonEquiv r) = W.colour r := by
  show W.colour _ = _
  rw [Equiv.symm_apply_apply]

/-- The morphism of a coupon. -/
theorem network_coupon (i : W.Place) (c : (W.part i).Coupon) :
    Arrow.mk (W.network.colouring.coupon (W.couponEquiv ⟨i, c⟩)) = (W.part i).morph c := by
  have key : ∀ (a : W.Coupon) {Y Z : C} (h₁ : Y = ((W.part a.1).morph a.2).left)
      (h₂ : ((W.part a.1).morph a.2).right = Z),
      Arrow.mk (eqToHom h₁ ≫ ((W.part a.1).morph a.2).hom ≫ eqToHom h₂) =
        (W.part a.1).morph a.2 := by
    rintro a Y Z rfl rfl
    simp
  refine (key _ _ _).trans ?_
  rw [Equiv.symm_apply_apply]

/-- The points of a glued network are those of the parts and of the segments. -/
theorem trace_network :
    W.network.trace = (⋃ i, (W.part i).image) ∪ ⋃ σ, W.seg σ '' Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro x (hx | hx)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨⟨i, c⟩, rfl⟩ := W.couponEquiv.surjective c
      rw [network_plaque]
      exact Or.inl (mem_iUnion.2 ⟨i, (W.part i).plaque_mem_image c hq⟩)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨⟨i, a⟩ | σ, rfl⟩ := W.ribbonEquiv.surjective r <;> simp only [network_strand]
      · exact Or.inl (mem_iUnion.2 ⟨i, (W.part i).core_mem_image a hs⟩)
      · exact Or.inr (mem_iUnion.2 ⟨σ, mem_image_of_mem _ hs⟩)
  · rintro x (hx | hx)
    · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      rcases hx with hx | hx
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        exact Or.inl (mem_iUnion.2 ⟨W.couponEquiv ⟨i, c⟩, q, hq, by rw [network_plaque]⟩)
      · obtain ⟨a, s, hs, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨W.ribbonEquiv (.inl ⟨i, a⟩), s, hs,
          by simp only [network_strand]; rfl⟩)
    · obtain ⟨σ, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨W.ribbonEquiv (.inr σ), s, hs,
        by simp only [network_strand]; rfl⟩)

end Gluing

end DefectTQFT.FRS

end
