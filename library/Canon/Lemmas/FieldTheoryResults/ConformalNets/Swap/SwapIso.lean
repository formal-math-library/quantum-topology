/-
The swap of the left and right identity sectors of an identity defect.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Swap.SwapMoves

/-!
# The swap

For fixed choices every net has one element of the left part that carries the flip followed by the
two conversions. It intertwines the right collapse with the left one, so between the twists it is
an isomorphism from the left to the right identity sector of the identity defect. Being built from
implementations of commutators it is natural and respects tensor products.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.IsSwapElement`: the element.
* `FieldTheoryResults.ConformalNets.Choices.IsSwapMap`: the swap.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.existsUnique_swapElement`: there is one element.
* `FieldTheoryResults.ConformalNets.Choices.IsSwapElement.map`,
  `FieldTheoryResults.ConformalNets.Choices.IsSwapElement.tensor`: it is natural and respects tensor products.
* `FieldTheoryResults.ConformalNets.Choices.exists_swapIso`: the swap exists.
* `FieldTheoryResults.ConformalNets.Choices.IsSwapMap.natural`: it is natural.
-/

open CategoryTheory Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- Elements of two commuting ranges multiply componentwise. -/
theorem star_mul_mul_of_commute {M N T F G : Type*} [Monoid M] [StarMul M] [Monoid N] [StarMul N]
    [Monoid T] [StarMul T] [FunLike F M T] [MulHomClass F M T] [StarHomClass F M T]
    [FunLike G N T] [MulHomClass G N T] [StarHomClass G N T] {f : F} {g : G}
    (h : ∀ x y, Commute (f x) (g y)) (a₁ a₂ a₃ : M) (b₁ b₂ b₃ : N) :
    star (f a₁ * g b₁) * (f a₂ * g b₂) * (f a₃ * g b₃) =
      f (star a₁ * a₂ * a₃) * g (star b₁ * b₂ * b₃) := by
  rw [star_mul, ← map_star f, ← map_star g, map_mul, map_mul, map_mul, map_mul,
    (h (star a₁) (star b₁)).symm.eq, (h a₂ (star b₁)).symm.mul_mul_mul_comm,
    ((h a₃ (star b₁)).mul_right (h a₃ b₂)).symm.mul_mul_mul_comm]

namespace Choices

variable (C : Choices) {A A' : FiniteNet}

/-- The upper end of the interval of the swap: half the greater of the ends of the conversion and
of the shifted gap. -/
def swapEnd : ℝ := max C.leftConversion.K.hi (-C.gap.margin) / 2

/-- It lies above both ends, and below `0`. -/
theorem swapEnd_bounds : C.leftConversion.K.hi < C.swapEnd ∧ -C.gap.margin < C.swapEnd ∧
    C.swapEnd < 0 ∧ -(1 / 3) < C.swapEnd := by
  have h₀ : max C.leftConversion.K.hi (-C.gap.margin) < 0 :=
    max_lt C.leftConversion.hi_lt_zero (neg_neg_of_pos C.gap.margin_pos)
  have h₁ := le_max_left C.leftConversion.K.hi (-C.gap.margin)
  have h₂ := le_max_right C.leftConversion.K.hi (-C.gap.margin)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold swapEnd <;>
    linarith [C.gap.margin_lt, C.gap.margin_pos]

/-- The interval on which the element of the swap is defined. -/
def swapInterval : Interval :=
  ⟨-1, C.swapEnd, by linarith [C.swapEnd_bounds.2.2.2]⟩

/-- The shifted gap lies in the interval of the swap. -/
theorem gap_hi_lt : C.gap.gap.hi + -(1 / 3) < C.swapInterval.hi := by
  show C.gap.gap.hi + -(1 / 3) < C.swapEnd
  linarith [C.gap.gap_hi, C.swapEnd_bounds.2.1]

/-- **The element of the swap**: on the interval of the swap its collapse is the product `A₂⋆ A u`
of the moved conversion backwards, the conversion and the flip, in this order. The flip acts first
and the moved conversion backwards last. -/
def IsSwapElement (A : FiniteNet) (s : (A.net.alg standard.leftPart.oriented).Elements) : Prop :=
  ∃ u, IsCommutatorImplementer A.net C.gap.first C.gap.second u ∧
    ∀ (eA₂ eA : Interval.Emb C.leftConversion.K C.swapInterval)
      (eU : Interval.Emb C.gap.gap C.swapInterval)
      (eS : Interval.Emb standard.leftPart.oriented C.swapInterval),
      (∀ t, (eA₂ t : ℝ) = C.leftConversion.collapse ((t : ℝ) - 2 / 3)) →
      (∀ t, (eA t : ℝ) = t) → (∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) →
      (∀ t, (eS t : ℝ) = C.leftConversion.collapse ((t : ℝ) - 2 / 3)) →
      A.net.map eS s = star (A.net.map eA₂ (C.leftImplementer A)) *
        A.net.map eA (C.leftImplementer A) * A.net.map eU u

/-- The four embeddings into the interval of the swap. -/
theorem exists_swapEmbs :
    ∃ (eA₂ eA : Interval.Emb C.leftConversion.K C.swapInterval)
      (eU : Interval.Emb C.gap.gap C.swapInterval)
      (eS : Interval.Emb standard.leftPart.oriented C.swapInterval),
      (∀ t, (eA₂ t : ℝ) = C.leftConversion.collapse ((t : ℝ) - 2 / 3)) ∧
      (∀ t, (eA t : ℝ) = t) ∧ (∀ t, (eU t : ℝ) = (t : ℝ) - 1 / 3) ∧
      ∀ t, (eS t : ℝ) = C.leftConversion.collapse ((t : ℝ) - 2 / 3) := by
  obtain ⟨hc, η, hη, hlo, -⟩ := C.leftConversion.isGapCollapse_collapse
  obtain ⟨b₁, b₂, b₃, b₄⟩ := C.swapEnd_bounds
  have hK := C.leftConversion.neg_one_lt
  have hK' := C.leftConversion.hi_lt_zero
  have hid := C.leftConversion.collapse_id
  let φ : ℝ → ℝ := fun t => C.leftConversion.collapse (t - 2 / 3)
  have hφ : ContDiff ℝ _ φ := hc.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd : ∀ t, deriv φ t ≠ 0 := fun t => by
    show deriv (fun t => C.leftConversion.collapse (t - 2 / 3)) t ≠ 0
    rw [deriv_comp_sub_const]
    exact (hc.deriv_pos _).ne'
  have hmem : ∀ t : ℝ, -1 ≤ t → t ≤ 1 / 3 → φ t ∈ C.swapInterval.carrier := fun t h₁ h₂ => by
    have e₁ := hc.strictMono.monotone (show -1 - 2 / 3 ≤ t - 2 / 3 by linarith)
    have e₂ := hc.strictMono.monotone (show t - 2 / 3 ≤ -(1 / 3) by linarith)
    rw [hlo _ (by linarith)] at e₁
    rw [show C.leftConversion.collapse (-(1 / 3)) = -(1 / 3) from hid _ (by norm_num)] at e₂
    exact ⟨show (-1 : ℝ) ≤ φ t by show _ ≤ C.leftConversion.collapse _; linarith,
      show φ t ≤ C.swapEnd by show C.leftConversion.collapse _ ≤ _; linarith⟩
  exact ⟨Interval.Emb.ofFun φ hφ (fun t _ => hd t) fun t ht =>
      hmem t (hK.le.trans ht.1) (by linarith [ht.2]),
    Interval.Emb.incl hK.le b₁.le,
    Interval.Emb.ofFun (fun t => t - 1 / 3) (contDiff_id.sub contDiff_const)
      (fun t _ => by simp) fun t ht => ⟨show (-1 : ℝ) ≤ t - 1 / 3 by
        linarith [ht.1, C.gap.gap_lo, C.gap.margin_pos], show t - 1 / 3 ≤ C.swapEnd by
        linarith [ht.2, C.gap.gap_hi]⟩,
    Interval.Emb.ofFun φ hφ (fun t _ => hd t) fun t ht => hmem t ht.1 ht.2,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The implementation of the left conversion implements its commutator. -/
theorem isImplementer_leftImplementer (A : FiniteNet) :
    ∃ g : Interval.Emb C.leftConversion.K C.leftConversion.K,
      IsImplementer A.net g (C.leftImplementer A) ∧
        ∀ x, (g x : ℝ) = C.leftConversion.fn x :=
  ⟨_, (C.isLeftImplementer A).isImplementer C.leftEmbs.1 C.leftEmbs.2.1, C.leftEmbs.2.2⟩

/-- **Every net has one element of the swap.** -/
theorem existsUnique_swapElement (A : FiniteNet) : ∃! s, C.IsSwapElement A s := by
  obtain ⟨u, hu⟩ := exists_isCommutatorImplementer A.isConformal C.gap.range_first
    C.gap.fixed_first C.gap.range_second C.gap.fixed_second
  obtain ⟨eA₂, eA, eU, eS, hA₂, hA, hU, hS⟩ := C.exists_swapEmbs
  obtain ⟨g, hg, hgw⟩ := C.isImplementer_leftImplementer A
  obtain ⟨hws, hwd, hwfix⟩ := C.leftConversion.fn_supported
  obtain ⟨b₁, -, b₃, b₄⟩ := C.swapEnd_bounds
  obtain ⟨s, hs⟩ := exists_swapElement (J := C.swapInterval) C.leftConversion.isGapCollapse_collapse
    C.leftConversion.collapse_id rfl b₃ b₄ b₁ C.gap_hi_lt C.leftConversion.neg_one_lt hg hws hwd
    hgw hwfix (fun y _ => rfl) hu hA₂ hA hU eS hS
  refine ⟨s, ⟨u, hu, fun eA₂' eA' eU' eS' h₁ h₂ h₃ h₄ => ?_⟩, fun s' hs' => ?_⟩
  · rw [A.net.map_congr (f := eS') (g := eS) (fun t => (h₄ t).trans (hS t).symm),
      A.net.map_congr (f := eA₂') (g := eA₂) (fun t => (h₁ t).trans (hA₂ t).symm),
      A.net.map_congr (f := eA') (g := eA) (fun t => (h₂ t).trans (hA t).symm),
      A.net.map_congr (f := eU') (g := eU) (fun t => (h₃ t).trans (hU t).symm), hs]
  · obtain ⟨u', hu', h'⟩ := hs'
    obtain rfl := hu.eq hu'
    exact A.net.map_injective eS ((h' eA₂ eA eU eS hA₂ hA hU hS).trans hs.symm)

variable {C}

/-- **The element of the swap is natural in isomorphisms of nets**, when the implementations of
the conversion correspond. -/
theorem IsSwapElement.map {s : (A.net.alg standard.leftPart.oriented).Elements}
    (h : C.IsSwapElement A s) (α : NetIso A.net A'.net) :
    C.IsSwapElement A' (α.hom standard.leftPart.oriented s) := by
  have hmap : ∀ {J I : Interval} (f : Interval.Emb J I) (x : (A.net.alg J).Elements),
      A'.net.map f (α.hom J x) = α.hom I (A.net.map f x) := fun f x => (α.natural f x).symm
  have ha : α.hom _ (C.leftImplementer A) = C.leftImplementer A' :=
    ((C.isLeftImplementer A).map (α.bijective _).2 (α.natural _) (α.natural _)).eq
      (C.isLeftImplementer A')
  obtain ⟨u, hu, he⟩ := h
  refine ⟨α.hom _ u, hu.map (α.bijective _).2 (α.natural _) (α.natural _),
    fun eA₂ eA eU eS h₁ h₂ h₃ h₄ => ?_⟩
  rw [← ha, hmap, hmap, hmap, hmap, he eA₂ eA eU eS h₁ h₂ h₃ h₄]
  show (α.hom C.swapInterval).toStarAlgHom _ = _
  rw [map_mul, map_mul, map_star]

/-- **The element of the swap respects tensor products of nets**, when the implementations of the
conversion do. -/
theorem IsSwapElement.tensor {P : FiniteNet} (τ : Net.TensorProduct A.net A'.net P.net)
    {s : (A.net.alg standard.leftPart.oriented).Elements}
    {s' : (A'.net.alg standard.leftPart.oriented).Elements} (h : C.IsSwapElement A s)
    (h' : C.IsSwapElement A' s') (hab : C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving) :
    C.IsSwapElement P (τ.first _ s * τ.second _ s') := by
  have ha : τ.first _ (C.leftImplementer A) * τ.second _ (C.leftImplementer A') =
      C.leftImplementer P :=
    (((C.isLeftImplementer A).tensor τ hab.1 hab.2 (C.isLeftImplementer A'))).eq
      (C.isLeftImplementer P)
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨u', hu', he'⟩ := h'
  refine ⟨_, hu.tensor τ C.gap.isPreserving_first C.gap.isPreserving_second hu',
    fun eA₂ eA eU eS h₁ h₂ h₃ h₄ => ?_⟩
  have hp : ∀ {L : Interval} (e : Interval.Emb L C.swapInterval),
      ((∀ t, (e t : ℝ) = C.leftConversion.collapse ((t : ℝ) - 2 / 3)) ∨ (∀ t, (e t : ℝ) = t) ∨
        ∀ t, (e t : ℝ) = (t : ℝ) - 1 / 3) → e.IsPreserving := fun e he p q hpq => by
    have hpq' : (p : ℝ) < q := hpq
    show (e p : ℝ) < e q
    rcases he with he | he | he <;> rw [he, he]
    · exact C.leftConversion.isGapCollapse_collapse.1.strictMono (sub_lt_sub_right hpq' _)
    · exact hpq'
    · exact sub_lt_sub_right hpq' _
  let f := (τ.first C.swapInterval).toStarAlgHom
  let g := (τ.second C.swapInterval).toStarAlgHom
  have hfg : ∀ x y, Commute (f x) (g y) := τ.commute_first_second C.swapInterval
  have hsplit : ∀ {L : Interval} (e : Interval.Emb L C.swapInterval), e.IsPreserving →
      ∀ x y, P.net.map e (τ.first L x * τ.second L y) = f (A.net.map e x) * g (A'.net.map e y) :=
    fun e hep x y => (P.net.map_mul e hep _ _).trans
      (congrArg₂ (· * ·) (τ.map_first e x) (τ.map_second e y))
  refine (hsplit eS (hp eS (Or.inl h₄)) s s').trans ?_
  rw [← ha, hsplit eA₂ (hp eA₂ (Or.inl h₁)), hsplit eA (hp eA (Or.inr (Or.inl h₂))),
    hsplit eU (hp eU (Or.inr (Or.inr h₃))), he eA₂ eA eU eS h₁ h₂ h₃ h₄,
    he' eA₂ eA eU eS h₁ h₂ h₃ h₄]
  exact (star_mul_mul_of_commute hfg _ _ _ _ _ _).symm

/-- **The element of the swap intertwines the two collapses.** -/
theorem IsSwapElement.collapse {s : (A.net.alg standard.leftPart.oriented).Elements}
    (h : C.IsSwapElement A s)
    {αL αR : NormalStarAlgHom
      ((C.op.comp (Defect.identity A) (Defect.identity A)).net.alg standard).alg
      (A.net.alg standard.oriented).alg}
    (hαL : IsCollapseHom (C.op.fusion (Defect.identity A) (Defect.identity A))
      C.gap.isGapCollapse_left αL)
    (hαR : IsMirroredCollapseHom (C.op.fusion (Defect.identity A) (Defect.identity A))
      C.gap.isGapCollapse_right αR)
    (i : Interval.Emb standard.leftPart.oriented standard.oriented) (hi : ∀ t, (i t : ℝ) = t) :
    A.net.map i s ∈ unitary (A.net.alg standard.oriented).Elements ∧
      ∀ x, star (A.net.map i s) * αL x = αR x * star (A.net.map i s) := by
  obtain ⟨eA₂, eA, eU, eS, hA₂, hA, hU, hS⟩ := C.exists_swapEmbs
  obtain ⟨g, hg, hgw⟩ := C.isImplementer_leftImplementer A
  obtain ⟨hws, hwd, hwfix⟩ := C.leftConversion.fn_supported
  obtain ⟨b₁, -, b₃, -⟩ := C.swapEnd_bounds
  obtain ⟨u, hu, he⟩ := h
  have hs := he eA₂ eA eU eS hA₂ hA hU hS
  have hm : A.net.map i s ∈ unitary (A.net.alg standard.oriented).Elements :=
    map_mem_unitary _ i (fun p q hpq => show (i p : ℝ) < i q by rw [hi, hi]; exact hpq)
      (swapElement_mem_unitary C.leftConversion.isGapCollapse_collapse.1.strictMono hg hu hA₂ hA
        hU hS hs)
  have hcx : ∀ x, A.net.map i s * αR x = αL x * A.net.map i s := fun x =>
    swapElement_collapse C.leftConversion.isGapCollapse_collapse C.leftConversion.collapse_id rfl
      b₁ C.gap_hi_lt C.leftConversion.neg_one_lt C.leftConversion.hi_lt_zero hg hws hwd hgw hwfix
      (fun y _ => rfl) hu hA₂ hA hU hS hs (fun _ => rfl)
      (fun y => by
        show - -C.gap.right (-(-y + 1 / 3)) = _
        rw [neg_neg]
        congr 1
        ring) hαL hαR i hi x
  refine ⟨hm, fun x => ?_⟩
  calc star (A.net.map i s) * αL x
      = star (A.net.map i s) * (αL x * A.net.map i s) * star (A.net.map i s) := by
        simp only [mul_assoc, Unitary.mul_star_self_of_mem hm, mul_one]
    _ = αR x * star (A.net.map i s) := by
        rw [← hcx, ← mul_assoc, Unitary.star_mul_self_of_mem hm, one_mul]

/-- `T` is the swap: between the twists through the gap shift it is the adjoint of the element of
the swap. -/
def IsSwapMap (C : Choices) (A : FiniteNet)
    (T : (C.op.leftUnit (Defect.identity A)).sector.space →L[ℂ]
      (C.op.rightUnit (Defect.identity A)).sector.space) : Prop :=
  ∀ (i : Interval.Emb standard.leftPart.oriented standard.oriented), (∀ t, (i t : ℝ) = t) →
    ∀ s, C.IsSwapElement A s → ∀ w,
      T (C.leftTwist (Defect.identity A) w) = C.rightTwist (Defect.identity A)
        ((C.op.standard (Defect.identity A)).rep (star (A.net.map i s)) w)

variable (C) in
/-- **The swap exists.** -/
theorem exists_swapIso (A : FiniteNet) :
    ∃ e : (⟨A, A, _, _, C.op.leftUnit (Defect.identity A)⟩ : SectorObj) ≅
        ⟨A, A, _, _, C.op.rightUnit (Defect.identity A)⟩,
      SectorObj.upperFunctor.map e.hom =
        𝟙 (⟨A, A, C.op.comp (Defect.identity A) (Defect.identity A)⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, A, Defect.identity A⟩ : DefectObj) ∧
      C.IsSwapMap A (SectorHom.toCLM e.hom) := by
  obtain ⟨αL, hαL, hl, hl'⟩ := C.isLeftTwist (Defect.identity A)
  obtain ⟨αR, hαR, hr, hr'⟩ := C.isRightTwist (Defect.identity A)
  obtain ⟨s, hs, hsu⟩ := C.existsUnique_swapElement A
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  obtain ⟨hu, hc⟩ := hs.collapse hαL hαR i fun _ => rfl
  let S := C.op.standard (Defect.identity A)
  have hv : star (A.net.map i s) ∈ unitary (A.net.alg standard.oriented).Elements :=
    Unitary.star_mem hu
  let R := Unitary.linearIsometryEquiv ⟨S.rep (star (A.net.map i s)), Unitary.map_mem S.rep hv⟩
  let W := (C.leftTwist (Defect.identity A)).symm.trans
    (R.trans (C.rightTwist (Defect.identity A)))
  have hW : ∀ w, W (C.leftTwist (Defect.identity A) w) =
      C.rightTwist (Defect.identity A) (S.rep (star (A.net.map i s)) w) := fun w =>
    congrArg (fun v => C.rightTwist (Defect.identity A) (S.rep (star (A.net.map i s)) v))
      ((C.leftTwist (Defect.identity A)).symm_apply_apply w)
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_sectorIso_of_halves
    (H := C.op.leftUnit (Defect.identity A)) (K := C.op.rightUnit (Defect.identity A))
    (DefectIsoOver.id _) (DefectIsoOver.id _) W
    (fun x v => by
      obtain ⟨w, rfl⟩ := (C.leftTwist (Defect.identity A)).surjective v
      refine (congrArg W (hl x w).symm).trans ((hW _).trans ((congrArg
        (C.rightTwist (Defect.identity A)) ?_).trans ((hr x _).trans (congrArg _ (hW w).symm))))
      exact DFunLike.congr_fun ((map_mul S.rep _ _).symm.trans
        ((congrArg S.rep (hc x)).trans (map_mul S.rep _ _))) w)
    fun x v => by
      let back : BiInterval.Emb standard.reverse standard :=
        ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
      have hx : (Defect.identity A).net.map standard.flip ((Defect.identity A).net.map back x) =
          x := ((Defect.identity A).net.map_comp _ _ x).symm.trans
        ((Defect.identity A).net.map_id _ x)
      rw [← hx]
      obtain ⟨w, rfl⟩ := (C.leftTwist (Defect.identity A)).surjective v
      refine (congrArg W (hl' _ w).symm).trans ((hW _).trans ((congrArg
        (C.rightTwist (Defect.identity A)) ?_).trans ((hr' _ _).trans (congrArg _ (hW w).symm))))
      exact S.rep_right_comm _ _ w
  refine ⟨e, he₁, he₂, fun j hj s' hs' w => ?_⟩
  rw [hsu s' hs', A.net.map_congr (f := j) (g := i) fun t => hj t]
  exact (he₃ _).trans (hW w)

/-- **The swap is natural**: it commutes with the maps of twisted standard spaces of an
isomorphism of nets. -/
theorem IsSwapMap.natural {T : (C.op.leftUnit (Defect.identity A)).sector.space →L[ℂ]
      (C.op.rightUnit (Defect.identity A)).sector.space}
    {T' : (C.op.leftUnit (Defect.identity A')).sector.space →L[ℂ]
      (C.op.rightUnit (Defect.identity A')).sector.space}
    (hT : C.IsSwapMap A T) (hT' : C.IsSwapMap A' T') (α : NetIso A.net A'.net)
    {K : (C.op.leftUnit (Defect.identity A)).sector.space →L[ℂ]
      (C.op.leftUnit (Defect.identity A')).sector.space}
    {L : (C.op.rightUnit (Defect.identity A)).sector.space →L[ℂ]
      (C.op.rightUnit (Defect.identity A')).sector.space}
    (hK : IsTwistMap (α.hom standard.oriented) (C.leftTwist (Defect.identity A))
      (C.leftTwist (Defect.identity A')) K)
    (hL : IsTwistMap (α.hom standard.oriented) (C.rightTwist (Defect.identity A))
      (C.rightTwist (Defect.identity A')) L) : T' ∘L K = L ∘L T := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (C.op.standard (Defect.identity A))
    (C.op.standard (Defect.identity A')) (α.hom standard.oriented) (α.bijective _)
  obtain ⟨s, hs, -⟩ := C.existsUnique_swapElement A
  let i : Interval.Emb standard.leftPart.oriented standard.oriented :=
    Interval.Emb.incl (le_refl (-1 : ℝ)) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (C.leftTwist (Defect.identity A)).surjective v
  show T' (K _) = L (T _)
  rw [hK hW, hT' i (fun _ => rfl) _ (hs.map α), hT i (fun _ => rfl) s hs, hL hW]
  refine congrArg (C.rightTwist (Defect.identity A')) ?_
  refine Eq.trans ?_ (hW.1 _ w).symm
  refine congrArg (fun n => (C.op.standard (Defect.identity A')).rep n (W w)) ?_
  exact ((congrArg star (α.natural i s).symm).trans (map_star (α.hom _).toStarAlgHom _).symm)

end Choices

end FieldTheoryResults.ConformalNets

end
