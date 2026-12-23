/-
The Euler characteristic of curves with a band, or with a hole, at a node.
-/
import Canon.Lemmas.BareCurves.CloseEuler
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Bordism.EulerContractible
import Mathlib.Analysis.Complex.Convex

/-!
# The Euler characteristic at a node

A band between two points of the boundary of a surface lowers its Euler characteristic by one, and
so does a hole.

## Main results

* `BareCurves.Band.eulerCharacteristic_curve`: **a band**.
* `BareCurves.Hole.eulerCharacteristic_curve`: **a hole**.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- A map of a compact space onto a space, which identifies no points of the open set `U` with
others, is an open embedding of `U`. -/
private theorem isOpenEmbedding_of_surjOn {S T : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace T] [CompactSpace T] {f : T → S} {K U : Set T} (hK : IsClosed K)
    (hU : IsOpen U) (hUK : U ⊆ K) (hf : ContinuousOn f K) (hs : SurjOn f K univ)
    (hi : ∀ x ∈ U, ∀ y ∈ K, f x = f y → x = y) : IsOpenEmbedding fun x : U => f x := by
  refine .of_continuous_injective_isOpenMap (hf.mono hUK).domRestrict
    (fun x y h => Subtype.ext (hi _ x.2 _ (hUK y.2) h)) fun V hV => ?_
  have h1 : IsOpen (Subtype.val '' V : Set T) := hU.isOpenMap_subtype_val _ hV
  have h2 : (fun x : U => f x) '' V = (f '' (K \ Subtype.val '' V))ᶜ := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨y, ⟨hy, hy'⟩, h⟩
      exact hy' ⟨x, hx, hi _ x.2 _ hy h.symm⟩
    · intro h
      obtain ⟨x, hx, rfl⟩ := hs (mem_univ s)
      obtain ⟨y, hy, rfl⟩ := not_not.1 fun h' => h ⟨x, ⟨hx, h'⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [h2]
  exact ((hK.sdiff h1).isCompact.image_of_continuousOn (hf.mono sdiff_subset)).isClosed.isOpen_compl

/-- **The Euler characteristic of a quotient** of a part of a surface, which identifies only points
of the open set `D` with each other. -/
private theorem eulerCharacteristic_sub_of_surjOn {S T : Type} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace T] [CompactSpace T] {f : T → S} {K U D : Set T} (hK : IsClosed K)
    (hU : IsOpen U) (hUK : U ⊆ K) (hf : ContinuousOn f K) (hs : SurjOn f K univ)
    (hi : ∀ x ∈ U, ∀ y ∈ K, f x = f y → x = y) (hD : IsOpen D) (hDU : Dᶜ ⊆ U) {N : ℕ}
    (hT : IsHomologyFinite T N) (hS : IsHomologyFinite S N) (hUD : IsHomologyFinite ↥(U ∩ D) N) :
    eulerCharacteristic S - eulerCharacteristic T =
      eulerCharacteristic ↥(f '' Dᶜ)ᶜ - eulerCharacteristic D := by
  have hB : IsOpen (f '' Dᶜ)ᶜ := (hD.isClosed_compl.isCompact.image_of_continuousOn
    (hf.mono (hDU.trans hUK))).isClosed.isOpen_compl
  refine (eulerCharacteristic_sub_eq hU hD ?_ (isOpenEmbedding_of_surjOn hK hU hUK hf hs hi) hB
    ?_ ?_ hT hS hUD).2
  · exact eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun h => hDU h
  · refine eq_univ_of_forall fun s => or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨x, hx, rfl⟩ := not_not.1 h
    exact ⟨⟨x, hDU hx⟩, rfl⟩
  · ext s
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      exact ⟨x, not_not.1 fun h' => h ⟨x, h', rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, fun ⟨y, hy, h⟩ => hy ?_⟩
      exact hi x x.2 y (hUK (hDU hy)) h.symm ▸ hx

/-- Round rings have the Euler characteristic zero. -/
theorem eulerCharacteristic_ring {I : Set ℝ} (hI : Convex ℝ I) (hI0 : I.Nonempty)
    (h0 : I ⊆ Ioi 0) : IsHomologyFinite {a : ℂ | ‖a‖ ∈ I} 3 ∧
      eulerCharacteristic {a : ℂ | ‖a‖ ∈ I} = 0 := by
  have := hI.contractibleSpace hI0
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := I))
  have hne (a : {a : ℂ | ‖a‖ ∈ I}) : ‖(a : ℂ)‖ ≠ 0 := (h0 a.2).ne'
  have hp (p : Circle × I) : ‖((p.2 : ℝ) : ℂ) * p.1‖ = p.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (h0 p.2.2).le]
  let e : Circle × I ≃ₜ {a : ℂ | ‖a‖ ∈ I} :=
    { toFun := fun p => ⟨((p.2 : ℝ) : ℂ) * p.1, mem_ofPred.2 ((hp p).symm.subst p.2.2)⟩
      invFun := fun a => (⟨(‖(a : ℂ)‖ : ℂ)⁻¹ * a, by
        simp [Submonoid.unitSphere, inv_mul_cancel₀ (hne a)]⟩, ⟨‖(a : ℂ)‖, a.2⟩)
      left_inv := fun p => Prod.ext (Circle.ext
        ((congrArg (fun t : ℝ => (t : ℂ)⁻¹ * _) (hp p)).trans
          (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (h0 p.2.2).ne') _))) (Subtype.ext (hp p))
      right_inv := fun a => Subtype.ext (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hne a)) _)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine .prodMk (.subtype_mk (.mul (.inv₀ (by fun_prop) fun a =>
          Complex.ofReal_ne_zero.2 (hne a)) continuous_subtype_val) _) (by fun_prop) }
  exact ⟨h1.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩

/-- Half rings are contractible. -/
private theorem contractibleSpace_halfRing {I : Set ℝ} (hI : Convex ℝ I) (hI0 : I.Nonempty)
    (h0 : I ⊆ Ioi 0) : ContractibleSpace {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ I} := by
  let C : Set ℂ := {w | Real.exp w.re ∈ I} ∩ {w | w.im ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)}
  have hC : Convex ℝ C :=
    ((hI.ordConnected.preimage_mono Real.exp_monotone).convex.linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  obtain ⟨t, ht⟩ := hI0
  have := hC.contractibleSpace ⟨Real.log t, by
    simp [C, Real.exp_log (h0 ht), ht, Real.pi_div_two_pos.le]⟩
  have h1 (a : {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ I}) : -(Complex.I * a : ℂ) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.1 (h0 a.2.2).ne'))
  let e : C ≃ₜ {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ I} :=
    { toFun := fun w => ⟨Complex.I * Complex.exp w, by
        simpa [Complex.exp_re] using mul_nonneg (Real.exp_pos _).le
          (Real.cos_nonneg_of_mem_Icc w.2.2), by simpa [Complex.norm_exp] using w.2.1⟩
      invFun := fun a => ⟨Complex.log (-(Complex.I * a)), by
        simpa [Complex.log_re, Real.exp_log (h0 a.2.2)] using a.2.2, by
        rw [mem_ofPred_eq, Complex.log_im, mem_Icc, ← abs_le, Complex.abs_arg_le_pi_div_two_iff]
        simpa using a.2.1⟩
      left_inv := fun w => Subtype.ext (by
        have h2 := w.2.2
        have h3 : -(Complex.I * (Complex.I * Complex.exp w)) = Complex.exp w := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
        exact (congrArg Complex.log h3).trans (Complex.log_exp (by linarith [h2.1, Real.pi_pos])
          (by linarith [h2.2, Real.pi_pos])))
      right_inv := fun a => Subtype.ext (by
        change Complex.I * Complex.exp (Complex.log (-(Complex.I * a))) = a
        rw [Complex.exp_log (h1 a), mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg])
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine .subtype_mk (.clog (by fun_prop) fun a => ?_) _
        rw [Complex.mem_slitPlane_iff]
        have h2 := h1 a
        have h3 := a.2.1
        contrapose! h2
        refine Complex.ext (le_antisymm h2.1 ?_) h2.2
        simpa using h3 }
  exact e.contractibleSpace_iff.1 this

section Image

variable {S : Type} [TopologicalSpace S] {f : ℂ → S} {V H : Set ℂ}

/-- The image of an embedded part of the plane. -/
private theorem eulerCharacteristic_image (hf : IsEmbedding fun a : V => f a) {N : ℕ}
    (hV : IsHomologyFinite V N) : IsHomologyFinite (f '' V) N ∧
      eulerCharacteristic (f '' V) = eulerCharacteristic V := by
  have e := hf.toHomeomorph
  rw [← image_eq_range] at e
  exact ⟨hV.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm⟩

variable (hf : IsOpenEmbedding fun a : H => f a)
include hf

/-- The image of a relatively open part of an openly embedded part of the plane. -/
private theorem isOpen_image {O : Set ℂ} (hO : IsOpen O) : IsOpen (f '' (H ∩ O)) := by
  rw [← Subtype.image_preimage_coe, image_image]
  exact hf.isOpenMap _ (hO.preimage continuous_subtype_val)

/-- An embedding of a part of the plane embeds smaller parts. -/
private theorem isEmbedding_restrict (hV : V ⊆ H) : IsEmbedding fun a : V => f a :=
  hf.isEmbedding.comp (.inclusion hV)

end Image

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J₀ : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)}

/-- **The Euler characteristic of a curve with a band** is one less than that of the given curve. -/
theorem Band.eulerCharacteristic_curve (B : Band J₀ i t₀ u) {r : ℝ}
    (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    eulerCharacteristic (B.curve r).carrier = eulerCharacteristic u.carrier - 1 := by
  have hρ := B.radius_pos
  obtain ⟨hr0, hr'⟩ := hr
  have h0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsq : √r * √r = r := Real.mul_self_sqrt hr0.le
  obtain ⟨c, hc, hcρ⟩ := exists_between ((Real.sqrt_lt' hρ).2 hr')
  -- the two parts of the domain over a part of the half plane
  let O (V : Set ℂ) : Set u.carrier := B.left '' V ∪ B.right '' V
  have hO {V W : Set ℂ} (h : V ⊆ W) : O V ⊆ O W := union_subset_union (image_mono h) (image_mono h)
  have hil : InjOn B.left (halfDisc B.radius) :=
    injOn_iff_injective.2 B.isEdgeDisc_left.isOpenEmbedding.injective
  have hir : InjOn B.right (halfDisc B.radius) :=
    injOn_iff_injective.2 B.isEdgeDisc_right.isOpenEmbedding.injective
  have hl {V : Set ℂ} (hV : V ⊆ halfDisc B.radius) {a : ℂ} (ha : a ∈ halfDisc B.radius) :
      B.left a ∈ O V ↔ a ∈ V := by
    refine ⟨?_, fun h => Or.inl ⟨a, h, rfl⟩⟩
    rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact hil (hV hb) ha h ▸ hb
    · exact (disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨b, hV hb, h⟩).elim
  have hr {V : Set ℂ} (hV : V ⊆ halfDisc B.radius) {a : ℂ} (ha : a ∈ halfDisc B.radius) :
      B.right a ∈ O V ↔ a ∈ V := by
    refine ⟨?_, fun h => Or.inr ⟨a, h, rfl⟩⟩
    rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact (disjoint_left.1 B.disjoint ⟨b, hV hb, h⟩ ⟨a, ha, rfl⟩).elim
    · exact hir (hV hb) ha h ▸ hb
  -- the points over points of the half plane with the product `-r` are glued
  have hoff : offDiscs B.radius r B.left B.right =
      (O {a | a ∈ halfDisc B.radius ∧ B.radius * ‖a‖ ≤ r})ᶜ := by
    ext x
    constructor
    · rintro h (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      exacts [(h a ha.1 ha.2).1 rfl, (h a ha.1 ha.2).2 rfl]
    · exact fun h a ha ha' => ⟨fun h' => h (Or.inl ⟨a, ⟨ha, ha'⟩, h'.symm⟩),
        fun h' => h (Or.inr ⟨a, ⟨ha, ha'⟩, h'.symm⟩)⟩
  have hnorm {a b : ℂ} (h : a * b = -r) : ‖a‖ * ‖b‖ = r := by
    rw [← norm_mul, h, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmate {a : ℂ} (ha : 0 ≤ a.im) (ha' : 0 < ‖a‖) : ∃ b : ℂ, 0 ≤ b.im ∧ a * b = -r := by
    refine ⟨(-(r / ‖a‖ ^ 2) : ℝ) * conj a, ?_, ?_⟩
    · rw [Complex.im_ofReal_mul, Complex.conj_im, neg_mul_neg]
      positivity
    · rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, neg_mul,
        div_mul_cancel₀ _ (pow_pos ha' 2).ne', Complex.ofReal_neg]
  have hleft {a : ℂ} (ha : a ∈ halfDisc B.radius) (h : r < B.radius * ‖a‖) :
      B.left a ∈ offDiscs B.radius r B.left B.right := by
    rw [hoff]
    exact fun h' => ((hl (fun _ h => h.1) ha).1 h').2.not_gt h
  have hglue {a b : ℂ} (ha : a ∈ halfDisc B.radius) (hb : b ∈ halfDisc B.radius)
      (h : a * b = -r) : B.map r (B.left a) = B.map r (B.right b) := by
    have h1 := hnorm h
    have h2 : 0 < ‖a‖ := pos_of_mul_pos_left (h1 ▸ hr0) (norm_nonneg b)
    have h3 : 0 < ‖b‖ := pos_of_mul_pos_right (h1 ▸ hr0) (norm_nonneg a)
    refine (B.map_eq_map_iff r ⟨hr0, hr'⟩ _ (hleft ha (by nlinarith [hb.2])) _ ?_).2
      (Or.inr ⟨a, ha, b, hb, h, rfl⟩)
    rw [hoff]
    exact fun h' => ((hr (fun _ h => h.1) hb).1 h').2.not_gt (by nlinarith [ha.2])
  have hsub {s t : ℝ} (h : s ≤ t) : halfDisc s ⊆ halfDisc t := fun a ha => ⟨ha.1, ha.2.trans_le h⟩
  -- the Euler characteristic of two half discs or half rings
  have hχ {V W : Set ℂ} (hW : IsOpen W) (hV : halfDisc B.radius ∩ W = V) (h : ContractibleSpace V) :
      IsOpen (O V) ∧ IsHomologyFinite (O V) 2 ∧ eulerCharacteristic (O V) = 2 := by
    have hVs : V ⊆ halfDisc B.radius := hV ▸ inter_subset_left
    have hdl := B.isEdgeDisc_left.isOpenEmbedding
    have hdr := B.isEdgeDisc_right.isOpenEmbedding
    have h1 := isHomologyFinite_of_contractibleSpace (X := V)
    obtain ⟨h3, h4⟩ := eulerCharacteristic_image (isEmbedding_restrict hdl hVs) h1
    obtain ⟨h5, h6⟩ := eulerCharacteristic_image (isEmbedding_restrict hdr hVs) h1
    have h7 := isOpen_image hdl hW
    have h8 := isOpen_image hdr hW
    rw [hV] at h7 h8
    have : IsEmpty ↥(B.left '' V ∩ B.right '' V) := isEmpty_coe_sort.2
      (disjoint_iff_inter_eq_empty.1 (B.disjoint.mono (image_mono hVs) (image_mono hVs)))
    obtain ⟨h9, h10⟩ := IsHomologyFinite.union_of_isOpen h7 h8 h3 h5
      (isHomologyFinite_of_isEmpty.mono zero_le_one)
    refine ⟨h7.union h8, h9, ?_⟩
    rw [h10, h4, h6, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace V,
      eulerCharacteristic_of_isEmpty]
    norm_num
  have hdisc {s : ℝ} (hs : 0 < s) (hs' : s ≤ B.radius) :=
    hχ (V := halfDisc s) (W := ball 0 s) isOpen_ball (by
      ext a
      exact ⟨fun h => ⟨h.1.1, mem_ball_zero_iff.1 h.2⟩,
        fun h => ⟨hsub hs' h, mem_ball_zero_iff.2 h.2⟩⟩) <| by
      have h1 : halfDisc s = {a : ℂ | 0 ≤ a.im} ∩ ball 0 s := by
        ext a
        exact and_congr_right fun _ => mem_ball_zero_iff.symm
      rw [h1]
      exact ((convex_halfSpace_im_ge 0).inter (convex_ball 0 s)).contractibleSpace
        ⟨0, by simpa using hs⟩
  let K : Set u.carrier := (O (halfDisc √r))ᶜ
  let U : Set u.carrier := (O {a | 0 ≤ a.im ∧ ‖a‖ ≤ √r})ᶜ
  let D : Set u.carrier := O (halfDisc c)
  have hUK : U ⊆ K := compl_subset_compl.2 (hO fun a ha => ⟨ha.1, ha.2.le⟩)
  have hDU : Dᶜ ⊆ U := compl_subset_compl.2 (hO fun a ha => ⟨ha.1, ha.2.trans_lt hc⟩)
  have hKoff : K ⊆ offDiscs B.radius r B.left B.right := by
    rw [hoff]
    refine compl_subset_compl.2 (hO fun a ha => ⟨ha.1.1, ?_⟩)
    have := ha.2
    nlinarith
  have hKc : IsClosed K := (hdisc h0 (hc.trans hcρ).le).1.isClosed_compl
  have hcl : {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ≤ √r} ⊆ halfDisc B.radius :=
    fun a ha => ⟨ha.1, ha.2.trans_lt (hc.trans hcρ)⟩
  have hUo : IsOpen U := by
    have h2 : IsCompact {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ≤ √r} :=
      (isCompact_closedBall (0 : ℂ) √r).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_norm continuous_const)) fun a ha => mem_closedBall_zero_iff.2 ha.2
    exact ((h2.image_of_continuousOn (B.isEdgeDisc_left.contMDiffOn.continuousOn.mono hcl)).union
      (h2.image_of_continuousOn
        (B.isEdgeDisc_right.contMDiffOn.continuousOn.mono hcl))).isClosed.isOpen_compl
  have hf : ContinuousOn (B.map r) K := (B.contMDiffOn_map r ⟨hr0, hr'⟩).continuousOn.mono hKoff
  have hsρ := (hc.trans hcρ).le
  have hr1 {x : u.carrier} (h : x ∈ offDiscs B.radius r B.left B.right) {a : ℂ}
      (ha : a ∈ halfDisc B.radius) (h' : B.left a = x ∨ B.right a = x) : r < B.radius * ‖a‖ :=
    not_le.1 fun h1 => h'.elim (fun h2 => (h a ha h1).1 h2.symm) fun h2 => (h a ha h1).2 h2.symm
  have hs : SurjOn (B.map r) K univ := by
    intro s _
    obtain ⟨x, hx, rfl⟩ := B.surjOn_map r ⟨hr0, hr'⟩ (mem_univ s)
    by_cases h : x ∈ K
    · exact ⟨x, h, rfl⟩
    obtain ⟨a, ha, h1⟩ : ∃ a ∈ halfDisc √r, B.left a = x ∨ B.right a = x := by
      obtain ⟨a, ha, h1⟩ | ⟨a, ha, h1⟩ := not_not.1 h
      exacts [⟨a, ha, .inl h1⟩, ⟨a, ha, .inr h1⟩]
    have h2 := hr1 hx (hsub hsρ ha) h1
    obtain ⟨b, hb, hab⟩ := hmate ha.1 (pos_of_mul_pos_right (hr0.trans h2) hρ.le)
    have h3 := hnorm hab
    have h4 : ‖b‖ < B.radius :=
      lt_of_mul_lt_mul_left (h3.trans_lt (h2.trans_eq (mul_comm _ _))) (norm_nonneg a)
    have h5 : b ∉ halfDisc √r := fun h =>
      (mul_lt_mul'' ha.2 h.2 (norm_nonneg a) (norm_nonneg b)).ne (h3.trans hsq.symm)
    obtain rfl | rfl := h1
    · exact ⟨B.right b, mt (hr (hsub hsρ) ⟨hb, h4⟩).1 h5, (hglue (hsub hsρ ha) ⟨hb, h4⟩ hab).symm⟩
    · exact ⟨B.left b, mt (hl (hsub hsρ) ⟨hb, h4⟩).1 h5,
        hglue ⟨hb, h4⟩ (hsub hsρ ha) (mul_comm b a ▸ hab)⟩
  have hi : ∀ x ∈ U, ∀ y ∈ K, B.map r x = B.map r y → x = y := by
    intro x hx y hy h
    obtain h | ⟨a, ha, b, hb, hab, h⟩ :=
      (B.map_eq_map_iff r ⟨hr0, hr'⟩ x (hKoff (hUK hx)) y (hKoff hy)).1 h
    · exact h
    have h1 := hnorm hab
    have h2 {a b : ℂ} (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) (h : ‖a‖ * ‖b‖ = r)
        (ha' : a ∉ {a | 0 ≤ a.im ∧ ‖a‖ ≤ √r}) (hb' : b ∉ halfDisc √r) : False := by
      have h3 : √r < ‖a‖ := not_le.1 fun h => ha' ⟨ha, h⟩
      have h4 : √r ≤ ‖b‖ := not_lt.1 fun h => hb' ⟨hb, h⟩
      nlinarith
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    · exact (h2 ha.1 hb.1 h1 (mt (hl hcl ha).2 hx) (mt (hr (hsub hsρ) hb).2 hy)).elim
    · exact (h2 hb.1 ha.1 (mul_comm ‖a‖ _ ▸ h1) (mt (hr hcl hb).2 hx)
        (mt (hl (hsub hsρ) ha).2 hy)).elim
  -- the Euler characteristic of the band
  have hring := hχ (V := {a | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo √r c}) (W := {a | ‖a‖ ∈ Ioo √r c})
    (isOpen_Ioo.preimage continuous_norm) (by
      ext a
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.trans hcρ⟩, h.2⟩⟩)
    (contractibleSpace_halfRing (convex_Ioo _ _) (nonempty_Ioo.2 hc) fun t ht => h0.trans ht.1)
  have hUD : U ∩ D = O {a | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo √r c} := by
    ext x
    constructor
    · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · exact Or.inl ⟨a, ⟨ha.1, not_le.1 fun h => hx (Or.inl ⟨a, ⟨ha.1, h⟩, rfl⟩), ha.2⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨ha.1, not_le.1 fun h => hx (Or.inr ⟨a, ⟨ha.1, h⟩, rfl⟩), ha.2⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨mt (hl hcl ⟨ha.1, ha.2.2.trans hcρ⟩).1 fun h => h.2.not_gt ha.2.1,
          .inl ⟨a, ⟨ha.1, ha.2.2⟩, rfl⟩⟩
      · exact ⟨mt (hr hcl ⟨ha.1, ha.2.2.trans hcρ⟩).1 fun h => h.2.not_gt ha.2.1,
          .inr ⟨a, ⟨ha.1, ha.2.2⟩, rfl⟩⟩
  have hc0 := h0.trans hc
  have hrc : r / c < √r := (div_lt_iff₀ hc0).2 (by nlinarith)
  have hmem {a : ℂ} (ha : a ∈ {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Icc (r / c) c}) :
      a ∈ halfDisc B.radius ∧ B.left a ∈ offDiscs B.radius r B.left B.right := by
    have h1 : a ∈ halfDisc B.radius := ⟨ha.1, ha.2.2.trans_lt hcρ⟩
    have h2 : r ≤ ‖a‖ * c := (div_le_iff₀ hc0).1 ha.2.1
    have h3 : 0 < ‖a‖ := pos_of_mul_pos_left (hr0.trans_le h2) hc0.le
    exact ⟨h1, hleft h1 (by nlinarith)⟩
  have hband : (B.map r '' Dᶜ)ᶜ =
      (fun a => B.map r (B.left a)) '' {a | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo (r / c) c} := by
    ext s
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := hs (mem_univ s)
      obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := not_not.1 fun h' => h ⟨x, h', rfl⟩
      · have h1 : √r ≤ ‖a‖ := not_lt.1 fun h => hx (.inl ⟨a, ⟨ha.1, h⟩, rfl⟩)
        exact ⟨a, ⟨ha.1, hrc.trans_le h1, ha.2⟩, rfl⟩
      · have h1 : √r ≤ ‖b‖ := not_lt.1 fun h => hx (.inr ⟨b, ⟨hb.1, h⟩, rfl⟩)
        obtain ⟨a, ha, hab⟩ := hmate hb.1 (h0.trans_le h1)
        have h2 := hnorm hab
        have h3 : ‖a‖ < c := by nlinarith [norm_nonneg a]
        have h4 : 0 < ‖a‖ := pos_of_mul_pos_right (h2 ▸ hr0) (norm_nonneg b)
        have h5 : r / c < ‖a‖ := (div_lt_iff₀ hc0).2 (by nlinarith [hb.2])
        exact ⟨a, ⟨ha, h5, h3⟩, hglue ⟨ha, h3.trans hcρ⟩ (hsub hcρ.le hb) (mul_comm b a ▸ hab)⟩
    · rintro ⟨a, ha, rfl⟩ ⟨x, hx, h⟩
      obtain ⟨h1, h2⟩ := hmem ⟨ha.1, ha.2.1.le, ha.2.2.le⟩
      obtain h' | ⟨p, hp, q, hq, hpq, h'⟩ :=
        (B.map_eq_map_iff r ⟨hr0, hr'⟩ x (hKoff (hUK (hDU hx))) _ h2).1 h
      · exact hx (.inl ⟨a, ⟨ha.1, ha.2.2⟩, h'.symm⟩)
      obtain ⟨-, h3⟩ | ⟨rfl, h3⟩ := Sym2.eq_iff.1 h'
      · exact disjoint_left.1 B.disjoint ⟨a, h1, rfl⟩ ⟨q, hq, h3.symm⟩
      · obtain rfl := hil h1 hp h3
        have h4 := hnorm hpq
        have h5 : r < ‖a‖ * c := (div_lt_iff₀ hc0).1 ha.2.1
        exact hx (.inr ⟨q, ⟨hq.1, lt_of_mul_lt_mul_left (h4.trans_lt h5) (norm_nonneg a)⟩, rfl⟩)
  have he : IsEmbedding fun a : {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo (r / c) c} =>
      B.map r (B.left a) := by
    have h1 : IsCompact {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Icc (r / c) c} :=
      (isCompact_closedBall (0 : ℂ) c).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_Icc.preimage continuous_norm)) fun a ha => mem_closedBall_zero_iff.2 ha.2.2
    have := isCompact_iff_compactSpace.1 h1
    have h2 : ContinuousOn (fun a => B.map r (B.left a))
        {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Icc (r / c) c} :=
      (B.contMDiffOn_map r ⟨hr0, hr'⟩).continuousOn.comp
        (B.isEdgeDisc_left.contMDiffOn.continuousOn.mono fun a ha => (hmem ha).1)
        fun a ha => (hmem ha).2
    have h3 : Function.Injective (domRestrict _ fun a => B.map r (B.left a)) := fun a b h => by
      obtain ⟨ha, ha'⟩ := hmem a.2
      obtain ⟨hb, hb'⟩ := hmem b.2
      obtain h' | ⟨p, hp, q, hq, -, h'⟩ := (B.map_eq_map_iff r ⟨hr0, hr'⟩ _ ha' _ hb').1 h
      · exact Subtype.ext (hil ha hb h')
      · obtain ⟨-, h⟩ | ⟨h, -⟩ := Sym2.eq_iff.1 h'
        exacts [(disjoint_left.1 B.disjoint ⟨b, hb, rfl⟩ ⟨q, hq, h.symm⟩).elim,
          (disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨q, hq, h.symm⟩).elim]
    have h4 : {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo (r / c) c} ⊆ {a | 0 ≤ a.im ∧ ‖a‖ ∈ Icc (r / c) c} :=
      fun a ha => ⟨ha.1, ha.2.1.le, ha.2.2.le⟩
    exact (h2.domRestrict.isClosedEmbedding h3).isEmbedding.comp (.inclusion h4)
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) u.carrier
  obtain ⟨N', hN'⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) (B.curve r).carrier
  have h1 := eulerCharacteristic_sub_of_surjOn (N := max (max N N') 2) hKc hUo hUK hf hs hi
    (hdisc hc0 hcρ.le).1 hDU (hN.mono (by omega)) (hN'.mono (by omega))
    (hUD ▸ hring.2.1.mono (by omega))
  have := contractibleSpace_halfRing (convex_Ioo (r / c) c) (nonempty_Ioo.2 (hrc.trans hc))
    fun t ht => (div_pos hr0 hc0).trans ht.1
  rw [(hdisc hc0 hcρ.le).2.2, hband, (eulerCharacteristic_image
    (f := fun a => B.map r (B.left a)) he isHomologyFinite_of_contractibleSpace).2,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace
      {a : ℂ | 0 ≤ a.im ∧ ‖a‖ ∈ Ioo (r / c) c}] at h1
  omega

/-- **The Euler characteristic of a curve with a hole** is one less than that of the given curve. -/
theorem Hole.eulerCharacteristic_curve (B : Hole J₀ i t₀ u) {r : ℝ}
    (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    eulerCharacteristic (B.curve r).carrier = eulerCharacteristic u.carrier - 1 := by
  have hρ := B.radius_pos
  have hd := B.isOpenEmbedding_disc
  have hinj {a b : ℂ} (ha : a ∈ ball 0 B.radius) (hb : b ∈ ball 0 B.radius)
      (h : B.disc a = B.disc b) : a = b :=
    congrArg Subtype.val (hd.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hlt {a : ℂ} (h : ‖a‖ ^ 2 ≤ r) : a ∈ ball 0 B.radius :=
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hρ.le (h.trans_lt hr.2))
  let K : Set u.carrier := (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ
  let U : Set u.carrier := (B.disc '' {a | ‖a‖ ^ 2 ≤ r})ᶜ
  let D : Set u.carrier := B.disc '' ball 0 B.radius
  have hUK : U ⊆ K := compl_subset_compl.2 (image_mono fun a (ha : ‖a‖ ^ 2 < r) => ha.le)
  have hKc : IsClosed K := by
    have h1 : ball 0 B.radius ∩ {a : ℂ | ‖a‖ ^ 2 < r} = {a | ‖a‖ ^ 2 < r} :=
      inter_eq_right.2 fun a ha => hlt (le_of_lt ha)
    have h2 := isOpen_image hd (O := {a | ‖a‖ ^ 2 < r}) (isOpen_lt (by fun_prop) continuous_const)
    rw [h1] at h2
    exact h2.isClosed_compl
  have hUo : IsOpen U := by
    have h1 : IsCompact {a : ℂ | ‖a‖ ^ 2 ≤ r} := by
      refine (isCompact_closedBall (0 : ℂ) B.radius).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun a ha => ball_subset_closedBall (hlt ha)
    exact (h1.image_of_continuousOn (B.contMDiffOn_disc.continuousOn.mono
      fun a ha => hlt ha)).isClosed.isOpen_compl
  have hDo : IsOpen D := by simpa using isOpen_image hd isOpen_univ
  have hb := B.bijOn_map r hr
  have hf := (B.contMDiffOn_map r hr).continuousOn
  have hDU : Dᶜ ⊆ U := compl_subset_compl.2 (image_mono fun a ha => hlt ha)
  have hs {a : ℂ} : a ∈ {a : ℂ | ‖a‖ ∈ Ioo √r B.radius} ↔ a ∈ ball 0 B.radius ∧ r < ‖a‖ ^ 2 := by
    rw [mem_ofPred_eq, mem_Ioo, mem_ball_zero_iff, Real.sqrt_lt hr.1.le (norm_nonneg a), and_comm]
  have hs' {a : ℂ} : a ∈ {a : ℂ | ‖a‖ ∈ Ico √r B.radius} ↔ a ∈ ball 0 B.radius ∧ r ≤ ‖a‖ ^ 2 := by
    rw [mem_ofPred_eq, mem_Ico, mem_ball_zero_iff, Real.sqrt_le_left (norm_nonneg a), and_comm]
  have hr0 : √r < B.radius := (Real.sqrt_lt' hρ).2 hr.2
  have h0 : 0 < √r := Real.sqrt_pos.2 hr.1
  obtain ⟨h1, h2⟩ := eulerCharacteristic_ring (convex_Ioo √r B.radius) (nonempty_Ioo.2 hr0)
    fun t ht => h0.trans ht.1
  obtain ⟨h3, h4⟩ := eulerCharacteristic_ring (convex_Ico √r B.radius) (nonempty_Ico.2 hr0)
    fun t ht => h0.trans_le ht.1
  -- the discs outside the hole
  have hUD : U ∩ D = B.disc '' {a | ‖a‖ ∈ Ioo √r B.radius} := by
    ext x
    constructor
    · rintro ⟨hx, a, ha, rfl⟩
      exact ⟨a, hs.2 ⟨ha, not_le.1 fun h => hx ⟨a, h, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha, h⟩ := hs.1 ha
      exact ⟨fun ⟨b, hb, hab⟩ => h.not_ge (hinj (hlt hb) ha hab ▸ hb), a, ha, rfl⟩
  have hKD : (B.map r '' Dᶜ)ᶜ = (fun a => B.map r (B.disc a)) '' {a | ‖a‖ ∈ Ico √r B.radius} := by
    ext s
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := hb.surjOn (mem_univ s)
      obtain ⟨a, ha, rfl⟩ := not_not.1 fun h' => h ⟨x, h', rfl⟩
      exact ⟨a, hs'.2 ⟨ha, not_lt.1 fun h => hx ⟨a, h, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩ ⟨x, hx, h⟩
      obtain ⟨ha, h'⟩ := hs'.1 ha
      refine hx ⟨a, ha, (hb.injOn (hUK (hDU hx)) ?_ h).symm⟩
      exact fun ⟨b, hb, hab⟩ => h'.not_gt (hinj (hlt (le_of_lt hb)) ha hab ▸ hb)
  have he : IsEmbedding fun a : {a : ℂ | ‖a‖ ∈ Ico √r B.radius} => B.map r (B.disc a) := by
    have := isCompact_iff_compactSpace.1 hKc.isCompact
    have h5 : IsClosedEmbedding fun x : K => B.map r x :=
      hf.domRestrict.isClosedEmbedding fun x y h => Subtype.ext (hb.injOn x.2 y.2 h)
    exact h5.isEmbedding.comp ((isEmbedding_restrict hd fun a ha => (hs'.1 ha).1).codRestrict K
      fun a ⟨b, hb, hab⟩ => (hs'.1 a.2).2.not_gt
        (hinj (hlt (le_of_lt hb)) (hs'.1 a.2).1 hab ▸ hb))
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) u.carrier
  obtain ⟨N', hN'⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) (B.curve r).carrier
  obtain ⟨h5, -⟩ := eulerCharacteristic_image (isEmbedding_restrict hd fun a ha => (hs.1 ha).1) h1
  have h6 := eulerCharacteristic_sub_of_surjOn (N := max (max N N') 3) hKc hUo hUK hf hb.surjOn
    (fun x hx y hy => hb.injOn (hUK hx) hy) hDo hDU (hN.mono (by omega)) (hN'.mono (by omega))
    (hUD ▸ h5.mono (by omega))
  have := (convex_ball (0 : ℂ) B.radius).contractibleSpace (nonempty_ball.2 hρ)
  rw [hKD, (eulerCharacteristic_image (f := fun a => B.map r (B.disc a)) he h3).2, h4,
    (eulerCharacteristic_image hd.isEmbedding isHomologyFinite_of_contractibleSpace).2,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (ball (0 : ℂ) B.radius)] at h6
  omega

end BareCurves
