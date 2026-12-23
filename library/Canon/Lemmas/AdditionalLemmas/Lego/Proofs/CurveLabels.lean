/-
Labels of the moves of a surface whose markings have two curves, read at pointed curves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.BandMoves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ParallelCurves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.StarLabels

/-!
# Labels and curves

Let the markings of a surface have two curves.  For each curve with a point on it, the labels of the
steps which keep this pointed curve are the differences of a function on the standard markings.  Two
such functions differ by a constant on the markings which have both pointed curves.  These constants
are the same for parallel curves, up to factors which depend on these curves only.

## Main definitions

* `AdditionalLemmas.Lego.IsCurveFunction θ q F`: the function of a pointed curve.
* `AdditionalLemmas.Lego.IsCurveLabel θ F t`: the functions and the constants.

## Main results

* `AdditionalLemmas.Lego.IsFlat.exists_curveLabel`: their existence.
-/

open scoped Manifold ContDiff Topology
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {M N : StandardMarking X}
  {c d z z' : Set S} {p q : S}

/-- The set is a curve essential in the interior of the surface, and the point lies on it. -/
def IsPointedCurve (I : ModelWithCorners ℝ E H) (q : Set S × S) : Prop :=
  IsInnerCurve (I.interior S) q.1 ∧ q.2 ∈ q.1

/-- The labels of the steps which keep the pointed curve `q` are the differences of the function `F`
on the standard markings. -/
def IsCurveFunction (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (q : Set S × S)
    (F : StandardMarking X → Γ) : Prop :=
  ∀ ⦃M N : StandardMarking X⦄ ⦃V : Set S⦄, Carries (I.interior S) M.1 q → Marking.IsMovePiece V →
    ¬ q.1 ⊆ V → Marking.AgreeOutside V M.1 N.1 → F N = F M * stepLabel θ M N

/-- Each pointed curve `q` has a function `F q` with the labels of the steps which keep `q` as
differences, and `t q r` is the constant by which `F q` and `F r` differ. -/
structure IsCurveLabel (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    (F : Set S × S → StandardMarking X → Γ) (t : Set S × S → Set S × S → Γ) : Prop where
  /-- Steps which keep a pointed curve. -/
  step : ∀ q, IsCurveFunction θ q (F q)
  /-- Two pointed curves of one marking. -/
  transition : ∀ {q r : Set S × S} {M : StandardMarking X}, Carries (I.interior S) M.1 q →
    Carries (I.interior S) M.1 r → F q M = t q r * F r M
  /-- Parallel curves. -/
  parallel : ∀ {q q' r r' : Set S × S}, IsPointedCurve I q → IsPointedCurve I q' →
    IsPointedCurve I r → IsPointedCurve I r' → q.1 = q'.1 ∨ IsParallelIn (I.interior S) q.1 q'.1 →
    Compat (I.interior S) q.1 r.1 → Compat (I.interior S) q'.1 r.1 →
    Compat (I.interior S) q.1 r'.1 → Compat (I.interior S) q'.1 r'.1 →
      t q r * t r q' = t q r' * t r' q'

section Stars

variable (hS : IsOfType S g n 0)
include hS

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The number of curves of a marking. -/
theorem ncard_inner_interior (M : Marking X) : 3 * g + n = (inner M (I.interior S)).ncard + 3 := by
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType (isAdapted_interior (isConnected_interior X hS) M)
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT (hS.interior I X.finrank_eq_two)
  exact hb

variable {Q : Set (Set S × S)} (hQ : Q.Nonempty) (hk : 3 * g + n = 5)
  (hM : ∀ q ∈ Q, Carries (I.interior S) M.1 q)
include hQ hk hM

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The pieces left by curves of a marking with two curves are places of moves. -/
theorem exists_isCut : ∃ D : Set (Set S), IsCut M.1 (I.interior S) D ∧ (∀ q ∈ Q, q.1 ∈ D) ∧
    (∀ c ∈ D, ∃ q ∈ Q, q.1 = c) ∧
    (∀ N : Marking X, InStar M.1 (I.interior S) D N ↔ ∀ q ∈ Q, Carries (I.interior S) N q) ∧
      ∀ W ∈ piecesIn I (I.interior S) D, Marking.IsMovePiece W := by
  have hconn := isConnected_interior X hS
  have hout : outer M.1 (I.interior S) = ∅ := eq_empty_of_forall_notMem fun c hc =>
    hc.2 (curve_subset_interior M.1 hc.1)
  have hC := isCut_union (N := M.1) (isAdapted_interior hconn M.1) (Q := Prod.fst '' Q) (by
    rintro _ ⟨q, hq, rfl⟩
    exact (hM q hq).1)
  refine ⟨_, hC, fun q hq => .inr ⟨q, hq, rfl⟩, fun c hc => ?_, fun N => (inStar_iff hM).trans
    (and_iff_right (agreeOutside_interior hconn _ _)), fun W hW => ?_⟩
  · rw [hout, empty_union] at hc
    exact hc
  · obtain ⟨q, hq⟩ := hQ
    refine ((isPieceCount X).movePiece_iff M.1 W (IsCut.isAdapted_piece hC.inStar_self hW)).2 ?_
    have h1 := ncard_inner_piece_lt (isPieceCount X) (c := q.1) (.inr ⟨q, hq, rfl⟩) (hM q hq).2.1
      hC.inStar_self hW
    have h2 := ncard_inner_interior hS M.1
    omega

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- **Markings with common pointed curves** are joined by steps which keep these curves. -/
theorem exists_chain_carries (hN : ∀ q ∈ Q, Carries (I.interior S) N.1 q) :
    Relation.ReflTransGen (fun A B : StandardMarking X => (∀ q ∈ Q, Carries (I.interior S) A.1 q) ∧
      ∃ W, Marking.IsMovePiece W ∧ (∀ q ∈ Q, ¬ q.1 ⊆ W) ∧ Marking.AgreeOutside W A.1 B.1) M N := by
  obtain ⟨D, hC, hD, -, hst, hm⟩ := exists_isCut hS hQ hk hM
  refine Relation.ReflTransGen.mono ?_ _ _ (exists_chain_inStar hS hC hC.inStar_self ((hst _).2 hN))
  rintro A B ⟨hA, -, W, hW, h⟩
  exact ⟨(hst _).1 hA, W, hm W hW, fun q hq => (IsCut.compatible hA hA hW).not_subset (hD q hq), h⟩

end Stars

omit [T2Space S] in
/-- Compatible pointed curves lie in one standard marking. -/
theorem exists_carries_pair (X : ESurface I S) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5)
    {q r : Set S × S} (hq : IsPointedCurve I q) (hr : IsPointedCurve I r)
    (h : Compat (I.interior S) q.1 r.1) :
    ∃ M : StandardMarking X, Carries (I.interior S) M.1 q ∧ Carries (I.interior S) M.1 r := by
  obtain ⟨M₀, -⟩ := exists_isStandard X hS (by omega)
  obtain ⟨N, hN⟩ := hasCompletion X hS (I.interior S) M₀
    (isAdapted_interior (isConnected_interior X hS) M₀) {q, r} ((finite_singleton _).insert _)
    (by rintro p (rfl | rfl); exacts [hq, hr]) (pairwise_pair.2 fun _ => ⟨h, h.symm⟩)
  have hst : ∀ p, Carries (I.interior S) N.1 p → Carries (I.interior S) (std N.1).1 p := fun p hp =>
    ⟨(standardise_curves N.1).symm ▸ hp.1, hp.2.1, hp.2.2.1,
      (standardise_points N.1).symm ▸ hp.2.2.2⟩
  exact ⟨std N.1, hst q (hN q (.inl rfl)), hst r (hN r (.inr rfl))⟩

omit [T2Space S] in
/-- Compatible pointed curves are the curves of a standard marking, if markings have two curves. -/
theorem exists_curves_eq_pair (X : ESurface I S) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5)
    {q r : Set S × S} (hq : IsPointedCurve I q) (hr : IsPointedCurve I r)
    (h : Compat (I.interior S) q.1 r.1) :
    ∃ M : StandardMarking X, M.1.curves = {q.1, r.1} ∧ q.2 ∈ M.1.points ∧ r.2 ∈ M.1.points := by
  obtain ⟨M, hMq, hMr⟩ := exists_carries_pair X hS hk hq hr h
  have hi : inner M.1 (I.interior S) = M.1.curves :=
    Set.ext fun c => and_iff_left_of_imp (curve_subset_interior M.1)
  have hc := ncard_inner_interior hS M.1
  rw [hi] at hc
  have hne : q.1 ≠ r.1 := fun e => disjoint_left.1 h.1 hq.2 (e ▸ hq.2)
  exact ⟨M, (eq_of_subset_of_ncard_le (pair_subset hMq.1 hMr.1)
    (by rw [ncard_pair hne]; omega) (hi ▸ finite_inner M.1 _)).symm, hMq.2.2.2, hMr.2.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- **Moves of pointed curves.**  For equal or parallel curves with points on them there is an
isotopy which carries one to the other and moves only points of a connected set away from given
curves which are compatible with both. -/
theorem exists_pointedMove (X : ESurface I S) {q q' r r' : Set S × S} (hq : IsPointedCurve I q)
    (hq' : IsPointedCurve I q') (hr : IsPointedCurve I r) (hr' : IsPointedCurve I r')
    (h : q.1 = q'.1 ∨ IsParallelIn (I.interior S) q.1 q'.1) (h1 : Compat (I.interior S) q.1 r.1)
    (h2 : Compat (I.interior S) q'.1 r.1) (h3 : Compat (I.interior S) q.1 r'.1)
    (h4 : Compat (I.interior S) q'.1 r'.1) :
    ∃ (e : S ≃ₜ S) (O : Set S), IsConnected O ∧ O ⊆ I.interior S ∧ Disjoint O r.1 ∧
      Disjoint O r'.1 ∧ Homeomorph.IsotopicThrough (Homeomorph.fixing Oᶜ) e 1 ∧ e '' q.1 = q'.1 ∧
        e q.2 = q'.2 := by
  have hZ : IsClosed (r.1 ∪ r'.1) := (hr.1.isSimpleClosedCurve.isCompact.union
    hr'.1.isSimpleClosedCurve.isCompact).isClosed
  obtain ⟨φ, a, b, s, t, hφ, hφU, hs, ht, hqs, hqt, hd⟩ : ∃ (φ : Circle × ℝ → S) (a b s t : ℝ),
      Topology.IsOpenEmbedding φ ∧ range φ ⊆ I.interior S ∧ s ∈ Ioo a b ∧ t ∈ Ioo a b ∧
        φ '' (univ ×ˢ {s}) = q.1 ∧ φ '' (univ ×ˢ {t}) = q'.1 ∧
          Disjoint (r.1 ∪ r'.1) (φ '' (univ ×ˢ Icc a b)) := by
    rcases h with h | ⟨φ, hφ⟩
    · obtain ⟨γ, hγ, hγq⟩ := hq.1.isSimpleClosedCurve
      obtain ⟨κ, hκ, -, hκ0, hκb⟩ := exists_interior_collars X (ι := Unit) (γ := fun _ => γ)
        (fun _ => hγ.continuous) (fun _ => hγ.injective) (fun i j hij => absurd rfl hij)
        fun _ z => by
          rw [← mem_compl_iff, ModelWithCorners.compl_boundary]
          exact hq.1.1 (hγq ▸ mem_range_self z)
      have hlev : κ () '' (univ ×ˢ {0}) = q.1 := by
        rw [prod_singleton, image_univ, ← range_comp, ← hγq]
        exact congrArg range (funext fun z => hκ0 () z)
      have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ (univ : Set Circle), κ () (z, t) ∉ r.1 ∪ r'.1 := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
        have hc : Continuous fun p : ℝ × Circle => κ () (p.2, p.1) :=
          (hκ ()).continuous.comp continuous_swap
        refine hc.continuousAt.eventually (hZ.isOpen_compl.mem_nhds ?_)
        have : κ () (z, 0) ∈ q.1 := hlev ▸ mem_image_of_mem _ ⟨mem_univ _, rfl⟩
        exact fun hz => hz.elim (disjoint_left.1 h1.1 this) (disjoint_left.1 h3.1 this)
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
      refine ⟨κ (), -ε, ε, 0, 0, hκ (), ?_, by simp [hε], by simp [hε], hlev, h ▸ hlev, ?_⟩
      · rintro _ ⟨p, rfl⟩
        rw [← ModelWithCorners.compl_boundary]
        exact hκb () p
      · refine disjoint_right.2 ?_
        rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        exact hball (by rwa [Real.closedBall_eq_Icc, zero_sub, zero_add]) z (mem_univ z)
    · obtain ⟨ε, hε, hd⟩ := hφ.exists_thickening hZ (disjoint_union_left.2
        ⟨hφ.disjoint_closedStrip hr.1 h1 h2.1.symm, hφ.disjoint_closedStrip hr'.1 h3 h4.1.symm⟩)
      exact ⟨φ, -ε, 1 + ε, 0, 1, hφ.isOpenEmbedding, hφ.range_subset, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, hφ.image_zero, hφ.image_one, hd⟩
  obtain ⟨⟨z, _⟩, ⟨-, rfl⟩, hz⟩ := hqs.ge hq.2
  obtain ⟨⟨w, _⟩, ⟨-, rfl⟩, hw⟩ := hqt.ge hq'.2
  obtain ⟨e, he, hes, hez⟩ := exists_bandMove hφ hs ht z w
  refine ⟨e, _, ?_, (image_subset_range φ _).trans hφU, hd.symm.mono_right subset_union_left,
    hd.symm.mono_right subset_union_right, he, by rw [← hqs, hes, hqt], by rw [← hz, hez, hw]⟩
  exact (isConnected_univ.prod (isConnected_Icc (hs.1.trans hs.2).le)).image _
    hφ.continuous.continuousOn

namespace IsFlat

variable (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0)
  (hk : 3 * g + n = 5) {q r : Set S × S} {F G : StandardMarking X → Γ}
include hθ h4 hS hk

variable (q) in
/-- The function of a pointed curve. -/
theorem exists_curveFunction : ∃ F : StandardMarking X → Γ, IsCurveFunction θ q F := by
  by_cases h : ∃ M₀ : StandardMarking X, Carries (I.interior S) M₀.1 q
  · obtain ⟨M₀, h₀⟩ := h
    obtain ⟨D, hC, -, hD, hst, hm⟩ := exists_isCut hS (singleton_nonempty q) hk (M := M₀) (by simpa)
    obtain ⟨F, hF⟩ := hθ.exists_starLabel h4 hS hC hm
    refine ⟨F, fun M N V hM _ hqV hMN => ?_⟩
    have hM' := (hst M.1).2 (by simpa)
    obtain ⟨W, hW, hVW⟩ := hC.exists_piece_of_isStepIn hM' (fun x hx => by
      rw [← ModelWithCorners.compl_boundary]
      exact notMem_boundary_of_isAdapted hMN.1 hx) hMN.1 fun c hc => by
        obtain ⟨_, rfl, rfl⟩ := hD c hc
        exact hqV
    exact hF W hW M N hM' (agreeOutside_mono (IsCut.isAdapted_piece hM' hW) hVW hMN)
  · exact ⟨1, fun _ _ _ hM => absurd ⟨_, hM⟩ h⟩

omit hθ h4 in
/-- Two functions with these differences differ by a constant on the markings with both curves. -/
theorem eq_of_curveFunction (hF : IsCurveFunction θ q F) (hG : IsCurveFunction θ r G)
    (hM : Carries (I.interior S) M.1 q ∧ Carries (I.interior S) M.1 r)
    (hN : Carries (I.interior S) N.1 q ∧ Carries (I.interior S) N.1 r) :
    F M * (G M)⁻¹ = F N * (G N)⁻¹ := by
  have hQ : ∀ {A : StandardMarking X},
      (∀ s ∈ ({q, r} : Set (Set S × S)), Carries (I.interior S) A.1 s) ↔
        Carries (I.interior S) A.1 q ∧ Carries (I.interior S) A.1 r := by simp
  have h := exists_chain_carries hS (insert_nonempty q {r}) hk (hQ.2 hM) (hQ.2 hN)
  clear hN
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hA, W, hW, hqr, hag⟩ := h
    rw [ih, hF (hQ.1 hA).1 hW (hqr q (by simp)) hag, hG (hQ.1 hA).2 hW (hqr r (by simp)) hag]
    group

/-- An isotopy carries the function of a pointed curve to that of the image, up to a constant. -/
theorem exists_image_const (hF : IsCurveFunction θ q F) (hG : IsCurveFunction θ r G)
    {h : homeoGroup X.orientation (∅ : Set S)} (hh : IsIsotopy h) (h1 : (h : S ≃ₜ S) '' q.1 = r.1)
    (h2 : (h : S ≃ₜ S) q.2 = r.2) : ∃ k : Γ, ∀ M : StandardMarking X, Carries (I.interior S) M.1 q →
      G ⟨imageMarking h M.1, isStandard_imageMarking h M.2⟩ = k * F M := by
  by_cases hex : ∃ M₀ : StandardMarking X, Carries (I.interior S) M₀.1 q
  swap
  · exact ⟨1, fun M hM => absurd ⟨M, hM⟩ hex⟩
  obtain ⟨M₀, h₀⟩ := hex
  refine ⟨G ⟨imageMarking h M₀.1, isStandard_imageMarking h M₀.2⟩ * (F M₀)⁻¹, fun M hM => ?_⟩
  have hc := exists_chain_carries hS (singleton_nonempty q) hk (M := M₀) (N := M) (by simpa)
    (by simpa)
  clear hM
  induction hc with
  | refl => rw [inv_mul_cancel_right]
  | @tail A B _ hAB ih =>
    obtain ⟨hA, W, hW, hqW, hag⟩ := hAB
    have hA := hA q rfl
    have hr : Carries (I.interior S) (imageMarking h A.1) r := by
      have hr := mem_image_of_mem (fun c => (h : S ≃ₜ S) '' c) hA.1
      rw [h1] at hr
      exact ⟨hr, curve_subset_interior (imageMarking h A.1) hr,
        h1 ▸ h2 ▸ mem_image_of_mem _ hA.2.2.1, h2 ▸ mem_image_of_mem _ hA.2.2.2⟩
    rw [hG (M := ⟨imageMarking h A.1, isStandard_imageMarking h A.2⟩)
      (N := ⟨imageMarking h B.1, isStandard_imageMarking h B.2⟩) hr
      (isMovePiece_image (h : S ≃ₜ S) hW)
      (fun hs => hqW q rfl ((image_subset_image_iff (h : S ≃ₜ S).injective).1 (h1.trans_subset hs)))
      (agreeOutside_imageMarking h hag), hθ.stepLabel_image h4 hS hh hW hag rfl rfl, ih,
      hF hA hW (hqW q rfl) hag, mul_assoc]

/-- An isotopy which moves only points of a connected set away from a pointed curve keeps its
function. -/
theorem eq_of_isotopicThrough (hF : IsCurveFunction θ q F) (hM : Carries (I.interior S) M.1 q)
    {O : Set S} (hO : IsConnected O) (hOI : O ⊆ I.interior S) (hOq : Disjoint O q.1) {e : S ≃ₜ S}
    (he : Homeomorph.IsotopicThrough (Homeomorph.fixing Oᶜ) e 1) (hN : Marking.IsImage e M.1 N.1) :
    F N = F M := by
  obtain ⟨D, hC, hD, hD', -, hm⟩ := exists_isCut hS (singleton_nonempty q) hk (M := M) (by simpa)
  obtain ⟨W, hW, hOW⟩ := hC.exists_piece_superset hO hOI fun x hx => mem_region.2
    ⟨by rw [← mem_compl_iff, ModelWithCorners.compl_boundary]; exact hOI hx, fun c hc hxc => by
      obtain ⟨_, rfl, rfl⟩ := hD' c hc
      exact disjoint_left.1 hOq hx hxc⟩
  obtain ⟨hag, h1⟩ := hθ.stepLabel_eq_one h4 hS (hm W hW) (IsCut.isAdapted_piece hC.inStar_self hW)
    (he.mono_group fun f hf x hx => hf x fun h => hx (hOW h)) hN
  rw [hF hM (hm W hW) ((IsCut.compatible hC.inStar_self hC.inStar_self hW).not_subset (hD q rfl))
    hag, h1, mul_one]

/-- **Labels and curves.**  Flat labels of the moves of a surface whose markings have two curves are
given by functions for the pointed curves, which differ by constants on common markings. -/
theorem exists_curveLabel : ∃ F t, IsCurveLabel θ F t := by
  classical
  choose F hF using hθ.exists_curveFunction h4 hS hk
  let t : Set S × S → Set S × S → Γ := fun q r =>
    if h : ∃ M : StandardMarking X, Carries (I.interior S) M.1 q ∧ Carries (I.interior S) M.1 r then
      F q h.choose * (F r h.choose)⁻¹ else 1
  have ht : ∀ {q r : Set S × S} {M : StandardMarking X}, Carries (I.interior S) M.1 q →
      Carries (I.interior S) M.1 r → t q r = F q M * (F r M)⁻¹ := fun {q r M} hq hr => by
    have hex : ∃ M : StandardMarking X,
        Carries (I.interior S) M.1 q ∧ Carries (I.interior S) M.1 r := ⟨M, hq, hr⟩
    simp only [t, dif_pos hex]
    exact eq_of_curveFunction hS hk (hF q) (hF r) hex.choose_spec ⟨hq, hr⟩
  refine ⟨F, t, hF, fun hq hr => by rw [ht hq hr, inv_mul_cancel_right],
    fun {q q' r r'} hq hq' hr hr' h h1 h2 h3 h4' => ?_⟩
  obtain ⟨e, O, hO, hOI, hOr, hOr', he, heq, hep⟩ :=
    exists_pointedMove X hq hq' hr hr' h h1 h2 h3 h4'
  have hb : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) e 1 :=
    he.mono_group fun f hf x hx => hf x fun h => by
      have := hOI h
      rw [← ModelWithCorners.compl_boundary] at this
      exact this hx
  let k : homeoGroup X.orientation (∅ : Set S) := ⟨e, mem_homeoGroup_of_isotopic hb⟩
  obtain ⟨x, hx⟩ := hθ.exists_image_const h4 hS hk (hF q) (hF q') (h := k) hb heq hep
  have key : ∀ s : Set S × S, IsPointedCurve I s → Compat (I.interior S) q.1 s.1 → Disjoint O s.1 →
      t q s * t s q' = x⁻¹ := by
    intro s hs hqs hOs
    obtain ⟨M, hMq, hMs⟩ := exists_carries_pair X hS hk hq hs hqs
    let M' : StandardMarking X := ⟨imageMarking k M.1, isStandard_imageMarking k M.2⟩
    have hes : ∀ y ∈ s.1, e y = y := fun y hy => he.mem_left y fun h => disjoint_left.1 hOs h hy
    have hM's : Carries (I.interior S) M'.1 s := by
      refine ⟨?_, hMs.2.1, hMs.2.2.1, ?_⟩
      · have := mem_image_of_mem (fun c => e '' c) hMs.1
        rwa [show e '' s.1 = s.1 from (image_congr hes).trans (image_id' _)] at this
      · have := mem_image_of_mem e hMs.2.2.2
        rwa [hes _ hMs.2.2.1] at this
    have hM'q : Carries (I.interior S) M'.1 q' := by
      have hc := mem_image_of_mem (fun c => e '' c) hMq.1
      rw [heq] at hc
      exact ⟨hc, hq'.1.1, hq'.2, hep ▸ mem_image_of_mem e hMq.2.2.2⟩
    rw [ht hMq hMs, ht hM's hM'q, hx M hMq, hθ.eq_of_isotopicThrough h4 hS hk (hF s) (N := M') hMs
      hO hOI hOs he (isImage_imageMarking k M.1)]
    group
  rw [key r hr h1 hOr, key r' hr' h3 hOr']

end IsFlat

end AdditionalLemmas.Lego
