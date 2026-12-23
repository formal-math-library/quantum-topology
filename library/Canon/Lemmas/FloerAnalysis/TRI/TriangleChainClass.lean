/-
The class of triangles that break at the three vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BrokenEnd
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck

/-!
# The class of a broken triangle

A sequence of triangles that converges on compact sets away from the vertices to a triangle and
breaks at each vertex into a chain of discs has, from some index on, the class obtained from that
of the limit by splicing in the classes of the discs of the chains (Ozsváth and Szabó, proof of
Theorem 8.12).  The class is described by an induction principle: a property of classes that holds
of the limit and passes to the splices with the discs of the chains holds of the class of the
sequence.  It applies to the indices and multiplicities, which add under the splices, and to the
formal sums that count broken triangles.  The property may also depend on how many discs have been
spliced in; if none has, the sequence converges uniformly to the limit, and if one, it breaks
once, at one vertex.

## Main results

* `FloerAnalysis.exists_models_of_chains`: models of one class, with the count of discs.
* `FloerAnalysis.exists_class_count_of_chains`: the class of the sequence, with the count of discs.
* `FloerAnalysis.exists_class_of_chains`: with the distinction between none and some.
-/

open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X]

/-- The ends of a disc that is the path of a line, read off from the limits of the path. -/
theorem ends_of_endSlice {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : -σ = 1 ∨ -σ = -1)
    (D : C(Metric.closedBall (0 : ℂ) 1, X)) {g g₁ : C(Icc (0 : ℝ) 1, X)}
    (hbot : Tendsto (endSlice 1 σ D) atBot (𝓝 g)) (htop : Tendsto (endSlice 1 σ D) atTop (𝓝 g₁)) :
    g = ContinuousMap.const _ (D (endVertex 1 (-σ) hσ')) ∧
      g₁ = ContinuousMap.const _ (D (endVertex 1 σ hσ)) :=
  ⟨tendsto_nhds_unique (hbot.comp tendsto_neg_atTop_atBot)
      ((tendsto_endSlice 1 hσ' D).congr fun t => (endSlice_neg 1 σ D t).symm),
    tendsto_nhds_unique htop (tendsto_endSlice 1 hσ D)⟩

/-- Constant arcs are equal only at equal points. -/
theorem eq_of_const_eq {p q : X}
    (h : ContinuousMap.const (Icc (0 : ℝ) 1) p = ContinuousMap.const _ q) : p = q :=
  congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c 0) h

/-- A path of slices that is not constant comes from a disc that is not constant. -/
theorem exists_apply_ne {σ : ℝ} {D : C(Metric.closedBall (0 : ℂ) 1, X)} {p : X}
    (h : ∃ t, endSlice 1 σ D t ≠ ContinuousMap.const _ p) : ∃ z, D z ≠ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := h
  exact ht (ContinuousMap.ext fun s => hcon _)

variable {Ta Tb Tc : Set X} {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {U : C(Metric.closedBall (0 : ℂ) 1, X)} {x y v x' y' v' : X}

open CornerBreaking in
/-- **Models of a broken triangle.**  Maps of the disc that converge away from the vertices to a
triangle and break there into chains are uniformly close to triangles of one class, obtained from
that of the limit by splicing in the classes of the discs; the maps themselves need not be
triangles.  If there is no disc, they converge uniformly to the limit, and if there is one, they
break once. -/
theorem exists_models_of_chains
    (hU : IsWhitneyTriangle Ta Tb Tc x' y' v' U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line₁ Line₂ Line₃ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₃ : Chain Line₃ (fun n => endSlice 1 1 (f n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Ta Tc p p' D ∧ endSlice 1 1 D = w)
    (R : ℕ → ∀ p q m : X, TriangleClass Ta Tb Tc p q m → Prop)
    (hR : R 0 x' y' v' (Quot.mk _ ⟨U, hU⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ z, D z ≠ p') →
        R b p' q m c → R (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ z, D z ≠ q') →
        R b p q' m c → R (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tc m' m D) c, Line₃ (endSlice 1 1 D) → (∃ z, D z ≠ m') →
        R b p q m' c → R (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b : ℕ) (c : TriangleClass Ta Tb Tc x y v), R b x y v c ∧
      (∃ M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X),
        (∀ n, ∃ h : IsWhitneyTriangle Ta Tb Tc x y v (M n),
          (Quot.mk _ ⟨M n, h⟩ : TriangleClass Ta Tb Tc x y v) = c) ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ z, dist (f n z) (M n z) ≤ δ) ∧
      (b = 0 → TendstoUniformly (fun n => ⇑(f n)) U atTop) ∧
      (b = 1 →
        (BreaksOnceAt 1 (σ := -1) (Or.inr rfl) Line₁ f U a (ContinuousMap.const _ x) ∧
          y = y' ∧ v = v') ∨
        (BreaksOnceAt circleNegI (σ := -1) (Or.inr rfl) Line₂ f U a (ContinuousMap.const _ y) ∧
          x = x' ∧ v = v') ∨
        (BreaksOnceAt 1 (σ := 1) (Or.inl rfl) Line₃ f U a (ContinuousMap.const _ v) ∧
          x = x' ∧ y = y')) := by
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm' : -(-1 : ℝ) = 1 ∨ -(-1 : ℝ) = -1 := Or.inl (neg_neg 1)
  have hp' : -(1 : ℝ) = 1 ∨ -(1 : ℝ) = -1 := Or.inr rfl
  have hρ₁ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hρ₂ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  -- the three vertices
  set P₁ := endVertex 1 (-1) hm with hP₁
  set P₂ := endVertex circleNegI (-1) hm with hP₂
  set P₃ := endVertex 1 1 hp with hP₃
  have e₁ : U P₁ = x' := hU.1 _ (by simp [hP₁, endVertex])
  have e₂ : U P₂ = y' := hU.2.1 _ (by simp [hP₂, endVertex, circleNegI])
  have e₃ : U P₃ = v' := hU.2.2.1 _ (by simp [hP₃, endVertex])
  have n₂₁ : P₂ ≠ P₁ := fun e => by
    simpa [hP₁, hP₂, endVertex, circleNegI] using
      congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) e
  have n₃₁ : P₃ ≠ P₁ := fun e => by
    have := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im) e
    simp [hP₁, hP₃, endVertex] at this
    norm_num at this
  have n₃₂ : P₃ ≠ P₂ := fun e => by
    simpa [hP₂, hP₃, endVertex, circleNegI] using
      congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) e
  have hset : {z : Metric.closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} =
      {P₁, P₂, P₃} := by
    ext z
    simp [hP₁, hP₂, hP₃, Subtype.ext_iff, endVertex, circleNegI]
  have hnear₀ : ConvergesOff f (fun _ => U) (insert P₁ {P₂, P₃}) :=
    convergesOff_of_compacts fun K hK hd => hloc K hK (by rw [hset]; exact hd)
  have hW₀ : ∀ p, ∃ W ∈ 𝓝 p, ∀ᶠ _n : ℕ in atTop, ∀ z ∈ W, U z = U z := fun p =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩
  -- the first vertex
  obtain ⟨⟨p, b₁, c₁, hc₁R⟩, M₁, hM₁, hnear₁, hkeep₁, -, hnil₁, hone₁⟩ :=
    exists_brokenModel hm (d₀ := 1) (len := fun k => k.2.1)
    (K := Σ' (p : X) (b : ℕ), {c : TriangleClass Ta Tb Tc p y' v' // R b p y' v' c})
    (C := fun g k M => g = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ h : IsWhitneyTriangle Ta Tb Tc k.1 y' v' M,
        (Quot.mk _ ⟨M, h⟩ : TriangleClass Ta Tb Tc k.1 y' v') = k.2.2.1)
    (fun g g₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, p₁, p₂, hD, rfl⟩ := hL₁ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hm hm' D hbot htop
      obtain ⟨p, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.2.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨p₁, b + 1, _, h₁ b p₁ p y' v' D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d τ hd _ => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, h, -, -, hs⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ₁ hd τ
      have hn := h.fits_first.eq_node (boundaryIn_discBoundary.2 hD)
        (boundaryIn_triangleBoundary.2 hMt)
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        h.isWhitneyTriangle_first hD hMt hn, ?_⟩, hs D M hn⟩
      exact (spliceFirst_eq h hD hMt hn).symm.trans (congrArg (spliceFirst _) hMc))
    ha.le (U := U) (by rw [← hP₁, e₁]; exact hc₁) ⟨x', 0, _, hR⟩
    (fun _ => ⟨congrArg _ e₁, fun _ => rfl, hU, rfl⟩) hnear₀ (hW₀ P₁)
  obtain rfl : x = p := eq_of_const_eq (hM₁ 0).1
  -- the second vertex
  obtain ⟨⟨q, b₂, c₂, hc₂R⟩, M₂, hM₂, hnear₂, hkeep₂, hle₂, hnil₂, hone₂⟩ :=
    exists_brokenModel hm (d₀ := 1) (len := fun k => k.2.1)
    (K := Σ' (q : X) (b : ℕ), {c : TriangleClass Ta Tb Tc x q v' // R b x q v' c})
    (C := fun g k M => g = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ h : IsWhitneyTriangle Ta Tb Tc x k.1 v' M,
        (Quot.mk _ ⟨M, h⟩ : TriangleClass Ta Tb Tc x k.1 v') = k.2.2.1)
    (fun g g₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, q₁, q₂, hD, rfl⟩ := hL₂ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hm hm' D hbot htop
      obtain ⟨q, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.2.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨q₁, b + 1, _, h₂ b x q₁ q v' D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d τ hd _ => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, h, -, -, hs⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ₂ hd τ
      have hn := h.fits_second.eq_node (boundaryIn_discBoundary.2 hD)
        (boundaryIn_triangleBoundary.2 hMt)
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        h.isWhitneyTriangle_second hD hMt hn, ?_⟩, hs D M hn⟩
      exact (spliceSecond_eq h hD hMt hn).symm.trans (congrArg (spliceSecond _) hMc))
    ha.le (U := U) (by rw [← hP₂, e₂]; exact hc₂) ⟨y', b₁, c₁, hc₁R⟩
    (fun n => ⟨congrArg _ e₂, (hM₁ n).2⟩) hnear₁
    (exists_nhds_eq_of_keep n₂₁ hkeep₁ (hW₀ P₂))
  obtain rfl : y = q := eq_of_const_eq (hM₂ 0).1
  -- the third vertex
  obtain ⟨⟨m, b₃, c₃, hc₃R⟩, M₃, hM₃, hnear₃, -, hle₃, hnil₃, hone₃⟩ :=
    exists_brokenModel hp (d₀ := 1) (len := fun k => k.2.1)
    (P := (∅ : Set (Metric.closedBall (0 : ℂ) 1)))
    (K := Σ' (m : X) (b : ℕ), {c : TriangleClass Ta Tb Tc x y m // R b x y m c})
    (C := fun g k M => g = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ h : IsWhitneyTriangle Ta Tb Tc x y k.1 M,
        (Quot.mk _ ⟨M, h⟩ : TriangleClass Ta Tb Tc x y k.1) = k.2.2.1)
    (fun g g₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, m₁, m₂, hD, rfl⟩ := hL₃ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hp hp' D hbot htop
      obtain ⟨m, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.2.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨m₂, b + 1, _, h₃ b x y m₂ m D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d τ hd _ => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, h, -, -, hs⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hd τ
      have hn := h.fits_third.eq_node (boundaryIn_triangleBoundary.2 hMt)
        (boundaryIn_discBoundary.2 hD)
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        h.isWhitneyTriangle_third hMt hD hn, ?_⟩, hs D M hn⟩
      exact (spliceThird_eq h hMt hD hn).symm.trans (congrArg (fun e => spliceThird e _) hMc))
    ha.le (U := U) (by rw [← hP₃, e₃]; exact hc₃) ⟨v', b₂, c₂, hc₂R⟩
    (fun n => ⟨congrArg _ e₃, (hM₂ n).2⟩) (by rw [← hP₃, insert_empty_eq]; exact hnear₂)
    (exists_nhds_eq_of_keep n₃₂ hkeep₂ (exists_nhds_eq_of_keep n₃₁ hkeep₁ (hW₀ P₃)))
  obtain rfl : v = m := eq_of_const_eq (hM₃ 0).1
  refine ⟨b₃, c₃, hc₃R, ⟨M₃, fun n => (hM₃ n).2.2, fun δ hδ => hnear₃.eventually_dist_le hδ⟩,
    fun hb => ?unif, fun hb => ?once⟩
  case once =>
    have hcases : b₁ ≤ b₂ ∧ b₂ ≤ b₃ := ⟨hle₂, hle₃⟩
    rcases Nat.eq_zero_or_pos b₁ with h1 | h1
    · obtain ⟨g₁, n₁⟩ := hnil₁ h1
      have h0 : ConvergesOff f (fun _ => U) {P₂, P₃} := hnear₀.of_nil hm n₁
      rcases Nat.eq_zero_or_pos b₂ with h2 | h2
      · obtain ⟨g₂, n₂⟩ := hnil₂ (by dsimp only; omega)
        refine Or.inr (Or.inr ⟨⟨?_, ?_⟩, (eq_of_const_eq g₁).trans e₁,
          (eq_of_const_eq g₂).trans e₂⟩)
        · exact ConvergesOff.of_nil hm (by simpa using h0) n₂
        · obtain ⟨τ, w, hw⟩ := hone₃ (by dsimp only; omega)
          exact ⟨τ, w, hw⟩
      · obtain ⟨g₃, n₃⟩ := hnil₃ (by dsimp only; omega)
        refine Or.inr (Or.inl ⟨⟨?_, ?_⟩, (eq_of_const_eq g₁).trans e₁,
          (eq_of_const_eq g₃).trans e₃⟩)
        · exact ConvergesOff.of_nil hp (by rwa [Set.pair_comm] at h0) n₃
        · obtain ⟨τ, w, hw⟩ := hone₂ (by dsimp only; omega)
          exact ⟨τ, w, hw⟩
    · obtain ⟨g₂, n₂⟩ := hnil₂ (by dsimp only; omega)
      obtain ⟨g₃, n₃⟩ := hnil₃ (by dsimp only; omega)
      refine Or.inl ⟨⟨?_, ?_⟩, (eq_of_const_eq g₂).trans e₂, (eq_of_const_eq g₃).trans e₃⟩
      · have h1' : ConvergesOff f (fun _ => U) (insert P₂ (insert P₃ ({P₁} : Set _))) := by
          rwa [Set.pair_comm P₃ P₁, Set.insert_comm P₂ P₁]
        exact (h1'.of_nil hm n₂).of_nil hp n₃
      · obtain ⟨τ, w, hw⟩ := hone₁ (by dsimp only; omega)
        exact ⟨τ, w, hw⟩
  case unif =>
    refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
    filter_upwards [hnear₃.eventually_dist_le (half_pos hδ)] with n hn z
    rw [← (hM₃ n).2.1 hb, dist_comm]
    exact (hn z).trans_lt (half_lt_self hδ)

open CornerBreaking in
/-- **The class of a broken triangle.**  From some index on the triangles have one class, and it
is obtained from that of the limit by splicing in the classes of the discs of the three chains;
if there is no disc, they converge uniformly to the limit, and if there is one, they break
once. -/
theorem exists_class_count_of_chains [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    (hf : ∀ n, IsWhitneyTriangle Ta Tb Tc x y v (f n))
    (hU : IsWhitneyTriangle Ta Tb Tc x' y' v' U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line₁ Line₂ Line₃ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₃ : Chain Line₃ (fun n => endSlice 1 1 (f n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Ta Tc p p' D ∧ endSlice 1 1 D = w)
    (R : ℕ → ∀ p q m : X, TriangleClass Ta Tb Tc p q m → Prop)
    (hR : R 0 x' y' v' (Quot.mk _ ⟨U, hU⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ z, D z ≠ p') →
        R b p' q m c → R (b + 1) p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ z, D z ≠ q') →
        R b p q' m c → R (b + 1) p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tc m' m D) c, Line₃ (endSlice 1 1 D) → (∃ z, D z ≠ m') →
        R b p q m' c → R (b + 1) p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b : ℕ) (c : TriangleClass Ta Tb Tc x y v), R b x y v c ∧
      (∀ᶠ n in atTop, (Quot.mk _ ⟨f n, hf n⟩ : TriangleClass Ta Tb Tc x y v) = c) ∧
      (b = 0 → TendstoUniformly (fun n => ⇑(f n)) U atTop) ∧
      (b = 1 →
        (BreaksOnceAt 1 (σ := -1) (Or.inr rfl) Line₁ f U a (ContinuousMap.const _ x) ∧
          y = y' ∧ v = v') ∨
        (BreaksOnceAt circleNegI (σ := -1) (Or.inr rfl) Line₂ f U a (ContinuousMap.const _ y) ∧
          x = x' ∧ v = v') ∨
        (BreaksOnceAt 1 (σ := 1) (Or.inl rfl) Line₃ f U a (ContinuousMap.const _ v) ∧
          x = x' ∧ y = y')) := by
  obtain ⟨b, c, hc, ⟨M, hM, hnear⟩, h0, h1'⟩ := exists_models_of_chains hU hloc ha hc₁ hc₂ hc₃
    hL₁ hL₂ hL₃ R hR h₁ h₂ h₃
  refine ⟨b, c, hc, ?_, h0, h1'⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  filter_upwards [hnear _ (half_pos hε)] with n hn
  obtain ⟨hMt, hMc⟩ := hM n
  exact (triangleClass_eq_of_close hN (hf n) hMt fun z =>
    hεN ((hn z).trans_lt (half_lt_self hε))).trans hMc

open CornerBreaking in
/-- **The class of a broken triangle, by whether a disc is spliced in.**  The property of classes
distinguishes only none from some. -/
theorem exists_class_of_chains [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    (hf : ∀ n, IsWhitneyTriangle Ta Tb Tc x y v (f n))
    (hU : IsWhitneyTriangle Ta Tb Tc x' y' v' U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line₁ Line₂ Line₃ : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₁ : Chain Line₁ (fun n => endSlice 1 (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₂ : Chain Line₂ (fun n => endSlice circleNegI (-1) (f n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₃ : Chain Line₃ (fun n => endSlice 1 1 (f n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    (hL₁ : ∀ w, Line₁ w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line₂ w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line₃ w → ∃ D p p', IsWhitneyDisk Ta Tc p p' D ∧ endSlice 1 1 D = w)
    (R : Bool → ∀ p q m : X, TriangleClass Ta Tb Tc p q m → Prop)
    (hR : R false x' y' v' (Quot.mk _ ⟨U, hU⟩))
    (h₁ : ∀ b p p' q m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line₁ (endSlice 1 (-1) D) → (∃ z, D z ≠ p') →
        R b p' q m c → R true p q m (spliceFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line₂ (endSlice 1 (-1) D) → (∃ z, D z ≠ q') →
        R b p q' m c → R true p q m (spliceSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tc m' m D) c, Line₃ (endSlice 1 1 D) → (∃ z, D z ≠ m') →
        R b p q m' c → R true p q m (spliceThird c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b : Bool) (c : TriangleClass Ta Tb Tc x y v), R b x y v c ∧
      (∀ᶠ n in atTop, (Quot.mk _ ⟨f n, hf n⟩ : TriangleClass Ta Tb Tc x y v) = c) ∧
      (b = false → TendstoUniformly (fun n => ⇑(f n)) U atTop) := by
  obtain ⟨n, c, hc, hev, h0, -⟩ := exists_class_count_of_chains hN hopen hdiag hf hU hloc ha hc₁
    hc₂ hc₃ hL₁ hL₂ hL₃ (fun n => R (decide (n ≠ 0))) hR
    (fun b p p' q m D hD c hw hne hc => h₁ _ p p' q m D hD c hw hne hc)
    (fun b p q q' m D hD c hw hne hc => h₂ _ p q q' m D hD c hw hne hc)
    (fun b p q m m' D hD c hw hne hc => h₃ _ p q m m' D hD c hw hne hc)
  exact ⟨_, c, hc, hev, fun hb => h0 (not_not.1 (of_decide_eq_false hb))⟩

end FloerAnalysis
