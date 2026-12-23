/-
Two ways to the admissibility of triples: isotopies off a witness, and winding.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.SingleCrossing

/-!
# Witnesses for triples

On a Heegaard surface the pairing of a class is one additive function of the coefficients along
one family of cuts.  For a pair admitted for the class a set meeting every region is a witness,
which stays one while a family moves off it; then the triple of the move is admissible.  A family
wound often enough round finitely many others makes with each two of them an admissible triple.

## Main definitions

* `FloerAnalysis.Isotopy.IsPairingFunction`: the pairing as a function of the coefficients.
* `FloerAnalysis.Isotopy.HasWindingPaths`: short paths crossing one cut often and no other.

## Main results

* `FloerAnalysis.Isotopy.isPairingWitness_of_admissible`: a witness of an admissible pair.
* `FloerAnalysis.Isotopy.isAdmissibleForPairings_of_witness`: moves off a witness.
* `FloerAnalysis.Isotopy.isAdmissibleForPairings_of_windingPaths`: wound families.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open HeegaardFloer (Flavour)

noncomputable section

namespace FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily SpinAdmissible MOV

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- For each cut and sign a path from `w` to a point of `Q` in `U` crosses that cut `N` times
with the sign and the other cuts not at all. -/
def HasWindingPaths (F : CutFamily X (Fin n)) (w : X) (U Q : Set X) (N : ℕ) : Prop :=
  ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ Q, ∃ γ : Path w y, (∀ t, γ t ∈ U) ∧
    crossing (F.isCut i) γ = e * N ∧ ∀ j, j ≠ i → crossing (F.isCut j) γ = 0

/-- A lift whose value vanishes off the two families has no coefficient on the first. -/
theorem coeff_eq_zero_of_value_eq_zero {F G : CutFamily X (Fin n)}
    (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ G.union)) {v u : Fin n → ℤ} {L : C(X, ℝ)}
    (h : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = 0) : v = 0 := by
  funext i
  obtain ⟨p, hp⟩ := (F.isConnected i).nonempty
  obtain ⟨q, -, hq, hqG⟩ := mem_closure_iff.1 (hF i hp) univ isOpen_univ (mem_univ p)
  refine coeff_eq_of_localLift (F := F) (G := G) (φ := fun _ => 0) (n := v) (n' := 0) (m := u)
    (m' := 0) (E := L) (E' := fun _ => 0) isOpen_univ L.continuous.continuousOn
    continuousOn_const (fun x _ hx => ?_) (fun x _ _ => by simp) hq (mem_univ q) hqG
  have := h x hx
  rw [liftValue] at this
  push_cast
  linarith

/-- A multiple of the sum of the absolute values bounds an additive function. -/
theorem exists_nat_forall_abs_le (h : (Fin n → ℤ) →+ ℝ) :
    ∃ C : ℕ, ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)| := by
  classical
  refine ⟨⌈∑ i, |h (Pi.single i 1)|⌉₊, fun v => ?_⟩
  have hsum : h v = ∑ i, (v i : ℝ) * h (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum
    (f := fun i => |h (Pi.single i 1)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Nat.le_ceil _)) (abs_nonneg _)

variable [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
  {M : Type} [TopologicalSpace M] {ι : X → M} {f : Flavour} {h : (Fin n → ℤ) →+ ℝ}

section Abstract

variable {a b c : Fin n → Circle → X} {F G : CutFamily X (Fin n)} {w : X} {Q : Set X}

omit [CompactSpace X] [ConnectedSpace X] in
/-- **A set meeting every region of an admissible pair is a witness.** -/
theorem isPairingWitness_of_admissible (hι : IsEmbedding ι) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b)
    (hmeet : ∀ x ∉ F.union ∪ G.union,
      ∃ q ∈ Q, q ∈ connectedComponentIn (univ \ (F.union ∪ G.union)) x)
    {R : Set M} (hR : R = ι '' (F.union ∪ G.union)ᶜ) {c₁ : (M → ℤ) → ℤ → Prop}
    (hc : ∀ φ k v u L, IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) → c₁ φ k → (k : ℝ) = h v)
    (hex : ∀ φ, Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ → ∃ k, c₁ φ k)
    (hadm : ∀ φ, Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ → (∃ y ∈ R, φ y ≠ 0) → ∀ k, c₁ φ k →
      ((-1 : ℤ) ∈ f.levels → ∀ m : ℕ, k = 2 * m → ∃ y ∈ R, (m : ℤ) < φ y) ∧
      ((-1 : ℤ) ∉ f.levels → k = 0 → (∃ y ∈ R, 0 < φ y) ∧ ∃ y ∈ R, φ y < 0)) :
    IsPairingWitness f h F G {w} Q := by
  classical
  intro v u L hL hv
  obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
  set φ : M → ℤ := Function.extend ι ψ 0
  have hφ : ∀ x, φ (ι x) = ψ x := fun x => hι.injective.extend_apply _ _ x
  have hper : Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ := by
    rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
      ← hF, ← hG]
    exact Diag.isPeriodicDomain_image hι ((funext hφ : φ ∘ ι = ψ).symm ▸ hψ)
  obtain ⟨k, hk⟩ := hex φ hper
  have hkv : (k : ℝ) = h v := hc φ k v u L hL (fun x _ => by rw [hφ, hψv]) hk
  have hX := exists_crossingCharts ha hb hab hF hG
  have hne : ∃ y ∈ R, φ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv (coeff_eq_zero_of_value_eq_zero (subset_closure_sdiff_union hX) (u := u) (L := L)
      fun x hx => ?_)
    rw [hψv, ← hφ, hcon (ι x) (hR ▸ mem_image_of_mem ι hx), Int.cast_zero]
  have key : ∀ y ∈ R, ∃ q ∈ Q, liftValue F G v u L q = φ y := by
    intro y hy
    rw [hR] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨q, hq, hqx⟩ := hmeet x hx
    exact ⟨q, hq, by rw [hψv, hφ, hψ.1 x ⟨mem_univ x, hx⟩ q hqx]⟩
  obtain ⟨hS, hW⟩ := hadm φ hper hne k hk
  refine ⟨fun hf m hm => ?_, fun hf h0 => ?_⟩
  · obtain ⟨y, hy, hlt⟩ := hS hf m (by rw [← hkv] at hm; exact_mod_cast hm)
    obtain ⟨q, hq, hqy⟩ := key y hy
    exact ⟨q, hq, by rw [hqy]; exact_mod_cast hlt⟩
  · obtain ⟨⟨y, hy, hlt⟩, y', hy', hlt'⟩ := hW hf (by rw [← hkv] at h0; exact_mod_cast h0)
    obtain ⟨q, hq, hqy⟩ := key y hy
    obtain ⟨q', hq', hqy'⟩ := key y' hy'
    exact ⟨⟨q, hq, by rw [hqy]; exact_mod_cast hlt⟩, q', hq', by rw [hqy']; exact_mod_cast hlt'⟩

omit [CompactSpace X] [ConnectedSpace X] in
/-- **An isotopy off a witness makes an admissible triple.**  The moved family is the comap of
the cuts at the end of the isotopy. -/
theorem isAdmissibleForPairings_of_witness (hι : IsEmbedding ι) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b) {e : unitInterval → X ≃ₜ X}
    (he : Continuous fun p : unitInterval × X => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hfix : ∀ y ∈ ({w} ∪ Q : Set X), ∀ t, e t y = y)
    (hH : (G.comap (e 1)).union = Manifold3.circleSet c)
    (hw : w ∉ F.union ∪ G.union ∪ (G.comap (e 1)).union)
    (hQ : Q ⊆ (F.union ∪ G.union ∪ (G.comap (e 1)).union)ᶜ)
    {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
    (h₁ : ∀ φ k v u L, IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) → c₁ φ k → (k : ℝ) = h v)
    (h₂ : ∀ φ k, c₂ φ k → k = 0)
    (h₃ : ∀ φ k v u L, IsPeriodicLift F (G.comap (e 1)) {w} v u L →
      (∀ x ∉ F.union ∪ (G.comap (e 1)).union, liftValue F (G.comap (e 1)) v u L x = φ (ι x)) →
        c₃ φ k → (k : ℝ) = h v)
    (hadm : Manifold3.IsAdmissibleDiagram univ b c {w})
    (hwit : IsPairingWitness f h F G {w} Q) :
    IsAdmissibleForPairings (range ι) (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun i => ι ∘ c i)
      (ι w) c₁ c₂ c₃ f := by
  refine isAdmissibleForPairings_of_sums hι ha hb hc hab hbc hac hF hG hH hw hQ h₁ h₂ h₃ hadm
    fun v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃ hL₁ hL₂ hL₃ hv => ?_
  have hFr : F.comap (Homeomorph.refl X) = F := F.comap_eq_self fun _ => rfl
  have hGr : G.comap (Homeomorph.refl X) = G := G.comap_eq_self fun _ => rfl
  have h0 : G.comap (e 0) = G := G.comap_eq_self he0
  have hb0 : ∀ y ∈ ({w} : Set X), ∀ t, (Homeomorph.refl X) y = y ∧ e t y = y := fun y hy t =>
    ⟨rfl, hfix y (Or.inl hy) t⟩
  obtain ⟨L₃', hL₃', hv₃⟩ := exists_periodicLift_move (e := fun _ => Homeomorph.refl X) (F := F)
    (G := G) continuous_snd he hb0 1 0 (by rwa [hFr])
  rw [hFr, h0] at hL₃'
  simp only [hFr, h0] at hv₃
  obtain ⟨L₂', hL₂', hv₂⟩ := exists_periodicLift_move (e := fun _ => Homeomorph.refl X) (F := G)
    (G := G) continuous_snd he hb0 1 0 (by rwa [hGr])
  rw [hGr, h0] at hL₂'
  simp only [hGr, h0] at hv₂
  have hsum : IsPeriodicLift F G {w} (v₁ + v₃) (u₁ + w₃ + (u₂ + w₂)) (L₁ + L₃' + L₂') := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · rw [CutFamily.combo_add, CutFamily.combo_add, CutFamily.combo_add, CutFamily.combo_add,
        ContinuousMap.add_apply, ContinuousMap.add_apply,
        AddCircle.coe_add (p := (1 : ℝ)) (L₁ x + L₃' x), AddCircle.coe_add (p := (1 : ℝ)) (L₁ x),
        ← hL₁.1 x, ← hL₃'.1 x, ← hL₂'.1 x]
      simp only [← AddCircle.coe_add]
      congr 1
      ring
    · have e₁ := hL₁.2 y hy
      have e₂ := hL₂'.2 y hy
      have e₃ := hL₃'.2 y hy
      simp only [liftValue, CutFamily.combo_add, ContinuousMap.add_apply] at e₁ e₂ e₃ ⊢
      linarith
  refine (hwit _ _ _ hsum hv).congr fun q hq => ?_
  have hfq : ∀ t, (Homeomorph.refl X) q = q ∧ e t q = q := fun t => ⟨rfl, hfix q (Or.inr hq) t⟩
  rw [← hv₂ q hfq, ← hv₃ q hfq]
  simp only [liftValue, CutFamily.combo_add, ContinuousMap.add_apply]
  ring

omit [CompactSpace X] [ConnectedSpace X] in
/-- **A wound family makes admissible triples** with each two families off the winding paths. -/
theorem isAdmissibleForPairings_of_windingPaths (hι : IsEmbedding ι) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) {H : CutFamily X (Fin n)} (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b) (hH : H.union = Manifold3.circleSet c)
    {U : Set X} (hUG : Disjoint U G.union) (hUH : Disjoint U H.union)
    (hw : w ∉ F.union ∪ G.union ∪ H.union)
    (hQ : Q ⊆ (F.union ∪ G.union ∪ H.union)ᶜ)
    {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
    (h₁ : ∀ φ k v u L, IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) → c₁ φ k → (k : ℝ) = h v)
    (h₂ : ∀ φ k, c₂ φ k → k = 0)
    (h₃ : ∀ φ k v u L, IsPeriodicLift F H {w} v u L →
      (∀ x ∉ F.union ∪ H.union, liftValue F H v u L x = φ (ι x)) → c₃ φ k → (k : ℝ) = h v)
    (hadm : Manifold3.IsAdmissibleDiagram univ b c {w})
    {C N : ℕ} (hC : ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)|) (hN : C * n < N)
    (hpaths : HasWindingPaths F w U Q N) :
    IsAdmissibleForPairings (range ι) (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun i => ι ∘ c i)
      (ι w) c₁ c₂ c₃ f := by
  classical
  refine isAdmissibleForPairings_of_sums hι ha hb hc hab hbc hac hF hG hH hw hQ h₁ h₂ h₃ hadm
    fun v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃ hL₁ hL₂ hL₃ hv => ?_
  set v := v₁ + v₃ with hvdef
  set V : X → ℝ := fun x => liftValue F G v₁ u₁ L₁ x + liftValue G H u₂ w₂ L₂ x +
    liftValue F H v₃ w₃ L₃ x with hV
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |(v i : ℝ)|)
    ⟨i₀, Finset.mem_univ _⟩
  have hpos : (0 : ℝ) < |(v i : ℝ)| :=
    lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 hi₀)) (hi i₀ (Finset.mem_univ _))
  have hval : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ q ∈ Q, V q = (v i : ℝ) * (s * N) := by
    intro s hs
    obtain ⟨y, hy, γ, hγ, hγi, hγj⟩ := hpaths i s hs
    have hγG : ∀ t, γ t ∉ G.union := fun t h' => disjoint_left.1 hUG (hγ t) h'
    have hγH : ∀ t, γ t ∉ H.union := fun t h' => disjoint_left.1 hUH (hγ t) h'
    have hone : ∀ {K : CutFamily X (Fin n)} {p q : Fin n → ℤ} {L : C(X, ℝ)},
        IsPeriodicLift F K {w} p q L → (∀ t, γ t ∉ K.union) →
        liftValue F K p q L y = (p i : ℝ) * (s * N) := by
      intro K p q L hL hK
      have h := hL.value_sub_value γ hK
      rwa [hL.2 w rfl, sub_zero, Finset.sum_eq_single i
        (fun j _ hj => by rw [hγj j hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
        hγi] at h
    have htwo : liftValue G H u₂ w₂ L₂ y = 0 := by
      have h := hL₂.value_sub_value γ hγH
      rwa [hL₂.2 w rfl, sub_zero, Finset.sum_eq_zero fun j _ => by
        rw [crossing_eq_zero _ _ fun t h' => hγG t (G.mem_union.2 ⟨j, h'⟩), mul_zero]] at h
    refine ⟨y, hy, ?_⟩
    simp only [hV, hone hL₁ hγG, htwo, hone hL₃ hγH, hvdef, Pi.add_apply]
    push_cast
    ring
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ Q, V q = (N : ℝ) * |(v i : ℝ)| := by
    rcases le_or_gt 0 (v i : ℝ) with h0 | h0
    · obtain ⟨q, hq, hqv⟩ := hval 1 (Or.inl rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_nonneg h0]; ring⟩
    · obtain ⟨q, hq, hqv⟩ := hval (-1) (Or.inr rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_neg h0]; ring⟩
  obtain ⟨q', hq', hqv'⟩ : ∃ q ∈ Q, V q = -((N : ℝ) * |(v i : ℝ)|) := by
    rcases le_or_gt 0 (v i : ℝ) with h0 | h0
    · obtain ⟨q, hq, hqv⟩ := hval (-1) (Or.inr rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_nonneg h0]; ring⟩
    · obtain ⟨q, hq, hqv⟩ := hval 1 (Or.inl rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_neg h0]; ring⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) hN)
  have hsum : ∑ j, |(v j : ℝ)| ≤ (n : ℝ) * |(v i : ℝ)| := by
    refine (Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun _ m hm => ⟨q, hq, ?_⟩, fun _ _ => ⟨⟨q, hq, ?_⟩, q', hq', ?_⟩⟩
  · show (m : ℝ) < V q
    have h1 : (m : ℝ) ≤ C * ∑ j, |(v j : ℝ)| := by
      have := le_abs_self (h v) |>.trans (hC v)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [hqv]
    refine (h1.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg C))).trans_lt ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hN) hpos
  · show 0 < V q
    rw [hqv]
    positivity
  · show V q' < 0
    rw [hqv']
    exact neg_lt_zero.2 (mul_pos hNpos hpos)

end Abstract

section Manifold

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The pairing of the class `s` is `h` of the coefficients of the dual maps on the cuts `F`. -/
def IsPairingFunction (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) (ι : X → M)
    (F : CutFamily X (Fin n)) (s : Manifold.VectorFieldClass (𝓡 3) M)
    (h : (Fin n → ℤ) →+ ℝ) : Prop :=
  ∀ {α β : Fin n → Circle → M} {φ : M → ℤ} {k : ℤ} {v : Fin n → ℤ},
    HeegaardFloer.HasChernPairing o H₁ H₂ α β φ s k →
      (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
        HeegaardFloer.HasChernPairing.IsDual H₁ H₂ α β φ θ → HasCoefficient ι F θ v) →
      (k : ℝ) = h v

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- A family whose combinations are those of `F` up to real functions has the same function. -/
theorem IsPairingFunction.congr {F F' : CutFamily X (Fin n)}
    (hh : IsPairingFunction o H₁ H₂ ι F s h)
    (hF : ∀ v, ∃ g : C(X, ℝ), ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) =
      ((g x + F.combo v x : ℝ) : AddCircle (1 : ℝ))) : IsPairingFunction o H₁ H₂ ι F' s h :=
  fun {_ _ _ _ v} hk hc => hh hk fun θ h1 h2 h3 =>
    let ⟨g, hg⟩ := hF v
    (hc θ h1 h2 h3).of_coe_eq g hg

omit [CompactSpace X] [ConnectedSpace X] in
/-- **The pairings of a pair and of the reversed pair.**  With the lifts against the family that
carries the function they are its values at minus the coefficient and at the coefficient. -/
theorem IsPairingFunction.eq_of_lift {F G : CutFamily X (Fin n)} {a b : Fin n → Circle → X}
    (hh : IsPairingFunction o H₁ H₂ ι F s h) (hι : IsEmbedding ι) (hS : H₁ ∩ H₂ = range ι)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b)
    {φ : M → ℤ} {k : ℤ} {w : X} {v u : Fin n → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G {w} v u L)
    (hv : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) :
    (HeegaardFloer.HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ s k →
        (k : ℝ) = h (-v)) ∧
      (HeegaardFloer.HasChernPairing o H₁ H₂ (fun i => ι ∘ b i) (fun i => ι ∘ a i) φ s k →
        (k : ℝ) = h v) := by
  have hsurf : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hS ▸ mem_range_self x
  have hmem : ∀ {c : Fin n → Circle → X} {U : Set X}, U = Manifold3.circleSet c → ∀ x,
      ι x ∈ Manifold3.circleSet (fun i => ι ∘ c i) ↔ x ∈ U := fun hc x => by
    rw [Manifold3.circleSet_comp, hι.injective.mem_set_image, hc]
  refine ⟨fun hk => hh hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf
    (hmem hF) (hmem hG) (exists_crossingCharts ha hb hab hF hG) h1 h2 h3 hL hv).1,
    fun hk => hh hk fun θ h1 h2 h3 => (hasCoefficient_of_isDual hι.continuous hsurf
    (hmem hG) (hmem hF) (exists_crossingCharts hb ha (crosses_symm hab) hG hF) h1 h2 h3 hL.swap
      fun x hx => by rw [liftValue_swap]; exact hv x (by rwa [union_comm])).2⟩

end Manifold

end FloerAnalysis.Isotopy

end
