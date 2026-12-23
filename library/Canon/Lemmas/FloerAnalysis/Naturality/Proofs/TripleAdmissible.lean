/-
Triples with one fixed family and two moving ones are admissible.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible

/-!
# Admissible triples

Let `a`, `b`, `c` be three families on the surface and let the pairings of the pairs `(a, b)` and
`(a, c)` be one additive function of the coefficient on `a`, that of `(b, c)` being zero.  A sum
of three periodic domains either has a coefficient on `a`, and then finitely many points have to
show the values that the flavour asks for, or it is a periodic domain of `(b, c)` with pairing
zero, and an admissible pair `(b, c)` gives it both signs.

## Main definitions

* `FloerAnalysis.Isotopy.IsFlavourWitness f k V Q`: the values that the flavour asks for.
* `FloerAnalysis.Isotopy.IsPairingWitness f h F G b Q`: a witness of admissibility for one class.

## Main results

* `FloerAnalysis.Isotopy.isAdmissibleForPairings_of_sums`: the triple is admissible.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open HeegaardFloer (Flavour)

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open HeegaardFloer.CurveFamily

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The values `V` on `Q` are those that admissibility for the flavour asks of a domain with the
pairing `k`: one above half the pairing for a flavour with a negative level, and values of both
signs when the pairing is zero for the others. -/
def IsFlavourWitness (f : Flavour) (k : ℝ) (V : X → ℝ) (Q : Set X) : Prop :=
  ((-1 : ℤ) ∈ f.levels → ∀ n : ℕ, k = 2 * n → ∃ q ∈ Q, (n : ℝ) < V q) ∧
    ((-1 : ℤ) ∉ f.levels → k = 0 → (∃ q ∈ Q, 0 < V q) ∧ ∃ q ∈ Q, V q < 0)

/-- The set `Q` is a witness for one class: `h` is its pairing as a function of the coefficients
on the first family, and each lift with a coefficient there has the values that the flavour asks
for. -/
def IsPairingWitness (f : Flavour) (h : (ι → ℤ) →+ ℝ) (F : CutFamily X ι) (G : CutFamily X κ)
    (b Q : Set X) : Prop :=
  ∀ v u L, IsPeriodicLift F G b v u L → v ≠ 0 →
    IsFlavourWitness f (h v) (liftValue F G v u L) Q

variable {f : Flavour} {h : (ι → ℤ) →+ ℝ} {F : CutFamily X ι} {G : CutFamily X κ} {b Q : Set X}

omit [TopologicalSpace X] in
/-- Equal values on the witness serve alike. -/
theorem IsFlavourWitness.congr {k : ℝ} {V V' : X → ℝ} (hV : IsFlavourWitness f k V Q)
    (he : ∀ q ∈ Q, V' q = V q) : IsFlavourWitness f k V' Q :=
  ⟨fun hf n hn => (hV.1 hf n hn).imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩,
    fun hf hk => ⟨(hV.2 hf hk).1.imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩,
      (hV.2 hf hk).2.imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩⟩⟩

/-- Combinations are additive. -/
theorem CutFamily.combo_add (F : CutFamily X ι) (v v' : ι → ℤ) (x : X) :
    F.combo (v + v') x = F.combo v x + F.combo v' x := by
  simp [CutFamily.combo, add_mul, Finset.sum_add_distrib]

/-- **Witnesses follow isotopies of the second family** which fix the base points and the
witness. -/
theorem IsPairingWitness.move {e : unitInterval → X ≃ₜ X}
    (he : Continuous fun p : unitInterval × X => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hfix : ∀ y ∈ b ∪ Q, ∀ t, e t y = y) (hw : IsPairingWitness f h F G b Q) :
    IsPairingWitness f h F (G.comap (e 1)) b Q := by
  intro v u L hL hv
  have hF : F.comap (Homeomorph.refl X) = F := F.comap_eq_self fun _ => rfl
  obtain ⟨L', hL', hval⟩ := exists_periodicLift_move (e := fun _ => Homeomorph.refl X) (F := F)
    (G := G) continuous_snd he (fun y hy t => ⟨rfl, hfix y (Or.inl hy) t⟩) 1 0 (by rwa [hF])
  rw [hF, G.comap_eq_self he0] at hL'
  refine (hw v u L' hL' hv).congr fun q hq => ?_
  have := hval q fun t => ⟨rfl, hfix q (Or.inr hq) t⟩
  rw [hF, G.comap_eq_self he0] at this
  exact this.symm

end Isotopy

namespace Isotopy

open HeegaardFloer.CurveFamily SpinAdmissible MOV

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n : ℕ} {M : Type} [TopologicalSpace M] {ι : X → M}
  {f : Flavour} {h : (Fin n → ℤ) →+ ℝ}

omit [CompactSpace X] [ConnectedSpace X] in
/-- A pair of families with the crossing charts of their crossings. -/
theorem exists_crossingCharts {a b : Fin n → Circle → X} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {F G : CutFamily X (Fin n)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b) :
    ∀ p ∈ F.union ∩ G.union, ∃ e, Manifold3.IsCrossingChart univ F.union G.union p e := by
  intro p hp
  rw [hF, hG] at hp ⊢
  exact exists_isCrossingChart_of_crosses ha hb hab hp

omit [CompactSpace X] [ConnectedSpace X] in
/-- A periodic domain in the manifold is a lift on the surface. -/
theorem exists_lift_of_domain (hι : IsEmbedding ι) {a b : Fin n → Circle → X}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {F G : CutFamily X (Fin n)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b) {w : X}
    (hw : w ∉ F.union ∪ G.union) {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ) :
    ∃ v u L, IsPeriodicLift F G {w} v u L ∧
      ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
    ← hF, ← hG] at hφ
  exact exists_periodicLift_of_isPeriodicDomain (singleton_subset_iff.2 hw) (hφ.comp hι)
    (exists_crossingCharts ha hb hab hF hG)

omit [CompactSpace X] [ConnectedSpace X] in
/-- **Admissible triples.** -/
theorem isAdmissibleForPairings_of_sums (hι : IsEmbedding ι) {a b c : Fin n → Circle → X}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {F G H : CutFamily X (Fin n)} (hF : F.union = Manifold3.circleSet a)
    (hG : G.union = Manifold3.circleSet b) (hH : H.union = Manifold3.circleSet c) {w : X}
    (hw : w ∉ F.union ∪ G.union ∪ H.union) {Q : Set X}
    (hQ : Q ⊆ (F.union ∪ G.union ∪ H.union)ᶜ) {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
    (h₁ : ∀ φ k v u L, IsPeriodicLift F G {w} v u L →
      (∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x)) → c₁ φ k → (k : ℝ) = h v)
    (h₂ : ∀ φ k, c₂ φ k → k = 0)
    (h₃ : ∀ φ k v u L, IsPeriodicLift F H {w} v u L →
      (∀ x ∉ F.union ∪ H.union, liftValue F H v u L x = φ (ι x)) → c₃ φ k → (k : ℝ) = h v)
    (hadm : Manifold3.IsAdmissibleDiagram univ b c {w})
    (hsum : ∀ v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃, IsPeriodicLift F G {w} v₁ u₁ L₁ →
      IsPeriodicLift G H {w} u₂ w₂ L₂ → IsPeriodicLift F H {w} v₃ w₃ L₃ → v₁ + v₃ ≠ 0 →
      IsFlavourWitness f (h (v₁ + v₃)) (fun x => liftValue F G v₁ u₁ L₁ x +
        liftValue G H u₂ w₂ L₂ x + liftValue F H v₃ w₃ L₃ x) Q) :
    IsAdmissibleForPairings (range ι) (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun i => ι ∘ c i)
      (ι w) c₁ c₂ c₃ f := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  intro P₁ P₂ P₃ hP₁ hP₂ hP₃ hne k₁ k₂ k₃ hk₁ hk₂ hk₃
  set R := range ι \ (Manifold3.circleSet (fun i => ι ∘ a i) ∪
    Manifold3.circleSet (fun i => ι ∘ b i) ∪ Manifold3.circleSet fun i => ι ∘ c i) with hR'
  have hR : R = ι '' (F.union ∪ G.union ∪ H.union)ᶜ := by
    show range ι \ _ = _
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hF, hG, hH,
      ← image_union, ← image_union, ← image_univ, ← image_sdiff hι.injective, compl_eq_univ_sdiff]
  obtain ⟨v₁, u₁, L₁, hL₁, he₁⟩ := exists_lift_of_domain hι ha hb hab hF hG
    (fun h => hw (h.elim (fun h => .inl (.inl h)) fun h => .inl (.inr h))) hP₁
  obtain ⟨u₂, w₂, L₂, hL₂, he₂⟩ := exists_lift_of_domain hι hb hc hbc hG hH
    (fun h => hw (h.elim (fun h => .inl (.inr h)) .inr)) hP₂
  obtain ⟨v₃, w₃, L₃, hL₃, he₃⟩ := exists_lift_of_domain hι ha hc hac hF hH
    (fun h => hw (h.elim (fun h => .inl (.inl h)) .inr)) hP₃
  set V : X → ℝ := fun x => liftValue F G v₁ u₁ L₁ x +
    liftValue G H u₂ w₂ L₂ x + liftValue F H v₃ w₃ L₃ x with hVdef
  have hV : ∀ x ∉ F.union ∪ G.union ∪ H.union,
      V x = (P₁ (ι x) + P₂ (ι x) + P₃ (ι x) : ℤ) := fun x hx => by
    simp only [hVdef]
    simp only [mem_union, not_or] at hx
    rw [he₁ x (by simp [hx]), he₂ x (by simp [hx]), he₃ x (by simp [hx])]
    push_cast
    rfl
  have hk : ((k₁ + k₂ + k₃ : ℤ) : ℝ) = h (v₁ + v₃) := by
    rw [h₂ _ _ hk₂, map_add, ← h₁ _ _ _ _ _ hL₁ he₁ hk₁, ← h₃ _ _ _ _ _ hL₃ he₃ hk₃]
    push_cast
    ring
  have hup : ∀ {N : ℕ}, (∃ q ∈ Q, (N : ℝ) < V q) →
      ∃ p ∈ R, (N : ℤ) < P₁ p + P₂ p + P₃ p := by
    rintro N ⟨q, hq, hlt⟩
    rw [hV q (hQ hq)] at hlt
    exact ⟨ι q, hR ▸ mem_image_of_mem ι (hQ hq), by exact_mod_cast hlt⟩
  rcases ne_or_eq (v₁ + v₃) 0 with hv | hv
  · obtain ⟨hS, hW⟩ := hsum v₁ u₁ L₁ u₂ w₂ L₂ v₃ w₃ L₃ hL₁ hL₂ hL₃ hv
    refine ⟨fun hf N hN => hup (hS hf N ?_), fun hf h0 => ?_⟩
    · rw [← hk, hN]
      push_cast
      rfl
    · obtain ⟨hp, q, hq, hlt⟩ := hW hf (by rw [← hk, h0]; simp)
      refine ⟨?_, ι q, hR ▸ mem_image_of_mem ι (hQ hq), ?_⟩
      · simpa using hup (N := 0) (hp.imp fun q hq => ⟨hq.1, by simpa using hq.2⟩)
      · have hlt' : V q < 0 := hlt
        rw [hV q (hQ hq)] at hlt'
        exact_mod_cast hlt'
  -- the sum is a domain of the pair of the moving families
  have hcombo : ∀ x, F.combo v₁ x + F.combo v₃ x = 0 := fun x => by
    rw [← F.combo_add, hv, CutFamily.combo_zero, Pi.zero_apply]
  have hval : ∀ x, liftValue G H (u₁ + u₂) (w₂ + w₃) (L₁ + L₂ + L₃ : C(X, ℝ)) x = V x := by
    intro x
    simp only [hVdef, liftValue, CutFamily.combo_add, ContinuousMap.add_apply]
    linarith [hcombo x]
  have hL : IsPeriodicLift G H {w} (u₁ + u₂) (w₂ + w₃) (L₁ + L₂ + L₃) := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · rw [CutFamily.combo_add, CutFamily.combo_add, ContinuousMap.add_apply,
        ContinuousMap.add_apply, AddCircle.coe_add (p := (1 : ℝ)) (L₁ x + L₂ x),
        AddCircle.coe_add (p := (1 : ℝ)) (L₁ x), ← hL₁.1 x, ← hL₂.1 x, ← hL₃.1 x]
      simp only [← AddCircle.coe_add]
      congr 1
      linarith [hcombo x]
    · rw [hval, hVdef]
      simp only [hL₁.2 y hy, hL₂.2 y hy, hL₃.2 y hy, add_zero]
  obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
  have hψV : ∀ x, (ψ x : ℝ) = V x := fun x => (hψv x).symm.trans (hval x)
  rw [hG, hH] at hψ
  have hsign : ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      ∃ p ∈ R, 0 < σ * (P₁ p + P₂ p + P₃ p) := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    have hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet b) (Manifold3.circleSet c) {w}
        fun x => -σ * ψ x := by
      refine ⟨fun x hx y hy => congrArg (-σ * ·) (hψ.1 x hx y hy),
        fun y hy => (congrArg (-σ * ·) (hψ.2.1 y hy)).trans (mul_zero _),
        fun p hp e he q hq => ?_⟩
      simp only [mul_left_comm _ (-σ), ← Finset.mul_sum, hψ.2.2 p hp e he q hq, mul_zero]
    have hzero := hadm _ hφ fun y hy => ?_
    · obtain ⟨p, hp, hp0⟩ := hne
      rw [hR] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have := hzero x ⟨mem_univ x, by
        rw [← hG, ← hH]
        exact fun h' => hx (h'.elim (fun h' => .inl (.inr h')) .inr)⟩
      have he := (hψV x).trans (hV x hx)
      rw [Int.cast_inj] at he
      rw [he] at this
      rcases hσ with rfl | rfl <;> simp at this <;> omega
    · -- a point off the fixed family in the component of `y`
      have hopen : IsOpen (connectedComponentIn
          (univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c)) y) := by
        refine IsOpen.connectedComponentIn ?_
        rw [← compl_eq_univ_sdiff, ← hG, ← hH]
        exact (G.isClosed_union.union H.isClosed_union).isOpen_compl
      obtain ⟨x, hxc, hxF⟩ := F.dense_compl_union.inter_open_nonempty _ hopen
        ⟨y, mem_connectedComponentIn hy⟩
      have hxo := connectedComponentIn_subset _ _ hxc
      have hx : x ∉ F.union ∪ G.union ∪ H.union := by
        rintro ((h' | h') | h')
        · exact hxF h'
        · exact hxo.2 (.inl (hG ▸ h'))
        · exact hxo.2 (.inr (hH ▸ h'))
      have he := (hψV x).trans (hV x hx)
      rw [Int.cast_inj] at he
      show 0 ≤ -σ * ψ y
      rw [← hψ.1 y hy x hxc, he, neg_mul]
      linarith [hcon (ι x) (hR ▸ mem_image_of_mem ι hx)]
  have hk0 : k₁ + k₂ + k₃ = 0 := by
    have := hk
    rw [hv, map_zero] at this
    exact_mod_cast this
  obtain ⟨p, hp, hpos⟩ := hsign 1 (.inl rfl)
  obtain ⟨q, hq, hneg⟩ := hsign (-1) (.inr rfl)
  refine ⟨fun _ N hN => ⟨p, hp, ?_⟩, fun _ _ => ⟨⟨p, hp, by linarith⟩, q, hq, by linarith⟩⟩
  linarith

end Isotopy

end FloerAnalysis

end
