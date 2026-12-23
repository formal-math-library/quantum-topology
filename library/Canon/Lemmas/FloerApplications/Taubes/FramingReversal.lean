/-
Reversing the orientation of one hyperbolic orbit reverses the signs of the currents through it.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Reversal of a framing

Let two orientation data differ only by the sign of one equation in the framing of a hyperbolic
orbit `C`, taken once.  Every end at that orbit then reverses one equation of the glued borders, so
the sign of a current from `p` to `m` changes by `(-1) ^ (p C + m C)`.

## Main definitions

* `FarFloer.Taubes.OrientationData.IsReversalAt d d' C`: the data differ in that way.
* `FarFloer.Taubes.OrientationData.reverseAt d C i`: such data.

## Main results

* `FarFloer.Taubes.OrientationData.IsReversalAt.hasCurrentSign`: the change of the signs.
-/

open scoped Manifold ContDiff Topology
open Set EmbeddedContact
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarFloer.Taubes

namespace Reversal

variable {U T : Type*} [AddCommGroup U] [Module ℝ U]

/-- The border `b'` is `b` with one of its equations reversed, `c` times. -/
inductive Flips : ℕ → Border U T → Border U T → Prop
  | refl (b : Border U T) : Flips 0 b b
  | step {c : ℕ} {b b' : Border U T} (i : Fin b'.n) :
      Flips c b b' → Flips (c + 1) b (b'.negRow i)

omit [AddCommGroup U] [Module ℝ U] in
/-- A border followed by one with a reversed equation. -/
theorem exists_append_negRow (b a : Border U T) (i : Fin a.n) :
    ∃ k, b.append (a.negRow i) = (b.append a).negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := a
  change Fin n' at i
  refine ⟨Fin.natAdd n i, ?_⟩
  have hne : ∀ k, Fin.castAdd n' k ≠ Fin.natAdd n i := fun k h => by
    have := congrArg Fin.val h
    simp at this
    omega
  refine congrArg (Sigma.mk (m + m')) (congrArg (Sigma.mk (n + n')) ?_)
  refine Prod.ext rfl (Prod.ext (funext fun v => funext fun j => ?_) (Matrix.ext fun j k => ?_))
  · show Fin.append (Q v) (Function.update (Q' v) i (-Q' v i)) j =
      Function.update (Fin.append (Q v) (Q' v)) (Fin.natAdd n i)
        (-Fin.append (Q v) (Q' v) (Fin.natAdd n i)) j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [Function.update_of_ne (hne j₁)]
    · rcases eq_or_ne j₂ i with rfl | hj
      · simp
      · simp [Function.update_of_ne hj,
          Function.update_of_ne (show Fin.natAdd n j₂ ≠ Fin.natAdd n i by simpa using hj)]
  · let rows := fun (N : Matrix (Fin n') (Fin m') ℝ) (r : Fin (n + n')) (c : Fin (m + m')) =>
      Fin.addCases (motive := fun _ => ℝ) (fun r₁ => Fin.addCases (M r₁) 0 c)
        (fun r₂ => Fin.addCases 0 (N r₂) c) r
    show rows (M'.updateRow i (-M' i)) j k =
      (Matrix.of (rows M')).updateRow (Fin.natAdd n i)
        (-(Matrix.of (rows M')) (Fin.natAdd n i)) j k
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rw [Matrix.updateRow_ne (hne j₁)]
      simp [rows]
    · rcases eq_or_ne j₂ i with rfl | hj
      · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k <;> simp [rows]
      · rw [Matrix.updateRow_ne (show Fin.natAdd n j₂ ≠ Fin.natAdd n i by simpa using hj)]
        simp [rows, Matrix.updateRow_ne hj]

omit [AddCommGroup U] [Module ℝ U] in
/-- A border with a reversed equation followed by another. -/
theorem exists_negRow_append (b a : Border U T) (i : Fin b.n) :
    ∃ k, (b.negRow i).append a = (b.append a).negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := a
  change Fin n at i
  refine ⟨Fin.castAdd n' i, ?_⟩
  have hne : ∀ k, Fin.natAdd n k ≠ Fin.castAdd n' i := fun k h => by
    have := congrArg Fin.val h
    simp at this
    omega
  refine congrArg (Sigma.mk (m + m')) (congrArg (Sigma.mk (n + n')) ?_)
  refine Prod.ext rfl (Prod.ext (funext fun v => funext fun j => ?_) (Matrix.ext fun j k => ?_))
  · show Fin.append (Function.update (Q v) i (-Q v i)) (Q' v) j =
      Function.update (Fin.append (Q v) (Q' v)) (Fin.castAdd n' i)
        (-Fin.append (Q v) (Q' v) (Fin.castAdd n' i)) j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rcases eq_or_ne j₁ i with rfl | hj
      · simp
      · simp [Function.update_of_ne hj,
          Function.update_of_ne (show Fin.castAdd n' j₁ ≠ Fin.castAdd n' i by simpa using hj)]
    · simp [Function.update_of_ne (hne j₂)]
  · let rows := fun (N : Matrix (Fin n) (Fin m) ℝ) (r : Fin (n + n')) (c : Fin (m + m')) =>
      Fin.addCases (motive := fun _ => ℝ) (fun r₁ => Fin.addCases (N r₁) 0 c)
        (fun r₂ => Fin.addCases 0 (M' r₂) c) r
    show rows (M.updateRow i (-M i)) j k =
      (Matrix.of (rows M)).updateRow (Fin.castAdd n' i)
        (-(Matrix.of (rows M)) (Fin.castAdd n' i)) j k
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rcases eq_or_ne j₁ i with rfl | hj
      · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k <;> simp [rows]
      · rw [Matrix.updateRow_ne (show Fin.castAdd n' j₁ ≠ Fin.castAdd n' i by simpa using hj)]
        simp [rows, Matrix.updateRow_ne hj]
    · rw [Matrix.updateRow_ne (hne j₂)]
      simp [rows]

omit [AddCommGroup U] [Module ℝ U] in
/-- Borders with reversed equations may be followed by a border. -/
theorem Flips.append {c : ℕ} {b b' : Border U T} (h : Flips c b b') (a : Border U T) :
    Flips c (b.append a) (b'.append a) := by
  induction h with
  | refl b => exact .refl _
  | step i _ ih =>
    obtain ⟨k, hk⟩ := exists_negRow_append _ a i
    rw [hk]
    exact .step k ih

variable [AddCommGroup T] [Module ℝ T] {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
  {f g : Border U T} {s : ℤ}

/-- Reversed equations at the start change the transported sign. -/
theorem Flips.transportSign_left {c : ℕ} {f' : Border U T} (hc : Flips c f f')
    (hQ : ∀ q ∈ Q0, (fun v => -q v) ∈ Q0) (h : TransportSign D U0 T0 Q0 f g s) :
    TransportSign D U0 T0 Q0 f' g ((-1) ^ c * s) := by
  induction hc with
  | refl b => simpa using h
  | step i _ ih =>
    have h' := ih h
    obtain ⟨-, F, hF⟩ := h'.1 0 ⟨le_rfl, zero_le_one⟩
    have := h'.negRow_left hQ (hF ▸ F.zero_mem)
      (fun a ha a' ha' => by rw [← hF] at ha ha' ⊢; exact F.sub_mem ha ha') i
    rw [pow_succ, mul_neg_one, neg_mul]
    exact this

/-- Reversed equations at the end change the transported sign. -/
theorem Flips.transportSign_right {c : ℕ} {g' : Border U T} (hc : Flips c g g')
    (hQ : ∀ q ∈ Q0, (fun v => -q v) ∈ Q0) (h : TransportSign D U0 T0 Q0 f g s) :
    TransportSign D U0 T0 Q0 f g' ((-1) ^ c * s) := by
  induction hc with
  | refl b => simpa using h
  | step i _ ih =>
    have h' := ih h
    obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := h'.1 1 ⟨zero_le_one, le_rfl⟩
    rw [← hE, ← hF] at h' ⊢
    rw [pow_succ, mul_neg_one, neg_mul]
    exact h'.negRow_right hlin hQ i

end Reversal

open Reversal

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

namespace OrientationData

/-- The data `d'` are `d` with one equation reversed in the framing of the orbit `C` taken once. -/
structure IsReversalAt (d d' : OrientationData α J) (C : Set M) : Prop where
  /-- The starting points agree. -/
  start_eq : d'.start = d.start
  /-- The periods agree. -/
  period_eq : d'.period = d.period
  /-- The frames agree. -/
  frame_eq : d'.frame = d.frame
  /-- The orders agree. -/
  order_eq : d'.order = d.order
  /-- The orbit has one equation reversed. -/
  exists_negRow : ∃ i, d'.framing C 1 = (d.framing C 1).negRow i
  /-- The other framings agree. -/
  framing_eq : ∀ C' k, ¬ (C' = C ∧ k = 1) → d'.framing C' k = d.framing C' k

variable {d d' : OrientationData α J} {C : Set M} {ι : Type*} {u : ι → Parametrisation M}
  {lab : EndLabels u}

/-- The relation is symmetric. -/
theorem IsReversalAt.symm (h : d.IsReversalAt d' C) : d'.IsReversalAt d C := by
  refine ⟨h.start_eq.symm, h.period_eq.symm, h.frame_eq.symm, h.order_eq.symm, ?_,
    fun C' k hk => (h.framing_eq C' k hk).symm⟩
  obtain ⟨i, hi⟩ := h.exists_negRow
  suffices key : ∀ b : Border CylinderField CylinderField, b = (d.framing C 1).negRow i →
      ∃ j, d.framing C 1 = b.negRow j from key _ hi
  rintro b rfl
  exact ⟨i, (Border.negRow_negRow _ i).symm⟩

/-- A border carried by maps of the targets and of the sources. -/
def carry {U U' T T' : Type*} (g : T → T') (r : U' → U) (b : Border U T) : Border U' T' :=
  ⟨b.m, b.n, fun j => g (b.ψ j), fun η => b.Q (r η), b.M⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Carrying a border with a reversed equation. -/
theorem exists_carry_negRow {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U']
    [Module ℝ U'] (g : T → T') (r : U' → U) (b : Border U T) (i : Fin b.n) :
    ∃ k, carry g r (b.negRow i) = (carry g r b).negRow k := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  exact ⟨i, rfl⟩

/-- Data with the same frames carry a border to an end in the same way. -/
theorem IsReversalAt.endBorder_eq_carry (h : d.IsReversalAt d' C) (e : Σ k, (u k).Domain)
    (shift : ℝ) :
    lab.endBorder d' e shift = carry (lab.carryTarget d e shift) (lab.readSection d e shift)
      (d'.framing (lab.orbit e.1 e.2) (lab.cover e.1 e.2)) := by
  have h1 : lab.carryTarget d' e shift = lab.carryTarget d e shift := by
    funext f
    simp only [EndLabels.carryTarget, h.frame_eq]
  have h2 : lab.readSection d' e shift = lab.readSection d e shift := by
    funext η s t
    simp only [EndLabels.readSection, h.frame_eq]
  rw [← h1, ← h2]
  rfl

/-- An end at another cover carries the same border. -/
theorem IsReversalAt.endBorder_eq (h : d.IsReversalAt d' C) (e : Σ k, (u k).Domain) (shift : ℝ)
    (he : ¬ (lab.orbit e.1 e.2 = C ∧ lab.cover e.1 e.2 = 1)) :
    lab.endBorder d' e shift = lab.endBorder d e shift := by
  rw [h.endBorder_eq_carry, h.framing_eq _ _ he]
  rfl

/-- An end at the orbit taken once carries a reversed equation. -/
theorem IsReversalAt.endBorder_negRow (h : d.IsReversalAt d' C) (e : Σ k, (u k).Domain)
    (shift : ℝ) (he : lab.orbit e.1 e.2 = C ∧ lab.cover e.1 e.2 = 1) :
    ∃ i, lab.endBorder d' e shift = (lab.endBorder d e shift).negRow i := by
  obtain ⟨i, hi⟩ := h.exists_negRow
  have e1 : lab.endBorder d e shift = carry (lab.carryTarget d e shift)
      (lab.readSection d e shift) (d.framing (lab.orbit e.1 e.2) (lab.cover e.1 e.2)) := rfl
  rw [h.endBorder_eq_carry, e1, he.1, he.2, hi]
  exact exists_carry_negRow _ _ _ i

open Classical in
/-- The joined borders differ by one reversed equation for each end at the orbit taken once. -/
theorem IsReversalAt.flips_withEnds (h : d.IsReversalAt d' C) (L : List (Σ k, (u k).Domain))
    (shift : ℝ) {c : ℕ} {b b' : Border (SectionAlong u) (FormAlong u)} (hb : Flips c b b') :
    Flips (c + L.countP fun e => decide (lab.orbit e.1 e.2 = C ∧ lab.cover e.1 e.2 = 1))
      (lab.withEnds d b L shift) (lab.withEnds d' b' L shift) := by
  induction L generalizing c b b' with
  | nil => simpa [EndLabels.withEnds] using hb
  | cons e L ih =>
    simp only [EndLabels.withEnds, List.foldl_cons] at ih ⊢
    by_cases he : lab.orbit e.1 e.2 = C ∧ lab.cover e.1 e.2 = 1
    · obtain ⟨i, hi⟩ := h.endBorder_negRow (lab := lab) e shift he
      obtain ⟨k, hk⟩ := exists_append_negRow b' (lab.endBorder d e shift) i
      rw [hi, hk, List.countP_cons_of_pos (by simpa using he), ← add_assoc,
        add_right_comm]
      exact ih (.step k (hb.append _))
    · rw [h.endBorder_eq e shift he, List.countP_cons_of_neg (by simpa using he)]
      exact ih (hb.append _)

open Classical in
/-- Listed ends at an orbit of multiplicity at most one: as many as the multiplicity. -/
theorem countP_listing [T2Space M] {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M}
    {lab : EndLabels v} (hlab : lab.IsLabelling d) {σ : ℤˣ} {q : Set M →₀ ℕ}
    (hends : ∃ R : ↥𝒞.support → (Set M →₀ ℕ), (∀ k, ∃ (τ : (v k).Domain → ℤˣ)
        (O : (v k).Domain → Set M) (n : (v k).Domain → ℕ),
          (∀ z ∈ (v k).punctures, (v k).IsEnd α z (τ z) (O z) (n z)) ∧
          R k = ∑ z ∈ (v k).punctures with τ z = σ, Finsupp.single (O z) (n z)) ∧
      q = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • R k)
    {L : List (Σ k, (v k).Domain)} (hL : lab.IsListing d σ L) (hq : q C ≤ 1) :
    L.countP (fun e => decide (lab.orbit e.1 e.2 = C ∧ lab.cover e.1 e.2 = 1)) = q C := by
  obtain ⟨R, hR, rfl⟩ := hends
  let S : Finset (Σ k, (v k).Domain) := Finset.univ.sigma fun k =>
    (v k).punctures.filter fun z => lab.sign k z = σ ∧ lab.orbit k z = C
  let w : (Σ k, (v k).Domain) → ℕ := fun e => 𝒞 (e.1 : Set (ℝ × M)) * lab.cover e.1 e.2
  have hsum : (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • R k) C = ∑ e ∈ S, w e := by
    rw [Finset.sum_sigma, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨τ, O, n, hend, hk⟩ := hR k
    have hu : ∀ z ∈ (v k).punctures, τ z = lab.sign k z ∧ O z = lab.orbit k z ∧
        n z = lab.cover k z := fun z hz => (hend z hz).unique ((hlab k z hz).1)
    rw [Finsupp.smul_apply, smul_eq_mul, hk, Finsupp.finsetSum_apply, Finset.mul_sum,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hu z hz
    rw [Finsupp.single_apply, h1, h2, h3]
    by_cases hσ : lab.sign k z = σ <;> by_cases hC : lab.orbit k z = C <;> simp [hσ, hC, w]
  have hpos : ∀ e ∈ S, 1 ≤ w e := fun e he => by
    obtain ⟨-, hz⟩ := Finset.mem_sigma.1 he
    exact Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 e.1.2))
      ((hlab e.1 e.2 (Finset.mem_filter.1 hz).1).1.1)
  have hle : ∀ e ∈ S, w e = 1 := fun e he => le_antisymm
    ((Finset.single_le_sum (fun e _ => Nat.zero_le (w e)) he).trans (hsum ▸ hq)) (hpos e he)
  rw [hsum, Finset.sum_congr rfl hle, Finset.sum_const, smul_eq_mul, mul_one,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hL.1.filter _)]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, S, Finset.mem_sigma,
    Finset.mem_univ, true_and, Finset.mem_filter, hL.2.1]
  refine ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, ?_⟩⟩
  have := hle e (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 h⟩)
  exact Nat.eq_one_of_mul_eq_one_left this

/-- Reversing the framing of an orbit reverses the signs that choices give. -/
theorem IsReversalAt.isGivenSign [T2Space M] (h : d.IsReversalAt d' C) {p m : Set M →₀ ℕ}
    (hp : p C ≤ 1) (hm : m C ≤ 1) {𝒞 : Set (ℝ × M) →₀ ℕ} {σ : ℤ}
    (hσ : IsGivenSign d p m 𝒞 σ) : IsGivenSign d' p m 𝒞 ((-1) ^ (p C + m C) * σ) := by
  obtain ⟨hu, v, hv, himm, lab, neg, pos, b, c, ⟨hlab, hneg, hpos⟩, hb, hc, T₀, hT⟩ :=
    isGivenSign_iff.1 hσ
  obtain ⟨P, N, hPN, hP, hN⟩ := hv.exists_ends
  have hn := countP_listing (C := C) hlab (σ := -1) ⟨N, fun k => by
    obtain ⟨τ, O, n, he, -, h2⟩ := hPN k
    exact ⟨τ, O, n, he, h2⟩, hN⟩ hneg hm
  have hq := countP_listing (C := C) hlab (σ := 1) ⟨P, fun k => by
    obtain ⟨τ, O, n, he, h1, -⟩ := hPN k
    exact ⟨τ, O, n, he, h1⟩, hP⟩ hpos hp
  refine isGivenSign_iff.2 ⟨(isUnit_one.neg.pow _).mul hu, v, hv, himm, lab, neg, pos, b, c,
    ⟨fun k z hz => ?_, ?_, ?_⟩, hb, hc, T₀, fun T hTT => ?_⟩
  · rw [h.start_eq, h.period_eq]
    exact hlab k z hz
  · exact ⟨hneg.1, hneg.2.1, h.order_eq ▸ hneg.2.2⟩
  · exact ⟨hpos.1, hpos.2.1, h.order_eq ▸ hpos.2.2⟩
  · have h1 := (h.flips_withEnds (lab := lab) neg (-T) (.refl b)).transportSign_left
      (fun _ => neg_mem_normalForms) (hT T hTT)
    have h2 := (h.flips_withEnds (lab := lab) pos T (.refl c)).transportSign_right
      (fun _ => neg_mem_normalForms) h1
    rw [hn, hq, zero_add, zero_add, ← mul_assoc, ← pow_add] at h2
    exact h2

/-- **Reversing the framing of an orbit reverses the signs through it.** -/
theorem IsReversalAt.hasCurrentSign [T2Space M] (h : d.IsReversalAt d' C) {p m : Set M →₀ ℕ}
    (hp : p C ≤ 1) (hm : m C ≤ 1) {𝒞 : Set (ℝ × M) →₀ ℕ} {σ : ℤ}
    (hσ : HasCurrentSign d p m 𝒞 σ) : HasCurrentSign d' p m 𝒞 ((-1) ^ (p C + m C) * σ) := by
  refine ⟨h.isGivenSign hp hm hσ.1, fun τ hτ => ?_⟩
  rw [← hσ.2 _ (h.symm.isGivenSign hp hm hτ), ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
    one_mul]

open Classical in
/-- The data with the first framing of the hyperbolic orbit `C` reversed in the equation `i`. -/
def reverseAt (d : OrientationData α J) (C : Set M) (hC : Manifold3.IsHyperbolicOrbit α C)
    (i : Fin (d.framing C 1).n) : OrientationData α J where
  start := d.start
  period := d.period
  frame := d.frame
  framing C' k := if C' = C ∧ k = 1 then (d.framing C 1).negRow i else d.framing C' k
  order := d.order
  isReebOrbit := d.isReebOrbit
  isFrame := d.isFrame
  isFraming C' hC' k hk φ hφ x hx := by
    by_cases h : C' = C ∧ k = 1
    · rw [if_pos h]
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := d.isFraming C' hC' 1 hk φ hφ x hx
      refine ⟨h1.negRow (fun l hl => ?_) i, h2, h3⟩
      obtain ⟨s, t, w, rfl⟩ := hl
      exact ⟨s, t, -w, rfl⟩
    · rw [if_neg h]
      exact d.isFraming C' hC' k hk φ hφ x hx
  isCanonical C' hC' hh k hk φ hφ x hx := by
    rw [if_neg fun h : C' = C ∧ k = 1 => hh (h.1.symm ▸ hC)]
    exact d.isCanonical C' hC' hh k hk φ hφ x hx

/-- These data are a reversal. -/
theorem isReversalAt_reverseAt (d : OrientationData α J) (C : Set M)
    (hC : Manifold3.IsHyperbolicOrbit α C) (i : Fin (d.framing C 1).n) :
    d.IsReversalAt (d.reverseAt C hC i) C := by
  classical
  exact ⟨rfl, rfl, rfl, rfl, ⟨i, if_pos ⟨rfl, rfl⟩⟩, fun C' k h => if_neg h⟩

end OrientationData

end FarFloer.Taubes

end
