/-
γ_n-equivalence of knots and the relation of the closures of braids: the bridge.
-/
import Canon.Lemmas.Braid.GammaGroup.Group
import Canon.Lemmas.Braid.GammaGroup.Vassiliev
import Canon.Lemmas.Braid.ShortCircuitArc.Isotopic
import Canon.Lemmas.Braid.ShortCircuitClosure.Assembly
import Canon.Lemmas.Braid.ShortCircuitStabilise

/-!
# γ_n-equivalence is the relation of the closures of braids

Two knots are γ_n-equivalent (`Braid.GammaEquivalent n`) when they are short-circuit closures of
two elements of `P_∞` which differ by an element of the term `γ_n` of its lower central series;
they are related by `R_n` (`Braid.ClosureGammaRel n`) when they are closures of braids `b` and
`p * b` with `p` in the term `γ_n` of the lower central series of the pure braid group.  The two
relations are the same for `n` positive, so that the theorem of Goussarov and Habiro on the
classes of knots up to γ_n-equivalence follows from the properties of `R_n`.

## Main results

* `Braid.GammaEquivalent.eq_of_isVassilievOfOrderLE'`: γ_{d+1}-equivalent knots are not told
  apart by the Vassiliev invariants of order at most `d`.
* `Braid.ClosureGammaRel.gammaEquivalent`: knots related by `R_n` are γ_n-equivalent.
* `Braid.ClosureGammaRel.of_forall_isVassilievOfOrderLE`: knots that no Vassiliev invariant of
  order at most `d` tells apart are related by `R_{d+1}`.
* `Braid.GammaEquivalent.closureGammaRel`: γ_n-equivalent knots are related by `R_n`.
* `Braid.gammaEquivalent_eq_closureGammaRel`: the two relations are the same.
-/

open scoped Manifold

namespace Braid

/-! ### γ-equivalent knots and Vassiliev invariants -/

/-- Two knots in short-circuit position for pure braids that differ, in `P_∞`, by an element of
the term `γ_{d+1}` of the lower central series, the second on at least as many strands as the
first, have the same value under a Vassiliev invariant of order at most `d`: the closing arcs
of a knot in short-circuit position do not matter. -/
theorem IsShortCircuitClosure.InPosition.eq_of_mem_lowerCentralSeries'
    {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v) {a b : ℕ} (hab : a ≤ b)
    {w₁ : List (Fin (2 * a + 1 - 1) × Bool)} {w₂ : List (Fin (2 * b + 1 - 1) × Bool)}
    (hw₁ : BraidGroup.mk (2 * a + 1) (FreeGroup.mk w₁) ∈ PureBraidGroup (2 * a + 1))
    (hw₂ : BraidGroup.mk (2 * b + 1) (FreeGroup.mk w₂) ∈ PureBraidGroup (2 * b + 1))
    {k₁ k₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : InPosition w₁ k₁) (h₂ : InPosition w₂ k₂)
    (h : InfinitePureBraidGroup.of a ⟨_, hw₁⟩ * (InfinitePureBraidGroup.of b ⟨_, hw₂⟩)⁻¹ ∈
      (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries d) :
    v k₁ = v k₂ := by
  have hmem := InfinitePureBraidGroup.stabiliseLE_mul_inv_mem d hab ⟨_, hw₁⟩ ⟨_, hw₂⟩ h
  obtain ⟨u, hnat, hu⟩ := exists_word_stabiliseLE hab w₁ hw₁
  have hup : BraidGroup.mk (2 * b + 1) (FreeGroup.mk u) ∈ PureBraidGroup (2 * b + 1) := by
    rw [hu]
    exact Subtype.property _
  have hc : BraidGroup.mk (2 * b + 1) (FreeGroup.mk u) *
      (BraidGroup.mk (2 * b + 1) (FreeGroup.mk w₂))⁻¹ ∈
        (PureBraidGroup (2 * b + 1)).lowerCentralSeries d := by
    rw [← Subgroup.top_subtype_lowerCentralSeries]
    refine ⟨_, hmem, ?_⟩
    rw [hu]
    rfl
  obtain ⟨K', hK', hout⟩ := h₂.exists_word (strandPerm_eq_one hw₂) (strandPerm_eq_one hup)
  have e1 : v K' = v k₂ := BoxFamily.eq_of_mem_lowerCentralSeries hv hK'.1 h₂.1 hout hw₂ hc
  have e2 : v k₁ = v K' :=
    hv.1 _ _ (InPosition.isotopic hw₁ h₁ (InPosition.of_natWord_eq hab hnat hK'))
  exact e2.trans e1

/-- **γ_{d+1}-equivalent knots are not told apart by the Vassiliev invariants of order at most
`d`.** -/
theorem GammaEquivalent.eq_of_isVassilievOfOrderLE'
    {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Knot.Link.IsVassilievOfOrderLE d v)
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent (d + 1) K₁ K₂) : v K₁ = v K₂ := by
  obtain ⟨x₁, x₂, ⟨a, w₁, hw₁, rfl, k₁, hi₁, hp₁⟩, ⟨b, w₂, hw₂, rfl, k₂, hi₂, hp₂⟩, hmem⟩ := h
  change _ ∈ (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries d at hmem
  rw [← hv.1 _ _ hi₁, ← hv.1 _ _ hi₂]
  rcases le_total a b with hab | hba
  · exact IsShortCircuitClosure.InPosition.eq_of_mem_lowerCentralSeries' hv hab hw₁ hw₂
      hp₁ hp₂ hmem
  · have hmem' := inv_mem hmem
    rw [mul_inv_rev, inv_inv] at hmem'
    exact (IsShortCircuitClosure.InPosition.eq_of_mem_lowerCentralSeries' hv hba hw₂ hw₁
      hp₂ hp₁ hmem').symm

/-! ### The two relations are the same -/

/-- **Knots related by `R_n` are γ_n-equivalent**: the closures of the braids `q * c k`, with
`q` pure and `c k` a fixed braid whose permutation is one cycle, are short-circuit closures
through homomorphisms of pure braid groups. -/
theorem ClosureGammaRel.gammaEquivalent
    {n : ℕ} {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ClosureGammaRel n K₁ K₂) : GammaEquivalent n K₁ K₂ := by
  obtain ⟨N, b, p, hp, h₁, h₂⟩ := h
  obtain ⟨c, ι, hc, hS⟩ := exists_cycle_hom_isShortCircuitClosure
  have hN : 1 ≤ N := h₁.one_le
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  obtain ⟨a, q, hq, hab⟩ := exists_conj_eq_pure_mul h₁ (hc k)
  have h₁' : IsClosure (q * c k) K₁ := by
    rw [← hab]
    exact h₁.conj a
  have hnorm := lowerCentralSeries_pureBraidGroup_normal (k + 1) (n - 1)
  have hp' : a * p * a⁻¹ ∈ (PureBraidGroup (k + 1)).lowerCentralSeries (n - 1) :=
    hnorm.conj_mem p hp a
  have hpp : a * p * a⁻¹ ∈ PureBraidGroup (k + 1) :=
    Subgroup.lowerCentralSeries_le_self _ _ hp'
  have h₂' : IsClosure (a * p * a⁻¹ * q * c k) K₂ := by
    have h3 := h₂.conj a
    have e : a * (p * b) * a⁻¹ = a * p * a⁻¹ * q * c k := by
      rw [mul_assoc (a * p * a⁻¹) q, ← hab]
      group
    rwa [e] at h3
  refine ⟨InfinitePureBraidGroup.of k (ι k ⟨q, hq⟩),
    InfinitePureBraidGroup.of k (ι k ⟨a * p * a⁻¹ * q, mul_mem hpp hq⟩),
    hS k ⟨q, hq⟩ K₁ h₁', hS k ⟨_, mul_mem hpp hq⟩ K₂ h₂', ?_⟩
  -- the quotient of the two elements is the image of the inverse of the conjugate of `p`
  have hmem : (⟨a * p * a⁻¹, hpp⟩ : ↥(PureBraidGroup (k + 1)))⁻¹ ∈
      (⊤ : Subgroup ↥(PureBraidGroup (k + 1))).lowerCentralSeries (n - 1) := by
    apply inv_mem
    rw [← Subgroup.top_subtype_lowerCentralSeries] at hp'
    obtain ⟨y, hy, hyp⟩ := hp'
    have : y = ⟨a * p * a⁻¹, hpp⟩ := Subtype.ext hyp
    rwa [this] at hy
  have e : InfinitePureBraidGroup.of k (ι k ⟨q, hq⟩) *
      (InfinitePureBraidGroup.of k (ι k ⟨a * p * a⁻¹ * q, mul_mem hpp hq⟩))⁻¹ =
      ((InfinitePureBraidGroup.of k).comp (ι k))
        ((⟨a * p * a⁻¹, hpp⟩ : ↥(PureBraidGroup (k + 1)))⁻¹) := by
    rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
    congr 2
    apply Subtype.ext
    simp
  rw [e]
  exact InfinitePureBraidGroup.map_mem_lowerCentralSeries _ (n - 1) hmem

/-- **Knots that no Vassiliev invariant of order at most `d` tells apart are related by
`R_{d+1}`**: the class of a knot for `R_{d+1}` is an additive invariant with values in the group
of the classes, hence a Vassiliev invariant of order at most `d`. The groups of values may be
taken in the lowest universe. -/
theorem ClosureGammaRel.of_forall_isVassilievOfOrderLE {d : ℕ}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∀ (A : Type) [AddCommGroup A]
      (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Knot.Link.IsVassilievOfOrderLE d v → v K₁ = v K₂) :
    ClosureGammaRel (d + 1) K₁ K₂ := by
  obtain ⟨G, hG⟩ := ClosureGammaRel.exists_commGroup (d + 1)
  let _ : CommGroup (Quot (ClosureGammaRel (d + 1))) := G
  let v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      Additive (Quot (ClosureGammaRel (d + 1))) :=
    fun K => Additive.ofMul (Quot.mk (ClosureGammaRel (d + 1)) K)
  have hv : ∀ K K', ClosureGammaRel (d + 1) K K' → v K = v K' := fun K K' hK =>
    congrArg Additive.ofMul (Quot.sound hK)
  have hadd : ∀ K₁ K₂ K, Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂ := by
    intro K₁ K₂ K hK
    obtain ⟨K', hK', hmul⟩ := hG K₁ K₂
    have hiso : K.IsotopicB K' := hK.isotopic hK'
    rw [hv K K' (ClosureGammaRel.of_isotopic (d + 1) hiso)]
    exact congrArg Additive.ofMul hmul.symm
  have e := h _ v (ClosureGammaRel.isVassilievOfOrderLE (d + 1) (Nat.succ_pos d) v hv hadd)
  have e' : Quot.mk (ClosureGammaRel (d + 1)) K₁ = Quot.mk (ClosureGammaRel (d + 1)) K₂ :=
    Additive.ofMul.injective e
  exact (ClosureGammaRel.equivalence (d + 1)).eqvGen_iff.1 (Quot.eqvGen_exact e')

/-- **γ_n-equivalent knots are related by `R_n`**, for `n` positive: a Vassiliev invariant of
order less than `n` does not tell γ_n-equivalent knots apart. -/
theorem GammaEquivalent.closureGammaRel
    {n : ℕ} (hn : 0 < n)
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent n K₁ K₂) : ClosureGammaRel n K₁ K₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact ClosureGammaRel.of_forall_isVassilievOfOrderLE fun A _ v hv =>
    GammaEquivalent.eq_of_isVassilievOfOrderLE' hv h

/-- **γ_n-equivalence is the relation `R_n` of the closures of braids**, for `n` positive. -/
theorem gammaEquivalent_eq_closureGammaRel {n : ℕ} (hn : 0 < n) :
    GammaEquivalent n = ClosureGammaRel n := by
  funext K₁ K₂
  exact propext ⟨fun h => h.closureGammaRel hn, fun h => h.gammaEquivalent⟩

end Braid
