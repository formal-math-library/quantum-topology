/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Bridge.Proofs.Cluster.ThetaBases.Finiteness
import Canon.Bridge.Proofs.Cluster.ThetaBases.Principal
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ChamberVectors

/-!
# Proof of the positivity of theta functions

The coefficients of the theta functions are natural numbers, and with finitely many broken lines
in every cluster chamber their sums in the variables of all seeds are one element.
-/

noncomputable section

open MvPolynomial Matrix Finset
open FurtherTheorems.ThetaBases (fockGoncharovChamber exists_isChamberVectors_foldl
  interior_subset_chamberCone seedCoordinates_submatrix)

namespace Cluster

open SkewSymmetrizableSeed ScatteringDiagram

variable {n : ℕ} {ex : Finset (Fin n)} (ε : Matrix (Fin n) (Fin n) ℤ)

/-- A label is an exchangeable one of the first copy exactly when it is exchangeable. -/
theorem finSumFinEquiv_symm_mem_iff (i : Fin (n + n)) :
    i ∈ ex.map (Fin.castAddEmb n) ↔
      finSumFinEquiv.symm i ∈ ex.map Function.Embedding.inl := by
  obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  rcases l with a | a
  · simp
  · refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    have := congrArg Fin.val hx
    simp at this
    omega

/-- The initial seed with the labels renamed. -/
theorem renameMatrix_principal :
    renameMatrix finSumFinEquiv.symm finSumFinEquiv_symm_mem_iff
      (Matrix.of fun (i : Fin (n + n)) (j : (ex.map (Fin.castAddEmb n) : Finset (Fin (n + n)))) =>
        Sum.elim (fun a => ε (Sum.elim id id (finSumFinEquiv.symm j.1)) a)
          (fun a => if a = Sum.elim id id (finSumFinEquiv.symm j.1) then 1 else 0)
          (finSumFinEquiv.symm i)) = principalExchangeMatrix ex ε := by
  ext i j
  simp [renameMatrix, principalExchangeMatrix]

/-- **Positivity of theta functions.**

Route: Gross, Hacking, Keel and Kontsevich's proof. The diagram exists and is unique up to
equivalence, their Theorem 1.12 (`Cluster.IsScaledFullRank.exists_isClusterDiagram`,
`Cluster.ScatteringDiagram.IsClusterDiagram.isEquivalent`).  The coefficients are natural numbers by
the positivity of broken lines
(`Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_multiplierTheta`), which comes from that of
the walls, their Theorem 1.13 (`Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`).
The sums at two points correspond under the crossings of the walls between them, their Theorem 3.5
(`Cluster.ScatteringDiagram.lineSum_eq_coeff_thetaTransport`);
the seeds have chambers spanned by their g-vectors (`Cluster.IsChamberVectors.isGVector`), and
mutation invariance, their Theorem 1.24 (`Cluster.IsClusterFamily.coeff_thetaTransport_shear`),
carries the sums of a chamber to the next one in the variables of its seed, which is what their
Theorem 4.4 gives (`Cluster.IsChamberVectors.finsum_eq_finsum`).
Finiteness in `C⁺` passes to every chamber, their Proposition 7.1, by the same mutation invariance
(`Cluster.IsChamberVectors.finite_support_lineSum_iff`).
Departure: the chambers and g-vectors come by induction on the mutations, and the g-vectors have
no coefficient coordinates by the least exponents of the coefficients in subtraction-free
expressions.  Theorem 1.13 is proved by induction on the degree, sorting the walls at a joint with
the pentagon identity (`Cluster.Positivity.Slope.exists_sorted_good`), not by the perturbations of
their Appendix C. -/
theorem thetaFunction_positivity_proved {n : ℕ} (ex : Finset (Fin n)) (d : Fin n → ℕ+)
    (ε : Matrix (Fin n) (Fin n) ℤ)
    (hε : ∀ i j, i ∈ ex ∨ j ∈ ex → ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) :
    let dd : Fin n ⊕ Fin n → ℕ+ := Sum.elim d d
    let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d
    let B₀ : Matrix (Fin (n + n)) (ex.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ :=
      Matrix.of fun i j => Sum.elim (fun a => ε (Sum.elim id id (finSumFinEquiv.symm j.1)) a)
        (fun a => if a = Sum.elim id id (finSumFinEquiv.symm j.1) then 1 else 0)
        (finSumFinEquiv.symm i)
    let x₀ : Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ) := fun i =>
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X (finSumFinEquiv.symm i))
    let seed := fun ks : List ex => ks.foldl (fun S (k : ex) => SkewSymmetrizableSeed.mutationAt
      ⟨Fin.castAddEmb n k, Finset.mem_map_of_mem _ k.2⟩ S.1 S.2) (x₀, B₀)
    let chamber : List ex → Set (Fin n ⊕ Fin n → ℝ) := fun ks =>
      interior ((fun Q => Q ∘ Sum.inl) ⁻¹' fockGoncharovChamber ε ks)
    (∀ ks, ∃ g : Fin n → Fin n → ℤ, (∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (g i)) ∧
      Submodule.span ℤ (Set.range g) = ⊤ ∧
        fockGoncharovChamber ε ks = {x | ∃ c : Fin n → ℝ, (∀ i ∈ ex, 0 ≤ c i) ∧
          x = ∑ i, c i • fun a => (dualBasisPoint d (g i) a : ℝ)}) ∧
    (∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram dd) ∧
    (∀ 𝔇 𝔇' : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram dd → 𝔇'.IsClusterDiagram dd →
      𝔇.IsEquivalent dd 𝔇') ∧
    ∀ (𝔇 : ScatteringDiagram B ℚ) (h𝔇 : 𝔇.IsClusterDiagram dd) (m : Fin n → ℤ),
      (∀ Q : Fin n ⊕ Fin n → ℝ, Q ∉ 𝔇.support → ∀ a : Fin n ⊕ Fin n → ℤ,
        (∃ c : ℕ, 𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0)) a = c) ∧
        (𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0)) a ≠ 0 →
          ∃ (b : Fin n → ℤ) (e : Fin n → ℕ),
            a = dualBasisPoint dd (Sum.elim b fun j => (e j : ℤ)))) ∧
      (dualBasisPoint dd (Sum.elim m 0) ∈ 𝔇.thetaIndexSet h𝔇 ↔
        ∀ ks, ∀ Q ∈ chamber ks, LinearIndependent ℚ Q →
          Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd (Sum.elim m 0)) Q)) ∧
      (dualBasisPoint dd (Sum.elim m 0) ∈ 𝔇.thetaIndexSet h𝔇 →
        ∃ f : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ),
          ∀ ks (g : Fin n → Fin n → ℤ),
            (∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (g i)) →
            ∀ Q ∈ chamber ks, LinearIndependent ℚ Q →
              ∃ P : (Fin n → ℤ) × (Fin n → ℕ) →₀ ℕ,
                (∀ b e, (P (b, e) : ℚ) = 𝔇.multiplierTheta dd Q (dualBasisPoint dd (Sum.elim m 0))
                  (dualBasisPoint dd (Sum.elim (∑ i, b i • g i) fun j => (e j : ℤ)))) ∧
                f = P.sum fun y c => (c : FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) *
                  (∏ i, (seed ks).1 (Fin.castAdd n i) ^ y.1 i) *
                  ∏ j, x₀ (Fin.natAdd n j) ^ y.2 j) := by
  intro dd B B₀ x₀ seed chamber
  classical
  have hB := isScaledFullRank_principalExchangeMatrix hε
  have hren : renameMatrix finSumFinEquiv.symm finSumFinEquiv_symm_mem_iff B₀ =
      principalExchangeMatrix ex ε := renameMatrix_principal ε
  simp only [B, ScatteringDiagram.thetaIndexSet]
  rw [show principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d =
      scaledMatrix dd (principalExchangeMatrix ex ε) from
    (scaledMatrix_principalExchangeMatrix ex d ε).symm]
  set x : Fin n ⊕ Fin n → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ) := fun l =>
    algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℚ) _ (X l)
  have hx₀ : x₀ ∘ finSumFinEquiv = x := funext fun l => by simp [x₀, x]
  have hfrozen : ∀ j, Fin.natAdd n j ∉ ex.map (Fin.castAddEmb n) := fun j => by
    rw [finSumFinEquiv_symm_mem_iff, finSumFinEquiv_symm_apply_natAdd]
    simp
  have htrop : ∀ S, LabelledReachable (x₀, B₀) S → ∀ j l,
      HasTropicalValue (Sum.inr j) (S.1 l) (if l = Fin.natAdd n j then 1 else 0) := fun S hS j =>
    hasTropicalValue_of_labelledReachable (hfrozen j) (fun l => by
      have h := hasTropicalValue_X (σ := Fin n ⊕ Fin n) (Sum.inr j) (finSumFinEquiv.symm l)
      simpa only [Equiv.symm_apply_eq, finSumFinEquiv_apply_right] using h) hS
  have hreach : ∀ ks, LabelledReachable (x₀, B₀) (seed ks) := fun ks => by
    induction ks using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton ks k ih =>
      simp only [seed, List.foldl_append]
      exact ih.tail ⟨_, rfl⟩
  have hconst : ∀ S, LabelledReachable (x₀, B₀) S → ∀ j,
      S.1 (Fin.natAdd n j) = x₀ (Fin.natAdd n j) := by
    intro S hS j
    induction hS with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      have hk : Fin.natAdd n j ≠ (k : Fin (n + n)) := fun e => hfrozen j (by rw [e]; exact k.2)
      simp only [mutationAt]
      rw [Function.update_of_ne hk, ih]
  -- the vectors of a seed, and its chamber as the cone on them
  have hchain : ∀ ks, ∃ v,
      IsChamberVectors ((seed ks).1 ∘ finSumFinEquiv) x (principalExchangeMatrix ex ε) v ∧
        ∀ Q : Fin n ⊕ Fin n → ℝ, Q ∘ Sum.inl ∈ fockGoncharovChamber ε ks ↔
          ∃ c : Fin n ⊕ Fin n → ℝ, (∀ i ∈ ex.map Function.Embedding.inl, 0 ≤ c i) ∧
            Q = ∑ i, c i • fun j => (dualBasisPoint dd (v i) j : ℝ) := by
    intro ks
    have hblock : principalExchangeMatrix ex ε =
        (fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val := by
      ext i ⟨j, hj⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
      rcases i with i | i <;> simp [principalExchangeMatrix, one_apply, eq_comm]
    have hE : ∀ i, ∀ j ∈ ex.map Function.Embedding.inl,
        ((dd i : ℕ) : ℤ) * fromBlocks ε 1 (-1) 0 i j =
          -(((dd j : ℕ) : ℤ) * fromBlocks ε 1 (-1) 0 j i) := fun i l hl => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hl
      rcases i with i | i
      · exact hε i j (.inr hj)
      · by_cases h : i = j
        · simp [dd, h]
        · simp [h, Ne.symm h]
    set dir : ex → (ex.map (Fin.castAddEmb n) : Finset (Fin (n + n))) := fun k =>
      ⟨Fin.castAddEmb n k, mem_map_of_mem _ k.2⟩
    obtain ⟨v, hv, hcone⟩ := exists_isChamberVectors_foldl (d := dd) finSumFinEquiv.symm
      finSumFinEquiv_symm_mem_iff (ks.map dir) (T := (x₀, B₀))
      (fun U hU l => (htrop U hU ((finSumFinEquiv.symm l).elim id id) l).ne_zero)
      (by rwa [hren]) (hren.trans hblock) hE
    rw [List.foldl_map, hren, Equiv.symm_symm, hx₀] at hv
    refine ⟨v, hv, fun Q => Iff.trans ?_ (hcone Q)⟩
    have hl : ((ks.map dir).map (Equiv.subtypeEquiv finSumFinEquiv.symm
        finSumFinEquiv_symm_mem_iff)).map Subtype.val = (ks.map Subtype.val).map Sum.inl := by
      simp only [List.map_map]
      exact List.map_congr_left fun k _ => by simp [dir]
    simp only [fockGoncharovChamber, hl, Set.mem_ofPred_eq, Finset.forall_mem_map,
      Function.Embedding.inl_apply, seedCoordinates_submatrix Sum.inl_injective]
    rfl
  have hdata : ∀ ks w,
      IsChamberVectors ((seed ks).1 ∘ finSumFinEquiv) x (principalExchangeMatrix ex ε) w →
        (∀ i, w (Sum.inl i) = Sum.elim (w (Sum.inl i) ∘ Sum.inl) 0) ∧
          ∀ i, IsGVector ε ((seed ks).1 (Fin.castAdd n i)) (w (Sum.inl i) ∘ Sum.inl) := by
    intro ks w hw
    have h := fun i => hw.isGVector hε i fun j => by
      have hne : Fin.castAdd n i ≠ Fin.natAdd n j := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      have h := htrop _ (hreach ks) j (Fin.castAdd n i)
      rw [if_neg hne] at h
      simpa only [Function.comp_apply, finSumFinEquiv_apply_left] using h
    refine ⟨fun i => ?_, fun i => by simpa using (h i).2⟩
    conv_lhs => rw [← Sum.elim_comp_inl_inr (w (Sum.inl i)), (h i).1]
  have hchamber : ∀ ks v, (∀ Q : Fin n ⊕ Fin n → ℝ, Q ∘ Sum.inl ∈ fockGoncharovChamber ε ks ↔
      ∃ c : Fin n ⊕ Fin n → ℝ, (∀ i ∈ ex.map Function.Embedding.inl, 0 ≤ c i) ∧
        Q = ∑ i, c i • fun j => (dualBasisPoint dd (v i) j : ℝ)) →
          ∀ Q ∈ chamber ks, Q ∈ chamberCone (ex.map Function.Embedding.inl) dd v :=
    fun ks v hv Q hQ => interior_subset_chamberCone _ _ _ (by
      rwa [← show (fun Q => Q ∘ Sum.inl) ⁻¹' fockGoncharovChamber ε ks = _ from Set.ext hv])
  obtain ⟨𝔇₀, h₀⟩ := hB.exists_isClusterDiagram
  refine ⟨fun ks => ?_, ⟨𝔇₀, h₀⟩, fun 𝔇 𝔇' h h' => h.isEquivalent h', fun 𝔇 h m => ?_⟩
  · obtain ⟨v, hv, hcone⟩ := hchain ks
    obtain ⟨hv₁, hg⟩ := hdata ks v hv
    have hv₂ : ∀ i, v (Sum.inr i) = Pi.single (Sum.inr i) 1 := fun i =>
      hv.apply_of_notMem (by simp)
    refine ⟨_, hg, Submodule.eq_top_iff'.2 fun w =>
      (Submodule.mem_span_range_iff_exists_fun ℤ).2 ?_, Set.ext fun y => ?_⟩
    · obtain ⟨a, ha⟩ := hv.exists_sum_smul_eq (Sum.elim w 0)
      refine ⟨a ∘ Sum.inl, funext fun l => ?_⟩
      simpa [Fintype.sum_sum_type, Finset.sum_apply, hv₂, Pi.single_apply] using
        congrFun ha (Sum.inl l)
    · have hexpand : ∀ c : Fin n ⊕ Fin n → ℝ,
          (∑ l, c l • fun a => (dualBasisPoint dd (v l) a : ℝ)) = Sum.elim
            (∑ i, c (Sum.inl i) • fun a => (dualBasisPoint d (v (Sum.inl i) ∘ Sum.inl) a : ℝ))
            (fun a => c (Sum.inr a) * ((multiplierLcm d / d a : ℕ) : ℝ)) := fun c => by
        funext l
        rcases l with a | a
        · simp [Finset.sum_apply, Fintype.sum_sum_type, hv₂, cast_dualBasisPoint, dd,
            multiplierLcm_sumElim_self]
        · simp only [Finset.sum_apply, Fintype.sum_sum_type, hv₂]
          rw [Finset.sum_eq_zero fun i _ => by rw [hv₁]; simp [cast_dualBasisPoint]]
          simp [cast_dualBasisPoint, dd, multiplierLcm_sumElim_self, Pi.single_apply]
      refine (hcone (Sum.elim y 0)).trans ?_
      simp only [hexpand]
      refine ⟨fun ⟨c, hc, h⟩ => ⟨c ∘ Sum.inl, fun i hi => hc _ (mem_map_of_mem _ hi),
        congrArg (· ∘ Sum.inl) h⟩, fun ⟨c, hc, h⟩ => ⟨Sum.elim c 0, fun l hl => ?_, ?_⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hl
        exact hc i hi
      · funext l
        rcases l with a | a
        · exact congrFun h a
        · simp
  set g₀ : Fin n ⊕ Fin n → ℤ := Sum.elim m 0
  set G := dualBasisPoint dd g₀
  have hGm : IsMultiplierExponent dd G := isMultiplierExponent_dualBasisPoint dd g₀
  have hinj : Function.Injective
      (wallExponent (scaledMatrix dd (principalExchangeMatrix ex ε))) := fun p q h =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hB.injective h) j)
  have hD : ∀ ν, ∀ j : Fin n, 0 ≤ degreeCoord (ex := ex) ν j := fun ν j =>
    Finset.sum_nonneg fun l _ => by split_ifs <;> simp
  obtain ⟨Q₀, hQ₀int, hQ₀li⟩ := exists_mem_interior_positiveChamber
    (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n))
  have hQ₀ := IsGenericOn.of_linearIndependent hQ₀li
  have hQ₀w := fun i => pos_of_mem_interior_positiveChamber (i := i) hQ₀int hQ₀li
  -- finiteness in the positive chamber gives finiteness in every chamber
  have hfin : G ∈ 𝔇.chamberThetaExponents dd → ∀ T w, IsChamberVectors (T : Fin n ⊕ Fin n → _) x
      (principalExchangeMatrix ex ε) w → ∀ z, IsGenericOn 0 z →
        z ∈ chamberCone (ex.map Function.Embedding.inl) dd w →
          (Function.support ((𝔇.rescale dd).lineSum 1 G z)).Finite := fun hΘ T w hw z hz hzw =>
    (hw.finite_support_lineSum_iff hB h g₀ hz hzw hQ₀ hQ₀w).2
      ((h.finite_iff_finite_support_lineSum hinj hQ₀ hGm).1 (hΘ.2 Q₀ hQ₀int hQ₀li))
  refine ⟨fun Q _ a => ⟨(h.exists_nat_multiplierTheta h.skew Q hGm a).1, fun ha => ?_⟩,
    ⟨fun hΘ ks Q hQ hQli => ?_, fun hall => ⟨hGm, fun Q hQ hQli => ?_⟩⟩, fun hΘ => ?_⟩
  · obtain ⟨ν, rfl⟩ := (h.exists_nat_multiplierTheta h.skew Q hGm a).2 ha
    refine ⟨fun l => m l + ∑ j, degreeCoord ν j * ε j l, fun j => (degreeCoord ν j).toNat, ?_⟩
    rw [← dualBasisPoint_add_mulVec, principalExchangeMatrix_mulVec]
    congr 1
    funext l
    rcases l with l | l <;> simp [g₀, hD]
  · obtain ⟨v, hv, hcone⟩ := hchain ks
    have hQgen := IsGenericOn.of_linearIndependent hQli
    exact (h.finite_iff_finite_support_lineSum hinj hQgen hGm).2
      (hfin hΘ _ v hv Q hQgen (hchamber ks v hcone Q hQ))
  · refine hall [] Q ?_ hQli
    have hC : (fun P : Fin n ⊕ Fin n → ℝ => P ∘ Sum.inl) ⁻¹'
        fockGoncharovChamber ε ([] : List ex) =
          positiveChamber (ex.map Function.Embedding.inl) := by
      ext P
      simp [positiveChamber, fockGoncharovChamber, FurtherTheorems.ThetaBases.seedCoordinates]
    change Q ∈ interior _
    rwa [hC]
  refine ⟨∑ᶠ ν, algebraMap ℚ _ ((𝔇.rescale dd).lineSum 1 G Q₀ ν) *
    ∏ l, x l ^ (g₀ + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν)) l,
    fun ks g hg Q hQ hQli => ?_⟩
  obtain ⟨v, hv, hcone⟩ := hchain ks
  obtain ⟨hv0, hvg⟩ := hdata ks v hv
  have hvg' : ∀ i, v (Sum.inl i) = Sum.elim (g i) 0 := fun i => by
    rw [hv0, (hvg i).unique (hg i)]
  have hQv := hchamber ks v hcone Q hQ
  have hQgen := IsGenericOn.of_linearIndependent hQli
  have hfinQ := hfin hΘ _ v hv Q hQgen hQv
  choose a ha using fun ν : (ex.map Function.Embedding.inl : Finset (Fin n ⊕ Fin n)) →₀ ℕ =>
    hv.exists_sum_smul_eq (g₀ + principalExchangeMatrix ex ε *ᵥ (Nat.cast ∘ ν))
  have hainr : ∀ ν j, a ν (Sum.inr j) = degreeCoord ν j := fun ν j => by
    simpa [Fintype.sum_sum_type, Finset.sum_apply, hvg', hv.apply_of_notMem, Pi.single_apply,
      principalExchangeMatrix_mulVec, g₀] using congrFun (ha ν) (Sum.inr j)
  have hcomb : ∀ (b : Fin n → ℤ) (e : Fin n → ℤ),
      ∑ l, Sum.elim b e l • v l = Sum.elim (∑ i, b i • g i) e := fun b e => by
    funext l
    rcases l with l | l <;>
      simp [Fintype.sum_sum_type, Finset.sum_apply, hvg', hv.apply_of_notMem, Pi.single_apply]
  set key := fun ν => ((fun i => a ν (Sum.inl i)), fun j => (degreeCoord ν j).toNat)
  have hexp : ∀ ν, dualBasisPoint dd
      (Sum.elim (∑ i, (key ν).1 i • g i) fun j => ((key ν).2 j : ℤ)) =
        G + wallExponent (scaledMatrix dd (principalExchangeMatrix ex ε)) ν := fun ν => by
    rw [← dualBasisPoint_add_mulVec, ← ha ν, ← hcomb]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases l with l | l <;> simp [key, hainr, hD]
  choose N hN using fun y : (Fin n → ℤ) × (Fin n → ℕ) =>
    (h.exists_nat_multiplierTheta h.skew Q hGm
      (dualBasisPoint dd (Sum.elim (∑ i, y.1 i • g i) fun j => (y.2 j : ℤ)))).1
  have hNkey : ∀ ν, ((N (key ν) : ℕ) : ℚ) = (𝔇.rescale dd).lineSum 1 G Q ν := fun ν => by
    rw [← hN, hexp, multiplierTheta_add_wallExponent h hinj hQgen hGm]
  have hsupp : ∀ y, N y ≠ 0 → y ∈ hfinQ.toFinset.image key := by
    intro y hy
    have hne := hN y ▸ (Nat.cast_ne_zero (R := ℚ)).2 hy
    obtain ⟨ν, hν⟩ := (h.exists_nat_multiplierTheta h.skew Q hGm _).2 hne
    rw [← dualBasisPoint_add_mulVec, ← ha ν, ← hcomb] at hν
    have hcoef := eq_of_sum_smul_eq hv.exists_sum_smul_eq (dualBasisHom_injective dd hν)
    have hy' : y = key ν := Prod.ext (funext fun i => congrFun hcoef (Sum.inl i))
      (funext fun j => by
        have := congrFun hcoef (Sum.inr j)
        simp only [Sum.elim_inr, hainr] at this
        simp [key, ← this])
    refine Finset.mem_image.2 ⟨ν, hfinQ.mem_toFinset.2 ?_, hy'.symm⟩
    rw [Function.mem_support, ← hNkey, ← hy']
    exact Nat.cast_ne_zero.2 hy
  refine ⟨Finsupp.onFinset (hfinQ.toFinset.image key) N fun y hy => hsupp y hy,
    fun b e => (hN (b, e)).symm, ?_⟩
  rw [Finsupp.onFinset_sum _ fun y => by simp, Finset.sum_image,
    ← hv.finsum_eq_finsum hB h g₀ (hfin hΘ) hQ₀ hQ₀w hQgen hQv ha,
    finsum_eq_sum_of_support_subset _ (s := hfinQ.toFinset) fun ν hν =>
      hfinQ.mem_toFinset.2 fun h0 =>
        hν (mul_eq_zero_of_left ((congrArg (algebraMap ℚ _) h0).trans (map_zero _)) _)]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hNkey, map_natCast, Fintype.prod_sum_type, mul_assoc]
    congr 1
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => by simp [key])
      (Finset.prod_congr rfl fun j _ => ?_)
    simp only [Function.comp_apply, finSumFinEquiv_apply_right, hconst _ (hreach ks), hainr, key]
    rw [← zpow_natCast, Int.toNat_of_nonneg (hD ν j)]
  · intro p _ q _ hpq
    refine hinj (add_left_cancel (a := G) ?_)
    rw [← hexp, ← hexp, hpq]

end Cluster
