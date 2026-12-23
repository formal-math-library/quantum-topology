/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LatticeScattering.Crossing
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Canon.Lemmas.Cluster.Scattering.Unscale
import Canon.Lemmas.Links3.Cluster.PathProduct

/-!
# Consistent diagrams in the coordinates of the exponents and of the walls

A diagram for which the product of the crossings along every closed path in general position is the
identity scales to a diagram whose path-ordered products depend only on the end points of the path:
one path followed by the other one backwards is closed. For the converse the product along an arc is
the transport of the wall functions between points next to its ends, and transports compose.

## Main statements

* `Cluster.LatticeDiagram.IsConsistent.latticeDiagramEquiv`;
* `Cluster.LatticeDiagram.isConsistent_of_latticeDiagramEquiv`;
* `Cluster.isClusterDiagram_latticeDiagramEquiv`: the cluster scattering diagrams correspond.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ex → ℕ+} {e : ι → ℕ+}
  {B : Matrix ι ex ℤ}

namespace LatticeWall

variable {k : Type*} [CommRing k] (W : LatticeWall d k)

omit [DecidableEq ι] in
/-- The exponent of `ŷ ^ a` lies on the hyperplane of `a`. -/
theorem normal_dotProduct_wallExponent (h : IsWallScaling d e B) (j : ℕ) :
    W.normal ⬝ᵥ wallExponent B (j • W.exponent) = 0 := by
  obtain ⟨L, hL⟩ := h.exists_mul_eq
  have h0 : wallHeight W.exponent (dualBasisPoint e (wallExponent B W.exponent)) = 0 := by
    rw [← wallExponent_scaledMatrix]
    exact wallExponent_dotProduct_wallNormal h.skew W.exponent
  rw [wallExponent_nsmul, dotProduct_smul, ← W.dualNormalPairing_dualBasisPoint hL,
    dualNormalPairing, h0, mul_zero, Int.zero_ediv, smul_zero]

/-- Crossing a wall and crossing it back is the identity. -/
theorem crossingComp_crossing_neg (h : IsWallScaling d e B) (v : ι → ℝ) :
    crossingComp B (W.crossing (-v)) (W.crossing v) = fun _ => 1 := by
  have ha := ne_zero_of_gcd_eq_one W.exponent_primitive
  funext g
  ext ν
  set z := -(SignType.sign (intPairing W.normal v) : ℤ) * (W.normal ⬝ᵥ g) with hz
  have h1 : PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k)) (W.unit ^ z).val *
      PowerSeries.subst (MvPowerSeries.monomial W.exponent (1 : k)) (W.unit ^ (-z)).val = 1 := by
    have hs := PowerSeries.HasSubst.monomial ha (1 : k)
    rw [← PowerSeries.subst_mul hs, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, ← PowerSeries.coe_substAlgHom hs, map_one]
  rw [coeff_crossingComp, ← h1, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∃ j : ℕ, p.1 = j • W.exponent
  · obtain ⟨j, hj⟩ := hp
    rw [crossing, crossing, ← hz, hj, dotProduct_add, W.normal_dotProduct_wallExponent h,
      add_zero]
    congr 5
    have hv : intPairing W.normal (-v) = -intPairing W.normal v := by
      simp [intPairing]
    rw [hv, Left.sign_neg, hz, SignType.coe_neg, neg_mul_eq_neg_mul]
  · push Not at hp
    rw [crossing, coeff_subst_monomial_eq_zero ha _ hp, zero_mul, zero_mul]

/-- The product along a concatenation. -/
theorem crossingProduct_append (l l' : List ((ι → ℝ) × LatticeWall d k)) :
    crossingProduct B (l ++ l') = crossingComp B (crossingProduct B l') (crossingProduct B l) := by
  induction l with
  | nil => exact (crossingComp_one_right _).symm
  | cons x l ih => rw [List.cons_append, crossingProduct, ih, crossingProduct, crossingComp_assoc]

/-- Crossings in the opposite order and the opposite directions are inverse. -/
theorem crossingComp_crossingProduct_reverse (h : IsWallScaling d e B)
    (l : List ((ι → ℝ) × LatticeWall d k)) :
    crossingComp B (crossingProduct B (l.reverse.map fun x => (-x.1, x.2)))
      (crossingProduct B l) = fun _ => 1 := by
  induction l with
  | nil => exact crossingComp_one_left _
  | cons x l ih =>
    have h1 : crossingProduct B [(-x.1, x.2)] = x.2.crossing (-x.1) := crossingComp_one_left _
    rw [List.reverse_cons, List.map_append, crossingProduct_append, crossingProduct,
      List.map_singleton, h1, crossingComp_assoc, ← crossingComp_assoc (x.2.crossing (-x.1)), ih,
      crossingComp_one_right, crossingComp_crossing_neg x.2 h]

end LatticeWall

omit [DecidableEq ι] in
/-- The points of `M°` are the scaled exponents. -/
theorem IsMultiplierExponent.exists_dualBasisPoint_eq {m : ι → ℤ}
    (hm : IsMultiplierExponent e m) : ∃ g, dualBasisPoint e g = m := by
  choose g hg using hm
  refine ⟨g, funext fun i => ?_⟩
  refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (e i).ne_zero) ?_
  rw [hg, dualBasisPoint, ← mul_assoc, ← Nat.cast_mul, coe_mul_multiplierLcm_div]

variable {k : Type*} [CommRing k] {𝔇 : LatticeDiagram d k}

/-- A consistent diagram scales to a consistent one. -/
theorem LatticeDiagram.IsConsistent.latticeDiagramEquiv (h : IsWallScaling d e B)
    (hc : 𝔇.IsConsistent B) : (latticeDiagramEquiv h 𝔇).IsConsistent e := by
  intro Γ Γ' hΓ hΓ' h0 h1 ν l l' hl hl' m hm
  obtain ⟨g, rfl⟩ := hm.exists_dualBasisPoint_eq
  have hpath (Γ : ℝ → ι → ℝ) : ∃ γ : ℝ → ι → ℝ, (fun t => wallPoint e (γ t)) = Γ :=
    ⟨fun t => (wallPoint e).symm (Γ t), funext fun t => (wallPoint e).apply_symm_apply _⟩
  have hlist (l : List (ℝ × Wall (scaledMatrix e B) k)) : ∃ L : List (ℝ × LatticeWall d k),
      (L.map fun x => (x.1, latticeWallEquiv h x.2)) = l := by
    refine ⟨l.map fun x => (x.1, (latticeWallEquiv h).symm x.2), ?_⟩
    simp [List.map_map, Function.comp_def]
  obtain ⟨γ, rfl⟩ := hpath Γ
  obtain ⟨γ', rfl⟩ := hpath Γ'
  obtain ⟨L, rfl⟩ := hlist l
  obtain ⟨L', rfl⟩ := hlist l'
  replace h0 : γ 0 = γ' 0 := (wallPoint e).injective h0
  replace h1 : γ 1 = γ' 1 := (wallPoint e).injective h1
  have hγ := (isAdmissiblePath_wallPoint h 𝔇 γ).1 hΓ
  have hγ' := (isAdmissiblePath_wallPoint h 𝔇 γ').1 hΓ'
  have hL := (isCrossingList_wallPoint h 𝔇 γ _ L).1 hl
  have hL' := (isCrossingList_wallPoint h 𝔇 γ' _ L').1 hl'
  have hr : 𝔇.IsGeneralArc fun t => γ' (1 - t) :=
    (isAdmissiblePath_wallPoint h 𝔇 _).1 hΓ'.reverse
  have hLr : 𝔇.IsCrossingList (fun t => γ' (1 - t)) (ν.degree + 1)
      (L'.reverse.map fun x => (1 - x.1, x.2)) := by
    have hrev := hl'.reverse
    rw [← List.map_reverse, List.map_map] at hrev
    refine (isCrossingList_wallPoint h 𝔇 _ _ _).1 ?_
    rw [List.map_map]
    exact hrev
  have hd := hγ.contDiff.differentiable (by simp)
  have hd' := hγ'.contDiff.differentiable (by simp)
  set A := L.map fun x => (deriv γ x.1, x.2) with hA
  set A' := L'.map fun x => (deriv γ' x.1, x.2) with hA'
  have hmap : (L'.reverse.map fun x => (1 - x.1, x.2)).map
      (fun x => (deriv (fun t => γ' (1 - t)) x.1, x.2)) =
        A'.reverse.map fun x => (-x.1, x.2) := by
    rw [hA', ← List.map_reverse, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => Prod.ext ?_ rfl
    simp [deriv_comp_const_sub]
  have hloop : AgreeTo ν.degree (LatticeWall.crossingProduct B
      (A ++ A'.reverse.map fun x => (-x.1, x.2))) fun _ => 1 := by
    intro g μ hμ
    have := hc (ν.degree + 1) 2 (fun i => if i = 1 then γ 1 else γ 0)
      (fun i => if i = 0 then γ else fun t => γ' (1 - t))
      (fun i => if i = 0 then L else L'.reverse.map fun x => (1 - x.1, x.2)) rfl ?_ g μ
      (Nat.lt_succ_of_le hμ)
    · rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at this
      simp only [↓reduceIte, one_ne_zero, hmap] at this
      exact this
    · intro i hi
      interval_cases i
      · exact ⟨hγ, rfl, rfl, hL⟩
      · exact ⟨hr, by simp [h1], by simp [h0], hLr⟩
  have hinv : crossingComp B (LatticeWall.crossingProduct B A')
      (LatticeWall.crossingProduct B (A'.reverse.map fun x => (-x.1, x.2))) = fun _ => 1 := by
    have := LatticeWall.crossingComp_crossingProduct_reverse h (A'.reverse.map fun x => (-x.1, x.2))
    rwa [← List.map_reverse, List.reverse_reverse, List.map_map, List.map_congr_left (g := id)
      fun x _ => by simp, List.map_id] at this
  have key : AgreeTo ν.degree (LatticeWall.crossingProduct B A)
      (LatticeWall.crossingProduct B A') := by
    have h2 := AgreeTo.crossingComp (B := B) (AgreeTo.refl ν.degree
      (LatticeWall.crossingProduct B A')) hloop
    rwa [LatticeWall.crossingProduct_append, crossingComp_assoc, hinv, crossingComp_one_left,
      crossingComp_one_right] at h2
  have htr (γ : ℝ → ι → ℝ) (L : List (ℝ × LatticeWall d k)) (hγ : 𝔇.IsGeneralArc γ)
      (hL : 𝔇.IsCrossingList γ (ν.degree + 1) L) :
      ∀ x ∈ L, intPairing x.2.normal (deriv γ x.1) ≠ 0 := fun x hx => by
    obtain ⟨ht, hW, -, hs⟩ := (hL.mem_iff x).1 hx
    exact hγ.transversal x.1 (Set.Ioo_subset_Icc_self ht) x.2 hW hs
  rw [← crossingProduct_eq_classicalPathOrderedProduct h hd L (htr γ L hγ hL),
    ← crossingProduct_eq_classicalPathOrderedProduct h hd' L' (htr γ' L' hγ' hL')]
  exact key g ν le_rfl

/-- A diagram is consistent if the scaled one is. -/
theorem LatticeDiagram.isConsistent_of_latticeDiagramEquiv {k : Type*} [Field k] [CharZero k]
    {𝔇 : LatticeDiagram d k} (h : IsWallScaling d e B)
    (hc : (latticeDiagramEquiv h 𝔇).IsConsistent e) : 𝔇.IsConsistent B := by
  intro K r P γ l hP hγ g ν hν
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by omega⟩
  set 𝔇' := latticeDiagramEquiv h 𝔇
  have hF := (𝔇'.rescale e).isConsistentFamily_wallFunctionAt h.skew
    (hc.isQuantumConsistent_rescale h.hasMultipliers)
  set T := pathTransport (scaledMatrix e B) (1 : kˣ) (𝔇'.rescale e).wallFunctionAt
  -- the transport of the wall functions next to the ends of a path
  let Near : (ι → ℝ) → (ι → ℝ) → ((ι → ℤ) → MvPowerSeries ex k) → Prop := fun p p' Φ =>
    ∃ U₀ U₁ : Set (ι → ℝ), IsOpen U₀ ∧ IsOpen U₁ ∧ wallPoint e p ∈ U₀ ∧ wallPoint e p' ∈ U₁ ∧
      ∀ a ∈ U₀, ∀ b ∈ U₁, IsGenericOn 0 a → IsGenericOn 0 b →
        AgreeTo N (fun g => T a b (dualBasisPoint e g)) Φ
  have hcomp {p p' p'' : ι → ℝ} {Φ Φ' : (ι → ℤ) → MvPowerSeries ex k} (h₁ : Near p p' Φ)
      (h₂ : Near p' p'' Φ') : Near p p'' (crossingComp B Φ' Φ) := by
    obtain ⟨U₀, U₁, hU₀, hU₁, hp, hp', hU⟩ := h₁
    obtain ⟨V₀, V₁, hV₀, hV₁, hq, hq', hV⟩ := h₂
    obtain ⟨c, hc, hcg⟩ := exists_isGenericOn_zero_mem (hU₁.inter hV₀) ⟨hp', hq⟩
    refine ⟨U₀, V₁, hU₀, hV₁, hp, hq', fun a ha b hb hag hbg => ?_⟩
    have hT : crossingComp B (fun g => T c b (dualBasisPoint e g))
        (fun g => T a c (dualBasisPoint e g)) = fun g => T a b (dualBasisPoint e g) :=
      funext fun g => by
        rw [← crossingComp_scaledMatrix, hF.crossingComp_pathTransport h.skew hag hcg hbg]
    rw [← hT]
    exact AgreeTo.crossingComp (hV c hc.2 b hb hcg hbg) (hU a ha c hc.1 hag hcg)
  have harc (i : ℕ) (hi : i < r) : Near (P i) (P (i + 1))
      (LatticeWall.crossingProduct B ((l i).map fun x => (deriv (γ i) x.1, x.2))) := by
    obtain ⟨hγi, h0, h1, hl⟩ := hγ i hi
    have htr : ∀ x ∈ l i, intPairing x.2.normal (deriv (γ i) x.1) ≠ 0 := fun x hx => by
      obtain ⟨ht, hW, -, hs⟩ := (hl.mem_iff x).1 hx
      exact hγi.transversal x.1 (Set.Ioo_subset_Icc_self ht) x.2 hW hs
    have hΓ := (isAdmissiblePath_wallPoint h 𝔇 (γ i)).2 hγi
    have hl' := (isCrossingList_wallPoint h 𝔇 (γ i) N (l i)).2 hl
    obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hU⟩ := ScatteringDiagram.exists_agreeTo_pathOrderedProduct
      h.skew hF ((ScatteringDiagram.isAdmissiblePath_rescale_iff 𝔇' e _).2 hΓ)
      (hl'.rescale (d := e))
    refine ⟨U₀, U₁, hU₀, hU₁, h0 ▸ hx₀, h1 ▸ hx₁, fun a ha b hb hag hbg m μ hμ => ?_⟩
    rw [crossingProduct_eq_classicalPathOrderedProduct h
      (hγi.contDiff.differentiable (by simp)) _ htr,
      ScatteringDiagram.classicalPathOrderedProduct_eq h.hasMultipliers _ _ (fun x hx => ?_) _
        (isMultiplierExponent_dualBasisPoint e m)]
    · exact hU a ha b hb hag hbg _ μ hμ
    · obtain ⟨ht0, ht1, hW, -, hmem⟩ := (hl'.2.2 x).1 hx
      exact hΓ.2.2.2.2.2 _ ⟨ht0.le, ht1.le⟩ _ hW hmem
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rfl
  have hall : ∀ j, 1 ≤ j → j ≤ r → Near (P 0) (P j) (LatticeWall.crossingProduct B
      ((List.range j).flatMap fun i => (l i).map fun x => (deriv (γ i) x.1, x.2))) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      simpa [List.range_succ] using harc 0 hr
    | succ j _ ih =>
      intro hjr
      rw [List.range_succ, List.flatMap_append, LatticeWall.crossingProduct_append,
        List.flatMap_singleton]
      exact hcomp (ih (by omega)) (harc j hjr)
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hU⟩ := hall r hr le_rfl
  obtain ⟨a, ha, hag⟩ := exists_isGenericOn_zero_mem (hU₀.inter hU₁) ⟨hx₀, hP ▸ hx₁⟩
  rw [← hU a ha.1 a ha.2 hag hag g ν (Nat.lt_succ_iff.1 hν)]
  simp only [T, pathTransport_self]

omit [DecidableEq ι] in
/-- A wall is an initial one in both coordinates or in none. -/
theorem isInitial_latticeWallEquiv (h : IsWallScaling d e B) (W : LatticeWall d k) (j : ex) :
    (latticeWallEquiv h W).IsInitial j ↔ W.IsInitial j := by
  classical
  have hs : wallHyperplane (Finsupp.single j 1) = wallPoint e '' {g : ι → ℝ | g j = 0} := by
    ext y
    obtain ⟨x, rfl⟩ := (wallPoint e).surjective y
    rw [(wallPoint e).injective.mem_set_image, wallHyperplane, Set.mem_ofPred_eq,
      h.intPairing_eq_zero_iff (gcd_single_one j), Set.mem_ofPred_eq,
      Finset.sum_eq_single j (fun i _ hij => by simp [Finsupp.single_eq_of_ne hij]) (by simp)]
    simp
  have hW : (latticeWallEquiv h W).support = wallPoint e '' W.support := rfl
  rw [Wall.IsInitial, LatticeWall.IsInitial, hs, hW, (wallPoint e).injective.image_injective.eq_iff,
    latticeWallEquiv_normal, latticeWallEquiv_series]
  exact and_left_comm

/-- **The cluster scattering diagrams of the two coordinates correspond.** -/
theorem isClusterDiagram_latticeDiagramEquiv {k : Type*} [Field k] [CharZero k]
    (h : IsWallScaling d e B) (𝔇 : LatticeDiagram d k) :
    (latticeDiagramEquiv h 𝔇).IsClusterDiagram e ↔ 𝔇.IsClusterDiagram B := by
  have hin (W : LatticeWall d k) : (latticeWallEquiv h W).IsIncoming ↔
      (fun i => (wallExponent B W.exponent i : ℝ)) ∈ W.support := by
    rw [← wallPoint_mem_wall h, wallPoint_intCast, ← wallExponent_scaledMatrix]
    rfl
  simp only [ScatteringDiagram.IsClusterDiagram, (latticeWallEquiv h).surjective.exists,
    (latticeWallEquiv h).surjective.forall, mem_scaled_walls, isInitial_latticeWallEquiv, hin]
  exact ⟨fun ⟨_, h1, h2, h3⟩ => ⟨LatticeDiagram.isConsistent_of_latticeDiagramEquiv h h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h.hasMultipliers, h1.latticeDiagramEquiv h, h2, h3⟩⟩

end Cluster
