/-
Lemmas only: curves in two disjoint parts of a manifold.
-/
import Canon.Lemmas.BareCurves.Value.Regular
import Canon.Lemmas.BareCurves.Value.SplitWeight

/-!
# Curves in two disjoint parts

The curves of a manifold with two disjoint open parts are disjoint unions of curves in both parts.

## Main results

* `BareCurves.isIsomorphic_partIn_sum`: the parts of a disjoint union.
* `BareCurves.isClean_of_partIn`: the union is clean if its parts are.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open FurtherProofs.OoguriVafa (isBiholomorphism_of_isHolomorphic)
open scoped ContDiff

noncomputable section

namespace BareCurves

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

section Sum

variable {S T R : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [TopologicalSpace R]
  [ChartedSpace (EuclideanHalfSpace 2) R] {f : S ⊕ T → R}

/-- The first part of a holomorphic map of a disjoint union is holomorphic. -/
theorem isHolomorphic_comp_inl (hf : IsHolomorphic f) : IsHolomorphic fun p : S => f (.inl p) := by
  refine ⟨hf.1.comp continuous_inl, fun e he e' he' =>
    hf.2 (e.lift_openEmbedding IsOpenEmbedding.inl) ?_ e' he'⟩
  have h : Nonempty (EuclideanHalfSpace 2) := inferInstance
  simp +instances only [atlas, ChartedSpace.sum, h, ↓reduceDIte]
  exact .inl ⟨e, he, rfl⟩

/-- The second part of a holomorphic map of a disjoint union is holomorphic. -/
theorem isHolomorphic_comp_inr (hf : IsHolomorphic f) : IsHolomorphic fun p : T => f (.inr p) := by
  refine ⟨hf.1.comp continuous_inr, fun e he e' he' =>
    hf.2 (e.lift_openEmbedding IsOpenEmbedding.inr) ?_ e' he'⟩
  have h : Nonempty (EuclideanHalfSpace 2) := inferInstance
  simp +instances only [atlas, ChartedSpace.sum, h, ↓reduceDIte]
  exact .inr ⟨e, he, rfl⟩

end Sum

section Isomorphic

variable {X : Type} [TopologicalSpace X] {L : Set X} {u v w u' v' : BareMap L} {U : Set X}

/-- Isomorphisms of bare maps can be inverted. -/
theorem _root_.SkeinCount.BareMap.IsIsomorphic.symm (h : u.IsIsomorphic v) : v.IsIsomorphic u := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e.symm, he.symm, by
    rw [← h]
    exact funext fun q => congrArg v.toFun (e.apply_symm_apply q)⟩

/-- Isomorphisms of bare maps can be composed. -/
theorem _root_.SkeinCount.BareMap.IsIsomorphic.trans (h : u.IsIsomorphic v)
    (h' : v.IsIsomorphic w) : u.IsIsomorphic w := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  exact ⟨e.trans e', he.trans he', by
    rw [← h, ← h']
    rfl⟩

/-- Isomorphic maps have the same Euler characteristic and the same class. -/
theorem invariants_eq_of_isIsomorphic (h : u.IsIsomorphic v) :
    eulerCharacteristic u.carrier = eulerCharacteristic v.carrier ∧
      ∀ A, HasClass L u.toFun A ↔ HasClass L v.toFun A := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨eulerCharacteristic_eq_of_homeomorph e.toHomeomorph, fun A => h ▸ hasClass_comp_iff he⟩

/-- Disjoint unions of isomorphic maps are isomorphic. -/
theorem isIsomorphic_sum (h : u.IsIsomorphic u') (h' : v.IsIsomorphic v') :
    (u.sum v).IsIsomorphic (u'.sum v') := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  have hid : IsHolomorphic fun p : u'.carrier ⊕ v'.carrier => p :=
    BorderedRiemannSurface.isBiholomorphism_refl.1
  refine ⟨Diffeomorph.sumCongr e e', isBiholomorphism_of_isHolomorphic (isHolomorphic_sumElim
    ((isHolomorphic_comp_inl hid).comp_diffeomorph he.1)
    ((isHolomorphic_comp_inr hid).comp_diffeomorph he'.1)), funext fun p => ?_⟩
  rcases p with p | p
  exacts [congrFun h p, congrFun h' p]

/-- Disjoint unions do not depend on the order. -/
theorem isIsomorphic_sum_comm (u v : BareMap L) : (u.sum v).IsIsomorphic (v.sum u) := by
  have hid : IsHolomorphic fun p : v.carrier ⊕ u.carrier => p :=
    BorderedRiemannSurface.isBiholomorphism_refl.1
  refine ⟨Diffeomorph.sumComm _ _ _ _, isBiholomorphism_of_isHolomorphic (isHolomorphic_sumElim
    (isHolomorphic_comp_inr hid) (isHolomorphic_comp_inl hid)), funext fun p => ?_⟩
  rcases p with p | p <;> rfl

/-- The parts of isomorphic maps are isomorphic. -/
theorem isIsomorphic_partIn (h : u.IsIsomorphic v) (hU : IsClopen U) :
    (partIn u hU).IsIsomorphic (partIn v hU) := by
  obtain ⟨S, f, hf, hL, hb⟩ := u
  obtain ⟨e, he, rfl⟩ : ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier,
    BorderedRiemannSurface.IsBiholomorphism e ∧ v.toFun ∘ e = f := h
  let O : Opens v.carrier := ⟨v.toFun ⁻¹' U, hU.isOpen.preimage v.continuous_toFun⟩
  exact ⟨restrictOpens e O, isBiholomorphism_of_isHolomorphic
    (isHolomorphic_of_coe (f := restrictOpens e O) (isHolomorphic_comp_coe he.1 _)), rfl⟩

/-- The disjoint union of a map to `U` and of a map to the complement has the first one as its part
in `U`. -/
theorem isIsomorphic_partIn_sum (hU : IsClopen U) (hu : ∀ p, u.toFun p ∈ U)
    (hv : ∀ p, v.toFun p ∉ U) : u.IsIsomorphic (partIn (u.sum v) hU) := by
  have hid : IsHolomorphic fun p : u.carrier ⊕ v.carrier => p :=
    BorderedRiemannSurface.isBiholomorphism_refl.1
  let O : Opens (u.sum v).carrier :=
    ⟨(u.sum v).toFun ⁻¹' U, hU.isOpen.preimage (u.sum v).continuous_toFun⟩
  let g : O → u.carrier
    | ⟨.inl p, _⟩ => p
    | ⟨.inr p, h⟩ => (hv p h).elim
  have hg (q : O) : .inl (g q) = q.1 := by
    rcases q with ⟨p | p, h⟩
    exacts [rfl, (hv p h).elim]
  let d : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ O :=
    { toFun p := ⟨.inl p, hu p⟩
      invFun := g
      left_inv _ := rfl
      right_inv q := Subtype.ext (hg q)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 ContMDiff.inl
      contMDiff_invFun := fun q => by
        have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : O =>
            (Sum.elim id fun _ => g q : u.carrier ⊕ v.carrier → u.carrier) p.1 :=
          (contMDiff_id.sumElim contMDiff_const).comp contMDiff_subtype_val
        convert h1.contMDiffAt using 1
        exact funext fun p => by rw [← hg p]; rfl }
  exact ⟨d, isBiholomorphism_of_isHolomorphic
    (isHolomorphic_of_coe (f := d) (isHolomorphic_comp_inl hid)), rfl⟩

end Isomorphic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {U : Set X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A smooth map is clean if both parts are. -/
theorem isClean_of_partIn {L : Set X} {u : BareMap L} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    {hU : IsClopen U} (h : IsClean E (partIn u hU)) (h' : IsClean E (partIn u hU.compl)) :
    IsClean E u := by
  have key {V : Set X} (hV : IsClopen V) (h : IsClean E (partIn u hV)) {p : u.carrier}
      (hp : u.toFun p ∈ V) : (∀ q, u.toFun p = u.toFun q → p = q) ∧
        Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) ∧
          (p ∈ (𝓡∂ 2).interior u.carrier → u.toFun p ∉ L) := by
    let O : Opens u.carrier := ⟨u.toFun ⁻¹' V, hV.isOpen.preimage u.continuous_toFun⟩
    refine ⟨fun q hpq => congrArg Subtype.val
      (@h.2.1 ⟨p, hp⟩ ⟨q, (congrArg (· ∈ V) hpq).mp hp⟩ hpq), ?_,
      fun hp' => h.2.2.2 (⟨p, hp⟩ : O) ?_⟩
    · rw [← mfderiv_part (U := O) hu ⟨p, hp⟩]
      exact h.2.2.1 ⟨p, hp⟩
    · show (⟨p, hp⟩ : O) ∈ (𝓡∂ 2).interior O
      rwa [ModelWithCorners.interior_open]
  have key' (p : u.carrier) := (em (u.toFun p ∈ U)).elim (key hU h) (key hU.compl h')
  exact ⟨hu, fun p q => (key' p).1 q, fun p => (key' p).2.1, fun p => (key' p).2.2⟩

/-- A pair of vectors `(b, a)` with `a` near `A b` may be turned and scaled. -/
private theorem nearly_complex_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) (hf : ∀ v, 0 ≤ f ![v, A v])
    {M ε : ℝ} (hM : ∀ v w, |f ![v, w]| ≤ M * √(f ![v, A v]) * √(f ![w, A w])) (h0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεM : ε * M ≤ 3 / 8) (hM0 : 0 ≤ M) {a b : E}
    (h : f ![a - A b, A (a - A b)] ≤ ε ^ 2 * f ![b, A b]) (s t : ℝ) :
    4 * f ![s • a - t • b - A (s • b + t • a), A (s • a - t • b - A (s • b + t • a))] ≤
        f ![s • b + t • a, A (s • b + t • a)] ∧
      f ![s • b + t • a, A (s • b + t • a)] ≤ 4 * f ![s • b + t • a, s • a - t • b] := by
  have hq (s t : ℝ) (v : E) :
      f ![s • v + t • A v, A (s • v + t • A v)] = (s ^ 2 + t ^ 2) * f ![v, A v] := by
    have h1 : f ![A v, v] = -f ![v, A v] := apply_two_swap f _ _
    have h2 (w : E) : f ![w, w] = 0 := by linarith [apply_two_swap f w w]
    have h3 (r : ℝ) (x y : E) : f ![x, r • y] = r * f ![x, y] := by
      rw [apply_two_swap, smul_apply_two, apply_two_swap f y x]
      ring
    simp only [map_add, map_smul, hA, add_apply_two, apply_two_add, smul_apply_two, h3,
      apply_two_neg, h1, h2]
    ring
  set w := a - A b
  set c := s • b + t • a
  have hz : s • a - t • b - A c = s • w + (-t) • A w := by
    simp only [w, c, map_add, map_smul, map_sub, hA]
    module
  have hc : s • b + t • A b = c - t • w := by
    simp only [w, c]
    module
  have h1 : (s ^ 2 + t ^ 2) * f ![b, A b] ≤ 2 * (f ![c, A c] + t ^ 2 * f ![w, A w]) := by
    have h2 := apply_two_sub_le hf c (t • w)
    have h3 := hq t 0 w
    rw [zero_smul, add_zero] at h3
    rw [← hc, hq, h3] at h2
    linarith
  have h2 := hq s (-t) w
  rw [← hz] at h2
  have h3 : f ![s • a - t • b - A c, A (s • a - t • b - A c)] ≤ 4 * ε ^ 2 * f ![c, A c] := by
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s ^ 2 + t ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    have h6 := mul_nonneg (sq_nonneg s) (hf b)
    have h7 : ε ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ h0 hε 2).trans_eq (by norm_num)
    have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (sq_nonneg t) (hf b))
    have h9 : (s ^ 2 + t ^ 2) * f ![b, A b] ≤ 4 * f ![c, A c] := by nlinarith [hf b, hf c]
    nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg ε)]
  refine ⟨?_, ?_⟩
  · have h7 : ε ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ h0 hε 2).trans_eq (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h7 (hf c)]
  · have h4 : f ![c, s • a - t • b] = f ![c, A c] + f ![c, s • a - t • b - A c] := by
      rw [← apply_two_add, add_sub_cancel]
    have h5 : √(f ![s • a - t • b - A c, A (s • a - t • b - A c)]) ≤ 2 * ε * √(f ![c, A c]) := by
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [show 4 * ε ^ 2 * f ![c, A c] = (2 * ε) ^ 2 * f ![c, A c] by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h6 : |f ![c, s • a - t • b - A c]| ≤ 3 / 4 * f ![c, A c] := by
      refine (hM _ _).trans ?_
      calc _ ≤ M * √(f ![c, A c]) * (2 * ε * √(f ![c, A c])) := by gcongr
        _ = 2 * (ε * M) * (√(f ![c, A c]) * √(f ![c, A c])) := by ring
        _ = 2 * (ε * M) * f ![c, A c] := by rw [Real.mul_self_sqrt (hf c)]
        _ ≤ _ := by nlinarith [hf c]
    rw [h4]
    linarith [neg_le_of_abs_le h6]

/-- The maps to a compact set that are holomorphic for structures near `J` are nearly
holomorphic. -/
theorem exists_isNearlyHolomorphic_of_isWithin [FiniteDimensional ℝ E]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (L : Set X) {K : Set X} (hK : IsCompact K) : ∃ ε > 0, ∀ (u : BareMap L)
      (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        (∀ p, u.toFun p ∈ K) → IsNearlyHolomorphic σ J u := by
  obtain ⟨M, hM, hM'⟩ := exists_forall_abs_le σ hJ hσ (contMDiff_const (c := (0 : ℝ))) hK
  let ε : ℝ := min (1 / 4) (3 / 8 / (M + 1))
  have hε : 0 < ε := by positivity
  have hεM : ε * M ≤ 3 / 8 := by
    have h3 : ε ≤ 3 / 8 / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  refine ⟨ε, hε, fun u J' h1 h2 h3 => ⟨h2.1, fun p v => ?_⟩⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
  have h4 : D v = v 1 • D (EuclideanSpace.single 1 1) + v 0 • D (EuclideanSpace.single 0 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg D ?_
    ext i
    fin_cases i <;> simp
  have h5 : D !₂[v 1, -v 0] =
      v 1 • D (EuclideanSpace.single 0 1) - v 0 • D (EuclideanSpace.single 1 1) := by
    rw [← map_smul, ← map_smul, ← map_sub]
    refine congrArg D ?_
    ext i
    fin_cases i <;> simp
  have h0 : D (EuclideanSpace.single 0 1) = J' p (u.toFun p) (D (EuclideanSpace.single 1 1)) :=
    h2.2 p
  have h6 (b : TangentSpace 𝓘(ℝ, E) (u.toFun p)) : σ.toFun (u.toFun p)
      ![J' p _ b - J _ b, J _ (J' p _ b - J _ b)] ≤ ε ^ 2 * σ.toFun (u.toFun p) ![b, J _ b] :=
    h1 p b
  have h7 := nearly_complex_pair (E := E) (f := σ.toFun (u.toFun p)) (A := J (u.toFun p))
    (fun w => DFunLike.congr_fun (hJ.comp_self _) w) (apply_nonneg_of_isTamed σ hσ _)
    (hM' _ (h3 p)).1 hε.le (min_le_left _ _) hεM hM (h0 ▸ h6 _) (v 1) (v 0)
  intro a b
  have h8 : a = v 1 • D (EuclideanSpace.single 0 1) - v 0 • D (EuclideanSpace.single 1 1) := h5
  have h9 : b = v 1 • D (EuclideanSpace.single 1 1) + v 0 • D (EuclideanSpace.single 0 1) := h4
  rw [h8, h9]
  exact h7

/-- The curves for a small perturbation in a compact set are nearly holomorphic. -/
theorem exists_forall_isSmall_isNearlyHolomorphic [FiniteDimensional ℝ E]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (L : Set X) {K : Set X} (hK : IsCompact K) : ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      ∀ Λ : StaticFamily σ J L, Λ.IsSmall ε → ∀ u v : BareMap L, v.IsIsomorphic u →
        (∀ p, u.toFun p ∈ K) → (∃ k, u.IsHolomorphic (Λ.branch () u k)) →
          IsNearlyHolomorphic σ J v := by
  obtain ⟨δ, hδ, h⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ L hK
  refine ⟨δ, hδ, fun ε hε Λ hΛ u v ⟨e, he, h3⟩ hu ⟨k, hk⟩ => ?_⟩
  exact h v _ (fun p => isWithin_mono hσ hε.1.le hε.2.le (hΛ () u k (e p) _))
    (hk.comp he h3 (Λ.comp_self () u k)) fun p => congrFun h3 p ▸ hu (e p)

end BareCurves
