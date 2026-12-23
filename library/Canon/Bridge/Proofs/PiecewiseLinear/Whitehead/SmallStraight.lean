/-
Uniqueness of complexes of class `C¹` that carry a straight set, by a small displacement.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.StraightPair
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness with a straight set and small displacements

Two complexes of class `C¹` onto a compact metric manifold, in each of which a set straight in a
chart near each point is the image of a union of cells, differ by a piecewise affine map up to a
homeomorphism that moves no point further than a given `ε` and keeps that set.

Route: Whitehead's method, the displacements being small because each of finitely many charts is
covered by `3 ^ dim` colours of small separated cubes, whatever the size of the cubes, and a
displacement supported in one colour moves a point within one cube only.

## Main results

* `Canon.IsC1Complex.exists_piecewiseAffine_straight_near`
-/

open Set Filter Geometry Metric Function
open scoped Topology unitInterval

namespace Canon

/-- A path in the points at distance less than one from the translates of `j` by multiples of
three moves by at most two. -/
private theorem abs_sub_le_two_of_near_lattice {y : I → ℝ} (hy : Continuous y) (j : ℝ)
    (hnear : ∀ t, ‖((y t - j : ℝ) : AddCircle (3 : ℝ))‖ < 1) : |y 0 - y 1| ≤ 2 := by
  set n : ℤ := round ((3 : ℝ)⁻¹ * (y 0 - j))
  have h0 : |y 0 - j - n * 3| < 1 := by
    have h := hnear 0
    rwa [AddCircle.norm_eq] at h
  have hne : ∀ t, y t ≠ j + n * 3 + 1 ∧ y t ≠ j + n * 3 - 1 := fun t => by
    have h := hnear t
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [show y t - j = 1 + n • (3 : ℝ) by rw [h', zsmul_eq_mul]; ring, AddCircle.coe_add,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero,
        (AddCircle.norm_coe_eq_abs_iff _ (by norm_num : (3 : ℝ) ≠ 0)).2 (by norm_num),
        abs_one] at h
      exact lt_irrefl _ h
    · rw [show y t - j = -1 + n • (3 : ℝ) by rw [h', zsmul_eq_mul]; ring, AddCircle.coe_add,
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero,
        (AddCircle.norm_coe_eq_abs_iff _ (by norm_num : (3 : ℝ) ≠ 0)).2 (by norm_num),
        abs_neg, abs_one] at h
      exact lt_irrefl _ h
  rw [abs_lt] at h0
  have h1 : y 1 < j + n * 3 + 1 := by
    by_contra hle
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hy
      (show j + n * 3 + 1 ∈ Icc (y 0) (y 1) from ⟨by linarith, not_lt.1 hle⟩)
    exact (hne t).1 ht
  have h2 : j + n * 3 - 1 < y 1 := by
    by_contra hle
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hy
      (show j + n * 3 - 1 ∈ Icc (y 1) (y 0) from ⟨not_lt.1 hle, by linarith⟩)
    exact (hne t).2 ht
  rw [abs_le]
  constructor <;> linarith

/-- Every real number lies within one half of a multiple of three translated by `0`, `1` or `2`. -/
private theorem exists_colour_near (x : ℝ) :
    ∃ j : Fin 3, ‖((x - (j : ℕ) : ℝ) : AddCircle (3 : ℝ))‖ ≤ 1 / 2 := by
  set n := round x
  refine ⟨⟨(n % 3).toNat, by omega⟩, ?_⟩
  have hn : ((n % 3).toNat : ℝ) = (n : ℝ) - (n / 3 : ℤ) * 3 := by
    rw [show ((n % 3).toNat : ℝ) = (((n % 3).toNat : ℤ) : ℝ) from (Int.cast_natCast _).symm,
      Int.toNat_of_nonneg (by omega), Int.emod_def]
    push_cast
    ring
  rw [show x - ((⟨(n % 3).toNat, _⟩ : Fin 3) : ℕ) = x - n + (n / 3) • (3 : ℝ) by
      rw [hn, zsmul_eq_mul]; ring,
    AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero,
    (AddCircle.norm_coe_eq_abs_iff _ (by norm_num : (3 : ℝ) ≠ 0)).2
      ((abs_sub_round x).trans (by norm_num))]
  exact abs_sub_round x

/-- A compact set in a chart is covered by `3 ^ dim` compact sets, each in an open set of the
chart in which every path moves by less than a given amount. -/
private theorem exists_colouredCover {M F : Type*} [MetricSpace M] [LocallyCompactSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (φ : OpenPartialHomeomorph M F) {O C : Set M} (hO : IsOpen O) (hOφ : O ⊆ φ.source)
    (hC : IsCompact C) (hCO : C ⊆ O) {η : ℝ} (hη : 0 < η) :
    ∃ C' O' : (Fin (Module.finrank ℝ F) → Fin 3) → Set M,
      (∀ c, IsCompact (C' c)) ∧ (∀ c, IsOpen (O' c)) ∧ (∀ c, C' c ⊆ O' c) ∧ (∀ c, O' c ⊆ O) ∧
      C ⊆ ⋃ c, C' c ∧
      ∀ c, ∀ γ : C(I, M), (∀ t, γ t ∈ O' c) → dist (γ 0) (γ 1) ≤ η := by
  obtain ⟨D, hD, hCD, hDO⟩ := exists_compact_between hC hO hCO
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have hcont : ContinuousOn (fun p => e (φ p)) φ.source :=
    e.continuous.comp_continuousOn φ.continuousOn
  let P : Set (M × M) := D ×ˢ D ∩ {z | η ≤ dist z.1 z.2}
  have hP : IsCompact P :=
    (hD.prod hD).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hfst : MapsTo Prod.fst P φ.source := fun z hz => hOφ (hDO hz.1.1)
  have hsnd : MapsTo Prod.snd P φ.source := fun z hz => hOφ (hDO hz.1.2)
  have hsep : ContinuousOn (fun z : M × M => ‖e (φ z.1) - e (φ z.2)‖) P :=
    ((hcont.comp continuousOn_fst hfst).sub (hcont.comp continuousOn_snd hsnd)).norm
  have hpos : ∀ z ∈ P, 0 < ‖e (φ z.1) - e (φ z.2)‖ := fun z hz => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have h' : z.1 = z.2 := φ.injOn (hfst hz) (hsnd hz) (e.injective h)
    exact hη.not_ge ((dist_eq_zero.2 h') ▸ hz.2)
  obtain ⟨m, hm, hmin⟩ := hP.exists_forall_le' hsep hpos
  set μ := m / 4 with hμm
  have hμ : 0 < μ := by positivity
  have hcoord : ∀ i, Continuous fun v : Fin (Module.finrank ℝ F) → ℝ => μ⁻¹ * v i := fun i =>
    continuous_const.mul (continuous_apply i)
  have hper : ∀ (i : Fin (Module.finrank ℝ F)) (j : ℝ),
      Continuous fun v : Fin (Module.finrank ℝ F) → ℝ =>
        ‖((μ⁻¹ * v i - j : ℝ) : AddCircle (3 : ℝ))‖ := fun i j =>
    continuous_norm.comp ((AddCircle.continuous_mk' 3).comp ((hcoord i).sub continuous_const))
  let A (c : Fin (Module.finrank ℝ F) → Fin 3) : Set (Fin (Module.finrank ℝ F) → ℝ) :=
    {v | ∀ i, ‖((μ⁻¹ * v i - (c i : ℕ) : ℝ) : AddCircle (3 : ℝ))‖ ≤ 1 / 2}
  let B (c : Fin (Module.finrank ℝ F) → Fin 3) : Set (Fin (Module.finrank ℝ F) → ℝ) :=
    {v | ∀ i, ‖((μ⁻¹ * v i - (c i : ℕ) : ℝ) : AddCircle (3 : ℝ))‖ < 1}
  have hA : ∀ c, IsClosed (A c) := fun c => by
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hper i _) continuous_const
  have hB : ∀ c, IsOpen (B c) := fun c => by
    simp only [B, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hper i _) continuous_const
  refine ⟨fun c => C ∩ (fun p => e (φ p)) ⁻¹' A c,
    fun c => interior D ∩ (fun p => e (φ p)) ⁻¹' B c, fun c => ?_, fun c => ?_, fun c p hp => ?_,
    fun c p hp => hDO (interior_subset hp.1), fun p hp => ?_, fun c γ hγ => ?_⟩
  · exact hC.of_isClosed_subset
      ((hcont.mono (hCO.trans hOφ)).preimage_isClosed_of_isClosed hC.isClosed (hA c))
      inter_subset_left
  · exact (hcont.mono fun p hp => hOφ (hDO (interior_subset hp))).isOpen_inter_preimage
      isOpen_interior (hB c)
  · exact ⟨hCD hp.1, fun i => (hp.2 i).trans_lt (by norm_num)⟩
  · choose c hc using fun i => exists_colour_near (μ⁻¹ * e (φ p) i)
    exact mem_iUnion.2 ⟨c, hp, hc⟩
  · have hsrc : ∀ t, γ t ∈ φ.source := fun t => hOφ (hDO (interior_subset (hγ t).1))
    have hγc : Continuous fun t => e (φ (γ t)) := hcont.comp_continuous γ.continuous hsrc
    refine le_of_not_gt fun hgt => ?_
    have h := hmin (γ 0, γ 1)
      ⟨⟨interior_subset (hγ 0).1, interior_subset (hγ 1).1⟩, hgt.le⟩
    have hle : ‖e (φ (γ 0)) - e (φ (γ 1))‖ ≤ 2 * μ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hi := abs_sub_le_two_of_near_lattice
        (y := fun t => μ⁻¹ * e (φ (γ t)) i) ((hcoord i).comp hγc) (c i : ℕ) fun t => (hγ t).2 i
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hμ), inv_mul_le_iff₀ hμ] at hi
      rw [Pi.sub_apply, Real.norm_eq_abs]
      linarith
    simp only at h
    linarith

namespace IsC1Complex

variable {E E₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {M : Type*} [MetricSpace M] [CompactSpace M]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ E₂}
  {f : E → M} {g : E₂ → M} {Z : Set M} {A : Set E} {A₂ : Set E₂}

omit [CompactSpace M] in
/-- A map homotopic to the identity through maps supported in a set in which paths move by at
most `η` moves no point further. -/
private theorem dist_le_of_isSupportedOn {O : Set M} {Φ : C(M, M)} {η : ℝ} (hη : 0 ≤ η)
    (hΦ : ContinuousMap.HomotopicWith Φ (ContinuousMap.id M) (IsSupportedOn O))
    (hmove : ∀ γ : C(I, M), (∀ t, γ t ∈ O) → dist (γ 0) (γ 1) ≤ η) (p : M) :
    dist (Φ p) p ≤ η := by
  obtain ⟨H⟩ := hΦ
  by_cases hp : p ∈ O
  · have h := hmove ⟨fun t => H (t, p), H.continuous.comp (.prodMk continuous_id continuous_const)⟩
      fun t => (H.prop' t).2 hp
    simpa using h
  · have h : Φ p = p := by simpa using (H.prop' 0).1 p hp
    rw [h, dist_self]
    exact hη

/-- Compatibility over the sets of a finite cover, each set moving points by at most `η`. -/
private theorem exists_compatible_straight_of_cover (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hfA : f '' A = Z) (hgA : g '' A₂ = Z) {ι : Type*} [DecidableEq ι]
    (φ : ι → OpenPartialHomeomorph M F) (hφ : ∀ i, φ i ∈ 𝔄) (O C : ι → Set M)
    (hO : ∀ i, IsOpen (O i)) (hOφ : ∀ i, O i ⊆ (φ i).source) (hC : ∀ i, IsCompact (C i))
    (hCO : ∀ i, C i ⊆ O i) (G : ι → Type) [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] (Λ : ∀ i, F →L[ℝ] G i)
    (a : ∀ i, G i) (hΛ : ∀ i, ∀ q ∈ O i, q ∈ Z ↔ Λ i (φ i q) = a i) {η : ℝ} (hη : 0 ≤ η)
    (hmove : ∀ i, ∀ γ : C(I, M), (∀ t, γ t ∈ O i) → dist (γ 0) (γ 1) ≤ η) (P : Finset ι) :
    ∃ (K₁ : SimplicialComplex ℝ E) (L₁ : SimplicialComplex ℝ E₂) (Φ Γ : M ≃ₜ M) (U : Set M),
      IsC1Complex 𝔄 K₁ (Φ ∘ f) ∧ IsC1Complex 𝔄 L₁ (Γ ∘ g) ∧
        IsSubdivision K₁ K ∧ IsSubdivision L₁ L ∧
        (∀ p, dist (Φ p) p ≤ P.card * η) ∧ (∀ p, dist (Γ p) p ≤ P.card * η) ∧
        Φ '' Z = Z ∧ Γ '' Z = Z ∧
        IsOpen U ∧ ⋃ i ∈ P, C i ⊆ U ∧ IsCompatibleOn K₁ (Φ ∘ f) L₁ (Γ ∘ g) U := by
  induction P using Finset.induction with
  | empty =>
    refine ⟨K, L, Homeomorph.refl M, Homeomorph.refl M, ∅, hf, hg,
      ⟨rfl, fun s hs => ⟨s, hs, subset_convexHull ℝ _⟩⟩,
      ⟨rfl, fun s hs => ⟨s, hs, subset_convexHull ℝ _⟩⟩, by simp, by simp, image_id Z, image_id Z,
      isOpen_empty, by simp, ?_⟩
    rw [IsCompatibleOn, preimage_empty, inter_empty]
    exact ⟨continuousOn_empty _, fun x hx => absurd hx (notMem_empty x)⟩
  | insert i P hiP ih =>
    obtain ⟨K₁, L₁, Φ, Γ, U, hf₁, hg₁, hK₁, hL₁, hΦd, hΓd, hΦZ, hΓZ, hU, hPU, hc⟩ := ih
    have hfS : (Φ ∘ f) '' K₁.space = univ := by
      rw [image_comp, hK₁.space_eq, hfs, image_univ, EquivLike.range_eq_univ]
    have hgS : (Γ ∘ g) '' L₁.space = univ := by
      rw [image_comp, hL₁.space_eq, hgs, image_univ, EquivLike.range_eq_univ]
    obtain ⟨K₂, L₂, Φ', Γ', U', hf₂, hg₂, hK₂, hL₂, hΦ', hΓ', -, -, hU', hPU', hc', hkeep, -⟩ :=
      hf₁.exists_compatible_step_straight hat hg₁ (hfS.trans hgS.symm).subset hU hc
        (P.finite_toSet.isCompact_biUnion fun q _ => hC q) hPU (hφ i) (hO i) (hOφ i)
        (hfS.symm ▸ subset_univ _) (hC i) (hCO i)
    have hkeep' := hkeep (G i) (Λ i) (a i) Z A A₂
      (hA.of_isSubdivision hK₁) (hA₂.of_isSubdivision hL₁)
      (fun q _ => by rw [image_comp, hfA, hΦZ]) (fun q _ => by rw [image_comp, hgA, hΓZ])
      (hΛ i)
    have hZ' : ∀ Ψ : M ≃ₜ M, (∀ p, Ψ p ∈ Z ↔ p ∈ Z) → Ψ '' Z = Z := fun Ψ h =>
      subset_antisymm (image_subset_iff.2 fun q hq => (h q).2 hq) fun q hq =>
        ⟨Ψ.symm q, (h _).1 (by rwa [Ψ.apply_symm_apply]), Ψ.apply_symm_apply q⟩
    have hdist : ∀ (Ψ Ψ' : M ≃ₜ M), (∀ p, dist (Ψ p) p ≤ P.card * η) →
        (∀ p, dist (Ψ' p) p ≤ η) → ∀ p, dist (Ψ.trans Ψ' p) p ≤ (insert i P).card * η :=
      fun Ψ Ψ' h h' p => by
        rw [Finset.card_insert_of_notMem hiP, Nat.cast_add_one, add_mul, one_mul,
          Homeomorph.trans_apply, add_comm]
        exact (dist_triangle _ (Ψ p) _).trans (add_le_add (h' _) (h p))
    refine ⟨K₂, L₂, Φ.trans Φ', Γ.trans Γ', U', hf₂, hg₂, hK₂.trans hK₁, hL₂.trans hL₁,
      hdist Φ Φ' hΦd (dist_le_of_isSupportedOn hη hΦ' (hmove i)),
      hdist Γ Γ' hΓd (dist_le_of_isSupportedOn hη hΓ' (hmove i)), ?_, ?_, hU', ?_, hc'⟩
    · rw [show ⇑(Φ.trans Φ') = Φ' ∘ Φ from rfl, image_comp, hΦZ, hZ' Φ' fun q => (hkeep' q).1]
    · rw [show ⇑(Γ.trans Γ') = Γ' ∘ Γ from rfl, image_comp, hΓZ, hZ' Γ' fun q => (hkeep' q).2]
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hPU'

/-- **Uniqueness with a straight set, by a small displacement.** Two complexes of class `C¹` onto a
compact metric space, in each of which a set straight in a chart near each point is the image of
a union of cells, differ by a piecewise affine map up to a homeomorphism that keeps the set and
moves each point by less than `ε`. -/
theorem exists_piecewiseAffine_straight_near (hat : IsC1Atlas 𝔄)
    (hf : IsC1Complex 𝔄 K f) (hg : IsC1Complex 𝔄 L g) (hfs : f '' K.space = univ)
    (hgs : g '' L.space = univ) (hA : IsCellUnion K A) (hA₂ : IsCellUnion L A₂)
    (hfA : f '' A = Z) (hgA : g '' A₂ = Z)
    (hZ : ∀ p, ∃ φ ∈ 𝔄, ∃ (O : Set M) (G : Type) (_ : NormedAddCommGroup G)
      (_ : NormedSpace ℝ G) (_ : CompleteSpace G) (Λ : F →L[ℝ] G) (a : G),
      IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧ ∀ q ∈ O, q ∈ Z ↔ Λ (φ q) = a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : E → E₂) (τi : E₂ → E) (h : M ≃ₜ M),
      IsPiecewiseAffineOn τ K.space ∧ IsPiecewiseAffineOn τi L.space ∧
        MapsTo τ K.space L.space ∧ MapsTo τi L.space K.space ∧
        LeftInvOn τi τ K.space ∧ RightInvOn τi τ L.space ∧
        (∀ z ∈ K.space, g (τ z) = h (f z)) ∧ h '' Z = Z ∧ ∀ p, dist (h p) p < ε := by
  classical
  choose φ hφ O G i₁ i₂ i₃ Λ a hO hpO hOφ hΛ using hZ
  have hcpt : ∀ p, ∃ C, IsCompact C ∧ p ∈ interior C ∧ C ⊆ O p := fun p => by
    obtain ⟨C, hC, hpC, hCO⟩ := exists_compact_between (isCompact_singleton (x := p)) (hO p)
      (singleton_subset_iff.2 (hpO p))
    exact ⟨C, hC, hpC rfl, hCO⟩
  choose C hC hpC hCO using hcpt
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (C p))
    (fun _ => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, hpC p⟩
  -- the number of displacements does not depend on the size of the cubes
  let P := T ×ˢ (Finset.univ : Finset (Fin (Module.finrank ℝ F) → Fin 3))
  set η := ε / (2 * P.card + 1) with hηd
  have hη : 0 < η := by positivity
  choose C' O' hC' hO' hCO' hOO' hcov hmove using fun p =>
    exists_colouredCover (φ p) (hO p) (hOφ p) (hC p) (hCO p) hη
  obtain ⟨K₁, L₁, Φ, Γ, U, hf₁, hg₁, hsub, hLsub, hΦd, hΓd, hΦZ, hΓZ, -, hPU, hc⟩ :=
    hf.exists_compatible_straight_of_cover hat hg hfs hgs hA hA₂ hfA hgA
      (ι := M × (Fin (Module.finrank ℝ F) → Fin 3)) (fun i => φ i.1) (fun i => hφ i.1)
      (fun i => O' i.1 i.2) (fun i => C' i.1 i.2) (fun i => hO' i.1 i.2)
      (fun i => (hOO' i.1 i.2).trans (hOφ i.1)) (fun i => hC' i.1 i.2) (fun i => hCO' i.1 i.2)
      (fun i => G i.1) (fun i => Λ i.1) (fun i => a i.1)
      (fun i q hq => hΛ i.1 q (hOO' i.1 i.2 hq)) hη.le (fun i => hmove i.1 i.2) P
  have hU : U = univ := eq_univ_of_forall fun q => by
    obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (hT (mem_univ q))
    obtain ⟨c, hqc⟩ := mem_iUnion.1 (hcov p (interior_subset hq))
    exact hPU (mem_biUnion (x := (p, c)) (Finset.mk_mem_product hp (Finset.mem_univ c)) hqc)
  subst hU
  have hK₁ := hsub.space_eq
  have hL₁ := hLsub.space_eq
  set τ := fun z => invFunOn (Γ ∘ g) L₁.space (Φ (f z)) with hτdef
  have hτ' : IsPiecewiseAffineOn τ K₁.space := hc.mono fun z hz => ⟨hz, mem_univ _⟩
  have hτmem : ∀ z, τ z ∈ L.space ∧ Γ (g (τ z)) = Φ (f z) := fun z => by
    have h : Φ (f z) ∈ (Γ ∘ g) '' L₁.space := by
      rw [image_comp, hL₁, hgs, image_univ, EquivLike.range_eq_univ]
      exact mem_univ _
    exact ⟨hL₁ ▸ invFunOn_mem h, invFunOn_eq h⟩
  have hinj : InjOn τ K₁.space := fun x hx y hy hxy => hf₁.injOn hx hy <| by
    simp only [comp_apply, ← (hτmem x).2, ← (hτmem y).2, hxy]
  have himg : τ '' K₁.space = L.space := by
    rw [hK₁]
    refine subset_antisymm (image_subset_iff.2 fun z _ => (hτmem z).1) fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ : Φ.symm (Γ (g y)) ∈ f '' K.space := hfs ▸ mem_univ _
    refine ⟨z, hz, hg.injOn (hτmem z).1 hy (Γ.injective ?_)⟩
    rw [(hτmem z).2, hzy, Φ.apply_symm_apply]
  obtain ⟨-, τi, -, -, hτi, hleft⟩ := exists_inverse_of_injOn hf₁.finite hτ' hinj
  rw [himg] at hτi
  rw [hK₁] at hτ' hleft himg
  have hmaps' : MapsTo τi L.space K.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rwa [hleft hz]
  have hright : RightInvOn τi τ L.space := fun y hy => by
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hleft hz]
  refine ⟨τ, τi, Φ.trans Γ.symm, hτ', hτi, fun z _ => (hτmem z).1, hmaps', hleft, hright,
    fun z _ => ?_, ?_, fun p => ?_⟩
  · rw [Homeomorph.trans_apply, ← (hτmem z).2, Γ.symm_apply_apply]
  · rw [show ⇑(Φ.trans Γ.symm) = Γ.symm ∘ Φ from rfl, image_comp, hΦZ]
    conv_lhs => rw [← hΓZ, ← image_comp]
    rw [Γ.symm_comp_self, image_id]
  · have h1 : dist (Γ.symm (Φ p)) (Φ p) ≤ P.card * η := by
      have := hΓd (Γ.symm (Φ p))
      rwa [Γ.apply_symm_apply, dist_comm] at this
    calc dist (Φ.trans Γ.symm p) p ≤ dist (Γ.symm (Φ p)) (Φ p) + dist (Φ p) p :=
          dist_triangle _ _ _
      _ ≤ P.card * η + P.card * η := add_le_add h1 (hΦd p)
      _ < (2 * P.card + 1) * η := by linarith
      _ = ε := by rw [hηd]; field_simp

end IsC1Complex

end Canon
