import Canon.AlgebraicTopology.StableHomotopy.EquivariantThom
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Tests of equivariant Thom spectra

* The orbits of vectors of norm less than one are the vectors of the bundle over `B_n`, and the
  action on these vectors is free.
* The map to `BO` matters up to homotopy only: a constant map whose value is a line other than the
  standard one still has a homotopy pullback along `BO_0 → BO`.
* In virtual dimension `-1` the spectrum starts with a point.
-/

noncomputable section

namespace VirtualBundleTower.EquivariantThomSanity

open MulOpposite
open scoped unitInterval

universe u

variable {B : Type u} [TopologicalSpace B] (W : C(B, StableGrassmannian))
  {G : Type u} [Group G] [TopologicalSpace G] (P : PrincipalBundle.{u} G B)

open scoped Classical in
/-- The vector of norm less than one that represents a point of the Thom space, if there is one. -/
def inside {n : ℕ} : ThomSpaceAt W P n → Option (disc W P n) :=
  Quot.lift (Sum.elim (fun q => if ∀ i, |q.1.2 i| < 1 then some q else none) fun _ => none) (by
    rintro _ _ ⟨q, rfl, rfl, i, hi⟩
    exact if_neg fun h => (h i).ne hi)

variable {W P}

theorem inside_mk {n : ℕ} {q : disc W P n} (hq : ∀ i, |q.1.2 i| < 1) :
    inside W P (Quot.mk _ (.inl q)) = some q :=
  if_pos hq

theorem eq_of_mk_eq {n : ℕ} {q q' : disc W P n} (hq : ∀ i, |q.1.2 i| < 1)
    (h : (Quot.mk _ (.inl q) : ThomSpaceAt W P n) = Quot.mk _ (.inl q')) : q = q' := by
  classical
  have h' := (inside_mk hq).symm.trans (congrArg (inside W P) h)
  change some q = if ∀ i, |q'.1.2 i| < 1 then some q' else none at h'
  split_ifs at h'
  exact Option.some.inj h'

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Two vectors of norm less than one over `X_n` are in one orbit exactly when they have the same
point of `B_n` and the same vector: the orbits are the vectors of the bundle `W_n` on `B_n`. -/
theorem exists_act_eq_iff {n : ℕ} {q q' : disc W P n} (hq : ∀ i, |q.1.2 i| < 1) :
    (∃ g, (equivariantThomSpectrum W P 0).act n g (Quot.mk _ (.inl q)) =
      Quot.mk _ (.inl q')) ↔ q.1.1.1.1 = q'.1.1.1.1 ∧ q.1.2 = q'.1.2 := by
  constructor
  · rintro ⟨g, hg⟩
    obtain rfl := eq_of_mk_eq (q := ⟨(translate g q.1.1, q.1.2), q.2⟩) hq hg
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨⟨⟨b, p⟩, hp⟩, v⟩, hv⟩ := q
    obtain ⟨⟨⟨⟨b', p'⟩, hp'⟩, v'⟩, hv'⟩ := q'
    rintro ⟨h₁, h₂⟩
    obtain rfl : b = b' := h₁
    obtain rfl : v = v' := h₂
    obtain ⟨g, rfl⟩ := P.exists_smul_eq (hp.symm.trans hp')
    refine ⟨g⁻¹, ?_⟩
    change (Quot.mk _ (.inl ⟨(⟨(b, op (g⁻¹)⁻¹ • p), _⟩, v), _⟩) : ThomSpaceAt W P n) = _
    simp only [inv_inv]

/-- An element of `G` that fixes a vector of norm less than one is the unit. -/
theorem eq_one_of_act_eq {n : ℕ} {g : G} {q : disc W P n} (hq : ∀ i, |q.1.2 i| < 1)
    (h : (equivariantThomSpectrum W P 0).act n g (Quot.mk _ (.inl q)) = Quot.mk _ (.inl q)) :
    g = 1 := by
  have h' := eq_of_mk_eq (q := ⟨(translate g q.1.1, q.1.2), q.2⟩) hq h
  have h'' : op g⁻¹ • q.1.1.1.2 = q.1.1.1.2 := congrArg (fun r => r.1.1.1.2) h'
  exact inv_eq_one.1 (P.eq_one_of_smul_eq h'')

/-- The structure maps keep the point of the open interval, the point of `P` and the vector: they
come from `Thom(X_n; V) ∧ S¹ = Thom(X_n; V ⊕ ℝ)`. -/
theorem eq_of_structMap_eq {n : ℕ} {t t' : I} {q q' : disc W P n} (h₀ : 0 < t) (h₁ : t < 1)
    (hq : ∀ i, |q.1.2 i| < 1)
    (h : (equivariantThomSpectrum W P 0).structMap n (t, Quot.mk _ (.inl q)) =
      (equivariantThomSpectrum W P 0).structMap n (t', Quot.mk _ (.inl q'))) :
    t = t' ∧ q.1.1.1.2 = q'.1.1.1.2 ∧ q.1.2 = q'.1.2 := by
  have ht₀ : (0 : ℝ) < t := h₀
  have ht₁ : (t : ℝ) < 1 := h₁
  have h' := eq_of_mk_eq (q := ⟨_, joinVector_mem_disc t q⟩) (q' := ⟨_, joinVector_mem_disc t' q'⟩)
    (fun i => by
      rcases i with _ | i
      · exact (joinVector_zero t q.1.2).symm ▸ abs_lt.2 ⟨by linarith, by linarith⟩
      · exact (joinVector_succ t q.1.2 i).symm ▸ hq i) h
  have hv (i : ℕ) : joinVector t q.1.2 i = joinVector t' q'.1.2 i :=
    congrArg (fun r => r.1.2 i) h'
  refine ⟨Subtype.ext ?_, congrArg (fun r => r.1.1.1.2) h', Finsupp.ext fun i => ?_⟩
  · have := hv 0
    rw [joinVector_zero, joinVector_zero] at this
    linarith
  · exact (joinVector_succ t q.1.2 i).symm.trans ((hv (i + 1)).trans (joinVector_succ t' q'.1.2 i))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The bundle over `X_n` has rank `n`. -/
theorem finrank_span_disc {n : ℕ} (x : PrincipalPullback W P n) :
    Module.finrank ℝ (Submodule.span ℝ {v | (x, v) ∈ disc W P n}) = n := by
  have h : Submodule.span ℝ {v | (x, v) ∈ disc W P n} = x.1.1.1.2.2.1 := by
    refine le_antisymm (Submodule.span_le.2 fun v hv => hv.1) fun v hv => ?_
    obtain ⟨c, hc⟩ := ((v : ℕ →₀ ℝ).finite_range.image abs).bddAbove
    have hc (i : ℕ) : |v i| ≤ max c 1 := (hc ⟨_, ⟨i, rfl⟩, rfl⟩).trans (le_max_left _ _)
    have h₀ : 0 < max c 1 := one_pos.trans_le (le_max_right _ _)
    rw [← smul_inv_smul₀ h₀.ne' v]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.smul_mem _ _ hv, fun i => ?_⟩)
    change |(max c 1)⁻¹ * v i| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos h₀]
    exact (inv_mul_le_one₀ h₀).2 (hc i)
  rw [h]
  exact Module.finrank_eq_of_rank_eq x.1.1.1.2.2.2

/-- The vector `(t, 1 - t, 0, …)` of `ℝ^∞`, as a frame of one vector. -/
def turningFrame (t : I) : StiefelManifold ℝ RealInfinity 1 :=
  ⟨fun _ => (t : ℝ) • RealInfinity.unitVector 0 + (1 - (t : ℝ)) • RealInfinity.unitVector 1, by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have h₀ : (t : ℝ) * (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 +
        (1 - (t : ℝ)) * (Finsupp.single 1 1 : ℕ →₀ ℝ) 0 = 0 := congrArg (fun x => x 0) h
    have h₁ : (t : ℝ) * (Finsupp.single 0 1 : ℕ →₀ ℝ) 1 +
        (1 - (t : ℝ)) * (Finsupp.single 1 1 : ℕ →₀ ℝ) 1 = 0 := congrArg (fun x => x 1) h
    simp only [Finsupp.single_eq_same, mul_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Finsupp.single_eq_of_ne, mul_zero, add_zero, zero_add] at h₀ h₁
    linarith⟩

theorem continuous_turningFrame : Continuous turningFrame :=
  (continuous_pi fun _ => (continuous_subtype_val.smul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).smul continuous_const)).subtype_mk _

theorem span_turningFrame_one (L : BO 0) : (turningFrame 1).span = Grassmannian.stabilize L := by
  have h : (turningFrame 1).1 = fun _ => RealInfinity.unitVector 0 := by simp [turningFrame]
  have hL : L.1 = ⊥ := Submodule.rank_eq_zero.1 (by simpa using L.2)
  refine Subtype.ext ?_
  change Submodule.span ℝ (Set.range (turningFrame 1).1) = _ ⊔ _
  rw [h, Set.range_const, hL, Submodule.map_bot, sup_bot_eq]

/-- The homotopy pullback of a constant map to `BO` along `BO_0 → BO` is not empty when the value
is the class of the second coordinate line, which is not the class of the zero subspace. -/
theorem nontrivial_space_zero [Nonempty B] {v : StiefelManifold ℝ RealInfinity 1}
    (hv : v.1 = fun _ => RealInfinity.unitVector 1) :
    Nontrivial ((equivariantThomSpectrum (.const B (ofBO 1 v.span)) P 0).space 0) := by
  obtain rfl : turningFrame 0 = v := Subtype.ext (by simp [turningFrame, hv])
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨p, hp⟩ := P.surjective_proj b
  let L : BO 0 := ⟨⊥, by simp⟩
  have hs : Continuous (StiefelManifold.span : StiefelManifold ℝ RealInfinity 1 → _) :=
    continuous_coinduced_rng
  let γ : C(I, StableGrassmannian) := ⟨fun t => ofBO 1 (turningFrame t).span,
    (ofBO 1).continuous.comp (hs.comp continuous_turningFrame)⟩
  have h₁ : γ 1 = ofBO 0 L :=
    (congrArg (ofBO 1) (span_turningFrame_one L)).trans (Quot.sound ⟨0, L, rfl, rfl⟩).symm
  have h₀ (i : ℕ) : |(0 : RealInfinity) i| < 1 := abs_zero.trans_lt zero_lt_one
  let q : disc (.const B (ofBO 1 (turningFrame 0).span)) P 0 :=
    ⟨(⟨(⟨(γ, b, L), rfl, h₁⟩, p), hp.symm⟩, 0), zero_mem _, fun i => (h₀ i).le⟩
  refine ⟨Quot.mk _ (.inl q), Quot.mk _ (.inr ()), fun h => ?_⟩
  exact Option.some_ne_none q
    ((inside_mk h₀).symm.trans (congrArg (inside _ P) h))

/-- In virtual dimension `-1` the spectrum starts with a point. -/
theorem subsingleton_space_zero :
    Subsingleton ((equivariantThomSpectrum W P (-1)).space 0) :=
  inferInstanceAs (Subsingleton PUnit)

end VirtualBundleTower.EquivariantThomSanity

end
