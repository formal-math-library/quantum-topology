import Canon.Lemmas.FactorizationHomology.Finitary
import Canon.FactorizationHomology.Manifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The punctured Euclidean space

Euclidean space with the origin removed is a finitary manifold: it is covered by the open
half-spaces where a coordinate is positive or negative, and a non-empty intersection of these is
a product of lines and half-lines.  From dimension `2` on it is connected and is not
homeomorphic to a disjoint union of copies of Euclidean space, although it is non-compact.

## Main definitions and results

* `FactorizationHomology.Mfld.punctured n`: the manifold `ℝ^n ∖ {0}`.
* `FactorizationHomology.Mfld.isEmpty_homeomorph_punctured`: for `2 ≤ n` it is no disjoint
  union of copies of `ℝ^n`.
-/

open CategoryTheory Topology TopologicalSpace Metric Set

namespace FactorizationHomology

/-- A subset of the line cut out by finitely many conditions of the form `0 < t` and `t < 0`
is homeomorphic to the line if it is non-empty. -/
theorem nonempty_homeomorph_sign_conditions (P Q : Prop) {A : Set ℝ}
    (hA : ∀ t, t ∈ A ↔ (P → 0 < t) ∧ (Q → t < 0)) (hne : A.Nonempty) :
    Nonempty (A ≃ₜ ℝ) := by
  by_cases hP : P <;> by_cases hQ : Q
  · obtain ⟨t, ht⟩ := hne
    obtain ⟨h1, h2⟩ := (hA t).1 ht
    exact absurd (h1 hP) (h2 hQ).not_gt
  · have h : A = Ioi 0 := by ext t; simp [hA, hP, hQ]
    exact ⟨(Homeomorph.setCongr h).trans Real.expOrderIso.toHomeomorph.symm⟩
  · have h : A = Neg.neg ⁻¹' Ioi (0 : ℝ) := by ext t; simp [hA, hP, hQ]
    exact ⟨(Homeomorph.setCongr h).trans
      (((Homeomorph.neg ℝ).sets (by simp [Homeomorph.neg])).trans
        Real.expOrderIso.toHomeomorph.symm)⟩
  · have h : A = univ := by ext t; simp [hA, hP, hQ]
    exact ⟨(Homeomorph.setCongr h).trans (Homeomorph.Set.univ ℝ)⟩

/-- The half-space of points of the punctured space whose coordinate `a.1` is positive, if
`a.2 = 0`, or negative, if `a.2 = 1`. -/
def puncturedHalfSpace {n : ℕ} (a : Fin n × Fin 2) :
    Opens {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} :=
  ⟨{x | if a.2 = 0 then 0 < x.1 a.1 else x.1 a.1 < 0}, by
    split_ifs
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const⟩

/-- The punctured Euclidean space is a finitary manifold. -/
theorem isFinitaryManifold_punctured (n : ℕ) :
    IsFinitaryManifold n {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} := by
  let e : Fin (n * 2) ≃ Fin n × Fin 2 := finProdFinEquiv.symm
  refine ⟨inferInstance, n * 2, fun k => puncturedHalfSpace (e k), ?_, fun s hs hne => ?_⟩
  · refine top_unique fun x _ => Opens.mem_iSup.2 ?_
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
      by_contra! h
      exact x.2 (PiLp.ext h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨e.symm (i, 1), by simpa [puncturedHalfSpace] using h⟩
    · exact ⟨e.symm (i, 0), by simpa [puncturedHalfSpace] using h⟩
  · let P : Fin n → Prop := fun i => ∃ k ∈ s, e k = (i, 0)
    let Q : Fin n → Prop := fun i => ∃ k ∈ s, e k = (i, 1)
    let A : Fin n → Set ℝ := fun i => {t | (P i → 0 < t) ∧ (Q i → t < 0)}
    have hmem : ∀ v : EuclideanSpace ℝ (Fin n), (∀ k ∈ s,
        if (e k).2 = 0 then 0 < v (e k).1 else v (e k).1 < 0) ↔ ∀ i, v i ∈ A i := by
      intro v
      refine ⟨fun h i => ⟨?_, ?_⟩, fun h k hk => ?_⟩
      · rintro ⟨k, hk, he⟩
        simpa [he] using h k hk
      · rintro ⟨k, hk, he⟩
        simpa [he] using h k hk
      · rcases Fin.exists_fin_two.1 ⟨(e k).2, rfl⟩ with he | he
        · rw [if_pos he]
          exact (h (e k).1).1 ⟨k, hk, Prod.ext rfl he⟩
        · rw [if_neg (by rw [he]; decide)]
          exact (h (e k).1).2 ⟨k, hk, Prod.ext rfl he⟩
    obtain ⟨x, hx⟩ := hne
    have hxA := (hmem x.1).1 fun k hk => mem_iInter₂.1 hx k hk
    have hA : ∀ i, Nonempty (A i ≃ₜ ℝ) := fun i =>
      nonempty_homeomorph_sign_conditions (P i) (Q i) (fun _ => Iff.rfl) ⟨_, hxA i⟩
    let φ : ∀ i, A i ≃ₜ ℝ := fun i => (hA i).some
    obtain ⟨k₀, hk₀⟩ := hs
    have hne0 : ∀ v : EuclideanSpace ℝ (Fin n), (∀ i, v i ∈ A i) → v ≠ 0 := by
      rintro v hv rfl
      have h := (hmem 0).2 hv k₀ hk₀
      simp at h
    let ψ : (⋂ k ∈ s, (puncturedHalfSpace (e k) : Set {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}) :
        Set {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}) ≃ₜ (∀ i, A i) :=
      { toFun := fun z i => ⟨z.1.1 i, (hmem z.1.1).1 (fun k hk => mem_iInter₂.1 z.2 k hk) i⟩
        invFun := fun w => ⟨⟨WithLp.toLp 2 fun i => (w i : ℝ), hne0 _ fun i => (w i).2⟩,
          mem_iInter₂.2 fun k hk => (hmem _).2 (fun i => (w i).2) k hk⟩
        left_inv := fun z => Subtype.ext (Subtype.ext rfl)
        right_inv := fun w => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨ψ.trans ((Homeomorph.piCongrRight φ).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph)⟩

/-- The manifold `ℝ^n ∖ {0}`. -/
def Mfld.punctured (n : ℕ) : Mfld.{0} n :=
  ⟨TopCat.of {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}, isFinitaryManifold_punctured n⟩

/-- From dimension `2` on, the punctured space is not a disjoint union of copies of `ℝ^n`: it
is connected, and unlike in `ℝ^n` not every compact subset lies in a compact subset with
connected complement. -/
theorem Mfld.isEmpty_homeomorph_punctured {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    IsEmpty (Mfld.punctured n ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun e => ?_⟩
  let e' : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} ≃ₜ Fin m × EuclideanSpace ℝ (Fin n) := e
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have : PreconnectedSpace {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} := isPreconnected_iff_preconnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank hrank
      (0 : EuclideanSpace ℝ (Fin n))).isConnected.isPreconnected
  -- the punctured space would be one copy of the Euclidean space
  have hfst : ∀ a b : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}, (e' a).1 = (e' b).1 := fun a b =>
    (isPreconnected_range (continuous_fst.comp e'.continuous)).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := 1)).2 zero_le_one
  have hu₀n : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.1 hu₀
  have hu₀0 : u₀ ≠ 0 := fun h => by simp [h] at hu₀n
  set j := (e' ⟨u₀, hu₀0⟩).1 with hj
  -- a compact subset containing the unit sphere whose complement is connected
  have hK : IsCompact ((fun a : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} => (e' a).2) '' {a | ‖a.1‖ = 1}) := by
    refine IsCompact.image ?_ (continuous_snd.comp e'.continuous)
    refine (Topology.IsEmbedding.subtypeVal.isCompact_iff).2 ?_
    have h : (Subtype.val '' {a : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} | ‖a.1‖ = 1}) = sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext v
      refine ⟨?_, fun hv => ⟨⟨v, fun h0 => ?_⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩
      · rintro ⟨a, ha, rfl⟩
        exact mem_sphere_zero_iff_norm.2 ha
      · simp [h0] at hv
    rw [h]
    exact isCompact_sphere 0 1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' := max R 0
  have hout : IsPreconnected {v : EuclideanSpace ℝ (Fin n) | R' < ‖v‖} := by
    have h : {v : EuclideanSpace ℝ (Fin n) | R' < ‖v‖} =
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2) '' (Ioi R' ×ˢ sphere 0 1) := by
      ext v
      constructor
      · intro hv
        have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (le_max_right _ _) hv
        refine ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨hv, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
        · simp [smul_smul, mul_inv_cancel₀ hv0.ne']
      · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
        have ht0 : 0 ≤ t := (le_max_right R 0).trans ht.le
        simpa [norm_smul, mem_sphere_zero_iff_norm.1 hw, abs_of_nonneg ht0] using ht
    rw [h]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere hrank 0 1)).image _
      continuous_smul.continuousOn
  -- on the complement the norm is never `1`, but it takes values on both sides of `1`
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ‖(e'.symm (j, v)).1‖
  have hρc : Continuous ρ := by fun_prop
  have hρ1 : ∀ v, R' < ‖v‖ → ρ v ≠ 1 := fun v hv h => by
    have hmem := hR ⟨e'.symm (j, v), h, rfl⟩
    simp only [Homeomorph.apply_symm_apply, mem_closedBall_zero_iff] at hmem
    linarith [le_max_left R 0]
  have hC : IsCompact ((fun v => (e'.symm (j, v)).1) '' closedBall 0 R') :=
    (isCompact_closedBall 0 R').image (by fun_prop)
  have hback : ∀ a : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}, R' < ‖(e' a).2‖ ∨
      a.1 ∈ (fun v => (e'.symm (j, v)).1) '' closedBall 0 R' := fun a => by
    refine (lt_or_ge R' ‖(e' a).2‖).imp id fun h => ⟨(e' a).2, mem_closedBall_zero_iff.2 h, ?_⟩
    simp only
    rw [hj, hfst ⟨u₀, hu₀0⟩ a, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have hnorm : ∀ a : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0}, ρ (e' a).2 = ‖a.1‖ := fun a => by
    change ‖(e'.symm (j, (e' a).2)).1‖ = _
    rw [hj, hfst ⟨u₀, hu₀0⟩ a, Prod.mk.eta, Homeomorph.symm_apply_apply]
  obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl 0 (by
    rintro ⟨v, -, hv⟩
    exact (e'.symm (j, v)).2 hv)
  have hbig : (max B 1 + 1) • u₀ ≠ 0 := smul_ne_zero (by positivity) hu₀0
  have hsmall : (min δ 1 / 2) • u₀ ≠ 0 := smul_ne_zero (by positivity) hu₀0
  have hpos : 0 < max B 1 + 1 := by positivity
  have hpos' : 0 < min δ 1 / 2 := by positivity
  have h1 : R' < ‖(e' ⟨_, hbig⟩).2‖ := (hback ⟨_, hbig⟩).resolve_right fun h => by
    have h2 := mem_closedBall_zero_iff.1 (hB h)
    simp only [norm_smul, hu₀n, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at h2
    linarith [le_max_left B 1]
  have h2 : R' < ‖(e' ⟨_, hsmall⟩).2‖ := (hback ⟨_, hsmall⟩).resolve_right fun h => by
    refine hδC ?_ h
    rw [mem_ball_zero_iff, norm_smul, hu₀n, mul_one, Real.norm_eq_abs, abs_of_pos hpos']
    linarith [min_le_left δ 1]
  have hlt : ρ (e' ⟨_, hsmall⟩).2 < 1 := by
    rw [hnorm, norm_smul, hu₀n, mul_one, Real.norm_eq_abs, abs_of_pos hpos']
    linarith [min_le_right δ 1]
  have hgt : 1 < ρ (e' ⟨_, hbig⟩).2 := by
    rw [hnorm, norm_smul, hu₀n, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    linarith [le_max_right B 1]
  obtain ⟨v, hv, hv1⟩ := hout.intermediate_value h2 h1 hρc.continuousOn ⟨hlt.le, hgt.le⟩
  exact hρ1 v hv hv1

end FactorizationHomology
