/-
The orbit, the multiplicity and the sign of an end of a curve are determined.
-/
import Canon.EmbeddedContact.Current
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Uniqueness of the data of an end

In a Hausdorff manifold a puncture is an end at one cover of one orbit, in one direction.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.unique`: sign, orbit and multiplicity of an end are
  determined.
* `EmbeddedContact.Parametrisation.HasEnds.unique`: the two orbit sets of the ends are determined.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {u : Parametrisation M} {p : u.Domain}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The small circles of one sign are those of the other, read backwards. -/
theorem endPoint_neg (u : Parametrisation M) (p : u.Domain) (σ : ℤˣ) (q : ℝ × ℝ) :
    u.endPoint p (-σ) q = u.endPoint p σ (q.1, -q.2) := by
  simp [endPoint]

/-- The sign of an end is determined. -/
theorem IsEnd.sign_unique {σ σ' : ℤˣ} {C C' : Set M} {m m' : ℕ} (h : u.IsEnd α p σ C m)
    (h' : u.IsEnd α p σ' C' m') : σ = σ' := by
  rcases eq_or_ne σ σ' with e | e
  · exact e
  obtain rfl : σ' = -σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
      simp_all
  obtain ⟨-, -, -, -, -, -, ht, -⟩ := h
  obtain ⟨-, -, -, -, -, -, ht', -⟩ := h'
  have hmap : Tendsto (fun q : ℝ × ℝ => (q.1, -q.2)) (𝓝[>] (0 : ℝ) ×ˢ ⊤) (𝓝[>] (0 : ℝ) ×ˢ ⊤) :=
    tendsto_fst.prodMk tendsto_top
  obtain ⟨q, hq, hq'⟩ := (((ht.comp hmap).eventually_gt_atTop 0).and
    (ht'.eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply, ← endPoint_neg u p σ q, Units.val_neg, Int.cast_neg,
    neg_mul] at hq hq'
  linarith

/-- In a Hausdorff space uniform closeness to two points forces them to be equal. -/
theorem eq_of_eventually_mem {X ι : Type*} [TopologicalSpace X] [T2Space X] {l : Filter ι}
    [l.NeBot] {f : ι → X} {a b : X} (ha : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ i in l, (f i, a) ∈ W)
    (hb : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ i in l, (f i, b) ∈ W) : a = b := by
  have key : ∀ {c : X}, (∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ i in l, (f i, c) ∈ W) →
      Tendsto f l (𝓝 c) := by
    intro c hc
    refine tendsto_nhds.2 fun A hA hcA => ?_
    have hW : {z : X × X | z.1 ∈ A ∨ z.2 ≠ c} ∈ 𝓝ˢ (diagonal X) :=
      ((hA.preimage continuous_fst).union
        (isOpen_ne.preimage continuous_snd)).mem_nhdsSet.2 fun z (hz : z.1 = z.2) =>
          (em (z.2 = c)).imp (fun h => show z.1 ∈ A from (hz.trans h).symm ▸ hcA) id
    exact (hc _ hW).mono fun i hi => hi.resolve_right (not_not_intro rfl)
  exact tendsto_nhds_unique (key ha) (key hb)

/-- A trajectory read at speed `a` has velocity `a` for the form. -/
theorem form_velocity {γ : ℝ → M} (hγ : Manifold3.IsReebTrajectory α γ) (c a t : ℝ) :
    α (γ (c + a * t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (c + a * s)) t (1 : ℝ)) = a := by
  have hd : HasFDerivAt (fun s : ℝ => c + a * s) (a • ContinuousLinearMap.id ℝ ℝ) t :=
    (((hasDerivAt_id t).const_mul a).const_add c).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext_ring (by simp))
  have h := ((hγ.1 (c + a * t)).hasMFDerivAt.comp t hd.hasMFDerivAt).mfderiv
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (c + a * t)
  let A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α (γ (c + a * t))
  have e : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (c + a * s)) t (1 : ℝ)) = a • L 1 := by
    refine (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1) h).trans ?_
    show L (a • (1 : ℝ)) = a • L 1
    exact L.map_smul a 1
  have h1 : A (fun _ => L 1) = 1 := (hγ.2 (c + a * t)).1
  show A (fun _ => _) = a
  rw [show (fun _ : Fin 1 => (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (c + a * s)) t (1 : ℝ))) =
    Function.update (fun _ : Fin 1 => L 1) 0 (a • L 1) from funext fun i => by
      rw [Subsingleton.elim i 0, Function.update_self]; exact e]
  rw [A.map_update_smul, Function.update_eq_self, h1, smul_eq_mul, mul_one]

/-- The sign, the orbit and the multiplicity of an end are determined. -/
theorem IsEnd.unique [T2Space M] {σ σ' : ℤˣ} {C C' : Set M} {m m' : ℕ} (h : u.IsEnd α p σ C m)
    (h' : u.IsEnd α p σ' C' m') : σ = σ' ∧ C = C' ∧ m = m' := by
  obtain rfl := h.sign_unique h'
  obtain ⟨hm, γ, T, c, hγ, rfl, -, hW⟩ := h
  obtain ⟨hm', γ', T', c', hγ', rfl, -, hW'⟩ := h'
  have ha : 0 < (m : ℝ) * T := mul_pos (by exact_mod_cast hm) hγ.1
  have ha' : 0 < (m' : ℝ) * T' := mul_pos (by exact_mod_cast hm') hγ'.1
  have he : (fun t => γ (c + m * T * t)) = fun t => γ' (c' + m' * T' * t) := funext fun t =>
    eq_of_eventually_mem (fun W hw => (hW W hw).mono fun r hr => hr t)
      (fun W hw => (hW' W hw).mono fun r hr => hr t)
  have hspeed : (m : ℝ) * T = m' * T' := by
    have h1 := form_velocity hγ.2.1 c (m * T) 0
    have h2 := form_velocity hγ'.2.1 c' (m' * T') 0
    rw [← he, ← congrFun he 0] at h2
    exact h1.symm.trans h2
  have hshift : ∀ x, γ' x = γ (x + (c - c')) := fun x => by
    have h1 := congrFun he ((x - c') / (m * T))
    simp only [← hspeed, mul_div_cancel₀ _ ha.ne', add_sub_cancel] at h1
    rw [show x + (c - c') = c + (x - c') by ring]
    exact h1.symm
  have hp : Function.Periodic γ' T := fun x => by
    rw [hshift, hshift, show x + T + (c - c') = x + (c - c') + T by ring]
    exact hγ.2.2.1 _
  have hp' : Function.Periodic γ T' := fun x => by
    have h1 := hγ'.2.2.1 (x - (c - c'))
    rw [hshift, hshift, show x - (c - c') + T' + (c - c') = x + T' by ring, sub_add_cancel] at h1
    exact h1
  have hT : T = T' := by
    rcases lt_trichotomy T T' with hlt | heq | hgt
    · exact absurd (hγ'.2.2.2 ⟨hγ.1.le, hlt⟩ ⟨le_rfl, hγ'.1⟩ hp.eq) hγ.1.ne'
    · exact heq
    · exact absurd (hγ.2.2.2 ⟨hγ'.1.le, hgt⟩ ⟨le_rfl, hγ.1⟩ hp'.eq) hγ'.1.ne'
  refine ⟨rfl, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x - (c - c'), by rw [hshift, sub_add_cancel]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hshift x).symm⟩
  · subst hT
    exact_mod_cast mul_right_cancel₀ hγ.1.ne' hspeed

/-- The orbit sets of the ends are determined. -/
theorem HasEnds.unique [T2Space M] {P N P' N' : Set M →₀ ℕ} (h : u.HasEnds α P N)
    (h' : u.HasEnds α P' N') : P = P' ∧ N = N' := by
  classical
  obtain ⟨σ, C, k, he, rfl, rfl⟩ := h
  obtain ⟨σ', C', k', he', rfl, rfl⟩ := h'
  have hu := fun z hz => (he z hz).unique (he' z hz)
  constructor <;>
  · rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z hz => by rw [(hu z hz).1, (hu z hz).2.1, (hu z hz).2.2]

end EmbeddedContact.Parametrisation
