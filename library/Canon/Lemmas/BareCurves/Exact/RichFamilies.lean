/-
Lemmas only: templates for all solutions of a simple family of perturbations.
-/
import Canon.Lemmas.BareCurves.Exact.FreeCurves
import Canon.Lemmas.BareCurves.Exact.Merge
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.Partition

/-!
# Families with enough templates

If there are enough templates for each solution of a simple family of perturbations, then finitely
many of them are enough for all solutions, by a partition of unity.

## Main results

* `BareCurves.Family.IsSimple.exists_isRich`: simple families become rich.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

variable [FiniteDimensional ℝ E] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X}
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ} {Λ : Family σ J J₀ (range i)} {ε : ℝ} {ρ : T → BareMap (range i) → ℝ} {O : Set X} {c : ℝ}
  {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
  {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}

/-- **Simple families become rich**, if there are enough templates for each solution. -/
theorem Family.IsSimple.exists_isRich (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    (hρ : IsMapContinuous σ J (range i) ρ) (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) (hc : 0 < c)
    {k : ℕ} (hT : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u →
      ∃ 𝒯 : LabelledTemplates σ J (range i) O, (∀ j, 𝒯.labels.IsDiscreteAt 𝒯.window t u j) ∧
        ∀ᶠ q in nearLevel σ J t u, q.1 ∈ A → q.2 ∈ Λ.solutions 𝒜 m q.1 → ∀ l l',
          q.2.IsHolomorphic (Λ.branch q.1 q.2 l) → IsFreeFor i q.2
            (fun (e : T × (Fin 𝒯.number → ℝ)) p =>
              movedField (Fin.append R 𝒯.field) (J₀ (q.1 + e.1))
                (Fin.append (D.label q.1 q.2 l p) (e.2 * 𝒯.labels.label q.1 q.2 l' p))) k) :
    ∃ (Λ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' a' : Labels σ J (range i) Λ'.number (Fin N' → ℝ))
      (κ' φ : T → BareMap (range i) → Fin N' → ℝ),
      (∀ t, Λ'.solutions 𝒜 m t = Λ.solutions 𝒜 m t) ∧ Λ.IsChange Λ' A O ρ 0 R D R' D' ∧
        Λ'.IsSimple 𝒜 m A O ρ c R' W' D' a' κ' ∧ Λ'.IsRich 𝒜 m A ρ c R' W' a' κ' φ k := by
  let S : Set (T × BareMap (range i)) :=
    {q | q.1 ∈ A ∧ q.2 ∈ Λ.solutions 𝒜 m q.1 ∧ c ≤ ρ q.1 q.2}
  choose 𝒯 h𝒯 hfree using fun q : S => hT q.1.1 q.2.1 q.1.2 q.2.2.1 q.2.2.2
  let P (q : S) (y : T × BareMap (range i)) : Prop :=
    (∀ j, (𝒯 q).labels.IsDiscreteAt (𝒯 q).window y.1 y.2 j) ∧
      (y.1 ∈ A → y.2 ∈ Λ.solutions 𝒜 m y.1 → ∀ l l',
        y.2.IsHolomorphic (Λ.branch y.1 y.2 l) → IsFreeFor i y.2
          (fun (e : T × (Fin (𝒯 q).number → ℝ)) p =>
            movedField (Fin.append R (𝒯 q).field) (J₀ (y.1 + e.1))
              (Fin.append (D.label y.1 y.2 l p) (e.2 * (𝒯 q).labels.label y.1 y.2 l' p))) k)
  let G (q : T × BareMap (range i)) : Set (T × BareMap (range i)) :=
    {y | ∀ hq : q ∈ S, ∀ᶠ y' in nearLevel σ J y.1 y.2, P ⟨q, hq⟩ y'}
  have hG (q) (hq : q ∈ S) : IsMapOpen σ J (G q) ∧ q ∈ G q := by
    let := levelTopology σ J (range i)
    have h1 : G q = {y | ∀ᶠ y' in 𝓝 y, P ⟨q, hq⟩ y'} :=
      ext fun y => ⟨fun hy => hy hq, fun hy _ => hy⟩
    refine ⟨?_, fun _ => .and (eventually_all.2 fun j => ?_) (hfree ⟨q, hq⟩)⟩
    · rw [h1]
      exact isOpen_setOfPred_eventually_nhds (X := T × BareMap (range i)) (p := P ⟨q, hq⟩)
    · obtain ⟨F, hF, h2⟩ := h𝒯 ⟨q, hq⟩ j
      exact (eventually_eventually_nhds.2 h2).mono fun y hy => ⟨F, hF, hy⟩
  obtain ⟨r, v, f, hv, hf, hf0, hf1, hf2⟩ := Λ.exists_partition h hlim hε₀ hε hΛ hρ
    (fun t ht u hu hρu => hs.eulerCharacteristic_eq t ht u hu (hc.trans_le hρu)) (G := G)
    fun t ht u hu hρu => hG (t, u) ⟨ht, hu, hρu⟩
  have hP {b t u} (h1 : (t, u) ∈ G (v b)) : P ⟨v b, hv b⟩ (t, u) := self_of_nearLevel (h1 (hv b))
  obtain ⟨𝒮, ι, π, hι, hι', hι'', hmem⟩ := LabelledTemplates.exists_contains fun b => 𝒯 ⟨v b, hv b⟩
  choose b j' hbj using hι'
  have hb (b' j') : b (ι b' j') = b' := hι'' _ _ _ _ (hbj (ι b' j'))
  obtain ⟨Λ', e, D', a', hbr, ha', hs', hch⟩ := hs.exists_append h 𝒮
  have hsol (t) : Λ'.solutions 𝒜 m t = Λ.solutions 𝒜 m t := by
    refine ext fun u => and_congr_left fun _ => ⟨fun ⟨k, hk⟩ => ⟨(e k).1, ?_⟩, fun ⟨k, hk⟩ =>
      ⟨e.symm (k, ⟨0, 𝒮.branches_pos⟩), ?_⟩⟩
    · rwa [← hbr]
    · rwa [hbr, e.apply_symm_apply]
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : T → BareMap (range i) → Fin (N + 𝒮.number) → ℝ,
      (∀ t u j, φ t u (Fin.castAdd _ j) = min 1 (κ t u j)) ∧
        ∀ t u j, φ t u (Fin.natAdd N j) = f t u (b j) :=
    ⟨fun t u => Fin.append (fun j => min 1 (κ t u j)) fun j => f t u (b j), by simp, by simp⟩
  refine ⟨Λ', _, _, _, D', a', _, φ, hsol, hch, hs', fun t u P => tendsto_pi_nhds.2 fun j => ?_,
    fun t u => ?_, fun t ht u hu hρu j => ?_, fun t ht u hu hρu j hj => ?_,
    fun t ht u hu hρu l hl => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [hφ] using tendsto_const_nhds.min (tendsto_pi_nhds.1 (hs.isMapContinuous t u P) j)
    · simpa [hφ'] using tendsto_pi_nhds.1 (hf t u P) (b j)
  · refine ⟨fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j,
      fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j⟩
    · simpa [hφ] using hs.nonneg t u j
    · simpa [hφ'] using hf0 t u (b j)
    · simp [hφ]
    · simpa [hφ'] using (Finset.single_le_sum (fun b _ => hf0 t u b) (Finset.mem_univ (b j))).trans
        (hf1 t u)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine (hs'.isDiscreteAt t ht u hu hρu (Fin.castAdd _ j)).imp_left fun h =>
        h.mono fun q hq => ?_
      rw [Fin.append_left] at hq
      simp [hφ, hq]
    · rw [hsol] at hu
      refine ((hf2 t ht u hu hρu).2 (b j)).symm.imp (fun h => by simpa [hφ'] using h) fun h1 => ?_
      obtain ⟨F, hF, h2⟩ := (hP h1).1 (j' j)
      refine ⟨F, hF, h2.mono fun q hq k p hp => ?_⟩
      have h3 := hq (π (b j) (e k).2) p (by
        rw [← (hmem _ _).2.1, hbj]
        simpa using hp)
      rwa [← (hmem (b j) (j' j)).2.2, hbj, ← Fin.append_right (a.label q.1 q.2 (e k).1 p)
        (𝒮.labels.label q.1 q.2 (e k).2 p), ← ha'] at h3
  · revert hj
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · rw [Fin.append_left] at hj
      rw [hφ]
      exact (lt_min one_pos ((hs.nonneg t u j).lt_of_ne' hj)).ne'
    · simp at hj
  · rw [hsol] at hu
    rw [hbr] at hl
    have h1 := hf2 t ht u hu hρu
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((self_of_nearLevel h1.1).trans_ne one_ne_zero)
    have h2 := (hP ((h1.2 b₀).resolve_right fun h3 => hb₀ (self_of_nearLevel h3))).2 ht hu _
      (π b₀ (e l).2) hl
    let β : Fin (𝒯 ⟨v b₀, hv b₀⟩).number ↪ Fin (N + 𝒮.number) :=
      ⟨fun j => Fin.natAdd N (ι b₀ j), (Fin.natAdd_injective _ _).comp (hι b₀)⟩
    refine h2.transfer (f := (ContinuousLinearMap.id ℝ T).prodMap ((f t u b₀)⁻¹ • extendBy β))
      (fun p => ?_) fun p => .of_forall fun ⟨x, y⟩ => ?_
    · obtain ⟨r, hr, hr'⟩ := hs'.exists_isUnit
      have h3 := hs'.isWindowed.isTemplate.isSmoothFamily_movedField (h.isSmoothFamily' t)
        (hr' t u l p (D'.label t u l p) (by simpa using hr.le)).2
      rw [hs'.label_eq] at h3
      refine IsSmoothFamily.comp (e₀ := 0) (g := fun e : T × (Fin (N + 𝒮.number) → ℝ) => (t + e.1,
        (Fin.append (κ t u) 0 + φ t u * e.2) * a'.label t u l p))
        (J' := fun e => movedField (Fin.append R 𝒮.field) (J₀ e.1) e.2) (by simpa using h3)
        univ_mem ?_
      fun_prop
    · refine congrArg (conjugateStructure (E := E) _) ?_
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
      · have h3 : extendBy β x.2 (Fin.castAdd _ j) = 0 := extend_apply' _ _ _ fun ⟨j', h3⟩ => by
          have h4 : N + (ι b₀ j' : ℕ) = j := congrArg Fin.val h3
          lia
        simp [h3, ha', hs.label_eq]
      · refine (Fintype.sum_of_injective _ (hι b₀) _ _ (fun j hj => ?_) fun j => ?_).symm
        · have h3 : extendBy β x.2 (Fin.natAdd N j) = 0 := extend_apply' _ _ _ fun ⟨j', h3⟩ =>
            hj ⟨j', Fin.natAdd_injective _ _ h3⟩
          simp [h3]
        · have h3 : extendBy β x.2 (Fin.natAdd N (ι b₀ j)) = x.2 j := β.injective.extend_apply _ _ j
          simp [h3, hφ', hb, ha', hmem, hb₀]

end BareCurves
