/-
Branches of a path of perturbations that a change keeps.
-/
import Canon.Lemmas.BareCurves.Exact.NearFamily
import Canon.Lemmas.BareCurves.PathLevel.Marks
import Canon.Lemmas.BareCurves.PathLevel.SolvedNear

/-!
# Branches that are kept

A path of perturbations changes a little in the mean, and where labels give a branch it does not
change.  Then the solutions of the new path near marked solutions solve the old branches.

## Main result

* `BareCurves.exists_forall_branch_eq`
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X}

/-- There is no correction where the labels give the branch. -/
theorem Family.correctionAt_eq_zero {Γ : Family σ J J₀ L} {m₀ : ℕ} {R₀ : Fin m₀ → EndoField E X}
    {D : Labels σ J L Γ.number (Fin m₀ → ℝ)} {t : ℝ} {u : BareMap L} {k : Fin Γ.number}
    {p : u.carrier} {x : X} (h : Γ.branch t u k p x = movedField R₀ (J₀ t) (D.label t u k p) x) :
    Γ.correctionAt R₀ D t u k p x = 0 := by
  have h1 : structureAt (Γ.branch t u k p) x = conjugateStructure (E := E) (structureAt (J₀ t) x)
    (∑ j, D.label t u k p j • structureAt (R₀ j) x) := h
  rw [correctionAt, h1, correction, coefficient, sub_self, mul_zero, zero_mul]
  rfl

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The branches that are kept.**  Let each solution of the path `Γ` with `ρ` between `0` and `1`
be marked.  If `Γ'` is near `Γ` in the mean and does not change branches without corrections, then
the solutions of `Γ'` where `ρ` is not near `1` solve the branches of `Γ`. -/
theorem exists_forall_branch_eq (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ {J₀ : ℝ → EndoField E X} (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ {m₀ : ℕ} (R₀ : Fin m₀ → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin m₀ → ℝ)),
      ∀ m ≥ n, ∀ ρ : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) ρ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, ρ t u = 0 ∨ ρ t u = 1 ∨
        ∃ J' : Fin Γ.number → ℝ → EndoField E X, (∀ k, u.IsHolomorphic (Γ.branch t u k) →
          IsSmoothFamily (J' k) t ∧ u.IsHolomorphic fun _ => J' k t) ∧
            Γ.IsPathNear (Γ.IsLabelledAt R₀ D) t u J') →
      ∃ r > 0, ∀ (Γ' : Family σ J J₀ (range i)) (h : Γ'.number = Γ.number),
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ'.branch t u k p x) (J t x)) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) →
          ∀ k, IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (Fin.cast h k))) →
        (∀ t u, ρ t u ≤ 1 / 4 → ∀ k, Γ'.branch t u k = Γ.branch t u (Fin.cast h k)) →
        (∀ t u k, (∀ p, Γ.correctionAt R₀ D t u (Fin.cast h k) p (u.toFun p) = 0) →
          ∀ p x, Γ.correctionAt R₀ D t u (Fin.cast h k) p x = 0 →
            Γ'.branch t u k p x = Γ.branch t u (Fin.cast h k) p x) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, ρ t u ≤ 3 / 4 → ∀ k,
          u.IsHolomorphic (Γ'.branch t u k) → ∀ p, ∀ x ∈ connectedComponent (u.toFun p),
            Γ'.branch t u k p x = Γ.branch t u (Fin.cast h k) p x := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_eq_of_isMeanWithin hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_of_isMeanWithin hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_solutions hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨ε, hε, fun {J₀} Γ hΓ {m₀} R₀ D m hm ρ hρ hsol => ?_⟩
  have hsmall {δ : ℝ} (hδ : ε ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) hε.le hδ (hΓ t ht u k p x)
  let := mapTopology σ J (range i)
  have hρc := isMapContinuous_iff.1 hρ
  -- near the solutions, branches that are nearly solved have no corrections
  let good (r : ℝ) (y : ℝ × BareMap (range i)) : Prop := ∀ k B,
    IsNearCurve σ J 𝒜 n ε y.1 y.2 B → IsMeanWithin (σ y.1) (J y.1) r y.2 B (Γ.branch y.1 y.2 k) →
      ρ y.1 y.2 ≤ 1 / 4 ∨ 3 / 4 < ρ y.1 y.2 ∨ ∀ p, ∀ x ∈ connectedComponent (y.2.toFun p),
        Γ.correctionAt R₀ D y.1 y.2 k p x = 0
  let S : Set (ℝ × BareMap (range i)) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ.solutions 𝒜 m x.1}
  have hS : IsCompact S := isCompact_of_forall_ultrafilter fun g hg => by
    obtain ⟨t, ht, u, hu, hgu⟩ := (h₃ J₀ Γ (hsmall hε3) m hm).1 g hg
    exact ⟨(t, u), ⟨ht, hu⟩, hgu⟩
  obtain ⟨r, hr, U, hU, hSU, hUr⟩ : ∃ r > 0, ∃ U, IsOpen U ∧ S ⊆ U ∧ ∀ y ∈ U, good r y := by
    refine hS.induction_on (p := fun s => ∃ r > 0, ∃ U, IsOpen U ∧ s ⊆ U ∧ ∀ y ∈ U, good r y)
      ⟨1, one_pos, ∅, isOpen_empty, subset_rfl, fun y hy => hy.elim⟩
      (fun s t hst ⟨r, hr, U, hU, hsU, h⟩ => ⟨r, hr, U, hU, hst.trans hsU, h⟩) ?_ fun x hx => ?_
    · rintro s t ⟨r, hr, U, hU, hsU, h⟩ ⟨r', hr', U', hU', hsU', h'⟩
      refine ⟨min r r', lt_min hr hr', U ∪ U', hU.union hU', union_subset_union hsU hsU',
        fun y hy k B hB hB' => ?_⟩
      exact hy.elim (fun hy => h y hy k B hB (hB'.mono (lt_min hr hr').le (min_le_left _ _)))
        fun hy => h' y hy k B hB (hB'.mono (lt_min hr hr').le (min_le_right _ _))
    · suffices h : ∃ r > 0, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, good r y by
        obtain ⟨r, hr, U, hU, hxU, h⟩ := h
        exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), r, hr, U, hU, subset_rfl, h⟩
      rcases hsol x.1 hx.1 x.2 hx.2 with h | h | ⟨J', hJ', G, hG, hxG, hGq⟩
      · exact ⟨1, one_pos, _, isOpen_lt hρc continuous_const,
          show ρ x.1 x.2 < 1 / 4 by rw [h]; norm_num, fun y hy k B _ _ => .inl (le_of_lt hy)⟩
      · exact ⟨1, one_pos, _, isOpen_lt continuous_const hρc,
          show 3 / 4 < ρ x.1 x.2 by rw [h]; norm_num, fun y hy k B _ _ => .inr (.inl hy)⟩
      · choose! π hπ using hGq
        obtain ⟨r, hr, Z, hZG, hZ, hxZ, h⟩ := h₁ Γ (hsmall hε1) x.1 hx.1 x.2
          ⟨hx.2.1, hm.le.trans hx.2.2.1, hx.2.2.2⟩ J' hJ' G π hG hxG fun q hq k hk p =>
            (hπ q hq k hk).2 p _ mem_connectedComponent
        refine ⟨r, hr, Z, hZ, hxZ, fun y hy k B hB hB' => .inr (.inr fun p z hz => ?_)⟩
        obtain ⟨k', hk', rfl⟩ := h y hy ⟨p⟩ k B (hB.mono hσ hε.le hε1) hB'
        exact Family.correctionAt_eq_zero ((hπ y (hZG hy) k' hk').1 p z hz)
  obtain ⟨η, hη, hηQ⟩ := h₂ Γ (hsmall hε2)
    (fun t u => m ≤ eulerCharacteristic u.carrier → (t, u) ∈ U) fun t ht u hu P => by
      by_cases hum : m ≤ eulerCharacteristic u.carrier
      · filter_upwards [hU (t, u) (hSU ⟨ht, hu.1, hum, hu.2.2⟩) P] with q hq _ _ using hq
      · exact .of_forall fun q hq hq' => absurd (hq'.trans hq) hum
  refine ⟨min r η, lt_min hr hη, fun Γ' h hΓ' hmean hρ0 hcorr t ht u hu hρu k hk p x hx => ?_⟩
  have hB : IsNearCurve σ J 𝒜 n ε t u (Γ'.branch t u k) := ⟨ht, Γ'.comp_self t u k,
    fun p => hΓ' t ht u k p _, hk, hm.le.trans hu.2.1, hu.2.2⟩
  obtain ⟨h5, h6⟩ := h₄ t u _ (hB.mono hσ hε.le hε4)
  have hB' := hmean t ht u h5 h6 k
  have hrη := (lt_min hr hη).le
  rcases hUr (t, u) (hηQ t u _ _ (hB.mono hσ hε.le hε2) (hB'.mono hrη (min_le_right _ _)) hu.2.1) _
    _ hB (hB'.mono hrη (min_le_left _ _)) with h7 | h7 | h7
  · rw [hρ0 t u h7]
  · exact absurd h7 hρu.not_gt
  · exact hcorr t u k (fun p => h7 p _ mem_connectedComponent) p x (h7 p x hx)

end BareCurves
