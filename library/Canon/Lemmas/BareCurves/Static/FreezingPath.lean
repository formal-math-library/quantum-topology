/-
The path of perturbations that freezes finitely many transverse solutions.
-/
import Canon.Lemmas.BareCurves.Freezing.Weights
import Canon.Lemmas.BareCurves.Static.Freezing
import Canon.Lemmas.BareCurves.Static.Regular
import Canon.Lemmas.BareCurves.Static.Weights

/-!
# Transverse solutions become regular

Finitely many transverse solutions of a perturbation without parameters stay isolated along a path
of perturbations, and are regular in the end.

## Main definition

* `BareCurves.Family.atTime`: a path of perturbations at one time.

## Main result

* `BareCurves.exists_freezingPath`: the path.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **A path of perturbations** at the time `t`. -/
def Family.atTime {L : Set X} (Γ : Family (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) L)
    (t : ℝ) : StaticFamily σ J L :=
  Γ.along (f := fun _ _ => t) (fun _ _ _ => tendsto_const_nhds) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} [FiniteDimensional ℝ E] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {O : Set X}

/-- **Finitely many transverse solutions** `u` become regular along a path of perturbations.  On the
way they stay isolated. -/
theorem exists_freezingPath (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Λ : StaticFamily σ J (range i)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hΛ : Λ.IsSmall δ) (hΛO : ∀ t u k p, ∀ x ∉ O, Λ.branch t u k p x = J x)
    {ρ : Unit → BareMap (range i) → ℝ} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ)}
    (hρ : IsMapContinuous (fun _ => σ) (fun _ => J) (range i) ρ) (h : Λ.IsGivenBy O ρ R W D) {r : ℕ}
    {u : Fin r → BareMap (range i)} (hu : ∀ j, IsClean E (u j))
    (hun : ∀ j, IsNearlyHolomorphic σ J (u j)) (hne : ∀ j j', (u j).IsIsomorphic (u j') → j = j')
    (hρu : ∀ j, 2 < ρ () (u j)) (hpos : ∀ j k p, ∀ v ≠ 0,
      0 < σ.toFun ((u j).toFun p) ![v, Λ.branch () (u j) k p ((u j).toFun p) v])
    (hF : ∀ j k, (u j).IsHolomorphic (Λ.branch () (u j) k) →
      ∃ F s, IsFreezing closes O δ Λ D (u j) k F s) :
    ∃ Γ : Family (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) (range i), Γ.IsSmall (2 * δ) ∧
      (∀ t v k p, ∀ x ∉ O, Γ.branch t v k p x = J x) ∧
      (∃ e : Fin Γ.number ≃ Fin Λ.number × Fin 1, ∀ v k,
        Γ.branch 0 v k = Λ.branch () v (e k).1) ∧
      (∀ j t P, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J (u j) P,
        eulerCharacteristic (u j).carrier ≤ eulerCharacteristic q.2.1.carrier →
          (∃ k, q.2.1.IsHolomorphic (Γ.branch q.1 q.2.1 k)) → (u j).IsIsomorphic q.2.1) ∧
      ∀ j, IsRegularNear closes (Γ.atTime 1) (u j) := by
  classical
  obtain ⟨ι, _, x, f, G, hf, hf01, hf1, hG, hG', hGu⟩ := D.exists_weights hw hJ hσ hi hc hu hun hne
  choose b hb k' hx hk' using hGu
  let S (a : ι) : Prop := (u (x a).1).IsHolomorphic (Λ.branch () (u (x a).1) (x a).2)
  have hS (j k) : S (b j k) ↔ (u j).IsHolomorphic (Λ.branch () (u j) k) := by
    have h0 : 0 < ρ () (u j) := by linarith [hρu j]
    have h1 : Λ.branch () (u j) (k' j k) = Λ.branch () (u j) k := funext fun p => by
      rw [h.branch_eq () _ h0, h.branch_eq () _ h0, hk']
    have h2 (y : Fin r × Fin Λ.number) (hy : y = (j, k' j k)) :
        (u y.1).IsHolomorphic (Λ.branch () (u y.1) y.2) ↔
          (u j).IsHolomorphic (Λ.branch () (u j) k) := by
      subst hy
      dsimp only
      rw [h1]
    exact h2 _ (hx j k)
  -- the structures
  have hF' (a : ι) : ∃ (F : ℝ → BareMap (range i) → EndoField E X) (s : ℤˣ),
      IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) (range i) O δ F ∧
        (S a → IsFreezing closes O δ Λ D (u (x a).1) (x a).2 F s) := by
    by_cases ha : S a
    · obtain ⟨F, s, hF⟩ := hF _ _ ha
      exact ⟨F, s, hF.isMapField, fun _ => hF⟩
    · exact ⟨fun _ _ => J, 1, isMapField_const hJ hσ δ, fun h => absurd h ha⟩
  choose F s hF₀ hF₁ using hF'
  have hF₂ (j k) (hk : (u j).IsHolomorphic (Λ.branch () (u j) k)) :
      IsFreezing closes O δ Λ D (u j) k (F (b j k)) (s (b j k)) := by
    have h1 (y : Fin r × Fin Λ.number) (hy : y = (j, k' j k))
        (h2 : IsFreezing closes O δ Λ D (u y.1) y.2 (F (b j k)) (s (b j k))) :
        IsFreezing closes O δ Λ D (u j) k (F (b j k)) (s (b j k)) := by
      subst hy
      exact h2.congr (hk' j k).symm
    exact h1 _ (hx j k) (hF₁ _ ((hS j k).2 hk))
  -- the weights
  let g (v : BareMap (range i)) : ℝ := max 0 (min 1 (ρ () v - 1))
  have hg (v) : g v ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by simp [g]⟩
  let f' (v : BareMap (range i)) (l : Fin Λ.number) (a : ι) : ℝ := if S a then g v * f v l a else 0
  let c (t : ℝ) : ℝ := max 0 (min 1 (2 * t))
  have hc01 (t) : c t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by simp [c]⟩
  let θ (t : ℝ) : ℝ := max 0 (2 * t - 1)
  have hf' : D.IsContinuous fun _ => f' := fun _ v k P => tendsto_pi_nhds.2 fun a => by
    by_cases ha : S a
    · simp only [f', if_pos ha]
      have h1 : Tendsto (fun y => ρ y.1.1 y.1.2.1) (D.near () v k P) (𝓝 (ρ () v)) :=
        (hρ () v P).comp (tendsto_fst.mono_left inf_le_left)
      exact (tendsto_const_nhds.max (tendsto_const_nhds.min (h1.sub_const 1))).mul
        (tendsto_pi_nhds.1 (hf () v k P) a)
    · simp only [f', if_neg ha]
      exact tendsto_const_nhds
  have hf'0 (v) (hv : ρ () v ≤ 1) : f' v = 0 := funext₂ fun l a => by
    have h1 : g v = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hv))
    simp [f', h1]
  have hf'1 (v l a) : 0 ≤ f' v l a ∧ f' v l a ≤ f v l a := by
    simp only [f']
    split_ifs with ha
    · exact ⟨mul_nonneg (hg v).1 (hf01 v l a).1, mul_le_of_le_one_left (hf01 v l a).1 (hg v).2⟩
    · exact ⟨le_rfl, (hf01 v l a).1⟩
  have hsum (t v l) : ∑ a, c t * f' v l a ≤ 1 := (Finset.sum_le_sum fun a _ =>
    (mul_le_of_le_one_left (hf'1 v l a).1 (hc01 t).2).trans (hf'1 v l a).2).trans (hf1 v l)
  let Γ := (constantFamily Λ).blend (fun _ => hJ) (fun _ => hσ)
    (fun _ _ _ ε _ => .of_forall fun _ _ _ => isWithin_self hσ _ _ _) hδ hδ' (fun _ => hΛ ())
    (fun a => (hF₀ a).comp (show Continuous θ by fun_prop)) (h.isWeight hρ hJ hσ hf' hf'0
      (fun v l a => (abs_of_nonneg (hf'1 v l a).1).trans_le ((hf'1 v l a).2.trans (hf01 v l a).2))
      (show Continuous c by fun_prop) fun t => (abs_of_nonneg (hc01 t).1).trans_le (hc01 t).2)
    (fun a t v l => mul_nonneg (hc01 t).1 (hf'1 v l a).1) hsum
  have hΓ (t v) (l : Fin Λ.number) (p y) : Γ.branch t v l p y =
    blended J (Λ.branch () v l p) (fun a => F a (θ t) v) (fun a => c t * f' v l a) y := rfl
  -- near the branches of the solutions
  have h1 {j k v l} (hk : (u j).IsHolomorphic (Λ.branch () (u j) k)) (hl : G v l (b j k))
      (hv : 2 < ρ () v) {t p y} (ht : Λ.branch () v l p y = F (b j k) (θ t) v y ∨ c t = 1) :
      Γ.branch t v l p y = F (b j k) (θ t) v y := by
    have h2 (a) (ha : a ≠ b j k) : c t * f' v l a = 0 := by
      simp [f', (hG v l _ hl).2 a ha]
    refine (hΓ t v l p y).trans (blended_eq hJ hσ hδ hδ' ((hF₀ _).isWithin _ _ _)
      (((hF₀ _).isAlmostComplexStructure _ _).comp_self _) (ht.imp_right fun ht => ?_) fun a => ?_)
    · have h3 : g v = 1 := by
        simp only [g]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [Fintype.sum_eq_single _ h2, ht, one_mul]
      simp only [f', if_pos ((hS j k).2 hk)]
      rw [h3, (hG v l _ hl).1, one_mul]
    · exact (eq_or_ne a (b j k)).imp (fun ha => by rw [ha]) (h2 a)
  have h2 {j k v l} (hk : ¬ (u j).IsHolomorphic (Λ.branch () (u j) k)) (hl : G v l (b j k)) {t p} :
      Γ.branch t v l p = Λ.branch () v l p := funext fun y => by
    refine (hΓ t v l p y).trans (blended_eq hJ hσ hδ hδ' (hΛ () v l p y) (Λ.comp_self () v l p y)
      (.inl rfl) fun a => .inr ?_)
    obtain rfl | ha := eq_or_ne a (b j k)
    · simp [f', mt (hS j k).1 hk]
    · simp [f', (hG v l _ hl).2 a ha]
  refine ⟨Γ, Family.isSmall_blend _ _ _ _ _ _ _ _ _ _ _, fun t v l p y hy => ?_,
    ⟨(Equiv.prodUnique _ _).symm, fun v l => funext₂ fun p y => ?_⟩, fun j t P => ?_, fun j => ?_⟩
  · exact (hΓ t v l p y).trans (blended_eq hJ hσ hδ hδ' (isWithin_self hσ _ _ _) (hJ.comp_self y)
      (.inl (hΛO () v l p y hy)) fun a => .inl ((hF₀ a).eq_of_notMem _ _ y hy))
  · exact (hΓ 0 v l p y).trans (blended_eq hJ hσ hδ hδ' (hΛ () v l p y) (Λ.comp_self () v l p y)
      (.inl rfl) fun a => .inr (by simp [c]))
  · refine eventually_isIsomorphic_of_isFreezing (hF₂ j) (fun k hk P =>
      h.eventually_not_isHolomorphic hρ hJ hσ hi (by linarith [hρu j]) (hpos j) hk P)
      (B := fun t v l => Γ.branch t v l) (θ := θ) (show Continuous θ by fun_prop).continuousAt
      fun k => ?_
    have h3 := (tendsto_snd (f := 𝓝 t)).eventually (hG' (u j) k (b j k) (hb j k) P)
    by_cases hk : (u j).IsHolomorphic (Λ.branch () (u j) k)
    · filter_upwards [h3, tendsto_snd.eventually ((tendsto_fst.mono_left inf_le_left).eventually
        ((hρ () (u j) P).eventually (lt_mem_nhds (hρu j)))),
        tendsto_snd.eventually ((hF₂ j k hk).branch_eq P)] with y h3 h4 h5 hχ
      refine ⟨fun _ p => h1 hk h3 h4 ?_, fun h => absurd hk h⟩
      obtain h6 | h6 := le_total (2 * y.1) 1
      · rw [show θ y.1 = 0 from max_eq_left (by linarith)]
        exact .inl (h5 hχ p)
      · exact .inr ((max_eq_right (le_min zero_le_one (by linarith))).trans (min_eq_left h6))
    · filter_upwards [h3] with y h3 _
      exact ⟨fun h => absurd h hk, fun _ p => congrFun (h2 hk h3) _⟩
  · have hc1 : c 1 = 1 := by norm_num [c]
    have hθ1 : θ 1 = 1 := by norm_num [θ]
    have hk {k} (hk : (u j).IsHolomorphic ((Γ.atTime 1).branch () (u j) k)) :
        (u j).IsHolomorphic (Λ.branch () (u j) k) := by
      by_contra h3
      refine h3 ?_
      rwa [show (Γ.atTime 1).branch () (u j) k = Λ.branch () (u j) k from
        funext fun p => h2 h3 (hb j k)] at hk
    choose K hK hKi hKF using fun k => (hF₀ (b j k)).exists_support
    refine isRegularNear_of_branch_eq (G := {q | 2 < ρ () q.2 ∧
      ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, G q.2 (π k) (b j k)}) ?_
      ⟨hρu j, .refl _, hb j⟩ (J' := fun k => F (b j k) 1 (u j)) (s := fun k => s (b j k))
      (isClosed_iUnion_of_finite hK) (disjoint_iUnion_left.2 hKi) (fun k hk' => ?_) fun q hq => ?_
    · rintro ⟨⟨⟩, v⟩ ⟨hv, π, hπ⟩ P
      filter_upwards [(hρ () v P).eventually (lt_mem_nhds hv),
        Labels.eventually_exists_perm (D := D) (R := fun l y => G y.1.2.1 y.2 (b j (π.symm l)))
          fun l => hG' v l _ (by simpa using hπ (π.symm l)) P] with q hq ⟨π', hπ'⟩
      exact ⟨hq, π.trans π', fun k => by simpa using hπ' (π k)⟩
    · exact ⟨fun y hy => hKF k 1 (u j) y fun h => hy (mem_iUnion.2 ⟨k, h⟩),
        (hF₂ j k (hk hk')).isTamed, (hF₂ j k (hk hk')).hasSignFor⟩
    · obtain ⟨hq, π, hπ⟩ := hq
      refine ⟨π, fun k hk' p => funext fun y => (h1 (hk hk') (hπ k) hq (.inr hc1)).trans ?_⟩
      rw [hθ1, (hF₂ j k (hk hk')).one_eq]

end BareCurves
