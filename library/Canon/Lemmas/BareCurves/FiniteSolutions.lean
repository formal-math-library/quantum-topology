/-
Small regular perturbations have finitely many solutions.
-/
import Canon.Lemmas.BareCurves.NearlyHolomorphic
import Canon.Lemmas.BareCurves.RegularCurves
import Canon.Lemmas.BareCurves.TameExtension
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.SignLocal

/-!
# Small regular perturbations have finitely many solutions

The solutions of a small perturbation are compact, and near a regular solution all solutions are
isomorphic to it.

## Main definition

* `BareCurves.constantFamily`: a perturbation without parameters, at all times.

## Main results

* `BareCurves.exists_forall_exists_le_nearby`: the solutions are compact.
* `BareCurves.exists_forall_eventually_isIsomorphic`: the solutions near a regular one.
* `BareCurves.exists_forall_isListFor`: the list of all solutions.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Constant

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {L : Set X}

/-- A perturbation without parameters at all times. -/
def constantFamily (Λ : StaticFamily σ J L) :
    Family (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch _ := Λ.branch ()
  comp_self _ := Λ.comp_self ()
  contMDiff _ := Λ.contMDiff ()
  exists_support := by
    obtain ⟨K, h1, h2, h3⟩ := Λ.exists_support
    exact ⟨K, h1, h2, fun _ => h3 ()⟩
  continuity t u P O hO hP K hK ε hε := by
    have h : Tendsto (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => ((), q.2))
        (𝓝 t ×ˢ nearly σ J u P) (𝓝 () ×ˢ nearly σ J u P) :=
      Tendsto.prodMk tendsto_const_nhds tendsto_snd
    exact h.eventually (Λ.continuity () u P O hO hP K hK ε hε)

/-- A constant family of symplectic forms is continuous. -/
theorem isContinuousFamily_of_isTamed (hσ : σ.IsTamed J) :
    IsContinuousFamily (fun _ : ℝ => σ) fun _ => J := fun t K _ ε hε =>
  .of_forall fun s x _ v w => by
    rw [sub_self, abs_zero]
    exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
      (apply_nonneg_of_isTamed σ hσ x w))

/-- If the structures do not move, maps near `u` at some time are near `u`. -/
theorem tendsto_snd_nearbyAt (t : ℝ) (u : BareMap L) :
    Tendsto Prod.snd (nearbyAt (fun _ => σ) (fun _ => J) t u) (nearby σ J u) :=
  tendsto_iSup.2 fun P => tendsto_map'_iff.2 ((tendsto_map.comp tendsto_snd).mono_right
    (le_iSup (fun P => (nearly σ J u P).map Sigma.fst) P))

end Constant

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
  (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
  (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀)

include hJ hσ hi hc hK hε₀ hA

include hw in
omit [T2Space X] [SecondCountableTopology X] in
/-- **The solutions of a small perturbation are compact.** -/
theorem exists_forall_exists_le_nearby : ∃ ε > 0,
    ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
      ∀ l : Ultrafilter (BareMap (range i)), Λ.solutions 𝒜 n () ∈ l →
        ∃ u ∈ Λ.solutions 𝒜 n (), ↑l ≤ nearby σ J u := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isCompactPath hw (isSmoothFamily_const hJ) (fun _ => hσ)
    (isContinuousFamily_of_isTamed hσ) (fun _ => hi) hc hK hε₀ fun _ _ => hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le (L := range i) (isSmoothFamily_const hJ)
    (fun _ => hσ) (isContinuousFamily_of_isTamed hσ) hK hε₀ fun _ _ => hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun Λ hΛ l hl => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hsmall {r : ℝ} (h : min ε₁ ε₂ ≤ r) (u k p x) :
      IsWithin σ J r x (Λ.branch () u k p x) (J x) :=
    isWithin_mono hσ (lt_min hε₁ hε₂).le h (hΛ () u k p x)
  obtain ⟨u, hu, hlu⟩ := h₁ (fun _ => J) (constantFamily Λ) (fun _ _ => hsmall (min_le_left _ _))
    0 h0 (l.map fun v => (0, v)) (tendsto_map'_iff.2 (tendsto_const_nhdsWithin h0))
      (eventually_map.2 hl)
  exact ⟨u, hu, tendsto_map'_iff.1 (((tendsto_snd_nearbyAt 0 u).mono_left (h₂ (fun _ => J)
    (constantFamily Λ) (fun _ _ => hsmall (min_le_right _ _)) 0 h0 u)).mono_left hlu)⟩

/-- **Near a regular solution** all solutions of a small perturbation are isomorphic to it. -/
theorem exists_forall_eventually_isIsomorphic :
    ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε → ∀ u ∈ Λ.solutions 𝒜 n (),
      IsClean E u → (∃ x, HasWeight closes Λ () u x) →
        ∀ᶠ v in nearby σ J u, v ∈ Λ.solutions 𝒜 n () → v.IsIsomorphic u := by
  have hJ' := isSmoothFamily_const (P := ℝ) hJ
  have hσ' := isContinuousFamily_of_isTamed hσ
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_symm hJ' (fun _ => hσ) hσ' (fun _ => hi) hK hε₀
    fun _ _ => hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_near_le hJ' (fun _ => hσ) hσ' hK hε₀ fun _ _ => hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_isTamed_of_isWithin hJ hσ hK
  obtain ⟨ε, hε, hε0, hε2, hε3, hε4⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min (min ε₀ ε₂) (min ε₃ ε₄), by positivity, by simp⟩
  refine ⟨ε, hε, fun Λ hΛ u hu hclean ⟨_, J', s, hB, _, hs, _⟩ => ?_⟩
  obtain ⟨hJ', O, huO, hO, hfr⟩ := isFrozenNear_iff.1 hB
  set R := Λ.solutions 𝒜 n ()
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hsmall {r : ℝ} (h : ε ≤ r) (u k p x) :
      IsWithin σ J r x (Λ.branch () u k p x) (J x) := isWithin_mono hσ hε.le h (hΛ () u k p x)
  have hnear := h₃ (fun _ => J) (constantFamily Λ) (fun _ _ => hsmall hε3) 0 h0 u
  have hfr' : ∀ᶠ q in near (fun _ => R) 0 u, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k,
      u.IsHolomorphic (Λ.branch () u k) →
        ∀ p, Λ.branch () q.2 (π k) p (q.2.toFun p) = J' k () (q.2.toFun p) := by
    have hOu : O ∈ nearby σ J u := mem_iSup.2 fun P => mem_map.2 (hO u huO P)
    exact (((tendsto_snd_nearbyAt 0 u).mono_left hnear).eventually hOu).mono fun q hq =>
      (hfr _ hq).imp fun π h k hk p => h k hk p _ mem_connectedComponent
  obtain ⟨π₀, hπ₀⟩ := pure_le_near (S := fun _ => R) h0 hu hfr'
  have hex (k) (hk : u.IsHolomorphic (Λ.branch () u k)) := h₄ (J' k ()) (hJ' k hk) (range u.toFun)
    (range_subset_iff.2 (hA u (Λ.branch () u k) (fun p => hsmall hε0 _ _ _ _) hk
      hu.2.1 hu.2.2).1) (isCompact_range u.continuous_toFun).isClosed (by
        rintro _ ⟨p, rfl⟩
        rw [← hπ₀ k hk p]
        exact hsmall hε4 _ _ _ _)
  choose! J₂ hJ₂ hσ₂ h₅ using hex
  have hs₂ (k) (hk : u.IsHolomorphic (Λ.branch () u k)) := (hs k hk).congr (h₅ k hk)
  have hnb := h₂ (fun _ => J) (constantFamily Λ) (fun _ _ => hsmall hε2) 0 h0 u hu
    (fun k _ => J₂ k) fun k hk => ⟨isSmoothFamily_const (hJ₂ k hk) 0, hσ₂ k hk, hclean.1,
      fun p => by
        have h6 := (hs₂ k hk).1 p (EuclideanSpace.single 1 1)
        rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by
          ext j
          fin_cases j <;> simp [turn]] at h6⟩
  have h6 : ∀ᶠ q in around (0 : ℝ) u, ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      (∀ y, J₂ k (q.2.toFun y) = J' k () (q.2.toFun y)) ∧
        (q.2.IsHolomorphic (fun _ => J₂ k) → q.2.IsIsomorphic u) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : u.IsHolomorphic (Λ.branch () u k)
    · have h7 := eventually_forall_around (t := 0) (R := fun q => J₂ k q.2 = J' k () q.2)
        fun p => (continuous_snd.tendsto (0, u.toFun p)).eventually
          (eventually_nhdsSet_iff_forall.1 (h₅ k hk) _ (mem_range_self p))
      have h8 : ∀ᶠ q in around (0 : ℝ) u, q.2.IsHolomorphic (fun _ => J₂ k) →
          q.2.IsIsomorphic u := mem_iSup.2 fun P => mem_map.2 (tendsto_snd.eventually
        (eventually_isIsomorphic hi hc (hJ₂ k hk) (hσ₂ k hk) hclean (hs₂ k hk) P))
      filter_upwards [h7, h8] with q h7 h8 _ using ⟨h7, h8⟩
    · exact .of_forall fun q h => absurd h hk
  have h7 : near (fun _ => R) 0 u ≤ around (0 : ℝ) u :=
    hnear.trans (nearbyAt_eq (σ := fun _ => σ) (J := fun _ => J) (0 : ℝ) u ▸ inf_le_left)
  have h8 : ∀ᶠ q in near (fun _ => R) 0 u, q.2.IsIsomorphic u := by
    filter_upwards [hfr', hnb, h7 h6, mem_inf_of_right (mem_principal_self _)]
      with q ⟨π, hπ⟩ hq h8 ⟨⟨j, hj⟩, _⟩
    have h9 : u.IsHolomorphic (Λ.branch () u (π.symm j)) :=
      hq π (fun k hk p => (hπ k hk p).trans ((h8 k hk).1 p).symm) j hj
    refine (h8 _ h9).2 ((isHolomorphic_congr fun p => ?_).1 hj)
    rw [(h8 _ h9).1, ← hπ _ h9, π.apply_symm_apply]
  have h9 : Tendsto (fun v => ((0 : ℝ), v)) (nearby σ J u ⊓ 𝓟 R) (near (fun _ => R) 0 u) := by
    refine tendsto_inf.2 ⟨(tendsto_iSup.2 fun P => tendsto_map'_iff.2 ?_).mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right (mem_principal_self _))⟩
    exact (tendsto_map.comp ((tendsto_const_nhdsWithin h0).prodMk
      (tendsto_id'.2 inf_le_left))).mono_right (le_iSup (fun P : Finset u.carrier =>
        (𝓝[Icc 0 1] (0 : ℝ) ×ˢ u.exactApproach P).map
          fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier => (q.1, q.2.1)) P)
  exact eventually_inf_principal.1 (h9.eventually h8)

include hw in
/-- **A small regular perturbation has finitely many solutions.** -/
theorem exists_forall_isListFor :
    ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε → IsRegularFor closes 𝒜 n Λ →
      ∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListFor (Λ.solutions 𝒜 n ()) u := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_le_nearby hw hJ hσ hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_eventually_isIsomorphic (closes := closes) hJ hσ hi hc hK
    hε₀ hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun Λ hΛ hr => exists_isListFor ?_⟩
  have hsmall {r : ℝ} (h : min ε₁ ε₂ ≤ r) : Λ.IsSmall r := fun t u k p x =>
    isWithin_mono hσ (lt_min hε₁ hε₂).le h (hΛ t u k p x)
  set R := Λ.solutions 𝒜 n ()
  by_contra hfin
  have h6 : (cofinite ⊓ 𝓟 (Quotient.mk (isomorphism _) '' R)).NeBot :=
    Set.Infinite.cofinite_inf_principal_neBot hfin
  have h7 := comap_inf_principal_neBot_of_image_mem h6 (mem_inf_of_right (mem_principal_self _))
  have hl := Ultrafilter.of_le (comap (Quotient.mk (isomorphism _))
    (cofinite ⊓ 𝓟 (Quotient.mk (isomorphism _) '' R)) ⊓ 𝓟 R)
  set l := Ultrafilter.of (comap (Quotient.mk (isomorphism _))
    (cofinite ⊓ 𝓟 (Quotient.mk (isomorphism _) '' R)) ⊓ 𝓟 R)
  have hlR : R ∈ l := hl (mem_inf_of_right (mem_principal_self _))
  obtain ⟨u, hu, hlu⟩ := h₁ Λ (hsmall (min_le_left _ _)) l hlR
  have h8 : {v | Quotient.mk (isomorphism _) v ≠ Quotient.mk _ u} ∈ l := hl (mem_inf_of_left
    (preimage_mem_comap (mem_inf_of_left (finite_singleton _).compl_mem_cofinite)))
  obtain ⟨v, hvR, hv, hv'⟩ := l.nonempty_of_mem (inter_mem hlR (inter_mem
    (hlu (h₂ Λ (hsmall (min_le_right _ _)) u hu (hr u hu).1 (hr u hu).2)) h8))
  exact hv' (Quotient.sound (hv hvR))

end BareCurves
