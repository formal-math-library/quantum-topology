/-
The first step of the proof that paths of perturbations become generic.
-/
import Canon.Lemmas.BareCurves.Exact.NearFamily
import Canon.Lemmas.BareCurves.FiniteSolutions
import Canon.Lemmas.BareCurves.PathLevel.EndLabels
import Canon.Lemmas.BareCurves.PathLevel.EndMarks
import Canon.Lemmas.BareCurves.PathLevel.MixedChange
import Canon.Lemmas.BareCurves.PathLevel.Room

/-!
# The first stage of a path

## Main result

* `BareCurves.IsTamedFamily.exists_forall_exists_isStage`: labels at regular ends of a path.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [T2Space X]
  [SecondCountableTopology X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The first stage.**  Labels give the structures near the solutions at regular ends of a
path. -/
theorem IsTamedFamily.exists_forall_exists_isStage (h : IsTamedFamily w σ J J i)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i →
      (∀ t₀ ∈ ({0, 1} : Set ℝ), J₀ t₀ = J t₀) → ∀ (Γ : Family σ J J₀ (range i)) (O C : Set X),
      IsRoom σ J (range i) 𝒜 n O ε₀ → IsCompact C → C ⊆ O →
      (∀ t u k p, ∀ x ∉ C, Γ.branch t u k p x = J₀ t x) → ∀ δ > 0, δ ≤ ε →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x)) →
      (∀ t₀ ∈ ({0, 1} : Set ℝ), ∃ (Λ : StaticFamily (σ t₀) (J t₀) (range i)) (d : ℝ), 0 < d ∧
        Λ.IsSmall δ ∧ IsRegularFor closes 𝒜 n Λ ∧ HasEnd Γ t₀ Λ d ∧
          ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J t₀ x) →
      ∀ m, (∀ t ∈ Icc (0 : ℝ) 1, Γ.solutions 𝒜 m t = ∅) →
      ∃ (N : ℕ) (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
        Γ.IsNear R D δ ∧ IsStage closes O 𝒜 n K Γ R D m := by
  have := ChartedSpace.locallyConnectedSpace E X
  have hJ := h.isSmoothFamily
  have hJa (t) := (hJ t).isAlmostComplexStructure
  have hσ := h.isTamed
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isMarkedBy (n := n) h.isSmoothEmbedding hJ hσ
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le (n := n) hJ hσ h.isContinuousFamily hK hε₀ hA
  have h₃ (t₀) (ht₀ : t₀ ∈ ({0, 1} : Set ℝ)) := exists_forall_eventually_isIsomorphic
    (closes := closes) (hJa t₀) (hσ t₀) (h.isLagrangianEmbedding t₀) h.isClosed_range hK hε₀
      (hA t₀ (by rcases ht₀ with rfl | rfl <;> simp))
  choose! ε₃ hε₃ h₃ using h₃
  obtain ⟨ε, hε, hε1, hε2, hε3, hε0, hε4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧
      (∀ t₀ ∈ ({0, 1} : Set ℝ), ε ≤ ε₃ t₀) ∧ 20 * ε ≤ ε₀ ∧ ε ≤ 1 / 2000 := by
    have h0 := hε₃ 0 (by simp)
    have h1 := hε₃ 1 (by simp)
    refine ⟨min ε₁ (min ε₂ (min (min (ε₃ 0) (ε₃ 1)) (min (ε₀ / 20) (1 / 2000)))), by positivity,
      by simp, by simp, ?_, ?_, by simp⟩
    · rintro _ (rfl | rfl) <;> simp
    · have : min ε₁ (min ε₂ (min (min (ε₃ 0) (ε₃ 1)) (min (ε₀ / 20) (1 / 2000)))) ≤ ε₀ / 20 := by
        simp
      linarith
  refine ⟨ε, hε, fun J₀ h₀ hJ₀ Γ O C hO hC hCO hΓC δ hδ hδε hJδ hΓδ hend m hm => ?_⟩
  have hend' (t₀) (ht₀ : t₀ ∈ ({0, 1} : Set ℝ)) : t₀ ∈ Icc (0 : ℝ) 1 := by
    rcases ht₀ with rfl | rfl <;> simp
  -- the ends
  have key (t) (ht : t ∈ ({0, 1} : Set ℝ)) (u) (hu : u ∈ Γ.solutions 𝒜 n t) :
      (∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.1 = t → q.2.IsIsomorphic u) ∧ IsClean E u ∧
        ∃ w, HasWeight closes Γ t u w ∧
        ∃ ξ : Fin Γ.number → EndoField E X, IsWindowed (range i) O ξ (fun _ => univ) ∧
          (∀ᶠ s in 𝓝 t, ∀ k x, IsWithin (σ s) (J s) δ x (ξ k x) 0) ∧
          (∀ k k', (∀ p, ∀ x ∈ connectedComponent (u.toFun p),
            movedField ξ (J₀ t) (Pi.single k 1) x = movedField ξ (J₀ t) (Pi.single k' 1) x) →
              ∀ p, ∀ x ∈ connectedComponent (u.toFun p), ξ k x = ξ k' x) ∧
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            u.IsHolomorphic fun _ => movedField ξ (J₀ t) (Pi.single k 1)) ∧
          ∃ G, IsOpen[mapTopology σ J (range i)] G ∧ (t, u) ∈ G ∧ ∀ q ∈ G,
            ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, u.IsHolomorphic (Γ.branch t u k) → ∀ p,
              ∀ x ∈ connectedComponent (q.2.toFun p),
                Γ.branch q.1 q.2 (π k) p x = movedField ξ (J₀ q.1) (Pi.single k 1) x := by
    obtain ⟨Λ, d, hd, hΛ, hreg, hΓΛ, hΛC⟩ := hend t ht
    obtain ⟨c, hc, hb, -⟩ := hΓΛ.exists_branch_eq (hJa t) (hσ t) (hJ₀ t ht) hd.le hδ.le
      (by linarith) hΛ
    have hs : Γ.solutions 𝒜 n t = Λ.solutions 𝒜 n () := Family.solutions_eq hc hb 𝒜 n
    obtain ⟨hu', w, hw⟩ := hreg u (hs ▸ hu)
    obtain ⟨hw', h4⟩ := hΓΛ.exists_isWindowed (hJa t) (hσ t) (hJ₀ t ht) h₀.isSmoothFamily' hd hδ.le
      (by linarith) hΛ hO.disjoint hC hCO hΛC hw
    refine ⟨?_, hu', w, hw', h4⟩
    have h5 := h₃ t ht Λ (fun t' u k p x => isWithin_mono (hσ t) hδ.le (hδε.trans (hε3 t ht))
      (hΛ t' u k p x)) u (hs ▸ hu) hu' ⟨w, hw⟩
    have h6 := ((h₂ J₀ Γ (fun t ht u k p x => isWithin_mono (hσ t) hδ.le (hδε.trans hε2)
      (hΓδ t ht u k p x)) t (hend' t ht) u).trans (nearbyAt_le t u)) (tendsto_snd.eventually h5)
    have h7 : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.2 ∈ Γ.solutions 𝒜 n q.1 := by
      rw [near]
      exact mem_inf_of_right (mem_principal_self _)
    filter_upwards [h6, h7] with q h6 h7 hq
    exact h6 (by rwa [hq, hs] at h7)
  obtain ⟨N, R, D, hR, hD, hDp, hDB, hDδ, hmark⟩ := h₁ J₀ Γ h₀.isSmoothFamily'
    (fun t ht u k p x => isWithin_mono (hσ t) hδ.le (hδε.trans hε1) (hΓδ t ht u k p x)) O δ hδ
    fun t ht u hu => by
      obtain ⟨h4, -, -, -, h5⟩ := key t ht u hu
      exact ⟨h4, h5⟩
  refine ⟨N, R, D, ⟨hR.isTemplate, hD, h₀.isSmoothFamily', hJδ, hΓδ, hDδ⟩,
    { isWindowed := hR
      label_eq := hDp
      exists_bound := hDB
      exists_support := ⟨C, hC, hCO, hΓC⟩
      isClean := fun t ht u hu => ?_
      isFixed := fun t ht u hu => by simp [hm t ht] at hu
      finite := finite_empty.subset fun t ⟨ht, u, hu, _⟩ => by simp [hm t ht] at hu
      exists_isGivenBy := fun m' hm' => ?_ }⟩
  · obtain ⟨-, hu', w, hw, -⟩ := key t ht u hu
    obtain ⟨J', s, ⟨-, G, huG, -, hG⟩, -, hs, -⟩ := hw
    obtain ⟨c, hc, hcδ, hcD⟩ := hmark t ht u hu
    obtain ⟨π, hπ⟩ := hG _ huG
    -- each branch that `u` solves has a sign
    have h4 (l) (hl : u.IsHolomorphic (Γ.branch t u l)) : ∃ k, u.IsHolomorphic (Γ.branch t u k) ∧
        π k = l := by
      have h5 : MapsTo π {k | u.IsHolomorphic (Γ.branch t u k)}
          {k | u.IsHolomorphic (Γ.branch t u k)} := fun k hk =>
        (isHolomorphic_congr fun p => hπ k hk p _ mem_connectedComponent).2
          (hs k hk).isHolomorphic
      have h6 := ((toFinite _).injOn_iff_bijOn_of_mapsTo h5).1 π.injective.injOn
      exact h6.surjOn hl
    obtain ⟨G', -, huG', hG'⟩ := id hcD
    obtain ⟨π', hπ'⟩ := hG' _ huG'
    have h5 (k) : IsAlmostComplexStructure (movedField R (J₀ t) (c k)) :=
      (hR.isTemplate.isSmoothFamily_movedField (h₀.isSmoothFamily' t) fun x =>
        isUnit_one_add_of_isWithin (hσ t) hδ.le (by linarith) (hcδ k x)).isAlmostComplexStructure
    refine ⟨hu', hu'.2.2.1, N, R, fun k _ => c k, hR, fun k => contDiff_const, hcD.isPathNear,
      fun k hk => ⟨h5 k, hO.isTamed (hend' t ht) (h5 k) (h₀.isTamed' t) (fun x => ?_) fun x hx =>
        movedField_eq fun j => .inr ?_, ?_, .inl hu'⟩⟩
    · exact isWithin_mono (hσ t) (by positivity) (by linarith)
        (isWithin_conjugateStructure_conjugateStructure (hJa t) (hσ t)
          ((h₀.isSmoothFamily' t).isAlmostComplexStructure.comp_self x) hδ.le (by linarith)
          (hJδ t (hend' t ht) x) (hcδ k x) (hcδ k x) (isWithin_self (hσ t) 0 x _)).1
    · obtain ⟨C', -, hC'O, hC'⟩ := hR.exists_support j
      exact hC' x fun h => hx (hC'O h).2
    · obtain ⟨k', hk', h5⟩ := h4 (π' k) ((isHolomorphic_congr fun p =>
        (hπ' k hk p _ mem_connectedComponent).1).2 (hc k hk))
      refine ⟨_, (hs k' hk').congr ?_⟩
      filter_upwards [(isOpen_iUnion fun p => isOpen_connectedComponent).mem_nhdsSet.2
        (range_subset_iff.2 fun p : u.carrier => mem_iUnion.2 ⟨p, mem_connectedComponent⟩)]
        with x hx
      obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      exact (hπ' k hk p x hp).1.symm.trans (h5 ▸ hπ k' hk' p x hp)
  · refine ⟨fun _ _ => 0, 0, Fin.elim0, Fin.elim0, ⟨fun _ _ _ _ => 0, fun _ _ _ => contMDiff_const,
      fun t u P O _ _ ε hε => .of_forall fun q => ⟨1, fun k p _ =>
        (norm_of_subsingleton _).trans_le hε.le⟩⟩,
      fun _ _ _ => tendsto_const_nhds, ⟨⟨⟨fun j => j.elim0, ∅, isCompact_empty, empty_disjoint _,
        fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩, ⟨1, one_pos, fun t u k p c _ =>
          ⟨(norm_of_subsingleton c).trans_le (by simp), by simp⟩⟩, fun t u h =>
            (lt_irrefl _ h).elim⟩, fun _ _ _ _ _ _ => rfl, fun t ht u hu => by simp [hm t ht] at hu⟩

end BareCurves
