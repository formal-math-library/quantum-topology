/-
Lemmas only: templates for the solutions at the end of a path.
-/
import Canon.Lemmas.BareCurves.NearComponents
import Canon.Lemmas.BareCurves.PathLevel.BasePath
import Canon.Lemmas.BareCurves.PathLevel.Repeated
import Canon.Lemmas.BareCurves.UniqueWeight

/-!
# Templates at the end of a path

Near a regular solution of a perturbation the branches that it solves are almost complex structures
of the target.  Their coefficients are templates, which give the branches of a path with this
perturbation as an end.

## Main result

* `BareCurves.HasEnd.exists_isWindowed`: the templates.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The structure, moved by one template. -/
theorem movedField_single {N : ℕ} (R : Fin N → EndoField E X) (J' : EndoField E X) (k : Fin N)
    (x : X) : movedField R J' (Pi.single k 1) x =
      conjugateStructure (structureAt J' x) (structureAt (R k) x) := by
  rw [movedField]
  congr 1
  simp [Pi.single_apply]

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- At the end itself the branches are those of the given perturbation. -/
theorem HasEnd.exists_branch_eq {L : Set X} {Γ : Family σ J J₀ L} {t₀ d δ : ℝ}
    {Λ : StaticFamily (σ t₀) (J t₀) L} (h : HasEnd Γ t₀ Λ d)
    (hJ : IsAlmostComplexStructure (J t₀)) (hσ : (σ t₀).IsTamed (J t₀)) (hJ₀ : J₀ t₀ = J t₀)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20) (hΛ : Λ.IsSmall δ) :
    ∃ c : Fin Γ.number → Fin Λ.number, IsRepeated c ∧
      (∀ u k, Γ.branch t₀ u k = Λ.branch () u (c k)) ∧ ∀ t, |t - t₀| ≤ d → ∀ u k p,
        Γ.branch t u k p = carriedField (J₀ t) (J t₀) (Λ.branch () u (c k) p) 1 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun u k => funext₂ fun p x => ?_, fun t ht => (h t ht).2⟩
  rw [(h t₀ (by simpa)).2 u k p, hJ₀]
  exact carriedField_self hJ hσ hδ hδ' (hΛ () u _ p x) (Λ.comp_self () u _ p x)

/-- The coefficients of almost complex structures near `J` are smooth. -/
theorem isSmoothEndoAt_coefficient {σ : SymplecticForm 𝓘(ℝ, E) X} {J B : EndoField E X} {δ : ℝ}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hB : IsAlmostComplexStructure B) {x : X} (hBx : IsWithin σ J δ x (B x) (J x)) :
    IsSmoothEndoAt (fun x => coefficient (E := E) (J x) (B x)) x :=
  (contMDiffAt_coefficient (I := 𝓘(ℝ, ℝ)) (A := fun _ => J) (B := fun _ => B) (q := ((0 : ℝ), x))
    ((hJ.contMDiff x).comp ((0 : ℝ), x) contMDiffAt_snd)
    ((hB.contMDiff x).comp ((0 : ℝ), x) contMDiffAt_snd)
    (isUnit_structureAt_add_of_isWithin hJ hσ hδ hδ' hBx)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

open Classical in
/-- **Templates at the end of a path.**  Near a regular solution at the end the branches that it
solves are the structures `J₀ t`, each moved by one template. -/
theorem HasEnd.exists_isWindowed {Γ : Family σ J J₀ (range i)} {t₀ d δ : ℝ}
    {Λ : StaticFamily (σ t₀) (J t₀) (range i)} (h : HasEnd Γ t₀ Λ d)
    (hJ : IsAlmostComplexStructure (J t₀)) (hσ : (σ t₀).IsTamed (J t₀)) (hJ₀ : J₀ t₀ = J t₀)
    (hJ₀' : ∀ t, IsSmoothFamily J₀ t) (hd : 0 < d) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20)
    (hΛ : Λ.IsSmall δ) {O C : Set X} (hO : Disjoint O (range i)) (hC : IsCompact C) (hCO : C ⊆ O)
    (hΛC : ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J t₀ x) {u : BareMap (range i)} {w : ℚ}
    (hu : HasWeight closes Λ () u w) :
    HasWeight closes Γ t₀ u w ∧
    ∃ ξ : Fin Γ.number → EndoField E X, IsWindowed (range i) O ξ (fun _ => univ) ∧
      (∀ᶠ s in 𝓝 t₀, ∀ k x, IsWithin (σ s) (J s) δ x (ξ k x) 0) ∧
      (∀ k k', (∀ p, ∀ x ∈ connectedComponent (u.toFun p),
        movedField ξ (J₀ t₀) (Pi.single k 1) x = movedField ξ (J₀ t₀) (Pi.single k' 1) x) →
          ∀ p, ∀ x ∈ connectedComponent (u.toFun p), ξ k x = ξ k' x) ∧
      (∀ k, u.IsHolomorphic (Γ.branch t₀ u k) →
        u.IsHolomorphic fun _ => movedField ξ (J₀ t₀) (Pi.single k 1)) ∧
      ∃ G, IsOpen[mapTopology σ J (range i)] G ∧ (t₀, u) ∈ G ∧ ∀ q ∈ G,
        ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, u.IsHolomorphic (Γ.branch t₀ u k) → ∀ p,
          ∀ x ∈ connectedComponent (q.2.toFun p),
            Γ.branch q.1 q.2 (π k) p x = movedField ξ (J₀ q.1) (Pi.single k 1) x := by
  have := ChartedSpace.locallyConnectedSpace E X
  obtain ⟨c, hc, hb₀, hb⟩ := h.exists_branch_eq hJ hσ hJ₀ hd.le hδ hδ' hΛ
  obtain ⟨_, _, h⟩ := h
  obtain ⟨J', s, ⟨hJ', G, huG, hG, hGq⟩, ⟨l₀, hl₀⟩, hs, rfl⟩ := hu
  -- the components of the target that `u` meets
  let A : Set X := ⋃ p, connectedComponent (u.toFun p)
  have hA : IsClopen A := isClopen_iUnion_connectedComponent u.toFun
  -- the structures that `u` solves
  let B (l : Fin Λ.number) : EndoField E X :=
    if u.IsHolomorphic (Λ.branch () u l) then A.piecewise (J' l ()) (J t₀) else J t₀
  have hB (l) : IsAlmostComplexStructure (B l) := by
    by_cases hl : u.IsHolomorphic (Λ.branch () u l)
    · simp only [B, if_pos hl]
      exact isAlmostComplexStructure_piecewise hA (hJ' l hl).self_of_nhds hJ
    · simp only [B, if_neg hl]
      exact hJ
  obtain ⟨π₀, hπ₀⟩ := hGq ((), u) huG
  have hBx (l x) : B l x = J t₀ x ∨ ∃ k p, B l x = Λ.branch () u k p x := by
    by_cases hl : u.IsHolomorphic (Λ.branch () u l)
    · simp only [B, if_pos hl]
      by_cases hx : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hx]
        obtain ⟨p, hp⟩ := mem_iUnion.1 hx
        exact .inr ⟨_, p, (hπ₀ l hl p x hp).symm⟩
      · exact .inl (piecewise_eq_of_notMem _ _ _ hx)
    · simp only [B, if_neg hl]
      exact .inl trivial
  have hBJ (l x) : IsWithin (σ t₀) (J t₀) δ x (B l x) (J t₀ x) := by
    obtain h1 | ⟨k, p, h1⟩ := hBx l x
    · exact h1 ▸ isWithin_self hσ δ x (J t₀ x)
    · exact h1 ▸ hΛ () u k p x
  have hBC (l) (x) (hx : x ∉ C) : B l x = J t₀ x := by
    obtain h1 | ⟨k, p, h1⟩ := hBx l x
    exacts [h1, h1.trans (hΛC u k p x hx)]
  let ξ (k : Fin Γ.number) : EndoField E X := fun x => coefficient (E := E) (J t₀ x) (B (c k) x)
  have hξ0 (k) (x) (hx : x ∉ C) : ξ k x = 0 := by
    show Ring.inverse _ * (structureAt (J t₀) x - structureAt (B (c k)) x) = 0
    rw [show structureAt (B (c k)) x = structureAt (J t₀) x from hBC _ x hx, sub_self, mul_zero]
  have hξ (J₁ : EndoField E X) (k x) :
      movedField ξ J₁ (Pi.single k 1) x = carriedField J₁ (J t₀) (B (c k)) 1 x := by
    rw [movedField_single, carriedField, one_smul]
    rfl
  have hξ' (k x) : movedField ξ (J₀ t₀) (Pi.single k 1) x = B (c k) x := by
    rw [hξ, hJ₀, carriedField_self hJ hσ hδ hδ' (hBJ _ x) ((hB _).comp_self x)]
  have hξR : IsWindowed (range i) O ξ fun _ => univ := ⟨⟨fun k x => isSmoothEndoAt_coefficient hJ hσ
    hδ (by linarith) (hB _) (hBJ _ x), C, hC, hO.mono_left hCO, hξ0⟩, fun _ => isOpen_univ,
    fun k => ⟨C, hC, fun x hx => ⟨trivial, hCO hx⟩, hξ0 k⟩⟩
  have hsξ (k) (hk : u.IsHolomorphic (Γ.branch t₀ u k)) :
      HasSignFor (movedField ξ (J₀ t₀) (Pi.single k 1)) i closes u.toFun (s (c k)) := by
    rw [hb₀] at hk
    refine (hs (c k) hk).congr ?_
    filter_upwards [hA.isOpen.mem_nhdsSet.2 (range_subset_iff.2 fun p =>
      mem_iUnion.2 ⟨p, mem_connectedComponent⟩)] with x hx
    rw [hξ']
    simp only [B, if_pos hk]
    exact piecewise_eq_of_mem _ _ _ hx
  obtain ⟨H, hH, huH, hHq⟩ : ∃ H, IsOpen[mapTopology σ J (range i)] H ∧ (t₀, u) ∈ H ∧ ∀ q ∈ H,
      ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, u.IsHolomorphic (Γ.branch t₀ u k) → ∀ p,
        ∀ x ∈ connectedComponent (q.2.toFun p),
          Γ.branch q.1 q.2 (π k) p x = movedField ξ (J₀ q.1) (Pi.single k 1) x := by
    refine ⟨{q | |q.1 - t₀| < d ∧ ((), q.2) ∈ G ∧ ⋃ p, connectedComponent (q.2.toFun p) = A},
      fun q hq P => ?_, ⟨by simpa, huG, rfl⟩, fun q hq => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hq
      have h4 : ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P, ((), q'.2.1) ∈ G := by
        rw [(h q.1 h1.le).1.1, (h q.1 h1.le).1.2]
        exact (tendsto_const_nhds.prodMk tendsto_snd).eventually (hG ((), q.2) h2 P)
      filter_upwards [h4, tendsto_fst.eventually (((continuous_id.sub
        continuous_const).abs.continuousAt (x := q.1)).eventually (gt_mem_nhds h1)),
        (tendsto_snd.mono_right inf_le_left).eventually
          (eventually_iUnion_connectedComponent q.2 P)] with q' h5 h6 h7 using ⟨h6, h5, h7.trans h3⟩
    · obtain ⟨h1, h2, h3⟩ := hq
      obtain ⟨π, hπ⟩ := hGq ((), q.2) h2
      obtain ⟨π', hπ'⟩ := hc.exists_perm π
      refine ⟨π', fun k hk p x hx => ?_⟩
      rw [hb₀] at hk
      have h4 : structureAt (Λ.branch () q.2 (c (π' k)) p) x = structureAt (B (c k)) x := by
        rw [hπ']
        refine (hπ (c k) hk p x hx).trans ?_
        simp only [structureAt, B, if_pos hk]
        exact (piecewise_eq_of_mem _ _ _ (h3.subset (mem_iUnion.2 ⟨p, hx⟩))).symm
      rw [hb q.1 h1.le, hξ, carriedField, carriedField, h4]
  refine ⟨⟨fun k s => movedField ξ (J₀ s) (Pi.single k 1), fun k => s (c k),
    ⟨fun k _ => .of_forall fun s => ?_, H, huH, hH, hHq⟩, ?_, hsξ, ?_⟩, ξ, hξR, ?_,
    fun k k' h1 p x hx => ?_, fun k hk => (hsξ k hk).isHolomorphic, H, hH, huH, hHq⟩
  · have h1 (x) :
        IsUnit (1 + ∑ j, (Pi.single k 1 : Fin Γ.number → ℝ) j • structureAt (ξ j) x) := by
      have h2 := isUnit_one_add_smul_coefficient hJ hσ hδ (by linarith) (hBJ (c k) x) (s := 1)
        (by simp)
      rw [one_smul] at h2
      rwa [show ∑ j, (Pi.single k 1 : Fin Γ.number → ℝ) j • structureAt (ξ j) x =
        structureAt (ξ k) x by simp [Pi.single_apply]]
    exact (hξR.isTemplate.isSmoothFamily_movedField (hJ₀' s) h1).isAlmostComplexStructure
  · obtain ⟨k, rfl⟩ := hc.surjective Γ.number_pos l₀
    exact ⟨k, (hb₀ u k).symm ▸ hl₀⟩
  · simp only [hb₀]
    exact (hc.finsum_div Γ.number_pos _ fun k => (s k : ℤ)).symm
  · filter_upwards [Metric.closedBall_mem_nhds t₀ hd] with s hs k x
    rw [(h s hs).1.1, (h s hs).1.2]
    have h1 := isWithin_smul_coefficient hJ hσ hδ (by linarith) (hBJ (c k) x) (s := 1) (by simp)
    rwa [one_smul] at h1
  · have h2 : B (c k) x = B (c k') x := by
      rw [← hξ', ← hξ']
      exact h1 p x hx
    show coefficient (E := E) (J t₀ x) (B (c k) x) = coefficient (E := E) (J t₀ x) (B (c k') x)
    rw [h2]

end BareCurves
