import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Canon.Bridge.Proofs.Waldhausen.ScarWalls

/-!
# One patch about some of the discs of a sphere component

In a sphere component of a regular level, with two families of discs, one family is enclosed in
the unit disc of a patch that keeps off the other: a finger move carries the centres into a patch
and a squeeze pushes the discs after them.

* `WaldhausenSphere.exists_enclosingPatch`: the patch.
* `WaldhausenSphere.subset_of_side`: what a connected set off a circle says about the slabs it
  meets when it meets the disc of the circle.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- Let a surface be capped in closed slabs, each meeting it in a connected wall off a circle that
bounds a disc in it.  A connected part of the capped surface off the circle that meets the disc
meets only slabs with walls in the disc. -/
theorem subset_of_side {J : Type*} [Finite J] {S T E c W : Set N} {L : J → Set N}
    (hS : IsClosed S) (hE : IsClosed E) (hopen : ∃ O, IsOpen O ∧ O ∩ S = E \ c)
    (hL : ∀ j, IsClosed (L j)) (hLd : Pairwise (Disjoint on L))
    (hLp : ∀ j, IsPreconnected (S ∩ L j)) (hLc : ∀ j, Disjoint (L j) c)
    (hT : T ⊆ S ∪ ⋃ j, L j) (hW : IsPreconnected W) (hWT : W ⊆ T) (hWc : Disjoint W c)
    (hne : (W ∩ E).Nonempty) {j : J} (hj : (W ∩ L j).Nonempty) : S ∩ L j ⊆ E := by
  have hwall : ∀ k x, x ∈ S ∩ L k → x ∈ E → S ∩ L k ⊆ E := fun k x hx hxE =>
    (subset_diff_of_meets hE hopen (hLp k) inter_subset_left
      ((hLc k).mono_left inter_subset_right) ⟨x, hx, hxE⟩).trans sdiff_subset
  by_contra hn
  obtain ⟨O, hO, hOS⟩ := hopen
  obtain ⟨y, hyW, hyE⟩ := hne
  obtain ⟨p, hpW, hpL⟩ := hj
  obtain ⟨x, hxW, hx1, hx2⟩ := isPreconnected_closed_iff.1 hW
    (E ∪ ⋃ k ∈ {k | S ∩ L k ⊆ E}, L k) ((S \ O) ∪ ⋃ k ∈ {k | ¬ S ∩ L k ⊆ E}, L k)
    (hE.union (toFinite _ |>.isClosed_biUnion fun k _ => hL k))
    ((hS.sdiff hO).union (toFinite _ |>.isClosed_biUnion fun k _ => hL k))
    (fun x hx => by
      rcases hT (hWT hx) with hxS | hxL
      · by_cases hxO : x ∈ O
        · exact Or.inl (Or.inl (hOS.le ⟨hxO, hxS⟩).1)
        · exact Or.inr (Or.inl ⟨hxS, hxO⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxL
        by_cases hv : S ∩ L k ⊆ E
        · exact Or.inl (Or.inr (mem_biUnion (show k ∈ {k | S ∩ L k ⊆ E} from hv) hk))
        · exact Or.inr (Or.inr (mem_biUnion (show k ∈ {k | ¬ S ∩ L k ⊆ E} from hv) hk)))
    ⟨y, hyW, Or.inl hyE⟩
    ⟨p, hpW, Or.inr (mem_biUnion (show j ∈ {k | ¬ S ∩ L k ⊆ E} from hn) hpL)⟩
  have hxc : x ∉ c := disjoint_left.1 hWc hxW
  rcases hx1 with hxE | hx1 <;> rcases hx2 with ⟨hxS, hxO⟩ | hx2
  · exact hxO (hOS.ge ⟨hxE, hxc⟩).1
  · obtain ⟨k, hv, hk⟩ := mem_iUnion₂.1 hx2
    rcases hT (hWT hxW) with hxS | hxL
    · exact hv (hwall k x ⟨hxS, hk⟩ hxE)
    · by_cases hxS : x ∈ S
      · exact hv (hwall k x ⟨hxS, hk⟩ hxE)
      · exact hxS (hOS.ge ⟨hxE, hxc⟩).2
  · obtain ⟨k, hv, hk⟩ := mem_iUnion₂.1 hx1
    exact hxO (hOS.ge ⟨hv ⟨hxS, hk⟩, hxc⟩).1
  · obtain ⟨k, hv, hk⟩ := mem_iUnion₂.1 hx1
    obtain ⟨k', hv', hk'⟩ := mem_iUnion₂.1 hx2
    obtain rfl : k = k' := by_contra fun hne' => disjoint_left.1 (hLd hne') hk hk'
    exact hv' hv

variable [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- In a sphere component of a regular level the discs of finitely many patches are enclosed in
one patch that keeps off finitely many other discs. -/
theorem exists_enclosingPatch [CompactSpace N] {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) {x₀ : N} (hx₀ : g x₀ = 0)
    (φ : connectedComponentIn {y | g y = 0} x₀ ≃ₜ TwoSphere) {ι κ : Type} [Finite ι] [Finite κ]
    (c : ι → ℂ → N) (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (c i) (ball 0 2))
    (hinj : ∀ i, InjOn (c i) (ball 0 2))
    (hleft : ∀ i, ∀ z ∈ ball (0 : ℂ) 2, ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c i z) ∧ ∀ᶠ v in 𝓝 z, P (c i v) = v)
    (hcK : ∀ i, MapsTo (c i) (ball 0 2) (connectedComponentIn {y | g y = 0} x₀))
    (hdisj : Pairwise (Disjoint on fun i => c i '' ball 0 2))
    (d : κ → ℂ → N) (hd : ∀ j, IsDiscMap (d j))
    (hdK : ∀ j, MapsTo (d j) (closedBall 0 1) (connectedComponentIn {y | g y = 0} x₀))
    (hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1))
    (hcd : ∀ i j, Disjoint (c i '' ball 0 2) (d j '' closedBall 0 1)) (i₀ : ι) :
    ∃ q : ℂ → N, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ q (ball 0 2) ∧ InjOn q (ball 0 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, ∃ P : N → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (q z) ∧ ∀ᶠ v in 𝓝 z, P (q v) = v) ∧
      MapsTo q (ball 0 2) (connectedComponentIn {y | g y = 0} x₀) ∧
      (∀ j, Disjoint (q '' ball 0 2) (d j '' closedBall 0 1)) ∧
      ∀ i, c i '' closedBall 0 1 ⊆ q '' ball 0 1 := by
  set Z := {y | g y = 0}
  set K := connectedComponentIn Z x₀
  have hKZ : K ⊆ Z := connectedComponentIn_subset Z x₀
  obtain ⟨O, hO, hOK⟩ := exists_isOpen_component hg hreg hx₀
  set B := ⋃ j, d j '' closedBall 0 1
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (hd j).isCompact_image.isClosed
  set O₁ := O ∩ Bᶜ
  have hO₁ : IsOpen O₁ := hO.inter hB.isOpen_compl
  have hZO : Z ∩ O₁ = K \ B := by
    ext y
    exact ⟨fun h => ⟨hOK.le ⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨hKZ h.1, (hOK.ge h.1).1, h.2⟩⟩
  have hcO : ∀ i, MapsTo (c i) (ball 0 2) (Z ∩ O₁) := fun i z hz => by
    rw [hZO]
    refine ⟨hcK i hz, fun hzB => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzB
    exact disjoint_left.1 (hcd i j) (mem_image_of_mem _ hz) hj
  have h1 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hb : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self two_pos
  -- the target is the unit disc of one of the patches
  obtain ⟨V, hV, hVc⟩ := exists_isOpen_inter_eq_image (hasPlaneCharts_regularLevel hg hreg)
    isOpen_ball ((hc i₀).continuousOn.mono hb) ((hinj i₀).mono hb)
    fun z hz => hKZ (hcK i₀ (hb hz))
  have hconn : IsPreconnected (Z ∩ O₁) := hZO ▸ isPreconnected_diff_discs φ hd hdK hdd
  obtain ⟨Φ, hΦ, hΦV⟩ := exists_fingerMove hg hreg hO₁ hconn (finite_range fun i => c i 0)
    (range_subset_iff.2 fun i => hcO i h0) hV
    ⟨c i₀ 0, (hVc.ge (mem_image_of_mem _ (mem_ball_self one_pos))).1, hcO i₀ h0⟩
  have hΦZ : ∀ y ∈ Z, Φ y ∈ Z := fun y hy => (hΦ.apply_eq y).trans hy
  obtain ⟨Φ', hΦ', -, hsq⟩ := exists_levelSqueeze hg hreg hO₁
    ((isClosed_eq hg.continuous continuous_const).sdiff hV : IsClosed (Z \ V))
    (fun i z => Φ (c i z)) (fun i => Φ.contMDiff.comp_contMDiffOn (hc i))
    (fun i => Φ.injective.comp_injOn (hinj i))
    (fun i z hz => by
      obtain ⟨P, hP, hPc⟩ := hleft i z hz
      refine ⟨P ∘ Φ.symm, ?_, hPc.mono fun v hv => by simp [hv]⟩
      have h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (Φ.symm (Φ (c i z))) := by
        rwa [Φ.symm_apply_apply]
      exact h.comp _ Φ.symm.contMDiff.contMDiffAt)
    (fun i z hz => hΦZ _ (hcO i hz).1)
    (fun i => by
      rintro _ ⟨z, hz, rfl⟩
      exact hΦ.mem (hcO i hz).2)
    (fun i j hij => by
      show Disjoint ((fun z => Φ (c i z)) '' ball 0 2) ((fun z => Φ (c j z)) '' ball 0 2)
      rw [← image_image Φ (c i), ← image_image Φ (c j)]
      exact (disjoint_image_iff Φ.injective).2 (hdisj hij))
    fun i hK => hK.2 (hΦV (mem_image_of_mem Φ (mem_range_self i)))
  set Ψ := Φ.trans Φ'.symm
  have hΨ : IsLevelMove g O₁ Ψ := hΦ.trans hΦ'.symm
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (c i z) ∈ c i₀ '' ball 0 1 := fun i z hz => by
    have hZ : Ψ (c i z) ∈ Z := (hΨ.apply_eq _).trans (hcO i (h1 hz)).1
    refine hVc.le ⟨by_contra fun hn => ?_, hZ⟩
    refine disjoint_left.1 (hsq i) (mem_image_of_mem Φ' ⟨hZ, hn⟩) ⟨z, hz, ?_⟩
    show Φ (c i z) = Φ' (Φ'.symm (Φ (c i z)))
    rw [Φ'.apply_symm_apply]
  refine ⟨fun z => Ψ.symm (c i₀ z), Ψ.symm.contMDiff.comp_contMDiffOn (hc i₀),
    Ψ.symm.injective.comp_injOn (hinj i₀), fun z hz => ?_, fun z hz => ?_, fun j => ?_, fun i => ?_⟩
  · obtain ⟨P, hP, hPc⟩ := hleft i₀ z hz
    refine ⟨P ∘ Ψ, ?_, hPc.mono fun v hv => by simp [hv]⟩
    have h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (Ψ (Ψ.symm (c i₀ z))) := by
      rwa [Ψ.apply_symm_apply]
    exact h.comp _ Ψ.contMDiff.contMDiffAt
  · have h : Ψ.symm (c i₀ z) ∈ Z ∩ O₁ :=
      ⟨(hΨ.symm.apply_eq _).trans (hcO i₀ hz).1, hΨ.symm.mem (hcO i₀ hz).2⟩
    rw [hZO] at h
    exact h.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    exact (hΨ.symm.mem (hcO i₀ hz).2).2 (mem_iUnion.2 ⟨j, hm⟩)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hmem i z hz
    exact ⟨w, hw, (congrArg Ψ.symm he).trans (Ψ.symm_apply_apply _)⟩

end WaldhausenSphere
