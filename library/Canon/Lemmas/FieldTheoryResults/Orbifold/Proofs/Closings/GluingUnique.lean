/-
The second piece of a gluing is determined by the glued bordism and its first piece.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FieldTheoryResults.Orbifold.StateSum

/-!
# The second piece of a gluing is unique

A bordism glued to a second one in two ways, such that a diffeomorphism of the two gluings
carries the first piece to the first piece and the outgoing end to the outgoing end, has
equivalent second pieces.  For extended bordisms with glued weights equal, the second pieces
differ by a cylinder of weight zero.

## Main results

* `BordismB.IsGluing.equiv_right_of_comp_left_eq`: the second pieces are equivalent.
* `FieldTheoryResults.Orbifold.exists_isGluing_trivialCylinder`: a trivial cylinder glued to one of the
  second pieces of two extended gluings gives the other.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Manifold Set Function Filter

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
  {W₂ W₂' : BordismB N P} {X X' : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}

/-- An injective map of gluings which respects the first piece carries the second piece into the
second piece. -/
theorem exists_map_right (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂' X' j₁' j₂')
    {g : X.carrier → X'.carrier} (hginj : Injective g) (hgj : ∀ w, g (j₁ w) = j₁' w) :
    ∃ ψ : W₂.carrier → W₂'.carrier, (∀ w, j₂' (ψ w) = g (j₂ w)) ∧
      ∀ y, ψ (W₂.inCollar (halfLineMk 0, y)) = W₂'.inCollar (halfLineMk 0, y) := by
  have hsame : ∀ y, g (j₂ (W₂.inCollar (halfLineMk 0, y))) =
      j₂' (W₂'.inCollar (halfLineMk 0, y)) := fun y => by
    rw [← (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩, hgj]
    exact (h'.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hmem : ∀ w, ∃ w', j₂' w' = g (j₂ w) := fun w => by
    rcases h'.exists_eq (g (j₂ w)) with ⟨w₁, hw⟩ | hw
    · rw [← hgj] at hw
      obtain ⟨y, -, rfl⟩ := (h.eq_iff _ _).1 (hginj hw)
      exact ⟨_, (hsame y).symm⟩
    · exact hw
  choose ψ hψ using hmem
  exact ⟨ψ, hψ, fun y => h'.injective_right ((hψ _).trans (hsame y))⟩

/-- The map of second pieces induced by a diffeomorphism of gluings is smooth. -/
theorem contMDiff_map_right (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂' X' j₁' j₂')
    (g : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier)
    {ψ : W₂.carrier → W₂'.carrier} (hψ : ∀ w, j₂' (ψ w) = g (j₂ w))
    (hψ0 : ∀ y, ψ (W₂.inCollar (halfLineMk 0, y)) = W₂'.inCollar (halfLineMk 0, y)) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ := by
  intro w
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  swap
  · have hw' : ψ w ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} := fun hc => by
      obtain ⟨y, hy⟩ := (mem_inSeam_iff W₂' (ψ w)).1 hc
      refine hw ((mem_inSeam_iff W₂ w).2 ⟨y, h.injective_right (g.injective ?_)⟩)
      change g (j₂ w) = g (j₂ _)
      rw [← hψ, hy, ← hψ0, hψ]
    refine (Manifold.isLocalDiffeomorphAt_of_comp_left h'.injective_right
      (h'.isLocalDiffeomorphAt_right _ hw') ?_).contMDiffAt
    rw [show j₂' ∘ ψ = g ∘ j₂ from funext hψ]
    exact IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt_right w hw)
      (g.isLocalDiffeomorph _)
  obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
  set q₀ : EuclideanHalfSpace 1 × N.carrier := (halfLineMk 0, y) with hq₀
  -- near the seam both pieces are read in the bicollars
  have hin : j₂ ∘ W₂.inCollar = bicollar W₁ W₂ j₁ j₂ ∘
      fun q : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord q.1, q.2) := funext fun q => by
    simp [h.bicollar_of_nonneg (halfLineCoord_nonneg q.1)]
  have hc0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂)
      (halfLineCoord q₀.1, q₀.2) := by
    rw [show (halfLineCoord q₀.1, q₀.2) = ((0 : ℝ), y) from Prod.ext hc0 rfl]
    exact (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt
  have hA : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (g ∘ j₂ ∘ W₂.inCollar) q₀ := by
    rw [hin]
    exact g.contMDiff.contMDiffAt.comp q₀
      (ContMDiffAt.comp q₀ hb
        ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)
  have hb' := h'.isLocalDiffeomorphAt_bicollar y
  have hA0 : (g ∘ j₂ ∘ W₂.inCollar) q₀ = bicollar W₁ W₂' j₁' j₂' (0, y) := by
    simp only [comp_apply, hq₀]
    rw [← hψ, hψ0, h'.bicollar_of_nonneg le_rfl]
  set F : EuclideanHalfSpace 1 × N.carrier → ℝ × N.carrier :=
    hb'.localInverse ∘ (g ∘ j₂ ∘ W₂.inCollar) with hF
  have hFs : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ F q₀ := by
    refine ContMDiffAt.comp q₀ ?_ hA
    rw [hA0]
    exact hb'.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have hFev : ∀ᶠ q in 𝓝 q₀, 0 ≤ (F q).1 ∧
      ψ (W₂.inCollar q) = W₂'.inCollar (halfLineMk (F q).1, (F q).2) := by
    have hs : ∀ᶠ q in 𝓝 q₀, (g ∘ j₂ ∘ W₂.inCollar) q ∈ hb'.localInverse.source :=
      hA.continuousAt.preimage_mem_nhds (hb'.localInverse.open_source.mem_nhds
        (by rw [hA0]; exact hb'.localInverse_mem_source))
    filter_upwards [hs] with q hq
    have hbF : bicollar W₁ W₂' j₁' j₂' (F q) = g (j₂ (W₂.inCollar q)) :=
      hb'.localInverse_right_inv hq
    have hnn : 0 ≤ (F q).1 := (h'.bicollar_mem_range_right_iff _).1 ⟨_, (hψ _).trans hbF.symm⟩
    refine ⟨hnn, h'.injective_right ?_⟩
    rw [← h'.bicollar_of_nonneg hnn, hψ]
    exact hbF.symm
  have hK : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun q => (halfLineMk (F q).1, (F q).2)) q₀ := by
    refine ContMDiffAt.prodMk ?_ (contMDiffAt_snd.comp q₀ hFs)
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine (contMDiffAt_fst.comp q₀ hFs).congr_of_eventuallyEq ?_
    filter_upwards [hFev] with q hq
    exact halfLineCoord_mk_of_nonneg hq.1
  have hψin : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (ψ ∘ W₂.inCollar) q₀ :=
    ((W₂'.isLocalDiffeomorph_inCollar.contMDiff _).comp q₀ hK).congr_of_eventuallyEq
      (hFev.mono fun q hq => hq.2)
  have hc := W₂.isLocalDiffeomorph_inCollar q₀
  have hinv : hc.localInverse (W₂.inCollar q₀) = q₀ :=
    hc.localInverse_left_inv hc.localInverse_mem_target
  refine ((hinv.symm ▸ hψin : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (ψ ∘ W₂.inCollar) (hc.localInverse (W₂.inCollar q₀))).comp (W₂.inCollar q₀)
    hc.localInverse_isLocalDiffeomorphAt.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.localInverse_eventuallyEq_right] with w hw
  simp only [comp_apply, id] at hw ⊢
  rw [hw]

/-- **The second piece of a gluing is unique**: if a diffeomorphism of two gluings of `W₁` with
two bordisms respects `W₁`, the orientations and the outgoing ends, these are equivalent. -/
theorem equiv_right_of_comp_left_eq (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂' X' j₁' j₂')
    (g : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier)
    (hg : X.orientation.Preserves X'.orientation g) (hgj : ∀ w, g (j₁ w) = j₁' w)
    (hout : ∀ y, g (X.outEnd y) = X'.outEnd y) : W₂.Equiv W₂' := by
  have hgj' : ∀ w, g.symm (j₁' w) = j₁ w := fun w => by
    rw [← hgj, g.symm_apply_apply]
  obtain ⟨ψ, hψ, hψ0⟩ := h.exists_map_right h' (g := g) g.injective hgj
  obtain ⟨φ, hφ, hφ0⟩ := h'.exists_map_right h (g := g.symm) g.symm.injective hgj'
  let Ψ : W₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W₂'.carrier :=
    { toFun := ψ
      invFun := φ
      left_inv := fun w => h.injective_right (by rw [hφ, hψ, g.symm_apply_apply])
      right_inv := fun w => h'.injective_right (by rw [hψ, hφ, g.apply_symm_apply])
      contMDiff_toFun := h.contMDiff_map_right h' g hψ hψ0
      contMDiff_invFun := h'.contMDiff_map_right h g.symm hφ hφ0 }
  have hone : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hoff : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt W₂'.orientation Ψ w := by
    intro w hw
    have hw' : ψ w ∉ W₂'.inCollar '' {p | p.1.1 0 = 0} := fun hc => by
      obtain ⟨y, hy⟩ := (mem_inSeam_iff W₂' (ψ w)).1 hc
      exact hw ((mem_inSeam_iff W₂ w).2 ⟨y, Ψ.injective (hy.trans (hψ0 y).symm)⟩)
    refine Orientation.PreservesAt.of_comp_left (h'.preservesAt_right _ hw') ?_
      ((h'.isLocalDiffeomorphAt_right _ hw').mdifferentiableAt hone)
      (Ψ.contMDiff.mdifferentiable hone w)
    rw [show j₂' ∘ ⇑Ψ = g ∘ j₂ from funext hψ]
    exact Orientation.PreservesAt.comp (hg _) (h.preservesAt_right w hw)
      (g.contMDiff.mdifferentiable hone _)
      ((h.isLocalDiffeomorphAt_right w hw).mdifferentiableAt hone)
  have hor : W₂.orientation.Preserves W₂'.orientation Ψ := by
    intro w
    by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    swap
    · exact hoff w hw
    obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (Ψ.isLocalDiffeomorph _) ?_
    have hc : Continuous fun s : ℝ => W₂.inCollar (halfLineMk s, y) :=
      W₂.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)
    refine mem_closure_of_tendsto ((hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
    refine hoff _ fun hc => ?_
    obtain ⟨z, hz⟩ := (mem_inSeam_iff W₂ _).1 hc
    have := congrArg (fun p => halfLineCoord p.1) (W₂.injective_inCollar hz)
    simp only [halfLineCoord_mk_of_nonneg hs.le, halfLineCoord_mk_of_nonneg le_rfl] at this
    exact hs.ne' this
  refine equiv_of_boundary Ψ hor hψ0 fun y => h'.injective_right ?_
  obtain ⟨ε, hε, hX⟩ := h.exists_outCollar
  obtain ⟨ε', hε', hX'⟩ := h'.exists_outCollar
  have h0 : (halfLineMk 0).1 0 = (0 : ℝ) := halfLineCoord_mk_of_nonneg le_rfl
  change j₂' (ψ _) = _
  rw [hψ, hX (halfLineMk 0, y) (by change (halfLineMk 0).1 0 < ε; rw [h0]; exact hε),
    hX' (halfLineMk 0, y) (by change (halfLineMk 0).1 0 < ε'; rw [h0]; exact hε')]
  exact hout y

end BordismB.IsGluing

namespace FieldTheoryResults.Orbifold

open BordismB

/-- If a diffeomorphism of two extended gluings of `N` with `W` and with `W'` respects `N`, the
orientations and the outgoing ends, and the glued weights agree, then `W'` is `W` glued to a
trivial cylinder: consistent values of `W` and of `W'` agree. -/
theorem exists_isGluing_trivialCylinder {R S T : ExtendedSurface} {N : ExtendedBordismB R S}
    {W W' : ExtendedBordismB S T} {X X' : ExtendedBordismB R T}
    {j₁ : N.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₁' : N.toBordismB.carrier → X'.toBordismB.carrier}
    {j₂' : W'.toBordismB.carrier → X'.toBordismB.carrier}
    (h : N.IsGluing W X j₁ j₂) (h' : N.IsGluing W' X' j₁' j₂')
    (g : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ X'.toBordismB.carrier)
    (hg : X.toBordismB.orientation.Preserves X'.toBordismB.orientation g)
    (hgj : ∀ w, g (j₁ w) = j₁' w)
    (hout : ∀ y, g (X.toBordismB.outEnd y) = X'.toBordismB.outEnd y)
    (hweight : X.weight = X'.weight) :
    ∃ h₁ h₂, (trivialCylinder S).IsGluing W W' h₁ h₂ := by
  obtain ⟨hG, β, hβ, hw⟩ := h
  obtain ⟨hG', β', hβ', hw'⟩ := h'
  obtain rfl : β' = β := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ' hβ
  have he := hG.equiv_right_of_comp_left_eq hG' g hg hgj hout
  obtain ⟨k₁, k₂, hk⟩ := exists_isGluing_cylinder_self W.toBordismB
  obtain ⟨h₁, h₂, hh⟩ := hk.congr (BordismB.Equiv.refl _) (BordismB.Equiv.refl _) he
  refine ⟨h₁, h₂, hh, β', hβ', ?_⟩
  obtain ⟨e, he'⟩ := he
  have hpull : W.toBordismB.pullLagrangian T.lagrangian =
      W'.toBordismB.pullLagrangian T.lagrangian :=
    CGP.IsBordismEquiv.pullLagrangian_eq (e := e) he' _
  have hwW : W.weight = W'.weight := by
    rw [hw, hw', hpull] at hweight
    linarith
  obtain ⟨β₀, hβ₀, hL⟩ := S.isLagrangian
  obtain rfl : β₀ = β' := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ₀ hβ'
  change W'.weight = 0 + W.weight - β₀.maslovIndexB
    ((BordismB.cylinder S.surface).pushLagrangian S.lagrangian) S.lagrangian _
  have hpush : (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_inEnd_cylinder _ _
  rw [hpush, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β₀ hL.1
    fun x hx _ _ _ => hx, hwW]
  ring

end FieldTheoryResults.Orbifold
