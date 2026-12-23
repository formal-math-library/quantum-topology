/-
Slabs of index zero and of index one with feet in any two components.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Trace

/-!
# Slabs on every surface

Every surface is the incoming end of a slab of index zero, and of slabs of index one whose
component at the critical point meets the components of two given points and no other.

## Main results

* `BordismPresentation.Trace.exists_discPair`: disjoint discs centred in two given components.
* `BordismPresentation.Surgery.exists_joinSlab`, `BordismPresentation.Surgery.exists_birthSlab`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BordismB Topology
open BordismPresentation.Trace

noncomputable section

namespace BordismPresentation

/-- Two disjoint discs of a surface have their centres in any two given components. -/
theorem Trace.exists_discPair (L : ClosedOrientedManifold 2) (u v : L.carrier) :
    ∃ d, Handle.IsDiscPair (L := L) d ∧ d false 0 ∈ connectedComponent u ∧
      d true 0 ∈ connectedComponent v := by
  obtain ⟨i, hi, hinj, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) u
  have hcc : ∀ z, i z ∈ connectedComponent u := fun z =>
    (isPreconnected_range hi.contMDiff.continuous).subset_connectedComponent ⟨0, hi0⟩
      (mem_range_self z)
  by_cases huv : v ∈ connectedComponent u
  · let c : Bool → EuclideanSpace ℝ (Fin 2) := fun b => !₂[bif b then (1 : ℝ) else -1, 0]
    let φ := fun b => Manifold.partialDiffeomorphUnivBall (c b) one_pos
    have hsrc : ∀ b z, z ∈ (φ b).source := fun b z => by
      simp [φ, Manifold.partialDiffeomorphUnivBall]
    refine ⟨fun b => i ∘ φ b, ⟨fun b z => ?_, ?_⟩, hcc _, connectedComponent_eq huv ▸ hcc _⟩
    · exact IsLocalDiffeomorphAt.comp (𝓡 2) L.carrier
        ⟨φ b, hsrc b z, eqOn_refl _ _⟩ (hi _)
    · rintro ⟨b, z⟩ ⟨b', z'⟩ h
      have he : φ b z = φ b' z' := hinj h
      have hball : ∀ b z, φ b z ∈ ball (c b) 1 := fun b z => by
        rw [← OpenPartialHomeomorph.univBall_target (c b) one_pos]
        exact (φ b).map_source' (hsrc b z)
      have hbb : b = b' := by
        by_contra hne
        have h1 := mem_ball.1 (hball b z)
        have h2 := mem_ball.1 (hball b' z')
        rw [he] at h1
        have h3 : dist (c b) (c b') < 2 := (dist_triangle_left _ _ _).trans_lt (by linarith)
        refine h3.not_ge ?_
        cases b <;> cases b' <;>
          simp [c, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hne ⊢ <;> norm_num [Real.dist_eq]
      subst hbb
      exact Prod.ext rfl ((φ b).injOn (hsrc b z) (hsrc b z') he)
  · obtain ⟨k, hk, hkinj, hk0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) v
    have hkc : ∀ z, k z ∈ connectedComponent v := fun z =>
      (isPreconnected_range hk.contMDiff.continuous).subset_connectedComponent ⟨0, hk0⟩
        (mem_range_self z)
    have hne : ∀ z w, i z ≠ k w := fun z w h => huv (by
      rw [connectedComponent_eq (hcc z), h, ← connectedComponent_eq (hkc w)]
      exact mem_connectedComponent)
    refine ⟨fun b => bif b then k else i, ⟨Bool.forall_bool.2 ⟨hi, hk⟩, ?_⟩, hcc 0, hkc 0⟩
    rintro ⟨b, z⟩ ⟨b', z'⟩ h
    cases b <;> cases b'
    · exact congrArg _ (hinj h)
    · exact absurd h (hne z z')
    · exact absurd h.symm (hne z' z)
    · exact congrArg _ (hkinj h)

namespace Surgery

/-- **Slabs of index one**: the component of the critical point meets the components of two given
points of the incoming surface and no other. -/
theorem exists_joinSlab (L : ClosedOrientedManifold 2) (u v : L.carrier) :
    ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier),
      IsMorseFunctionOn W f (-1) 1 ∧
      {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} ∧
      HasIndexAt (𝓡∂ (2 + 1)) f p 1 2 ∧ W.inEnd u ∈ connectedComponent p ∧
      W.inEnd v ∈ connectedComponent p ∧
      ∀ w, W.inEnd w ∈ connectedComponent p →
        w ∈ connectedComponent u ∨ w ∈ connectedComponent v := by
  obtain ⟨d₀, hd₀, hu, hv⟩ := exists_discPair L u v
  obtain ⟨d, hd, hd0, ho⟩ := exists_oriented_feet d₀ hd₀
  rw [← hd0] at hu hv
  obtain ⟨M, W, f, p, hf, hC, hi, hfeet, honly⟩ := exists_trace hd ho
  have hmove : ∀ {x y : L.carrier}, y ∈ connectedComponent x →
      W.inEnd y ∈ connectedComponent p → W.inEnd x ∈ connectedComponent p := fun hyx hy => by
    rw [connectedComponent_eq hy]
    exact W.inEnd.continuous.image_connectedComponent_subset _
      ⟨_, connectedComponent_eq hyx ▸ mem_connectedComponent, rfl⟩
  refine ⟨M, W, f, p, hf, hC, hi, hmove hu (hfeet false), hmove hv (hfeet true), fun w hw => ?_⟩
  obtain ⟨b, hb⟩ := honly w hw
  cases b
  · exact Or.inl (connectedComponent_eq hu ▸ hb)
  · exact Or.inr (connectedComponent_eq hv ▸ hb)

/-- **Slabs of index zero.** -/
theorem exists_birthSlab (L : ClosedOrientedManifold 2) :
    ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier),
      IsMorseFunctionOn W f (-1) 1 ∧
      {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} ∧
      HasIndexAt (𝓡∂ (2 + 1)) f p 0 3 := by
  let X := Model ⊕ (ℝ × L.carrier)
  let F : X → ℝ := Sum.elim (modelQuad 1) Prod.fst
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (modelQuad 1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_modelQuad _).contMDiff
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ F := hq.sumElim contMDiff_fst
  let o := (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).sum
    (Manifold.lineOrientation.prod L.orientation)
  have hK : IsCompact (F ⁻¹' Icc (-2) 2) := by
    refine (((isCompact_closedBall (0 : Model) 2).image continuous_inl).union
      (((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod isCompact_univ).image
        continuous_inr)).of_isClosed_subset
      (isClosed_Icc.preimage hF.continuous) fun x hx => ?_
    obtain z | q := x
    · refine Or.inl ⟨z, ?_, rfl⟩
      obtain ⟨-, h⟩ : modelQuad 1 z ∈ Icc (-2 : ℝ) 2 := hx
      rw [modelQuad, one_mul, ← sq_abs z.1] at h
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      refine max_le ?_ ?_ <;> nlinarith [norm_nonneg z.2, abs_nonneg z.1]
    · exact Or.inr ⟨q, ⟨hx, mem_univ _⟩, rfl⟩
  let β : ℝ × L.carrier → X := Sum.inr ∘ lowerShift L
  have hβ : ∀ q, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ β q :=
    fun q => IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) X
      ((lowerShift L).isLocalDiffeomorph q) (isLocalDiffeomorphAt_inr _)
  have hcrit : ∀ x, F x ∈ Icc (-2) 2 → Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) F x →
      x = Sum.inl 0 := fun x _ hx => by
    obtain z | q := x
    · have h := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (isLocalDiffeomorphAt_inl z) ((hF _).mdifferentiableAt (by simp))).2 hx
      exact congrArg _ ((fderiv_modelQuad_eq_zero_iff one_ne_zero).1
        (fderiv_eq_zero_of_isCriticalPoint h))
    · exact absurd ((Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (isLocalDiffeomorphAt_inr q) ((hF _).mdifferentiableAt (by simp))).2 hx)
        (not_isCriticalPoint_fst L q)
  let i : EuclideanSpace ℝ (Fin 3) →L[ℝ] Model :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (v 0, !₂[v 1, v 2])
        map_add' := fun v w => by ext j <;> [simp; fin_cases j <;> simp]
        map_smul' := fun c v => by ext j <;> [simp; fin_cases j <;> simp] }
  obtain ⟨M, W, f, p, -, hf, hC, hi, -⟩ := exists_bordism_of_height o L β hF hK
    (fun q _ => hβ q) (fun q _ r _ h => (lowerShift L).injective (Sum.inr_injective h))
    (fun q _ => Manifold.Orientation.PreservesAt.comp (g := Sum.inr) (f := lowerShift L)
      (Manifold.Orientation.preserves_inr _ _ _) (preservesAt_lowerShift L q)
      ((isLocalDiffeomorphAt_inr (n := ∞) _).mdifferentiableAt (by simp))
      ((lowerShift L).mdifferentiable (n := ∞) (by simp) q))
    (fun q _ => rfl)
    (fun x hx => by
      obtain z | q := x
      · have h := (abs_lt.1 (show |modelQuad 1 z + 1| < 1 / 2 from hx)).2
        rw [modelQuad, one_mul] at h
        nlinarith [norm_nonneg z.2]
      · exact ⟨(q.1 + 1, q.2), hx, congrArg Sum.inr (Prod.ext (by simp) rfl)⟩)
    (σ := 1) one_ne_zero (φ := Sum.inl) (isLocalDiffeomorphAt_inl _)
    (Eventually.of_forall fun z => rfl) hcrit (k := 0) (l := 3) i
    (fun v => by
      simp [modelQuad, i, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      ring)
    0 fun v => by simp [modelQuad, Subsingleton.elim v 0]
  exact ⟨M, W, f, p, hf, hC, hi⟩

end Surgery

end BordismPresentation
