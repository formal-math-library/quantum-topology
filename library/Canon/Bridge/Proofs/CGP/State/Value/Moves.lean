/-
Isotopies of space that set squares upright or are affine on a ball.
-/
import Canon.Bridge.Proofs.CGP.Exists.Upright
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.OpenFamily
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Isotopies with compact support

A move that sets squares upright and fixes a compact set is, on the squares, the end of an ambient
isotopy supported in a compact set that avoids the fixed one; a positive homothety followed by a
translation is, on any ball, the end of an ambient isotopy with compact support.

## Main results

* `RibbonGraphB.Exists.exists_uprightMove_fixing`
* `CGP.exists_ambientIsotopy_upright`, `CGP.exists_ambientIsotopy_affine`
-/

open Set Function Metric
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.Exists

/-- Squares are set upright by a move that fixes a closed set away from them. -/
theorem exists_uprightMove_fixing {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hdisj : ∀ c, ∀ q ∈ unitSquare, f c q ∉ K) :
    ∃ G, IsMove G ∧ (∀ τ, ∀ x ∈ K, G τ 0 x = x) ∧ ∀ c, IsUpright fun q => G 1 0 (f c q) := by
  suffices h : ∀ S : Finset (Fin n), ∃ G, IsMove G ∧ (∀ τ, ∀ x ∈ K, G τ 0 x = x) ∧
      (∀ τ, ∀ c ∉ S, ∀ q ∈ unitSquare, G τ 0 (f c q) = f c q) ∧
      ∀ c ∈ S, IsUpright fun q => G 1 0 (f c q) by
    obtain ⟨G, hG, hfix, -, hup⟩ := h Finset.univ
    exact ⟨G, hG, hfix, fun c => hup c (Finset.mem_univ c)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨_, isMove_id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hGK, hfix, hup⟩ := ih
    -- what the next move fixes at the time zero
    set K' : Set (ℝ × ℝ × ℝ) :=
      K ∪ ⋃ c ∈ ({a}ᶜ : Set (Fin n)), (fun q => G 1 0 (f c q)) '' unitSquare with hK'
    have hK'c : IsClosed K' := hK.union ((toFinite _).isClosed_biUnion fun c _ =>
      ((isCompact_Icc.prod isCompact_Icc).image
        ((hG.contDiff_apply 1 0).continuous.comp (hf c).continuous)).isClosed)
    obtain ⟨H, hH, hHfix, hHup, -⟩ := exists_uprightMove_one
      (κ := fun p => f a p.2) ((hf a).comp contDiff_snd)
      (fun s _ q hq => himm a q hq) (fun s _ q hq q' hq' h => (hinj a a q hq q' hq' h).2)
      ((isClosed_singleton (x := (0 : ℝ))).prod hK'c) fun s _ q hq hmem => by
        rcases hmem.2 with h | h
        · exact hdisj a q hq h
        · simp only [mem_iUnion, mem_image, exists_prop] at h
          obtain ⟨c, hc, q', hq', heq⟩ := h
          rw [← hfix 1 a ha q hq] at heq
          exact hc (hinj c a q' hq' q hq (hG.injective 1 0 heq)).1
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hKfix : ∀ τ, ∀ x ∈ K', H τ 0 x = x := fun τ x hx =>
      hHfix τ 0 h0 x ⟨mem_singleton _, hx⟩
    have hmove : ∀ c ≠ a, ∀ τ, ∀ q ∈ unitSquare, H τ 0 (G 1 0 (f c q)) = G 1 0 (f c q) :=
      fun c hc τ q hq =>
      hKfix τ _ (Or.inr (mem_iUnion₂.2 ⟨c, hc, mem_image_of_mem _ hq⟩))
    have hd : ∀ c, Differentiable ℝ fun q => thenMove G H 1 0 (f c q) := fun c =>
      (((hG.then_isMove hH).contDiff_apply 1 0).comp (hf c)).differentiable (by simp)
    refine ⟨thenMove G H, hG.then_isMove hH, fun τ x hx => ?_, fun τ c hc q hq => ?_,
      fun c hc => ?_⟩
    · show H _ 0 (G _ 0 x) = x
      rw [hGK _ x hx, hKfix _ x (Or.inl hx)]
    · simp only [Finset.mem_insert, not_or] at hc
      show H _ 0 (G _ 0 _) = _
      rw [hfix _ c hc.2 q hq]
      have := hmove c hc.1 (Real.smoothTransition (2 * τ - 1)) q hq
      rwa [hfix 1 c hc.2 q hq] at this
    · rcases eq_or_ne c a with rfl | hne
      · refine (hHup 0 h0).congr (hd c)
          (((hH.contDiff_apply 1 0).comp (hf c)).differentiable (by simp)) fun q hq => ?_
        simp only [thenMove_one, hfix 1 c ha q hq]
      · refine (hup c ((Finset.mem_insert.1 hc).resolve_left hne)).congr (hd c)
          (((hG.contDiff_apply 1 0).comp (hf c)).differentiable (by simp)) fun q hq => ?_
        simp only [thenMove_one, hmove c hne 1 q hq]

end RibbonGraphB.Exists

namespace CGP

open Canon RibbonGraphB RibbonGraphB.Exists

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Squares are set upright by an isotopy supported away from a compact set.** -/
theorem exists_ambientIsotopy_upright {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {K : Set E3} (hK : IsCompact K) (hdisj : ∀ c, ∀ q ∈ unitSquare, Skein.ofCoords3 (f c q) ∉ K) :
    ∃ (ψ : AmbientIsotopy) (C : Set E3), IsCompact C ∧ Disjoint C K ∧
      (∀ u, ∀ y ∉ C, ψ.toFun u y = y) ∧
      ∀ c, IsUpright fun q => Knot.coords3 (ψ.toFun 1 (Skein.ofCoords3 (f c q))) := by
  obtain ⟨G, hG, hGK, hup⟩ := exists_uprightMove_fixing hf himm hinj
    (K := Skein.ofCoords3 ⁻¹' K) (hK.isClosed.preimage Skein.ofCoords3.continuous) hdisj
  let θ : ℝ → E3 → E3 := fun u x => Skein.ofCoords3 (G u 0 (Knot.coords3 x))
  have hci : Injective (Knot.coords3 : E3 → ℝ × ℝ × ℝ) := fun x y h => by
    simpa [Skein.ofCoords3_coords3] using congrArg Skein.ofCoords3 h
  have hθinj : ∀ u, Injective (θ u) := fun u x y h =>
    hci (hG.injective u 0 (injective_ofCoords3 h))
  have hθfix : ∀ u, ∀ x ∈ K, θ u x = x := fun u x hx => by
    show Skein.ofCoords3 (G u 0 (Knot.coords3 x)) = x
    rw [hGK u _ (by rwa [mem_preimage, Skein.ofCoords3_coords3]), Skein.ofCoords3_coords3]
  set S : Set E3 := ⋃ c, (fun q => Skein.ofCoords3 (f c q)) '' unitSquare with hS
  have hSc : IsCompact S := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (Skein.ofCoords3.continuous.comp (hf c).continuous)
  obtain ⟨ψ, C, hC, hCO, hfix, hend⟩ := exists_ambientIsotopy_of_openFamily (θ := θ)
    hK.isClosed.isOpen_compl
    ((Skein.ofCoords3.contDiff.comp (hG.contDiff.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk (Knot.coords3.contDiff.comp contDiff_snd))))).contDiffOn)
    (fun u x hx h => hx (by rwa [hθinj u (hθfix u _ h)] at h))
    (fun u => (hθinj u).injOn)
    (fun u x _ => by
      have h : HasFDerivAt (θ u)
          (Skein.ofCoords3.comp ((fderiv ℝ (G u 0) (Knot.coords3 x)).comp Knot.coords3)) x :=
        Skein.ofCoords3.hasFDerivAt.comp x
          ((hG.differentiableAt u 0 _).hasFDerivAt.comp x Knot.coords3.hasFDerivAt)
      rw [h.fderiv]
      exact injective_ofCoords3.comp ((hG.immersion u 0 _).comp hci))
    (fun x _ => by simp [θ, hG.eq_id 0 le_rfl, Skein.ofCoords3_coords3]) hSc
    (fun x hx => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact hdisj c q hq)
  refine ⟨ψ, C, hC, disjoint_left.2 fun y hy h => hCO hy h, hfix, fun c => ?_⟩
  refine (hup c).congr (Knot.coords3.differentiable.comp (((ψ.smooth_at 1).comp
    (Skein.ofCoords3.contDiff.comp (hf c))).differentiable (by simp)))
    (((hG.contDiff_apply 1 0).comp (hf c)).differentiable (by simp)) fun q hq => ?_
  show Knot.coords3 (ψ.toFun 1 (Skein.ofCoords3 (f c q))) = G 1 0 (f c q)
  rw [hend _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)]
  simp [θ]

/-- **A positive homothety and a translation, on a ball, as the end of an isotopy with compact
support.** -/
theorem exists_ambientIsotopy_affine (R : ℝ) {a : ℝ} (ha : 0 < a) (v : E3) :
    ∃ (ψ : AmbientIsotopy) (C : Set E3), IsCompact C ∧
      (∀ u, ∀ y ∉ C, ψ.toFun u y = y) ∧ ∀ x ∈ closedBall (0 : E3) R, ψ.toFun 1 x = v + a • x := by
  let σ := Real.smoothTransition
  let b : ℝ → ℝ := fun u => (1 - σ u) + σ u * a
  have hb : ∀ u, 0 < b u := fun u => by
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · show 0 < (1 - σ u) + σ u * a
      rw [show σ u = 0 from h.symm]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one u)) (mul_pos h ha)
  let θ : ℝ → E3 → E3 := fun u x => σ u • v + b u • x
  have hσ : ContDiff ℝ ∞ fun p : ℝ × E3 => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  obtain ⟨ψ, C, hC, -, hfix, hend⟩ := exists_ambientIsotopy_of_openFamily (θ := θ) isOpen_univ
    (((hσ.smul contDiff_const).add (((contDiff_const.sub hσ).add (hσ.mul contDiff_const)).smul
      contDiff_snd)).contDiffOn)
    (fun u => mapsTo_univ _ _)
    (fun u => Injective.injOn fun x y h => smul_right_injective E3 (hb u).ne' (add_left_cancel h))
    (fun u x _ => by
      have h : HasFDerivAt (θ u) (b u • ContinuousLinearMap.id ℝ E3) x :=
        ((hasFDerivAt_id x).const_smul (b u)).const_add _
      rw [h.fderiv]
      exact fun p q h => smul_right_injective E3 (hb u).ne' h)
    (fun x _ => by simp [θ, b, σ]) (isCompact_closedBall (0 : E3) R) (subset_univ _)
  exact ⟨ψ, C, hC, hfix, fun x hx => by simp [hend x hx, θ, b, σ]⟩

end CGP

end
