/-
A surgery presentation in which a block is a piece of a vertical plane.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Block
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Ambient
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.ChartSurgery
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Placement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SurgerySum

/-!
# A block in a surgery presentation

A block of a closed connected oriented manifold is the image, under a surgery map of a link in
space, of a holed rectangle in a vertical half-plane: near the rectangle the link consists of the
straight lines through the holes.

## Main results

* `FieldTheoryResults.Orbifold.exists_surgeryMap_move`: a surgery map carried along a map of space.
* `FieldTheoryResults.Orbifold.exists_spaceSurgery`: the presentation.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Knot (Link Tube stereoInv)
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N}

/-- **A surgery map carried along a map of space.**  An embedding of space with positive Jacobian
carries the link, and the surgery map follows on a given compact set. -/
theorem exists_surgeryMap_move {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {T : Tube L.toSphere}
    {p q : Fin m → ℤ} {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}
        (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o σ)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hs : ContDiff ℝ ∞ F)
        (hi : Injective F) (hdet : ∀ x, 0 < (fderiv ℝ F x).det)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T' : Tube L'.toSphere)
        (σ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T' p q o σ' ∧
          (∀ c t, L' c t = F (L c t)) ∧
      (∀ c, (T'.corePair c).sphereLinkingNumber 0 1 = (T.corePair c).sphereLinkingNumber 0 1) ∧
      ∀ x ∈ S, σ' (stereoInv (F x)) = σ (stereoInv x) := by
  have hc : IsCompact (S ∪ ⋃ c, range (L c)) := hS.union (isCompact_iUnion fun c =>
    (L.periodic c).compact_of_continuous Real.two_pi_pos.ne' (L.contDiff c).continuous)
  obtain ⟨R, hR, hbd⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨Ξ, hΞo, hΞ⟩ := exists_sphereDiffeomorph hs hi hdet hR
  obtain ⟨L', hL', -⟩ := Link.exists_toSphere_eq (L.toSphere.mapDiffeo Ξ) fun c t => by
    show Ξ (stereoInv (L c t)) ≠ _
    rw [hΞ _ (hbd _ (Or.inr (mem_iUnion.2 ⟨c, t, rfl⟩)))]
    exact Knot.stereoInv_ne_spherePole _
  have hval : ∀ c t, L' c t = F (L c t) := fun c t => Knot.stereoInv_injective <| by
    rw [show stereoInv (L' c t) = L'.toSphere c t from rfl, hL']
    exact hΞ _ (hbd _ (Or.inr (mem_iUnion.2 ⟨c, t, rfl⟩)))
  obtain ⟨T', hT'⟩ : ∃ T' : Tube L'.toSphere, ∀ c x, T' c x = Ξ (T c x) := by
    rw [hL']
    exact ⟨T.mapDiffeo Ξ, fun _ _ => rfl⟩
  refine ⟨L', T', σ ∘ Ξ.symm, isSurgeryMap_comp_symm hσ Ξ
    (hΞo.of_inverse Ξ.apply_symm_apply (Ξ.mdifferentiable (by simp))
      (Ξ.symm.mdifferentiable (by simp))) hΞo T' hT', hval, fun c => ?_, fun x hx => ?_⟩
  · rw [show T'.corePair c = (T.corePair c).mapDiffeo Ξ from Link.ext fun j t => hT' c _,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ξ hΞo]
  · rw [comp_apply, ← hΞ x (hbd x (Or.inl hx)), Ξ.symm_apply_apply]

/-- The half turn that puts the holed rectangle with `g` holes in the half-plane at the angle `0`,
the radii in `[1, g + 1]`. -/
def blockTurn (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(g : ℝ) + 1 / 2 - x 0, x 1, -(x 2)]

/-- The half turn is an involution. -/
theorem blockTurn_blockTurn (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : blockTurn g (blockTurn g x) = x
    := by
  ext k
  fin_cases k <;> simp [blockTurn]

/-- The half turn is smooth. -/
theorem contDiff_blockTurn (g : ℕ) : ContDiff ℝ ∞ (blockTurn g) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [blockTurn] <;> fun_prop

/-- The half turn keeps the orientation. -/
theorem det_blockTurn_pos (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : 0 <
    (fderiv ℝ (blockTurn g) x).det := by
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3))
    (Matrix.diagonal ![-1, 1, -1]) with hA
  have hcomp : ∀ (v : EuclideanSpace ℝ (Fin 3)) k, A v k = ![-1, 1, -1] k * v k := fun v k => by
    simp [hA, Matrix.mulVec_diagonal]
  have h : HasFDerivAt (blockTurn g) A x := by
    have he : blockTurn g = fun y => A y + !₂[(g : ℝ) + 1 / 2, 0, 0] := by
      funext y
      ext k
      fin_cases k <;> simp [blockTurn, hcomp, sub_eq_neg_add]
    rw [he]
    exact A.hasFDerivAt.add_const _
  rw [h.fderiv, ContinuousLinearMap.det, hA, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **The presentation.**  A block is the image of the turned holed rectangle under a surgery map
of a link with blackboard coefficients `0 / 1`, which near the rectangle runs straight up through
the holes, through distinct components. -/
theorem exists_spaceSurgery {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsBlock o g e) :
    ∃ (m : ℕ) (L : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) m)
        (T : Tube L.toSphere) (σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (i : Fin g → Fin m),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ ∧ Injective i ∧
      (∀ c t, L c t 0 ∈ Icc ((1 : ℝ) - 1 / 2) ((g : ℝ) + 1 + 1 / 2) → |L c t 1| ≤ 1 / 2 →
        |L c t 2| ≤ (1 / 2 : ℝ) + 1 / 2 → L c t 2 = 0 ∧
          ∃ j : Fin g, L c t 0 = (g : ℝ) + 1 / 2 - (j : ℕ) ∧ c = i j ∧ 0 < deriv (L c) t 1) ∧
      (∀ j : Fin g, ∃ t, L (i j) t = !₂[(g : ℝ) + 1 / 2 - (j : ℕ), 0, 0]) ∧
      ∀ x ∈ holedRect g, σ (stereoInv !₂[(g : ℝ) + 1 / 2 - x 0, 0, -(x 2)]) = e x := by
  classical
  obtain ⟨d₀, hd₀, hinj₀, he₀⟩ := he
  set V : Set (EuclideanSpace ℝ (Fin 3)) := thickening d₀ (holedRect g)
  have hVo : IsOpen V := isOpen_thickening
  obtain ⟨Lb, Tb, σb, b, Kb, hKb, hKbV, hσb, hbo, hTb, hidb, hbox, hmeet, hrun, hrect⟩ :=
    exists_slamBlock g hd₀
  have hLbK : ∀ c t, Lb c t ∈ Kb := fun c t => by
    obtain ⟨y, hy, hye⟩ := hTb c ⟨(t, 0), Tb.core c t⟩
    exact Knot.stereoInv_injective hye ▸ hy
  set lo : Fin 3 → ℝ := ![-1, -1, -1] with hlo
  set hi : Fin 3 → ℝ := ![(g : ℝ), 1, 1] with hhi
  have hlt : ∀ k, lo k < hi k := fun k => by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    fin_cases k <;> simp [hlo, hhi]
    linarith
  have hbx : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, x k ∈ Icc (lo k) (hi k)) ↔ x ∈ markedBox g := fun
      x => by
    simp [markedBox, hlo, hhi, Fin.forall_fin_succ, abs_le]
  have hboxV : ∀ x ∈ markedBox g, b x ∈ V := fun x hx => hKbV (hbox ⟨x, hx, rfl⟩)
  have hrectbox : ∀ x ∈ holedRect g, x ∈ markedBox g := fun x ⟨h1, h0, h2, _⟩ =>
    ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by simp [h1],
      abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  -- a surgery presentation, and the block moved off its cores
  obtain ⟨-, -, -, m₀, -, L₀, T₀, σ₀, -, -, hσ₀, -⟩ := exists_isXBraidSurgery_punit o
  set A : Set (EuclideanSpace ℝ (Fin 3)) := {y | stereoInv y ∈ L₀.toSphere.complement} with hA
  have hAo : IsOpen A := L₀.toSphere.complement.2.preimage Knot.contMDiff_stereoInv.continuous
  set F : EuclideanSpace ℝ (Fin 3) → N := fun y => σ₀ (stereoInv y) with hF
  have hFl : ∀ y ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F y ∧
      ((Manifold.Orientation.euclidean 3)).PreservesAt o F y := fun y hy => by
    obtain ⟨h1, h2⟩ := hσ₀.contMDiffAt_preservesAt hy
    have h3 : ((Manifold.Orientation.euclidean 3)).PreservesAt o F y := h2.comp
        (Knot.preserves_stereoInv y)
      (h1.mdifferentiableAt (by simp)) (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
      (by simp) BoundarylessManifold.isInteriorPoint ?_
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt h3), h3⟩
    filter_upwards [hAo.mem_nhds hy] with z hz
    exact (hσ₀.contMDiffAt_preservesAt hz).1.comp z Knot.contMDiff_stereoInv.contMDiffAt
  have hFi : InjOn F A := fun y hy z hz h =>
    Knot.stereoInv_injective (hσ₀.injOn hy hz h)
  have hσ₀' := hσ₀
  obtain ⟨-, -, h₀, r₀, s₀, hemb, -, -, hh₀, -, hcov, -, hglue, -, -⟩ := hσ₀'
  set Z : Set N := (range fun y : L₀.toSphere.complement => σ₀ y)ᶜ ∪
    σ₀ '' ({Knot.spherePole} ∩ L₀.toSphere.complement) with hZ
  have hZc : IsClosed Z := hemb.isOpen_range.isClosed_compl.union
    (((finite_singleton _).inter_of_left _).image _).isClosed
  have hZF : ∀ y ∉ Z, ∃ v ∈ A, F v = y := fun y hy => by
    rw [hZ, mem_union, not_or, notMem_compl_iff] at hy
    obtain ⟨⟨z, rfl⟩, hy2⟩ := hy
    have hne : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ Knot.spherePole := fun h => hy2
        ⟨z, ⟨h, z.2⟩, rfl⟩
    have hz := Knot.stereoInv_stereoProj_of_ne_spherePole hne
    exact ⟨_, show stereoInv _ ∈ L₀.toSphere.complement by rw [hz]; exact z.2, congrArg σ₀ hz⟩
  let γZ : Option (Fin m₀) → ℝ → N := fun c t =>
    c.elim (σ₀ Knot.spherePole) fun c => h₀ c (t, 0)
  have hγZ : ∀ c, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γZ c) := fun c => by
    cases c with
    | none => exact contMDiff_const
    | some c => exact (hh₀ c).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hZγ : Z ⊆ ⋃ c, range (γZ c) := by
    rintro y (hy | ⟨z, ⟨rfl, -⟩, rfl⟩)
    · rcases (hcov ▸ mem_univ y : y ∈ _) with h | h
      · exact absurd h hy
      obtain ⟨c, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne w 0 with rfl | hw
      · exact mem_iUnion.2 ⟨some c, t, rfl⟩
      refine absurd ⟨⟨_, T₀.mem_complement c (w.arg + (s₀ c : ℝ) * t) (Complex.exp_ne_zero
        ((Real.log ‖w‖ : ℂ) + (((r₀ c : ℝ) * t : ℝ) : ℂ) * Complex.I))⟩, ?_⟩ hy
      have h1 := hglue c ⟨_, T₀.mem_complement c (w.arg + (s₀ c : ℝ) * t) (Complex.exp_ne_zero
        ((Real.log ‖w‖ : ℂ) + (((r₀ c : ℝ) * t : ℝ) : ℂ) * Complex.I))⟩ t (Real.log ‖w‖) w.arg
        (by simp)
      have hexp : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
          Complex.norm_mul_exp_arg_mul_I]
      exact h1.trans (congrArg (fun u => h₀ c (t, u)) hexp)
    · exact mem_iUnion.2 ⟨none, 0, rfl⟩
  have hne : Zᶜ.Nonempty := by
    obtain ⟨z, hz, hzp⟩ : ∃ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, z ∈ L₀.toSphere.complement
        ∧ z ≠ Knot.spherePole := by
      rcases isEmpty_or_nonempty (Fin m₀) with h | ⟨⟨c⟩⟩
      · exact ⟨stereoInv 0, (Link.mem_complement _ _).2 fun c => h.elim c,
          Knot.stereoInv_ne_spherePole 0⟩
      by_cases h : T₀ c (0, 1) = Knot.spherePole
      · refine ⟨T₀ c (0, 2), T₀.mem_complement c 0 two_ne_zero, fun h2 => ?_⟩
        have := (T₀.injective (h.trans h2.symm)).2.1
        norm_num at this
      · exact ⟨_, T₀.mem_complement c 0 one_ne_zero, h⟩
    refine ⟨σ₀ z, fun hz' => ?_⟩
    rcases hz' with h | ⟨z', ⟨rfl, hz'⟩, h⟩
    · exact h ⟨⟨z, hz⟩, rfl⟩
    · exact hzp (hσ₀.injOn hz hz' h.symm)
  obtain ⟨Φ, hΦo, hΦL, hΦbox⟩ := exists_diffeomorph_avoid hVo hinj₀ he₀ b hbo hlt
    (fun x hx => hboxV x ((hbx x).1 hx)) Lb (fun c t => hKbV (hLbK c t)) hZc hγZ hZγ hne
  set e₂ : EuclideanSpace ℝ (Fin 3) → N := Φ ∘ e with he₂
  have hinj₂ : InjOn e₂ V := fun x hx y hy h => hinj₀ hx hy (Φ.injective h)
  have he₂l : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e₂ x ∧
      ((Manifold.Orientation.euclidean 3)).PreservesAt o e₂ x :=
    fun x hx => ⟨IsLocalDiffeomorphAt.comp (hf := (he₀ x hx).1)
      (hg := Φ.isLocalDiffeomorph (e x)), (hΦo (e x)).comp (he₀ x hx).2
        (Φ.mdifferentiable (by simp) (e x)) ((he₀ x hx).1.mdifferentiableAt (by simp))⟩
  -- the slam of the block as a second surgery
  obtain ⟨L', T', gb, hgb, hL', -, hgbx⟩ :=
    exists_surgeryMap_chart hσb hKb hVo hKbV hTb hidb hinj₂ he₂l
  obtain ⟨U, CU, hU, hCU, hCUZ, hUC⟩ := exists_thin_tube hgb hZc fun c t => by
    rw [hL']; exact hΦL c t
  have hCUr : CU ⊆ range fun y : L₀.toSphere.complement => σ₀ y := fun y hy => by
    by_contra h
    exact hCUZ.notMem_of_mem_left hy (Or.inl h)
  set CY : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.val ''
      ((fun y : L₀.toSphere.complement => σ₀ y) ⁻¹' CU) with hCY
  have hCYc : IsCompact CY :=
    (hemb.isInducing.isCompact_preimage' hCU hCUr).image continuous_subtype_val
  obtain ⟨T₁, C₁, hT₁, -, hC₁, hT₁C⟩ := exists_thin_tube hσ₀ hCYc.isClosed fun c t => by
    rintro ⟨y, -, hy⟩
    exact (Link.mem_complement _ _).1 y.2 c t hy.symm
  obtain ⟨LS, TS, hS, hLS₀, hLS⟩ := exists_surgeryMap_sum hT₁ hU
    (fun j x => by obtain ⟨⟨y, hy⟩, e'⟩ := hCUr (hUC j x); exact ⟨y, hy, e'⟩)
    (fun c x j x' hx h => hC₁.notMem_of_mem_left (hT₁C c x)
        ⟨⟨_, hx⟩, show σ₀ _ ∈ CU from h.symm ▸ hUC j x', rfl⟩)
  have h₀mem : ∀ c t, ∃ y ∈ L₀.toSphere.complement,
      σ₀ y = e₂ (Lb c t) ∧ LS (Fin.natAdd m₀ c) t = y := fun c t =>
    ⟨_, (hLS c t).1, (hLS c t).2.trans (hL' c t), rfl⟩
  have hSpole : ∀ c t, LS c t ≠ Knot.spherePole := by
    refine Fin.addCases (fun c t => ?_) fun c t h => ?_
    · rw [hLS₀ c t]
      exact Knot.stereoInv_ne_spherePole _
    · obtain ⟨y, hy, hye, rfl⟩ := h₀mem c t
      exact hΦL c t (show e₂ (Lb c t) ∈ Z from Or.inr ⟨_, ⟨h, hy⟩, hye⟩)
  obtain ⟨L, hL, -⟩ := Link.exists_toSphere_eq LS hSpole
  subst hL
  have hnat : ∀ c t, L (Fin.natAdd m₀ c) t ∈ A ∧ F (L (Fin.natAdd m₀ c) t) = e₂ (Lb c t) :=
    fun c t => ⟨(hLS c t).1, (hLS c t).2.trans (hL' c t)⟩
  -- the box in space
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | b x ∈ V ∧ e₂ (b x) ∉ Z} with hW
  have hWo : IsOpen W := by
    have hc : ContinuousOn e₂ V := fun x hx =>
      (he₂l x hx).1.contMDiffAt.continuousAt.continuousWithinAt
    exact (hc.isOpen_inter_preimage hVo hZc.isOpen_compl).preimage b.continuous
  set γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => invFunOn F A (e₂ (b x))
      with hγ
  have hγA : ∀ x ∈ W, γ x ∈ A ∧ F (γ x) = e₂ (b x) := fun x hx => invFunOn_pos (hZF _ hx.2)
  have hγl : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ γ x ∧
      ((Manifold.Orientation.euclidean 3)).PreservesAt (Manifold.Orientation.euclidean 3) γ x :=
    fun x hx => by
      obtain ⟨hxA, hxF⟩ := hγA x hx
      have hl := Manifold.isLocalDiffeomorphAt_invFunOn hAo hFi hxA (hFl _ hxA).1
      have hp : o.PreservesAt (Manifold.Orientation.euclidean 3) (invFunOn F A) (F (γ x)) := by
        refine Manifold.Orientation.PreservesAt.of_comp_right (hFl _ hxA).2 ?_
          (hl.mdifferentiableAt (by simp)) ((hFl _ hxA).1.mdifferentiableAt (by simp))
        exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
          (eventually_of_mem (hAo.mem_nhds hxA) fun z hz => (hFi.leftInvOn_invFunOn hz).symm)
      rw [hxF] at hl hp
      have hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e₂ ∘ b) x :=
        IsLocalDiffeomorphAt.comp (hf := b.isLocalDiffeomorph x) (hg := (he₂l _ hx.1).1)
      have hpb : ((Manifold.Orientation.euclidean 3)).PreservesAt o (e₂ ∘ b) x :=
          (he₂l _ hx.1).2.comp (hbo x)
        ((he₂l _ hx.1).1.mdifferentiableAt (by simp)) (b.mdifferentiable (by simp) x)
      exact ⟨IsLocalDiffeomorphAt.comp (hf := hb) (hg := hl),
        Manifold.Orientation.PreservesAt.comp (f := e₂ ∘ b) (x := x) hp hpb
          (hl.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))⟩
  have hγi : InjOn γ W := fun x hx y hy h => b.injective (hinj₂ hx.1 hy.1 (by
    calc e₂ (b x) = F (γ x) := (hγA x hx).2.symm
      _ = F (γ y) := by rw [h]
      _ = e₂ (b y) := (hγA y hy).2))
  have hboxW : ∀ x ∈ markedBox g, x ∈ W := fun x hx => ⟨hboxV x hx, hΦbox x ((hbx x).2 hx)⟩
  obtain ⟨j, hjl, hji, hjo, hjW, hjbox⟩ := exists_boxBall (o := (Manifold.Orientation.euclidean 3))
      hWo hlt
    (fun x hx => hboxW x ((hbx x).1 hx)) (e := id) (injOn_id _) fun x _ =>
      ⟨(Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
        Manifold.Orientation.preservesAt_id _ x⟩
  simp only [id, image_id'] at hjW hjbox
  let At : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨blockTurn g, blockTurn g, blockTurn_blockTurn g, blockTurn_blockTurn g⟩,
      (contDiff_blockTurn g).contMDiff, (contDiff_blockTurn g).contMDiff⟩
  obtain ⟨D, hDo, -, hD⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
      (Manifold.Orientation.euclidean 3)
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (i := fun v => γ (j v)) (i' := fun v => blockTurn g (j v))
    (fun v => IsLocalDiffeomorphAt.comp (hf := hjl v) (hg := (hγl _ (hjW v)).1))
    (fun v v' h => hji (hγi (hjW v) (hjW v') h))
    (fun v => (hγl _ (hjW v)).2.comp (hjo v)
      ((hγl _ (hjW v)).1.mdifferentiableAt (by simp)) ((hjl v).mdifferentiableAt (by simp)))
    (fun _ => mem_univ _)
    (fun v => IsLocalDiffeomorphAt.comp (hf := hjl v) (hg := At.isLocalDiffeomorph (j v)))
    (fun v v' h => hji (At.injective h))
    (fun v => (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (det_blockTurn_pos g (j v))).comp (hjo v)
      (At.mdifferentiable (by simp) (j v)) ((hjl v).mdifferentiableAt (by simp)))
    (fun _ => mem_univ _)
  have hDγ : ∀ x ∈ markedBox g, D (γ x) = blockTurn g x := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hjbox x ((hbx x).2 hx)
    exact hD v hv
  obtain ⟨L₁, T₁', σ₁, hσ₁, hL₁, -, hσ₁x⟩ :=
    exists_surgeryMap_move (hS.comp_diffeomorph Φ.symm
        (hΦo.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
          (Φ.symm.mdifferentiable (by simp))))
      D.contMDiff.contDiff D.injective
      (fun x => Manifold.Orientation.det_pos_of_preservesAt_euclidean
          (hDo (Manifold.Orientation.euclidean 3) x))
      ((isCompact_Icc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous).image_of_continuousOn
        (f := γ) (s := (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Icc lo hi) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := hx
          exact (hγl _ (hboxW _ ((hbx _).1 fun k => ⟨hy.1 k, hy.2 k⟩))).1.contMDiffAt.continuousAt
            |>.continuousWithinAt)
  have hcoef₀ : Fin.append (0 : Fin m₀ → ℤ) (0 : Fin (g + g) → ℤ) = 0 := by
    funext c; induction c using Fin.addCases <;> simp
  have hcoef₁ : Fin.append (1 : Fin m₀ → ℤ) (1 : Fin (g + g) → ℤ) = 1 := by
    funext c; induction c using Fin.addCases <;> simp
  rw [hcoef₀, hcoef₁] at hσ₁
  -- the straight lines through the holes
  have hline : ∀ (i : Fin g) (s : ℝ), |s| ≤ 1 / 2 →
      (!₂[((i : ℕ) : ℝ), s, 0] : EuclideanSpace ℝ (Fin 3)) ∈ markedBox g := fun i s hs => by
    have : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast i.isLt.le
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    refine ⟨⟨by simp; linarith, by simp⟩, ?_, by simp⟩
    simp; linarith
  have hlink : ∀ (i : Fin g) (s : ℝ), |s| ≤ 1 / 2 → ∀ t,
      Lb (Fin.natAdd g i) t = b !₂[((i : ℕ) : ℝ), s, 0] →
      L₁ (Fin.natAdd m₀ (Fin.natAdd g i)) t = blockTurn g !₂[((i : ℕ) : ℝ), s, 0] := by
    intro i s hs t ht
    rw [hL₁, ← hDγ _ (hline i s hs)]
    refine congrArg D (hFi (hnat _ t).1 (hγA _ (hboxW _ (hline i s hs))).1 ?_)
    rw [(hnat _ t).2, (hγA _ (hboxW _ (hline i s hs))).2, ht]
  refine ⟨m₀ + (g + g), L₁, T₁', σ₁, fun i => Fin.natAdd m₀ (Fin.natAdd g i), hσ₁,
    fun a c h => Fin.natAdd_injective g g (Fin.natAdd_injective (g + g) m₀ h), ?_, ?_, ?_⟩
  · intro c t h0 h1 h2
    set x : EuclideanSpace ℝ (Fin 3) := blockTurn g (L₁ c t) with hx
    have hx0 : x 0 = (g : ℝ) + 1 / 2 - L₁ c t 0 := by simp [hx, blockTurn]
    have hx1 : x 1 = L₁ c t 1 := by simp [hx, blockTurn]
    have hx2 : x 2 = -(L₁ c t 2) := by simp [hx, blockTurn]
    have hxbox : x ∈ markedBox g := by
      refine ⟨⟨by linarith [h0.2], by linarith [h0.1]⟩, by rw [hx1]; linarith, ?_⟩
      rw [hx2, abs_neg]; linarith
    have hLγ : L c t = γ x := D.injective <| by
      show D (L c t) = D (γ x)
      rw [← hL₁, hDγ x hxbox, hx, blockTurn_blockTurn]
    obtain ⟨hxA, hxF⟩ := hγA x (hboxW x hxbox)
    induction c using Fin.addCases with
    | left c =>
      refine absurd ?_ ((Link.mem_complement _ _).1 (show stereoInv (γ x) ∈ _ from hxA) c t)
      rw [← hLγ]
      exact (hLS₀ c t).symm
    | right k =>
      rw [← hLγ, (hnat k t).2] at hxF
      have hb' : Lb k t = b x := hinj₂ (hKbV (hLbK k t)) (hboxW x hxbox).1 hxF
      obtain ⟨i, s, his⟩ := hmeet k t (hb' ▸ ⟨x, hxbox, rfl⟩)
      have hxv : x = !₂[((i : ℕ) : ℝ), s, 0] := b.injective (hb'.symm.trans his)
      have hs : s = L₁ (Fin.natAdd m₀ k) t 1 := by rw [← hx1, hxv]; simp
      have hs' : |s| ≤ 1 / 2 := hs ▸ h1
      obtain ⟨t', ht', hder⟩ := hrun i s ⟨by linarith [(abs_le.1 hs').1],
        by linarith [(abs_le.1 hs').2]⟩
      obtain ⟨rfl, z, hz⟩ := Lb.injective' _ _ _ _ (ht'.trans his.symm)
      refine ⟨?_, i, ?_, rfl, ?_⟩
      · have := hx2
        rw [hxv] at this
        simpa using this.symm
      · have := hx0
        rw [hxv] at this
        simp only [Matrix.cons_val_zero] at this
        linarith
      · set fb : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => b.symm (Lb (Fin.natAdd g i) u) with hfb
        have hfbs : ContDiff ℝ ∞ fb := b.symm.contMDiff.contDiff.comp (Lb.contDiff _)
        have hfbp : Periodic fb (2 * Real.pi) := (Lb.periodic _).comp b.symm
        have hder' : 0 < deriv fb t 1 := by
          have hp : (fun u => fb (u + (z : ℝ) * (2 * Real.pi))) = fb :=
            funext fun u => hfbp.int_mul z u
          have h := deriv_comp_add_const fb ((z : ℝ) * (2 * Real.pi)) t
          rw [hp] at h
          rw [h, show t + (z : ℝ) * (2 * Real.pi) = t' by linarith]
          exact hder
        have hfb0 : fb t = x := (congrArg b.symm hb').trans (b.symm_apply_apply x)
        have hpr : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ f t →
            deriv (fun u => f u 1) t = deriv f t 1 := fun f hf =>
          ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
              ℝ).hasFDerivAt.comp_hasDerivAt t
            hf.hasDerivAt).deriv
        have hev : (fun u => L₁ (Fin.natAdd m₀ (Fin.natAdd g i)) u 1) =ᶠ[𝓝 t]
            fun u => fb u 1 := by
          have hc : ∀ k, Continuous fun u => fb u k := fun k =>
            (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hfbs.continuous
          filter_upwards [(hc 0).continuousAt (Ioo_mem_nhds (a := -1) (b := (g : ℝ))
              (by rw [hfb0, hxv]; simp; linarith [(Nat.cast_nonneg (i : ℕ) : (0:ℝ) ≤ _)])
              (by rw [hfb0, hxv]; simp)),
            (hc 1).continuousAt (Ioo_mem_nhds (a := -1) (b := (1 : ℝ))
              (by rw [hfb0, hxv]; simp; linarith [(abs_le.1 hs').1])
              (by rw [hfb0, hxv]; simp; linarith [(abs_le.1 hs').2])),
            (hc 2).continuousAt (Ioo_mem_nhds (a := -1) (b := (1 : ℝ))
              (by rw [hfb0, hxv]; simp) (by rw [hfb0, hxv]; simp))] with u h0 h1 h2
          have hub : fb u ∈ markedBox g :=
            ⟨⟨h0.1.le, h0.2.le⟩, abs_le.2 ⟨h1.1.le, h1.2.le⟩, abs_le.2 ⟨h2.1.le, h2.2.le⟩⟩
          show L₁ _ u 1 = fb u 1
          rw [hL₁, show L (Fin.natAdd m₀ (Fin.natAdd g i)) u = γ (fb u) from
            hFi (hnat _ u).1 (hγA _ (hboxW _ hub)).1 (by
              rw [(hnat _ u).2, (hγA _ (hboxW _ hub)).2]; simp [hfb]), hDγ _ hub]
          simp [blockTurn]
        rw [← hpr _ ((L₁.contDiff _).differentiable (by simp) t), hev.deriv_eq,
          hpr _ (hfbs.differentiable (by simp) t)]
        exact hder'
  · intro i
    obtain ⟨t, ht, -⟩ := hrun i 0 ⟨by norm_num, by norm_num⟩
    refine ⟨t, ?_⟩
    rw [hlink i 0 (by norm_num) t ht]
    ext k
    fin_cases k <;> simp [blockTurn]
  · intro x hx
    have hxb := hrectbox x hx
    obtain ⟨hx1, -⟩ := id hx
    rw [show (!₂[(g : ℝ) + 1 / 2 - x 0, 0, -(x 2)] : EuclideanSpace ℝ (Fin 3)) = blockTurn g x by
      simp [blockTurn, hx1], ← hDγ x hxb,
      hσ₁x _ ⟨x, ⟨EuclideanSpace.equiv (Fin 3) ℝ x,
        ⟨fun k => (((hbx x).2 hxb) k).1, fun k => (((hbx x).2 hxb) k).2⟩, by simp⟩, rfl⟩]
    show Φ.symm (gb (F (γ x))) = e x
    rw [(hγA x (hboxW x hxb)).2, hgbx (b x) (hbox ⟨x, hxb, rfl⟩) x
      (self_subset_thickening hd₀ _ hx) (hrect x hx).2]
    exact Φ.symm_apply_apply _

end FieldTheoryResults.Orbifold

end
