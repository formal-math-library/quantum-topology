/-
Cuts of a part of a cut piece as cuts of the piece.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Cut
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# A cut of a part is a cut of the piece

If a piece is cut into two parts and one of them is cut again, the piece is cut at the value of
the new seam: the outer new part stays, and the two others make up the other part, cut where they
meet.  The middle manifold is kept, not only up to a diffeomorphism.

## Main results

* `FloerAnalysis.Piece.IsSideVia.trans`, `IsSideVia.exists_lift`: sides of sides;
* `FloerAnalysis.Piece.IsCutVia.exists_assoc_left`, `exists_assoc_right`;
* `FloerAnalysis.Piece.IsCutVia.not_isCriticalPoint`: the level of a cut is regular;
* `FloerAnalysis.Piece.IsCut.hasIndices`: the indices of a piece are those of its parts.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' Y Z Z₁ Z₂ : BasedThreeManifold}

/-- A side of a side is a side of the piece. -/
theorem IsSideVia.trans {P : Piece X X'} {Q : Piece Y Z} {R : Piece Z₁ Z₂}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    {k : R.cob.bordism.carrier → Q.cob.bordism.carrier} {T : Set Q.cob.bordism.carrier}
    (h : P.IsSideVia Q j S) (h' : Q.IsSideVia R k T) : P.IsSideVia R (j ∘ k) (j '' T) where
  contMDiff := h.contMDiff.comp h'.contMDiff
  injective := h.injective.comp h'.injective
  injective_mfderiv x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (h'.contMDiff.mdifferentiable (by simp) x)]
    exact (h.injective_mfderiv _).comp (h'.injective_mfderiv x)
  preserves x := Orientation.PreservesAt.comp (h.preserves (k x)) (h'.preserves x)
    (h.contMDiff.mdifferentiable (by simp) _) (h'.contMDiff.mdifferentiable (by simp) x)
  range_eq := by rw [range_comp, h'.range_eq]
  reparam := by
    obtain ⟨φ, hφ, hd, hf⟩ := h.reparam
    obtain ⟨χ, hχ, hd', hf'⟩ := h'.reparam
    refine ⟨φ ∘ χ, hφ.comp hχ, fun t => ?_, fun x => (hf (k x)).trans (congrArg φ (hf' x))⟩
    rw [deriv_comp t (hφ.differentiable (by simp) _) (hχ.differentiable (by simp) t)]
    exact mul_pos (hd _) (hd' t)

/-- The boundary of a side which is a height has no critical point of the piece. -/
theorem IsSideVia.not_isCriticalPoint {P : Piece X X'} {Q : Piece Y Z}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    (h : P.IsSideVia Q j S) (hQ : Q.IsHeight) {x : Q.cob.bordism.carrier}
    (hx : (𝓡∂ 4).IsBoundaryPoint x) : ¬ IsCriticalPoint (𝓡∂ 4) P.fn (j x) := by
  intro hc
  obtain ⟨φ, hφ, hd, hf⟩ := h.reparam
  have hj : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j x := h.contMDiff.mdifferentiable (by simp) x
  have hcrit : IsCriticalPoint (𝓡∂ 4) (φ ∘ Q.fn) x := by
    rw [show φ ∘ Q.fn = P.fn ∘ j from funext fun y => (hf y).symm]
    refine ⟨hc.1.comp x hj, ?_⟩
    rw [mfderiv_comp x hc.1 hj, hc.2]
    exact ContinuousLinearMap.zero_comp _
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
    (hQ.isInteriorPoint x ((isCriticalPoint_postcomp_iff
      (hQ.contMDiff.mdifferentiable (by simp) x) (hφ.differentiable (by simp) _) (hd _).ne').1
      hcrit)) hx

/-- A side inside another side is a side of that side. -/
theorem IsSideVia.exists_lift {P : Piece X X'} {Q : Piece Y Z} {R : Piece Z₁ Z₂}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    {k : R.cob.bordism.carrier → P.cob.bordism.carrier} {T : Set P.cob.bordism.carrier}
    (h : P.IsSideVia Q j S) (h' : P.IsSideVia R k T) (hTS : T ⊆ S) (hR : R.IsHeight) :
    ∃ m : R.cob.bordism.carrier → Q.cob.bordism.carrier,
      (∀ x, j (m x) = k x) ∧ Q.IsSideVia R m (j ⁻¹' T) := by
  have hm : ∀ x, ∃ y, j y = k x := fun x =>
    h.range_eq.ge (hTS (h'.range_eq.le (mem_range_self x)))
  choose m hm using hm
  have hms : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ m :=
    HalfSpace.contMDiff_lift h.contMDiff h.injective h.injective_mfderiv h'.contMDiff hm
  obtain ⟨φ, hφ, hd, hf⟩ := h.reparam
  obtain ⟨χ, hχ, hd', hf'⟩ := h'.reparam
  refine ⟨m, hm, hms, fun x y e => h'.injective (by rw [← hm, ← hm, e]), fun x => ?_, fun x => ?_,
    ?_, ?_⟩
  · refine Injective.of_comp (f := mfderiv (𝓡∂ 4) (𝓡∂ 4) j (m x)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (hms.mdifferentiable (by simp) x), show j ∘ m = k from funext hm]
    exact h'.injective_mfderiv x
  · refine Orientation.PreservesAt.of_comp_left (g := j) (h.preserves (m x)) ?_
      (h.contMDiff.mdifferentiable (by simp) _) (hms.mdifferentiable (by simp) x)
    rw [show j ∘ m = k from funext hm]
    exact h'.preserves x
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      exact h'.range_eq.le ⟨x, (hm x).symm⟩
    · obtain ⟨x, hx⟩ := h'.range_eq.ge hy
      exact ⟨x, h.injective ((hm x).trans hx)⟩
  -- the change of the values
  have hval : ∀ x, φ (Q.fn (m x)) = χ (R.fn x) := fun x => by rw [← hf, hm, hf']
  have h0 := hval (R.cob.bordism.inEnd Z₁.basepoint)
  have h1 := hval (R.cob.bordism.outEnd Z₂.basepoint)
  rw [hR.apply_inEnd] at h0
  rw [hR.apply_outEnd] at h1
  obtain ⟨θ, ⟨hθ, hθd, -⟩, -, -, hθeq⟩ := MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos
    hχ hφ zero_le_one
    ((strictMono_of_deriv_pos hd).le_iff_le.1
      (by rw [h0, h1]; exact (strictMono_of_deriv_pos hd').monotone zero_le_one))
    (fun t _ => hd' t) (fun t _ => hd t) h0.symm h1.symm
  exact ⟨θ, hθ, hθd, fun x => (strictMono_of_deriv_pos hd).injective
    ((hval x).trans (hθeq _ (hR.mem_Icc x)))⟩

/-- An immersed copy of a closed manifold in a side is one in the piece. -/
theorem IsSideVia.immersion_comp {P : Piece X X'} {Q : Piece Y Z}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    (h : P.IsSideVia Q j S) {L : BasedThreeManifold} {ι : L.carrier → Q.cob.bordism.carrier}
    (hι : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ι) (hi : Injective ι)
    (hd : ∀ z, Injective (mfderiv (𝓡 3) (𝓡∂ 4) ι z)) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (j ∘ ι) ∧ Topology.IsEmbedding (j ∘ ι) ∧
      ∀ z, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ ι) z) :=
  ⟨h.contMDiff.comp hι,
    ((h.contMDiff.comp hι).continuous.isClosedEmbedding (h.injective.comp hi)).isEmbedding,
    fun z => by
      rw [mfderiv_comp z (h.contMDiff.mdifferentiable (by simp) _)
        (hι.mdifferentiable (by simp) z)]
      exact (h.injective_mfderiv _).comp (hd z)⟩

/-- **A cut of the lower part is a cut of the piece** at the value of the new seam. -/
theorem IsCutVia.exists_assoc_left {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'}
    {C : Piece X Z} {D : Piece Z Y} {v a : ℝ}
    {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier}
    {k₁ : C.cob.bordism.carrier → A.cob.bordism.carrier}
    {k₂ : D.cob.bordism.carrier → A.cob.bordism.carrier}
    (hP : P.IsHeight) (hA : A.IsHeight) (hB : B.IsHeight) (hC : C.IsHeight) (hD : D.IsHeight)
    (h : P.IsCutVia A B v j₁ j₂) (h' : A.IsCutVia C D a k₁ k₂) :
    ∃ (E : Piece Z X') (l₂ : E.cob.bordism.carrier → P.cob.bordism.carrier) (b : ℝ)
      (m₁ : D.cob.bordism.carrier → E.cob.bordism.carrier)
      (m₂ : B.cob.bordism.carrier → E.cob.bordism.carrier),
      E.IsHeight ∧
      P.IsCutVia C E (P.fn (j₁ (k₁ (C.cob.bordism.outEnd Z.basepoint)))) (j₁ ∘ k₁) l₂ ∧
      E.IsCutVia D B b m₁ m₂ := by
  obtain ⟨φ, -, hd, hf⟩ := h.left.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hu : P.fn (j₁ (k₁ (C.cob.bordism.outEnd Z.basepoint))) = φ a := by rw [hf, h'.fn_seam]
  have hv : v = φ 1 := by
    rw [← h.fn_seam Y.basepoint, hf, hA.apply_outEnd]
  rw [hu]
  set u := φ a
  have huv : u < v := by
    have ha1 : a ≤ 1 := (h'.fn_seam Z.basepoint).symm.trans_le (hA.mem_Icc _).2
    rcases ha1.eq_or_lt with rfl | hlt
    · obtain ⟨q, hq⟩ := (hA.eq_one_iff _).1 (h'.fn_seam Z.basepoint)
      rw [← h'.apply_outEnd, h'.seam] at hq
      have := congrArg D.fn (h'.right.injective hq)
      rw [hD.apply_inEnd, hD.apply_outEnd] at this
      exact absurd this one_ne_zero
    · exact hv ▸ hm hlt
  -- the two new sides
  have hjC := h.left.trans h'.left
  have hjD := h.left.trans h'.right
  have hsubC : j₁ '' {x | A.fn x ≤ a} = {x | P.fn x ≤ u} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hf w).trans_le (hm.monotone hw)
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ :=
        h.left.range_eq.ge (le_trans (show P.fn x ≤ u from hx) huv.le)
      exact ⟨w, hm.le_iff_le.1 ((hf w).symm.trans_le hx), rfl⟩
  rw [hsubC] at hjC
  have hsubD : j₁ '' {x | a ≤ A.fn x} = {x | u ≤ P.fn x ∧ P.fn x ≤ v} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hm.monotone hw).trans (hf w).ge, h.left.range_eq.le (mem_range_self w)⟩
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hx.2
      exact ⟨w, hm.le_iff_le.1 (hx.1.trans_eq (hf w)), rfl⟩
  rw [hsubD] at hjD
  -- the level and the sides
  have hlevel : range (fun z => j₁ (k₁ (C.cob.bordism.outEnd z))) = {x | P.fn x = u} := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun x (hx : P.fn x = u) => ?_
    · show P.fn _ = u
      rw [hf, h'.fn_seam]
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge (hx.le.trans huv.le)
      obtain ⟨z, hz⟩ := (h'.range_seam hC).ge (hm.injective ((hf w).symm.trans hx))
      exact ⟨z, congrArg j₁ hz⟩
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne (hu ▸ (hP.mem_Icc _).1) fun e => ?_
    obtain ⟨q, hq⟩ := (hP.eq_zero_iff _).1 (hu.trans e.symm)
    rw [← h.apply_inEnd, ← h'.apply_inEnd] at hq
    have := congrArg C.fn (h'.left.injective (h.left.injective hq))
    rw [hC.apply_inEnd, hC.apply_outEnd] at this
    exact zero_ne_one this
  have hu1 : u < 1 := huv.trans_le (h.fn_seam Y.basepoint ▸ (hP.mem_Icc _).2)
  have hreg : ∀ x, P.fn x = u → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx => by
    obtain ⟨z, rfl⟩ := hlevel.ge hx
    refine hjC.not_isCriticalPoint hC ?_
    show C.cob.bordism.outEnd z ∈ (𝓡∂ 4).boundary C.cob.bordism.carrier
    rw [← C.cob.bordism.range_sumElim_ends]
    exact ⟨.inr z, rfl⟩
  have hL : IsConnected {x | P.fn x = u} :=
    hlevel ▸ isConnected_range (hjC.contMDiff.continuous.comp C.cob.bordism.outEnd.continuous)
  have hS₁ : IsConnected {x | P.fn x ≤ u} :=
    hjC.range_eq ▸ isConnected_range hjC.contMDiff.continuous
  have hS₂ : IsConnected {x | u ≤ P.fn x} := by
    rw [show {x | u ≤ P.fn x} = range (j₁ ∘ k₂) ∪ range j₂ by
      rw [hjD.range_eq, h.right.range_eq]
      ext x
      exact ⟨fun hx => (le_total (P.fn x) v).imp (fun e => ⟨hx, e⟩) id,
        fun hx => hx.elim (·.1) huv.le.trans⟩]
    refine IsConnected.union ⟨j₁ (A.cob.bordism.outEnd Y.basepoint), ?_, ?_⟩
      (isConnected_range hjD.contMDiff.continuous) (isConnected_range h.right.contMDiff.continuous)
    · exact ⟨_, congrArg j₁ (h'.apply_outEnd Y.basepoint)⟩
    · exact ⟨_, (h.seam Y.basepoint).symm⟩
  -- the half arcs
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := h.homotopic
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := h'.homotopic
  let α : Path (P.cob.bordism.inEnd X.basepoint) (j₁ (k₁ (C.cob.bordism.outEnd Z.basepoint))) :=
    (a₁.map h.left.contMDiff.continuous).cast (h.apply_inEnd _).symm rfl
  let β := b₁.map h.left.contMDiff.continuous
  have hα : ∀ t, α t = (j₁ ∘ k₁) (C.cob.arc t) := fun t => congrArg j₁ (ha₁ t)
  have hβ : ∀ t, P.fn (β t) ∈ Icc u v := fun t => by
    show P.fn (j₁ (b₁ t)) ∈ _
    rw [hb₁]
    exact hjD.range_eq.le (mem_range_self _)
  have hαβ : (α.trans β).Homotopic a₀ := by
    have e₁ : α.trans β = ((a₁.trans b₁).map h.left.contMDiff.continuous).cast
        (h.apply_inEnd _).symm rfl := by
      ext t
      simp only [α, β, Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> rfl
    have e₂ : a₀ = (A.cob.arc.map h.left.contMDiff.continuous).cast
        (h.apply_inEnd _).symm rfl := Path.ext (funext ha₀)
    rw [e₁, e₂]
    exact hab₁.map ⟨j₁, h.left.contMDiff.continuous⟩
  have hhom : (α.trans (β.trans b₀)).Homotopic P.cob.arc := by
    refine Path.Homotopic.Quotient.exact ?_
    rw [← Path.Homotopic.Quotient.eq.2 hab₀, Path.Homotopic.Quotient.mk_trans a₀ b₀,
      ← Path.Homotopic.Quotient.eq.2 hαβ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hβb : ∀ t, u ≤ P.fn ((β.trans b₀) t) := fun t => by
    have : (β.trans b₀) t ∈ range β ∪ range b₀ := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact (hβ s).1
    · exact huv.le.trans (h.right.range_eq.le ⟨_, (hb₀ s).symm⟩)
  obtain ⟨Z₀, C₀, E₀, l₁, l₂, hcut, hC₀, hE₀, hbase, hl₁, hl₂⟩ :=
    hP.exists_isCutVia hu0 hu1 hreg hL hS₁ hS₂
      (y := j₁ (k₁ (C.cob.bordism.outEnd Z.basepoint))) hu α
      (fun t => hjC.range_eq.le ⟨_, (hα t).symm⟩) (β.trans b₀) hβb hhom
  -- the middle
  obtain ⟨dC, hdC, hdCl⟩ := HalfSpace.exists_diffeomorph_of_range_eq hjC.contMDiff hjC.injective
    hjC.injective_mfderiv hjC.preserves hcut.left.contMDiff hcut.left.injective
    hcut.left.injective_mfderiv hcut.left.preserves (hjC.range_eq.trans hcut.left.range_eq.symm)
  have hsm : ∀ {W₀ W₁ : BasedThreeManifold} {Q : Piece W₀ W₁}
      {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier},
      P.IsSideVia Q j S → _ := fun {W₀ W₁ Q j S} hs =>
    hs.immersion_comp Q.cob.bordism.contMDiff_outEnd
      (fun z z' e => congrArg Prod.snd (Q.cob.bordism.injective_outCollar e))
      Q.cob.bordism.injective_mfderiv_outEnd
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq (hsm hjC).1 (hsm hcut.left).1
    (hsm hjC).2.1 (hsm hcut.left).2.1 (hsm hjC).2.2 (hsm hcut.left).2.2
    (hlevel.trans (hcut.range_seam hC₀).symm)
  have heC : ∀ z, dC (C.cob.bordism.outEnd z) = C₀.cob.bordism.outEnd (e z) := fun z =>
    hcut.left.injective ((hdCl _).trans (he z).symm)
  have he0 : e Z.basepoint = Z₀.basepoint := congrArg Prod.snd
    (C₀.cob.bordism.injective_outCollar (hcut.left.injective ((he _).trans hbase.symm)))
  let W : BordismB Z.toClosedOrientedManifold X'.toClosedOrientedManifold :=
    E₀.cob.bordism.relabelIn e (BordismB.preserves_of_outEnd_comp_eq dC hdC e heC)
  have : ConnectedSpace W.carrier := E₀.cob.connectedSpace
  let E : Piece Z X' :=
    ⟨⟨W, E₀.cob.arc.cast (congrArg E₀.cob.bordism.inEnd he0) rfl⟩, E₀.fn⟩
  have hE : E.IsHeight :=
    { contMDiff := hE₀.contMDiff
      mem_Icc := hE₀.mem_Icc
      eq_zero_iff := fun x => (hE₀.eq_zero_iff x).trans
        ⟨by
          rintro ⟨y, hy⟩
          exact ⟨e.symm y, (congrArg E₀.cob.bordism.inEnd (e.apply_symm_apply y)).trans hy⟩,
          by
          rintro ⟨y, hy⟩
          exact ⟨e y, hy⟩⟩
      eq_one_iff := hE₀.eq_one_iff
      isInteriorPoint := hE₀.isInteriorPoint
      nondegenerate := hE₀.nondegenerate }
  have hcutE : P.IsCutVia C E u (j₁ ∘ k₁) l₂ :=
    { left := hjC
      right := ⟨hcut.right.contMDiff, hcut.right.injective, hcut.right.injective_mfderiv,
        hcut.right.preserves, hcut.right.range_eq, hcut.right.reparam⟩
      apply_inEnd := fun x => (congrArg j₁ (h'.apply_inEnd x)).trans (h.apply_inEnd x)
      apply_outEnd := hcut.apply_outEnd
      seam := fun z => (he z).symm.trans (hcut.seam (e z))
      homotopic := ⟨α, β.trans b₀, hα, fun t => (hl₂ t).symm, hhom⟩ }
  -- the upper part is cut
  obtain ⟨m₁, hm₁, hs₁⟩ := hcutE.right.exists_lift hjD (fun x hx => hx.1) hD
  obtain ⟨m₂, hm₂, hs₂⟩ := hcutE.right.exists_lift h.right (fun x hx => huv.le.trans hx) hB
  obtain ⟨χ, -, hχd, hχ⟩ := hcutE.right.reparam
  have hχm : StrictMono χ := strictMono_of_deriv_pos hχd
  set b := E.fn (m₂ (B.cob.bordism.inEnd Y.basepoint))
  have hb : χ b = v := by rw [← hχ, hm₂, ← h.seam, h.fn_seam]
  have hseam : ∀ z, j₁ (k₂ (D.cob.bordism.outEnd z)) = j₂ (B.cob.bordism.inEnd z) := fun z =>
    (congrArg j₁ (h'.apply_outEnd z)).trans (h.seam z)
  have hends₁ : ∀ z, m₁ (D.cob.bordism.inEnd z) = E.cob.bordism.inEnd z := fun z =>
    hcutE.right.injective (by rw [hm₁, ← hcutE.seam, comp_apply, comp_apply, h'.seam])
  have hends₂ : ∀ y, m₂ (B.cob.bordism.outEnd y) = E.cob.bordism.outEnd y := fun y =>
    hcutE.right.injective (by rw [hm₂, h.apply_outEnd, hcutE.apply_outEnd])
  have hmid : ∀ z, m₁ (D.cob.bordism.outEnd z) = m₂ (B.cob.bordism.inEnd z) := fun z =>
    hcutE.right.injective (by rw [hm₁, hm₂, comp_apply, hseam])
  have hs₁' : E.IsSideVia D m₁ {x | E.fn x ≤ b} := by
    convert hs₁ using 1
    refine Set.ext fun x => ?_
    show E.fn x ≤ b ↔ u ≤ P.fn (l₂ x) ∧ P.fn (l₂ x) ≤ v
    rw [and_iff_right (show u ≤ P.fn (l₂ x) from hcutE.right.range_eq.le ⟨x, rfl⟩), hχ, ← hb,
      hχm.le_iff_le]
  have hs₂' : E.IsSideVia B m₂ {x | b ≤ E.fn x} := by
    convert hs₂ using 1
    refine Set.ext fun x => ?_
    show b ≤ E.fn x ↔ v ≤ P.fn (l₂ x)
    rw [hχ, ← hb, hχm.le_iff_le]
  let a' : Path (E.cob.bordism.inEnd Z.basepoint) (m₁ (D.cob.bordism.outEnd Y.basepoint)) :=
    (D.cob.arc.map hs₁.contMDiff.continuous).cast (hends₁ _).symm rfl
  let b' : Path (m₁ (D.cob.bordism.outEnd Y.basepoint)) (E.cob.bordism.outEnd X'.basepoint) :=
    (B.cob.arc.map hs₂.contMDiff.continuous).cast (hmid _) (hends₂ _).symm
  refine ⟨E, l₂, b, m₁, m₂, hE, hcutE,
    ⟨hs₁', hs₂', hends₁, hends₂, hmid, a', b', fun _ => rfl, fun _ => rfl, ?_⟩⟩
  rw [show a'.trans b' = E.cob.arc from Path.ext (funext fun t => hcutE.right.injective ?_)]
  rw [show l₂ (E.cob.arc t) = (β.trans b₀) t from hl₂ t]
  simp only [Path.trans_apply]
  split_ifs
  · exact (hm₁ _).trans (congrArg j₁ (hb₁ _)).symm
  · exact (hm₂ _).trans (hb₀ _).symm

/-- **A cut of the upper part is a cut of the piece** at the value of the new seam. -/
theorem IsCutVia.exists_assoc_right {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'}
    {C : Piece Y Z} {D : Piece Z X'} {v a : ℝ}
    {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier}
    {k₁ : C.cob.bordism.carrier → B.cob.bordism.carrier}
    {k₂ : D.cob.bordism.carrier → B.cob.bordism.carrier}
    (hP : P.IsHeight) (hA : A.IsHeight) (hB : B.IsHeight) (hC : C.IsHeight) (hD : D.IsHeight)
    (h : P.IsCutVia A B v j₁ j₂) (h' : B.IsCutVia C D a k₁ k₂) :
    ∃ (E : Piece X Z) (l₁ : E.cob.bordism.carrier → P.cob.bordism.carrier) (b : ℝ)
      (m₁ : A.cob.bordism.carrier → E.cob.bordism.carrier)
      (m₂ : C.cob.bordism.carrier → E.cob.bordism.carrier),
      E.IsHeight ∧
      P.IsCutVia E D (P.fn (j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint)))) l₁ (j₂ ∘ k₂) ∧
      E.IsCutVia A C b m₁ m₂ := by
  obtain ⟨φ, -, hd, hf⟩ := h.right.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have ha : ∀ z, B.fn (k₂ (D.cob.bordism.inEnd z)) = a := fun z =>
    (congrArg B.fn (h'.seam z)).symm.trans (h'.fn_seam z)
  have hvB : ∀ z, P.fn (j₂ (B.cob.bordism.inEnd z)) = v := fun z => by rw [← h.seam, h.fn_seam]
  have hv : v = φ 0 := by rw [← hvB Y.basepoint, hf, hB.apply_inEnd]
  have hu : P.fn (j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint))) = φ a := by rw [hf, ha]
  rw [hu]
  set u := φ a
  have huv : v < u := by
    have ha0 : 0 ≤ a := (hB.mem_Icc _).1.trans_eq (ha Z.basepoint)
    rcases ha0.eq_or_lt with rfl | hlt
    · obtain ⟨q, hq⟩ := (hB.eq_zero_iff _).1 (ha Z.basepoint)
      rw [← h'.apply_inEnd, ← h'.seam] at hq
      have := congrArg C.fn (h'.left.injective hq)
      rw [hC.apply_inEnd, hC.apply_outEnd] at this
      exact absurd this zero_ne_one
    · exact hv ▸ hm hlt
  -- the two new sides
  have hjC := h.right.trans h'.left
  have hjD := h.right.trans h'.right
  have hsubD : j₂ '' {x | a ≤ B.fn x} = {x | u ≤ P.fn x} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hm.monotone hw).trans (hf w).ge
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ :=
        h.right.range_eq.ge (le_trans huv.le (show u ≤ P.fn x from hx))
      exact ⟨w, hm.le_iff_le.1 (hx.trans_eq (hf w)), rfl⟩
  rw [hsubD] at hjD
  have hsubC : j₂ '' {x | B.fn x ≤ a} = {x | v ≤ P.fn x ∧ P.fn x ≤ u} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨h.right.range_eq.le (mem_range_self w), (hf w).trans_le (hm.monotone hw)⟩
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hx.1
      exact ⟨w, hm.le_iff_le.1 ((hf w).symm.trans_le hx.2), rfl⟩
  rw [hsubC] at hjC
  -- the level and the sides
  have hlevel : range (fun z => j₂ (k₂ (D.cob.bordism.inEnd z))) = {x | P.fn x = u} := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun x (hx : P.fn x = u) => ?_
    · show P.fn _ = u
      rw [hf, ha]
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge (huv.le.trans hx.ge)
      obtain ⟨z, hz⟩ := (h'.range_seam hC).ge (hm.injective ((hf w).symm.trans hx))
      exact ⟨z, congrArg j₂ ((h'.seam z).symm.trans hz)⟩
  have hu0 : 0 < u := (h.fn_seam Y.basepoint ▸ (hP.mem_Icc _).1).trans_lt huv
  have hu1 : u < 1 := by
    refine lt_of_le_of_ne (hu ▸ (hP.mem_Icc _).2) fun e => ?_
    obtain ⟨q, hq⟩ := (hP.eq_one_iff _).1 (hu.trans e)
    rw [← h.apply_outEnd, ← h'.apply_outEnd] at hq
    have := congrArg D.fn (h'.right.injective (h.right.injective hq))
    rw [hD.apply_inEnd, hD.apply_outEnd] at this
    exact one_ne_zero this
  have hreg : ∀ x, P.fn x = u → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx => by
    obtain ⟨z, rfl⟩ := hlevel.ge hx
    refine hjD.not_isCriticalPoint hD ?_
    show D.cob.bordism.inEnd z ∈ (𝓡∂ 4).boundary D.cob.bordism.carrier
    rw [← D.cob.bordism.range_sumElim_ends]
    exact ⟨.inl z, rfl⟩
  have hL : IsConnected {x | P.fn x = u} :=
    hlevel ▸ isConnected_range (hjD.contMDiff.continuous.comp D.cob.bordism.inEnd.continuous)
  have hS₂ : IsConnected {x | u ≤ P.fn x} :=
    hjD.range_eq ▸ isConnected_range hjD.contMDiff.continuous
  have hS₁ : IsConnected {x | P.fn x ≤ u} := by
    rw [show {x | P.fn x ≤ u} = range j₁ ∪ range (j₂ ∘ k₁) by
      rw [hjC.range_eq, h.left.range_eq]
      ext x
      exact ⟨fun hx => (le_total (P.fn x) v).imp id (fun e => ⟨e, hx⟩),
        fun hx => hx.elim (fun e => le_trans e huv.le) (·.2)⟩]
    refine IsConnected.union ⟨j₂ (B.cob.bordism.inEnd Y.basepoint), ?_, ?_⟩
      (isConnected_range h.left.contMDiff.continuous) (isConnected_range hjC.contMDiff.continuous)
    · exact ⟨_, h.seam Y.basepoint⟩
    · exact ⟨_, congrArg j₂ (h'.apply_inEnd Y.basepoint)⟩
  -- the half arcs
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := h.homotopic
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := h'.homotopic
  have hx : j₁ (A.cob.bordism.outEnd Y.basepoint) = j₂ (B.cob.bordism.inEnd Y.basepoint) :=
    h.seam _
  have hz : j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint)) =
      j₂ (k₁ (C.cob.bordism.outEnd Z.basepoint)) := congrArg j₂ (h'.seam _).symm
  let α : Path (j₁ (A.cob.bordism.outEnd Y.basepoint))
      (j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint))) :=
    (a₁.map h.right.contMDiff.continuous).cast hx hz
  let β : Path (j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint))) (P.cob.bordism.outEnd X'.basepoint) :=
    (b₁.map h.right.contMDiff.continuous).cast hz (h.apply_outEnd _).symm
  have hβ : ∀ t, β t = (j₂ ∘ k₂) (D.cob.arc t) := fun t => congrArg j₂ (hb₁ t)
  have hα : ∀ t, α t = (j₂ ∘ k₁) (C.cob.arc t) := fun t => congrArg j₂ (ha₁ t)
  have hαβ : (α.trans β).Homotopic b₀ := by
    have e₁ : α.trans β = ((a₁.trans b₁).map h.right.contMDiff.continuous).cast
        hx (h.apply_outEnd _).symm := by
      ext t
      simp only [α, β, Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> rfl
    have e₂ : b₀ = (B.cob.arc.map h.right.contMDiff.continuous).cast
        hx (h.apply_outEnd _).symm := Path.ext (funext hb₀)
    rw [e₁, e₂]
    exact hab₁.map ⟨j₂, h.right.contMDiff.continuous⟩
  have hhom : ((a₀.trans α).trans β).Homotopic P.cob.arc := by
    refine Path.Homotopic.Quotient.exact ?_
    rw [← Path.Homotopic.Quotient.eq.2 hab₀, Path.Homotopic.Quotient.mk_trans a₀ b₀,
      ← Path.Homotopic.Quotient.eq.2 hαβ]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have hαa : ∀ t, P.fn ((a₀.trans α) t) ≤ u := fun t => by
    have : (a₀.trans α) t ∈ range a₀ ∪ range α := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact le_trans (h.left.range_eq.le ⟨_, (ha₀ s).symm⟩) huv.le
    · exact (hjC.range_eq.le ⟨_, (hα s).symm⟩).2
  obtain ⟨Z₀, E₀, D₀, l₁, l₂, hcut, hE₀, hD₀, hbase, hl₁, hl₂⟩ :=
    hP.exists_isCutVia hu0 hu1 hreg hL hS₁ hS₂
      (y := j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint))) hu (a₀.trans α) hαa β
      (fun t => hjD.range_eq.le ⟨_, (hβ t).symm⟩) hhom
  -- the middle
  obtain ⟨dD, hdD, hdDl⟩ := HalfSpace.exists_diffeomorph_of_range_eq hjD.contMDiff hjD.injective
    hjD.injective_mfderiv hjD.preserves hcut.right.contMDiff hcut.right.injective
    hcut.right.injective_mfderiv hcut.right.preserves
    (hjD.range_eq.trans hcut.right.range_eq.symm)
  have hsm : ∀ {W₀ W₁ : BasedThreeManifold} {Q : Piece W₀ W₁}
      {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier},
      P.IsSideVia Q j S → _ := fun {W₀ W₁ Q j S} hs =>
    hs.immersion_comp Q.cob.bordism.contMDiff_inEnd
      (fun z z' e => congrArg Prod.snd (Q.cob.bordism.injective_inCollar e))
      Q.cob.bordism.injective_mfderiv_inEnd
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq (hsm hjD).1 (hsm hcut.right).1
    (hsm hjD).2.1 (hsm hcut.right).2.1 (hsm hjD).2.2 (hsm hcut.right).2.2
    (hlevel.trans ((hcut.range_seam hE₀).symm.trans
      (congrArg range (funext fun z => hcut.seam z))))
  have heD : ∀ z, dD (D.cob.bordism.inEnd z) = D₀.cob.bordism.inEnd (e z) := fun z =>
    hcut.right.injective ((hdDl _).trans (he z).symm)
  have he0 : e Z.basepoint = Z₀.basepoint := congrArg Prod.snd
    (D₀.cob.bordism.injective_inCollar (hcut.right.injective
      ((he _).trans (hbase.symm.trans (hcut.seam _)))))
  have heo : Z.orientation.Preserves Z₀.orientation e :=
    (Orientation.preserves_neg_neg_iff).1 (BordismB.preserves_of_outEnd_comp_eq
      (W := D.cob.bordism.upsideDown) (W' := D₀.cob.bordism.upsideDown) dD hdD e heD)
  let W : BordismB X.toClosedOrientedManifold Z.toClosedOrientedManifold :=
    E₀.cob.bordism.relabelOut e.symm
      (BordismB.preserves_symm (A := Z₀.toClosedOrientedManifold)
        (B := Z.toClosedOrientedManifold) e heo)
  have hWo : ∀ z, W.outEnd z = E₀.cob.bordism.outEnd (e z) := fun z => rfl
  have : ConnectedSpace W.carrier := E₀.cob.connectedSpace
  let E : Piece X Z :=
    ⟨⟨W, E₀.cob.arc.cast rfl ((hWo _).trans (congrArg E₀.cob.bordism.outEnd he0))⟩, E₀.fn⟩
  have hE : E.IsHeight :=
    { contMDiff := hE₀.contMDiff
      mem_Icc := hE₀.mem_Icc
      eq_zero_iff := hE₀.eq_zero_iff
      eq_one_iff := fun x => (hE₀.eq_one_iff x).trans
        ⟨by
          rintro ⟨y, hy⟩
          exact ⟨e.symm y, (hWo _).trans
            ((congrArg E₀.cob.bordism.outEnd (e.apply_symm_apply y)).trans hy)⟩,
          by
          rintro ⟨y, hy⟩
          exact ⟨e y, (hWo y).symm.trans hy⟩⟩
      isInteriorPoint := hE₀.isInteriorPoint
      nondegenerate := hE₀.nondegenerate }
  have hend : l₁ (E.cob.bordism.outEnd Z.basepoint) = j₂ (k₂ (D.cob.bordism.inEnd Z.basepoint)) :=
    ((congrArg l₁ ((hWo _).trans (congrArg E₀.cob.bordism.outEnd he0))).trans hbase)
  have hcutE : P.IsCutVia E D u l₁ (j₂ ∘ k₂) :=
    { left := ⟨hcut.left.contMDiff, hcut.left.injective, hcut.left.injective_mfderiv,
        hcut.left.preserves, hcut.left.range_eq, hcut.left.reparam⟩
      right := hjD
      apply_inEnd := hcut.apply_inEnd
      apply_outEnd := fun x => (congrArg j₂ (h'.apply_outEnd x)).trans (h.apply_outEnd x)
      seam := fun z => (congrArg l₁ (hWo z)).trans ((hcut.seam (e z)).trans (he z))
      homotopic := ⟨(a₀.trans α).cast rfl hend, β.cast hend rfl, fun t => (hl₁ t).symm, hβ, by
        convert hhom using 1
        ext t
        simp [Path.trans_apply]⟩ }
  -- the lower part is cut
  obtain ⟨m₁, hm₁, hs₁⟩ := hcutE.left.exists_lift h.left (fun x hx => le_trans hx huv.le) hA
  obtain ⟨m₂, hm₂, hs₂⟩ := hcutE.left.exists_lift hjC (fun x hx => hx.2) hC
  obtain ⟨χ, -, hχd, hχ⟩ := hcutE.left.reparam
  have hχm : StrictMono χ := strictMono_of_deriv_pos hχd
  set b := E.fn (m₁ (A.cob.bordism.outEnd Y.basepoint))
  have hb : χ b = v := by rw [← hχ, hm₁, h.fn_seam]
  have hends₁ : ∀ x, m₁ (A.cob.bordism.inEnd x) = E.cob.bordism.inEnd x := fun x =>
    hcutE.left.injective (by rw [hm₁, h.apply_inEnd, hcutE.apply_inEnd])
  have hends₂ : ∀ z, m₂ (C.cob.bordism.outEnd z) = E.cob.bordism.outEnd z := fun z =>
    hcutE.left.injective (by rw [hm₂, hcutE.seam, comp_apply, comp_apply, h'.seam])
  have hmid : ∀ z, m₁ (A.cob.bordism.outEnd z) = m₂ (C.cob.bordism.inEnd z) := fun z =>
    hcutE.left.injective (by rw [hm₁, hm₂, comp_apply, h'.apply_inEnd, h.seam])
  have hs₁' : E.IsSideVia A m₁ {x | E.fn x ≤ b} := by
    convert hs₁ using 1
    refine Set.ext fun x => ?_
    show E.fn x ≤ b ↔ P.fn (l₁ x) ≤ v
    rw [hχ, ← hb, hχm.le_iff_le]
  have hs₂' : E.IsSideVia C m₂ {x | b ≤ E.fn x} := by
    convert hs₂ using 1
    refine Set.ext fun x => ?_
    show b ≤ E.fn x ↔ v ≤ P.fn (l₁ x) ∧ P.fn (l₁ x) ≤ u
    rw [and_iff_left (show P.fn (l₁ x) ≤ u from hcutE.left.range_eq.le ⟨x, rfl⟩), hχ, ← hb,
      hχm.le_iff_le]
  let a' : Path (E.cob.bordism.inEnd X.basepoint) (m₁ (A.cob.bordism.outEnd Y.basepoint)) :=
    (A.cob.arc.map hs₁.contMDiff.continuous).cast (hends₁ _).symm rfl
  let b' : Path (m₁ (A.cob.bordism.outEnd Y.basepoint)) (E.cob.bordism.outEnd Z.basepoint) :=
    (C.cob.arc.map hs₂.contMDiff.continuous).cast (hmid _) (hends₂ _).symm
  refine ⟨E, l₁, b, m₁, m₂, hE, hcutE,
    ⟨hs₁', hs₂', hends₁, hends₂, hmid, a', b', fun _ => rfl, fun _ => rfl, ?_⟩⟩
  rw [show a'.trans b' = E.cob.arc from Path.ext (funext fun t => hcutE.left.injective ?_)]
  rw [show l₁ (E.cob.arc t) = (a₀.trans α) t from hl₁ t]
  simp only [Path.trans_apply]
  split_ifs
  · exact (hm₁ _).trans (ha₀ _).symm
  · exact (hm₂ _).trans (hα _).symm

/-- The level of a cut into a height and another piece is regular. -/
theorem IsCutVia.not_isCriticalPoint {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'} {v : ℝ}
    {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier} (h : P.IsCutVia A B v j₁ j₂)
    (hA : A.IsHeight) {x : P.cob.bordism.carrier} (hx : P.fn x = v) :
    ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := by
  obtain ⟨z, rfl⟩ := (h.range_seam hA).ge hx
  refine h.left.not_isCriticalPoint hA ?_
  show A.cob.bordism.outEnd z ∈ (𝓡∂ 4).boundary A.cob.bordism.carrier
  rw [← A.cob.bordism.range_sumElim_ends]
  exact ⟨.inr z, rfl⟩

/-- **The indices of a piece are those of its parts.** -/
theorem IsCut.hasIndices {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'} {v : ℝ} {s : Set ℕ}
    (hc : P.IsCut A B v) (hP : P.IsHeight) (hA : A.HasIndices s) (hB : B.HasIndices s) :
    P.HasIndices s := by
  obtain ⟨j₁, j₂, h⟩ := isCut_iff.1 hc
  have hreg : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x :=
    fun x hx => h.not_isCriticalPoint hA.1 hx
  refine ⟨hP, fun x hx => ?_⟩
  rcases le_total (P.fn x) v with hxv | hxv
  · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hxv
    obtain ⟨hiff, hside⟩ := h.isCriticalPoint_left hP hreg hA.1 w
    exact (hside (hiff.2 hx)).2 ▸ hA.2 w (hiff.2 hx)
  · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hxv
    obtain ⟨hiff, hside⟩ := h.isCriticalPoint_right hP hreg hB.1 w
    exact (hside (hiff.2 hx)).2 ▸ hB.2 w (hiff.2 hx)

end FloerAnalysis.Piece

end
