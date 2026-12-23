/-
Interior sums of bounding manifolds with closed manifolds exist.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.InteriorSum
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Interior sums exist

Every interior point of an oriented manifold of dimension four is the centre of a ball of either
sign.  At a positive ball of a bounding manifold and a negative one of a closed manifold there is
a sum: the complements of the centres glued along the inversion, the collar being cut down so as
to avoid the first centre.  It is componentwise if the summand is and the closed manifold is
connected.

## Main results

* `Manifold.exists_ball_of_isInteriorPoint`: balls.
* `BordismB.Bounding.exists_isSum`: sums.
* `BordismB.Bounding.IsSum.isComponentwise`: sums with connected manifolds are componentwise.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Metric

noncomputable section

/-- Every interior point of an oriented four-dimensional manifold is the centre of a ball on
which a given orientation of four-space is kept, and of one on which it is reversed. -/
theorem Manifold.exists_ball_of_isInteriorPoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) {H : Type} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] [IsManifold J 1 M] (oM : Manifold.Orientation J M) {x : M}
    (hx : J.IsInteriorPoint x)
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → M, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ∞ i ∧
      Injective i ∧ i 0 = x ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).Preserves oM i := by
  have hf : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hE]
  obtain ⟨e, hxe, he0, -, het, hes, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := J)
      (ContinuousLinearEquiv.ofFinrankEq hf) hx (univ_mem (f := 𝓝 x))
  let Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J (EuclideanSpace ℝ (Fin 4)) M ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := hei.contMDiffOn
      contMDiffOn_invFun := hes }
  have hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ∞ e.symm := fun v =>
    Φ.isLocalDiffeomorphAt _ _ _ (show v ∈ e.target from het ▸ mem_univ v)
  have hi : Injective e.symm := fun a b h =>
    e.symm.injOn (show a ∈ e.target from het ▸ mem_univ a)
      (show b ∈ e.target from het ▸ mem_univ b) h
  have h0 : e.symm 0 = x := by rw [← he0, e.left_inv hxe]
  let oR := oM.comap e.symm (hd.contMDiff.of_le (by simp)) fun v =>
    ((hd v).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hω : oR.Preserves oM e.symm := Manifold.Orientation.preserves_comap _ _ _ _
  rcases Manifold.Orientation.eq_or_eq_neg oR
    (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE) with h | h
  · exact ⟨e.symm, hd, hi, h0, h ▸ hω⟩
  · have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
    let r := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    have hr : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).Preserves
        (-Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE) r := fun v => by
      refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
      · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
            (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
            v := r.toContinuousLinearEquiv.hasFDerivAt
        exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
      · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
        refine (_root_.Orientation.map_eq_neg_iff_det_neg oE r.toLinearEquiv
          (Fintype.card_fin _)).2 ?_
        rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv]
        norm_num
    let D := r.toContinuousLinearEquiv.toDiffeomorph
    refine ⟨e.symm ∘ r, fun v => (D.isLocalDiffeomorph v).comp _ _ (hd _),
      hi.comp r.injective, by rw [comp_apply, map_zero, h0], fun v => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (h ▸ hω (r v)) (hr v)
      ((hd _).mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {W : Bounding I P o}
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Q] [IsManifold ((𝓡∂ 1).prod I) ∞ Q]
  {oQ : Manifold.Orientation ((𝓡∂ 1).prod I) Q}
  {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → Q}

/-- **Sums exist** at a positive ball of the bounding manifold and a negative one of the closed
manifold. -/
theorem exists_isSum
    (h1 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞ i₁)
    (h1i : Injective i₁)
    (h2 : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡∂ 1).prod I) ∞ i₂)
    (h2i : Injective i₂) (hQ : ∀ q : Q, ((𝓡∂ 1).prod I).IsInteriorPoint q)
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).Preserves
      W.orientation i₁)
    (hr : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).Preserves (-oQ) i₂) :
    ∃ (W' : Bounding I P o) (j₁ : W.carrier → W'.carrier) (j₂ : Q → W'.carrier),
      IsSum oQ W W' i₁ i₂ j₁ j₂ := by
  let J := (𝓡∂ 1).prod I
  let M : Opens W.carrier := ⟨{i₁ 0}ᶜ, isOpen_compl_singleton⟩
  let N : Opens Q := ⟨{i₂ 0}ᶜ, isOpen_compl_singleton⟩
  let R : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let inv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    EuclideanGeometry.inversion 0 1
  have hinv0 : ∀ {v}, v ≠ 0 → inv v ≠ 0 := fun hv e =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  have hinvinv : ∀ v, inv (inv v) = v := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  let a : R → M := fun r => ⟨i₁ r, fun e => r.2 (h1i e)⟩
  let b : R → N := fun r => ⟨i₂ (inv r), fun e => hinv0 r.2 (h2i e)⟩
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  have : Nonempty R := ⟨⟨e₀, he₀⟩⟩
  have hai : Injective a := fun r s h => Subtype.ext (h1i (congrArg Subtype.val h))
  have hR := Manifold.isLocalDiffeomorph_subtype_val (n := ∞)
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) R
  have had : ∀ r, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ∞ a r := fun r =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val M (a r)) ((hR r).comp _ _ (h1 r))
  have hbd : ∀ r, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ∞ b r := fun r =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val N (b r))
      (((hR r).comp _ _ (isLocalDiffeomorphAt_inversion_zero r.2)).comp _ _ (h2 _))
  let σ : M → N := b ∘ invFun a
  have hσa : ∀ r, σ (a r) = b r := fun r => congrArg b (leftInverse_invFun hai r)
  let U : Opens M := ⟨range a, IsLocalDiffeomorph.isOpen_range had⟩
  have hσd : ∀ x ∈ U, IsLocalDiffeomorphAt J J ∞ σ x := by
    rintro _ ⟨r, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (had r)
      (by rw [show σ ∘ a = b from funext hσa]; exact hbd r)
  have : Nonempty M := ⟨a ⟨e₀, he₀⟩⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ (by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    rw [hσa, hσa] at h
    rw [show r = r' from Subtype.ext (by
      rw [← hinvinv r, h2i (congrArg Subtype.val h), hinvinv])]) hσd
  have hDV' : (D.V : Set N) = range b := by
    rw [hDV]
    exact (range_comp σ a).symm.trans (congrArg range (funext hσa))
  have hDa : ∀ r, a r ∈ D.U := fun r => by rw [hDU]; exact mem_range_self r
  have hglue : ∀ r, D.inl (a r) = D.inr (b r) := fun r => by
    rw [← D.inr_σ (hDa r), hDσ, hσa]
  have hmemU : ∀ {x}, x ∈ D.U → ∃ r, a r = x := fun hx => by rw [hDU] at hx; exact hx
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold J 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have hD1 : D.IsSmooth J 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have hclosed : IsClosed (i₁ '' closedBall 0 1) ∧ IsClosed (i₂ '' closedBall 0 1) :=
    ⟨((isCompact_closedBall _ _).image h1.contMDiff.continuous).isClosed,
      ((isCompact_closedBall _ _).image h2.contMDiff.continuous).isClosed⟩
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    refine ⟨Subtype.val ⁻¹' (i₁ '' closedBall 0 1)ᶜ, Subtype.val ⁻¹' (i₂ '' closedBall 0 1)ᶜ,
      hclosed.1.isOpen_compl.preimage continuous_subtype_val,
      hclosed.2.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · rintro ⟨v, -, hv⟩
      exact hx (hDU ▸ ⟨⟨v, fun h => x.2 (by rw [← hv, show v = 0 from h]; rfl)⟩, Subtype.ext hv⟩)
    · rintro ⟨v, -, hv⟩
      have hv0 : v ≠ 0 := fun h => y.2 (by rw [← hv, h]; rfl)
      refine hy (show y ∈ (D.V : Set N) from hDV' ▸ ⟨⟨inv v, hinv0 hv0⟩, Subtype.ext ?_⟩)
      exact (congrArg i₂ (hinvinv v)).trans hv
    · intro x' hx' hx'U
      obtain ⟨r, rfl⟩ := hmemU hx'U
      rw [hDσ, hσa]
      refine fun hnot => hnot ⟨_, ?_, rfl⟩
      have hr1 : 1 < ‖(r : EuclideanSpace ℝ (Fin 4))‖ := not_le.1 fun h =>
        hx' ⟨r, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [mem_closedBall_zero_iff, norm_inversion_zero, div_le_one (by linarith)]
      exact hr1.le
  have hK : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (i : EuclideanSpace ℝ (Fin 4) → X) (T : Opens X), IsOpenMap i → (T : Set X) = {i 0}ᶜ →
        IsCompact (Subtype.val ⁻¹' (i '' ball 0 1)ᶜ : Set T) := by
    intro X _ _ _ i T hi hT
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (hi _ isOpen_ball).isClosed_compl.isCompact
    · intro x hx
      exact ⟨⟨x, show x ∈ (T : Set X) from hT ▸ fun e => hx ⟨0, mem_ball_self one_pos, e.symm⟩⟩,
        rfl⟩
  have hsmall : ∀ {v w : EuclideanSpace ℝ (Fin 4)}, v ≠ 0 → ‖v‖ < 1 → w = inv v → ¬‖w‖ < 1 := by
    rintro v w hv0 hv rfl hw
    rw [norm_inversion_zero, div_lt_one (norm_pos_iff.2 hv0)] at hw
    linarith
  have : CompactSpace D.Space := by
    refine D.compactSpace (hK i₁ M h1.isOpenMap rfl) (hK i₂ N h2.isOpenMap rfl) (fun x => ?_)
      fun y => ?_
    · by_cases hx : (x : W.carrier) ∈ i₁ '' ball 0 1
      · obtain ⟨v, hv, hvx⟩ := hx
        have hv0 : v ≠ 0 := fun h => x.2 (by rw [← hvx, h]; rfl)
        obtain rfl : x = a ⟨v, hv0⟩ := Subtype.ext hvx.symm
        refine Or.inr ⟨hDa _, ?_⟩
        rw [hDσ, hσa]
        rintro ⟨w, hw, hwe⟩
        exact hsmall hv0 (mem_ball_zero_iff.1 hv) (h2i hwe) (mem_ball_zero_iff.1 hw)
      · exact Or.inl hx
    · by_cases hy : (y : Q) ∈ i₂ '' ball 0 1
      · obtain ⟨v, hv, hvy⟩ := hy
        have hv0 : v ≠ 0 := fun h => y.2 (by rw [← hvy, h]; rfl)
        obtain rfl : y = b ⟨inv v, hinv0 hv0⟩ :=
          Subtype.ext (by show (y : Q) = i₂ (inv (inv v)); rw [hinvinv, hvy])
        refine Or.inr ⟨show b _ ∈ (D.V : Set N) from hDV' ▸ mem_range_self _, ?_⟩
        rw [← hσa, ← hDσ, D.τ_σ _ (hDa _)]
        rintro ⟨w, hw, hwe⟩
        exact hsmall hv0 (mem_ball_zero_iff.1 hv) (h1i hwe) (mem_ball_zero_iff.1 hw)
      · exact Or.inl hy
  -- orientation
  obtain ⟨oD, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    (W.orientation.restrictOpens M) (oQ.restrictOpens N) (fun x hx => by
      obtain ⟨r, rfl⟩ := hmemU hx
      rw [hDσ]
      let oR := (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).restrictOpens R
      have hav : oR.PreservesAt (W.orientation.restrictOpens M) a r :=
        Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : M → W.carrier))
          (W.orientation.restrictOpens_preserves M (a r))
          (Manifold.Orientation.PreservesAt.comp (g := i₁)
            (f := (Subtype.val : R → EuclideanSpace ℝ (Fin 4))) (hp r)
            (Manifold.Orientation.restrictOpens_preserves _ R r)
            ((h1 r).mdifferentiableAt (by simp)) ((hR r).mdifferentiableAt (by simp)))
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) M (a r)).mdifferentiableAt (by simp))
          ((had r).mdifferentiableAt (by simp))
      have hbv : oR.PreservesAt (oQ.restrictOpens N) b r := by
        refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : N → Q))
          (oQ.restrictOpens_preserves N (b r)) ?_
          ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) N (b r)).mdifferentiableAt (by simp))
          ((hbd r).mdifferentiableAt (by simp))
        have h' : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oE).PreservesAt
            (- -oQ) (i₂ ∘ inv) r :=
          Manifold.Orientation.PreservesAt.comp (hr (inv r)).neg
            (Manifold.Orientation.preservesAt_neg_inversion oE r.2)
            ((h2 (inv r)).mdifferentiableAt (by simp))
            (Manifold.mdifferentiableAt_inversion r.2)
        rw [Manifold.Orientation.neg_neg] at h'
        exact Manifold.Orientation.PreservesAt.comp (g := i₂ ∘ inv)
          (f := (Subtype.val : R → EuclideanSpace ℝ (Fin 4))) h'
          (Manifold.Orientation.restrictOpens_preserves _ R r)
          (((h2 _).mdifferentiableAt (by simp)).comp _
            ((isLocalDiffeomorphAt_inversion_zero r.2).mdifferentiableAt (by simp)))
          ((hR r).mdifferentiableAt (by simp))
      exact Manifold.Orientation.PreservesAt.of_comp_right hav
        (by rw [show σ ∘ a = b from funext hσa]; exact hbv)
        ((hσd _ (mem_range_self r)).mdifferentiableAt (by simp))
        ((had r).mdifferentiableAt (by simp)))
  -- the maps of the two pieces
  let j₁ : W.carrier → D.Space := Function.extend Subtype.val D.inl fun _ => D.inl (a ⟨e₀, he₀⟩)
  let j₂ : Q → D.Space := Function.extend Subtype.val D.inr fun _ => D.inl (a ⟨e₀, he₀⟩)
  have hj₁v : ∀ x : M, j₁ x = D.inl x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hj₂v : ∀ x : N, j₂ x = D.inr x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hj₁ : ∀ x, x ≠ i₁ 0 →
      IsLocalDiffeomorphAt J J ∞ j₁ x ∧ W.orientation.PreservesAt oD j₁ x := fun x hx => by
    have hd : IsLocalDiffeomorphAt J J ∞ j₁ x := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : M → W.carrier)) (w := ⟨x, hx⟩)
      (Manifold.isLocalDiffeomorph_subtype_val M _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _) (Eventually.of_forall hj₁v)
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : M → W.carrier))
      (w := ⟨x, hx⟩) (W.orientation.restrictOpens_preserves M _)
      (by rw [show j₁ ∘ Subtype.val = D.inl from funext hj₁v]; exact hol _)
      (hd.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) M _).mdifferentiableAt (by simp))⟩
  have hj₂ : ∀ y, y ≠ i₂ 0 →
      IsLocalDiffeomorphAt J J ∞ j₂ y ∧ oQ.PreservesAt oD j₂ y := fun y hy => by
    have hd : IsLocalDiffeomorphAt J J ∞ j₂ y := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Subtype.val : N → Q)) (w := ⟨y, hy⟩)
      (Manifold.isLocalDiffeomorph_subtype_val N _)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _) (Eventually.of_forall hj₂v)
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (j := (Subtype.val : N → Q))
      (w := ⟨y, hy⟩) (oQ.restrictOpens_preserves N _)
      (by rw [show j₂ ∘ Subtype.val = D.inr from funext hj₂v]; exact hor _)
      (hd.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) N _).mdifferentiableAt (by simp))⟩
  have hj₁i : InjOn j₁ {i₁ 0}ᶜ := fun x hx y hy e =>
    congrArg Subtype.val (D.inl_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (by rw [← hj₁v, ← hj₁v]; exact e))
  -- the collar
  obtain ⟨δ, hδ, hav⟩ : ∃ δ > 0, ∀ p, Manifold.halfLineCoord p.1 < δ → W.collar p ≠ i₁ 0 := by
    by_cases h : i₁ 0 ∈ range W.collar
    · obtain ⟨p₀, hp₀⟩ := h
      refine ⟨_, (Manifold.halfLineCoord_nonneg p₀.1).lt_of_ne fun h0 => ?_,
        fun p hp e => hp.ne (congrArg (fun q => Manifold.halfLineCoord q.1)
          (W.injective_collar (e.trans hp₀.symm)))⟩
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (i₁ 0)).1
        (((h1 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
        (hp₀ ▸ (W.collar_mem_boundary_iff p₀.1 p₀.2).2 h0.symm)
    · exact ⟨1, one_pos, fun p _ e => h ⟨p, e⟩⟩
  let c : EuclideanHalfSpace 1 × P → W.carrier := Manifold.shrunkCollar W.collar δ
  have hc : ∀ p, c p ≠ i₁ 0 := fun p e => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image W.collar hδ p
    exact hav q hq (hqe.trans e)
  have hc0 : ∀ {p : EuclideanHalfSpace 1 × P}, p.1.1 0 = 0 → c p = W.collar p :=
    fun hp0 => Manifold.shrunkCollar_of_lt hδ (by rw [hp0]; linarith)
  have hcd := Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_collar hδ
  let W' : Bounding I P o :=
    { carrier := D.Space
      orientation := oD
      collar := fun p => j₁ (c p)
      isLocalDiffeomorph_collar := fun p => (hcd p).comp _ _ (hj₁ _ (hc p)).1
      injective_collar := fun p q e =>
        Manifold.injective_shrunkCollar W.injective_collar hδ (hj₁i (hc p) (hc q) e)
      reverses_collar := fun p => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hj₁ _ (hc p)).2)
        (Manifold.Orientation.Preserves.shrunkCollar W.isLocalDiffeomorph_collar
          W.reverses_collar hδ p)
        ((hj₁ _ (hc p)).1.mdifferentiableAt (by simp)) ((hcd p).mdifferentiableAt (by simp))
      boundary_eq := by
        show J.boundary D.Space = _
        rw [Manifold.OpenGluing.boundary_eq hD (by simp), ModelWithCorners.boundary_open,
          ModelWithCorners.boundary_open]
        ext z
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, -⟩)
          · obtain ⟨p, hp0, hpe⟩ := W.boundary_eq.le hx
            exact ⟨p, hp0, by show j₁ (c p) = _; rw [hc0 hp0, hpe, hj₁v]⟩
          · exact absurd hy
              ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (y : Q)).1 (hQ y))
        · rintro ⟨p, hp0, rfl⟩
          refine Or.inl ⟨⟨c p, hc p⟩, ?_, (hj₁v _).symm⟩
          show c p ∈ J.boundary W.carrier
          rw [hc0 hp0]
          exact W.boundary_eq.ge ⟨p, hp0, rfl⟩ }
  refine ⟨W', j₁, j₂, ⟨h1, h1i, h2, h2i, hj₁, hj₂, hj₁i, fun x hx y hy e => congrArg Subtype.val
    (D.inr_injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (by rw [← hj₂v, ← hj₂v]; exact e)),
    ?_, fun x y hx hy => ?_, fun y => ?_⟩⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x | y, rfl⟩ := D.surjective_proj z
    · exact Or.inl ⟨x, x.2, hj₁v x⟩
    · exact Or.inr ⟨y, y.2, hj₂v y⟩
  · constructor
    · intro e
      obtain ⟨hxU, e'⟩ := D.inl_eq_inr_iff.1
        (show D.inl ⟨x, hx⟩ = D.inr ⟨y, hy⟩ by rw [← hj₁v, ← hj₂v]; exact e)
      obtain ⟨r, hr'⟩ := hmemU hxU
      rw [← hr', hDσ, hσa] at e'
      exact ⟨r, r.2, (congrArg Subtype.val hr').symm, (congrArg Subtype.val e').symm⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      exact (hj₁v (a ⟨v, hv⟩)).trans ((hglue ⟨v, hv⟩).trans (hj₂v (b ⟨v, hv⟩)).symm)
  · show j₁ (c (Manifold.halfLineMk 0, y)) = _
    rw [hc0 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)]

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] in
/-- A set cut out off the centre of a ball by a continuous map, and decided at the centre as near
it, is open. -/
theorem isOpen_setOf_off_center {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    {i : EuclideanSpace ℝ (Fin 4) → X} (hi : IsOpenMap i) {j : X → Y}
    (hj : ∀ x, x ≠ i 0 → ContinuousAt j x) {Z : Set Y} (hZ : IsOpen Z) {p : Prop}
    (hp : p → ∀ v, i v ≠ i 0 → j (i v) ∈ Z) :
    IsOpen {x | x = i 0 ∧ p ∨ x ≠ i 0 ∧ j x ∈ Z} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  rcases hx with ⟨rfl, h⟩ | ⟨hx, hxZ⟩
  · refine mem_of_superset (hi.range_mem_nhds 0) ?_
    rintro _ ⟨v, rfl⟩
    by_cases hv : i v = i 0
    exacts [Or.inl ⟨hv, h⟩, Or.inr ⟨hv, hp h v hv⟩]
  · filter_upwards [isOpen_compl_singleton.mem_nhds hx,
      (hj x hx).preimage_mem_nhds (hZ.mem_nhds hxZ)] with u hu hu'
    exact Or.inr ⟨hu, hu'⟩

omit [CompactSpace Q] in
/-- The sum of a componentwise bounding manifold with a connected manifold is componentwise. -/
theorem IsSum.isComponentwise [PreconnectedSpace Q] {W' : Bounding I P o}
    {j₁ : W.carrier → W'.carrier} {j₂ : Q → W'.carrier} (hs : IsSum oQ W W' i₁ i₂ j₁ j₂)
    (hW : IsComponentwise fun p => W.collar (Manifold.halfLineMk 0, p)) :
    IsComponentwise fun p => W'.collar (Manifold.halfLineMk 0, p) := by
  refine ⟨fun z => ?_, fun x y hxy => hW.2 x y ?_⟩
  · by_contra hz
    rw [not_exists] at hz
    set Z := connectedComponent z
    have hZ : IsClopen Z := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    let n : Prop := ∃ v, i₁ v ≠ i₁ 0 ∧ j₁ (i₁ v) ∈ Z
    -- the punctured ball goes into the component or out of it
    have hcon : IsPreconnected (j₁ '' (i₁ '' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))) := by
      rw [← image_comp]
      refine (isConnected_compl_singleton_of_one_lt_rank rank_euclidean_four
        0).isPreconnected.image _ fun v hv => ?_
      exact ((hs.smooth₁ _ fun e => hv (hs.left_inj e)).1.contMDiffAt.continuousAt.comp
        hs.left.contMDiff.continuous.continuousAt).continuousWithinAt
    have hn : n → ∀ v, i₁ v ≠ i₁ 0 → j₁ (i₁ v) ∈ Z := by
      rintro ⟨u, hu, huZ⟩ v hv
      exact hcon.subset_isClopen hZ ⟨_, ⟨i₁ u, ⟨u, fun e => hu (congrArg i₁ e), rfl⟩, rfl⟩, huZ⟩
        ⟨i₁ v, ⟨v, fun e => hv (congrArg i₁ e), rfl⟩, rfl⟩
    have hj₁ : ∀ x, x ≠ i₁ 0 → ContinuousAt j₁ x := fun x hx =>
      (hs.smooth₁ x hx).1.contMDiffAt.continuousAt
    have hT : IsClopen {x | x = i₁ 0 ∧ n ∨ x ≠ i₁ 0 ∧ j₁ x ∈ Z} := by
      refine ⟨isOpen_compl_iff.1 ?_, isOpen_setOf_off_center hs.left.isOpenMap hj₁ hZ.2 hn⟩
      convert isOpen_setOf_off_center hs.left.isOpenMap hj₁ hZ.1.isOpen_compl (p := ¬n)
        (fun h v hv hvZ => h ⟨v, hv, hvZ⟩) using 1
      ext x
      by_cases hx : x = i₁ 0 <;> simp [hx]
    have hW₀ : ∀ x, ¬(x = i₁ 0 ∧ n ∨ x ≠ i₁ 0 ∧ j₁ x ∈ Z) := fun x hx => by
      obtain ⟨p, hp⟩ := hW.1 x
      have hne : W.collar (Manifold.halfLineMk 0, p) ≠ i₁ 0 := fun e => hs.mem_core 0
        (e ▸ (W.collar_mem_boundary_iff _ p).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
      refine hz p ?_
      show W'.collar _ ∈ Z
      rw [hs.boundary]
      exact ((hT.connectedComponent_subset hx hp).resolve_left fun h => hne h.1).2
    have hn' : ¬n := fun h => hW₀ (i₁ 0) (Or.inl ⟨rfl, h⟩)
    have hj₂ : ∀ y, y ≠ i₂ 0 → ContinuousAt j₂ y := fun y hy =>
      (hs.smooth₂ y hy).1.contMDiffAt.continuousAt
    have hout : ∀ v, i₂ v ≠ i₂ 0 → j₂ (i₂ v) ∈ Zᶜ := fun v hv hvZ => by
      have h0 : EuclideanGeometry.inversion 0 1 v ≠ 0 := fun e =>
        hv (congrArg i₂ ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e))
      refine hn' ⟨_, fun e => h0 (hs.left_inj e), ?_⟩
      rw [(hs.eq_iff _ _ (fun e => h0 (hs.left_inj e)) hv).2
        ⟨_, h0, rfl, by rw [EuclideanGeometry.inversion_inversion 0 one_ne_zero]⟩]
      exact hvZ
    have hQ : IsClopen {y | y ≠ i₂ 0 ∧ j₂ y ∈ Z} := by
      refine ⟨isOpen_compl_iff.1 ?_, ?_⟩
      · convert isOpen_setOf_off_center hs.right.isOpenMap hj₂ hZ.1.isOpen_compl (p := True)
          (fun _ => hout) using 1
        ext y
        by_cases hy : y = i₂ 0 <;> simp [hy]
      · convert isOpen_setOf_off_center hs.right.isOpenMap hj₂ hZ.2 (p := False)
          (fun h => h.elim) using 1
        simp
    rcases hs.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact hW₀ x (Or.inr ⟨hx, mem_connectedComponent⟩)
    · exact ((hQ.eq_univ ⟨y, hy, mem_connectedComponent⟩).ge (mem_univ (i₂ 0))).1 rfl
  · -- two boundary points in one component
    set C := connectedComponent (W.collar (Manifold.halfLineMk 0, x))
    have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    exact (hs.collar_mem_sumPart_iff hC y).1 ((hs.isClopen_sumPart hC).connectedComponent_subset
      ((hs.collar_mem_sumPart_iff hC x).2 mem_connectedComponent) hxy)

end BordismB.Bounding
