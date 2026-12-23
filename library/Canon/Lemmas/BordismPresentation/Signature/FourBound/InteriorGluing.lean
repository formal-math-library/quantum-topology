/-
The gluing of two bounding manifolds along their boundaries is the double of their interiors.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.BordismPresentation.Signature.FourBound.PlaneLift
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SeamTriple
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The seam gluing of two parts as a double

If parts of two bounding manifolds with corresponding boundaries are glued along these
boundaries, the interior of each, carried a little across the seam, is a filling, and the two
fillings cover the glued manifold as in a double.  So the class of the glued manifold is the
difference of the two interiors.

## Main results

* `BordismPresentation.Signature.Filling.exists_patch`: a map of a filling changed on the end.
* `BordismPresentation.Signature.delta_eq_mk_of_isSeamGluing`: the class of the seam gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- An odd increasing diffeomorphism of the line which is the exponential from `1` on. -/
theorem exists_oddExp : ∃ g : ℝ → ℝ, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g ∧
    Injective g ∧ Surjective g ∧ (∀ t, g (-t) = -g t) ∧ ∀ t, 1 ≤ t → g t = Real.exp t := by
  let S : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2)
  let f : ℝ → ℝ := fun t => Real.exp t * S t
  let g : ℝ → ℝ := fun t => f t - f (-t)
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hf : ContDiff ℝ ∞ f := Real.contDiff_exp.mul hS
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp contDiff_neg)
  have hS' : ∀ t, 0 ≤ deriv S t := fun t => Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have hdf : ∀ t, HasDerivAt f (Real.exp t * S t + Real.exp t * deriv S t) t := fun t =>
    (Real.hasDerivAt_exp t).mul ((hS.differentiable (by simp) t).hasDerivAt)
  let d : ℝ → ℝ := fun t => Real.exp t * S t + Real.exp t * deriv S t
  have hdg : ∀ t, HasDerivAt g (d t + d (-t)) t := fun t => by
    have h := (hdf t).sub ((hdf (-t)).comp t (hasDerivAt_neg t))
    refine h.congr_deriv ?_
    simp only [d]
    ring
  have hd : ∀ t, 0 ≤ d t := fun t => add_nonneg
    (mul_nonneg (Real.exp_pos t).le (Real.smoothTransition.nonneg _))
    (mul_nonneg (Real.exp_pos t).le (hS' t))
  have hd' : ∀ t, -1 < t → 0 < d t := fun t ht => add_pos_of_pos_of_nonneg
    (mul_pos (Real.exp_pos t) (Real.smoothTransition.pos_of_pos (by linarith)))
    (mul_nonneg (Real.exp_pos t).le (hS' t))
  have hpos : ∀ t, 0 < d t + d (-t) := fun t => by
    rcases lt_or_ge (-1 : ℝ) t with h | h
    · exact add_pos_of_pos_of_nonneg (hd' t h) (hd _)
    · exact add_pos_of_nonneg_of_pos (hd t) (hd' _ (by linarith))
  have hexp : ∀ t, 1 ≤ t → g t = Real.exp t := fun t ht => by
    have h₁ : S t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h₂ : S (-t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [g, f, h₁, h₂]
  have hodd : ∀ t, g (-t) = -g t := fun t => by simp [g]
  have htop : Tendsto g atTop atTop := Real.tendsto_exp_atTop.congr'
    ((eventually_ge_atTop 1).mono fun t ht => (hexp t ht).symm)
  have hbot : Tendsto g atBot atBot := by
    have h : Tendsto (fun t => -g (-t)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)
    simpa [hodd] using h
  refine ⟨g, fun t => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hg.contMDiff y) ?_,
    (strictMono_of_hasDerivAt_pos hdg hpos).injective, hg.continuous.surjective htop hbot,
    hodd, hexp⟩
  rw [mfderiv_eq_fderiv, (hdg t).hasFDerivAt.fderiv]
  have hb : Bijective fun u : ℝ => u * (d t + d (-t)) :=
    ⟨fun _ _ h => mul_right_cancel₀ (hpos t).ne' h,
      fun u => ⟨u / _, div_mul_cancel₀ u (hpos t).ne'⟩⟩
  exact hb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {V : Type} [TopologicalSpace V] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V]
  [IsManifold ((𝓡∂ 1).prod I) ∞ V] {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V}
  {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier]

namespace Filling

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] in
/-- **A map of a filling changed on the end.**  A local diffeomorphism which low on the end runs
in the coordinates `β` along `h` is changed to run along `h` on the whole end. -/
theorem exists_patch (A : Filling Y) {o : Manifold.Orientation (𝓡 4) A.carrier}
    {κ : A.carrier → V} (hκ : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ κ)
    (hκo : o.Preserves oV κ) (hκi : Injective κ) {β : ℝ × P → V}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞ β) (hβi : Injective β)
    {e : Y.carrier → P} (he : IsLocalDiffeomorph (𝓡 3) I ∞ e) (hei : Injective e) {h : ℝ → ℝ}
    (hh : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h) (hhi : Injective h)
    (hlow : ∀ t y, t ≤ -1 → κ (A.endMap (t, y)) = β (h t, e y))
    (hsep : ∀ a ∉ range A.endMap, ∀ s y, κ a ≠ β (s, e y)) :
    ∃ J : A.carrier → V, IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ J ∧ o.Preserves oV J ∧
      Injective J ∧ (∀ t y, J (A.endMap (t, y)) = β (h t, e y)) ∧
      ∀ a ∉ range A.endMap, J a = κ a := by
  classical
  let J : A.carrier → V := fun a =>
    if a ∈ range A.endMap then β (Prod.map h e (A.coord a)) else κ a
  have hend : ∀ t y, J (A.endMap (t, y)) = β (h t, e y) := fun t y => by
    simp [J]
  have hcore : ∀ a ∉ range A.endMap, J a = κ a := fun a ha => if_neg ha
  have hfar : ∀ a ∉ A.endMap '' {p | -1 ≤ p.1}, κ =ᶠ[𝓝 a] J := by
    intro a ha
    filter_upwards [(A.isClosed_image_ge (-1)).isOpen_compl.mem_nhds ha] with x hx
    by_cases hxr : x ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hxr
      rw [hend]
      exact hlow t y (le_of_not_ge fun ht => hx ⟨(t, y), ht, rfl⟩)
    · exact (hcore x hxr).symm
  have hJ : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ J := fun a => by
    by_cases ha : a ∈ range A.endMap
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (f := β ∘ Prod.map h e ∘ A.coord)
        (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
          (A.isLocalDiffeomorphAt_coord ha) ((hh _).prodMap (he _))) (hβ _)) ?_
      filter_upwards [A.isOpenEmbedding_endMap.isOpen_range.mem_nhds ha] with x hx
      exact (if_pos hx).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hκ a)
        (hfar a fun ⟨q, _, hq⟩ => ha ⟨q, hq⟩)
  refine ⟨J, hJ, fun a => ?_, ?_, hend, hcore⟩
  · have hgood : ∀ b ∉ A.endMap '' {p | -1 ≤ p.1}, o.PreservesAt oV J b := fun b hb =>
      (hκo b).congr_of_eventuallyEq (hfar b hb)
    by_cases ha : a ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := ha
      have hU : IsPreconnected (range fun t => A.endMap (t, y)) :=
        isPreconnected_range (A.isOpenEmbedding_endMap.continuous.comp
          (continuous_id.prodMk continuous_const))
      refine (hgood (A.endMap (-2, y)) fun ⟨q, hq, hqe⟩ => ?_
        ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU (fun x _ => hJ x)
        ⟨-2, rfl⟩ ⟨t, rfl⟩
      cases A.injective_endMap hqe
      exact absurd (show (-1 : ℝ) ≤ -2 from hq) (by norm_num)
    · exact hgood a fun ⟨q, _, hq⟩ => ha ⟨q, hq⟩
  · intro a b hab
    by_cases ha : a ∈ range A.endMap <;> by_cases hb : b ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := ha
      obtain ⟨⟨t', y'⟩, rfl⟩ := hb
      rw [hend, hend] at hab
      have h' := Prod.mk.inj (hβi hab)
      rw [hhi h'.1, hei h'.2]
    · obtain ⟨⟨t, y⟩, rfl⟩ := ha
      rw [hend, hcore b hb] at hab
      exact absurd hab.symm (hsep b hb _ _)
    · obtain ⟨⟨t, y⟩, rfl⟩ := hb
      rw [hend, hcore a ha] at hab
      exact absurd hab (hsep a ha _ _)
    · rw [hcore a ha, hcore b hb] at hab
      exact hκi hab

end Filling

variable {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o : Manifold.Orientation I P} {o' : Manifold.Orientation I P'}
  {W : Bounding I P o} {W' : Bounding I P' o'} {k : W.carrier → V}
  {k' : W'.carrier → V}

/-- **The seam gluing of two parts is the double of their interiors.** -/
theorem delta_eq_mk_of_isSeamGluing (φ : P ≃ₘ^∞⟮I, I⟯ P')
    (hs : IsSeamGluing ((𝓡∂ 1).prod I) I W.collar (W'.collar ∘ Prod.map id φ) W.orientation
      (-W'.orientation) oV k k')
    {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hU' : IsClosed (U' : Set W'.carrier))
    {e : Y.carrier → P} (he : IsLocalDiffeomorph (𝓡 3) I ∞ e) (hei : Injective e)
    (hUe : ∀ x, x ∈ W.boundaryPart U ↔ x ∈ range e)
    (hUe' : ∀ x, φ x ∈ W'.boundaryPart U' ↔ x ∈ range e)
    {A B : Filling Y} {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier}
    (hA : IsInterior W U e A j) (hB : IsInterior W' U' (φ ∘ e) B j')
    (M : ClosedOrientedManifold 4) {jM : M.carrier → V}
    (hjM : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ jM) (hjMi : Injective jM)
    (hjMo : M.orientation.Preserves oV jM)
    (hjMr : range jM = k '' (U : Set W.carrier) ∪ k' '' (U' : Set W'.carrier)) :
    A.delta B = BordismGroup.mk M := by
  obtain ⟨g, hg, hgi, hgs, hodd, hexp⟩ := exists_oddExp
  let c' : EuclideanHalfSpace 1 × P → W'.carrier := W'.collar ∘ Prod.map id φ
  have hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ c' := fun p =>
    IsLocalDiffeomorphAt.comp (g := W'.collar) _ _
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
        (φ.isLocalDiffeomorph p.2)) (W'.isLocalDiffeomorph_collar _)
  have hc'i : Injective c' := W'.injective_collar.comp (injective_id.prodMap φ.injective)
  let β : ℝ × P → V := seamBicollar W.collar c' k k'
  have hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞ β :=
    isLocalDiffeomorph_seamBicollar hs W.isLocalDiffeomorph_collar W.injective_collar hc' hc'i
  have hβi : Injective β := injective_seamBicollar hs W.injective_collar hc'i
  have hβl : ∀ s x, s ≤ 0 → β (s, x) = k (W.collar (Manifold.halfLineMk (-s), x)) :=
    fun s x hs' => seamBicollar_of_nonpos_left _ _ _ _ hs' x
  have hβr : ∀ s x, 0 ≤ s → β (s, x) = k' (c' (Manifold.halfLineMk s, x)) :=
    fun s x hs' => seamBicollar_of_nonneg hs hs' x
  have hlow : ∀ t, t ≤ -1 → g t = -Real.exp (-t) := fun t ht => by
    rw [← neg_neg t, hodd, hexp (-t) (by linarith)]
    simp
  obtain ⟨-, ⟨hki, hki'⟩, ⟨-, hagree⟩, hl, hr, -, -⟩ := hs
  -- interior points are off the faces
  have hoffA : ∀ a, j a ∉ ((𝓡∂ 1).prod I).boundary W.carrier := fun a =>
    (hA.range_eq.le (mem_range_self a)).2
  have hoffB : ∀ b, j' b ∉ ((𝓡∂ 1).prod I).boundary W'.carrier := fun b =>
    (hB.range_eq.le (mem_range_self b)).2
  have hfA : ∀ a, j a ∉ W.collar '' {p | p.1.1 0 = 0} := fun a h =>
    hoffA a (W.boundary_eq.ge h)
  have hfB : ∀ b, j' b ∉ c' '' {p | p.1.1 0 = 0} := fun b ⟨p, hp, hpe⟩ =>
    hoffB b (W'.boundary_eq.ge ⟨(p.1, φ p.2), hp, hpe⟩)
  have hne : ∀ a w, k (j a) ≠ k' w := fun a w h => by
    obtain ⟨x, hx, -⟩ := (hagree _ _).1 h
    exact hoffA a (hx ▸ (W.collar_mem_boundary_iff _ x).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  have hne' : ∀ b w, k' (j' b) ≠ k w := fun b w h => by
    obtain ⟨x, -, hx⟩ := (hagree _ _).1 h.symm
    exact hoffB b (hx ▸ (W'.collar_mem_boundary_iff _ (φ x)).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  have hsepA : ∀ a ∉ range A.endMap, ∀ s y, k (j a) ≠ β (s, e y) := fun a ha s y h => by
    rcases le_total s 0 with hs' | hs'
    · rw [hβl s _ hs'] at h
      exact hA.apply_ne_collar W ha (hki h)
    · rw [hβr s _ hs'] at h
      exact hne a _ h
  have hsepB : ∀ b ∉ range B.endMap, ∀ s y, k' (j' b) ≠ β (s, e y) := fun b hb s y h => by
    rcases le_total s 0 with hs' | hs'
    · rw [hβl s _ hs'] at h
      exact hne' b _ h
    · rw [hβr s _ hs'] at h
      exact hB.apply_ne_collar W' hb (hki' h)
  -- the two fillings in the glued manifold
  obtain ⟨JA, hJA, hJAo, hJAi, hJAe, hJAc⟩ := A.exists_patch (o := A.orientation) (oV := oV)
    (κ := k ∘ j)
    (fun a => IsLocalDiffeomorphAt.comp _ _ (hA.isLocalDiffeomorph a) (hl _ (hfA a)).1)
    (fun a => (hl _ (hfA a)).2.comp (hA.preserves a)
      ((hl _ (hfA a)).1.mdifferentiableAt (by simp))
      ((hA.isLocalDiffeomorph a).mdifferentiableAt (by simp)))
    (fun a b h => hA.injective (hki h)) hβ hβi he hei hg hgi
    (fun t y ht => by
      have hle : g t ≤ 0 := by rw [hlow t ht]; linarith [Real.exp_pos (-t)]
      show k (j (A.endMap (t, y))) = _
      rw [hA.apply_endMap, hβl _ _ hle, hlow t ht, neg_neg]) hsepA
  obtain ⟨JB, hJB, hJBo, hJBi, hJBe, hJBc⟩ := B.exists_patch (o := -B.orientation) (oV := oV)
    (κ := k' ∘ j')
    (fun b => IsLocalDiffeomorphAt.comp _ _ (hB.isLocalDiffeomorph b) (hr _ (hfB b)).1)
    (fun b => (hr _ (hfB b)).2.comp
      ((Manifold.Orientation.preserves_neg_neg_iff.2 hB.preserves) b)
      ((hr _ (hfB b)).1.mdifferentiableAt (by simp))
      ((hB.isLocalDiffeomorph b).mdifferentiableAt (by simp)))
    (fun a b h => hB.injective (hki' h)) hβ hβi he hei
    (h := fun t => g (-t)) (fun t => IsLocalDiffeomorphAt.comp (g := g) _ _
      ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph t) (hg (-t)))
    (hgi.comp neg_injective)
    (fun t y ht => by
      have hge : g (-t) = Real.exp (-t) := hexp (-t) (by linarith)
      show k' (j' (B.endMap (t, y))) = β (g (-t), e y)
      rw [hB.apply_endMap, hβr _ _ (hge ▸ (Real.exp_pos _).le), hge]
      rfl) hsepB
  -- the images
  have hmemβ : ∀ s y, β (s, e y) ∈ range jM := fun s y => by
    rw [hjMr]
    rcases le_total s 0 with hs' | hs'
    · rw [hβl s _ hs']
      exact .inl ⟨_, (W.collar_mem_iff hU _ _).2 ((hUe _).2 (mem_range_self y)), rfl⟩
    · rw [hβr s _ hs']
      exact .inr ⟨_, (W'.collar_mem_iff hU' _ _).2 ((hUe' _).2 (mem_range_self y)), rfl⟩
  have hmemA : ∀ a, JA a ∈ range jM := fun a => by
    by_cases ha : a ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := ha
      exact hJAe t y ▸ hmemβ _ _
    · rw [hJAc a ha, hjMr]
      exact .inl ⟨_, (hA.range_eq.le (mem_range_self a)).1, rfl⟩
  have hmemB : ∀ b, JB b ∈ range jM := fun b => by
    by_cases hb : b ∈ range B.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hb
      exact hJBe t y ▸ hmemβ _ _
    · rw [hJBc b hb, hjMr]
      exact .inr ⟨_, (hB.range_eq.le (mem_range_self b)).1, rfl⟩
  -- read in `M`
  have hemb : Topology.IsEmbedding jM :=
    (hjM.isLocalHomeomorph.isOpenEmbedding_of_injective hjMi).isEmbedding
  choose f hf using hmemA
  choose f' hf' using hmemB
  have hfd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun a =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hjM _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hJA a)
        (.of_forall fun x => (hf x).symm))
      ((hemb.continuous_iff.2 (by
        rw [show jM ∘ f = JA from funext hf]
        exact hJA.contMDiff.continuous)).continuousAt)
  have hfd' : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f' := fun b =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (hjM _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hJB b)
        (.of_forall fun x => (hf' x).symm))
      ((hemb.continuous_iff.2 (by
        rw [show jM ∘ f' = JB from funext hf']
        exact hJB.contMDiff.continuous)).continuousAt)
  refine Filling.delta_eq_mk_of_cover A B M hfd hfd' (fun a => ?_) (fun b => ?_)
    (fun a b h => hJAi (by rw [← hf a, h, hf b])) (fun a b h => hJBi (by rw [← hf' a, h, hf' b]))
    (fun t y => hjMi ?_) (fun a b h => ?_) (eq_univ_of_forall fun m => ?_)
  · exact Manifold.Orientation.PreservesAt.of_comp_left (hjMo _)
      ((hJAo a).congr_of_eventuallyEq (.of_forall fun x => (hf x).symm))
      ((hjM _).mdifferentiableAt (by simp)) ((hfd a).mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.of_comp_left (hjMo _)
      ((hJBo b).congr_of_eventuallyEq (.of_forall fun x => (hf' x).symm))
      ((hjM _).mdifferentiableAt (by simp)) ((hfd' b).mdifferentiableAt (by simp))
  · rw [hf, hf', hJAe, hJBe, neg_neg]
  · by_contra ha
    have h' : JA a = JB b := by rw [← hf a, h, hf' b]
    rw [hJAc a ha] at h'
    by_cases hb : b ∈ range B.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hb
      exact hsepA a ha _ _ (h'.trans (hJBe t y))
    · exact hne a _ (h'.trans (hJBc b hb))
  · -- covering
    have hβcov : ∀ s y, jM m = β (s, e y) → m ∈ range f ∪ range f' := fun s y h => by
      obtain ⟨t, rfl⟩ := hgs s
      exact .inl ⟨A.endMap (t, y), hjMi (by rw [hf, hJAe, h])⟩
    rcases hjMr.le (mem_range_self m) with ⟨w, hw, hwm⟩ | ⟨w, hw, hwm⟩
    · by_cases hb : w ∈ ((𝓡∂ 1).prod I).boundary W.carrier
      · obtain ⟨⟨u, x⟩, hu, rfl⟩ := W.boundary_eq.le hb
        obtain ⟨y, rfl⟩ := (hUe x).1 ((W.collar_mem_iff hU u x).1 hw)
        refine hβcov 0 y ?_
        rw [hβl 0 _ le_rfl, neg_zero, ← hwm, ← show u = Manifold.halfLineMk 0 from by
          rw [← Manifold.halfLineMk_coord u]
          exact congrArg _ hu]
      · obtain ⟨a, rfl⟩ := hA.range_eq.ge ⟨hw, hb⟩
        by_cases ha : a ∈ range A.endMap
        · obtain ⟨⟨t, y⟩, rfl⟩ := ha
          refine hβcov (-Real.exp (-t)) y ?_
          rw [hβl _ _ (neg_nonpos.2 (Real.exp_pos _).le), neg_neg, ← hwm, hA.apply_endMap]
        · exact .inl ⟨a, hjMi (by rw [hf, hJAc a ha]; exact hwm)⟩
    · by_cases hb : w ∈ ((𝓡∂ 1).prod I).boundary W'.carrier
      · obtain ⟨⟨u, x⟩, hu, rfl⟩ := W'.boundary_eq.le hb
        obtain ⟨x, rfl⟩ := φ.surjective x
        obtain ⟨y, rfl⟩ := (hUe' x).1 ((W'.collar_mem_iff hU' u (φ x)).1 hw)
        refine hβcov 0 y ?_
        rw [hβr 0 _ le_rfl, ← hwm, ← show u = Manifold.halfLineMk 0 from by
          rw [← Manifold.halfLineMk_coord u]
          exact congrArg _ hu]
        rfl
      · obtain ⟨b, rfl⟩ := hB.range_eq.ge ⟨hw, hb⟩
        by_cases hb' : b ∈ range B.endMap
        · obtain ⟨⟨t, y⟩, rfl⟩ := hb'
          refine hβcov (Real.exp (-t)) y ?_
          rw [hβr _ _ (Real.exp_pos _).le, ← hwm, hB.apply_endMap]
          rfl
        · exact .inr ⟨b, hjMi (by rw [hf', hJBc b hb']; exact hwm)⟩

end BordismPresentation.Signature
