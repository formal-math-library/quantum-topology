/-
Products with the line as open parts of a product of a complex with the interval.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.DefectTQFT.SmoothBord.Product
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Products with the line as open parts of a product

If a stratified manifold is an open part of a labelled complex, then its product with the line is an
open part of each product of the complex with an interval.

## Main results

* `DefectTQFT.StratifiedComplex.IsProduct.isOriented_prodChart`: oriented charts of the product.
* `DefectTQFT.StratifiedComplex.IsProduct.exists_isOpenPart`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification SignedModel
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.IsProduct

variable {n c j : ℕ} {L : Fin (n + 1) → Type u} {M : StratifiedComplex L (c + 1)}
  {W : StratifiedComplex L c} {i o : ℕ → ℕ} {g : ℕ → (ℕ → ℝ) × ℝ} {a b : ℝ}

section Charts

variable {Z : Type*} [TopologicalSpace Z] {φ : Z → M.Space} {K : Set ℝ} {τ : ℝ → ℝ}
  {Φ : Z × K → W.Space}

/-- The product of an oriented chart of `M` with an interval is an oriented chart of the product of
`M` with an interval, with heights that grow. -/
theorem isOriented_prodChart (h : IsProduct M W i o g a b)
    {e : OpenPartialHomeomorph Z (SignedModel (univ : Set (Fin j → ℝ)))} (he : M.IsOriented φ e)
    (hφ : ∀ z y, M.labelAt (φ z) = some y → (y.1 : ℕ) ≤ j + (c + 1)) (hτ : ∀ t, 0 < deriv τ t)
    (hΦc : Continuous Φ) (hΦ : ∀ p, evalAt W g (Φ p) = ((φ p.1).1, τ p.2)) :
    W.IsOriented Φ (MaximalAtlas.prodChart K e) := by
  rintro s hs hT ⟨z, t⟩ hz hzs -
  obtain ⟨u, hu, huT, A, hA, hAs⟩ := h.exists_affine hs hT
  have hzu : M.support (φ z).1 = u := by simpa only [hΦ] using (hAs _ hzs).1
  obtain ⟨q, hq, hqy⟩ := he hu huT z hz.1.1 hzu (by simp)
  have hd (t : ℝ) : DifferentiableAt ℝ τ t := differentiableAt_of_deriv_ne_zero (hτ t).ne'
  have h1 (y : Fin (j + 1) → ℝ) : HasLocalDegree 1 (mapLast j τ) y := by
    refine hasLocalDegree_of_hasFDerivAt (hasFDerivAt_mapLast (hd _)) ?_
      (.of_forall fun y => (hasFDerivAt_mapLast (hd _)).continuousAt)
    rw [det_prodMap]
    simpa [sign_one, ContinuousLinearMap.det] using hτ _
  have h2 := (hq.prod t).comp ((h1 _).comp (hA _))
  rw [one_mul, mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_comm] at h2
  refine ⟨_, h2, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hqy,
    hΦc.continuousAt.eventually (eventually_support_subset _)] with y hy hys
  have hlab : W.labelAt (Φ y) = M.labelAt (φ y.1) := h.labelAt_eq _ _ (by rw [hΦ])
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (Φ y).2.2.2.1)
  have h3 := W.card_le hx
  have h4 := hφ y.1 x (hlab.symm.trans hx)
  rw [hzs] at hys
  rw [(hAs _ (Finset.eq_of_subset_of_card_le hys (by omega)).symm).2, hΦ, hy]
  show _ = A (mapLast j τ (snocEquiv j (Prod.map q id ((snocEquiv j).symm
    (snocEquiv j ((e y.1).2, y.2))))))
  simp [mapLast]

/-- The same for all charts of the product. -/
theorem isOriented_of_mem_prod (h : IsProduct M W i o g a b)
    {G : StructureGroupoid (SignedModel (univ : Set (Fin j → ℝ)))} {A : MaximalAtlas G Z}
    (hA : ∀ e ∈ A.charts, M.IsOriented φ e) {G' : StructureGroupoid (SignedModel (lastIn j K))}
    [ClosedUnderRestriction G'] (hG : ∀ τ ∈ G, liftPartial K τ ∈ G')
    (hG' : G' ≤ degreeGroupoid (lastIn j K))
    (hφ : ∀ z y, M.labelAt (φ z) = some y → (y.1 : ℕ) ≤ j + (c + 1)) (hτ : ∀ t, 0 < deriv τ t)
    (hΦc : Continuous Φ) (hΦ : ∀ p, evalAt W g (Φ p) = ((φ p.1).1, τ p.2))
    {e : OpenPartialHomeomorph (Z × K) (SignedModel (lastIn j K))}
    (he : e ∈ (A.prod K hG).charts) : W.IsOriented Φ e :=
  .of_compatible fun z _ => by
    obtain ⟨e', he', hz⟩ := A.exists_mem_source z.1
    exact ⟨MaximalAtlas.prodChart K e', ⟨⟨hz, trivial⟩, trivial⟩,
      h.isOriented_prodChart (hA e' he') hφ hτ hΦc hΦ,
      hG' ((A.prod K hG).compatible e he _ (MaximalAtlas.prodChart_mem_prod A hG he'))⟩

end Charts

/-- If a stratified manifold is an open part of `M`, then its product with the line is an open part
of each product of `M` with an interval, with heights that grow. -/
theorem isOpenPart_prodLine (h : IsProduct M W i o g a b) {d : ℕ} {X : Type*} [TopologicalSpace X]
    {S : Stratification fullSpace d X} {l : X → Σ i, L i} {f : X → M.Space}
    (hf : M.IsOpenPart S l f) {τ : ℝ → ℝ} (hτ : ∀ t, 0 < deriv τ t)
    {F : X × (univ : Set ℝ) → W.Space} (hF : IsOpenEmbedding F)
    (hFE : ∀ p, evalAt W g (F p) = ((f p.1).1, τ p.2)) :
    W.IsOpenPart S.prodLine (fun p => l p.1) F where
  isOpenEmbedding := hF
  labelAt_eq p := (h.labelAt_eq _ (f p.1) (by rw [hFE])).trans (hf.labelAt_eq _)
  mem_stratum p := by
    obtain ⟨j, hj, hp⟩ := hf.mem_stratum p.1
    exact ⟨j + 1, by omega, mem_stratumOf_prodSkeleton.2 hp⟩
  isOriented he := h.isOriented_of_mem_prod (fun _ => hf.isOriented)
    (fun _ => liftPartial_mem_degreeGroupoid univ) le_rfl (fun z y hy => by
      obtain ⟨j, hj, hz⟩ := hf.mem_stratum z
      obtain rfl := Option.some_inj.1 (hy.symm.trans (hf.labelAt_eq z))
      have h1 : j ≤ d := not_lt.1 fun h1 => (S.stratum_eq_empty h1).subset hz
      omega) hτ hF.continuous hFE he
  isOriented_stratum {j e} he := by
    cases j with
    | zero => exact fun _ _ _ z => absurd z.2.1 id
    | succ j =>
      let Φ (p : S.stratum j × (univ : Set ℝ)) : W.Space := F (p.1, p.2)
      have hΦ : Continuous Φ := hF.continuous.comp (by fun_prop)
      refine isOriented_of_isIsoAt smoothGroupoid_le_degreeGroupoid he fun z _ =>
        ⟨_, _, _, Φ, prodStratumHomeomorph S.skeleton univ j, fun e' he' =>
          h.isOriented_of_mem_prod (φ := fun y : S.stratum j => f y) (Φ := Φ)
            (fun _ => hf.isOriented_stratum) (fun _ => liftPartial_mem_smoothGroupoid univ)
            smoothGroupoid_le_degreeGroupoid (fun y w hy => ?_) hτ hΦ (fun p => hFE _) he',
          MaximalAtlas.isIsoAt_comap _ _ (Homeomorph.isLocalHomeomorph _) z, .rfl⟩
      obtain ⟨x, hx, hxj⟩ := hf.mem_stratum_iff.1 y.2
      obtain rfl := Option.some_inj.1 (hx.symm.trans hy)
      omega

/-- If a stratified manifold is an open part of `M`, then its product with the line is an open part
of each product of `M` with an interval, between any two heights; the height of one slice may be
chosen. -/
theorem exists_isOpenPart (h : IsProduct M W i o g a b) {d : ℕ} {X : Type*} [TopologicalSpace X]
    {S : Stratification fullSpace d X} {l : X → Σ i, L i} {f : X → M.Space}
    (hf : M.IsOpenPart S l f) {p q : ℝ} (hp : a ≤ p) (hq : q ≤ b) {t : ℝ} (ht : t ∈ Ioo p q)
    (s : (univ : Set ℝ)) : ∃ F : X × (univ : Set ℝ) → W.Space,
      W.IsOpenPart S.prodLine (fun y => l y.1) F ∧
      (∀ y, (evalAt W g (F y)).1 = (f y.1).1 ∧ (evalAt W g (F y)).2 ∈ Ioo p q) ∧
      ∀ x, evalAt W g (F (x, s)) = ((f x).1, t) := by
  have hpq : 0 < q - p := sub_pos.2 (ht.1.trans ht.2)
  obtain ⟨r, hr⟩ : (t - p) / (q - p) ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid, mem_Ioo, div_pos_iff_of_pos_right hpq, div_lt_one hpq]
    exact ⟨sub_pos.2 ht.1, sub_lt_sub_right ht.2 p⟩
  let τ (t : ℝ) : ℝ := p + (q - p) * Real.sigmoid (t + (r - s))
  have hτs : τ s = t := by
    rw [← add_sub_cancel p t, ← mul_div_cancel₀ (t - p) hpq.ne', ← hr]
    exact congrArg (fun y => p + (q - p) * Real.sigmoid y) (add_sub_cancel s.1 r)
  have hτd (t : ℝ) : 0 < deriv τ t := by
    rw [((((Real.hasDerivAt_sigmoid _).comp_add_const t (r - s)).const_mul (q - p)).const_add
      p).deriv]
    exact mul_pos hpq (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
  have hτm : StrictMono τ := strictMono_of_deriv_pos hτd
  have hτr : range τ = Ioo p q := by
    have h1 := affineHomeomorph_image_Ioo (q - p) p 0 1 hpq
    rw [← Real.range_sigmoid, ← (Homeomorph.addRight (r - s)).surjective.range_comp,
      ← range_comp] at h1
    simpa [τ, Function.comp_def, add_comm] using h1
  have hτ (t : ℝ) : τ t ∈ Ioo p q := hτr ▸ mem_range_self t
  let T (t : (univ : Set ℝ)) : Icc a b := ⟨τ t, hp.trans (hτ t).1.le, (hτ t).2.le.trans hq⟩
  have hT : IsOpenEmbedding T := by
    have h1 : IsEmbedding τ := hτm.isEmbedding_of_ordConnected (hτr ▸ ordConnected_Ioo)
    refine ⟨.of_comp ?_ continuous_subtype_val (h1.comp .subtypeVal), ?_⟩
    · exact (h1.continuous.comp continuous_subtype_val).subtype_mk _
    · have h2 : range T = Subtype.val ⁻¹' Ioo p q := by
        rw [← hτr]
        exact Set.ext fun x => ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩,
          fun ⟨t, ht⟩ => ⟨⟨t, trivial⟩, Subtype.ext ht⟩⟩
      exact h2 ▸ isOpen_Ioo.preimage continuous_subtype_val
  let F (z : X × (univ : Set ℝ)) : W.Space := h.toHomeomorph.symm (f z.1, T z.2)
  have hF : IsOpenEmbedding F :=
    h.toHomeomorph.symm.isOpenEmbedding.comp (hf.isOpenEmbedding.prodMap hT)
  have hE (z) : evalAt W g (F z) = ((f z.1).1, τ z.2) := h.evalAt_toHomeomorph_symm _
  exact ⟨F, h.isOpenPart_prodLine hf hτd hF hE, fun y => by rw [hE]; exact ⟨rfl, hτ _⟩,
    fun x => by rw [hE, hτs]⟩

end DefectTQFT.StratifiedComplex.IsProduct
