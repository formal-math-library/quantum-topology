/-
Squeezing the content of a column towards its axis.
-/
import Canon.DGGPR.Proofs.Local.ColumnCores
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.OpenFamily
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.SkeinStructure.GraphBasis.LateralShrink

/-!
# Squeezing the content of a column

A diffeomorphism of space that is the identity outside the short column and shrinks an inner box
towards the axis acts through a positive chart of the column on a closed manifold.  Composed with
maps that raise the axis, the shrunk box has every upward square upward.

## Main results

* `SkeinStructure.GraphBasis.exists_squeeze`: the diffeomorphisms.
* `SkeinStructure.GraphBasis.exists_pos_forall_shrink_upward`: how much shrinking suffices.
-/

open Set Function RibbonGraphB DGGPR DGGPR.Spanning Filter
open Skein (ofCoords3 coords3_ofCoords3 ofCoords3_coords3)
open Knot (coords3)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The differential of the shrinking. -/
theorem hasFDerivAt_lateralShrink (η : ℝ) (p : (ℝ × ℝ × ℝ)) :
    HasFDerivAt (lateralShrink η)
      ((η • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((η • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  ((((hasFDerivAt_fst (p := p)).sub_const (1 / 2)).const_mul η).const_add _).prodMk
    ((((((hasFDerivAt_fst (p := p.2)).comp p (hasFDerivAt_snd (p := p)))).sub_const
      (1 / 2)).const_mul η).const_add _ |>.prodMk
      ((hasFDerivAt_snd (p := p.2)).comp p (hasFDerivAt_snd (p := p))))

/-- The differential of the shrinking, applied. -/
theorem fderiv_lateralShrink (η : ℝ) (p v : (ℝ × ℝ × ℝ)) :
    fderiv ℝ (lateralShrink η) p v = (η * v.1, η * v.2.1, v.2.2) := by
  rw [(hasFDerivAt_lateralShrink η p).fderiv]
  simp

/-- The inner box that is shrunk. -/
def innerBox (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo a (1 - a) ×ˢ Ioo a (1 - a) ×ˢ Ioo (-(1 / 4) : ℝ) (5 / 4)

/-- **Squeezing.**  For a positive chart of a closed manifold on the short column there are a
diffeomorphism of space that is the identity outside the short column and shrinks the inner box,
and the diffeomorphism of the manifold that it induces through the chart. -/
theorem exists_squeeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] (o : Manifold.Orientation I M) {χ : (ℝ × ℝ × ℝ) → M}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hsub : shortColumn ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ)) I ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, (ℝ × ℝ × ℝ)) spaceOrientation).PreservesAt o χ p)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {a : ℝ} (ha : 0 < a) :
    ∃ (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Ψ : M ≃ₘ^∞⟮I, I⟯ M), ContDiff ℝ ∞ g ∧ Bijective g ∧
      (∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
        (fderiv ℝ g p (0, 0, 1))) ∧
      (∀ p ∉ shortColumn, g p = p) ∧ (∀ p, p ∈ shortColumn ↔ g p ∈ shortColumn) ∧
      EqOn g (lateralShrink η) (innerBox a) ∧ o.Preserves o Ψ ∧
      (∀ p ∈ U, Ψ (χ p) = χ (g p)) ∧ ∀ x ∉ χ '' shortColumn, Ψ x = x := by
  set O : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Ioo (-(1 / 2) : ℝ) (3 / 2) with hO
  have hOc : O ⊆ shortColumn := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    exact mem_shortColumn_iff.2
      ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, Ioo_subset_Icc_self h3⟩
  let lam : ℝ → ℝ := fun u => 1 - (1 - η) * Real.smoothTransition u
  have hlam : ∀ u, lam u ∈ Ioc 0 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [lam] <;> nlinarith
  have hmid : ∀ {l x : ℝ}, l ∈ Ioc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 →
      1 / 2 + l * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 := fun {l x} hl hx => by
    obtain ⟨hl0, hl1⟩ := hl
    obtain ⟨hx0, hx1⟩ := hx
    constructor <;> nlinarith
  let θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u x => ofCoords3 (lateralShrink (lam u) (coords3 x))
  have hci : Injective (coords3 : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ × ℝ)) := Knot.coords3_injective
  have hoi : Injective (ofCoords3 : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)) := fun p q h => by
    simpa using congrArg coords3 h
  have hsi : ∀ u, Injective (lateralShrink (lam u)) := fun u p q h => by
    have hl := (hlam u).1.ne'
    simp only [lateralShrink, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hl, or_false,
      sub_left_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hlc : ContDiff ℝ ∞ lam :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  obtain ⟨ψ, C, hC, hCO, hfix, hend⟩ := Canon.exists_ambientIsotopy_of_openFamily (θ := θ)
    (O := coords3 ⁻¹' O) (K := ofCoords3 '' (Icc a (1 - a) ×ˢ Icc a (1 - a) ×ˢ
      Icc (-(1 / 4) : ℝ) (5 / 4)))
    ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage coords3.continuous)
    (by
      refine ContDiff.contDiffOn (ofCoords3.contDiff.comp ?_)
      have hc : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => coords3 q.2 :=
        coords3.contDiff.comp contDiff_snd
      exact (contDiff_const.add ((hlc.comp contDiff_fst).mul (hc.fst.sub contDiff_const))).prodMk
        ((contDiff_const.add ((hlc.comp contDiff_fst).mul (hc.snd.fst.sub contDiff_const))).prodMk
          hc.snd.snd))
    (fun u x hx => by
      show coords3 (ofCoords3 _) ∈ O
      rw [coords3_ofCoords3]
      exact ⟨hmid (hlam u) hx.1, hmid (hlam u) hx.2.1, hx.2.2⟩)
    (fun u => ((hoi.comp (hsi u)).comp hci).injOn)
    (fun u x _ => by
      rw [show θ u = ofCoords3 ∘ lateralShrink (lam u) ∘ coords3 from rfl,
        (ofCoords3.hasFDerivAt.comp x
          ((hasFDerivAt_lateralShrink (lam u) _).comp x coords3.hasFDerivAt)).fderiv]
      refine hoi.comp fun p q h => hci ?_
      have hl := (hlam u).1.ne'
      simp [hl] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    (fun x _ => by simp [θ, lam, lateralShrink, Real.smoothTransition.zero])
    (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image ofCoords3.continuous)
    (by
      rintro _ ⟨p, hp, rfl⟩
      show coords3 (ofCoords3 p) ∈ O
      rw [coords3_ofCoords3]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hp
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p => coords3 (ψ.toFun 1 (ofCoords3 p))
  have hg : ContDiff ℝ ∞ g := coords3.contDiff.comp ((ψ.smooth_at 1).comp ofCoords3.contDiff)
  have hgO : ∀ p ∉ O, g p = p := fun p hp => by
    show coords3 (ψ.toFun 1 _) = p
    rw [hfix 1 _ fun h => hp (by simpa using hCO h), coords3_ofCoords3]
  have hgi : Injective g := hci.comp ((ψ.injective_at 1).comp hoi)
  have hgshort : ∀ p, p ∈ shortColumn ↔ g p ∈ shortColumn := fun p => by
    by_cases hp : p ∈ O
    · refine iff_of_true (hOc hp) ?_
      by_contra hn
      exact hn ((hgi (hgO _ fun h => hn (hOc h))).symm ▸ hOc hp)
    · rw [hgO p hp]
  have hgd : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1)) := fun p => by
    have hd : fderiv ℝ g p = coords3.comp ((fderiv ℝ (ψ.toFun 1) (ofCoords3 p)).comp ofCoords3) :=
      (coords3.hasFDerivAt.comp p
        ((((ψ.smooth_at 1).differentiable (by simp)) _).hasFDerivAt.comp p
          ofCoords3.hasFDerivAt)).fderiv
    rw [hd]
    refine (ψ.det_fderiv_pos 1 (ofCoords3 p)).trans_eq
      ((Skein.det3_coords3_eq_det _).symm.trans ?_)
    simp [Skein.ofCoords3_apply, GaussLinking.det3, det3]
  -- the induced diffeomorphism of the manifold
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let e : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ × ℝ) := coords3
  have hloc : ∀ x ∈ e ⁻¹' U, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      (χ ∘ e) x := fun x hx => by
    obtain ⟨A, hA, -⟩ := hor _ hx
    have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (χ ∘ e) y := by
      filter_upwards [(hU.preimage coords3.continuous).mem_nhds hx] with y hy
      exact (hχ.contMDiffAt (hU.mem_nhds hy)).comp y coords3.contDiff.contMDiff.contMDiffAt
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hd ?_
    rw [mfderiv_comp x ((hχ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (show MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, (ℝ × ℝ × ℝ)) e x from
        coords3.contDiff.contMDiff.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))]
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    refine Bijective.comp (g := ⇑(mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) I χ (e x))) ?_ ?_
    · rw [show ⇑(mfderiv 𝓘(ℝ, (ℝ × ℝ × ℝ)) I χ (e x)) = A from funext fun v => (hA v).symm]
      exact A.bijective
    · exact ⟨hci, fun p => ⟨ofCoords3 p, coords3_ofCoords3 p⟩⟩
  obtain ⟨Ψ, hΨ, hΨfix, hΨeq⟩ := Manifold.exists_diffeomorph_implantOn (I := I) o
    (q := χ ∘ e) (W := e ⁻¹' U) (hU.preimage coords3.continuous) hloc
    (fun x hx y hy h => hci (hinj hx hy h)) (C := C) (φ := ψ.toFun)
    ⟨ψ.smooth, ψ.map_zero, hC, fun s p hp => hfix s p hp,
      fun s => ⟨ψ.injective_at s, fun y => ⟨ψ.invFun s y, ψ.right_inv s y⟩⟩,
      fun s p => ψ.det_fderiv_pos s p⟩
    (hCO.trans (preimage_mono (hOc.trans hsub)))
  refine ⟨g, Ψ, hg, ⟨hgi, fun p => ⟨coords3 (ψ.invFun 1 (ofCoords3 p)), ?_⟩⟩, hgd,
    fun p hp => hgO p fun h => hp (hOc h), hgshort, ?_, hΨ, fun p hp => ?_, fun x hx => hΨfix x ?_⟩
  · show coords3 (ψ.toFun 1 (ofCoords3 (coords3 _))) = p
    rw [ofCoords3_coords3, ψ.right_inv, coords3_ofCoords3]
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    show coords3 (ψ.toFun 1 (ofCoords3 p)) = _
    rw [hend _ (mem_image_of_mem _
      ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3⟩)]
    simp [θ, lam, Real.smoothTransition.one]
  · have h := hΨeq (ofCoords3 p) (by simpa [e] using hp)
    simpa [e, g] using h
  · rintro ⟨y, hy, rfl⟩
    exact hx ⟨e y, hOc (hCO hy), rfl⟩

/-- Enough shrinking makes every upward square upward after a map that raises the axis. -/
theorem exists_pos_forall_shrink_upward {ι : Type*} [Finite ι] {Θ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hΘ : ContDiff ℝ ∞ Θ) (haxis : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (fderiv ℝ Θ (1 / 2, 1 / 2, t) (0, 0, 1)).2.2)
    (κ : ι → ℝ × ℝ → (ℝ × ℝ × ℝ)) (hκ : ∀ i, ContDiff ℝ ∞ (κ i))
    (hup : ∀ i, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ i) q (0, 1)).2.2 ∧ (κ i q).2.2 ∈ Icc 0 1) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ ∀ i, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (lateralShrink η (κ i q))
        (fderiv ℝ (lateralShrink η) (κ i q) (fderiv ℝ (κ i) q (0, 1)))).2.2 := by
  have hev : ∀ i, ∀ q ∈ unitSquare, ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (0, q),
      0 < (fderiv ℝ Θ (lateralShrink x.1 (κ i x.2))
        (fderiv ℝ (lateralShrink x.1) (κ i x.2) (fderiv ℝ (κ i) x.2 (0, 1)))).2.2 := by
    intro i q hq
    refine (Continuous.continuousAt ?_).eventually (Ioi_mem_nhds ?_)
    · simp only [fderiv_lateralShrink]
      have hd : Continuous fun x : ℝ × (ℝ × ℝ) => fderiv ℝ (κ i) x.2 (0, 1) :=
        ((hκ i).continuous_fderiv (by simp)).comp continuous_snd |>.clm_apply continuous_const
      have hk : Continuous fun x : ℝ × (ℝ × ℝ) => κ i x.2 := (hκ i).continuous.comp continuous_snd
      have hΘc := hΘ.continuous_fderiv (by simp)
      have hs : Continuous fun x : ℝ × (ℝ × ℝ) => lateralShrink x.1 (κ i x.2) := by
        unfold lateralShrink
        fun_prop
      exact continuous_snd.comp (continuous_snd.comp ((hΘc.comp hs).clm_apply
        ((continuous_fst.mul hd.fst).prodMk ((continuous_fst.mul hd.snd.fst).prodMk hd.snd.snd))))
    · obtain ⟨h1, h2⟩ := hup i q hq
      have e : lateralShrink 0 (κ i q) = (1 / 2, 1 / 2, (κ i q).2.2) := by simp [lateralShrink]
      have e' : ((0 : ℝ), (0 : ℝ), (fderiv ℝ (κ i) q (0, 1)).2.2) =
          (fderiv ℝ (κ i) q (0, 1)).2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
      simp only [e, fderiv_lateralShrink, zero_mul, e', map_smul]
      exact mul_pos h1 (haxis _ h2)
  have hall : ∀ i, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (lateralShrink η (κ i q))
        (fderiv ℝ (lateralShrink η) (κ i q) (fderiv ℝ (κ i) q (0, 1)))).2.2 := fun i =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (hev i)
  obtain ⟨η, ⟨h, hle⟩, hpos⟩ := ((((eventually_all.2 hall).and
    (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hpos, hle, h⟩

end SkeinStructure.GraphBasis

end
