/-
The connecting manifold whose outgoing collar follows a given collar of the world sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.CollarEnd
import Canon.DefectTQFT.Proofs.FRS.Filling.CollarPush
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold

/-!
# An adapted connecting manifold

For a collar `c` of the boundary of a world sheet some connecting manifold has, near the double,
collar lines which stand vertically over the bulk insertions and follow the lines of `c` in the
middle slice from the boundary.

## Main definitions

* `DefectTQFT.FRS.IsAdaptedTo`: these properties.

## Main results

* `DefectTQFT.FRS.exists_isAdaptedTo_of_push`: those of a given push, at any small speed.
* `DefectTQFT.FRS.exists_isAdaptedTo`: such connecting manifolds exist.
-/

open CategoryTheory MonoidalCategory Set Function Filter DGGPR Manifold RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Up to the depth `δ` the outgoing collar of `W` is vertical over the bulk insertions and runs
`ρ` times as fast along the lines of `c` from the boundary, in the slice `t = 0`; vectors at the
double are pushed accordingly, those along the fibres to positive multiples. -/
structure IsAdaptedTo (D : Double X)
    (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
    (e : W.carrier → X.carrier × ℝ) (c : BoundaryCollar X.carrier) (ρ δ : ℝ) : Prop where
  speed_pos : 0 < ρ
  depth_pos : 0 < δ
  over_bulk : ∀ σ ∈ Icc 0 δ, ∀ m : MarkedPoint C D.surface.surface, ∀ b : X.Bulk,
    (D.incl m.pt).1 = X.bulkPt b →
      e (W.outCollar (halfLineMk σ, m.pt)) = (X.bulkPt b, (1 - σ) * (D.incl m.pt).2) ∧
      pushedVec W e m σ = (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec,
        (1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec)
  at_seam : ∀ σ ∈ Icc 0 δ, ∀ m ∈ D.surface.marks, ∀ q : c.base.carrier,
    D.incl m.pt = (c.point 0 q, 0) →
      e (W.outCollar (halfLineMk σ, m.pt)) = (c.point (ρ * σ) q, 0) ∧
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec = 0 →
        ∃ a > (0 : ℝ), pushedVec W e m σ = (0, a * rateAlong (fun z => (D.incl z).2) m.pt m.vec))

variable {D : Double X} {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {Ψ : EuclideanHalfSpace 1 × X.carrier → X.carrier}

omit [RightRigidCategory C] in
/-- Where the collar is a push of the base with the fibres shrunk, so is the pushed vector. -/
theorem pushedVec_of_push (hD : D.IsConnectingManifold W e)
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {σ ρ : ℝ}
    {m : MarkedPoint C D.surface.surface}
    (hform : ∀ᶠ z in 𝓝 m.pt, e (W.outCollar (halfLineMk σ, z)) =
      (Ψ (halfLineMk (ρ * σ), (D.incl z).1), (1 - σ) * (D.incl z).2)) :
    pushedVec W e m σ =
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => Ψ (halfLineMk (ρ * σ), (D.incl z).1)) m.pt m.vec,
        (1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2)
      (fun z => Ψ (halfLineMk (ρ * σ), (D.incl z).1)) m.pt :=
    ((hΨ.comp (contMDiff_const.prodMk (contMDiff_fst.comp D.contMDiff_incl))).mdifferentiableAt
      (by simp))
  have h2 := ((contMDiff_snd.comp D.contMDiff_incl).mdifferentiableAt (by simp)
    (x := m.pt)).hasMFDerivAt.const_smul (1 - σ)
  rw [pushedVec_eq hD, Filter.EventuallyEq.mfderiv_eq hform]
  exact congrArg (fun T => T m.vec) (h1.hasMFDerivAt.prodMk h2).mfderiv

omit [RightRigidCategory C] in
/-- Such a collar stands vertically over a bulk insertion which the push fixes. -/
theorem collarLine_over_bulk (hD : D.IsConnectingManifold W e)
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {σ ρ : ℝ}
    {m : MarkedPoint C D.surface.surface} {b : X.Bulk} (hb : (D.incl m.pt).1 = X.bulkPt b)
    (hfix : ∀ᶠ y in 𝓝 (X.bulkPt b), ∀ s, Ψ (s, y) = y)
    (hform : ∀ᶠ z in 𝓝 m.pt, e (W.outCollar (halfLineMk σ, z)) =
      (Ψ (halfLineMk (ρ * σ), (D.incl z).1), (1 - σ) * (D.incl z).2)) :
    e (W.outCollar (halfLineMk σ, m.pt)) = (X.bulkPt b, (1 - σ) * (D.incl m.pt).2) ∧
      pushedVec W e m σ = (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec,
        (1 - σ) * rateAlong (fun z => (D.incl z).2) m.pt m.vec) := by
  have hev : ∀ᶠ z in 𝓝 m.pt, Ψ (halfLineMk (ρ * σ), (D.incl z).1) = (D.incl z).1 := by
    filter_upwards [((continuous_fst.comp D.incl.continuous).tendsto m.pt).eventually
      (hb ▸ hfix)] with z hz
    exact hz _
  refine ⟨?_, ?_⟩
  · rw [hform.self_of_nhds, hev.self_of_nhds, hb]
  · rw [pushedVec_of_push hD hΨ hform, Filter.EventuallyEq.mfderiv_eq hev]
    rfl

omit [RightRigidCategory C] in
/-- Such a collar follows the line of the push from the seam, and keeps vectors along the fibres
so. -/
theorem collarLine_at_seam (hD : D.IsConnectingManifold W e)
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) {σ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hσ : σ ∈ Icc 0 (1 / 2)) {m : MarkedPoint C D.surface.surface} {c : BoundaryCollar X.carrier}
    {q : c.base.carrier} (hline : Ψ (halfLineMk (ρ * σ), c.point 0 q) =
      c.point (halfLineCoord (halfLineMk (ρ * σ))) q)
    (hq : D.incl m.pt = (c.point 0 q, 0))
    (hform : ∀ᶠ z in 𝓝 m.pt, e (W.outCollar (halfLineMk σ, z)) =
      (Ψ (halfLineMk (ρ * σ), (D.incl z).1), (1 - σ) * (D.incl z).2)) :
    e (W.outCollar (halfLineMk σ, m.pt)) = (c.point (ρ * σ) q, 0) ∧
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec = 0 →
        ∃ a > (0 : ℝ),
          pushedVec W e m σ = (0, a * rateAlong (fun z => (D.incl z).2) m.pt m.vec)) := by
  refine ⟨?_, fun hvec =>
    ⟨1 - σ, sub_pos.2 (hσ.2.trans_lt one_half_lt_one), ?_⟩⟩
  · rw [hform.self_of_nhds, hq, hline, halfLineCoord_mk_of_nonneg (mul_nonneg hρ hσ.1), mul_zero]
  · rw [pushedVec_of_push hD hΨ hform]
    refine Prod.ext ?_ rfl
    have hx : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt :=
      (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
    have hs : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun x => Ψ (halfLineMk (ρ * σ), x))
        (D.incl m.pt).1 :=
      (hΨ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    let Q := mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => Ψ (halfLineMk (ρ * σ), x)) (D.incl m.pt).1
    exact ((congrArg (fun T => T m.vec) (mfderiv_comp m.pt hs hx)).trans
      ((congrArg Q hvec).trans (map_zero Q)))

omit [RightRigidCategory C] in
/-- **The connecting manifolds of a push.**  For a push along the lines of `c` which fixes the
neighbourhoods of the bulk insertions and every small speed `ρ` some connecting manifold has, up
to some depth, the pushed points, the fibres shrunk, as collar lines, and is adapted to `c`. -/
theorem exists_isAdaptedTo_of_push (D : Double X) (c : BoundaryCollar X.carrier)
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (hΨ0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hfix : ∀ x ∈ range X.bulkPt, ∀ᶠ y in 𝓝 x, ∀ s, Ψ (s, y) = y)
    (hline : ∀ s m, Ψ (s, c.point 0 m) = c.point (halfLineCoord s) m)
    (hrateΨ : ∀ x ∈ (𝓡∂ 2).boundary X.carrier,
      0 < halfLineRate (I := 𝓡∂ 2) (D.height ∘ Ψ) (halfLineMk 0, x)) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀,
      ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
        (e : W.carrier → X.carrier × ℝ), D.IsConnectingManifold W e ∧ ∃ δ₀ > (0 : ℝ),
          (∀ σ ∈ Icc 0 δ₀, ∀ y, e (W.outCollar (halfLineMk σ, y)) =
            (Ψ (halfLineMk (ρ * σ), (D.incl y).1), (1 - σ) * (D.incl y).2)) ∧
          ∀ δ ∈ Ioc 0 δ₀, IsAdaptedTo D W e c ρ δ := by
  have hh := D.isBoundaryDefining
  obtain ⟨ρ₀, hρ₀, hgerm⟩ := exists_regionCollarGerm_of_push hh.contMDiff
    hh.nonneg hh.eq_zero_iff D.contMDiff_incl D.incl_level hΨ hΨ0 hrateΨ
  refine ⟨ρ₀, hρ₀, fun ρ hρmem => ?_⟩
  have hρ := hρmem.1
  let g : EuclideanHalfSpace 1 × D.surface.surface.carrier → X.carrier × ℝ := fun p =>
    (Ψ (halfLineMap (fun t => ρ * t) p.1, (D.incl p.2).1),
      (1 - halfLineCoord p.1) * (D.incl p.2).2)
  have hgform : ∀ p, g p = (Ψ (halfLineMap (fun t => ρ * t) p.1, (D.incl p.2).1),
      (1 - halfLineCoord p.1) * (D.incl p.2).2) := fun _ => rfl
  obtain ⟨hg, hg0, hgrate⟩ := hgerm ρ hρmem g hgform
  obtain ⟨col, δ, hδ, hcol, hcinj, hcbij, hc0, hcpos, hcrate, hnear⟩ :=
    exists_regionCollar_of_germ hh.contMDiff D.injective_incl D.injective_mfderiv_incl
      D.incl_level hg hg0 hgrate
  obtain ⟨W, e, he, hinj, ho, hr, hout, heout⟩ :=
    D.isDoubling.exists_connectingManifold_of_collar hcol hcinj hcbij hc0 hcpos hcrate
  have hD : D.IsConnectingManifold W e := ⟨he, hinj, ho, hr, hout⟩
  have hform : ∀ σ ∈ Icc 0 δ, ∀ y, e (W.outCollar (halfLineMk σ, y)) =
      (Ψ (halfLineMk (ρ * σ), (D.incl y).1), (1 - σ) * (D.incl y).2) := fun σ hσ y => by
    refine (heout _).trans ((hnear _ ?_).trans ((hgform _).trans ?_))
    · show halfLineCoord (halfLineMk σ) ≤ δ
      rw [halfLineCoord_mk_of_nonneg hσ.1]
      exact hσ.2
    · show (Ψ (halfLineMap (fun t => ρ * t) (halfLineMk σ), _),
        (1 - halfLineCoord (halfLineMk σ)) * _) = _
      rw [halfLineMap_mk _ hσ.1, halfLineCoord_mk_of_nonneg hσ.1]
  refine ⟨W, e, hD, min δ (1 / 2), lt_min hδ one_half_pos,
    fun σ hσ => hform σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩,
    fun δ' hδ' => ⟨hρ, hδ'.1, fun σ hσ m b hb => ?_, fun σ hσ m _ q hq => ?_⟩⟩
  · exact collarLine_over_bulk hD hΨ hb (hfix _ (mem_range_self b))
      (Eventually.of_forall fun z => hform σ
        ⟨hσ.1, hσ.2.trans (hδ'.2.trans (min_le_left _ _))⟩ z)
  · exact collarLine_at_seam hD hΨ hρ.le ⟨hσ.1, hσ.2.trans (hδ'.2.trans (min_le_right _ _))⟩
      (hline _ q) hq (Eventually.of_forall fun z => hform σ
        ⟨hσ.1, hσ.2.trans (hδ'.2.trans (min_le_left _ _))⟩ z)

omit [RightRigidCategory C] in
/-- **Adapted connecting manifolds exist.** -/
theorem exists_isAdaptedTo (D : Double X) (c : BoundaryCollar X.carrier) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ) (ρ δ : ℝ),
      D.IsConnectingManifold W e ∧ IsAdaptedTo D W e c ρ δ := by
  obtain ⟨δc, hδc, hav⟩ := c.exists_depth_avoid (finite_range X.bulkPt).isClosed
    (range_subset_iff.2 X.bulkPt_interior)
  obtain ⟨Ψ, hΨ, hΨ0, hcl, hout, -, hline, hrateΨ⟩ := c.exists_linePush hδc
  obtain ⟨ρ, hρ, h⟩ := exists_isAdaptedTo_of_push D c hΨ hΨ0 (fun x hx => by
    have hx' : x ∉ c.map '' {q | halfLineCoord q.1 ≤ δc} := fun ⟨q, hq, e⟩ => hav q hq (e ▸ hx)
    filter_upwards [hcl.isOpen_compl.mem_nhds hx'] with y hy s
    exact hout s y hy) hline (hrateΨ _ D.isBoundaryDefining)
  obtain ⟨W, e, hD, δ, hδ, -, had⟩ := h ρ (right_mem_Ioc.2 hρ)
  exact ⟨W, e, ρ, δ, hD, had δ (right_mem_Ioc.2 hδ)⟩

end DefectTQFT.FRS

end
