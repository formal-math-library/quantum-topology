/-
The marked surface of the top of a lens.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensReading

/-!
# The top of a lens

The surface of the rounded handlebody is marked at the middle of every triangle of the double of
a region, framed from the last corner to the first, positive on the sheet and with the direction
that a strand of the row arriving there has.  If the collar of a filling is upright over the flat
part, every mark is reached over its middle in the sense of the lens reading, in every book.

## Main definitions

* `FieldTheoryResults.Orbifold.lensSurface`: the marked surface.

## Main results

* `FieldTheoryResults.Orbifold.exists_reachesMiddle`: its marks are reached.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (laneFraming)
open Canon.HandlebodyProfile (Surface edge edge_pos)
open Canon.StandardSurface (lift plane sign)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK₀ : IsRegionChart h₀ δ K₀)
  {Cat : Type u} {r : ℝ} (hr : 0 < r)

include hδ hK₀ in
/-- At the middle a triangle on a sheet has injective differential. -/
theorem mfderiv_sheet_ne_zero (a : Bool × RegionIndex g) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (lift g a.1 ∘ centreMap (δ a.2)) 0 ((1, 0) : ℝ × ℝ) ≠ 0 := by
  obtain ⟨D, hsm, hD, hdet⟩ := exists_hasFDerivAt_centreMap hδ hK₀ a.2
  have hflat : ∀ᶠ v in 𝓝 (centreMap (δ a.2) 0), planeProfile g v = edge :=
    (continuousAt_centreMap (δ a.2)).2 ▸ hδ.flat a.2
  have h := isLocalDiffeomorphAt_lift_comp hsm hD hflat _ hdet a.1
  intro e
  have := (h.mfderivToContinuousLinearEquiv (by simp)).injective
    (a₁ := ((1, 0) : ℝ × ℝ)) (a₂ := 0) (e.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst this :)

/-- The mark at the middle of a triangle on a sheet, with `r` times the vector of the triangle. -/
def lensMark (T : Cat) (a : Bool × RegionIndex g) : MarkedPoint Cat (atomSurface g).surface where
  pt := lift g a.1 (centreMap (δ a.2) 0)
  positive := (!regionClockwise a.2) == a.1
  vec := r • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (lift g a.1 ∘ centreMap (δ a.2)) 0 ((1, 0) : ℝ × ℝ)
  vec_ne_zero := smul_ne_zero hr.ne' (mfderiv_sheet_ne_zero hδ hK₀ a)
  colour := T

include hδ in
/-- The middles on the two sheets are distinct. -/
theorem lensMark_pt_injective (T : Cat) :
    Injective fun a => (lensMark hδ hK₀ hr T a).pt := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ e
  change lift g c (centreMap (δ x) 0) = lift g c' (centreMap (δ x') 0) at e
  rw [(continuousAt_centreMap (δ x)).2, (continuousAt_centreMap (δ x')).2] at e
  have hx := (hδ.flat x).self_of_nhds
  have hx' := (hδ.flat x').self_of_nhds
  obtain ⟨e₁, e₂⟩ := (lift_eq_lift_iff (hx ▸ edge_pos.le) (hx' ▸ edge_pos.le)).1 e
  have hpos : ∀ l, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l := fun l => by
    simp [stdSimplex.barycenter]
  obtain rfl := (hδ.eq_of_eq x x' _ _ hpos e₁).1
  rcases e₂ with rfl | e₂
  · rfl
  · exact absurd (hx.symm.trans e₂) edge_pos.ne'

/-- **The top of a lens**, marked at the middles of the double. -/
def lensSurface (T : Cat) : DecoratedSurface Cat where
  toExtendedSurface := atomSurface g
  marks := range (lensMark hδ hK₀ hr T)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rw [lensMark_pt_injective hδ hK₀ hr T e]

/-- The marks are the middles on the two sheets. -/
def lensMarkEquiv (T : Cat) : Bool × RegionIndex g ≃ ↥(lensSurface hδ hK₀ hr T).marks :=
  Equiv.ofInjective _ fun _ _ e => lensMark_pt_injective hδ hK₀ hr T (congrArg MarkedPoint.pt e)

variable [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **The marks are reached over their middles** in every book, if the collar is upright over the
flat part: at height `√edge - γ u` above, at its negative below. -/
theorem exists_reachesMiddle {n a : ℕ} {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}
    (hK : IsRegionChart h δ K) (T : Cat) (colS : PageStrand n → Cat)
    (hcol : ∀ x, colS (.inl (regionTri h x)) = T)
    {N : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface
      (lensSurface hδ hK₀ hr T).surface} {j : N.carrier → ℝ × ℝ × ℝ} {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (hcollar : ∀ c v, (∀ᶠ v' in 𝓝 v, planeProfile g v' = edge) →
      ∀ u ∈ Ioo (0 : ℝ) ε, j (N.outCollar (Manifold.halfLineMk u, lift g c v)) =
        (v.1, v.2, if c then √edge - γ * u else γ * u - √edge)) :
    ∃ e : ↥(lensSurface hδ hK₀ hr T).marks → Bool × RegionIndex g, Surjective e ∧
      ∀ i, ReachesMiddle colS h δ K j (e i).1 (e i).2 i.1 := by
  refine ⟨(lensMarkEquiv hδ hK₀ hr T).symm, (lensMarkEquiv hδ hK₀ hr T).symm.surjective, fun i => ?_⟩
  obtain ⟨⟨c, x⟩, rfl⟩ := (lensMarkEquiv hδ hK₀ hr T).surjective i
  rw [Equiv.symm_apply_apply]
  refine ⟨hcol x, ?_, ?_⟩
  · show (!(rowTable n (regionTri h x)).2) = (((!regionClockwise x) == c) == c)
    rw [rowTable_regionTri_snd]
    cases regionClockwise x <;> cases c <;> rfl
  obtain ⟨D, hsm, hD, hdet⟩ := exists_hasFDerivAt_centreMap hδ hK₀ x
  obtain ⟨-, hzero⟩ := continuousAt_centreMap (δ x)
  set b := δ x stdSimplex.barycenter
  have hb : planeProfile g b = edge := (hδ.flat x).self_of_nhds
  obtain ⟨U, hU, hUo, hbU⟩ := eventually_nhds_iff.1 (hδ.flat x)
  set P : Set (Surface g) := plane ⁻¹' U ∩
    {p | 0 < sign c * Canon.RegularFunction.incl p 2}
  have hplane : plane (lift g c b) = b := plane_sheet (hb ▸ edge_pos.le)
  have hP : IsOpen P := (hUo.preimage Canon.StandardSurface.contMDiff_plane.continuous).inter
    (isOpen_lt continuous_const (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp
      Canon.RegularFunction.isEmbedding_incl.continuous)))
  have hpP : lift g c (centreMap (δ x) 0) ∈ P := by
    rw [hzero]
    refine ⟨by rwa [mem_preimage, hplane], ?_⟩
    show 0 < sign c * _
    rw [incl_sheet (hb ▸ edge_pos.le), hb]
    cases c <;> simp [sign, Real.sqrt_pos.2 edge_pos]
  have hev : (plane : Surface g → ℝ × ℝ) ∘ (lift g c ∘ centreMap (δ x)) =ᶠ[𝓝 0]
      centreMap (δ x) := by
    have hm := (continuousAt_centreMap (δ x)).1.tendsto
    rw [hzero] at hm
    filter_upwards [hm.eventually (hUo.eventually_mem hbU)] with z hz
    exact plane_sheet (hU _ hz ▸ edge_pos.le)
  refine ⟨plane, P, γ, ε, r, hP, hpP, hγ, hε, hr,
    Canon.StandardSurface.contMDiff_plane.contMDiffOn, ?_, ?_, fun p hp u hu => ?_⟩
  · show plane (lift g c (centreMap (δ x) 0)) = b
    rw [hzero, hplane]
  · have hflat0 : ∀ᶠ v in 𝓝 (centreMap (δ x) 0), planeProfile g v = edge := by
      rw [hzero]; exact hδ.flat x
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (lift g c ∘ centreMap (δ x)) 0 :=
      (eventually_contMDiffAt_lift_comp c hsm hflat0).self_of_nhds.mdifferentiableAt (by simp)
    have hF : DifferentiableAt ℝ (planeChart K) b :=
      (hK.planeChart_regular hb).1.differentiableAt (by simp)
    have hπ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (planeChart K ∘ plane)
        ((lift g c ∘ centreMap (δ x)) 0) := by
      refine (hF.mdifferentiableAt).comp_of_eq _
        (Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp)) ?_
      rw [comp_apply, hzero, hplane]
    let Q : Fin 3 → ℝ × ℝ := fun l =>
      Complex.equivRealProdCLM (position (slots n) ((rowTable n (regionTri h x)).1 l))
    let A : ℝ × ℝ → ℝ × ℝ := fun z => ∑ l, centreWeights z l • Q l
    let LA : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Q 0 - Q 2) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q 1 - Q 2)
    have hA : A = fun z => (1 / 3 : ℝ) • (Q 0 + Q 1 + Q 2) + LA z := funext fun z => by
      simp [A, LA, centreWeights, Fin.sum_univ_three]
      module
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        ((planeChart K ∘ plane) ∘ (lift g c ∘ centreMap (δ x))) 0 LA := by
      refine ((hA ▸ LA.hasFDerivAt.const_add _ : HasFDerivAt A LA 0).congr_of_eventuallyEq
        ?_).hasMFDerivAt
      filter_upwards [hev, hK.planeChart_centreMap hδ x] with z hz hz'
      show planeChart K _ = _
      rw [show plane ((lift g c ∘ centreMap (δ x)) z) = centreMap (δ x) z from hz, hz']
    refine ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (planeChart K ∘ plane)
        ((lift g c ∘ centreMap (δ x)) 0)).map_smul r _).trans (congrArg (r • ·) ?_)
    refine (mfderiv_comp_apply 0 hπ hg ((1, 0) : ℝ × ℝ)).symm.trans ?_
    rw [hcomp.mfderiv]
    show LA (1, 0) = _
    simp [LA, Q, laneFraming]
  · have hp0 : 0 ≤ sign c * Canon.RegularFunction.incl p 2 := hp.2.le
    have := hcollar c (plane p) (eventually_of_mem (hUo.mem_nhds hp.1) hU) u hu
    rwa [Canon.StandardSurface.lift_plane hp0] at this

end FieldTheoryResults.Orbifold

end
