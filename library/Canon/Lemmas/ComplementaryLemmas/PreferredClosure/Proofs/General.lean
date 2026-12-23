/-
Preferred closures of a knot that bounds a surface in a closed oriented 3-manifold.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.ClosedProduct
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Proofs.Relative

/-!
# Preferred closures in any closed oriented 3-manifold

Let a knot in a closed oriented 3-manifold bound a surface.  In the closed manifold of a preferred
closure a product of a punctured torus and a circle is attached to the exterior of the knot, the
circles to the meridians and the boundary of the punctured torus to the longitude that the Seifert
surface provides.  The capped surface has the class of the Seifert surface together with one copy of
the punctured torus.

## Main results

* `ComplementaryLemmas.PreferredClosure.exists_diffeomorph_of_isPreferredClosure`: the closed manifold of a
  preferred closure, relative to the exterior.
* `ComplementaryLemmas.PreferredClosure.exists_isProductAttached_of_isPreferredClosure`: the same as a union
  of two parts.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FurtherProofs.InstantonKnot Sutured

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [PathConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {G : KnotClosure K oZ}

omit [CompactSpace Z] [PathConnectedSpace Z] in
/-- The exterior of a thicker tube lies in the interior of the exterior of a closure. -/
theorem exterior_thickTube_subset {T : Knot.Tube K} (hE : range G.inclusion = T.exterior) :
    (thickTube T).exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M := by
  obtain ⟨_, hj, hs, ho, -⟩ := G.isKnotExterior
  intro y hy
  obtain ⟨x, rfl⟩ : y ∈ range G.inclusion := hE.superset
    ((mem_exterior_iff T _).2 (le_of_lt (mem_exteriorInterior_of_thickTube T hy)))
  refine mem_image_of_mem _ ?_
  by_contra hx
  obtain ⟨t, w, hw⟩ := (mem_boundary_iff_exists_tube hj hs (bijective_mfderiv_of_preserves ho) hE
    x).1 (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 hx)
  have h1 := (apply_mem_exterior_thickTube_iff T).1 (hw ▸ hy)
  rw [Circle.norm_coe] at h1
  norm_num at h1

/-- **The closed manifold of a preferred closure** of a knot that bounds a surface is diffeomorphic,
relative to the exterior of a tube, to this exterior with the product of a punctured torus and a
circle attached.  The circles are attached to the meridians of the tube and the boundary of the
punctured torus to its longitudes, one of which is where the Seifert surface leaves the tube.  The
capped surface has the class of the Seifert surface together with one copy of the punctured
torus. -/
theorem exists_diffeomorph_of_isPreferredClosure (hK : ∃ F, Knot.IsSeifertSurface K F)
    (hG : IsPreferredClosure G) :
    ∃ (T : Knot.Tube K) (f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y) (η : Closed T → ℂ),
      (thickTube T).exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M ∧
      (∀ x h, f (thinExterior T ⟨G.inclusion x, h⟩) = G.closure.inclM x) ∧
      (∀ t (z : Circle), thickTube T 0 (t, z) ∈ G.seifertSurface ↔ z = 1) ∧
      Continuous η ∧ (∀ y, ‖η y‖ = 1) ∧
      {y | η y = 1} = thinExterior T '' {x | x.1 ∈ G.seifertSurface} ∪
        range (fun p => attachedProduct T (p, 1)) ∧
      SameClassOn univ η (G.cappedDual ∘ f) := by
  obtain ⟨T, ε, θ, h, hE⟩ := exists_isSeifertMap_seifertSurface hK G
  obtain ⟨oY, hY⟩ := exists_orientation T oZ
  obtain ⟨f, -, hc, hf⟩ := exists_diffeomorph_cappedDual h hG hE hY
  refine ⟨T, f, cappedDual T ε θ, exterior_thickTube_subset hE, hf, fun t z => ?_,
    h.contMDiff_cappedDual.continuous, h.norm_cappedDual, h.setOf_cappedDual_eq_union, hc⟩
  have h0 : ((3 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hn : ‖((3 / 2 : ℝ) : ℂ) * z‖ = 3 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  have hz : T 0 (t, ((3 / 2 : ℝ) : ℂ) * z) ∉ K.carrier :=
    notMem_carrier (T.apply_mem_exterior_iff.2 (by rw [hn]; norm_num))
  rw [Knot.Tube.scale_apply, ← h.eq_one_iff _ hz,
    h.apply_tube _ _ (mul_ne_zero h0 z.coe_ne_zero) (by rw [hn]; norm_num), hn,
    mul_div_cancel_left₀ _ h0, collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe z),
    Circle.coe_eq_one]

/-- **The closed manifold of a preferred closure as a union**: for a knot that bounds a surface it
consists of the exterior of a tube `T` of the knot and of a product `S × S¹`, for a surface `S` of
genus one with one boundary circle, attached as in `exists_diffeomorph_of_isPreferredClosure`. -/
theorem exists_isProductAttached_of_isPreferredClosure (hK : ∃ F, Knot.IsSeifertSurface K F)
    (hG : IsPreferredClosure G) :
    ∃ (T : Knot.Tube K) (S : Type) (_ : TopologicalSpace S) (δ : Circle → S) (i : T.exterior → G.Y)
      (k : S × Circle → G.Y) (η : G.Y → ℂ), IsProductAttached T δ i k ∧
        T.exterior ⊆ G.inclusion '' (𝓡∂ 3).interior G.M ∧
        (∀ x h, i ⟨G.inclusion x, h⟩ = G.closure.inclM x) ∧
        (∀ t (z : Circle), T 0 (t, z) ∈ G.seifertSurface ↔ z = 1) ∧
        Continuous η ∧ (∀ y, ‖η y‖ = 1) ∧
        {y | η y = 1} = i '' {x | x.1 ∈ G.seifertSurface} ∪ range (fun p => k (p, 1)) ∧
        SameClassOn univ η G.cappedDual := by
  obtain ⟨T, f, η, hE, hf, hT, hη, hn, h1, hc⟩ := exists_diffeomorph_of_isPreferredClosure hK hG
  refine ⟨thickTube T, puncturedTorus, inferInstance, puncturedTorusCircle, f ∘ thinExterior T,
    f ∘ attachedProduct T, η ∘ f.symm, (isProductAttached_closed T).comp_homeomorph f.toHomeomorph,
    hE, hf, hT, hη.comp f.symm.continuous, fun _ => hn _, ?_,
    (hc.comp f.symm.continuous.continuousOn (mapsTo_univ _ _)).congr (fun _ _ => rfl)
      fun y _ => congrArg G.cappedDual (f.apply_symm_apply y)⟩
  rw [image_comp, show (fun p => (f ∘ attachedProduct T) (p, 1)) =
    f ∘ fun p => attachedProduct T (p, 1) from rfl, range_comp, ← image_union, ← h1]
  ext y
  refine ⟨fun hy => ⟨f.symm y, hy, f.apply_symm_apply y⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact (congrArg η (f.symm_apply_apply p)).trans hp

end ComplementaryLemmas.PreferredClosure
