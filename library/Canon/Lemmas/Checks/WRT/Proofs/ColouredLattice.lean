/-
The integral lattice of a surface is spanned by the 3-manifolds with coloured graphs.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Checks.WRT.Proofs.ColouredGraphs
import Canon.WRT.IntegralLattice

/-!
# The integral lattice and coloured graphs

A banded graph in a 3-manifold whose edges are coloured is expanded in tangles: an edge of colour
`n` becomes `n` parallel strands with the Jones–Wenzl idempotent `f_n` put in.  Gilmer and Masbaum
span their lattice by the vectors of the 3-manifolds with such graphs, which end in the coloured
points of the boundary.  The 3-manifolds with tangles span the same lattice: the idempotents have
coefficients in `O_p`, and an idempotent next to a coloured point does not change the vector.

## Main definitions

* `WRT.PointFilling.IsGraph F n b`: the tangle of `F` is a graph with edges `b` of colours `n`.
* `WRT.PointFilling.IsGraphVector p A F v`: the vector `v` is that of a coloured graph in the
  3-manifold of `F`.

## Main results

* `WRT.PointStateSpace.lattice_eq_span_graphs`,
  `WRT.PointStateSpace.connectedLattice_eq_span_graphs`: the lattices by coloured graphs.
-/

noncomputable section

open BordismB Function GilmerMasbaum FurtherTheorems.GraphLikeBasis Set
open Skein (cableStrand)
open TemperleyLiebB (Diagram TL jonesWenzl)
open scoped Manifold ContDiff

namespace WRT

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The square in which the diagrams on an edge are drawn. -/
def edgeSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

namespace PointFilling

/-- The 3-manifold `F` with its tangle is a **banded graph** whose edges are the disjoint flat
strips `b i`, of the colours `n i`: the tangle runs through the strip `b i` in `n i` parallel
strands, and what is left of it are the vertices, where the strands of the edges are joined.  The
vertices may have any valence; the trivalent ones are a case.  At each banded point of the boundary
ends an edge of the colour of the point. -/
structure IsGraph (F : PointFilling P) {m : ℕ} (n : Fin m → ℕ)
    (b : Fin m → ℝ × ℝ → F.2.1.toBordismB.carrier) : Prop where
  /-- The strips are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (b i) edgeSquare
  /-- The strips are immersed. -/
  injective_mfderivWithin : ∀ i, ∀ q ∈ edgeSquare,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (b i) edgeSquare q)
  /-- The strips are embedded and disjoint. -/
  injective : ∀ i i', ∀ q ∈ edgeSquare, ∀ q' ∈ edgeSquare, b i q = b i' q' → i = i' ∧ q = q'
  /-- The tangle runs through a strip in parallel strands. -/
  mem_iff : ∀ i, ∀ q ∈ edgeSquare,
    b i q ∈ F.2.2.1 ↔ ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, q.1 = cableStrand (n i) k t
  /-- An edge ends at each banded point. -/
  exists_point : ∀ i : Fin P.count, ∃ i', n i' = P.colour i ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    b i' (t, 1) = F.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)

/-- The vector `v` is the vector of a **coloured graph** in the 3-manifold of `F`: the idempotents
`f_n` are put in on the edges, each expanded as a combination of diagrams, and a diagram is drawn in
the strip of its edge in the place of the parallel strands.  So Gilmer and Masbaum describe coloured
graphs on pages 5 and 6 of their paper on integral lattices. -/
def IsGraphVector (p : ℕ) (A : ℂˣ) (F : PointFilling P) (v : PointStateSpace p A P) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (b : Fin m → ℝ × ℝ → F.2.1.toBordismB.carrier)
    (L : (∀ i, Diagram (n i) (n i)) → {L // P.IsTangle F.2.1.toBordismB.outCollar L}),
    F.IsGraph n b ∧ (∀ i, n i + 2 ≤ p) ∧
    (∀ D, ∃ B : Fin m → Set (ℝ × ℝ), (∀ i, IsFlatDiagram (D i) (B i)) ∧
      (L D).1 = F.2.2.1 \ (⋃ i, b i '' edgeSquare) ∪ ⋃ i, b i '' B i) ∧
    v = ∑ D, (∏ i, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (n i)).repr
      (jonesWenzl ℂ _ (n i)) (D i)) • PointStateSpace.mk p A ⟨F.1, F.2.1, L D⟩

end PointFilling

/-- The strip over the banded point `i` in the cylinder over the surface. -/
def BandedPoints.pointStrip (P : BandedPoints S) (i : Fin P.count) (q : ℝ × ℝ) :
    (BordismB.cylinder S.surface).carrier :=
  (cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one q.2, P.interval i q.1)

namespace BandedPoints

variable (P) (i : Fin P.count)

/-- The level and the point of a point of the strip. -/
theorem pointStrip_coords {q : ℝ × ℝ} (hq : q ∈ edgeSquare) :
    ((cylinderDiffeomorph S.surface (P.pointStrip i q)).1 : ℝ) = q.2 ∧
      (cylinderDiffeomorph S.surface (P.pointStrip i q)).2 = P.interval i q.1 := by
  rw [pointStrip, Diffeomorph.apply_symm_apply]
  exact ⟨by rw [projIcc_of_mem _ hq.2], rfl⟩

/-- The strips are smooth. -/
theorem contMDiffOn_pointStrip :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (P.pointStrip i) edgeSquare := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
      (fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.2) edgeSquare :=
    contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => P.interval i q.1) edgeSquare :=
    (P.contMDiffOn_interval i).comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
  exact (cylinderDiffeomorph S.surface).symm.contMDiff.comp_contMDiffOn (h1.prodMk h2)

/-- The strips are immersed. -/
theorem injective_mfderivWithin_pointStrip {q : ℝ × ℝ} (hq : q ∈ edgeSquare) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (P.pointStrip i) edgeSquare q) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) edgeSquare q :=
    (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) q
      hq).uniqueMDiffWithinAt
  have hc := (P.contMDiffOn_pointStrip i q hq).mdifferentiableWithinAt (by simp)
  set e := cylinderDiffeomorph S.surface
  obtain ⟨g, hg, hge⟩ : ∃ g : (BordismB.cylinder S.surface).carrier → ℝ × S.surface.carrier,
      ContMDiff (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ g ∧ ∀ z, g z = (((e z).1 : ℝ), (e z).2) :=
    ⟨_, (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp e.contMDiff)).prodMk
      (contMDiff_snd.comp e.contMDiff), fun z => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (P.interval i) (Icc (-1) 1) q.1 L :=
    ⟨_, ((P.contMDiffOn_interval i q.1 hq.1).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt⟩
  have hL0 : L ≠ 0 := fun h => P.mfderivWithin_interval_ne_zero i _ hq.1
    ((hL.mfderivWithin ((uniqueDiffOn_Icc (by norm_num)) _ hq.1).uniqueMDiffWithinAt).trans h)
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun r : ℝ × ℝ => (r.2, P.interval i r.1)) edgeSquare q
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hasFDerivWithinAt_snd).prodMk
      (hL.comp q (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hasFDerivWithinAt_fst)
        fun r hr => hr.1)
  have h2 : ∀ r ∈ edgeSquare, (g ∘ P.pointStrip i) r = (r.2, P.interval i r.1) := fun r hr =>
    (hge _).trans (Prod.ext (P.pointStrip_coords i hr).1 (P.pointStrip_coords i hr).2)
  have h3 := ((mfderivWithin_congr h2 (h2 q hq)).trans (h1.mfderivWithin hu)).symm.trans
    (mfderiv_comp_mfderivWithin q (hg.mdifferentiableAt (by simp)) hc hu)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h4 := (congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) => M v) h3).trans
    ((congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) g (P.pointStrip i q)) hv).trans
      (map_zero (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) g (P.pointStrip i q))))
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
  refine Prod.ext ?_ h5
  by_contra h7
  refine hL0 (ContinuousLinearMap.ext_ring ?_)
  have h8 : L (v.1⁻¹ • v.1) = v.1⁻¹ • L v.1 := L.map_smul _ _
  rwa [show L v.1 = 0 from h6, smul_zero, smul_eq_mul, inv_mul_cancel₀ h7] at h8

/-- The strips are disjoint, and a point of a strip has one place in it. -/
theorem eq_of_pointStrip_eq {i i' : Fin P.count} {q q' : ℝ × ℝ} (hq : q ∈ edgeSquare)
    (hq' : q' ∈ edgeSquare) (h : P.pointStrip i q = P.pointStrip i' q') : i = i' ∧ q = q' := by
  obtain ⟨h1, h2⟩ := P.pointStrip_coords i hq
  obtain ⟨h3, h4⟩ := P.pointStrip_coords i' hq'
  rw [h] at h1 h2
  obtain ⟨rfl, h5⟩ := P.interval_injective i i' _ hq.1 _ hq'.1 (h2.symm.trans h4)
  exact ⟨rfl, Prod.ext h5 (h1.symm.trans h3)⟩

/-- The point of a strand of the cables. -/
theorem interval_mem_cableSet_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    P.interval i t ∈ P.cableSet ↔
      ∃ k, ∃ s ∈ Icc (-1 : ℝ) 1, t = cableStrand (P.colour i) k s := by
  refine mem_cableSet_iff.trans ⟨?_, fun ⟨k, s, hs, h⟩ => ⟨i, k, s, hs, congrArg _ h.symm⟩⟩
  rintro ⟨i', k, s, hs, h⟩
  obtain ⟨rfl, h'⟩ := P.interval_injective i i' t ht _ (Skein.cableStrand_mem_Icc k hs)
    h.symm
  exact ⟨k, s, hs, h'⟩

end BandedPoints

namespace PointFilling

variable {F : PointFilling P} {j₁ : F.2.1.toBordismB.carrier → F.2.1.toBordismB.carrier}
  {j₂ : (BordismB.cylinder S.surface).carrier → F.2.1.toBordismB.carrier}
  (hj : IsGluing F.2.1.toBordismB (BordismB.cylinder S.surface) F.2.1.toBordismB j₁ j₂)

include hj in
/-- A point of the cylinder which the gluing takes into the image of the tangle is on the seam and
on a strand. -/
theorem mem_of_mem_image {z : (BordismB.cylinder S.surface).carrier} (hz : j₂ z ∈ j₁ '' F.2.2.1) :
    ((cylinderDiffeomorph S.surface z).1 : ℝ) = 0 ∧ z ∈ P.strands := by
  obtain ⟨w, hw, h⟩ := hz
  obtain ⟨y, rfl, rfl⟩ := (hj.eq_iff w z).1 h
  obtain ⟨-, ε, hε, hc⟩ := F.2.2.2
  refine ⟨?_, (hc (Manifold.halfLineMk 0, y) (by simpa using hε)).1 hw⟩
  show ((cylinderInCollar S.surface.carrier (Manifold.halfLineMk 0, y)).1 : ℝ) = 0
  simp [cylinderInCollar, collarProfile_zero]

variable (hset : F.2.2.1 = j₁ '' F.2.2.1 ∪ j₂ '' P.strands)
include hj hset

/-- **The strips over the banded points are edges of a graph.** -/
theorem isGraph_pointStrip : F.IsGraph P.colour fun i q => j₂ (P.pointStrip i q) where
  contMDiffOn i := hj.contMDiff_right.comp_contMDiffOn (P.contMDiffOn_pointStrip i)
  injective_mfderivWithin i q hq := by
    have h := mfderiv_comp_mfderivWithin q (hj.contMDiff_right.mdifferentiableAt (by simp))
      ((P.contMDiffOn_pointStrip i q hq).mdifferentiableWithinAt (by simp))
      (((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) q
        hq).uniqueMDiffWithinAt
    exact h ▸ (hj.injective_mfderiv_right _).comp (P.injective_mfderivWithin_pointStrip i hq)
  injective i i' q hq q' hq' h := P.eq_of_pointStrip_eq hq hq' (hj.injective_right h)
  mem_iff i q hq := by
    rw [← P.interval_mem_cableSet_iff i hq.1, ← (P.pointStrip_coords i hq).2]
    refine ⟨fun h => ?_, fun h => hset ▸ .inr (mem_image_of_mem j₂ h)⟩
    rw [hset] at h
    exact h.elim (fun h => (mem_of_mem_image hj h).2) hj.injective_right.mem_set_image.1
  exists_point i := by
    obtain ⟨ε, hε, hc⟩ := hj.exists_outCollar
    refine ⟨i, rfl, fun t ht => ?_⟩
    rw [← hc (Manifold.halfLineMk 0, P.interval i t) (by simpa [Manifold.halfLineMk] using hε)]
    refine congrArg j₂ ((cylinderDiffeomorph S.surface).injective
      (((cylinderDiffeomorph S.surface).apply_symm_apply _).trans ?_))
    show _ = cylinderOutCollar S.surface.carrier (Manifold.halfLineMk 0, P.interval i t)
    simp [cylinderOutCollar, collarProfile_zero]

/-- The pictures over the banded points stand in the place of the strands. -/
theorem union_pointStrip_eq {D : ∀ i, Diagram (P.colour i) (P.colour i)}
    {B : Fin P.count → Set (ℝ × ℝ)} (hB : ∀ i, IsFlatDiagram (D i) (B i)) :
    j₁ '' F.2.2.1 ∪ ⋃ i, (fun q => j₂ (P.pointStrip i q)) '' B i =
      F.2.2.1 \ (⋃ i, (fun q => j₂ (P.pointStrip i q)) '' edgeSquare) ∪
        ⋃ i, (fun q => j₂ (P.pointStrip i q)) '' B i := by
  refine Subset.antisymm (union_subset (fun x hx => ?_) subset_union_right)
    (union_subset (fun x ⟨hx, hx'⟩ => ?_) subset_union_right)
  · refine or_iff_not_imp_right.2 fun hx' => ⟨hset ▸ .inl hx, fun hq => hx' ?_⟩
    obtain ⟨i, q, hq', rfl⟩ := mem_iUnion.1 hq
    obtain ⟨h1, h2⟩ := mem_of_mem_image hj hx
    obtain ⟨h3, h4⟩ := P.pointStrip_coords i hq'
    obtain ⟨ε, hε, h5⟩ := (hB i).straight
    refine mem_iUnion.2 ⟨i, q, (h5 q (.inl ?_)).2 ((P.interval_mem_cableSet_iff i hq'.1).1
      (h4 ▸ h2)), rfl⟩
    rw [← h3, h1]
    exact ⟨le_rfl, hε.le⟩
  · rw [hset] at hx
    refine .inl (hx.resolve_right fun ⟨z, hz, e⟩ => hx' ?_)
    obtain ⟨i, k, t, ht, h⟩ := BandedPoints.mem_cableSet_iff.1 hz
    refine mem_iUnion.2 ⟨i, (cableStrand _ k t, (cylinderDiffeomorph S.surface z).1),
      ⟨Skein.cableStrand_mem_Icc k ht, (cylinderDiffeomorph S.surface z).1.2⟩, e ▸ congrArg j₂ ?_⟩
    exact (cylinderDiffeomorph S.surface).injective
      (((cylinderDiffeomorph S.surface).apply_symm_apply _).trans
        (Prod.ext (projIcc_val zero_le_one _) h))

end PointFilling

section Lattice

variable {p : ℕ} {A : ℂˣ} (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hodd hA

/-- The Jones–Wenzl idempotents of the colours up to `p - 2` have their coefficients in `O_p`. -/
theorem repr_jonesWenzl_mem_integralRing {c : ℕ} (hc : c + 2 ≤ p) (D : Diagram c c) :
    (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) c).repr (jonesWenzl ℂ _ c) D ∈
      integralRing p A := by
  obtain ⟨d, hd, hu⟩ := exists_loopValue hp hodd hA rfl
  rw [← mapCoeff_jonesWenzl (integralRing p A).subtype hd
    fun j hj => hu j (by omega)]
  exact SetLike.coe_mem _

/-- **Every 3-manifold with a tangle has the vector of a coloured graph** in the same
3-manifold. -/
theorem PointFilling.isGraphVector_mk (hP : ∀ i, P.colour i + 2 ≤ p) (F : PointFilling P) :
    F.IsGraphVector p A (PointStateSpace.mk p A F) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, rfl⟩ := hodd
    omega
  obtain ⟨j₁, j₂, hj, hset⟩ := F.exists_isGluing_cylinder_self
  have h : ∀ D : ∀ i, Diagram (P.colour i) (P.colour i),
      ∃ (L : {L // P.IsTangle F.2.1.toBordismB.outCollar L}) (B : Fin P.count → Set (ℝ × ℝ)),
        (∀ i, IsFlatDiagram (D i) (B i)) ∧
          L.1 = j₁ '' F.2.2.1 ∪ ⋃ i, (fun q => j₂ (P.pointStrip i q)) '' B i := fun D => by
    choose T hT using fun i => exists_isDrawing (Diagram.toMatching (D i))
    obtain ⟨V, hV⟩ := exists_isDrawnTangle P hT
    obtain ⟨B, hB, hVB⟩ := hV.exists_isFlatDiagram hT
    exact ⟨⟨_, hV.isThrough.isTangle hj⟩, B, hB, congrArg (j₁ '' F.2.2.1 ∪ ·)
      ((congrArg (image j₂) hVB).trans (image_iUnion.trans
        (iUnion_congr fun i => (image_comp j₂ _ (B i)).symm)))⟩
  choose L B hB hL using h
  refine ⟨P.count, P.colour, _, L, isGraph_pointStrip hj.1 hset, hP,
    fun D => ⟨B D, hB D, (hL D).trans (union_pointStrip_eq hj.1 hset (hB D))⟩, ?_⟩
  refine (Checks.ColouredGraphs.mkLinear_eq_mk hp3 hodd hA (F := F)
    ⟨fun D => ⟨F.1, F.2.1, L D⟩, fun D => ⟨_, j₁, j₂, B D, L D, hj, hB D, hL D, rfl⟩,
      rfl⟩).symm.trans ((map_sum _ _ _).trans
        (Finset.sum_congr rfl fun D _ => PointStateSpace.mkLinear_single _ _))

namespace PointStateSpace

/-- The 3-manifolds of any kind span the same lattice with tangles as with coloured graphs. -/
theorem span_mk_eq_span_graphs (hP : ∀ i, P.colour i + 2 ≤ p)
    (Q : (Σ E : {E : ExtendedSurface // IsEmpty E.surface.carrier}, ExtendedBordismB E.1 S) →
      Prop) :
    Submodule.span (integralRing p A) {v | ∃ F : PointFilling P, Q ⟨F.1, F.2.1⟩ ∧ mk p A F = v} =
      Submodule.span (integralRing p A)
        {v | ∃ F : PointFilling P, Q ⟨F.1, F.2.1⟩ ∧ F.IsGraphVector p A v} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨F, hF, rfl⟩
    exact ⟨F, hF, F.isGraphVector_mk hp hodd hA hP⟩
  · rintro _ ⟨F, hF, m, n, b, L, -, hn, -, rfl⟩
    refine sum_mem fun D _ => Submodule.smul_mem _ (⟨_, prod_mem fun i _ =>
      repr_jonesWenzl_mem_integralRing hp hodd hA (hn i) (D i)⟩ : integralRing p A)
      (Submodule.subset_span ⟨⟨F.1, F.2.1, L D⟩, hF, rfl⟩)

/-- **The lattice of Gilmer and Masbaum by coloured graphs.**  It is spanned over `O_p` by the
vectors of the 3-manifolds without closed components with coloured graphs that end in the coloured
points. -/
theorem lattice_eq_span_graphs (hP : ∀ i, P.colour i + 2 ≤ p) :
    lattice p A P = Submodule.span (integralRing p A)
      {v | ∃ F : PointFilling P, F.NoClosedComponent ∧ F.IsGraphVector p A v} :=
  span_mk_eq_span_graphs hp hodd hA hP fun M => ∀ x : M.2.toBordismB.carrier,
    (connectedComponent x ∩ (𝓡∂ (2 + 1)).boundary M.2.toBordismB.carrier).Nonempty

/-- **The lattice of the connected 3-manifolds by coloured graphs.** -/
theorem connectedLattice_eq_span_graphs (hP : ∀ i, P.colour i + 2 ≤ p) :
    connectedLattice p A P = Submodule.span (integralRing p A)
      {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧
        F.IsGraphVector p A v} :=
  span_mk_eq_span_graphs hp hodd hA hP fun M => ConnectedSpace M.2.toBordismB.carrier

end PointStateSpace

end Lattice

end WRT
