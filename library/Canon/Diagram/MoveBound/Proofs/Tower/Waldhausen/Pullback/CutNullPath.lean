/-
Loops of a cut list that are null with twins identified.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutInjective
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatBandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatSetCompact
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SurfaceLoops
import Mathlib.Topology.TietzeExtension

/-!
# Null loops of a cut

The list of a cut is placed on what the open bands about a surface leave, and with twins
identified it maps back to the whole space.  If discs retreat into what the bands leave, a closed
walk of the cut that is null with twins identified is null in the cut.

## Main results

* `LowDimensionalTopology.Tower.isNullPath_of_twinFace`: the walk is null.
* `LowDimensionalTopology.Tower.IsPulledCut.isNullPath_of_twinFace`: the case of a pulled cut.

This file contains auxiliary lemmas only.
-/

open Set Function Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Conjugacy (faceSet mem_faceSet mem_tetrahedraSpace faceSet_subset)
open NormalSurfaces.Haken.Hierarchy
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Moves are carried along a map of the vertices that keeps faces. -/
theorem MovesWithin.map_of_face {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop}
    (g : U → V) (hg : ∀ a b c, G a b c → F (g a) (g b) (g c)) {n : ℕ} {w w' : List U}
    (h : MovesWithin G n w w') : MovesWithin F n (w.map g) (w'.map g) := by
  have key : ∀ {w w'}, PathMove G w w' → PathMove F (w.map g) (w'.map g) := by
    intro w w' hm
    cases hm with
    | face u v a b c hf =>
      simpa using PathMove.face (u.map g) (v.map g) (g a) (g b) (g c) (hg a b c hf)
    | repeated u v a => simpa using PathMove.repeated (F := F) (u.map g) (v.map g) (g a)
  induction h with
  | refl n w => exact .refl n _
  | head hs _ ih => exact .head (hs.imp key key) ih

/-- **A loop of a cut that is null with twins identified is null in the cut.**  The list `d₁` is
placed by `L`, the map `q` back to the space has the supports of `L`, and discs retreat into the
placed list. -/
theorem isNullPath_of_twinFace {d d₁ : ℕ × List (List ℕ)}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ} {C : Set (Fin (d.1 + 1) → ℝ)}
    (hC : C ⊆ tetrahedraSpace d) (hret : DiscsRetreat (tetrahedraSpace d) C)
    (hinj : InjOn L (tetrahedraSpace d₁)) (himage : L '' tetrahedraSpace d₁ = C)
    (hq : MapsTo q (tetrahedraSpace d₁) (tetrahedraSpace d))
    (hsupp : ∀ u ∈ tetrahedraSpace d₁, ∀ i, q u i = 0 ↔ L u i = 0)
    {a : Fin (d₁.1 + 1)} {l : List (Fin (d₁.1 + 1))}
    (hl : (a :: l).IsChain fun u v => listFace d₁ u u v) (hlast : (a :: l).getLast? = some a)
    (hnull : ∃ n, MovesWithin (twinFace d₁ q) n (a :: l) [a]) : IsNullPath d₁ (a :: l) := by
  classical
  rcases l with _ | ⟨b, l⟩
  · exact ⟨a, rfl, 0, .refl 0 _⟩
  obtain ⟨m₀, hm₀, ha₀, -, -⟩ := (List.isChain_cons_cons.1 hl).1
  -- a label of the carrier of the image of each label, one for twins
  let pick : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) := fun z =>
    if h : ∃ i, z i ≠ 0 then h.choose else 0
  have hpick : ∀ z : Fin (d.1 + 1) → ℝ, (∃ i, z i ≠ 0) → z (pick z) ≠ 0 := fun z h => by
    simp only [pick, dif_pos h]
    exact h.choose_spec
  let g : Fin (d₁.1 + 1) → Fin (d.1 + 1) := fun v => pick (q (Pi.single v 1))
  have hgtwin : ∀ u v, IsTwin q u v → g u = g v := fun u v h => congrArg pick h
  -- the carrier of a point of the list holds the labels chosen for its carrier
  have hvert : ∀ m ∈ d₁.2, ∀ v : Fin (d₁.1 + 1), (v : ℕ) ∈ m →
      Pi.single v (1 : ℝ) ∈ tetrahedraSpace d₁ := fun m hm v hv =>
    mem_tetrahedraSpace.2 ⟨m, hm, single_mem_stdSimplex ℝ v, fun i hi => by
      rw [Pi.single_eq_of_ne fun e : i = v => hi (e ▸ hv)]⟩
  have hpos : ∀ m ∈ d₁.2, ∀ v : Fin (d₁.1 + 1), (v : ℕ) ∈ m →
      q (Pi.single v 1) (g v) ≠ 0 := fun m hm v hv => by
    obtain ⟨-, -, hz, -⟩ := mem_tetrahedraSpace.1 (hq (hvert m hm v hv))
    exact hpick _ (by_contra fun h => zero_ne_one
      ((Finset.sum_eq_zero fun i _ => not_not.1 (not_exists.1 h i)).symm.trans hz.2))
  have hcarrier : ∀ u ∈ tetrahedraSpace d₁, ∀ v : Fin (d₁.1 + 1), u v ≠ 0 → q u (g v) ≠ 0 := by
    intro u hu v hv
    obtain ⟨m, hm, hstd, hzero⟩ := mem_tetrahedraSpace.1 hu
    have hexp : q u (g v) = ∑ w, u w * q (Pi.single w 1) (g v) := by
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [map_sum, Finset.sum_apply]
    have hterm : ∀ w, 0 ≤ u w * q (Pi.single w 1) (g v) := fun w => by
      rcases eq_or_ne (u w) 0 with h | h
      · simp [h]
      · obtain ⟨-, -, hz, -⟩ := mem_tetrahedraSpace.1
          (hq (hvert m hm w (by_contra fun hn => h (hzero w hn))))
        exact mul_nonneg (hstd.1 w) (hz.1 _)
    rw [hexp]
    refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun w _ => hterm w) (Finset.mem_univ v))).ne'
    exact lt_of_le_of_ne (hterm v)
      (mul_ne_zero hv (hpos m hm v (by_contra fun hn => hv (hzero v hn)))).symm
  -- the images of a member lie in one member
  have hface : ∀ u v w, twinFace d₁ q u v w → listFace d (g u) (g v) (g w) := by
    rintro u v w ⟨u', v', w', hu, hv, hw, m, hm, hum, hvm, hwm⟩
    rw [hgtwin u u' hu, hgtwin v v' hv, hgtwin w w' hw]
    let z : Fin (d₁.1 + 1) → ℝ := (3 : ℝ)⁻¹ •
      (Pi.single u' 1 + Pi.single v' 1 + Pi.single w' 1)
    have hz : z ∈ tetrahedraSpace d₁ := mem_tetrahedraSpace.2 ⟨m, hm, ⟨fun i => by
        simp only [z, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> norm_num, by
        simp [z, Finset.sum_add_distrib, ← Finset.mul_sum]
        norm_num⟩, fun i hi => by
        have hne : ∀ {t : Fin (d₁.1 + 1)}, (t : ℕ) ∈ m → i ≠ t := fun ht e => hi (e ▸ ht)
        simp [z, hne hum, hne hvm, hne hwm]⟩
    have hzv : z u' ≠ 0 ∧ z v' ≠ 0 ∧ z w' ≠ 0 := by
      simp only [z, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
    obtain ⟨k, hk, -, h0⟩ := mem_tetrahedraSpace.1 (hq hz)
    exact ⟨k, hk, by_contra fun h => hcarrier z hz u' hzv.1 (h0 _ h),
      by_contra fun h => hcarrier z hz v' hzv.2.1 (h0 _ h),
      by_contra fun h => hcarrier z hz w' hzv.2.2 (h0 _ h)⟩
  have hplace : ∀ u ∈ tetrahedraSpace d₁, L u ∈ C := fun u hu => himage ▸ mem_image_of_mem L hu
  -- a continuous inverse of the placing
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have : CompactSpace (tetrahedraSpace d₁) := compactSpace_tetrahedraSpace
  have hcpt : IsCompact (tetrahedraSpace d₁) := isCompact_iff_compactSpace.2 this
  let e : tetrahedraSpace d₁ ≃ₜ C := Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn L _ hinj).trans (Equiv.setCongr himage))
    ((hL.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq
    (s := C) (himage ▸ (hcpt.image hL).isClosed)
    (⟨fun z => (e.symm z : Fin (d₁.1 + 1) → ℝ), by fun_prop⟩ : C(C, Fin (d₁.1 + 1) → ℝ))
  have hGval : ∀ z : C, G z = (e.symm z : Fin (d₁.1 + 1) → ℝ) := fun z =>
    DFunLike.congr_fun hG z
  have hGL : ∀ u ∈ tetrahedraSpace d₁, G (L u) = u := fun u hu => by
    refine (hGval ⟨L u, hplace u hu⟩).trans ?_
    rw [show (⟨L u, hplace u hu⟩ : C) = e ⟨u, hu⟩ from rfl, Homeomorph.symm_apply_apply]
  refine ⟨a, rfl, exists_movesWithin_of_discsRetreat hret (f := g) (Ψ := L) (G := G) hL
    (fun m hm u hu => ?_) hC G.continuous (fun z hz => ?_) ?_ rfl hlast hl
    ⟨m₀, hm₀, ha₀, ha₀, ha₀⟩ ?_⟩
  · have hu' : u ∈ tetrahedraSpace d₁ := faceSet_subset hm (List.Subset.refl m) hu
    refine ⟨hplace u hu', (hGL u hu').symm ▸ hu, ?_⟩
    obtain ⟨k, hk, -, h0⟩ := mem_tetrahedraSpace.1 (hq hu')
    obtain ⟨-, -, hstd, -⟩ := mem_tetrahedraSpace.1 (hC (hplace u hu'))
    exact ⟨k, hk, mem_faceSet.2 ⟨hstd, fun i hi => (hsupp u hu' i).1 (h0 i hi)⟩,
      fun i hi => by_contra fun h => hcarrier u hu' i hi (h0 _ h)⟩
  · exact hGval ⟨z, hz⟩ ▸ (e.symm ⟨z, hz⟩).2
  · rintro x y hxy
    exact hface x x y ⟨x, x, y, rfl, rfl, rfl, hxy⟩
  · obtain ⟨n, hn⟩ := hnull
    exact ⟨n, hn.map_of_face g hface⟩

/-- Discs retreat into what the open bands of a two-sided surface leave if they retreat into
the surface. -/
theorem discsRetreat_cutComplement {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} {w : ℕ} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
    (hν : ∃ ν, IsEdgeSideChoice V x ν)
    (hret : DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) :
    DiscsRetreat (tetrahedraSpace d) (cutComplement V x) := by
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  obtain ⟨ν, hν⟩ := hν
  have hflat : flatSet V x = Subtype.val ⁻¹' placedBand V x {0} :=
    flatSet_eq_preimage_placedBand V x
  obtain ⟨c, hc, hcut, -⟩ := exists_bandFamily_flat_of_sides hd hman hV hx hw
    (isCompact_flatSet V x) hν
  have hin : DiscsRetreat univ (flatSet V x) := by
    intro f hf _ hfS
    obtain ⟨f', hf', hf'S, he⟩ := hret (Subtype.val ∘ f)
      (continuous_subtype_val.comp_continuousOn hf) (fun z _ => (f z).2)
      fun z hz => hflat.subset (hfS hz)
    have hmem : ∀ z, f' (discRetraction z) ∈ tetrahedraSpace d := fun z => by
      rw [← iUnion_placeMap_eq_space hd hV]
      obtain ⟨t, u, -, hu⟩ := mem_iUnion.1 (hf'S (discRetraction_mem z))
      exact mem_iUnion.2 ⟨t, u, u.2, hu⟩
    refine ⟨fun z => ⟨f' (discRetraction z), hmem z⟩, ((hf'.comp_continuous
      continuous_discRetraction discRetraction_mem).subtype_mk _).continuousOn,
      fun z hz => hflat.symm.subset ?_, fun z hz => Subtype.ext ?_⟩
    · exact hf'S (discRetraction_mem z)
    · exact (congrArg f' (discRetraction_of_mem (Metric.sphere_subset_closedBall hz))).trans
        (he hz)
  have h := discsRetreat_image (e := (Subtype.val : tetrahedraSpace d → Fin (d.1 + 1) → ℝ))
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal) (subset_univ _)
    (hc.discsRetreat_compl hman hin)
  rwa [image_univ, Subtype.range_coe, hcut] at h

/-- **A loop of a pulled cut that is null with twins identified is null.** -/
theorem IsPulledCut.isNullPath_of_twinFace {w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
    {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {a : Fin (d₁.1 + 1)} {l : List (Fin (d₁.1 + 1))}
    (hl : (a :: l).IsChain fun u v => listFace d₁ u u v) (hlast : (a :: l).getLast? = some a)
    (hnull : ∃ n, MovesWithin (twinFace d₁ q) n (a :: l) [a]) : IsNullPath d₁ (a :: l) :=
  LowDimensionalTopology.Tower.isNullPath_of_twinFace (cutComplement_subset_space hd hU.label x)
    (discsRetreat_cutComplement hd hman hU.label hU.numbers hU.weight_le hU.two_sided
      hU.discsRetreat)
    hU.injOn_place hU.image_place hU.mapsTo_collapse hU.supp_collapse hl hlast hnull

end LowDimensionalTopology.Tower
