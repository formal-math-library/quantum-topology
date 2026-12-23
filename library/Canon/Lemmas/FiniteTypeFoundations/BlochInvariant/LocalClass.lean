/-
The local class of the chain of lifted tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.SingularHomology.ChainDetection
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# The local class of the chain of lifts

At a point in the image of an open tetrahedron of admissible data, the image of the signed chain
of the lifts in the compactification has the class of one generator, fixed by the standard
orientation of hyperbolic space, times a universal unit.

## Main results

* `Hyperbolic.exists_simplexClass`: the affine tetrahedron at its interior points.
* `Hyperbolic.AdmissibleData.relativeClass_image`: the chain at a point in an open tetrahedron.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter CuspChains
  SingularSubdivision
  Finsupp CategoryTheory
open scoped MatrixGroups

namespace Hyperbolic

/-- The affine tetrahedron. -/
def affineSimplex3 : C(Splx 3, E3) :=
  ⟨fun x => ofBary x, (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => (continuous_apply k.succ).comp continuous_subtype_val)⟩

/-- The retraction undoes the affine tetrahedron. -/
theorem simplexRetract_affineSimplex3 (x : Splx 3) : simplexRetract (affineSimplex3 x) = x := by
  have hb : bary (affineSimplex3 x) = fun k => x k := bary_ofBary x.2.2
  exact Subtype.ext (funext fun k =>
    (simplexRetract_apply (fun j => hb ▸ x.2.1 j) k).trans (congrFun hb k))

/-- The faces of the affine tetrahedron avoid the open tetrahedron. -/
theorem notMem_range_face {u : E3} (hu : u ∈ openSimplex) :
    ∀ τ ∈ (sbdry E3 2 (single affineSimplex3 1)).support, range τ ⊆ ({u}ᶜ : Set E3) := by
  classical
  intro τ hτ
  rw [sbdry_single] at hτ
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
  rintro _ ⟨y, rfl⟩ he
  have hy : simplexRetract (affineSimplex3 (SingularSubdivision.face 2 i y)) i = 0 := by
    rw [simplexRetract_affineSimplex3]
    by_contra h0
    obtain ⟨j, -, hj⟩ := (stdSimplex.support_map i.succAbove y).le h0
    exact Fin.succAbove_ne i j hj
  rw [ContinuousMap.comp_apply] at he
  rw [mem_singleton_iff.1 he, simplexRetract_apply (fun k => (mem_openSimplex_iff.1 hu k).le)] at hy
  exact (mem_openSimplex_iff.1 hu i).ne' hy

/-- The class of the affine tetrahedron at a point. -/
def simplexClass (u : E3) : homologyAlong ℤ ({u} : Set E3) 3 :=
  relativeClass ({u}ᶜ : Set E3) (single affineSimplex3 1)

/-- Being a fixed multiple of the standard class is constant near a point. -/
theorem exists_nhds_simplexClass {u : E3} (hu : u ∈ openSimplex) (c : ℤ) :
    ∃ N ∈ 𝓝 u, N ⊆ openSimplex ∧
      ∀ y ∈ N, (simplexClass y = c • stdClass y ↔ simplexClass u = c • stdClass u) := by
  obtain ⟨U, hU, huU, z, hz⟩ := isLocallyConsistent_stdClass u
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_openSimplex.inter hU).mem_nhds ⟨hu, huU⟩)
  have hbU : Metric.closedBall u r ⊆ U := fun y hy => (hrsub hy).2
  let zB := (homologyAlong.restrict ℤ hbU 3).hom z
  have hB : ∀ τ ∈ (sbdry E3 2 (single affineSimplex3 1)).support,
      range τ ⊆ (Metric.closedBall u r)ᶜ := fun τ hτ p hp hpB =>
    notMem_range_face (hrsub hpB).1 τ hτ hp rfl
  have key : ∀ y (hy : y ∈ Metric.closedBall u r), simplexClass y = c • stdClass y ↔
      relativeClass (Metric.closedBall u r)ᶜ (single affineSimplex3 1) = c • zB := fun y hy => by
    have hiso := homologyAlong.isIso_restrict_closedBall_singleton ℤ u hy 3
    have h1 : (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom (c • zB) =
        c • stdClass y := by
      rw [map_zsmul, homologyAlong.restrict_restrict, hz y (hbU hy)]
    have h2 : (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3).hom
        (relativeClass (Metric.closedBall u r)ᶜ (single affineSimplex3 1)) = simplexClass y :=
      map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hB
    rw [← h1, ← h2]
    exact (ConcreteCategory.bijective_of_isIso
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 3)).1.eq_iff
  exact ⟨_, Metric.closedBall_mem_nhds u hr, fun y hy => (hrsub hy).1, fun y hy =>
    (key y hy).trans (key u (Metric.mem_closedBall_self hr.le)).symm⟩

/-- **The affine tetrahedron has one class at all interior points, a generator.** -/
theorem exists_simplexClass : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
    ∀ u ∈ openSimplex, simplexClass u = c • stdClass u := by
  obtain ⟨b, hb, hbij⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 2
  have hemb : IsEmbedding affineSimplex3 :=
    (affineSimplex3.continuous.isClosedEmbedding fun x y h => by
      rw [← simplexRetract_affineSimplex3 x, h, simplexRetract_affineSimplex3]).isEmbedding
  have hpos : ∀ k, 0 < b k := fun k => lt_of_le_of_ne (b.2.1 k) (Ne.symm (hb k))
  obtain ⟨u₀, hu₀, hru⟩ := exists_mem_openSimplex hpos
  have hbar : ∀ u ∈ openSimplex, affineSimplex3 (simplexRetract u) = u := fun u hu => by
    ext k
    show simplexRetract u k.succ = u k
    rw [simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le), bary, Fin.cons_succ]
  have he : affineSimplex3 b = u₀ := by rw [← hru, hbar u₀ hu₀]
  have hn : range affineSimplex3 ∈ 𝓝 (affineSimplex3 b) := by
    rw [he]
    exact mem_of_superset (isOpen_openSimplex.mem_nhds hu₀) fun u hu => ⟨_, hbar u hu⟩
  have hgen := hbij affineSimplex3 hemb hn
  rw [he] at hgen
  have hspan : Submodule.span ℤ {simplexClass u₀} = ⊤ := by
    rw [simplexClass, relativeClass_single]
    refine Submodule.eq_top_iff'.2 fun z => Submodule.mem_span_singleton.2 ?_
    obtain ⟨r, hr⟩ := hgen.2 z
    exact ⟨r, (int_smul_eq_zsmul _ r _).trans hr⟩
  obtain ⟨c, hc, hc₀⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ simplexClass u₀ = c • stdClass u₀ := by
    rcases eq_or_eq_neg_of_span
      ((OpenPartialHomeomorph.refl E3).trans Homeomorph.ulift.symm.toOpenPartialHomeomorph)
      (by simp) hspan (span_stdClass u₀) with h | h
    · exact ⟨1, .inl rfl, by rw [one_smul]; exact h⟩
    · exact ⟨-1, .inr rfl, h.trans (neg_one_zsmul _).symm⟩
  refine ⟨c, hc, fun u hu => ?_⟩
  let Z : Set E3 := {y | y ∈ openSimplex ∧ simplexClass y = c • stdClass y}
  have hop : IsOpen Z ∧ IsOpen (openSimplex \ Z) := by
    constructor <;> refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    · obtain ⟨N, hN, hNs, h⟩ := exists_nhds_simplexClass hy.1 c
      exact mem_of_superset hN fun y' hy' => ⟨hNs hy', (h y' hy').2 hy.2⟩
    · obtain ⟨N, hN, hNs, h⟩ := exists_nhds_simplexClass hy.1 c
      exact mem_of_superset hN fun y' hy' =>
        ⟨hNs hy', fun h' => hy.2 ⟨hy.1, (h y' hy').1 h'.2⟩⟩
  exact (convex_openSimplex.isPreconnected.subset_left_of_subset_union hop.1 hop.2
    disjoint_sdiff_right
    (fun y hy => by
      by_cases h : y ∈ Z
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩) ⟨u₀, hu₀, hu₀, hc₀⟩ hu).2

/-- A map carrying a family pushes the class at a point to the carried one. -/
theorem map_eq_of_carries {N : Type} [TopologicalSpace N] {μ : ClassFamily 3 E3}
    {ν : ClassFamily 3 N} (G : C(E3, N)) {u : E3} (hG : MapsTo G ({u}ᶜ : Set E3) ({G u}ᶜ : Set N))
    (h : Carries μ ν G u) :
    (relativeHomology.map ℤ G (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hG 3).hom (μ u) =
      ν (G u) := by
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := h
  rw [← hα]
  refine (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, E3)) G (subset_univ ({p}ᶜ : Set U))
    (subset_univ ({(p : E3)}ᶜ : Set E3)) (subset_univ ({G p}ᶜ : Set N)) (mapsTo_univ _ _)
    (fun _ hy h => hy (Subtype.val_injective h)) (mapsTo_univ _ _) hG 3)).symm.trans ?_
  exact hfα

/-- A point of the open tetrahedron is the only point retracted to its image. -/
theorem mapsTo_simplexRetract {u : E3} (hu : u ∈ openSimplex) :
    MapsTo simplexRetract ({u}ᶜ : Set E3) ({simplexRetract u}ᶜ : Set (Splx 3)) := by
  intro v hv he
  have e := mem_singleton_iff.1 he
  by_cases hv' : v ∈ openSimplex
  · refine hv (mem_singleton_iff.2 ?_)
    ext k
    have := congrArg (fun z : Splx 3 => z k.succ) e
    simpa [simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le),
      simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hv' j).le), bary] using this
  · obtain ⟨k, hk⟩ := exists_simplexRetract_eq_zero hv'
    rw [e, simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le)] at hk
    exact (mem_openSimplex_iff.1 hu k).ne' hk

/-- **A simplex that meets the image of an interior point only there** has at this image the
class of the affine tetrahedron, carried along. -/
theorem relativeClass_single_of_carries {N : Type} [TopologicalSpace N] (σ : C(Splx 3, N))
    {u : E3} (hu : u ∈ openSimplex)
    (hσ : ∀ x, σ x = σ (simplexRetract u) → x = simplexRetract u) {c : ℤ}
    (hc : simplexClass u = c • stdClass u) {μ : ClassFamily 3 N}
    (h : Carries stdClass μ (σ.comp simplexRetract) u) :
    relativeClass ({σ (simplexRetract u)}ᶜ : Set N) (single σ 1) =
      c • μ (σ (simplexRetract u)) := by
  have hrange : MapsTo (σ.comp simplexRetract) ({u}ᶜ : Set E3)
      ({σ (simplexRetract u)}ᶜ : Set N) :=
    fun v hv he => mapsTo_simplexRetract hu hv (hσ _ he)
  have hsingle : (single σ (1 : ℤ) : SChain N 3) =
      push (σ.comp simplexRetract) 3 (single affineSimplex3 1) := by
    rw [push_single]
    congr 1
    exact ContinuousMap.ext fun x => congrArg σ (simplexRetract_affineSimplex3 x).symm
  rw [hsingle, ← map_relativeClass _ hrange _ (notMem_range_face hu),
    show relativeClass ({u}ᶜ : Set E3) (single affineSimplex3 1) = c • stdClass u from hc,
    map_zsmul]
  exact congrArg (c • ·) (map_eq_of_carries (σ.comp simplexRetract) hrange h)

namespace AdmissibleData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The projection of the coordinates into the compactification. -/
def projCoord (S : CompleteStructure X) : E3 → CuspCompactification S.Γ :=
  Function.extend UpperHalfSpace.coordinates
    (fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint p))
    fun _ => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (UpperHalfSpace.mk 0 1 one_pos))

/-- The projection at the coordinates of a point. -/
theorem projCoord_apply (S : CompleteStructure X) (p : UpperHalfSpace) :
    projCoord S p.coordinates = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) :=
  coordinates_injective.extend_apply _ _ _

/-- Near every point of hyperbolic space the projection of the coordinates is an open
embedding. -/
theorem exists_isOpenEmbedding_projCoord (hΓ : S.IsOriented) (p₀ : UpperHalfSpace) :
    ∃ U : Set E3, IsOpen U ∧ p₀.coordinates ∈ U ∧ U ⊆ range UpperHalfSpace.coordinates ∧
      IsOpenEmbedding (U.domRestrict (projCoord S)) := by
  obtain ⟨e, hp₀, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p₀
  set U := UpperHalfSpace.coordinates '' e.source
  have hU : IsOpen U := isOpenEmbedding_coordinates.isOpenMap _ e.open_source
  have hf : IsOpenEmbedding (U.domRestrict (projCoord S)) := by
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 ?_) ?_ ?_
    · rintro ⟨_, q, hq, rfl⟩
      refine ContinuousAt.comp (g := projCoord S) (f := (Subtype.val : U → E3))
        (x := ⟨q.coordinates, q, hq, rfl⟩)
        ((isOpenEmbedding_coordinates.continuousAt_iff (g := projCoord S)).1 ?_)
        continuous_subtype_val.continuousAt
      rw [show projCoord S ∘ UpperHalfSpace.coordinates = fun q =>
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint q) from funext (projCoord_apply S)]
      exact (CuspCompactification.continuous_mk.comp
        CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous).continuousAt
    · rintro ⟨_, q, hq, rfl⟩ ⟨_, q', hq', rfl⟩ h
      simp only [Set.domRestrict_apply, projCoord_apply, ← S.toCompactification_proj] at h
      have h' := (S.isOpenEmbedding_toCompactification hΓ).injective h
      rw [he] at h'
      exact Subtype.ext (congrArg UpperHalfSpace.coordinates (e.injOn hq hq' h'))
    · intro V hV
      have hV' : IsOpen (UpperHalfSpace.coordinates ⁻¹' (Subtype.val '' V)) :=
        (hU.isOpenEmbedding_subtypeVal.isOpenMap V hV).preimage continuous_coordinates
      rw [show U.domRestrict (projCoord S) '' V = CuspCompactification.mk ''
          (CuspidalHalfSpace.ofPoint '' (UpperHalfSpace.coordinates ⁻¹' (Subtype.val '' V))) from by
        ext c
        constructor
        · rintro ⟨⟨v, q, hq, rfl⟩, hv, rfl⟩
          exact ⟨_, ⟨q, ⟨_, hv, rfl⟩, rfl⟩, (projCoord_apply S q).symm⟩
        · rintro ⟨_, ⟨q, ⟨v, hv, hvq⟩, rfl⟩, rfl⟩
          exact ⟨v, hv, by rw [Set.domRestrict_apply, hvq, projCoord_apply]⟩]
      exact CuspCompactification.isOpenMap_mk hΓ _
        (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ hV')
  exact ⟨U, hU, ⟨p₀, hp₀, rfl⟩, image_subset_range _ _, hf⟩

/-- **The class at a point of the quotient** comes from the standard class at all its lifts and
is not its own negative. -/
theorem exists_class (hΓ : S.IsOriented) (p₀ : UpperHalfSpace) :
    ∃ ν : ClassFamily 3 (CuspCompactification S.Γ),
      (∀ γ ∈ S.Γ, Carries stdClass ν (projCoord S) (γ p₀).coordinates) ∧
        ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint p₀)) ≠
          -ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint p₀)) := by
  obtain ⟨U, hU, hp₀, -, hf⟩ := exists_isOpenEmbedding_projCoord hΓ p₀
  obtain ⟨ν, hν⟩ := exists_carries hU hf stdClass
  refine ⟨ν, fun γ hγ => ?_, ?_⟩
  rotate_left
  · have := S.t1Space_cuspCompactification
    exact ((isFamilyOn_stdClass.mono hU (subset_univ U)).image hf hν).ne_neg
      ⟨_, hp₀, projCoord_apply S p₀⟩
  obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 (hΓ hγ)
  have h1 : Carries stdClass stdClass (coordMap (moebius A⁻¹)) (moebius A p₀).coordinates :=
    carries_moebius A⁻¹ _
  have hback : coordMap (moebius A⁻¹) (moebius A p₀).coordinates = p₀.coordinates := by
    rw [coordMap_apply, map_inv]
    exact congrArg _ ((moebius A).symm_apply_apply p₀)
  have h2 := h1.comp (g := projCoord S) (κ := ν) (by rw [hback]; exact hν _ hp₀)
  refine h2.congr ?_
  filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨_, rfl⟩]
  rintro _ ⟨q, rfl⟩
  rw [Function.comp_apply, coordMap_apply, projCoord_apply, projCoord_apply]
  exact (congrArg CuspCompactification.mk
    (CuspidalHalfSpace.translate_ofPoint A⁻¹ (by rw [map_inv]; exact S.Γ.inv_mem hγ) q).symm).trans
      (CuspidalHalfSpace.mk_translate _ _ _)

/-- The tetrahedron in the compactification. -/
def imageSimplex (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) :
    C(Splx 3, CuspCompactification S.Γ) :=
  (D.homeo : C(_, _)).comp (D.gluing.simplexMap t)

/-- The tetrahedron extended to `ℝ³`. -/
def imageMap (D : AdmissibleData S.Γ) (t : Fin D.gluing.numTet) :
    C(E3, CuspCompactification S.Γ) :=
  (D.imageSimplex t).comp simplexRetract

/-- The signed chain in the compactification. -/
def imageChain (D : AdmissibleData S.Γ) : SChain (CuspCompactification S.Γ) 3 :=
  D.gluing.imageChain D.sign D.homeo

/-- The points of the compactification in an open tetrahedron. -/
def openCells (D : AdmissibleData S.Γ) : Set (CuspCompactification S.Γ) :=
  ⋃ t, D.imageMap t '' openSimplex

/-- A point of an open tetrahedron is the image of no other point. -/
theorem eq_of_imageSimplex_eq (D : AdmissibleData S.Γ) {t s : Fin D.gluing.numTet} {u : E3}
    (hu : u ∈ openSimplex) {x : Splx 3} (h : D.imageSimplex s x = D.imageMap t u) :
    s = t ∧ x = simplexRetract u :=
  OrderedGluing.eq_of_toSpace_eq_of_pos (simplexRetract_pos hu) (D.homeo.injective h.symm)

/-- **The chain of the lifts has one local class.** -/
theorem relativeClass_image (D : AdmissibleData S.Γ) {c : ℤ}
    (hc : ∀ u ∈ openSimplex, simplexClass u = c • stdClass u)
    {y : CuspCompactification S.Γ} (hy : y ∈ D.openCells) {p₀ : UpperHalfSpace}
    (hp₀ : CuspCompactification.mk (CuspidalHalfSpace.ofPoint p₀) = y)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ γ ∈ S.Γ, Carries stdClass ν (projCoord S) (γ p₀).coordinates) :
    (∀ τ ∈ (sbdry (CuspCompactification S.Γ) 2 D.imageChain).support, range τ ⊆ ({y}ᶜ : Set _)) ∧
      relativeClass ({y}ᶜ : Set _) D.imageChain = c • ν y := by
  classical
  obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 hy
  set y := D.imageMap t u with hy_def
  -- the sides avoid the point
  have hbd : ∀ (s : Fin D.gluing.numTet) (k : ℤ), ∀ τ ∈ (sbdry (CuspCompactification S.Γ) 2
      (single (D.imageSimplex s) k)).support, range τ ⊆ ({y}ᶜ : Set _) := by
    intro s k τ hτ
    rw [← smul_single_one, map_smul, sbdry_single] at hτ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1
      (Finsupp.support_finsetSum (Finsupp.support_smul hτ))
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
    rintro _ ⟨z, rfl⟩ he
    have e := (D.eq_of_imageSimplex_eq hu (mem_singleton_iff.1 he)).2
    have h0 : SingularSubdivision.face 2 i z i = 0 := by
      by_contra h0
      obtain ⟨j, -, hj⟩ := (stdSimplex.support_map i.succAbove z).le h0
      exact Fin.succAbove_ne i j hj
    rw [e, simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le)] at h0
    exact (mem_openSimplex_iff.1 hu i).ne' h0
  have hsum : ∀ (s : Finset (Fin D.gluing.numTet)) (f : Fin D.gluing.numTet → ℤ),
      ∀ τ ∈ (sbdry (CuspCompactification S.Γ) 2 (∑ i ∈ s, single (D.imageSimplex i) (f i))).support,
        range τ ⊆ ({y}ᶜ : Set _) := fun s f τ hτ => by
    rw [map_sum] at hτ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    exact hbd i _ τ hi
  refine ⟨hsum _ _, ?_⟩
  rw [show D.imageChain = ∑ t, single (D.imageSimplex t) (D.sign t) from rfl,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    relativeClass_add _ _ (hbd t _) (hsum _ _)]
  -- the other tetrahedra avoid the point
  have hrest : relativeClass ({y}ᶜ : Set _)
      (∑ i ∈ Finset.univ.erase t, single (D.imageSimplex i) (D.sign i)) = 0 := by
    refine (relativeClass_eq_zero_iff _ (hsum _ _)).2 ⟨0, _, by rw [map_zero, zero_add],
      fun τ hτ => ?_⟩
    obtain ⟨i, hi, hiτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hiτ)
    rintro _ ⟨z, rfl⟩ he
    exact Finset.ne_of_mem_erase hi (D.eq_of_imageSimplex_eq hu (mem_singleton_iff.1 he)).1
  rw [hrest, add_zero]
  -- the degree of the tetrahedron
  obtain ⟨hs, hdeg⟩ := D.simplexSign_lift t
  obtain ⟨γ, hγ, hγp⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1
    (hp₀.trans (D.idealization.lift_spec t _ (simplexRetract_ne_vertex hu)).symm)
  have hP : Carries stdClass ν (projCoord S) (D.coordLift t u) := by
    rw [coordLift, ← hγp]
    exact hν γ hγ
  have hcomp := (hdeg u hu).comp (Carries.zsmul hP (D.sign t))
  have hG : Carries stdClass (D.sign t • ν) (D.imageMap t) u := hcomp.congr (by
    filter_upwards [isOpen_openSimplex.mem_nhds hu] with v hv
    exact (projCoord_apply S _).trans
      (D.idealization.lift_spec t _ (simplexRetract_ne_vertex hv)))
  have h1 : relativeClass ({y}ᶜ : Set _) (single (D.imageSimplex t) 1) =
      c • D.sign t • ν y :=
    relativeClass_single_of_carries (D.imageSimplex t) hu
      (fun _ h' => (D.eq_of_imageSimplex_eq hu h').2) (hc u hu) hG
  rcases hs with h | h <;> rw [h] at h1 ⊢
  · rw [h1, one_smul]
  · rw [single_neg, ← zero_sub, relativeClass_sub _ _ (by simp) (hbd t 1), h1]
    simp [(relativeClass_eq_zero_iff (B := ({y}ᶜ : Set _)) (0 : SChain _ 3) (by simp)).2
      ⟨0, 0, by simp, by simp⟩]

end AdmissibleData

end Hyperbolic
