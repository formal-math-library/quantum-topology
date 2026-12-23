/-
Tests for stellar equivalence of oriented complexes and for orientation-preserving piecewise linear
homeomorphisms.
-/
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Coordinates
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Determinant
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.Links3.SimplicialComplex.StellarEquivalence
import Canon.Lemmas.FurtherNotions.OrientedPL.Moves
import Canon.Lemmas.SimplicialComplex.HalvedSegment
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns
import Canon.FurtherNotions.OrientedPL

/-!
# Tests for orientation-preserving piecewise linear homeomorphisms

Stellar equivalence of oriented complexes: it is an equivalence relation, the least one that
contains renamings of the vertices and stellar subdivisions; the boundary of the 4-simplex and its
subdivision on a triangle; the 3-sphere and its mirror image; complexes that are not equivalent;
what two equivalent complexes have in common; the invariants of the relation; the relation without
orientations.

Piecewise linear homeomorphisms: they are the bijections that are piecewise linear in both
directions; composites and inverses; they are homeomorphisms; a bijection of a segment that is not
piecewise linear, and a piecewise linear one that is not affine.

Orientations: on every fine subdivision the determinants have the same signs; composites and
inverses; a homeomorphism carries an orientation to at most one; renamings of the vertices; stellar
subdivisions; the exchange of two vertices of the 3-sphere.
-/

namespace ComparisonTheorems.OrientedPL.Sanity

open CategoryTheory Geometry.SimplicialComplex FurtherNotions.OrientedPL PreAbstractSimplicialComplex
  TensorCat

noncomputable section

variable {V W U : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq U]
  {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {L : PreAbstractSimplicialComplex W} {Q : Set (Fin 4 → W)}
  {M : PreAbstractSimplicialComplex U} {R : Set (Fin 4 → U)}

/-! ### Stellar equivalence -/

/-- Equivalent complexes are oriented: `P` is an orientation of `K`, and `Q` is one of `L`. -/
theorem stellarEquivalent_isOrientation (h : IsOrientedStellarEquivalent K P L Q) :
    K.IsOrientation P ∧ L.IsOrientation Q :=
  ⟨h.1, h.2.1⟩

/-- Stellar equivalence is reflexive on oriented complexes. -/
theorem stellarEquivalent_refl (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    IsOrientedStellarEquivalent K P K P :=
  IsPLInvariant.OrientedPLHomeomorphic.refl hP hK.finite_vertices.countable

/-- Stellar equivalence is symmetric: a chain may be run through backwards. -/
theorem stellarEquivalent_symm (h : IsOrientedStellarEquivalent K P L Q) :
    IsOrientedStellarEquivalent L Q K P :=
  IsPLInvariant.OrientedPLHomeomorphic.symm h

/-- Stellar equivalence is transitive. -/
theorem stellarEquivalent_trans (h : IsOrientedStellarEquivalent K P L Q)
    (h' : IsOrientedStellarEquivalent L Q M R) : IsOrientedStellarEquivalent K P M R :=
  IsPLInvariant.OrientedPLHomeomorphic.trans h h'

/-- Isomorphic oriented complexes are equivalent: an injective renaming of the vertices, in any
other type, carries the orientation along. -/
theorem stellarEquivalent_renaming (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {f : V → W}
    (hf : Set.InjOn f K.vertices) :
    IsOrientedStellarEquivalent K P (K.map f) ((fun v => f ∘ v) '' P) :=
  orientedPLHomeomorphic_map hP hK.finite_vertices.countable hf

/-- An oriented singular 3-manifold is equivalent to its stellar subdivision on a face with a new
vertex. -/
theorem stellarEquivalent_subdivision (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) :
    IsOrientedStellarEquivalent K P (K.stellarSubdivisionB s a) (stellarOrientation P s a) :=
  orientedPLHomeomorphic_stellarSubdivision hK hP hs ha

/-- Stellar equivalence is the least equivalence relation that contains the injective renamings of
the vertices and the stellar subdivisions: every other one relates what it relates. -/
theorem stellarEquivalent_least
    {S : PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) →
      PreAbstractSimplicialComplex ℕ × Set (Fin 4 → ℕ) → Prop} (hS : Equivalence S)
    (hrename : ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)) (f : ℕ → ℕ),
      K.IsOrientation P → Set.InjOn f K.vertices → S (K, P) (K.map f, (fun v => f ∘ v) '' P))
    (hsubdivide : ∀ (K : PreAbstractSimplicialComplex ℕ) (P : Set (Fin 4 → ℕ)) (s : Finset ℕ)
      (a : ℕ), K.IsOrientation P → s ∈ K.faces → a ∉ K.vertices →
        S (K, P) (K.stellarSubdivisionB s a, stellarOrientation P s a))
    {K L : PreAbstractSimplicialComplex ℕ} {P Q : Set (Fin 4 → ℕ)}
    (h : IsOrientedStellarEquivalent K P L Q) : S (K, P) (L, Q) := by
  obtain ⟨hP, hQ, f, g, hf, hg, hfg⟩ := h
  refine hS.trans (hrename K P f hP hf) (hS.trans
    (hS.eqvGen_iff.1 (Relation.EqvGen.mono ?_ _ _ hfg)) (hS.symm (hrename L Q g hQ hg)))
  rintro X Y ⟨hX, ⟨s, hs, a, ha, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  exacts [hsubdivide _ _ s a hX hs ha, hrename _ _ φ hX hφ]

/-- The boundary of the 4-simplex on the vertices `0, …, 4` of `Fin 6` and its subdivision on the
triangle `{0, 1, 2}` with the new vertex `5` are equivalent, although the first has five tetrahedra
and the second has nine. -/
theorem stellarEquivalent_sphere_subdivision :
    IsOrientedStellarEquivalent ((skeleton (Fin 5) 3).map Fin.castSucc)
      ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4)
      (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5)
      (stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) {0, 1, 2}
        (5 : Fin 6)) :=
  stellarEquivalent_subdivision ((isSingularManifold_skeleton (by decide)).map
    (Fin.castSucc_injective 5)) (isOrientation_skeleton.map (Fin.castSucc_injective 5))
    (mem_faces_map_castSucc_skeleton.mpr (by decide)) fun h =>
      (mem_faces_map_castSucc_skeleton.mp h).2.2 (Finset.mem_singleton_self _)

/-- The 3-sphere has an orientation-reversing symmetry: the boundary of the 4-simplex is equivalent
to itself with the opposite orientation. -/
theorem stellarEquivalent_sphere_mirror :
    IsOrientedStellarEquivalent (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 5) 3) {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
  orientedPLHomeomorphic_skeleton_opposite

/-- Equivalent complexes have the same dimension: their faces have the same numbers of vertices. -/
theorem stellarEquivalent_card_iff (h : IsOrientedStellarEquivalent K P L Q) (n : ℕ) :
    (∃ t ∈ K.faces, t.card = n) ↔ ∃ t ∈ L.faces, t.card = n :=
  IsPLInvariant.OrientedPLHomeomorphic.exists_card_eq_iff h n

/-- A complex that is equivalent to a singular 3-manifold is a singular 3-manifold. -/
theorem stellarEquivalent_isSingularManifold (h : IsOrientedStellarEquivalent K P L Q)
    (hK : K.IsSingularManifold) : L.IsSingularManifold :=
  IsPLInvariant.OrientedPLHomeomorphic.isSingularManifold h hK

/-- One point and two points, both singular 3-manifolds without tetrahedra, are not equivalent. -/
theorem not_stellarEquivalent_point_two_points :
    ¬ IsOrientedStellarEquivalent (skeleton (Fin 1) 0) ∅ (skeleton (Fin 2) 0) ∅ := fun h => by
  have hv : ∀ i : Fin 2, i ∈ (skeleton (Fin 2) 0).vertices := fun i =>
    mem_faces_skeleton.mpr ⟨Finset.singleton_nonempty i, by simp⟩
  obtain ⟨S, ⟨x, -, hx⟩, ⟨y, -, hy⟩, -⟩ :=
    (IsPLInvariant.OrientedPLHomeomorphic.isDisconnected_iff h).2 ⟨{0}, ⟨0, hv 0, rfl⟩,
      ⟨1, hv 1, by simp⟩, fun t ht x hx y hy hxS => by
        have hc := (mem_faces_skeleton.mp ht).2
        exact Finset.card_le_one.mp (by simpa using hc) x hx y hy ▸ hxS⟩
  exact hy (Subsingleton.elim x y ▸ hx)

/-- The 3-sphere is not equivalent to the disjoint union of two 3-spheres. -/
theorem not_stellarEquivalent_sphere_two_spheres :
    ¬ IsOrientedStellarEquivalent (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      ((skeleton (Fin 5) 3).map (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) ⊔
        (skeleton (Fin 5) 3).map Sum.inr)
      ((fun v => Sum.inl ∘ v) '' simplexBoundaryOrientation 4 ∪
        (fun v => Sum.inr ∘ v) '' simplexBoundaryOrientation 4) := fun h => by
  have hv : (skeleton (Fin 5) 3).vertices.Nonempty := ⟨0, ⟨by decide, by decide⟩⟩
  exact not_isDisconnected_skeleton (by decide)
    ((IsPLInvariant.OrientedPLHomeomorphic.isDisconnected_iff h).mpr
      (isDisconnected_map_inl_sup_map_inr hv hv))

/-- The relation sees the orientations: a triangulated lens space is not equivalent to its mirror
image, since the Dijkgraaf–Witten state sum of a 3-cocycle of the cyclic group of order three tells
them apart. -/
theorem not_stellarEquivalent_lens_mirror :
    ¬ IsOrientedStellarEquivalent LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.positiveOrderings
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.negSigns.positiveOrderings := fun h => by
  let ω := groupCohomology.mulCocycles₃.reverseInv LensThreeOne.cocycle
    LensThreeOne.isMulCocycle₃_cocycle
  have : ∀ X Y : VecG ℂ ω, Module.Finite ℂ (X ⟶ Y) := VecG.finite_hom
  have hall : ∀ X : VecG ℂ ω, IsSimpleObject ℂ X → ∃ g, Nonempty (X ≅ VecG.single ℂ ω g) :=
    fun X hX => (VecG.existsUnique_iso_single hX).exists
  have hinj : ∀ g g', Nonempty (VecG.single ℂ ω g ≅ VecG.single ℂ ω g') → g = g' :=
    fun g g' e => VecG.single_iso_iff.1 e
  have key := StateSum.familyInvariant_eq_of_orientedPLHomeomorphic
    VecG.isFiniteSemisimpleSpherical (fun g => VecG.single ℂ ω g) (fun g => VecG.single ℂ ω g)
    VecG.isSimpleObject_single hinj hall VecG.isSimpleObject_single hinj hall (by
      rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
      simp [VecG.scalarDim_eq]) _ _ _ _ LensThreeOne.isSingularManifold h.1
    LensThreeOne.isSingularManifold h.2.1 h
  rw [TriangulationB.familyInvariant_single_eq_dijkgraafWitten _ _ LensThreeOne.isSingularManifold,
    TriangulationB.familyInvariant_single_eq_dijkgraafWitten _ _ LensThreeOne.isSingularManifold,
    TriangulationB.dijkgraafWitten_negSigns, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt,
    map_div₀, Complex.conj_I, Complex.conj_ofReal] at key
  have him := congrArg Complex.im key
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im, neg_div] at him
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  linarith

/-- A 3-sphere without a positive ordering is not equivalent to itself, as it is not oriented. -/
theorem not_stellarEquivalent_empty :
    ¬ IsOrientedStellarEquivalent (skeleton (Fin 5) 3) ∅ (skeleton (Fin 5) 3) ∅ := fun h => by
  have hface : ∀ v : Fin 4 → Fin 5, Function.Injective v →
      Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces := fun v hv =>
    mem_faces_skeleton.mpr ⟨Finset.image_nonempty.mpr Finset.univ_nonempty,
      (Finset.card_image_of_injective _ hv).le.trans (by simp)⟩
  have hv : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  have hw : Function.Injective (![4, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  exact Set.notMem_empty _ ((h.1.2.2.1 _ _ hv (hface _ hv) hw (hface _ hw) (by decide)
    (by decide)).mpr (Set.notMem_empty _))

universe u

/-- The piecewise linear invariants of oriented singular 3-manifolds are the quantities that take
the same value on equivalent ones. -/
theorem isPLInvariant_iff_stellarEquivalent {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α) :
    IsPLInvariant F ↔ ∀ (V W : Type u) [LinearOrder V] [LinearOrder W]
      (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
      (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)), K.IsSingularManifold →
        L.IsSingularManifold → IsOrientedStellarEquivalent K P L Q → F V K P = F W L Q :=
  Iff.rfl

/-- Subdivisions at vertices rename the vertices of a finite complex. -/
theorem eqvGen_isStellarStep_map {X : PreAbstractSimplicialComplex ℕ} (hX : X.faces.Finite)
    {f : ℕ → ℕ} (hf : Set.InjOn f X.vertices) :
    Relation.EqvGen Published3.IsStellarStep X (X.map f) := by
  have := (Published3.finite_vertices hX).to_subtype
  let i := (Finite.equivFin X.vertices).symm
  obtain ⟨π, hπ⟩ := MulAction.isMultiplyPretransitive_iff.1
    (Equiv.Perm.isMultiplyPretransitive ℕ (Nat.card X.vertices))
    (i.toEmbedding.trans (Function.Embedding.subtype _))
    (i.toEmbedding.trans ⟨fun v => f v, fun v w h => Subtype.ext (hf v.2 w.2 h)⟩)
  have h : Set.EqOn f π X.vertices := fun v hv => by
    have : π ((i (i.symm ⟨v, hv⟩) : X.vertices) : ℕ) = f (i (i.symm ⟨v, hv⟩)) :=
      DFunLike.congr_fun hπ (i.symm ⟨v, hv⟩)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  exact Published3.map_congr h ▸ Published3.eqvGen_map hX π

/-- A complex is finite when its image under a map that is injective on the vertices is. -/
theorem finite_faces_map_iff {X : PreAbstractSimplicialComplex ℕ} {f : ℕ → ℕ}
    (hf : Set.InjOn f X.vertices) : X.faces.Finite ↔ (X.map f).faces.Finite := by
  refine ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h fun s hs t ht hst => ?_⟩
  have hsub : ∀ u ∈ X.faces, (u : Set ℕ) ⊆ X.vertices := fun u hu v hv =>
    Published3.mem_vertices_iff.2 ⟨u, hu, hv⟩
  exact Finset.coe_injective ((hf.image_eq_image_iff (hsub s hs) (hsub t ht)).1 (by
    rw [← Finset.coe_image, ← Finset.coe_image]
    exact congrArg _ hst))

/-- Forgetting the orientations gives the stellar equivalence of finite complexes: an oriented
singular 3-manifold is stellar equivalent to a complex, with some orientation of the latter, exactly
when a zigzag of stellar subdivisions leads from the one complex to the other. -/
theorem exists_stellarEquivalent_iff {K L : PreAbstractSimplicialComplex ℕ} {P : Set (Fin 4 → ℕ)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    (∃ Q, IsOrientedStellarEquivalent K P L Q) ↔ Published3.StellarEquivalent K L := by
  have hid : ∀ X : PreAbstractSimplicialComplex ℕ, X.map id = X := fun X =>
    Published3.map_refl
  refine (exists_orientedPLHomeomorphic_iff hK hP).trans ⟨?_, fun h => ⟨id, id, Set.injOn_id _,
    Set.injOn_id _, ?_⟩⟩
  · rintro ⟨f, g, hf, hg, h⟩
    have key : ∀ {X Y : PreAbstractSimplicialComplex ℕ}, Relation.EqvGen (fun X Y =>
        (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
          ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) X Y →
        (X.faces.Finite ↔ Y.faces.Finite) ∧
          (X.faces.Finite → Relation.EqvGen Published3.IsStellarStep X Y) := by
      intro X Y h
      induction h with
      | rel X Y h =>
        obtain ⟨s, hs, a, ha, rfl⟩ | ⟨φ, hφ, rfl⟩ := h
        · have h := Published3.isExchangePair_singleton hs ha
          refine ⟨⟨fun hX => ?_, fun hY => ?_⟩, fun _ => .rel _ _ ⟨s, hs, a, ha, rfl⟩⟩
          · rw [← Published3.exchange_singleton hs ha]
            exact Published3.finite_exchange hX
          · rw [← Published3.exchange_singleton hs ha] at hY
            rw [← h.exchange_exchange]
            exact Published3.finite_exchange hY
        · exact ⟨finite_faces_map_iff hφ, fun hX => eqvGen_isStellarStep_map hX hφ⟩
      | refl X => exact ⟨Iff.rfl, fun _ => .refl _⟩
      | symm X Y _ ih => exact ⟨ih.1.symm, fun hY => .symm _ _ (ih.2 (ih.1.2 hY))⟩
      | trans X Y Z _ _ h h' =>
        exact ⟨h.1.trans h'.1, fun hX => .trans _ _ _ (h.2 hX) (h'.2 (h.1.1 hX))⟩
    have hfin := (finite_faces_map_iff hf).1 hK.1
    exact ⟨hK.1, .trans _ _ _ (eqvGen_isStellarStep_map hK.1 hf) (.trans _ _ _ ((key h).2 hfin)
      (.symm _ _ (eqvGen_isStellarStep_map ((finite_faces_map_iff hg).2 ((key h).1.1 hfin)) hg)))⟩
  · rw [hid, hid]
    exact h.2.mono fun X Y h => Or.inl h

/-! ### Piecewise linear homeomorphisms -/

/-- The polyhedron of a complex, seen in the space of all functions on the vertex set, is the union
of the convex hulls of the basis vectors of its faces. -/
theorem image_space_realization (K : PreAbstractSimplicialComplex V) :
    (fun x : V →₀ ℝ => ⇑x) '' K.realization.space =
      ⋃ s ∈ K.faces, convexHull ℝ ((fun v => (Pi.single v 1 : V → ℝ)) '' (s : Set V)) :=
  (iUnion_convexHull_single K).symm

/-- For a finite target the piecewise linear homeomorphisms are the bijections that are piecewise
linear in both directions, which the library collects in a structure. -/
theorem isPLHomeomorphism_iff_exists_plEquiv (hL : L.faces.Finite)
    (h : K.realization.space → L.realization.space) :
    IsPLHomeomorphism h ↔ ∃ e : PLEquiv K.realization L.realization, ⇑e.toEquiv = h :=
  isPLHomeomorphism_iff hL

/-- Between finite complexes they are the bijections that are piecewise linear in the sense of the
library's notion for maps of complexes: some subdivision of the source is taken simplexwise linearly
into the target. -/
theorem isPLHomeomorphism_iff_isPiecewiseLinear (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : K.realization.space → L.realization.space) :
    IsPLHomeomorphism h ↔
      Function.Bijective h ∧ K.realization.IsPiecewiseLinear L.realization h := by
  refine and_congr_right fun _ => ⟨fun hh => ?_, fun ⟨T, hT, hTK, hfin, hTL⟩ => ?_⟩
  · obtain ⟨T, hfin, hT, hTK, hTL⟩ := exists_subdivision_into (finite_faces_realisation hL) hh
    refine ⟨T, hT, fun s hs => ?_, fun t _ => hfin.subset fun s hs => hs.1, fun s hs => ?_⟩
    · obtain ⟨t, ht, hst⟩ := hTK s hs
      exact ⟨t, ht, AffineMap.id ℝ _, fun x hx => ⟨rfl, hst hx⟩⟩
    · obtain ⟨t, ht, a, ha⟩ := hTL s hs
      exact ⟨t, ht, a, fun x hx => ha (Equiv.setCongr hT x) hx⟩
  · refine ⟨finite_faces_realisation hK, T, ?_, hT, fun s hs => ?_⟩
    · refine ((finite_faces_realisation hK).biUnion fun t ht => hfin t ht).subset fun s hs => ?_
      obtain ⟨t, ht, a, ha⟩ := hTK s hs
      refine Set.mem_biUnion ht ⟨hs, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := ha ⟨x, convexHull_subset_space hs hx⟩ hx
      rw [show x = a x from h1]
      exact h2
    · obtain ⟨_, _, a, ha⟩ := hTL s hs
      exact ⟨a, fun x hx => (ha ((Equiv.setCongr hT).symm x) hx).1⟩

/-- The identity of a finite complex. -/
theorem isPLHomeomorphism_id (hK : K.faces.Finite) :
    IsPLHomeomorphism (id : K.realization.space → K.realization.space) :=
  ⟨Function.bijective_id, finite_faces_realisation hK, K.realization,
    finite_faces_realisation hK, rfl, fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩

/-- Composites of piecewise linear homeomorphisms are piecewise linear homeomorphisms. -/
theorem isPLHomeomorphism_comp (hL : L.faces.Finite) (hM : M.faces.Finite)
    {h : K.realization.space → L.realization.space} {h' : L.realization.space → M.realization.space}
    (hh : IsPLHomeomorphism h) (hh' : IsPLHomeomorphism h') : IsPLHomeomorphism (h' ∘ h) := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hL).1 hh
  obtain ⟨e', rfl⟩ := (isPLHomeomorphism_iff hM).1 hh'
  exact (isPLHomeomorphism_iff hM).2 ⟨e.trans e', rfl⟩

/-- The inverse of a piecewise linear homeomorphism of finite complexes is one. -/
theorem isPLHomeomorphism_inverse (hK : K.faces.Finite) (hL : L.faces.Finite)
    {h : K.realization.space → L.realization.space} {g : L.realization.space → K.realization.space}
    (hh : IsPLHomeomorphism h) (hg : Function.RightInverse g h) : IsPLHomeomorphism g := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hL).1 hh
  exact (isPLHomeomorphism_iff hK).2
    ⟨e.symm, funext fun y => (Equiv.symm_apply_eq _).2 (hg y).symm⟩

/-- A piecewise linear homeomorphism of finite complexes is a homeomorphism, for all Hausdorff
vector topologies on the ambient spaces. -/
theorem exists_homeomorph [TopologicalSpace (V →₀ ℝ)] [IsTopologicalAddGroup (V →₀ ℝ)]
    [ContinuousSMul ℝ (V →₀ ℝ)] [T2Space (V →₀ ℝ)] [TopologicalSpace (W →₀ ℝ)]
    [IsTopologicalAddGroup (W →₀ ℝ)] [ContinuousSMul ℝ (W →₀ ℝ)] [T2Space (W →₀ ℝ)]
    (hL : L.faces.Finite) {h : K.realization.space → L.realization.space}
    (hh : IsPLHomeomorphism h) : ∃ e : K.realization.space ≃ₜ L.realization.space, ⇑e = h := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hL).1 hh
  obtain ⟨-, T, hT, hTK, ha⟩ := e.isPLMap_toFun
  obtain ⟨-, S, hS, hSL, hb⟩ := e.isPLMap_invFun
  exact ⟨⟨e.toEquiv,
    continuous_induced_rng.2 (continuous_of_forall_faces_exists_affineMap T hT hTK _ ha),
    continuous_induced_rng.2 (continuous_of_forall_faces_exists_affineMap S hS hSL _ hb)⟩, rfl⟩

/-- The polyhedron of the standard segment. -/
abbrev Segment : Type := (⊤ : PreAbstractSimplicialComplex (Fin 2)).realization.space

/-- The map of the standard segment that changes the first coordinate by a function `φ`. -/
def segmentMap (φ : ℝ → ℝ) (hφ : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ φ t ∧ φ t ≤ 1) (x : Segment) :
    Segment :=
  ⟨Finsupp.single 0 (φ (x.1 0)) + Finsupp.single 1 (1 - φ (x.1 0)), by
    obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_top_two _).1 x.2
    obtain ⟨h3, h4⟩ := hφ (x.1 0) h0 (by linarith)
    exact (mem_space_onFinsupp_top_two _).2 ⟨by simpa using h3, by simpa using h4, by simp⟩⟩

/-- The first coordinate of a value. -/
theorem segmentMap_apply_zero {φ : ℝ → ℝ} {hφ} (x : Segment) :
    (segmentMap φ hφ x : Fin 2 →₀ ℝ) 0 = φ ((x : Fin 2 →₀ ℝ) 0) := by
  simp [segmentMap]

/-- Points of the segment with the same first coordinate are equal. -/
theorem segment_ext {x y : Segment} (h : (x : Fin 2 →₀ ℝ) 0 = (y : Fin 2 →₀ ℝ) 0) : x = y := by
  obtain ⟨-, -, hx⟩ := (mem_space_onFinsupp_top_two _).1 x.2
  obtain ⟨-, -, hy⟩ := (mem_space_onFinsupp_top_two _).1 y.2
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  fin_cases i
  · exact h
  · show (x : Fin 2 →₀ ℝ) 1 = (y : Fin 2 →₀ ℝ) 1
    linarith

/-- An inverse of the function `φ` gives an inverse of the map. -/
theorem segmentMap_bijective {φ ψ : ℝ → ℝ} {hφ : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ φ t ∧ φ t ≤ 1}
    (hψ : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ ψ t ∧ ψ t ≤ 1) (h : ∀ t, 0 ≤ t → t ≤ 1 → ψ (φ t) = t)
    (h' : ∀ t, 0 ≤ t → t ≤ 1 → φ (ψ t) = t) : Function.Bijective (segmentMap φ hφ) := by
  have hx : ∀ x : Segment, 0 ≤ (x : Fin 2 →₀ ℝ) 0 ∧ (x : Fin 2 →₀ ℝ) 0 ≤ 1 := fun x => by
    obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_top_two _).1 x.2
    exact ⟨h0, by linarith⟩
  refine Function.bijective_iff_has_inverse.2 ⟨segmentMap ψ hψ, fun x => segment_ext ?_,
    fun x => segment_ext ?_⟩
  · rw [segmentMap_apply_zero, segmentMap_apply_zero, h _ (hx x).1 (hx x).2]
  · rw [segmentMap_apply_zero, segmentMap_apply_zero, h' _ (hx x).1 (hx x).2]

/-- A bijection that is not piecewise linear: squaring the first coordinate on the segment. -/
theorem not_isPLHomeomorphism_sq : ∃ h : Segment → Segment, Function.Bijective h ∧
    (∀ x, (h x : Fin 2 →₀ ℝ) 0 = (x : Fin 2 →₀ ℝ) 0 ^ 2) ∧ ¬ IsPLHomeomorphism h := by
  refine ⟨segmentMap (· ^ 2) fun t h0 h1 => ⟨by positivity, by nlinarith⟩,
    segmentMap_bijective (ψ := Real.sqrt)
      (fun t _ h1 => ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.2 h1⟩)
      (fun t h0 _ => Real.sqrt_sq h0) fun t h0 _ => Real.sq_sqrt h0,
    fun x => segmentMap_apply_zero x, ?_⟩
  rintro ⟨-, -, T, hT, hTK, ha⟩
  have hinf : T.space.Infinite := hTK ▸ infinite_space_of_mem_faces_of_ne
    ((image_single_mem_faces_onFinsupp _ Finset.univ).2 Finset.univ_nonempty)
    (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
    fun h => absurd (Finsupp.single_left_injective (one_ne_zero (α := ℝ)) h) (by decide)
  obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := (infinite_space_iff_exists_mem_faces_ne hT).1 hinf
  obtain ⟨a, ha⟩ := ha s hs
  have hps := subset_convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) hp
  have hqs := subset_convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) hq
  have hms := convex_convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) hps hqs (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hmem : ∀ {x}, x ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) →
      x ∈ (⊤ : PreAbstractSimplicialComplex (Fin 2)).realization.space :=
    fun hx => hTK ▸ convexHull_subset_space hs hx
  have key : ∀ x (hx : x ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ))), a x 0 = x 0 ^ 2 := fun x hx => by
    rw [← ha ⟨x, hmem hx⟩ hx]
    exact segmentMap_apply_zero _
  have hm := key _ hms
  rw [Convex.combo_affine_apply (by norm_num)] at hm
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    key p hps, key q hqs] at hm
  exact hpq (congrArg Subtype.val (segment_ext (x := ⟨p, hmem hps⟩) (y := ⟨q, hmem hqs⟩)
    (show p 0 = q 0 by nlinarith [sq_nonneg (p 0 - q 0)])))

/-- Subdivisions are needed: the map of the segment that moves its midpoint and is affine on the two
halves is a piecewise linear homeomorphism, but it is not affine. -/
theorem isPLHomeomorphism_bend : ∃ h : Segment → Segment, IsPLHomeomorphism h ∧
    ¬ ∃ a : (Fin 2 →₀ ℝ) →ᵃ[ℝ] (Fin 2 →₀ ℝ), ∀ x : Segment, (h x : Fin 2 →₀ ℝ) = a x := by
  have hφ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 ≤ max (t / 2) ((3 * t - 1) / 2) ∧ max (t / 2) ((3 * t - 1) / 2) ≤ 1 := fun t h0 h1 =>
    ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
  refine ⟨segmentMap (fun t => max (t / 2) ((3 * t - 1) / 2)) hφ, ⟨segmentMap_bijective
    (ψ := fun t => min (2 * t) ((2 * t + 1) / 3)) (fun t h0 h1 =>
      ⟨le_min (by linarith) (by linarith), min_le_of_right_le (by linarith)⟩)
    (fun t h0 h1 => ?_) (fun t h0 h1 => ?_), finite_faces_realisation (Set.toFinite _),
    halvedSegment, finite_faces_halvedSegment, space_halvedSegment, fun t ht => ?_⟩, ?_⟩
  · rcases le_total t (1 / 2) with h | h
    · simp only [max_eq_left (show (3 * t - 1) / 2 ≤ t / 2 by linarith)]
      rw [min_eq_left (by linarith)]
      ring
    · simp only [max_eq_right (show t / 2 ≤ (3 * t - 1) / 2 by linarith)]
      rw [min_eq_right (by linarith)]
      ring
  · rcases le_total t (1 / 4) with h | h
    · simp only [min_eq_left (show 2 * t ≤ (2 * t + 1) / 3 by linarith)]
      rw [max_eq_left (by linarith)]
      ring
    · simp only [min_eq_right (show (2 * t + 1) / 3 ≤ 2 * t by linarith)]
      rw [max_eq_right (by linarith)]
      ring
  · have hl : ∀ (u v : Fin 2 →₀ ℝ) (x : Fin 2 →₀ ℝ),
        Finsupp.linearCombination ℝ ![u, v] x = x 0 • u + x 1 • v := fun u v x => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    rcases le_or_le_of_mem_faces_halvedSegment ht with h | h
    · refine ⟨(Finsupp.linearCombination ℝ ![Finsupp.single 0 1,
        Finsupp.single 0 (-1 / 2) + Finsupp.single 1 (3 / 2)]).toAffineMap, fun x hx => ?_⟩
      obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_top_two _).1 x.2
      have h3 := h x hx
      refine Finsupp.ext fun i => ?_
      rw [LinearMap.coe_toAffineMap, hl]
      simp only [segmentMap, max_eq_right
        (show (x : Fin 2 →₀ ℝ) 0 / 2 ≤ (3 * (x : Fin 2 →₀ ℝ) 0 - 1) / 2 by linarith)]
      fin_cases i <;> simp <;> linarith
    · refine ⟨(Finsupp.linearCombination ℝ ![Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2),
        Finsupp.single 1 1]).toAffineMap, fun x hx => ?_⟩
      obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_top_two _).1 x.2
      have h3 := h x hx
      refine Finsupp.ext fun i => ?_
      rw [LinearMap.coe_toAffineMap, hl]
      simp only [segmentMap, max_eq_left
        (show (3 * (x : Fin 2 →₀ ℝ) 0 - 1) / 2 ≤ (x : Fin 2 →₀ ℝ) 0 / 2 by linarith)]
      fin_cases i <;> simp <;> linarith
  · rintro ⟨a, ha⟩
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Finsupp.single 0 t + Finsupp.single 1 (1 - t) ∈
        (⊤ : PreAbstractSimplicialComplex (Fin 2)).realization.space := fun t h0 h1 =>
      (mem_space_onFinsupp_top_two _).2 ⟨by simpa using h0, by simpa using h1, by simp⟩
    have key : ∀ t (h0 : 0 ≤ t) (h1 : t ≤ 1), a (Finsupp.single 0 t + Finsupp.single 1 (1 - t)) 0 =
        max (t / 2) ((3 * t - 1) / 2) := fun t h0 h1 => by
      rw [← ha ⟨_, hmem t h0 h1⟩, segmentMap_apply_zero]
      simp
    have hm : (Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 - 1 / 2) : Fin 2 →₀ ℝ) =
        (1 / 2 : ℝ) • (Finsupp.single 0 0 + Finsupp.single 1 (1 - 0)) +
          (1 / 2 : ℝ) • (Finsupp.single 0 1 + Finsupp.single 1 (1 - 1)) := by
      ext i
      fin_cases i <;> norm_num
    have h := key (1 / 2) (by norm_num) (by norm_num)
    rw [hm, Convex.combo_affine_apply (by norm_num)] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [key 0 le_rfl zero_le_one, key 1 zero_le_one le_rfl] at h
    norm_num at h

/-! ### Orientations -/

/-- The choice of the fine subdivision does not matter: on every one the affine pieces of an
orientation-preserving homeomorphism have positive determinants. -/
theorem preservesOrientation_iff_every_subdivision (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) {h : K.realization.space → L.realization.space}
    (hh : IsPLHomeomorphism h) :
    PreservesOrientation h P Q ↔
      ∀ (T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)) (hT : T.space = K.realization.space),
        T.faces.Finite → T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT) →
        T.IsSimplexwiseLinear L.realization (h ∘ Equiv.setCongr hT) →
        ∀ s ∈ T.faces, s.card = 4 → ∀ v ∈ P, ∀ w ∈ Q, ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
          (∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
            (x : V →₀ ℝ) ∈ tetrahedron v ∧ (h x : W →₀ ℝ) = a x ∧ a x ∈ tetrahedron w) →
          0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hQ.2.2.2.1).1 hh
  exact preservesOrientation_iff_forall hP hQ e

/-- Composites of orientation-preserving homeomorphisms preserve the orientations. -/
theorem preservesOrientation_comp (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    (hR : M.IsOrientation R) {h : K.realization.space → L.realization.space}
    {h' : L.realization.space → M.realization.space} (hh : IsPLHomeomorphism h)
    (hh' : IsPLHomeomorphism h') (hPQ : PreservesOrientation h P Q)
    (hQR : PreservesOrientation h' Q R) : PreservesOrientation (h' ∘ h) P R := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hQ.2.2.2.1).1 hh
  obtain ⟨e', rfl⟩ := (isPLHomeomorphism_iff hR.2.2.2.1).1 hh'
  rw [preservesOrientation_iff hP hQ] at hPQ
  rw [preservesOrientation_iff hQ hR] at hQR
  exact (preservesOrientation_iff hP hR (e.trans e')).2 (hPQ.trans hP hQ hQR)

/-- Inverses of orientation-preserving homeomorphisms. -/
theorem preservesOrientation_inverse (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    {h : K.realization.space → L.realization.space} {g : L.realization.space → K.realization.space}
    (hh : IsPLHomeomorphism h) (hg : Function.RightInverse g h) (hPQ : PreservesOrientation h P Q) :
    PreservesOrientation g Q P := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hQ.2.2.2.1).1 hh
  obtain rfl : ⇑e.symm.toEquiv = g := funext fun y => (Equiv.symm_apply_eq _).2 (hg y).symm
  rw [preservesOrientation_iff hP hQ] at hPQ
  exact (preservesOrientation_iff hQ hP e.symm).2 (hPQ.symm hQ)

/-- A homeomorphism carries an orientation to at most one orientation. -/
theorem preservesOrientation_unique {Q' : Set (Fin 4 → W)} (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) (hQ' : L.IsOrientation Q')
    {h : K.realization.space → L.realization.space} (hh : IsPLHomeomorphism h)
    (hPQ : PreservesOrientation h P Q) (hPQ' : PreservesOrientation h P Q') : Q = Q' := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hQ.2.2.2.1).1 hh
  rw [preservesOrientation_iff hP hQ] at hPQ
  rw [preservesOrientation_iff hP hQ'] at hPQ'
  exact hPQ.unique hP hQ hQ' hPQ'

/-- The vertices of a face, as points of the polyhedron. -/
theorem single_mem_space {s : Finset V} (hs : s ∈ K.faces) {x : V} (hx : x ∈ s) :
    Finsupp.single x (1 : ℝ) ∈ K.realization.space :=
  convexHull_subset_space ((image_single_mem_faces_onFinsupp K s).2 hs)
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))

/-- A bijection of the polyhedra that renames the vertices is a piecewise linear homeomorphism. -/
theorem isPLHomeomorphism_renaming (hK : K.faces.Finite) {f : V → W}
    {h : K.realization.space → L.realization.space} (hb : Function.Bijective h)
    (hf : ∀ x, (h x : W →₀ ℝ) = Finsupp.mapDomain f (x : V →₀ ℝ)) : IsPLHomeomorphism h :=
  ⟨hb, finite_faces_realisation hK, K.realization, finite_faces_realisation hK, rfl, fun _ _ =>
    ⟨(Finsupp.lmapDomain ℝ ℝ f).toAffineMap, fun x _ => hf x⟩⟩

/-- A bijection of the polyhedra that renames the vertices preserves the orientations exactly when
it takes positive orderings to positive orderings. -/
theorem preservesOrientation_renaming_iff (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    {f : V → W} {h : K.realization.space → L.realization.space} (hb : Function.Bijective h)
    (hf : ∀ x, (h x : W →₀ ℝ) = Finsupp.mapDomain f (x : V →₀ ℝ)) :
    PreservesOrientation h P Q ↔ ∀ v ∈ P, f ∘ v ∈ Q := by
  obtain ⟨e, rfl⟩ := (isPLHomeomorphism_iff hQ.2.2.2.1).1
    (isPLHomeomorphism_renaming hP.2.2.2.1 hb hf)
  rw [preservesOrientation_iff hP hQ]
  have hφ : ∀ x : V →₀ ℝ, Finsupp.mapDomain f x =
      Finsupp.linearCombination ℝ (fun i => Finsupp.single (f i) (1 : ℝ)) x := fun x => by
    simp [Finsupp.mapDomain, Finsupp.linearCombination_apply]
  -- the images of the vertices of a tetrahedron
  have himg : ∀ v ∈ P, Function.Injective (f ∘ v) ∧ Finset.univ.image (f ∘ v) ∈ L.faces := by
    intro v hv
    obtain ⟨hvi, hvK⟩ := hP.1 v hv
    let p : Fin 4 → K.realization.space := fun i => ⟨Finsupp.single (v i) 1,
      single_mem_space hvK (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
    have hp : ∀ i, (e.toEquiv (p i) : W →₀ ℝ) = Finsupp.single (f (v i)) 1 := fun i => by
      rw [hf]
      exact Finsupp.mapDomain_single
    refine ⟨fun i j hij => hvi <| Finsupp.single_left_injective (one_ne_zero (α := ℝ)) <|
      congrArg Subtype.val (hb.1 (Subtype.ext (by
        rw [hp, hp]
        exact congrArg (fun y => Finsupp.single y (1 : ℝ)) hij)) : p i = p j), ?_⟩
    -- the image of the barycentre lies in a face, which contains the images of the vertices
    have hb : ∑ i, (1 / 4 : ℝ) • (p i : V →₀ ℝ) ∈ K.realization.space :=
      sum_smul_mem_space hvK (fun i x hx => Finsupp.single_eq_of_ne fun h => hx (by
        rw [h]
        exact Finset.mem_image_of_mem v (Finset.mem_univ i))) ⟨fun _ => by norm_num, by simp⟩
    obtain ⟨t, ht, -, -, h0⟩ := (mem_space_onFinsupp L _).1 (e.toEquiv ⟨_, hb⟩).2
    refine L.isRelLowerSet_faces ht |>.2 (fun y hy => by_contra fun hyt => ?_)
      (Finset.image_nonempty.2 Finset.univ_nonempty)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have h1 := h0 _ hyt
    rw [hf, ← Finsupp.lmapDomain_apply ℝ ℝ, map_sum] at h1
    simp only [map_smul, Finsupp.lmapDomain_apply, p, Finsupp.mapDomain_single] at h1
    rw [Finsupp.finsetSum_apply] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).1 h1 i (Finset.mem_univ i)
    · simp at h2
    · simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
  have hone : ∀ v ∈ P, (Matrix.of fun i j => Finsupp.single (f (v i)) (1 : ℝ) (f (v j))) = 1 :=
    fun v hv => by
      ext i j
      rw [Matrix.of_apply, Finsupp.single_apply, Matrix.one_apply]
      exact if_congr (himg v hv).1.eq_iff rfl rfl
  refine ⟨fun he v hv => ?_, fun h => isOrientationPreserving_of_linear hP
    (fun x => (hf x).trans (hφ x)) fun v hv w hw hvw => ?_⟩
  · by_contra hfv
    obtain ⟨hinj, hface⟩ := himg v hv
    have hw : (f ∘ v) ∘ Equiv.swap 0 1 ∈ Q :=
      (hQ.2.1 _ hinj hface _).2 (iff_of_false hfv (by decide))
    obtain ⟨hvi, hvK⟩ := hP.1 v hv
    let p : Fin 4 → K.realization.space := fun i => ⟨Finsupp.single (v i) 1,
      single_mem_space hvK (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
    have hp : ∀ i, (e.toEquiv (p i) : W →₀ ℝ) = Finsupp.single (f (v i)) 1 := fun i => by
      rw [hf]
      exact Finsupp.mapDomain_single
    have key := he v hv _ hw p (fun i x hx => Finsupp.single_eq_of_ne fun h => hx ⟨i, h.symm⟩)
      (fun i y hy => by
        rw [hp]
        exact Finsupp.single_eq_of_ne fun h => hy ⟨Equiv.swap 0 1 i, by simp [h]⟩)
      fun c hc x hx => by
        simp only [hf, hx, hφ, map_sum, map_smul]
    have h1 : (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Finsupp.single_apply, Matrix.one_apply]
      exact if_congr hvi.eq_iff rfl rfl
    have h2 : (Matrix.of fun i j => (e.toEquiv (p i) : W →₀ ℝ) (((f ∘ v) ∘ Equiv.swap 0 1) j)) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Equiv.swap 0 1) := by
      rw [← hone v hv]
      ext i j
      simp [hp]
    rw [h1, h2, Matrix.det_permute', Matrix.det_one, Equiv.Perm.sign_swap (by decide)] at key
    norm_num at key
  · have hmem : ∀ i, (f ∘ v) i ∈ Set.range w := fun i => by_contra fun hi =>
      one_ne_zero (α := ℝ) (by simpa using hvw i (f (v i)) hi)
    have hdet := det_eq_of_mem hQ (h v hv) hw hmem fun i x => Finsupp.single (f (v i)) (1 : ℝ) x
    rw [hdet]
    exact ((congrArg Matrix.det (hone v hv)).trans Matrix.det_one).symm ▸ zero_le_one

/-- The identity preserves two orientations of one complex exactly when they are equal. -/
theorem preservesOrientation_id_iff {Q : Set (Fin 4 → V)} (hP : K.IsOrientation P)
    (hQ : K.IsOrientation Q) :
    PreservesOrientation (id : K.realization.space → K.realization.space) P Q ↔ P = Q := by
  have h : ∀ {R : Set (Fin 4 → V)}, K.IsOrientation R →
      (PreservesOrientation (id : K.realization.space → K.realization.space) P R ↔ P ⊆ R) :=
    fun hR => preservesOrientation_renaming_iff (f := id) hP hR Function.bijective_id fun _ =>
      Finsupp.mapDomain_id.symm
  exact ⟨fun hPQ => preservesOrientation_unique hP hP hQ (isPLHomeomorphism_id hP.2.2.2.1)
    ((h hP).2 subset_rfl) hPQ, fun hPQ => (h hQ).2 hPQ.le⟩

/-- A stellar subdivision has an orientation-preserving homeomorphism onto the complex. -/
theorem exists_homeomorphism_subdivision (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) :
    ∃ h : (K.stellarSubdivisionB s a).realization.space → K.realization.space,
      IsPLHomeomorphism h ∧ PreservesOrientation h (stellarOrientation P s a) P := by
  have hP' := hP.stellarOrientation hK hs ha
  obtain ⟨e, he⟩ := exists_isOrientationPreserving_stellarSubdivisionB hP hs ha hP'
  exact ⟨e.toEquiv, (isPLHomeomorphism_iff hP.2.2.2.1).2 ⟨e, rfl⟩,
    (preservesOrientation_iff hP' hP e).2 he⟩

/-- The exchange of two vertices of the boundary of the 4-simplex is a piecewise linear
homeomorphism that does not preserve the orientation but takes it to the opposite one. -/
theorem sphere_exchange : ∃ h : (skeleton (Fin 5) 3).realization.space →
      (skeleton (Fin 5) 3).realization.space, IsPLHomeomorphism h ∧
    ¬ PreservesOrientation h (simplexBoundaryOrientation 4) (simplexBoundaryOrientation 4) ∧
    PreservesOrientation h (simplexBoundaryOrientation 4)
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  have hQ := isOrientation_skeleton.map (Equiv.swap (0 : Fin 5) 1).injective
  have key := exists_isOrientationPreserving_map isOrientation_skeleton
    (Equiv.swap (0 : Fin 5) 1).injective.injOn
  rw [skeleton_map_equiv, image_simplexBoundaryOrientation_of_sign_eq_neg_one
    (Equiv.Perm.sign_swap (by decide))] at key hQ
  obtain ⟨e, he⟩ := key
  have hh := (isPLHomeomorphism_iff isOrientation_skeleton.2.2.2.1).2 ⟨e, rfl⟩
  have hPQ := (preservesOrientation_iff isOrientation_skeleton hQ e).2 he
  refine ⟨e.toEquiv, hh, fun h => ?_, hPQ⟩
  have h4 := (succAbove_mem_simplexBoundaryOrientation (0 : Fin 5)).mpr (by decide)
  exact (preservesOrientation_unique isOrientation_skeleton isOrientation_skeleton hQ hh h hPQ ▸
    h4 : _ ∈ {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4}).2 h4

end

end ComparisonTheorems.OrientedPL.Sanity
