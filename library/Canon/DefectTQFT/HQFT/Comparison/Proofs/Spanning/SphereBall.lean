/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Exists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.BallCone
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.OneCellSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimReps

/-!
# An exterior system of the ball with a non-zero vector

The ball with the empty graph is its own exterior, and its boundary tetrahedron coned to the ball
is an exterior system of one tetrahedron.  At a colouring of the boundary its vector is the weight
of this tetrahedron up to a unit, and some weight is not zero: by the bubble some triangles have
states, and a tetrahedron paired with its opposite gives the inverse of a dimension.

## Main results

* `FurtherProofs.HQFTComparison.rim_weight_eq_one_of_coupons_eq_zero`: the rim of an empty graph
  has weight one.
* `FurtherProofs.HQFTComparison.exists_ballExterior`: the exterior system of a ball.
* `FurtherProofs.HQFTComparison.exists_sphereExterior`: every X-sphere bounds one.
-/

open Set Function Metric CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior
  SkeinStructure.GraphBasis PreAbstractSimplicialComplex
open scoped Manifold ContDiff Topology

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

/-- **The rim of an empty graph has weight one.** -/
theorem rim_weight_eq_one_of_coupons_eq_zero {rim : ∀ P : Filling S φ, GraphRim P R}
    (hrim : IsNaturalRim rim) (P : Filling S φ) (h : P.graph.coupons = 0)
    (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ) : (rim P).weight χ s = 1 := by
  let j : (unitFilling S φ).bare.W → P.bare.W := fun w => isEmptyElim w
  let F : (unitFilling S φ).GraphImage P j :=
    { index := fun c => c.elim0
      index_injective := fun c => c.elim0
      size_eq := fun c => c.elim0
      perm_eq := fun a => a.1.elim0
      coupon_eq := fun c => c.elim0
      arc_eq := fun a => a.1.elim0
      map_eq := fun w => isEmptyElim w
      arcTrack_eq := fun a => a.1.elim0
      couponTrack_eq := fun c => c.elim0
      colour_eq := fun a => a.1.elim0
      hom_eq := fun c => c.elim0 }
  rw [(hrim.image _ P j F (continuous_iff_continuousAt.2 isEmptyElim) (fun w => isEmptyElim w)
    ⟨fun c => c.elim0, fun c => (Fin.cast h c).elim0⟩).2.2,
    hrim.weight_empty _ inferInstance]

/-- The thickened graph without coupons is empty. -/
theorem graphBody_eq_empty {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.coupons = 0) :
    graphBody Γ = ∅ := by
  have : IsEmpty (Fin Γ.coupons) := h ▸ Fin.isEmpty
  refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
  rcases hq with hq | hq <;> obtain ⟨i, -⟩ := mem_iUnion.1 hq
  exacts [isEmptyElim i, isEmptyElim i.1]

/-- The graph without coupons is empty. -/
theorem mem_compl_support (P : Filling S φ) (h : P.graph.coupons = 0) (w : P.bare.W) :
    w ∈ P.graph.supportᶜ := fun hw => by
  simpa [graphBody_eq_empty h] using support_subset_graphBody P.graph hw

/-- A filling with the empty graph as a cobordism over the target. -/
def emptyGraphCobordism (P : Filling S φ) (h : P.graph.coupons = 0) : XCobordism.{0} X x 2 :=
  { P.bare.toCobordism with
    charMap := P.map.comp ⟨fun w => ⟨w, mem_compl_support P h w⟩, continuous_id.subtype_mk _⟩
    charMap_basepoint₀ := fun p _ => (P.isEmpty₀.false p).elim
    charMap_basepoint₁ := fun p hp => P.map_basepoint p hp _ }

/-- A filling with the empty graph is its own exterior. -/
def emptyGraphExterior (P : Filling S φ) (h : P.graph.coupons = 0) : ExteriorData P where
  cob := emptyGraphCobordism P h
  toSurface :=
    { toDiffeomorph := Diffeomorph.refl (𝓡 2) P.bare.base₁.M ∞
      isPreserving := ManifoldOrientation.isPreserving_id P.bare.base₁.orientation
      image_basepoints := image_id _
      charMap_comp := fun _ => rfl }
  place := ⟨id, continuous_id⟩
  isClosedEmbedding := Topology.IsClosedEmbedding.id
  range_eq := by
    show range (id : P.bare.W → P.bare.W) = _
    rw [range_id, graphBody_eq_empty h, interior_empty, compl_empty]
  apply_incl₁ _ := rfl
  image_incl₀ := by
    have : IsEmpty (emptyGraphCobordism P h).base₀.M := P.isEmpty₀
    rw [range_eq_empty, image_empty, graphBody_eq_empty h, frontier_empty]
  orientation_eq w := by
    have : LocallyConnectedSpace (emptyGraphCobordism P h).W :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
    obtain ⟨w', hw', hi⟩ := ((𝓡∂ (2 + 1)).dense_interior (M := (emptyGraphCobordism P h).W)
      ).exists_mem_open isOpen_connectedComponent ⟨w, mem_connectedComponent⟩
    exact ⟨w', hi, hw', Filter.Eventually.of_forall fun _ => contMDiff_id.contMDiffAt,
      Manifold.Orientation.preservesAt_id _ w'⟩
  charMap_homotopic := ContinuousMap.HomotopicRel.refl _

/-- The degrees of the colours of a label family are hit by labels. -/
theorem exists_label (R : Reps k γ) (g : G) : ∃ j : R.Label, j.1 = g :=
  (labelsOfDegree_nonempty R g).imp fun _ hj => R.mem_labelsOfDegree.1 hj

/-- By the bubble two labels have a third that makes a triangle with states. -/
theorem exists_rank_pos (hγ : γ.IsGFusion k) (b c : R.Label) {g : G} (hg : g = b.1 * c.1⁻¹) :
    ∃ a : R.Label, a.1 = g ∧ 0 < R.rank a b c := by
  have hne : ∑ a ∈ R.labelsOfDegree g, R.weight a * (R.rank a b c : k) ≠ 0 := by
    rw [sum_weight_mul_rank R hγ b c hg]
    exact mul_ne_zero (weight_ne_zero R hγ c) (weight_ne_zero R hγ b)
  obtain ⟨a, ha, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨a, R.mem_labelsOfDegree.1 ha, Nat.pos_of_ne_zero fun h => hab (by simp [h])⟩

/-- **A tetrahedron of either sign has labels of given flat degrees and states where its weight
is not zero.** -/
theorem exists_signWeight_ne_zero (hγ : γ.IsGFusion k) (σ : Bool) {g₀₁ g₀₂ g₁₂ g₂₃ g₁₃ g₀₃ : G}
    (h₀ : g₁₃ = g₂₃ * g₁₂) (h₁ : g₀₃ = g₂₃ * g₀₂) (h₃ : g₀₂ = g₁₂ * g₀₁) :
    ∃ (a b c d e f : R.Label) (i₀ i₂ : ℕ), (a.1 = g₀₁ ∧ b.1 = g₀₂ ∧ c.1 = g₁₂ ∧ d.1 = g₂₃ ∧
      e.1 = g₁₃ ∧ f.1 = g₀₃) ∧ (i₀ < R.rank d e c ∧ 0 < R.rank d f b ∧ i₂ < R.rank e f a ∧
      0 < R.rank c b a) ∧ signWeight R σ a b c d e f i₀ 0 i₂ 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_label R g₀₁
  obtain ⟨b, hb⟩ := exists_label R g₀₂
  obtain ⟨f, hf⟩ := exists_label R g₀₃
  obtain ⟨c, hc, hc'⟩ := exists_rank_pos hγ b a
    (show g₁₂ = b.1 * a.1⁻¹ by rw [ha, hb, h₃, mul_inv_cancel_right])
  obtain ⟨d, hd, hd'⟩ := exists_rank_pos hγ f b
    (show g₂₃ = f.1 * b.1⁻¹ by rw [hb, hf, h₁, mul_inv_cancel_right])
  have hsum := sum_signWeight_mul_signWeight R hγ σ a b c d f
    (show g₁₃ = d.1 * c.1 by rw [hd, hc, h₀]) hd' hd' hc' hc'
  rw [if_pos ⟨rfl, rfl⟩] at hsum
  obtain ⟨e, he, hne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (inv_ne_zero (weight_ne_zero R hγ b)))
  obtain ⟨i₀, hi₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨i₂, hi₂, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨a, b, c, d, e, f, i₀, i₂, ⟨ha, hb, hc, hd, R.mem_labelsOfDegree.1 he, hf⟩,
    ⟨Finset.mem_range.1 hi₀, hd', Finset.mem_range.1 hi₂, hc'⟩, left_ne_zero_of_mul hne⟩

/-- A label whose degree is given is a representative of that degree. -/
theorem exists_sigma_eq {j : R.Label} {g : G} (h : j.1 = g) :
    ∃ i : Fin (R.n g), (⟨g, i⟩ : R.Label) = j := by
  subst h
  exact ⟨j.2, rfl⟩

open scoped Classical in
/-- **The ball with the empty graph has an exterior system with a non-zero vector.** -/
theorem exists_ballExterior [PathConnectedSpace X] [Nonempty R.Label] (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {rim : ∀ P : Filling S φ, GraphRim P R}
    (hrim : IsNaturalRim rim) (P : Filling S φ) (h0 : P.graph.coupons = 0)
    (h : P.bare.W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ w, w ∈ range P.bare.incl₁ ↔ ‖(h w : EuclideanSpace ℝ (Fin 3))‖ = 1)
    (d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.bare.base₁.M) :
    ∃ E : ExteriorSystem (rim P), IsEmpty E.exterior.cob.base₀.M ∧ ∃ c, E.vector c ≠ 0 := by
  set D := emptyGraphExterior P h0
  have : IsEmpty P.bare.base₀.M := P.isEmpty₀
  let T : TriangulationB P.bare.base₁.M :=
    { Manifold.sphereTriangulation 2 with
      toHomeomorph := (Manifold.sphereTriangulation 2).toHomeomorph.trans d.toHomeomorph }
  obtain ⟨e, he, hbdry⟩ := exists_simplex_homeomorph_extending h P.bare.incl₁
    P.bare.isClosedEmbedding₁.continuous P.bare.isClosedEmbedding₁.injective hh T.toHomeomorph
  let Λ : ∀ p : P.bare.W, Path (D.cob.charMap p) x := fun p => PathConnectedSpace.somePath _ x
  let m : Mark x D.cob.xBase₁ :=
    { T := T
      isOfClass := (SphereModel.isOfClass_sphereTriangulation 2).map_diffeomorph d
      path := fun v => Λ (P.bare.incl₁ (T.vertex v)) }
  have hB : ∀ y : stdSimplex ℝ (Fin 4),
      e y ∈ (𝓡∂ (2 + 1)).boundary P.bare.W ↔ ∃ j, y j = 0 := fun y => by
    rw [← P.bare.range_union, range_eq_empty, empty_union]
    exact hbdry y
  obtain ⟨pos, hpos⟩ := exists_isOriented_oneCell e hB P.bare.orientation.toOrientation rfl
  have hcard : IsEmpty (Fin (rim P).card) := ⟨fun i => by
    simpa [graphBody_eq_empty h0] using (rim P).face_mem i (stdSimplex.vertex 0)⟩
  have hfree : FieldTheoryResults.Orbifold.freeFaces (oneCell e hB pos) =
      {f | ∃ i, ∀ q, D.place (f q) = (rim P).face i q} ∪
        range fun t : m.T.Simplex 2 => D.cob.incl₁ ∘ t.toSingular := by
    rw [freeFaces_oneCell]
    have key : ∀ (t : T.Simplex 2) (j : Fin 4), (⇑t.vertex : Fin 3 → Fin 4) = j.succAbove →
        (fun q => e (stdSimplex.map j.succAbove q)) = P.bare.incl₁ ∘ t.toSingular := fun t j hj =>
      funext fun q => by
        refine Eq.trans (congrArg e (stdSimplex.ext ?_)) (he _)
        show (stdSimplex.map j.succAbove q : Fin 4 → ℝ) = stdSimplex.map (⇑t.vertex) q
        rw [hj]
        rfl
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      let t : T.Simplex 2 := ⟨(Finset.univ (α := Fin 4)).erase j,
        AbstractSimplicialComplex.erase_univ_mem_faces_simplexBoundary j,
        AbstractSimplicialComplex.card_erase_univ j⟩
      exact Or.inr ⟨t, (key t j (funext fun i =>
        AbstractSimplicialComplex.orderEmbOfFin_erase_univ j _ i)).symm⟩
    · rintro (⟨i, -⟩ | ⟨t, rfl⟩)
      · exact isEmptyElim i
      obtain ⟨j, hj⟩ := AbstractSimplicialComplex.exists_eq_erase_of_card (n := 2) t.2.2
      refine ⟨j, key t j (funext fun i => ?_)⟩
      refine (congrFun (Finset.orderEmbOfFin_unique t.2.2 (f := (j.succAbove : Fin 3 → Fin 4))
        (fun l => ?_) (Fin.strictMono_succAbove j)) i).symm
      rw [hj]
      exact Finset.mem_erase.2 ⟨Fin.succAbove_ne j l, Finset.mem_univ _⟩
  let E : ExteriorSystem (rim P) :=
    { exterior := D
      mark := m
      system := oneCell e hB pos
      isGlued := isGlued_oneCell e hB pos
      isOriented := hpos
      freeFaces_eq := hfree
      homotopy := ContinuousMap.HomotopyRel.refl _ _
      path := Λ
      path_rim := fun i => isEmptyElim i
      path_mark := fun _ => Path.Homotopic.refl _ }
  refine ⟨E, P.isEmpty₀, ?_⟩
  -- the degrees of the edges
  have hT2 : ∀ u v : Fin 4, ({u, v} : Finset (Fin 4)) ∈ T.faces := fun u v =>
    ⟨Finset.insert_nonempty _ _, by decide +revert⟩
  have hT3 : ∀ u v w : Fin 4, ({u, v, w} : Finset (Fin 4)) ∈ T.faces := fun u v w =>
    ⟨Finset.insert_nonempty _ _, by decide +revert⟩
  set g : Fin 4 → Fin 4 → G := fun u v => m.deg φ u v
  obtain ⟨la, lb, lc, ld, le, lf, i₀, i₂, ⟨ha, hb, hc, hd, hle, hf⟩, ⟨r₀, r₁, r₂, r₃⟩, hne⟩ :=
    exists_signWeight_ne_zero (R := R) hγ pos (g₀₁ := g 0 1) (g₀₂ := g 0 2) (g₁₂ := g 1 2)
      (g₂₃ := g 2 3) (g₁₃ := g 1 3) (g₀₃ := g 0 3)
      (edgeDegree_trans φ T _ m.path (hT3 1 2 3)) (edgeDegree_trans φ T _ m.path (hT3 0 2 3))
      (edgeDegree_trans φ T _ m.path (hT3 0 1 2))
  -- the colouring
  let lab : Fin 4 → Fin 4 → R.Label := fun u v =>
    if u = 0 then (if v = 1 then la else if v = 2 then lb else lf)
    else if u = 1 then (if v = 2 then lc else le) else ld
  let sta : Fin 4 → Fin 4 → Fin 4 → ℕ := fun u v w =>
    if u = 1 then i₀ else if v = 2 then 0 else if w = 3 then i₂ else 0
  have hlab : ∀ u v : Fin 4, u < v → (lab u v).1 = g u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | assumption
  have hsta : ∀ u v w : Fin 4, u < v → v < w →
      sta u v w < R.rank (lab v w) (lab u w) (lab u v) := by
    intro u v w huv hvw
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
    all_goals
      fin_cases w <;> first | exact absurd hvw (by decide) | assumption
  choose ℓ hℓ using fun a : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
    exists_sigma_eq (hlab a.1.1 a.1.2 a.2.1)
  let c : m.Col φ R := ⟨ℓ, fun t => ⟨sta t.1.1 t.1.2.1 t.1.2.2, by
    show _ < R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2)
    rw [show m.label φ R ℓ t.edge0 = lab t.1.2.1 t.1.2.2 from hℓ _,
      show m.label φ R ℓ t.edge1 = lab t.1.1 t.1.2.2 from hℓ _,
      show m.label φ R ℓ t.edge2 = lab t.1.1 t.1.2.1 from hℓ _]
    exact hsta _ _ _ t.2.1 t.2.2.1⟩⟩
  refine ⟨c, ?_⟩
  -- the middles of the mark are those of the tetrahedron
  let U := simplexTriangulation e
  have : Finite U.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Fintype U.complex.toPreAbstractSimplicialComplex.OrdEdge := Fintype.ofFinite _
  let l₀ : U.complex.toPreAbstractSimplicialComplex.OrdEdge → R.Label := fun a => lab a.1.1 a.1.2
  let s₀ : U.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℕ :=
    fun f => sta f.1.1 f.1.2.1 f.1.2.2
  have hedge : ∀ (a : T.complex.toPreAbstractSimplicialComplex.OrdEdge)
      (b : U.complex.toPreAbstractSimplicialComplex.OrdEdge), b.1 = a.1 →
      edgePoint U b = P.bare.incl₁ (edgePoint T a) := fun a b hab => by
    refine Eq.trans (congrArg e (stdSimplex.ext ?_)) (he _)
    show (stdSimplex.map ![b.1.1, b.1.2] stdSimplex.barycenter : Fin 4 → ℝ) =
      stdSimplex.map ![a.1.1, a.1.2] stdSimplex.barycenter
    rw [hab]
    rfl
  have htri : ∀ (a : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
      (b : U.complex.toPreAbstractSimplicialComplex.OrdTriangle), b.1 = a.1 →
      trianglePoint U b = P.bare.incl₁ (trianglePoint T a) := fun a b hab => by
    refine Eq.trans (congrArg e (stdSimplex.ext ?_)) (he _)
    show (stdSimplex.map ![b.1.1, b.1.2.1, b.1.2.2] stdSimplex.barycenter : Fin 4 → ℝ) =
      stdSimplex.map ![a.1.1, a.1.2.1, a.1.2.2] stdSimplex.barycenter
    rw [hab]
    rfl
  have hl : ∀ a : U.complex.toPreAbstractSimplicialComplex.OrdEdge,
      l₀ a ∈ R.labelsOfDegree
        ((holonomyDegree φ D.cob.charMap Λ).onEdges U a.1.1 a.1.2) := fun a => by
    refine R.mem_labelsOfDegree.2 ((hlab a.1.1 a.1.2 a.2.1).trans ?_)
    refine (edgeDegree_map φ (T := T) (T' := U) (ι := (id : Fin 4 → Fin 4))
      (f := ⟨P.bare.incl₁, P.bare.isClosedEmbedding₁.continuous⟩) injective_id
      (fun t ht => by
        show (t.image id).Nonempty
        exact (T.nonempty_of_mem t ht).image id)
      (fun y y' hy =>
        (congrArg e (stdSimplex.ext (funext fun v : Fin 4 => hy v))).trans (he y))
      D.cob.charMap D.cob.xBase₁.charMap (fun _ => rfl) m.path (fun v => Λ (U.vertex v))
      (fun v => ?_) (hT2 a.1.1 a.1.2)).symm
    have hv : U.vertex v = P.bare.incl₁ (T.vertex v) :=
      (congrArg e (stdSimplex.ext rfl)).trans (he (T.complex.vertex v))
    have key : ∀ {p q : P.bare.W}, q = p → ∃ hpq : D.cob.charMap p = D.cob.charMap q,
        ((Λ q).cast hpq rfl).Homotopic (Λ p) := by
      rintro p q rfl
      exact ⟨rfl, Path.Homotopic.refl _⟩
    exact key hv
  have hΦ : ∀ (l : U.complex.toPreAbstractSimplicialComplex.OrdEdge → R.Label)
      (s : U.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℕ),
      (rim P).weight
          (extend D.place (extend (edgePoint U) l fun _ => Classical.arbitrary R.Label)
            fun _ => Classical.arbitrary R.Label)
          (extend D.place (extend (trianglePoint U) s fun _ => Classical.arbitrary ℕ) fun _ => 0) *
        E.markIndicator c (extend (edgePoint U) l fun _ => Classical.arbitrary R.Label)
          (extend (trianglePoint U) s fun _ => Classical.arbitrary ℕ) =
        if l = l₀ ∧ s = s₀ then 1 else 0 := by
    intro l s
    rw [rim_weight_eq_one_of_coupons_eq_zero hrim P h0, one_mul]
    refine if_congr (and_congr ⟨fun H => funext fun b => ?_, fun H a => ?_⟩
      ⟨fun H => funext fun b => ?_, fun H a => ?_⟩) rfl rfl
    · have := H ⟨b.1, b.2.1, hT2 _ _⟩
      change extend (edgePoint U) l _ (P.bare.incl₁ (edgePoint T ⟨b.1, b.2.1, hT2 _ _⟩)) =
        m.label φ R ℓ ⟨b.1, b.2.1, hT2 _ _⟩ at this
      erw [← hedge ⟨b.1, b.2.1, hT2 _ _⟩ b rfl, (injective_edgePoint U).extend_apply] at this
      exact this.trans (hℓ _)
    · let b : U.complex.toPreAbstractSimplicialComplex.OrdEdge :=
        ⟨a.1, a.2.1, Finset.insert_nonempty _ _⟩
      show extend (edgePoint U) l _ (P.bare.incl₁ (edgePoint T a)) = m.label φ R ℓ a
      rw [← hedge a b rfl]
      erw [(injective_edgePoint U).extend_apply, H]
      exact (hℓ a).symm
    · have := H ⟨b.1, b.2.1, b.2.2.1, hT3 _ _ _⟩
      change extend (trianglePoint U) s _
        (P.bare.incl₁ (trianglePoint T ⟨b.1, b.2.1, b.2.2.1, hT3 _ _ _⟩)) =
          sta b.1.1 b.1.2.1 b.1.2.2 at this
      erw [← htri ⟨b.1, b.2.1, b.2.2.1, hT3 _ _ _⟩ b rfl,
        (injective_trianglePoint U).extend_apply] at this
      exact this
    · let b : U.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
        ⟨a.1, a.2.1, a.2.2.1, Finset.insert_nonempty _ _⟩
      show extend (trianglePoint U) s _ (P.bare.incl₁ (trianglePoint T a)) =
        sta a.1.1 a.1.2.1 a.1.2.2
      rw [← htri a b rfl]
      erw [(injective_trianglePoint U).extend_apply, H]
  refine (systemSumWith_oneCell e hB pos (holonomyDegree φ D.cob.charMap Λ) R.gp R.gn
    R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) _ l₀ s₀ hl (fun f => Finset.mem_range.2
      (hsta _ _ _ f.2.1 f.2.2.1)) fun l s => by convert hΦ l s <;> rfl).trans_ne ?_
  refine mul_ne_zero (pow_ne_zero 4 (inv_ne_zero hD))
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => weight_ne_zero R hγ _) ?_)
  -- the weight of the tetrahedron
  let σ₀ := topSimplex e
  have hcell : σ₀.toSingular = (oneCell e hB pos).cell (0 : Fin 1) :=
    ContinuousMap.ext fun y => congrArg e (stdSimplex.ext (funext fun v => by
      have h := σ₀.map_apply_vertex y v
      rwa [vertex_topSimplex] at h))
  let σ : Fin (oneCell e hB pos).card ≃ U.Simplex 3 :=
    { toFun := fun _ => σ₀
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun t => Subsingleton.elim (α := Fin 1) _ t
      right_inv := fun s => Subtype.ext
        (Finset.eq_univ_of_card s.1 (s.2.2.trans (Fintype.card_fin 4).symm)).symm }
  have hσ : ∀ t, (σ t).toSingular = (oneCell e hB pos).cell t := fun t => by
    obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hcell
  have hE : ∀ a b : Fin 4, a < b →
      extend (edgePoint U) l₀ (fun _ => Classical.arbitrary R.Label)
        ((oneCell e hB pos).edgeCentre (0 : Fin 1) a b) = lab a b := fun a b hab => by
    refine (congrArg (extend (edgePoint U) l₀ _) (edgePoint_eq_edgeCentre hσ
      (e := ⟨(a, b), hab, Finset.insert_nonempty _ _⟩) (t := (0 : Fin 1)) (a := a) (b := b)
      ?_).symm).trans ((injective_edgePoint U).extend_apply _ _ _)
    exact Prod.ext (vertex_topSimplex e a).symm (vertex_topSimplex e b).symm
  have hF : ∀ j : Fin 4,
      extend (trianglePoint U) s₀ (fun _ => Classical.arbitrary ℕ)
        ((oneCell e hB pos).faceCentre (0 : Fin 1) j) =
          sta (j.succAbove 0) (j.succAbove 1) (j.succAbove 2) := fun j => by
    refine (congrArg (extend (trianglePoint U) s₀ _) (trianglePoint_eq_faceCentre hσ
      (f := ⟨(j.succAbove 0, j.succAbove 1, j.succAbove 2),
        Fin.strictMono_succAbove j (by decide), Fin.strictMono_succAbove j (by decide),
        Finset.insert_nonempty _ _⟩) (t := (0 : Fin 1)) (j := j) ?_).symm).trans
      ((injective_trianglePoint U).extend_apply _ _ _)
    exact Prod.ext (vertex_topSimplex e _).symm
      (Prod.ext (vertex_topSimplex e _).symm (vertex_topSimplex e _).symm)
  unfold DefectTQFT.SurgeryHQFT.cellWeight
  rw [hE 0 1 (by decide), hE 0 2 (by decide), hE 1 2 (by decide), hE 2 3 (by decide),
    hE 1 3 (by decide), hE 0 3 (by decide), hF 0, hF 1, hF 2, hF 3]
  exact hne

/-- **Every X-sphere is the surface of a filling by the ball with an exterior system whose vector
is not zero.** -/
theorem exists_sphereExterior [Nonempty R.Label] (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {rim : ∀ P : Filling S φ, GraphRim P R}
    (hrim : IsNaturalRim rim) (hX : IsEilenbergMacLaneOneB G X) (M : XManifold.{0} X x 2)
    (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface 0).carrier)
    (he : M.orientation.IsPreserving
      (SphereCobordism.ofOrientation (Model.surface 0).orientation) e)
    {p : M.M} (hp : p ∈ M.basepoints) (hM : M.basepoints = {p}) :
    ∃ (P : Filling S φ) (_ : P.surface.XHomeomorph M) (E : ExteriorSystem (rim P)),
      IsEmpty E.exterior.cob.xBase₀.M ∧ ∃ c, E.vector c ≠ 0 := by
  have : PathConnectedSpace X := hX.1
  obtain ⟨P, hP, h0, ⟨f⟩⟩ := exists_sphereFilling S φ hX M e he hp hM
  obtain ⟨d⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      P.bare.base₁.M) := by
    rw [hP]
    exact nonempty_diffeomorph_sphere_surface
  obtain ⟨h, hh⟩ : ∃ h : P.bare.W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w, w ∈ range P.bare.incl₁ ↔ ‖(h w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [hP]
    exact exists_homeomorph_bordism_closedBall
  obtain ⟨E, hE, hv⟩ := exists_ballExterior hγ hD hrim P h0 h hh d
  exact ⟨P, f, E, hE, hv⟩

end FurtherProofs.HQFTComparison

end
