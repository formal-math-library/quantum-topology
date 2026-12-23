/-
Tests of null Y-graphs and of the finite type invariants which they define.
-/
import Canon.Clasper.NullMove.Sanity
import Canon.Knot.NullType
import Canon.Knot.NullType.Witnesses.Colouring
import Canon.Knot.NullType.Witnesses.Union
import Canon.Knot.NullType.Witnesses.YGraphs
import Canon.Lemmas.Clasper.ModelEmbedding
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.StatementNotions.NullType.TwistedNull
import Canon.FurtherNotions.LoopFiniteType

/-!
# Tests of null Y-graphs and of their finite type invariants

* In the 3-sphere the flat Y-graph is null for a distant circle, and not for a circle through the
  hole of one of its leaves.  A null clasper with two nodes is no null Y-graph.
* In the 3-sphere a Y-graph is null exactly when its leaves have linking number zero with the knot.
* The notion of the source: a function of pairs has null-type `N` exactly when its linear extension
  vanishes on the step `N + 1` of the filtration spanned by the alternating sums.
* For the pairs of the source the function then vanishes on the alternating sums of all null
  claspers, whatever their shape: it is the notion `StatementNotions.IsNullType`.  Null-type `N`
  implies null-type `N + 1`.
* A constant function has every null-type; sums and homomorphic images of invariants of null-type
  `N` have null-type `N`.
* An invariant has null-type `0` exactly when no surgery on a null Y-graph changes it.  For the
  pairs of the source it has every other null-type too, and its product with an invariant of
  null-type `N` has null-type `N`.
* Whether a knot of the 3-sphere can be coloured with three colours is an invariant of null-type
  `0`; it tells the trefoil from the unknot.  Colourings of the 3-manifold have null-type `0` too.
* Whether the manifold is simply connected is not of null-type `0` for the pairs of the source, the
  knots in integral homology 3-spheres.
-/

noncomputable section

namespace FurtherNotions

namespace LoopFiniteTypeSanity

open scoped Manifold ContDiff
open Metric StatementNotions

/-! ### Null Y-graphs -/

/-- Example. The flat Y-graph beside a distant circle of the 3-sphere is a null Y-graph for it. -/
theorem isNullYGraph_farY : IsNullYGraph Clasper.farKnot.toSphere Clasper.farY := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, Clasper.NullMoveSanity.isNullClasper_farY⟩
  rw [Clasper.farY, Clasper.nullY, Clasper.GraphClasper.carrier_map]
  exact Clasper.isConnected_flatY_carrier.image _
    Clasper.contMDiff_modelToSphere.continuous.continuousOn

/-- Non-example. The flat Y-graph is not null for a circle through the hole of one of its leaves. -/
theorem not_isNullYGraph_threadY :
    Clasper.threadY.IsYGraph ∧ ¬ IsNullYGraph Clasper.threadKnot.toSphere Clasper.threadY := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, fun h => Clasper.NullMoveSanity.not_isNullClasper_threadY h.2⟩
  rw [Clasper.threadY, Clasper.nullY, Clasper.GraphClasper.carrier_map]
  exact Clasper.isConnected_flatY_carrier.image _
    Clasper.contMDiff_modelToSphere.continuous.continuousOn

/-- Non-example. Off every knot which is not the whole 3-manifold there is a null clasper with two
nodes; it is no null Y-graph. -/
theorem exists_isNullClasper_not_isNullYGraph {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (x : M) (hx : x ∉ K.carrier) :
    ∃ G : Clasper.GraphClasper o K.carrier, G.IsNullClasper K ∧ ¬ IsNullYGraph K G := by
  let O : TopologicalSpace.Opens M := ⟨K.carrierᶜ, K.isClosed_carrier.isOpen_compl⟩
  obtain ⟨j₀, hj₀, hinj₀, hor₀, -⟩ := Clasper.exists_modelEmbedding (o.restrictOpens O) ⟨x, hx⟩
  have hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q => (j₀ q : M) := contMDiff_subtype_val.comp hj₀
  have hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o fun q => (j₀ q : M) := fun q =>
    Manifold.Orientation.PreservesAt.comp (o.restrictOpens_preserves O (j₀ q)) (hor₀ q)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hj₀.mdifferentiableAt (by simp))
  obtain ⟨h₁, h₂, -⟩ := Clasper.NullMoveSanity.isNullClasper_map_hTree hj
    (Subtype.val_injective.comp hinj₀) hor
    (fun q => by rw [ModelWithCorners.interior_eq_univ]; exact Set.mem_univ _) fun q => (j₀ q).2
  exact ⟨_, h₁, fun h => absurd (h₂.symm.trans h.1.1) (by decide)⟩

/-- Property (the case of the 3-sphere). A Y-graph of the 3-sphere is null exactly when each of its
leaves has linking number zero with the knot. -/
theorem isNullYGraph_sphere_iff
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : Clasper.GraphClasper (Manifold.sphereOrientation 3) K.carrier) (hG : G.IsYGraph) :
    IsNullYGraph K G ↔ ∀ ends twist χ,
      Clasper.IsAtlas (Manifold.sphereOrientation 3) K.carrier G.leaf G.diskLeaf G.node G.edge ends
        twist χ →
      ∀ (l : Fin G.numLeaves) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, L 0 t = K 0 t) →
        (∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) →
        L.sphereLinkingNumber 0 1 = 0 := by
  have h0 : 0 < G.numNodes := by rw [hG.1]; exact Nat.one_pos
  refine ⟨fun h => ((Clasper.NullMoveSanity.isNullClasper_sphere_iff G).1 h.2).2.2, fun h =>
    ⟨hG, (Clasper.NullMoveSanity.isNullClasper_sphere_iff G).2 ⟨?_, h0, h⟩⟩⟩
  exact (Clasper.GraphClasper.isAllowable_iff_of_isConnected hG.2.2.2).2 ⟨hG.2.2.1, h0⟩

variable {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
  [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
  {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1} {N : ℕ}
  {f g : ι → V}

/-! ### The filtration of the source -/

/-- The step `n` of the filtration of the free module on the pairs: the span of the alternating
sums of `n` disjoint null Y-graphs. -/
def nullFiltration (R : Type*) [CommRing R] (o : ∀ x, Manifold.Orientation (𝓡 3) (M x))
    (K : ∀ x, Knot.Link (𝓡 3) (M x) 1) (n : ℕ) : Submodule R (ι →₀ R) :=
  Submodule.span R {s | ∃ (x : ι) (G : Fin n → Clasper.GraphClasper (o x) (K x).carrier)
    (y : Finset (Fin n) → ι), (∀ i, IsNullYGraph (K x) (G i)) ∧
      Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) ∧
      (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) ∧
      s = ∑ I : Finset (Fin n), (-1 : R) ^ I.card • Finsupp.single (y I) 1}

/-- **The definition of the source.**  A function of pairs with values in a module is a finite type
invariant of null-type `N` exactly when its linear extension vanishes on the step `N + 1` of the
filtration. -/
theorem isLoopFiniteType_iff_nullFiltration {R : Type*} [CommRing R] [Module R V] :
    IsLoopFiniteType o K N f ↔
      nullFiltration R o K (N + 1) ≤ LinearMap.ker (Finsupp.linearCombination R f) := by
  rw [nullFiltration, Submodule.span_le]
  have key : ∀ y : Finset (Fin (N + 1)) → ι,
      Finsupp.linearCombination R f
          (∑ I : Finset (Fin (N + 1)), (-1 : R) ^ I.card • Finsupp.single (y I) 1) =
        ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) := by
    intro y
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
    rcases Nat.even_or_odd I.card with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]
  constructor
  · rintro h _ ⟨x, G, y, hG, hd, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, key]
    exact h x G y hG hd hy
  · intro h x G y hG hd hy
    rw [← key]
    exact LinearMap.mem_ker.1 (h ⟨x, G, y, hG, hd, hy, rfl⟩)

/-- The pairs of the source: the knots in the integral homology 3-spheres. -/
abbrev SpherePair : Type 1 :=
  Σ M : {M : BordismB.ClosedOrientedManifold 3 //
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}, Knot.Link (𝓡 3) M.1.carrier 1

/-- For the pairs of the source, a rational function has null-type `n` exactly when its linear
extension vanishes on the step `n + 1` of the filtration. -/
theorem isLoopFiniteType_spherePair_iff (f : SpherePair → ℚ) (n : ℕ) :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) n f ↔
      ∀ s ∈ nullFiltration ℚ (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) (n + 1),
        Finsupp.linearCombination ℚ f s = 0 :=
  isLoopFiniteType_iff_nullFiltration

/-- **Null claspers of any shape.**  For the pairs of the first source the notion agrees with its
own, which takes all null claspers, those with a node in each component: `f` vanishes on the
alternating sums of `N + 1` disjoint ones. -/
theorem isLoopFiniteType_iff_forall_isNullClasper {f : SpherePair → V} :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f ↔
      ∀ (x : SpherePair) (G : Fin (N + 1) → Clasper.GraphClasper x.1.1.orientation x.2.carrier)
        (y : Finset (Fin (N + 1)) → SpherePair), (∀ i, (G i).IsNullClasper x.2) →
        Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
        (∀ I, Clasper.IsNullSurgeryResult x.2 G I (y I).1.1.orientation (y I).2) →
        ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) = 0 :=
  ⟨fun hf x _ _ hG hd hy => NullType.sum_eq_zero_of_isNullClasper hf x.1.2 hG hd hy,
    fun hf x G y hG hd hy => hf x G y (fun i => (hG i).2) hd hy⟩

/-- **Agreement with the other notion of null-type.**  For the pairs of the source, null Y-graphs
give the same invariants as all null claspers. -/
theorem isLoopFiniteType_iff_isNullType {f : SpherePair → V} :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f ↔
      IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f :=
  isLoopFiniteType_iff_forall_isNullClasper

/-- Property. For the pairs of the source, an invariant of null-type `N` has null-type `N + 1`. -/
theorem isLoopFiniteType_succ {f : SpherePair → V}
    (hf : IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f) :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) (N + 1) f :=
  NullType.vanishesOnYGraphs_succ hf

/-! ### First properties -/

/-- Example. A constant function has every null-type. -/
theorem isLoopFiniteType_const (v : V) : IsLoopFiniteType o K N fun _ => v := by
  intro x G y _ _ _
  rw [← Finset.sum_smul, Finset.sum_neg_one_pow_card_fin ℤ N.succ_pos, zero_smul]

/-- Property. The sum of two invariants of null-type `N` has null-type `N`. -/
theorem isLoopFiniteType_add (hf : IsLoopFiniteType o K N f) (hg : IsLoopFiniteType o K N g) :
    IsLoopFiniteType o K N fun x => f x + g x := by
  intro x G y h₁ h₂ h₃
  simp only [smul_add, Finset.sum_add_distrib, hf x G y h₁ h₂ h₃, hg x G y h₁ h₂ h₃, add_zero]

/-- Property. The image of an invariant of null-type `N` under a homomorphism has null-type `N`. -/
theorem isLoopFiniteType_comp {W : Type*} [AddCommGroup W] (φ : V →+ W)
    (hf : IsLoopFiniteType o K N f) : IsLoopFiniteType o K N fun x => φ (f x) := by
  intro x G y h₁ h₂ h₃
  have h := congrArg φ (hf x G y h₁ h₂ h₃)
  rw [map_sum, map_zero] at h
  simpa only [map_zsmul] using h

/-- The alternating sum over the subsets of one clasper is a difference. -/
theorem sum_finset_fin_one_eq (y : Finset (Fin 1) → ι) :
    ∑ I : Finset (Fin 1), (-1 : ℤ) ^ I.card • f (y I) = f (y ∅) - f (y Finset.univ) := by
  rw [Finset.sum_finset_fin_one, Finset.univ_unique]
  simp [sub_eq_add_neg]

/-- Property. An invariant has null-type `0` exactly when no null Y-graph changes it: surgery on no
clasper and surgery on a null Y-graph give pairs with the same value. -/
theorem isLoopFiniteType_zero_iff :
    IsLoopFiniteType o K 0 f ↔ ∀ (x : ι) (G : Clasper.GraphClasper (o x) (K x).carrier) (y z : ι),
      G.IsYGraph → G.IsNullClasper (K x) →
      Clasper.IsNullSurgeryResult (K x) (fun _ : Fin 1 => G) ∅ (o y) (K y) →
      Clasper.IsNullSurgeryResult (K x) (fun _ : Fin 1 => G) Finset.univ (o z) (K z) →
      f z = f y := by
  have h01 : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  constructor
  · intro h x G y z hG hG' hy hz
    have h1 := h x (fun _ => G) (fun I => if I = ∅ then y else z) (fun _ => ⟨hG, hG'⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun I => by
        rcases Finset.eq_empty_or_nonempty I with rfl | ⟨i, hi⟩
        · exact hy
        · have : I = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
            rwa [Subsingleton.elim j i]
          subst this
          exact hz
    rw [sum_finset_fin_one_eq] at h1
    exact (sub_eq_zero.1 h1).symm
  · intro h x G y hG _ hy
    rw [sum_finset_fin_one_eq, sub_eq_zero]
    obtain ⟨g, rfl⟩ : ∃ g, G = fun _ => g := ⟨G 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    exact (h x g _ _ (hG 0).1 (hG 0).2 (hy ∅) (hy Finset.univ)).symm

/-- For the pairs of the source, an invariant of null-type `0` takes one value on all pairs which
arise from one pair by surgery on some of a family of disjoint null claspers. -/
theorem eq_of_isLoopFiniteType_zero {f : SpherePair → V}
    (hf : IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) 0 f)
    {x : SpherePair} {n : ℕ} {G : Fin n → Clasper.GraphClasper x.1.1.orientation x.2.carrier}
    {y : Finset (Fin n) → SpherePair} (hG : ∀ i, (G i).IsNullClasper x.2)
    (hy : ∀ I, Clasper.IsNullSurgeryResult x.2 G I (y I).1.1.orientation (y I).2)
    (I : Finset (Fin n)) : f (y I) = f (y ∅) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rfl
  · obtain ⟨C, hC, h⟩ := NullType.exists_union hG hI (hy I)
    have h01 : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have h1 := isLoopFiniteType_iff_forall_isNullClasper.1 hf x (fun _ => C)
      (fun J => if J = ∅ then y ∅ else y I) (fun _ => hC)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun J => by
        rcases Finset.eq_empty_or_nonempty J with rfl | ⟨i, hi⟩
        · exact NullType.isNullSurgeryResult_empty_congr (hy ∅) _
        · have : J = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
            rwa [Subsingleton.elim j i]
          subst this
          exact h
    rw [sum_finset_fin_one_eq] at h1
    exact (sub_eq_zero.1 h1).symm

/-- Property. For the pairs of the source, an invariant of null-type `0` has every null-type. -/
theorem isLoopFiniteType_of_isLoopFiniteType_zero {f : SpherePair → V}
    (hf : IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) 0 f) :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f := by
  intro x G y hG _ hy
  simp_rw [eq_of_isLoopFiniteType_zero hf (fun i => (hG i).2) hy]
  rw [← Finset.sum_smul, Finset.sum_neg_one_pow_card_fin ℤ N.succ_pos, zero_smul]

/-- Property. For the pairs of the source, the product of an invariant of null-type `0` and one of
null-type `N` has null-type `N`. -/
theorem isLoopFiniteType_smul {R : Type*} [Ring R] [Module R V] {c : SpherePair → R}
    {f : SpherePair → V}
    (hc : IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) 0 c)
    (hf : IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f) :
    IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N
      fun x => c x • f x := by
  intro x G y hG hd hy
  simp_rw [eq_of_isLoopFiniteType_zero hc (fun i => (hG i).2) hy, smul_comm _ (c (y ∅)),
    ← Finset.smul_sum, hf x G y hG hd hy, smul_zero]

/-! ### Colourings of knots -/

open NullType Equiv

open Classical in
/-- The invariant of the knots of the 3-sphere with the value `1` on those that can be coloured with
three colours, that is, whose group has a homomorphism to the permutations of three letters with
non-commutative image, and `0` on the others. -/
def tricolouring (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℤ :=
  if IsColourable (Perm (Fin 3)) K.complement then 1 else 0

/-- The trefoil knot, a torus knot. -/
def trefoil : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.torusKnot 2 3 (by decide)

/-- Value. The trefoil knot can be coloured with three colours. -/
theorem tricolouring_trefoil : tricolouring trefoil = 1 := by
  rw [trefoil]
  have := Knot.pathConnectedSpace_complement_torusKnot 2 3 (by decide)
  obtain ⟨x⟩ : Nonempty (Knot.torusKnot 2 3 (by decide)).complement := inferInstance
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot 2 3 (by decide) x
  obtain ⟨φ, hφ⟩ := (PresentedGroup.zpowRelatorHomEquiv 2 3 (Perm (Fin 3))).surjective
    ⟨(swap 0 1, finRotate 3), by decide⟩
  have h0 : φ (PresentedGroup.of 0) = swap 0 1 := congrArg (fun g => g.1.1) hφ
  have h1 : φ (PresentedGroup.of 1) = finRotate 3 := congrArg (fun g => g.1.2) hφ
  refine if_pos ⟨x, φ.comp e.toMonoidHom, e.symm (PresentedGroup.of 0),
    e.symm (PresentedGroup.of 1), ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, h0, h1]
  decide

/-- Value. The unknot, whose group is commutative, cannot. -/
theorem tricolouring_unknot : tricolouring Knot.unknot.toSphere = 0 :=
  if_neg fun ⟨x, φ, g, g', h⟩ => h (by
    rw [← map_mul, ← map_mul]
    exact congrArg φ (Knot.unknotGroup_mul_comm x g g'))

/-- Example. The colouring invariant of the knots of the 3-sphere has null-type `0`.  It tells the
trefoil from the unknot. -/
theorem isLoopFiniteType_tricolouring :
    IsLoopFiniteType (fun _ => Manifold.sphereOrientation 3) (fun K => K) 0 tricolouring ∧
      tricolouring trefoil = 1 ∧ tricolouring Knot.unknot.toSphere = 0 := by
  refine ⟨isLoopFiniteType_zero_iff.2 fun K C K₀ K₁ _ hC h₀ h₁ => ?_, tricolouring_trefoil,
    tricolouring_unknot⟩
  classical exact if_congr (isColourable_complement_iff hC h₀ h₁ alternatingGroup_three_mul_comm
    quotient_alternatingGroup_three_mul_comm) rfl rfl

/-! ### Invariants of the manifold -/

open Classical in
/-- Example. Whether the 3-manifold itself can be coloured with three colours is an invariant of
null-type `0`, for every family of knots in connected 3-manifolds. -/
theorem isLoopFiniteType_colouring {M : ι → Type} [∀ x, TopologicalSpace (M x)]
    [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
    [∀ x, T2Space (M x)] [∀ x, PathConnectedSpace (M x)]
    {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1} :
    IsLoopFiniteType o K 0 fun x => if IsColourable (Perm (Fin 3)) (M x) then (1 : ℤ) else 0 := by
  refine isLoopFiniteType_zero_iff.2 fun x C y z _ hC hy hz => ?_
  obtain ⟨φ, -⟩ := exists_homeomorph_of_isNullSurgeryResult_empty hy
  exact if_congr ((isColourable_iff_of_isNullClasper hC hz alternatingGroup_three_mul_comm
    quotient_alternatingGroup_three_mul_comm).symm.trans
      ⟨fun h => h.of_homeomorph φ, fun h => h.of_homeomorph φ.symm⟩) rfl rfl

open Classical in
/-- Non-example. Whether the manifold is simply connected is not an invariant of null-type `0` of
the pairs of the source. -/
theorem not_isLoopFiniteType_simplyConnected :
    ¬ IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) 0
      fun x => if SimplyConnectedSpace x.1.1.carrier then (1 : ℤ) else 0 := by
  intro h
  obtain ⟨N, K', hs, hN, hN'⟩ := exists_isNullSurgeryResult_twistedFarY
  let x : SpherePair := ⟨⟨{ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                            orientation := Manifold.sphereOrientation 3 },
    HomologySphere.isIntegralHomologySphere_unitSphere⟩, Clasper.farKnot.toSphere⟩
  have h1 := isLoopFiniteType_zero_iff.1 h x twistedFarY x ⟨⟨N, hN⟩, K'⟩ isYGraph_twistedFarY
    isNullClasper_twistedFarY (isNullSurgeryResult_empty _) hs
  have h2 : SimplyConnectedSpace x.1.1.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rw [if_pos h2, if_neg hN'] at h1
  exact zero_ne_one h1

end LoopFiniteTypeSanity

end FurtherNotions

end
