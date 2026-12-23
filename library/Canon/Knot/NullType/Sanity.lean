/-
Tests of finite type invariants of null-type.
-/
import Canon.Knot.NullType
import Canon.Knot.NullType.Witnesses.Colouring
import Canon.Knot.NullType.Witnesses.Union
import Canon.Knot.NullType.Witnesses.YGraphs
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.StatementNotions.NullType.TwistedNull

/-!
# Tests of finite type invariants of null-type

* The notion of the source: a function of pairs has null-type `N` exactly when its linear extension
  vanishes on the step `N + 1` of the filtration spanned by the alternating sums.
* For the pairs of the source it suffices that the function vanishes on the alternating sums of null
  Y-graphs, and null-type `N` implies null-type `N + 1`.
* Claspers without nodes, which give the I-moves, do not count.
* A constant function has every null-type; sums and homomorphic images of invariants of null-type
  `N` have null-type `N`.
* An invariant has null-type `0` exactly when no surgery on a null clasper changes it.  It has every
  other null-type too, and its product with an invariant of null-type `N` has null-type `N`.
* Whether a knot of the 3-sphere can be coloured with three colours is an invariant of null-type
  `0`; it tells the trefoil from the unknot.  Colourings of the 3-manifold have null-type `0` too.
* Whether the manifold is simply connected is not of null-type `0` for the pairs of the source, the
  knots in integral homology 3-spheres.
-/

noncomputable section

namespace StatementNotions

namespace NullTypeSanity

open scoped Manifold ContDiff

variable {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
  [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
  {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1} {N : ℕ}
  {f g : ι → V}

/-! ### The filtration of the source -/

/-- The step `n` of the filtration of the free module on the pairs: the span of the alternating
sums of `n` disjoint null claspers. -/
def nullFiltration (R : Type*) [CommRing R] (o : ∀ x, Manifold.Orientation (𝓡 3) (M x))
    (K : ∀ x, Knot.Link (𝓡 3) (M x) 1) (n : ℕ) : Submodule R (ι →₀ R) :=
  Submodule.span R {s | ∃ (x : ι) (G : Fin n → Clasper.GraphClasper (o x) (K x).carrier)
    (y : Finset (Fin n) → ι), (∀ i, (G i).IsNullClasper (K x)) ∧
      Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) ∧
      (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) ∧
      s = ∑ I : Finset (Fin n), (-1 : R) ^ I.card • Finsupp.single (y I) 1}

/-- **The definition of the source.**  A function of pairs with values in a module is a finite type
invariant of null-type `N` exactly when its linear extension vanishes on the step `N + 1` of the
filtration. -/
theorem isNullType_iff_nullFiltration {R : Type*} [CommRing R] [Module R V] :
    IsNullType o K N f ↔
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
theorem isNullType_spherePair_iff (f : SpherePair → ℚ) (n : ℕ) :
    IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) n f ↔
      ∀ s ∈ nullFiltration ℚ (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) (n + 1),
        Finsupp.linearCombination ℚ f s = 0 :=
  isNullType_iff_nullFiltration

/-- The notion of the second source, which takes null Y-graphs alone: `f` vanishes on the
alternating sums of `N + 1` disjoint ones. -/
def IsYNullType (N : ℕ) (f : SpherePair → V) : Prop :=
  ∀ (x : SpherePair) (G : Fin (N + 1) → Clasper.GraphClasper x.1.1.orientation x.2.carrier)
    (y : Finset (Fin (N + 1)) → SpherePair),
    (∀ i, (G i).IsYGraph ∧ (G i).IsNullClasper x.2) →
    Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
    (∀ I, Clasper.IsNullSurgeryResult x.2 G I (y I).1.1.orientation (y I).2) →
    ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) = 0

/-- **Y-graphs suffice.**  For the pairs of the source the notion agrees with the one of the second
source, which takes null Y-graphs alone. -/
theorem isNullType_iff_isYNullType {f : SpherePair → V} :
    IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f ↔ IsYNullType N f :=
  ⟨fun hf x G y hG hd hy => hf x G y (fun i => (hG i).2) hd hy,
    fun hf x _ _ hG hd hy => NullType.sum_eq_zero_of_isNullClasper hf x.1.2 hG hd hy⟩

/-- **I-moves are excluded.**  Only claspers with a node in each component count, so that an
invariant of null-type `N` may change under surgery on two null-homologous leaves joined by an
edge. -/
theorem isNullType_iff_node_in_component :
    IsNullType o K N f ↔ ∀ (x : ι) (G : Fin (N + 1) → Clasper.GraphClasper (o x) (K x).carrier)
      (y : Finset (Fin (N + 1)) → ι),
      (∀ i, (G i).IsNullClasper (K x) ∧ 0 < (G i).numNodes ∧
        ∀ p ∈ (G i).carrier, ∃ v, (G i).node v ⊆ connectedComponentIn (G i).carrier p) →
      Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) →
      (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) →
      ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) = 0 :=
  forall₃_congr fun _ _ _ => imp_congr_left <| forall_congr' fun _ =>
    ⟨fun h => ⟨h, h.2.1, h.1.2⟩, And.left⟩

/-- Property. For the pairs of the source, an invariant of null-type `N` has null-type `N + 1`. -/
theorem isNullType_succ {f : SpherePair → V}
    (hf : IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f) :
    IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) (N + 1) f :=
  isNullType_iff_isYNullType.2 (NullType.vanishesOnYGraphs_succ (isNullType_iff_isYNullType.1 hf))

/-! ### First properties -/

/-- Example. A constant function has every null-type. -/
theorem isNullType_const (v : V) : IsNullType o K N fun _ => v := by
  intro x G y _ _ _
  rw [← Finset.sum_smul, Finset.sum_neg_one_pow_card_fin ℤ N.succ_pos, zero_smul]

/-- Property. The sum of two invariants of null-type `N` has null-type `N`. -/
theorem isNullType_add (hf : IsNullType o K N f) (hg : IsNullType o K N g) :
    IsNullType o K N fun x => f x + g x := by
  intro x G y h₁ h₂ h₃
  simp only [smul_add, Finset.sum_add_distrib, hf x G y h₁ h₂ h₃, hg x G y h₁ h₂ h₃, add_zero]

/-- Property. The image of an invariant of null-type `N` under a homomorphism has null-type `N`. -/
theorem isNullType_comp {W : Type*} [AddCommGroup W] (φ : V →+ W) (hf : IsNullType o K N f) :
    IsNullType o K N fun x => φ (f x) := by
  intro x G y h₁ h₂ h₃
  have h := congrArg φ (hf x G y h₁ h₂ h₃)
  rw [map_sum, map_zero] at h
  simpa only [map_zsmul] using h

/-- Property. An invariant has null-type `0` exactly when no null clasper changes it: surgery on no
clasper and surgery on a null clasper give pairs with the same value. -/
theorem isNullType_zero_iff :
    IsNullType o K 0 f ↔ ∀ (x : ι) (G : Clasper.GraphClasper (o x) (K x).carrier) (y z : ι),
      G.IsNullClasper (K x) →
      Clasper.IsNullSurgeryResult (K x) (fun _ : Fin 1 => G) ∅ (o y) (K y) →
      Clasper.IsNullSurgeryResult (K x) (fun _ : Fin 1 => G) Finset.univ (o z) (K z) →
      f z = f y := by
  have key : ∀ y : Finset (Fin 1) → ι, ∑ I : Finset (Fin 1), (-1 : ℤ) ^ I.card • f (y I) =
      f (y ∅) - f (y Finset.univ) := by
    intro y
    rw [Finset.sum_finset_fin_one, Finset.univ_unique]
    simp [sub_eq_add_neg]
  have h01 : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  constructor
  · intro h x G y z hG hy hz
    have h1 := h x (fun _ => G) (fun I => if I = ∅ then y else z) (fun _ => hG)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun I => by
        rcases Finset.eq_empty_or_nonempty I with rfl | ⟨i, hi⟩
        · exact hy
        · have : I = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
            rwa [Subsingleton.elim j i]
          subst this
          exact hz
    rw [key] at h1
    exact (sub_eq_zero.1 h1).symm
  · intro h x G y hG _ hy
    rw [key, sub_eq_zero]
    obtain ⟨g, rfl⟩ : ∃ g, G = fun _ => g := ⟨G 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    exact (h x g _ _ (hG 0) (hy ∅) (hy Finset.univ)).symm

/-- An invariant of null-type `0` takes one value on all pairs which arise from one pair by surgery
on some of a family of disjoint null claspers. -/
theorem eq_of_isNullType_zero [∀ x, T2Space (M x)] (hf : IsNullType o K 0 f) {x : ι} {n : ℕ}
    {G : Fin n → Clasper.GraphClasper (o x) (K x).carrier} {y : Finset (Fin n) → ι}
    (hG : ∀ i, (G i).IsNullClasper (K x))
    (hy : ∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) (I : Finset (Fin n)) :
    f (y I) = f (y ∅) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rfl
  · obtain ⟨C, hC, h⟩ := NullType.exists_union hG hI (hy I)
    exact isNullType_zero_iff.1 hf x C _ _ hC (NullType.isNullSurgeryResult_empty_congr (hy ∅) _) h

/-- Property. An invariant of null-type `0` has every null-type. -/
theorem isNullType_of_isNullType_zero [∀ x, T2Space (M x)] (hf : IsNullType o K 0 f) :
    IsNullType o K N f := by
  intro x G y hG _ hy
  simp_rw [eq_of_isNullType_zero hf hG hy]
  rw [← Finset.sum_smul, Finset.sum_neg_one_pow_card_fin ℤ N.succ_pos, zero_smul]

/-- Property. The product of an invariant of null-type `0` and one of null-type `N` has null-type
`N`. -/
theorem isNullType_smul {R : Type*} [Ring R] [Module R V] [∀ x, T2Space (M x)] {c : ι → R}
    (hc : IsNullType o K 0 c) (hf : IsNullType o K N f) : IsNullType o K N fun x => c x • f x := by
  intro x G y hG hd hy
  simp_rw [eq_of_isNullType_zero hc hG hy, smul_comm _ (c (y ∅)), ← Finset.smul_sum,
    hf x G y hG hd hy, smul_zero]

/-! ### Colourings of knots -/

open Metric NullType Equiv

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
theorem isNullType_tricolouring :
    IsNullType (fun _ => Manifold.sphereOrientation 3) (fun K => K) 0 tricolouring ∧
      tricolouring trefoil = 1 ∧ tricolouring Knot.unknot.toSphere = 0 := by
  refine ⟨isNullType_zero_iff.2 fun K C K₀ K₁ hC h₀ h₁ => ?_, tricolouring_trefoil,
    tricolouring_unknot⟩
  classical exact if_congr (isColourable_complement_iff hC h₀ h₁ alternatingGroup_three_mul_comm
    quotient_alternatingGroup_three_mul_comm) rfl rfl

/-! ### Invariants of the manifold -/

open Classical in
/-- Example. Whether the 3-manifold itself can be coloured with three colours is an invariant of
null-type `0`, for every family of knots in connected 3-manifolds. -/
theorem isNullType_colouring {M : ι → Type} [∀ x, TopologicalSpace (M x)]
    [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
    [∀ x, T2Space (M x)] [∀ x, PathConnectedSpace (M x)]
    {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1} :
    IsNullType o K 0 fun x => if IsColourable (Perm (Fin 3)) (M x) then (1 : ℤ) else 0 := by
  refine isNullType_zero_iff.2 fun x C y z hC hy hz => ?_
  obtain ⟨φ, -⟩ := exists_homeomorph_of_isNullSurgeryResult_empty hy
  exact if_congr ((isColourable_iff_of_isNullClasper hC hz alternatingGroup_three_mul_comm
    quotient_alternatingGroup_three_mul_comm).symm.trans
      ⟨fun h => h.of_homeomorph φ, fun h => h.of_homeomorph φ.symm⟩) rfl rfl

open Classical in
/-- Non-example. Whether the manifold is simply connected is not an invariant of null-type `0` of
the pairs of the source. -/
theorem not_isNullType_simplyConnected :
    ¬ IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) 0
      fun x => if SimplyConnectedSpace x.1.1.carrier then (1 : ℤ) else 0 := by
  intro h
  obtain ⟨N, K', hs, hN, hN'⟩ := exists_isNullSurgeryResult_twistedFarY
  let x : SpherePair := ⟨⟨{ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                            orientation := Manifold.sphereOrientation 3 },
    HomologySphere.isIntegralHomologySphere_unitSphere⟩, Clasper.farKnot.toSphere⟩
  have h1 := isNullType_zero_iff.1 h x twistedFarY x ⟨⟨N, hN⟩, K'⟩ isNullClasper_twistedFarY
    (isNullSurgeryResult_empty _) hs
  have h2 : SimplyConnectedSpace x.1.1.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rw [if_pos h2, if_neg hN'] at h1
  exact zero_ne_one h1

end NullTypeSanity

end StatementNotions

end
