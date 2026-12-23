/-
Tests for the punctured boundary of a marked surface.
-/
import Canon.Geometry.Manifold.PuncturedBoundary
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `ModelWithCorners.puncturedBoundary`

* With no marked point the punctured boundary is the boundary; marked points are removed and the
  other boundary points stay; no interior point lies on it.
* The annulus `S¹ × [0, 1]`, a compact oriented surface with boundary `S¹ × {0, 1}`: a point lies
  on the punctured boundary when its height is `0` or `1` and it is not marked.  With no marked
  point the punctured boundary has `N = 2` components, two circles; with one marked point on the
  bottom circle it has `N = 2` components, an open arc and a circle; with two marked points on
  the bottom circle it has `N = 3` components, two open arcs and a circle.
-/

namespace PuncturedBoundarySanity

open Set
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- With no marked point, `∂Ŝ = ∂S`. -/
theorem puncturedBoundary_empty : 𝓜.puncturedBoundary S ∅ = 𝓜.boundary S := by
  rw [ModelWithCorners.puncturedBoundary, Finset.coe_empty, sdiff_empty]

/-- The punctured boundary and the marked points on the boundary make up the boundary, and no
marked point lies on the punctured boundary. -/
theorem puncturedBoundary_union_marked (marked : Finset S) (h : (marked : Set S) ⊆ 𝓜.boundary S) :
    𝓜.puncturedBoundary S marked ∪ marked = 𝓜.boundary S ∧
      Disjoint (𝓜.puncturedBoundary S marked) marked :=
  ⟨sdiff_union_of_subset h, disjoint_sdiff_left⟩

/-- No interior point of `S` lies on the punctured boundary. -/
theorem disjoint_interior_puncturedBoundary (marked : Finset S) :
    Disjoint (𝓜.interior S) (𝓜.puncturedBoundary S marked) :=
  (ModelWithCorners.disjoint_interior_boundary (I := 𝓜) (M := S)).mono_right sdiff_subset

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The annulus `S¹ × [0, 1]`. -/
abbrev Annulus : Type := Circle × Icc (0 : ℝ) 1

/-- The boundary of the annulus is `S¹ × {0, 1}`. -/
theorem mem_boundary_annulus (p : Annulus) :
    p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary Annulus ↔ p.2 = ⊥ ∨ p.2 = ⊤ := by
  rw [boundary_product]
  change p.1 ∈ univ ∧ p.2 ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ↔ _
  simp only [mem_univ, true_and, mem_insert_iff, mem_singleton_iff]

/-- A point of the annulus lies on the punctured boundary when its height is `0` or `1` and it is
not marked. -/
theorem mem_puncturedBoundary_annulus (marked : Finset Annulus) (p : Annulus) :
    p ∈ ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked ↔
      (p.2 = ⊥ ∨ p.2 = ⊤) ∧ p ∉ marked := by
  rw [ModelWithCorners.puncturedBoundary, mem_sdiff, mem_boundary_annulus, Finset.mem_coe]

/-- A space which maps continuously onto `n` points with connected fibres has `n` connected
components. -/
theorem natCard_connectedComponents {X : Type*} [TopologicalSpace X] {n : ℕ} (f : X → Fin n)
    (hf : Continuous f) (hs : Function.Surjective f) (hc : ∀ i, IsPreconnected (f ⁻¹' {i})) :
    Nat.card (ConnectedComponents X) = n := by
  have hbij : Function.Bijective hf.connectedComponentsLift := by
    constructor
    · intro a b h
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      have h' : f x = f y := h
      exact ConnectedComponents.coe_eq_coe'.2 ((hc (f y)).subset_connectedComponent rfl h')
    · intro i
      obtain ⟨x, rfl⟩ := hs i
      exact ⟨x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

/-- The height of the bottom circle is not that of the top circle. -/
theorem bot_ne_top_Icc : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
  have := congrArg Subtype.val h
  change (0 : ℝ) = 1 at this
  exact zero_ne_one this

/-- The circle of the punctured boundary of the annulus on which a point lies: `0` for the bottom
circle and `1` for the top circle. -/
noncomputable def level (marked : Finset Annulus) :
    ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked → Fin 2 :=
  fun p => if p.1.2 = ⊥ then 0 else 1

theorem continuous_level (marked : Finset Annulus) : Continuous (level marked) := by
  have hcont : Continuous fun p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked =>
      (p.1.2 : ℝ) := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hmem (p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked) :
      p.1.2 = ⊥ ∨ p.1.2 = ⊤ := ((mem_puncturedBoundary_annulus marked p.1).1 p.2).1
  refine continuous_discrete_rng.2 fun b => ?_
  have h0 : level marked ⁻¹' {0} = {p | (p.1.2 : ℝ) < 1 / 2} := by
    ext p
    rcases hmem p with h | h
    · simp only [level, h, mem_preimage, mem_singleton_iff, if_true, mem_ofPred_eq, true_iff]
      change (0 : ℝ) < 1 / 2
      norm_num
    · simp only [level, h, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_false,
        mem_ofPred_eq, Fin.reduceEq, false_iff]
      change ¬ (1 : ℝ) < 1 / 2
      norm_num
  have h1 : level marked ⁻¹' {1} = {p | 1 / 2 < (p.1.2 : ℝ)} := by
    ext p
    rcases hmem p with h | h
    · simp only [level, h, mem_preimage, mem_singleton_iff, if_true, mem_ofPred_eq, Fin.reduceEq,
        false_iff]
      change ¬ 1 / 2 < (0 : ℝ)
      norm_num
    · simp only [level, h, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_false,
        mem_ofPred_eq, true_iff]
      change 1 / 2 < (1 : ℝ)
      norm_num
  fin_cases b
  · exact h0 ▸ isOpen_lt hcont continuous_const
  · exact h1 ▸ isOpen_lt continuous_const hcont

/-- The circle of the annulus at the height `t`, as a map into the punctured boundary, on the
points of the circle whose image is on it. -/
def circleAt (marked : Finset Annulus) (t : Icc (0 : ℝ) 1) (ht : t = ⊥ ∨ t = ⊤) :
    {z : Circle // (z, t) ∉ marked} → ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked :=
  fun z => ⟨(z.1, t), (mem_puncturedBoundary_annulus marked _).2 ⟨ht, z.2⟩⟩

theorem continuous_circleAt (marked : Finset Annulus) (t : Icc (0 : ℝ) 1) (ht : t = ⊥ ∨ t = ⊤) :
    Continuous (circleAt marked t ht) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem level_preimage_zero (marked : Finset Annulus) :
    level marked ⁻¹' {0} = range (circleAt marked ⊥ (Or.inl rfl)) := by
  ext p
  constructor
  · intro hp
    have h : p.1.2 = ⊥ := by
      by_contra h
      simp only [level, h, mem_preimage, mem_singleton_iff, if_false, Fin.reduceEq] at hp
    have hp2 := ((mem_puncturedBoundary_annulus marked p.1).1 p.2).2
    exact ⟨⟨p.1.1, by rw [← h]; exact hp2⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
  · rintro ⟨z, rfl⟩
    simp only [level, circleAt, mem_preimage, mem_singleton_iff, if_true]

theorem level_preimage_one (marked : Finset Annulus) :
    level marked ⁻¹' {1} = range (circleAt marked ⊤ (Or.inr rfl)) := by
  ext p
  constructor
  · intro hp
    have h : p.1.2 = ⊤ := by
      rcases ((mem_puncturedBoundary_annulus marked p.1).1 p.2).1 with h | h
      · simp only [level, h, mem_preimage, mem_singleton_iff, if_true, Fin.reduceEq] at hp
      · exact h
    have hp2 := ((mem_puncturedBoundary_annulus marked p.1).1 p.2).2
    exact ⟨⟨p.1.1, by rw [← h]; exact hp2⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
  · rintro ⟨z, rfl⟩
    simp only [level, circleAt, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_false]

/-- If the unmarked points of the bottom circle form a connected set, and those of the top circle
as well, then the punctured boundary of the annulus has two connected components. -/
theorem natCard_connectedComponents_of_connectedSpace (marked : Finset Annulus)
    [ConnectedSpace {z : Circle // (z, (⊥ : Icc (0 : ℝ) 1)) ∉ marked}]
    [ConnectedSpace {z : Circle // (z, (⊤ : Icc (0 : ℝ) 1)) ∉ marked}] :
    Nat.card (ConnectedComponents
      (((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked)) = 2 := by
  refine natCard_connectedComponents (level marked) (continuous_level marked) (fun i => ?_)
    fun i => ?_
  · fin_cases i
    · obtain ⟨z⟩ : Nonempty {z : Circle // (z, (⊥ : Icc (0 : ℝ) 1)) ∉ marked} := inferInstance
      have h : circleAt marked ⊥ (Or.inl rfl) z ∈ level marked ⁻¹' {0} :=
        level_preimage_zero marked ▸ mem_range_self z
      exact ⟨_, h⟩
    · obtain ⟨z⟩ : Nonempty {z : Circle // (z, (⊤ : Icc (0 : ℝ) 1)) ∉ marked} := inferInstance
      have h : circleAt marked ⊤ (Or.inr rfl) z ∈ level marked ⁻¹' {1} :=
        level_preimage_one marked ▸ mem_range_self z
      exact ⟨_, h⟩
  · fin_cases i
    · exact level_preimage_zero marked ▸ isPreconnected_range (continuous_circleAt _ _ _)
    · exact level_preimage_one marked ▸ isPreconnected_range (continuous_circleAt _ _ _)

/-- The unmarked points of a boundary circle on which no point is marked form a connected
set. -/
theorem connectedSpace_of_forall (marked : Finset Annulus) (t : Icc (0 : ℝ) 1)
    (h : ∀ z : Circle, (z, t) ∉ marked) : ConnectedSpace {z : Circle // (z, t) ∉ marked} :=
  Function.Surjective.connectedSpace
    (f := fun z : Circle => (⟨z, h z⟩ : {z : Circle // (z, t) ∉ marked}))
    (fun z => ⟨z.1, rfl⟩) (continuous_id.subtype_mk _)

/-- The punctured boundary of the annulus with no marked point has `N = 2` connected components,
the two boundary circles. -/
theorem natCard_connectedComponents_annulus :
    Nat.card (ConnectedComponents
      (((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus ∅)) = 2 := by
  have := connectedSpace_of_forall ∅ ⊥ fun z => Finset.notMem_empty _
  have := connectedSpace_of_forall ∅ ⊤ fun z => Finset.notMem_empty _
  exact natCard_connectedComponents_of_connectedSpace ∅

/-- The punctured boundary of the annulus with one marked point `(z₀, 0)` has `N = 2` connected
components: the bottom circle without `z₀`, an open arc, and the top circle. -/
theorem natCard_connectedComponents_annulus_singleton (z₀ : Circle) :
    Nat.card (ConnectedComponents
      (((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus {(z₀, ⊥)})) = 2 := by
  have : ConnectedSpace {z : Circle // (z, (⊥ : Icc (0 : ℝ) 1)) ∉ ({(z₀, ⊥)} : Finset Annulus)} := by
    have hc : ConnectedSpace ({z₀}ᶜ : Set Circle) :=
      isConnected_iff_connectedSpace.1 (Circle.isPathConnected_compl_singleton z₀).isConnected
    refine Function.Surjective.connectedSpace
      (f := fun z : ({z₀}ᶜ : Set Circle) => (⟨z.1, fun h => z.2
        (congrArg Prod.fst (Finset.mem_singleton.1 h))⟩ :
          {z : Circle // (z, (⊥ : Icc (0 : ℝ) 1)) ∉ ({(z₀, ⊥)} : Finset Annulus)}))
      (fun z => ⟨⟨z.1, fun h => z.2 (Finset.mem_singleton.2 (by rw [h]))⟩, rfl⟩)
      (continuous_subtype_val.subtype_mk _)
  have := connectedSpace_of_forall {(z₀, ⊥)} ⊤ fun z h =>
    bot_ne_top_Icc (congrArg Prod.snd (Finset.mem_singleton.1 h)).symm
  exact natCard_connectedComponents_of_connectedSpace {(z₀, ⊥)}

/-- The open arc of the circle from `x` to `y`. -/
def arc (x y : Circle) : Set Circle := (range (Circle.path y x))ᶜ

theorem isOpen_arc (x y : Circle) : IsOpen (arc x y) :=
  (isCompact_range (Circle.path y x).continuous).isClosed.isOpen_compl

theorem isPreconnected_arc {x y : Circle} (h : x ≠ y) : IsPreconnected (arc x y) := by
  rw [arc, Circle.compl_range_path h.symm]
  exact isPreconnected_Ioo.image _ (Circle.path x y).continuous.continuousOn

theorem notMem_arc_left (x y : Circle) : x ∉ arc x y :=
  fun h => h (Circle.path y x).target_mem_range

theorem notMem_arc_right (x y : Circle) : y ∉ arc x y :=
  fun h => h (Circle.path y x).source_mem_range

/-- A point of the circle other than `x` and `y` lies on exactly one of the two open arcs between
`x` and `y`. -/
theorem mem_arc_iff_notMem_arc {x y z : Circle} (h : x ≠ y) (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ arc x y ↔ z ∉ arc y x := by
  have hu : z ∈ range (Circle.path x y) ∪ range (Circle.path y x) :=
    Circle.range_path_union_range_path h ▸ mem_univ z
  have hi : z ∉ range (Circle.path x y) ∩ range (Circle.path y x) := by
    rw [Circle.range_path_inter_range_path h]
    simp only [mem_insert_iff, mem_singleton_iff, hx, hy, or_self, not_false_eq_true]
  simp only [arc, mem_compl_iff, not_not]
  constructor
  · intro h1
    exact hu.resolve_right h1
  · intro h1 h2
    exact hi ⟨h1, h2⟩

open scoped Classical in
/-- The piece of the punctured boundary of the annulus, with the marked points `(x, 0)` and
`(y, 0)`, on which a point lies: `0` and `1` for the two open arcs of the bottom circle between
`x` and `y`, and `2` for the top circle. -/
noncomputable def piece (x y : Circle) :
    ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus {((x, ⊥) : Annulus), (y, ⊥)} → Fin 3 :=
  fun p => if p.1.2 = ⊤ then 2 else if p.1.1 ∈ arc x y then 0 else 1

open scoped Classical in
/-- The punctured boundary of the annulus with two marked points `(x, 0)` and `(y, 0)` has
`N = 3` connected components: the two open arcs of the bottom circle between `x` and `y`, and
the top circle. -/
theorem natCard_connectedComponents_annulus_pair {x y : Circle} (h : x ≠ y) :
    Nat.card (ConnectedComponents
      (((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus {((x, ⊥) : Annulus), (y, ⊥)})) = 3 := by
  set marked : Finset Annulus := {(x, ⊥), (y, ⊥)} with hmarked
  have hmem (p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked) :
      p.1.2 = ⊥ ∨ p.1.2 = ⊤ := ((mem_puncturedBoundary_annulus marked p.1).1 p.2).1
  have hbot (z : Circle) : (z, (⊥ : Icc (0 : ℝ) 1)) ∉ marked ↔ z ≠ x ∧ z ≠ y := by
    simp only [hmarked, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true, not_or]
  have htop (z : Circle) : (z, (⊤ : Icc (0 : ℝ) 1)) ∉ marked := by
    simp only [hmarked, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      bot_ne_top_Icc.symm, and_false, or_self, not_false_eq_true]
  have hne (p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked) (hp : p.1.2 = ⊥) :
      p.1.1 ≠ x ∧ p.1.1 ≠ y :=
    (hbot p.1.1).1 (by rw [← hp]; exact ((mem_puncturedBoundary_annulus marked p.1).1 p.2).2)
  have hcont : Continuous fun p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked =>
      (p.1.2 : ℝ) := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hcont' : Continuous fun p : ((𝓡 1).prod (𝓡∂ 1)).puncturedBoundary Annulus marked =>
      p.1.1 := continuous_fst.comp continuous_subtype_val
  -- the three pieces
  have h2 : piece x y ⁻¹' {2} = level marked ⁻¹' {1} := by
    ext p
    rcases hmem p with hp | hp
    · simp only [piece, level, hp, bot_ne_top_Icc, mem_preimage, mem_singleton_iff, if_false,
        if_true]
      split_ifs <;> simp only [Fin.reduceEq]
    · simp only [piece, level, hp, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_true,
        if_false]
  have h0 : piece x y ⁻¹' {0} = level marked ⁻¹' {0} ∩ {p | p.1.1 ∈ arc x y} := by
    ext p
    rcases hmem p with hp | hp
    · simp only [piece, level, hp, bot_ne_top_Icc, mem_preimage, mem_singleton_iff, if_false,
        if_true, mem_inter_iff, true_and]
      split_ifs with h1
      · exact iff_of_true rfl h1
      · exact iff_of_false (by simp only [Fin.reduceEq, not_false_eq_true]) h1
    · simp only [piece, level, hp, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_true,
        if_false, mem_inter_iff, Fin.reduceEq, false_and]
  have h1 : piece x y ⁻¹' {1} = level marked ⁻¹' {0} ∩ {p | p.1.1 ∈ arc y x} := by
    ext p
    rcases hmem p with hp | hp
    · have := mem_arc_iff_notMem_arc h (hne p hp).1 (hne p hp).2
      simp only [piece, level, hp, bot_ne_top_Icc, mem_preimage, mem_singleton_iff, if_false,
        if_true, mem_inter_iff, true_and]
      split_ifs with h1
      · simp only [Fin.reduceEq, false_iff]
        exact this.1 h1
      · simp only [true_iff]
        exact not_not.1 (mt this.2 h1)
    · simp only [piece, level, hp, bot_ne_top_Icc.symm, mem_preimage, mem_singleton_iff, if_true,
        if_false, mem_inter_iff, Fin.reduceEq, false_and]
  have hopen (b : Fin 2) : IsOpen (level marked ⁻¹' {b}) :=
    (continuous_level marked).isOpen_preimage _ (isOpen_discrete _)
  -- an arc of the bottom circle, in the punctured boundary
  have harc (u v : Circle) (huv : u ≠ v) (hsub : arc u v ⊆ {z | z ≠ x ∧ z ≠ y}) :
      IsPreconnected (level marked ⁻¹' {0} ∩ {p | p.1.1 ∈ arc u v}) := by
    have himg : level marked ⁻¹' {0} ∩ {p | p.1.1 ∈ arc u v} =
        circleAt marked ⊥ (Or.inl rfl) '' (Subtype.val ⁻¹' arc u v) := by
      rw [level_preimage_zero]
      ext p
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_range_self z, hz⟩
    rw [himg]
    refine IsPreconnected.image ?_ _ (continuous_circleAt _ _ _).continuousOn
    have hval : Subtype.val '' (Subtype.val ⁻¹' arc u v :
        Set {z : Circle // (z, (⊥ : Icc (0 : ℝ) 1)) ∉ marked}) = arc u v := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, (hbot z).2 (hsub hz)⟩, hz, rfl⟩
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (hval.symm ▸ isPreconnected_arc huv)
  have := connectedSpace_of_forall marked ⊤ htop
  refine natCard_connectedComponents (piece x y) (continuous_discrete_rng.2 fun b => ?_)
    (fun b => ?_) fun b => ?_
  · fin_cases b
    · exact h0 ▸ (hopen 0).inter ((isOpen_arc x y).preimage hcont')
    · exact h1 ▸ (hopen 0).inter ((isOpen_arc y x).preimage hcont')
    · exact h2 ▸ hopen 1
  · have hpt (u v : Circle) (hsub : arc u v ⊆ {z | z ≠ x ∧ z ≠ y}) :
        (level marked ⁻¹' {0} ∩ {p | p.1.1 ∈ arc u v}).Nonempty := by
      obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 (Circle.range_path_ssubset_univ v u).ne
      exact ⟨circleAt marked ⊥ (Or.inl rfl) ⟨z, (hbot z).2 (hsub hz)⟩,
        level_preimage_zero marked ▸ mem_range_self _, hz⟩
    fin_cases b
    · obtain ⟨p, hp⟩ := hpt x y fun z hz =>
        ⟨fun hzx => notMem_arc_left x y (hzx ▸ hz), fun hzy => notMem_arc_right x y (hzy ▸ hz)⟩
      exact ⟨p, (h0 ▸ hp : p ∈ piece x y ⁻¹' {0})⟩
    · obtain ⟨p, hp⟩ := hpt y x fun z hz =>
        ⟨fun hzx => notMem_arc_right y x (hzx ▸ hz), fun hzy => notMem_arc_left y x (hzy ▸ hz)⟩
      exact ⟨p, (h1 ▸ hp : p ∈ piece x y ⁻¹' {1})⟩
    · have hp : circleAt marked ⊤ (Or.inr rfl) ⟨x, htop x⟩ ∈ level marked ⁻¹' {1} :=
        level_preimage_one marked ▸ mem_range_self _
      exact ⟨_, (h2 ▸ hp : _ ∈ piece x y ⁻¹' {2})⟩
  · fin_cases b
    · exact h0 ▸ harc x y h fun z hz =>
        ⟨fun hzx => notMem_arc_left x y (hzx ▸ hz), fun hzy => notMem_arc_right x y (hzy ▸ hz)⟩
    · exact h1 ▸ harc y x h.symm fun z hz =>
        ⟨fun hzx => notMem_arc_right y x (hzx ▸ hz), fun hzy => notMem_arc_left y x (hzy ▸ hz)⟩
    · exact h2 ▸ level_preimage_one marked ▸ isPreconnected_range (continuous_circleAt _ _ _)

end PuncturedBoundarySanity
