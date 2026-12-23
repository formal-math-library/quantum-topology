import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization.Sanity
import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar
import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Tests of the nerve and the classifying space of a topological category

* The faces of a pair of morphisms are the second one, the composite and the first one, and the
  degeneracy of an object is its identity.
* If source, target and composition are continuous, the space of strings is the fibre product of
  copies of the space of morphisms over the space of objects.
* The strings of the ordered real line are the increasing sequences of numbers. The nerve of a
  topological monoid is its bar construction, and its classifying space is the usual one.
* A space, as a category without morphisms other than identities, is its own classifying space. The
  one of the ordered set `0 < 1 < ⋯ < n` is the `n`-simplex. In general each point of the
  classifying space is joined to an object, and a morphism joins its ends.
-/

namespace ComparisonTheorems.TopologicalCategory.NerveSanity

open CategoryTheory Limits Opposite Simplicial Topology

universe v u

variable {C : Type u} [Category.{v} C] (t : TopologicalSpace (Arrow C))

/-! ### Simplicial structure -/

/-- The faces of a pair of composable morphisms are the second one, the composite and the first
one. -/
theorem nerve_δ_mk₂ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (nerve t).δ (0 : Fin 3) (ComposableArrows.mk₂ f g : ComposableArrows C 2) =
        (ComposableArrows.mk₁ g : ComposableArrows C 1) ∧
      (nerve t).δ (1 : Fin 3) (ComposableArrows.mk₂ f g : ComposableArrows C 2) =
        (ComposableArrows.mk₁ (f ≫ g) : ComposableArrows C 1) ∧
      (nerve t).δ (2 : Fin 3) (ComposableArrows.mk₂ f g : ComposableArrows C 2) =
        (ComposableArrows.mk₁ f : ComposableArrows C 1) :=
  ⟨nerve.δ₀_mk₂_eq f g, nerve.δ₁_mk₂_eq f g, nerve.δ₂_mk₂_eq f g⟩

/-- The degeneracy of an object is its identity. -/
theorem nerve_σ_mk₀ (x : C) : (nerve t).σ (0 : Fin 1) (ComposableArrows.mk₀ x :
    ComposableArrows C 0) = (ComposableArrows.mk₁ (𝟙 x) : ComposableArrows C 1) :=
  nerve.σ₀_mk₀_eq x

/-! ### The topology of the strings -/

variable {t} {k : ℕ}

/-- A family of strings is continuous if all its composites are. -/
theorem continuous_strings_iff {Y : Type*} [TopologicalSpace Y] {g : Y → Strings t k} :
    Continuous g ↔
      ∀ (i j : Fin (k + 1)) (h : i ≤ j), Continuous[_, t] fun y => (g y).composite h := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- The composite of two morphisms, the second of which starts where the first one ends. -/
def compose (p : {p : Arrow C × Arrow C // p.1.right = p.2.left}) : Arrow C :=
  Arrow.mk (p.1.1.hom ≫ eqToHom p.2 ≫ p.1.2.hom)

/-- The composite from an object to itself is the identity. -/
theorem composite_self (x : Strings t k) (i : Fin (k + 1)) :
    x.composite (le_refl i) = Arrow.mk (𝟙 ((show ComposableArrows C k from x).obj i)) :=
  congrArg Arrow.mk ((show ComposableArrows C k from x).map_id i)

/-- Composites compose. -/
theorem composite_trans (x : Strings t k) {i j l : Fin (k + 1)} (h : i ≤ j) (h' : j ≤ l) :
    x.composite (h.trans h') = compose ⟨(x.composite h, x.composite h'), rfl⟩ :=
  congrArg Arrow.mk (((show ComposableArrows C k from x).map_comp (homOfLE h) (homOfLE h')).trans
    (congrArg _ (Category.id_comp _).symm))

/-- The morphisms between neighbours in a string. -/
def neighbours (x : Strings t k) (i : Fin k) : Arrow C :=
  x.composite (Fin.castSucc_lt_succ (i := i)).le

/-- What holds for identities and passes to composites with a neighbour holds for all composites
of a string. -/
theorem composite_induction {p : ∀ i j : Fin (k + 2), i ≤ j → Prop} (h₀ : ∀ i, p i i le_rfl)
    (h₁ : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)) (h : i ≤ j.castSucc), p i j.castSucc h →
      p i j.succ (h.trans (Fin.castSucc_lt_succ (i := j)).le)) (i j : Fin (k + 2)) (h : i ≤ j) :
    p i j h := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    exact h₀ 0
  | succ j ih =>
    rcases h.lt_or_eq with h' | rfl
    · exact h₁ i j (Fin.le_castSucc_iff.2 h') (ih _)
    · exact h₀ _

/-- A string of at least one morphism is determined by the morphisms between neighbours. -/
theorem injective_neighbours : Function.Injective (neighbours (t := t) (k := k + 1)) :=
  fun x y h => Arrow.functor_ext fun i j f => by
    refine composite_induction (p := fun i j h => x.composite h = y.composite h)
      (fun i => (composite_self x i).trans (Eq.trans ?_ (composite_self y i).symm))
      (fun i j h' ih => ?_) i j (leOfHom f)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact congrArg (fun f : Arrow C => Arrow.mk (𝟙 f.right)) (congrFun h (Fin.last k))
      · exact congrArg (fun f : Arrow C => Arrow.mk (𝟙 f.left)) (congrFun h i)
    · have hj : j.castSucc ≤ j.succ := Fin.castSucc_lt_succ.le
      rw [composite_trans x h' hj, composite_trans y h' hj]
      exact congrArg compose (Subtype.ext (Prod.ext ih (congrFun h j)))

/-- Morphisms each of which starts where the one before ends form a string. -/
theorem exists_neighbours_eq {f : Fin (k + 1) → Arrow C}
    (h : ∀ i : Fin k, (f i.castSucc).right = (f i.succ).left) :
    ∃ x : Strings t (k + 1), neighbours x = f := by
  let o : Fin (k + 2) → C := Fin.lastCases (f (Fin.last k)).right fun i => (f i).left
  have h₁ (i : Fin (k + 1)) : o i.castSucc = (f i).left := Fin.lastCases_castSucc _
  have h₂ (i : Fin (k + 1)) : (f i).right = o i.succ := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (Fin.lastCases_last (motive := fun _ => C)).symm
    · rw [h, Fin.succ_castSucc, h₁]
  refine ⟨ComposableArrows.mkOfObjOfMapSucc o fun i => eqToHom (h₁ i) ≫ (f i).hom ≫ eqToHom (h₂ i),
    funext fun i => ?_⟩
  refine (congrArg Arrow.mk (ComposableArrows.mkOfObjOfMapSucc_map_succ o _ i i.2)).trans ?_
  exact (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)

/-- If source, target and composition are continuous, a family of strings is continuous if the
morphisms between neighbours are. -/
theorem continuous_of_neighbours (hs : Continuous[t, t] fun f => Arrow.mk (𝟙 f.left))
    (ht : Continuous[t, t] fun f => Arrow.mk (𝟙 f.right)) (hc : Continuous[_, t] compose)
    {Y : Type*} [TopologicalSpace Y] {g : Y → Strings t (k + 1)}
    (hg : Continuous fun y => neighbours (g y)) : Continuous g := by
  have h (i : Fin (k + 1)) : Continuous fun y => neighbours (g y) i := (continuous_apply i).comp hg
  refine continuous_strings_iff.2 (composite_induction (fun i => ?_) fun i j h' ih => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact (ht.comp (h (Fin.last k))).congr fun y => (composite_self (g y) _).symm
    · exact (hs.comp (h i)).congr fun y => (composite_self (g y) _).symm
  · exact (hc.comp ((ih.prodMk (h j)).subtype_mk fun _ => rfl)).congr
      fun y => (composite_trans (g y) _ _).symm

/-- **The fibre product.** If source, target and composition are continuous, the space of strings
of `k + 1` morphisms is the subspace of the product of `k + 1` copies of the space of morphisms
in which each morphism starts where the one before ends. -/
theorem nerve_isEmbedding_neighbours (hs : Continuous[t, t] fun f => Arrow.mk (𝟙 f.left))
    (ht : Continuous[t, t] fun f => Arrow.mk (𝟙 f.right)) (hc : Continuous[_, t] compose) (k : ℕ) :
    IsEmbedding (X := (nerve t) _⦋k + 1⦌) (neighbours (t := t)) ∧
      Set.range (neighbours (t := t) (k := k + 1)) =
        {f | ∀ i : Fin k, (f i.castSucc).right = (f i.succ).left} := by
  have hn : Continuous (neighbours (t := t) (k := k + 1)) := continuous_pi fun i =>
    continuous_strings_iff.1 continuous_id _ _ _
  refine ⟨⟨⟨le_antisymm hn.le_induced (continuous_id_iff_le.1 ?_)⟩, injective_neighbours⟩,
    Set.ext fun f => ⟨?_, exists_neighbours_eq⟩⟩
  · exact @continuous_of_neighbours _ _ t k hs ht hc _ (.induced neighbours inferInstance) _
      continuous_induced_dom
  · rintro ⟨x, rfl⟩ i
    rfl

/-- A family of strings without morphisms is continuous if the identities of its objects are. -/
theorem continuous_of_composite_zero {Y : Type*} [TopologicalSpace Y] {g : Y → Strings t 0}
    (hg : Continuous fun y => (g y).composite (le_refl 0)) : Continuous g :=
  continuous_strings_iff.2 fun i j h => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact hg

/-- The `0`-simplices are the objects, with the topology of their identities. -/
theorem nerve_isInducing_identity : Function.Bijective
      (fun x : C => (ComposableArrows.mk₀ x : (nerve t) _⦋0⦌)) ∧
    IsInducing fun x : (nerve t) _⦋0⦌ =>
      Arrow.mk (𝟙 ((show ComposableArrows C 0 from x).obj 0)) := by
  refine ⟨⟨fun x y h => congrArg (fun z : ComposableArrows C 0 => z.obj 0) h,
    fun x => (ComposableArrows.mk₀_surjective x).imp fun _ h => h.symm⟩, ?_⟩
  have h : Continuous fun x : Strings t 0 => x.composite (le_refl 0) :=
    continuous_strings_iff.1 continuous_id _ _ _
  rw [show (fun x : (nerve t) _⦋0⦌ => Arrow.mk (𝟙 ((show ComposableArrows C 0 from x).obj 0))) =
    fun x : Strings t 0 => x.composite (le_refl 0) from funext fun x => (composite_self x 0).symm]
  exact ⟨le_antisymm h.le_induced (continuous_id_iff_le.1 (@continuous_of_composite_zero _ _ t _
    (.induced (fun x : Strings t 0 => x.composite (le_refl 0)) t) _ continuous_induced_dom))⟩

/-! ### Examples -/

/-- The topology of the ordered real line on its morphisms `a ≤ b`. -/
abbrev lineTopology : TopologicalSpace (Arrow ℝ) :=
  .induced (fun f => (f.left, f.right)) inferInstance

/-- **The ordered real line**: its strings are the sequences `a₀ ≤ a₁ ≤ ⋯ ≤ a_k`, with the topology
of the space of all sequences. -/
theorem exists_nerve_line_homeomorph (k : ℕ) :
    ∃ e : (nerve lineTopology) _⦋k⦌ ≃ₜ {a : Fin (k + 1) → ℝ // Monotone a},
      ∀ x i, (e x).1 i = (show ComposableArrows ℝ k from x).obj i := by
  let t := lineTopology
  have h : Continuous fun f : Arrow ℝ => (f.left, f.right) := continuous_induced_dom
  have hc := (continuous_strings_iff (t := t) (k := k)).1 continuous_id
  exact ⟨{
    toFun x := ⟨(show ComposableArrows ℝ k from x).obj, fun _ _ h =>
      leOfHom ((show ComposableArrows ℝ k from x).map (homOfLE h))⟩
    invFun a := a.2.functor
    left_inv x := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
    right_inv a := rfl
    continuous_toFun := Continuous.subtype_mk
      (continuous_pi fun i => continuous_fst.comp (h.comp (hc i i le_rfl))) _
    continuous_invFun := (continuous_strings_iff (t := t)).2 fun i j _ => continuous_induced_rng.2
      (((continuous_apply i).comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp continuous_subtype_val)) }, fun _ _ => rfl⟩

/-- The topology of a topological monoid on the morphisms of its category with one object. -/
abbrev monoidTopology (M : Type u) [Monoid M] [TopologicalSpace M] :
    TopologicalSpace (Arrow (SingleObj Mᵐᵒᵖ)) :=
  .induced (Y := Mᵐᵒᵖ) (fun f => f.hom) inferInstance

/-- **Topological monoids**: the nerve is the bar construction. -/
theorem exists_nerve_monoid_iso (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    ∃ e : nerve (monoidTopology M) ≅ Monoid.bar M, ∀ n x, e.hom.app n x = x := by
  have h (k : ℕ) : instTopologicalSpaceStrings (monoidTopology M) k =
      Monoid.instTopologicalSpaceBarSimplex M k := by
    simp only [instTopologicalSpaceStrings, Monoid.instTopologicalSpaceBarSimplex, induced_compose,
      Pi.topologicalSpace, induced_iInf, iInf_subtype, iInf_prod]
    rfl
  exact ⟨NatIso.ofComponents (fun n => TopCat.isoOfHomeo (@Homeomorph.mk _ _ _ _ (Equiv.refl _)
    (continuous_id_iff_le.2 (h _).le) (continuous_id_iff_le.2 (h _).ge))) fun _ => rfl,
      fun _ _ => rfl⟩

/-- The classifying space of a topological monoid is the one of its bar construction. -/
theorem nonempty_classifyingSpace_monoid_iso (M : Type u) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] :
    Nonempty (classifyingSpace (monoidTopology M) ≅ Monoid.classifyingSpace M) :=
  let ⟨e, _⟩ := exists_nerve_monoid_iso M
  ⟨SimplicialObject.geometricRealization.mapIso e⟩

/-- The topology of a space on the category that has its points as objects and no morphisms but
identities. -/
abbrev pointsTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (Arrow (Discrete X)) :=
  .induced (Arrow.discreteEquiv X) inferInstance

/-- **Spaces**: with identities only, the classifying space is the space of objects. -/
theorem nonempty_classifyingSpace_points_iso (X : Type u) [TopologicalSpace X] :
    Nonempty (classifyingSpace (pointsTopology X) ≅ TopCat.of X) := by
  let t := pointsTopology X
  have ho {k : ℕ} (x : ComposableArrows (Discrete X) k) (i j : Fin (k + 1)) (h : i ≤ j) :
      (x.obj i).as = (x.obj j).as :=
    Discrete.eq_of_hom (x.map (homOfLE h))
  let e (k : ℕ) : Strings t k ≃ₜ X := {
    toFun x := ((show ComposableArrows _ k from x).obj 0).as
    invFun x := (Functor.const (Fin (k + 1))).obj (Discrete.mk x)
    left_inv x := ComposableArrows.ext (fun i => Discrete.ext (ho x 0 i (Fin.zero_le i)))
      fun _ _ => Subsingleton.elim _ _
    right_inv x := rfl
    continuous_toFun := (continuous_induced_dom (f := Arrow.discreteEquiv X)).comp
      (continuous_strings_iff.1 continuous_id (0 : Fin (k + 1)) 0 le_rfl)
    continuous_invFun := continuous_strings_iff.2 fun i j h =>
      continuous_induced_rng.2 continuous_id }
  let a : nerve t ≅ (SimplicialObject.const TopCat.{u}).obj (TopCat.of X) :=
    NatIso.ofComponents (fun n => TopCat.isoOfHomeo (e n.unop.len)) fun f => by
      ext x
      exact (ho x 0 (f.unop.toOrderHom 0) (Fin.zero_le _)).symm
  obtain ⟨b, -⟩ := SimplicialObject.Sanity.exists_geometricRealization_const_iso (TopCat.of X)
  exact ⟨SimplicialObject.geometricRealization.mapIso a ≪≫ b⟩

/-! ### Discrete morphisms -/

/-- If the morphisms of a category are discrete, its strings are. -/
theorem discreteTopology_strings (C : Type u) [Category.{v} C] (k : ℕ) :
    DiscreteTopology (Strings (⊥ : TopologicalSpace (Arrow C)) k) := by
  let t : TopologicalSpace (Arrow C) := ⊥
  have : DiscreteTopology (Arrow C) := ⟨rfl⟩
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : {x} = ⋂ (i : Fin (k + 1)) (j : Fin (k + 1)) (h : i ≤ j),
      (fun y : Strings t k => y.composite h) ⁻¹' {x.composite h} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h => h ▸ fun _ _ _ => rfl, fun h => Arrow.functor_ext fun i j f => h i j (leOfHom f)⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun h => (isOpen_discrete _).preimage
      (continuous_strings_iff.1 continuous_id i j h)

/-- The nerve of a category with discrete morphisms is the usual one. -/
theorem exists_nerve_bot_iso (C : Type u) [Category.{v} C] :
    ∃ e : nerve (⊥ : TopologicalSpace (Arrow C)) ≅
        ((SimplicialObject.whiskering _ _).obj TopCat.discrete).obj (CategoryTheory.nerve C),
      ∀ n x, e.hom.app n x = x := by
  have h (n : SimplexCategoryᵒᵖ) : DiscreteTopology
      ((nerve (⊥ : TopologicalSpace (Arrow C))).obj n) := discreteTopology_strings C n.unop.len
  exact ⟨NatIso.ofComponents (fun n => TopCat.isoOfHomeo (@Homeomorph.mk _ _ _ ⊥ (Equiv.refl _)
    continuous_of_discreteTopology continuous_bot)) fun _ => rfl, fun _ _ => rfl⟩

/-- **Simplices**: the classifying space of the ordered set `0 < 1 < ⋯ < n` is the `n`-simplex. -/
theorem nonempty_classifyingSpace_fin_iso (n : ℕ) :
    Nonempty (classifyingSpace (⊥ : TopologicalSpace (Arrow (ULift.{u} (Fin (n + 1))))) ≅
      SimplexCategory.toTop.{u}.obj ⦋n⦌) := by
  obtain ⟨e, -⟩ := exists_nerve_bot_iso (ULift.{u} (Fin (n + 1)))
  obtain ⟨e', -⟩ := SimplicialObject.Sanity.exists_geometricRealization_stdSimplex_iso.{u} n
  exact ⟨SimplicialObject.geometricRealization.mapIso (e ≪≫
    ((SimplicialObject.whiskering _ _).obj TopCat.discrete).mapIso
      (SSet.stdSimplex.isoNerve n).symm) ≪≫ e'⟩

/-! ### Path components -/

variable (t)

/-- The point of the classifying space given by a string and a point of the standard simplex. -/
noncomputable def point (x : Strings t k) (u : SimplexCategory.toTop.{max u v}.obj ⦋k⦌) :
    classifyingSpace t :=
  coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (nerve t)) ⦋k⦌ (x, u)

/-- The vertex of an object in the classifying space. -/
noncomputable def vertex (x : C) : classifyingSpace t :=
  point t (k := 0) (ComposableArrows.mk₀ x) default

/-- All points of a simplex are joined to each other. -/
theorem joined_point (x : Strings t k) (u w : SimplexCategory.toTop.{max u v}.obj ⦋k⦌) :
    Joined (point t x u) (point t x w) := by
  have hc : Continuous (point t x) :=
    (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj (nerve t))
      ⦋k⦌).hom.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((isPathConnected_univ (X := SimplexCategory.toTop.{max u v}.obj ⦋k⦌)).joinedIn
    u (Set.mem_univ _) w (Set.mem_univ _)).joined.map hc

/-- The vertices of a simplex are the objects of the string. -/
theorem vertex_obj (x : ComposableArrows C k) (i : Fin (k + 1)) : vertex t (x.obj i) =
    point t x (SimplexCategory.toTop.{max u v}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) default) := by
  have h : point t (k := 0) ((nerve t).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x) default =
      point t x (SimplexCategory.toTop.{max u v}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) default) :=
    SimplicialObject.Sanity.geometricRealization_ι_condition (nerve t) _ _ _
  refine Eq.trans ?_ h
  exact congrArg (fun s : Strings t 0 => point t s default) (ComposableArrows.ext₀ rfl)

/-- **A morphism joins its source to its target** in the classifying space. -/
theorem joined_classifyingSpace {x y : C} (f : x ⟶ y) : Joined (vertex t x) (vertex t y) := by
  have h (i : Fin 2) := vertex_obj t (ComposableArrows.mk₁ f) i
  exact cast (congrArg₂ Joined (h 0).symm (h 1).symm) (joined_point t _ _ _)

/-- **Every point of the classifying space is joined to an object.** -/
theorem exists_joined_classifyingSpace (p : classifyingSpace t) :
    ∃ x : C, Joined p (vertex t x) := by
  obtain ⟨q, x, u, rfl⟩ := SimplicialObject.Sanity.exists_geometricRealization_ι_eq (nerve t) p
  exact ⟨(show ComposableArrows C q.len from x).obj 0, vertex_obj t (k := q.len) x 0 ▸
    joined_point t x u _⟩

/-- Two objects without morphisms between them are not joined. -/
theorem not_pathConnected_classifyingSpace_bool :
    ¬ PathConnectedSpace (classifyingSpace (pointsTopology Bool)) := fun h => by
  obtain ⟨e⟩ := nonempty_classifyingSpace_points_iso Bool
  have := (TopCat.homeoOfIso e).surjective.pathConnectedSpace (TopCat.homeoOfIso e).continuous
  exact absurd ((isPreconnected_univ (α := Bool)).subsingleton (Set.mem_univ true)
    (Set.mem_univ false)) (by decide)

end ComparisonTheorems.TopologicalCategory.NerveSanity
