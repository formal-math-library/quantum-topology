import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory.Abelian
import Mathlib.Analysis.Normed.Group.AddCircle

universe v u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Manifold ContDiff

noncomputable section

namespace AddCommGrpCat.LawvereTheory

/-- In the skeleton of `T_Ab`, `0` is terminal: `n ⟶ 0` is a map `ℤ⁰ → ℤⁿ`, and there is at most
one.
Catalogue: ht-con-lawvere-theory. -/
theorem skeleton_subsingleton_hom_zero (n : ℕ) :
    Subsingleton ((op n : Skeleton) ⟶ (op (0 : ℕ) : Skeleton)) :=
  ⟨fun f g => Quiver.Hom.unop_inj (InducedCategory.hom_ext (AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim (α := Fin 0 → ℤ) x 0, map_zero, map_zero])))⟩

/-- In the skeleton of `T_Ab`, the endomorphisms of `1` (the maps `ℤ → ℤ`) form an infinite set:
`k ↦ (k ·)` is injective.
Catalogue: ht-con-lawvere-theory. -/
theorem skeleton_infinite_end_one : Infinite ((op (1 : ℕ) : Skeleton) ⟶ (op (1 : ℕ) : Skeleton)) :=
  Infinite.of_injective (fun k : ℤ => (InducedCategory.homMk (X := (op (1 : ℕ) : Skeleton).unop)
    (Y := (op (1 : ℕ) : Skeleton).unop) (AddCommGrpCat.ofHom (k • AddMonoidHom.id _))).op)
    fun k l h => by
      have := congrArg (fun f : (op (1 : ℕ) : Skeleton) ⟶ (op (1 : ℕ) : Skeleton) =>
        f.unop.hom.hom (fun _ => 1) 0) h
      simpa using this

/-- Every object of `T_Ab` is isomorphic to `ℤⁿ` from the skeleton, for some `n`.
Catalogue: ht-con-lawvere-theory. -/
theorem skeletonIncl_essSurj (L : LawvereTheory.{0}) :
    ∃ n : ℕ, Nonempty (skeletonIncl.obj (op n) ≅ L) := by
  obtain ⟨n, ⟨e⟩⟩ := L.unop.property
  exact ⟨n, ⟨((ObjectProperty.fullyFaithfulι _).preimageIso
    (X := L.unop) (Y := (skeletonIncl.obj (op n)).unop) e.toAddCommGrpIso).op⟩⟩

end AddCommGrpCat.LawvereTheory

namespace CategoryTheory.SimplicialCategory

/-- The terminal simplicial category: one object, `Map(∗, ∗) = Δ⁰`. -/
instance : SimplicialCategory (Discrete PUnit.{u + 1}) where
  Hom _ _ := 𝟙_ SSet.{u}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _
  homEquiv :=
    { toFun _ := 𝟙 _
      invFun _ := ⟨⟨Subsingleton.elim _ _⟩⟩
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := toUnit_unique _ _ }
  homEquiv_id _ := toUnit_unique _ _
  homEquiv_comp _ _ := toUnit_unique _ _

/-- The terminal simplicial category has an abelian group object: the constant functor.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
theorem abelianGroupObjects_pt_nonempty : Nonempty (AbelianGroupObjects (Discrete PUnit.{u + 1})) :=
  ⟨⟨(Functor.const _).obj ⟨PUnit.unit⟩, fun _ => ⟨fun _ => ⟨fun {_} => ⟨fun {_} _ => ⟨{
    lift _ := toUnit _
    fac _ _ := toUnit_unique _ _
    uniq _ _ _ := toUnit_unique _ _ }⟩⟩⟩⟩⟩⟩

/-- For `F ∈ Ab(C)`, `F(ℤ⁰)` is a simplicially enriched terminal object: every `C(X, F(ℤ⁰))` is
terminal.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
theorem abelianGroupObjects_obj_zero_terminal {C : Type u} [Category.{v} C]
    [SimplicialCategory C] (F : AbelianGroupObjects C) (X : C) :
    Nonempty (IsTerminal (X ⟶[SSet.{v}] Functor.obj
      (F.obj : AsSmall.{v} AddCommGrpCat.LawvereTheory.Skeleton ⥤ C)
      (AsSmall.up.obj (op (0 : ℕ))))) := by
  have : PreservesFiniteProducts ((F.obj : AsSmall.{v} AddCommGrpCat.LawvereTheory.Skeleton ⥤ C) ⋙
      eCoyoneda SSet.{v} X) := F.property X
  have h0 : IsTerminal (op (0 : ℕ) : AddCommGrpCat.LawvereTheory.Skeleton) :=
    IsTerminal.ofUniqueHom (fun n => (InducedCategory.homMk
        (X := (op (0 : ℕ) : AddCommGrpCat.LawvereTheory.Skeleton).unop) (Y := n.unop)
        (AddCommGrpCat.ofHom 0)).op)
      fun n _ => (AddCommGrpCat.LawvereTheory.skeleton_subsingleton_hom_zero n.unop).elim _ _
  exact ⟨(h0.isTerminalObj AsSmall.up).isTerminalObj
    ((F.obj : AsSmall.{v} AddCommGrpCat.LawvereTheory.Skeleton ⥤ C) ⋙ eCoyoneda SSet.{v} X)⟩

end CategoryTheory.SimplicialCategory

namespace TopAddCommGrpCat

/-- The pointwise sum of two `n`-simplices of `Map(A, B)` is an `n`-simplex: `Map(A, B)` is a
simplicial abelian group.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
theorem mapSpace_add_mem (A B : TopAddCommGrpCat.{u}) (n : SimplexCategoryᵒᵖ)
    (σ τ : (mapSpace A B).obj n) : ∃ ρ : (mapSpace A B).obj n, ∀ x, ρ.1 x = σ.1 x + τ.1 x :=
  ⟨⟨⟨fun x => σ.1 x + τ.1 x, σ.1.continuous.add τ.1.continuous⟩, fun t a a' => by
    change σ.1 (t, a + a') + τ.1 (t, a + a') =
      (σ.1 (t, a) + τ.1 (t, a)) + (σ.1 (t, a') + τ.1 (t, a'))
    rw [σ.2, τ.2]; abel⟩, fun _ => rfl⟩

/-- The constant functor `T_Ab → TopAb` at the discrete group `ℤ` is not product preserving:
`Map(ℤ, ℤ)` has the two distinct vertices `id` and `0`, so it is not terminal.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
theorem const_int_not_isProductPreserving :
    ¬ SimplicialCategory.IsProductPreserving TopAddCommGrpCat.{0}
      ((Functor.const (AsSmall.{0} AddCommGrpCat.LawvereTheory.Skeleton)).obj ⟨ℤ⟩) := fun h => by
  obtain ⟨hT⟩ := SimplicialCategory.abelianGroupObjects_obj_zero_terminal ⟨_, h⟩ ⟨ℤ⟩
  have h1 := congrArg (fun f : (⟨ℤ⟩ : TopAddCommGrpCat.{0}) ⟶ ⟨ℤ⟩ =>
    (show ℤ →ₜ+ ℤ from f) 1) ((eHomEquiv SSet).injective
      (hT.hom_ext (eHomEquiv SSet (𝟙 (⟨ℤ⟩ : TopAddCommGrpCat.{0})))
        (eHomEquiv SSet (show (⟨ℤ⟩ : TopAddCommGrpCat.{0}) ⟶ ⟨ℤ⟩ from (0 : ℤ →ₜ+ ℤ)))))
  exact one_ne_zero h1

/-- `ℤ/2` with the indiscrete topology: a compact topological group that is not T1. -/
def IndiscreteZMod2 : Type := ZMod 2

/-- The group structure of `ℤ/2`. -/
instance : AddCommGroup IndiscreteZMod2 := inferInstanceAs (AddCommGroup (ZMod 2))
/-- The indiscrete topology. -/
instance : TopologicalSpace IndiscreteZMod2 := ⊤
/-- Two points. -/
instance : Finite IndiscreteZMod2 := inferInstanceAs (Finite (ZMod 2))
/-- Every map into an indiscrete space is continuous. -/
instance : IsTopologicalAddGroup IndiscreteZMod2 where
  continuous_add := continuous_top
  continuous_neg := continuous_top

/-- The indiscrete `ℤ/2` is not T1. -/
theorem indiscreteZMod2_not_t1 : ¬ T1Space IndiscreteZMod2 := fun _ => by
  rcases (TopologicalSpace.isOpen_top_iff _).1
      (isClosed_singleton (x := (0 : IndiscreteZMod2))).isOpen_compl with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 h) (1 : ZMod 2)
      (Set.mem_compl_singleton_iff.2 (show (1 : ZMod 2) ≠ 0 by decide))
  · exact (Set.ext_iff.1 h (0 : ZMod 2)).2 trivial rfl

/-- `ℝ⁰` is a point. -/
instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- The trivial group `ℝ⁰` is a compact abelian Lie group (dimension `0`).
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem isCompactLie_trivial : IsCompactLie ⟨EuclideanSpace ℝ (Fin 0)⟩ :=
  ⟨inferInstance, 0, inferInstance, inferInstance⟩

/-- The real line is not a compact abelian Lie group (it is not compact).
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem not_isCompactLie_real : ¬ IsCompactLie ⟨ℝ⟩ := fun h =>
  noncompact_univ ℝ h.1.isCompact_univ

/-- The indiscrete `ℤ/2`, a compact abelian topological group, is not a Lie group.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem not_isCompactLie_indiscrete : ¬ IsCompactLie ⟨IndiscreteZMod2⟩ := fun ⟨_, n, _, _⟩ =>
  indiscreteZMod2_not_t1 (ChartedSpace.t1Space (H := EuclideanSpace ℝ (Fin n))
    (M := IndiscreteZMod2))

/-- The circle `ℝ/ℤ` is a product of a torus and a finitely generated abelian group.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem isTorusProdFG_circle : IsTorusProdFG ⟨UnitAddCircle⟩ :=
  ⟨1, PUnit, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    toFun x := (fun _ => x, PUnit.unit)
    invFun p := p.1 0
    left_inv _ := rfl
    right_inv p := Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl
    map_add' _ _ := rfl
    continuous_toFun := (continuous_pi fun _ => continuous_id).prodMk continuous_const
    continuous_invFun := (continuous_apply 0).comp continuous_fst }⟩⟩

/-- The discrete group `ℤ` is a product of a torus and a finitely generated abelian group.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem isTorusProdFG_int : IsTorusProdFG ⟨ℤ⟩ :=
  ⟨0, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    toFun x := (0, x)
    invFun p := p.2
    left_inv _ := rfl
    right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
    map_add' _ _ := Prod.ext (zero_add 0).symm rfl
    continuous_toFun := continuous_const.prodMk continuous_id
    continuous_invFun := continuous_snd }⟩⟩

/-- The indiscrete `ℤ/2` is not a product of a torus and a (discrete) finitely generated group.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
theorem not_isTorusProdFG_indiscrete : ¬ IsTorusProdFG ⟨IndiscreteZMod2⟩ :=
  fun ⟨_, _, _, _, _, _, ⟨e⟩⟩ => indiscreteZMod2_not_t1 (by
    have := e.toHomeomorph.isEmbedding.t2Space
    infer_instance)

/-- The circle group `ℝ/ℤ` with its quotient topology, an object of `TopAb`: the compact,
connected, non-discrete topological abelian group of Gepner–Meier's `FGLie^ab ⊆ TopAb`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3, pdf p. 14.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
def circleModel : TopAddCommGrpCat.{0} := ⟨UnitAddCircle⟩

/-- The circle model is non-degenerate: its underlying space is compact and has two distinct
points, `0` and `1/2`.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
theorem circleModel_compact_nontrivial :
    CompactSpace circleModel ∧ ∃ x y : circleModel, x ≠ y :=
  ⟨inferInstanceAs (CompactSpace UnitAddCircle), 0, ((1 / 2 : ℝ) : UnitAddCircle), by
    intro h
    have h' : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := (show (0 : UnitAddCircle) = _ from h).symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h'
    have h1 : (n : ℝ) * 2 = 1 := by rw [zsmul_eq_mul, mul_one] at hn; linarith
    have h2 : n * 2 = 1 := by exact_mod_cast h1
    omega⟩

end TopAddCommGrpCat

