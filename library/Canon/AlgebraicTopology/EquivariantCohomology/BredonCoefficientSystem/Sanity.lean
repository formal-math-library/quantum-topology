import Canon.AlgebraicTopology.EquivariantCohomology.BredonCoefficientSystem
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for Bredon coefficient systems

The first properties of `CategoryTheory.BredonCoefficientSystem`: functoriality on `G`-maps,
invariance under `G`-homotopy, the description as the functors on the orbit category that are
invariant under `G`-homotopy, and the values of the represented systems. The examples are over the
circle group, a compact Lie group whose orbit category differs from its homotopy category.
-/

namespace CategoryTheory.BredonCoefficientSystem.Sanity

universe u

open Opposite OrbitHomotopyCategory

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The coefficient system `G/H ↦ ℤ[hO(G/H, G/K)]` represented by the orbit `G/K`, the
free abelian groups on the morphisms of `hO` into `G/K`. -/
def representable (K : ClosedSubgroup G) : BredonCoefficientSystem G :=
  yoneda.obj (orbit K) ⋙ AddCommGrpCat.free

/-- The value of a coefficient system at the orbit `G/H`, and the homomorphism that it assigns to
a `G`-map: that of its `G`-homotopy class. -/
theorem onOrbits_obj_map (M : BredonCoefficientSystem G) {H K : ClosedSubgroup G}
    (f : Action.orbit G H.toSubgroup ⟶ Action.orbit G K.toSubgroup) :
    M.onOrbits.obj (op (TopOrbitCategory.orbit H)) = M.obj (op (orbit H)) ∧
      M.onOrbits.map (TopOrbitCategory.homMk f).op = M.map (homClass f).op :=
  ⟨rfl, rfl⟩

/-- A coefficient system reverses the composition of `G`-maps: `M(g ∘ f) = M(f) ∘ M(g)`. -/
theorem onOrbits_map_comp (M : BredonCoefficientSystem G) {X Y Z : TopOrbitCategory G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.onOrbits.map (f ≫ g).op = M.onOrbits.map g.op ≫ M.onOrbits.map f.op :=
  M.onOrbits.map_comp g.op f.op

/-- `G`-homotopic `G`-maps induce the same homomorphism: a coefficient system is defined on the
`G`-homotopy classes. -/
theorem onOrbits_map_eq_of_gHomotopic (M : BredonCoefficientSystem G) {X Y : TopOrbitCategory G}
    (f₀ f₁ : X ⟶ Y) (h : TopOrbitCategory.GHomotopic G f₀ f₁) :
    M.onOrbits.map f₀.op = M.onOrbits.map f₁.op := by
  change M.map ((Quotient.functor _).map f₀).op = M.map ((Quotient.functor _).map f₁).op
  rw [Quotient.sound _ h]

/-- The coefficient systems are exactly the contravariant functors on the orbit category that
send `G`-homotopic `G`-maps to the same homomorphism. -/
theorem exists_onOrbits_eq_iff (F : (TopOrbitCategory G)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (∃ M : BredonCoefficientSystem G, M.onOrbits = F) ↔
      ∀ (X Y : TopOrbitCategory G) (f₀ f₁ : X ⟶ Y), TopOrbitCategory.GHomotopic G f₀ f₁ →
        F.map f₀.op = F.map f₁.op := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨M, rfl⟩ X Y f₀ f₁ hf
    exact onOrbits_map_eq_of_gHomotopic M f₀ f₁ hf
  · have hF : ∀ (X Y : TopOrbitCategory G) (f₀ f₁ : X ⟶ Y), TopOrbitCategory.GHomotopic G f₀ f₁ →
        F.rightOp.map f₀ = F.rightOp.map f₁ := fun X Y f₀ f₁ hf =>
      congrArg Quiver.Hom.op (h X Y f₀ f₁ hf)
    refine ⟨(Quotient.lift _ F.rightOp hF).leftOp, ?_⟩
    change (Quotient.functor _ ⋙ Quotient.lift _ F.rightOp hF).leftOp = F
    rw [Quotient.lift_spec, Functor.rightOp_leftOp_eq]

/-- A coefficient system is determined by its values on the orbits and the `G`-maps. -/
theorem onOrbits_injective :
    Function.Injective (onOrbits : BredonCoefficientSystem G → _) := fun M N h => by
  have h' : M.rightOp = N.rightOp :=
    Quotient.lift_unique' _ M.rightOp N.rightOp (congrArg Functor.rightOp h)
  rw [← Functor.rightOp_leftOp_eq M, h', Functor.rightOp_leftOp_eq]

/-- The constant coefficient system at an abelian group `A` has the value `A` at every orbit,
and every `G`-map induces the identity of `A`. -/
theorem onOrbits_const (A : AddCommGrpCat.{u}) :
    onOrbits ((Functor.const _).obj A : BredonCoefficientSystem G) = (Functor.const _).obj A :=
  rfl

/-- The value at `G/H` of the system represented by `G/K` is the free abelian group on the
morphisms `G/H → G/K` of `hO`. -/
theorem representable_obj (H K : ClosedSubgroup G) :
    ((representable K).obj (op (orbit H)) : Type u) = FreeAbelianGroup (orbit H ⟶ orbit K) :=
  rfl

/-- In the system represented by `G/L`, a `G`-map `f : G/H → G/K` sends the generator of a
morphism `φ : G/K → G/L` to the generator of `φ ∘ f`. -/
theorem representable_onOrbits_map_of {H K L : ClosedSubgroup G}
    (f : Action.orbit G H.toSubgroup ⟶ Action.orbit G K.toSubgroup) (φ : orbit K ⟶ orbit L) :
    (representable L).onOrbits.map (TopOrbitCategory.homMk f).op (FreeAbelianGroup.of φ) =
      FreeAbelianGroup.of (homClass f ≫ φ) :=
  FreeAbelianGroup.map_of_apply (f := fun ψ : orbit K ⟶ orbit L => homClass f ≫ ψ) φ

/-- The system represented by `G/K` vanishes at the one-point orbit `G/G` unless `K = G`: no
`G`-map sends the point into `G/K`. -/
theorem representable_obj_top_subsingleton (K : ClosedSubgroup G) (hK : K.toSubgroup ≠ ⊤) :
    Subsingleton ((representable K).obj (op (orbit (ClosedSubgroup.top G)))) :=
  haveI := isEmpty_hom_of_ne_top (ClosedSubgroup.toSubgroup_top G) hK
  inferInstanceAs (Subsingleton (FreeAbelianGroup (orbit (ClosedSubgroup.top G) ⟶ orbit K)))

end General

section Circle

open scoped Manifold ContDiff

/-- The circle group is a compact Lie group, so the examples below are of the source's kind. -/
theorem circle_compactSpace_lieGroup : CompactSpace Circle ∧ LieGroup (𝓡 1) ω Circle :=
  ⟨inferInstance, inferInstance⟩

/-- Over the circle, the translation of an orbit by any element is joined to the identity through
`G`-maps, so every coefficient system sends it to the identity: the system is defined on `hO`,
not on the orbit category. -/
theorem circle_onOrbits_map_orbitTranslate (M : BredonCoefficientSystem Circle)
    (H : ClosedSubgroup Circle) (a : Circle) :
    M.onOrbits.map (TopOrbitCategory.homMk (Action.orbitTranslate a H.toSubgroup)).op = 𝟙 _ := by
  change M.map (homClass (Action.orbitTranslate a H.toSubgroup)).op = 𝟙 _
  rw [homClass_orbitTranslate]
  exact M.map_id _

/-- Over the circle, the system represented by `G/K` vanishes at `G/H` exactly when `H` is not
contained in `K`: a `G`-map `G/H → G/K` exists only for `H ≤ K`. -/
theorem circle_subsingleton_representable_obj_iff (H K : ClosedSubgroup Circle) :
    Subsingleton ((representable K).obj (op (orbit H))) ↔ ¬H ≤ K := by
  rw [← nonempty_hom_iff, not_nonempty_iff]
  refine ⟨fun h => not_nonempty_iff.1 fun hne => ?_, fun h => ?_⟩
  · exact not_subsingleton (FreeAbelianGroup (orbit H ⟶ orbit K)) h
  · exact inferInstanceAs (Subsingleton (FreeAbelianGroup (orbit H ⟶ orbit K)))

/-- Over the circle, the system represented by `G/K` has the value `ℤ` at `G/H` for `H ≤ K`: all
the `G`-maps `G/H → G/K` are `G`-homotopic. -/
theorem circle_representable_obj_addEquiv_int {H K : ClosedSubgroup Circle} (h : H ≤ K) :
    Nonempty ((representable K).obj (op (orbit H)) ≃+ ℤ) := by
  have := subsingleton_hom H K
  obtain ⟨φ⟩ := (nonempty_hom_iff H K).2 h
  have : Unique (orbit H ⟶ orbit K) := uniqueOfSubsingleton φ
  exact ⟨FreeAbelianGroup.uniqueEquiv (orbit H ⟶ orbit K)⟩

/-- The functor `G/H ↦ ℤ[O(G/H, G/1)]` on the orbit category `O` of the circle does not underlie
a coefficient system, even up to isomorphism: the translation by `-1` moves the generator `𝟙`,
although it is `G`-homotopic to the identity. -/
theorem circle_not_exists_onOrbits_iso :
    ¬∃ M : BredonCoefficientSystem Circle, Nonempty (M.onOrbits ≅
      yoneda.obj (TopOrbitCategory.orbit (ClosedSubgroup.bot Circle)) ⋙ AddCommGrpCat.free) := by
  rintro ⟨M, ⟨e⟩⟩
  have nat := e.hom.naturality (TopOrbitCategory.homMk (Action.orbitTranslate (-1 : Circle)
    (ClosedSubgroup.bot Circle).toSubgroup)).op
  rw [circle_onOrbits_map_orbitTranslate, Category.id_comp] at nat
  exact yoneda_comp_free_map_ne_id
    (TopOrbitCategory.homMk_orbitTranslate_bot_ne_id (Circle.neg_ne_self 1))
    ((cancel_epi (e.hom.app _)).1 (nat.symm.trans (Category.comp_id _).symm))

end Circle

end CategoryTheory.BredonCoefficientSystem.Sanity
