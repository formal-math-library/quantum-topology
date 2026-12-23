import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Diagram.CommAlgebra
import Canon.Lemmas.DiagramSpectra.IsometryCategory
import Mathlib.Topology.Category.TopCat.Monoidal

universe v₁ v₂ v u₁ u₂ u

open CategoryTheory MonoidalCategory Limits Opposite MonoidalClosed
open scoped ExternalProduct

namespace CommAlgebraSanity

section Function

variable {D : Type u₁} [Category.{v₁} D] {V : Type u₂} [Category.{v₂} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V] [∀ F : Dᵒᵖ ⥤ D ⥤ V, HasEnd F]

/-- The adjunction (21.2) as a lifting property: every `φ : X ⊠ Y ⟶ Z` has a unique
`ψ : X ⟶ F̄(Y, Z)` whose component at `d`, projected to `[Y(e), Z(d, e)]`, is the adjoint of
`Y(e) ⊗ X(d) ≅ X(d) ⊗ Y(e) --φ--> Z(d, e)`.
Catalogue: ht-con-day-convolution-external-form. -/
theorem externalIhom_existsUnique_lift (X Y : D ⥤ V) (Z : D × D ⥤ V) (φ : X ⊠ Y ⟶ Z) :
    ∃! ψ : X ⟶ Y.externalIhom Z, ∀ d e,
      ψ.app d ≫ end_.π (Y.functionDiagram.obj ((Functor.curry.obj Z).obj d)) e =
        curry ((β_ (Y.obj e) (X.obj d)).hom ≫ φ.app (d, e)) := by
  let f : ∀ d e,
      X.obj d ⟶ ((Y.functionDiagram.obj ((Functor.curry.obj Z).obj d)).obj (op e)).obj e :=
    fun d e => curry ((β_ (Y.obj e) (X.obj d)).hom ≫ φ.app (d, e))
  have hf : ∀ d ⦃i j : D⦄ (g : i ⟶ j),
      f d i ≫ ((Y.functionDiagram.obj ((Functor.curry.obj Z).obj d)).obj (op i)).map g =
        f d j ≫ ((Y.functionDiagram.obj ((Functor.curry.obj Z).obj d)).map g.op).app j := by
    intro d i j g
    show curry ((β_ (Y.obj i) (X.obj d)).hom ≫ φ.app (d, i)) ≫
        (ihom (Y.obj i)).map (Z.map ((𝟙 d, g) : (d, i) ⟶ (d, j))) =
      curry ((β_ (Y.obj j) (X.obj d)).hom ≫ φ.app (d, j)) ≫
        (MonoidalClosed.pre (Y.map g)).app (Z.obj (d, j))
    rw [curry_pre_app, ← curry_natural_right]
    congr 1
    rw [Category.assoc, ← φ.naturality]
    simp only [externalProductBifunctor_obj_obj, externalProductBifunctor_obj_map,
      CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp,
      BraidedCategory.braiding_naturality_left_assoc]
  have hnat : ∀ (d d' : D) (u : d ⟶ d') (e : D), X.map u ≫ f d' e =
      f d e ≫ ((Y.functionDiagram.map ((Functor.curry.obj Z).map u)).app (op e)).app e := by
    intro d d' u e
    show X.map u ≫ curry ((β_ (Y.obj e) (X.obj d')).hom ≫ φ.app (d', e)) =
      curry ((β_ (Y.obj e) (X.obj d)).hom ≫ φ.app (d, e)) ≫
        (ihom (Y.obj e)).map (Z.map ((u, 𝟙 e) : (d, e) ⟶ (d', e)))
    rw [← curry_natural_left, ← curry_natural_right]
    congr 1
    rw [Category.assoc, ← φ.naturality]
    simp only [BraidedCategory.braiding_naturality_right_assoc, externalProductBifunctor_obj_obj,
      externalProductBifunctor_obj_map, CategoryTheory.Functor.map_id, whiskerLeft_id,
      Category.comp_id]
  refine ⟨{ app := fun d => end_.lift (f d) (hf d)
            naturality := fun d d' u => end_.hom_ext fun e => ?_ },
    fun d e => end_.lift_π (f d) (hf d) e,
    fun ψ hψ => NatTrans.ext (funext fun d => end_.hom_ext fun e =>
      (hψ d e).trans (end_.lift_π (f d) (hf d) e).symm)⟩
  have lhs : (X.map u ≫ end_.lift (f d') (hf d')) ≫
      end_.π (Y.functionDiagram.obj ((Functor.curry.obj Z).obj d')) e = X.map u ≫ f d' e := by
    rw [Category.assoc, end_.lift_π]
  have rhs : (end_.lift (f d) (hf d) ≫
      end_.map (Y.functionDiagram.map ((Functor.curry.obj Z).map u))) ≫
        end_.π (Y.functionDiagram.obj ((Functor.curry.obj Z).obj d')) e =
      f d e ≫ ((Y.functionDiagram.map ((Functor.curry.obj Z).map u)).app (op e)).app e := by
    rw [Category.assoc, end_.map_π, end_.lift_π_assoc]
  exact lhs.trans ((hnat d d' u e).trans rhs.symm)

omit [BraidedCategory V] in
/-- Degenerate case: the external function `D`-space into a trivial `(D × D)`-space is trivial,
`F̄(Y, ∗) = ∗`.
Catalogue: ht-con-day-convolution-external-form. -/
theorem externalIhom_isTerminal (Y : D ⥤ V) (Z : D × D ⥤ V)
    (hZ : ∀ d e, IsTerminal (Z.obj (d, e))) (d : D) :
    Nonempty (IsTerminal ((Y.externalIhom Z).obj d)) := by
  have key : ∀ (W A T : V), IsTerminal T → ∀ f g : W ⟶ (A ⟶[V] T), f = g :=
    fun W A T hT f g => uncurry_injective (hT.hom_ext _ _)
  exact ⟨IsTerminal.ofUniqueHom
    (fun W => end_.lift (fun e => curry ((hZ d e).from (Y.obj e ⊗ W)))
      (fun ⦃_ _⦄ _ => by apply key; exact hZ _ _))
    (fun W m => end_.hom_ext fun e => by apply key; exact hZ _ _)⟩

omit [BraidedCategory V] in
/-- Functoriality in `d`: a map `u : d ⟶ d'` acts on `F̄(Y, Z)` through the first variable of
`Z`, on the `e`-th end projection by `[Y(e), Z(u, e)] : [Y(e), Z(d, e)] → [Y(e), Z(d', e)]`.
Catalogue: ht-con-day-convolution-external-form. -/
theorem externalIhom_map_π (Y : D ⥤ V) (Z : D × D ⥤ V) {d d' : D} (u : d ⟶ d') (e : D) :
    (Y.externalIhom Z).map u ≫ end_.π (Y.functionDiagram.obj ((Functor.curry.obj Z).obj d')) e =
      end_.π (Y.functionDiagram.obj ((Functor.curry.obj Z).obj d)) e ≫
        (ihom (Y.obj e)).map (Z.map ((u, 𝟙 e) : (d, e) ⟶ (d', e))) :=
  end_.map_π _ e

variable [MonoidalCategory D]

/-- The adjunction (21.7) as a lifting property: every `φ : X ∧ Y ⟶ Z` has a unique
`ψ : X ⟶ F(Y, Z)` whose component at `d`, projected to `[Y(e), Z(d □ e)]`, is the adjoint of
`Y(e) ⊗ X(d) ≅ X(d) ⊗ Y(e) → (X ∧ Y)(d □ e) --φ--> Z(d □ e)`.
Catalogue: ht-con-internal-function-d-space-and-the-closed-symmetric-monoidal. -/
theorem dayConvolutionIhom_existsUnique_lift (X Y Z : D ⥤ V)
    [(tensor D).HasPointwiseLeftKanExtension (X ⊠ Y)] (φ : X.dayConvolution Y ⟶ Z) :
    ∃! ψ : X ⟶ Y.dayConvolutionIhom Z, ∀ d e,
      ψ.app d ≫ end_.π (Y.functionDiagram.obj ((Functor.curry.obj (tensor D ⋙ Z)).obj d)) e =
        curry ((β_ (Y.obj e) (X.obj d)).hom ≫
          ((tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)).app (d, e) ≫ φ.app (d ⊗ e)) :=
  externalIhom_existsUnique_lift X Y (tensor D ⋙ Z)
    ((tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y) ≫ Functor.whiskerLeft (tensor D) φ)

/-- The adjunction (21.7) for an internal smash product `X ∧ Y` of continuous functors.
Catalogue: ht-con-internal-function-d-space-and-the-closed-symmetric-monoidal. -/
theorem smashProduct_existsUnique_lift [∀ d e : D, TopologicalSpace (d ⟶ e)]
    [∀ a b : V, TopologicalSpace (a ⟶ b)] {X Y : D ⥤ V} (P : Functor.SmashProduct X Y) (Z : D ⥤ V)
    (φ : P.obj ⟶ Z) :
    ∃! ψ : X ⟶ Y.dayConvolutionIhom Z, ∀ d e,
      ψ.app d ≫ end_.π (Y.functionDiagram.obj ((Functor.curry.obj (tensor D ⋙ Z)).obj d)) e =
        curry ((β_ (Y.obj e) (X.obj d)).hom ≫ P.unit.app (d, e) ≫ φ.app (d ⊗ e)) :=
  externalIhom_existsUnique_lift X Y (tensor D ⋙ Z) (P.unit ≫ Functor.whiskerLeft (tensor D) φ)

omit [BraidedCategory V] in
/-- Degenerate case: the function `D`-space into the trivial `D`-space is trivial,
`F(Y, ∗) = ∗`.
Catalogue: ht-con-internal-function-d-space-and-the-closed-symmetric-monoidal. -/
theorem dayConvolutionIhom_isTerminal (Y Z : D ⥤ V) (hZ : ∀ d, IsTerminal (Z.obj d)) (d : D) :
    Nonempty (IsTerminal ((Y.dayConvolutionIhom Z).obj d)) := by
  have key : ∀ (W A T : V), IsTerminal T → ∀ f g : W ⟶ (A ⟶[V] T), f = g :=
    fun W A T hT f g => uncurry_injective (hT.hom_ext _ _)
  exact ⟨IsTerminal.ofUniqueHom
    (fun W => end_.lift (fun e => curry ((hZ (d ⊗ e)).from (Y.obj e ⊗ W)))
      (fun ⦃_ _⦄ _ => by apply key; exact hZ _))
    (fun W m => end_.hom_ext fun e => by apply key; exact hZ _)⟩

omit [BraidedCategory V] [MonoidalClosed V] [∀ F : Dᵒᵖ ⥤ D ⥤ V, HasEnd F] in
/-- The universal property (21.5): maps `X ∧ Y ⟶ Z` are the maps `X ⊠ Y ⟶ Z ∘ □`, through the
universal map `X(e) ⊗ Y(f) → (X ∧ Y)(e □ f)`.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
theorem dayConvolution_existsUnique_desc (X Y Z : D ⥤ V)
    [(tensor D).HasPointwiseLeftKanExtension (X ⊠ Y)] (α : X ⊠ Y ⟶ tensor D ⋙ Z) :
    ∃! φ : X.dayConvolution Y ⟶ Z,
      (tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y) ≫ Functor.whiskerLeft (tensor D) φ = α := by
  let e := Functor.homEquivOfIsLeftKanExtension (X.dayConvolution Y)
    ((tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)) Z
  refine ⟨e.symm α, e.apply_symm_apply α, fun φ h => ?_⟩
  rw [← h]
  exact (e.symm_apply_apply φ).symm

omit [BraidedCategory V] [MonoidalClosed V] [∀ F : Dᵒᵖ ⥤ D ⥤ V, HasEnd F] in
/-- Agreement with Mathlib: `X ∧ Y` with the universal map `X ⊠ Y ⟶ (X ∧ Y) ∘ □` is a Day
convolution of `X` and `Y` in Mathlib's sense (`DayConvolution X Y`), so Mathlib's `X ⊛ Y` is
`X ∧ Y`.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
theorem dayConvolution_isDayConvolution (X Y : D ⥤ V)
    [(tensor D).HasPointwiseLeftKanExtension (X ⊠ Y)] :
    ∃ h : DayConvolution X Y, h.convolution = X.dayConvolution Y :=
  ⟨{ convolution := X.dayConvolution Y
     unit := (tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)
     isPointwiseLeftKanExtensionUnit :=
       (tensor D).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (X ⊠ Y) }, rfl⟩

end Function

section SmashProduct

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
  {V : Type u₂} [Category.{v₂} V] [MonoidalCategory V] [∀ a b : V, TopologicalSpace (a ⟶ b)]

/-- Internal smash products are unique up to an isomorphism that respects the universal maps. -/
theorem exists_smashProduct_iso {X Y : D ⥤ V} (P Q : Functor.SmashProduct X Y) :
    ∃ e : P.obj ≅ Q.obj, P.unit ≫ Functor.whiskerLeft (tensor D) e.hom = Q.unit := by
  obtain ⟨φ, hφ, -⟩ := P.existsUnique_desc Q.obj Q.continuousOnHoms Q.unit
  obtain ⟨ψ, hψ, -⟩ := Q.existsUnique_desc P.obj P.continuousOnHoms P.unit
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ⟩
  · refine (P.existsUnique_desc _ P.continuousOnHoms P.unit).unique ?_ ?_
    · rw [Functor.whiskerLeft_comp, reassoc_of% hφ, hψ]
    · rw [Functor.whiskerLeft_id', Category.comp_id]
  · refine (Q.existsUnique_desc _ Q.continuousOnHoms Q.unit).unique ?_ ?_
    · rw [Functor.whiskerLeft_comp, reassoc_of% hψ, hφ]
    · rw [Functor.whiskerLeft_id', Category.comp_id]

end SmashProduct

section Representable

open DiagramSpectra

attribute [local instance] mapTopology

variable {D : Type u₁} [Category.{v₁} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]

/-- The functor `e ↦ D(d, e)` of a category `D` with a continuous composition. -/
def representable (hD : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2) (d : D) :
    D ⥤ TopCat.{v₁} where
  obj e := TopCat.of (d ⟶ e)
  map g := TopCat.ofHom ⟨fun f => f ≫ g, (hD _ _ _).comp (continuous_id.prodMk continuous_const)⟩
  map_id e := by
    ext f
    exact Category.comp_id (f : d ⟶ e)
  map_comp {e _ _} g h := by
    ext f
    exact (Category.assoc (f : d ⟶ e) g h).symm

/-- It is continuous. -/
theorem continuousOnHoms_representable
    (hD : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2) (d : D) :
    (representable hD d).ContinuousOnHoms := fun a b =>
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
    ((hD d a b).comp continuous_swap))

variable [MonoidalCategory D]

/-- **The internal smash product of representable functors**: `D(d, -) ∧ D(e, -)` exists and is
`D(d □ e, -)`, for a topological category `D` whose product `□` is continuous. -/
theorem exists_smashProduct_representable
    (hD : ∀ a b c : D, Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2)
    (hT : ∀ a b c d : D, Continuous fun p : (a ⟶ b) × (c ⟶ d) => p.1 ⊗ₘ p.2) (d e : D) :
    ∃ P : Functor.SmashProduct (representable hD d) (representable hD e),
      P.obj = representable hD (d ⊗ e) := by
  refine ⟨{ obj := representable hD (d ⊗ e)
            continuousOnHoms := continuousOnHoms_representable hD _
            unit :=
              { app p := TopCat.ofHom ⟨fun f : (d ⟶ p.1) × (e ⟶ p.2) => f.1 ⊗ₘ f.2, hT _ _ _ _⟩
                naturality p q g := ?_ }
            existsUnique_desc Z hZ α := ?_ }, rfl⟩
  · ext f
    exact (tensorHom_comp_tensorHom (f : (d ⟶ p.1) × (e ⟶ p.2)).1
      (f : (d ⟶ p.1) × (e ⟶ p.2)).2 g.1 g.2).symm
  · let z : Z.obj (d ⊗ e) := (α.app (d, e)).hom ((𝟙 d, 𝟙 e) : (d ⟶ d) × (e ⟶ e))
    refine ⟨{ app a := TopCat.ofHom ⟨fun h : d ⊗ e ⟶ a => (Z.map h).hom z,
                (continuous_eval_const z).comp
                  (continuous_induced_dom.comp (hZ (d ⊗ e) a))⟩
              naturality a b g := ?_ }, ?_, fun φ hφ => ?_⟩
    · ext h
      exact congrArg (fun k => k.hom z) (Z.map_comp (h : d ⊗ e ⟶ a) g)
    · ext p f
      have h := congrArg (fun k => k.hom ((𝟙 d, 𝟙 e) : (d ⟶ d) × (e ⟶ e)))
        (α.naturality (((f : (d ⟶ p.1) × (e ⟶ p.2)).1, (f : (d ⟶ p.1) × (e ⟶ p.2)).2) : (d, e) ⟶ p))
      refine h.symm.trans (congrArg (α.app p).hom ?_)
      exact Prod.ext (Category.id_comp _) (Category.id_comp _)
    · ext a h
      have h1 : (φ.app (d ⊗ e)).hom (𝟙 d ⊗ₘ 𝟙 e) = z :=
        congrArg (fun k => (k.app (d, e)).hom ((𝟙 d, 𝟙 e) : (d ⟶ d) × (e ⟶ e))) hφ
      have h2 : (φ.app a).hom (𝟙 (d ⊗ e) ≫ (h : d ⊗ e ⟶ a)) =
          (Z.map (h : d ⊗ e ⟶ a)).hom ((φ.app (d ⊗ e)).hom (𝟙 (d ⊗ e))) :=
        congrArg (fun k => k.hom (𝟙 (d ⊗ e))) (φ.naturality (h : d ⊗ e ⟶ a))
      rw [id_tensorHom_id] at h1
      exact (congrArg (φ.app a).hom (Category.id_comp (h : d ⊗ e ⟶ a)).symm).trans
        (h2.trans (congrArg (Z.map (h : d ⊗ e ⟶ a)).hom h1))

/-- **The internal smash product of `I(V, -)` and `I(W, -)`** is `I(V ⊕ W, -)`, for the category `I`
of inner product spaces with its topology. -/
theorem exists_smashProduct_isometries (V W : LinearIsometryEquivCat.{u}) :
    ∃ (X Y : LinearIsometryEquivCat.{u} ⥤ TopCat.{u}) (P : Functor.SmashProduct X Y),
      (∀ E, X.obj E = TopCat.of (V ⟶ E)) ∧ (∀ E, Y.obj E = TopCat.of (W ⟶ E)) ∧
        ∀ E, P.obj.obj E = TopCat.of (V ⊗ W ⟶ E) := by
  obtain ⟨P, hP⟩ := exists_smashProduct_representable (D := LinearIsometryEquivCat.{u})
    (fun a b c => continuous_isometry fun x => continuous_isometry_apply.comp
      (continuous_snd.prodMk (continuous_isometry_apply.comp
        (continuous_fst.prodMk continuous_const))))
    (fun a b c d => continuous_isometry fun x : WithLp 2 (a.carrier × c.carrier) =>
      (WithLp.prod_continuous_toLp 2 _ _).comp
        ((continuous_isometry_apply.comp (continuous_fst.prodMk continuous_const)).prodMk
          (continuous_isometry_apply.comp (continuous_snd.prodMk continuous_const)))) V W
  exact ⟨_, _, P, fun _ => rfl, fun _ => rfl, fun E => by rw [hP]; rfl⟩

/-- The discrete set of subspaces of an inner product space. -/
structure Subspaces (V : LinearIsometryEquivCat.{0}) : Type 1 where
  /-- The subspace. -/
  space : Submodule ℝ V.carrier

instance (V : LinearIsometryEquivCat.{0}) : TopologicalSpace (Subspaces V) := ⊥

instance (V : LinearIsometryEquivCat.{0}) : DiscreteTopology (Subspaces V) := ⟨rfl⟩

/-- The functor `V ↦ Subspaces V` on `I`, which is not continuous. -/
def subspaces : LinearIsometryEquivCat.{0} ⥤ TopCat.{1} where
  obj V := TopCat.of (Subspaces V)
  map g := TopCat.ofHom ⟨fun s => ⟨s.space.map (isometry g).toLinearEquiv.toLinearMap⟩,
    continuous_of_discreteTopology⟩
  map_id V := by
    ext s
    exact congrArg Subspaces.mk (Submodule.map_id _)
  map_comp f g := by
    ext s
    exact congrArg Subspaces.mk (Submodule.map_comp (isometry f).toLinearEquiv.toLinearMap
      (isometry g).toLinearEquiv.toLinearMap _)

/-- The subspace `V ⊕ 0` of `V ⊕ W`. -/
def firstSummand (V W : LinearIsometryEquivCat.{0}) :
    Submodule ℝ (WithLp 2 (V.carrier × W.carrier)) :=
  LinearMap.ker (LinearMap.snd ℝ V.carrier W.carrier ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap)

/-- The constant functor at a point on `I`. -/
abbrev point : LinearIsometryEquivCat.{0} ⥤ TopCat.{1} :=
  (Functor.const _).obj (TopCat.of PUnit.{2})

/-- The transformation with the values `V ⊕ 0`. -/
noncomputable def firstSummands : point ⊠ point ⟶ tensor LinearIsometryEquivCat.{0} ⋙ subspaces where
  app p := TopCat.ofHom ⟨fun _ => ⟨firstSummand p.1 p.2⟩, continuous_const⟩
  naturality p q f := by
    ext x
    refine congrArg Subspaces.mk (Submodule.ext fun w => ?_)
    refine Iff.trans ?_ Submodule.mem_map.symm
    constructor
    · intro hw
      refine ⟨WithLp.toLp 2 ((isometry f.1).symm w.fst, 0), rfl, ?_⟩
      change WithLp.toLp 2 (isometry f.1 ((isometry f.1).symm w.fst), isometry f.2 0) = w
      have hw' : w.snd = 0 := hw
      rw [LinearIsometryEquiv.apply_symm_apply, map_zero, ← hw']
      rfl
    · rintro ⟨v, hv, rfl⟩
      have hv' : v.snd = 0 := hv
      change isometry f.2 v.snd = 0
      rw [hv', map_zero]

/-- A line of the plane does not depend continuously on a rotation, for the discrete topology. -/
theorem not_continuous_turn_line {z : ℂ} (hz : z ≠ 0) :
    ¬ Continuous fun t : ℝ => (subspaces.map (turn t)).hom ⟨ℝ ∙ z⟩ := by
  intro h
  have : DiscreteTopology (subspaces.obj ⟨ℂ⟩) := inferInstanceAs (DiscreteTopology (Subspaces ⟨ℂ⟩))
  have h₁ : (ℝ ∙ z).map (isometry (turn (Real.pi / 2))).toLinearEquiv.toLinearMap =
      (ℝ ∙ z).map (isometry (turn 0)).toLinearEquiv.toLinearMap :=
    congrArg Subspaces.space (PreconnectedSpace.constant inferInstance h)
  have h₂ : (Circle.exp (Real.pi / 2) : ℂ) * z ∈
      (ℝ ∙ z).map (isometry (turn 0)).toLinearEquiv.toLinearMap := by
    rw [← h₁]
    exact ⟨z, Submodule.mem_span_singleton_self z, rotation_apply _ _⟩
  obtain ⟨w, hw, hw'⟩ := h₂
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h₃ : (Circle.exp 0 : ℂ) * (c • z) = (Circle.exp (Real.pi / 2) : ℂ) * z :=
    (rotation_apply _ _).symm.trans hw'
  rw [Complex.real_smul, ← mul_assoc] at h₃
  have h₄ := congrArg Complex.im (mul_right_cancel₀ hz h₃)
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im (Real.pi / 2)] at h₄
  simp at h₄

/-- **The Day convolution ignores the topology of `D`**: on the category `I` of inner product spaces
that of two continuous functors, constant at a point, is not continuous. -/
theorem not_continuousOnHoms_dayConvolution :
    point.ContinuousOnHoms ∧ ¬ (point.dayConvolution point).ContinuousOnHoms := by
  refine ⟨fun _ _ => continuous_const, fun h => ?_⟩
  let u := (tensor LinearIsometryEquivCat.{0}).pointwiseLeftKanExtensionUnit (point ⊠ point)
  let β := (point.dayConvolution point).descOfIsLeftKanExtension u subspaces firstSummands
  let V : LinearIsometryEquivCat.{0} := ⟨ℝ⟩
  let ψ : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ :=
    (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr (by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_eq_card_basis Complex.basisOneI]
      simp))
  let x : (point.dayConvolution point).obj ⟨ℂ⟩ :=
    ((point.dayConvolution point).map (show V ⊗ V ⟶ ⟨ℂ⟩ from ψ)).hom
      ((u.app (V, V)).hom ((PUnit.unit, PUnit.unit) : PUnit × PUnit))
  have hx : (β.app ⟨ℂ⟩).hom x = ⟨ℝ ∙ ψ (WithLp.toLp 2 (1, 0))⟩ := by
    have h₁ : (β.app ⟨ℂ⟩).hom x = (subspaces.map (show V ⊗ V ⟶ ⟨ℂ⟩ from ψ)).hom
        ((β.app (V ⊗ V)).hom ((u.app (V, V)).hom ((PUnit.unit, PUnit.unit) : PUnit × PUnit))) :=
      congrArg (fun f => f.hom ((u.app (V, V)).hom ((PUnit.unit, PUnit.unit) : PUnit × PUnit)))
        (β.naturality (show V ⊗ V ⟶ ⟨ℂ⟩ from ψ))
    have h₂ : (β.app (V ⊗ V)).hom ((u.app (V, V)).hom ((PUnit.unit, PUnit.unit) : PUnit × PUnit)) =
        ⟨firstSummand V V⟩ :=
      congrArg (fun f => f.hom ((PUnit.unit, PUnit.unit) : PUnit × PUnit))
        ((point.dayConvolution point).descOfIsLeftKanExtension_fac_app u subspaces firstSummands
          (V, V))
    have h₃ : firstSummand V V = ℝ ∙ (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := by
      ext v
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hv' : v.snd = 0 := hv
        exact ⟨v.fst, (WithLp.equiv 2 (ℝ × ℝ)).injective (Prod.ext (mul_one _)
          ((mul_zero _).trans hv'.symm))⟩
      · rintro ⟨c, rfl⟩
        exact mul_zero c
    rw [h₁, h₂, h₃]
    exact congrArg Subspaces.mk ((Submodule.map_span _ _).trans
      (congrArg (Submodule.span ℝ) Set.image_singleton))
  refine not_continuous_turn_line (z := ψ (WithLp.toLp 2 (1, 0))) ?_ ?_
  · rw [Ne, ψ.map_eq_zero_iff]
    intro h0
    exact one_ne_zero (congrArg (fun v : WithLp 2 (ℝ × ℝ) => v.fst) h0)
  · rw [← hx]
    have hc : Continuous fun t : ℝ => ((point.dayConvolution point).map (turn t)).hom x :=
      (continuous_eval_const x).comp (continuous_induced_dom.comp ((h ⟨ℂ⟩ ⟨ℂ⟩).comp continuous_turn))
    exact ((β.app ⟨ℂ⟩).hom.continuous.comp hc).congr fun t =>
      congrArg (fun f => f.hom x) (β.naturality (turn t))

end Representable

section Types

variable {D : Type} [SmallCategory D] [MonoidalCategory D]

/-- Degenerate case: the smash product of the empty `D`-space with any `D`-space is empty at
every level (`∅ ∧ Y = ∅`).
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
theorem dayConvolution_isEmpty (X Y : D ⥤ Type) (hX : ∀ d, IsEmpty (X.obj d)) (d : D) :
    IsEmpty ((X.dayConvolution Y).obj d) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨j, y, -⟩ := Types.jointly_surjective' (F := CostructuredArrow.proj (tensor D) d ⋙ X ⊠ Y) z
  exact (hX j.left.1).false (CartesianMonoidalCategory.fst (X.obj j.left.1) (Y.obj j.left.2) y)

/-- Points `x ∈ X(e)`, `y ∈ Y(f)` give a point of `(X ∧ Y)(e □ f)`, the image of `(x, y)` under
the universal map: the smash product is not levelwise.
Catalogue: ht-con-internal-smash-product-of-diagram-spaces-day-convolution. -/
theorem dayConvolution_nonempty (X Y : D ⥤ Type) {e f : D} (x : X.obj e) (y : Y.obj f) :
    Nonempty ((X.dayConvolution Y).obj (e ⊗ f)) :=
  ⟨((tensor D).pointwiseLeftKanExtensionUnit (X ⊠ Y)).app (e, f) (x, y)⟩

end Types

section Monad

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [(CommMon.forget C).IsRightAdjoint]

/-- The isomorphism `C(∗) ≅ S`: on the initial object the monad `C` is the unit (the free commutative
monoid on no generators is the unit `S`).
Catalogue: ht-def-the-commutative-algebra-monad-c-on-d-spectra-s-algebra-termi. -/
theorem symmetricAlgebraMonad_obj_initial [HasInitial C] :
    Nonempty ((CommMon.symmetricAlgebraMonad C).obj (⊥_ C) ≅ 𝟙_ C) := by
  have : (CommMon.symmetricAlgebra C).IsLeftAdjoint :=
    (Adjunction.ofIsRightAdjoint (CommMon.forget C)).isLeftAdjoint
  have h : IsInitial ((CommMon.symmetricAlgebra C).obj (⊥_ C)) :=
    IsInitial.isInitialObj _ _ initialIsInitial
  exact ⟨(CommMon.forget C).mapIso (h.uniqueUpToIso (IsInitial.ofUnique (CommMon.trivial C)))⟩

/-- On a `C`-algebra `a : CA → A` the product `A ⊗ A → CA ⊗ CA → CA → A` induced through the
unit is commutative: `C`-algebras are commutative.
Catalogue: ht-def-the-commutative-algebra-monad-c-on-d-spectra-s-algebra-termi. -/
theorem symmetricAlgebraMonad_algebra_mul_comm (A : (CommMon.symmetricAlgebraMonad C).Algebra) :
    (β_ A.A A.A).hom ≫ ((CommMon.symmetricAlgebraMonad C).η.app A.A ⊗ₘ
      (CommMon.symmetricAlgebraMonad C).η.app A.A) ≫
        MonObj.mul (X := ((CommMon.symmetricAlgebra C).obj A.A).X) ≫ A.a =
    ((CommMon.symmetricAlgebraMonad C).η.app A.A ⊗ₘ
      (CommMon.symmetricAlgebraMonad C).η.app A.A) ≫
        MonObj.mul (X := ((CommMon.symmetricAlgebra C).obj A.A).X) ≫ A.a := by
  rw [← BraidedCategory.braiding_naturality_assoc]
  congr 1
  exact (reassoc_of% (IsCommMonObj.mul_comm ((CommMon.symmetricAlgebra C).obj A.A).X)) A.a

end Monad

end CommAlgebraSanity
