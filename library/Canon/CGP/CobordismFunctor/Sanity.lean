/-
Tests of the functors on the category of decorated cobordisms.
-/
import Canon.CGP.CobordismFunctor
import Canon.CGP.CobordismGluing.Sanity
import Canon.CGP.Cylinder.Sanity
import Canon.CGP.StructureCylinder.Sanity
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.CategoryTheory.UnitTwist
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.CGP.UnderlyingBordism
import Canon.Lemmas.CGP.VanishingPeriod
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the functors on the category of decorated cobordisms

The tests of `CGP.IsCobordismFunctor` and `CGP.IsMonoidalCobordismFunctor`.

* Real examples: the constant functors, and the functor to the oriented bordism category of
  surfaces which forgets the decorations, with its values on the structure cylinders; it is
  monoidal with identities as coherence isomorphisms.
* Failing examples: a constant map whose value is not an identity, a map which respects
  diffeomorphisms and identity cylinders but not the gluing of two empty cobordisms, the
  constant functor at the unit with a unit isomorphism which is not the identity, the
  constant functor at the unit with products which satisfy the associativity and unit conditions
  but are not natural, the colouring theory with products which are natural and satisfy the
  unit conditions but are not associative, and the powers of an automorphism of the unit by the
  weights, which satisfy all these conditions but respect no gluing with a Maslov index.
* The monoidal structures on the constant functor at the unit with the identity as unit
  isomorphism: the normalised 2-cocycles for the disjoint union, with values in the
  automorphisms of the unit, which take the same value on the two ends of every disjoint union
  of decorated cobordisms.
* Properties: two mapping cylinders of one diffeomorphism have the same image; a functor from
  `Cob` followed by a functor of Mathlib is a functor from `Cob`, and a monoidal functor from
  `Cob` followed by a monoidal functor of Mathlib is monoidal.
-/

namespace CGP.CobordismFunctorSanity

open BordismB CategoryTheory

variable {r : ℕ} [NeZero r]

section Functor

variable {C : Type*} [Category C]

/-- The constant map at an object `X`, with a constant value `e` on decorated cobordisms, is a
functor from `Cob` exactly when `e` is the identity of `X`: the constant functors are examples,
and a constant map whose value is not an identity fails. -/
theorem isCobordismFunctor_const_iff (X : C) (e : X ⟶ X) :
    IsCobordismFunctor (r := r) (fun _ => X) (fun _ => e) ↔ e = 𝟙 X := by
  constructor
  · intro h
    obtain ⟨I, hI⟩ := CylinderSanity.exists_isMappingCylinder_refl
      (DecoratedSurface.empty r)
    exact h.map_id _ I hI
  · rintro rfl
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => (Category.comp_id _).symm⟩

/-- Real example: forgetting the decorations is a functor from `Cob` to the oriented bordism
category of surfaces.  It sends a decorated surface to its surface and a decorated cobordism to
the class of its collared bordism. -/
theorem isCobordismFunctor_toBordism :
    IsCobordismFunctor (r := r) (fun S => S.surface) (fun M => Hom.mk M.toBordismB) where
  map_congr _ _ h := h.mk_toBordism_eq
  map_id S _ hI := hI.mk_toBordism_eq (preserves_refl S.surface)
  map_comp _ _ _ h := h.mk_toBordism_eq

open scoped Manifold ContDiff in
/-- Two mapping cylinders of one diffeomorphism of decorated surfaces have the same image under
a functor from `Cob`. -/
theorem map_eq_of_isMappingCylinder {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    (h : IsCobordismFunctor obj map) {S T : DecoratedSurface r}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {M M' : DecoratedCobordism S T}
    (hM : M.IsMappingCylinder f) (hM' : M'.IsMappingCylinder f) : map M = map M' :=
  h.map_congr M M' (hM.isDiffeomorphic hM')

/-- A functor from `Cob` followed by a functor of Mathlib is a functor from `Cob`. -/
theorem isCobordismFunctor_comp {D : Type*} [Category D] {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    (h : IsCobordismFunctor obj map) (G : C ⥤ D) :
    IsCobordismFunctor (fun S => G.obj (obj S)) (fun M => G.map (map M)) where
  map_congr M M' hM := congrArg G.map (h.map_congr M M' hM)
  map_id S I hI := by rw [h.map_id S I hI, G.map_id]
  map_comp M₁ M₂ X hX := by rw [h.map_comp M₁ M₂ X hX, G.map_comp]

/-- Failing example: in the category with one object whose morphisms are the natural numbers
under multiplication, the constant map with the value `0` is not a functor from `Cob`, although
`0` is its own square: the image of an identity cylinder is not the identity `1`. -/
theorem not_isCobordismFunctor_const_zero :
    ¬ IsCobordismFunctor (r := r) (fun _ => SingleObj.star ℕ) (fun _ => (0 : ℕ)) :=
  fun h => zero_ne_one ((isCobordismFunctor_const_iff (SingleObj.star ℕ) (0 : ℕ)).1 h)

/-- Failing example: in the same category, the map which sends a decorated cobordism to `1` if
its weight is `0` and to `0` otherwise is constant on diffeomorphism classes and sends identity
cylinders to the identity, but it is not a functor from `Cob`: the empty decorated cobordisms of
weights `1` and `-1` glue to the one of weight `0`. -/
theorem not_isCobordismFunctor_weight_eq_zero :
    ¬ IsCobordismFunctor (r := r) (fun _ => SingleObj.star ℕ)
      (fun M => (if M.weight = 0 then 1 else 0 : ℕ)) := fun h =>
  one_ne_zero (h.map_comp _ _ _ (DecoratedCobordism.isGluing_empty 1 (-1)))

/-- The functor which forgets the decorations tells decorated cobordisms apart: it sends a
mapping cylinder of the exchange of two copies of a nonempty decorated surface `T` to the
braiding of the bordism category, which is not the identity of `T ⊔ T`. -/
theorem mk_toBordism_ne_id_of_isMappingCylinder_sumComm (T : DecoratedSurface r)
    [Nonempty T.surface.carrier] (B : DecoratedCobordism (T.sum T) (T.sum T))
    (hB : B.IsMappingCylinder (ClosedOrientedManifold.sumComm T.surface T.surface)) :
    Hom.mk B.toBordismB ≠ 𝟙 (T.sum T).surface := fun h =>
  Hom.ofDiffeo_sumComm_ne_id T.surface
    ((hB.mk_toBordism_eq (ClosedOrientedManifold.preserves_sumComm _ _)).symm.trans h)

end Functor

section Monoidal

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The constant functor at the unit object, with the unitor of the unit as product, is monoidal
with the unit isomorphism `a` exactly when `a` is the identity: with the identity it is an
example, and every other automorphism of the unit fails the unit conditions. -/
theorem isMonoidalCobordismFunctor_const_iff (a : 𝟙_ C ≅ 𝟙_ C) :
    IsMonoidalCobordismFunctor (r := r) (fun _ => 𝟙_ C) (fun _ => 𝟙 (𝟙_ C))
      (fun _ _ => λ_ (𝟙_ C)) a ↔ a = Iso.refl (𝟙_ C) := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := StructureCylinderSanity.exists_isLeftUnitor (DecoratedSurface.empty r)
    have h1 := h.left_unitality _ L hL
    rw [Category.comp_id, unitors_equal, rightUnitor_naturality] at h1
    exact Iso.ext ((cancel_epi (ρ_ (𝟙_ C)).hom).1 ((Category.comp_id _).trans h1)).symm
  · rintro rfl
    refine ⟨(isCobordismFunctor_const_iff _ _).2 rfl, ?_, ?_, ?_, ?_⟩
    · intros
      simp
    · intros
      simp [unitors_equal]
    · intros
      simp
    · intros
      simp [unitors_equal]

/-- The monoidal structures on the constant functor at the unit whose unit isomorphism is the
identity: the product `μ S T`, the unitor of the unit followed by an automorphism `c S T` of the
unit, makes the constant functor monoidal exactly when `c` is a 2-cocycle for the disjoint
union (the associativity condition), is the identity when one of the two surfaces is the empty
surface (the two unit conditions), and takes the same value on the sources and on the targets of
every two decorated cobordisms which have a disjoint union (the naturality). -/
theorem isMonoidalCobordismFunctor_const_leftUnitor_trans_iff
    (c : DecoratedSurface r → DecoratedSurface r → (𝟙_ C ≅ 𝟙_ C)) :
    IsMonoidalCobordismFunctor (r := r) (fun _ => 𝟙_ C) (fun _ => 𝟙 (𝟙_ C))
        (fun S T => λ_ (𝟙_ C) ≪≫ c S T) (Iso.refl (𝟙_ C)) ↔
      (∀ S T U : DecoratedSurface r, c S T ≪≫ c (S.sum T) U = c T U ≪≫ c S (T.sum U)) ∧
      (∀ S : DecoratedSurface r, c (DecoratedSurface.empty r) S = Iso.refl (𝟙_ C) ∧
        c S (DecoratedSurface.empty r) = Iso.refl (𝟙_ C)) ∧
      ∀ {S T S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
        (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
        M.IsDisjointUnion M' X → c S S' = c T T' := by
  have hcancel : ∀ b : 𝟙_ C ≅ 𝟙_ C, (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ b.hom →
      b = Iso.refl (𝟙_ C) := fun b hb =>
    Iso.ext ((cancel_epi (λ_ (𝟙_ C)).hom).1 (hb.symm.trans (Category.comp_id _).symm))
  constructor
  · intro h
    refine ⟨fun S T U => ?_, fun S => ⟨?_, ?_⟩, fun {S T S' T'} M M' X hX => ?_⟩
    · obtain ⟨A, hA⟩ := StructureCylinderSanity.exists_isAssociator S T U
      have h1 := h.associativity S T U A hA
      simp only [Iso.trans_hom, Category.comp_id] at h1
      exact Iso.ext ((leftUnitor_comp_whiskerRight_comp_eq_iff _ _ _ _).1 h1)
    · obtain ⟨L, hL⟩ := StructureCylinderSanity.exists_isLeftUnitor S
      have h1 := h.left_unitality S L hL
      exact hcancel _ (by simpa using h1)
    · obtain ⟨R, hR⟩ := StructureCylinderSanity.exists_isRightUnitor S
      have h1 := h.right_unitality S R hR
      exact hcancel _ (by simpa [unitors_equal] using h1)
    · have h1 := h.μ_natural M M' X hX
      exact Iso.ext ((cancel_epi (λ_ (𝟙_ C)).hom).1 (by simpa using h1.symm))
  · rintro ⟨hA, hU, hN⟩
    refine ⟨(isCobordismFunctor_const_iff _ _).2 rfl, fun M M' X hX => ?_, fun S T U A _ => ?_,
      fun S L _ => ?_, fun S R _ => ?_⟩
    · simp [hN M M' X hX]
    · simp only [Iso.trans_hom, Category.comp_id]
      exact (leftUnitor_comp_whiskerRight_comp_eq_iff _ _ _ _).2
        (congrArg Iso.hom (hA S T U))
    · simp [(hU S).1]
    · simp [(hU S).2, unitors_equal]

/-- Failing example for naturality alone: in a monoidal category whose unit has an automorphism
`a` other than the identity, there is a 2-cocycle `c` for the disjoint union, the identity when
one of the two surfaces is the empty surface, for which the constant functor at the unit is not
monoidal with the products `μ S T`, the unitor of the unit followed by `c S T`.  By
`isMonoidalCobordismFunctor_const_leftUnitor_trans_iff` these products satisfy the
associativity condition and the two unit conditions, and they are not natural.

Here `c S T` is `a` when the Lagrangian subspaces of both `S` and `T` have a torus with a
vanishing period, a continuous map from the torus `ℝ² / ℤ²` such that the first period of the
pull-backs vanishes on the Lagrangian subspace but not on every class, and the identity
otherwise.  The torus with the Lagrangian line of the second winding class has one, the torus
with the line of the first winding class plus `√2` times the second has none, and the cylinder
over the torus is a decorated cobordism between the two. -/
theorem exists_not_isMonoidalCobordismFunctor_of_ne_refl (a : 𝟙_ C ≅ 𝟙_ C)
    (ha : a ≠ Iso.refl (𝟙_ C)) :
    ∃ c : DecoratedSurface r → DecoratedSurface r → (𝟙_ C ≅ 𝟙_ C),
      ¬ IsMonoidalCobordismFunctor (r := r) (fun _ => 𝟙_ C) (fun _ => 𝟙 (𝟙_ C))
        (fun S T => λ_ (𝟙_ C) ≪≫ c S T) (Iso.refl (𝟙_ C)) ∧
      (∀ S T U : DecoratedSurface r, c S T ≪≫ c (S.sum T) U = c T U ≪≫ c S (T.sum U)) ∧
      ∀ S : DecoratedSurface r, c (DecoratedSurface.empty r) S = Iso.refl (𝟙_ C) ∧
        c S (DecoratedSurface.empty r) = Iso.refl (𝟙_ C) := by
  classical
  let P : DecoratedSurface r → Prop := fun S =>
    Manifold.FlatTorus.HasVanishingPeriod S.lagrangian
  have hP : ∀ S T : DecoratedSurface r, P (S.sum T) ↔ P S ∨ P T :=
    DecoratedSurface.hasVanishingPeriod_lagrangian_sum
  have hP0 : ¬ P (DecoratedSurface.empty r) :=
    Manifold.FlatTorus.not_hasVanishingPeriod_of_isEmpty _
  let c : DecoratedSurface r → DecoratedSurface r → (𝟙_ C ≅ 𝟙_ C) := fun S T =>
    if P S ∧ P T then a else Iso.refl (𝟙_ C)
  refine ⟨c, fun h => ?_, fun S T U => ?_, fun S => ⟨?_, ?_⟩⟩
  · have h2 : P _ := hasVanishingPeriod_lagrangian_lineTorus_windingClassTwo r
    have hX := (CobordismGluing.Sanity.isDisjointUnion_lineCylinder_iff (r := r)
      (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)
      Manifold.FlatTorus.windingClassOne_add_sqrt_two_smul_ne_zero
      (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)
      (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ) 0 0 0).2 (add_zero 0).symm
    have h1 : c _ _ = c _ _ :=
      ((isMonoidalCobordismFunctor_const_leftUnitor_trans_iff c).1 h).2.2 _ _ _ hX
    have e1 : c (lineTorus r _ Manifold.FlatTorus.windingClassOne_add_sqrt_two_smul_ne_zero)
        (lineTorus r _ (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)) = Iso.refl (𝟙_ C) :=
      if_neg fun h => not_hasVanishingPeriod_lagrangian_lineTorus_irrational r h.1
    have e2 : c (lineTorus r _ (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ))
        (lineTorus r _ (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)) = a :=
      if_pos ⟨h2, h2⟩
    exact ha (e2.symm.trans (h1.trans e1))
  · simp only [c, hP]
    by_cases hS : P S <;> by_cases hT : P T <;> by_cases hU : P U <;> simp [hS, hT, hU]
  · exact if_neg fun h => hP0 h.1
  · exact if_neg fun h => hP0 h.2

/-- Real example: forgetting the decorations is a monoidal functor from `Cob` to the oriented
bordism category of surfaces, whose tensor product is the disjoint union, with identities as
coherence isomorphisms. -/
theorem isMonoidalCobordismFunctor_toBordism :
    IsMonoidalCobordismFunctor (r := r) (fun S => S.surface) (fun M => Hom.mk M.toBordismB)
      (fun S T => Iso.refl (S.surface ⊗ T.surface))
      (Iso.refl (𝟙_ (BordismB.ClosedOrientedManifold 2))) where
  toIsCobordismFunctor := isCobordismFunctor_toBordism
  μ_natural M M' X h := by
    exact (Hom.comp_id _).trans (h.mk_toBordism_eq.symm.trans (Hom.id_comp _).symm)
  associativity S T U A hA := by
    have key : ∀ f : (S.surface ⊗ T.surface) ⊗ U.surface ⟶ S.surface ⊗ (T.surface ⊗ U.surface),
        f = (α_ S.surface T.surface U.surface).hom →
        𝟙 (S.surface ⊗ T.surface) ▷ U.surface ≫ 𝟙 ((S.surface ⊗ T.surface) ⊗ U.surface) ≫ f =
          (α_ S.surface T.surface U.surface).hom ≫ S.surface ◁ 𝟙 (T.surface ⊗ U.surface) ≫
            𝟙 (S.surface ⊗ (T.surface ⊗ U.surface)) := by
      rintro f rfl
      simp
    exact key _ (hA.mk_toBordism_eq (ClosedOrientedManifold.preserves_sumAssoc _ _ _))
  left_unitality S L hL := by
    have key : ∀ f : 𝟙_ (BordismB.ClosedOrientedManifold 2) ⊗ S.surface ⟶ S.surface,
        f = (λ_ S.surface).hom →
        (λ_ S.surface).hom = 𝟙 (𝟙_ (BordismB.ClosedOrientedManifold 2)) ▷ S.surface ≫
          𝟙 (𝟙_ (BordismB.ClosedOrientedManifold 2) ⊗ S.surface) ≫ f := by
      rintro f rfl
      simp
    exact key _ (hL.mk_toBordism_eq (ClosedOrientedManifold.preserves_emptySum _))
  right_unitality S R hR := by
    have key : ∀ f : S.surface ⊗ 𝟙_ (BordismB.ClosedOrientedManifold 2) ⟶ S.surface,
        f = (ρ_ S.surface).hom →
        (ρ_ S.surface).hom = S.surface ◁ 𝟙 (𝟙_ (BordismB.ClosedOrientedManifold 2)) ≫
          𝟙 (S.surface ⊗ 𝟙_ (BordismB.ClosedOrientedManifold 2)) ≫ f := by
      rintro f rfl
      simp
    exact key _ (hR.mk_toBordism_eq (ClosedOrientedManifold.preserves_sumEmpty _))

/-- A monoidal functor from `Cob` followed by a monoidal functor `G` of Mathlib is a monoidal
functor from `Cob`, with the coherence isomorphisms of the composite: the conditions are those
of Mathlib's monoidal functors. -/
theorem isMonoidalCobordismFunctor_comp {D : Type*} [Category D] [MonoidalCategory D]
    {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ C ≅ obj (DecoratedSurface.empty r)} (h : IsMonoidalCobordismFunctor obj map μ ε)
    (G : C ⥤ D) [G.Monoidal] :
    IsMonoidalCobordismFunctor (fun S => G.obj (obj S)) (fun M => G.map (map M))
      (fun S T => Functor.Monoidal.μIso G (obj S) (obj T) ≪≫ G.mapIso (μ S T))
      (Functor.Monoidal.εIso G ≪≫ G.mapIso ε) where
  toIsCobordismFunctor := isCobordismFunctor_comp h.toIsCobordismFunctor G
  μ_natural M M' X hX := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← G.map_comp, ← G.map_comp, h.μ_natural M M' X hX]
  associativity S T U A hA := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Category.assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← G.map_comp, ← G.map_comp,
      h.associativity S T U A hA, G.map_comp, G.map_comp,
      Functor.LaxMonoidal.associativity_assoc, Functor.LaxMonoidal.μ_natural_right_assoc]
  left_unitality S L hL := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.εIso_hom, Category.assoc, comp_whiskerRight]
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← G.map_comp, ← G.map_comp,
      ← h.left_unitality S L hL, Functor.LaxMonoidal.left_unitality]
  right_unitality S R hR := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.εIso_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← G.map_comp, ← G.map_comp,
      ← h.right_unitality S R hR, Functor.LaxMonoidal.right_unitality]

/-- Link with Mathlib's monoidal functors: a monoidal functor `Z` of Mathlib from the oriented
bordism category of surfaces to a monoidal category, a topological quantum field theory in
dimension three, gives a monoidal functor from `Cob` with the coherence isomorphisms of `Z`. -/
theorem isMonoidalCobordismFunctor_of_monoidal {D : Type*} [Category D] [MonoidalCategory D]
    (Z : BordismB.ClosedOrientedManifold 2 ⥤ D) [Z.Monoidal] :
    IsMonoidalCobordismFunctor (r := r) (fun S => Z.obj S.surface)
      (fun M => Z.map (Hom.mk M.toBordismB))
      (fun S T => Functor.Monoidal.μIso Z S.surface T.surface) (Functor.Monoidal.εIso Z) := by
  have h := isMonoidalCobordismFunctor_comp (isMonoidalCobordismFunctor_toBordism (r := r)) Z
  have e1 : (fun S T : DecoratedSurface r => (Functor.Monoidal.μIso Z S.surface T.surface ≪≫
      Z.mapIso (Iso.refl (S.surface ⊗ T.surface)) :
        Z.obj S.surface ⊗ Z.obj T.surface ≅ Z.obj (S.sum T).surface)) =
      fun S T : DecoratedSurface r => Functor.Monoidal.μIso Z S.surface T.surface :=
    funext fun S => funext fun T =>
      Iso.ext ((congrArg (fun k => _ ≫ k) (Z.map_id _)).trans (Category.comp_id _))
  have e2 : (Functor.Monoidal.εIso Z ≪≫
      Z.mapIso (Iso.refl (𝟙_ (BordismB.ClosedOrientedManifold 2))) :
        𝟙_ D ≅ Z.obj (DecoratedSurface.empty r).surface) = Functor.Monoidal.εIso Z :=
    Iso.ext ((congrArg (fun k => _ ≫ k) (Z.map_id _)).trans (Category.comp_id _))
  rw [e1, e2] at h
  exact h

open scoped TensorProduct in
/-- Failing example for the associativity condition alone: the colouring theory with four colours
over the field with two elements, which sends a surface to the functions on its colourings, with
other products than the usual ones.  At the colouring of `S ⊔ T` which is `c` on `S` and `d` on `T`,
the usual product of `f` and `g` has the value `f c * g d`; here the value is
`f c * g d + (f c + f c') * (g d + g d')`, where `c'` is `c` with the colours `0` and `1` exchanged
and `d'` is `d` with the colours `2` and `3` exchanged.

Exchanging two colours commutes with the maps of the cobordisms, and the empty surface has only
one colouring.  So these products are natural and satisfy the two unit conditions, but they are not
associative.  With the usual products the colouring theory is a monoidal functor from `Cob`, by
`isMonoidalCobordismFunctor_of_monoidal`. -/
theorem exists_not_isMonoidalCobordismFunctor_colouring :
    let Z := Colouring.functor (ZMod 2) (Fin 4) 2
    ∃ μ : ∀ S T : DecoratedSurface r,
        Z.obj S.surface ⊗ Z.obj T.surface ≅ Z.obj (S.sum T).surface,
      (∀ (S T : DecoratedSurface r) (f : LocallyConstant S.surface.carrier (Fin 4) → ZMod 2)
        (g : LocallyConstant T.surface.carrier (Fin 4) → ZMod 2)
        (c : LocallyConstant S.surface.carrier (Fin 4))
        (d : LocallyConstant T.surface.carrier (Fin 4)),
        (μ S T).hom (f ⊗ₜ[ZMod 2] g)
            ((Colouring.sumEquiv (Fin 4) S.surface T.surface).symm (c, d)) =
          f c * g d + (f c + f (c.map (Equiv.swap 0 1))) * (g d + g (d.map (Equiv.swap 2 3)))) ∧
      ¬ IsMonoidalCobordismFunctor (fun S => Z.obj S.surface)
        (fun M => Z.map (Hom.mk M.toBordismB)) μ (Colouring.εIso (ZMod 2) (Fin 4) 2) := by
  intro Z
  let n (i j : Fin 4) (S : DecoratedSurface r) :
      (LocallyConstant S.surface.carrier (Fin 4) → ZMod 2) →ₗ[ZMod 2]
        (LocallyConstant S.surface.carrier (Fin 4) → ZMod 2) :=
    LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) (LocallyConstant.map (Equiv.swap i j))
  have hn (i j : Fin 4) (S : DecoratedSurface r) : n i j S ∘ₗ n i j S = 0 := by
    ext f c
    have h1 : (c.map (Equiv.swap i j)).map (Equiv.swap i j) = c := by
      ext x
      simp
    have h2 : ∀ a b : ZMod 2, a + b + (b + a) = 0 := by decide
    simp [n, LinearMap.funLeft_apply, h1, h2]
  let u (S T : DecoratedSurface r) :
      (LocallyConstant S.surface.carrier (Fin 4) → ZMod 2) ⊗[ZMod 2]
          (LocallyConstant T.surface.carrier (Fin 4) → ZMod 2) →ₗ[ZMod 2]
        (LocallyConstant S.surface.carrier (Fin 4) → ZMod 2) ⊗[ZMod 2]
          (LocallyConstant T.surface.carrier (Fin 4) → ZMod 2) :=
    LinearMap.id + TensorProduct.map (n 0 1 S) (n 2 3 T)
  have hu (S T : DecoratedSurface r) : Function.Involutive (u S T) := by
    intro x
    have h2 : ∀ y : (LocallyConstant S.surface.carrier (Fin 4) → ZMod 2) ⊗[ZMod 2]
        (LocallyConstant T.surface.carrier (Fin 4) → ZMod 2), y + y = 0 := fun y => by
      rw [← two_smul (ZMod 2) y, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    have h3 : TensorProduct.map (n 0 1 S) (n 2 3 T) (TensorProduct.map (n 0 1 S) (n 2 3 T) x) =
        0 := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hn, TensorProduct.map_zero_left,
        LinearMap.zero_apply]
    simp only [u, LinearMap.add_apply, LinearMap.id_apply, map_add, h3, add_zero]
    rw [add_assoc, h2, add_zero]
  let μ (S T : DecoratedSurface r) : Z.obj S.surface ⊗ Z.obj T.surface ≅ Z.obj (S.sum T).surface :=
    (LinearEquiv.ofInvolutive _ (hu S T)).toModuleIso ≪≫
      Colouring.μIso (ZMod 2) (Fin 4) S.surface T.surface
  have hμ (S T : DecoratedSurface r) (f : LocallyConstant S.surface.carrier (Fin 4) → ZMod 2)
      (g : LocallyConstant T.surface.carrier (Fin 4) → ZMod 2)
      (c : LocallyConstant S.surface.carrier (Fin 4))
      (d : LocallyConstant T.surface.carrier (Fin 4)) :
      (μ S T).hom (f ⊗ₜ[ZMod 2] g)
          ((Colouring.sumEquiv (Fin 4) S.surface T.surface).symm (c, d)) =
        f c * g d + (f c + f (c.map (Equiv.swap 0 1))) * (g d + g (d.map (Equiv.swap 2 3))) := by
    change Colouring.tensorMap (ZMod 2) (Fin 4) S.surface T.surface (u S T (f ⊗ₜ g)) _ = _
    simp [u, n, TensorProduct.map_tmul, LinearMap.funLeft_apply]
  refine ⟨μ, hμ, fun h => ?_⟩
  let S : DecoratedSurface r := lineTorus r _ (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)
  obtain ⟨A, hA⟩ := StructureCylinderSanity.exists_isAssociator S S S
  let x₀ : S.surface.carrier := (0 : Manifold.FlatTorus 2)
  let f (i : Fin 4) : LocallyConstant S.surface.carrier (Fin 4) → ZMod 2 := fun c =>
    if c x₀ = i then 1 else 0
  let c (i : Fin 4) : LocallyConstant S.surface.carrier (Fin 4) := LocallyConstant.const _ i
  let e (i j : Fin 4) : LocallyConstant (S.sum S).surface.carrier (Fin 4) :=
    (Colouring.sumEquiv (Fin 4) S.surface S.surface).symm (c i, c j)
  have hA' : Z.map (Hom.mk A.toBordismB) = ModuleCat.ofHom (Colouring.pushforward (ZMod 2) (Fin 4)
      ⟨ClosedOrientedManifold.sumAssoc S.surface S.surface S.surface,
        (ClosedOrientedManifold.sumAssoc S.surface S.surface S.surface).continuous⟩) := by
    refine (congrArg Z.map (hA.mk_toBordism_eq
      (ClosedOrientedManifold.preserves_sumAssoc _ _ _))).trans ?_
    exact congrArg ModuleCat.ofHom (Colouring.colourMap_ofDiffeo _ _)
  have h1 := congrArg (fun φ : (Z.obj S.surface ⊗ Z.obj S.surface) ⊗ Z.obj S.surface ⟶
      Z.obj (S.sum (S.sum S)).surface => φ.hom ((f 0 ⊗ₜ[ZMod 2] f 0) ⊗ₜ[ZMod 2] f 2)
        ((Colouring.sumEquiv (Fin 4) S.surface (S.sum S).surface).symm (c 0, e 0 2)))
    (h.associativity S S S A hA)
  rw [hA'] at h1
  let F : LocallyConstant (S.sum S).surface.carrier (Fin 4) → ZMod 2 :=
    (μ S S).hom (f 0 ⊗ₜ[ZMod 2] f 0)
  let G : LocallyConstant (S.sum S).surface.carrier (Fin 4) → ZMod 2 :=
    (μ S S).hom (f 0 ⊗ₜ[ZMod 2] f 2)
  have h2 := (hμ (S.sum S) S F (f 2) (e 0 0) (c 2)).symm.trans
    (h1.trans (hμ S (S.sum S) (f 0) G (c 0) (e 0 2)))
  have he (i j k l : Fin 4) : (e i j).map (Equiv.swap k l) =
      e (Equiv.swap k l i) (Equiv.swap k l j) := by
    ext (x | x) <;> rfl
  have hF (i j : Fin 4) : F (e i j) = _ := hμ S S (f 0) (f 0) (c i) (c j)
  have hG (i j : Fin 4) : G (e i j) = _ := hμ S S (f 0) (f 2) (c i) (c j)
  have hc (i k l : Fin 4) : (c i).map (Equiv.swap k l) = c (Equiv.swap k l i) := rfl
  have hf (i j : Fin 4) : f i (c j) = if j = i then 1 else 0 := rfl
  rw [he, he, hF, hF, hG, hG] at h2
  simp only [hc, hf] at h2
  revert h2
  decide

/-- Failing example for the functor alone: a decorated cobordism of weight `n` goes to the power
`a ^ n` of an automorphism `a` of the unit, all surfaces go to the unit.  With the unitor as product
and the identity as unit isomorphism this is natural and satisfies the associativity and unit
conditions, because weights add under disjoint unions and structure cylinders have weight `0`.
But it is a functor only if `a` is the identity, because the weight of a gluing is not always the
sum of the weights: for three lines in the cohomology of the torus it is one more. -/
theorem isMonoidalCobordismFunctor_weight_iff (a : Aut (𝟙_ C)) :
    IsMonoidalCobordismFunctor (r := r) (fun _ => 𝟙_ C) (fun M => (a ^ M.weight).hom)
      (fun _ _ => λ_ (𝟙_ C)) (Iso.refl (𝟙_ C)) ↔ a = 1 := by
  constructor
  · intro h
    have h1 := h.map_comp _ _ _
      ((CobordismGluing.Sanity.isGluing_lineCylinder_winding_iff (r := r) 0 0 1).2 rfl)
    refine Iso.ext ?_
    change (a ^ (1 : ℤ)).hom = (a ^ (0 : ℤ)).hom ≫ (a ^ (0 : ℤ)).hom at h1
    rw [zpow_one, zpow_zero] at h1
    exact h1.trans (Category.comp_id _)
  · rintro rfl
    simp only [one_zpow]
    exact (isMonoidalCobordismFunctor_const_iff _).2 rfl

end Monoidal

end CGP.CobordismFunctorSanity
