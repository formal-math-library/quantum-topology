/-
Extension of families of vector spaces along maps of index types.
-/
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.BraidedDualizability.FamilyDual.Families
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Extension of families along maps of index types

* `FamilyDual.extend q`: the families indexed by `J` as families indexed by `T` along
  `q : J → T`, in each degree the product over the fibre. It is right adjoint to restriction
  (`FamilyDual.pullbackExtendAdj`); for injective `q` it is cocontinuous linear and fully
  faithful.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {I J P T : Type u}

attribute [local instance] famPreadditive famLinear

/-- The indices lying over a given one. -/
abbrev Fibre (q : J → T) (t : T) : Type u := {j : J // q j = t}

/-- Extension along a map of index types: in each degree the product over the fibre. -/
noncomputable def extend (q : J → T) : Fam k J ⥤ Fam k T where
  obj y t := ModuleCat.of k (∀ j : Fibre q t, y j.1)
  map f t := ModuleCat.ofHom (LinearMap.pi fun j => (f j.1).hom.comp (LinearMap.proj j))

/-- The projections of an extended family. -/
noncomputable def extendπ (q : J → T) (y : Fam k J) {t : T} (j : Fibre q t) :
    (extend q).obj y t ⟶ y j.1 :=
  ModuleCat.ofHom (LinearMap.proj j)

@[reassoc (attr := simp)]
theorem extend_map_π (q : J → T) {y y' : Fam k J} (f : y ⟶ y') {t : T} (j : Fibre q t) :
    (extend q).map f t ≫ extendπ q y' j = extendπ q y j ≫ f j.1 :=
  rfl

/-- Morphisms into an extended family agree when all their projections do. -/
theorem extend_hom_ext {q : J → T} {y : Fam k J} {t : T} {X : ModuleCat.{u} k}
    {φ φ' : X ⟶ (extend q).obj y t}
    (h : ∀ j, φ ≫ extendπ q y j = φ' ≫ extendπ q y j) : φ = φ' :=
  ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j =>
    congrArg (fun ψ => ψ.hom v) (h j))

/-- The projections of an extension along an injective map are isomorphisms. -/
theorem isIso_extendπ {q : J → T} (hq : Function.Injective q) (y : Fam k J) {t : T}
    (j : Fibre q t) : IsIso (extendπ q y j) := by
  classical
  rw [ConcreteCategory.isIso_iff_bijective]
  have : Subsingleton (Fibre q t) :=
    ⟨fun j₁ j₂ => Subtype.ext (hq (j₁.2.trans j₂.2.symm))⟩
  refine ⟨fun v w h => funext fun j' => ?_, fun v =>
    ⟨Pi.single (M := fun j : Fibre q t => (y j.1 : Type u)) j v,
      Pi.single_eq_same (M := fun j : Fibre q t => (y j.1 : Type u)) j v⟩⟩
  obtain rfl := Subsingleton.elim j j'
  exact h

/-- An extended family vanishes where the fibre is empty. -/
theorem isZero_extend_obj {q : J → T} (y : Fam k J) {t : T} [IsEmpty (Fibre q t)] :
    IsZero ((extend q).obj y t) :=
  have : Subsingleton ((extend q).obj y t) := Pi.uniqueOfIsEmpty _ |>.instSubsingleton
  ModuleCat.isZero_of_subsingleton _

/-- Extension along an injective map is cocontinuous linear. -/
theorem isCocontinuousLinear_extend {q : J → T} (hq : Function.Injective q) :
    IsCocontinuousLinear k (extend (k := k) q) := by
  refine isCocontinuousLinear_of_eval fun t => ?_
  rcases isEmpty_or_nonempty (Fibre q t) with h | ⟨⟨j⟩⟩
  · have hz : ∀ y : Fam k J, IsZero ((extend q ⋙ eval t).obj y) := fun y => isZero_extend_obj y
    exact ⟨PrTensorLemmas.additive_of_isZero_obj _ hz,
      PrTensorLemmas.linear_of_isZero_obj k _ hz,
      PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ hz⟩
  · exact (isCocontinuousLinear_eval j.1).of_iso
      (NatIso.ofComponents (fun y => @asIso _ _ _ _ (extendπ q y j) (isIso_extendπ hq y j))
        fun f => extend_map_π q f j).symm

/-- Restriction is left adjoint to extension. -/
noncomputable def pullbackExtendAdj (q : J → T) : pullback (k := k) q ⊣ extend q where
  unit :=
    { app := fun c t => ModuleCat.ofHom (LinearMap.pi fun j : Fibre q t =>
        (eqToHom (congrArg c j.2.symm)).hom)
      naturality := fun c c' f => funext fun t => extend_hom_ext fun ⟨j, h⟩ => by
        subst h
        rfl }
  counit :=
    { app := fun y j => extendπ q y ⟨j, rfl⟩
      naturality := fun y y' f => funext fun j => extend_map_π q f ⟨j, rfl⟩ }
  left_triangle_components c := funext fun j => rfl
  right_triangle_components y := funext fun t => extend_hom_ext fun ⟨j, h⟩ => by
    subst h
    rfl

/-- The counit of restriction along an injective map is invertible. -/
theorem isIso_pullbackExtendAdj_counit {q : J → T} (hq : Function.Injective q) :
    IsIso (pullbackExtendAdj (k := k) q).counit := by
  have : ∀ y, IsIso ((pullbackExtendAdj (k := k) q).counit.app y) := fun y =>
    (isoMk fun j => @asIso _ _ _ _ (extendπ q y ⟨j, rfl⟩) (isIso_extendπ hq y _)).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The transpose of an isomorphism `a* z ≅ w` is an isomorphism `z ⟶ extend a w` when `z`
vanishes outside the image of the injective map `a`. -/
theorem isIso_homEquiv {a : P → I} (ha : Function.Injective a) {z : Fam k I} {w : Fam k P}
    (hz : ∀ i, (∀ p, a p ≠ i) → IsZero (z i)) (φ : (pullback a).obj z ⟶ w) [IsIso φ] :
    IsIso ((pullbackExtendAdj a).homEquiv z w φ) := by
  have h : ∀ i, IsIso ((pullbackExtendAdj a).homEquiv z w φ i) := fun i => by
    rcases isEmpty_or_nonempty (Fibre a i) with h | ⟨⟨p, rfl⟩⟩
    · have hs : IsZero (z i) := hz i fun p hp => h.false ⟨p, hp⟩
      exact ⟨⟨0, hs.eq_of_src _ _, (isZero_extend_obj _).eq_of_src _ _⟩⟩
    · have := isIso_extendπ ha w (⟨p, rfl⟩ : Fibre a (a p))
      have h' : (pullbackExtendAdj a).homEquiv z w φ (a p) ≫ extendπ a w ⟨p, rfl⟩ = φ p :=
        congrFun (((pullbackExtendAdj a).homEquiv_counit _ _ _).symm.trans
          (Equiv.symm_apply_apply ((pullbackExtendAdj a).homEquiv z w) φ)) p
      have : IsIso ((pullbackExtendAdj a).homEquiv z w φ (a p) ≫ extendπ a w ⟨p, rfl⟩) := by
        rw [h']
        exact inferInstanceAs (IsIso ((eval p).map φ))
      exact IsIso.of_isIso_comp_right _ (extendπ a w ⟨p, rfl⟩)
  exact (isoMk fun i => @asIso _ _ _ _ _ (h i)).isIso_hom

end BraidedDualizability.FamilyDual
