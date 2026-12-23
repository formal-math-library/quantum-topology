import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Elements of a functor on algebras send products to products

Pulled back to animated algebras along a functor equivalent to components, the elements of a
functor on commutative algebras that preserves finite products take product diagrams to products.

## Main results

* `InfinityCat.exists_iso_baseHom`: natural equivalences as natural families of isomorphisms.
* `DerivedGeometry.preservesFiniteProductsOfPoints_elementsOver`: the product condition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
  InfinityCat

noncomputable section

namespace InfinityCat

/-- Naturally equivalent maps to the nerve of a category are related by isomorphisms that are
natural along every edge. -/
theorem exists_iso_baseHom {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}}
    {r r' : S ⟶ nerve B} (h : AreNaturallyEquivalent r r') :
    ∃ θ : ∀ s, baseObject r s ≅ baseObject r' s, ∀ {s s' : S _⦋0⦌} (e : SSet.Edge s s'),
      baseHom r e ≫ (θ s').hom = (θ s).hom ≫ baseHom r' e := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hi : ∀ s, IsIso (nerve.homEquiv (componentEdge H h₀ h₁ s)) := fun s =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := componentEdge H h₀ h₁ s)
        (component_eq_app_σ H s) (hH s))
  exact ⟨fun s => @asIso _ _ _ _ _ (hi s),
    fun e => homEquiv_map_comp_componentEdge H h₀ h₁ e⟩

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A functor on algebras preserves finite products when algebras that are products of finitely
many give products of the values. -/
def PreservesFiniteAlgebraProducts (F : CommAlgCat.{u} k ⥤ Type (u + 1)) : Prop :=
  ∀ (n : ℕ) (A : CommAlgCat.{u} k) (B : Fin n → CommAlgCat.{u} k) (π : ∀ i, A ⟶ B i),
    (Function.Bijective fun (a : A) i => (π i).hom a) →
      Function.Bijective fun (x : F.obj A) i => F.map (π i) x

/-- **The elements of a functor that preserves products take products to products.** -/
theorem preservesFiniteProductsOfPoints_elementsOver
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k))
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)} (hF : PreservesFiniteAlgebraProducts F) :
    PreservesFiniteProductsOfPoints (nerveElements r F) := by
  intro n Φ hΦ
  rw [isLocalAlong_iff_isEquivalence_precomp]
  obtain ⟨θ, hθ⟩ := exists_iso_baseHom hr
  let e : ∀ x : (nerve (ProductShape.{u} n)ᵒᵖ) _⦋0⦌,
      SSet.Edge (nerveEquiv.symm (op (WithTerminal.star : ProductShape n))) x := fun x =>
    (nerve.edgeMk (Quiver.Hom.op (WithTerminal.starTerminal.from (nerveEquiv x).unop))).ofEq rfl
      (nerveEquiv.symm_apply_apply x)
  refine isEquivalence_precomp_elementsOver_of_cone r F
    (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op) Φ rfl
    (nerveEquiv.symm (op (WithTerminal.star : ProductShape n))) e (fun x x' f => ?_)
    (fun s _ => ?_)
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective x'
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff
      (Quiver.Hom.op (WithTerminal.starTerminal.from a.unop)) g
      (Quiver.Hom.op (WithTerminal.starTerminal.from a'.unop))).2
        (Quiver.Hom.unop_inj (WithTerminal.starTerminal.hom_ext _ _))
    exact ⟨SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁⟩
  let l : Fin n → (nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ : SSet.{u + 1}) _⦋0⦌ := fun i =>
    nerveEquiv.symm (op (Discrete.mk ⟨i⟩))
  let ρ := fun i : Fin n => baseHom r ((e ((nerveMap
    (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app _ (l i))).map Φ)
  have hbij : Function.Bijective fun a i => (ρ i).hom a := by
    have hb := animatedAlgebras.bijective_piZero_productLeg hΦ
    have key : ∀ (i : Fin n) a, (θ _).hom.hom ((ρ i).hom a) =
        (nerve.homEquiv ((productLeg Φ ⟨i⟩).map (animatedAlgebras.piZero k))).hom
          ((θ _).hom.hom a) := fun i a =>
      ConcreteCategory.congr_hom (hθ (productLeg Φ ⟨i⟩)) a
    refine ⟨fun a a' h => (CommAlgCat.algEquivOfIso (θ _)).injective (hb.1 (funext fun i =>
      (key i a).symm.trans ((congrArg _ (congrFun h i)).trans (key i a')))), fun b => ?_⟩
    obtain ⟨a, ha⟩ := hb.2 fun i => (θ _).hom.hom (b i)
    obtain ⟨a, rfl⟩ := (CommAlgCat.algEquivOfIso (θ _)).surjective a
    exact ⟨a, funext fun i => (CommAlgCat.algEquivOfIso (θ _)).injective
      ((key i a).trans (congrFun ha i))⟩
  obtain ⟨a, ha⟩ := (hF n _ _ ρ hbij).2 fun i => s (l i)
  refine ⟨a, fun x => ?_, fun a' ha' => (hF n _ _ ρ hbij).1 (funext fun i =>
    (ha' (l i)).trans (congrFun ha i).symm)⟩
  obtain ⟨⟨⟨i⟩⟩, rfl⟩ := nerveEquiv.symm.surjective x
  exact congrFun ha i.down

end DerivedGeometry

end
