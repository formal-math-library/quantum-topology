import Canon.InfinityCat.ModuleTransport
import Canon.InfinityCat.ModuleTransport.Sanity
import Canon.InfinityCat.ScalarRestriction
import Canon.Lemmas.FurtherTheory.InfinityCat.ScalarRestriction

/-!
# Tests for restriction of scalars

For a symmetric monoidal `q` restriction of scalars exists along every edge of algebras, is unique
up to natural equivalence and functorial, does not change underlying objects, which determines it,
and is right adjoint to extension of scalars.  On a restricted module the scalars act through the
edge.  For a partial order with finite joins as tensor product, where the modules over `x` are the
elements above `x`, it is the inclusion of the elements above `x'` in those above `x`.
-/

namespace InfinityCat.FurtherTheory.ScalarRestrictionSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

section General

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B D : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Restriction of scalars exists along every edge of algebras. -/
theorem exists_isScalarRestriction [IsSymmetricMonoidal q] (f : Edge A B) :
    ∃ R, IsScalarRestriction q f R := by
  obtain ⟨R, hR⟩ := commutativeModules.exists_isModuleRestriction f
  exact ⟨R, isScalarRestriction_iff_isModuleRestriction.2 hR⟩

/-- It is unique up to natural equivalence. -/
theorem areNaturallyEquivalent [InnerFibration q] {f : Edge A B}
    {R R' : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsScalarRestriction q f R) (hR' : IsScalarRestriction q f R') :
    AreNaturallyEquivalent R' R :=
  hR.areNaturallyEquivalent hR'

/-- The Cartesian edges of modules are those whose image in `C` is invertible: a map is
restriction of scalars exactly when, over the edge of algebras, it does not change underlying
objects. -/
theorem iff_isModuleRestriction [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} :
    IsScalarRestriction q f R ↔ IsModuleRestriction q f R :=
  isScalarRestriction_iff_isModuleRestriction

/-- The underlying object of a restricted module is that of the module, naturally. -/
theorem areNaturallyEquivalent_forget [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsScalarRestriction q f R) :
    AreNaturallyEquivalent
      (R ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι ≫
        commutativeModules.forget q)
      ((underlying (commutativeModulesOver.proj q B)).ι ≫ (commutativeModulesOver q B).ι ≫
        commutativeModules.forget q) :=
  ModuleTransportSanity.areNaturallyEquivalent_forget
    (isScalarRestriction_iff_isModuleRestriction.1 hR)

/-- On a restricted module a scalar `a` acts as its image under `f`: the underlying object of the
restricted module is equivalent to that of the module by an edge that carries the product of an
element `m` with `a` to the product of the image of `m` with the image of `a`. -/
theorem exists_carries [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsScalarRestriction q f R)
    (M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) :
    ∃ u : Edge ((commutativeModules.forget q).app _ (R.app _ M).1.1)
        ((commutativeModules.forget q).app _ M.1.1), IsInvertibleEdge u ∧
      ∀ a m m' a₁ m₁ m₁' : C _⦋1⦌, Carries (R.app _ M) a m m' →
        IsComposite a ((algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1))) a₁ →
          IsComposite m u.edge m₁ → IsComposite m' u.edge m₁' → Carries M a₁ m₁ m₁' :=
  hR.exists_carries M

/-- Restriction of scalars along an identity is the identity. -/
theorem isScalarRestriction_id [IsSymmetricMonoidal q] :
    IsScalarRestriction q (Edge.id A)
      (𝟙 (underlying (commutativeModulesOver.proj q A) : SSet.{u})) :=
  isScalarRestriction_iff_isModuleRestriction.2 ModuleTransportSanity.isModuleRestriction_id

/-- Along a composite it is the composite of the restrictions. -/
theorem comp [InnerFibration q] {f : Edge A B} {g : Edge B D} {k : Edge A D}
    (t : Edge.CompStruct f g k)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    {T : (underlying (commutativeModulesOver.proj q D) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hR : IsScalarRestriction q f R) (hT : IsScalarRestriction q g T) :
    IsScalarRestriction q k (T ≫ R) :=
  hR.comp t hT

/-- Restriction of scalars is right adjoint to extension of scalars, the functor on modules of a
transport along the edge of algebras. -/
theorem nonempty_adjunction [IsSymmetricMonoidal q] {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    {F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hF : F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ T)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsScalarRestriction q f R) :
    ∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
      (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
      Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
        (ObjectProperty.homMk F) (ObjectProperty.homMk R)) :=
  hR.nonempty_adjunction hT hF

end General

/-! ### Partial orders with finite joins -/

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {a b : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- In a partial order with finite joins restriction of scalars keeps the element of a module. -/
theorem moduleValue_eq (f : Edge a b)
    {R : (underlying (commutativeModulesOver.proj (JoinFam.proj L) b) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj (JoinFam.proj L) a)}
    (hR : IsScalarRestriction (JoinFam.proj L) f R)
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) b) : SSet.{u}) _⦋0⦌) :
    ModFam.moduleValue (R.app _ M) = ModFam.moduleValue M :=
  ModFam.moduleValue_restriction (isScalarRestriction_iff_isModuleRestriction.1 hR) M

/-- The inclusion of the elements above `b` in those above `a` is restriction of scalars. -/
theorem isScalarRestriction_restrictionMap (f : Edge a b) :
    IsScalarRestriction (JoinFam.proj L) f (ModFam.restrictionMap f) :=
  isScalarRestriction_iff_isModuleRestriction.2 (ModFam.isModuleRestriction_restrictionMap f)

/-- A map that sends every module to one module is not restriction, if there are two modules. -/
theorem not_isScalarRestriction_const (f : Edge a b) (y : L) (hy : ModFam.algebraValue b < y)
    (N : (underlying (commutativeModulesOver.proj (JoinFam.proj L) a) : SSet.{u}) _⦋0⦌) :
    ¬ IsScalarRestriction (JoinFam.proj L) f (SSet.const N) := fun h =>
  ModuleTransportSanity.not_isModuleRestriction_const f y hy N
    (isScalarRestriction_iff_isModuleRestriction.1 h)

end Join

end InfinityCat.FurtherTheory.ScalarRestrictionSanity
