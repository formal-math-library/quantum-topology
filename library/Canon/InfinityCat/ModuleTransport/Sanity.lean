import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.RationalModules
import Canon.Lemmas.FurtherTheory.InfinityCat.RestrictedModule
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.TransportUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.TransportFunctor
import Canon.Lemmas.Checks.InfinityCat.AssociatedTransport

/-!
# Tests for transport and restriction of modules over commutative algebras

For a symmetric monoidal `q`, restriction exists along every edge of algebras, is unique up to
natural equivalence and functorial, and is right adjoint to transport.  It is the map of modules
that keeps underlying objects over the edge of algebras, and the scalars act through this edge.  A
transport sends each module to the target of a coCartesian edge out of it over the edge of algebras.
It is unique up to equivalence over `N(Fin_*)`; if the modules are coCartesian over algebras and
pointed finite sets, it exists, is a symmetric monoidal functor, and is the functor that the
projection to the algebras associates to the edge.

In the rational vector spaces restriction along a map `R ⟶ S` of commutative algebras sends a module
`V` over `S` to `V` over `R`.

For a partial order with finite joins as tensor product, transport along `x ≤ x'` exists and
sends a module `y` to `y ⊔ x'`, and restriction exists and keeps `y`, so that it is not constant.
-/

namespace InfinityCat

namespace ModuleTransportSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B D : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Restriction of modules is the library's restriction of scalars. -/
theorem iff_isScalarRestriction {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} :
    IsModuleRestriction q f R ↔ FurtherTheory.IsScalarRestriction q f R :=
  Iff.rfl

/-- For a symmetric monoidal `q` every edge of algebras has a restriction, and any two are
naturally equivalent. -/
theorem exists_and_unique [IsSymmetricMonoidal q] (f : Edge A B) :
    (∃ R, IsModuleRestriction q f R) ∧
      ∀ R R', IsModuleRestriction q f R → IsModuleRestriction q f R' →
        AreNaturallyEquivalent R R' :=
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  ⟨commutativeModules.exists_isModuleRestriction f,
    fun _ _ hR hR' => FurtherTheory.IsScalarRestriction.areNaturallyEquivalent hR' hR⟩

/-- For a symmetric monoidal `q` the Cartesian edges of modules are those with invertible image in
`C`: a map is restriction exactly when it keeps underlying objects over the edge of algebras. -/
theorem iff_isInvertibleTransformation_forget [IsSymmetricMonoidal q] (f : Edge A B)
    (R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)) :
    IsModuleRestriction q f R ↔
      ∃ h : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⊗ Δ[1] ⟶
          commutativeModules q,
        h ≫ commutativeModules.toAlgebras q = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
        h ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) ∧
        ι₀ ≫ h = R ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫
          (commutativeModulesOver q A).ι ∧
        ι₁ ≫ h = (underlying (commutativeModulesOver.proj q B)).ι ≫
          (commutativeModulesOver q B).ι ∧
        IsInvertibleTransformation (h ≫ commutativeModules.forget q) :=
  isModuleRestriction_iff_keepsUnderlying f R

/-- Restriction followed by the forgetful map is naturally equivalent to the forgetful map. -/
theorem areNaturallyEquivalent_forget [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (h : IsModuleRestriction q f R) :
    AreNaturallyEquivalent
      (R ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι ≫
        commutativeModules.forget q)
      ((underlying (commutativeModulesOver.proj q B)).ι ≫ (commutativeModulesOver q B).ι ≫
        commutativeModules.forget q) := by
  obtain ⟨H, -, -, h₀, h₁, hinv⟩ := (iff_isInvertibleTransformation_forget f R).1 h
  exact ⟨H ≫ commutativeModules.forget q, by rw [← Category.assoc, h₀]; simp,
    by rw [← Category.assoc, h₁]; simp, hinv⟩

/-- The edge `v` of `C` is *linear over* `f`, from the module `N` over `A` to the module `M` over
`B`: if `N` carries the scalar `a` and the element `m` to `m'`, then `M` carries the image of `a`
under `f` and the image of `m` under `v` to the image of `m'`. -/
def IsLinearOver (f : Edge A B)
    (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    (M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) (v : C _⦋1⦌) : Prop :=
  ∀ a m m' a₁ m₁ m₁' : C _⦋1⦌, FurtherTheory.Carries N a m m' →
    FurtherTheory.IsComposite a ((algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1))) a₁ →
      FurtherTheory.IsComposite m v m₁ → FurtherTheory.IsComposite m' v m₁' →
        FurtherTheory.Carries M a₁ m₁ m₁'

/-- On a restricted module a scalar acts as its image under `f`: some invertible edge from its
underlying object to that of the module is linear over `f`. -/
theorem exists_isLinearOver [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsModuleRestriction q f R)
    (M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) :
    ∃ v : Edge ((commutativeModules.forget q).app _ (R.app _ M).1.1)
        ((commutativeModules.forget q).app _ M.1.1),
      IsInvertibleEdge v ∧ IsLinearOver f (R.app _ M) M v.edge :=
  FurtherTheory.IsScalarRestriction.exists_carries hR M

/-- Restriction along an identity is the identity. -/
theorem isModuleRestriction_id [IsSymmetricMonoidal q] :
    IsModuleRestriction q (Edge.id A)
      (𝟙 (underlying (commutativeModulesOver.proj q A) : SSet.{u})) := by
  refine KeepsUnderlying.isModuleRestriction
    ⟨fst _ _ ≫ (underlying (commutativeModulesOver.proj q A)).ι ≫
      (commutativeModulesOver q A).ι, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · have e : yonedaEquiv.symm (Edge.id A).edge = SSet.const A :=
      yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, Edge.id_edge]
        exact congrArg (fun f => (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map f A)
          (congrArg Quiver.Hom.op (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)))
    rw [e, comp_const, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · rw [Category.assoc, Category.assoc]
    exact (congrArg (fst _ _ ≫ ·) (fibre_ι_comp (commutativeModulesOver.proj q A) _)).trans
      (comp_const _ _)
  · rw [ι₀_fst_assoc, Category.id_comp]
  · rw [ι₁_fst_assoc]
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.id ((commutativeModules.forget q).app _ k.1.1)) ?_ (isInvertibleEdge_id _)
    exact (component_fst_comp ((underlying (commutativeModulesOver.proj q A)).ι ≫
      (commutativeModulesOver q A).ι ≫ commutativeModules.forget q) k).symm

/-- Restriction along a composite is the composite of the restrictions. -/
theorem isModuleRestriction_comp [InnerFibration q] {f : Edge A B} {g : Edge B D} {k : Edge A D}
    (t : Edge.CompStruct f g k)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    {S : (underlying (commutativeModulesOver.proj q D) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hR : IsModuleRestriction q f R) (hS : IsModuleRestriction q g S) :
    IsModuleRestriction q k (S ≫ R) :=
  FurtherTheory.IsScalarRestriction.comp t hR hS

/-- Restriction is right adjoint to transport. -/
theorem nonempty_adjunction [InnerFibration q] {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    {F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hF : F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ T)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsModuleRestriction q f R) :
    ∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
      (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
      Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
        (ObjectProperty.homMk F) (ObjectProperty.homMk R)) :=
  FurtherTheory.IsScalarRestriction.nonempty_adjunction hR hT hF

/-- A transport sends a module to the target of a coCartesian edge out of it over the edge of
algebras. -/
theorem exists_isCoCartesianEdge {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (h : IsModuleTransport q f T) (M : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌) :
    ∃ e : (commutativeModules q) _⦋1⦌, IsCoCartesianEdge (commutativeModules.proj q) e ∧
      (commutativeModules q).δ 1 e = M.1 ∧ (commutativeModules q).δ 0 e = (T.app _ M).1 := by
  obtain ⟨H, -, -, h₀, h₁, hco⟩ := h
  refine ⟨_, hco M, ?_, ?_⟩
  · rw [δ_one_component, h₀]
    rfl
  · rw [δ_zero_component, h₁]
    rfl

/-- Any two transports along an edge of algebras are equivalent over `N(Fin_*)`. -/
theorem areNaturallyEquivalentOver_transport [InnerFibration q] {f : Edge A B}
    {T T' : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (h : IsModuleTransport q f T) (h' : IsModuleTransport q f T') :
    AreNaturallyEquivalentOver (commutativeModulesOver.proj q B) T T' :=
  FurtherTheory.areNaturallyEquivalentOver_of_isModuleTransport h h'

/-- If the modules are coCartesian over algebras and pointed finite sets, transport exists along
every edge of algebras, and is a symmetric monoidal functor. -/
theorem exists_transport [InnerFibration q]
    (hp : IsCoCartesianFibration (commutativeModules.proj q)) (f : Edge A B) :
    (∃ T, IsModuleTransport q f T) ∧ ∀ T, IsModuleTransport q f T →
      IsSymMonFunctor (commutativeModulesOver.proj q A) (commutativeModulesOver.proj q B) T :=
  ⟨commutativeModules.exists_isModuleTransport hp f,
    fun _ hT => IsModuleTransport.isSymMonFunctor hp hT⟩

/-- If the modules are coCartesian over algebras and pointed finite sets, transport is the functor
over `N(Fin_*)` that the projection to the algebras associates to the edge. -/
theorem isModuleTransport_iff_isAssociatedFunctor [InnerFibration q]
    (hp : IsCoCartesianFibration (commutativeModules.proj q)) (f : Edge A B)
    (T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B) :
    IsModuleTransport q f T ↔
      T ≫ commutativeModulesOver.proj q B = commutativeModulesOver.proj q A ∧
        IsAssociatedFunctor (commutativeModules.toAlgebras q) f T :=
  Checks.AssociatedTransport.isModuleTransport_iff hp f T

/-- A transport lies over `N(Fin_*)`. -/
theorem comp_proj {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (h : IsModuleTransport q f T) :
    T ≫ commutativeModulesOver.proj q B = commutativeModulesOver.proj q A := by
  obtain ⟨H, -, hFin, -, h₁, -⟩ := h
  have := congrArg (ι₁ ≫ ·) hFin
  simp only [← Category.assoc, h₁, ι₁_fst, Category.id_comp] at this
  simpa [commutativeModulesOver.proj] using this

/-! ### Modules over commutative rings -/

section Rings

open FurtherTheory.RationalAlgebra FoundationalLemmas.TensorPresentable

variable {R S V : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module ℚ V] [Module R V]
  [IsScalarTower ℚ R V]

/-- On the module `V` over `R`, as a module in the rational vector spaces, the scalars act as on
`V`. -/
theorem carries_moduleObject_iff {r : R} {v w : V} :
    FurtherTheory.Carries (moduleObject R V) (ComposableArrows.mk₁ (scalar V r))
      (ComposableArrows.mk₁ (vector R v)) (ComposableArrows.mk₁ (vector R w)) ↔ r • v = w :=
  FurtherTheory.RationalAlgebra.carries_moduleObject_iff

/-- In the rational vector spaces restriction along a map `R ⟶ S` of commutative algebras sends a
module `V` over `S` to `V` as a module over `R`, on which `r` acts as its image in `S`. -/
theorem exists_restriction_moduleObject [CommRing S] [Algebra ℚ S] [Algebra R S]
    [IsScalarTower ℚ R S] [Module S V] [IsScalarTower ℚ S V] [IsScalarTower R S V]
    {F : (underlying (commutativeModulesOver.proj RatVect.proj (algebra S)) : SSet.{1}) ⟶
      underlying (commutativeModulesOver.proj RatVect.proj (algebra R))}
    (hF : IsModuleRestriction RatVect.proj (algebraEdge R S) F) :
    ∃ e : Edge (F.app _ (moduleObject S V)) (moduleObject R V), IsInvertibleEdge e := by
  obtain ⟨y, hf, hp, hi⟩ := exists_moduleEdge R S V
  exact FurtherTheory.exists_invertible_restriction hF y hf hp hi

end Rings

/-! ### Partial orders with finite joins -/

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {a b : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- In a partial order with finite joins transport exists along every edge of algebras, and
joins the element of a module with the element of the target algebra. -/
theorem exists_transport_join (f : Edge a b) :
    (∃ T, IsModuleTransport (JoinFam.proj L) f T) ∧
      ∀ T, IsModuleTransport (JoinFam.proj L) f T →
        ∀ M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) a) : SSet.{u}) _⦋0⦌,
          ChainFactorization.JoinFam.vertexFam
              ((commutativeModules.forget (JoinFam.proj L)).app _ (T.app _ M.1).1) =
            ⟨1, fun _ => ModFam.moduleValue M ⊔ ModFam.algebraValue b⟩ :=
  ⟨⟨_, ModFam.isModuleTransport_transportMap f⟩, fun _ hT M =>
    ModFam.moduleValue_transport f hT M⟩

/-- In a partial order with finite joins restriction exists along every edge of algebras, and
keeps the element of every module. -/
theorem exists_restriction_join (f : Edge a b) :
    (∃ R, IsModuleRestriction (JoinFam.proj L) f R) ∧
      ∀ R, IsModuleRestriction (JoinFam.proj L) f R → ∀ M,
        ModFam.moduleValue (R.app _ M) = ModFam.moduleValue M :=
  ⟨⟨_, ModFam.isModuleRestriction_restrictionMap f⟩, fun _ hR M =>
    ModFam.moduleValue_restriction hR M⟩

/-- A map that sends every module to one module is not restriction, if there are two modules. -/
theorem not_isModuleRestriction_const (f : Edge a b) (y : L) (hy : ModFam.algebraValue b < y)
    (N : (underlying (commutativeModulesOver.proj (JoinFam.proj L) a) : SSet.{u}) _⦋0⦌) :
    ¬ IsModuleRestriction (JoinFam.proj L) f (SSet.const N) := fun h => by
  have h₁ := ModFam.moduleValue_restriction h (ModFam.moduleAt b y hy.le)
  have h₂ := ModFam.moduleValue_restriction h (ModFam.moduleAt b _ le_rfl)
  rw [const_app_vertex, ModFam.moduleValue_moduleAt] at h₁ h₂
  exact hy.ne (h₂.symm.trans h₁)

end Join

end ModuleTransportSanity

end InfinityCat
