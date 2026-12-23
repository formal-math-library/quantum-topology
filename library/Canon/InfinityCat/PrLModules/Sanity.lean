import Canon.InfinityCat.PrLModules
import Canon.CategoryTheory.InfinityTwo.Basic.Sanity
import Canon.InfinityCat.ClassifyingFibration.Sanity
import Canon.Lemmas.FurtherTheory.InfinityCat.ActsAsIndependent
import Canon.Lemmas.FurtherTheory.InfinityCat.AlgebraFunctorLift
import Canon.Lemmas.FurtherTheory.InfinityCat.AlgebraToPoint
import Canon.Lemmas.FurtherTheory.InfinityCat.FiniteChainAlgebra
import Canon.Lemmas.FurtherTheory.InfinityCat.MarkedTruthModule
import Canon.Lemmas.FurtherTheory.PrLModules.AlgebraMaps
import Canon.Lemmas.InfinityCat.CatElements.HornLifts
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionFalseFunctor

/-!
# Tests for modules over algebras among presentable infinity-categories

The regular module has the category of the algebra, for the truth values the nerve of two values,
and another module over them has a point for category.  A classifying equivalence gives an
equivalence of the category of an algebra with the fibre over `⟨1⟩`.  The functor of a map of
algebras respects identities, composites, equivalences, unit and product; for the map to the
trivial algebra it identifies true and false, and for a map of chains it is that map, so two maps
between the same algebras can take one object to inequivalent ones.

Whether an endomorphism carries one object to another may be read off any identification with the
regular module, and what carries the unit to an object is the product with it.  The identity
carries every object to itself, and over the truth values it does not carry true to false, while
conjunction with false does.
-/

namespace InfinityCat.PrLModulesSanity

universe w u

open CategoryTheory SSet Simplicial Opposite PrLTensor

/-- The regular module has the category of the algebra. -/
theorem moduleCategory_regularModule
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    moduleCategory A (regularModule proj.{w, u} A) =
      (CatInfty.obj ((algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj :=
  rfl

/-- Over the truth values the regular module has the nerve of two values for category. -/
theorem moduleCategory_conjunction :
    Nonempty (moduleCategory Conjunction.algebra.{w, u}
      (regularModule proj.{w, u} Conjunction.algebra.{w, u}) ≅ nerve Conjunction.Truth.{u}) :=
  ⟨Conjunction.categoryIso⟩

/-- Over `N(Fin_*)`, the category of the algebra is sent to the fibre over `⟨1⟩`. -/
theorem regularComparison_proj
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    {Y : SSet.{u}} (q : Y ⟶ NFin.{u}) (c : catElements (algebraDiagram A) ⟶ Y)
    (hc : c ≫ q = catElements.proj (algebraDiagram A)) :
    regularComparison A c ≫ q = SSet.const (NFin.pt 1) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans
    (ClassifyingFibrationSanity.catElements_inclusion_proj (algebraDiagram A) (NFin.pt 1)))

/-- For a classifying equivalence the comparison is an equivalence onto the fibre over `⟨1⟩`. -/
theorem regularComparison_isEquivalence
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    {Y : SSet.{u}} (q : Y ⟶ NFin.{u}) (c : catElements (algebraDiagram A) ⟶ Y)
    (hc : IsClassifyingEquivalence (algebraDiagram A) q c) :
    ∃ φ : moduleCategory A (regularModule proj.{w, u} A) ⟶
        (fibre q (NFin.pt 1) : SSet.{u}),
      φ ≫ (fibre q (NFin.pt 1)).ι = regularComparison A c ∧ IsEquivalence φ := by
  obtain ⟨ψ, hψ, hψe⟩ := ClassifyingFibrationSanity.exists_isEquivalence_inclusion_fibre
    (algebraDiagram A) (NFin.pt 1)
  have : InnerFibration q := hc.1.1
  have : InnerFibration (catElements.proj (algebraDiagram A)) :=
    (ClassifyingFibrationSanity.isClassifyingEquivalence_id (algebraDiagram A)).1.1
  refine ⟨ψ ≫ fibreMap c hc.2.1 (NFin.pt 1), ?_,
    hψe.comp (hc.2.isEquivalence_fibreMap (NFin.pt 1))⟩
  exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) hψ)))

/-- The comparison with the unstraightening keeps true and false apart. -/
theorem regularComparison_id_object_ne :
    (regularComparison Conjunction.algebra.{w, u} (𝟙 _)).app _ (Conjunction.object true) ≠
      (regularComparison Conjunction.algebra.{w, u} (𝟙 _)).app _ (Conjunction.object false) := by
  intro h
  have h' := ClassifyingFibrationSanity.catElements_inclusion_injective
    (algebraDiagram Conjunction.algebra.{w, u}) (NFin.pt 1) _ h
  have hv : ∀ b, nerveEquiv (Conjunction.categoryIso.{w, u}.hom.app (op ⦋0⦌)
      (Conjunction.object b)) = ULift.up b := fun b =>
    (congrArg nerveEquiv (Iso.inv_hom_id_app_apply Conjunction.categoryIso (op ⦋0⦌) _)).trans
      (Equiv.apply_symm_apply nerveEquiv _)
  exact Bool.noConfusion (congrArg ULift.down ((hv true).symm.trans
    ((congrArg (fun v => nerveEquiv (Conjunction.categoryIso.{w, u}.hom.app (op ⦋0⦌) v)) h').trans
      (hv false))))

/-- The identity of an algebra is the identity functor. -/
theorem algebraFunctor_id
    (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    algebraFunctor (Edge.id A) = 𝟙 (moduleCategory A (regularModule proj.{w, u} A)) := by
  have e : (CatInfty.functor ((Edge.id A).map forgetAlgebra)).hom = 𝟙 _ := by
    refine Eq.trans ?_ (CatTransfer.functor_edgeId (forgetAlgebra.app _ A))
    exact congrArg (fun e => (CatInfty.functor e).hom)
      (Edge.ext (SSet.σ_naturality_apply forgetAlgebra (n := 0) 0 A))
  exact (congrArg (fun g => eqToHom (obj_forgetAlgebra A).symm ≫ g ≫
    eqToHom (obj_forgetAlgebra A)) e).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))

/-- A composite of maps of algebras has the composite functor. -/
theorem algebraFunctor_comp
    {A₀ A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {f : Edge A₀ A} {g : Edge A A'} {g' : Edge A₀ A'} (t : Edge.CompStruct f g g') :
    AreNaturallyEquivalent (algebraFunctor g') (algebraFunctor f ≫ algebraFunctor g) := by
  have h := ((CatTransfer.areNaturallyEquivalent_functor_compStruct
    (t.map forgetAlgebra)).comp_left (eqToHom (obj_forgetAlgebra A₀).symm)).comp_right
      (eqToHom (obj_forgetAlgebra A'))
  simpa only [algebraFunctor, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] using h

/-- An invertible map of algebras has an equivalence as its functor. -/
theorem algebraFunctor_isEquivalence
    {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {h : Edge A A'} (hh : IsInvertibleEdge h) : IsEquivalence (algebraFunctor h) := by
  have : ∀ B, Quasicategory (CatInfty.obj (forgetAlgebra.{w, u}.app (op ⦋0⦌) B)).obj :=
    fun B => (CatInfty.obj _).property
  have : ∀ B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌,
      Quasicategory (moduleCategory B (regularModule proj.{w, u} B)) :=
    fun B => (CatInfty.obj _).property
  exact (isEquivalence_of_isIso (eqToHom (obj_forgetAlgebra A).symm)).comp
    ((CatTransfer.isEquivalence_functor (hh.map forgetAlgebra)).comp
      (isEquivalence_of_isIso (eqToHom (obj_forgetAlgebra A'))))

open FurtherTheory in
/-- The functor of a map of algebras keeps the unit. -/
theorem algebraFunctor_unit
    {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} (h : Edge A A') :
    Cls.map (algebraFunctor h) (unitCls A) = unitCls A' :=
  map_algebraFunctor_unitCls h

open FurtherTheory in
/-- The functor of a map of algebras keeps the product. -/
theorem algebraFunctor_act
    {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} (h : Edge A A')
    (a b : AlgCls A) :
    Cls.map (algebraFunctor h) (act (regularModule proj.{w, u} A) a b) =
      act (regularModule proj.{w, u} A') (Cls.map (algebraFunctor h) a)
        (Cls.map (algebraFunctor h) b) :=
  map_algebraFunctor_act h a b

/-- The functor of a map of algebras is, up to an equivalence, that of a map of modules from the
algebra to the restriction of the target, whose category is that of the target. -/
theorem algebraFunctor_eq_moduleFunctor_restriction [IsSymmetricMonoidal proj.{w, u}]
    {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} (h : Edge A A')
    {R : (underlying (commutativeModulesOver.proj proj.{w, u} A') : SSet.{u + 1}) ⟶
      underlying (commutativeModulesOver.proj proj.{w, u} A)}
    (hR : IsModuleRestriction proj.{w, u} h R) :
    ∃ (f : Edge (regularModule proj.{w, u} A) (R.app _ (regularModule proj.{w, u} A')))
      (G : moduleCategory A (R.app _ (regularModule proj.{w, u} A')) ⟶
        moduleCategory A' (regularModule proj.{w, u} A')),
      IsEquivalence G ∧ AreNaturallyEquivalent (algebraFunctor h) (moduleFunctor f ≫ G) :=
  FurtherTheory.exists_moduleFunctor_restriction h hR

/-- The category of the trivial algebra is a point. -/
theorem nonempty_isTerminal_moduleCategory_trivial :
    Nonempty (Limits.IsTerminal (moduleCategory TrivialAlgebra.algebra.{w, u}
      (regularModule proj.{w, u} TrivialAlgebra.algebra.{w, u}))) := by
  have e : algebraSection proj.{w, u} TrivialAlgebra.algebra = TrivialAlgebra.sectionMap :=
    Equiv.symm_apply_apply _ _
  rw [moduleCategory_regularModule, algebraDiagram, e]
  exact ⟨(isTerminalPiSSet (fun _ => ZeroCategory.isTerminalPoint) :
    Limits.IsTerminal (piSSet fun _ : Fin 1 => nerve PUnit.{u + 1}))⟩

/-- The map from the truth values to the trivial algebra has a functor that takes true and false
to one object and is no equivalence. -/
theorem algebraFunctor_toTrivialAlgebra
    (h : Edge Conjunction.algebra.{w, u} TrivialAlgebra.algebra.{w, u}) :
    (algebraFunctor h).app _ (Conjunction.object true) =
        (algebraFunctor h).app _ (Conjunction.object false) ∧
      ¬ IsEquivalence (algebraFunctor h) := by
  obtain ⟨t⟩ := nonempty_isTerminal_moduleCategory_trivial.{w, u}
  have e : (algebraFunctor h).app _ (Conjunction.object true) =
      (algebraFunctor h).app _ (Conjunction.object false) :=
    SSet.yonedaEquiv.symm.injective (t.hom_ext _ _)
  refine ⟨e, fun hF => Conjunction.not_vertexIso_map_object hF ?_⟩
  exact (congrArg (fun v => SSet.VertexIso _ v _) e).mpr ⟨Iso.refl _⟩

/-- Such a map of algebras exists, and its functor is not an equivalence. -/
theorem exists_not_isEquivalence_algebraFunctor :
    ∃ h : Edge Conjunction.algebra.{w, u} TrivialAlgebra.algebra.{w, u},
      ¬ IsEquivalence (algebraFunctor h) :=
  ⟨_, (algebraFunctor_toTrivialAlgebra FurtherTheory.nonempty_toTrivialAlgebra.some).2⟩

/-- The map of the chain of three elements that raises the middle one to the top is a map of
algebras, and its functor does the same: it fixes the ends and takes the middle object to the top
one, so it is neither the identity nor constant. -/
theorem exists_algebraFunctor_chain :
    ∃ h : Edge (FurtherTheory.ChainAlgebra.algebra.{w} (ULift.{u} (Fin 3)))
        (FurtherTheory.ChainAlgebra.algebra.{w} (ULift.{u} (Fin 3))),
      ∀ a, (algebraFunctor h).app (op ⦋0⦌) (FurtherTheory.ChainAlgebra.object a) =
        FurtherTheory.ChainAlgebra.object (ULift.up (if a.down = 0 then (0 : Fin 3) else 2)) :=
  FurtherTheory.ChainAlgebra.exists_edge_algebraFunctor.{w, u}
    (φ := fun a : ULift.{u} (Fin 3) => ULift.up (if a.down = 0 then (0 : Fin 3) else 2))
    (fun a b hab => by
      obtain ⟨a⟩ := a
      obtain ⟨b⟩ := b
      change a ≤ b at hab
      change (if a = 0 then (0 : Fin 3) else 2) ≤ if b = 0 then 0 else 2
      revert hab
      revert a b
      decide)
    rfl rfl

/-- The objects of a chain are distinct. -/
theorem object_injective :
    Function.Injective (FurtherTheory.ChainAlgebra.object.{w} (K := ULift.{u} (Fin 3))) :=
  fun _ _ h => nerveEquiv.symm.injective (congrFun (eq_of_heq
    ((FurtherTheory.ChainAlgebra.eqToHom_app_heq _ _).symm.trans
      ((heq_of_eq h).trans
        (FurtherTheory.ChainAlgebra.eqToHom_app_heq _ _)))) 0)

/-- Distinct elements of a chain are inequivalent objects. -/
theorem not_vertexIso_object {a b : ULift.{u} (Fin 3)} (hab : a ≠ b) :
    ¬ SSet.VertexIso (moduleCategory (FurtherTheory.ChainAlgebra.algebra.{w} (ULift.{u} (Fin 3)))
      (regularModule proj (FurtherTheory.ChainAlgebra.algebra.{w} (ULift.{u} (Fin 3)))))
        (FurtherTheory.ChainAlgebra.object a) (FurtherTheory.ChainAlgebra.object b) := by
  intro h
  let π := eqToHom (FurtherTheory.ChainAlgebra.category_eq.{w} (ULift.{u} (Fin 3))) ≫
    piSSetProj (X := fun _ : Fin 1 => nerve (ULift.{u} (Fin 3))) 0
  have hπ : ∀ c, π.app (op ⦋0⦌) (FurtherTheory.ChainAlgebra.object.{w} c) =
      nerveEquiv.symm c := fun c => by
    have h₁ := ConcreteCategory.congr_hom (congr_app (eqToHom_trans
      (FurtherTheory.ChainAlgebra.category_eq.{w} (ULift.{u} (Fin 3))).symm
      (FurtherTheory.ChainAlgebra.category_eq.{w} (ULift.{u} (Fin 3)))) (op ⦋0⦌))
        fun _ => nerveEquiv.symm c
    exact congrArg ((piSSetProj (X := fun _ : Fin 1 => nerve (ULift.{u} (Fin 3))) 0).app (op ⦋0⦌))
      h₁
  obtain ⟨e⟩ := SSet.nonempty_hoIso_map π h
  rw [hπ, hπ] at e
  obtain ⟨i⟩ := (SSet.nonempty_hoIso_nerve_iff _ _).1 ⟨e⟩
  exact hab (le_antisymm (leOfHom i.hom) (leOfHom i.inv))

/-- Two maps between the same algebras may take one object to inequivalent objects: of the chain
of three elements, one endomorphism raises the middle object and another lowers it. -/
theorem exists_not_vertexIso_algebraFunctor :
    ∃ (A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌) (h h' : Edge A A')
      (x : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌),
      ¬ SSet.VertexIso (moduleCategory A' (regularModule proj.{w, u} A'))
        ((algebraFunctor h).app _ x) ((algebraFunctor h').app _ x) := by
  obtain ⟨h, hh⟩ := exists_algebraFunctor_chain.{w, u}
  obtain ⟨h', hh'⟩ := FurtherTheory.ChainAlgebra.exists_edge_algebraFunctor.{w, u}
    (φ := fun a : ULift.{u} (Fin 3) => ULift.up (if a.down = 2 then (2 : Fin 3) else 0))
    (fun ⟨a⟩ ⟨b⟩ hab => by
      change a ≤ b at hab
      change (if a = 2 then (2 : Fin 3) else 0) ≤ if b = 2 then 2 else 0
      revert hab
      revert a b
      decide)
    rfl rfl
  refine ⟨_, _, h, h', FurtherTheory.ChainAlgebra.object (ULift.up 1), ?_⟩
  rw [hh, hh']
  exact not_vertexIso_object fun e => absurd (congrArg ULift.down e) (by decide)

/-- The identity endomorphism acts as the identity functor. -/
theorem moduleFunctor_id
    {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    (m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌) :
    moduleFunctor (Edge.id m) = 𝟙 (moduleCategory A m) := by
  refine Eq.trans ?_ (CatTransfer.functor_edgeId ((forgetModule A).app _ m))
  exact congrArg (fun e => (CatInfty.functor e).hom)
    (Edge.ext (SSet.σ_naturality_apply (forgetModule A) (n := 0) 0 m))

/-- The identity of the algebra carries each object to itself. -/
theorem actsAs_id (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
    (x : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌) :
    ActsAs A (Edge.id (regularModule proj.{w, u} A)) x x := by
  refine ⟨Edge.id _, isInvertibleEdge_id _, ?_⟩
  rw [moduleFunctor_id]
  exact ⟨Iso.refl _⟩

/-- The identity of a module equivalent to the regular one relates exactly the equivalent
objects, whatever identification is used. -/
theorem actsAs_id_iff_vertexIso
    {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (i : Edge (regularModule proj.{w, u} A) m) (hi : IsInvertibleEdge i)
    (x y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌) :
    ActsAs A (Edge.id m) x y ↔
      SSet.VertexIso (moduleCategory A (regularModule proj.{w, u} A)) x y := by
  have : ∀ n : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌,
      Quasicategory (moduleCategory A n) := fun n => (CatInfty.obj _).property
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨i, hi, ?_⟩⟩
  · rw [moduleFunctor_id] at h
    obtain ⟨q₁, q₂, G, hFG, hGF⟩ : IsEquivalence (moduleFunctor j) :=
      CatTransfer.isEquivalence_functor (hj.map (forgetModule A))
    have back : ∀ z, SSet.VertexIso (moduleCategory A (regularModule proj.{w, u} A))
        (G.app _ ((moduleFunctor j).app _ z)) z :=
      fun z => SSet.Sanity.vertexIso_symm (vertexIso_app_of_areNaturallyEquivalent hFG z)
    exact SSet.Sanity.vertexIso_trans (SSet.Sanity.vertexIso_symm (back x))
      (SSet.Sanity.vertexIso_trans (SSet.Sanity.vertexIso_map G h) (back y))
  · rw [moduleFunctor_id]
    exact SSet.Sanity.vertexIso_map (moduleFunctor i) h

/-- Over the truth values the identity does not carry true to false. -/
theorem not_actsAs_id_true_false :
    ¬ ActsAs Conjunction.algebra.{w, u}
      (Edge.id (regularModule proj.{w, u} Conjunction.algebra.{w, u}))
      (Conjunction.object true) (Conjunction.object false) := by
  rintro ⟨i, hi, h⟩
  have he := moduleFunctor_id (regularModule proj.{w, u} Conjunction.algebra.{w, u})
  have hF : IsEquivalence (moduleFunctor i) :=
    CatTransfer.isEquivalence_functor (hi.map (forgetModule Conjunction.algebra.{w, u}))
  rw [he] at h
  exact Conjunction.not_vertexIso_map_object hF h

/-- Conjunction with false, an endomorphism of the regular module, carries every object to
false. -/
theorem moduleFunctor_falseEndo
    (x : (moduleCategory Conjunction.algebra.{w, u}
      (regularModule proj.{w, u} Conjunction.algebra.{w, u})) _⦋0⦌) :
    (moduleFunctor Conjunction.falseEndo.{w, u}).app _ x = Conjunction.object false :=
  Conjunction.app_falseEndo x

/-- Conjunction with false carries true to false. -/
theorem actsAs_falseEndo :
    ActsAs Conjunction.algebra.{w, u} Conjunction.falseEndo
      (Conjunction.object true) (Conjunction.object false) := by
  refine ⟨Edge.id _, isInvertibleEdge_id _, ?_⟩
  rw [moduleFunctor_id, moduleFunctor_falseEndo]
  exact ⟨Iso.refl _⟩

/-- It does not carry true to true. -/
theorem not_actsAs_falseEndo_true_true :
    ¬ ActsAs Conjunction.algebra.{w, u} Conjunction.falseEndo
      (Conjunction.object true) (Conjunction.object true) := by
  rintro ⟨i, hi, h⟩
  rw [moduleFunctor_falseEndo] at h
  exact Conjunction.not_vertexIso_false_map_true
    (CatTransfer.isEquivalence_functor (hi.map (forgetModule Conjunction.algebra.{w, u}))) h

open FurtherTheory in
/-- Functors of maps of modules commute with the action of the algebra. -/
theorem moduleFunctor_act
    {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {m m' : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m') (a : AlgCls A) (x : ModCls m) :
    Cls.map (moduleFunctor e) (act m a x) = act m' a (Cls.map (moduleFunctor e) x) :=
  act_moduleFunctor e a x

/-- Whether an endomorphism carries one object to another may be read off any identification
with the regular module. -/
theorem actsAs_iff
    {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m) (x y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌)
    (i : Edge (regularModule proj.{w, u} A) m) (hi : IsInvertibleEdge i) :
    ActsAs A e x y ↔
      SSet.VertexIso (moduleCategory A m)
        ((moduleFunctor e).app _ ((moduleFunctor i).app _ x)) ((moduleFunctor i).app _ y) :=
  FurtherTheory.actsAs_iff_of_isInvertibleEdge e x y hi

open FurtherTheory in
/-- An endomorphism that carries the unit to `y` is, along any identification with the algebra,
the product with `y`. -/
theorem actsAs_unit
    {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    {i : Edge (regularModule proj.{w, u} A) m} (hi : IsInvertibleEdge i) (e : Edge m m)
    {one y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌}
    (hone : cls one = unitCls A) (h : ActsAs A e one y)
    (x : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌) :
    Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) (cls x)) =
      Cls.map (moduleFunctor i) (act (regularModule proj.{w, u} A) (cls x) (cls y)) := by
  have h' : Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) (unitCls A)) =
      Cls.map (moduleFunctor i) (cls y) := hone ▸ cls_eq_iff.2 ((actsAs_iff e one y i hi).1 h)
  calc Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) (cls x))
      = Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i)
          (act (regularModule proj.{w, u} A) (cls x) (unitCls A))) := by rw [act_unitCls_right]
    _ = act m (cls x) (Cls.map (moduleFunctor i) (cls y)) := by
      rw [act_moduleFunctor i, act_moduleFunctor e, h']
    _ = _ := (act_moduleFunctor i (cls x) (cls y)).symm

/-- A module over the truth values has a point for category. -/
theorem nonempty_isTerminal_moduleCategory_pointModule :
    Nonempty (Limits.IsTerminal
      (moduleCategory Conjunction.algebra.{w, u} FurtherTheory.pointModule.{w, u})) :=
  let a : SemiInertOver FurtherTheory.onePoint.{u} :=
    ⟨{ left := 0, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
  have hm : ∀ (b : Bool), b = true →
      Nonempty (Limits.IsTerminal (FurtherTheory.markedMember.{w, u} b).carrier) := by
    rintro b rfl
    exact ⟨ZeroCategory.isTerminalPoint⟩
  ⟨(isTerminalPiSSet (fun j => (hm (FurtherTheory.mark a j)
      (decide_eq_true ⟨j, rfl⟩)).some) :
    Limits.IsTerminal (piSSet fun j : Fin 1 =>
      (FurtherTheory.markedMember.{w, u} (FurtherTheory.mark a j)).carrier))⟩

/-- Its category is not equivalent to that of the regular module. -/
theorem not_isEquivalence_to_pointModule
    (F : moduleCategory Conjunction.algebra.{w, u}
        (regularModule proj.{w, u} Conjunction.algebra.{w, u}) ⟶
      moduleCategory Conjunction.algebra.{w, u} FurtherTheory.pointModule.{w, u}) :
    ¬ IsEquivalence F := fun hF => by
  obtain ⟨t⟩ := nonempty_isTerminal_moduleCategory_pointModule.{w, u}
  have e : F.app _ (Conjunction.object true) = F.app _ (Conjunction.object false) :=
    SSet.yonedaEquiv.symm.injective (t.hom_ext _ _)
  exact Conjunction.not_vertexIso_map_object hF
    ((congrArg (fun v => SSet.VertexIso _ v _) e).mpr ⟨Iso.refl _⟩)

/-- So no endomorphism of it acts as an endomorphism of the algebra. -/
theorem not_actsAs_pointModule (e : Edge FurtherTheory.pointModule.{w, u} FurtherTheory.pointModule)
    (x y : (moduleCategory Conjunction.algebra.{w, u}
      (regularModule proj.{w, u} Conjunction.algebra.{w, u})) _⦋0⦌) :
    ¬ ActsAs Conjunction.algebra.{w, u} e x y := by
  rintro ⟨i, hi, -⟩
  exact not_isEquivalence_to_pointModule _
    (CatTransfer.isEquivalence_functor (hi.map (forgetModule Conjunction.algebra.{w, u})))

end InfinityCat.PrLModulesSanity
