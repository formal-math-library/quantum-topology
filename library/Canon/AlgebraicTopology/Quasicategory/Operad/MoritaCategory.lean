import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.AlgebraicTopology.Quasicategory.Operad.Correspondence
import Canon.CategoryTheory.Bicategory.ModelStructure
import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Canon.AlgebraicTopology.TQFT.TangleHypothesis
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space
import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Mathlib.AlgebraicTopology.SingularSet

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

/-- `F ↦ F^op` on `n`-simplices of mapping complexes: the `n`-simplex `s : X ⊗ Δ[n] ⟶ Y` of
`X ⟶[SSet] Y` goes to `X' ≅ X^op`, `X^op ⊗ Δ[n] ≅ X^op ⊗ Δ[n]^op = (X ⊗ Δ[n])^op` (Mathlib's
`μIso` of the monoidal `opFunctor`), `s^op`, `Y^op ≅ Y'` (`Δ[n]^op ≅ Δ[n]` reverses the vertices).
See more: Lurie, Higher Algebra, Remark 2.4.2.7.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
def sHomOpSimplex {X Y X' Y' : SSet.{u}} (e : X' ≅ X.op) (e' : Y' ≅ Y.op) {n : ℕ}
    (σ : (SimplicialCategory.sHom X Y) _⦋n⦌) :
    (SimplicialCategory.sHom X' Y') _⦋n⦌ :=
  yonedaEquiv ((FunctorToTypes.functorHomEquiv X' Δ[n] Y').symm
    ((e.hom ⊗ₘ (stdSimplex.opIso ⦋n⦌).inv) ≫ (Functor.Monoidal.μIso opFunctor X Δ[n]).hom ≫
      opFunctor.map (FunctorToTypes.functorHomEquiv X Δ[n] Y (yonedaEquiv.symm σ)) ≫ e'.inv))

/-- `|Cat∞^Δ|` with `R`: composition `|Map(C, D) × Map(D, E)| → |Map(C, E)|` the realisation of
the composition of Kan mapping complexes (out of the realised product, the product of compactly
generated spaces); `R(C) ≅ C^op`; a homeomorphism `|K^op| ≅ |K|` natural in `K`, the identity on
vertices; `R` on mapping spaces the realisation of `F ↦ F^op`, `Map(C, D) ≅ Map(R(C), R(D))^op`,
followed by `|Map(R(C), R(D))^op| ≅ |Map(R(C), R(D))|`, compatible with composition; `R ∘ R = id`
on objects and on mapping spaces (transported along `R(R(C)) = C`).
See more: Lurie, Higher Algebra, Remark 2.4.2.7.
Catalogue: qt-con-topological-model-cat-of-cat-and-the-opposite-category-invol. -/
structure QCat.TopologicalModel where
  /-- Composition in `|Cat∞^Δ|`. -/
  comp (C D E : QCat.KanCore.{u}) :
    toTop.obj ((C ⟶[SSet] D) ⊗ (D ⟶[SSet] E)) ⟶ toTop.obj (C ⟶[SSet] E)
  comp_realize (C D E : QCat.KanCore.{u}) : comp C D E = toTop.map (eComp SSet C D E)
  /-- `R` on objects. -/
  op : QCat.KanCore.{u} → QCat.KanCore.{u}
  /-- `R(C) ≅ C^op`. -/
  opIso (C : QCat.KanCore.{u}) : (show QCat.{u} from op C).obj ≅ (show QCat.{u} from C).obj.op
  /-- `|K^op| ≅ |K|`, natural in `K`. -/
  realizeOp : opFunctor ⋙ toTop ≅ toTop
  realizeOp_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    toTop.map (yonedaEquiv.symm (opObjEquiv.symm x)) ≫ (realizeOp.app K).hom =
      toTop.map (yonedaEquiv.symm x)
  /-- `F ↦ F^op`, `Map(C, D) ≅ Map(R(C), R(D))^op`. -/
  mapOp (C D : QCat.KanCore.{u}) : (C ⟶[SSet] D) ≅ (op C ⟶[SSet] op D).op
  mapOp_app (C D : QCat.KanCore.{u}) {n : ℕ} (σ : (C ⟶[SSet] D) _⦋n⦌) :
    (opObjEquiv ((mapOp C D).hom.app _ σ)).1 = sHomOpSimplex (opIso C) (opIso D) σ.1
  /-- `R` on mapping spaces. -/
  opHom (C D : QCat.KanCore.{u}) : toTop.obj (C ⟶[SSet] D) ≅ toTop.obj (op C ⟶[SSet] op D)
  opHom_eq (C D : QCat.KanCore.{u}) : opHom C D = toTop.mapIso (mapOp C D) ≪≫ realizeOp.app _
  opHom_vertex {C D : QCat.KanCore.{u}} (f : C ⟶ D) : toTop.map (eHomEquiv SSet f) ≫
    (opHom C D).hom = toTop.map (eHomEquiv SSet (C := QCat.KanCore.{u}) (ObjectProperty.homMk
      ((opIso C).hom ≫ opFunctor.map f.hom ≫ (opIso D).inv)))
  opHom_comp (C D E : QCat.KanCore.{u}) :
    toTop.map (((mapOp C D).hom ⊗ₘ (mapOp D E).hom) ≫
      (Functor.Monoidal.μIso opFunctor _ _).hom) ≫
      (realizeOp.app _).hom ≫ comp (op C) (op D) (op E) = comp C D E ≫ (opHom C E).hom
  op_op (C : QCat.KanCore.{u}) : op (op C) = C
  /-- `R` is an involution on mapping spaces: `R ∘ R = id`, transported along `op_op`. -/
  opHom_opHom (C D : QCat.KanCore.{u}) : (opHom C D).hom ≫ (opHom (op C) (op D)).hom =
    eqToHom (by rw [op_op C, op_op D])

/-- A set `P` of vertices of `X` is closed under `𝒦`-indexed colimits (`K ∈ 𝒦` small, lifted).
See more: Lurie, Higher Algebra, Notation 4.8.5.2.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
def IsClosedUnderColimits (𝒦 : Set SSet.{u}) {X : SSet.{u + 1}} (P : X _⦋0⦌ → Prop) : Prop :=
  ∀ K ∈ 𝒦, ∀ p : uliftFunctor.{u + 1}.obj K ⟶ X, (∀ k, P (p.app _ k)) →
    ∀ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c → P (coconeApex c)

/-- `s ∈ S(K)`: `s` lies in every `𝒦`-colimit-closed set of vertices containing the points `Δ⁰`.
See more: Lurie, Higher Algebra, Notation 4.8.5.2.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
def IsUnitSpace (𝒦 : Set SSet.{u}) (s : kanComplexNerve.{u} _⦋0⦌) : Prop :=
  ∀ P : kanComplexNerve.{u} _⦋0⦌ → Prop, (∀ t, Nonempty (kanComplexNerveObj t ≅ Δ[0]) → P t) →
    IsClosedUnderColimits 𝒦 P → P s

/-- `S(K) ⊆ S`, the smallest full subcategory containing `Δ⁰` and closed under `K`-colimits.
See more: Lurie, Higher Algebra, Notation 4.8.5.2.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
def unitSpaces (𝒦 : Set SSet.{u}) : kanComplexNerve.{u}.Subcomplex :=
  Subcomplex.largestWith _ 0 (IsUnitSpace 𝒦)

/-- `M = Θ(S(K)^×, 1)`: an `LM^⊗`-left-tensored `O^⊗ → S(K)` with both fibres `≃ S(K)`, lax
Cartesian, active coCartesian edges going to equivalences (`S(K)` acting on itself by `×`).
See more: Lurie, Higher Algebra, Notation 4.8.5.2.
Catalogue: qt-not-the-unit-infinity-category-s-k-and-the-canonical-left-s-k-mo. -/
structure UnitSpacesModule (𝒦 : Set SSet.{u}) where
  /-- `O^⊗`. -/
  total : SSet.{u + 1}
  /-- `O^⊗ → LM^⊗`. -/
  q : total ⟶ lmNerve.{u + 1}
  isLeftTensored : IsLeftTensored q
  /-- The Cartesian structure `O^⊗ → S(K)`. -/
  toSpaces : total ⟶ (unitSpaces 𝒦 : SSet.{u + 1})
  isLaxCartesian : IsLaxCartesianStructure (q ≫ lmProj) toSpaces
  isEquivalence_algebra : IsCategoricalEquivalence (pullback.fst q (const (X := Δ[0])
    (lmVertex (LM.ofColor .a))) ≫ toSpaces)
  isEquivalence_module : IsCategoricalEquivalence (pullback.fst q (const (X := Δ[0])
    (lmVertex (LM.ofColor .m))) ≫ toSpaces)
  active (e : total _⦋1⦌) : IsActiveOver (q ≫ lmProj) e → IsCocartesianEdge q e →
    IsEquivalenceEdge (toSpaces.app _ e)

/-- An object `(C^⊗, A)` of `Cat^Alg_∞(K)`: `C` admits `K`-indexed colimits, `⊗` preserves them
separately in each variable (`c ⊗ -` and `- ⊗ c`), and `A` is an algebra of `C`.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
structure MonoidalAlgebraPair (𝒦 : Set SSet.{u}) where
  /-- `C^⊗`. -/
  total : SSet.{u}
  /-- `C^⊗ → Assoc^⊗`. -/
  q : total ⟶ assNerve.{u}
  isMonoidal : IsMonoidalInfinityCategory q
  colimitComplete : ∀ K ∈ 𝒦, AdmitsColimitsOfShape (monoidalUnderlying q) K
  /-- `c ⊗ -` and `- ⊗ c` preserve `K`-indexed colimits, `K ∈ 𝒦`. -/
  distributes : ∀ K ∈ 𝒦, ∀ (T : MonoidalTensorUnit q) (c : (monoidalUnderlying q) _⦋0⦌),
    PreservesColimitCoconesOfShape (lift (const c) (𝟙 _) ≫ T.tensor) K ∧
      PreservesColimitCoconesOfShape (tensorRight T c) K
  /-- `A ∈ Alg(C)`. -/
  algebra : (assocAlgebras q : SSet.{u}) _⦋0⦌

/-- `RM^⊗ → Assoc^⊗`, `LM.toAss` with each fibre reversed.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
def rmToAss : lmNerve.{u} ⟶ assNerve.{u} := lmToAss ≫ assReverse

/-- `RMod_A(C)`, the right `A`-modules in `C`.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
abbrev MonoidalAlgebraPair.rightModules {𝒦 : Set SSet.{u}} (X : MonoidalAlgebraPair 𝒦) :
    SSet.{u} :=
  operadRightModules assProj rmToAss X.q
    (relativeFunctorSpace.toHom ((assocAlgebras X.q).ι.app _ X.algebra))

/-- The action `⊗ : C × M → M` preserves `K`-indexed colimits separately in each variable.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
def LeftTensorAction.PreservesColimitsOfShape {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}
    (T : LeftTensorAction q) (K : SSet.{u}) : Prop :=
  (∀ c, PreservesColimitCoconesOfShape (T.tensorLeft c) K) ∧
    ∀ m, PreservesColimitCoconesOfShape (lift (𝟙 _) (const m) ≫ T.act) K

/-- The forgetful `RMod_A(C) → C` on vertices: a right `A`-module goes to its value at the module
colour `m`, a vertex of `C^⊗` over `⟨1⟩`.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
def MonoidalAlgebraPair.rightModuleForget {𝒦 : Set SSet.{u}} (X : MonoidalAlgebraPair 𝒦)
    (M : X.rightModules _⦋0⦌) : X.total _⦋0⦌ :=
  (relativeFunctorSpace.toHom ((edgePreservingFunctors rmToAss X.q (IsInertOver lmProj)
    (IsInertOver (X.q ≫ assProj))).ι.app _ ((pullback.fst _ _ : X.rightModules ⟶ _).app _ M))).app _
      (lmVertex (LM.ofColor .m))

/-- `Θ : Cat^Alg_∞(K) → Cat^Mod_∞(K)` on objects, for `N(Δ)^op ∈ K`: `(C^⊗, A)` goes to a
`K`-cocomplete left-tensored weak enrichment of `RMod_A(C)` over `C^⊗` (algebra part `≃ C^⊗` over
`Assoc^⊗`), a `C`-module structure on `RMod_A(C)` whose forgetful functor to `C` is compatible
with the `C`-action and `A`-linear: the action `C × RMod_A(C) → RMod_A(C)` preserves
`K`-colimits in each variable, and the forgetful `RMod_A(C) → C` carries a `C`-linear structure,
a map over `LM^⊗` from `Θ(C^⊗, A)` to `C^⊗ ×_{Assoc^⊗} LM^⊗` (`C` acting on itself) carrying
coCartesian edges to coCartesian edges, `toAlgebra` on the algebra part and
`rightModuleForget ∘ toModule` on module vertices, compatible with the right `A`-action
(`forget_aLinear`). The compatibility is stated operadically: both routes
`c ⊗ θ(M) ⊗ A → θ(c ⊳ M)` are edges of `C^⊗` out of one vertex over `⟨3⟩`, so no associator
is needed. It excludes the twist `M(G, ε)` (`C = Vec_G`, `G = ℤ/2 × ℤ/2`, `A = ⊕_g δ_g`,
`ε((a, b), (c, d)) = (-1)^{ad}`, `λ_g(x) = ε(g, x)⁻¹` on `δ_g ⊗ N_x`), which meets every other
field: there the two routes differ by `λ_g(x) / λ_g(xh) = ε(g, h)`.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-functor-theta-cat-alg-infty-k-cat-mod-infty-k-sending-c. -/
structure RightModuleFunctor (𝒦 : Set SSet.{u}) where
  /-- `N(Δ)^op ∈ K`. -/
  simplexCategoryOp_mem : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ∈ 𝒦
  /-- `Θ(C^⊗, A)`. -/
  obj (X : MonoidalAlgebraPair 𝒦) : WeakEnrichment X.q X.rightModules
  isLeftTensored (X : MonoidalAlgebraPair 𝒦) : IsLeftTensored (obj X).q
  colimitComplete (X : MonoidalAlgebraPair 𝒦) :
    ∀ K ∈ 𝒦, AdmitsColimitsOfShape (lmModuleFiber (obj X).q) K
  action_preserves (X : MonoidalAlgebraPair 𝒦) (T : LeftTensorAction (obj X).q) :
    ∀ K ∈ 𝒦, T.PreservesColimitsOfShape K
  /-- `RMod_A(C) → C` is `C`-linear: `θ(c ⊗ M) ≃ c ⊗ θ(M)` for every action of `Θ(C^⊗, A)` and
  every tensor of `C`, `c` read in `C` through `O_a^⊗ ≃ C^⊗`. -/
  action_forget (X : MonoidalAlgebraPair 𝒦) (T : LeftTensorAction (obj X).q)
    (T' : MonoidalTensorUnit X.q) (c : (lmAlgebraFiber (obj X).q) _⦋0⦌)
    (M : (lmModuleFiber (obj X).q) _⦋0⦌) (a : (lmAlgebraPart (obj X).q) _⦋0⦌)
    (c' m' : (monoidalUnderlying X.q) _⦋0⦌) :
    (pullback.fst _ _ : lmAlgebraPart _ ⟶ _).app _ a =
      (pullback.fst _ _ : lmAlgebraFiber _ ⟶ _).app _ c →
    (monoidalι X.q).app _ c' = (obj X).toAlgebra.app _ a →
    (monoidalι X.q).app _ m' = X.rightModuleForget ((obj X).toModule.app _ M) →
    Nonempty (hoObj (X.rightModuleForget ((obj X).toModule.app _
      (T.act.app _ ((c, M) : (lmAlgebraFiber _ ⊗ lmModuleFiber _) _⦋0⦌)))) ≅
        hoObj ((monoidalι X.q).app _ (T'.tensor.app _
          ((c', m') : (monoidalUnderlying X.q ⊗ monoidalUnderlying X.q) _⦋0⦌))))
  /-- The `C`-linear forgetful `Θ(C^⊗, A) → C^⊗ ×_{Assoc^⊗} LM^⊗` (`C` acting on itself). -/
  forget (X : MonoidalAlgebraPair 𝒦) : (obj X).total ⟶ pullback X.q lmToAss
  forget_over (X : MonoidalAlgebraPair 𝒦) : forget X ≫ pullback.snd _ _ = (obj X).q
  forget_cocart (X : MonoidalAlgebraPair 𝒦) (e : (obj X).total _⦋1⦌) :
    IsCocartesianEdge (obj X).q e →
      IsCocartesianEdge (pullback.snd X.q lmToAss) ((forget X).app _ e)
  /-- On the algebra part `O_a^⊗` it is `toAlgebra : O_a^⊗ ≃ C^⊗`. -/
  forget_algebra (X : MonoidalAlgebraPair 𝒦) :
    pullback.fst (obj X).q assToLM ≫ forget X ≫ pullback.fst X.q lmToAss = (obj X).toAlgebra
  /-- On module vertices it is `rightModuleForget ∘ toModule`. -/
  forget_module (X : MonoidalAlgebraPair 𝒦) (M : (lmModuleFiber (obj X).q) _⦋0⦌) :
    (pullback.fst X.q lmToAss).app _
      ((forget X).app _ ((pullback.fst _ _ : lmModuleFiber (obj X).q ⟶ _).app _ M)) =
    X.rightModuleForget ((obj X).toModule.app _ M)
  /-- The `C`-linear structure is `A`-linear. `w` over `⟨3⟩` is read as `(A, c, θ(M))` through
  the coCartesian `p₀` (over `[0]`) and `p₁₂ : w → P = forget(c, M)` (over `([1], [2])`), and
  `p₀₂ : w → x₃ = M(a, m)` (over `([0], [2])`) agrees with them through `M`'s inert edges. Then
  `h₁ = e_f ⊔ id_A` (over `([0], [1, 2])`) followed by the action `ρ_N` of `N = c ⊳ M`, and
  `h₂ = id_c ⊔ ρ_M` (over `([1], [2, 0])`) followed by `e_f`, agree in `h(C^⊗)`. Every other slot
  identification is canonical: the `RM`-algebras of `N` and `M` at `LM.inertA 0`, `LM.inertM`,
  `LM.act 1`, and `forget` of the components of the transports `Hf`, `Hs`, `Ha` of `T`. -/
  forget_aLinear (X : MonoidalAlgebraPair 𝒦) (T : LeftTensorAction (obj X).q)
    (Hf Hs Ha : (lmAlgebraFiber (obj X).q ⊗ lmModuleFiber (obj X).q) ⊗ Δ[1] ⟶ (obj X).total) :
    IsCocartesianTransportOver (obj X).q (lmEdge (LM.inertA 0)) T.pair
      (fst _ _ ≫ pullback.fst _ _) Hf →
    IsCocartesianTransportOver (obj X).q (lmEdge LM.inertM) T.pair
      (snd _ _ ≫ pullback.fst _ _) Hs →
    IsCocartesianTransportOver (obj X).q (lmEdge (LM.act 1)) T.pair
      (T.act ≫ pullback.fst _ _) Ha →
    ∀ (c : (lmAlgebraFiber (obj X).q) _⦋0⦌) (M : (lmModuleFiber (obj X).q) _⦋0⦌),
    let cM : (lmAlgebraFiber (obj X).q ⊗ lmModuleFiber (obj X).q) _⦋0⦌ := (c, M)
    let rm (M' : (lmModuleFiber (obj X).q) _⦋0⦌) : lmNerve.{u} ⟶ X.total :=
      relativeFunctorSpace.toHom ((edgePreservingFunctors rmToAss X.q (IsInertOver lmProj)
        (IsInertOver (X.q ≫ assProj))).ι.app _
          ((pullback.fst _ _ : X.rightModules ⟶ _).app _ ((obj X).toModule.app _ M')))
    let tr (H : (lmAlgebraFiber (obj X).q ⊗ lmModuleFiber (obj X).q) ⊗ Δ[1] ⟶ (obj X).total) :
        X.total _⦋1⦌ :=
      (forget X ≫ pullback.fst _ _).app _ (yonedaEquiv (lift (const cM) (𝟙 Δ[1]) ≫ H))
    let P := (forget X ≫ pullback.fst _ _).app _ (T.pair.app _ cM)
    let N := T.act.app _ cM
    ∀ (w a x₁ x₃ y m c₀ : X.total _⦋0⦌) (p₀ : Edge w a) (p₁₂ h₂ : Edge w P) (p₀₂ : Edge w x₃)
      (h₁ : Edge w x₁) (k₁a : Edge x₁ a) (k₁m ρN : Edge x₁ y) (k₃a : Edge x₃ a)
      (k₃m ρM : Edge x₃ m) (kc : Edge P c₀) (km : Edge P m) (ef : Edge P y)
      (g₀ : Ass.Hom 3 1) (g₁₂ g₀₂ g₁ g₂ : Ass.Hom 3 2),
    k₁a.edge = (rm N).app _ (lmEdge (LM.inertA 0)) → k₁m.edge = (rm N).app _ (lmEdge LM.inertM) →
    ρN.edge = (rm N).app _ (lmEdge (LM.act 1)) → k₃a.edge = (rm M).app _ (lmEdge (LM.inertA 0)) →
    k₃m.edge = (rm M).app _ (lmEdge LM.inertM) → ρM.edge = (rm M).app _ (lmEdge (LM.act 1)) →
    kc.edge = tr Hf → km.edge = tr Hs → ef.edge = tr Ha →
    g₀.fibre = ![[0]] → g₁₂.fibre = ![[1], [2]] → g₀₂.fibre = ![[0], [2]] →
    g₁.fibre = ![[0], [1, 2]] → g₂.fibre = ![[1], [2, 0]] →
    X.q.app _ p₀.edge = assEdge g₀ → IsCocartesianEdge X.q p₀.edge →
    X.q.app _ p₁₂.edge = assEdge g₁₂ → IsCocartesianEdge X.q p₁₂.edge →
    X.q.app _ p₀₂.edge = assEdge g₀₂ → IsCocartesianEdge X.q p₀₂.edge →
    X.q.app _ h₁.edge = assEdge g₁ → X.q.app _ h₂.edge = assEdge g₂ →
    hoHom p₀₂ ≫ hoHom k₃a = hoHom p₀ → hoHom p₀₂ ≫ hoHom k₃m = hoHom p₁₂ ≫ hoHom km →
    hoHom h₁ ≫ hoHom k₁a = hoHom p₀ → hoHom h₁ ≫ hoHom k₁m = hoHom p₁₂ ≫ hoHom ef →
    hoHom h₂ ≫ hoHom kc = hoHom p₁₂ ≫ hoHom kc → hoHom h₂ ≫ hoHom km = hoHom p₀₂ ≫ hoHom ρM →
    hoHom h₁ ≫ hoHom ρN = hoHom h₂ ≫ hoHom ef

/-- `K` of `Ĉat^Alg_∞(K)`, `Ĉat^Mod_∞(K)`: the small (levelwise `u`-small) simplicial sets.
See more: Lurie, Higher Algebra, Notation 4.8.5.10.
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
def smallSimplicialSets : Set SSet.{u + 1} := {K | ∀ n, Small.{u} (K.obj n)}

/-- `Pr^Alg`: `(C^⊗, A)` in `Ĉat^Alg_∞(K)`, `K` the small simplicial sets (so `C` admits small
colimits and `⊗` preserves them separately in each variable), with `C` presentable.
See more: Lurie, Higher Algebra, Notation 4.8.5.10.
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
def MonoidalAlgebraPair.IsPresentable
    (X : MonoidalAlgebraPair.{u + 1} smallSimplicialSets.{u}) : Prop :=
  SSet.IsPresentable.{u} (monoidalUnderlying X.q)

/-- `Pr^Mod`: `(C^⊗, M)` in `Ĉat^Mod_∞(K)`, `q : O^⊗ → LM^⊗`, with `C` and `M` presentable, the
tensor `C × C → C` of the algebra part `O_a^⊗ → Assoc^⊗` preserving small colimits separately
in each variable (the functors `c ⊗ -` and `- ⊗ c`, as in `MonoidalAlgebraPair.distributes`),
and the action `C × M → M` preserving small colimits separately in each variable.
See more: Lurie, Higher Algebra, Notation 4.8.5.10.
See more: Lurie, Higher Algebra, §4.8.3, unnumbered (definition of `Cat^Mod_∞(K)`).
Catalogue: qt-not-large-versions-chat-infty-chat-alg-infty-k-chat-mod-infty-k. -/
def IsPresentableLeftTensored {O : SSet.{u + 1}} (q : O ⟶ lmNerve.{u + 1}) : Prop :=
  IsLeftTensored q ∧ SSet.IsPresentable.{u} (lmAlgebraFiber q) ∧
    SSet.IsPresentable.{u} (lmModuleFiber q) ∧
      (∀ K ∈ smallSimplicialSets.{u}, ∀ (T : MonoidalTensorUnit (lmAlgebraProj q))
        (c : (monoidalUnderlying (lmAlgebraProj q)) _⦋0⦌),
          PreservesColimitCoconesOfShape (lift (const c) (𝟙 _) ≫ T.tensor) K ∧
            PreservesColimitCoconesOfShape (tensorRight T c) K) ∧
      ∀ T : LeftTensorAction q, ∀ K ∈ smallSimplicialSets.{u}, T.PreservesColimitsOfShape K

/-- `RMod_A(C)` for `p : C^⊗ → N(Fin∗)` and `A ∈ Alg(C)`: the right `A`-modules of the monoidal
`C^⊗ ×_{Fin∗} Assoc^⊗ → Assoc^⊗`, `RM`-algebras along `rmToAss` restricting to the section
`(A, 𝟙)` (as `MonoidalAlgebraPair.rightModules`), so that `Θ_C(A) = Θ(C^⊗, A)` is the fibre of
`Θ` over `C`. For symmetric `C` this is `≃ LMod_{A^rev}(C)`, not `LMod_A(C)`.
See more: Lurie, Higher Algebra, Remark 4.8.5.19.
See more: Lurie, Higher Algebra, Construction 4.8.3.24.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
abbrev rightModulesOver {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u})
    (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  operadRightModules assProj rmToAss (pullback.snd p assProj)
    (pullback.lift (relativeFunctorSpace.toHom ((operadAlgebras assProj p).ι.app _ A)) (𝟙 _) (by
      have hc := congrArg (fun φ => yonedaEquiv.symm ((operadAlgebras assProj p).ι.app _ A) ≫ φ)
        (pullback.condition (f := (ihom assNerve.{u}).map p)
          (g := const (X := Δ[0]) (yonedaEquiv (curry (fst assNerve.{u} Δ[0] ≫ assProj)))))
      simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
      rw [Category.id_comp, relativeFunctorSpace.toHom, homOfVertex, Category.assoc,
        ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]))

/-- The forgetful `RMod_A(C) → C` on vertices: a right `A`-module goes to its value at the module
colour `m`, read in `C` through `C^⊗ ×_{Fin∗} Assoc^⊗ → C^⊗`.
See more: Lurie, Higher Algebra, Remark 4.8.5.19.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
def rightModuleForget {C : SSet.{u}} {p : C ⟶ finPointedNerve.{u}}
    {A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌} (M : (rightModulesOver p A) _⦋0⦌) :
    C _⦋0⦌ :=
  (pullback.fst p assProj).app _ ((relativeFunctorSpace.toHom
    ((edgePreservingFunctors rmToAss (pullback.snd p assProj) (IsInertOver lmProj)
      (IsInertOver (pullback.snd p assProj ≫ assProj))).ι.app _
        ((pullback.fst _ _ : rightModulesOver p A ⟶ _).app _ M))).app _
          (lmVertex (LM.ofColor .m)))

/-- `Θ_C : Alg(C) → LMod_C(Cat_∞(K))` on objects, for `N(Δ)^op ∈ K`, `C` symmetric monoidal,
`K`-cocomplete, `⊗` distributing over `K`-colimits: `A ↦ RMod_A(C)` (the fibre of `Θ` over `C`,
`Θ_C(A) = Θ(C^⊗, A)`), left-tensored over `C^⊗ ×_{Fin∗} Assoc^⊗`, `K`-cocomplete: a `C`-module
structure on `RMod_A(C)` whose forgetful functor to `C` is compatible with the `C`-action and
`A`-linear, the action preserving `K`-colimits in each variable and the forgetful
`RMod_A(C) → C` carrying a `C`-linear structure, a map over `LM^⊗` to
`(C^⊗ ×_{Fin∗} Assoc^⊗) ×_{Assoc^⊗} LM^⊗` carrying coCartesian edges to coCartesian edges,
`toAlgebra` on the algebra part and `rightModuleForget ∘ toModule` on module vertices,
compatible with the right `A`-action (`forget_aLinear`, stated operadically in
`h(C^⊗ ×_{Fin∗} Assoc^⊗)` as at `RightModuleFunctor`, with no associator). It excludes the
twist `M(G, ε)` at `C = Vec_{ℤ/2 × ℤ/2}`, `A = ⊕_g δ_g`, `ε((a, b), (c, d)) = (-1)^{ad}`
(`λ_g(x) = ε(g, x)⁻¹` on `δ_g ⊗ N_x`), which meets every other field.
See more: Lurie, Higher Algebra, Remark 4.8.5.19.
Catalogue: qt-con-the-symmetric-monoidal-functor-theta-c-alg-c-lmod-c-cat-inft. -/
structure LeftModuleFunctor (𝒦 : Set SSet.{u}) {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u}) where
  /-- `N(Δ)^op ∈ K`. -/
  simplexCategoryOp_mem : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ∈ 𝒦
  isSymmetricMonoidal : IsSymmetricMonoidalInfinityCategory p
  distributes : ∀ K ∈ 𝒦, AdmitsColimitsOfShape (underlyingCategory p) K ∧ TensorDistributesOver p K
  /-- `Θ_C(A)`, a weak enrichment of `RMod_A(C)`. -/
  obj (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    WeakEnrichment (pullback.snd p assProj) (rightModulesOver p A)
  isLeftTensored (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) : IsLeftTensored (obj A).q
  colimitComplete (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    ∀ K ∈ 𝒦, AdmitsColimitsOfShape (lmModuleFiber (obj A).q) K
  action_preserves (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌)
    (T : LeftTensorAction (obj A).q) : ∀ K ∈ 𝒦, T.PreservesColimitsOfShape K
  /-- `RMod_A(C) → C` is `C`-linear: `θ(c ⊗ M) ≃ c ⊗ θ(M)` for every action of `Θ_C(A)` and every
  tensor of `C`, `c` read in `C` through `O_a^⊗ ≃ C^⊗ ×_{Fin∗} Assoc^⊗`. -/
  action_forget (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (T : LeftTensorAction (obj A).q)
    (T' : TensorFunctor p) (c : (lmAlgebraFiber (obj A).q) _⦋0⦌)
    (M : (lmModuleFiber (obj A).q) _⦋0⦌) (a : (lmAlgebraPart (obj A).q) _⦋0⦌) (c' m' : Color p) :
    (pullback.fst _ _ : lmAlgebraPart _ ⟶ _).app _ a =
      (pullback.fst _ _ : lmAlgebraFiber _ ⟶ _).app _ c →
    (underlyingι p).app _ c' = (pullback.fst p assProj).app _ ((obj A).toAlgebra.app _ a) →
    (underlyingι p).app _ m' = rightModuleForget ((obj A).toModule.app _ M) →
    Nonempty (hoObj (rightModuleForget ((obj A).toModule.app _
      (T.act.app _ ((c, M) : (lmAlgebraFiber _ ⊗ lmModuleFiber _) _⦋0⦌)))) ≅
        hoObj ((underlyingι p).app _ (T'.tensor.app _
          ((c', m') : (underlyingCategory p ⊗ underlyingCategory p) _⦋0⦌))))
  /-- The `C`-linear forgetful `Θ_C(A) → (C^⊗ ×_{Fin∗} Assoc^⊗) ×_{Assoc^⊗} LM^⊗`. -/
  forget (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    (obj A).total ⟶ pullback (pullback.snd p assProj) lmToAss
  forget_over (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    forget A ≫ pullback.snd _ _ = (obj A).q
  forget_cocart (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (e : (obj A).total _⦋1⦌) :
    IsCocartesianEdge (obj A).q e →
      IsCocartesianEdge (pullback.snd (pullback.snd p assProj) lmToAss) ((forget A).app _ e)
  /-- On the algebra part `O_a^⊗` it is `toAlgebra : O_a^⊗ ≃ C^⊗ ×_{Fin∗} Assoc^⊗`. -/
  forget_algebra (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) :
    pullback.fst (obj A).q assToLM ≫ forget A ≫ pullback.fst _ lmToAss = (obj A).toAlgebra
  /-- On module vertices it is `rightModuleForget ∘ toModule`. -/
  forget_module (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌)
    (M : (lmModuleFiber (obj A).q) _⦋0⦌) :
    (pullback.fst p assProj).app _ ((pullback.fst _ lmToAss).app _
      ((forget A).app _ ((pullback.fst _ _ : lmModuleFiber (obj A).q ⟶ _).app _ M))) =
    rightModuleForget ((obj A).toModule.app _ M)
  /-- The `C`-linear structure is `A`-linear, in `h(C^⊗ ×_{Fin∗} Assoc^⊗)`, as
  `RightModuleFunctor.forget_aLinear` with `pullback.snd p assProj` for `X.q`. -/
  forget_aLinear (A : (operadAlgebras assProj p : SSet.{u}) _⦋0⦌) (T : LeftTensorAction (obj A).q)
    (Hf Hs Ha : (lmAlgebraFiber (obj A).q ⊗ lmModuleFiber (obj A).q) ⊗ Δ[1] ⟶ (obj A).total) :
    IsCocartesianTransportOver (obj A).q (lmEdge (LM.inertA 0)) T.pair
      (fst _ _ ≫ pullback.fst _ _) Hf →
    IsCocartesianTransportOver (obj A).q (lmEdge LM.inertM) T.pair
      (snd _ _ ≫ pullback.fst _ _) Hs →
    IsCocartesianTransportOver (obj A).q (lmEdge (LM.act 1)) T.pair
      (T.act ≫ pullback.fst _ _) Ha →
    ∀ (c : (lmAlgebraFiber (obj A).q) _⦋0⦌) (M : (lmModuleFiber (obj A).q) _⦋0⦌),
    let cM : (lmAlgebraFiber (obj A).q ⊗ lmModuleFiber (obj A).q) _⦋0⦌ := (c, M)
    let rm (M' : (lmModuleFiber (obj A).q) _⦋0⦌) : lmNerve.{u} ⟶ pullback p assProj :=
      relativeFunctorSpace.toHom ((edgePreservingFunctors rmToAss (pullback.snd p assProj)
        (IsInertOver lmProj) (IsInertOver (pullback.snd p assProj ≫ assProj))).ι.app _
          ((pullback.fst _ _ : rightModulesOver p A ⟶ _).app _ ((obj A).toModule.app _ M')))
    let tr (H : (lmAlgebraFiber (obj A).q ⊗ lmModuleFiber (obj A).q) ⊗ Δ[1] ⟶ (obj A).total) :
        (pullback p assProj) _⦋1⦌ :=
      (forget A ≫ pullback.fst _ _).app _ (yonedaEquiv (lift (const cM) (𝟙 Δ[1]) ≫ H))
    let P := (forget A ≫ pullback.fst _ _).app _ (T.pair.app _ cM)
    let N := T.act.app _ cM
    ∀ (w a x₁ x₃ y m c₀ : (pullback p assProj) _⦋0⦌) (p₀ : Edge w a) (p₁₂ h₂ : Edge w P)
      (p₀₂ : Edge w x₃) (h₁ : Edge w x₁) (k₁a : Edge x₁ a) (k₁m ρN : Edge x₁ y)
      (k₃a : Edge x₃ a) (k₃m ρM : Edge x₃ m) (kc : Edge P c₀) (km : Edge P m) (ef : Edge P y)
      (g₀ : Ass.Hom 3 1) (g₁₂ g₀₂ g₁ g₂ : Ass.Hom 3 2),
    k₁a.edge = (rm N).app _ (lmEdge (LM.inertA 0)) → k₁m.edge = (rm N).app _ (lmEdge LM.inertM) →
    ρN.edge = (rm N).app _ (lmEdge (LM.act 1)) → k₃a.edge = (rm M).app _ (lmEdge (LM.inertA 0)) →
    k₃m.edge = (rm M).app _ (lmEdge LM.inertM) → ρM.edge = (rm M).app _ (lmEdge (LM.act 1)) →
    kc.edge = tr Hf → km.edge = tr Hs → ef.edge = tr Ha →
    g₀.fibre = ![[0]] → g₁₂.fibre = ![[1], [2]] → g₀₂.fibre = ![[0], [2]] →
    g₁.fibre = ![[0], [1, 2]] → g₂.fibre = ![[1], [2, 0]] →
    (pullback.snd p assProj).app _ p₀.edge = assEdge g₀ →
      IsCocartesianEdge (pullback.snd p assProj) p₀.edge →
    (pullback.snd p assProj).app _ p₁₂.edge = assEdge g₁₂ →
      IsCocartesianEdge (pullback.snd p assProj) p₁₂.edge →
    (pullback.snd p assProj).app _ p₀₂.edge = assEdge g₀₂ →
      IsCocartesianEdge (pullback.snd p assProj) p₀₂.edge →
    (pullback.snd p assProj).app _ h₁.edge = assEdge g₁ →
      (pullback.snd p assProj).app _ h₂.edge = assEdge g₂ →
    hoHom p₀₂ ≫ hoHom k₃a = hoHom p₀ → hoHom p₀₂ ≫ hoHom k₃m = hoHom p₁₂ ≫ hoHom km →
    hoHom h₁ ≫ hoHom k₁a = hoHom p₀ → hoHom h₁ ≫ hoHom k₁m = hoHom p₁₂ ≫ hoHom ef →
    hoHom h₂ ≫ hoHom kc = hoHom p₁₂ ≫ hoHom kc → hoHom h₂ ≫ hoHom km = hoHom p₀₂ ≫ hoHom ρM →
    hoHom h₁ ≫ hoHom ρN = hoHom h₂ ≫ hoHom ef

/-- `χ(A, B) = Alg(T) ×_{Alg(C) × Alg(D)} {(A, B)}` for a pairing `λ = (λ₁, λ₂) : T^⊗ → C^⊗, D^⊗`
of maps over `Assoc^⊗` (for `T = TwArr(C)`, `D = C^op`), `A ∈ Alg(C)`, `B ∈ Alg(D)`: the fibre
of the map classifying `χ`.
See more: Lurie, Higher Algebra, p. 802, prose.
Catalogue: qt-con-functor-classifying-algebra-object-pairings-in-twarr-c. -/
abbrev algebraPairings {T C D : SSet.{u}} (qT : T ⟶ assNerve.{u}) (qC : C ⟶ assNerve.{u})
    (qD : D ⟶ assNerve.{u}) (l₁ : T ⟶ C) (l₂ : T ⟶ D) (_h₁ : l₁ ≫ qC = qT) (_h₂ : l₂ ≫ qD = qT)
    (A : (assocAlgebras qC : SSet.{u}) _⦋0⦌) (B : (assocAlgebras qD : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  fiber ((assocAlgebras qT).ι ≫ pullback.fst _ _ ≫
    lift ((ihom assNerve.{u}).map l₁) ((ihom assNerve.{u}).map l₂))
    (((assocAlgebras qC).ι ≫ pullback.fst _ _).app _ A,
      ((assocAlgebras qD).ι ≫ pullback.fst _ _).app _ B)

end SSet

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A pointing of `F : J ⥤ C`: maps `𝟙 → F(j)` from the unit, natural in `j`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, §3.1, p. 30.
Catalogue: qt-def-pointing-in-a-higher-morita-theory. -/
abbrev Pointing {J : Type*} [Category J] (F : J ⥤ C) : Type _ := (Functor.const J).obj (𝟙_ C) ⟶ F

/-- The canonical pointing of a `Disc`-algebra from an initial empty `X`: `𝟙 ≅ A(X) → A(V)`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, §3.1, p. 30.
Catalogue: qt-def-pointing-in-a-higher-morita-theory. -/
def _root_.IsotopyDiscAlgebra.pointing [SymmetricCategory C] {n : ℕ} {D : Type*} [Category D]
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {U : D ⥤ SmoothMfld n} (A : IsotopyDiscAlgebra U C)
    {X : D}
    (hX : IsEmpty (U.obj X).carrier) (h : IsInitial X) :
    (Functor.const D).obj (𝟙_ C) ⟶ A.toFunctor where
  app V := A.unit X hX ≫ A.toFunctor.map (h.to V)
  naturality V W f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    rw [h.hom_ext (h.to V ≫ f) (h.to W)]

end CategoryTheory
