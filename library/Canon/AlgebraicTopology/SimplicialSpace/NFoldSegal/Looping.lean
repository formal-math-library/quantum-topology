import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

/-- The unique morphism `(0,…,0) ⟶ k` of `(Δᵒᵖ)ᴺ`: the degeneracy `[k_j] → [0]` in each
coordinate.
An auxiliary indexing morphism inducing the iterated degeneracy; Definition 2.17 is not its
defining passage.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.17.
Catalogue: qt-def-mapping-space-hom-object. -/
def fromZero {N : ℕ} (k : Fin N → SimplexCategoryᵒᵖ) : (fun _ => op ⦋0⦌) ⟶ k :=
  fun j => (const (k j).unop ⦋0⦌ 0).op

/-- The image `x_k ∈ X_{0,k}` of an object `x ∈ X_{0,…,0}` under the degeneracies.
It is the structure map of the constant diagram `{x} → X_{0,•,…,•}`, implicit in the source's
construction of `Hom_X(x,y)` and not a notion printed there.
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: spaces are Delta-generated topological spaces, a standard convenient category with the weak homotopy theory of `Top`; no Segal condition is needed for the construction, so `X` is any (m+1)-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.17.
Catalogue: qt-def-mapping-space-hom-object. -/
def degen (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (x : X.obj fun _ => op ⦋0⦌)
    (k : Fin m → SimplexCategoryᵒᵖ) : (level X 0).obj k :=
  (X.map (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, k)))).hom.hom x

/-- The space `Hom_X(x,y)_k`: triples `(γ, f, δ)` with `f ∈ X_{1,k}`, `γ` a path in `X_{0,k}`
from `x` to the source `d₁ f` and `δ` a path from the target `d₀ f` to `y`.
The homotopy fibre product is modelled as this double mapping path space, with the convention
source = `d₁` (vertex 0) and target = `d₀` (vertex 1); `X` need not be a Segal space.
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: spaces are Delta-generated topological spaces, a standard convenient category with the weak homotopy theory of `Top`; no Segal condition is needed for the construction, so `X` is any (m+1)-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.17.
Catalogue: qt-def-mapping-space-hom-object. -/
abbrev homSpace (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y : X.obj fun _ => op ⦋0⦌) (k : Fin m → SimplexCategoryᵒᵖ) : Type u :=
  {p : C(I, (level X 0).obj k) × (level X 1).obj k × C(I, (level X 0).obj k) //
    p.1 0 = degen X x k ∧ p.1 1 = (((curryAt 0 X).map (δ (n := 0) 1).op).app k).hom.hom p.2.1 ∧
      p.2.2 0 = (((curryAt 0 X).map (δ (n := 0) 0).op).app k).hom.hom p.2.1 ∧
        p.2.2 1 = degen X y k}

/-- `Hom_X(x,y)` as an (n-1)-fold simplicial object in `TopCat`: `k ↦ Hom_X(x,y)_k`, a map
`φ : k → k'` acting by `X_{0,φ}` on paths and `X_{1,φ}` on `f`.
This is the `TopCat`-valued stage of `homObject` before the Delta-generated coreflection, not a
separate notion of the source; like it, it is defined for any `X`, with no Segal hypothesis.
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: spaces are Delta-generated topological spaces, a standard convenient category with the weak homotopy theory of `Top`; no Segal condition is needed for the construction, so `X` is any (m+1)-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.17.
Catalogue: qt-def-mapping-space-hom-object. -/
def homTop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (x y : X.obj fun _ => op ⦋0⦌) :
    (Fin m → SimplexCategoryᵒᵖ) ⥤ TopCat.{u} where
  obj k := TopCat.of (homSpace X x y k)
  map {k k'} φ :=
    have hz : ∀ {t t' : Fin (m + 1) → SimplexCategoryᵒᵖ} (f : t ⟶ t'),
        fromZero t ≫ f = fromZero t' := fun _ =>
      funext fun _ => Quiver.Hom.unop_inj (eq_const_to_zero _)
    have hd : ∀ z : X.obj fun _ => op ⦋0⦌, ((level X 0).map φ).hom.hom (degen X z k) =
        degen X z k' := fun z => by
      let b := (insertCoordinate 0).map ((𝟙 (op ⦋0⦌), φ) : (op ⦋0⦌, k) ⟶ (op ⦋0⦌, k'))
      have h := X.map_comp (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, k))) b
      rw [hz b] at h
      exact (congrArg (fun g : X.obj _ ⟶ X.obj _ => g.hom.hom z) h).symm
    have hn : ∀ (i : Fin 2) (f : (level X 1).obj k),
        ((level X 0).map φ).hom.hom ((((curryAt 0 X).map (δ i).op).app k).hom.hom f) =
          (((curryAt 0 X).map (δ i).op).app k').hom.hom (((level X 1).map φ).hom.hom f) :=
      fun i f =>
        (congrArg (fun g => g.hom.hom f) (((curryAt 0 X).map (δ i).op).naturality φ)).symm
    TopCat.ofHom
      { toFun := fun p => ⟨(((level X 0).map φ).hom.hom.comp p.1.1,
          ((level X 1).map φ).hom.hom p.1.2.1, ((level X 0).map φ).hom.hom.comp p.1.2.2),
          (congrArg _ p.2.1).trans (hd x), (congrArg _ p.2.2.1).trans (hn _ _),
          (congrArg _ p.2.2.2.1).trans (hn _ _), (congrArg _ p.2.2.2.2).trans (hd y)⟩
        continuous_toFun := Continuous.subtype_mk
          (((ContinuousMap.continuous_postcomp _).comp
            (continuous_fst.comp continuous_subtype_val)).prodMk
            ((((level X 1).map φ).hom.hom.continuous.comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
              ((ContinuousMap.continuous_postcomp _).comp
                (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _ }
  map_id k := by
    ext p <;> simp only [Nat.reduceAdd, Fin.isValue, Functor.map_id,
      ObjectProperty.FullSubcategory.id_hom, TopCat.hom_id, ContinuousMap.id_comp,
      ContinuousMap.id_apply, Prod.mk.eta, Subtype.coe_eta, ConcreteCategory.hom_ofHom,
      ContinuousMap.coe_mk]
  map_comp φ ψ := by
    ext p <;> simp only [Nat.reduceAdd, Fin.isValue, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, TopCat.hom_comp, ContinuousMap.comp_assoc,
      ContinuousMap.comp_apply, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]

/-- The (n-1)-fold simplicial space of morphisms `Hom_X(x,y) = {x} ×^h_{X_{0,•}} X_{1,•} ×^h_{X_{0,•}}
{y}` of an n-fold Segal space `X`, levelwise `homSpace` with the Delta-generated topology.
It is defined for any n-fold simplicial space `X`, wider than the source, which takes `X` Segal;
statements that use the Segal property must assume `IsSegalSpace X`. The model is the double
mapping path space (source `d₁`, target `d₀`), then the passage to Delta-generated spaces.
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: spaces are Delta-generated topological spaces, a standard convenient category with the weak homotopy theory of `Top`; no Segal condition is needed for the construction, so `X` is any (m+1)-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.17.
Catalogue: qt-def-mapping-space-hom-object. -/
def homObject (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x y : X.obj fun _ => op ⦋0⦌) : NFoldSimplicialObject m DeltaGenerated.{u} :=
  homTop X x y ⋙ TopCat.toDeltaGenerated

/-- The looping `Ω_x(X) = Hom_X(x,x)` of an n-fold Segal space `X` at an object `x`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.20.
Catalogue: qt-def-looping. -/
def looping (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : NFoldSimplicialObject m DeltaGenerated.{u} :=
  homObject X x x

/-- The identity loop `1_x = (x, s₀ x, x) ∈ Ω_x(X)_{0,…,0}` (`Ω_x X = Hom_X(x,x)`, Definition
2.20): `x` as a trivial 1-morphism, with
constant paths and the degenerate edge `s₀ x ∈ X_{1,0,…,0}`. It is the object at which `Ω_x(X)` is
looped in the next step of `iteratedLooping`, which is the iterated looping itself.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
def idLoop (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) (x : X.obj fun _ => op ⦋0⦌) :
    (homObject X x x).obj fun _ => op ⦋0⦌ :=
  have hz : ∀ {t t' : Fin (m + 1) → SimplexCategoryᵒᵖ} (f : t ⟶ t'),
      fromZero t ≫ f = fromZero t' := fun _ =>
    funext fun _ => Quiver.Hom.unop_inj (eq_const_to_zero _)
  have hs : ∀ i : Fin 2, degen X x _ = (((curryAt 0 X).map (δ i).op).app _).hom.hom
      ((X.map (fromZero ((insertCoordinate 0).obj (op ⦋1⦌, fun _ => op ⦋0⦌)))).hom.hom x) :=
    fun _ => ((congrArg (fun g => g.hom.hom x) (X.map_comp _ _)).symm.trans
      (congrArg (fun f => (X.map f).hom.hom x) (hz _))).symm
  (⟨(ContinuousMap.const _ (degen X x _),
    (X.map (fromZero ((insertCoordinate 0).obj (op ⦋1⦌, fun _ => op ⦋0⦌)))).hom.hom x,
    ContinuousMap.const _ (degen X x _)), rfl, hs _, hs _, rfl⟩ :
    homSpace X x x fun _ => op ⦋0⦌)

/-- The k-fold iterated looping `Ω^k_x(X)`, an (n-k)-fold simplicial space: `Ω^0_x X = X` and
`Ω^{k+1}_x X = Ω^k_{1_x}(Ω_x X)` with `Ω_x X = Hom_X(x,x)`, where `x` is regarded as a trivial
k-morphism via the degeneracies (`idLoop`); unfolded, `Ω^{k+1}_x X = Ω_x(Ω^k_x X)`.
The source's Segal hypothesis on X is dropped.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
Convention: spaces are Delta-generated topological spaces, a standard convenient category with the weak homotopy theory of `Top`; no Segal condition is needed for the construction, so `X` is any (m+k)-fold simplicial space.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 2.21.
Catalogue: qt-def-iterated-looping. -/
def iteratedLooping (k : ℕ) (X : NFoldSimplicialObject (m + k) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : NFoldSimplicialObject m DeltaGenerated.{u} :=
  match k, X, x with
  | 0, X, _ => X
  | k + 1, X, x => iteratedLooping k (homObject X x x) (idLoop X x)

/-- The map `* → Y` from the one-point space picking `y`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.13.
Catalogue: qt-def-connected-0-connected-n-fold-segal-space. -/
def pointMap {Y : DeltaGenerated.{u}} (y : Y) : DeltaGenerated.of PUnit.{u + 1} ⟶ Y :=
  ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ y))

/-- A connected (0-connected) n-fold Segal space pointed at `x ∈ X_{0,…,0}` (a map `* → X`):
`X` is an n-fold Segal space and `* → X_{0,•,…,•}` is a weak equivalence, i.e. `* → X_{0,k}` at
the degenerate point `x_k` is a weak homotopy equivalence for every `k`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.13.
Catalogue: qt-def-connected-0-connected-n-fold-segal-space. -/
def IsConnectedSegalSpace (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : Prop :=
  IsSegalSpace X ∧ ∀ k : Fin m → SimplexCategoryᵒᵖ,
    DeltaGenerated.weakHomotopyEquivalences (pointMap (degen X x k))

/-- A j-connected n-fold Segal space (`j` 0-based: the number of leading 1s, so the index `0`
sits at position `j`): `X` is an n-fold Segal space and `X_{1,…,1,0,•,…,•}` (`j` ones) is
weakly equivalent to the point: some `x ∈ X_{0,…,0}` makes `* → X_{1,…,1,0,k}` at its
degeneracy a weak equivalence for every `k`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 3.20.
Catalogue: qt-def-j-connected-n-fold-segal-space. -/
def IsJConnectedSegalSpace (j : Fin (m + 1))
    (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) : Prop :=
  IsSegalSpace X ∧ ∃ x : X.obj fun _ => op ⦋0⦌, ∀ k : Fin (m + 1) → SimplexCategoryᵒᵖ,
    DeltaGenerated.weakHomotopyEquivalences
      (pointMap (Y := (globSlice j (fun _ => op ⦋1⦌) X).obj k) ((X.map (fromZero _)).hom.hom x))

end CategoryTheory.NFoldSimplicialObject
