import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Presentable.DGCategory.Rigid
import Canon.CategoryTheory.Monoidal.AlgebraObject.ModuleCategory
import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.TStructure.Basic
import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Canon.AlgebraicTopology.Quasicategory.Localization
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso


universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

/-- Invertibility data of an edge of a product of simplicial sets, from such data of its two
components.

See more: standard notion (an edge of a product is invertible when its two components are) -/
def SSet.Edge.InvStruct.prod {X Z : SSet.{v}} {a : X _⦋1⦌} {b : Z _⦋1⦌}
    (I : (Edge.mk' a).InvStruct) (J : (Edge.mk' b).InvStruct) :
    (Edge.mk' (X := X ⊗ Z) (a, b)).InvStruct where
  inv := Edge.mk (I.inv.edge, J.inv.edge) (Prod.ext I.inv.src_eq J.inv.src_eq)
    (Prod.ext I.inv.tgt_eq J.inv.tgt_eq)
  homInvId := .mk (I.homInvId.simplex, J.homInvId.simplex) (Prod.ext I.homInvId.d₂ J.homInvId.d₂)
    (Prod.ext I.homInvId.d₀ J.homInvId.d₀) (Prod.ext I.homInvId.d₁ J.homInvId.d₁)
  invHomId := .mk (I.invHomId.simplex, J.invHomId.simplex) (Prod.ext I.invHomId.d₂ J.invHomId.d₂)
    (Prod.ext I.invHomId.d₀ J.invHomId.d₀) (Prod.ext I.invHomId.d₁ J.invHomId.d₁)

namespace AlgebraicGeometry

namespace AffineQCoh

/-- The cochain complexes of modules over the global sections `Γ(S, O)` of an affine scheme. -/
abbrev ModuleComplex (S : AffineScheme.{u}) : Type (u + 1) :=
  CochainComplex (ModuleCat.{u} (AffineScheme.Γ.obj (op S))) ℤ

/-- The complex `Γ(S, O)` in degree `0`. -/
def sectionsComplex (S : AffineScheme.{u}) : ModuleComplex S :=
  (HomologicalComplex.single (ModuleCat.{u} (AffineScheme.Γ.obj (op S))) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of _ (AffineScheme.Γ.obj (op S)))

/-- A complex is connective if it is exact in positive degrees. -/
def IsConnectiveComplex {S : AffineScheme.{u}} (K : ModuleComplex S) : Prop :=
  ∀ i : ℤ, 0 < i → K.ExactAt i

/-- Restriction of scalars along `Γ(T, O) → Γ(S, O)`, on complexes, for `f : S ⟶ T`. -/
def restrictComplex {S T : AffineScheme.{u}} (f : S ⟶ T) : ModuleComplex S ⥤ ModuleComplex T :=
  (ModuleCat.restrictScalars.{u} (AffineScheme.Γ.map f.op).hom).mapHomologicalComplex _

end AffineQCoh

/-- The assignment `S ↦ QCoh(S)`, `f ↦ f^*` on affine schemes, with values in differential
graded categories over coefficients `(V, μ)`, together with its tensor products and t-structures.

For an affine scheme `S`, the map `complexes S` exhibits the underlying ∞-category of `QCoh(S)`
as the localization of complexes of `Γ(S, O)`-modules at quasi-isomorphisms, so it is the derived
∞-category of `Γ(S, O)`, with `Γ(S, O)` in degree `0` corresponding to the free module `point`.
For `f : S ⟶ T`, the direct image `directImage f` is restriction of scalars along
`Γ(T, O) → Γ(S, O)` on complexes, and the pullback `f^*` is a colimit-preserving `V`-linear left
adjoint of it, hence derived base change.  The tensor product is symmetric, preserves colimits
in each variable, is balanced over `V` and has unit `Γ(S, O)`; a complex is connective exactly
when its cohomology vanishes in positive degrees.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: affine schemes are classical over `ℤ`, not derived over a field, as suffices for classical prestacks (Lemma 1.2.2, p.182); `(V, μ)` is any coefficients acting on all these categories, linearity is kept to first order, and pullback is presented as a strict functor; tensor products (p.196) and t-structures are recorded too. -/
structure AffineQCoh (V : SSet.{u + 1}) (μ : V.MonoidalData) where
  /-- The algebra object of functions on `S`. -/
  ring (S : AffineScheme.{u}) : μ.AlgebraObject
  /-- `QCoh(S)`, the modules over the functions on `S`. -/
  modules (S : AffineScheme.{u}) : μ.ModuleCategory.{w} (ring S)
  /-- A complex of `Γ(S, O)`-modules as an object of `QCoh(S)`. -/
  complexes (S : AffineScheme.{u}) :
    nerve (AffineQCoh.ModuleComplex S) ⟶ (modules S).cat.carrier
  /-- `QCoh(S)` is the localization of complexes at quasi-isomorphisms. -/
  isLocalization_complexes (S : AffineScheme.{u}) : QCat.IsLocalization
    (ObjectProperty.homMk (complexes S) :
      (⟨nerve (AffineQCoh.ModuleComplex S), inferInstance⟩ : QCat) ⟶
        ⟨_, (modules S).cat.isPresentable.1⟩)
    {e | QuasiIso (e : ComposableArrows (AffineQCoh.ModuleComplex S) 1).hom}
  /-- The complex `Γ(S, O)` corresponds to the free module of rank one. -/
  complexes_point (S : AffineScheme.{u}) : ∃ e : Edge
    ((complexes S).app _ (nerveEquiv.symm (AffineQCoh.sectionsComplex S))) (modules S).point,
    Nonempty e.InvStruct
  /-- The pullback `f^*`. -/
  pullback {S T : AffineScheme.{u}} (f : S ⟶ T) : (modules T).cat.carrier ⟶ (modules S).cat.carrier
  pullback_id (S : AffineScheme.{u}) : pullback (𝟙 S) = 𝟙 _
  pullback_comp {S T U : AffineScheme.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    pullback (f ≫ g) = pullback g ≫ pullback f
  /-- The direct image `f_*`. -/
  directImage {S T : AffineScheme.{u}} (f : S ⟶ T) :
    (modules S).cat.carrier ⟶ (modules T).cat.carrier
  /-- The direct image of a complex is its restriction of scalars. -/
  directImage_complexes {S T : AffineScheme.{u}} (f : S ⟶ T) :
    ∃ H : Homotopy (complexes S ≫ directImage f)
      (nerveMap (AffineQCoh.restrictComplex f) ≫ complexes T), H.ComponentwiseInvertible
  /-- The pullback is left adjoint to the direct image. -/
  pullback_adjoint {S T : AffineScheme.{u}} (f : S ⟶ T) :
    Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (pullback f) :
        (⟨_, (modules T).cat.isPresentable.1⟩ : QCat) ⟶ ⟨_, (modules S).cat.isPresentable.1⟩)
      (ObjectProperty.homMk (directImage f)))
  /-- The pullback is continuous. -/
  pullback_continuous {S T : AffineScheme.{u}} (f : S ⟶ T) :
    PreservesSmallColimits.{w} (pullback f)
  /-- The pullback is `V`-linear. -/
  pullback_linear {S T : AffineScheme.{u}} (f : S ⟶ T) :
    ∃ H : Homotopy ((modules T).cat.action.act ≫ pullback f)
      ((V ◁ pullback f) ≫ (modules S).cat.action.act), H.ComponentwiseInvertible
  /-- The tensor product of `QCoh(S)`. -/
  monoidal (S : AffineScheme.{u}) : (modules S).cat.carrier.MonoidalData
  symmetric (S : AffineScheme.{u}) : (monoidal S).SymmetricData
  /-- The tensor product is continuous in each variable and balanced over the action of `V`. -/
  tensor_bicontinuous (S : AffineScheme.{u}) :
    IsBalancedBicontinuous.{w} (modules S).cat.action (monoidal S).tensor
  unit_eq (S : AffineScheme.{u}) : (monoidal S).unit = (modules S).point
  pullback_tensor {S T : AffineScheme.{u}} (f : S ⟶ T) : (monoidal T).tensor ≫ pullback f =
    lift (fst _ _ ≫ pullback f) (snd _ _ ≫ pullback f) ≫ (monoidal S).tensor
  pullback_unit {S T : AffineScheme.{u}} (f : S ⟶ T) :
    (pullback f).app _ (monoidal T).unit = (monoidal S).unit
  /-- The t-structure of `QCoh(S)`. -/
  t (S : AffineScheme.{u}) : (modules S).cat.carrier.TStructure
  /-- A complex is connective exactly when it is exact in positive degrees. -/
  le_complexes (S : AffineScheme.{u}) (K : AffineQCoh.ModuleComplex S) :
    (t S).le 0 ((complexes S).app _ (nerveEquiv.symm K)) ↔ AffineQCoh.IsConnectiveComplex K
  le_pullback {S T : AffineScheme.{u}} (f : S ⟶ T) {x : (modules T).cat.carrier _⦋0⦌} :
    (t T).le 0 x → (t S).le 0 ((pullback f).app _ x)
  le_point (S : AffineScheme.{u}) : (t S).le 0 (modules S).point
  ge_point (S : AffineScheme.{u}) : (t S).ge 0 (modules S).point
  le_of_edge {S : AffineScheme.{u}} {n : ℤ} {x y : (modules S).cat.carrier _⦋0⦌} (e : Edge x y) :
    Nonempty e.InvStruct → (t S).le n x → (t S).le n y

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The diagram of the infinity-categories `QCoh(S)` over the points `y : S → Y` of the prestack
`Y`: a map of points goes to the pullback along its map of affine schemes.  A map of elements of
`Y` is a map of affine schemes over `Y` in the opposite direction.

See more: gaitsgory-rozenblyum-vol1 p.178
See more: gaitsgory-rozenblyum-vol1 p.182
Convention: the case of classical prestacks with values in sets, for which classical affine schemes suffice (Lemma 1.2.2, p.182) and homotopies between points are equalities. -/
@[simps]
def diagram : Y.Elements ⥤ SSet.{u + 1} where
  obj i := (Q.modules i.1.unop).cat.carrier
  map u := Q.pullback u.1.unop
  map_id _ := Q.pullback_id _
  map_comp _ _ := Q.pullback_comp _ _

/-- The weight of the homotopy limit over the points of `Y`: a point goes to the nerve of the
category of the points over it.

Original citation: Bousfield, Kan, Homotopy Limits, Completions and Localizations.
See more: standard notion (Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, §6, eq. (6.9); Loregian, Coend calculus, arXiv:1501.02503, Remark 7.2.6). -/
abbrev weight : Y.Elements ⥤ SSet.{u + 1} := Over.mapFunctor Y.Elements ⋙ nerveFunctor

/-- The standard simplices, as a functor: an `n`-simplex of the homotopy limit is a family with a
parameter in the `n`-th of them.

See more: standard notion (the Yoneda embedding of the simplex category) -/
def simplex : SimplexCategory ⥤ SSet.{u + 1} := SSet.stdSimplex

/-- The infinity-category `QCoh(Y)` of **quasi-coherent sheaves on a prestack** `Y`: the homotopy
limit of the `QCoh(S)` over the points `S → Y`.  An object gives every point an object of
`QCoh(S)`, every map of points an equivalence with the pullback, and higher equivalences for the
composites.  It is written as the families of maps from the weight, with a parameter in a standard
simplex, that send the edges of the weight to equivalences.

See more: gaitsgory-rozenblyum-vol1 p.182
See more: gaitsgory-rozenblyum-vol1 p.178
Convention: the case of classical prestacks with values in sets, for which classical affine schemes suffice (Lemma 1.2.2, p.182); the limit is that of the underlying infinity-categories, which the one of cocomplete DG categories has underneath it. -/
def qcoh : SSet.{u + 1} where
  obj n := {α : weight Y ⋙ tensorLeft (simplex.obj n.unop) ⟶ Q.diagram Y //
    ∀ i (x : simplex.obj n.unop _⦋0⦌) (e : (weight Y).obj i _⦋1⦌),
      Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ α.app i).app _ e)).InvStruct}
  map θ := ↾fun α => ⟨Functor.whiskerLeft _ ((tensoringLeft _).map (simplex.map θ.unop)) ≫ α.1,
    fun i x e => by
      have h : lift (const x) (𝟙 _) ≫ (Functor.whiskerLeft _ ((tensoringLeft _).map
          (simplex.map θ.unop)) ≫ α.1).app i =
          lift (const ((simplex.map θ.unop).app _ x)) (𝟙 _) ≫ α.1.app i := by
        simp only [Functor.comp_obj, Nat.reduceAdd, Fin.isValue, NatTrans.comp_app,
          Monoidal.tensorObj_obj, curriedTensor_obj_obj, Functor.whiskerLeft_app,
          curriedTensor_map_app, lift_whiskerRight_assoc, const_comp]
      rw [h]
      exact α.2 i _ e⟩
  map_id _ := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map (simplex.map (𝟙 _))) ≫ α.1 = α.1
    simp only [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Functor.comp_obj,
      Nat.reduceAdd, Fin.isValue, NatTrans.comp_app, Monoidal.tensorObj_obj, Category.id_comp])
  map_comp θ θ' := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map (θ'.unop ≫ θ.unop))) ≫ α.1 = Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map θ'.unop)) ≫ Functor.whiskerLeft _ ((tensoringLeft _).map
      (simplex.map θ.unop)) ≫ α.1
    simp only [Functor.map_comp, Functor.whiskerLeft_comp, Functor.comp_obj, Nat.reduceAdd,
      Fin.isValue, NatTrans.comp_app, Monoidal.tensorObj_obj, Category.assoc])

/-- The value of quasi-coherent sheaves on `Y` at a point `y : S → Y`, the pullback
`y^* : QCoh(Y) → QCoh(S)`.

See more: gaitsgory-rozenblyum-vol1 p.182
Convention: the case of classical prestacks with values in sets, as for `qcoh`. -/
def restrict (i : Y.Elements) : Q.qcoh Y ⟶ (Q.diagram Y).obj i where
  app n := ↾fun α => yonedaEquiv (lift (𝟙 _) (const (nerveEquiv.symm (Over.mk (𝟙 i)))) ≫ α.1.app i)
  naturality n m θ := by
    ext α
    change yonedaEquiv _ = ((Q.diagram Y).obj i).map θ.unop.op (yonedaEquiv _)
    rw [yonedaEquiv_naturality]
    congr 1

def tensor : Q.qcoh Y ⊗ Q.qcoh Y ⟶ Q.qcoh Y where
  app n := ↾fun p => ⟨
    { app i := lift (p.1.1.app i) (p.2.1.app i) ≫ (Q.monoidal i.1.unop).tensor
      naturality i j u := by
        have h : lift (p.1.1.app i ≫ Q.pullback u.1.unop) (p.2.1.app i ≫ Q.pullback u.1.unop) =
            lift (p.1.1.app i) (p.2.1.app i) ≫
              lift (fst _ _ ≫ Q.pullback u.1.unop) (snd _ _ ≫ Q.pullback u.1.unop) :=
          ((comp_lift _ _ _).trans (congrArg₂ lift (lift_fst_assoc _ _ _)
            (lift_snd_assoc _ _ _))).symm
        calc _ = lift (_ ≫ p.1.1.app j) (_ ≫ p.2.1.app j) ≫ (Q.monoidal j.1.unop).tensor :=
              comp_lift_assoc _ _ _ _
          _ = lift (p.1.1.app i ≫ Q.pullback u.1.unop) (p.2.1.app i ≫ Q.pullback u.1.unop) ≫
              (Q.monoidal j.1.unop).tensor :=
              congrArg₂ (fun c d => lift c d ≫ (Q.monoidal j.1.unop).tensor)
                (p.1.1.naturality u) (p.2.1.naturality u)
          _ = lift (p.1.1.app i) (p.2.1.app i) ≫ (Q.monoidal i.1.unop).tensor ≫
              Q.pullback u.1.unop :=
              (congrArg (· ≫ (Q.monoidal j.1.unop).tensor) h).trans ((Category.assoc _ _ _).trans
                (congrArg (lift (p.1.1.app i) (p.2.1.app i) ≫ ·) (Q.pullback_tensor u.1.unop).symm))
          _ = _ := (Category.assoc _ _ _).symm },
    fun i x e => by
      obtain ⟨I₁⟩ := p.1.2 i x e
      obtain ⟨I₂⟩ := p.2.2 i x e
      exact ⟨((I₁.prod I₂).map (Q.monoidal i.1.unop).tensor).ofEq rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.ext_apply fun p => Subtype.ext <| NatTrans.ext <|
    funext fun i => by
      change lift (_ ≫ p.1.1.app i) (_ ≫ p.2.1.app i) ≫ _ =
        _ ≫ lift (p.1.1.app i) (p.2.1.app i) ≫ _
      exact (comp_lift_assoc _ _ _ _).symm

def unit : Q.qcoh Y _⦋0⦌ :=
  ⟨{ app i := const (Q.monoidal i.1.unop).unit
     naturality _ _ u := (comp_const _ _).trans ((congrArg const
       (Q.pullback_unit u.1.unop).symm).trans (const_comp _ _).symm) },
    fun i _ _ => ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ =>
      ((Q.diagram Y).obj i).map f.op (Q.monoidal i.1.unop).unit) (Subsingleton.elim _ _))⟩⟩

variable {Y} in
/-- The map of weights of a map `f : Y' → Y` of prestacks: a point over `y'` goes to its composite
with `f`, a point over `f ∘ y'`.

See more: standard notion (the functor that `f` induces between the slices of the categories of elements) -/
def weightMap {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) (i : Y'.Elements) :
    (weight Y').obj i ⟶ (weight Y).obj ((CategoryOfElements.map f).obj i) :=
  nerveFunctor.map (Over.post (CategoryOfElements.map f)).toCatHom

variable {Y} in
/-- The pullback `f^* : QCoh(Y) → QCoh(Y')` along a map `f : Y' → Y` of prestacks: the value of
`f^* F` at a point `y'` is that of `F` at `f ∘ y'`.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: the case of classical prestacks with values in sets, as for `qcoh`. -/
def pullbackPrestack {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) :
    Q.qcoh Y ⟶ Q.qcoh Y' where
  app n := ↾fun α => ⟨
    { app i := simplex.obj n.unop ◁ weightMap f i ≫ α.1.app ((CategoryOfElements.map f).obj i)
      naturality i j u := by
        have hw : (weight Y').map u ≫ weightMap f j =
            weightMap f i ≫ (weight Y).map ((CategoryOfElements.map f).map u) := by
          simp only [weightMap, weight, Functor.comp_map]
          rfl
        calc _ = simplex.obj n.unop ◁ ((weight Y').map u ≫ weightMap f j) ≫
              α.1.app ((CategoryOfElements.map f).obj j) := (whiskerLeft_comp_assoc _ _ _ _).symm
          _ = simplex.obj n.unop ◁ (weightMap f i ≫ (weight Y).map
              ((CategoryOfElements.map f).map u)) ≫ α.1.app ((CategoryOfElements.map f).obj j) := by
            rw [hw]
          _ = _ := (whiskerLeft_comp_assoc _ _ _ _).trans (congrArg (_ ◁ weightMap f i ≫ ·)
              (α.1.naturality ((CategoryOfElements.map f).map u))) },
    fun i x e => by
      have h : lift (const x) (𝟙 _) ≫ (simplex.obj n.unop ◁ weightMap f i ≫
          α.1.app ((CategoryOfElements.map f).obj i)) = weightMap f i ≫ lift (const x) (𝟙 _) ≫
            α.1.app ((CategoryOfElements.map f).obj i) := by
        rw [← Category.assoc, lift_whiskerLeft, ← Category.assoc, comp_lift, comp_const,
          Category.comp_id, Category.id_comp]
      show Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ simplex.obj n.unop ◁ weightMap f i ≫
        α.1.app ((CategoryOfElements.map f).obj i)).app _ e)).InvStruct
      rw [h]
      exact α.2 _ x _⟩
  naturality _ _ _ := rfl

def IsCanonicalTStructure (t : (Q.qcoh Y).TStructure) : Prop :=
  ∀ F : Q.qcoh Y _⦋0⦌, t.le 0 F ↔ ∀ i : Y.Elements, (Q.t i.1.unop).le 0 ((Q.restrict Y i).app _ F)

end AffineQCoh

end AlgebraicGeometry

end
