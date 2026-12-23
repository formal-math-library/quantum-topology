import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Mathlib.AlgebraicTopology.CechNerve

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

/-- `P` is *thick*: closed under finite colimits, desuspension `Ω` and retracts.
The closure under `Ω` is ours: BFN Definition 3.1 prints closure under finite colimits and
retracts only; with `Ω` this is the stable thick closure.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, Definition 3.1.
Catalogue: rt-def-perfect-complex. -/
def SSet.IsThick (X : SSet.{u}) (P : X _⦋0⦌ → Prop) : Prop :=
  (∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    (∀ k : K _⦋0⦌, P (p.app _ k)) → IsColimitCocone c → P (coconeApex c)) ∧
  (∀ x y : X _⦋0⦌, P x → IsLoop X x y → P y) ∧
  ∀ (x y : X _⦋0⦌) (i : Edge x y) (r : Edge y x), Nonempty (i.CompStruct r (.id x)) → P y → P x

/-- `ev : y ⊗ x → 𝟙` is the evaluation of a monoidal duality of `y` with `x`: some
`coev : 𝟙 → x ⊗ y` gives both zig-zags,
`ρ_x ∘ (x ⊗ ev) ∘ α ∘ (coev ⊗ x) ≃ λ_x` and `λ_y ∘ (ev ⊗ y) ∘ α⁻¹ ∘ (y ⊗ coev) ≃ ρ_y`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §2.4.1, (2.12).
Catalogue: rt-def-naive-self-duality-qcoh. -/
def SSet.MonoidalData.IsEvaluation {C : SSet.{u}} (μ : MonoidalData C) (x y : C _⦋0⦌)
    (ev : C _⦋1⦌) : Prop :=
  ∃ coev : C _⦋1⦌, C.δ 1 ev = μ.tensor.app _ (y, x) ∧ C.δ 0 ev = μ.unit ∧
    C.δ 1 coev = μ.unit ∧ C.δ 0 coev = μ.tensor.app _ (x, y) ∧
    (∃ c₁ c₂, IsComposite ((μ.tensorRight x).app _ coev)
        (μ.associator.component (x, y, x)).edge c₁ ∧
      IsComposite c₁ ((μ.tensorLeft x).app _ ev) c₂ ∧
      IsComposite c₂ (μ.rightUnitor.component x).edge (μ.leftUnitor.component x).edge) ∧
    ∃ d c, IsComposite (μ.associator.component (y, x, y)).edge d ((μ.tensorRight y).app _ ev) ∧
      IsComposite ((μ.tensorLeft y).app _ coev) d c ∧
      IsComposite c (μ.leftUnitor.component y).edge (μ.rightUnitor.component y).edge

/-- `y` is a monoidal dual of `x`: some `ev : y ⊗ x → 𝟙` is the evaluation of a duality
(`IsEvaluation`: with a `coev : 𝟙 → x ⊗ y`, both zig-zags).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §2.4.1, (2.12).
Catalogue: rt-def-naive-self-duality-qcoh. -/
def SSet.MonoidalData.IsDualPair {C : SSet.{u}} (μ : MonoidalData C) (x y : C _⦋0⦌) : Prop :=
  ∃ ev : C _⦋1⦌, μ.IsEvaluation x y ev

/-- `a : y' → y` is the transpose of `b : x → x'` for `ev : y ⊗ x → 𝟙`, `ev' : y' ⊗ x' → 𝟙`:
`ev ∘ (a ⊗ x) ≃ ev' ∘ (y' ⊗ b)`, both composites `y' ⊗ x → 𝟙` being one edge `c`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §2.4.1, (2.12).
Catalogue: rt-def-naive-self-duality-qcoh. -/
def SSet.MonoidalData.IsTranspose {C : SSet.{u}} (μ : MonoidalData C) (a b ev ev' : C _⦋1⦌) :
    Prop :=
  ∃ c : C _⦋1⦌, IsComposite ((μ.tensorRight (C.δ 1 b)).app _ a) ev c ∧
    IsComposite ((μ.tensorLeft (C.δ 1 a)).app _ b) ev' c

namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- A *perfect* `O(S)`-module: `M ∈ QCoh(S)` in the smallest thick subcategory containing `O(S)`.
Thick includes closure under `Ω`, which BFN Definition 3.1 does not print (see `SSet.IsThick`).
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, Definition 3.1.
Catalogue: rt-def-perfect-complex. -/
def IsPerfectModule (S : AffineScheme.{u}) (M : (Q.modules S).cat.carrier _⦋0⦌) : Prop :=
  ∀ P, IsThick _ P → P (Q.modules S).point → P M

/-- `F ∈ QCoh(Y)` is a **perfect complex**: its pullback `y^* F` along every map `y : S → Y` from an
affine scheme is a perfect module over the functions on `S`.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: the case of classical prestacks with values in sets, over the datum `Q`; derived stacks are not covered; perfect modules are closed under desuspension as well, which the print leaves out. -/
def IsPerfectComplex (F : Q.qcoh Y _⦋0⦌) : Prop :=
  ∀ i : Y.Elements, Q.IsPerfectModule i.1.unop ((Q.restrict Y i).app _ F)

/-- The infinity-category `Perf(Y)` of perfect complexes, the full subcategory of `QCoh(Y)` on them.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: the case of classical prestacks with values in sets, over the datum `Q`; derived stacks are not covered; perfect modules are closed under desuspension as well, which the print leaves out. -/
def perfectComplexes : (Q.qcoh Y).Subcomplex := fullSubcomplex _ (Q.IsPerfectComplex Y)

/-- `ev` exhibits `F'` as a *fibrewise dual* of `F`: for every affine `y : S → Y`,
`ev_y : y^*F' ⊗ y^*F → O_S` is the evaluation of a monoidal duality of `y^*F'` with `y^*F`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §2.4.1, (2.12).
Catalogue: rt-def-naive-self-duality-qcoh. -/
def IsFibrewiseDual (F F' : Q.qcoh Y _⦋0⦌)
    (ev : ∀ i : Y.Elements, (Q.modules i.1.unop).cat.carrier _⦋1⦌) : Prop :=
  ∀ i : Y.Elements,
    (Q.monoidal i.1.unop).IsEvaluation ((Q.restrict Y i).app _ F) ((Q.restrict Y i).app _ F') (ev i)

/-- The *naive self-duality* `D^naive` of `QCoh(Y)` on compact objects: a functor
`Perf(Y)ᵒᵖ → Perf(Y)`, `F ↦ F^∨`, with a global evaluation `ev_F : F^∨ ⊗ F → O_Y` in `QCoh(Y)`
whose restriction `y^*ev_F` to every affine `y : S → Y` is the evaluation of a monoidal (fibrewise
linear) duality of `y^*F^∨` with `y^*F`, and `f : F → G` sent to its transpose `f^∨ : G^∨ → F^∨`:
`y^*ev_F ∘ (y^*f^∨ ⊗ y^*F) ≃ y^*ev_G ∘ (y^*G^∨ ⊗ y^*f)` at every affine point.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture IV, §2.4.1, (2.12).
Catalogue: rt-def-naive-self-duality-qcoh. -/
structure NaiveDuality where
  dual : (Q.perfectComplexes Y).toSSet.op ⟶ (Q.perfectComplexes Y).toSSet
  ev (F : (Q.perfectComplexes Y).toSSet _⦋0⦌) : Q.qcoh Y _⦋1⦌
  δ₁_ev (F : (Q.perfectComplexes Y).toSSet _⦋0⦌) :
    (Q.qcoh Y).δ 1 (ev F) = (Q.tensor Y).app _ ((dual.app _ (opObjEquiv.symm F)).1, F.1)
  δ₀_ev (F : (Q.perfectComplexes Y).toSSet _⦋0⦌) : (Q.qcoh Y).δ 0 (ev F) = Q.unit Y
  isFibrewiseDual (F : (Q.perfectComplexes Y).toSSet _⦋0⦌) :
    Q.IsFibrewiseDual Y F.1 (dual.app _ (opObjEquiv.symm F)).1
      (fun i => (Q.restrict Y i).app _ (ev F))
  isTranspose (f : (Q.perfectComplexes Y).toSSet _⦋1⦌) (i : Y.Elements) :
    (Q.monoidal i.1.unop).IsTranspose ((Q.restrict Y i).app _ (dual.app _ (opObjEquiv.symm f)).1)
      ((Q.restrict Y i).app _ f.1)
      ((Q.restrict Y i).app _ (ev ((Q.perfectComplexes Y).toSSet.δ 1 f)))
      ((Q.restrict Y i).app _ (ev ((Q.perfectComplexes Y).toSSet.δ 0 f)))

end AlgebraicGeometry.AffineQCoh

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- The *Čech simplicial affine presentation* `U_• → X` of `f : Spec A → X`: `U_n = U ×_X ⋯ ×_X U`
(`n + 1` factors), augmented to `X`. The source words the `n`-simplices as an `n`-fold product;
here level `n` has `n + 1` factors (level `0` is `U`).
Narrowing: `X` is set-valued and the fibre products are strict (Mathlib's Čech nerve in
`M.Alg ⥤ Type u`); the source's space-valued stacks and homotopy fibre products are not covered.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, §2.3, unnumbered.
Catalogue: rt-con-ech-simplicial-affine-presentation-quasi-compact-derived-sta. -/
def cechPresentation {X : M.Alg ⥤ Type u} {S : M.AffineScheme} (f : coyoneda.obj S ⟶ X) :
    SimplicialObject.Augmented (M.Alg ⥤ Type u) :=
  (Arrow.mk f).augmentedCechNerve

end AlgebraicGeometry.ConnectiveCommAlgebraModel
namespace AlgebraicGeometry

/-- `QC^!` on a category `C` of affine test schemes: DG categories `QC^!(S)`, a continuous
`!`-pullback functor `f^!` for every `f` (it preserves small colimits and is `V`-linear,
`f^!(v · F) = v · f^!F`), strictly functorial, and `⊠ : QC^!(S) × QC^!(T) → QC^!(S×T)`,
continuous in each variable, with `(f×g)^!(F ⊠ G) = f^!F ⊠ g^!G`.
Functoriality, `V`-linearity and the `⊠` law are strict equalities: a rectification of the
source's coherent data, as for `AffineQCoh`.
Not claimed: this is only the `!`-pullback and external-product fragment of the source's functor
out of correspondences; the `*`-pushforward, the adjunction `(p_*, p^!)` for proper `p` and base
change are not data here, and `QC^!(S)` is not tied to `Ind(Coh(S))`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
structure AffineIndCoh (C : Type (u + 1)) [Category.{u} C] [HasBinaryProducts C]
    (V : SSet.{u + 1}) (μ : V.MonoidalData) where
  cat (S : C) : SSet.DGCat.{w} V μ
  shriek {S T : C} (f : S ⟶ T) : (cat T).carrier ⟶ (cat S).carrier
  shriek_id (S : C) : shriek (𝟙 S) = 𝟙 _
  shriek_comp {S T U : C} (f : S ⟶ T) (g : T ⟶ U) : shriek (f ≫ g) = shriek g ≫ shriek f
  boxTimes (S T : C) : (cat S).carrier ⊗ (cat T).carrier ⟶ (cat (S ⨯ T)).carrier
  shriek_boxTimes {S S' T T' : C} (f : S ⟶ S') (g : T ⟶ T') :
    boxTimes S' T' ≫ shriek (prod.map f g) = (shriek f ⊗ₘ shriek g) ≫ boxTimes S T
  shriek_cocontinuous {S T : C} (f : S ⟶ T) : PreservesSmallColimits.{w} (shriek f)
  shriek_act {S T : C} (f : S ⟶ T) :
    V ◁ shriek f ≫ (cat S).action.act = (cat T).action.act ≫ shriek f
  boxTimes_cocontinuous_left (S T : C) (G : (cat T).carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 _) (const G) ≫ boxTimes S T)
  boxTimes_cocontinuous_right (S T : C) (F : (cat S).carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const F) (𝟙 _) ≫ boxTimes S T)

namespace AffineIndCoh

variable {C : Type (u + 1)} [Category.{u} C] [HasBinaryProducts C] {V : SSet.{u + 1}}
  {μ : V.MonoidalData} (D : AffineIndCoh.{w} C V μ) (Y : Cᵒᵖ ⥤ Type u)

/-- The `!`-tensor product `F ⊗^! G = Δ^!(F ⊠ G)` of `QC^!(S)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered (cites GR17).
Catalogue: rt-con-tensor-product-qc. -/
def tensorShriek (S : C) : (D.cat S).carrier ⊗ (D.cat S).carrier ⟶ (D.cat S).carrier :=
  D.boxTimes S S ≫ D.shriek (diag S)

/-- The diagram `(S, y) ↦ QC^!(S)`, `u ↦ u^!`, on `(C/Y)ᵒᵖ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
@[simps]
def diagram : Y.Elements ⥤ SSet.{u + 1} where
  obj i := (D.cat i.1.unop).carrier
  map u := D.shriek u.1.unop
  map_id _ := D.shriek_id _
  map_comp _ _ := D.shriek_comp _ _

/-- `QC^!(Y) = lim_{(S,y)} QC^!(S)` along `!`-pullbacks (right Kan extension): the marked limit of
`AffineQCoh.qcoh`, families sending every `{j} × e` to an equivalence.
Narrowing: `Y` is a set-valued prestack on the 1-category `C`; space-valued prestacks are not
covered, and `QC^!(S)` is the datum `D`, not tied to `Ind(Coh(S))`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
def qcohShriek : SSet.{u + 1} where
  obj n := {α : (Over.mapFunctor Y.Elements ⋙ nerveFunctor) ⋙
      tensorLeft (AffineQCoh.simplex.obj n.unop) ⟶ D.diagram Y //
    ∀ i (x : AffineQCoh.simplex.obj n.unop _⦋0⦌)
      (e : (Over.mapFunctor Y.Elements ⋙ nerveFunctor).obj i _⦋1⦌),
      Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ α.app i).app _ e)).InvStruct}
  map θ := ↾fun α => ⟨Functor.whiskerLeft _
      ((tensoringLeft _).map (AffineQCoh.simplex.map θ.unop)) ≫ α.1, fun i x e => by
    have h : lift (const x) (𝟙 _) ≫ (Functor.whiskerLeft _ ((tensoringLeft _).map
        (AffineQCoh.simplex.map θ.unop)) ≫ α.1).app i =
        lift (const ((AffineQCoh.simplex.map θ.unop).app _ x)) (𝟙 _) ≫ α.1.app i := by
      simp only [Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
        curriedTensor_map_app, lift_whiskerRight_assoc, const_comp]
    rw [h]; exact α.2 i _ e⟩
  map_id _ := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map (AffineQCoh.simplex.map (𝟙 _))) ≫ α.1 = α.1
    simp only [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Category.id_comp])
  map_comp θ θ' := ConcreteCategory.ext_apply fun α => Subtype.ext (by
    change Functor.whiskerLeft _ ((tensoringLeft _).map
      (AffineQCoh.simplex.map (θ'.unop ≫ θ.unop))) ≫ α.1 = Functor.whiskerLeft _
      ((tensoringLeft _).map (AffineQCoh.simplex.map θ'.unop)) ≫ Functor.whiskerLeft _
      ((tensoringLeft _).map (AffineQCoh.simplex.map θ.unop)) ≫ α.1
    simp only [Functor.map_comp, Functor.whiskerLeft_comp, Category.assoc])

/-- The restriction `y^! : QC^!(Y) → QC^!(S)` to a point `i = (S, y)` of `Y`: evaluation of the
family at `(S, y)` and the vertex `id_{(S, y)}`, as `AffineQCoh.restrict`.
Narrowing: `Y` is a set-valued prestack on the 1-category `C`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
def restrict (i : Y.Elements) : D.qcohShriek Y ⟶ (D.diagram Y).obj i where
  app n := ↾fun α => yonedaEquiv (lift (𝟙 _) (const (nerveEquiv.symm (Over.mk (𝟙 i)))) ≫ α.1.app i)
  naturality n m θ := by
    ext α
    change yonedaEquiv _ = ((D.diagram Y).obj i).map θ.unop.op (yonedaEquiv _)
    rw [yonedaEquiv_naturality]
    congr 1

variable {Y} in
/-- The map of weights `N((C/Y')ᵒᵖ/(S, y')) → N((C/Y)ᵒᵖ/(S, f y'))` induced by
`(C/Y')ᵒᵖ → (C/Y)ᵒᵖ`, `(S, y') ↦ (S, f y')`, for a map `f : Y' → Y` of prestacks on `C`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
def weightMap {Y' : Cᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) (i : Y'.Elements) :
    (Over.mapFunctor Y'.Elements ⋙ nerveFunctor).obj i ⟶
      (Over.mapFunctor Y.Elements ⋙ nerveFunctor).obj ((CategoryOfElements.map f).obj i) :=
  nerveFunctor.map (Over.post (CategoryOfElements.map f)).toCatHom

variable {Y} in
/-- The `!`-pullback `f^! : QC^!(Y) → QC^!(Y')` along a map `f : Y' → Y` of prestacks on `C`:
`(f^! F)_{(S, y')} = F_{(S, f y')}`, restricting families along `(C/Y')ᵒᵖ → (C/Y)ᵒᵖ`, as
`AffineQCoh.pullbackPrestack`.
Narrowing: `Y`, `Y'` are set-valued prestacks on the 1-category `C`; stacks with non-discrete
values are not covered.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered.
Catalogue: rt-con-qc-prestacks-locally-finite-type-via-right-kan-extension. -/
def shriekPrestack {Y' : Cᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) : D.qcohShriek Y ⟶ D.qcohShriek Y' where
  app n := ↾fun α => ⟨
    { app i := AffineQCoh.simplex.obj n.unop ◁ weightMap f i ≫
        α.1.app ((CategoryOfElements.map f).obj i)
      naturality i j u := by
        have hw : (Over.mapFunctor Y'.Elements ⋙ nerveFunctor).map u ≫ weightMap f j =
            weightMap f i ≫ (Over.mapFunctor Y.Elements ⋙ nerveFunctor).map
              ((CategoryOfElements.map f).map u) := by
          simp only [weightMap, Functor.comp_map]
          rfl
        calc _ = AffineQCoh.simplex.obj n.unop ◁
              ((Over.mapFunctor Y'.Elements ⋙ nerveFunctor).map u ≫ weightMap f j) ≫
              α.1.app ((CategoryOfElements.map f).obj j) := (whiskerLeft_comp_assoc _ _ _ _).symm
          _ = AffineQCoh.simplex.obj n.unop ◁ (weightMap f i ≫
              (Over.mapFunctor Y.Elements ⋙ nerveFunctor).map
                ((CategoryOfElements.map f).map u)) ≫
              α.1.app ((CategoryOfElements.map f).obj j) := by
            rw [hw]
          _ = _ := (whiskerLeft_comp_assoc _ _ _ _).trans (congrArg (_ ◁ weightMap f i ≫ ·)
              (α.1.naturality ((CategoryOfElements.map f).map u))) },
    fun i x e => by
      have h : lift (const x) (𝟙 _) ≫ (AffineQCoh.simplex.obj n.unop ◁ weightMap f i ≫
          α.1.app ((CategoryOfElements.map f).obj i)) = weightMap f i ≫ lift (const x) (𝟙 _) ≫
            α.1.app ((CategoryOfElements.map f).obj i) := by
        rw [← Category.assoc, lift_whiskerLeft, ← Category.assoc, comp_lift, comp_const,
          Category.comp_id, Category.id_comp]
      show Nonempty (Edge.mk' ((lift (const x) (𝟙 _) ≫ AffineQCoh.simplex.obj n.unop ◁
        weightMap f i ≫ α.1.app ((CategoryOfElements.map f).obj i)).app _ e)).InvStruct
      rw [h]
      exact α.2 _ x _⟩
  naturality _ _ _ := rfl

/-- The `!`-tensor product of `QC^!(Y)`, pointwise: `(F ⊗^! G)_S = F_S ⊗^! G_S`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.2, unnumbered (cites GR17).
Catalogue: rt-con-tensor-product-qc. -/
def shriekTensor : D.qcohShriek Y ⊗ D.qcohShriek Y ⟶ D.qcohShriek Y where
  app n := ↾fun p => ⟨
    { app i := lift (p.1.1.app i) (p.2.1.app i) ≫ D.tensorShriek i.1.unop
      naturality i j u := by
        have key : D.tensorShriek i.1.unop ≫ D.shriek u.1.unop =
            (D.shriek u.1.unop ⊗ₘ D.shriek u.1.unop) ≫ D.tensorShriek j.1.unop := by
          rw [tensorShriek, tensorShriek, Category.assoc, ← D.shriek_comp, ← prod.diag_map,
            D.shriek_comp, ← Category.assoc, D.shriek_boxTimes, Category.assoc]
        exact (comp_lift_assoc _ _ _ _).trans <| (congrArg₂ (fun c d => lift c d ≫ _)
          (p.1.1.naturality u) (p.2.1.naturality u)).trans <| (lift_map_assoc _ _ _ _ _).symm.trans
          ((congrArg (lift _ _ ≫ ·) key.symm).trans (Category.assoc _ _ _).symm) },
    fun i x e => ⟨(((p.1.2 i x e).some.prod (p.2.2 i x e).some).map
      (D.tensorShriek i.1.unop)).ofEq rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.ext_apply fun p => Subtype.ext <| NatTrans.ext <|
    funext fun i => by
      change lift (_ ≫ p.1.1.app i) (_ ≫ p.2.1.app i) ≫ _ =
        _ ≫ lift (p.1.1.app i) (p.2.1.app i) ≫ _
      exact (comp_lift_assoc _ _ _ _).symm

end AffineIndCoh

end AlgebraicGeometry

end
