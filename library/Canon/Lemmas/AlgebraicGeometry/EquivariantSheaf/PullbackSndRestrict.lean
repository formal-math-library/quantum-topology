/-
Underived base change for restrictions to an open of the first factor.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternalUnderived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint

/-!
# Underived base change for restrictions to an open of the first factor

For an equivariant morphism `φ : Y₁ ⟶ Y` pullback along `id × φ : X × Y₁ ⟶ X × Y` followed by
restriction to the opens over an open `U` of `X` is restriction followed by pullback along `φ`:
on sums of weights this is `(A ⊗ B₁) ⊗ (M over A ⊗ B) = B₁ ⊗ (M over B)` for rings `A` of `U` and
`B ⟶ B₁` of the second factors.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.sndRestrictHom`, natural, with `isIso_sndRestrictHom`
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule PullbackExternal External

variable {P Q Q₁ : Type} [Preorder P] [Preorder Q] [Preorder Q₁] (X : GradedRingDiagram P)
  {Y : GradedRingDiagram Q} {Y₁ : GradedRingDiagram Q₁}

/-- The product of the identity of the first factor with a morphism of the second. -/
abbrev Map.idProd (φ : Map Y₁ Y) : Map (X.prod Y₁) (X.prod Y) :=
  Map.prodMap (Map.id X) φ

variable (φ : Map Y₁ Y) (U : P)

theorem res_tmulFn {U U' : P} (hU : U ≤ U') {V V' : Q} (hV : V ≤ V') (a : X.ring U)
    (b : Y.ring V) :
    (X.prod Y).res (show ((U, V) : P × Q) ≤ (U', V') from ⟨hU, hV⟩) (tmulFn (U := (U, V)) a b) =
      tmulFn (U := (U', V')) (X.res hU a) (Y.res hV b) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

theorem tmulFn_mul_tmulFn {W : P × Q₁} (a a' : X.ring W.1) (b b' : Y₁.ring W.2) :
    tmulFn a b * tmulFn a' b' = tmulFn (U := W) (a * a') (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

theorem tmulFn_add {W : P × Q₁} (a : X.ring W.1) (b b' : Y₁.ring W.2) :
    tmulFn (U := W) a (b + b') = tmulFn a b + tmulFn a b' :=
  tmul_add a b b'

theorem tmulFn_zero {W : P × Q₁} (a : X.ring W.1) :
    tmulFn (U := W) a (0 : Y₁.ring W.2) = 0 :=
  tmul_zero _ a

theorem tmulFn_one {W : P × Q₁} :
    tmulFn (U := W) (1 : X.ring W.1) (1 : Y₁.ring W.2) = 1 :=
  Algebra.TensorProduct.one_def.symm

theorem idProd_app_tmulFn (V : Q₁) (a : X.ring U) (b : Y.ring (φ.base V)) :
    (Map.idProd X φ).app (U, V) (tmulFn (U := (U, φ.base V)) a b) =
      tmulFn (U := (U, V)) a (φ.app V b) :=
  Map.prodMap_app_tmul (Map.id X) φ (U, V) a b

theorem one_tmul_mem_homTo {A : Y.Site} {B : Y₁.Site} (y : φ.homTo A B) :
    tmulFn (U := (U, B.pos)) (1 : X.ring U) y.1 ∈
      (Map.idProd X φ).homTo (siteAt X Y U A) (siteAt X Y₁ U B) :=
  ⟨one_tmul_mem_piece y.2.1, fun hn => by
    rw [y.2.2 fun h => hn ⟨le_rfl, h⟩]
    exact tmul_zero _ _⟩

/-- A function of the second factor as one on the product over `U`. -/
def idProdHom (A : Y.Site) (B : Y₁.Site) :
    φ.homTo A B →ₗ[ℂ] (Map.idProd X φ).homTo (siteAt X Y U A) (siteAt X Y₁ U B) where
  toFun y := ⟨tmulFn (U := (U, B.pos)) 1 y.1, one_tmul_mem_homTo X φ U y⟩
  map_add' _ _ := Subtype.ext (tmul_add _ _ _)
  map_smul' c _ := Subtype.ext (tmul_smul c _ _)

theorem idProdHom_resMul (A : Y.Site) {B B' : Y₁.Site} (g : B ⟶ B') (y : φ.homTo A B) :
    idProdHom X φ U A B' ((φ.bimodule.obj (Opposite.op A)).obj.map g y) =
      ((Map.idProd X φ).bimodule.obj (Opposite.op (siteAt X Y U A))).obj.map
        ((sndSite X Y₁ U).map g) (idProdHom X φ U A B y) :=
  Subtype.ext <| by
    show tmulFn (U := (U, B'.pos)) (1 : X.ring U) (Map.resMul g y.1) =
      Map.resMul (B := siteAt X Y₁ U B) (B' := siteAt X Y₁ U B') (siteHom le_rfl g)
        (tmulFn (U := (U, B.pos)) 1 y.1)
    by_cases h : B.pos ≤ B'.pos
    · rw [Map.resMul_apply g h, Map.resMul_apply (B := siteAt X Y₁ U B) (B' := siteAt X Y₁ U B') _
        (show ((U, B.pos) : P × Q₁) ≤ (U, B'.pos) from ⟨le_rfl, h⟩)]
      erw [res_tmulFn X le_rfl h, tmulFn_mul_tmulFn, map_one, one_mul]
    · have e₁ : Map.resMul g = 0 := dif_neg h
      have e₂ : Map.resMul (B := siteAt X Y₁ U B) (B' := siteAt X Y₁ U B')
          (siteHom le_rfl g) = 0 :=
        dif_neg fun hp : ((U, B.pos) : P × Q₁) ≤ (U, B'.pos) => h hp.2
      rw [e₁, e₂]
      exact tmul_zero _ _

theorem idProdHom_pullFun {A A' : Y.Site} (f : A' ⟶ A) (B : Y₁.Site) (y : φ.homTo A B) :
    idProdHom X φ U A' B ((φ.bimodule.map f.op).hom.app B y) =
      ((Map.idProd X φ).bimodule.map ((sndSite X Y U).map f).op).hom.app (siteAt X Y₁ U B)
        (idProdHom X φ U A B y) :=
  Subtype.ext <| by
    show tmulFn (U := (U, B.pos)) (1 : X.ring U) (φ.pullFun f B.pos * y.1) =
      (Map.idProd X φ).pullFun (A' := siteAt X Y U A') (A := siteAt X Y U A)
        (siteHom le_rfl f) (U, B.pos) * tmulFn (U := (U, B.pos)) 1 y.1
    by_cases h : A.pos ≤ φ.base B.pos
    · rw [φ.pullFun_of_le f h, (Map.idProd X φ).pullFun_of_le (A' := siteAt X Y U A')
        (A := siteAt X Y U A) (U := (U, B.pos)) _
        (show ((U, A.pos) : P × Q) ≤ (U, φ.base B.pos) from ⟨le_rfl, h⟩)]
      refine Eq.symm (Eq.trans (congrArg (fun z => (Map.idProd X φ).app (U, B.pos) z *
        tmulFn (U := (U, B.pos)) (1 : X.ring U) y.1) (res_tmulFn X le_rfl h (1 : X.ring U) f.1)) ?_)
      refine Eq.trans (congrArg (· * tmulFn (U := (U, B.pos)) (1 : X.ring U) y.1)
        (idProd_app_tmulFn X φ U B.pos (X.res le_rfl (1 : X.ring U)) (Y.res h f.1))) ?_
      refine (tmulFn_mul_tmulFn X (W := (U, B.pos)) _ _ _ _).trans ?_
      rw [map_one, one_mul]
    · rw [y.2.2 h, mul_zero]
      refine (tmul_zero _ _).trans ?_
      rw [show tmulFn (U := (U, B.pos)) (1 : X.ring U) (0 : Y₁.ring B.pos) = 0 from tmul_zero _ _,
        mul_zero]
      rfl

/-- Restriction to the opens over `U`. -/
abbrev resAt (Z : GradedRingDiagram Q) (U : P) : (X.prod Z).Modules ⥤ Z.Modules :=
  RightModule.restrict (k := ℂ) (sndSite X Z U)

variable (M : (X.prod Y).Modules)

/-- The pairing of a restriction with the bimodule of `φ`. -/
def sndRestrictPairing :
    Pairing φ.bimodule ((resAt X Y U).obj M) ((resAt X Y₁ U).obj (pullModule (Map.idProd X φ) M))
    where
  app A B :=
    (TensorProduct.mk ℂ (M.obj.obj (siteAt X Y U A)) _).compr₂
      (tensorMk (Map.idProd X φ).bimodule M (siteAt X Y U A) (siteAt X Y₁ U B)) |>.compl₂
        (idProdHom X φ U A B)
  naturality A {B B'} g x y :=
    (congrArg (fun w => tensorMk (Map.idProd X φ).bimodule M (siteAt X Y U A) (siteAt X Y₁ U B')
      (x ⊗ₜ w)) (idProdHom_resMul X φ U A g y)).trans
        (map_tensorMk (Map.idProd X φ) M (siteAt X Y U A) ((sndSite X Y₁ U).map g) x
          (idProdHom X φ U A B y)).symm
  balanced {A' A} f B x y :=
    (tensorMk_balanced (Map.idProd X φ).bimodule M ((sndSite X Y U).map f) (siteAt X Y₁ U B) x
      (idProdHom X φ U A B y)).symm.trans
        (congrArg (fun w => tensorMk (Map.idProd X φ).bimodule M (siteAt X Y U A')
          (siteAt X Y₁ U B) (x ⊗ₜ w)) (idProdHom_pullFun X φ U f B y).symm)

/-- **The comparison of the pullback of a restriction with the restricted pullback.** -/
def sndRestrictHom :
    pullModule φ ((resAt X Y U).obj M) ⟶
      (resAt X Y₁ U).obj (pullModule (Map.idProd X φ) M) :=
  (sndRestrictPairing X φ U M).descTensor

theorem sndRestrictHom_tensorMk (A : Y.Site) (B : Y₁.Site) (x : M.obj.obj (siteAt X Y U A))
    (y : φ.homTo A B) :
    (sndRestrictHom X φ U M).hom.app B (tensorMk φ.bimodule ((resAt X Y U).obj M) A B (x ⊗ₜ y)) =
      tensorMk (Map.idProd X φ).bimodule M (siteAt X Y U A) (siteAt X Y₁ U B)
        (x ⊗ₜ idProdHom X φ U A B y) :=
  (ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app B)
      (sndRestrictPairing X φ U M).tensorProj_descTensor) _).trans
    ((sndRestrictPairing X φ U M).descAt_incl A B x y)

theorem sndRestrictHom_naturality {N : (X.prod Y).Modules} (χ : M ⟶ N) :
    (tensorWith φ.bimodule).map ((resAt X Y U).map χ) ≫ sndRestrictHom X φ U N =
      sndRestrictHom X φ U M ≫
        (resAt X Y₁ U).map ((tensorWith (Map.idProd X φ).bimodule).map χ) :=
  Pairing.map_comp_descTensor _ _ _ _ fun A B x y =>
    (tensorMk_map (Map.idProd X φ).bimodule χ (siteAt X Y U A) (siteAt X Y₁ U B) x
      (idProdHom X φ U A B y)).symm

section Inverse

/-- Sums of weights on a product over `U` as sums of weights of the restriction. -/
def sndTot (V : Q) : Tot M (U, V) →ₗ[ℂ] Tot ((resAt X Y U).obj M) V :=
  LinearMap.id

theorem sndTot_totOf (V : Q) (d : ℤ) (x : M.obj.obj (⟨(U, V), d⟩ : (X.prod Y).Site)) :
    sndTot X U M V (totOf M (U, V) d x) = totOf ((resAt X Y U).obj M) V d x :=
  rfl

theorem sndTot_smul (V : Q) (b : Y.ring V) (z : Tot M (U, V)) :
    sndTot X U M V (tmulFn (U := (U, V)) (1 : X.ring U) b • z) = b • sndTot X U M V z := by
  induction z using DirectSum.induction_on with
  | zero =>
    exact (congrArg (sndTot X U M V) (smul_zero _)).trans
      ((map_zero _).trans ((congrArg (b • ·) (map_zero _)).trans (smul_zero b)).symm)
  | add z z' hz hz' =>
    refine (congrArg (sndTot X U M V) (smul_add _ z z')).trans ?_
    refine (map_add _ _ _).trans ?_
    rw [hz, hz', map_add, smul_add]
  | of d x =>
    induction b using piece_induction with
    | hadd b b' hb hb' =>
      refine (congrArg (fun f : (X.prod Y).ring (U, V) => sndTot X U M V (f • _))
        (tmulFn_add (Y₁ := Y) X (W := (U, V)) 1 b b')).trans ?_
      refine (congrArg (sndTot X U M V) (add_smul _ _ _)).trans ?_
      rw [map_add, add_smul]
      exact congrArg₂ (· + ·) hb hb'
    | hpiece i b hb =>
      exact (congrArg (sndTot X U M V)
        (smul_totOf rfl (one_tmul_mem_piece (X := X) (U := U) hb) x)).trans
          (smul_totOf (M := (resAt X Y U).obj M) rfl hb x).symm

theorem sndTot_totRes {V V' : Q} (h : V ≤ V') (z : Tot M (U, V)) :
    sndTot X U M V' (totRes M (show ((U, V) : P × Q) ≤ (U, V') from ⟨le_rfl, h⟩) z) =
      totRes ((resAt X Y U).obj M) h (sndTot X U M V z) := by
  induction z using DirectSum.induction_on with
  | zero =>
    exact (congrArg (sndTot X U M V') (map_zero _)).trans
      ((map_zero _).trans ((congrArg (totRes ((resAt X Y U).obj M) h) (map_zero _)).trans
        (map_zero _)).symm)
  | add z z' hz hz' =>
    refine (congrArg (sndTot X U M V') (map_add _ z z')).trans ?_
    refine (map_add _ _ _).trans ?_
    rw [hz, hz', map_add, map_add]
  | of d x =>
    refine (congrArg (sndTot X U M V') (BarOpen.totRes_totOf M
      (show ((U, V) : P × Q) ≤ (U, V') from ⟨le_rfl, h⟩) d x)).trans ?_
    refine Eq.trans ?_ (BarOpen.totRes_totOf ((resAt X Y U).obj M) h d x).symm
    refine congrArg (fun g => totOf ((resAt X Y U).obj M) V' d
      (M.obj.map (X := (⟨(U, V), d⟩ : (X.prod Y).Site))
        (Y := (⟨(U, V'), d⟩ : (X.prod Y).Site)) g x)) (Subtype.ext ?_)
    refine (homComponent_coe _ ?_).trans (Algebra.TensorProduct.one_def.trans ?_)
    · rw [sub_self]
      exact one_mem_piece _
    · show _ = tmulFn (U := (U, V')) (1 : X.ring U) (homComponent h d d (1 : Y.ring V')).1
      exact congrArg (tmulFn (U := (U, V')) (1 : X.ring U))
        (homComponent_coe h (show (1 : Y.ring V') ∈ Y.piece V' (d - d) by
          rw [sub_self]; exact one_mem_piece V')).symm

variable (V : Q₁)

/-- A product of functions acting on sections pulled back. -/
def sndMul : (X.prod Y₁).ring (U, V) →ₗ[ℂ]
    Tot M (U, φ.base V) →ₗ[ℂ] Tot (pullModule φ ((resAt X Y U).obj M)) V :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b =>
      (Algebra.lsmul ℂ ℂ (Tot (pullModule φ ((resAt X Y U).obj M)) V) b) ∘ₗ
        pullTot φ ((resAt X Y U).obj M) V ∘ₗ sndTot X U M (φ.base V) ∘ₗ
          Algebra.lsmul ℂ ℂ (Tot M (U, φ.base V))
            (tmulFn (X := X) (Y := Y) (U := (U, φ.base V)) a 1))
    (fun a a' b => by
      rw [show tmulFn (U := (U, φ.base V)) (a + a') (1 : Y.ring (φ.base V)) =
        tmulFn (U := (U, φ.base V)) a 1 + tmulFn (U := (U, φ.base V)) a' 1 from add_tmul _ _ _]
      simp only [map_add, LinearMap.comp_add])
    (fun c a b => by
      rw [show tmulFn (U := (U, φ.base V)) (c • a) (1 : Y.ring (φ.base V)) =
        c • tmulFn (U := (U, φ.base V)) a 1 from (smul_tmul' c a _).symm]
      simp only [map_smul, LinearMap.comp_smul])
    (fun a b b' => by simp only [map_add, LinearMap.add_comp])
    fun c a b => by simp only [map_smul, LinearMap.smul_comp]

theorem sndMul_tmul (a : X.ring U) (b : Y₁.ring V) (m : Tot M (U, φ.base V)) :
    sndMul X φ U M V (tmulFn (U := (U, V)) a b) m = b • pullTot φ ((resAt X Y U).obj M) V
      (sndTot X U M (φ.base V) (tmulFn (X := X) (Y := Y) (U := (U, φ.base V)) a 1 • m)) :=
  rfl

theorem sndMul_tmul_smul (c : X.ring U) (e : Y.ring (φ.base V)) (a : X.ring U) (b : Y₁.ring V)
    (m : Tot M (U, φ.base V)) :
    sndMul X φ U M V (tmulFn (U := (U, V)) (c * a) (φ.app V e * b)) m =
      sndMul X φ U M V (tmulFn (U := (U, V)) a b)
        (tmulFn (X := X) (Y := Y) (U := (U, φ.base V)) c e • m) := by
  rw [sndMul_tmul, sndMul_tmul, mul_comm (φ.app V e) b, ← smul_smul]
  refine congrArg (b • ·) ?_
  rw [← pullTot_smul, ← sndTot_smul, smul_smul, smul_smul]
  refine congrArg (fun z => pullTot φ _ V (sndTot X U M (φ.base V) (z • m))) ?_
  refine (tmulFn_mul_tmulFn (Y₁ := Y) X (W := (U, φ.base V)) 1 (c * a) e 1).trans ?_
  refine Eq.trans ?_ (tmulFn_mul_tmulFn (Y₁ := Y) X (W := (U, φ.base V)) a c 1 e).symm
  rw [one_mul, one_mul, mul_one, mul_comm c a]

theorem sndMul_smul (g : (X.prod Y).ring (U, φ.base V)) (k : (X.prod Y₁).ring (U, V))
    (m : Tot M (U, φ.base V)) :
    sndMul X φ U M V ((Map.idProd X φ).app (U, V) g * k) m = sndMul X φ U M V k (g • m) := by
  let L : (X.prod Y₁).ring (U, V) →ₗ[ℂ] Tot (pullModule φ ((resAt X Y U).obj M)) V :=
    (sndMul X φ U M V).flip m
  let R : (X.prod Y₁).ring (U, V) →ₗ[ℂ] Tot (pullModule φ ((resAt X Y U).obj M)) V :=
    (sndMul X φ U M V).flip (g • m)
  show L ((Map.idProd X φ).app (U, V) g * k) = R k
  refine LinearMap.congr_fun (f := L ∘ₗ LinearMap.mulLeft ℂ
    ((Map.idProd X φ).app (U, V) g)) (g := R) (TensorProduct.ext' fun a b => ?_) k
  let k₀ : (X.prod Y₁).ring (U, V) := tmulFn (U := (U, V)) a b
  let G : (X.prod Y).ring (U, φ.base V) →ₗ[ℂ] Tot (pullModule φ ((resAt X Y U).obj M)) V :=
    L ∘ₗ LinearMap.mulRight ℂ k₀ ∘ₗ ((Map.idProd X φ).app (U, V)).toLinearMap
  let H : (X.prod Y).ring (U, φ.base V) →ₗ[ℂ] Tot (pullModule φ ((resAt X Y U).obj M)) V :=
    sndMul X φ U M V k₀ ∘ₗ (Algebra.lsmul ℂ ℂ (Tot M (U, φ.base V))).toLinearMap.flip m
  refine LinearMap.congr_fun (f := G) (g := H) (TensorProduct.ext' fun c e => ?_) g
  exact (congrArg L ((congrArg (· * k₀) (idProd_app_tmulFn X φ U V c e)).trans
    (tmulFn_mul_tmulFn X _ _ _ _))).trans (sndMul_tmul_smul X φ U M V c e a b m)

variable (A : (X.prod Y).Site) (d : ℤ)

open scoped Classical in
/-- The inverse comparison on a tensor. -/
def sndBackApp : M.obj.obj A →ₗ[ℂ]
    (Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site) →ₗ[ℂ]
      (pullModule φ ((resAt X Y U).obj M)).obj.obj (⟨V, d⟩ : Y₁.Site) :=
  if h : A.pos ≤ ((U, φ.base V) : P × Q) then
    (((sndMul X φ U M V).flip ∘ₗ totResLin M h ∘ₗ totOf M A.pos A.wt).compl₂
      ((Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site)).subtype).compr₂
        (DirectSum.component ℂ ℤ
          (fun e => (pullModule φ ((resAt X Y U).obj M)).obj.obj (⟨V, e⟩ : Y₁.Site)) d)
  else 0

theorem sndBackApp_of_le (h : A.pos ≤ ((U, φ.base V) : P × Q)) (x : M.obj.obj A)
    (k : (Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site)) :
    sndBackApp X φ U M V A d x k =
      sndMul X φ U M V k.1 (totRes M h (totOf M A.pos A.wt x)) d := by
  rw [sndBackApp, dif_pos h]
  rfl

theorem sndBackApp_balanced {A' : (X.prod Y).Site} (f : A' ⟶ A) (x : M.obj.obj A')
    (y : (Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site)) :
    sndBackApp X φ U M V A d (M.obj.map f x) y =
      sndBackApp X φ U M V A' d x
        (((Map.idProd X φ).bimodule.map f.op).hom.app (⟨(U, V), d⟩ : (X.prod Y₁).Site) y) := by
  by_cases h : A.pos ≤ ((U, φ.base V) : P × Q)
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
    refine (map_zero _).trans ((congrArg (sndBackApp X φ U M V A' d x) ?_).trans (map_zero _)).symm
    exact Subtype.ext (mul_zero _)
  by_cases hf : A'.pos ≤ A.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 hf)
    rw [Functor.map_zero, show (0 : M.obj.obj A' ⟶ M.obj.obj A) x = 0 from rfl, map_zero,
      LinearMap.zero_apply]
    refine ((congrArg (sndBackApp X φ U M V A' d x) (Subtype.ext ?_ :
      ((Map.idProd X φ).bimodule.map (0 : A' ⟶ A).op).hom.app _ y = 0)).trans (map_zero _)).symm
    show (Map.idProd X φ).pullFun (0 : A' ⟶ A) (U, V) * y.1 = 0
    rw [(Map.idProd X φ).pullFun_of_le (U := (U, V)) _ h, show (0 : A' ⟶ A).1 = 0 from rfl,
      map_zero, map_zero, zero_mul]
  refine (sndBackApp_of_le X φ U M V A d h _ y).trans (Eq.symm ?_)
  refine (sndBackApp_of_le X φ U M V A' d (hf.trans h) x _).trans ?_
  refine congrArg (fun z : Tot (pullModule φ ((resAt X Y U).obj M)) V => z d) ?_
  refine (congrArg (fun g => sndMul X φ U M V (g * y.1) (totRes M (hf.trans h)
    (totOf M A'.pos A'.wt x))) ((Map.idProd X φ).pullFun_of_le (U := (U, V)) f h)).trans ?_
  refine (sndMul_smul X φ U M V _ _ _).trans (congrArg (sndMul X φ U M V y.1) ?_)
  refine Eq.trans ?_ (congrArg (totRes M h) (smul_totRes_totOf hf f x))
  rw [LinearMap.map_smulₛₗ, totRes_trans]
  rfl

/-- The inverse comparison at an object. -/
def sndBack : ((resAt X Y₁ U).obj (pullModule (Map.idProd X φ) M)).obj.obj (⟨V, d⟩ : Y₁.Site) →ₗ[ℂ]
    (pullModule φ ((resAt X Y U).obj M)).obj.obj (⟨V, d⟩ : Y₁.Site) :=
  descValue (Map.idProd X φ).bimodule (B := (⟨(U, V), d⟩ : (X.prod Y₁).Site))
    (fun A => sndBackApp X φ U M V A d) fun f x y => sndBackApp_balanced X φ U M V _ d f x y

theorem sndBack_sndRestrictHom (z : (pullModule φ ((resAt X Y U).obj M)).obj.obj
    (⟨V, d⟩ : Y₁.Site)) :
    sndBack X φ U M V d ((sndRestrictHom X φ U M).hom.app ⟨V, d⟩ z) = z := by
  refine LinearMap.congr_fun (tensorValue_ext φ.bimodule (f := sndBack X φ U M V d ∘ₗ
    ((sndRestrictHom X φ U M).hom.app ⟨V, d⟩).hom) (g := LinearMap.id) fun A x y => ?_) z
  refine (congrArg (sndBack X φ U M V d) (sndRestrictHom_tensorMk X φ U M A ⟨V, d⟩ x y)).trans ?_
  refine (descValue_tensorMk (Map.idProd X φ).bimodule _ _ _ _ _).trans ?_
  show sndBackApp X φ U M V (siteAt X Y U A) d x (idProdHom X φ U A ⟨V, d⟩ y) =
    tensorMk φ.bimodule ((resAt X Y U).obj M) A ⟨V, d⟩ (x ⊗ₜ y)
  by_cases h : A.pos ≤ φ.base V
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
    refine ((congrArg (sndBackApp X φ U M V (siteAt X Y U A) d x)
      (map_zero (idProdHom X φ U A ⟨V, d⟩))).trans (map_zero _)).trans ?_
    exact ((congrArg (tensorMk φ.bimodule ((resAt X Y U).obj M) A ⟨V, d⟩) (tmul_zero _ x)).trans
      (map_zero _)).symm
  refine (sndBackApp_of_le X φ U M V (siteAt X Y U A) d
    (show ((U, A.pos) : P × Q) ≤ (U, φ.base V) from ⟨le_rfl, h⟩) x _).trans ?_
  refine (congrArg (fun t : Tot (pullModule φ ((resAt X Y U).obj M)) V => t d)
    (sndMul_tmul X φ U M V 1 y.1 _)).trans ?_
  rw [tmulFn_one, one_smul]
  refine (congrArg (fun t => (y.1 • pullTot φ ((resAt X Y U).obj M) V t) d)
    (sndTot_totRes X U M h (totOf M (U, A.pos) A.wt x))).trans ?_
  refine (congrArg (fun t : Tot (pullModule φ ((resAt X Y U).obj M)) V => t d)
    (smul_pullTot_totRes φ ((resAt X Y U).obj M) h y x)).trans ?_
  exact DirectSum.lof_apply _ _ _

theorem exists_sndRestrictHom_eq
    (t : ((resAt X Y₁ U).obj (pullModule (Map.idProd X φ) M)).obj.obj (⟨V, d⟩ : Y₁.Site)) :
    ∃ z, (sndRestrictHom X φ U M).hom.app ⟨V, d⟩ z = t := by
  let R := LinearMap.range ((sndRestrictHom X φ U M).hom.app ⟨V, d⟩).hom
  suffices hR : R = ⊤ by exact LinearMap.range_eq_top.1 hR t
  have key : R.mkQ = (0 : _ →ₗ[ℂ] _) := tensorValue_ext (Map.idProd X φ).bimodule
    (B := (⟨(U, V), d⟩ : (X.prod Y₁).Site)) fun A x k => by
    refine (Submodule.Quotient.mk_eq_zero R).2 ?_
    change (Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site) at k
    by_cases h : A.pos ≤ ((U, φ.base V) : P × Q)
    swap
    · obtain rfl : k = 0 := Subtype.ext (k.2.2 h)
      exact (congrArg (tensorMk (Map.idProd X φ).bimodule M A _) (tmul_zero _ x)).trans
        (map_zero _) ▸ zero_mem R
    let π : (X.prod Y₁).ring (U, V) →ₗ[ℂ]
        (Map.idProd X φ).homTo A (⟨(U, V), d⟩ : (X.prod Y₁).Site) :=
      { toFun := fun s => ⟨((X.prod Y₁).coaction (U, V) s).coeff (d - A.wt),
          coeff_mem_piece ((X.prod Y₁).isCoaction (U, V)) s (d - A.wt), fun hn => absurd h hn⟩
        map_add' := fun s s' => Subtype.ext (by
          show ((X.prod Y₁).coaction (U, V) (s + s')).coeff (d - A.wt) = _
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          rfl)
        map_smul' := fun c s => Subtype.ext (by
          show ((X.prod Y₁).coaction (U, V) (c • s)).coeff (d - A.wt) = _
          rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
          rfl) }
    have hπ : π k.1 = k := Subtype.ext (by
      show ((X.prod Y₁).coaction (U, V) k.1).coeff (d - A.wt) = k.1
      rw [(mem_piece _).1 k.2.1, coeff_C_mul_T, if_pos rfl])
    rw [← hπ]
    refine apply_mem_of_mem_prodPiece (tensorMk (Map.idProd X φ).bimodule M A
      (⟨(U, V), d⟩ : (X.prod Y₁).Site) ∘ₗ TensorProduct.mk ℂ _ _ x ∘ₗ π) R
      (fun c e hce a ha b hb => ?_) k.2.1
    change c + e = d - A.wt at hce
    let A₂ : Y.Site := ⟨φ.base V, A.wt + c⟩
    let g : A ⟶ siteAt X Y U A₂ := Site.homMk h (show tmulFn (U := (U, φ.base V)) a 1 ∈
      (X.prod Y).piece (U, φ.base V) (A.wt + c - A.wt) by
        rw [add_sub_cancel_left, show c = c + 0 from (add_zero c).symm]
        exact (mem_piece _).2 (prodCoaction_tmul ha (one_mem_piece _)))
    let y : φ.homTo A₂ (⟨V, d⟩ : Y₁.Site) :=
      ⟨b, by show b ∈ Y₁.piece V (d - (A.wt + c)); rwa [show d - (A.wt + c) = e by omega],
        fun hn => absurd le_rfl hn⟩
    refine ⟨tensorMk φ.bimodule ((resAt X Y U).obj M) A₂ ⟨V, d⟩ (M.obj.map g x ⊗ₜ y), ?_⟩
    refine (sndRestrictHom_tensorMk X φ U M A₂ ⟨V, d⟩ (M.obj.map g x) y).trans ?_
    refine (tensorMk_balanced (Map.idProd X φ).bimodule M g (⟨(U, V), d⟩ : (X.prod Y₁).Site) x
      (idProdHom X φ U A₂ ⟨V, d⟩ y)).symm.trans ?_
    refine congrArg (fun w => tensorMk (Map.idProd X φ).bimodule M A
      (⟨(U, V), d⟩ : (X.prod Y₁).Site) (x ⊗ₜ w)) (Subtype.ext ?_)
    show (Map.idProd X φ).pullFun g (U, V) * tmulFn (U := (U, V)) (1 : X.ring U) b =
      ((X.prod Y₁).coaction (U, V) (tmulFn (U := (U, V)) a b)).coeff (d - A.wt)
    rw [show (X.prod Y₁).coaction (U, V) (tmulFn (U := (U, V)) a b) =
        C (tmulFn (U := (U, V)) a b) * T (c + e) from prodCoaction_tmul ha hb,
      coeff_C_mul_T, if_pos (by omega), (Map.idProd X φ).pullFun_of_le (U := (U, V)) g
        (show ((U, φ.base V) : P × Q) ≤ (U, φ.base V) from le_rfl)]
    refine (congrArg (fun z => (Map.idProd X φ).app (U, V) z *
      tmulFn (U := (U, V)) (1 : X.ring U) b)
      ((X.prod Y).res_self (U := ((U, φ.base V) : P × Q))
        (tmulFn (U := (U, φ.base V)) a 1))).trans ?_
    refine (congrArg (· * tmulFn (U := (U, V)) (1 : X.ring U) b)
      (idProd_app_tmulFn X φ U V a (1 : Y.ring (φ.base V)))).trans ?_
    refine (tmulFn_mul_tmulFn X _ _ _ _).trans ?_
    rw [map_one, mul_one, one_mul]
  rw [← Submodule.ker_mkQ R, key, LinearMap.ker_zero]

end Inverse

/-- **The comparison is invertible.** -/
instance isIso_sndRestrictHom : IsIso (sndRestrictHom X φ U M) := by
  have key : ∀ B : Y₁.Site, IsIso ((sndRestrictHom X φ U M).hom.app B) := fun B =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨Function.LeftInverse.injective (g := sndBack X φ U M B.pos B.wt)
          (sndBack_sndRestrictHom X φ U M B.pos B.wt),
        exists_sndRestrictHom_eq X φ U M B.pos B.wt⟩
  have : ∀ B : Y₁.Site, IsIso ((valueAt ℂ B).map (sndRestrictHom X φ U M)) := key
  exact (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := Y₁.Site)).isIso _

end AlgebraicGeometry.GradedRingDiagram

end
