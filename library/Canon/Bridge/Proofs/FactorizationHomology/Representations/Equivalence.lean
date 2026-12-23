/-
Comodules over a commutative Hopf algebra as algebraic representations.
-/
import Canon.Comodule.Symmetric
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable

/-!
# Comodules as representations of the group of points

For a commutative Hopf algebra `H` over a field `k`, a right `H`-comodule is the same as an
algebraic representation of the group functor `R ↦ Hom(H, R)`: a point `g` acts on `R ⊗ V` by
`r ⊗ v ↦ ∑ r * g (a) ⊗ v₀`, where the coaction sends `v` to `∑ v₀ ⊗ a`, and the coaction is the
action of the identity point of `H`.

* `FactorizationHomology.Bridge.comodRepEquivalence`: the equivalence of categories, which keeps
  the vector spaces and the linear maps.
* `FactorizationHomology.Bridge.comodTensorIso`, `FactorizationHomology.Bridge.comodUnitIso`: it
  carries the tensor product to the tensor product and the unit to the trivial representation.
* `FactorizationHomology.Bridge.isLocallyPresentable_comod`: comodules form a locally presentable
  category.
-/

universe w

open CategoryTheory TensorProduct WithConv

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

theorem rTensor_id_eq (X : Type w) [AddCommGroup X] [Module k X] (z : X ⊗[k] H) :
    (LinearMap.id : X →ₗ[k] X).rTensor H z = z :=
  LinearMap.congr_fun (LinearMap.rTensor_id H X) z

theorem lTensor_id_eq (X : Type w) [AddCommGroup X] [Module k X] (z : H ⊗[k] X) :
    (LinearMap.id : X →ₗ[k] X).lTensor H z = z :=
  LinearMap.congr_fun (LinearMap.lTensor_id H X) z

section Action

variable {k H} (V : Comod.{w, w, w} k H) {R : Type w} [CommRing R] [Algebra k R]

/-- The image of a vector under a point. -/
def pointImage (g : WithConv (H →ₐ[k] R)) : V.carrier →ₗ[k] R ⊗[k] V.carrier :=
  (TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V.carrier ∘ₗ
    V.coact

theorem pointImage_apply (g : WithConv (H →ₐ[k] R)) (v : V.carrier) :
    pointImage V g v =
      TensorProduct.comm k V.carrier R (g.ofConv.toLinearMap.lTensor V.carrier (V.coact v)) :=
  rfl

/-- The action of a point on the extension of scalars of a comodule. -/
def pointAct (g : WithConv (H →ₐ[k] R)) : R ⊗[k] V.carrier →ₗ[R] R ⊗[k] V.carrier :=
  (pointImage V g).liftBaseChange R

@[simp]
theorem pointAct_tmul (g : WithConv (H →ₐ[k] R)) (r : R) (v : V.carrier) :
    pointAct V g (r ⊗ₜ[k] v) = r • pointImage V g v := by
  simp [pointAct]

theorem pointImage_mul (g h : WithConv (H →ₐ[k] R)) (v : V.carrier) :
    pointImage V (g * h) v = pointAct V g (pointImage V h v) := by
  let ψ : V.carrier ⊗[k] (H ⊗[k] H) →ₗ[k] R ⊗[k] V.carrier :=
    (TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ
      (LinearMap.mul' k R ∘ₗ TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap).lTensor
        V.carrier
  have hm : (g * h).ofConv.toLinearMap = LinearMap.mul' k R ∘ₗ
      TensorProduct.map g.ofConv.toLinearMap h.ofConv.toLinearMap ∘ₗ
        Coalgebra.comul (R := k) (A := H) := by
    ext a
    simp [AlgHom.convMul_def, Algebra.TensorProduct.lmul'_toLinearMap,
      TensorProduct.AlgebraTensorModule.map_eq]
  have key : ∀ z : V.carrier ⊗[k] H,
      pointAct V g (TensorProduct.comm k V.carrier R (h.ofConv.toLinearMap.lTensor V.carrier z)) =
        ψ (TensorProduct.assoc k V.carrier H H (V.coact.rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y a =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, pointAct_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, pointImage_apply]
      induction V.coact y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, add_tmul, hx, hy]
      | tmul y' b => simp [ψ, smul_tmul', mul_comm]
  rw [pointImage_apply, pointImage_apply, key, V.coassoc_apply, hm,
    LinearMap.lTensor_comp_apply]
  simp only [ψ, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearEquiv.coe_coe]

theorem pointImage_one (v : V.carrier) :
    pointImage V (1 : WithConv (H →ₐ[k] R)) v = 1 ⊗ₜ v := by
  have h1 : (1 : WithConv (H →ₐ[k] R)).ofConv.toLinearMap =
      Algebra.linearMap k R ∘ₗ Coalgebra.counit (R := k) (A := H) := rfl
  rw [pointImage_apply, h1, LinearMap.lTensor_comp_apply, V.counit_apply]
  simp

theorem pointAct_mul (g h : WithConv (H →ₐ[k] R)) (x : R ⊗[k] V.carrier) :
    pointAct V (g * h) x = pointAct V g (pointAct V h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rw [pointAct_tmul, pointAct_tmul, map_smul, pointImage_mul]

theorem pointAct_one (x : R ⊗[k] V.carrier) :
    pointAct V (1 : WithConv (H →ₐ[k] R)) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rw [pointAct_tmul, pointImage_one, smul_tmul', smul_eq_mul, mul_one]

theorem rTensor_pointAct {S : Type w} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (g : WithConv (H →ₐ[k] R)) (x : R ⊗[k] V.carrier) :
    f.toLinearMap.rTensor V.carrier (pointAct V g x) =
      pointAct V (toConv (f.comp g.ofConv)) (f.toLinearMap.rTensor V.carrier x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    simp only [pointAct_tmul, LinearMap.rTensor_tmul, pointImage_apply, AlgHom.toLinearMap_apply]
    induction V.coact v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul y b => simp [smul_tmul']

theorem lTensor_pointAct {W : Comod.{w, w, w} k H} (φ : V ⟶ W) (g : WithConv (H →ₐ[k] R))
    (x : R ⊗[k] V.carrier) :
    (Comod.Hom.toLinearMap φ).lTensor R (pointAct V g x) =
      pointAct W g ((Comod.Hom.toLinearMap φ).lTensor R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    simp only [pointAct_tmul, LinearMap.lTensor_tmul, pointImage_apply, Comod.Hom.comm_apply]
    induction V.coact v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul y b => simp [smul_tmul']

end Action

/-- The representation of the group of points on a comodule. -/
def comodToRep : Comod.{w, w, w} k H ⥤ Canon.AlgebraicRep (Canon.affineGroupPoints k H) where
  obj V :=
    { module := ModuleCat.of k V.carrier
      action := fun R ↦
        letI := Canon.affinePointsGroup k H R
        MonoidHom.mk' (fun g : WithConv (H →ₐ[k] R) ↦ LinearEquiv.ofLinearMap
            (pointAct V g) (pointAct V g⁻¹)
            (LinearMap.ext fun x ↦ by
              rw [LinearMap.comp_apply, ← pointAct_mul]
              simpa using pointAct_one V x)
            (LinearMap.ext fun x ↦ by
              rw [LinearMap.comp_apply, ← pointAct_mul]
              simpa using pointAct_one V x))
          fun g h ↦ LinearEquiv.ext (pointAct_mul V g h)
      natural := fun {R S} f g x ↦ rTensor_pointAct V f.hom g x }
  map {V W} φ := ⟨Comod.Hom.toLinearMap φ, fun R g x ↦ lTensor_pointAct V φ g x⟩

instance : (comodToRep k H).Additive where

instance : (comodToRep k H).Linear k where

/-- The identity point of the coordinate ring. -/
abbrev idPoint : (Canon.affineGroupPoints k H).obj (CommAlgCat.of k H) :=
  toConv (AlgHom.id k H)

/-- The identity map of the coordinate ring, as an element for convolution. -/
abbrev idMap : WithConv (H →ₐ[k] H) :=
  toConv (AlgHom.id k H)

section Coaction

variable {k H} (V : Canon.AlgebraicRep (Canon.affineGroupPoints k H))

/-- The coaction of the identity point, written on the right. -/
def repCoact : V.module →ₗ[k] V.module ⊗[k] H :=
  (TensorProduct.comm k H V.module).toLinearMap ∘ₗ
    Canon.AlgebraicRep.coaction (idPoint k H) V

theorem repCoact_apply (v : V.module) :
    repCoact V v =
      TensorProduct.comm k H V.module (Canon.AlgebraicRep.coaction (idPoint k H) V v) :=
  rfl

/-- Every point acts through the coaction of the identity point. -/
theorem action_one_tmul_eq (R : CommAlgCat.{w} k) (g : WithConv (H →ₐ[k] R)) (v : V.module) :
    V.action R g (1 ⊗ₜ v) =
      g.ofConv.toLinearMap.rTensor V.module (Canon.AlgebraicRep.coaction (idPoint k H) V v) :=
  Canon.AlgebraicRep.action_map_one_tmul (idPoint k H) V (CommAlgCat.ofHom g.ofConv) v

theorem repCoact_counit :
    (Coalgebra.counit (R := k) (A := H)).lTensor V.module ∘ₗ repCoact V =
      (TensorProduct.mk k V.module k).flip 1 := by
  refine LinearMap.ext fun v ↦ ?_
  let _ := Canon.affinePointsGroup k H k
  have h1 : (1 : WithConv (H →ₐ[k] k)).ofConv.toLinearMap =
      Coalgebra.counit (R := k) (A := H) := by
    ext a
    simp
  have h := action_one_tmul_eq V (CommAlgCat.of k k) (1 : WithConv (H →ₐ[k] k)) v
  have h' : V.action (CommAlgCat.of k k) (1 : WithConv (H →ₐ[k] k)) = 1 := map_one _
  rw [h'] at h
  rw [h1] at h
  have := congrArg (TensorProduct.comm k k V.module) h
  simp only [LinearEquiv.coe_one, id_eq, TensorProduct.comm_tmul] at this
  show _ = v ⊗ₜ[k] (1 : k)
  refine Eq.trans ?_ this.symm
  rw [LinearMap.comp_apply, repCoact_apply]
  induction Canon.AlgebraicRep.coaction (idPoint k H) V v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y => simp

theorem repCoact_coassoc :
    (TensorProduct.assoc k V.module H H).toLinearMap ∘ₗ (repCoact V).rTensor H ∘ₗ repCoact V =
      (Coalgebra.comul (R := k) (A := H)).lTensor V.module ∘ₗ repCoact V := by
  refine LinearMap.ext fun v ↦ ?_
  let S : CommAlgCat.{w} k := CommAlgCat.of k (H ⊗[k] H)
  let l : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeLeft
  let r : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  let _ := Canon.affinePointsGroup k H (H ⊗[k] H)
  have hlr : (l * r).ofConv = Bialgebra.comulAlgHom k H := by
    rw [AlgHom.convMul_def]
    refine AlgHom.ext fun a ↦ ?_
    have : (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map l.ofConv r.ofConv) =
        AlgHom.id k (H ⊗[k] H) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [l, r]
    exact congrArg (fun f : H ⊗[k] H →ₐ[k] H ⊗[k] H ↦ f (Bialgebra.comulAlgHom k H a)) this
  have h := action_one_tmul_eq V S (l * r) v
  have hm : V.action S (l * r) = V.action S l * V.action S r := map_mul _ _ _
  rw [hm, LinearEquiv.mul_apply, action_one_tmul_eq V S r v, hlr,
    Bialgebra.toLinearMap_comulAlgHom] at h
  apply (TensorProduct.comm k V.module (H ⊗[k] H)).injective
  simp only [LinearMap.comp_apply, repCoact_apply, LinearEquiv.coe_coe]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · induction Canon.AlgebraicRep.coaction (idPoint k H) V v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y =>
      have e : r.ofConv.toLinearMap.rTensor V.module (a ⊗ₜ[k] y) =
          r.ofConv a • ((1 : S) ⊗ₜ[k] y) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [e, map_smul, action_one_tmul_eq V S l y]
      simp only [TensorProduct.comm_tmul, LinearMap.rTensor_tmul, repCoact_apply]
      induction Canon.AlgebraicRep.coaction (idPoint k H) V y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, smul_add, add_tmul, hx, hy]
      | tmul b y' =>
        simp [l, r, smul_tmul']
        show (b : H) ⊗ₜ[k] (a : H) ⊗ₜ[k] y' =
          ((1 : H) ⊗ₜ[k] (a : H) * (b : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] y'
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · induction Canon.AlgebraicRep.coaction (idPoint k H) V v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y => simp

end Coaction

/-- The comodule of a representation, by the action of the identity point. -/
def repToComod : Canon.AlgebraicRep (Canon.affineGroupPoints k H) ⥤ Comod.{w, w, w} k H where
  obj V :=
    { carrier := V.module
      coact := repCoact V
      coassoc := repCoact_coassoc V
      counit := repCoact_counit V }
  map {V W} φ := Comod.ofHom φ.hom (LinearMap.ext fun v ↦ by
    show repCoact W (φ.hom v) = φ.hom.rTensor H (repCoact V v)
    rw [repCoact_apply, repCoact_apply, ← Canon.AlgebraicRep.coaction_hom φ v]
    induction Canon.AlgebraicRep.coaction (idPoint k H) V v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y => simp)

/-- The coaction of the identity point on the representation of a comodule is its coaction. -/
theorem repCoact_comodToRep (V : Comod.{w, w, w} k H) (v : V.carrier) :
    repCoact ((comodToRep k H).obj V) v = V.coact v := by
  show TensorProduct.comm k H V.carrier (pointAct V (idMap k H) ((1 : H) ⊗ₜ v)) = V.coact v
  rw [pointAct_tmul, one_smul, pointImage_apply, ← TensorProduct.comm_symm]
  simp

/-- The identity point acts on the representation of a comodule through its coaction. -/
theorem coaction_comodToRep (V : Comod.{w, w, w} k H) (v : V.carrier) :
    Canon.AlgebraicRep.coaction (idPoint k H) ((comodToRep k H).obj V) v =
      TensorProduct.comm k V.carrier H (V.coact v) := by
  show pointAct V (idMap k H) ((1 : H) ⊗ₜ v) = _
  rw [pointAct_tmul, one_smul, pointImage_apply]
  simp

/-- The identity point acts on the representation of the comodule of a representation as on the
representation. -/
theorem coaction_comodToRep_repToComod
    (V : Canon.AlgebraicRep (Canon.affineGroupPoints k H)) (v : V.module) :
    Canon.AlgebraicRep.coaction (idPoint k H) ((comodToRep k H).obj ((repToComod k H).obj V)) v =
      Canon.AlgebraicRep.coaction (idPoint k H) V v := by
  refine (pointAct_tmul ((repToComod k H).obj V) (idMap k H) (1 : H) v).trans ?_
  refine (one_smul H _).trans ?_
  show TensorProduct.comm k V.module H (LinearMap.lTensor V.module LinearMap.id
    (repCoact V v)) = _
  simp [repCoact_apply]

/-- Comodules over the coordinate ring are the representations of the group of points; vector
spaces and linear maps are kept. -/
def comodRepEquivalence :
    Comod.{w, w, w} k H ≌ Canon.AlgebraicRep (Canon.affineGroupPoints k H) :=
  CategoryTheory.Equivalence.mk (comodToRep k H) (repToComod k H)
    (NatIso.ofComponents (fun V ↦
      { hom := Comod.ofHom LinearMap.id (LinearMap.ext fun v ↦
          (repCoact_comodToRep k H V v).trans (rTensor_id_eq k H V.carrier (V.coact v)).symm)
        inv := Comod.ofHom LinearMap.id (LinearMap.ext fun v ↦
          (repCoact_comodToRep k H V v).symm.trans
            (rTensor_id_eq k H V.carrier (repCoact ((comodToRep k H).obj V) v)).symm)
        hom_inv_id := Comod.hom_ext rfl
        inv_hom_id := Comod.hom_ext rfl }) fun _ ↦ Comod.hom_ext rfl)
    (NatIso.ofComponents (fun V ↦
      Canon.AlgebraicRep.isoOfUniversal (Canon.AlgebraicRep.isUniversalPoint_id k H)
        (LinearEquiv.refl k V.module) fun v ↦
          (lTensor_id_eq k H V.module (Canon.AlgebraicRep.coaction (idPoint k H)
            ((comodToRep k H).obj ((repToComod k H).obj V)) v)).trans
              (coaction_comodToRep_repToComod k H V v))
      fun _ ↦ Canon.AlgebraicRep.hom_ext rfl)

@[simp]
theorem comodRepEquivalence_functor : (comodRepEquivalence k H).functor = comodToRep k H :=
  rfl

/-- The comodules over a commutative Hopf algebra form a locally presentable category. -/
theorem isLocallyPresentable_comod : IsLocallyPresentable.{w} (Comod.{w, w, w} k H) := by
  have := Canon.AlgebraicRep.isLocallyPresentable_of_universal
    (Canon.AlgebraicRep.isUniversalPoint_id k H)
  exact (comodRepEquivalence k H).symm.isLocallyPresentable

open MonoidalCategory in
/-- The representation on a tensor product of comodules is the tensor product of the
representations. -/
def comodTensorIso (V W : Comod.{w, w, w} k H) :
    (comodToRep k H).obj (V ⊗ W) ≅
      Canon.AlgebraicRep.tensor ((comodToRep k H).obj V) ((comodToRep k H).obj W) :=
  Canon.AlgebraicRep.isoOfUniversal (Canon.AlgebraicRep.isUniversalPoint_id k H)
    (LinearEquiv.refl k (V.carrier ⊗[k] W.carrier)) fun z ↦ by
      show LinearMap.id.lTensor H _ = _
      rw [LinearMap.lTensor_id, LinearMap.id_apply]
      show Canon.AlgebraicRep.coaction (idPoint k H) ((comodToRep k H).obj (V ⊗ W)) z =
        Canon.AlgebraicRep.coaction (idPoint k H)
          (Canon.AlgebraicRep.tensor ((comodToRep k H).obj V) ((comodToRep k H).obj W)) z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy =>
        exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm
      | tmul x y =>
        refine (coaction_comodToRep k H (V ⊗ W) (x ⊗ₜ[k] y)).trans ?_
        symm
        show Canon.AlgebraicRep.tensorAction ((comodToRep k H).obj V) ((comodToRep k H).obj W)
          (CommAlgCat.of k H) (idPoint k H) ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] y)) = _
        have h1 : ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] y)) =
            (TensorProduct.AlgebraTensorModule.distribBaseChange k H V.carrier W.carrier).symm
              (((1 : H) ⊗ₜ x) ⊗ₜ ((1 : H) ⊗ₜ y)) := by simp
        refine (congrArg (fun u : H ⊗[k] (V.carrier ⊗[k] W.carrier) ↦
          Canon.AlgebraicRep.tensorAction ((comodToRep k H).obj V) ((comodToRep k H).obj W)
            (CommAlgCat.of k H) (idPoint k H) u) h1).trans ?_
        refine (Canon.AlgebraicRep.tensorAction_symm_tmul ((comodToRep k H).obj V)
          ((comodToRep k H).obj W) (CommAlgCat.of k H) (idPoint k H) _ _).trans ?_
        show (TensorProduct.AlgebraTensorModule.distribBaseChange k H V.carrier W.carrier).symm
            (Canon.AlgebraicRep.coaction (idPoint k H) ((comodToRep k H).obj V) x ⊗ₜ[H]
              Canon.AlgebraicRep.coaction (idPoint k H) ((comodToRep k H).obj W) y) =
          TensorProduct.comm k (V.carrier ⊗[k] W.carrier) H
            (Comod.mulTensor k V.carrier W.carrier H (V.coact x ⊗ₜ W.coact y))
        refine (congrArg₂ (fun (p : H ⊗[k] V.carrier) (q : H ⊗[k] W.carrier) ↦
          (TensorProduct.AlgebraTensorModule.distribBaseChange k H V.carrier W.carrier).symm
            (p ⊗ₜ[H] q)) (coaction_comodToRep k H V x) (coaction_comodToRep k H W y)).trans ?_
        induction V.coact x using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
        | tmul a c =>
          induction W.coact y using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
          | tmul b d => simp

open MonoidalCategory in
/-- The representation on the unit comodule is trivial. -/
def comodUnitIso :
    (comodToRep k H).obj (𝟙_ (Comod.{w, w, w} k H)) ≅
      Canon.AlgebraicRep.trivial (Canon.affineGroupPoints k H) (ModuleCat.of k k) :=
  Canon.AlgebraicRep.isoOfUniversal (Canon.AlgebraicRep.isUniversalPoint_id k H)
    (LinearEquiv.refl k k) fun c ↦ by
      show LinearMap.id.lTensor H _ = _
      rw [LinearMap.lTensor_id, LinearMap.id_apply]
      refine (coaction_comodToRep k H (Comod.unitObj k H) c).trans ?_
      show _ = (1 : H) ⊗ₜ[k] (c : k)
      exact TensorProduct.comm_tmul k k H (c : k) (1 : H)

end FactorizationHomology.Bridge

end
