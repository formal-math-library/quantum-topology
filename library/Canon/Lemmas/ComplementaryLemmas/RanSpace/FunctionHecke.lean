import Canon.AlgebraicGeometry.RanSpace.Sheaf
import Canon.Lemmas.ComplementaryLemmas.RanSpace.FunctionSheaves
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Evaluation of functions along a family of maps

A family `e : Z → X → T` of maps of finite sets turns a function `V` on `T^J` into the function
`(z, x) ↦ V(e_z(x_1), …, e_z(x_n))` on `Z × X^J`. This is natural in `J`, unital and compatible with
external products: a model, in functions on finite sets, of a symmetric monoidal functor with values
in `QCoh(Z) ⊗ Shv(X^J)`.
-/

open CategoryTheory MonoidalCategory Limits Opposite

namespace ComplementaryLemmas.FunctionSheaves

variable (k : Type) [CommRing k]

/-- Functions on a product of two finite sets are the tensor product of the functions on the
factors, `f ⊗ g ↦ f(a) g(b)`. -/
noncomputable def boxEquiv (A B : Type) [Finite B] :
    TensorProduct k (A → k) (B → k) ≃ₗ[k] (A × B → k) :=
  letI := Fintype.ofFinite B
  letI := Classical.decEq B
  TensorProduct.piScalarRight k k (A → k) B ≪≫ₗ (LinearEquiv.curry k k B A).symm ≪≫ₗ
    LinearEquiv.funCongrLeft k k (Equiv.prodComm A B)

/-- The value of `boxEquiv` on a pure tensor. -/
lemma boxEquiv_tmul {A B : Type} [Finite B] (f : A → k) (g : B → k) (p : A × B) :
    boxEquiv k A B (f ⊗ₜ g) p = f p.1 * g p.2 := by
  simp [boxEquiv, Function.uncurry, mul_comm]

/-- The functions on the powers `T^I`; along `φ : I → J` they restrict to the diagonal
`T^J → T^I`. -/
def pow (T : Type) : FintypeCat.{0} ⥤ ModuleCat.{0} k where
  obj I := ModuleCat.of k ((I → T) → k)
  map φ := ModuleCat.ofHom (LinearMap.funLeft k k (· ∘ φ))

/-- Functions on `T^(I ⊔ J)` are the tensor product of the functions on `T^I` and on `T^J`. -/
noncomputable def powSum (T : Type) [Finite T] (I J : FintypeCat.{0}) :
    (pow k T).obj (.of (I ⊕ J)) ≅ (pow k T).obj I ⊗ (pow k T).obj J :=
  (LinearEquiv.funCongrLeft k k (Equiv.sumArrowEquivProdArrow I J T).symm ≪≫ₗ
    (boxEquiv k (I → T) (J → T)).symm).toModuleIso

/-- The inverse of `powSum` sends `F ⊗ G` to `x ↦ F(x|_I) G(x|_J)`. -/
lemma powSum_inv_tmul (T : Type) [Finite T] (I J : FintypeCat.{0}) (F : (I → T) → k)
    (G : (J → T) → k) :
    (powSum k T I J).inv.hom (F ⊗ₜ[k] G) = fun x : I ⊕ J → T =>
      F (x ∘ Sum.inl) * G (x ∘ Sum.inr) :=
  funext fun _ => boxEquiv_tmul k F G _

/-- The tensor powers of the algebra of functions on a finite set `T`: the functions on `T^I`,
with multiplication along `φ : I → J` given by restriction to the diagonal `T^J → T^I`. -/
noncomputable def powers (T : Type) [Finite T] : TensorPowers (ModuleCat.{0} k) where
  pow := pow k T
  powEmpty := (LinearEquiv.funUnique (PEmpty → T) k k).toModuleIso
  powSum I J := powSum k T I J
  powSum_natural {I I' J J'} f g := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    refine ModuleCat.MonoidalCategory.tensor_ext fun F G => funext fun x => ?_
    exact (congrFun (powSum_inv_tmul k T I J F G) _).trans
      (congrFun (powSum_inv_tmul k T I' J' (fun x => F (x ∘ f)) fun x => G (x ∘ g)) x).symm
  powSum_leftUnitality I := by
    rw [← Iso.inv_comp_eq]
    refine ModuleCat.MonoidalCategory.tensor_ext fun F G => funext fun x => ?_
    refine (congrFun (powSum_inv_tmul k T _ I F G) _).trans ?_
    exact congrArg (· * G x) (congrArg F (Subsingleton.elim _ _))
  powSum_associativity I J K := by
    let e := powSum k T (.of (I ⊕ J)) K ≪≫ whiskerRightIso (powSum k T I J) ((pow k T).obj K)
    let e' := powSum k T I (.of (J ⊕ K)) ≪≫ whiskerLeftIso ((pow k T).obj I) (powSum k T J K)
    suffices h : (e.inv ≫ (pow k T).map (FintypeCat.homMk (X := .of (FintypeCat.of (I ⊕ J) ⊕ K))
        (Y := .of (I ⊕ FintypeCat.of (J ⊕ K))) (Equiv.sumAssoc I J K))) =
          (α_ ((pow k T).obj I) ((pow k T).obj J) ((pow k T).obj K)).hom ≫ e'.inv by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h
      exact h.trans (Category.assoc _ _ _)
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun F G H => funext fun x => ?_
    have hl := (congrArg (fun v => (powSum k T (.of (I ⊕ J)) K).inv.hom (v ⊗ₜ[k] H))
      (powSum_inv_tmul k T I J F G)).trans (powSum_inv_tmul k T (.of (I ⊕ J)) K _ H)
    have hr := (congrArg (fun v => (powSum k T I (.of (J ⊕ K))).inv.hom (F ⊗ₜ[k] v))
      (powSum_inv_tmul k T J K G H)).trans (powSum_inv_tmul k T I (.of (J ⊕ K)) F _)
    exact (congrFun hl _).trans ((mul_assoc _ _ _).trans (congrFun hr x).symm)
  powSum_symmetry I J := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    refine ModuleCat.MonoidalCategory.tensor_ext fun F G => funext fun x => ?_
    exact (congrFun (powSum_inv_tmul k T I J F G) _).trans ((mul_comm _ _).trans
      (congrFun (powSum_inv_tmul k T J I G F) x).symm)

variable {Z : Type} {X T : FintypeCat.{0}} (e : Z → X → T)

/-- The value of a family `e : Z → X → T` of maps on a tuple of points of `X`. -/
noncomputable def evalTuple (J : FintypeCat.{0}) (z : Z) (x : (diagonalPowers X).obj (op J)) :
    J → T :=
  fun j => e z (Pi.π (fun _ : J => X) j x)

/-- Evaluating on the tuple pulled back along `φ : J → J'`. -/
lemma evalTuple_map {J J' : FintypeCat.{0}} (φ : J ⟶ J') (z : Z)
    (x : (diagonalPowers X).obj (op J')) :
    evalTuple e J z ((diagonalPowers X).map φ.op x) = evalTuple e J' z x ∘ φ := by
  funext j
  refine congrArg (e z) ?_
  exact ConcreteCategory.congr_hom (Pi.lift_π (fun j : J => Pi.π (fun _ : J' => X) (φ j)) j) x

/-- Restricting the second factor along `u` before or after forming functions on the product. -/
lemma boxEquiv_lTensor {Z A B : Type} [Finite A] [Finite B] (u : B → A)
    (w : TensorProduct k (Z → k) (A → k)) :
    boxEquiv k Z B ((LinearMap.funLeft k k u).lTensor (Z → k) w) =
      boxEquiv k Z A w ∘ Prod.map id u := by
  induction w with
  | zero => simp only [map_zero]; rfl
  | tmul f g =>
    funext p
    simp only [LinearMap.lTensor_tmul, boxEquiv_tmul, Function.comp_apply, LinearMap.funLeft_apply,
      Prod.map_fst, Prod.map_snd, id_eq]
  | add v w hv hw => simp only [map_add, hv, hw]; rfl

/-- A function `V` on `T^J` goes to the function `(z, x) ↦ V(e_z(x))` on `Z × X^J`. -/
noncomputable def heckeLinear (J : FintypeCat.{0}) :
    ((J → T) → k) →ₗ[k] TensorProduct k (Z → k)
      ((diagonalPowers X).obj (op J) × (⊤_ FintypeCat.{0}) → k) :=
  (boxEquiv k Z ((diagonalPowers X).obj (op J) × (⊤_ FintypeCat.{0}))).symm.toLinearMap ∘ₗ
    LinearMap.funLeft k k fun p : Z × (diagonalPowers X).obj (op J) × (⊤_ FintypeCat.{0}) =>
      evalTuple e J p.1 p.2.1

/-- `F_J`: a function `V` on `T^J` goes to the function `(z, x) ↦ V(e_z(x))` on `Z × X^J`. -/
noncomputable def hecke (J : FintypeCat.{0}) :
    (pow k T).obj J ⟶ ModuleCat.of k (Z → k) ⊗
      ((shv k).obj ((diagonalPowers X).obj (op J))).obj (op (⊤_ FintypeCat.{0})) :=
  ModuleCat.ofHom (heckeLinear k e J)

/-- The function on `Z × X^J` behind `heckeLinear`. -/
lemma boxEquiv_heckeLinear (J : FintypeCat.{0}) (V : (J → T) → k)
    (p : Z × (diagonalPowers X).obj (op J) × (⊤_ FintypeCat.{0})) :
    boxEquiv k Z _ (heckeLinear k e J V) p = V (evalTuple e J p.1 p.2.1) :=
  congrFun ((boxEquiv k Z _).apply_symm_apply _) p

/-- `F_{J'}(mult_φ V) = Δ_φ^! F_J(V)`. -/
lemma hecke_natural {J J' : FintypeCat.{0}} (φ : J ⟶ J') :
    (pow k T).map φ ≫ hecke k e J' =
      hecke k e J ≫ _ ◁ upperShriek k ((diagonalPowers X).map φ.op) _ := by
  ext V : 2
  refine (boxEquiv k Z _).injective (Eq.trans ?_ (boxEquiv_lTensor k _ _).symm)
  funext p
  refine (boxEquiv_heckeLinear k e J' _ p).trans (Eq.symm ?_)
  refine (boxEquiv_heckeLinear k e J V _).trans (congrArg V ?_)
  exact evalTuple_map e φ p.1 p.2.1

/-- The external product `⊠`: pull back along the two projections, then multiply. -/
noncomputable def boxtimes (X I J : FintypeCat.{0}) :
    ((shv k).obj ((diagonalPowers X).obj (op I))).obj (op (⊤_ FintypeCat.{0})) ⊗
        ((shv k).obj ((diagonalPowers X).obj (op J))).obj (op (⊤_ FintypeCat.{0})) ⟶
      ((shv k).obj ((diagonalPowers X).obj (op (.of (I ⊕ J))))).obj (op (⊤_ FintypeCat.{0})) :=
  (upperShriek k ((diagonalPowers X).map
      (FintypeCat.homMk (X := I) (Y := .of (I ⊕ J)) Sum.inl).op) _ ⊗ₘ
    upperShriek k ((diagonalPowers X).map
      (FintypeCat.homMk (X := J) (Y := .of (I ⊕ J)) Sum.inr).op) _) ≫ tensorShriek k _ _

/-- The constant function `1`, as a map from the unit. -/
noncomputable def one (A : Type) : 𝟙_ (ModuleCat.{0} k) ⟶ ModuleCat.of k (A → k) :=
  ModuleCat.ofHom (Algebra.linearMap k (A → k))

/-- `F_∅(1) = 1 ⊠ 1`. -/
lemma hecke_empty :
    (powers k T).powEmpty.inv ≫ hecke k e (.of PEmpty) = (λ_ (𝟙_ (ModuleCat.{0} k))).inv ≫
      (one k Z ⊗ₘ one k ((diagonalPowers X).obj (op (.of PEmpty)) × (⊤_ FintypeCat.{0}))) := by
  ext : 2
  refine (boxEquiv k Z _).injective (funext fun p => ?_)
  refine (boxEquiv_heckeLinear k e _ _ p).trans (Eq.symm ?_)
  exact (boxEquiv_tmul k _ _ p).trans (mul_one _)

/-- Multiplying functions on `Z × A` and `Z × B` factor by factor, along maps `D → A`, `D → B`. -/
lemma boxEquiv_mul {Z A B D : Type} [Finite A] [Finite B] [Finite D] (a : D → A) (b : D → B)
    {μ : TensorProduct k (A → k) (B → k) →ₗ[k] (D → k)}
    (hμ : ∀ f g, μ (f ⊗ₜ g) = fun d => f (a d) * g (b d)) :
    (boxEquiv k Z D).toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul' k (Z → k)) μ ∘ₗ
        (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap =
      LinearMap.mul' k (Z × D → k) ∘ₗ TensorProduct.map
        (LinearMap.funLeft k k (Prod.map id a) ∘ₗ (boxEquiv k Z A).toLinearMap)
        (LinearMap.funLeft k k (Prod.map id b) ∘ₗ (boxEquiv k Z B).toLinearMap) := by
  refine TensorProduct.ext_fourfold' fun f g f' g' => funext fun p => ?_
  refine (boxEquiv_tmul k (f * f') (μ (g ⊗ₜ g')) p).trans ?_
  rw [hμ]
  exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·)
    (boxEquiv_tmul k f g (p.1, a p.2)).symm (boxEquiv_tmul k f' g' (p.1, b p.2)).symm)

/-- `F_{I ⊔ J}(V ⊠ W) = F_I(V) ⊠ F_J(W)`. -/
lemma hecke_sum (I J : FintypeCat.{0}) :
    ((powers k T).powSum I J).inv ≫ hecke k e (.of (I ⊕ J)) =
      (hecke k e I ⊗ₘ hecke k e J) ≫ tensorμ _ _ _ _ ≫
        (ModuleCat.ofHom (LinearMap.mul' k (Z → k)) ⊗ₘ boxtimes k X I J) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun V W => ?_
  refine (boxEquiv k Z _).injective (funext fun p => ?_)
  rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
  refine (boxEquiv_heckeLinear k e _ _ p).trans (Eq.symm ?_)
  refine (congrFun (LinearMap.congr_fun (boxEquiv_mul k (Prod.map ((diagonalPowers X).map
      (FintypeCat.homMk (X := I) (Y := .of (I ⊕ J)) Sum.inl).op) id) (Prod.map
      ((diagonalPowers X).map (FintypeCat.homMk (X := J) (Y := .of (I ⊕ J)) Sum.inr).op) id)
        (μ := (boxtimes k X I J).hom) (fun _ _ => rfl))
          (heckeLinear k e I V ⊗ₜ heckeLinear k e J W)) p).trans ?_
  refine (congrArg₂ (· * ·) (boxEquiv_heckeLinear k e I V _)
    (boxEquiv_heckeLinear k e J W _)).trans ?_
  refine Eq.trans ?_ (congrFun (powSum_inv_tmul k T I J V W) (evalTuple e _ p.1 p.2.1)).symm
  exact congrArg₂ (fun v w => V v * W w)
    (evalTuple_map e (FintypeCat.homMk (X := I) (Y := .of (I ⊕ J)) Sum.inl) p.1 p.2.1)
    (evalTuple_map e (FintypeCat.homMk (X := J) (Y := .of (I ⊕ J)) Sum.inr) p.1 p.2.1)

end ComplementaryLemmas.FunctionSheaves
