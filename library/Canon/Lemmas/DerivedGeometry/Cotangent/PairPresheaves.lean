import Canon.Lemmas.DerivedGeometry.Cotangent.AlgebraPresheaves
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Product-preserving presheaves of sets on pairs of an algebra and a free module

A presheaf of sets on the category of pairs of a polynomial algebra and a free module of finite
rank that takes coproducts to products is the presheaf of points of a commutative algebra `A`
and an `A`-module `M`: it sends the pair of `R` and `R ^ m` to `Hom(R, A) × M ^ m`.

## Main definitions and results

* `DerivedGeometry.PolynomialModuleCat.IsProductive`: the condition on a presheaf.
* `DerivedGeometry.PolynomialModuleCat.exists_iso_points`: such a presheaf is one of points.
-/

universe u

open CategoryTheory Opposite MvPolynomial

namespace DerivedGeometry.PolynomialModuleCat

variable {k : Type u} [CommRing k]

/-- A presheaf of sets on pairs is productive when it takes the pair of no variables and no
basis vectors to a point and coproducts of two pairs to products. -/
structure IsProductive (G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u) : Prop where
  /-- The value at the initial pair is a point. -/
  point : Nonempty (Unique (G.obj (op ⟨⟨0⟩, 0⟩)))
  /-- The value at a coproduct is the product of the values. -/
  sum (P Q : PolynomialModuleCat k) :
    Function.Bijective fun x : G.obj (op (P.sum Q)) =>
      (G.map (inl P Q).op x, G.map (inr P Q).op x)

/-- The pair of a polynomial algebra with the zero module, included in the pair with a free
module. -/
noncomputable def ofZero (P : PolynomialModuleCat k) :
    (⟨P.algebra, 0⟩ : PolynomialModuleCat k) ⟶ P :=
  ⟨AlgHom.id k P.algebra.Ring, 0⟩

/-- The morphism from the free module of rank one over the algebra in no variables that picks a
vector. -/
noncomputable def vec {P : PolynomialModuleCat k} (v : Fin P.rank → P.algebra.Ring) :
    (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) ⟶ P :=
  ⟨aeval fun i : Fin 0 => i.elim0, Matrix.of fun _ => v⟩

/-- A map out of the algebra in no variables is unique. -/
theorem algHom_ext_zero {B : Type u} [CommRing B] [Algebra k B]
    (f g : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] B) : f = g :=
  MvPolynomial.algHom_ext fun i => i.elim0

theorem vec_comp {P Q : PolynomialModuleCat k} (v : Fin P.rank → P.algebra.Ring) (f : P ⟶ Q) :
    vec v ≫ f = vec (Matrix.vecMul (fun i => f.algebraMap (v i)) f.matrix) :=
  hom_ext (algHom_ext_zero _ _) (Matrix.ext fun _ _ => rfl)

theorem eq_vec_row {Q : PolynomialModuleCat k} (f : (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) ⟶ Q) :
    f = vec (f.matrix 0) :=
  hom_ext (algHom_ext_zero _ _) (Matrix.ext fun i j => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl)

theorem vec_single_comp {P Q : PolynomialModuleCat k} (i : Fin P.rank) (f : P ⟶ Q) :
    vec (Pi.single i 1) ≫ f = vec (f.matrix i) := by
  rw [vec_comp]
  congr 1
  funext j
  classical
  simp [Matrix.vecMul, dotProduct, Pi.single_apply, apply_ite f.algebraMap, ite_mul]

theorem ofZero_comp {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
    ofZero P ≫ f = (⟨f.algebraMap, 0⟩ :
      (⟨P.algebra, 0⟩ : PolynomialModuleCat k) ⟶ ⟨Q.algebra, 0⟩) ≫ ofZero Q :=
  hom_ext ((AlgHom.comp_id _).trans (AlgHom.id_comp _).symm) (Matrix.ext fun i => i.elim0)

variable {G : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}

/-- The restriction of a productive presheaf to pairs with zero module is productive. -/
theorem IsProductive.zeroModule (hG : IsProductive G) :
    PolynomialAlgebraCat.IsProductive ((zeroModule k).op ⋙ G) where
  point := hG.point
  sum R S := by
    have hl : (PolynomialModuleCat.zeroModule k).map (R.inl S) =
        inl ⟨R, 0⟩ ⟨S, 0⟩ :=
      hom_ext rfl (Matrix.ext fun i => i.elim0)
    have hr : (PolynomialModuleCat.zeroModule k).map (R.inr S) =
        inr ⟨R, 0⟩ ⟨S, 0⟩ :=
      hom_ext rfl (Matrix.ext fun i => i.elim0)
    change Function.Bijective fun x => (G.map ((PolynomialModuleCat.zeroModule k).map
      (R.inl S)).op x, G.map ((PolynomialModuleCat.zeroModule k).map (R.inr S)).op x)
    rw [hl, hr]
    exact hG.sum ⟨R, 0⟩ ⟨S, 0⟩

/-- A productive presheaf splits into its algebra part and the values at the basis vectors. -/
theorem IsProductive.bijective_split (hG : IsProductive G) (P : PolynomialModuleCat k) :
    Function.Bijective fun x : G.obj (op P) =>
      (G.map (ofZero P).op x, fun i : Fin P.rank => G.map (vec (Pi.single i 1)).op x) := by
  obtain ⟨R, m⟩ := P
  induction m with
  | zero =>
    have e : ofZero (⟨R, 0⟩ : PolynomialModuleCat k) = 𝟙 _ :=
      hom_ext rfl (Matrix.ext fun i => i.elim0)
    rw [e]
    simp only [op_id, Functor.map_id_apply]
    exact ⟨fun x y h => congrArg Prod.fst h,
      fun y => ⟨y.1, Prod.ext rfl (funext fun i => i.elim0)⟩⟩
  | succ m ih =>
    let P : PolynomialModuleCat k := ⟨R, m⟩
    let E : PolynomialModuleCat k := ⟨⟨0⟩, 1⟩
    have hid : (inl P E).algebraMap = AlgHom.id k R.Ring :=
      MvPolynomial.algHom_ext fun i => rename_X _ i
    have h₀ : ofZero P ≫ inl P E = ofZero (P.sum E) :=
      hom_ext (show (inl P E).algebraMap.comp (AlgHom.id k R.Ring) = AlgHom.id k R.Ring by
        rw [hid, AlgHom.comp_id]) (Matrix.ext fun i => i.elim0)
    have h₁ (i : Fin m) : vec (P := P) (Pi.single i 1) ≫ inl P E =
        vec (P := P.sum E) (Pi.single i.castSucc 1) := by
      rw [vec_single_comp]
      congr 1
      funext j
      simp only [inl, Matrix.of_apply, Pi.single_apply]
      rfl
    have h₂ : inr P E = vec (P := P.sum E) (Pi.single (Fin.last m) 1) := by
      rw [eq_vec_row (inr P E)]
      congr 1
      funext j
      simp only [inr, Matrix.of_apply, Pi.single_apply]
      rfl
    have hb := (Equiv.refl (G.obj (op ⟨R, 0⟩)) |>.prodCongr
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (m + 1) => G.obj (op E)))).bijective
    have h := hb.comp ((Equiv.prodAssoc _ _ _).bijective.comp
      ((ih.prodMap Function.bijective_id).comp (hG.sum P E)))
    refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_)) h
    refine Prod.ext ?_ (funext fun i => ?_)
    · change G.map (ofZero P).op (G.map (inl P E).op x) = _
      rw [← Functor.map_comp_apply, ← op_comp, h₀]
      rfl
    · change Fin.snoc (α := fun _ => G.obj (op E))
        (fun i => G.map (vec (Pi.single i 1)).op (G.map (inl P E).op x))
        (G.map (inr P E).op x) i = G.map (vec (P := P.sum E) (Pi.single i 1)).op x
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, h₂]
      · rw [Fin.snoc_castSucc, ← Functor.map_comp_apply, ← op_comp, h₁]

section module

variable {A : Type u} [CommRing A] [Algebra k A] (hG : IsProductive G)
  (θ : (zeroModule k).op ⋙ G ≅ PolynomialAlgebraCat.points A)

/-- The underlying set of the module of a productive presheaf. -/
def Fibre (_ : IsProductive G) (_ : (zeroModule k).op ⋙ G ≅ PolynomialAlgebraCat.points A) :
    Type u :=
  G.obj (op ⟨⟨0⟩, 1⟩)

/-- The value of a productive presheaf at a pair, as points of its algebra and of its module. -/
noncomputable def splitEquiv (P : PolynomialModuleCat k) :
    G.obj (op P) ≃ (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fibre hG θ) :=
  (Equiv.ofBijective _ (hG.bijective_split P)).trans
    ((θ.app (op P.algebra)).toEquiv.prodCongr (Equiv.refl _))

/-- The operation of a vector on the points of a productive presheaf. -/
noncomputable def act {P : PolynomialModuleCat k} (v : Fin P.rank → P.algebra.Ring)
    (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fibre hG θ)) : Fibre hG θ :=
  G.map (vec v).op ((splitEquiv hG θ P).symm x)

theorem act_single {P : PolynomialModuleCat k}
    (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fibre hG θ)) (i : Fin P.rank) :
    act hG θ (Pi.single i 1) x = x.2 i :=
  congrArg (fun y => y.2 i) ((splitEquiv hG θ P).apply_symm_apply x)

theorem splitEquiv_map {P Q : PolynomialModuleCat k} (f : P ⟶ Q) (y : G.obj (op Q)) :
    splitEquiv hG θ P (G.map f.op y) = ((splitEquiv hG θ Q y).1.comp f.algebraMap,
      fun i => act hG θ (f.matrix i) (splitEquiv hG θ Q y)) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change θ.hom.app (op P.algebra) (G.map (ofZero P).op (G.map f.op y)) = _
    rw [← Functor.map_comp_apply, ← op_comp, ofZero_comp, op_comp, Functor.map_comp_apply]
    exact ConcreteCategory.congr_hom
      (θ.hom.naturality (X := op Q.algebra) (Y := op P.algebra) (Quiver.Hom.op f.algebraMap)) _
  · change G.map (vec (Pi.single i 1)).op (G.map f.op y) = _
    rw [← Functor.map_comp_apply, ← op_comp, vec_single_comp]
    exact (congrArg (G.map (vec (f.matrix i)).op) ((splitEquiv hG θ Q).symm_apply_apply y)).symm

theorem act_comp {P Q : PolynomialModuleCat k} (f : P ⟶ Q) (v : Fin P.rank → P.algebra.Ring)
    (x : (Q.algebra.Ring →ₐ[k] A) × (Fin Q.rank → Fibre hG θ)) :
    act hG θ v (x.1.comp f.algebraMap, fun i => act hG θ (f.matrix i) x) =
      act hG θ (Matrix.vecMul (fun i => f.algebraMap (v i)) f.matrix) x := by
  have h := splitEquiv_map hG θ f ((splitEquiv hG θ Q).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [act, ← h, Equiv.symm_apply_apply, ← Functor.map_comp_apply, ← op_comp, vec_comp]
  rfl

noncomputable instance : Add (Fibre hG θ) :=
  ⟨fun a b => act hG θ (P := ⟨⟨0⟩, 2⟩) ![1, 1] (aeval fun i : Fin 0 => i.elim0, ![a, b])⟩

noncomputable instance : Zero (Fibre hG θ) :=
  ⟨act hG θ (P := ⟨⟨0⟩, 0⟩) (fun i => i.elim0)
    (aeval fun i : Fin 0 => i.elim0, fun i => i.elim0)⟩

noncomputable instance : SMul A (Fibre hG θ) :=
  ⟨fun a m => act hG θ (P := ⟨⟨1⟩, 1⟩) (fun _ => X 0) (aeval fun _ : Fin 1 => a, fun _ => m)⟩

section laws

variable {P : PolynomialModuleCat k} (v w : Fin P.rank → P.algebra.Ring)
  (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fibre hG θ))

theorem act_zero : act hG θ (0 : Fin P.rank → P.algebra.Ring) x = 0 := by
  let f : (⟨⟨0⟩, 0⟩ : PolynomialModuleCat k) ⟶ P :=
    ⟨aeval fun i : Fin 0 => i.elim0, 0⟩
  refine Eq.trans ?_ ((act_comp hG θ f (fun i => i.elim0) x).symm.trans
    (congrArg (act hG θ _) (Prod.ext (algHom_ext_zero _ _) (funext fun i => i.elim0))))
  exact congrArg (act hG θ · x) (funext fun j => by simp [Matrix.vecMul, dotProduct])

theorem act_add : act hG θ (v + w) x = act hG θ v x + act hG θ w x := by
  let f : (⟨⟨0⟩, 2⟩ : PolynomialModuleCat k) ⟶ P :=
    ⟨aeval fun i : Fin 0 => i.elim0, Matrix.of ![v, w]⟩
  refine Eq.trans ?_ ((act_comp hG θ f ![1, 1] x).symm.trans
    (congrArg (act hG θ _) (Prod.ext (algHom_ext_zero _ _) (funext fun i => ?_))))
  · congr 1
    funext j
    simp [Matrix.vecMul, dotProduct, f, Fin.sum_univ_two]
  · fin_cases i <;> rfl

theorem act_smul (r : P.algebra.Ring) : act hG θ (r • v) x = x.1 r • act hG θ v x := by
  let f : (⟨⟨1⟩, 1⟩ : PolynomialModuleCat k) ⟶ P :=
    ⟨aeval fun _ : Fin 1 => r, Matrix.of fun _ => v⟩
  refine Eq.trans ?_ ((act_comp hG θ f (fun _ => X 0) x).symm.trans
    (congrArg (act hG θ _) (Prod.ext (MvPolynomial.algHom_ext fun i => ?_) rfl)))
  · congr 1
    funext j
    simp [Matrix.vecMul, dotProduct, f]
  · simp [f]

end laws

/-- A triple of elements of the fibre as the values of three basis vectors. -/
noncomputable def testPoint (m : Fin 3 → Fibre hG θ) (r : Fin 2 → A) :
    (((⟨⟨2⟩, 3⟩ : PolynomialModuleCat k).algebra.Ring →ₐ[k] A) ×
      (Fin 3 → Fibre hG θ)) :=
  (aeval r, m)

noncomputable instance : AddCommMonoid (Fibre hG θ) where
  add_assoc a b c := by
    let x := testPoint hG θ ![a, b, c] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have hb : act hG θ (Pi.single 1 1) x = b := act_single hG θ x _
    have hc : act hG θ (Pi.single 2 1) x = c := act_single hG θ x _
    rw [← ha, ← hb, ← hc, ← act_add, ← act_add, ← act_add, ← act_add, add_assoc]
  zero_add a := by
    let x := testPoint hG θ ![a, a, a] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    rw [← ha, ← act_zero hG θ x, ← act_add, zero_add]
  add_zero a := by
    let x := testPoint hG θ ![a, a, a] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    rw [← ha, ← act_zero hG θ x, ← act_add, add_zero]
  add_comm a b := by
    let x := testPoint hG θ ![a, b, b] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have hb : act hG θ (Pi.single 1 1) x = b := act_single hG θ x _
    rw [← ha, ← hb, ← act_add, ← act_add, add_comm]
  nsmul := nsmulRec

noncomputable instance : Module A (Fibre hG θ) where
  one_smul a := by
    let x := testPoint hG θ ![a, a, a] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have h1 : x.1 1 = 1 := map_one _
    rw [← ha, ← h1, ← act_smul, one_smul]
  mul_smul r s a := by
    let x := testPoint hG θ ![a, a, a] ![r, s]
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have hr : x.1 (X 0) = r := aeval_X ![r, s] 0
    have hs : x.1 (X 1) = s := aeval_X ![r, s] 1
    rw [← ha, ← hr, ← hs, ← map_mul, ← act_smul, ← act_smul, ← act_smul, mul_smul]
  smul_zero r := by
    let x := testPoint hG θ 0 ![r, r]
    have hr : x.1 (X 0) = r := aeval_X ![r, r] 0
    rw [← hr, ← act_zero hG θ x, ← act_smul, smul_zero]
  smul_add r a b := by
    let x := testPoint hG θ ![a, b, b] ![r, r]
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have hb : act hG θ (Pi.single 1 1) x = b := act_single hG θ x _
    have hr : x.1 (X 0) = r := aeval_X ![r, r] 0
    rw [← ha, ← hb, ← hr, ← act_add, ← act_smul, ← act_smul, ← act_smul, ← act_add, smul_add]
  add_smul r s a := by
    let x := testPoint hG θ ![a, a, a] ![r, s]
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have hr : x.1 (X 0) = r := aeval_X ![r, s] 0
    have hs : x.1 (X 1) = s := aeval_X ![r, s] 1
    rw [← ha, ← hr, ← hs, ← map_add, ← act_smul, ← act_smul, ← act_smul, ← act_add, add_smul]
  zero_smul a := by
    let x := testPoint hG θ ![a, a, a] 0
    have ha : act hG θ (Pi.single 0 1) x = a := act_single hG θ x _
    have h0 : x.1 0 = 0 := map_zero _
    rw [← ha, ← h0, ← act_smul, zero_smul, act_zero]

noncomputable instance : AddCommGroup (Fibre hG θ) :=
  Module.addCommMonoidToAddCommGroup A

/-- The operation of a vector is the linear combination with the values of its coordinates. -/
theorem act_eq_sum {P : PolynomialModuleCat k} (v : Fin P.rank → P.algebra.Ring)
    (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → Fibre hG θ)) :
    act hG θ v x = ∑ j, x.1 (v j) • x.2 j := by
  classical
  let T : (Fin P.rank → P.algebra.Ring) →+ Fibre hG θ :=
    { toFun := fun v => act hG θ v x
      map_zero' := act_zero hG θ x
      map_add' := fun v w => act_add hG θ v w x }
  have hT : ∀ j, T (v j • Pi.single j (1 : P.algebra.Ring)) = x.1 (v j) • x.2 j := fun j => by
    change act hG θ _ x = _
    rw [act_smul, act_single]
  have e : (∑ j, v j • Pi.single j (1 : P.algebra.Ring)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change T v = _
  conv_lhs => rw [← e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => hT j

end module

/-- A productive presheaf of sets on pairs is the presheaf of points of a commutative algebra
and a module over it. -/
theorem exists_iso_points (hG : IsProductive G) :
    ∃ (A : CommAlgCat.{u} k) (M : ModuleCat.{u} A), Nonempty (G ≅ points A M) := by
  obtain ⟨A, ⟨θ⟩⟩ := PolynomialAlgebraCat.exists_iso_points hG.zeroModule
  refine ⟨A, ModuleCat.of A (Fibre hG θ),
    ⟨NatIso.ofComponents (fun P => (splitEquiv hG θ P.unop).toIso) fun {P Q} f => ?_⟩⟩
  ext y
  refine (splitEquiv_map hG θ f.unop y).trans ?_
  exact Prod.ext rfl (funext fun i => act_eq_sum hG θ _ _)

end DerivedGeometry.PolynomialModuleCat
