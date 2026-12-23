/-
Hamiltonian actions through homomorphisms, and of products of groups.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentCoaction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Canon.FurtherTheorems.MooreTachikawa.ProductGroup

/-!
# Hamiltonian actions of products of groups

A Hamiltonian action of a product of two groups is obtained from commuting Hamiltonian actions of
the factors on one variety, and from Hamiltonian actions of the factors on two varieties.

## Main definitions

* `FurtherTheorems.MooreTachikawa.pullAction`: the action through a homomorphism.
* `FurtherTheorems.MooreTachikawa.prodAction`: the action of a product on one variety.
* `FurtherTheorems.MooreTachikawa.externalAction`: the action of a product on a product.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv

namespace FurtherTheorems.MooreTachikawa

variable {G H K : ComplexAlgebraicGroup} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}

/-- A homomorphism of groups fixes the unit. -/
@[simp]
theorem pullPoint_one (φ : G.functions →ₐc[ℂ] K.functions) :
    pullPoint φ (1 : WithConv K.Point).ofConv = (1 : WithConv G.Point).ofConv :=
  AlgHom.ext fun f ↦ CoalgHomClass.counit_comp_apply φ f

/-- A homomorphism of groups intertwines the adjoint actions. -/
theorem map_adjoint (φ : G.functions →ₐc[ℂ] K.functions) (k : K.Point) (ξ : K.LieAlg) :
    PointDerivation.map φ (PointDerivation.adjoint k ξ) =
      PointDerivation.adjoint (pullPoint φ k) (PointDerivation.map φ ξ) :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ K.functions ξ)
    (StatementNotions.apply_pointConjugation φ k f).symm

/-- The Hamiltonian action of `K` through a homomorphism `K → G`, given on functions by `φ`, and a
Hamiltonian action of `G`. -/
def pullAction (φ : G.functions →ₐc[ℂ] K.functions) (a : HamiltonianAction P G) :
    HamiltonianAction P K where
  coaction := StatementNotions.corestrict φ.toCoalgHom a.coaction
  coact_one := by
    show φ.toCoalgHom.toLinearMap.lTensor A (a.coaction.coact 1) = 1
    rw [a.coact_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul]
    exact congrArg _ (map_one φ)
  coact_mul x y := by
    show Algebra.TensorProduct.map (AlgHom.id ℂ A) (φ : G.functions →ₐ[ℂ] K.functions)
      (a.coaction.coact (x * y)) = _
    rw [a.coact_mul, map_mul]
    rfl
  act_bracket g x y := by
    rw [StatementNotions.formAction_corestrict]
    exact a.act_bracket (g.comp (φ : G.functions →ₐ[ℂ] K.functions)) x y
  comoment :=
    { toFun ξ := a.comoment (.mk
        (PointDerivation.toForm ℂ K.functions ξ ∘ₗ (φ : G.functions →ₐ[ℂ] K.functions).toLinearMap)
        (PointDerivation.toForm_mul (PointDerivation.map φ ξ)))
      map_add' ξ η := map_add (a.comoment ∘ₗ (PointDerivation.map φ).toLinearMap) ξ η
      map_smul' c ξ := map_smul (a.comoment ∘ₗ (PointDerivation.map φ).toLinearMap) c ξ }
  comoment_lie ξ η := by
    show a.comoment (PointDerivation.map φ ⁅ξ, η⁆) = _
    rw [LieHom.map_lie, a.comoment_lie]
    rfl
  comoment_adjoint g ξ := by
    rw [StatementNotions.formAction_corestrict]
    exact (a.comoment_adjoint (pullPoint φ g) _).trans (congrArg a.comoment (map_adjoint φ g ξ).symm)
  bracket_comoment ξ x := by
    rw [StatementNotions.formAction_corestrict]
    exact a.bracket_comoment (PointDerivation.map φ ξ) x

theorem pullAction_act (φ : G.functions →ₐc[ℂ] K.functions) (a : HamiltonianAction P G)
    (k : K.Point) :
    (pullAction φ a).act k = a.act (pullPoint φ k) :=
  AlgHom.ext fun x ↦ by
    rw [HamiltonianAction.act_apply, HamiltonianAction.act_apply]
    exact LinearMap.congr_fun
      (StatementNotions.formAction_corestrict φ.toCoalgHom a.coaction k.toLinearMap) x

@[simp]
theorem pullAction_comoment (φ : G.functions →ₐc[ℂ] K.functions) (a : HamiltonianAction P G)
    (ξ : K.LieAlg) : (pullAction φ a).comoment ξ = a.comoment (PointDerivation.map φ ξ) :=
  rfl

/-- Two Hamiltonian actions commute: their points do, and each group fixes the moment map of the
other. -/
abbrev CommutingActions (a : HamiltonianAction P G) (b : HamiltonianAction P H) : Prop :=
  (∀ g h x, a.act g (b.act h x) = b.act h (a.act g x)) ∧
    (∀ g η, a.act g (b.comoment η) = b.comoment η) ∧ ∀ h ξ, b.act h (a.comoment ξ) = a.comoment ξ

namespace CommutingActions

variable {a : HamiltonianAction P G} {b : HamiltonianAction P H}

theorem act (hab : CommutingActions a b) (g : G.Point) (h : H.Point) (x : A) :
    a.act g (b.act h x) = b.act h (a.act g x) :=
  hab.1 g h x

theorem act_comoment (hab : CommutingActions a b) (g : G.Point) (η : H.LieAlg) :
    a.act g (b.comoment η) = b.comoment η :=
  hab.2.1 g η

theorem comoment_act (hab : CommutingActions a b) (h : H.Point) (ξ : G.LieAlg) :
    b.act h (a.comoment ξ) = a.comoment ξ :=
  hab.2.2 h ξ

theorem bracket_comoment (hab : CommutingActions a b) (ξ : G.LieAlg) (η : H.LieAlg) :
    P.bracket (a.comoment ξ) (b.comoment η) = 0 := by
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  rw [a.bracket_comoment_eq_infinitesimal]
  exact RightComodule.infinitesimal_of_mem_invariants _
    (HamiltonianAction.isPointDerivation_toForm ξ) (a.mem_invariants fun g ↦ hab.act_comoment g η)

end CommutingActions

/-- The coaction of a product of two groups that act on the same variety. -/
def prodCoact (a : HamiltonianAction P G) (b : HamiltonianAction P H) :
    A →ₐ[ℂ] A ⊗[ℂ] (prodGroup G H).functions :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions H.functions).toAlgHom.comp
    ((Algebra.TensorProduct.map a.coactAlgHom (AlgHom.id ℂ H.functions)).comp b.coactAlgHom)

theorem evalPoint_prodCoact (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (p : (prodGroup G H).Point) (x : A) :
    evalPoint A p (prodCoact a b x) = a.act (pointFst p) (b.act (pointSnd p) x) := by
  let E : A ⊗[ℂ] (G.functions ⊗[ℂ] H.functions) →ₐ[ℂ] A := evalPoint A p
  have key : ∀ u : (A ⊗[ℂ] G.functions) ⊗[ℂ] H.functions,
      E (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions H.functions u) =
        evalPoint A (pointFst p) (evalPoint (A ⊗[ℂ] G.functions) (pointSnd p) u) := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u f =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul x f' =>
        simp only [Algebra.TensorProduct.assoc_tmul, evalPoint_tmul, map_smul, smul_smul]
        rw [← fst_mul_snd]
        refine (evalPoint_tmul p x (fst G H f' * snd G H f)).trans ?_
        rw [map_mul, mul_comm]
        rfl
  refine (key _).trans ?_
  refine (congrArg (evalPoint A (pointFst p))
    (evalPoint_map (pointSnd p) a.coactAlgHom (AlgHom.id ℂ _) (b.coactAlgHom x))).trans ?_
  exact (congrArg (fun y ↦ evalPoint A (pointFst p) (a.coactAlgHom y))
    (b.evalPoint_coact (pointSnd p) x)).trans (a.evalPoint_coact (pointFst p) _)

theorem lTensor_toForm_prodCoact (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (ζ : (prodGroup G H).LieAlg) (x : A) :
    TensorProduct.rid ℂ A
        ((PointDerivation.toForm ℂ (prodGroup G H).functions ζ).lTensor A (prodCoact a b x)) =
      a.coaction.formAction
          (PointDerivation.toForm ℂ G.functions (PointDerivation.map (fst G H) ζ)) x +
        b.coaction.formAction
          (PointDerivation.toForm ℂ H.functions (PointDerivation.map (snd G H) ζ)) x := by
  let D : G.functions ⊗[ℂ] H.functions →ₗ[ℂ] ℂ :=
    PointDerivation.toForm ℂ (prodGroup G H).functions ζ
  set D₁ := PointDerivation.toForm ℂ G.functions (PointDerivation.map (fst G H) ζ)
  set D₂ := PointDerivation.toForm ℂ H.functions (PointDerivation.map (snd G H) ζ)
  have aux : ∀ (w : A ⊗[ℂ] G.functions) (f : H.functions), TensorProduct.rid ℂ A
      (D.lTensor A (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions H.functions (w ⊗ₜ f))) =
      Coalgebra.counit (R := ℂ) f • TensorProduct.rid ℂ A (D₁.lTensor A w) +
        D₂ f • evalPoint A unitPoint w := fun w f ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw =>
      simp only [add_tmul, map_add, hv, hw, smul_add]
      abel
    | tmul y f' =>
      simp only [Algebra.TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        evalPoint_tmul, smul_smul, ← add_smul]
      rw [← fst_mul_snd]
      refine congrArg (· • y) ((toForm_fst_mul_snd ζ f' f).trans ?_)
      rw [add_comm, mul_comm, mul_comm (Coalgebra.counit f')]
      rfl
  have key : ∀ u : A ⊗[ℂ] H.functions, TensorProduct.rid ℂ A (D.lTensor A
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions H.functions
        (Algebra.TensorProduct.map a.coactAlgHom (AlgHom.id ℂ H.functions) u))) =
      a.coaction.formAction D₁ (evalPoint A unitPoint u) + TensorProduct.rid ℂ A (D₂.lTensor A u) :=
    fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        abel
      | tmul x f =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, aux, evalPoint_tmul, map_smul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
        congr 2
        exact (a.evalPoint_coact unitPoint x).trans (a.act_unitPoint x)
  refine (key (b.coactAlgHom x)).trans ?_
  rw [show evalPoint A unitPoint (b.coactAlgHom x) = x from
    (b.evalPoint_coact unitPoint x).trans (b.act_unitPoint x)]
  rfl

/-- The Hamiltonian action of a product of two groups with commuting Hamiltonian actions: the second
group acts first, and the moment maps are added. -/
def prodAction (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (hab : CommutingActions a b) : HamiltonianAction P (prodGroup G H) :=
  have := smooth_of_finiteType_of_charZero ℂ (prodGroup G H).functions
  have hact : ∀ (p : (prodGroup G H).Point) x, TensorProduct.rid ℂ A
      (p.toLinearMap.lTensor A (prodCoact a b x)) = a.act (pointFst p) (b.act (pointSnd p) x) :=
    fun p x ↦ by rw [← evalPoint_prodCoact, evalPoint_apply]
  { coaction := RightComodule.ofAlgHom (prodCoact a b)
      (RightComodule.coassoc_of_forall_point fun p q x ↦ by
        rw [hact, hact, hact, ← hab.act, a.act_act, b.act_act]
        exact congrArg₂ (fun g h ↦ a.act g (b.act h x))
          (AlgHom.convMul_comp_bialgHom_distrib _ _ (fst G H)).symm
          (AlgHom.convMul_comp_bialgHom_distrib _ _ (snd G H)).symm)
      (LinearMap.ext fun x ↦ (hact unitPoint x).trans (by
        rw [show pointFst unitPoint = unitPoint from pullPoint_one (fst G H),
          show pointSnd unitPoint = unitPoint from pullPoint_one (snd G H),
          b.act_unitPoint, a.act_unitPoint]
        rfl))
    coact_one := map_one (prodCoact a b)
    coact_mul := map_mul (prodCoact a b)
    act_bracket := fun p x y ↦ (hact p _).trans (by
      rw [b.act_bracket_apply, a.act_bracket_apply, ← hact, ← hact]
      rfl)
    comoment := (pullAction (fst G H) a).comoment + (pullAction (snd G H) b).comoment
    comoment_lie := fun ζ ζ' ↦ by
      have h : ∀ ξ η, P.bracket (b.comoment η) (a.comoment ξ) = 0 := fun ξ η ↦ by
        rw [P.bracket_skew_and_leibniz.1, hab.bracket_comoment, neg_zero]
      simp only [LinearMap.add_apply, pullAction_comoment, LieHom.map_lie, map_add, a.comoment_lie,
        b.comoment_lie, hab.bracket_comoment, h, add_zero, zero_add]
    comoment_adjoint := fun p ζ ↦ (hact p _).trans (by
      simp only [LinearMap.add_apply, pullAction_comoment, map_add, hab.comoment_act,
        a.act_comoment_adjoint, b.act_comoment_adjoint, hab.act_comoment, map_adjoint])
    bracket_comoment := fun ζ x ↦ by
      rw [LinearMap.add_apply, map_add, LinearMap.add_apply]
      exact (congrArg₂ (· + ·) (a.bracket_comoment _ x) (b.bracket_comoment _ x)).trans
        (lTensor_toForm_prodCoact a b ζ x).symm }

theorem prodAction_act (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (hab : CommutingActions a b) (p : (prodGroup G H).Point) (x : A) :
    (prodAction a b hab).act p x = a.act (pointFst p) (b.act (pointSnd p) x) :=
  ((prodAction a b hab).evalPoint_coact p x).symm.trans (evalPoint_prodCoact a b p x)

theorem prodAction_comoment (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (hab : CommutingActions a b) (ζ : (prodGroup G H).LieAlg) :
    (prodAction a b hab).comoment ζ = a.comoment (PointDerivation.map (fst G H) ζ) +
      b.comoment (PointDerivation.map (snd G H) ζ) :=
  rfl

/-- Actions on the two factors of a product commute. -/
theorem commutingActions_extend (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    CommutingActions (a.extendLeft Q) (b.extendRight P) :=
  ⟨fun g h x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [HamiltonianAction.act_extendLeft, HamiltonianAction.act_extendRight],
    fun g η ↦ (HamiltonianAction.act_extendLeft a g 1 _).trans (by rw [map_one]; rfl),
    fun h ξ ↦ (HamiltonianAction.act_extendRight b h _ 1).trans (by rw [map_one]; rfl)⟩

/-- The coaction of a product of two groups that act on different varieties. -/
def externalCoact (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    A ⊗[ℂ] B →ₐ[ℂ] (A ⊗[ℂ] B) ⊗[ℂ] (prodGroup G H).functions :=
  (Algebra.TensorProduct.tensorTensorTensorComm ℂ ℂ ℂ ℂ A G.functions B H.functions).toAlgHom.comp
    (Algebra.TensorProduct.map a.coactAlgHom b.coactAlgHom)

theorem evalPoint_externalCoact (a : HamiltonianAction P G) (b : HamiltonianAction Q H)
    (p : (prodGroup G H).Point) (x : A ⊗[ℂ] B) :
    evalPoint (A ⊗[ℂ] B) p (externalCoact a b x) =
      Algebra.TensorProduct.map (a.act (pointFst p)) (b.act (pointSnd p)) x := by
  let E : (A ⊗[ℂ] B) ⊗[ℂ] (G.functions ⊗[ℂ] H.functions) →ₐ[ℂ] A ⊗[ℂ] B := evalPoint _ p
  have key : ∀ (u : A ⊗[ℂ] G.functions) (v : B ⊗[ℂ] H.functions),
      E (Algebra.TensorProduct.tensorTensorTensorComm ℂ ℂ ℂ ℂ A G.functions B H.functions
        (u ⊗ₜ v)) = evalPoint A (pointFst p) u ⊗ₜ evalPoint B (pointSnd p) v := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu']
    | tmul x f =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
      | tmul y f' =>
        rw [Algebra.TensorProduct.tensorTensorTensorComm_tmul, evalPoint_tmul, evalPoint_tmul,
          ← fst_mul_snd, smul_tmul_smul]
        refine (evalPoint_tmul p _ (fst G H f * snd G H f')).trans ?_
        rw [map_mul]
        rfl
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    refine (key (a.coactAlgHom x) (b.coactAlgHom y)).trans ?_
    rw [Algebra.TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ ·) (a.evalPoint_coact _ x) (b.evalPoint_coact _ y)

theorem externalCoact_eq (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    externalCoact a b = prodCoact (a.extendLeft Q) (b.extendRight P) := by
  have := smooth_of_finiteType_of_charZero ℂ (prodGroup G H).functions
  refine Algebra.TensorProduct.ext' fun x y ↦ evalPoint_ext fun p ↦ ?_
  rw [evalPoint_externalCoact, evalPoint_prodCoact, HamiltonianAction.act_extendRight,
    HamiltonianAction.act_extendLeft, Algebra.TensorProduct.map_tmul]

/-- The moment map of a product of two groups that act on different varieties. -/
def externalComoment (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    (prodGroup G H).LieAlg →ₗ[ℂ] A ⊗[ℂ] B :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap ∘ₗ
      (pullAction (fst G H) a).comoment +
    (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap ∘ₗ
      (pullAction (snd G H) b).comoment

theorem exists_externalAction (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    ∃ c : HamiltonianAction (P.tensorProduct Q) (prodGroup G H),
      c.coaction.coact = (externalCoact a b).toLinearMap ∧ c.comoment = externalComoment a b :=
  ⟨prodAction _ _ (commutingActions_extend a b), by rw [externalCoact_eq]; rfl, rfl⟩

/-- The Hamiltonian action of a product of groups on a product of varieties, each group acting on
its own factor. -/
def externalAction (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    HamiltonianAction (P.tensorProduct Q) (prodGroup G H) where
  coaction :=
    { coact := (externalCoact a b).toLinearMap
      coassoc := by
        obtain ⟨c, h, -⟩ := exists_externalAction a b
        exact h ▸ c.coaction.coassoc
      coact_counit := by
        obtain ⟨c, h, -⟩ := exists_externalAction a b
        exact h ▸ c.coaction.coact_counit }
  coact_one := map_one (externalCoact a b)
  coact_mul := map_mul (externalCoact a b)
  act_bracket p x y := by
    obtain ⟨c, h, -⟩ := exists_externalAction a b
    simpa only [RightComodule.formAction_apply, h] using c.act_bracket p x y
  comoment := externalComoment a b
  comoment_lie ζ ζ' := by
    obtain ⟨c, -, h⟩ := exists_externalAction a b
    exact h ▸ c.comoment_lie ζ ζ'
  comoment_adjoint p ζ := by
    obtain ⟨c, h, h'⟩ := exists_externalAction a b
    simpa only [RightComodule.formAction_apply, h, h'] using c.comoment_adjoint p ζ
  bracket_comoment ζ x := by
    obtain ⟨c, h, h'⟩ := exists_externalAction a b
    simpa only [RightComodule.formAction_apply, h, h'] using c.bracket_comoment ζ x

theorem externalAction_act (a : HamiltonianAction P G) (b : HamiltonianAction Q H)
    (p : (prodGroup G H).Point) : (externalAction a b).act p =
      Algebra.TensorProduct.map (a.act (pointFst p)) (b.act (pointSnd p)) :=
  AlgHom.ext fun x ↦ ((externalAction a b).evalPoint_coact p x).symm.trans
    (evalPoint_externalCoact a b p x)

theorem externalAction_comoment (a : HamiltonianAction P G) (b : HamiltonianAction Q H)
    (ζ : (prodGroup G H).LieAlg) :
    (externalAction a b).comoment ζ = a.comoment (PointDerivation.map (fst G H) ζ) ⊗ₜ 1 +
      1 ⊗ₜ b.comoment (PointDerivation.map (snd G H) ζ) :=
  rfl

end FurtherTheorems.MooreTachikawa
