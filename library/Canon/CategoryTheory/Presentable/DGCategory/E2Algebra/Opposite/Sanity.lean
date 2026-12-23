import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

universe w v u

open CategoryTheory MonoidalCategory Limits Quiver CochainComplex.HomComplex
  GradedLinearQuiver

namespace CategoryTheory

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k} {A : AInfinityCategory Q}

/-- In arity one `A^opp` has the operation of `A`, without sign: `μ¹_{opp}(b) = μ¹_A(b)`.
Catalogue: rt-def-infinity-module. -/
theorem AInfinityModule.opp_μ_single (M : AInfinityModule A) {X Y : Q.Obj}
    (e : @Quiver.Hom Q.Obj _ Y X) :
    M.opp.μ (@Path.cons Q.op.Obj _ X X Y Path.nil e) = A.μ (Path.nil.cons e) := by
  rw [M.isOpposite]
  have h : revKoszul (Q := Q.op) (@Path.cons Q.op.Obj _ X X Y Path.nil e) +
      ((@Path.cons Q.op.Obj _ X X Y Path.nil e).length : ℤ) - 1 = 0 := by
    change 0 + ((0 : ℤ) - ((0 : ℕ) : ℤ)) * (e.1 - 1) + ((0 + 1 : ℕ) : ℤ) - 1 = 0
    push_cast
    ring
  rw [h]
  simp only [Int.negOnePow_zero, Units.val_one, revPath, Path.comp_nil, one_smul]
  rfl

/-- In arity two, `μ²_{opp}(b₁, b₂) = -(-1)^{(|b₁| - 1)(|b₂| - 1)} μ²_A(b₂, b₁)` (Seidel (1k); for a
dg algebra this is the opposite product `a · b = (-1)^{|a||b|} ba`).
Catalogue: rt-def-infinity-module. -/
theorem AInfinityModule.opp_μ_pair (M : AInfinityModule A) {X Y Z : Q.Obj}
    (e₁ : @Quiver.Hom Q.Obj _ Y X) (e₂ : @Quiver.Hom Q.Obj _ Z Y) :
    M.opp.μ (@Path.cons Q.op.Obj _ X Y Z (@Path.cons Q.op.Obj _ X X Y Path.nil e₁) e₂) =
      (-(((e₁.1 - 1) * (e₂.1 - 1)).negOnePow : ℤ)) • A.μ ((Path.nil.cons e₂).cons e₁) := by
  rw [M.isOpposite]
  have h : revKoszul (Q := Q.op)
        (@Path.cons Q.op.Obj _ X Y Z (@Path.cons Q.op.Obj _ X X Y Path.nil e₁) e₂) +
      ((@Path.cons Q.op.Obj _ X Y Z (@Path.cons Q.op.Obj _ X X Y Path.nil e₁) e₂).length : ℤ) - 1 =
        (e₁.1 - 1) * (e₂.1 - 1) + 1 := by
    change 0 + ((0 : ℤ) - ((0 : ℕ) : ℤ)) * (e₁.1 - 1) +
        ((0 + e₁.1) - ((0 + 1 : ℕ) : ℤ)) * (e₂.1 - 1) + ((0 + 1 + 1 : ℕ) : ℤ) - 1 = _
    push_cast
    ring
  rw [h, Int.negOnePow_succ]
  simp only [Units.val_neg, revPath, Path.comp_nil, Path.comp_cons, neg_smul]
  rfl

/-- The operations of `Ch` satisfy the `d = 2` A∞-relation (Seidel's signs on the Leibniz rule):
`μ¹μ²(a₂, a₁) + μ²(a₂, μ¹a₁) + (-1)^{|a₁| - 1} μ²(μ¹a₂, a₁) = 0`.
Catalogue: rt-def-infinity-module. -/
theorem chainMu_relation_two {X Y Z : CochainComplex (ModuleCat.{v} k) ℤ} {n₁ n₂ : ℤ}
    (c₁ : Cochain X Y n₁) (c₂ : Cochain Y Z n₂) :
    chainMu1 (chainMu2 c₁ c₂ rfl) (n₁ + n₂ + 1) +
        chainMu2 (chainMu1 c₁ (n₁ + 1)) c₂ (by ring) +
      (n₁ - 1).negOnePow • chainMu2 c₁ (chainMu1 c₂ (n₂ + 1)) (by ring) = 0 := by
  simp only [chainMu1, chainMu2, δ_units_smul, Cochain.units_smul_comp, Cochain.comp_units_smul]
  rw [δ_comp c₁ c₂ rfl (n₁ + 1) (n₂ + 1) (n₁ + n₂ + 1) rfl rfl rfl]
  obtain ⟨a, rfl | rfl⟩ := Int.even_or_odd' n₁ <;> obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n₂ <;>
    simp only [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_two_mul, Int.negOnePow_one,
      mul_one, mul_neg, one_smul, smul_add, smul_neg, Units.neg_smul, neg_neg,
      add_neg_cancel_right, add_sub_cancel_right, add_neg_cancel, neg_add_cancel]

/-- In degree `0`, `μ¹` of `Ch` is the differential of the Hom complex, without sign.
Catalogue: rt-def-infinity-module. -/
theorem chainMu1_zero {X Y : CochainComplex (ModuleCat.{v} k) ℤ} (c : Cochain X Y 0) :
    chainMu1 c 1 = δ 0 1 c := by
  simp only [chainMu1, Int.negOnePow_zero, one_smul]

namespace AInfinityModule

/-- Over the zero ring every morphism of `Ch` vanishes.
Catalogue: rt-def-infinity-module. -/
theorem punit_chainHom_eq {X Y : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ}
    (x y : (chainComplexes.{0, 0} PUnit.{1}).Hom X Y) : x = y := by
  have : ∀ (M : ModuleCat.{0} PUnit.{1}), Subsingleton M := fun M => Module.subsingleton PUnit M
  refine DirectSum.ext fun n => ?_
  apply ULift.ext
  ext p q hpq m
  exact Subsingleton.elim _ _

/-- The graded quiver over the zero ring with no objects.
Catalogue: rt-def-infinity-module. -/
def emptyQuiver : GradedLinearQuiver.{0, 0} PUnit.{1} where
  Obj := Empty
  Hom X _ := X.elim
  addCommGroup X := X.elim
  module X := X.elim
  homDeg X := X.elim
  isInternal X := X.elim

/-- The A∞-structure on `emptyQuiver`.
Catalogue: rt-def-infinity-module. -/
def emptyA : AInfinityCategory emptyQuiver where
  μ {X} := X.elim
  μ_mem {X} := X.elim
  μ_nil X := X.elim
  μ_add {X} := X.elim
  μ_smul {X} := X.elim
  relation {X} := X.elim

/-- The A∞-structure on `emptyQuiver.op`.
Catalogue: rt-def-infinity-module. -/
def emptyOpp : AInfinityCategory emptyQuiver.op where
  μ {X} := X.elim
  μ_mem {X} := X.elim
  μ_nil X := X.elim
  μ_add {X} := X.elim
  μ_smul {X} := X.elim
  relation {X} := X.elim

/-- `Ch` over the zero ring: `μ = 0`, which is `chainMu1`, `chainMu2` there since every
morphism vanishes.
Catalogue: rt-def-infinity-module. -/
def punitCh : AInfinityCategory (chainComplexes.{0, 0} PUnit.{1}) where
  μ _ := 0
  μ_mem _ := zero_mem _
  μ_nil _ := rfl
  μ_add _ _ _ _ := punit_chainHom_eq _ _
  μ_smul _ _ _ _ := punit_chainHom_eq _ _
  relation _ := punit_chainHom_eq _ _

/-- The degenerate A∞-module: the empty A∞-category over the zero ring, with the empty functor to
`Ch`. It shows the fields are jointly satisfiable, nothing more.
Catalogue: rt-def-infinity-module. -/
def degenerate : AInfinityModule.{0, 0, 0} emptyA where
  opp := emptyOpp
  isOpposite {X} := X.elim
  ch := punitCh
  isChainComplexes :=
    ⟨fun _ => punit_chainHom_eq _ _, fun _ _ => punit_chainHom_eq _ _, fun _ _ => rfl⟩
  functor :=
    { obj := fun X => X.elim
      map := @fun X => X.elim
      map_mem := @fun X => X.elim
      map_nil := fun X => X.elim
      map_add := @fun X => X.elim
      map_smul := @fun X => X.elim
      relation := @fun X => X.elim }

/-- An A∞-operation vanishes on a tuple with a zero entry.
Catalogue: rt-def-infinity-module. -/
theorem _root_.CategoryTheory.AInfinityCategory.μ_zero_entry
    {R : GradedLinearQuiver.{w, u} k} (C : AInfinityCategory R) {X Y Z W : R.Obj} {n : ℤ}
    (p : Path X Y) (f : R.homDeg Y Z n) (hf : (f : R.Hom Y Z) = 0) (s : Path Z W) :
    C.μ ((p.cons ⟨n, f⟩).comp s) = 0 := by
  obtain rfl : f = 0 := Subtype.ext hf
  have h := C.μ_smul (n := n) p 0 0 s
  simp only [zero_smul] at h
  exact h

/-- A pre-module homomorphism vanishes on a tuple with a zero entry.
Catalogue: rt-def-infinity-module. -/
theorem preModuleHom_zero_entry {M N : AInfinityModule.{w, v} A} {g : ℤ}
    (T : preModuleHom M N g) {X Y Z W : Q.op.Obj} {n : ℤ} (p : Path X Y)
    (f : Q.op.homDeg Y Z n) (hf : (f : Q.op.Hom Y Z) = 0) (s : Path Z W) :
    T.1 X W ((p.cons ⟨n, f⟩).comp s) = 0 := by
  obtain rfl : f = 0 := Subtype.ext hf
  have h := T.2.2.2 (n := n) p 0 0 s
  simp only [zero_smul] at h
  exact h

/-- On the empty tuple, `μ¹` of `mod(A)` is `μ¹_Ch` of `T⁰` (`t¹` in module notation): the
differential of a module map's first component.
Catalogue: rt-def-infinity-module. -/
theorem preMu1_nil {M N : AInfinityModule.{w, v} A} {g : ℤ} (T : preModuleHom M N g)
    (X : Q.op.Obj) :
    preMu1 T X X Path.nil = N.ch.μ (Path.nil.cons (preModuleArrow T Path.nil)) := by
  have h₁ : N.ch.μ ((Path.nil.cons (preModuleArrow T Path.nil)).cons (N.mapArrow Path.nil)) = 0 :=
    N.ch.μ_zero_entry (Path.nil.cons (preModuleArrow T Path.nil)) ⟨_, N.functor.map_mem Path.nil⟩
      (N.functor.map_nil X) Path.nil
  have h₂ : N.ch.μ ((Path.nil.cons (M.mapArrow Path.nil)).cons (preModuleArrow T Path.nil)) = 0 :=
    N.ch.μ_zero_entry Path.nil ⟨_, M.functor.map_mem Path.nil⟩ (M.functor.map_nil X)
      (Path.nil.cons (preModuleArrow T Path.nil))
  have h₃ : insertionSum (fun q => ⟨_, M.opp.μ q, M.opp.μ_mem q⟩) (T.1 X X) Path.nil = 0 := by
    simp only [insertionSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [preModuleHom_zero_entry T Path.nil ⟨_, M.opp.μ_mem Path.nil⟩ (M.opp.μ_nil X) Path.nil,
      smul_zero]
  simp only [preMu1, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h₁, h₂, h₃, smul_zero]

/-- On one entry `b`, `μ¹` of `mod(A)` is `μ¹_Ch(T(b)) + μ²_Ch(F_N(b), T⁰)
+ (-1)^{(|T| - 1)(|b| - 1)} μ²_Ch(T⁰, F_M(b)) + (-1)^{|T|} T(μ¹_{A^opp} b)` (Seidel's signs).
Catalogue: rt-def-infinity-module. -/
theorem preMu1_single {M N : AInfinityModule.{w, v} A} {g : ℤ} (T : preModuleHom M N g)
    {X Y : Q.op.Obj} (b : X ⟶ Y) :
    preMu1 T X Y (Path.nil.cons b) =
      N.ch.μ (Path.nil.cons (preModuleArrow T (Path.nil.cons b))) +
        N.ch.μ ((Path.nil.cons (preModuleArrow T Path.nil)).cons (N.mapArrow (Path.nil.cons b))) +
        (((g - 1) * (b.1 - 1)).negOnePow : ℤ) •
          N.ch.μ ((Path.nil.cons (M.mapArrow (Path.nil.cons b))).cons (preModuleArrow T Path.nil)) +
        (g.negOnePow : ℤ) •
          T.1 X Y (Path.nil.cons
            ⟨_, M.opp.μ (Path.nil.cons b), M.opp.μ_mem (Path.nil.cons b)⟩) := by
  have h₁ : N.ch.μ ((Path.nil.cons (preModuleArrow T (Path.nil.cons b))).cons
      (N.mapArrow Path.nil)) = 0 :=
    N.ch.μ_zero_entry (Path.nil.cons (preModuleArrow T (Path.nil.cons b)))
      ⟨_, N.functor.map_mem Path.nil⟩ (N.functor.map_nil Y) Path.nil
  have h₂ : N.ch.μ ((Path.nil.cons (M.mapArrow Path.nil)).cons
      (preModuleArrow T (Path.nil.cons b))) = 0 :=
    N.ch.μ_zero_entry Path.nil ⟨_, M.functor.map_mem Path.nil⟩ (M.functor.map_nil X)
      (Path.nil.cons (preModuleArrow T (Path.nil.cons b)))
  have h₃ := preModuleHom_zero_entry T Path.nil ⟨_, M.opp.μ_mem Path.nil⟩ (M.opp.μ_nil X)
    (Path.nil.cons b)
  have h₄ := preModuleHom_zero_entry T (Path.nil.cons b) ⟨_, M.opp.μ_mem Path.nil⟩
    (M.opp.μ_nil Y) Path.nil
  simp only [preMu1, insertionSum, splits, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.cons_append, List.nil_append, add_zero]
  rw [h₁, h₂, h₃, h₄]
  simp only [smul_zero, add_zero, zero_add, pathDeg, Path.length_nil, Path.length_cons,
    Nat.cast_zero, sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- On the empty tuple, the composition of `mod(A)` is `μ²_Ch` of the `T⁰`, without sign.
Catalogue: rt-def-infinity-module. -/
theorem preMu2_nil {M₀ M₁ M₂ : AInfinityModule.{w, v} A} {g₁ g₂ : ℤ}
    (T₁ : preModuleHom M₀ M₁ g₁) (T₂ : preModuleHom M₁ M₂ g₂) (X : Q.op.Obj) :
    preMu2 T₁ T₂ X X Path.nil =
      M₂.ch.μ ((Path.nil.cons (preModuleArrow T₁ Path.nil)).cons (preModuleArrow T₂ Path.nil)) := by
  simp only [preMu2, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pathDeg, Path.length_nil, Nat.cast_zero, sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- On one entry `b`, the composition of `mod(A)` is
`μ²_Ch(T₂(b), T₁⁰) + (-1)^{(|T₂| - 1)(|b| - 1)} μ²_Ch(T₂⁰, T₁(b))` (Seidel's signs).
Catalogue: rt-def-infinity-module. -/
theorem preMu2_single {M₀ M₁ M₂ : AInfinityModule.{w, v} A} {g₁ g₂ : ℤ}
    (T₁ : preModuleHom M₀ M₁ g₁) (T₂ : preModuleHom M₁ M₂ g₂) {X Y : Q.op.Obj} (b : X ⟶ Y) :
    preMu2 T₁ T₂ X Y (Path.nil.cons b) =
      M₂.ch.μ ((Path.nil.cons (preModuleArrow T₁ Path.nil)).cons
          (preModuleArrow T₂ (Path.nil.cons b))) +
        (((g₂ - 1) * (b.1 - 1)).negOnePow : ℤ) •
          M₂.ch.μ ((Path.nil.cons (preModuleArrow T₁ (Path.nil.cons b))).cons
            (preModuleArrow T₂ Path.nil)) := by
  simp only [preMu2, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.nil_append, List.cons_append, pathDeg, Path.length_nil, Path.length_cons, Nat.cast_zero,
    sub_zero, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, zero_add, Nat.cast_one]

end AInfinityModule

end CategoryTheory

namespace SSet

variable {C : SSet.{u}} {μ : MonoidalData C} {σ : μ.SymmetricData} {A : μ.E2Algebra σ}

/-- The monoidal structure of `A^{int-op}-mod` is induction along the exterior multiplication:
`A ⊗ A → A ⊗_A A ≃ A` is `exteriorMul`.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
theorem MonoidalData.E2Algebra.ModMonoidal.exteriorMul_indUnit
    (M : MonoidalData.E2Algebra.ModMonoidal.{w} A) :
    ∃ e : Edge (M.monoidal.tensor.app _ (M.point, M.point)) M.point, Nonempty e.InvStruct ∧
      IsComposite (M.indUnit M.point M.point).edge (M.forget.app _ e.edge) A.exteriorMul.edge :=
  M.indUnit_point

/-- The interior multiplication of `A_O` is composition in `End(1_O)`.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
theorem MonoidalDGCat.UnitEndAlgebra.interiorMul_edge {O : MonoidalDGCat.{w} C μ}
    (U : O.UnitEndAlgebra σ) : U.alg.interiorMul.edge = U.endo.alg.mul.edge := by
  change U.alg.int.mul.edge = _
  rw [U.int_eq]

/-- A left action of `A` is an action of `A-mod`, the modules for the interior multiplication.
Catalogue: rt-def-interior-exterior-multiplication-e2-algebra. -/
theorem MonoidalData.E2Algebra.LeftAction.exists_mod {D : DGCat.{w} C μ} (a : A.LeftAction D) :
    ∃ M : A.Mod, M = a.mod.toModuleCategory :=
  ⟨_, rfl⟩

/-- `A^{ext-op}` reverses the exterior multiplication and keeps the interior one.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
theorem MonoidalData.E2Algebra.extOp_mul :
    A.extOp.exteriorMul.edge = A.ext.mulOp.edge ∧ A.extOp.interiorMul.edge = A.interiorMul.edge :=
  ⟨rfl, rfl⟩

/-- A right action of `A` is a left action of `A^{op}`.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
theorem MonoidalData.E2Algebra.rightAction_eq_op {D : DGCat.{w} C μ} :
    A.RightAction D = A.op.LeftAction D :=
  rfl

/-- Reversing the interior and the exterior multiplication commute.
Catalogue: rt-def-opposite-e2-algebras-int-op-ext-op-op. -/
theorem MonoidalData.E2Algebra.intOp_extOp : A.intOp.extOp = A.extOp.intOp :=
  rfl

end SSet

namespace CategoryTheory.Functor

variable {O O' V : Type*} [Category O] [Category O'] [Category V] [MonoidalCategory O]
  [MonoidalCategory O'] [MonoidalCategory V] (F : O ⥤ O') [F.OplaxMonoidal]

/-- The tensor-product functor of comma categories lies over `⊗ : O × O → O`.
Catalogue: rt-not-explicit-structure-map-operadic-left-kan-extension. -/
theorem costructuredArrowTensor_comp_proj (o₁ o₂ : O') :
    costructuredArrowTensor F o₁ o₂ ⋙ CostructuredArrow.proj F (o₁ ⊗ o₂) =
      (CostructuredArrow.proj F o₁).prod (CostructuredArrow.proj F o₂) ⋙ tensor O :=
  rfl

variable (Φ : O ⥤ V) [Φ.LaxMonoidal] [F.HasPointwiseLeftKanExtension Φ]
  [∀ (o : O') (a : V), PreservesColimit (CostructuredArrow.proj F o ⋙ Φ) (tensorLeft a)]
  [∀ (o : O') (a : V), PreservesColimit (CostructuredArrow.proj F o ⋙ Φ) (tensorRight a)]

/-- On the summand `Φ o₁ ⊗ Φ o₂`, the structure map is `μ_Φ` followed by the insertion at
`(o₁ ⊗ o₂, F(o₁ ⊗ o₂) → F o₁ ⊗ F o₂ → o₁' ⊗ o₂')`.
Catalogue: rt-not-explicit-structure-map-operadic-left-kan-extension. -/
theorem ι_tensor_lkeTensorMap {o₁ o₂ : O'} (i : CostructuredArrow F o₁)
    (j : CostructuredArrow F o₂) :
    (colimit.ι (CostructuredArrow.proj F o₁ ⋙ Φ) i ⊗ₘ
        colimit.ι (CostructuredArrow.proj F o₂ ⋙ Φ) j) ≫
        lkeTensorMap F Φ o₁ o₂ =
      LaxMonoidal.μ Φ i.left j.left ≫ colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
        ((costructuredArrowTensor F o₁ o₂).obj (i, j)) := by
  have h₁ : colimit.ι (CostructuredArrow.proj F o₁ ⋙ Φ) i ▷
        colimit (CostructuredArrow.proj F o₂ ⋙ Φ) ≫ lkeTensorMap F Φ o₁ o₂ =
      lkeTensorMapAux F Φ o₁ o₂ i :=
    (isColimitOfPreserves (tensorRight ((F.pointwiseLeftKanExtension Φ).obj o₂))
      (colimit.isColimit (CostructuredArrow.proj F o₁ ⋙ Φ))).fac _ i
  have h₂ : Φ.obj i.left ◁ colimit.ι (CostructuredArrow.proj F o₂ ⋙ Φ) j ≫
      lkeTensorMapAux F Φ o₁ o₂ i = LaxMonoidal.μ Φ i.left j.left ≫
        colimit.ι (CostructuredArrow.proj F (o₁ ⊗ o₂) ⋙ Φ)
          ((costructuredArrowTensor F o₁ o₂).obj (i, j)) :=
    (isColimitOfPreserves (tensorLeft (Φ.obj i.left))
      (colimit.isColimit (CostructuredArrow.proj F o₂ ⋙ Φ))).fac _ j
  refine Eq.trans (b := Φ.obj i.left ◁ colimit.ι (CostructuredArrow.proj F o₂ ⋙ Φ) j ≫
      (colimit.ι (CostructuredArrow.proj F o₁ ⋙ Φ) i ▷ colimit (CostructuredArrow.proj F o₂ ⋙ Φ) ≫
        lkeTensorMap F Φ o₁ o₂)) ?_ ?_
  · rw [tensorHom_def']
    exact Category.assoc _ _ _
  · exact (congrArg (fun x => Φ.obj i.left ◁ colimit.ι (CostructuredArrow.proj F o₂ ⋙ Φ) j ≫ x)
      h₁).trans h₂

end CategoryTheory.Functor
