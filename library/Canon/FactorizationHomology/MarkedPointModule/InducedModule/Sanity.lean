/-
Tests of the algebra of endomorphisms of an induced module.
-/
import Canon.FactorizationHomology.MarkedPointModule.InducedModule
import Canon.Lemmas.Algebra.NotOpposite
import Canon.Lemmas.CategoryTheory.Monoidal.InducedModule
import Canon.Lemmas.FactorizationHomology.ModuleCatAction
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tests of endomorphisms of induced modules
-/

namespace InducedModuleSanity

universe w v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj Opposite
open FactorizationHomology FactorizationHomology.ModuleCatAction

attribute [local instance] Bridge.leftActionOfRight

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] [Preadditive M]
  {k : Type*} [CommSemiring k] [Linear k M] {𝔸 𝔸' : Type*} [Semiring 𝔸] [Algebra k 𝔸]
  [Semiring 𝔸'] [Algebra k 𝔸'] {R B : Mon A} {φ : R ⟶ B} {N : M}
  [(actionLeft A N).IsLeftAdjoint] {ρ : R ⟶ Mon.braidedOpposite (internalEnd N)}

/-- The algebra of endomorphisms of an induced module is determined up to isomorphism. -/
theorem isInducedEnd_iff_nonempty_algEquiv (h : IsInducedEnd k 𝔸 φ ρ) :
    IsInducedEnd k 𝔸' φ ρ ↔ Nonempty (𝔸 ≃ₐ[k] 𝔸') := by
  obtain ⟨P, r, e, he⟩ := h
  constructor
  · rintro ⟨P', r', e', he'⟩
    let i := r.uniqueUpToIso r'
    let g : 𝔸 ≃* 𝔸' := (e.trans (MulEquiv.op i.conj)).trans e'.symm
    have hg x : (e' (g x)).unop.hom = i.inv.hom ≫ (e x).unop.hom ≫ i.hom.hom :=
      congrArg (fun t => t.unop.hom) (e'.apply_symm_apply _)
    have hinj {x y : 𝔸'} (h : (e' x).unop.hom = (e' y).unop.hom) : x = y :=
      e'.injective (MulOpposite.unop_injective (Mod.Hom.ext h))
    exact ⟨AlgEquiv.ofLinearEquiv
      { g with
        map_add' := fun x y => hinj (by
          have h₁ := he.map_add x y
          have h₂ := he'.map_add (g x) (g y)
          refine (hg _).trans (Eq.trans ?_ h₂.symm)
          rw [hg, hg, h₁, Preadditive.add_comp, Preadditive.comp_add])
        map_smul' := fun c x => hinj (by
          have h₁ := he.map_smul c x
          have h₂ := he'.map_smul c (g x)
          refine (hg _).trans (Eq.trans ?_ h₂.symm)
          rw [hg, h₁, Linear.smul_comp, Linear.comp_smul]) }
      g.map_one g.map_mul⟩
  · rintro ⟨f⟩
    exact ⟨P, r, f.symm.toMulEquiv.trans e, ⟨fun x y => by simpa using he.map_add _ _,
      fun c x => by simpa using he.map_smul _ _⟩⟩

/-- The algebra can be read off on every module with the universal property of the induced one. -/
theorem isInducedEnd_iff_of_existsUnique {P : Mod M B.X}
    (u : (Mod.comap ρ.hom).obj (moduleOverEnd N) ⟶ (Mod.comap φ.hom).obj P)
    (hu : ∀ (Q : Mod M B.X)
      (f : (Mod.comap ρ.hom).obj (moduleOverEnd N) ⟶ (Mod.comap φ.hom).obj Q),
      ∃! g : P ⟶ Q, u ≫ (Mod.comap φ.hom).map g = f) :
    IsInducedEnd k 𝔸 φ ρ ↔
      ∃ e : 𝔸 ≃* (End P)ᵐᵒᵖ, IsLinearMap k fun a => (e a).unop.hom := by
  have h : (Mod.comap φ.hom ⋙
      coyoneda.obj (op ((Mod.comap ρ.hom).obj (moduleOverEnd N)))).CorepresentableBy P :=
    { homEquiv := fun {Q} => Equiv.ofBijective (fun g => u ≫ (Mod.comap φ.hom).map g)
        ⟨fun g g' hg => (hu Q _).unique hg rfl, fun f => (hu Q f).exists⟩
      homEquiv_comp := fun g f => by
        change u ≫ (Mod.comap φ.hom).map (f ≫ g) =
          (u ≫ (Mod.comap φ.hom).map f) ≫ (Mod.comap φ.hom).map g
        rw [Functor.map_comp, Category.assoc] }
  refine ⟨fun ⟨P', h', e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨P, h, e, he⟩⟩
  let i : P' ≅ P := h'.uniqueUpToIso h
  refine ⟨e.trans (MulEquiv.op i.conj), ?_, ?_⟩
  · intro a b
    change i.inv.hom ≫ (e (a + b)).unop.hom ≫ i.hom.hom =
      i.inv.hom ≫ (e a).unop.hom ≫ i.hom.hom + i.inv.hom ≫ (e b).unop.hom ≫ i.hom.hom
    rw [he.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · intro c a
    change i.inv.hom ≫ (e (c • a)).unop.hom ≫ i.hom.hom =
      c • (i.inv.hom ≫ (e a).unop.hom ≫ i.hom.hom)
    rw [he.map_smul, Linear.smul_comp, Linear.comp_smul]

open Limits MonoidalLeftAction in
/-- **The relative tensor product as a coequalizer.**  If acting preserves coequalizers, the
coequalizer of the two maps from `B ⊗ R ⊗ N` to `B ⊗ N` is a module over `B`, which acts on the
first factor, and the algebra is that of its endomorphisms. -/
theorem exists_isInducedEnd_iff_coequalizer [HasCoequalizers M]
    [∀ a : A, PreservesColimitsOfShape WalkingParallelPair (MonoidalLeftAction.actionLeft M a)] :
    let f : B.X ⊙ₗ (R.X ⊙ₗ N) ⟶ B.X ⊙ₗ N :=
      B.X ⊴ₗ ((Mod.comap ρ.hom).obj (moduleOverEnd N)).mod.smul
    let g : B.X ⊙ₗ (R.X ⊙ₗ N) ⟶ B.X ⊙ₗ N := (αₗ B.X R.X N).inv ≫ (B.X ◁ φ.hom ≫ μ[B.X]) ⊵ₗ N
    ∃ m : ModObj B.X (coequalizer f g), B.X ⊴ₗ coequalizer.π f g ≫ m.smul =
        (αₗ B.X B.X N).inv ≫ μ[B.X] ⊵ₗ N ≫ coequalizer.π f g ∧
      (IsInducedEnd k 𝔸 φ ρ ↔ ∃ e : 𝔸 ≃* (End (⟨coequalizer f g⟩ : Mod M B.X))ᵐᵒᵖ,
        IsLinearMap k fun a => (e a).unop.hom) := by
  intro f g
  let _ : ModObj R.X N := ((Mod.comap ρ.hom).obj (moduleOverEnd N)).mod
  obtain ⟨m, hm, u, -, hu⟩ := Mod.exists_induced (φ := φ.hom) (coequalizer.condition f g)
    (coequalizerIsCoequalizer f g)
  exact ⟨m, hm, isInducedEnd_iff_of_existsUnique u hu⟩

end General

section Modules

open scoped TensorProduct

attribute [local instance] isLeftAdjoint_actionLeft

variable (k : Type w) [CommRing k] {R B : Type w} [Ring R] [Algebra k R] [Ring B] [Algebra k B]
  (φ : R →ₐ[k] B) (N : Type w) [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

/-- An ordinary `R`-module is the object itself with the action through its endomorphisms. -/
theorem comap_moduleOverEnd : (Mod.comap (ofAction k R N).hom).obj
    (moduleOverEnd (ModuleCat.of k N)) = ofModule k R N :=
  mk_eq_ofModule k R N _ (ofAction_internalHomEv k R N)

/-- Over a ring `k`, let `P` be a `B`-module with a universal `R`-linear map from the `R`-module
`N`, that is, the ordinary `B ⊗_R N`.  Then the algebra is that of the endomorphisms of `P`. -/
theorem isInducedEnd_of_universal (P : Type w) [AddCommGroup P] [Module k P] [Module B P]
    [IsScalarTower k B P] (u : N →ₗ[k] P) (hu : ∀ (r : R) (n : N), u (r • n) = φ r • u n)
    (huniv : ∀ (Q : Type w) [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]
      (v : N →ₗ[k] Q), (∀ (r : R) (n : N), v (r • n) = φ r • v n) →
        ∃! f : P →ₗ[B] Q, ∀ n, f (u n) = v n) :
    IsInducedEnd k (Module.End B P)ᵐᵒᵖ (algebraHom φ) (ofAction k R N) := by
  refine ⟨ofModule k B P, ?_, MulEquiv.op (endOfModule k B P), ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [comap_moduleOverEnd k N]
  exact corepresentableBy φ u hu huniv

/-- **Ordinary algebras.**  The algebra is that of the endomorphisms of the ordinary module
`B ⊗_R N`, the quotient of `B ⊗ N` by the relations `b φ(r) ⊗ n = b ⊗ r n`. -/
theorem isInducedEnd_quotient : IsInducedEnd k (Module.End B ((B ⊗[k] N) ⧸ Submodule.span B
    {x | ∃ (b : B) (r : R) (n : N), (b * φ r) ⊗ₜ[k] n - b ⊗ₜ[k] (r • n) = x}))ᵐᵒᵖ
      (algebraHom φ) (ofAction k R N) := by
  let S : Submodule B (B ⊗[k] N) := Submodule.span B
    {x | ∃ (b : B) (r : R) (n : N), (b * φ r) ⊗ₜ[k] n - b ⊗ₜ[k] (r • n) = x}
  have e (b : B) (n : N) : b ⊗ₜ[k] n = b • (1 : B) ⊗ₜ[k] n := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  refine isInducedEnd_of_universal k φ N _ (S.mkQ.restrictScalars k ∘ₗ TensorProduct.mk k B N 1)
    (fun r n => ?_) fun Q _ _ _ _ f hf => ?_
  · have h : (φ r) ⊗ₜ[k] n - 1 ⊗ₜ[k] (r • n) ∈ S :=
      Submodule.subset_span ⟨1, r, n, by rw [_root_.one_mul]⟩
    exact ((Submodule.Quotient.eq S).2 h).symm.trans
      ((congrArg S.mkQ (e (φ r) n)).trans (S.mkQ.map_smul (φ r) (1 ⊗ₜ[k] n)))
  · let g : B ⊗[k] N →ₗ[B] Q :=
      TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (N →ₗ[k] Q) f)
    have hg : S ≤ LinearMap.ker g := Submodule.span_le.2 (by
      rintro _ ⟨b, r, n, rfl⟩
      change g _ = 0
      rw [map_sub, sub_eq_zero]
      change (b * φ r) • f n = b • f (r • n)
      rw [hf, SemigroupAction.mul_smul])
    refine ⟨S.liftQ g hg, fun n => one_smul B (f n), fun g' hg' => ?_⟩
    refine Submodule.linearMap_qext S (TensorProduct.AlgebraTensorModule.ext fun b n => ?_)
    change g' (S.mkQ (b ⊗ₜ n)) = b • f n
    rw [e, map_smul, map_smul]
    exact congrArg (b • ·) (hg' n)

/-- **The tensor product of Mathlib.**  If the ordinary algebra `R` is commutative and `B` is an
`R`-algebra, the algebra is that of the endomorphisms of `B ⊗[R] N`. -/
theorem isInducedEnd_tensorProduct {R : Type w} [CommRing R] [Algebra k R] [Algebra R B]
    [IsScalarTower k R B] (N : Type w) [AddCommGroup N] [Module k N] [Module R N]
    [IsScalarTower k R N] : IsInducedEnd k (Module.End B (B ⊗[R] N))ᵐᵒᵖ
      (algebraHom (IsScalarTower.toAlgHom k R B)) (ofAction k R N) := by
  refine isInducedEnd_of_universal k _ N _ ((TensorProduct.mk R B N 1).restrictScalars k)
    (fun r n => ?_) fun Q _ _ _ _ f hf => ?_
  · exact ((TensorProduct.mk R B N 1).map_smul r n).trans
      (algebraMap_smul B r ((1 : B) ⊗ₜ[R] (n : N))).symm
  · let _ : Module R Q := Module.compHom Q (algebraMap R B)
    have : IsScalarTower R B Q := ⟨fun r b q => by
      rw [Algebra.smul_def, SemigroupAction.mul_smul]
      rfl⟩
    let f' : N →ₗ[R] Q := { f with map_smul' := hf }
    refine ⟨TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (N →ₗ[R] Q) f'),
      fun n => one_smul B (f n), fun g hg => TensorProduct.AlgebraTensorModule.ext fun b n => ?_⟩
    have h : b ⊗ₜ[R] n = b • (1 : B) ⊗ₜ[R] n := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    change g (b ⊗ₜ n) = b • f n
    rw [h, map_smul]
    exact congrArg (b • ·) (hg n)

/-- Without a change of the algebra the induced module is the module itself. -/
theorem isInducedEnd_id :
    IsInducedEnd k (Module.End R N)ᵐᵒᵖ (algebraHom (AlgHom.id k R)) (ofAction k R N) :=
  isInducedEnd_of_universal k (AlgHom.id k R) N N LinearMap.id (fun _ _ => rfl)
    fun _ _ _ _ _ v hv =>
      ⟨{ v with map_smul' := hv }, fun _ => rfl, fun _ hf => LinearMap.ext hf⟩

/-- The module induced from the algebra `R` itself is `B`, and its endomorphisms are the algebra `B`
in its own order. -/
theorem isInducedEnd_self : IsInducedEnd k B (algebraHom φ) (ofAction k R R) := by
  have h : IsInducedEnd k (Module.End B B)ᵐᵒᵖ (algebraHom φ) (ofAction k R R) := by
    refine ⟨ofModule k B B, ?_, MulEquiv.op (endOfModule k B B), ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    rw [comap_moduleOverEnd k R]
    exact corepresentableBySelf φ
  exact (isInducedEnd_iff_nonempty_algEquiv h).2
    ⟨(AlgEquiv.op (AlgEquiv.moduleEndSelf k)).symm.trans (AlgEquiv.opOp k B).symm⟩

/-- If some element of `R` is zero in `B` and acts as the identity on the module, the induced module
is zero. -/
theorem isInducedEnd_punit (r : R) (hr : φ r = 0) (hN : ∀ n : N, r • n = n) :
    IsInducedEnd k PUnit.{1} (algebraHom φ) (ofAction k R N) := by
  refine (isInducedEnd_iff_nonempty_algEquiv (isInducedEnd_of_universal k φ N PUnit.{w + 1} 0
    (fun _ _ => (smul_zero _).symm) fun Q _ _ _ _ v hv => ?_)).2 ?_
  · refine ⟨0, fun n => ?_, fun f _ => LinearMap.ext fun x => ?_⟩
    · have := hv r n
      rw [hr, zero_smul, hN] at this
      exact this.symm
    · rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact ⟨AlgEquiv.ofLinearEquiv
      { toFun := fun _ => 0, invFun := fun _ => 0, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => rfl } rfl fun _ _ => rfl⟩

end Modules

section Numbers

attribute [local instance] isLeftAdjoint_actionLeft

open Polynomial

/-- The rational line induces the polynomials along the inclusion of the constants, and the algebra
of the endomorphisms is that of the polynomials. -/
theorem isInducedEnd_polynomial :
    IsInducedEnd ℚ ℚ[X] (algebraHom (Algebra.ofId ℚ ℚ[X])) (ofAction ℚ ℚ ℚ) :=
  isInducedEnd_self ℚ _

/-- Along the value at `0` the polynomials induce the rational line, with the algebra `ℚ`. -/
theorem isInducedEnd_value :
    IsInducedEnd ℚ ℚ (algebraHom (aeval (R := ℚ) (0 : ℚ))) (ofAction ℚ ℚ[X] ℚ[X]) :=
  isInducedEnd_self ℚ _

/-- Along the value at `0` the rational line on which `X` acts as the identity induces zero. -/
theorem isInducedEnd_otherValue :
    IsInducedEnd ℚ PUnit.{1} (algebraHom (aeval (R := ℚ) (0 : ℚ)))
      (ofAction ℚ ℚ[X] (Module.AEval' (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) :=
  isInducedEnd_punit ℚ _ _ X (aeval_X _) fun n => by
    obtain ⟨x, rfl⟩ := (Module.AEval'.of (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).surjective n
    exact Module.AEval'.X_smul_of _ x

/-- Over the rational numbers the line induces no module with fewer endomorphisms. -/
theorem not_isInducedEnd_punit :
    ¬ IsInducedEnd ℚ PUnit.{1} (algebraHom (AlgHom.id ℚ ℚ)) (ofAction ℚ ℚ ℚ) := fun h => by
  obtain ⟨e⟩ := (isInducedEnd_iff_nonempty_algEquiv h).1 (isInducedEnd_self ℚ (AlgHom.id ℚ ℚ))
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm (0 : ℚ)) (e.symm 1)))

/-- The plane induces a module with more endomorphisms than the scalars. -/
theorem not_isInducedEnd_plane :
    ¬ IsInducedEnd ℚ ℚ (algebraHom (AlgHom.id ℚ ℚ)) (ofAction ℚ ℚ (ℚ × ℚ)) := fun h => by
  obtain ⟨e⟩ := (isInducedEnd_iff_nonempty_algEquiv h).1 (isInducedEnd_id ℚ (ℚ × ℚ))
  let p : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  have hp : e.symm (MulOpposite.op p) * e.symm (MulOpposite.op p) = e.symm (MulOpposite.op p) := by
    rw [← map_mul]
    rfl
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hp with h | h
  · have := congrArg (fun f : (Module.End ℚ (ℚ × ℚ))ᵐᵒᵖ => (f.unop (1, 0)).1)
      ((EmbeddingLike.map_eq_zero_iff (f := e.symm)).1 h)
    exact one_ne_zero this
  · have := congrArg (fun f : (Module.End ℚ (ℚ × ℚ))ᵐᵒᵖ => (f.unop (0, 1)).2)
      ((EmbeddingLike.map_eq_one_iff (f := e.symm)).1 h)
    exact zero_ne_one this

/-- The isomorphism is linear: the endomorphisms of the integers modulo `4` are not the dual numbers
over the integers modulo `2`, although both have the same products. -/
theorem not_isInducedEnd_dualNumber :
    ¬ IsInducedEnd ℤ (DualNumber (ZMod 2)) (algebraHom (AlgHom.id ℤ ℤ))
      (ofAction ℤ ℤ (ZMod 4)) := fun h => by
  have key (L L' : Linear ℤ (ModuleCat.{0} ℤ)) : L = L' := by
    obtain ⟨m, _, _⟩ := L
    obtain ⟨m', _, _⟩ := L'
    obtain rfl : m = m' := by
      funext X Y
      exact Subsingleton.elim _ _
    rfl
  have h₀ := isInducedEnd_id ℤ (R := ℤ) (ZMod 4)
  rw [key ModuleCat.instLinear Linear.preadditiveIntLinear] at h₀
  obtain ⟨e⟩ := (isInducedEnd_iff_nonempty_algEquiv h).1 h₀
  have h₂ : (1 : DualNumber (ZMod 2)) + 1 = 0 := by
    ext <;> decide
  have h := congrArg e h₂
  rw [map_add, map_one, map_zero] at h
  exact absurd (congrArg (fun f : (Module.End ℤ (ZMod 4))ᵐᵒᵖ => f.unop (1 : ZMod 4)) h) (by decide)

open Matrix in
/-- The order of the product: the algebra of the matrices over the field with two elements that
vanish outside the diagonal and the first column is that of the endomorphisms of itself, and its
opposite is not. -/
theorem isInducedEnd_columnAlgebra :
    IsInducedEnd (ZMod 2) columnAlgebra (algebraHom (AlgHom.id (ZMod 2) columnAlgebra))
        (ofAction (ZMod 2) columnAlgebra columnAlgebra) ∧
      ¬ IsInducedEnd (ZMod 2) columnAlgebraᵐᵒᵖ (algebraHom (AlgHom.id (ZMod 2) columnAlgebra))
        (ofAction (ZMod 2) columnAlgebra columnAlgebra) := by
  have h := isInducedEnd_self (ZMod 2) (AlgHom.id (ZMod 2) columnAlgebra)
  refine ⟨h, fun h' => not_exists_antiautomorphism ?_⟩
  obtain ⟨e⟩ := (isInducedEnd_iff_nonempty_algEquiv h).1 h'
  exact ⟨e.toEquiv.trans MulOpposite.opEquiv.symm,
    fun s t => congrArg MulOpposite.unop (map_mul e s t)⟩

end Numbers

end InducedModuleSanity
