import Canon.Morita.BimoduleCat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Bimodules as modules over a tensor product of algebras

A bimodule over two algebras `A` and `B` over a commutative ring `k` is a module over the algebra
`A ⊗ Bᵐᵒᵖ`.

## Main results

* `ComplementaryLemmas.BimoduleCategory.exists_equivalence_moduleCat`: the category of `(A, B)`-bimodules
  is equivalent to the category of modules over `A ⊗ Bᵐᵒᵖ`.
-/

universe u

namespace ComplementaryLemmas.BimoduleCategory

open CategoryTheory Morita TensorProduct

variable {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem commute_lsmul_rsmul (M : BimoduleCat k A B) (a : A) (b : Bᵐᵒᵖ) :
    Commute (M.str.lsmul a) (M.str.rsmul b) :=
  LinearMap.ext fun x => M.str.lsmul_rsmul a b x

/-- The two actions of a bimodule together, an action of `A ⊗ Bᵐᵒᵖ`. -/
noncomputable def action (M : BimoduleCat k A B) : A ⊗[k] Bᵐᵒᵖ →ₐ[k] Module.End k M.carrier :=
  Algebra.TensorProduct.lift M.str.lsmul M.str.rsmul (commute_lsmul_rsmul M)

theorem action_tmul (M : BimoduleCat k A B) (a : A) (b : Bᵐᵒᵖ) (x : M.carrier) :
    action M (a ⊗ₜ b) x = M.str.lsmul a (M.str.rsmul b x) := by
  rw [action, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]

/-- A map of bimodules commutes with the action of `A ⊗ Bᵐᵒᵖ`. -/
theorem map_action {M N : BimoduleCat k A B} (f : M ⟶ N) (t : A ⊗[k] Bᵐᵒᵖ) (x : M.carrier) :
    f (action M t x) = action N t (f x) := by
  induction t with
  | zero => simp
  | tmul a b => simp [action_tmul]
  | add s t hs ht => simp [hs, ht]

/-- The module over `A ⊗ Bᵐᵒᵖ` of a bimodule. -/
noncomputable def toModule (M : BimoduleCat k A B) : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ) :=
  letI := Module.compHom M.carrier (action M).toRingHom
  ModuleCat.of _ M.carrier

/-- The functor from bimodules to modules over `A ⊗ Bᵐᵒᵖ`. -/
noncomputable def toModuleFunctor : BimoduleCat k A B ⥤ ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ) where
  obj := toModule
  map {M N} f :=
    letI := Module.compHom M.carrier (action M).toRingHom
    letI := Module.compHom N.carrier (action N).toRingHom
    ModuleCat.ofHom
      { toFun := f
        map_add' := map_add f
        map_smul' := map_action f }

instance : (toModuleFunctor (k := k) (A := A) (B := B)).Faithful where
  map_injective {M N} _ _ h := BimoduleCat.Hom.ext <| LinearMap.ext fun x =>
    congrArg (fun φ : toModule M ⟶ toModule N => φ.hom x) h

instance : (toModuleFunctor (k := k) (A := A) (B := B)).Full where
  map_surjective {M N} g := by
    let φ : M.carrier →+ N.carrier := g.hom.toAddMonoidHom
    have h (t : A ⊗[k] Bᵐᵒᵖ) (x : M.carrier) : φ (action M t x) = action N t (φ x) :=
      g.hom.map_smul t x
    refine ⟨BimoduleCat.Hom.mk'
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun r x => ?_ } ⟨fun a x => ?_, fun b x => ?_⟩, rfl⟩
    · have := h (algebraMap k _ r) x
      rwa [AlgHom.commutes, AlgHom.commutes] at this
    · simpa [action_tmul] using h (a ⊗ₜ 1) x
    · simpa [action_tmul] using h (1 ⊗ₜ b) x

/-- The bimodule of a module over `A ⊗ Bᵐᵒᵖ`. -/
noncomputable def ofModule (N : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) : BimoduleCat k A B :=
  letI := Module.compHom N (algebraMap k (A ⊗[k] Bᵐᵒᵖ))
  haveI : IsScalarTower k (A ⊗[k] Bᵐᵒᵖ) N :=
    ⟨fun r t x => (congrArg (· • x) (Algebra.smul_def r t)).trans (mul_smul _ _ _)⟩
  BimoduleCat.of
    { lsmul := (Algebra.lsmul k k N).comp Algebra.TensorProduct.includeLeft
      rsmul := (Algebra.lsmul k k N).comp Algebra.TensorProduct.includeRight
      lsmul_rsmul := fun a b x => by
        show (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] b) • x = ((1 : A) ⊗ₜ[k] b) •
          (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x
        rw [smul_smul, smul_smul]
        simp }

theorem action_ofModule (N : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (t : A ⊗[k] Bᵐᵒᵖ) (x : N) :
    action (ofModule N) t x = t • x := by
  induction t with
  | zero =>
    have h : action (ofModule N) 0 x = (0 : N) :=
      DFunLike.congr_fun (map_zero (action (ofModule N))) x
    exact h.trans (zero_smul (A ⊗[k] Bᵐᵒᵖ) x).symm
  | tmul a b =>
    refine (action_tmul _ _ _ _).trans ?_
    show (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] b) • x = _
    rw [smul_smul]
    simp
  | add s t hs ht =>
    exact (DFunLike.congr_fun (map_add (action (ofModule N)) s t) x).trans
      ((congrArg₂ (· + ·) hs ht).trans (add_smul s t x).symm)

instance : (toModuleFunctor (k := k) (A := A) (B := B)).EssSurj where
  mem_essImage N := by
    let _ := Module.compHom (ofModule N).carrier (action (ofModule N)).toRingHom
    let e : (ofModule N).carrier ≃ₗ[A ⊗[k] Bᵐᵒᵖ] N :=
      { AddEquiv.refl N with
        map_smul' := action_ofModule N }
    exact ⟨ofModule N, ⟨e.toModuleIso⟩⟩

instance : (toModuleFunctor (k := k) (A := A) (B := B)).IsEquivalence where

/-- **Bimodules are modules over `A ⊗ Bᵐᵒᵖ`.** There is an equivalence of the category of
`(A, B)`-bimodules with the category of modules over `A ⊗ Bᵐᵒᵖ` that keeps the underlying abelian
groups and for which `a ⊗ b` acts as `x ↦ a x b`. -/
theorem exists_equivalence_moduleCat :
    ∃ e : BimoduleCat k A B ≌ ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ),
      ∃ φ : ∀ M : BimoduleCat k A B, M.carrier ≃+ e.functor.obj M,
        (∀ M a b x, φ M (M.str.lsmul a (M.str.rsmul b x)) = (a ⊗ₜ[k] b) • φ M x) ∧
        ∀ (M N : BimoduleCat k A B) (f : M ⟶ N) x, (e.functor.map f).hom (φ M x) = φ N (f x) :=
  ⟨toModuleFunctor.asEquivalence, fun _ => AddEquiv.refl _, fun M a b x =>
    (action_tmul M a b x).symm, fun _ _ _ _ => rfl⟩

end ComplementaryLemmas.BimoduleCategory
