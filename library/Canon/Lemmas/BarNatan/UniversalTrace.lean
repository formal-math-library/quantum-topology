/-
The universal trace on the dotted cobordisms of degree `0`.
-/
import Canon.BarNatan.UniversalTrace
import Canon.Lemmas.BarNatan.LooplessHom
import Canon.Lemmas.BarNatan.SkeinTrace
import Canon.Lemmas.BarNatan.TraceExtension
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The universal trace on the dotted cobordisms of degree `0`

Proposition 10.10 of Bar-Natan, *Khovanov's homology for tangles and cobordisms*, identifies the
trace group of the cobordisms of degree `0` between shifted smoothings with the skein module `S_k`.
This file proves the same for the dotted cobordisms over a commutative ring `R`, the category
`BarNatan.ShiftedDotted R k`: its universal trace has its values in `R ⊗ S_k` and sends the identity
of `O{m}` to `1 ⊗ q ^ m O`.

Every object is a direct sum of smoothings without loops, by delooping.  Between these there are few
morphisms of degree `0`: none between two that differ in their arcs or in their shifts, in one of
the two directions, and the multiples of the identity from one to itself.  So the trace is
determined by the values `r ⊗ q ^ m A` at the multiples `r` of the identities of the `A{m}` without
loops, and these values satisfy the trace relation.

## Main results

* `BarNatan.exists_universal_trace`: the universal trace.
-/

open CategoryTheory LaurentPolynomial TensorProduct

/-- The trace that takes on an endomorphism `f` the value of the trace `τ` on `r • f`. -/
def CategoryTheory.Preadditive.Trace.compSMul {C : Type*} [Category* C] [Preadditive C] {R : Type*}
    [Semiring R] [Linear R C] {A : Type*} [AddCommGroup A] (τ : Preadditive.Trace C A) (r : R) :
    Preadditive.Trace C A where
  toFun X := (τ.toFun X).comp (DistribSMul.toAddMonoidHom (X ⟶ X) r)
  comp_comm f g := by
    change τ.toFun _ (r • (f ≫ g)) = τ.toFun _ (r • (g ≫ f))
    rw [← Linear.smul_comp, τ.comp_comm, Linear.comp_smul]

namespace BarNatan

variable {k : ℕ}

/-- To prove a property of all smoothings, it suffices to prove it for the smoothings without loops
and to prove it for a smoothing with one loop more than a smoothing with the same arcs that has the
property. -/
theorem Smoothing.loop_induction {P : Smoothing k → Prop}
    (h₀ : ∀ O : Smoothing k, IsEmpty O.Loop → P O)
    (h₁ : ∀ O O' : Smoothing k, O'.pair = O.pair →
      Fintype.card O'.Loop = Fintype.card O.Loop + 1 → P O → P O') (O : Smoothing k) : P O := by
  suffices H : ∀ (n : ℕ) (O : Smoothing k), Fintype.card O.Loop = n → P O from H _ O rfl
  intro n
  induction n with
  | zero => exact fun O h => h₀ O (Fintype.card_eq_zero_iff.1 h)
  | succ n ih =>
    intro O h
    let O₁ : Smoothing k :=
      { O with Loop := Fin n, fintypeLoop := inferInstance, decEqLoop := inferInstance }
    have hn : Fintype.card O₁.Loop = n := Fintype.card_fin n
    exact h₁ O₁ O rfl (hn.symm ▸ h) (ih O₁ hn)

namespace SkeinModule

/-- Smoothings with the same arcs and equally many loops have the same class. -/
theorem mk_eq_of_card_eq {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop) : mk O' = mk O :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨O, O', hp, Or.inl ⟨hc, rfl⟩⟩)

/-- A smoothing with one loop more counts `q + q⁻¹` times. -/
theorem T_smul_mk_of_card_eq_succ {O O' : Smoothing k} (hp : O'.pair = O.pair)
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + 1) (m : ℤ) :
    (T m : ℤ[T;T⁻¹]) • mk O' = (T (m + 1) : ℤ[T;T⁻¹]) • mk O + (T (m - 1) : ℤ[T;T⁻¹]) • mk O := by
  have h : mk O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) • mk O := by
    have h1 : mk O' = (skeinRelations k).mkQ (Finsupp.single O (T 1 + T (-1))) :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨O, O', hp, Or.inr ⟨hc, rfl⟩⟩)
    rw [h1, ← Finsupp.smul_single_one]
    exact (skeinRelations k).mkQ.map_smul _ _
  rw [h, smul_smul, mul_add, ← T_add, ← T_add, add_smul, sub_eq_add_neg]

/-- Additive maps on the skein module that agree on the multiples `q ^ m O` of the smoothings are
equal. -/
theorem addMonoidHom_ext {A : Type*} [AddCommGroup A] {σ σ' : SkeinModule k →+ A}
    (h : ∀ (O : Smoothing k) (m : ℤ),
      σ ((T m : ℤ[T;T⁻¹]) • mk O) = σ' ((T m : ℤ[T;T⁻¹]) • mk O)) : σ = σ' := by
  have key (O : Smoothing k) :
      σ.comp (LinearMap.toSpanSingleton ℤ[T;T⁻¹] (SkeinModule k) (mk O)).toAddMonoidHom =
        σ'.comp (LinearMap.toSpanSingleton ℤ[T;T⁻¹] (SkeinModule k) (mk O)).toAddMonoidHom :=
    AddMonoidAlgebra.addMonoidHom_ext fun m a => by
      have h1 : (AddMonoidAlgebra.single m a : ℤ[T;T⁻¹]) = a • T m := by
        rw [T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      change σ ((AddMonoidAlgebra.single m a : ℤ[T;T⁻¹]) • mk O) =
        σ' ((AddMonoidAlgebra.single m a : ℤ[T;T⁻¹]) • mk O)
      rw [h1, smul_assoc, map_zsmul, map_zsmul, h]
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun O p => ?_)
  rw [← Finsupp.smul_single_one]
  exact DFunLike.congr_fun (key O) p

end SkeinModule

namespace ShiftedDotted

variable (R : Type) [CommRing R]

/-- The smoothings without loops, with degree shifts. -/
noncomputable abbrev loopless (k : ℕ) (a : {A : Smoothing k // IsEmpty A.Loop} × ℤ) :
    ShiftedDotted R k :=
  of R a.1.1 a.2

/-- Every smoothing with a degree shift is a direct sum of smoothings without loops. -/
theorem isSummandOfSum_loopless (X : ShiftedDotted R k) :
    Preadditive.IsSummandOfSum (loopless R k) X := by
  suffices H : ∀ (O : Smoothing k) (m : ℤ),
      Preadditive.IsSummandOfSum (loopless R k) (of R O m) from
    H (Cob3Dotl.smoothing R X.obj.obj) X.obj.shift
  refine Smoothing.loop_induction (fun O h m => ?_) fun O O' hp hc ih m => ?_
  · exact Preadditive.isSummandOfSum_self (S := loopless R k)
      (⟨⟨O, h⟩, m⟩ : {A : Smoothing k // IsEmpty A.Loop} × ℤ)
  · obtain ⟨p₁, i₁, p₂, i₂, -, -, e⟩ := exists_deloop R hp hc m
    exact (ih (m + 1)).of_add (ih (m - 1)) e

/-- A morphism of degree `0` between shifted smoothings is homogeneous. -/
theorem hom_mem_homDeg {O O' : Smoothing k} {m n : ℤ} (f : of R O m ⟶ of R O' n) :
    f.hom ∈ Cob3Dotl.homDeg R O O' (m - n) := by
  rw [← Cob3Dotl.homogeneous_eq_homDeg]
  exact f.property

/-- Between two smoothings without loops there are no nonzero morphisms of degree `0` when the first
is shifted further than the second, and none when they are shifted alike and their arcs differ. -/
theorem eq_zero_of_isEmpty {A B : Smoothing k} [IsEmpty A.Loop] [IsEmpty B.Loop] {m n : ℤ}
    (hmn : n ≤ m) (h : n = m → B.pair ≠ A.pair) (f : of R A m ⟶ of R B n) : f = 0 :=
  (forget R k).map_injective (Cob3Dotl.eq_zero_of_mem_homDeg R (sub_nonneg.2 hmn)
    (fun h' => h (sub_eq_zero.1 h').symm) (hom_mem_homDeg R f))

/-- The endomorphisms of degree `0` of a smoothing without loops are the multiples of the
identity. -/
theorem bijective_smul_id (A : Smoothing k) [IsEmpty A.Loop] (m : ℤ) :
    Function.Bijective (LinearMap.toSpanSingleton R (of R A m ⟶ of R A m) (𝟙 _)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun f => ?_⟩
  · exact Cob3Dotl.eq_zero_of_smul_id_eq_zero R A (congrArg (forget R k).map hr)
  · obtain ⟨r, hr⟩ := Cob3Dotl.exists_eq_smul_id R (sub_self m ▸ hom_mem_homDeg R f)
    exact ⟨r, (forget R k).map_injective hr⟩

variable {A B : Smoothing k} [IsEmpty A.Loop] [IsEmpty B.Loop]

/-- The values of the universal trace on the endomorphisms of a smoothing without loops: a multiple
`r` of the identity of `A{m}` has the value `r ⊗ q ^ m A`. -/
noncomputable def looplessTrace (A : Smoothing k) [IsEmpty A.Loop] (m : ℤ) :
    (of R A m ⟶ of R A m) →+ R ⊗[ℤ] SkeinModule k :=
  ((TensorProduct.mk ℤ R (SkeinModule k)).flip
    ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk A)).toAddMonoidHom.comp
    (LinearEquiv.ofBijective _ (bijective_smul_id R A m)).symm.toAddMonoidHom

/-- The value on a multiple of the identity. -/
theorem looplessTrace_smul_id (m : ℤ) (r : R) :
    looplessTrace R A m (r • 𝟙 _) = r ⊗ₜ ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk A) :=
  congrArg (· ⊗ₜ[ℤ] ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk A))
    ((LinearEquiv.ofBijective _ (bijective_smul_id R A m)).symm_apply_apply r)

/-- The trace relation between smoothings without loops. -/
theorem looplessTrace_comm {m n : ℤ} (f : of R A m ⟶ of R B n) (g : of R B n ⟶ of R A m) :
    looplessTrace R A m (f ≫ g) = looplessTrace R B n (g ≫ f) := by
  by_cases h : n = m ∧ B.pair = A.pair
  · obtain ⟨rfl, hp⟩ := h
    have hc : Fintype.card B.Loop = Fintype.card A.Loop := by
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
    let e : of R B n ≅ of R A n := isoOfIso R (Smoothing.Iso.ofCard (congrFun hp) hc) rfl
    obtain ⟨r, hr⟩ := (bijective_smul_id R A n).2 (f ≫ e.hom)
    obtain ⟨s, hs⟩ := (bijective_smul_id R A n).2 (e.inv ≫ g)
    rw [LinearMap.toSpanSingleton_apply] at hr hs
    have hf : f = r • e.inv := by
      rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, ← hr, Linear.smul_comp,
        Category.id_comp]
    have hg : g = s • e.hom := by
      rw [← e.hom_inv_id_assoc g, ← hs, Linear.comp_smul, Category.comp_id]
    have h1 : f ≫ g = (r * s) • 𝟙 _ := by
      rw [hf, hg, Linear.smul_comp, Linear.comp_smul, e.inv_hom_id, smul_smul]
    have h2 : g ≫ f = (r * s) • 𝟙 _ := by
      rw [hf, hg, Linear.smul_comp, Linear.comp_smul, e.hom_inv_id, smul_smul, mul_comm]
    rw [h1, h2, looplessTrace_smul_id, looplessTrace_smul_id, SkeinModule.mk_eq_of_card_eq hp hc]
  · rcases le_total n m with hmn | hmn
    · have hf : f = 0 := eq_zero_of_isEmpty R hmn (fun h1 h2 => h ⟨h1, h2⟩) f
      rw [hf, Limits.zero_comp, Limits.comp_zero, map_zero, map_zero]
    · have hg : g = 0 := eq_zero_of_isEmpty R hmn (fun h1 h2 => h ⟨h1.symm, h2.symm⟩) g
      rw [hg, Limits.zero_comp, Limits.comp_zero, map_zero, map_zero]

end ShiftedDotted

/-- **The universal trace on the dotted cobordisms of degree `0`.**  There is a universal trace on
the dotted cobordisms of degree `0` between shifted smoothings that has its values in `R ⊗ S_k` and
sends the multiple `r` of the identity of `O{m}` to `r ⊗ q ^ m O`. -/
theorem exists_universal_trace (R : Type) [CommRing R] (k : ℕ) :
    ∃ τ : Preadditive.Trace (ShiftedDotted R k) (R ⊗[ℤ] SkeinModule k), τ.IsUniversal ∧
      ∀ (O : Smoothing k) (m : ℤ) (r : R), τ.toFun (ShiftedDotted.of R O m) (r • 𝟙 _) =
        r ⊗ₜ ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk O) := by
  have hl := ShiftedDotted.isSummandOfSum_loopless R (k := k)
  obtain ⟨τ, hτ⟩ := Preadditive.Trace.exists_extension
    hl (fun a => haveI := a.1.2; ShiftedDotted.looplessTrace R a.1.1 a.2)
    fun a b f g => haveI := a.1.2; haveI := b.1.2; ShiftedDotted.looplessTrace_comm R f g
  have h1 : ∀ (O : Smoothing k) (m : ℤ) (r : R), τ.toFun (ShiftedDotted.of R O m) (r • 𝟙 _) =
      r ⊗ₜ ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk O) := by
    refine Smoothing.loop_induction (fun O h m r => ?_) fun O O' hp hc ih m r => ?_
    · exact (hτ ⟨⟨O, h⟩, m⟩ (r • 𝟙 _)).trans (ShiftedDotted.looplessTrace_smul_id R m r)
    · have h2 := ShiftedDotted.trace_id_eq_add_of_card_eq_succ R (τ.compSMul r) hp hc m
      rw [SkeinModule.T_smul_mk_of_card_eq_succ hp hc, tmul_add, ← ih, ← ih]
      exact h2
  refine ⟨τ, fun A _ τ' => ?_, h1⟩
  choose σ hσ using fun r : R => SkeinModule.exists_addMonoidHom_trace_id R k A (τ'.compSMul r)
  let ρ : R ⊗[ℤ] SkeinModule k →+ A := TensorProduct.liftAddHom
    (AddMonoidHom.mk' σ fun r s => SkeinModule.addMonoidHom_ext fun O m => by
      rw [AddMonoidHom.add_apply, hσ, hσ, hσ]
      exact (congrArg (τ'.toFun _) (add_smul r s _)).trans (map_add _ _ _))
    fun n r x => by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
  have hρ : ∀ (O : Smoothing k) (m : ℤ) (r : R), τ'.toFun (ShiftedDotted.of R O m) (r • 𝟙 _) =
      ρ (r ⊗ₜ ((T m : ℤ[T;T⁻¹]) • SkeinModule.mk O)) := fun O m r => (hσ r O m).symm
  refine ⟨ρ, fun X f => ?_, fun ρ' h' => ?_⟩
  · let τ'' : Preadditive.Trace (ShiftedDotted R k) A :=
      { toFun := fun X => ρ.comp (τ.toFun X)
        comp_comm := fun f g => congrArg ρ (τ.comp_comm f g) }
    refine Preadditive.Trace.toFun_eq_of_forall (τ' := τ'') (fun a f => ?_) (hl X) f
    have := a.1.2
    obtain ⟨r, rfl⟩ := (ShiftedDotted.bijective_smul_id R a.1.1 a.2).2 f
    exact (hρ _ _ _).trans (congrArg ρ (h1 _ _ _).symm)
  · refine AddMonoidHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r x =>
      refine DFunLike.congr_fun (SkeinModule.addMonoidHom_ext
        (σ := ρ'.comp (TensorProduct.mk ℤ R (SkeinModule k) r).toAddMonoidHom)
        (σ' := ρ.comp (TensorProduct.mk ℤ R (SkeinModule k) r).toAddMonoidHom) fun O m => ?_) x
      exact (congrArg ρ' (h1 O m r).symm).trans ((h' _ _).symm.trans (hρ O m r))

end BarNatan
