/-
Tests for universal traces on preadditive categories.
-/
import Canon.BarNatan.UniversalTrace
import Canon.BarNatan.EulerCharacteristic.Sanity

/-!
# Tests for universal traces

* The classes of the endomorphisms in the trace group, the direct sum of the groups of
  endomorphisms modulo the trace relation, form a universal trace.  A trace is universal exactly if
  it identifies the trace group with the group of its values.
* Universal traces are unique: the groups of values of two of them are isomorphic, by exactly one
  isomorphism that respects the traces.  The values of a universal trace generate their group.
* The traces on the category with one object whose endomorphisms are the elements of a commutative
  ring are the additive maps from the ring, and the universal ones are the bijective ones.  So the
  identity of the ring is universal; the double of the identity of the integers is not, nor is the
  trace that sends an integer `n` to the pair `(n, 0)`, nor the one with values in the trivial group.
* On the matrices of integers the ordinary trace is universal.
-/

namespace CategoryTheory.Preadditive

namespace UniversalTraceSanity

open BarNatan.EulerCharacteristicSanity

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The classes of the endomorphisms in the trace group form **a universal trace**. -/
theorem isUniversal_universalTrace : (universalTrace C).IsUniversal := fun _ _ τ' => by
  obtain ⟨σ, hσ, h⟩ := existsUnique_comp_universalTrace τ'
  exact ⟨σ, fun X f => (hσ X f).symm, fun σ' h' => h σ' fun X f => (h' X f).symm⟩

/-- **Universal traces are unique**: between the groups of values of two universal traces there is
exactly one isomorphism that sends the values of the one to the values of the other. -/
theorem existsUnique_addEquiv {A B : Type w} [AddCommGroup A] [AddCommGroup B] {τ : Trace C A}
    {τ' : Trace C B} (h : τ.IsUniversal) (h' : τ'.IsUniversal) :
    ∃! e : A ≃+ B, ∀ (X : C) (f : X ⟶ X), τ'.toFun X f = e (τ.toFun X f) := by
  obtain ⟨σ, hσ, hσ'⟩ := h B τ'
  obtain ⟨ρ, hρ, -⟩ := h' A τ
  have h1 : ρ.comp σ = AddMonoidHom.id A :=
    (h A τ).unique (fun X f => (hρ X f).trans (congrArg ρ (hσ X f))) fun _ _ => rfl
  have h2 : σ.comp ρ = AddMonoidHom.id B :=
    (h' B τ').unique (fun X f => (hσ X f).trans (congrArg σ (hρ X f))) fun _ _ => rfl
  exact ⟨AddMonoidHom.toAddEquiv σ ρ h1 h2, hσ,
    fun e he => AddEquiv.ext fun a => DFunLike.congr_fun (hσ' e.toAddMonoidHom he) a⟩

/-- A trace is **universal exactly if it identifies the trace group** with the group of its
values. -/
theorem isUniversal_iff {A : Type (max u v)} [AddCommGroup A] (τ : Trace C A) :
    τ.IsUniversal ↔ ∃ e : TraceGroup C ≃+ A, ∀ (X : C) (f : X ⟶ X),
      τ.toFun X f = e ((universalTrace C).toFun X f) := by
  refine ⟨fun h => (existsUnique_addEquiv isUniversal_universalTrace h).exists, ?_⟩
  rintro ⟨e, he⟩ B _ τ'
  obtain ⟨σ, hσ, h⟩ := isUniversal_universalTrace B τ'
  refine ⟨σ.comp e.symm.toAddMonoidHom, fun X f => ?_, fun σ' h' => ?_⟩
  · rw [hσ, he]
    exact congrArg σ (e.symm_apply_apply _).symm
  · rw [← h (σ'.comp e.toAddMonoidHom) fun X f => (h' X f).trans (congrArg σ' (he X f))]
    exact AddMonoidHom.ext fun a => congrArg σ' (e.apply_symm_apply a).symm

/-- The values of a universal trace **generate** the group in which they lie. -/
theorem closure_eq_top {A : Type w} [AddCommGroup A] {τ : Trace C A} (h : τ.IsUniversal) :
    AddSubgroup.closure {a | ∃ (X : C) (f : X ⟶ X), a = τ.toFun X f} = ⊤ := by
  set N := AddSubgroup.closure {a | ∃ (X : C) (f : X ⟶ X), a = τ.toFun X f} with hN
  have hf : ∀ (X : C) (f : X ⟶ X), τ.toFun X f ∈ N := fun X f =>
    hN ▸ AddSubgroup.subset_closure ⟨X, f, rfl⟩
  have h0 : QuotientAddGroup.mk' N = 0 :=
    (h (A ⧸ N) (⟨fun _ => 0, fun _ _ => rfl⟩ : Trace C (A ⧸ N))).unique
      (fun X f => ((QuotientAddGroup.eq_zero_iff _).2 (hf X f)).symm) fun _ _ => rfl
  exact eq_top_iff.2 fun a _ => (QuotientAddGroup.eq_zero_iff a).1 (DFunLike.congr_fun h0 a)

/-! ### Commutative rings -/

/-- On the category with one object whose endomorphisms are the elements of a commutative ring `S`,
every additive map `φ` on `S` is a trace, and it is **universal exactly if it is bijective**. -/
theorem isUniversal_iff_bijective {S A : Type w} [CommRing S] [AddCommGroup A] (φ : S →+ A) :
    (⟨fun _ => φ, fun f g => congrArg φ (@mul_comm S _ g f)⟩ :
      Trace (SingleObj S) A).IsUniversal ↔ Function.Bijective φ := by
  have h1 : (⟨fun _ => AddMonoidHom.id S, fun f g => @mul_comm S _ g f⟩ :
      Trace (SingleObj S) S).IsUniversal := fun _ _ τ' =>
    ⟨τ'.toFun (SingleObj.star S), fun _ _ => rfl, fun _ h =>
      AddMonoidHom.ext fun a => (h (SingleObj.star S) a).symm⟩
  refine ⟨fun h => ?_, fun h B _ τ' => ?_⟩
  · obtain ⟨e, he, -⟩ := existsUnique_addEquiv h1 h
    exact (funext fun a => he (SingleObj.star S) a : (φ : S → A) = e) ▸ e.bijective
  · obtain ⟨σ, hσ, hu⟩ := h1 B τ'
    let e := AddEquiv.ofBijective φ h
    refine ⟨σ.comp e.symm.toAddMonoidHom, fun X f => ?_, fun σ' h' => ?_⟩
    · exact (hσ X f).trans (congrArg σ (e.symm_apply_apply f).symm)
    · rw [← hu (σ'.comp φ) h']
      exact AddMonoidHom.ext fun a => congrArg σ' (e.apply_symm_apply a).symm

/-- **The double of the identity of the integers is not universal**: the identity is not a multiple
of it. -/
theorem not_isUniversal_double :
    ¬ (⟨fun _ => AddMonoidHom.mulLeft (2 : ℤ),
        fun f g => congrArg (AddMonoidHom.mulLeft (2 : ℤ)) (@mul_comm ℤ _ g f)⟩ :
      Trace (SingleObj ℤ) ℤ).IsUniversal := fun h => by
  obtain ⟨n, hn⟩ := ((isUniversal_iff_bijective (AddMonoidHom.mulLeft (2 : ℤ))).1 h).2 1
  have hn' : 2 * n = 1 := hn
  omega

/-- **A trace whose group is too large is not universal**: every trace on the integers factors through
the trace that sends `n` to `(n, 0)`, but in several ways. -/
theorem not_isUniversal_inl :
    ¬ (⟨fun _ => AddMonoidHom.inl ℤ ℤ,
        fun f g => congrArg (AddMonoidHom.inl ℤ ℤ) (@mul_comm ℤ _ g f)⟩ :
      Trace (SingleObj ℤ) (ℤ × ℤ)).IsUniversal := fun h => by
  obtain ⟨n, hn⟩ := ((isUniversal_iff_bijective (AddMonoidHom.inl ℤ ℤ)).1 h).2 (0, 1)
  exact zero_ne_one (α := ℤ) (Prod.ext_iff.1 hn).2

/-! ### Matrices of integers -/

/-- **The ordinary trace of matrices of integers is universal.** -/
theorem isUniversal_intTrace : intTrace.mat.IsUniversal := fun B _ τ' => by
  refine ⟨zmultiplesHom B (τ'.toFun _ (𝟙 _)), trace_intMatrix τ', fun σ h => ?_⟩
  have h1 : intTrace.mat.toFun ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)) (𝟙 _) = 1 := by
    rw [← (Mat_.embedding (SingleObj ℤ)).map_id, mat_embedding]
    rfl
  exact AddMonoidHom.ext_int ((congrArg σ h1.symm).trans ((h _ _).symm.trans (one_zsmul _).symm))

end UniversalTraceSanity

end CategoryTheory.Preadditive
