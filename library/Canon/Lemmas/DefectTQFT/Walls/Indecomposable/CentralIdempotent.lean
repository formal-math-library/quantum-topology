/-
Decompositions of a category of right modules and central idempotents of the algebra.
-/
import Canon.Lemmas.DefectTQFT.Walls.ActElement
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.Lemmas.TensorCat.RightModBridge.Retract
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.ModuleEndEquivalence

/-!
# Indecomposable categories of right modules

* `DefectTQFT.Walls.IsBimoduleEndo A e`: `e : A ⟶ A` commutes with both regular actions.
* `DefectTQFT.Walls.isIndecomposableModuleCategory_rightMod_iff`: the right modules of a
  separable algebra of a fusion category form an indecomposable module category exactly when the
  algebra is nonzero and has no bimodule idempotents but zero and the identity.
* `DefectTQFT.Walls.isIndecomposableModuleCategory_of_equivalence`: indecomposability passes along
  module equivalences.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
open TensorCat (RightMod IsSeparableAlgebra IsFusion IsIndecomposableAction ActionLinear)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of an algebra that commutes with both regular actions. -/
structure IsBimoduleEndo (A : C) [MonObj A] (e : A ⟶ A) : Prop where
  left : A ◁ e ≫ μ[A] = μ[A] ≫ e
  right : e ▷ A ≫ μ[A] = μ[A] ≫ e

variable {A : C} [MonObj A]

theorem act_comp_endoElement {e : A ⟶ A} (he : IsBimoduleEndo A e) (N : RightMod A) :
    N.act ≫ actElement (η[A] ≫ e) N = N.X ◁ e ≫ N.act := by
  have h1 : (ρ_ A).inv ≫ A ◁ (η[A] ≫ e) ≫ μ[A] = e := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, he.left, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  calc N.act ≫ actElement (η[A] ≫ e) N
      = (ρ_ (N.X ⊗ A)).inv ≫ (N.act ▷ 𝟙_ C ≫ N.X ◁ (η[A] ≫ e)) ≫ N.act := by
        simp only [actElement]; monoidal
    _ = (ρ_ (N.X ⊗ A)).inv ≫ (N.X ⊗ A) ◁ (η[A] ≫ e) ≫ N.act ▷ A ≫ N.act := by
        rw [← whisker_exchange, Category.assoc]
    _ = (ρ_ (N.X ⊗ A)).inv ≫ (N.X ⊗ A) ◁ (η[A] ≫ e) ≫ (α_ N.X A A).hom ≫
          N.X ◁ μ[A] ≫ N.act := by
        rw [N.act_mul, Iso.hom_inv_id_assoc]
    _ = N.X ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ e) ≫ μ[A]) ≫ N.act := by monoidal
    _ = _ := by rw [h1]

theorem actElement_act {e : A ⟶ A} (he : IsBimoduleEndo A e) (N : RightMod A) :
    actElement (η[A] ≫ e) N ▷ A ≫ N.act = N.X ◁ e ≫ N.act := by
  have h1 : (λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ μ[A] = e := by
    rw [comp_whiskerRight, Category.assoc, he.right, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  calc actElement (η[A] ≫ e) N ▷ A ≫ N.act
      = (ρ_ N.X).inv ▷ A ≫ (N.X ◁ (η[A] ≫ e)) ▷ A ≫ N.act ▷ A ≫ N.act := by
        simp [actElement]
    _ = (ρ_ N.X).inv ▷ A ≫ (N.X ◁ (η[A] ≫ e)) ▷ A ≫ (α_ N.X A A).hom ≫
          N.X ◁ μ[A] ≫ N.act := by
        rw [N.act_mul, Iso.hom_inv_id_assoc]
    _ = N.X ◁ ((λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ μ[A]) ≫ N.act := by monoidal
    _ = _ := by rw [h1]

/-- A bimodule endomorphism of the algebra gives an endomorphism of every module. -/
def endoOfElement {e : A ⟶ A} (he : IsBimoduleEndo A e) (N : RightMod A) : N ⟶ N :=
  ⟨actElement (η[A] ≫ e) N, (act_comp_endoElement he N).trans (actElement_act he N).symm⟩

theorem endoOfElement_naturality {e : A ⟶ A} (he : IsBimoduleEndo A e) {N N' : RightMod A}
    (f : N ⟶ N') : f ≫ endoOfElement he N' = endoOfElement he N ≫ f := by
  refine RightMod.hom_ext ?_
  change f.1 ≫ (ρ_ N'.X).inv ≫ N'.X ◁ (η[A] ≫ e) ≫ N'.act =
    ((ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ e) ≫ N.act) ≫ f.1
  rw [Category.assoc, Category.assoc, f.2, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

theorem endoOfElement_actionObj {e : A ⟶ A} (he : IsBimoduleEndo A e) (c : C) (N : RightMod A) :
    endoOfElement he (c ⊙ₗ N) = c ⊴ₗ endoOfElement he N := by
  refine RightMod.hom_ext ?_
  change (ρ_ (c ⊗ N.X)).inv ≫ (c ⊗ N.X) ◁ (η[A] ≫ e) ≫ (α_ c N.X A).hom ≫ c ◁ N.act =
    c ◁ ((ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ e) ≫ N.act)
  monoidal

theorem endoOfElement_idem {e : A ⟶ A} (he : IsBimoduleEndo A e) (hee : e ≫ e = e)
    (N : RightMod A) : endoOfElement he N ≫ endoOfElement he N = endoOfElement he N := by
  refine RightMod.hom_ext ?_
  change ((ρ_ N.X).inv ≫ N.X ◁ (η[A] ≫ e) ≫ N.act) ≫ actElement (η[A] ≫ e) N =
    actElement (η[A] ≫ e) N
  rw [Category.assoc, Category.assoc, act_comp_endoElement he,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hee]

theorem actElement_regular {e : A ⟶ A} (he : IsBimoduleEndo A e) :
    actElement (η[A] ≫ e) (TensorCat.RightMod.regular A) = e := by
  change (ρ_ A).inv ≫ A ◁ (η[A] ≫ e) ≫ μ[A] = e
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, he.left, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- A zero algebra has only zero modules. -/
theorem isZero_rightMod_of_isZero (h : IsZero A) (N : RightMod A) : IsZero N := by
  refine (IsZero.iff_id_eq_zero N).2 (RightMod.hom_ext ?_)
  change 𝟙 N.X = 0
  rw [← Iso.inv_hom_id (ρ_ N.X), ← N.act_one, h.eq_of_tgt η[A] 0,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

include k in
/-- With no decomposition of the modules, a bimodule idempotent is zero or the identity. -/
theorem eq_zero_or_eq_id_of_isIndecomposableAction [IsIdempotentComplete (RightMod A)]
    (h : IsIndecomposableAction C (RightMod A)) {e : A ⟶ A} (he : IsBimoduleEndo A e)
    (hee : e ≫ e = e) : e = 0 ∨ e = 𝟙 A := by
  have := TensorCat.RightMod.actionLinear k A
  let E := endoOfElement he
  have hidem := endoOfElement_idem he hee
  let P : ObjectProperty (RightMod A) := fun N => E N = 𝟙 N
  let Q : ObjectProperty (RightMod A) := fun N => E N = 0
  have hdec : ∀ N : RightMod A, ∃ (p q : RightMod A) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (N ≅ b.pt) := fun N => by
    obtain ⟨p, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split N (E N) (hidem N)
    obtain ⟨q, i', r', hir', hri'⟩ := IsIdempotentComplete.idempotents_split N (𝟙 N - E N)
      (by simp [E, Preadditive.sub_comp, Preadditive.comp_sub, hidem N])
    have hp : i ≫ E N = i := by rw [← hri, reassoc_of% hir]
    have hq : i' ≫ E N = 0 := by
      have h := congrArg (i' ≫ ·) hri'
      simp only [reassoc_of% hir', Preadditive.comp_sub, Category.comp_id] at h
      rw [eq_sub_iff_add_eq] at h
      simpa using h
    have hmono : ∀ {p : RightMod A} (i : p ⟶ N) (r : N ⟶ p), i ≫ r = 𝟙 p →
        ∀ f g : p ⟶ p, f ≫ i = g ≫ i → f = g := fun i r hr f g hfg => by
      rw [← Category.comp_id f, ← hr, reassoc_of% hfg, hr, Category.comp_id]
    have hPp : P p := hmono i r hir _ _ (by
      rw [← endoOfElement_naturality he i, hp, Category.id_comp])
    have hQq : Q q := hmono i' r' hir' _ _ (by
      rw [← endoOfElement_naturality he i', hq, zero_comp])
    have hz : ∀ f : p ⟶ q, f = 0 := fun f => by
      have h := endoOfElement_naturality he f
      rwa [show endoOfElement he q = 0 from hQq, show endoOfElement he p = 𝟙 p from hPp,
        Category.id_comp, comp_zero, eq_comm] at h
    have hz' : ∀ f : q ⟶ p, f = 0 := fun f => by
      have h := endoOfElement_naturality he f
      rwa [show endoOfElement he q = 0 from hQq, show endoOfElement he p = 𝟙 p from hPp,
        Category.comp_id, zero_comp] at h
    let b : BinaryBicone p q :=
      { pt := N, fst := r, snd := r', inl := i, inr := i'
        inl_fst := hir, inr_snd := hir', inl_snd := hz _, inr_fst := hz' _ }
    exact ⟨p, q, b, hPp, hQq, ⟨isBinaryBilimitOfTotal b (by
      change r ≫ i + r' ≫ i' = 𝟙 N
      rw [hri, hri', add_sub_cancel])⟩, ⟨Iso.refl N⟩⟩
  rcases h.2 P Q
    (fun c N hN => by
      change endoOfElement he (c ⊙ₗ N) = 𝟙 _
      rw [endoOfElement_actionObj, show endoOfElement he N = 𝟙 N from hN, actionHomRight_id])
    (fun c N hN => by
      change endoOfElement he (c ⊙ₗ N) = 0
      rw [endoOfElement_actionObj, show endoOfElement he N = 0 from hN,
        TensorCat.ActionLinear.actionHomRight_zero k])
    hdec
    (fun p q hp hq f => by
      have h := endoOfElement_naturality he f
      rwa [show endoOfElement he q = 0 from hq, show endoOfElement he p = 𝟙 p from hp,
        Category.id_comp, comp_zero, eq_comm] at h)
    (fun p q hp hq f => by
      have h := endoOfElement_naturality he f
      rwa [show endoOfElement he q = 0 from hq, show endoOfElement he p = 𝟙 p from hp,
        Category.comp_id, zero_comp] at h) with hP | hQ
  · left
    obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨i⟩⟩ := hdec (TensorCat.RightMod.regular A)
    have hE : endoOfElement he b.pt = 0 := by
      rw [← Category.id_comp (endoOfElement he b.pt), ← IsBilimit.binary_total hb,
        Preadditive.add_comp, Category.assoc, Category.assoc, endoOfElement_naturality he b.inl,
        endoOfElement_naturality he b.inr, show endoOfElement he q = 0 from hq,
        (hP p hp).eq_of_src b.inl 0]
      simp
    have hER : E (TensorCat.RightMod.regular A) = 0 := by
      rw [← cancel_mono i.hom, ← endoOfElement_naturality he i.hom, hE, zero_comp, comp_zero]
    exact (actElement_regular he).symm.trans (congrArg Subtype.val hER)
  · right
    obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨i⟩⟩ := hdec (TensorCat.RightMod.regular A)
    have hE : endoOfElement he b.pt = 𝟙 _ := by
      rw [← Category.id_comp (endoOfElement he b.pt), ← IsBilimit.binary_total hb,
        Preadditive.add_comp, Category.assoc, Category.assoc, endoOfElement_naturality he b.inl,
        endoOfElement_naturality he b.inr, show endoOfElement he p = 𝟙 p from hp,
        show endoOfElement he q = 0 from hq, (hQ q hq).eq_of_src b.inr 0]
      simp
    have hER : E (TensorCat.RightMod.regular A) = 𝟙 _ := by
      rw [← cancel_mono i.hom, ← endoOfElement_naturality he i.hom, hE, Category.comp_id,
        Category.id_comp]
    exact (actElement_regular he).symm.trans (congrArg Subtype.val hER)

include k in
/-- An algebra without bimodule idempotents but zero and the identity has no decomposition of its
modules. -/
theorem isIndecomposableAction_of_forall_idempotent (hA : ¬ IsZero A)
    (h : ∀ e : A ⟶ A, IsBimoduleEndo A e → e ≫ e = e → e = 0 ∨ e = 𝟙 A) :
    IsIndecomposableAction C (RightMod A) := by
  have := TensorCat.RightMod.actionLinear k A
  let R := TensorCat.RightMod.regular A
  refine ⟨⟨R, fun h0 => hA ((IsZero.iff_id_eq_zero A).2
    (congrArg Subtype.val ((IsZero.iff_id_eq_zero R).1 h0)))⟩,
    fun P Q hP hQ hdec hPQ hQP => ?_⟩
  choose p q b hp hq hb hiso using hdec
  let ψ := fun m => (hiso m).some
  let i₁ := fun m => (b m).inl ≫ (ψ m).inv
  let r₁ := fun m => (ψ m).hom ≫ (b m).fst
  let i₂ := fun m => (b m).inr ≫ (ψ m).inv
  let r₂ := fun m => (ψ m).hom ≫ (b m).snd
  have tot : ∀ m, r₁ m ≫ i₁ m + r₂ m ≫ i₂ m = 𝟙 m := by
    intro m
    have h := congrArg (fun t => (ψ m).hom ≫ t ≫ (ψ m).inv) (IsBilimit.binary_total (hb m).some)
    simpa [i₁, r₁, i₂, r₂, Preadditive.comp_add, Preadditive.add_comp] using h
  let π : TensorCat.ModuleProjection P hP := TensorCat.ModuleProjection.ofSplitting k hP hQ
    (fun hx hy => hPQ _ _ hx hy) (fun hx hy => hQP _ _ hx hy) p q hp hq i₁ r₁ i₂ r₂
    (fun m => by simp [i₁, r₁]) tot
  let e : R ⟶ R := π.r R ≫ π.i R
  let actR (N : RightMod A) : N.X ⊙ₗ R ⟶ N := ⟨N.act, by
    change ((α_ N.X A A).hom ≫ N.X ◁ μ[A]) ≫ N.act = N.act ▷ A ≫ N.act
    rw [Category.assoc, N.act_mul, Iso.hom_inv_id_assoc]⟩
  have hnat (N : RightMod A) : N.act ≫ (π.r N ≫ π.i N).1 = N.X ◁ e.1 ≫ N.act := by
    have h := π.naturality (actR N)
    rw [← Category.assoc (π.r (N.X ⊙ₗ R)), π.action] at h
    exact congrArg Subtype.val h
  have hepi (N : RightMod A) {Z : C} (f g : N.X ⟶ Z) (hfg : N.act ≫ f = N.act ≫ g) : f = g := by
    have hs : ((ρ_ N.X).inv ≫ N.X ◁ η[A]) ≫ N.act = 𝟙 N.X := by
      rw [Category.assoc, N.act_one, Iso.inv_hom_id]
    rw [← Category.id_comp f, ← hs, Category.assoc, hfg, ← Category.assoc, hs, Category.id_comp]
  rcases h e.1 ⟨(hnat R).symm, e.2.symm⟩
    (congrArg Subtype.val (show e ≫ e = e by simp [e, π.retract_comp])) with h0 | h1
  · left
    intro m hm
    have hm0 : π.r m ≫ π.i m = 0 := RightMod.hom_ext (hepi m _ _ (by
      rw [hnat, h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
      exact comp_zero.symm))
    refine (IsZero.iff_id_eq_zero m).2 ?_
    rw [← π.factor_from hm (𝟙 m), hm0, comp_zero]
  · right
    intro m hm
    have hm1 : π.r m ≫ π.i m = 𝟙 m := RightMod.hom_ext (hepi m _ _ (by
      rw [hnat, h1, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact (Category.comp_id _).symm))
    refine (IsZero.iff_id_eq_zero m).2 ?_
    rw [← hm1, hQP _ _ (π.prop m) hm (π.r m), zero_comp]

variable [IsFusion k C]

include k in
/-- The right modules of a separable algebra of a fusion category are indecomposable exactly
when the algebra is nonzero and has no bimodule idempotents but zero and the identity. -/
theorem isIndecomposableModuleCategory_rightMod_iff (hA : IsSeparableAlgebra A) :
    IsIndecomposableModuleCategory C (RightMod A) ↔
      ¬ IsZero A ∧ ∀ e : A ⟶ A, IsBimoduleEndo A e → e ≫ e = e → e = 0 ∨ e = 𝟙 A := by
  have := TensorCat.RightMod.actionLinear k A
  have := TensorCat.RightMod.isFiniteAbelian_of_isSeparableAlgebra k hA
  let := TensorCat.IsLocallyFinite.toAbelian k C
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k (RightMod A)
  have : IsIdempotentComplete (RightMod A) := TensorCat.RightMod.isIdempotentComplete
  have : HasBinaryBiproducts (RightMod A) := hasBinaryBiproducts_of_finite_biproducts _
  rw [TensorCat.isIndecomposableModuleCategory_iff_isIndecomposableAction k]
  refine ⟨fun h => ⟨fun h0 => ?_, fun e he hee =>
    eq_zero_or_eq_id_of_isIndecomposableAction k h he hee⟩,
    fun h => isIndecomposableAction_of_forall_idempotent k h.1 h.2⟩
  obtain ⟨N, hN⟩ := h.1
  exact hN (isZero_rightMod_of_isZero h0 N)

end Preadditive

/-- Indecomposability passes along equivalences of module categories. -/
theorem isIndecomposableModuleCategory_of_equivalence {M N : Type u₂} [Category.{v₂} M]
    [Category.{v₂} N] [MonoidalLeftAction C M] [MonoidalLeftAction C N] (G : M ⥤ N)
    [G.LeftLinear C] [G.IsEquivalence] (h : IsIndecomposableModuleCategory C M) :
    IsIndecomposableModuleCategory C N := by
  refine ⟨fun hz => h.1 fun m => ?_, fun M₁ M₂ _ _ _ _ F _ _ => ?_⟩
  · exact IsZero.of_iso
      (CategoryTheory.isZero_map_of_isEquivalence G.inv (hz (G.obj m)))
      (G.asEquivalence.unitIso.app m)
  · let := TensorCat.compModuleStructure (C := C) G F
    exact h.2 M₁ M₂ (G ⋙ F)

end DefectTQFT.Walls
