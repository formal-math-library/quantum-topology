/-
Products of finite families of universal functors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Pairs
import Mathlib.Data.Fintype.Option

/-!
# Products of finite families of universal functors

The axes of a finite product of categories with tests give it tests.  For the categories
themselves, each tested by its identity, the tested functors are the functors of several
variables that are cocontinuous and linear in each.  A finite product of universal functors is
universal.

## Main results

* `ComparisonTheorems.TCPresentation.isTested_multi_iff`: tested functors on a product of categories.
* `ComparisonTheorems.TCPresentation.IsUniversal.pi`: the product of a finite family of universal
  functors.
-/

universe w v v₁ u u₁

open CategoryTheory CategoryTheory.Limits TensorCat
open PrTensor (single single_comp_comap single_comp_comap_of_forall_ne single_comp_eval_self
  single_comp_eval_of_ne)

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k]

/-- The identity tests of a locally presentable linear category. -/
def idTests (P : RexCat.{w, w, w + 1} k) : Tests k P :=
  {⟨P, 𝟭 P⟩}

/-- A functor on a category tested by its identity is tested when it is cocontinuous linear. -/
theorem isTested_id_iff {P D : RexCat.{w, w, w + 1} k} {F : P ⥤ D} :
    IsTested (idTests P) F ↔ rexFunctors k P D F := by
  refine ⟨fun h => h _ rfl, fun h φ hφ => ?_⟩
  obtain rfl := Set.mem_singleton_iff.1 hφ
  exact h

/-- A functor in one variable after functors in each variable. -/
theorem single_comp_pi {I : Type} [DecidableEq I] {A B : I → Type*} [∀ i, Category (A i)]
    [∀ i, Category (B i)] (T : ∀ i, A i ⥤ B i) (x : ∀ i, A i) (j : I) :
    single x j ⋙ Functor.pi T = T j ⋙ single (fun i => (T i).obj (x i)) j := by
  refine Functor.pi_ext _ _ fun i => ?_
  change (single x j ⋙ Pi.eval A i) ⋙ T i = T j ⋙ (single _ j ⋙ Pi.eval B i)
  by_cases h : j = i
  · subst h
    rw [single_comp_eval_self, single_comp_eval_self]
    rfl
  · rw [single_comp_eval_of_ne _ h, single_comp_eval_of_ne _ h]
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

section Option

variable {I : Type} [DecidableEq I] {𝔸 : Option I → Type u} [∀ o, Category.{v} (𝔸 o)]

/-- Separating one variable, along that variable. -/
theorem single_none_comp_optionEquivalence (x : ∀ o, 𝔸 o) :
    single x none ⋙ (Pi.optionEquivalence 𝔸).functor =
      Prod.sectL (𝔸 none) fun i => x (some i) :=
  congrArg₂ Functor.prod' (single_comp_eval_self x none)
    (single_comp_comap_of_forall_ne x some none (by simp))

/-- Separating one variable, along another. -/
theorem single_some_comp_optionEquivalence (x : ∀ o, 𝔸 o) (i : I) :
    single x (some i) ⋙ (Pi.optionEquivalence 𝔸).functor =
      single (fun i => x (some i)) i ⋙ Prod.sectR (x none) (∀ i, 𝔸 (some i)) :=
  congrArg₂ Functor.prod' (single_comp_eval_of_ne x (by simp : some i ≠ none))
    (single_comp_comap x (Option.some_injective I) i)

end Option

variable {J : Type} [DecidableEq J] {𝔸 : J → Type u} [∀ j, Category.{v} (𝔸 j)]

/-- The tests of a product: those of a factor, the other variables being fixed. -/
def piTests (t : ∀ j, Tests k (𝔸 j)) : Tests k (∀ j, 𝔸 j) :=
  {ψ | ∃ j, ∃ φ ∈ t j, ∃ x, ψ = ⟨φ.1, φ.2 ⋙ single x j⟩}

/-- A functor of several variables is tested exactly when it is tested in each. -/
theorem isTested_pi_iff {t : ∀ j, Tests k (𝔸 j)} {D : RexCat.{w, w, w + 1} k}
    {F : (∀ j, 𝔸 j) ⥤ D} :
    IsTested (piTests t) F ↔ ∀ j x, IsTested (t j) (single x j ⋙ F) := by
  refine ⟨fun h j x φ hφ => h ⟨φ.1, φ.2 ⋙ single x j⟩ ⟨j, φ, hφ, x, rfl⟩, ?_⟩
  rintro h ψ ⟨j, φ, hφ, x, rfl⟩
  exact h j x φ hφ

/-- The functors of several variables that are cocontinuous and linear in each are the tested
functors for the identity tests. -/
theorem isTested_multi_iff {C : J → RexCat.{w, w, w + 1} k} {D : RexCat.{w, w, w + 1} k}
    {F : (∀ j, (C j)) ⥤ D} :
    IsTested (piTests fun j => idTests (C j)) F ↔ IsRightExactMultilinear k F := by
  simp only [isTested_pi_iff, isTested_id_iff]
  exact Iff.rfl

/-- Reindexing the variables respects tested functors. -/
theorem isTested_comap_iff {I : Type} [DecidableEq I] (e : I ≃ J) (t : ∀ j, Tests k (𝔸 j))
    {D : RexCat.{w, w, w + 1} k} {G : (∀ i, 𝔸 (e i)) ⥤ D} :
    IsTested (piTests fun i => t (e i)) G ↔ IsTested (piTests t) (Pi.comap 𝔸 e ⋙ G) := by
  simp only [isTested_pi_iff]
  constructor
  · intro h j x
    obtain ⟨i, rfl⟩ := e.surjective j
    have key : single x (e i) ⋙ Pi.comap 𝔸 e = single (fun i => x (e i)) i :=
      single_comp_comap x e.injective i
    rw [← Functor.assoc, key]
    exact h i _
  · intro h i y
    let x : ∀ j, 𝔸 j := (Pi.equivalenceOfEquiv 𝔸 e).functor.obj y
    have hx : (fun i => x (e i)) = y := by
      funext i
      have key : ∀ {a b : I} (h : a = b), (Pi.eqToEquivalence 𝔸 (congrArg e h)).functor.obj (y a) =
          y b := by
        rintro a b rfl
        rfl
      exact key (e.symm_apply_apply i)
    have key : single x (e i) ⋙ Pi.comap 𝔸 e = single (fun i => x (e i)) i :=
      single_comp_comap x e.injective i
    have h' := h (e i) x
    rw [← Functor.assoc, key, hx] at h'
    exact h'

/-- Separating one variable respects tested functors. -/
theorem isTested_option_iff {I : Type} [DecidableEq I] {𝔸 : Option I → Type u}
    [∀ o, Category.{v} (𝔸 o)] (t : ∀ o, Tests k (𝔸 o)) {D : RexCat.{w, w, w + 1} k}
    {G : 𝔸 none × (∀ i, 𝔸 (some i)) ⥤ D} :
    IsTested (prodTests (t none) (piTests fun i => t (some i))) G ↔
      IsTested (piTests t) ((Pi.optionEquivalence 𝔸).functor ⋙ G) := by
  have hn := single_none_comp_optionEquivalence (𝔸 := 𝔸)
  have hs := single_some_comp_optionEquivalence (𝔸 := 𝔸)
  simp only [isTested_prod_iff, isTested_pi_iff]
  constructor
  · rintro ⟨hl, hr⟩ o x
    cases o with
    | none => rw [← Functor.assoc, hn]; exact hl _
    | some i => rw [← Functor.assoc, hs, Functor.assoc]; exact hr _ i _
  · intro h
    refine ⟨fun y φ hφ => ?_, fun a i y => ?_⟩
    · let c : φ.1 := ⊥_ (φ.1 : Type (w + 1))
      let x := (Pi.optionEquivalence 𝔸).inverse.obj (φ.2.obj c, y)
      have h' := h none x φ hφ
      rw [← Functor.assoc (single x none), hn] at h'
      exact h'
    · intro φ hφ
      let x := (Pi.optionEquivalence 𝔸).inverse.obj (a, y)
      have h' := h (some i) x φ hφ
      rw [← Functor.assoc (single x (some i)), hs, Functor.assoc] at h'
      exact h'

/-- The product of a finite family of universal functors is universal. -/
theorem IsUniversal.pi [Finite J] {𝔸' : J → Type u₁} [∀ j, Category.{v₁} (𝔸' j)]
    {t : ∀ j, Tests k (𝔸 j)} {t' : ∀ j, Tests k (𝔸' j)} {T : ∀ j, 𝔸 j ⥤ 𝔸' j}
    (hT : ∀ j, IsUniversal (t j) (t' j) (T j)) :
    IsUniversal (piTests t) (piTests t') (Functor.pi T) := by
  suffices key : ∀ (J : Type) [Finite J] [DecidableEq J] (𝔸 : J → Type u) (𝔸' : J → Type u₁)
      [∀ j, Category.{v} (𝔸 j)] [∀ j, Category.{v₁} (𝔸' j)] (t : ∀ j, Tests k (𝔸 j))
      (t' : ∀ j, Tests k (𝔸' j)) (T : ∀ j, 𝔸 j ⥤ 𝔸' j),
      (∀ j, IsUniversal (t j) (t' j) (T j)) →
        IsUniversal (piTests t) (piTests t') (Functor.pi T) from key J 𝔸 𝔸' t t' T hT
  intro J _
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ 𝔸 𝔸' _ _ t t' T hT
    classical
    have h₁ : IsUniversal (piTests t) (piTests fun a => t (e a)) (Pi.comap 𝔸 e) :=
      (IsUniversal.of_equivalence (Pi.equivalenceOfEquiv 𝔸 e).symm fun D G =>
        isTested_comap_iff e t).of_iso (Iso.refl _)
    have h₂ : IsUniversal (piTests fun a => t' (e a)) (piTests t')
        (Pi.equivalenceOfEquiv 𝔸' e).functor :=
      IsUniversal.of_equivalence (Pi.equivalenceOfEquiv 𝔸' e) fun D G => by
        rw [isTested_comap_iff e t']
        exact ⟨fun h => h.of_iso ((Pi.equivalenceOfEquiv 𝔸' e).invFunIdAssoc G).symm,
          fun h => h.of_iso ((Pi.equivalenceOfEquiv 𝔸' e).invFunIdAssoc G)⟩
    refine ((h₁.comp (ih (fun a => 𝔸 (e a)) (fun a => 𝔸' (e a)) (fun a => t (e a))
      (fun a => t' (e a)) (fun a => T (e a)) fun a => hT (e a))).comp h₂).of_iso ?_
    exact Functor.associator _ _ _ ≪≫
      (Functor.associator (Functor.pi T) (Pi.comap 𝔸' e) (Pi.equivalenceOfEquiv 𝔸' e).functor) ≪≫
        Functor.isoWhiskerLeft _ (Pi.equivalenceOfEquiv 𝔸' e).counitIso ≪≫ Functor.rightUnitor _
  | h_empty =>
    intro _ 𝔸 𝔸' _ _ t t' T _
    let e : (∀ j, 𝔸 j) ≌ ∀ j, 𝔸' j := CategoryTheory.Equivalence.mk (Functor.pi T)
      (Functor.pi' fun j => j.elim) (NatIso.pi' fun j => j.elim) (NatIso.pi' fun j => j.elim)
    exact IsUniversal.of_equivalence e fun D G => by
      simp only [isTested_pi_iff]
      exact ⟨fun _ j => j.elim, fun _ j => j.elim⟩
  | @h_option α _ ih =>
    intro hdec 𝔸 𝔸' _ _ t t' T hT
    classical
    obtain rfl : hdec = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    have h₁ : IsUniversal (piTests t) _ (Pi.optionEquivalence 𝔸).functor :=
      IsUniversal.of_equivalence _ fun D G => isTested_option_iff t
    have h₂ := (hT none).prod (ih _ _ (fun i => t (some i)) (fun i => t' (some i))
      (fun i => T (some i)) fun i => hT (some i))
    have h₃ : IsUniversal _ (piTests t') (Pi.optionEquivalence 𝔸').inverse :=
      IsUniversal.of_equivalence (Pi.optionEquivalence 𝔸').symm fun D G => by
        rw [isTested_option_iff t']
        exact ⟨fun h => h.of_iso ((Pi.optionEquivalence 𝔸').funInvIdAssoc G).symm,
          fun h => h.of_iso ((Pi.optionEquivalence 𝔸').funInvIdAssoc G)⟩
    refine ((h₁.comp h₂).comp h₃).of_iso (NatIso.pi' fun o => ?_)
    cases o <;> exact Iso.refl _

end ComparisonTheorems.TCPresentation
