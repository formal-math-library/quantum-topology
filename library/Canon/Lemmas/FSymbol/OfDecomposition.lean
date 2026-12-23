/-
Realisations of multiplicity-free fusion rules from direct sum decompositions, and the
normalisation of a realisation at the unit label.
-/
import Canon.Lemmas.FSymbol.Realization
import Canon.Lemmas.Semisimple.Split
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Building realisations of fusion rules

* `FSymbol.Realization.exists_of_decomposition`: a Hom-orthogonal family `X : S → C` of non-zero
  objects with scalar endomorphisms, such that every `X s ⊗ X t` is a finite direct sum of
  members of the family and `dim Hom(X u, X s ⊗ X t)` is `1` when `N s t u` and `0` otherwise,
  underlies a realisation of the fusion rules `N`.
* `FSymbol.Realization.exists_rescale_isUnital`: if `X e` is isomorphic to the unit object and
  `e` is a unit for the fusion rules, the basis vectors of a realisation can be rescaled so that
  it becomes unital.
* `FSymbol.Realization.generates_of_decomposition`: the realisation generates the category as
  soon as every object is a finite direct sum of members of the family.
-/

namespace FSymbol

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u uS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}

namespace Realization

/-- A Hom-orthogonal family `X` of non-zero objects with scalar endomorphisms is the family of
objects of a realisation of the fusion rules `N`, provided every `X s ⊗ X t` is a finite direct
sum of members of the family in which `X u` occurs once if `N s t u` and not at all otherwise;
the multiplicities are given as dimensions of spaces of morphisms. -/
theorem exists_of_decomposition (X : S → C) (o : HomOrthogonal X)
    (hs : ∀ s (f : X s ⟶ X s), ∃ c : k, f = c • 𝟙 (X s)) (h0 : ∀ s, 𝟙 (X s) ≠ 0)
    (hdec : ∀ s t, Nonempty (Decomposition X (X s ⊗ X t)))
    (hone : ∀ s t u, N s t u → Module.finrank k (X u ⟶ X s ⊗ X t) = 1)
    (hzero : ∀ s t u, ¬N s t u → Module.finrank k (X u ⟶ X s ⊗ X t) = 0) :
    ∃ R : Realization k C N, R.X = X := by
  classical
  let D : ∀ s t, Decomposition X (X s ⊗ X t) := fun s t => (hdec s t).some
  have hcard : ∀ s t u, Fintype.card {j : Fin (D s t).n // (D s t).idx j = u} =
      Module.finrank k (X u ⟶ X s ⊗ X t) := fun s t u => ((D s t).finrank_hom o hs h0 u).symm
  have huniq : ∀ s t u, N s t u →
      ∃ j₀ : {j : Fin (D s t).n // (D s t).idx j = u}, ∀ j, j = j₀ := fun s t u h =>
    Fintype.card_eq_one_iff.mp ((hcard s t u).trans (hone s t u h))
  have hempty : ∀ s t u, ¬N s t u → IsEmpty {j : Fin (D s t).n // (D s t).idx j = u} :=
    fun s t u h => Fintype.card_eq_zero_iff.mp ((hcard s t u).trans (hzero s t u h))
  have hcoeff : ∀ s (c : k), (hs s (c • 𝟙 (X s))).choose = c := fun s c =>
    (smul_left_injective k (h0 s) (hs s (c • 𝟙 (X s))).choose_spec).symm
  refine ⟨{
    X := X
    v := fun s t u => if h : N s t u then (D s t).incl u (huniq s t u h).choose else 0
    w := fun s t u => if h : N s t u then (D s t).proj u (huniq s t u h).choose else 0
    coeff := fun s f => (hs s f).choose
    v_eq_zero := fun s t u h => dif_neg h
    w_eq_zero := fun s t u h => dif_neg h
    v_w := fun s t u h => by
      rw [dif_pos h, dif_pos h, (D s t).incl_proj, if_pos rfl]
    sum_w_v := fun s t => by
      rw [← (D s t).sum_proj_incl]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : N s t u
      · rw [dif_pos h, dif_pos h,
          Fintype.sum_eq_single (huniq s t u h).choose
            (fun j hj => absurd ((huniq s t u h).choose_spec j) hj)]
      · have := hempty s t u h
        rw [dif_neg h, dif_neg h, Limits.zero_comp, Finset.univ_eq_empty, Finset.sum_empty]
    hom_eq_zero := fun s t h f => o.eq_zero h f
    eq_coeff_smul := fun s f => (hs s f).choose_spec
    coeff_smul_id := hcoeff }, rfl⟩

/-- A realisation generates the category when every object is a finite direct sum of its
objects. -/
theorem generates_of_decomposition (R : Realization k C N)
    (h : ∀ Y : C, Nonempty (Decomposition R.X Y)) : R.Generates := by
  intro Y
  obtain ⟨D⟩ := h Y
  exact ⟨D.n, D.idx, D.ι, D.π, D.ι_π, D.ι_π_ne, D.total⟩

/-- Rescaling the basis vectors does not change whether the realisation generates. -/
theorem Generates.rescale {R : Realization k C N} (h : R.Generates) (g : S → S → S → kˣ) :
    (R.rescale g).Generates :=
  h

omit [Fintype S] [Preadditive C] [Linear k C] [Field k] in
/-- The two ways of including an object isomorphic to the unit object into its tensor square,
through the left and through the right unitor, agree. -/
theorem leftUnitor_inv_whiskerRight_eq {E : C} (ε : 𝟙_ C ≅ E) :
    (λ_ E).inv ≫ ε.hom ▷ E = (ρ_ E).inv ≫ E ◁ ε.hom := by
  rw [← cancel_epi ε.hom, leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange, unitors_inv_equal]

/-- If `X e` is isomorphic to the unit object and the label `e` is a unit for the fusion rules,
then the basis vectors of the realisation can be rescaled so that it becomes unital. -/
theorem exists_rescale_isUnital [DecidableEq S] (R : Realization k C N) (e : S)
    (ε : 𝟙_ C ≅ R.X e)
    (hl : ∀ s t, N e s t ↔ s = t) (hr : ∀ s t, N s e t ↔ s = t) :
    ∃ g : S → S → S → kˣ, (R.rescale g).IsUnital e ε := by
  have hiso : ∀ {A B : C} (f : A ⟶ B) [IsIso f], 𝟙 A ≠ 0 → f ≠ 0 := by
    intro A B f _ hA hf
    subst hf
    have h := IsIso.hom_inv_id (0 : A ⟶ B)
    rw [Limits.zero_comp] at h
    exact hA h.symm
  have hne : ∀ s, 𝟙 (R.X s) ≠ 0 := by
    intro s h
    have h1 := R.coeff_id s
    rw [h, R.coeff_zero] at h1
    exact zero_ne_one h1
  let a : S → k := fun s => R.coeff s (((λ_ (R.X s)).inv ≫ ε.hom ▷ R.X s) ≫ R.w e s s)
  let b : S → k := fun s => R.coeff s (((ρ_ (R.X s)).inv ≫ R.X s ◁ ε.hom) ≫ R.w s e s)
  have ha : ∀ s, (λ_ (R.X s)).inv ≫ ε.hom ▷ R.X s = a s • R.v e s s := fun s =>
    R.eq_coeff_smul_v _
  have hb : ∀ s, (ρ_ (R.X s)).inv ≫ R.X s ◁ ε.hom = b s • R.v s e s := fun s =>
    R.eq_coeff_smul_v _
  have ha0 : ∀ s, a s ≠ 0 := by
    intro s h
    have h1 := ha s
    rw [h, zero_smul] at h1
    exact hiso _ (hne s) h1
  have hb0 : ∀ s, b s ≠ 0 := by
    intro s h
    have h1 := hb s
    rw [h, zero_smul] at h1
    exact hiso _ (hne s) h1
  have hab : a e = b e := by
    change R.coeff e _ = R.coeff e _
    rw [leftUnitor_inv_whiskerRight_eq ε]
  refine ⟨fun s t u => if s = e ∧ t = u then Units.mk0 (a t) (ha0 t) else
    if t = e ∧ s = u then Units.mk0 (b s) (hb0 s) else 1, hl, hr, ?_, ?_⟩
  · intro s
    change ((if e = e ∧ s = s then Units.mk0 (a s) (ha0 s) else
      if s = e ∧ e = s then Units.mk0 (b e) (hb0 e) else 1 : kˣ) : k) • R.v e s s = _
    rw [if_pos ⟨rfl, rfl⟩, Units.val_mk0, ← ha s]
    rfl
  · intro s
    change ((if s = e ∧ e = s then Units.mk0 (a e) (ha0 e) else
      if e = e ∧ s = s then Units.mk0 (b s) (hb0 s) else 1 : kˣ) : k) • R.v s e s = _
    by_cases hse : s = e
    · subst hse
      rw [if_pos ⟨rfl, rfl⟩, Units.val_mk0, hab, ← hb s]
      rfl
    · rw [if_neg (fun h => hse h.1), if_pos ⟨rfl, rfl⟩, Units.val_mk0, ← hb s]
      rfl

end Realization

end FSymbol
