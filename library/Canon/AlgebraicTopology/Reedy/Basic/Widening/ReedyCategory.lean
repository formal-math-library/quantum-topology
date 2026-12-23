import Canon.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.ENat.Basic

universe u

namespace ReedyWidening

open CategoryTheory HomotopicalAlgebra

/-- Under the usual standing hypotheses (a small category, degrees in `ω = ℕ`), a Reedy
structure in the library's sense with degree `deg` exists exactly when the standard conditions hold:
non-identity maps of the wide subcategory `W₂` raise degree, non-identity maps of the wide
subcategory `W₁` lower degree, and every arrow factors uniquely as an arrow of `W₁` followed by
one of `W₂`.
Regime: the library relaxes the degree type `ω` to any well-ordered type with `⊥` and successor,
and asks no smallness of the category.
Original citation: Riehl, Categorical Homotopy Theory, Definition 14.2.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 5.3.1.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 5.3.1; Ozornova–Rovelli, Model
structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The theory and practice of Reedy
categories, arXiv:1304.6871. -/
theorem exists_reedyStructure_iff {C : Type u} [SmallCategory C] (W₁ W₂ : MorphismProperty C)
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] (deg : C → ℕ) :
    (∃ r : ReedyStructure W₁ W₂ ℕ, r.deg = deg) ↔
      ((∀ {X Y : C} (f : X ⟶ Y), W₂ f → ¬ MorphismProperty.identities C f → deg X < deg Y) ∧
        (∀ {X Y : C} (f : X ⟶ Y), W₁ f → ¬ MorphismProperty.identities C f →
          deg Y < deg X) ∧
        ∀ {X Y : C} (f : X ⟶ Y), ∃! φ : Σ Z : C, (X ⟶ Z) × (Z ⟶ Y),
          W₁ φ.2.1 ∧ W₂ φ.2.2 ∧ φ.2.1 ≫ φ.2.2 = f) := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨fun f hf hf' => r.lt₂ f hf hf', fun f hf hf' => r.lt₁ f hf hf', fun {X Y} f => ?_⟩
    obtain ⟨Z, a, b, ha, hb, fac, -⟩ := r.exists_fac f
    refine ⟨⟨Z, a, b⟩, ⟨ha, hb, fac⟩, ?_⟩
    rintro ⟨Z', a', b'⟩ ⟨ha', hb', fac'⟩
    have := r.subsingleton_mapFactorizationData f
    have h := Subsingleton.elim (MorphismProperty.MapFactorizationData.mk Z' a' b' fac' ha' hb')
      (MorphismProperty.MapFactorizationData.mk Z a b fac ha hb)
    exact congrArg (fun d : W₁.MapFactorizationData W₂ f =>
      (⟨d.Z, d.i, d.p⟩ : Σ Z : C, (X ⟶ Z) × (Z ⟶ Y))) h
  · rintro ⟨h₂, h₁, hfac⟩
    refine ⟨{
      deg := deg
      lt₁ := fun f hf hf' => h₁ f hf hf'
      lt₂ := fun f hf hf' => h₂ f hf hf'
      nonempty_unique := fun {X Y} f => ?_ }, rfl⟩
    obtain ⟨⟨Z, a, b⟩, ⟨ha, hb, fac⟩, huniq⟩ := hfac f
    refine ⟨{ default := ⟨Z, a, b, fac, ha, hb⟩, uniq := ?_ }⟩
    rintro ⟨Z', a', b', fac', ha', hb'⟩
    have h := huniq ⟨Z', a', b'⟩ ⟨ha', hb', fac'⟩
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    rfl

/-- An identity map joins an object to itself. -/
theorem eq_of_identities {C : Type u} [SmallCategory C] {X Y : C} {f : X ⟶ Y}
    (h : MorphismProperty.identities C f) : X = Y := by
  cases h
  rfl

/-- In the poset `ℕ∞`, a map that is not an identity goes strictly up. -/
theorem lt_of_not_identities {X Y : ℕ∞} (f : X ⟶ Y) (hf : ¬ MorphismProperty.identities ℕ∞ f) :
    X < Y := by
  refine lt_of_le_of_ne (leOfHom f) ?_
  rintro rfl
  exact hf (by rw [Subsingleton.elim f (𝟙 X)]; exact ⟨X⟩)

/-- The poset `ℕ∞` is a Reedy category with degree the identity into `ℕ∞`: its degree-lowering
maps are the identities and all its maps are degree-raising (a direct category).
Regime: the degrees lie in `ℕ∞`, a well-ordered type with `⊥` and successor other than `ω`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 5.3.1; Ozornova–Rovelli, Model
structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The theory and practice of Reedy
categories, arXiv:1304.6871. -/
def enatReedyStructure : ReedyStructure (MorphismProperty.identities ℕ∞) ⊤ ℕ∞ where
  deg := id
  lt₁ _ hf hf' := (hf' hf).elim
  lt₂ f _ hf' := lt_of_not_identities f hf'
  nonempty_unique {X _} f := ⟨{
    default := { Z := X, i := 𝟙 X, p := f, hi := ⟨X⟩, hp := trivial }
    uniq := by
      rintro ⟨Z, i, p, fac, ⟨_⟩, hp⟩
      simp only [Category.id_comp] at fac
      subst fac
      rfl }⟩

/-- The usual hypothesis fails for the Reedy category `ℕ∞` above: with the same two classes
of maps there is no Reedy structure whose degrees lie in `ω = ℕ`, since the degree of `⊤` would
exceed the degree of every `n`, and the degree of `n` is at least `n`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 14.2.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 5.3.1. -/
theorem isEmpty_natReedyStructure :
    IsEmpty (ReedyStructure (MorphismProperty.identities ℕ∞) ⊤ ℕ) := by
  refine ⟨fun r => ?_⟩
  have hstep : ∀ n : ℕ, r.deg (n : ℕ∞) < r.deg ((n + 1 : ℕ) : ℕ∞) := fun n =>
    r.lt₂ (homOfLE (by exact_mod_cast n.le_succ)) trivial fun h => by
      have := eq_of_identities h
      norm_cast at this
  have hge : ∀ n : ℕ, n ≤ r.deg (n : ℕ∞) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstep n))
  have htop : ∀ n : ℕ, r.deg (n : ℕ∞) < r.deg ⊤ := fun n =>
    r.lt₂ (homOfLE le_top) trivial fun h => ENat.natCast_ne_top n (eq_of_identities h)
  exact lt_irrefl _ ((hge _).trans_lt (htop (r.deg ⊤)))

/-- The widening witnessed: `ℕ∞` carries a Reedy structure in the library's sense, and none with
degrees in `ω`, for the same classes of maps.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.4.1.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 5.3.1; Ozornova–Rovelli, Model
structures for (∞,n)-categories, arXiv:1809.10621; Riehl–Verity, The theory and practice of Reedy
categories, arXiv:1304.6871. -/
theorem enat_reedy_not_nat :
    Nonempty (ReedyStructure (MorphismProperty.identities ℕ∞) ⊤ ℕ∞) ∧
      IsEmpty (ReedyStructure (MorphismProperty.identities ℕ∞) ⊤ ℕ) :=
  ⟨⟨enatReedyStructure⟩, isEmpty_natReedyStructure⟩

end ReedyWidening
