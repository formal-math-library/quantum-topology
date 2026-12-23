import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower
import Mathlib.FieldTheory.Finite.Basic

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- `Γ(Spec R, ⊤) ≅ R` composed with its inverse is the identity on elements. -/
theorem ΓSpecIso_hom_inv_apply (R : CommRingCat.{u}) (r : R) :
    (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r) = r := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]
  rfl

/-- The inverse of `Γ(Spec R, ⊤) ≅ R` composed with it is the identity on sections. -/
theorem ΓSpecIso_inv_hom_apply (R : CommRingCat.{u}) (a : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom a) = a := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]
  rfl

/-- The action of `Spec.map φ` on global sections, through `Γ(Spec R, ⊤) ≅ R`. -/
theorem Spec_map_appTop_apply {R S : CommRingCat.{u}} (φ : R ⟶ S) (a : Γ(Spec R, ⊤)) :
    (Spec.map φ).appTop.hom a =
      (Scheme.ΓSpecIso S).inv.hom (φ.hom ((Scheme.ΓSpecIso R).hom.hom a)) := by
  rw [(Iso.eq_comp_inv _).2 (Scheme.ΓSpecIso_naturality φ)]
  rfl

/-- If `g` raises global sections to the `m`-th power, `g ^ n` (in `End Y`) raises them
to the `m ^ n`-th power. -/
theorem endPow_appTop {Y : Scheme.{u}} (g : Y ⟶ Y) (m : ℕ) (hg : ∀ a, g.appTop.hom a = a ^ m)
    (n : ℕ) (a : Γ(Y, ⊤)) : (End.of g ^ n).appTop.hom a = a ^ m ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one, End.one_def, Scheme.Hom.id_appTop]; rfl
  | succ n ih =>
    rw [pow_succ, End.mul_def, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      ih, hg, ← pow_mul, ← pow_succ]

/-- If `g` is the identity on points, so is `g ^ n` (in `End Y`). -/
theorem endPow_base {Y : Scheme.{u}} (g : Y ⟶ Y) (hg : ∀ y, g.base y = y) (n : ℕ) (y : Y) :
    (End.of g ^ n).base y = y := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, End.mul_def]
    change (End.of g ^ n).base (g.base y) = y
    rw [hg, ih]

/-- A point `Spec φ : Spec S ⟶ Spec R` is fixed by an endomorphism `g` of `Spec R` that
raises global sections to the `m`-th power iff `φ (r ^ m) = φ r` for all `r`. -/
theorem Spec_map_comp_eq_self_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) (g : Spec R ⟶ Spec R)
    (m : ℕ) (hg : ∀ a, g.appTop.hom a = a ^ m) :
    Spec.map φ ≫ g = Spec.map φ ↔ ∀ r : R, φ.hom (r ^ m) = φ.hom r := by
  have key : ∀ a : Γ(Spec R, ⊤), (Spec.map φ ≫ g).appTop.hom a =
      (Scheme.ΓSpecIso S).inv.hom (φ.hom ((Scheme.ΓSpecIso R).hom.hom a ^ m)) := fun a => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hg,
      Spec_map_appTop_apply, map_pow]
  constructor
  · intro e r
    have h := key ((Scheme.ΓSpecIso R).inv.hom r)
    rw [e, Spec_map_appTop_apply, ΓSpecIso_hom_inv_apply] at h
    have h' := congrArg (Scheme.ΓSpecIso S).hom.hom h
    rwa [ΓSpecIso_hom_inv_apply, ΓSpecIso_hom_inv_apply, eq_comm] at h'
  · intro H
    refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    rw [key, Spec_map_appTop_apply, H]

/-- The affine line `𝔸¹_F = Spec F[T]` with its structure morphism to `Spec F`. -/
noncomputable abbrev affineLineStructure (F : Type u) [Field F] :
    Spec (.of (Polynomial F)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))

/-- The `K`-point `T ↦ t` of `𝔸¹_F`. -/
noncomputable abbrev affineLinePoint (F : Type u) [Field F] {K : Type u} [Field K] [Algebra F K]
    (t : K) : Spec (.of K) ⟶ Spec (.of (Polynomial F)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval t).toRingHom)

/-- Over a finite field, `r ^ (q ^ n) = expand (q ^ n) r` for polynomials. -/
theorem pow_card_pow_eq_expand {F : Type u} [Field F] [Fintype F] (n : ℕ) (r : Polynomial F) :
    r ^ Fintype.card F ^ n = Polynomial.expand F (Fintype.card F ^ n) r := by
  induction n generalizing r with
  | zero => simp only [pow_zero, pow_one, Polynomial.expand_one]
  | succ n ih =>
    rw [pow_succ, pow_mul', Polynomial.expand_mul, FiniteField.expand_card, ← ih]

/-- `F_X^n` is the identity on points and raises global sections to the `p ^ n`-th power. -/
theorem iterateFrobenius_base_appTop (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    (∀ x : X, (X.iterateFrobenius p h n).base x = x) ∧
      ∀ a : Γ(X, ⊤), (X.iterateFrobenius p h n).appTop.hom a = a ^ p ^ n :=
  ⟨endPow_base _ (fun _ => rfl) n, endPow_appTop _ p (fun _ => rfl) n⟩

/-- `F_X^0 = 𝟙` and `F_X^1` is the absolute Frobenius. -/
theorem iterateFrobenius_zero_one (X : Scheme.{u}) (h : (p : Γ(X, ⊤)) = 0) :
    X.iterateFrobenius p h 0 = 𝟙 X ∧ X.iterateFrobenius p h 1 = X.absoluteFrobenius p h :=
  ⟨pow_zero (End.of (X.absoluteFrobenius p h)), pow_one (End.of (X.absoluteFrobenius p h))⟩

variable {F : Type u} [Field F] [Fintype F] [CharP F p]

/-- `Fr_q` is the identity on points and raises global sections to the `q`-th power,
`q = |F_q|`. -/
theorem frobeniusOver_base_appTop {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    (∀ x : X, (Scheme.frobeniusOver p s).base x = x) ∧
      ∀ a : Γ(X, ⊤), (Scheme.frobeniusOver p s).appTop.hom a = a ^ Fintype.card F := by
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  refine ⟨(iterateFrobenius_base_appTop p X _ _).1, fun a => ?_⟩
  rw [Scheme.frobeniusOver, (iterateFrobenius_base_appTop p X _ _).2, hn,
    Nat.log_pow (Fact.out : p.Prime).one_lt]

/-- `Fr_q` is `F_q`-linear: `Fr_q ≫ s = s`. In particular `Fr_q = 𝟙` on `Spec F_q`. -/
theorem frobeniusOver_comp_structure {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    Scheme.frobeniusOver p s ≫ s = s ∧ Scheme.frobeniusOver p (𝟙 (Spec (.of F))) = 𝟙 _ := by
  have hq (a : Γ(Spec (.of F), ⊤)) : a ^ Fintype.card F = a := by
    rw [← ΓSpecIso_inv_hom_apply _ a, ← map_pow, FiniteField.pow_card (K := F)]
  have lin {Y : Scheme.{u}} (t : Y ⟶ Spec (.of F)) : Scheme.frobeniusOver p t ≫ t = t :=
    ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a => by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
        (frobeniusOver_base_appTop p t).2, ← map_pow, hq]))
  exact ⟨lin s, (Category.comp_id _).symm.trans (lin _)⟩

/-- On `𝔸¹`: for any field `K` over `F_q`, the `K`-point `T ↦ t` is fixed by
`Fr_n = Fr_q ^ n` iff `t ^ (q ^ n) = t`, i.e. iff it is `F_{q^n}`-rational. -/
theorem frobeniusOver_affineLine_fixed_iff {K : Type u} [Field K] [Algebra F K] (t : K) (n : ℕ) :
    affineLinePoint F t ≫ End.asHom (End.of (Scheme.frobeniusOver p (affineLineStructure F)) ^ n) =
      affineLinePoint F t ↔ t ^ Fintype.card F ^ n = t := by
  rw [Spec_map_comp_eq_self_iff _ _ _
    (endPow_appTop _ _ (frobeniusOver_base_appTop p (affineLineStructure F)).2 n)]
  constructor
  · intro H
    simpa only [AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom, RingHom.coe_coe, map_pow,
      Polynomial.aeval_X] using H Polynomial.X
  · intro H r
    change Polynomial.aeval t (r ^ Fintype.card F ^ n) = Polynomial.aeval t r
    rw [pow_card_pow_eq_expand, Polynomial.expand_aeval, H]

/-- Non-instance: `Fr_q` is not the identity of `𝔸¹_{F_q}` (it sends `T` to `T ^ q`, `q ≥ 2`). -/
theorem frobeniusOver_affineLine_ne_id :
    Scheme.frobeniusOver p (affineLineStructure F) ≠ 𝟙 _ := by
  intro e
  have h := (frobeniusOver_base_appTop p (affineLineStructure F)).2
    ((Scheme.ΓSpecIso (.of (Polynomial F))).inv.hom Polynomial.X)
  rw [e, Scheme.Hom.id_appTop, ← map_pow] at h
  have hX : (Polynomial.X : Polynomial F) = Polynomial.X ^ Fintype.card F :=
    (ΓSpecIso_hom_inv_apply (.of (Polynomial F)) Polynomial.X).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of (Polynomial F))).hom.hom h).trans
        (ΓSpecIso_hom_inv_apply _ _))
  have h' := congrArg Polynomial.natDegree hX
  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at h'
  exact (Fintype.one_lt_card (α := F)).ne h'

end AlgebraicGeometry
