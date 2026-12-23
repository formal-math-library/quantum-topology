import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The plane without the origin

Over a field `k`, the complement `D(x) ∪ D(y)` of the origin in the plane `Spec k[x, y]` is a
scheme on which every regular function is a polynomial (an algebraic form of Hartogs' theorem),
and which is not affine.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.PlaneMinusOrigin

/-- Restriction of sections of a scheme along an inclusion `W ≤ V` of opens, as a ring map. -/
def res (X : Scheme.{u}) {V W : X.Opens} (h : W ≤ V) : Γ(X, V) →+* Γ(X, W) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Restricting twice is restricting once. -/
theorem res_res (X : Scheme.{u}) {V W Z : X.Opens} (h₁ : W ≤ V) (h₂ : Z ≤ W) (s : Γ(X, V)) :
    res X h₂ (res X h₁ s) = res X (h₂.trans h₁) s := by
  simp only [res, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- On an integral affine scheme, if `a ≠ 0` and `b ≠ 0` are coprime in the sense that `aⁿ ∣ f bᵐ`
forces `aⁿ ∣ f`, every regular function on `D(a) ∪ D(b)` extends uniquely to the whole scheme:
the restriction `Γ(X, ⊤) → Γ(X, D(a) ∪ D(b))` is bijective. -/
theorem res_sup_bijective (X : Scheme.{u}) [IsAffine X] [IsIntegral X] (a b : Γ(X, ⊤))
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ∀ (n m : ℕ) (f : Γ(X, ⊤)), a ^ n ∣ f * b ^ m → a ^ n ∣ f) :
    Function.Bijective (res X (le_top : X.basicOpen a ⊔ X.basicOpen b ≤ ⊤)) := by
  have hne : ∀ c : Γ(X, ⊤), c ≠ 0 → Nonempty (X.basicOpen c) := by
    intro c hc
    have h1 : X.basicOpen c ≠ ⊥ := by rwa [Ne, basicOpen_eq_bot_iff]
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp h1
    exact ⟨⟨x, hx⟩⟩
  have hinj : ∀ {W : X.Opens}, Nonempty W → Function.Injective (res X (le_top : W ≤ ⊤)) :=
    fun {W} hW => map_injective_of_isIntegral (X := X) (homOfLE (le_top : W ≤ ⊤))
  have := hne a ha
  have := hne (a * b) (mul_ne_zero ha hb)
  refine ⟨hinj ⟨⟨(Classical.arbitrary (X.basicOpen a)).1,
    Or.inl (Classical.arbitrary (X.basicOpen a)).2⟩⟩, ?_⟩
  intro s
  have la := isLocalization_away_of_isAffine a
  have lb := isLocalization_away_of_isAffine b
  obtain ⟨⟨f, _, ⟨n, rfl⟩⟩, hf⟩ :=
    IsLocalization.surj (Submonoid.powers a) (res X (le_sup_left (b := X.basicOpen b)) s)
  obtain ⟨⟨g, _, ⟨m, rfl⟩⟩, hg⟩ :=
    IsLocalization.surj (Submonoid.powers b) (res X (le_sup_right (a := X.basicOpen a)) s)
  change res X _ s * res X (X.basicOpen_le a) (a ^ n) = res X (X.basicOpen_le a) f at hf
  change res X _ s * res X (X.basicOpen_le b) (b ^ m) = res X (X.basicOpen_le b) g at hg
  have hW : X.basicOpen (a * b) ≤ X.basicOpen a := by
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hW' : X.basicOpen (a * b) ≤ X.basicOpen b := by
    rw [Scheme.basicOpen_mul]; exact inf_le_right
  have hfg : f * b ^ m = g * a ^ n := by
    apply hinj (W := X.basicOpen (a * b)) inferInstance
    have e1 := congrArg (res X hW) hf
    have e2 := congrArg (res X hW') hg
    simp only [map_mul, res_res] at e1 e2 ⊢
    rw [← e1, ← e2]
    ring
  obtain ⟨h, rfl⟩ := hab n m f ⟨g, by rw [hfg, mul_comm]⟩
  have hhg : h * b ^ m = g := by
    have : a ^ n * (h * b ^ m) = a ^ n * g := by rw [← mul_assoc, hfg, mul_comm]
    exact mul_left_cancel₀ (pow_ne_zero n ha) this
  refine ⟨h, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq₂ (F := X.sheaf)
    (homOfLE (le_sup_left (b := X.basicOpen b))) (homOfLE (le_sup_right (a := X.basicOpen a)))
    le_rfl _ _ ?_ ?_
  · change res X _ (res X _ h) = res X _ s
    rw [res_res]
    have hu : IsUnit (res X (X.basicOpen_le a) (a ^ n)) := by
      rw [map_pow]; exact (X.toRingedSpace.isUnit_res_basicOpen a).pow n
    apply hu.mul_left_cancel
    rw [mul_comm _ (res X _ s), hf, map_mul, mul_comm]
  · change res X _ (res X _ h) = res X _ s
    rw [res_res]
    have hu : IsUnit (res X (X.basicOpen_le b) (b ^ m)) := by
      rw [map_pow]; exact (X.toRingedSpace.isUnit_res_basicOpen b).pow m
    apply hu.mul_left_cancel
    rw [mul_comm _ (res X _ s), hg, ← hhg, map_mul, mul_comm]

/-- The polynomial ring `k[x, y]`, `x = X 0`, `y = X 1`. -/
abbrev R (k : Type u) [Field k] : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) k)

/-- The punctured plane `𝔸² − {0} = D(x) ∪ D(y)`, an open of the plane `𝔸² = Spec k[x, y]`. -/
def punctured (k : Type u) [Field k] : (Spec (R k)).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)

variable (k : Type u) [Field k]

/-- The punctured plane is `D(x) ∪ D(y)` for the global functions `x, y` of `𝔸²`. -/
theorem punctured_eq : punctured k =
    (Spec (R k)).basicOpen ((Scheme.ΓSpecIso (R k)).inv (MvPolynomial.X 0)) ⊔
      (Spec (R k)).basicOpen ((Scheme.ΓSpecIso (R k)).inv (MvPolynomial.X 1)) := by
  exact (congrArg₂ (· ⊔ ·) (basicOpen_eq_of_affine (R := R k) _)
    (basicOpen_eq_of_affine (R := R k) _)).symm

/-- Algebraic Hartogs for the plane: every regular function on `𝔸² − {0}` is a polynomial, once:
the restriction `Γ(𝔸², 𝒪) → Γ(𝔸² − {0}, 𝒪)` is bijective. -/
theorem res_punctured_bijective (V : (Spec (R k)).Opens) (hV : V = punctured k) :
    Function.Bijective (res (Spec (R k)) (le_top : V ≤ ⊤)) := by
  subst hV
  rw [punctured_eq]
  set e := Scheme.ΓSpecIso (R k)
  have ne : ∀ i : Fin 2, e.inv (MvPolynomial.X i) ≠ 0 := by
    intro i h
    have h' := congrArg e.hom h
    rw [Iso.inv_hom_id_apply, map_zero] at h'
    exact MvPolynomial.X_ne_zero i h'
  refine res_sup_bijective _ _ _ (ne 0) (ne 1) ?_
  intro n m f hf
  have hrel :
      IsRelPrime (MvPolynomial.X 0 ^ n : MvPolynomial (Fin 2) k) (MvPolynomial.X 1 ^ m) := by
    have hp : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := MvPolynomial.X_prime
    have h01 : IsRelPrime (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) (MvPolynomial.X 1) :=
      hp.irreducible.isRelPrime_iff_not_dvd.mpr (by rw [MvPolynomial.X_dvd_X]; decide)
    exact h01.pow_left.pow_right
  have h1 := map_dvd e.hom.hom hf
  simp only [map_mul, map_pow, Iso.inv_hom_id_apply] at h1
  have h2 := map_dvd e.inv.hom (hrel.dvd_of_dvd_mul_right h1)
  simpa only [map_pow, Iso.hom_inv_id_apply] using h2

/-- The regular functions on the plane without the origin are the polynomials in two
variables. -/
def globalSectionsIso : Γ((punctured k : Scheme), ⊤) ≅ R k :=
  (punctured k).topIso ≪≫
    (RingEquiv.ofBijective _ (res_punctured_bijective k _ rfl)).toCommRingCatIso.symm ≪≫
    Scheme.ΓSpecIso (R k)

/-- The plane without the origin is not affine: otherwise its inclusion into the plane would be
an isomorphism, whereas the origin, the point `(x, y)` of the plane, is not in its image. -/
theorem not_isAffine_punctured : ¬ IsAffine (punctured k : Scheme) := by
  intro hU
  set U := punctured k
  have hι : IsIso U.ι.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (res_punctured_bijective k _ U.ι_image_top)
  have nat := Scheme.toSpecΓ_naturality U.ι
  have : IsIso (U.ι ≫ (Spec (R k)).toSpecΓ) := by rw [nat]; infer_instance
  have : IsIso U.ι := IsIso.of_isIso_comp_right U.ι (Spec (R k)).toSpecΓ
  let m : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) k →+* k),
      RingHom.ker_isPrime _⟩
  obtain ⟨x, hx⟩ := Surjective.surj (f := U.ι) m
  have hm : U.ι x ∈ (U : Set (Spec (R k))) := U.range_ι ▸ ⟨x, rfl⟩
  rw [hx] at hm
  have hX : ∀ i : Fin 2, MvPolynomial.X i ∈ m.asIdeal := fun i =>
    RingHom.mem_ker.mpr (MvPolynomial.constantCoeff_X k i)
  rcases (TopologicalSpace.Opens.mem_sup).mp hm with h | h
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp h (hX 0)
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp h (hX 1)

end AlgebraicGeometry.PlaneMinusOrigin
