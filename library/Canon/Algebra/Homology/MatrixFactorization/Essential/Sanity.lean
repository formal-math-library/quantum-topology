import Canon.Algebra.Homology.MatrixFactorization.Essential
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic

universe u

open CategoryTheory

noncomputable section

namespace MatrixFactorization

namespace EssentialSanity

variable {R : Type u} [CommRing R] {w : R}

/-- The rank-one factorization `R --x--> R --y--> R` of `w = x y`. -/
abbrev rankOne (x y : R) (h : x * y = w) : MatrixFactorization.{u} R w :=
  ⟨{ X₀ := ModuleCat.of R R
     X₁ := ModuleCat.of R R
     d₀ := x • LinearMap.id
     d₁ := y • LinearMap.id
     d₁_comp_d₀ := LinearMap.ext fun a => show y • x • a = w • a by rw [smul_smul, mul_comm, h]
     d₀_comp_d₁ := LinearMap.ext fun a => show x • y • a = w • a by rw [smul_smul, h] },
    Module.Free.self R, Module.Free.self R⟩

variable (R w) in
/-- The trivial factorization `R --1--> R --w--> R`. -/
abbrev trivialOne : MatrixFactorization.{u} R w := rankOne 1 w (one_mul w)

variable (R w) in
/-- The trivial factorization `R --w--> R --1--> R`. -/
abbrev trivialW : MatrixFactorization.{u} R w := rankOne w 1 (mul_one w)

variable (R) in
/-- The `(R, 0)`-factorization `R --0--> R --0--> R`. -/
abbrev zeroDiff : MatrixFactorization.{u} R 0 := rankOne 0 0 (mul_zero 0)

variable (R w) in
/-- The zero factorization `0 --0--> 0 --0--> 0`. -/
abbrev zeroMF : MatrixFactorization.{u} R w :=
  ⟨{ X₀ := ModuleCat.of R PUnit.{u + 1}
     X₁ := ModuleCat.of R PUnit.{u + 1}
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := LinearMap.ext fun _ => rfl
     d₀_comp_d₁ := LinearMap.ext fun _ => rfl },
    inferInstanceAs (Module.Free R PUnit.{u + 1}), inferInstanceAs (Module.Free R PUnit.{u + 1})⟩

/-- The isomorphism `M ≅ M ⊕ 0`, `x ↦ (x, 0)`. -/
def isoDirectSumZero (M : MatrixFactorization.{u} R w) : M ≅ directSum M (zeroMF R w) :=
  ObjectProperty.isoMk _
    { hom := ⟨LinearMap.inl R M.obj.X₀ (zeroMF R w).obj.X₀,
        LinearMap.inl R M.obj.X₁ (zeroMF R w).obj.X₁,
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      inv := ⟨LinearMap.fst R M.obj.X₀ (zeroMF R w).obj.X₀,
        LinearMap.fst R M.obj.X₁ (zeroMF R w).obj.X₁,
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      hom_inv_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      inv_hom_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) }

/-- The isomorphism `M ≅ 0 ⊕ M`, `x ↦ (0, x)`. -/
def isoZeroDirectSum (M : MatrixFactorization.{u} R w) : M ≅ directSum (zeroMF R w) M :=
  ObjectProperty.isoMk _
    { hom := ⟨LinearMap.inr R (zeroMF R w).obj.X₀ M.obj.X₀,
        LinearMap.inr R (zeroMF R w).obj.X₁ M.obj.X₁,
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      inv := ⟨LinearMap.snd R (zeroMF R w).obj.X₀ M.obj.X₀,
        LinearMap.snd R (zeroMF R w).obj.X₁ M.obj.X₁,
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      hom_inv_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      inv_hom_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) }

/-- `φ.hom ∘ φ.inv = id` on degree-zero components. -/
theorem inv_hom_f₀ {M N : MatrixFactorization.{u} R w} (φ : M ≅ N) (x : N.obj.X₀) :
    φ.hom.hom.f₀ (φ.inv.hom.f₀ x) = x :=
  LinearMap.congr_fun (congrArg (fun f : N ⟶ N => f.hom.f₀) φ.inv_hom_id) x

/-- `φ.inv ∘ φ.hom = id` on degree-zero components. -/
theorem hom_inv_f₀ {M N : MatrixFactorization.{u} R w} (φ : M ≅ N) (x : M.obj.X₀) :
    φ.inv.hom.f₀ (φ.hom.hom.f₀ x) = x :=
  LinearMap.congr_fun (congrArg (fun f : M ⟶ M => f.hom.f₀) φ.hom_inv_id) x

/-- `φ.hom ∘ φ.inv = id` on degree-one components. -/
theorem inv_hom_f₁ {M N : MatrixFactorization.{u} R w} (φ : M ≅ N) (x : N.obj.X₁) :
    φ.hom.hom.f₁ (φ.inv.hom.f₁ x) = x :=
  LinearMap.congr_fun (congrArg (fun f : N ⟶ N => f.hom.f₁) φ.inv_hom_id) x

/-- If `E ≅ A ⊕ B` and `E` has zero differential, so do `A` and `B`. -/
theorem d_directSum_eq_zero {E A B : MatrixFactorization.{u} R w} (φ : E ≅ directSum A B)
    (h₀ : E.obj.d₀ = 0) (h₁ : E.obj.d₁ = 0) :
    (∀ a, A.obj.d₀ a = 0) ∧ (∀ a, A.obj.d₁ a = 0) ∧ (∀ b, B.obj.d₀ b = 0) ∧
      (∀ b, B.obj.d₁ b = 0) := by
  have k₀ : ∀ y, (directSum A B).obj.d₀ y = 0 := fun y => by
    have c := LinearMap.congr_fun φ.hom.hom.comm₀ (φ.inv.hom.f₀ y)
    simp only [LinearMap.comp_apply, h₀, LinearMap.zero_apply, map_zero, inv_hom_f₀] at c
    exact c.symm
  have k₁ : ∀ y, (directSum A B).obj.d₁ y = 0 := fun y => by
    have c := LinearMap.congr_fun φ.hom.hom.comm₁ (φ.inv.hom.f₁ y)
    simp only [LinearMap.comp_apply, h₁, LinearMap.zero_apply, map_zero, inv_hom_f₁] at c
    exact c.symm
  exact ⟨fun a => congrArg Prod.fst (k₀ ((a, 0) : A.obj.X₀ × B.obj.X₀)),
    fun a => congrArg Prod.fst (k₁ ((a, 0) : A.obj.X₁ × B.obj.X₁)),
    fun b => congrArg Prod.snd (k₀ ((0, b) : A.obj.X₀ × B.obj.X₀)),
    fun b => congrArg Prod.snd (k₁ ((0, b) : A.obj.X₁ × B.obj.X₁))⟩

/-- A contractible factorization with zero differential is zero (`id = h d + d h = 0`). -/
theorem eq_zero_of_isContractible {A : MatrixFactorization.{u} R w} (hA : IsContractible A)
    (h₀ : ∀ a, A.obj.d₀ a = 0) (h₁ : ∀ b, A.obj.d₁ b = 0) :
    (∀ a : A.obj.X₀, a = 0) ∧ ∀ b : A.obj.X₁, b = 0 := by
  obtain ⟨h⟩ := hA
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have c := LinearMap.congr_fun h.eq₀ a
    change a - 0 = h.h₁ (A.obj.d₀ a) + A.obj.d₁ (h.h₀ a) at c
    rwa [h₀, h₁, map_zero, add_zero, sub_zero] at c
  · have c := LinearMap.congr_fun h.eq₁ b
    change b - 0 = h.h₀ (A.obj.d₁ b) + A.obj.d₀ (h.h₁ b) at c
    rwa [h₀, h₁, map_zero, add_zero, sub_zero] at c

/-- A factorization with zero differential has no contractible summands. -/
theorem hasNoContractibleSummand_of_d_eq_zero (E : MatrixFactorization.{u} R w)
    (h₀ : E.obj.d₀ = 0) (h₁ : E.obj.d₁ = 0) : HasNoContractibleSummand E := by
  rintro A B ⟨φ⟩ hA
  obtain ⟨k₀, k₁, -, -⟩ := d_directSum_eq_zero φ h₀ h₁
  obtain ⟨z₀, z₁⟩ := eq_zero_of_isContractible hA k₀ k₁
  exact ⟨⟨fun a a' => (z₀ a).trans (z₀ a').symm⟩, ⟨fun b b' => (z₁ b).trans (z₁ b').symm⟩⟩

variable (R w) in
/-- `R --1--> R --w--> R` is contractible for every `w`, via the homotopy `h = (0, id)`.
Catalogue: qt-def-contractible-matrix-factorization-sanity-1. -/
theorem isContractible_trivialOne : IsContractible (trivialOne R w) :=
  show Nonempty (Homotopy (𝟙 (trivialOne R w)) 0) from
    ⟨{ h₀ := 0
       h₁ := LinearMap.id
       eq₀ := show LinearMap.id - 0 =
           LinearMap.id ∘ₗ ((1 : R) • LinearMap.id) + (w • LinearMap.id) ∘ₗ 0 by simp
       eq₁ := show LinearMap.id - 0 =
           0 ∘ₗ (w • LinearMap.id) + ((1 : R) • LinearMap.id) ∘ₗ LinearMap.id by simp }⟩

variable (R w) in
/-- The other trivial factorization `R --w--> R --1--> R` is contractible, via `h = (id, 0)`.
Catalogue: qt-def-contractible-matrix-factorization-sanity-2. -/
theorem isContractible_trivialW : IsContractible (trivialW R w) :=
  show Nonempty (Homotopy (𝟙 (trivialW R w)) 0) from
    ⟨{ h₀ := LinearMap.id
       h₁ := 0
       eq₀ := show LinearMap.id - 0 =
           0 ∘ₗ (w • LinearMap.id) + ((1 : R) • LinearMap.id) ∘ₗ LinearMap.id by simp
       eq₁ := show LinearMap.id - 0 =
           LinearMap.id ∘ₗ ((1 : R) • LinearMap.id) + (w • LinearMap.id) ∘ₗ 0 by simp }⟩

variable (R) in
/-- Over a nonzero ring, `R --0--> R --0--> R` is not contractible (`id = h·0 + 0·h` fails).
Catalogue: qt-def-contractible-matrix-factorization-sanity-3. -/
theorem not_isContractible_zeroDiff [Nontrivial R] : ¬ IsContractible (zeroDiff R) := by
  intro hc
  obtain ⟨h⟩ := hc
  have e := LinearMap.congr_fun h.eq₀ (1 : R)
  change (1 : R) - 0 = h.h₁ ((0 : R) • (1 : R)) + (0 : R) • h.h₀ (1 : R) at e
  simp at e

variable (R) in
/-- `R --0--> R --0--> R` has no contractible summands (although it is a nonzero direct sum).
Catalogue: qt-def-essential-summand-m-es-of-a-factorization-sanity-1. -/
theorem hasNoContractibleSummand_zeroDiff : HasNoContractibleSummand (zeroDiff R) :=
  hasNoContractibleSummand_of_d_eq_zero _ (zero_smul R LinearMap.id) (zero_smul R LinearMap.id)

variable (R w) in
/-- Over a nonzero ring, `R --1--> R --w--> R` has a contractible summand (itself, in `M ⊕ 0`).
Catalogue: qt-def-essential-summand-m-es-of-a-factorization-sanity-2. -/
theorem not_hasNoContractibleSummand_trivialOne [Nontrivial R] :
    ¬ HasNoContractibleSummand (trivialOne R w) := fun hN => by
  obtain ⟨hs, -⟩ :=
    hN _ _ ⟨isoDirectSumZero (trivialOne R w)⟩ (isContractible_trivialOne R w)
  exact one_ne_zero (@Subsingleton.elim R hs 1 0)

variable (R w) in
/-- The contractible `R --1--> R --w--> R` has an essential decomposition with `M_es = 0`.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization-sanity-3. -/
theorem exists_essentialDecomposition_trivialOne :
    ∃ D : EssentialDecomposition (trivialOne R w),
      Subsingleton D.essentialSummand.obj.X₀ ∧ Subsingleton D.essentialSummand.obj.X₁ :=
  ⟨{ essentialSummand := zeroMF R w
     contractibleSummand := trivialOne R w
     iso := isoZeroDirectSum _
     hasNoContractibleSummand := hasNoContractibleSummand_of_d_eq_zero _ rfl rfl
     isContractible := isContractible_trivialOne R w },
    inferInstanceAs (Subsingleton PUnit), inferInstanceAs (Subsingleton PUnit)⟩

variable (R) in
/-- Over a nonzero ring, no essential decomposition of `R --0--> R --0--> R` has `M_es⁰ = 0`.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization-sanity-4. -/
theorem not_subsingleton_essentialSummand_zeroDiff [Nontrivial R]
    (D : EssentialDecomposition (zeroDiff R)) : ¬ Subsingleton D.essentialSummand.obj.X₀ := by
  intro hs
  obtain ⟨-, -, k₀, k₁⟩ :=
    d_directSum_eq_zero D.iso (zero_smul R LinearMap.id) (zero_smul R LinearMap.id)
  obtain ⟨z₀, -⟩ := eq_zero_of_isContractible D.isContractible k₀ k₁
  have e : D.iso.hom.hom.f₀ (1 : R) = D.iso.hom.hom.f₀ 0 := by
    rw [map_zero]
    exact Prod.ext (Subsingleton.elim _ _) (z₀ _)
  have e' := congrArg D.iso.inv.hom.f₀ e
  rw [hom_inv_f₀, hom_inv_f₀] at e'
  exact one_ne_zero e'

variable (R w) in
/-- Degenerate: the essential decomposition `C ≅ 0 ⊕ C` of the contractible
`C = R --1--> R --w--> R`, with `M_es = 0` (the zero factorization on `PUnit`) and `M_c = C`. -/
def essentialDecompositionTrivialOne : EssentialDecomposition (trivialOne R w) where
  essentialSummand := zeroMF R w
  contractibleSummand := trivialOne R w
  iso := isoZeroDirectSum _
  hasNoContractibleSummand := hasNoContractibleSummand_of_d_eq_zero _ rfl rfl
  isContractible := isContractible_trivialOne R w

/-- Degenerate: the instance above at `R = ℤ`, `w = 2` (`ℤ --1--> ℤ --2--> ℤ ≅ 0 ⊕ itself`). -/
def essentialDecompositionTrivialOneInt : EssentialDecomposition (trivialOne ℤ 2) :=
  essentialDecompositionTrivialOne ℤ 2

namespace KoszulModel

/-- If `α : R → P` has a section `β` (`α ∘ β = id`) over a ring without zero divisors,
then `P = 0` or `β (α 1) = 1` (`β (α 1)` is an idempotent of `R`, hence `0` or `1`). -/
theorem forall_eq_zero_or_eq_one [NoZeroDivisors R] {P : Type*} [AddCommGroup P] [Module R P]
    (α : R →ₗ[R] P) (β : P →ₗ[R] R) (hαβ : ∀ p, α (β p) = p) :
    (∀ p : P, p = 0) ∨ β (α 1) = 1 := by
  have hid : β (α 1) * β (α 1) = β (α 1) := by
    calc β (α 1) * β (α 1) = β (α 1) • β (α 1) := (smul_eq_mul _ _).symm
      _ = β (α (β (α 1) • (1 : R))) := by rw [map_smul, map_smul]
      _ = β (α (β (α 1))) := by rw [smul_eq_mul, mul_one]
      _ = β (α 1) := by rw [hαβ]
  have h' : β (α 1) * (β (α 1) - 1) = 0 := by rw [mul_sub, mul_one, hid, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · left
    intro p
    have e1 : β (α (β p)) = β p * β (α 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [hαβ, h0, mul_zero] at e1
    calc p = α (β p) := (hαβ p).symm
      _ = α 0 := by rw [e1]
      _ = 0 := map_zero α
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The potential `w = x y` in `R = ℚ[x, y]`. -/
def xyPotential : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1

/-- `1 ∉ (x, y)` in `ℚ[x, y]`: the constant coefficient of `x a + y b` is `0`. -/
theorem x_mul_add_y_mul_ne_one (a b : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.X 0 * a + MvPolynomial.X 1 * b ≠ 1 :=
  fun e => by simpa using congrArg MvPolynomial.constantCoeff e

section Summand

variable {L A B : MatrixFactorization.{u} R w}

/-- `fst ∘ φ.hom` in degree zero. -/
def proj₀ (φ : L ≅ directSum A B) : L.obj.X₀ →ₗ[R] A.obj.X₀ :=
  LinearMap.fst R A.obj.X₀ B.obj.X₀ ∘ₗ φ.hom.hom.f₀

/-- `fst ∘ φ.hom` in degree one. -/
def proj₁ (φ : L ≅ directSum A B) : L.obj.X₁ →ₗ[R] A.obj.X₁ :=
  LinearMap.fst R A.obj.X₁ B.obj.X₁ ∘ₗ φ.hom.hom.f₁

/-- `φ.inv ∘ inl` in degree zero. -/
def incl₀ (φ : L ≅ directSum A B) : A.obj.X₀ →ₗ[R] L.obj.X₀ :=
  φ.inv.hom.f₀ ∘ₗ LinearMap.inl R A.obj.X₀ B.obj.X₀

/-- `φ.inv ∘ inl` in degree one. -/
def incl₁ (φ : L ≅ directSum A B) : A.obj.X₁ →ₗ[R] L.obj.X₁ :=
  φ.inv.hom.f₁ ∘ₗ LinearMap.inl R A.obj.X₁ B.obj.X₁

/-- `proj₀ ∘ incl₀ = id` (`fst ∘ φ.hom ∘ φ.inv ∘ inl = fst ∘ inl`). -/
theorem proj₀_incl₀ (φ : L ≅ directSum A B) (a : A.obj.X₀) : proj₀ φ (incl₀ φ a) = a :=
  congrArg Prod.fst (inv_hom_f₀ φ ((a, 0) : A.obj.X₀ × B.obj.X₀))

/-- `proj₀` intertwines the differentials: `d_A (proj₀ r) = proj₁ (d_L r)`. -/
theorem d₀_proj₀ (φ : L ≅ directSum A B) (r : L.obj.X₀) :
    A.obj.d₀ (proj₀ φ r) = proj₁ φ (L.obj.d₀ r) :=
  (congrArg Prod.fst (LinearMap.congr_fun φ.hom.hom.comm₀ r)).symm

/-- `incl₀` intertwines the differentials: `incl₀ (d_A v) = d_L (incl₁ v)`. -/
theorem incl₀_d₁ (φ : L ≅ directSum A B) (v : A.obj.X₁) :
    incl₀ φ (A.obj.d₁ v) = L.obj.d₁ (incl₁ φ v) := by
  have e : ((A.obj.d₁ v, 0) : A.obj.X₀ × B.obj.X₀) =
      (directSum A B).obj.d₁ ((v, 0) : A.obj.X₁ × B.obj.X₁) :=
    Prod.ext rfl (map_zero B.obj.d₁).symm
  exact (congrArg φ.inv.hom.f₀ e).trans
    (LinearMap.congr_fun φ.inv.hom.comm₁ ((v, 0) : A.obj.X₁ × B.obj.X₁))

/-- A contractible factorization with `A⁰ = 0` has `A¹ = 0` (`b = h d b + d h b = 0`). -/
theorem subsingleton_X₁_of_isContractible (hA : IsContractible A) [Subsingleton A.obj.X₀] :
    Subsingleton A.obj.X₁ := by
  obtain ⟨k⟩ := hA
  have hb : ∀ c : A.obj.X₁, c = 0 := fun c => by
    have e := LinearMap.congr_fun k.eq₁ c
    change c - 0 = k.h₀ (A.obj.d₁ c) + A.obj.d₀ (k.h₁ c) at e
    rw [Subsingleton.elim (A.obj.d₁ c) 0, Subsingleton.elim (k.h₁ c) 0, map_zero, map_zero,
      add_zero, sub_zero] at e
    exact e
  exact ⟨fun b b' => (hb b).trans (hb b').symm⟩

end Summand

/-- The rank-one factorization `R --x--> R --y--> R` of `w = x y` over a ring without zero
divisors has no contractible summand as soon as `1 ∉ (x, y)` (Khovanov–Rozansky p. 24–25: the
rank-one factorization is nontrivial when `a₀, a₁ ∈ m`). Given `{x, y} ≅ A ⊕ B` with `A`
contractible, the idempotent `e = incl₀ (proj₀ 1)` of `R` is `0` — then `A⁰ = 0` and `A¹ = 0` by
the contracting homotopy — or `1`, which transports the homotopy to `1 = x c₁ + y c₀`.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
theorem hasNoContractibleSummand_rankOne [NoZeroDivisors R] (x y : R) (h : x * y = w)
    (hxy : ∀ a b : R, x * a + y * b ≠ 1) : HasNoContractibleSummand (rankOne x y h) := by
  rintro A B ⟨φ⟩ hA
  rcases forall_eq_zero_or_eq_one (proj₀ φ) (incl₀ φ) (proj₀_incl₀ φ) with hz | he
  · have : Subsingleton A.obj.X₀ := ⟨fun p q => (hz p).trans (hz q).symm⟩
    exact ⟨this, subsingleton_X₁_of_isContractible hA⟩
  · exfalso
    obtain ⟨k⟩ := hA
    have e1 := LinearMap.congr_fun k.eq₀ (proj₀ φ (1 : R))
    change proj₀ φ (1 : R) - 0 =
      k.h₁ (A.obj.d₀ (proj₀ φ (1 : R))) + A.obj.d₁ (k.h₀ (proj₀ φ (1 : R))) at e1
    rw [sub_zero] at e1
    have e2 := congrArg (incl₀ φ) e1
    rw [he, map_add, d₀_proj₀, incl₀_d₁] at e2
    have e3 : proj₁ φ ((rankOne x y h).obj.d₀ (1 : R)) = x • proj₁ φ (1 : R) :=
      map_smul (proj₁ φ) x (1 : R)
    rw [e3, map_smul, map_smul] at e2
    have e4 : (1 : R) = x * (incl₀ φ (k.h₁ (proj₁ φ (1 : R))) : R) +
        y * (incl₁ φ (k.h₀ (proj₀ φ (1 : R))) : R) := e2
    exact hxy _ _ e4.symm

/-- The swap isomorphism `M ⊕ N ≅ N ⊕ M` of factorizations, `(m, n) ↦ (n, m)`. -/
def swapIso (M N : MatrixFactorization.{u} R w) : directSum M N ≅ directSum N M :=
  ObjectProperty.isoMk _
    { hom := ⟨(LinearMap.snd R M.obj.X₀ N.obj.X₀).prod (LinearMap.fst R M.obj.X₀ N.obj.X₀),
        (LinearMap.snd R M.obj.X₁ N.obj.X₁).prod (LinearMap.fst R M.obj.X₁ N.obj.X₁),
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      inv := ⟨(LinearMap.snd R N.obj.X₀ M.obj.X₀).prod (LinearMap.fst R N.obj.X₀ M.obj.X₀),
        (LinearMap.snd R N.obj.X₁ M.obj.X₁).prod (LinearMap.fst R N.obj.X₁ M.obj.X₁),
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      hom_inv_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      inv_hom_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) }

/-- The Koszul factorization `{x, y}`: `R --x--> R --y--> R` over `R = ℚ[x, y]`, `w = x y`
(Khovanov–Rozansky p. 14; the nontrivial rank-one factorization of the Example on p. 24). -/
def koszulXY : MatrixFactorization.{0} (MvPolynomial (Fin 2) ℚ) xyPotential :=
  rankOne (MvPolynomial.X 0) (MvPolynomial.X 1) rfl

/-- `{x, y}` has no contractible summand.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
theorem hasNoContractibleSummand_koszulXY : HasNoContractibleSummand koszulXY :=
  hasNoContractibleSummand_rankOne (MvPolynomial.X 0) (MvPolynomial.X 1) rfl
    x_mul_add_y_mul_ne_one

/-- `M = {x, y} ⊕ {1, xy}` over `ℚ[x, y]`: a rank-two factorization of `w = x y` with a
contractible summand `{1, xy} = R --1--> R --xy--> R` (factorization (6), p. 23) and the
essential summand `{x, y}`. -/
def koszulXYPlusTrivial : MatrixFactorization.{0} (MvPolynomial (Fin 2) ℚ) xyPotential :=
  directSum koszulXY (trivialOne (MvPolynomial (Fin 2) ℚ) xyPotential)

/-- Example: the essential decomposition `M ≅ M_es ⊕ M_c` of `M = {x, y} ⊕ {1, xy}` over
`ℚ[x, y]`, `w = xy`: `M_es = {x, y}` (rank one, no contractible summand), `M_c = {1, xy}`
(contractible, nonzero), and the isomorphism is the identity of the direct sum.
Khovanov–Rozansky, Matrix factorizations and link homology I, §3, Corollary 3 and the Example of
p. 24.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
def koszulXYEssentialDecomp_prepWitness : EssentialDecomposition koszulXYPlusTrivial where
  essentialSummand := koszulXY
  contractibleSummand := trivialOne (MvPolynomial (Fin 2) ℚ) xyPotential
  iso := Iso.refl _
  hasNoContractibleSummand := hasNoContractibleSummand_koszulXY
  isContractible := isContractible_trivialOne _ _

/-- Check: the essential summand of the model is `{x, y}`, whose `d₀` is multiplication by `x`. -/
theorem koszulXYEssentialDecomp_prepWitness_d₀ (a : MvPolynomial (Fin 2) ℚ) :
    koszulXYEssentialDecomp_prepWitness.essentialSummand.obj.d₀ a = MvPolynomial.X 0 * a :=
  rfl

/-- Check: `M` itself has a contractible summand (`{1, xy}`, nonzero), so `M_es ≠ M`:
`HasNoContractibleSummand M` fails.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
theorem not_hasNoContractibleSummand_koszulXYPlusTrivial :
    ¬ HasNoContractibleSummand koszulXYPlusTrivial := fun hN => by
  obtain ⟨hs, -⟩ := hN _ _ ⟨swapIso koszulXY (trivialOne _ xyPotential)⟩
    (isContractible_trivialOne _ _)
  exact one_ne_zero (@Subsingleton.elim (MvPolynomial (Fin 2) ℚ) hs 1 0)

end KoszulModel

end EssentialSanity

end MatrixFactorization

namespace MatrixFactorization

namespace EssentialSanity

/-- `ℤ --0--> ℤ --0--> ℤ` is not contractible: `1 = h (0 · 1) + 0 · h 1` fails in `ℤ`.
Catalogue: qt-def-contractible-matrix-factorization. -/
theorem not_isContractible_intZeroDiff :
    ¬ IsContractible (⟨{ X₀ := ModuleCat.of ℤ ℤ
                         X₁ := ModuleCat.of ℤ ℤ
                         d₀ := 0
                         d₁ := 0
                         d₁_comp_d₀ := by simp
                         d₀_comp_d₁ := by simp },
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0) := by
  intro hc
  obtain ⟨z₀, -⟩ := eq_zero_of_isContractible hc (fun _ => rfl) (fun _ => rfl)
  exact one_ne_zero (z₀ (1 : ℤ))

/-- `ℤ --0--> ℤ --0--> ℤ` has no contractible summand, although it is not the zero factorization.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
theorem hasNoContractibleSummand_intZeroDiff :
    HasNoContractibleSummand (⟨{ X₀ := ModuleCat.of ℤ ℤ
                                 X₁ := ModuleCat.of ℤ ℤ
                                 d₀ := 0
                                 d₁ := 0
                                 d₁_comp_d₀ := by simp
                                 d₀_comp_d₁ := by simp },
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0) :=
  hasNoContractibleSummand_of_d_eq_zero _ rfl rfl

/-- Every essential decomposition of `ℤ --0--> ℤ --0--> ℤ` has a nonzero essential summand: the
contractible summand has zero differential, hence is zero, so `M_es⁰ ≅ ℤ`.
Catalogue: qt-def-essential-summand-m-es-of-a-factorization. -/
theorem not_subsingleton_essentialSummand_intZeroDiff :
    ∀ D : EssentialDecomposition (⟨{ X₀ := ModuleCat.of ℤ ℤ
                                     X₁ := ModuleCat.of ℤ ℤ
                                     d₀ := 0
                                     d₁ := 0
                                     d₁_comp_d₀ := by simp
                                     d₀_comp_d₁ := by simp },
      Module.Free.self ℤ, Module.Free.self ℤ⟩ : MatrixFactorization.{0} ℤ 0),
      ¬ Subsingleton D.essentialSummand.obj.X₀ := by
  intro D hs
  obtain ⟨-, -, k₀, k₁⟩ := d_directSum_eq_zero D.iso rfl rfl
  obtain ⟨z₀, -⟩ := eq_zero_of_isContractible D.isContractible k₀ k₁
  have e : D.iso.hom.hom.f₀ (1 : ℤ) = D.iso.hom.hom.f₀ 0 := by
    rw [map_zero]
    exact Prod.ext (Subsingleton.elim _ _) (z₀ _)
  have e' := congrArg D.iso.inv.hom.f₀ e
  rw [hom_inv_f₀, hom_inv_f₀] at e'
  exact one_ne_zero e'

end EssentialSanity

end MatrixFactorization
