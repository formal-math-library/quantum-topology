import Canon.AlgebraicTopology.Spectrum.Symmetric.Module

universe u

open CategoryTheory Opposite OnePoint Topology

namespace SymmetricRingSpectrum

/-- A left action of the symmetric ring spectrum `R` on the symmetric spectrum `X` (a left
`R`-module structure on `X`): based maps `aₙ,ₘ : Rₙ ∧ Xₘ → Xₙ₊ₘ` (indexed by `k` with `n + m = k`),
`Σₙ × Σₘ`-equivariant, associative, `a(µ(x, y), z) = a(x, a(y, z))`, and unital,
`a₀,ₘ(ι₀, z) = z`, whose restriction along `ι₁` is the structure map of `X`,
`χ_{m,1} · σₘ(z, t) = a₁,ₘ(ι₁ t, z)`.
See more: Schwede, Symmetric spectra, Example 3.41.
Catalogue: ht-con-endomorphism-ring-spectrum-2. -/
@[ext] structure LeftAction (R : SymmetricRingSpectrum.{u}) (X : SymmetricSpectrum.{u}) where
  a : ∀ n m k, n + m = k → R.R n → X.X m → X.X k
  kcont_a : ∀ n m k h, KContinuous.{u} fun p : R.R n × X.X m => a n m k h p.1 p.2
  a_base_left : ∀ n m k h z, a n m k h (R.base n) z = X.base k
  a_base_right : ∀ n m k h x, a n m k h x (X.base m) = X.base k
  a_equivariant : ∀ n m k (h : n + m = k) γ τ x z, a n m k h (R.act n γ x) (X.act m τ z) =
    X.act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ))) (a n m k h x z)
  a_assoc : ∀ n m p x y z, a (n + m) p (n + m + p) rfl (R.μ n m (n + m) rfl x y) z =
    a n (m + p) (n + m + p) (Nat.add_assoc n m p).symm x (a m p (m + p) rfl y z)
  a_unit : ∀ m z, a 0 m m (Nat.zero_add m) (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) z = z
  a_σ : ∀ m z t, X.act (m + 1) (Equiv.Perm.blockShuffle m 1) (X.σ m z t) =
    a 1 m (m + 1) (Nat.add_comm 1 m) (R.ι₁ t) z

variable {S R : SymmetricRingSpectrum.{u}} {X : SymmetricSpectrum.{u}}

/-- The left `S`-action on `X` obtained from a left `R`-action by restriction along a ring map
`f : S → R`, `s · z = f(s) · z`.
See more: Schwede, Symmetric spectra, Example 3.41.
Catalogue: ht-con-endomorphism-ring-spectrum-2. -/
def LeftAction.comap (f : S ⟶ R) (A : LeftAction R X) : LeftAction S X where
  a n m k h x z := A.a n m k h (f.f n x) z
  kcont_a n m k h := ContinuousGeneratedBy.comp (A.kcont_a n m k h)
    ((((f.f n).continuous.comp continuous_fst).prodMk continuous_snd).continuousGeneratedBy)
  a_base_left n m k h z := by rw [f.f_base]; exact A.a_base_left n m k h z
  a_base_right n m k h x := A.a_base_right n m k h _
  a_equivariant n m k h γ τ x z := by rw [f.f_act]; exact A.a_equivariant n m k h γ τ _ z
  a_assoc n m p x y z := by rw [f.f_μ]; exact A.a_assoc _ _ _ _ _ _
  a_unit m z := by rw [f.f_ι₀]; exact A.a_unit m z
  a_σ m z t := by rw [f.f_ι₁]; exact A.a_σ m z t

end SymmetricRingSpectrum

namespace SymmetricSpectrum

open SymmetricRingSpectrum

/-- The functor `R ↦ {left R-module structures on X}` on symmetric ring spectra, contravariant by
restriction along ring maps. Schwede's `End(X)` represents it.
See more: Schwede, Symmetric spectra, Example 3.41.
Catalogue: ht-con-endomorphism-ring-spectrum-2. -/
def leftActions (X : SymmetricSpectrum.{u}) : SymmetricRingSpectrum.{u}ᵒᵖ ⥤ Type u where
  obj R := LeftAction R.unop X
  map f := TypeCat.ofHom fun A => A.comap f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The endomorphism ring spectrum `End(X) = Hom(X, X)` of a symmetric spectrum `X`, with product
the composition of endomorphisms: the symmetric ring spectrum through which every left action
`R ∧ X → X` factors uniquely, `Ring(R, End(X)) ≅ LeftAction R X` naturally in `R`. Here it is the
representing object of `leftActions X`, which Schwede's construction shows to exist for every `X`.
See more: Schwede, Symmetric spectra, Example 3.41.
Catalogue: ht-con-endomorphism-ring-spectrum-2. -/
noncomputable def endomorphismRingSpectrum (X : SymmetricSpectrum.{u})
    [(leftActions X).IsRepresentable] : SymmetricRingSpectrum.{u} :=
  (leftActions X).reprX

end SymmetricSpectrum
