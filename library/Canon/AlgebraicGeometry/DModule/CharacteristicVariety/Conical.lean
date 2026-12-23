import Canon.AlgebraicGeometry.DModule.Kashiwara
import Canon.AlgebraicGeometry.DModule.CharacteristicVariety
import Canon.AlgebraicGeometry.DModule.SmoothStack

noncomputable section

open MvPolynomial

universe u v w

namespace DModule

variable (k : Type*) [Field k] (n : ℕ)

/-- The fibre scaling `s_λ` of `k[x, ξ]`: `x_i ↦ x_i`, `ξ_i ↦ λ ξ_i`; on `k`-points `Spec s_λ`
sends `(x, ξ)` to `(x, λξ)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
See more: Miličić, *Lectures on algebraic theory of D-modules*, remark after Lemma 7.3, p. 26.
Catalogue: rt-def-conical-variety. -/
def fibreScaling (c : k) : CotangentCoordRing k n →ₐ[k] CotangentCoordRing k n :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (fun i => C c * X (Sum.inr i)))

variable {k n}

/-- A subset `M ⊆ T*𝔸ⁿ = Spec k[x, ξ]` is conical if `(x, ξ) ∈ M` implies `(x, λξ) ∈ M` for
every `λ ∈ k` (`λ = 0` included): it is stable under `Spec` of every fibre scaling.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
See more: Miličić, *Lectures on algebraic theory of D-modules*, remark after Lemma 7.3, p. 26.
Catalogue: rt-def-conical-variety. -/
def IsConical (M : Set (PrimeSpectrum (CotangentCoordRing k n))) : Prop :=
  ∀ c : k, ∀ p ∈ M, PrimeSpectrum.comap (fibreScaling k n c).toRingHom p ∈ M

/-- The fibre scaling fixes the base coordinates `x_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
Catalogue: rt-def-conical-variety. -/
@[simp]
lemma fibreScaling_X_inl (c : k) (i : Fin n) :
    fibreScaling k n c (X (Sum.inl i)) = X (Sum.inl i) :=
  aeval_X _ _

/-- The fibre scaling multiplies the fibre coordinates `ξ_i` by `λ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
Catalogue: rt-def-conical-variety. -/
@[simp]
lemma fibreScaling_X_inr (c : k) (i : Fin n) :
    fibreScaling k n c (X (Sum.inr i)) = C c * X (Sum.inr i) :=
  aeval_X _ _

variable (k n)

/-- The projection `π : k²ⁿ → kⁿ`, `π(x, ξ) = x`, on `k`-points of `T*𝔸ⁿ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 27.
Catalogue: rt-not-projection-k-2n-k-n. -/
def cotangentProj : (Fin n ⊕ Fin n → k) →ₗ[k] (Fin n → k) :=
  LinearMap.funLeft k k Sum.inl

variable {k n} in
/-- The projection `π : T*𝔸ⁿ → 𝔸ⁿ` on prime spectra: `Spec` of `k[x] → k[x, ξ]`; on a
`k`-point `(x, ξ)` it is `x`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 27.
Catalogue: rt-not-projection-k-2n-k-n. -/
def cotangentProjSpec (p : PrimeSpectrum (CotangentCoordRing k n)) :
    PrimeSpectrum (MvPolynomial (Fin n) k) :=
  PrimeSpectrum.comap (rename (R := k) (Sum.inl : Fin n → Fin n ⊕ Fin n)).toRingHom p

variable (m : ℕ)

/-- The reordering `q : k²ⁿ × k²ᵐ → k²⁽ⁿ⁺ᵐ⁾`,
`q(x, ξ, y, η) = (x, y, ξ, η)`, identifying `T*𝔸ⁿ × T*𝔸ᵐ` with `T*𝔸ⁿ⁺ᵐ` on `k`-points: base
coordinate `j < n` is `x_j`, base coordinate `n + j` is `y_j`, and likewise for the fibre.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §9, unnumbered, p. 39, prose
(before 9.7).
Catalogue: rt-not-coordinate-reordering-map-q-products-cotangent-spaces. -/
def cotangentProdEquiv :
    ((Fin n ⊕ Fin n → k) × (Fin m ⊕ Fin m → k)) ≃ₗ[k] (Fin (n + m) ⊕ Fin (n + m) → k) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n ⊕ Fin n) (Fin m ⊕ Fin m) k k).symm.trans
    (LinearEquiv.funCongrLeft k k
      ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
        (Equiv.sumSumSumComm (Fin n) (Fin m) (Fin n) (Fin m))))

end DModule

namespace AlgebraicGeometry.cotangentBundle

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A]

variable (k A) in
/-- The fibre scaling `s_λ` of `Sym_A(Der_k A)`, the coordinate ring of `T*U`, `U = Spec A`:
`ι(D) ↦ λ ι(D)`, `A` fixed; on points `Spec s_λ` is `(x, ω) ↦ (x, λω)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
Catalogue: rt-def-conical-variety. -/
def scaling (c : k) : SymmetricAlgebra A (Derivation k A A) →ₐ[A]
    SymmetricAlgebra A (Derivation k A A) :=
  SymmetricAlgebra.lift (algebraMap k A c • SymmetricAlgebra.ι A (Derivation k A A))

/-- A subset `M` of `T*U = Spec Sym_A(Der_k A)` (`cotangentBundle k A`) is conical if
`(x, ω) ∈ M` implies `(x, λω) ∈ M` for every `λ ∈ k` (`λ = 0` included).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
Catalogue: rt-def-conical-variety. -/
def IsConical (M : Set (PrimeSpectrum (SymmetricAlgebra A (Derivation k A A)))) : Prop :=
  ∀ c : k, ∀ p ∈ M, PrimeSpectrum.comap (scaling k A c).toRingHom p ∈ M

/-- The fibre scaling multiplies `ι(D)` by `λ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §3, unnumbered, p. 85.
Catalogue: rt-def-conical-variety. -/
@[simp]
lemma scaling_ι (c : k) (D : Derivation k A A) :
    scaling k A c (SymmetricAlgebra.ι A _ D) = algebraMap k A c • SymmetricAlgebra.ι A _ D :=
  SymmetricAlgebra.lift_ι_apply _ _

variable (k) in
/-- The conormal variety `N_Z(U) ⊆ T*U` of `Z = V(I)` in `U = Spec A`: the points `(z, ω)` with
`z ∈ Z` and `ω` vanishing on `T_z Z`, cut out by `I` and by the symbols `ι(D)` (the functions
`(z, ω) ↦ ω(D_z)`) of the vector fields `D` tangent to `Z`, `D(I) ⊆ I`. This is `N_Z(U)` for
`Z` and `U` smooth with `I` the radical ideal of `Z` (`I = I(Z)`). For a non-radical `I` with the
same zero set the set can differ: for `I = (x², xy)` in `𝔸²` every field preserving `I` vanishes
at the origin, so `(0, dy)` lies in it but not in `N_Z(𝔸²)`, `Z = {x = 0}`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 88,
unnumbered (introduced before Lemma 3.3).
Catalogue: rt-def-conormal-variety. -/
def conormalVariety (I : Ideal A) : Set (PrimeSpectrum (SymmetricAlgebra A (Derivation k A A))) :=
  PrimeSpectrum.zeroLocus (algebraMap A _ '' (I : Set A) ∪
    SymmetricAlgebra.ι A _ '' {D : Derivation k A A | ∀ a ∈ I, D a ∈ I})

end AlgebraicGeometry.cotangentBundle

namespace IsLocalRing

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [IsLocalRing R] [Algebra k R]
  {S : Type w} [CommRing S] [IsLocalRing S] [Algebra k S]

/-- The natural projection `p_x : T*_x X → T*_x Y` for a closed subvariety `Y ⊆ X` through `x`,
given by the surjective stalk map `φ : 𝒪_{X,x} → 𝒪_{Y,x}` (local since onto), on
`T*_x = 𝔪/𝔪²`: `[f] ↦ [f|_Y]`, the transpose of `T_x Y ⊆ T_x X` (`tangentMap φ`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, unnumbered, prose before
Theorem 6.8.
Catalogue: rt-con-natural-projection-cotangent-spaces-along-smooth-closed-subv. -/
def cotangentProjection (φ : R →ₐ[k] S) (hφ : Function.Surjective φ) :
    CotangentSpace R →ₗ[k] CotangentSpace S :=
  letI : IsLocalHom φ :=
    ⟨fun a ha => (IsLocalHom.of_surjective φ.toRingHom hφ).map_nonunit a ha⟩
  cotangentMap φ

end IsLocalRing
