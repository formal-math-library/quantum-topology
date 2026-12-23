import Canon.AlgebraicGeometry.Morphisms.Birational
import Canon.AlgebraicGeometry.Perverse.Semismall
import Canon.AlgebraicGeometry.Perverse.IntersectionCohomology
import Canon.AlgebraicGeometry.RationalMap.Basic
import Canon.AlgebraicGeometry.Toric.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace MvPolynomial

variable (σ : Type*) (k : Type*) [Field k]

/-- The `k`-points of the Hilbert scheme `(𝔸^σ)^{[n]}` of `n` points on affine space: the ideals
`I ⊆ k[x_i : i ∈ σ]` with `dim_k k[x_i]/I = n`, i.e. the zero-dimensional subschemes of length
`n`. The source's `(ℂ²)^{[n]}` is `σ = Fin 2`, `k = ℂ`; `(𝔸^σ)^{[0]} = {⊤}` is a point.
The scheme itself is `AlgebraicGeometry.AffineSpace.HilbertScheme`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 62, prose).
Catalogue: rt-con-hilbert-scheme-points. -/
def hilbertSchemePoints (n : ℕ) : Set (Ideal (MvPolynomial σ k)) :=
  {I | Module.rank k (MvPolynomial σ k ⧸ I) = n}

variable {σ k}

/-- The multiplicity `n_x(I) = dim_k (k[x_i]/I)_{m_x}` of the subscheme `V(I)` at the `k`-point
`x`: the dimension of the localisation of `k[x_i]/I` away from the polynomials not vanishing at
`x` (`0` when `x ∉ V(I)`, `0` if the localisation is infinite-dimensional).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 63, prose).
Catalogue: rt-con-hilbert-chow-morphism. -/
noncomputable def hilbertChowMultiplicity [IsAlgClosed k] (I : Ideal (MvPolynomial σ k))
    (x : σ → k) : ℕ :=
  Module.finrank k (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ k ⧸ I)
    (@Ideal.primeCompl _ _ (RingHom.ker (eval x)) (RingHom.ker_isPrime _))))

/-- The Hilbert–Chow cycle `Z(I) = ∑ₖ n_k p_k` of an ideal, for `k` algebraically closed: the
0-cycle (multiset of `k`-points) in which each point `x` occurs with multiplicity
`dim_k (k[x_i]/I)_{m_x}`. On `hilbertSchemePoints σ k n` it is the Hilbert–Chow map
`π : (𝔸^σ)^{[n]} → (𝔸^σ)^{(n)}`, `I ↦ Z(I)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 63, prose).
Catalogue: rt-con-hilbert-chow-morphism. -/
noncomputable def hilbertChowCycle [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) :
    Multiset (σ → k) :=
  ∑ᶠ x, hilbertChowMultiplicity I x • {x}

end MvPolynomial

namespace Nat.Partition

variable {n : ℕ} (ν : n.Partition) (S : Type*)

/-- `S^(ν) = ∏ᵢ S^{(aᵢ)}` for `ν = 1^{a₁} 2^{a₂} ⋯ n^{aₙ}`: one symmetric power
`S^{(aᵢ)}` for each part size `i` of `ν`, `aᵢ` the number of parts equal to `i`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 64, prose).
Catalogue: rt-con-normalization-closure-partition-stratum-intersection-complex. -/
abbrev SymProd : Type _ := ∀ i : ν.parts.toFinset, Sym S (ν.parts.count (i : ℕ))

/-- The natural finite map `ν̂ : S^(ν) → S^{(n)}`, `(D_i)ᵢ ↦ ∑ᵢ i · D_i`, onto the
closure of the stratum `S_(ν)` of cycles with multiplicity pattern `ν`; it is the
normalisation of that closure. Only the map of underlying sets is realised.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 64, prose).
Catalogue: rt-con-normalization-closure-partition-stratum-intersection-complex. -/
def stratumNormalization (D : ν.SymProd S) : Sym S n :=
  Sym.mk (∑ i : ν.parts.toFinset, (i : ℕ) • (D i : Multiset S)) (by
    rw [Multiset.card_sum]
    simp only [Multiset.card_nsmul, Sym.card_coe]
    refine (Finset.sum_coe_sort ν.parts.toFinset (fun i => i * ν.parts.count i)).trans ?_
    conv_rhs => rw [← ν.parts_sum, Finset.sum_multiset_count]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])

end Nat.Partition

namespace MvPowerSeries

open Matrix

variable (k : Type*) [Field k] {d : ℕ}

/-- The linear change of variables `xᵢ ↦ ∑ⱼ gᵢⱼ xⱼ` of `k[[x_1, …, x_d]]` given by
`g ∈ GL_d(k)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
noncomputable def linearSubst (g : GL (Fin d) k) :
    MvPowerSeries (Fin d) k →ₐ[k] MvPowerSeries (Fin d) k :=
  substAlgHom (a := fun i => ∑ j, (g : Matrix (Fin d) (Fin d) k) i j • X j)
    (hasSubst_of_constantCoeff_zero fun i => by
      simp only [map_sum, constantCoeff_smul, constantCoeff_X, smul_zero,
        Finset.sum_const_zero])

/-- The invariant ring `k[[x_1, …, x_d]]^G` of a subgroup `G ≤ GL_d(k)` acting by linear
substitution.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
noncomputable def linearInvariants (G : Subgroup (GL (Fin d) k)) :
    Subalgebra k (MvPowerSeries (Fin d) k) :=
  ⨅ g ∈ G, AlgHom.equalizer (linearSubst k g) (AlgHom.id k _)

end MvPowerSeries

/-- A (complete local) `k`-algebra `R` is a finite quotient singularity over `k` if
`R ≃ₐ[k] k[[x_1, …, x_d]]^G` for some `d` and some finite `G ≤ GL_d(k)` (the formal germ of
`k^d/G` at the origin); `G = 1` is allowed, so smooth germs count.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
def IsFiniteQuotientSingularity (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R] :
    Prop :=
  ∃ (d : ℕ) (G : Subgroup (GL (Fin d) k)), Finite G ∧
    Nonempty (R ≃ₐ[k] MvPowerSeries.linearInvariants k G)

namespace AlgebraicGeometry

/-- The `k`-algebra structure `k ≅ Γ(Spec k) → Γ(X) → 𝒪_{X,x}` on the stalks of a scheme
`X` over `Spec k`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
noncomputable def stalkAlgebraMap {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (x : X.left) : k →+* X.left.presheaf.stalk x :=
  (X.left.presheaf.germ ⊤ x trivial).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

/-- A scheme `X` locally of finite type over `Spec k`, `k` algebraically closed, has (at worst)
finite quotient singularities (is `ℚ`-smooth) if at every closed point `x` the complete local ring
`Ô_{X,x}` is, as a `k`-algebra, a finite quotient singularity `k[[x_1, …, x_d]]^G`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
def HasFiniteQuotientSingularities (k : Type u) [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] : Prop :=
  ∀ x : X.left, IsClosed ({x} : Set X.left) →
    letI := (stalkAlgebraMap X x).toAlgebra
    IsFiniteQuotientSingularity k
      (AdicCompletion (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x))
        (X.left.presheaf.stalk x))

/-- A toric resolution `f : X̃ → X` of toric varieties over `k` (algebraically closed) with the
same split torus `T_N`: `f` is `T_N`-equivariant, birational and proper, and `X̃` has finite
quotient singularities. The source's toric varieties are complex and projective, so its maps are
proper anyway; a `ToricVariety` need not be complete, so properness is a condition here.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, prose (p. 51).
Catalogue: rt-def-toric-resolution. -/
def IsToricResolution (k : Type u) [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (X' X : ToricVariety k N) (f : X'.X ⟶ X.X) : Prop :=
  letI := X'.action
  letI := X.action
  haveI := X'.locallyOfFiniteType
  IsModHom (splitTorus k N) f ∧ f.left.IsBirational ∧ IsProper f.left ∧
    HasFiniteQuotientSingularities k X'.X

namespace HilbertSchemeOfPoints

variable {X B : Scheme.{u}} {p : X ⟶ B} (H : HilbertSchemeOfPoints p)

/-- The length `dim_{κ(s)} Γ(𝒟_s)` of the fibre `𝒟_s` of the universal family `𝒟 → Σ`
of the Hilbert scheme of points `Σ` at a point `s` (`0` if infinite).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 62, prose).
Catalogue: rt-con-hilbert-scheme-points. -/
noncomputable def fiberLength (s : H.carrier) : ℕ :=
  letI := (((H.family.arrow ≫ pullback.fst H.toBase p).fiberToSpecResidueField s).appTop.hom.comp
    (Scheme.ΓSpecIso (H.carrier.residueField s)).inv.hom).toAlgebra
  Module.finrank (H.carrier.residueField s)
    Γ((H.family.arrow ≫ pullback.fst H.toBase p).fiber s, ⊤)

/-- The length-`n` piece `Σₙ ⊆ Σ` of the Hilbert scheme of points: an open and closed
subscheme whose points are exactly those over which the universal family has fibres of length `n`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 62, prose).
Catalogue: rt-con-hilbert-scheme-points. -/
structure LengthPiece (n : ℕ) where
  /-- The scheme `Σₙ`. -/
  carrier : Scheme.{u}
  /-- The inclusion `Σₙ ↪ Σ`. -/
  ι : carrier ⟶ H.carrier
  isOpenImmersion : IsOpenImmersion ι
  isClosedImmersion : IsClosedImmersion ι
  range_eq : Set.range ι = {s | H.fiberLength s = n}

end HilbertSchemeOfPoints

/-- The Hilbert scheme `(𝔸^σ_k)^{[n]}` of `n` points on affine space (the source's
`(ℂ²)^{[n]}` is `σ = Fin 2`, `k = ℂ`): the Hilbert scheme of points `Σ` of
`𝔸^σ_k ↘ Spec k` together with its length-`n` piece. Its `k`-points are
`MvPolynomial.hilbertSchemePoints σ k n`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 62, prose).
Catalogue: rt-con-hilbert-scheme-points. -/
structure AffineSpace.HilbertScheme (σ k : Type u) [Field k] (n : ℕ) where
  /-- The Hilbert scheme of points `Σ` of `𝔸^σ_k`. -/
  hilb : HilbertSchemeOfPoints (𝔸(σ; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  /-- Its length-`n` piece `(𝔸^σ_k)^{[n]} ⊆ Σ`. -/
  piece : hilb.LengthPiece n

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] [HasTerminal C] {D : C → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] (F : FourFunctorFormalism C D) (Λ : D (⊤_ C)) {Ñ N : C}
  (p : Ñ ⟶ N) (d : ℤ)

/-- The Springer sheaf `p_* Λ_Ñ[d]` on `N`, `Λ_Ñ` the pullback of `Λ` along `Ñ → pt` (for
the Springer resolution `p : Ñ → N`, `Λ = ℚ` and `d = dim Ñ`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose (p. 60).
Catalogue: rt-con-springer-correspondence. -/
noncomputable def springerSheaf : D N :=
  (F.pushforward p).obj ((shiftFunctor (D Ñ) d).obj ((F.pullback (terminal.from Ñ)).obj Λ))

/-- The Springer correspondence for `p : Ñ → N` and the Weyl group `W`: an action of `W` on
`p_* Λ_Ñ[d]` whose extension `ℚ[W] → End_{D_N}(p_* Λ_Ñ[d])` is an algebra isomorphism.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.2, prose (p. 60).
Catalogue: rt-con-springer-correspondence. -/
structure SpringerCorrespondence (W : Type*) [Group W] [Linear ℚ (D N)] where
  /-- The action `W → End(p_* Λ_Ñ[d])`. -/
  action : W →* End (F.springerSheaf Λ p d)
  /-- `ℚ[W] → End(p_* Λ_Ñ[d])` is bijective. -/
  bijective_lift :
    Function.Bijective (MonoidAlgebra.lift ℚ (End (F.springerSheaf Λ p d)) W action)

end CategoryTheory.Triangulated.FourFunctorFormalism
