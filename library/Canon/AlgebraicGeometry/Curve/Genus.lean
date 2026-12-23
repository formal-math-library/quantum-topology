import Canon.AlgebraicGeometry.Curve.Correspondence
import Canon.AlgebraicGeometry.FunctorOfPoints.RationalPoint
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Dimension.Finrank

universe u

open CategoryTheory Opposite Order

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The scalars of a `k`-scheme on an open `U`: `k ≅ Γ(Spec k, ⊤) → Γ(X, ⊤) → Γ(X, U)`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tag 0BY7; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-genus-of-a-curve. -/
def sectionScalars (U : X.Opens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom.comp
    ((X ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- The `k`-vector space structure on the sections `Γ(M, U)` of an `𝒪_X`-module.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tag 0BY7; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-genus-of-a-curve. -/
abbrev Modules.moduleSections (M : X.Modules) (U : X.Opens) : Module k Γ(M, U) :=
  Module.compHom Γ(M, U) (sectionScalars k U)

attribute [local instance] Modules.moduleSections

/-- Restriction of sections `Γ(M, U) → Γ(M, V)`, `V ≤ U`, as a `k`-linear map.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tag 0BY7; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-genus-of-a-curve. -/
def Modules.restrictₗ (M : X.Modules) {U V : X.Opens} (h : V ≤ U) : Γ(M, U) →ₗ[k] Γ(M, V) where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' c m := by
    change M.presheaf.map _ (sectionScalars k U c • m) = sectionScalars k V c • _
    rw [Modules.map_smul]
    congr 1
    simp only [sectionScalars, RingHom.comp_apply]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

/-- The Čech `0`-cochains `∏_U Γ(M, U)`, over the affine opens `U` of `X`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
abbrev Modules.Cech0 (M : X.Modules) : Type u := ∀ U : X.affineOpens, Γ(M, U)

/-- The Čech `1`-cochains `∏_{U,V} Γ(M, U ∩ V)`, over pairs of affine opens of `X`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
abbrev Modules.Cech1 (M : X.Modules) : Type u := ∀ U V : X.affineOpens, Γ(M, U ⊓ V)

/-- The Čech differential `(δb)(U, V) = b(V)|_{U∩V} - b(U)|_{U∩V}`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
def Modules.cechD0 (M : X.Modules) : M.Cech0 →ₗ[k] M.Cech1 where
  toFun b U V := M.restrictₗ k inf_le_right (b V) - M.restrictₗ k inf_le_left (b U)
  map_add' b b' := by funext U V; simp only [Pi.add_apply, map_add]; abel
  map_smul' c b := by
    funext U V; simp only [Pi.smul_apply, smul_sub, RingHom.id_apply]
    exact congrArg₂ (· - ·) (LinearMap.map_smul _ _ _) (LinearMap.map_smul _ _ _)

/-- The Čech differential `(δc)(U, V, W) = c(V, W) - c(U, W) + c(U, V)` on `U ∩ V ∩ W`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
def Modules.cechD1 (M : X.Modules) :
    M.Cech1 →ₗ[k] ∀ U V W : X.affineOpens, Γ(M, U ⊓ V ⊓ W) where
  toFun c U V W := M.restrictₗ k (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c V W) -
    M.restrictₗ k (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c U W) +
    M.restrictₗ k inf_le_left (c U V)
  map_add' c c' := by funext U V W; simp only [Pi.add_apply, map_add]; abel
  map_smul' a c := by
    funext U V W; simp only [Pi.smul_apply, smul_sub, smul_add, RingHom.id_apply]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (LinearMap.map_smul _ _ _)
      (LinearMap.map_smul _ _ _)) (LinearMap.map_smul _ _ _)

/-- `H¹(X, M)`: Čech `1`-cocycles modulo coboundaries for the cover by all affine opens.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
abbrev Modules.CechH1 (M : X.Modules) : Type u :=
  LinearMap.ker (M.cechD1 k) ⧸
    (LinearMap.range (M.cechD0 k)).comap (LinearMap.ker (M.cechD1 k)).subtype

variable (X) in
/-- The arithmetic genus `p_a(X) = dim_k H¹(X, 𝒪_X)` (`0` if infinite-dimensional).
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tags 0BY7 and 01ED; Nicolaescu, Lectures on the Geometry of Manifolds;
Debarre, Introduction to Mori theory, Example 3.1.
Catalogue: nt-def-genus-of-a-curve. -/
def arithmeticGenus : ℕ :=
  Module.finrank k (Modules.CechH1 k (SheafOfModules.unit X.ringCatSheaf))

variable (X) in
/-- A dualizing sheaf `ω°` of a curve `X/k`: a coherent `𝒪_X`-module with a trace `t : H¹(ω°) → k`
such that for every coherent `F`, `φ ↦ t ∘ H¹(φ)` is a bijection `Hom(F, ω°) → H¹(F)^∨`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tag 0BY7; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-dualizing-sheaf. -/
structure DualizingSheaf where
  /-- The sheaf `ω°`. -/
  sheaf : X.Modules
  isFinitePresentation : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) sheaf
  /-- The trace map, on `1`-cochains. -/
  trace : sheaf.Cech1 →ₗ[k] k
  trace_cechD0 : ∀ b, trace (sheaf.cechD0 k b) = 0
  existsUnique_hom : ∀ F : X.Modules, SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F →
    ∀ l : F.Cech1 →ₗ[k] k, (∀ b, l (F.cechD0 k b) = 0) →
      ∃! φ : F ⟶ sheaf, ∀ c ∈ LinearMap.ker (F.cechD1 k), l c = trace fun U V ↦ φ.app _ (c U V)

variable {k} in
/-- The geometric genus `p_g(X) = dim_k H⁰(X, ω°)`.
Original citation: Poonen, Rational Points on Varieties, §2.5.1.
See more: Stacks Project, Tag 0BY7; Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-genus-of-a-curve. -/
def DualizingSheaf.geometricGenus (ω : DualizingSheaf k X) : ℕ := Module.finrank k Γ(ω.sheaf, ⊤)

variable (X) in
/-- The group `Div X` of Weil divisors: cycles supported on closed points.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Stacks Project, Divisors, Definitions 31.26.2, 31.26.7; Sheaves of Modules, Definition 25.9,
Lemma 25.4; Poonen, Lectures on rational points on curves; Telen, Introduction to Toric Geometry,
arXiv:2203.01690.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
def weilDivisors : AddSubgroup (AlgebraicCycle X ℤ) where
  carrier := {D | ∀ x, D x ≠ 0 → IsClosed ({x} : Set X)}
  add_mem' {D E} hD hE x h := by
    by_cases hx : D x = 0
    · exact hE x (by simpa only [ne_eq, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hx,
        zero_add] using h)
    · exact hD x hx
  zero_mem' x h := by simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, ne_eq,
    not_true_eq_false] at h
  neg_mem' {D} hD x h := hD x (by simpa only [ne_eq, Function.locallyFinsuppWithin.coe_neg,
    Pi.neg_apply, neg_eq_zero] using h)

variable (X) in
/-- The class group `Div X / (linear equivalence)`: divisors modulo the subgroup generated by the
principal divisors `div g`, `g ∈ k(X)^×` (`Scheme.principalDivisors`).
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Stacks Project, Divisors, Definitions 31.26.2, 31.26.7; Sheaves of Modules, Definition 25.9,
Lemma 25.4; Poonen, Lectures on rational points on curves; Telen, Introduction to Toric Geometry,
arXiv:2203.01690.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
abbrev WeilDivisorClassGroup [IsIntegral X] [IsLocallyNoetherian X] : Type u :=
  weilDivisors X ⧸ (principalDivisors X).addSubgroupOf (weilDivisors X)

/-- A line bundle: an `𝒪_X`-module locally free of rank one.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Stacks Project, Divisors, Definitions 31.26.2, 31.26.7; Sheaves of Modules, Definition 25.9,
Lemma 25.4; Poonen, Lectures on rational points on curves; Telen, Introduction to Toric Geometry,
arXiv:2203.01690.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
def Modules.IsLineBundle (M : X.Modules) : Prop :=
  ∃ q : SheafOfModules.LocalGeneratorsData.{u} (R := X.ringCatSheaf) M,
    q.IsLocallyFreeData ∧ ∀ i, Nonempty (Unique (q.generators i).I)

variable (X) in
/-- `Pic X`: the isomorphism classes of line bundles on `X`, as a quotient of the line bundles
among the `𝒪_X`-modules by isomorphism.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Stacks Project, Divisors, Definitions 31.26.2, 31.26.7; Sheaves of Modules, Definition 25.9,
Lemma 25.4; Poonen, Lectures on rational points on curves; Telen, Introduction to Toric Geometry,
arXiv:2203.01690.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
def Picard : Type (u + 1) :=
  Quotient ((isIsomorphicSetoid X.Modules).comap
    (Subtype.val : {M : X.Modules // M.IsLineBundle} → _))

/-- The sections `{g ∈ k(X) | g = 0 ∨ div g + D ≥ 0 on U}` of `O(D)` over `U`.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
def divisorSections [IsIntegral X] [IsLocallyNoetherian X] (D : AlgebraicCycle X ℤ) (U : X.Opens) :
    Set X.functionField :=
  {g | g ≠ 0 → ∀ x ∈ U, 0 ≤ ord g x + D x}

/-- An isomorphism `M ≅ O(D)`: additive bijections `Γ(M, U) ≅ Γ(O(D), U)` for nonempty `U`,
`Γ(X, U)`-linear and compatible with restriction.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-weil-divisor-group-and-picard-group. -/
structure Modules.DivisorSheafIso [IsIntegral X] [IsLocallyNoetherian X] (M : X.Modules)
    (D : AlgebraicCycle X ℤ) where
  /-- The identification of sections, as elements of `k(X)`. -/
  toFun (U : X.Opens) : Γ(M, U) → X.functionField
  mem (U : X.Opens) (s : Γ(M, U)) : toFun U s ∈ divisorSections D U
  bijective (U : X.Opens) [Nonempty U] :
    Function.Bijective fun s ↦ (⟨toFun U s, mem U s⟩ : divisorSections D U)
  map_add (U : X.Opens) (s t : Γ(M, U)) : toFun U (s + t) = toFun U s + toFun U t
  map_smul (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (s : Γ(M, U)) :
    toFun U (a • s) = X.germToFunctionField U a * toFun U s
  map_restrict (U V : X.Opens) (h : V ≤ U) [Nonempty V] (s : Γ(M, U)) :
    toFun V (M.presheaf.map (homOfLE h).op s) = toFun U s

variable (X) in
/-- The degree `deg D = Σ_P n_P [κ(P) : k]` of a cycle on a quasi-compact `k`-scheme: Canon's
`Scheme.degree` (`Canon.AlgebraicGeometry.Curve.Correspondence`).
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-degree-of-a-divisor-2. -/
abbrev divisorDegree [CompactSpace X] : AlgebraicCycle X ℤ →+ ℤ :=
  degree k X

variable (X) in
/-- The `k`-vector space structure on `k(X)`, through `k → Γ(X, ⊤) → k(X)`.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-degree-of-a-divisor-2. -/
abbrev functionFieldModule [IsIntegral X] : Module k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  Module.compHom _ ((X.germToFunctionField ⊤).hom.comp (sectionScalars k ⊤))

attribute [local instance] functionFieldModule

/-- `Γ(X, O(D))`, the Riemann–Roch space of `D`, as a `k`-subspace of `k(X)`.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-degree-of-a-divisor-2. -/
def riemannRochSpace [IsIntegral X] [IsLocallyNoetherian X] (D : AlgebraicCycle X ℤ) :
    Submodule k X.functionField :=
  Submodule.span k (divisorSections D ⊤)

/-- `ℓ(D) = dim_k H⁰(X, O(D))` (`0` if infinite-dimensional).
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-degree-of-a-divisor-2. -/
def ell [IsIntegral X] [IsLocallyNoetherian X] (D : AlgebraicCycle X ℤ) : ℕ :=
  Module.finrank k (riemannRochSpace k D)

variable {k} in
/-- `K` is a canonical divisor for the dualizing sheaf `ω°`: a divisor with `ω° ≅ O(K)`.
Original citation: Poonen, Rational Points on Varieties, §2.5.3.
See more: Telen, Introduction to Toric Geometry, arXiv:2203.01690, §5.4.
Catalogue: nt-def-canonical-divisor-2. -/
def DualizingSheaf.IsCanonicalDivisor [IsIntegral X] [IsLocallyNoetherian X]
    (ω : DualizingSheaf k X) (K : AlgebraicCycle X ℤ) : Prop :=
  K ∈ weilDivisors X ∧ Nonempty (ω.sheaf.DivisorSheafIso K)

end AlgebraicGeometry.Scheme
