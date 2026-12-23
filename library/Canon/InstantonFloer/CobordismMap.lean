/-
The chain map that counts the solutions over a cobordism of links with an arc in the 3-sphere,
and the map on singular instanton homology that it induces.
-/
import Canon.InstantonFloer.CobordismSign

/-!
# The map induced by a cobordism on singular instanton homology

Let `Γ₁` and `Γ₀` be links with an arc in the 3-sphere, with auxiliary data `a₁`, `a₀`, and let
`S` be a cobordism between them in `ℝ × S³` with data `c` and an almost complex structure `j`.
For framings `τ₁` and `τ₀` of the two base points, which together with `j` give the
I-orientation, each point `[A]` of a regular zero-dimensional moduli space of solutions gives an
isomorphism `ε[A] : ℤΛ(β₁) → ℤΛ(β₀)`, and their sum is a homomorphism `m` of the chain groups.

A generator of `ℤΛ(β)` is represented by an oriented critical point `(β, o', o)`.  If `A` has
the sign `σ` for the framings `o₁` and `o₀` of its two ends, then `ε[A]` carries
`(β₁, τ₁, o₁)` to `σ (β₀, τ₀, o₀)`.  So `A` carries a chain `c = ε (β₁, τ₁, o₁)`, with `ε` a
sign, to `ε σ (β₀, τ₀, o₀)`.  Written like this the count only depends on the chain, and `m` is
defined on the chain group.

The moduli space is the union of those of all isomorphism classes `z` of singular bundle data and
limits.  When `S` has no closed component, all of them are seen in the bundle data of `c`; when it
has some, the bundle data may differ from those of `c` near them, by other monopole charges.

## Main definitions

* `SingularInstanton.countHom`: a signed count of points between oriented critical points, as a
  homomorphism of chain groups.
* `SingularInstanton.IsClosedPart S T`, `SingularInstanton.HasNoClosedComponent S`: the union `T` of
  the closed components of a surface, and the surfaces without such components.
* `SingularInstanton.CobordismData.bundles c T`: the data `c` with the singular bundle data that
  differ from those of `c` near `T`.
* `SingularInstanton.CobordismData.fullModuliSpace c T β₁ β₀ d`: the moduli space of all classes
  `z`.
* `SingularInstanton.baseFramings a J`: the framings of the base point of auxiliary data.
* `SingularInstanton.CobordismData.complexOrientation c j A b₁ b₀`: the orientation of a linearised
  operator that an almost complex structure gives.
* `SingularInstanton.cobordismChainMap c j τ₁ τ₀`: the chain map `m` of the cobordism.
* `SingularInstanton.IsChainHom`, `SingularInstanton.inducedHom`: homomorphisms that commute
  with two differentials, and the induced maps of homology.
* `SingularInstanton.cobordismMap c j τ₁ τ₀`: the map of the cobordism on homology.
-/

open scoped Quaternion
open Metric

noncomputable section

namespace SingularInstanton

section Count

variable {P Q X : Type} {R₁ : AddSubgroup (P →₀ ℤ)} {R₀ : AddSubgroup (Q →₀ ℤ)}
  (N : P → Q → X → ℤ → Prop)

/-- In quotients of two groups of combinations of generators, the number of points `x` that carry
the class `c` to the class `z`: there are a sign `ε`, generators `p` and `q`, and an integer `σ`
such that `N p q x σ`, `c` is `ε` times the class of `p` and `z` is `ε σ` times the class of
`q`.  It is zero if there are infinitely many such points. -/
def signedCount (c : (P →₀ ℤ) ⧸ R₁) (z : (Q →₀ ℤ) ⧸ R₀) : ℕ :=
  Nat.card {x : X // ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q x σ ∧
    c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
    z = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀)}

/-- Reversing both classes does not change the count: each point carries `-c` to `-z` when it
carries `c` to `z`. -/
theorem signedCount_neg (c : (P →₀ ℤ) ⧸ R₁) (z : (Q →₀ ℤ) ⧸ R₀) :
    signedCount N (-c) (-z) = signedCount N c z := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor <;> rintro ⟨ε, p, q, σ, hN, hc, hz⟩ <;> refine ⟨-ε, p, q, σ, hN, ?_, ?_⟩
  · rw [Units.val_neg, neg_zsmul, ← hc, neg_neg]
  · rw [Units.val_neg, neg_mul, neg_zsmul, ← hz, neg_neg]
  · rw [Units.val_neg, neg_zsmul, ← hc]
  · rw [Units.val_neg, neg_mul, neg_zsmul, ← hz]

/-- The sum of the images of the class `c` over the points that `SingularInstanton.signedCount`
counts: the classes `z`, each taken as many times as there are points that carry `c` to it.  It
is zero if infinitely many classes `z` occur. -/
def signedSum (c : (P →₀ ℤ) ⧸ R₁) : (Q →₀ ℤ) ⧸ R₀ :=
  ∑ᶠ z, signedCount N c z • z

/-- The sum of the images of the opposite class is the opposite sum. -/
theorem signedSum_neg (c : (P →₀ ℤ) ⧸ R₁) :
    (signedSum N (-c) : (Q →₀ ℤ) ⧸ R₀) = -signedSum N c := by
  unfold signedSum
  rw [← finsum_neg_distrib]
  refine (finsum_eq_of_bijective Neg.neg neg_involutive.bijective fun z => ?_).symm
  rw [signedCount_neg, neg_nsmul]

end Count

section Hom

variable {V : Set ℍ[ℝ]} {G : Gram} {M : Form} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ}
  {θ : Form} {Q X : Type} {R₀ : AddSubgroup (Q →₀ ℤ)}
  (N : Generator V G M f v θ → Q → X → ℤ → Prop)

/-- The count on combinations of oriented critical points: `p` goes to the sum of the images of
its class. -/
def countingHom : (Generator V G M f v θ →₀ ℤ) →+ (Q →₀ ℤ) ⧸ R₀ :=
  Finsupp.liftAddHom fun p => zmultiplesHom _
    (signedSum N (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G M f v θ))

/-- The count on a multiple of an oriented critical point. -/
theorem countingHom_single (p : Generator V G M f v θ) (k : ℤ) :
    (countingHom N (Finsupp.single p k) : (Q →₀ ℤ) ⧸ R₀) =
      k • signedSum N (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G M f v θ) := by
  simp [countingHom]

/-- The count vanishes on the relations among oriented critical points. -/
theorem relations_le_ker_countingHom :
    relations V G M f v θ ≤ (countingHom (R₀ := R₀) N).ker := by
  refine (AddSubgroup.closure_le _).2 fun x hx => ?_
  have key : ∀ (p q : Generator V G M f v θ) (ε : ℤ),
      x = Finsupp.single p 1 - Finsupp.single q ε → (ε = 1 ∨ ε = -1) →
      countingHom (R₀ := R₀) N x = 0 := by
    rintro p q ε rfl hε
    have hpq : (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G M f v θ) =
        ε • (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G M f v θ) := by
      rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one,
        QuotientAddGroup.eq, neg_add_eq_sub, ← neg_mem_iff, neg_sub]
      exact AddSubgroup.subset_closure hx
    rw [map_sub, countingHom_single, countingHom_single, one_zsmul, hpq]
    rcases hε with rfl | rfl
    · rw [one_zsmul, one_zsmul, sub_self]
    · rw [neg_one_zsmul, neg_one_zsmul, signedSum_neg, sub_self]
  rcases hx with ⟨p, q, s', s, -, hne, hs', hs, rfl⟩ | ⟨p, q, g, -, -, -, -, rfl⟩
  · refine key p q (s' * s) rfl ?_
    rcases hs'.eq_zero_or with h1 | h1 | h1 <;> rcases hs.eq_zero_or with h2 | h2 | h2 <;>
      simp_all
  · exact key p q 1 rfl (Or.inl rfl)

/-- The signed count of points as a homomorphism on the chain group: it carries the class of an
oriented critical point to the sum of the images of that class. -/
def countHom : Chain V G M f v θ →+ (Q →₀ ℤ) ⧸ R₀ :=
  QuotientAddGroup.lift _ _ (relations_le_ker_countingHom N)

/-- The value of the count on a multiple of an oriented critical point. -/
theorem countHom_single (p : Generator V G M f v θ) (k : ℤ) :
    (countHom N (QuotientAddGroup.mk (Finsupp.single p k)) : (Q →₀ ℤ) ⧸ R₀) =
      k • signedSum N (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G M f v θ) := by
  simp [countHom, countingHom_single]

end Hom

variable {n₁ n₀ : ℕ}

/-- The set `T` is the union of the closed components of the surface `S` in `ℝ × S³`: the points of
`S` whose component is bounded, so that it runs out to neither of the two ends. -/
def IsClosedPart (S T : Set (ℝ × ℍ[ℝ])) : Prop :=
  T = {p ∈ S | Bornology.IsBounded (connectedComponentIn S p)}

/-- The surface `S` in `ℝ × S³` has no closed component: each of its components runs out to one of
the two ends. -/
def HasNoClosedComponent (S : Set (ℝ × ℍ[ℝ])) : Prop :=
  IsClosedPart S ∅

/-- The framings of the base point of the auxiliary data `a`, for the orientations of the vector
field `J`: the framings that give one of the two orientations `Λ̄(θ)` of the connection `θ` that is
the base point. -/
def baseFramings {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    (a : AuxData Γ M) (J : TangentField Γ.link) : Set (Border PairPath PairPath) :=
  ⋃₀ endOrientations a J a.basepoint

variable {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])}

/-- The data `c` with other singular bundle data: those that agree with the bundle data of `c` away
from a neighbourhood of `T`, a union of components of the surface, which meets no other component,
with the same sheet, metric and secondary perturbations. -/
def CobordismData.bundles (c : CobordismData S a₁ a₀) (T : Set (ℝ × ℍ[ℝ])) :
    Set (CobordismData S a₁ a₀) :=
  {c' | c'.sheet = c.sheet ∧ c'.metric = c.metric ∧ c'.secondary₁ = c.secondary₁ ∧
    c'.secondary₀ = c.secondary₀ ∧ ∃ r, S ∩ thickening r T ⊆ T ∧ ∀ t x, (t, x) ∉ thickening r T →
      (c'.model t).1 x = (c.model t).1 x ∧ ∀ k, (c'.model t).2 k x = (c.model t).2 k x}

/-- For a surface without closed component the data `c` are the only ones. -/
theorem CobordismData.bundles_empty (c : CobordismData S a₁ a₀) : c.bundles ∅ = {c} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨rfl, rfl, rfl, rfl, 0, by simp, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
  rintro ⟨⟩ ⟨h1, h2, h3, h4, r, -, h⟩
  have h5 : _ = c.model := funext fun t => Prod.ext (funext fun x => (h t x (by simp)).1)
    (funext fun k => funext fun x => (h t x (by simp)).2 k)
  obtain ⟨⟩ := c
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- **The moduli space** `M(W, S, P; β₁, β₀)_d` over the cobordism with the data `c`, the union
of the spaces `M_z` of all isomorphism classes `z` of singular bundle data and limits.  Along the
closed components of the surface, whose union is `T`, a class may have other monopole charges than
the bundle data of `c`; without closed components this is `CobordismData.moduliSpace`.  A point is
a gauge class of connections over the complement of the surface and the sheet, so isomorphic bundle
data show the same points. -/
def CobordismData.fullModuliSpace (c : CobordismData S a₁ a₀) (T : Set (ℝ × ℍ[ℝ])) (β₁ β₀ : Form)
    (d : ℤ) : Set (Set PairPath) :=
  ⋃ c' ∈ c.bundles T, c'.moduliSpace β₁ β₀ d

/-- **The orientation of the determinant line of `D_A` that an almost complex structure `j` gives**,
for a connection `A` over the cobordism with the data `c`: the linearised operator `D_A` with gauge
fixing is homotopic to the complex linear operator of `j`, whose complex orientation gives that of
`D_A`.  On the ends the homotopy stops at the limits of `A`.  So for framings `b₁` and `b₀` of the
operators of these limits it is the set of the framings `b` of `D_A` such that transport carries `b`
followed by `b₁` to a complex framing followed by `b₀`.  By the orientations of the determinant
lines themselves this is `SingularInstanton.CobordismData.mem_complexOrientation_iff_exists_ray`.
In this way `j` orients the moduli spaces, and for the connection `A_θ` between the base points it
gives an I-orientation: `SingularInstanton.CobordismData.complexOrientation_mem_orientations`, for
tame perturbations.  For the connection `A_θ`, an orthogonal `j` and tame perturbations the homotopy
from the linearised operator to `∂̄ + ∂̄*` gives the same orientation:
`SingularInstanton.CobordismData.complexOrientation_baseConnection`.

See more: kronheimer-mrowka-unknot-detector p.65
See more: kronheimer-mrowka-unknot-detector p.62
Convention: `W = ℝ × S³` with its ends, and trivial `φ`; `j` is meant orthogonal for the metric; an orientation of a determinant line is a class of framings of relative sign `1`, and `b₁`, `b₀` stand for theirs; complex framing first. -/
def CobordismData.complexOrientation (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀) (A : PairPath)
    (b₁ b₀ : Border PairPath PairPath) : Set (Border PairPath PairPath) :=
  {b | (cobordismSpaces c.complement c.metric).IsFraming
      (cobordismOperator c.complement c.metric c.perturbation A) b ∧
    c.HasProductSign j A {b} {b₁} {b₀} 1}

/-- The chain map `m : C(S³, K₁) → C(S³, K₀)` of a cobordism,

`m = ∑_{β₁, β₀} ∑_{[A] ∈ M₀(W, S, P; β₁, β₀)} ε[A]`,

for the regular data `c`, the I-orientation of the almost complex structure `j`, whose curve is
`S`, and the framings `τ₁`, `τ₀` of the base points.  The `[A]` are the points of the moduli spaces
`M₀(W, S, P; β₁, β₀)` of dimension zero between critical points of the two ends
(`CobordismData.fullModuliSpace`, with `T` the union of the closed components of `S`); `ε[A]` takes
`(β₁, τ₁, b₁)` to `σ (β₀, τ₀, b₀)`, `σ` the sign of `A`, formed with the bundle data of `A`, for
this I-orientation and the orientations of the framings, generators with other framings being plus
or minus these.

Convention: §5.1 on `W = ℝ × S³`, so `φ` is trivial; `S` is orientable, a complex curve of `j`, orthogonal for the metric; `j` and framed base points give the I-orientation; bundles that differ along closed components of `S` all count (p.38); infinite counts give 0; data of the ends are tame, else a default. 

Infinite counts give zero; `SingularInstanton.CobordismData.exists_cobordismChainMap_eq_sum` shows
that `m` is a finite sum over the `[A]`, for tame perturbations and `S` without closed component, as
in the cube of resolutions, and
`SingularInstanton.CobordismData.existsUnique_isCobordismSign_of_isTame` that each `[A]` has one
sign.  For such data `m` commutes with the differentials
(`SingularInstanton.CobordismData.isChainHom_of_isTame`). With closed components finiteness is not
proved.

See more: kronheimer-mrowka-unknot-detector p.65
See more: kronheimer-mrowka-unknot-detector p.40
See more: kronheimer-mrowka-unknot-detector p.39 -/
def cobordismChainMap {T : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀)
    (_hT : IsClosedPart S T) (_hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse)
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) :
    FloerChain a₁ J₁ →+ FloerChain a₀ J₀ :=
  countHom fun p q O σ => p.1.2.1 = ↑τ₁ ∧ q.1.2.1 = ↑τ₀ ∧
    O ∈ c.fullModuliSpace T p.1.1 q.1.1 0 ∧ ∃ c' ∈ c.bundles T, ∃ A o₁ o₀,
      O = cobordismGaugeOrbit c'.complement A ∧ p.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧ q.1.2 ∈ o₀.1 ×ˢ o₀.2 ∧
        IsCobordismSign c' j (c'.complexOrientation j c'.baseConnection τ₁ τ₀) p.1.1 q.1.1 o₁ o₀ A σ

section Induced

variable {C₁ C₀ : Type} [AddCommGroup C₁] [AddCommGroup C₀] (D₁ : C₁ →+ C₁) (D₀ : C₀ →+ C₀)
  (m : C₁ →+ C₀)

/-- The homomorphism `m` of chain groups commutes with the differentials. -/
def IsChainHom : Prop :=
  ∀ c, D₀ (m c) = m (D₁ c)

variable {D₁ D₀ m}

/-- A chain homomorphism carries cycles to cycles. -/
theorem IsChainHom.map_cycle_mem (h : IsChainHom D₁ D₀ m) (c : D₁.ker) :
    m (c : C₁) ∈ D₀.ker := by
  rw [AddMonoidHom.mem_ker, h, show D₁ (c : C₁) = 0 from c.2, map_zero]

/-- A chain homomorphism as a map from the cycles to the classes of cycles. -/
def IsChainHom.cycleHom (h : IsChainHom D₁ D₀ m) : D₁.ker →+ homologyOfBoundary D₀ :=
  (QuotientAddGroup.mk' _).comp ((m.comp D₁.ker.subtype).codRestrict D₀.ker h.map_cycle_mem)

/-- A chain homomorphism carries boundaries to boundaries. -/
theorem IsChainHom.range_le_ker (h : IsChainHom D₁ D₀ m) :
    D₁.range.addSubgroupOf D₁.ker ≤ h.cycleHom.ker := by
  intro c hc
  obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1 hc)
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ⟨m x, ?_⟩)
  rw [h, hx]
  rfl

variable (D₁ D₀ m)

/-- The map of homology that a homomorphism `m` of chain groups induces when it commutes with
the differentials: the class of a cycle `c` goes to the class of `m c`.  The value is zero when
`m` does not commute with the differentials. -/
def inducedHom : homologyOfBoundary D₁ →+ homologyOfBoundary D₀ :=
  open Classical in
  if h : IsChainHom D₁ D₀ m then QuotientAddGroup.lift _ h.cycleHom h.range_le_ker else 0

end Induced

/-- The map on singular instanton homology that a cobordism of links with an arc in the 3-sphere
induces, `I(W, S, P) : I(S³, K₁) → I(S³, K₀)`: the map that the chain map
`SingularInstanton.cobordismChainMap` induces in homology.  It depends on the auxiliary data of the
two ends, on the data `c` of the cobordism and on the almost complex structure `j`, which orients
the moduli spaces.

Convention: §5.1, `W = ℝ × S³`, so `φ` is trivial: one arc; `S` orientable, complex for `j`, I-oriented by it and framed base points (p.64); 0 as a default if `m` is no chain map (p.40: for regular data it is one; proved for tame data if `S` has no closed component, else not); ends tame, for others a default. 

The surface is a complex curve of `j`, so it is orientable: this is the functor of section 5.1 of
the source, in which the almost complex structure fixes the signs.  The groups of that section are
formed without base points.  A framing `τ` of the base point `θ` gives one of its two orientations
`Λ̄(θ)`, and this identifies the group of `j` with the group used here, whose generators carry an
orientation in `Λ(β) = Λ̄(θ) Λ̄(β)`; the opposite orientation of one base point gives the opposite
map.  For the links `K♯` of two classical links it is the map `I♯(K₁) → I♯(K₀)` of their unreduced
groups.

The chain map commutes with the differentials, so that the default value of
`SingularInstanton.inducedHom` is not taken, when the perturbations are tame and the surface has no
closed component: this is `SingularInstanton.CobordismData.isChainHom_of_isTame`. If the data are
regular as well, the class of a cycle goes to the class of its image under the chain map
(`SingularInstanton.CobordismData.cobordismMap_mk`), and a product cobordism with data that are
constant in time, `j` orthogonal for the metric, gives the identity
(`SingularInstanton.CobordismData.IsProduct.cobordismMap_eq_id_of_isOrthogonal`).

See more: kronheimer-mrowka-unknot-detector p.65
See more: kronheimer-mrowka-unknot-detector p.40 -/
def cobordismMap {T : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀)
    (hT : IsClosedPart S T) (hreg : ∀ c' ∈ c.bundles T, c'.IsTransverse)
    (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) :
    FloerHomology ⟨M₁, a₁.isSingularModel⟩ a₁ J₁ →+
      FloerHomology ⟨M₀, a₀.isSingularModel⟩ a₀ J₀ :=
  inducedHom (floerDifferential a₁ J₁) (floerDifferential a₀ J₀)
    (cobordismChainMap c j hT hreg τ₁ τ₀)

end SingularInstanton
