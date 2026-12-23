/-
Tests for the Milnor torsion of a finite CW complex.
-/
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.AlgebraicTopology.ReidemeisterTorsion.Sanity
import Canon.EulerStructure.FundamentalFamily.Sanity
import Canon.Topology.MaximalAbelianCovering.Sanity
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.Covering.QuotientByKernel
import Canon.Lemmas.Covering.QuotientHolonomy
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.CWComplex.CoveringIso
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Lemmas.CWComplex.TwistedAugmentation
import Canon.Lemmas.CWComplex.TwistedEulerCount
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.VertexShift

/-!
# Tests for the Milnor torsion

The statements are written with the abbreviations `homologyOne X` for the group `H₁(X)`,
`freeHomologyOne X` for the group `H = H₁(X) / Tors H₁(X)`, written multiplicatively,
`fractionField X` for the field `Q(ℤ[H])`, `classModTorsion c` for the class in `H` of a homology
class `c`, and `ofGroup g` for an element `g` of `H` in `Q(ℤ[H])`.

* `milnorHom_of`: the homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` sends a homology class to its class
  modulo torsion; `milnorHom_of_eq_one_iff`: the classes sent to `1` are the torsion classes.
* `exists_of_isMaximalAbelianCovering`: a finite CW complex with a maximal abelian covering has
  a Milnor torsion; `exists_isMilnorTorsion`: so has every connected finite CW complex.
* `iff_isReidemeisterTorsion`: the choice of the maximal abelian covering is harmless; the
  Milnor torsions are the Reidemeister torsions computed in any one of them.
* `eq_zero_iff`: a Milnor torsion is `0` exactly when the complex `Q(ℤ[H]) ⊗ C_*(X̃)` is not
  acyclic.
* `iff_isReidemeisterTorsion_of_apply_of`: the coefficients; the ring homomorphism is the one
  that sends every homology class to its class modulo torsion.
* `iff_isReidemeisterTorsion_of_equivariant`: the covering with group `H`; the Milnor torsions
  are the Reidemeister torsions, with coefficients `ℤ[H] → Q(ℤ[H])`, computed in any covering of
  `X` with group `H` that a maximal abelian covering maps to, compatibly with `H₁(X) → H`.
* `exists_covering_freeHomologyOne`: such a covering with group `H` exists for a connected
  finite CW complex, and is path connected.
* `iff_isReidemeisterTorsion_of_monodromy`: the same for any covering of `X` with group `H`
  whose monodromy is the projection of loops to `H`; `exists_covering_monodromy`: one exists.
* `eq_mul`, `mul`, `iff_exists_eq_mul`: the change-of-base law; the Milnor torsions form one
  class modulo the signs and the elements of `H`.
* `iff_eq_zero_of_eulerCharacteristic_ne_zero`: the only Milnor torsion of a connected finite
  CW complex with non-zero Euler characteristic is `0`.
* `iff_eq_zero_of_isTorsion`: the only Milnor torsion of a connected finite CW complex whose
  first homology group is a torsion group is `0`.
* `exists_generator_circle_iff`: the Milnor torsions of the circle are exactly the elements
  `± t ^ m (t - 1)⁻¹`, for the class `t` of a generator of the first homology group;
  `circle_ne_zero`: in particular `0` is not one of them.
* `punit_iff`: the only Milnor torsion of a point is `0`, its complex not being acyclic.
-/

namespace Topology.CWComplex.IsMilnorTorsion

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set UnitAddCircle

universe u

section Abbreviations

/-- The first homology group `H₁(X)` with integer coefficients: Mathlib's singular homology in
degree `1`, written additively. -/
noncomputable abbrev homologyOne (X : Type u) [TopologicalSpace X] : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

/-- The group `H = H₁(X) / Tors H₁(X)`, written multiplicatively. -/
abbrev freeHomologyOne (X : Type u) [TopologicalSpace X] : Type u :=
  Multiplicative (homologyOne X ⧸ AddCommGroup.torsion (homologyOne X))

/-- The field of fractions `Q(ℤ[H])` of the group ring of `H = H₁(X) / Tors H₁(X)`, in which the
Milnor torsions of `X` lie. -/
abbrev fractionField (X : Type u) [TopologicalSpace X] : Type u :=
  FractionRing (MonoidAlgebra ℤ (freeHomologyOne X))

/-- The class in `H = H₁(X) / Tors H₁(X)` of the homology class `c`. -/
noncomputable abbrev classModTorsion {X : Type u} [TopologicalSpace X] (c : homologyOne X) :
    freeHomologyOne X :=
  Multiplicative.ofAdd (QuotientAddGroup.mk c)

/-- The element `g` of the group `H`, in the group ring `ℤ[H]` and its field of fractions
`Q(ℤ[H])`. -/
noncomputable abbrev ofGroup {X : Type u} [TopologicalSpace X] (g : freeHomologyOne X) :
    fractionField X :=
  algebraMap (MonoidAlgebra ℤ (freeHomologyOne X)) (fractionField X)
    (MonoidAlgebra.of ℤ (freeHomologyOne X) g)

end Abbreviations

section General

/-- The homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` sends a homology class to its class modulo torsion. -/
theorem milnorHom_of {X : Type u} [TopologicalSpace X] (c : homologyOne X) :
    milnorHom X (MonoidAlgebra.of ℤ (Multiplicative (homologyOne X)) (Multiplicative.ofAdd c)) =
      ofGroup (classModTorsion c) := by
  unfold milnorHom
  rw [RingHom.comp_apply]
  congr 1
  simp [MonoidAlgebra.of_apply]

/-- The homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` sends a homology class to `1` exactly when it is a
torsion class: the group `H = H₁(X) / Tors H₁(X)` embeds in `Q(ℤ[H])`. -/
theorem milnorHom_of_eq_one_iff {X : Type u} [TopologicalSpace X] (c : homologyOne X) :
    milnorHom X (MonoidAlgebra.of ℤ (Multiplicative (homologyOne X)) (Multiplicative.ofAdd c)) =
      1 ↔ c ∈ AddCommGroup.torsion (homologyOne X) := by
  rw [milnorHom_of, ← QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    have h1 : MonoidAlgebra.of ℤ (freeHomologyOne X) (classModTorsion c) = 1 :=
      IsFractionRing.injective _ _ (h.trans (map_one (algebraMap _ _)).symm)
    exact ofAdd_eq_one.1 (MonoidAlgebra.of_injective
      (h1.trans (map_one (MonoidAlgebra.of ℤ (freeHomologyOne X))).symm))
  · intro h
    rw [ofGroup, classModTorsion, h, ofAdd_zero, map_one, map_one]

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- Property: a finite CW complex with a maximal abelian covering has a Milnor torsion. -/
theorem exists_of_isMaximalAbelianCovering {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) :
    ∃ τ : fractionField X, IsMilnorTorsion (X := X) τ := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨τ, hτ⟩ := ReidemeisterTorsionSanity.exists_isReidemeisterTorsion f
    hp.1.toMultiplicative (milnorHom X)
  exact ⟨τ, E, _, _, p, hp, hτ⟩

/-- Property: every connected finite CW complex has a Milnor torsion, as it has a maximal abelian
covering. -/
theorem exists_isMilnorTorsion : ∃ τ : fractionField X, IsMilnorTorsion (X := X) τ := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  exact exists_of_isMaximalAbelianCovering hp

end General

section Choices

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- The choice of the covering is harmless: the Milnor torsions of `X` are the Reidemeister
torsions, with respect to `ℤ[H₁(X)] → Q(ℤ[H])`, computed in any one maximal abelian covering of
`X`; two such coverings are isomorphic over `X`, compatibly with the translations by `H₁(X)`,
and the isomorphism carries the lifted cells and the torsion along. -/
theorem iff_isReidemeisterTorsion {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p)
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔
      IsReidemeisterTorsion hp.1.toMultiplicative (milnorHom X) τ := by
  refine ⟨?_, fun h => ⟨E, _, _, p, hp, h⟩⟩
  rintro ⟨E', _, _, p', hp', f', o, k, ord, htor⟩
  have hlpc : LocallyPathConnectedSpace X := Topology.CWComplex.locallyPathConnectedSpace X
  have := hp'.2.1
  obtain ⟨a'⟩ := (inferInstance : Nonempty E')
  obtain ⟨a, ha⟩ := hp.1.surjective (p' a')
  obtain ⟨Φ, hΦ, hΦG, -⟩ := hp'.exists_homeomorph hp ha.symm
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  let Φc : C(E', E) := ⟨Φ, Φ.continuous⟩
  let f : FundamentalFamily p := FundamentalFamily.mk hp.1.isCoveringMap
    (fun n i => Φc.comp (f'.lift n i)) (fun n i v => (hΦ _).trans (f'.apply_lift n i v))
  exact ⟨f, o, k, ord, htor.of_homeomorph m hk Φ hΦ
    (fun g y => hΦG (Multiplicative.toAdd g) y) (fun n i v => rfl)⟩

/-- Value: a Milnor torsion of `X` is `0` exactly when the complex `Q(ℤ[H]) ⊗ C_*(X̃)` is not
acyclic, for any maximal abelian covering `X̃` of `X`. -/
theorem eq_zero_iff {E : Type u} [TopologicalSpace E] [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {τ : fractionField X}
    (h : IsMilnorTorsion (X := X) τ) :
    τ = 0 ↔ ¬ (twistedCellularChainComplex hp.1.toMultiplicative (milnorHom X)).Acyclic := by
  have h' := (iff_isReidemeisterTorsion hp τ).1 h
  constructor
  · intro h0 hC
    exact ReidemeisterTorsionSanity.isReidemeisterTorsion_ne_zero_of_acyclic _ _ hC h' h0
  · exact fun hC =>
      ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ hC h'

/-- The coefficients: the Milnor torsions of `X` are the Reidemeister torsions, computed in any
maximal abelian covering of `X`, with respect to the ring homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` that
sends every homology class to its class modulo torsion, an element of `H ⊆ Q(ℤ[H])`. -/
theorem iff_isReidemeisterTorsion_of_apply_of {E : Type u} [TopologicalSpace E]
    [AddAction (homologyOne X) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (homologyOne X)) →+* fractionField X)
    (hφ : ∀ c : homologyOne X,
      φ (MonoidAlgebra.of ℤ (Multiplicative (homologyOne X)) (Multiplicative.ofAdd c)) =
        ofGroup (classModTorsion c))
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔ IsReidemeisterTorsion hp.1.toMultiplicative φ τ := by
  have hφm : φ = milnorHom X := by
    refine MonoidAlgebra.ringHom_ext (fun b => ?_) (fun a => ?_)
    · have hb : MonoidAlgebra.single (1 : Multiplicative (homologyOne X)) b =
          ((b : ℤ) : MonoidAlgebra ℤ _) := by
        rw [MonoidAlgebra.intCast_def, Int.cast_id]
      rw [hb, map_intCast, map_intCast]
    · exact (hφ (Multiplicative.toAdd a)).trans (milnorHom_of (Multiplicative.toAdd a)).symm
  rw [hφm]
  exact iff_isReidemeisterTorsion hp τ

/-- The change-of-base law: two Milnor torsions of `X` differ by a sign and an element of the
group `H = H₁(X) / Tors H₁(X)`.  Changing the lifts of the cells, their orientations and their
order multiplies the torsion by some `± g` with `g` in `H`. -/
theorem eq_mul {τ τ' : fractionField X}
    (h : IsMilnorTorsion (X := X) τ) (h' : IsMilnorTorsion (X := X) τ') :
    ∃ (ε : ℤˣ) (g : freeHomologyOne X), τ' = ((ε : ℤ) : fractionField X) * ofGroup g * τ := by
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  obtain ⟨ε, g, rfl⟩ := ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_mul
    hp.1.toMultiplicative (milnorHom X) hτ ((iff_isReidemeisterTorsion hp τ').1 h')
  exact ⟨ε, classModTorsion (Multiplicative.toAdd g), by rw [← milnorHom_of]; rfl⟩

/-- Every factor `± g`, `g ∈ H`, occurs: the multiples of a Milnor torsion by a sign and by an
element of `H = H₁(X) / Tors H₁(X)` are Milnor torsions. -/
theorem mul {τ : fractionField X} (h : IsMilnorTorsion (X := X) τ) (ε : ℤˣ)
    (g : freeHomologyOne X) :
    IsMilnorTorsion (X := X) (((ε : ℤ) : fractionField X) * ofGroup g * τ) := by
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  have := hp.2.1
  have hX : Nonempty X := (inferInstance : Nonempty E).map p
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
  have hg : g = classModTorsion c := by
    rw [classModTorsion, hc]; rfl
  rw [hg, ← milnorHom_of]
  exact ⟨E, _, _, p, hp, ReidemeisterTorsionSanity.isReidemeisterTorsion_mul
    hp.1.toMultiplicative (milnorHom X) i₀ hτ ε (Multiplicative.ofAdd c)⟩

/-- The indeterminacy of the Milnor torsion is exactly the group `± H`: the Milnor torsions of a
finite CW complex are the multiples of any one of them by the signs and the elements of
`H = H₁(X) / Tors H₁(X)`, so that they form one class of `Q(ℤ[H])` modulo `± H`. -/
theorem iff_exists_eq_mul {τ : fractionField X} (h : IsMilnorTorsion (X := X) τ)
    (τ' : fractionField X) :
    IsMilnorTorsion (X := X) τ' ↔
      ∃ (ε : ℤˣ) (g : freeHomologyOne X), τ' = ((ε : ℤ) : fractionField X) * ofGroup g * τ := by
  constructor
  · exact fun h' => eq_mul h h'
  · rintro ⟨ε, g, rfl⟩
    exact mul h ε g

end Choices

section CoveringWithGroupH

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- The covering with group `H`: let `q : X̂ → X` be a covering of `X` with group
`H = H₁(X) / Tors H₁(X)`, and `π : X̃ → X̂` a map over `X` from a maximal abelian covering of `X`
that carries the translation by a homology class to the translation by its class modulo
torsion.  Then the Milnor torsions of `X` are the Reidemeister torsions of `X` computed in `X̂`,
with respect to the inclusion `ℤ[H] → Q(ℤ[H])`: the torsions of the complex
`Q(ℤ[H]) ⊗ C_*(X̂)`. -/
theorem iff_isReidemeisterTorsion_of_equivariant {E Y : Type u} [TopologicalSpace E]
    [TopologicalSpace Y] [AddAction (homologyOne X) E] [MulAction (freeHomologyOne X) Y]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {q : Y → X}
    (hq : IsQuotientCoveringMap q (freeHomologyOne X)) (π : C(E, Y))
    (hπ : ∀ e, q (π e) = p e)
    (hπH : ∀ (c : homologyOne X) (e : E), π (c +ᵥ e) = classModTorsion c • π e)
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔
      IsReidemeisterTorsion hq
        (algebraMap (MonoidAlgebra ℤ (freeHomologyOne X)) (fractionField X)) τ := by
  rw [iff_isReidemeisterTorsion hp τ]
  exact IsReidemeisterTorsion.iff_of_equivariant hp.1.toMultiplicative hq
    (AddMonoidHom.toMultiplicative
      (QuotientAddGroup.mk' (AddCommGroup.torsion (homologyOne X))))
    (fun g => by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
      exact ⟨Multiplicative.ofAdd c, congrArg Multiplicative.ofAdd hc⟩)
    (algebraMap (MonoidAlgebra ℤ (freeHomologyOne X)) (fractionField X)) π hπ
    (fun g e => hπH (Multiplicative.toAdd g) e) τ

/-- The covering with group `H` exists: a connected finite CW complex `X` has a path-connected
covering `q : X̂ → X` with group `H = H₁(X) / Tors H₁(X)`, the quotient of a maximal abelian
covering `X̃` of `X` by the torsion subgroup of `H₁(X)`; the quotient map `X̃ → X̂` carries the
translation by a homology class to the translation by its class modulo torsion. -/
theorem exists_covering_freeHomologyOne :
    ∃ (E Y : Type u) (_ : TopologicalSpace E) (_ : TopologicalSpace Y)
      (_ : AddAction (homologyOne X) E) (_ : MulAction (freeHomologyOne X) Y)
      (p : C(E, X)) (q : Y → X) (π : C(E, Y)),
      IsMaximalAbelianCovering p ∧ IsQuotientCoveringMap q (freeHomologyOne X) ∧
        PathConnectedSpace Y ∧ Function.Surjective π ∧ (∀ e, q (π e) = p e) ∧
        ∀ (c : homologyOne X) (e : E), π (c +ᵥ e) = classModTorsion c • π e := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  obtain ⟨Y, _, _, r, q, hq, hqr, hrG, hrsurj⟩ :=
    hp.1.toMultiplicative.exists_quotient_of_surjective
      (AddMonoidHom.toMultiplicative
        (QuotientAddGroup.mk' (AddCommGroup.torsion (homologyOne X))))
      (fun g => by
        obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
        exact ⟨Multiplicative.ofAdd c, congrArg Multiplicative.ofAdd hc⟩)
  have := hp.2.1
  exact ⟨E, Y, _, _, _, _, p, q, r, hp, hq, hrsurj.pathConnectedSpace r.continuous, hrsurj, hqr,
    fun c e => hrG (Multiplicative.ofAdd c) e⟩

/-- The covering with group `H`, by its monodromy: let `q : X̂ → X` be a covering of the
connected finite CW complex `X` with group `H = H₁(X) / Tors H₁(X)` whose monodromy is the
projection of the loops of `X` to `H`: whenever a path in `X̂` (a singular 1-simplex `σ`) ends
at the translate by `g` of its starting point, the loop `q ∘ σ` in `X` is a singular 1-cycle
whose homology class is `g` modulo torsion.  Then the Milnor torsions of `X` are the
Reidemeister torsions of `X` computed in `X̂`, with respect to the inclusion `ℤ[H] → Q(ℤ[H])`:
the torsions of the complex `Q(ℤ[H]) ⊗ C_*(X̂)`. -/
theorem iff_isReidemeisterTorsion_of_monodromy {Y : Type u}
    [TopologicalSpace Y] [MulAction (freeHomologyOne X) Y] {q : C(Y, X)}
    (hq : IsQuotientCoveringMap q (freeHomologyOne X))
    (hmon : ∀ (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : freeHomologyOne X),
      σ (stdSimplex.vertex 1) = g • σ (stdSimplex.vertex 0) →
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
            simplexChain (q.comp σ) ∧
        classModTorsion (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z) = g)
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔
      IsReidemeisterTorsion hq
        (algebraMap (MonoidAlgebra ℤ (freeHomologyOne X)) (fractionField X)) τ := by
  obtain ⟨E, Y₀, _, _, _, _, p, q₀, π, hp, hq₀, -, -, hπ, hπH⟩ :=
    exists_covering_freeHomologyOne (X := X)
  have hlpc : LocallyPathConnectedSpace X := Topology.CWComplex.locallyPathConnectedSpace X
  have := hp.2.1
  have : PathConnectedSpace X := hp.1.surjective.pathConnectedSpace p.continuous
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨y, hy⟩ := hq.surjective (p e)
  have H : hq₀.fundamentalGroupToMulOpposite (⟨π e, hπ e⟩ : q₀ ⁻¹' {p e}) =
      hq.fundamentalGroupToMulOpposite (⟨y, hy⟩ : q ⁻¹' {p e}) := by
    ext γ
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_of_map hp.1.toMultiplicative hq₀
        (AddMonoidHom.toMultiplicative
          (QuotientAddGroup.mk' (AddCommGroup.torsion (homologyOne X))))
        π.continuous hπ (fun g a => hπH (Multiplicative.toAdd g) a)
        (⟨e, rfl⟩ : p ⁻¹' {p e}) (hπ e) γ,
      hp.fundamentalGroupToMulOpposite_of_forall_simplex hq
        (AddMonoidHom.toMultiplicative
          (QuotientAddGroup.mk' (AddCommGroup.torsion (homologyOne X))))
        hmon (⟨e, rfl⟩ : p ⁻¹' {p e}) ⟨y, hy⟩ γ]
  obtain ⟨φ, hφ, hφp, hφG, -⟩ := IsQuotientCoveringMap.exists_equivariant_map hq₀ hq
    (⟨π e, hπ e⟩ : q₀ ⁻¹' {p e}) (⟨y, hy⟩ : q ⁻¹' {p e}) H
  exact iff_isReidemeisterTorsion_of_equivariant hp hq ((⟨φ, hφ⟩ : C(Y₀, Y)).comp π)
    (fun a => (hφp (π a)).trans (hπ a))
    (fun c a => by
      change φ (π (c +ᵥ a)) = classModTorsion c • φ (π a)
      rw [hπH, hφG]) τ

/-- A covering with group `H` and this monodromy exists: a connected finite CW complex `X` has
a path-connected covering `q : X̂ → X` with group `H = H₁(X) / Tors H₁(X)` in which every path
from a point to its translate by `g` projects to a loop of `X` whose homology class is `g`
modulo torsion. -/
theorem exists_covering_monodromy :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : MulAction (freeHomologyOne X) Y) (q : C(Y, X)),
      IsQuotientCoveringMap q (freeHomologyOne X) ∧ PathConnectedSpace Y ∧
      ∀ (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : freeHomologyOne X),
        σ (stdSimplex.vertex 1) = g • σ (stdSimplex.vertex 0) →
        ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
              simplexChain (q.comp σ) ∧
          classModTorsion (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z) = g := by
  obtain ⟨E, Y, _, _, _, _, p, q, π, hp, hq, hY, hπs, hπ, hπH⟩ :=
    exists_covering_freeHomologyOne (X := X)
  exact ⟨Y, _, _, ⟨q, hq.continuous⟩, hq, hY, fun σ g hσ =>
    hp.exists_cycles_of_map (q := ⟨q, hq.continuous⟩) hq
      (AddMonoidHom.toMultiplicative
        (QuotientAddGroup.mk' (AddCommGroup.torsion (homologyOne X))))
      π hπs hπ hπH σ g hσ⟩

end CoveringWithGroupH

section NotAcyclic

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)]

/-- Value: the only Milnor torsion of a connected finite CW complex `X` whose Euler
characteristic is not zero, a sphere of even dimension or a real projective plane for instance,
is `0`.  The complex `Q(ℤ[H]) ⊗ C_*(X̃)` is not acyclic, the alternating sum of the dimensions of
its chain spaces being the Euler characteristic of `X`, whatever the torsion of `H₁(X)`. -/
theorem iff_eq_zero_of_eulerCharacteristic_ne_zero
    (hχ : AlgebraicTopology.eulerCharacteristic X ≠ 0)
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔ τ = 0 := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  have hC := not_acyclic_twistedCellularChainComplex_of_eulerCharacteristic_ne_zero f
    hp.1.toMultiplicative (milnorHom X) hχ
  rw [iff_isReidemeisterTorsion hp]
  constructor
  · exact ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ hC
  · rintro rfl
    obtain ⟨τ, hτ⟩ := ReidemeisterTorsionSanity.exists_isReidemeisterTorsion f
      hp.1.toMultiplicative (milnorHom X)
    exact ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ hC hτ ▸ hτ

/-- Value, torsion in `H₁`: if `H₁(X)` is a torsion group, as for a real projective plane or a
lens space, the only Milnor torsion of the connected finite CW complex `X` is `0`.  The group
`H = H₁(X) / Tors H₁(X)` is trivial, every homology class is sent to `1` in `Q(ℤ[H])`, and the
complex `Q(ℤ[H]) ⊗ C_*(X̃)` is not acyclic, its homology in degree `0` not being zero. -/
theorem iff_eq_zero_of_isTorsion
    (hH : IsAddTorsion (homologyOne X))
    (τ : fractionField X) :
    IsMilnorTorsion (X := X) τ ↔ τ = 0 := by
  obtain ⟨E, _, _, p, hp⟩ := Topology.CWComplex.exists_isMaximalAbelianCovering (X := X)
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  have hφ : ∀ g : Multiplicative (homologyOne X), milnorHom X (MonoidAlgebra.of ℤ _ g) = 1 :=
    fun g => (milnorHom_of_eq_one_iff (Multiplicative.toAdd g)).2 (hH _)
  have hC := not_acyclic_twistedCellularChainComplex_of_forall_eq_one f
    hp.1.toMultiplicative (milnorHom X) hφ i₀
  rw [iff_isReidemeisterTorsion hp]
  constructor
  · exact ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ hC
  · rintro rfl
    obtain ⟨τ, hτ⟩ := ReidemeisterTorsionSanity.exists_isReidemeisterTorsion f
      hp.1.toMultiplicative (milnorHom X)
    exact ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ hC hτ ▸ hτ

end NotAcyclic

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.finite_cwComplex

/-- The torsion of the circle for the line with the action of `H₁(S¹)` by translations: the
value for the vertex `a`, the edge `[b, b + 1]` and orientations `o`. -/
theorem isTorsion_circle_iff {F : Type u} [Field F]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ]
    (h : IsMaximalAbelianCovering
      (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F) (a b : ℤ)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n) (τ : F) :
    FundamentalFamily.IsTorsion
        (p := (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
          C(ℝ, UnitAddCircle)))
        (fundamentalFamily a b) h.1.toMultiplicative φ o ord τ ↔
      τ = ((o 0 vertex : ℤ) : F) * ((o 1 edge : ℤ) : F) *
        φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) ^ (a - b) *
        (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ := by
  have := h.1.toMultiplicative.toContinuousConstSMul
  have h₁ : ∀ x : ℝ, Multiplicative.ofAdd (homologyOneEquiv.symm 1) • x = x + 1 := by
    intro x
    obtain ⟨z, hz, hzc⟩ := UnitAddCircle.exists_cycles_homologyπ_eq (homologyOneEquiv.symm 1) 0
    have := IsMaximalAbelianCovering.vadd_circle h _ _
      (by rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one]) z _ hz hzc x
    rw [LinearEquiv.apply_symm_apply] at this
    simpa using this
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact acyclicTorsion_extendScalars_of_smul (fun g _ => h.1.toMultiplicative.map_smul g) _ h₁
      φ a b o ord c hc
  · rintro rfl
    obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars h.1.toMultiplicative φ
      (fundamentalFamily a b) o ord
    exact ⟨c, hc, (acyclicTorsion_extendScalars_of_smul
      (fun g _ => h.1.toMultiplicative.map_smul g) _ h₁ φ a b o ord c hc).symm⟩

/-- The class of the generator of `H₁(S¹)` in `Q(ℤ[H])` is not `1`. -/
theorem milnorHom_generator_ne_one :
    milnorHom UnitAddCircle
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) ≠ 1 := by
  intro h
  rw [milnorHom_of] at h
  have h1 := IsFractionRing.injective _ _ (h.trans (map_one (algebraMap _ _)).symm)
  have h2 := MonoidAlgebra.of_injective (h1.trans (map_one (MonoidAlgebra.of ℤ _)).symm)
  have h3 : (QuotientAddGroup.mk (homologyOneEquiv.symm 1) :
      (homologyOne UnitAddCircle) ⧸
      AddCommGroup.torsion (homologyOne UnitAddCircle)) = 0 := h2
  rw [QuotientAddGroup.eq_zero_iff] at h3
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h3
  have h4 := congrArg homologyOneEquiv hn0
  rw [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] at h4
  simp at h4
  omega

/-- Real example and value: the Milnor torsions of the circle `ℝ / ℤ`, with its CW structure
with one vertex and one edge, are exactly the elements `± t ^ m (t - 1)⁻¹`, for the image `t`
in `H ⊆ Q(ℤ[H])` of a generator `c` of `H₁(S¹)`. -/
theorem exists_generator_circle_iff :
    ∃ c : homologyOne UnitAddCircle,
      (∀ x : homologyOne UnitAddCircle, ∃ n : ℤ, x = n • c) ∧
      ∀ τ : fractionField UnitAddCircle, IsMilnorTorsion (X := UnitAddCircle) τ ↔
        ∃ (ε : ℤˣ) (m : ℤ), τ = ((ε : ℤ) : fractionField UnitAddCircle) *
          ofGroup (classModTorsion c) ^ m * (ofGroup (classModTorsion c) - 1)⁻¹ := by
  have hgen : ∀ x : homologyOne UnitAddCircle,
      x = homologyOneEquiv x • homologyOneEquiv.symm 1 := by
    intro x
    apply homologyOneEquiv.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    simp
  refine ⟨homologyOneEquiv.symm 1, fun x => ⟨homologyOneEquiv x, hgen x⟩, fun τ => ⟨?_, ?_⟩⟩
  · rintro ⟨E, _, _, p, hp, hτ⟩
    obtain ⟨s, g, rfl⟩ := exists_eq_of_isReidemeisterTorsion hp (milnorHom UnitAddCircle) hτ
    refine ⟨s, homologyOneEquiv g, ?_⟩
    rw [← milnorHom_of]
    conv_lhs => rw [hgen g, ofAdd_zsmul, map_of_zpow]
  · rintro ⟨ε, m, rfl⟩
    obtain ⟨act, hact⟩ := IsMaximalAbelianCovering.exists_addAction_circle
    refine ⟨ℝ, inferInstance, act, _, hact, fundamentalFamily m 0,
      fun n _ => if n = 0 then ε else 1, cellCount, cellOrder, ?_⟩
    rw [isTorsion_circle_iff hact (milnorHom UnitAddCircle) m 0 _ cellOrder, milnorHom_of]
    simp

/-- Non-example: `0` is not a Milnor torsion of the circle, whose complex is acyclic over
`Q(ℤ[H])`. -/
theorem circle_ne_zero (τ : fractionField UnitAddCircle)
    (h : IsMilnorTorsion (X := UnitAddCircle) τ) : τ ≠ 0 := by
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  obtain ⟨s, g, rfl⟩ := exists_eq_of_isReidemeisterTorsion hp (milnorHom UnitAddCircle) hτ
  have h1 : (((s : ℤ) : fractionField UnitAddCircle)) ≠ 0 :=
    (s.isUnit.map (Int.castRingHom _)).ne_zero
  have h2 : milnorHom UnitAddCircle (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) ≠ 0 :=
    (((Group.isUnit (Multiplicative.ofAdd g)).map (MonoidAlgebra.of ℤ _)).map
      (milnorHom UnitAddCircle)).ne_zero
  have h3 : (milnorHom UnitAddCircle
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ ≠ 0 :=
    inv_ne_zero (sub_ne_zero.2 milnorHom_generator_ne_one)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

end Circle

section Point

/-- The CW structure of a point, with one vertex, is finite. -/
theorem finite_punit : Finite (univ : Set PUnit.{1}) := by
  refine RelCWComplex.finite_of_finite_cells
    (Finite.of_injective (fun _ : (Σ n, cell (univ : Set PUnit.{1}) n) => ()) ?_)
  rintro ⟨_ | n, i⟩ ⟨_ | m, j⟩ -
  · have : Subsingleton (cell (univ : Set PUnit.{1}) 0) :=
      (inferInstance : Subsingleton (univ : Set PUnit.{1}))
    rw [Subsingleton.elim i j]
  · exact (j : PEmpty).elim
  · exact (i : PEmpty).elim
  · exact (i : PEmpty).elim

attribute [local instance] finite_punit

/-- Value: the only Milnor torsion of a point is `0`, since the cellular chain complex of a
covering of a point, with one cell, is not acyclic. -/
theorem punit_iff (τ : fractionField PUnit.{1}) :
    IsMilnorTorsion (X := PUnit.{1}) τ ↔ τ = 0 := by
  have key : ∀ (E : Type) (_ : TopologicalSpace E)
      (_ : AddAction (homologyOne PUnit.{1}) E)
      (p : C(E, PUnit.{1})) (hp : IsMaximalAbelianCovering p) (σ : _),
      IsReidemeisterTorsion hp.1.toMultiplicative (milnorHom PUnit) σ → σ = 0 := by
    intro E _ _ p hp σ hσ
    refine ReidemeisterTorsionSanity.isReidemeisterTorsion_eq_zero_of_not_acyclic _ _ ?_ hσ
    intro hC
    obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
    have := hp.1.toMultiplicative.toContinuousConstSMul
    have hcell : ∀ n, _root_.Finite (cell (univ : Set PUnit.{1}) n) := fun n =>
      FiniteType.finite_cell n
    obtain ⟨c, -⟩ := RelCWComplex.exists_basis_extendScalars hp.1.toMultiplicative
      (milnorHom PUnit) f (fun _ _ => 1)
      (fun n => (Finite.equivFin (cell (univ : Set PUnit.{1}) n)).symm)
    have hk : ∀ i, 2 ≤ i → Nat.card (cell (univ : Set PUnit.{1}) i) = 0 := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have : IsEmpty (cell (univ : Set PUnit.{1}) (j + 1)) :=
        (inferInstance : IsEmpty PEmpty)
      exact Nat.card_of_isEmpty
    have hbij := Torsion.TwoTerm.bijective_of_acyclic c hk hC
    have h1 : IsEmpty (cell (univ : Set PUnit.{1}) 1) := (inferInstance : IsEmpty PEmpty)
    have h0 : Nonempty (cell (univ : Set PUnit.{1}) 0) :=
      (inferInstance : Nonempty (univ : Set PUnit.{1}))
    have e1 : Nat.card (cell (univ : Set PUnit.{1}) 1) = 0 := Nat.card_of_isEmpty
    have e0 : 0 < Nat.card (cell (univ : Set PUnit.{1}) 0) := Nat.card_pos
    have hne : (c 0 ⟨0, e0⟩) ≠ 0 := (c 0).ne_zero _
    obtain ⟨x, hx⟩ := hbij.2 (c 0 ⟨0, e0⟩)
    have hx0 : x = 0 := by
      have : IsEmpty (Fin (Nat.card (cell (univ : Set PUnit.{1}) 1))) := by
        rw [e1]; infer_instance
      exact (c 1).repr.injective (a₁ := x) (a₂ := 0) (by ext j; exact isEmptyElim j)
    rw [hx0, map_zero] at hx
    exact hne hx.symm
  constructor
  · rintro ⟨E, _, _, p, hp, hτ⟩
    exact key E _ _ p hp τ hτ
  · rintro rfl
    have hsub : Subsingleton (homologyOne PUnit.{1}) :=
      subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero PUnit
    let act : AddAction (homologyOne PUnit.{1}) PUnit.{1} :=
      { vadd := fun _ x => x, zero_vadd := fun _ => rfl, add_vadd := fun _ _ _ => rfl }
    have hp : IsMaximalAbelianCovering (ContinuousMap.id PUnit.{1}) :=
      IsMaximalAbelianCovering.isMaximalAbelianCovering_id
    obtain ⟨f⟩ := FundamentalFamily.nonempty_id (X := PUnit.{1})
    obtain ⟨τ, hτ⟩ := ReidemeisterTorsionSanity.exists_isReidemeisterTorsion
      (p := ContinuousMap.id PUnit.{1}) f hp.1.toMultiplicative (milnorHom PUnit)
    exact ⟨PUnit, inferInstance, act, _, hp, key PUnit _ act _ hp τ hτ ▸ hτ⟩

end Point

end Topology.CWComplex.IsMilnorTorsion
