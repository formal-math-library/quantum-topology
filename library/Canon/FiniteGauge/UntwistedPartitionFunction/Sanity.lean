/-
Tests for the complex partition function of untwisted finite gauge theory.
-/
import Canon.FiniteGauge.Action
import Canon.FiniteGauge.UntwistedPartitionFunction
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.Torus
import Canon.Lemmas.FiniteGauge.TrivializationBridge
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the complex partition function

* Form: `Z_X` is the sum of `1 / #Aut P` over the isomorphism classes, each class counted
  through any of its bundles; it is the rational partition function
  `FiniteGauge.partitionFunction` of the library seen in `ℂ`; for a finite group and a compact
  manifold it is a finite sum over a set of representatives, each with finitely many
  automorphisms.
* Values: `1` on the empty space, `1 / #Γ` on a point and on every simply connected space, `1`
  on the circle, the number of conjugacy classes of `Γ` on the torus (`3` for the symmetric
  group on three letters); on a connected manifold `#Γ * Z_X` is the number of homomorphisms
  from the fundamental group to `Γ`.  Over the circle and for the group with two elements there
  are two classes of bundles, each bundle with two automorphisms.
* It is not the number of isomorphism classes; it is a positive real number on compact manifolds.
* Homeomorphic spaces have the same `Z`, and `Z` is multiplicative under disjoint union.
* The twisted partition function for the trivial cocycle is `Z_X`.
* The partition function of the library computed from bundles with local trivialisations,
  `DijkgraafWitten.partitionFunction` with values in `[0, ∞]`, is the same number.
-/

namespace FiniteGauge

universe u v

open CategoryTheory

section Form

variable (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X]

/-- **Link with `FiniteGauge.partitionFunction`.** `Z_X` is the rational partition function of
the library, the total mass as a rational number, seen in `ℂ`. -/
theorem untwistedPartitionFunction_eq_cast :
    untwistedPartitionFunction Γ X = ((partitionFunction Γ X : ℚ) : ℂ) := by
  refine ((AddMonoidHom.map_finsum_of_injective (Rat.castHom ℂ).toAddMonoidHom
    Rat.cast_injective _).trans (finsum_congr fun c => ?_)).symm
  induction c using Quotient.inductionOn with | h P =>
  change ((P.mass : ℚ) : ℂ) = 1 / (Nat.card (Aut P) : ℂ)
  rw [PrincipalBundleB.mass]
  push_cast
  rfl

/-- `Z_X` is the sum, over the isomorphism classes of principal `Γ`-bundles over `X`, of
`1 / #Aut P` for the bundle `P` that `Quotient.out` picks in the class. -/
theorem untwistedPartitionFunction_eq_finsum :
    untwistedPartitionFunction Γ X =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
        1 / (Nat.card (Aut c.out) : ℂ) := by
  refine finsum_congr fun c => ?_
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-- The source's finite sum: for a finite group and a compact manifold, connected or not, there
is a finite set of bundles which represents every isomorphism class exactly once, each of its
bundles has finitely many automorphisms, and `Z_X` is the sum of `1 / #Aut P` over this set. -/
theorem untwistedPartitionFunction_eq_sum_of_compactSpace [Finite Γ] (n : ℕ) [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    ∃ s : Finset (PrincipalBundleB Γ X),
      (∀ Q : PrincipalBundleB Γ X, ∃! P, P ∈ s ∧ IsIsomorphic P Q) ∧
      (∀ P ∈ s, Finite (Aut P)) ∧
      untwistedPartitionFunction Γ X = ∑ P ∈ s, 1 / (Nat.card (Aut P) : ℂ) := by
  have := PrincipalBundleB.finite_isoClass_of_compactSpace Γ n X
  have := ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) X
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))
  have hout : ∀ Q : PrincipalBundleB Γ X,
      IsIsomorphic (Quotient.mk (isIsomorphicSetoid _) Q).out Q :=
    fun Q => Quotient.mk_out (s := isIsomorphicSetoid _) Q
  refine ⟨(Finset.univ : Finset (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))).map
    ⟨Quotient.out, Quotient.out_injective⟩, fun Q => ?_,
    fun P _ => PrincipalBundleB.finite_aut P, ?_⟩
  · refine ⟨(Quotient.mk (isIsomorphicSetoid _) Q).out,
      ⟨Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩, hout Q⟩, ?_⟩
    rintro P ⟨hP, hPQ⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hP
    have hc : c = Quotient.mk (isIsomorphicSetoid _) Q := by
      rw [← Quotient.out_eq c]
      exact Quotient.sound hPQ
    rw [hc]
    rfl
  · rw [Finset.sum_map, untwistedPartitionFunction_eq_finsum, finsum_eq_sum_of_fintype]
    rfl

/-- `Z_X` is a real number. -/
theorem untwistedPartitionFunction_im : (untwistedPartitionFunction Γ X).im = 0 := by
  rw [untwistedPartitionFunction_eq_cast]
  exact Complex.ratCast_im _

end Form

section Values

variable (Γ : Type v) [Group Γ]

/-- On a simply connected, locally path-connected space `Z = 1 / #Γ`: there is one bundle up to
isomorphism, and its automorphisms are as many as `Γ`. -/
theorem untwistedPartitionFunction_of_simplyConnectedSpace (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    untwistedPartitionFunction Γ X = 1 / (Nat.card Γ : ℂ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ X
  rw [untwistedPartitionFunction, PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ P]
  change 1 / (Nat.card (Aut P) : ℂ) = _
  rw [P.card_aut_of_simplyConnectedSpace]

/-- On a point `Z = 1 / #Γ`. -/
theorem untwistedPartitionFunction_punit :
    untwistedPartitionFunction Γ PUnit.{u + 1} = 1 / (Nat.card Γ : ℂ) :=
  untwistedPartitionFunction_of_simplyConnectedSpace Γ PUnit

variable {Γ} in
/-- On a path-connected, locally path-connected, semilocally simply connected space, and for a
finite group `Γ`, the number `#Γ * Z` is the number of homomorphisms from the fundamental group
to `Γ`. -/
theorem untwistedPartitionFunction_mul_card_eq_card_monoidHom [Finite Γ] {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x : X) :
    untwistedPartitionFunction Γ X * (Nat.card Γ : ℂ) =
      (Nat.card (FundamentalGroup X x →* Γ) : ℂ) := by
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have h : partitionFunction Γ X * (Nat.card Γ : ℚ) =
      (Nat.card (FundamentalGroup X x →* Γ) : ℚ) := by
    rw [partitionFunction_eq_card_div_card hX x]
    field_simp
  rw [untwistedPartitionFunction_eq_cast]
  exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h

/-- On the circle `Z = 1`, for every finite group. -/
theorem untwistedPartitionFunction_circle [Finite Γ] : untwistedPartitionFunction Γ Circle = 1 := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hX : SemilocallySimplyConnected Circle :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle
  have hΓ : (Nat.card Γ : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have hcard : Nat.card (FundamentalGroup Circle 1 →* Γ) = Nat.card Γ :=
    Nat.card_congr ((Circle.fundamentalGroupEquiv 1).monoidHomCongrLeftEquiv.trans
      (zpowersHom Γ).symm)
  have h := untwistedPartitionFunction_mul_card_eq_card_monoidHom hX (1 : Circle) (Γ := Γ)
  rw [hcard] at h
  exact mul_right_cancel₀ hΓ (h.trans (one_mul _).symm)

/-- On the torus `Z` is the number of conjugacy classes of `Γ`, for every finite group: the
homomorphisms from `ℤ × ℤ` to `Γ` are the pairs of commuting elements, and these are `#Γ` times
as many as the conjugacy classes. -/
theorem untwistedPartitionFunction_torus [Finite Γ] :
    untwistedPartitionFunction Γ (Circle × Circle) = (Nat.card (ConjClasses Γ) : ℂ) := by
  rw [untwistedPartitionFunction_eq_cast, partitionFunction_torus]
  push_cast
  rfl

/-- For the symmetric group on three letters `Z` of the torus is `3`, the number of its conjugacy
classes, while `Z` of the circle is `1`. -/
theorem untwistedPartitionFunction_torus_perm_three :
    untwistedPartitionFunction (Equiv.Perm (Fin 3)) (Circle × Circle) = 3 := by
  have h3 : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [untwistedPartitionFunction_torus, h3]
  norm_num

/-- Over the circle and for the group with two elements there are exactly two principal bundles
up to isomorphism, every bundle has two automorphisms, and `Z = 1 / 2 + 1 / 2`: a weighted count
of the two classes. -/
theorem untwistedPartitionFunction_circle_zmod_two :
    Nat.card (Quotient (isIsomorphicSetoid
        (PrincipalBundleB (Multiplicative (ZMod 2)) Circle))) = 2 ∧
      (∀ R : PrincipalBundleB (Multiplicative (ZMod 2)) Circle, Nat.card (Aut R) = 2) ∧
      untwistedPartitionFunction (Multiplicative (ZMod 2)) Circle = 1 / 2 + 1 / 2 := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  refine ⟨?_, fun R => ?_, ?_⟩
  · rw [PrincipalBundleB.card_isoClass_circle,
      ← Nat.card_congr (ConjClasses.mkEquiv (α := Multiplicative (ZMod 2))),
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  · obtain ⟨e⟩ := R.nonempty_fiber (1 : Circle)
    have h : Subgroup.centralizer (Set.range (R.holonomy e)) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr fun a _ =>
        Subgroup.mem_center_iff.mpr fun b => mul_comm b a
    rw [R.card_aut e, h, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  · rw [untwistedPartitionFunction_circle]
    norm_num

/-- `Z` of a point is not the number of isomorphism classes of bundles over the point, for a
finite group with more than one element: the single class has mass `1 / #Γ`. -/
theorem untwistedPartitionFunction_punit_ne_card_isoClasses [Finite Γ] [Nontrivial Γ] :
    untwistedPartitionFunction Γ PUnit.{u + 1} ≠
      (Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) : ℂ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ PUnit.{u + 1}
  have : Unique (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) :=
    { default := Quotient.mk _ P
      uniq := fun c => by
        induction c using Quotient.inductionOn with | h Q =>
        exact Quotient.sound (PrincipalBundleB.isIsomorphic_of_simplyConnectedSpace Q P) }
  have hc : Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) = 1 :=
    Nat.card_unique
  have h : (1 : ℝ) < Nat.card Γ := by exact_mod_cast Finite.one_lt_card
  rw [untwistedPartitionFunction_punit, hc, Nat.cast_one]
  intro h1
  have h2 : (Nat.card Γ : ℂ) = 1 := by
    have h3 : (Nat.card Γ : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
    field_simp at h1
    exact h1.symm
  have h4 : (Nat.card Γ : ℝ) = 1 := by exact_mod_cast h2
  linarith

end Values

section BaseChange

variable (Γ : Type v) [Group Γ]

/-- Homeomorphic spaces have the same `Z`. -/
theorem untwistedPartitionFunction_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : X ≃ₜ Y) :
    untwistedPartitionFunction Γ X = untwistedPartitionFunction Γ Y :=
  PrincipalBundleB.finsum_isoClass_eq_of_homeomorph φ _ _ (fun _ => rfl) fun _ => rfl

/-- `Z` of a disjoint union of two spaces is the product of their `Z`. -/
theorem untwistedPartitionFunction_sum (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    untwistedPartitionFunction Γ (X ⊕ Y) =
      untwistedPartitionFunction Γ X * untwistedPartitionFunction Γ Y :=
  PrincipalBundleB.finsum_isoClass_sum_eq_mul _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- On the disjoint union of a circle and a point `Z = 1 / #Γ`, for a finite group `Γ`. -/
theorem untwistedPartitionFunction_circle_sum_punit [Finite Γ] :
    untwistedPartitionFunction Γ (Circle ⊕ PUnit.{1}) = 1 / (Nat.card Γ : ℂ) := by
  rw [untwistedPartitionFunction_sum, untwistedPartitionFunction_circle,
    untwistedPartitionFunction_punit, one_mul]

/-- On the empty space `Z = 1`, for a finite group: adding the empty space to a point does not
change the point. -/
theorem untwistedPartitionFunction_of_isEmpty [Finite Γ] (X : Type u) [TopologicalSpace X]
    [IsEmpty X] : untwistedPartitionFunction Γ X = 1 := by
  have hΓ : (1 / (Nat.card Γ : ℂ)) ≠ 0 := by
    have : (Nat.card Γ : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
    exact one_div_ne_zero this
  have h := untwistedPartitionFunction_sum Γ X PUnit.{u + 1}
  rw [untwistedPartitionFunction_eq_of_homeomorph Γ (Homeomorph.emptySum PUnit.{u + 1} X),
    untwistedPartitionFunction_punit] at h
  exact mul_right_cancel₀ hΓ (h.symm.trans (one_mul _).symm)

end BaseChange

section Manifold

/-- On a compact manifold, connected or not, and for a finite group, `Z` is a positive real
number. -/
theorem untwistedPartitionFunction_re_pos (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    0 < (untwistedPartitionFunction Γ X).re := by
  obtain ⟨s, hs, hfin, h⟩ := untwistedPartitionFunction_eq_sum_of_compactSpace Γ X n
  have hne : s.Nonempty := by
    obtain ⟨P, ⟨hP, -⟩, -⟩ := hs (Classical.arbitrary (PrincipalBundleB Γ X))
    exact ⟨P, hP⟩
  rw [h, Complex.re_sum]
  refine Finset.sum_pos (fun P hP => ?_) hne
  have := hfin P hP
  have hpos : 0 < Nat.card (Aut P) := Nat.card_pos
  have hre : (1 / (Nat.card (Aut P) : ℂ)) = ((1 / (Nat.card (Aut P) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, Complex.ofReal_re]
  positivity

end Manifold

section Twisted

open AlgebraicTopology

/-- The twisted partition function of the source's (2.9), for the trivial cocycle of any degree,
is `Z_X`: in the untwisted theory every bundle has action `1`. -/
theorem twistedPartitionFunction_const_one_eq_untwistedPartitionFunction (Γ : Type v) [Group Γ]
    (X : Type u) [TopologicalSpace X] {T : TriangulationB X} {n : ℕ} (o : T.Orientation n) :
    twistedPartitionFunction (fun _ : Fin n → Γ => (1 : Circle))
        (groupCohomology.isMulCocycleOf_const_one 1 n) o = untwistedPartitionFunction Γ X := by
  refine finsum_congr fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  change ((P.action (fun _ => 1) (groupCohomology.isMulCocycleOf_const_one 1 n) o : Circle) :
    ℂ) / _ = 1 / (Nat.card (Aut P) : ℂ)
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_one, map_zero]
  rfl

end Twisted

section Twin

open scoped ENNReal

/-- **Link with `DijkgraafWitten.partitionFunction`.** The library's partition function of the
untwisted theory with values in `[0, ∞]`, the groupoid cardinality of the groupoid of the bundles
given by local trivialisations, is the same number, for a finite group and a compact manifold. -/
theorem partitionFunction_eq_ofReal_re (F : Type u) [Group F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] (n : ℕ) (X : Type u) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    DijkgraafWitten.partitionFunction F X =
      ENNReal.ofReal (untwistedPartitionFunction F X).re := by
  have := PrincipalBundleB.finite_isoClass_of_compactSpace F n X
  have := ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) X
  rw [DijkgraafWitten.partitionFunction_eq_ofReal_finiteGauge F X fun Q =>
    PrincipalBundleB.finite_aut Q, untwistedPartitionFunction_eq_cast, Complex.ratCast_re]

end Twin

end FiniteGauge
