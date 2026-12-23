/-
Tests for the partition function of untwisted finite gauge theory.
-/
import Canon.FiniteGauge.Action
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the partition function

* The mass of a bundle depends only on its isomorphism class, and over a connected base it is
  the reciprocal of the order of the centraliser of the holonomy: `1 / #Γ` for a commutative
  group.
* The partition function is the sum of the masses of any family of bundles that represents
  every isomorphism class once.
* Values: `1` on the empty space, `1 / #Γ` on a point and on every simply connected space, `1`
  on the circle; on a connected manifold, `#Γ` times the partition function is the number of
  homomorphisms from the fundamental group to `Γ`.  The source's example: the two bundles over
  the circle for the group with two elements, each of mass `1 / 2`.
* It is not the number of isomorphism classes of bundles.
* Homeomorphic spaces have the same partition function, and the partition function of a
  disjoint union is the product of the partition functions of the parts.
* For a finite group and a compact manifold, connected or not, the sum defining it is a finite
  sum of reciprocals of positive integers, and it is positive.
* The twisted partition function, for the trivial cocycle, is the partition function.
-/

namespace FiniteGauge

universe u v

open CategoryTheory

section Mass

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Isomorphic bundles have the same mass. -/
theorem mass_eq_of_iso {P Q : PrincipalBundleB Γ X} (e : P ≅ Q) : P.mass = Q.mass :=
  congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)

/-- Over a connected base the mass of a bundle is the reciprocal of the order of the centraliser
of the image of its holonomy. -/
theorem mass_eq_one_div_card_centralizer [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    P.mass = 1 / (Nat.card (Subgroup.centralizer (Set.range (P.holonomy e))) : ℚ) := by
  rw [PrincipalBundleB.mass, P.card_aut e]

/-- Over a connected base and for a commutative group, every bundle has mass `1 / #Γ`. -/
theorem mass_eq_one_div_card_of_commGroup {A : Type v} [CommGroup A] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : PrincipalBundleB A X) :
    P.mass = 1 / (Nat.card A : ℚ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := P.nonempty_fiber x
  have h : Subgroup.centralizer (Set.range (P.holonomy e)) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr fun a _ =>
      Subgroup.mem_center_iff.mpr fun b => mul_comm b a
  rw [mass_eq_one_div_card_centralizer P e, h, Nat.card_congr Subgroup.topEquiv.toEquiv]

/-- For a finite group and a connected base, a bundle has finitely many automorphisms, and
their number divides the order of the group. -/
theorem finite_aut_and_card_aut_dvd [Finite Γ] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : PrincipalBundleB Γ X) :
    Finite (Aut P) ∧ Nat.card (Aut P) ∣ Nat.card Γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := P.nonempty_fiber x
  have h := P.card_aut e
  refine ⟨Nat.finite_of_card_ne_zero ?_, ?_⟩
  · rw [h]
    exact Nat.card_pos.ne'
  · rw [h]
    exact Subgroup.card_subgroup_dvd_card _

/-- For a finite group and a connected base, the mass of a bundle is positive. -/
theorem mass_pos [Finite Γ] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : PrincipalBundleB Γ X) : 0 < P.mass := by
  have := (finite_aut_and_card_aut_dvd P).1
  have h : 0 < Nat.card (Aut P) := Nat.card_pos
  rw [PrincipalBundleB.mass]
  positivity

end Mass

section Representatives

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The partition function is the sum of `1 / #Aut P` over any family of bundles in which every
isomorphism class is represented exactly once. -/
theorem partitionFunction_eq_finsum_of_representatives {ι : Type*}
    (P : ι → PrincipalBundleB Γ X)
    (hP : ∀ Q : PrincipalBundleB Γ X, ∃! i, IsIsomorphic (P i) Q) :
    partitionFunction Γ X = ∑ᶠ i, 1 / (Nat.card (Aut (P i)) : ℚ) := by
  symm
  refine finsum_eq_of_bijective (fun i => Quotient.mk (isIsomorphicSetoid _) (P i)) ⟨?_, ?_⟩
    fun i => rfl
  · intro i j h
    obtain ⟨k, -, hk⟩ := hP (P j)
    rw [hk i (Quotient.exact h), hk j ⟨Iso.refl _⟩]
  · intro c
    induction c using Quotient.inductionOn with | h Q =>
    obtain ⟨i, hi, -⟩ := hP Q
    exact ⟨i, Quotient.sound hi⟩

end Representatives

section Values

variable (Γ : Type v) [Group Γ]

/-- On the empty space the partition function is `1`: the only bundle is the empty one, and its
only automorphism is the identity. -/
theorem partitionFunction_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    partitionFunction Γ X = 1 := by
  let _ : TopologicalSpace PEmpty.{max u v + 1} := ⊥
  let _ : MulAction Γᵐᵒᵖ PEmpty.{max u v + 1} :=
    { smul := fun _ e => e
      mul_smul := fun _ _ _ => rfl
      one_smul := fun _ => rfl }
  let P : PrincipalBundleB Γ X :=
    { TotalSpace := PEmpty.{max u v + 1}
      proj := (Homeomorph.empty : PEmpty.{max u v + 1} ≃ₜ X)
      isQuotientCoveringMap :=
        { toIsQuotientMap := (Homeomorph.empty : PEmpty.{max u v + 1} ≃ₜ X).isQuotientMap
          continuous_const_smul := fun _ => continuous_of_discreteTopology
          apply_eq_iff_mem_orbit := fun {e₁} => e₁.elim
          disjoint := fun e => e.elim } }
  have hempty : ∀ Q : PrincipalBundleB Γ X, IsEmpty Q.TotalSpace := fun Q =>
    ⟨fun e => isEmptyElim (Q.proj e)⟩
  have hsub : ∀ Q R : PrincipalBundleB Γ X, Subsingleton (Q ⟶ R) := fun Q R =>
    ⟨fun f g => PrincipalBundleB.Hom.ext (funext fun e => ((hempty Q).false e).elim)⟩
  have hhom : ∀ Q R : PrincipalBundleB Γ X, Nonempty (Q ⟶ R) := fun Q R =>
    ⟨{  toFun := fun e => ((hempty Q).false e).elim
        continuous_toFun := continuous_of_const fun e => ((hempty Q).false e).elim
        map_smul' := fun _ e => ((hempty Q).false e).elim
        proj_toFun := fun e => ((hempty Q).false e).elim }⟩
  have hiso : ∀ Q R : PrincipalBundleB Γ X, IsIsomorphic Q R := fun Q R => by
    obtain ⟨f⟩ := hhom Q R
    obtain ⟨g⟩ := hhom R Q
    exact ⟨⟨f, g, (hsub Q Q).elim _ _, (hsub R R).elim _ _⟩⟩
  have haut : Nat.card (Aut P) = 1 := by
    have : Subsingleton (Aut P) := ⟨fun a b => Iso.ext ((hsub P P).elim _ _)⟩
    exact Nat.card_unique
  rw [partitionFunction_eq_finsum_of_representatives (fun _ : Unit => P) fun Q =>
    ⟨(), hiso P Q, fun _ _ => rfl⟩, finsum_unique, haut]
  simp

/-- On a simply connected, locally path-connected space the partition function is `1 / #Γ`:
there is one bundle up to isomorphism, and its automorphisms are as many as `Γ`. -/
theorem partitionFunction_of_simplyConnectedSpace (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    partitionFunction Γ X = 1 / (Nat.card Γ : ℚ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ X
  rw [partitionFunction, PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ P]
  change P.mass = _
  rw [PrincipalBundleB.mass, P.card_aut_of_simplyConnectedSpace]

/-- On a point the partition function is `1 / #Γ`. -/
theorem partitionFunction_punit : partitionFunction Γ PUnit.{u + 1} = 1 / (Nat.card Γ : ℚ) :=
  partitionFunction_of_simplyConnectedSpace Γ PUnit

/-- For an infinite group the partition function of a point takes the default value `0`: the
only bundle has infinitely many automorphisms. -/
theorem partitionFunction_punit_of_infinite [Infinite Γ] :
    partitionFunction Γ PUnit.{u + 1} = 0 := by
  rw [partitionFunction_punit, Nat.card_eq_zero_of_infinite]
  simp

/-- The partition function of a point is not the number of isomorphism classes of bundles over
the point, for a finite group with more than one element. -/
theorem partitionFunction_punit_ne_card_isoClasses [Finite Γ] [Nontrivial Γ] :
    partitionFunction Γ PUnit.{u + 1} ≠
      (Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) : ℚ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ PUnit.{u + 1}
  have : Unique (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) :=
    { default := Quotient.mk _ P
      uniq := fun c => by
        induction c using Quotient.inductionOn with | h Q =>
        exact Quotient.sound (PrincipalBundleB.isIsomorphic_of_simplyConnectedSpace Q P) }
  have hc : Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{u + 1}))) = 1 :=
    Nat.card_unique
  have h : (1 : ℚ) < Nat.card Γ := by exact_mod_cast Finite.one_lt_card
  rw [partitionFunction_punit, hc, Nat.cast_one]
  intro h1
  rw [div_eq_iff (by positivity)] at h1
  linarith

variable {Γ}

/-- On a path-connected, locally path-connected, semilocally simply connected space, and for a
finite group `Γ`, the partition function times `#Γ` is the number of homomorphisms from the
fundamental group to `Γ`. -/
theorem partitionFunction_mul_card_eq_card_monoidHom [Finite Γ] {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (x : X) :
    partitionFunction Γ X * (Nat.card Γ : ℚ) =
      (Nat.card (FundamentalGroup X x →* Γ) : ℚ) := by
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  rw [partitionFunction_eq_card_div_card hX x]
  field_simp

variable (Γ)

/-- The partition function of the circle is `1`, for every finite group. -/
theorem partitionFunction_circle [Finite Γ] : partitionFunction Γ Circle = 1 := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hX : SemilocallySimplyConnected Circle :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have hcard : Nat.card (FundamentalGroup Circle 1 →* Γ) = Nat.card Γ :=
    Nat.card_congr ((Circle.fundamentalGroupEquiv 1).monoidHomCongrLeftEquiv.trans
      (zpowersHom Γ).symm)
  rw [partitionFunction_eq_card_div_card hX 1, hcard, div_self hΓ]

/-- The source's example: over the circle, for the group with two elements, there are exactly
two principal bundles up to isomorphism, each has two automorphisms, and the partition function
is `1 / 2 + 1 / 2`. -/
theorem partitionFunction_circle_zmod_two :
    ∃ P Q : PrincipalBundleB (Multiplicative (ZMod 2)) Circle,
      ¬ IsIsomorphic P Q ∧ (∀ R, IsIsomorphic P R ∨ IsIsomorphic Q R) ∧
      Nat.card (Aut P) = 2 ∧ Nat.card (Aut Q) = 2 ∧
      partitionFunction (Multiplicative (ZMod 2)) Circle =
        1 / (Nat.card (Aut P) : ℚ) + 1 / (Nat.card (Aut Q) : ℚ) := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hcard : Nat.card (Quotient (isIsomorphicSetoid
      (PrincipalBundleB (Multiplicative (ZMod 2)) Circle))) = 2 := by
    rw [PrincipalBundleB.card_isoClass_circle,
      ← Nat.card_congr (ConjClasses.mkEquiv (α := Multiplicative (ZMod 2))),
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨x, y, hxy, huniv⟩ := Nat.card_eq_two_iff.mp hcard
  have haut : ∀ R : PrincipalBundleB (Multiplicative (ZMod 2)) Circle, Nat.card (Aut R) = 2 := by
    intro R
    have h := mass_eq_one_div_card_of_commGroup R
    rw [PrincipalBundleB.mass, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)),
      Fintype.card_multiplicative, ZMod.card] at h
    have h2 : (Nat.card (Aut R) : ℚ) = 2 := by
      rw [one_div, one_div] at h
      exact_mod_cast inv_injective h
    exact_mod_cast h2
  have hmem : ∀ c : Quotient (isIsomorphicSetoid
      (PrincipalBundleB (Multiplicative (ZMod 2)) Circle)), c = x ∨ c = y := fun c => by
    have : c ∈ ({x, y} : Set _) := huniv ▸ Set.mem_univ c
    simpa using this
  refine ⟨x.out, y.out, fun h => hxy ?_, fun R => ?_, haut _, haut _, ?_⟩
  · rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact Quotient.sound h
  · rcases hmem (Quotient.mk _ R) with h | h
    · exact Or.inl (Quotient.exact ((Quotient.out_eq x).trans h.symm))
    · exact Or.inr (Quotient.exact ((Quotient.out_eq y).trans h.symm))
  · rw [partitionFunction_eq_finsum_of_representatives
      (fun b : Bool => if b then x.out else y.out) fun R => ?_, finsum_eq_sum_of_fintype]
    · simp
    · rcases hmem (Quotient.mk _ R) with h | h
      · refine ⟨true, Quotient.exact ((Quotient.out_eq x).trans h.symm), fun b hb => ?_⟩
        cases b
        · exact absurd ((Quotient.out_eq y).symm.trans ((Quotient.sound hb).trans h)) hxy.symm
        · rfl
      · refine ⟨false, Quotient.exact ((Quotient.out_eq y).trans h.symm), fun b hb => ?_⟩
        cases b
        · rfl
        · exact absurd ((Quotient.out_eq x).symm.trans ((Quotient.sound hb).trans h)) hxy

end Values

section BaseChange

variable (Γ : Type v) [Group Γ]

/-- Homeomorphic spaces have the same partition function. -/
theorem partitionFunction_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : X ≃ₜ Y) : partitionFunction Γ X = partitionFunction Γ Y :=
  PrincipalBundleB.finsum_isoClass_eq_of_homeomorph φ _ _ (fun _ => rfl) fun _ => rfl

/-- The partition function of a disjoint union of two spaces is the product of their partition
functions. -/
theorem partitionFunction_sum (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    partitionFunction Γ (X ⊕ Y) = partitionFunction Γ X * partitionFunction Γ Y :=
  PrincipalBundleB.finsum_isoClass_sum_eq_mul _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- On the space with two points the partition function is `1 / #Γ ^ 2`. -/
theorem partitionFunction_punit_sum_punit :
    partitionFunction Γ (PUnit.{u + 1} ⊕ PUnit.{u + 1}) = 1 / (Nat.card Γ : ℚ) ^ 2 := by
  rw [partitionFunction_sum, partitionFunction_punit, one_div_mul_one_div, sq]

/-- On the disjoint union of a circle and a point the partition function is `1 / #Γ`, for a
finite group `Γ`. -/
theorem partitionFunction_circle_sum_punit [Finite Γ] :
    partitionFunction Γ (Circle ⊕ PUnit.{1}) = 1 / (Nat.card Γ : ℚ) := by
  rw [partitionFunction_sum, partitionFunction_circle, partitionFunction_punit, one_mul]

end BaseChange

section Twisted

open AlgebraicTopology

/-- The twisted partition function of the source's (2.9), for the trivial cocycle of any
degree, is the partition function: each bundle then has action `1`. -/
theorem twistedPartitionFunction_const_one_eq_partitionFunction (Γ : Type v) [Group Γ]
    (X : Type u) [TopologicalSpace X] {T : TriangulationB X} {n : ℕ} (o : T.Orientation n) :
    twistedPartitionFunction (fun _ : Fin n → Γ => (1 : Circle))
        (groupCohomology.isMulCocycleOf_const_one 1 n) o = (partitionFunction Γ X : ℂ) := by
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective (Rat.castHom ℂ).toAddMonoidHom
    Rat.cast_injective _).symm
  refine finsum_congr fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  change ((P.action (fun _ => 1) (groupCohomology.isMulCocycleOf_const_one 1 n) o : Circle) :
    ℂ) / _ = ((P.mass : ℚ) : ℂ)
  rw [PrincipalBundleB.action, PrincipalBundleB.charNumber, P.charClass_one, map_zero,
    PrincipalBundleB.mass]
  change ((1 : Circle) : ℂ) / _ = _
  simp

end Twisted

section Manifold

/-- The source's finite sum: for a finite group and a compact manifold, connected or not, there
is a finite set of bundles which represents every isomorphism class exactly once, each of its
bundles has finitely many automorphisms, and the partition function is the sum of `1 / #Aut P`
over this set.  No default value enters. -/
theorem partitionFunction_eq_sum_of_compactSpace (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ)
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    ∃ s : Finset (PrincipalBundleB Γ X),
      (∀ Q : PrincipalBundleB Γ X, ∃! P, P ∈ s ∧ IsIsomorphic P Q) ∧
      (∀ P ∈ s, Finite (Aut P)) ∧
      partitionFunction Γ X = ∑ P ∈ s, 1 / (Nat.card (Aut P) : ℚ) := by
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
  · rw [Finset.sum_map, partitionFunction_eq_finsum_of_representatives
      (fun c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) => c.out) fun Q => ?_,
      finsum_eq_sum_of_fintype]
    · rfl
    · refine ⟨Quotient.mk _ Q, hout Q, fun c hc => ?_⟩
      rw [← Quotient.out_eq c]
      exact Quotient.sound hc

/-- The partition function of a compact manifold, connected or not, for a finite group, is
positive. -/
theorem partitionFunction_pos (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : 0 < partitionFunction Γ X := by
  have := PrincipalBundleB.finite_isoClass_of_compactSpace Γ n X
  have := ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) X
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))
  unfold partitionFunction
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun c _ => ?_)
    ⟨Quotient.mk _ (Classical.arbitrary _), Finset.mem_univ _⟩
  induction c using Quotient.inductionOn with | h P =>
  have := PrincipalBundleB.finite_aut P
  have h : 0 < Nat.card (Aut P) := Nat.card_pos
  change 0 < 1 / (Nat.card (Aut P) : ℚ)
  positivity

end Manifold

end FiniteGauge
