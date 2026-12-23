/-
Tests for the twisted partition function of a finite gauge theory.
-/
import Canon.FiniteGauge.Action
import Canon.FiniteGauge.CharClass.Sanity
import Canon.FiniteGauge.PartitionFunction
import Canon.FiniteGauge.PartitionFunction.Sanity
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.FiniteGauge.LowDegreeAction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.StateSumWeight
import Canon.Lemmas.FiniteGauge.TwistedBaseChange
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Lemmas.Triangulation.Point

/-!
# Tests for the twisted partition function

The tests of the action `⟨P^* ω, [X]⟩` itself are in `Canon/FiniteGauge/CharClass/Sanity.lean`.

The twisted partition function is defined for a cocycle of every degree `n` on an oriented
triangulation of dimension `n`; the tests are in every degree unless a dimension is named.

* The twisted partition function is the sum of `⟨P^* ω, [X]⟩ / #Aut P` over any family of
  representatives of the isomorphism classes.  For the trivial cocycle it is the partition
  function of the untwisted theory; it is complex conjugated when the orientation is reversed;
  in positive dimensions it is `1` on the empty space and `1 / #Γ` on a simply connected space,
  such as a point; it is invariant under homeomorphisms that preserve the fundamental class and
  multiplicative under disjoint unions.  In particular it does not change when the oriented
  triangulation is moved along a homeomorphism, and for the disjoint union of two oriented
  triangulations it is the product of the two.
* Dimension zero: on a point with the sign `1` it is `c / #Γ` for the constant `c`.
* The twisted partition function is bounded in absolute value by the untwisted one; for a
  finite group it is a finite sum of non-zero terms, over finitely many bundles that represent
  the isomorphism classes.
* Dimension three: the twisted partition function of a finite group is the Dijkgraaf–Witten
  state sum of the oriented triangulation; on the triangulated lens space, for the cocycle of
  the cyclic group of order three, it is `i / √3`, and `-i / √3` for the opposite orientation,
  while the untwisted partition function is `1`; for two disjoint copies of the lens space it
  is `-1 / 3`, and for the lens space together with its mirror image it is `1 / 3`.
* On a closed oriented `n`-manifold the twisted partition function does not depend on the
  triangulation: it is the same for all oriented triangulations whose chains are fundamental
  cycles of the manifold.  On the spheres `Sⁿ`, `n ≥ 2`, it is `1 / #Γ`.
-/

namespace FiniteGauge

universe u v

open CategoryTheory AlgebraicTopology MulOpposite

section PartitionFunction

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The twisted partition function is the sum of `⟨P^* ω, [X]⟩ / #Aut P` over any family of
bundles in which every isomorphism class is represented exactly once. -/
theorem twistedPartitionFunction_eq_finsum_of_representatives {ι : Type*}
    (P : ι → PrincipalBundleB Γ X) (hP : ∀ Q : PrincipalBundleB Γ X, ∃! i, IsIsomorphic (P i) Q)
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    twistedPartitionFunction ω hω o =
      ∑ᶠ i, ((P i).action ω hω o : ℂ) / (Nat.card (Aut (P i)) : ℂ) := by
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

/-- Isomorphic bundles contribute the same term `⟨P^* ω, [X]⟩ / #Aut P` to the twisted
partition function: they have the same action and as many automorphisms. -/
theorem action_div_card_aut_eq_of_iso {P Q : PrincipalBundleB Γ X} (e : P ≅ Q)
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    (P.action ω hω o : ℂ) / (Nat.card (Aut P) : ℂ) =
      (Q.action ω hω o : ℂ) / (Nat.card (Aut Q) : ℂ) := by
  rw [action_eq_of_iso e hω o, Nat.card_congr e.conjAut.toEquiv]

/-- When every bundle has action `1`, the twisted partition function is the partition function
of the untwisted theory. -/
theorem twistedPartitionFunction_eq_partitionFunction_of_action_eq_one
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n)
    (h : ∀ P : PrincipalBundleB Γ X, P.action ω hω o = 1) :
    twistedPartitionFunction ω hω o = (partitionFunction Γ X : ℂ) := by
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective (Rat.castHom ℂ).toAddMonoidHom
    Rat.cast_injective _).symm
  refine finsum_congr fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  change ((P.action ω hω o : Circle) : ℂ) / _ = ((P.mass : ℚ) : ℂ)
  rw [h P, PrincipalBundleB.mass]
  simp

/-- For the trivial cocycle the twisted partition function is the partition function of the
untwisted theory. -/
theorem twistedPartitionFunction_one (o : T.Orientation n) :
    twistedPartitionFunction (fun _ : Fin n → Γ => (1 : Circle))
        (groupCohomology.isMulCocycleOf_const_one 1 n) o = (partitionFunction Γ X : ℂ) :=
  twistedPartitionFunction_eq_partitionFunction_of_action_eq_one _ o fun P => action_one P o

/-- Reversing the orientation replaces the twisted partition function by its complex
conjugate. -/
theorem twistedPartitionFunction_eq_conj_of_sign_eq_neg {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) {o o' : T.Orientation n}
    (h : ∀ s, o'.sign s = -o.sign s) :
    twistedPartitionFunction ω hω o' = (starRingEnd ℂ) (twistedPartitionFunction ω hω o) := by
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).toAddMonoidHom
    (starRingEnd ℂ).injective _).symm
  refine finsum_congr fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  change ((P.action ω hω o' : Circle) : ℂ) / _ =
    (starRingEnd ℂ) (((P.action ω hω o : Circle) : ℂ) / _)
  rw [coe_action_eq_conj_of_sign_eq_neg P hω h, map_div₀, Complex.conj_natCast]

/-- The opposite orientation, with all signs reversed, has the complex conjugate twisted
partition function. -/
theorem twistedPartitionFunction_neg {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    twistedPartitionFunction ω hω o.neg = (starRingEnd ℂ) (twistedPartitionFunction ω hω o) :=
  twistedPartitionFunction_eq_conj_of_sign_eq_neg hω fun _ => rfl

/-- On the empty space the twisted partition function is `1`, for every cocycle: the only bundle
is the empty one, its action is `1` and its only automorphism is the identity. -/
theorem twistedPartitionFunction_of_isEmpty [IsEmpty X] {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation (n + 1)) :
    twistedPartitionFunction ω hω o = 1 := by
  rw [twistedPartitionFunction_eq_partitionFunction_of_action_eq_one hω o fun P =>
    action_of_isEmpty P hω o, partitionFunction_of_isEmpty, Rat.cast_one]

/-- On a simply connected, locally path-connected space the twisted partition function is
`1 / #Γ`, for every cocycle: there is one bundle up to isomorphism, its action is `1`, and its
automorphisms are as many as `Γ`. -/
theorem twistedPartitionFunction_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation (n + 1)) :
    twistedPartitionFunction ω hω o = 1 / (Nat.card Γ : ℂ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ X
  rw [twistedPartitionFunction, PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ P]
  change ((P.action ω hω o : Circle) : ℂ) / _ = _
  rw [action_of_simplyConnectedSpace P hω o, P.card_aut_of_simplyConnectedSpace, Circle.coe_one]

/-- On a point the twisted partition function is `1 / #Γ`, in every positive dimension. -/
theorem twistedPartitionFunction_punit {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    {T : TriangulationB PUnit.{u + 1}} (o : T.Orientation (n + 1)) :
    twistedPartitionFunction ω hω o = 1 / (Nat.card Γ : ℂ) :=
  twistedPartitionFunction_of_simplyConnectedSpace hω o

/-- The point has a triangulation, by one vertex, with an orientation in every positive
dimension, the empty family of signs; its twisted partition function is `1 / #Γ`. -/
theorem twistedPartitionFunction_punit_orientation {ω : (Fin (n + 1) → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) :
    twistedPartitionFunction ω hω
        (TriangulationB.punit.orientation.{u} (d := n + 1) n.succ_pos) =
      1 / (Nat.card Γ : ℂ) :=
  twistedPartitionFunction_punit hω _

/-- In dimension zero the point, with the sign `1`, has the twisted partition function
`c / #Γ` for the constant `c`, a cocycle of degree `0`: the one bundle has the action `c`. -/
theorem twistedPartitionFunction_point (c : Circle) :
    twistedPartitionFunction (fun _ : Fin 0 → Γ => c)
        (groupCohomology.isMulCocycleOf_one_degree_zero _)
        (TriangulationB.Orientation.ofSign TriangulationB.punit.{u} fun _ => 1) =
      (c : ℂ) / (Nat.card Γ : ℂ) := by
  obtain ⟨P⟩ := PrincipalBundleB.nonempty_of_simplyConnectedSpace Γ PUnit.{u + 1}
  rw [twistedPartitionFunction, PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ P]
  change ((P.action _ _ _ : Circle) : ℂ) / _ = _
  rw [(action_point P c).1, P.card_aut_of_simplyConnectedSpace]

/-- The twisted partition function is invariant under homeomorphisms that preserve the
orientation: if a homeomorphism carries the fundamental class of an oriented triangulation of
`X` to that of an oriented triangulation of `Y`, the two spaces have the same twisted partition
function. -/
theorem twistedPartitionFunction_eq_of_homeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n)
    {T' : TriangulationB Y} (o' : T'.Orientation n)
    (h : (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (φ : C(X, Y)))).hom
        (T.fundamentalClass o) = T'.fundamentalClass o') :
    twistedPartitionFunction ω hω o' = twistedPartitionFunction ω hω o := by
  symm
  refine PrincipalBundleB.finsum_isoClass_eq_of_homeomorph' φ _ _ fun P => ?_
  change ((P.action ω hω o : Circle) : ℂ) / (Nat.card (Aut P) : ℂ) =
    (((P.mapHomeomorph φ).action ω hω o' : Circle) : ℂ) / (Nat.card (Aut (P.mapHomeomorph φ)) : ℂ)
  rw [action_mapHomeomorph φ P hω o o' h, card_aut_eq_card_end, card_aut_eq_card_end,
    Nat.card_congr (PrincipalBundleB.mapHomeomorphHomEquiv φ P P)]

/-- The twisted partition function is multiplicative: when the fundamental class of an oriented
triangulation of a disjoint union is the sum of the images of the fundamental classes of
oriented triangulations of the two parts, the twisted partition function of the union is the
product of those of the parts. -/
theorem twistedPartitionFunction_sum {Y : Type u} [TopologicalSpace Y]
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation n) {T' : TriangulationB Y} (o' : T'.Orientation n)
    {T'' : TriangulationB (X ⊕ Y)} (o'' : T''.Orientation n)
    (h : T''.fundamentalClass o'' =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom (T.fundamentalClass o) +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom
            (T'.fundamentalClass o')) :
    twistedPartitionFunction ω hω o'' =
      twistedPartitionFunction ω hω o * twistedPartitionFunction ω hω o' := by
  refine PrincipalBundleB.finsum_isoClass_sum_eq_mul' _ _ _ fun P Q => ?_
  change (((P.sum Q).action ω hω o'' : Circle) : ℂ) / (Nat.card (Aut (P.sum Q)) : ℂ) =
    ((P.action ω hω o : Circle) : ℂ) / (Nat.card (Aut P) : ℂ) *
      (((Q.action ω hω o' : Circle) : ℂ) / (Nat.card (Aut Q) : ℂ))
  rw [action_sum P Q hω o o' o'' h, Circle.coe_mul, card_aut_eq_card_end, card_aut_eq_card_end,
    card_aut_eq_card_end,
    ← Nat.card_congr (Equiv.ofBijective _ (PrincipalBundleB.sumHom_bijective (P := P) (P' := P)
      (Q := Q) (Q' := Q))),
    Nat.card_prod, Nat.cast_mul, mul_div_mul_comm]

/-- A homeomorphism from `X` onto `Y` moves an oriented triangulation of `X` to an oriented
triangulation of `Y`, with the same simplicial complex and the same signs; the twisted partition
function does not change. -/
theorem twistedPartitionFunction_mapHomeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    twistedPartitionFunction ω hω (o.mapHomeomorph φ) = twistedPartitionFunction ω hω o :=
  twistedPartitionFunction_eq_of_homeomorph φ hω o _ (T.fundamentalClass_mapHomeomorph o φ).symm

/-- The twisted partition function of the disjoint union of two oriented triangulations, which
triangulates the disjoint union of the two spaces, is the product of the twisted partition
functions of the two. -/
theorem twistedPartitionFunction_orientation_sum {Y : Type u} [TopologicalSpace Y]
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (o : T.Orientation n) {T' : TriangulationB Y} (o' : T'.Orientation n) :
    twistedPartitionFunction ω hω (o.sum o') =
      twistedPartitionFunction ω hω o * twistedPartitionFunction ω hω o' :=
  twistedPartitionFunction_sum hω o o' _ (TriangulationB.fundamentalClass_sum o o')

/-- The twisted partition function is bounded, in absolute value, by the partition function of
the untwisted theory. -/
theorem norm_twistedPartitionFunction_le {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    ‖twistedPartitionFunction ω hω o‖ ≤ ((partitionFunction Γ X : ℚ) : ℝ) := by
  have hcast : ((partitionFunction Γ X : ℚ) : ℝ) =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
        ((Quotient.lift PrincipalBundleB.mass
          (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
            congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)) c :
          ℚ) : ℝ) :=
    AddMonoidHom.map_finsum_of_injective (Rat.castHom ℝ).toAddMonoidHom Rat.cast_injective _
  rw [hcast, twistedPartitionFunction]
  have hnorm : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
      ‖Quotient.lift
        (fun P : PrincipalBundleB Γ X => (P.action ω hω o : ℂ) / (Nat.card (Aut P) : ℂ))
        (fun P Q (h : IsIsomorphic P Q) => h.elim fun e => by
          rw [PrincipalBundleB.action, PrincipalBundleB.charNumber,
            PrincipalBundleB.charClass_eq_of_hom e.hom hω, Nat.card_congr e.conjAut.toEquiv]
          rfl) c‖ =
      ((Quotient.lift PrincipalBundleB.mass
          (fun P Q (h : IsIsomorphic P Q) => h.elim fun e =>
            congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv)) c :
        ℚ) : ℝ) := by
    intro c
    induction c using Quotient.inductionOn with | h P =>
    change ‖((P.action ω hω o : Circle) : ℂ) / (Nat.card (Aut P) : ℂ)‖ = ((P.mass : ℚ) : ℝ)
    rw [norm_div, Circle.norm_coe, Complex.norm_natCast, PrincipalBundleB.mass]
    push_cast
    rfl
  by_cases hfin : (Function.support fun c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) =>
      Quotient.lift
        (fun P : PrincipalBundleB Γ X => (P.action ω hω o : ℂ) / (Nat.card (Aut P) : ℂ))
        (fun P Q (h : IsIsomorphic P Q) => h.elim fun e => by
          rw [PrincipalBundleB.action, PrincipalBundleB.charNumber,
            PrincipalBundleB.charClass_eq_of_hom e.hom hω, Nat.card_congr e.conjAut.toEquiv]
          rfl) c).Finite
  · rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
      finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by
        intro c hc
        rw [Set.Finite.coe_toFinset, Function.mem_support, ← norm_ne_zero_iff, hnorm]
        exact hc)]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun c _ => hnorm c))
  · rw [finsum_of_infinite_support hfin, norm_zero]
    exact finsum_nonneg fun c => by
      rw [← hnorm]
      exact norm_nonneg _

/-- For a finite group no default value enters the twisted partition function of an oriented
triangulation: there are finitely many isomorphism classes of bundles, every bundle has finitely
many automorphisms, and each term `⟨P^* ω, [X]⟩ / #Aut P` has absolute value `1 / #Aut P`. -/
theorem finite_isoClass_and_norm_action_div_card_aut [Finite Γ] {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) ∧
      ∀ P : PrincipalBundleB Γ X, 0 < Nat.card (Aut P) ∧
        ‖(P.action ω hω o : ℂ) / (Nat.card (Aut P) : ℂ)‖ = 1 / (Nat.card (Aut P) : ℝ) := by
  refine ⟨finite_isoClass_of_triangulation T, fun P => ?_⟩
  have := PrincipalBundleB.finite_aut_of_triangulation T P
  refine ⟨Nat.card_pos, ?_⟩
  rw [norm_div, Circle.norm_coe, Complex.norm_natCast]

/-- For a finite group the twisted partition function of an oriented triangulation is a finite
sum: there are finitely many bundles `P 0, …, P (n - 1)` that represent every isomorphism class
exactly once, each has finitely many automorphisms, and the twisted partition function is the
sum of their terms `⟨P^* ω, [X]⟩ / #Aut P`. -/
theorem exists_twistedPartitionFunction_eq_sum [Finite Γ] {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) (o : T.Orientation n) :
    ∃ (n : ℕ) (P : Fin n → PrincipalBundleB Γ X),
      (∀ Q : PrincipalBundleB Γ X, ∃! i, IsIsomorphic (P i) Q) ∧
        (∀ i, 0 < Nat.card (Aut (P i))) ∧
        twistedPartitionFunction ω hω o =
          ∑ i, ((P i).action ω hω o : ℂ) / (Nat.card (Aut (P i)) : ℂ) := by
  have := finite_isoClass_of_triangulation (Γ := Γ) T
  let e := Finite.equivFin (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)))
  have hP : ∀ Q : PrincipalBundleB Γ X, ∃! i, IsIsomorphic ((e.symm i).out) Q := by
    intro Q
    refine ⟨e (Quotient.mk _ Q), ?_, fun j hj => ?_⟩
    · change IsIsomorphic ((e.symm (e (Quotient.mk _ Q))).out) Q
      rw [Equiv.symm_apply_apply]
      exact Quotient.exact
        (Quotient.out_eq (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) Q))
    · change IsIsomorphic ((e.symm j).out) Q at hj
      rw [← e.apply_symm_apply j]
      refine congrArg e ?_
      rw [← Quotient.out_eq (e.symm j)]
      exact Quotient.sound hj
  refine ⟨_, fun i => (e.symm i).out, hP, fun i => ?_, ?_⟩
  · have := PrincipalBundleB.finite_aut_of_triangulation T ((e.symm i).out)
    exact Nat.card_pos
  · rw [twistedPartitionFunction_eq_finsum_of_representatives _ hP hω o,
      finsum_eq_sum_of_fintype]

/-- The twisted partition function of a finite group, for an oriented triangulation, is the
Dijkgraaf–Witten state sum of the triangulation. -/
theorem twistedPartitionFunction_eq_dijkgraafWitten [Finite Γ] (o : T.Orientation 3)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) :
    twistedPartitionFunction (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o =
      T.dijkgraafWitten o ω :=
  (dijkgraafWitten_eq_finsum_isoClass T o hω _ fun _ => rfl).symm

/-- For the trivial cocycle of degree three the twisted partition function of a finite group is
the state sum of the trivial function. -/
theorem twistedPartitionFunction_one_eq_dijkgraafWitten [Finite Γ] (o : T.Orientation 3) :
    twistedPartitionFunction (fun _ : Fin 3 → Γ => (1 : Circle))
        (groupCohomology.isMulCocycleOf_const_one 1 3) o =
      T.dijkgraafWitten o (1 : Γ → Γ → Γ → Circle) :=
  twistedPartitionFunction_eq_dijkgraafWitten o groupCohomology.isMulCocycle₃_one

/-- The twist changes the theory: on the triangulated lens space the partition function twisted
by the cocycle of the cyclic group of order three is not the untwisted partition function. -/
theorem twistedPartitionFunction_lens_ne_partitionFunction :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        LensThreeOne.orientation ≠
      (partitionFunction (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization : ℂ) := by
  rw [← twistedPartitionFunction_one LensThreeOne.orientation,
    twistedPartitionFunction_one_eq_dijkgraafWitten,
    twistedPartitionFunction_eq_dijkgraafWitten _ LensThreeOne.isMulCocycle₃_cocycle]
  refine TriangulationB.dijkgraafWitten_ne_dijkgraafWitten_one _ _ _ LensThreeOne.colouring ?_
  rw [LensThreeOne.prod_cocycle_colouring]
  exact LensThreeOne.toCircle_one_ne_one

/-- The twisted partition function of the triangulated lens space, for the cyclic group of order
three and its cocycle, is the complex number `i / √3`: the trivial bundle counts `1 / 3` and
the two other bundles count `exp (2 * π * I / 3) / 3` each. -/
theorem twistedPartitionFunction_lensThreeOne :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        LensThreeOne.orientation = Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [twistedPartitionFunction_eq_dijkgraafWitten _ LensThreeOne.isMulCocycle₃_cocycle,
    LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt]

/-- With the opposite orientation the twisted partition function of the triangulated lens space
is `-i / √3`. -/
theorem twistedPartitionFunction_lensThreeOne_neg
    (o' : LensThreeOne.triangulation.Orientation 3)
    (h : ∀ s, o'.sign s = -LensThreeOne.orientation.sign s) :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf o' =
      -Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [twistedPartitionFunction_eq_conj_of_sign_eq_neg _ h, twistedPartitionFunction_lensThreeOne,
    map_div₀, Complex.conj_I, Complex.conj_ofReal]

/-- The triangulated lens space with the opposite orientation, all signs reversed, has the
twisted partition function `-i / √3`. -/
theorem twistedPartitionFunction_lensThreeOne_orientation_neg :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        LensThreeOne.orientation.neg = -Complex.I / (Real.sqrt 3 : ℝ) :=
  twistedPartitionFunction_lensThreeOne_neg _ fun _ => rfl

/-- The disjoint union of two copies of the triangulated lens space, a closed oriented manifold
with two components, has the twisted partition function `(i / √3) ^ 2 = -1 / 3`. -/
theorem twistedPartitionFunction_lensThreeOne_sum :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        (LensThreeOne.orientation.sum LensThreeOne.orientation) = -1 / 3 := by
  rw [twistedPartitionFunction_orientation_sum, twistedPartitionFunction_lensThreeOne,
    div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The disjoint union of the triangulated lens space and of the same space with the opposite
orientation has the twisted partition function `(i / √3) * (-i / √3) = 1 / 3`, the square of
the absolute value. -/
theorem twistedPartitionFunction_lensThreeOne_sum_neg :
    twistedPartitionFunction
        (fun g : Fin 3 → Multiplicative (ZMod 3) => LensThreeOne.cocycle (g 0) (g 1) (g 2))
        LensThreeOne.isMulCocycle₃_cocycle.isMulCocycleOf
        (LensThreeOne.orientation.sum LensThreeOne.orientation.neg) = 1 / 3 := by
  rw [twistedPartitionFunction_orientation_sum, twistedPartitionFunction_lensThreeOne,
    twistedPartitionFunction_lensThreeOne_orientation_neg, div_mul_div_comm, mul_neg,
    Complex.I_mul_I, neg_neg, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The untwisted partition function of the triangulated lens space for the cyclic group of
order three is `1`: three bundles, each with three automorphisms. -/
theorem partitionFunction_lensThreeOne :
    partitionFunction (Multiplicative (ZMod 3)) LensThreeOne.complex.stdRealization = 1 := by
  have h := twistedPartitionFunction_one (Γ := Multiplicative (ZMod 3)) LensThreeOne.orientation
  rw [twistedPartitionFunction_one_eq_dijkgraafWitten, LensThreeOne.dijkgraafWitten_one] at h
  exact_mod_cast h.symm

end PartitionFunction

section ClosedManifold

open AlgebraicTopology
open scoped Manifold

variable {Γ : Type v} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {n : ℕ}

/-- The twisted partition function of a closed oriented `n`-manifold does not depend on the
triangulation: two oriented triangulations whose chains `∑ sign Δ • Δ` are fundamental cycles of
the manifold for the same orientation have the same twisted partition function. -/
theorem twistedPartitionFunction_eq_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    {T T' : TriangulationB M} (o : T.Orientation n) (o' : T'.Orientation n)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex n, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (h' : Manifold.IsFundamentalCycle oM
      (∑ s : T'.Simplex n, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ)))
    {ω : (Fin n → Γ) → Circle}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) :
    twistedPartitionFunction ω hω o = twistedPartitionFunction ω hω o' := by
  simp only [twistedPartitionFunction, PrincipalBundleB.action,
    TriangulationB.fundamentalClass_eq_of_isFundamentalCycle_singularChain h h']

/-- The sphere `Sⁿ`, `n ≥ 2`, the unit sphere of `ℝⁿ⁺¹` with its standard orientation, has an
oriented triangulation whose chain is a fundamental cycle, and on every oriented triangulation
of it the twisted partition function is `1 / #Γ`, for every cocycle of degree `n`. -/
theorem twistedPartitionFunction_sphere (m : ℕ) :
    (∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1))
      (o : T.Orientation (m + 2)), Manifold.IsFundamentalCycle (Manifold.sphereOrientation (m + 2))
        (∑ s : T.Simplex (m + 2), Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) ∧
      ∀ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1))
        (o : T.Orientation (m + 2)) (ω : (Fin (m + 2) → Γ) → Circle)
        (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) ω),
        twistedPartitionFunction ω hω o = 1 / (Nat.card Γ : ℂ) := by
  refine ⟨⟨Manifold.sphereTriangulation (m + 2), Manifold.sphereTriangulationOrientation (m + 2),
    Manifold.isFundamentalCycle_sphereTriangulation (m + 2)⟩, fun T o ω hω => ?_⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := m + 2) (by omega)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 2))) _
  exact twistedPartitionFunction_of_simplyConnectedSpace hω o

end ClosedManifold

end FiniteGauge
