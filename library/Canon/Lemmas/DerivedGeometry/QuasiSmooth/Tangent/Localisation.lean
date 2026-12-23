import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Locality
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Localization.Submodule

/-!
# Classes of degree two of a localisation

Along the map from a semifree algebra to its localisation at a cycle `a` every class of degree
two is related to exactly one class of the localisation.  If the classes of pairs are finitely
generated and projective, the classes of the localisation are those of the algebra with `[a]`
inverted: every class comes from the algebra after multiplication by a power of `[a]`, and a
class related to zero is killed by a power of `[a]`.

* `DerivedGeometry.Localisation.existsUnique_isRelatedClass_incl`: the related class;
* `DerivedGeometry.Localisation.exists_pow_smul_isRelatedClass_incl`: classes of the localisation;
* `DerivedGeometry.Localisation.exists_pow_smul_eq_zero_of_isRelatedClass_incl`: classes related
  to zero.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open Amplitude DGModule FreeGenerators DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- The values of a multiple of a cycle by a class of degree zero. -/
theorem classValue_scalar_comp (G : FreeGenerators A) (b : A.zeroCycles)
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) (i : G.Index) :
    classValue G G ((scalarCycle (DGModule.self A.obj) b).1.comp g.1 :) i =
      A.toZeroHomology b * classValue G G g.1 i := by
  refine (map_mul G.classZero b.1 _).trans ?_
  rw [classZero_cycle]
  rfl

namespace Localisation

variable (a : A.zeroCycles) (G : FreeGenerators A)

/-- A localisation of a semifree algebra is semifree. -/
instance [Fact (IsSemifree A)] : Fact (IsSemifree (algebra a)) :=
  ⟨CellExtension.isSemifree_total _ (CellExtension.isSemifree_total _ Fact.out)⟩

/-- Values on the old generators, on old chains. -/
theorem linearCombination_baseMap_push
    (φ' : (generators a G).Index → (algebra a).zeroHomology) (z : G.LinearModule) :
    Finsupp.linearCombination (algebra a).zeroHomology φ'
        (baseMap a G (push (zeroMap a).toRingHom z)) =
      evalValues G (incl a) (fun i => φ' (baseIndex a G i)) z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add p q hp hq =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hp, hq]
  | single i c =>
    rw [push_single, show baseMap a G (Finsupp.single i _) = Finsupp.single (baseIndex a G i) _
      from Finsupp.mapDomain_single, Finsupp.linearCombination_single, evalValues_single,
      smul_eq_mul]
    rfl

theorem linearPart_incl_gen (i : G.Index) :
    (generators a G).linearPart ((incl a).hom.toAlgHom (G.gen i)) =
      Finsupp.single (baseIndex a G i) 1 := by
  rw [← gen_baseIndex, linearPart_gen]

theorem linearPart_d_baseIndex (i : G.Index) :
    (generators a G).linearPart ((algebra a).obj.d ((generators a G).gen (baseIndex a G i))) =
      baseMap a G (push (zeroMap a).toRingHom (G.linearPart (A.obj.d (G.gen i)))) := by
  rw [gen_baseIndex, ← (incl a).hom.map_d, linearPart_incl]

/-- Related values along the inclusion. -/
theorem isRelatedValues_incl_iff (φ : G.Index → A.zeroHomology)
    (φ' : (generators a G).Index → (algebra a).zeroHomology) :
    IsRelatedValues G (generators a G) (incl a) φ φ' ↔
      ∃ ψ : G.Index → (algebra a).zeroHomology, ∀ i, G.degree i = 1 →
        zeroMap a (φ i) - φ' (baseIndex a G i) =
          evalValues G (incl a) ψ (G.linearPart (A.obj.d (G.gen i))) := by
  unfold IsRelatedValues
  simp only [linearPart_incl_gen, Finsupp.linearCombination_single, one_smul]

variable (hexact : IsExactAfterTensor G)
  (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece (d + 2),
    ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)

include hexact hcontract in
/-- **The related class.** Every class of degree two is related to exactly one class of the
localisation. -/
theorem existsUnique_isRelatedClass_incl [Fact (IsSemifree A)]
    (hcontract' : ∀ d, ∃ h : (generators a G).linearPiece (d + 1) →ₗ[(algebra a).zeroHomology]
        (generators a G).linearPiece (d + 2), ∀ z, (generators a G).linearDiff (d + 1)
          (h ((generators a G).linearDiff (d + 1) z)) = (generators a G).linearDiff (d + 1) z)
    (c : DegreeTwoClass A) : ∃! c', IsRelatedClass (incl a) c c' := by
  classical
  have hexact' := isExactAfterTensor_generators a G hexact
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  let φ : G.Index → A.zeroHomology := classValue G G g.1
  let φ' : (generators a G).Index → (algebra a).zeroHomology :=
    Function.extend (baseIndex a G) (fun i => zeroMap a (φ i)) 0
  have hφ' : ∀ i, φ' (baseIndex a G i) = zeroMap a (φ i) := fun i =>
    (baseIndex_injective a G).extend_apply _ _ i
  have h₁ : ∀ j, (generators a G).degree j ≠ 1 → φ' j = 0 := fun j hj => by
    by_cases h : ∃ i, baseIndex a G i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hφ', show φ i = 0 from classValue_of_degree_ne G G (𝟙 A) (n := -1) g.2.1
        (by rw [degree_baseIndex] at hj; omega), map_zero]
    · exact Function.extend_apply' _ _ _ h
  have heval : ∀ z, evalValues G (incl a) (fun i => zeroMap a (φ i)) z =
      zeroMap a (Finsupp.linearCombination A.zeroHomology φ z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
    | single i x =>
      rw [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul]
  have h₂ : ∀ j, (generators a G).degree j = 2 → evalValues (generators a G) (𝟙 _) φ'
      ((generators a G).linearPart ((algebra a).obj.d ((generators a G).gen j))) = 0 := by
    intro j hj
    rcases index_cases a G j with ⟨i, rfl⟩ | rfl | rfl
    · rw [evalValues_id, linearPart_d_baseIndex, linearCombination_baseMap_push, funext hφ',
        heval, show G.linearPart (A.obj.d (G.gen i)) = G.linearD (Finsupp.single i 1) by
          rw [G.linearD_single, one_smul], linearCombination_classValue_linearD, map_zero]
    · rw [degree_inverseIndex] at hj; omega
    · rw [degree_inverterIndex] at hj; omega
  obtain ⟨g', hg'⟩ := exists_homCycles_classValue (generators a G) (generators a G) (𝟙 _) hexact'
    hcontract' φ' h₁ h₂
  refine ⟨homClass ⟨g'.1, g'.2⟩, ?_, fun c' hc' => ?_⟩
  · refine (isRelatedClass_iff_values G (generators a G) hexact hcontract (incl a) g
      ⟨g'.1, g'.2⟩).2 ((isRelatedValues_incl_iff a G _ _).2 ⟨0, fun i _ => ?_⟩)
    rw [evalValues_zero]
    exact sub_eq_zero.2 ((congrFun hg' _).trans (hφ' i)).symm
  obtain ⟨g₂, rfl⟩ := QuotientAddGroup.mk_surjective c'
  obtain ⟨ψ, hψ⟩ := (isRelatedValues_incl_iff a G _ _).1
    ((isRelatedClass_iff_values G (generators a G) hexact hcontract (incl a) g g₂).1 hc')
  -- the difference of the two classes comes from degree zero
  let t : (algebra a).zeroHomology := (algebra a).toZeroHomology (inverse a)
  let E : (algebra a).zeroHomology := evalValues G (incl a) ψ (G.linearPart a.1)
  let δ : (algebra a).zeroHomology :=
    φ' (inverterIndex a G) - classValue (generators a G) (generators a G) g₂.1 (inverterIndex a G)
  let Ψ : (generators a G).Index → (algebra a).zeroHomology :=
    Function.extend (baseIndex a G) ψ fun _ => t * (δ - t * E)
  have hΨ : ∀ i, Ψ (baseIndex a G i) = ψ i := fun i => (baseIndex_injective a G).extend_apply _ _ i
  refine (isRelatedClass_id_iff (generators a G) hexact' hcontract' _ _).1
    ((isRelatedClass_iff_values (generators a G) (generators a G) hexact' hcontract' _ g₂
      ⟨g'.1, g'.2⟩).2 ⟨-Ψ, fun j hj => ?_⟩)
  rw [evalValues_neg, evalValues_id, mapZeroHomology_id_apply,
    show (generators a G).linearPart ((𝟙 (algebra a) : algebra a ⟶ algebra a).hom.toAlgHom
      ((generators a G).gen j)) = Finsupp.single j 1 from (generators a G).linearPart_gen j,
    Finsupp.linearCombination_single, one_smul, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub,
    sub_eq_zero, show classValue (generators a G) (generators a G) g'.1 j = φ' j from congrFun hg' j]
  rcases index_cases a G j with ⟨i, rfl⟩ | rfl | rfl
  · rw [linearPart_d_baseIndex, linearCombination_baseMap_push, funext hΨ, hφ',
      ← hψ i hj, add_sub_cancel]
  · rw [degree_inverseIndex] at hj; omega
  · have hLP : (generators a G).linearPart
        ((algebra a).obj.d ((generators a G).gen (inverterIndex a G))) =
        Finsupp.single (inverseIndex a G) (zeroMap a (A.toZeroHomology a)) +
          t • baseMap a G (push (zeroMap a).toRingHom (G.linearPart a.1)) := by
      have h := linearD_inverterIndex a G 1
      rwa [linearD_single, one_smul, one_mul, one_mul] at h
    have hinv : Ψ (inverseIndex a G) = t * (δ - t * E) := Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      baseIndex_ne_inverseIndex a G i hi
    rw [hLP, map_add, map_smul, linearCombination_baseMap_push, funext hΨ,
      Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, hinv, ← mul_assoc,
      mapZeroHomology_mul_inverse a G, one_mul, sub_add_cancel]
    exact add_sub_cancel _ _

/-! ### Base change -/

variable {n : ℕ} {x : Fin n → A.zeroCycles} [IsNoetherianRing A.zeroHomology]
  (hx : Function.Surjective (Presentation.classMap x)) (hfin : IsFiniteDegreeOne G)

include hx hexact hfin in
/-- The contractions of the boundaries of the localisation. -/
theorem exists_contraction_generators (d : ℕ) :
    ∃ h : (generators a G).linearPiece (d + 1) →ₗ[(algebra a).zeroHomology]
        (generators a G).linearPiece (d + 2), ∀ z, (generators a G).linearDiff (d + 1)
          (h ((generators a G).linearDiff (d + 1) z)) = (generators a G).linearDiff (d + 1) z := by
  let := (zeroMap a).toRingHom.toAlgebra
  have := isLocalization_zeroMap a G
  have := IsLocalization.isNoetherianRing (Submonoid.powers (A.toZeroHomology a))
    (algebra a).zeroHomology ‹IsNoetherianRing A.zeroHomology›
  exact exists_contraction (generators a G) (coordinates a x) (classMap_surjective a G x hx)
    (isExactAfterTensor_generators a G hexact) (isFiniteDegreeOne_generators a G hfin) d

include hx hexact hfin in
omit a in
/-- Finitely many chains of degree one and coordinates along them, modulo boundaries and lifts
of chains of degree zero. -/
theorem exists_finite_coordinates :
    ∃ (σ : G.linearPiece 0 →ₗ[A.zeroHomology] G.linearPiece 1) (m : ℕ)
      (w : Fin m → G.linearPiece 1)
      (coord : Fin m → G.linearPiece 1 →ₗ[A.zeroHomology] A.zeroHomology),
      (∀ l η, coord l (G.linearDiff 1 η) = 0) ∧
        ∀ z, ∃ η, z = σ (G.linearDiff 0 z) + ∑ l, coord l z • w l + G.linearDiff 1 η := by
  have := finite_pairClasses G x hfin
  have := projective_pairClasses G x hx hexact hfin
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property (pairDiff G x) LinearMap.id
    (surjective_pairDiff G x hx)
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' A.zeroHomology (PairClasses G x)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hD : ∀ z : G.linearPiece 1,
      pairDiff G x (z, (0 : Fin n → A.zeroHomology)) = G.linearDiff 0 z := fun z => by
    simp [pairDiff]
  let P : G.linearPiece 1 →ₗ[A.zeroHomology] LinearMap.ker (pairDiff G x) :=
    ((LinearMap.inl A.zeroHomology _ (Fin n → A.zeroHomology)) -
      σ₀.comp (G.linearDiff 0)).codRestrict _ fun z => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.inl_apply, hD,
          LinearMap.comp_apply, ← LinearMap.comp_apply _ σ₀, hσ₀, LinearMap.id_apply, sub_self]
  choose q hq using fun l => Submodule.Quotient.mk_surjective
    (LinearMap.range (pairBoundary G x)) (π (Pi.single l 1))
  let coord : Fin m → G.linearPiece 1 →ₗ[A.zeroHomology] A.zeroHomology := fun l =>
    (LinearMap.proj l).comp (s.comp ((LinearMap.range (pairBoundary G x)).mkQ.comp P))
  refine ⟨(LinearMap.fst A.zeroHomology _ _).comp σ₀, m, fun l => (q l).1.1, coord,
    fun l η => ?_, fun z => ?_⟩
  · have h0 : G.linearDiff 0 (G.linearDiff 1 η) = 0 :=
      Subtype.ext (by simp [coe_linearDiff, G.linearD_linearD])
    have hP : P (G.linearDiff 1 η) = pairBoundary G x η := Subtype.ext (by
      simp [P, pairBoundary, h0])
    simp [coord, hP, (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ η)]
  · have hz : (Submodule.Quotient.mk (P z) : PairClasses G x) =
        Submodule.Quotient.mk (∑ l, coord l z • q l) := by
      conv_lhs => rw [show (Submodule.Quotient.mk (P z) : PairClasses G x) =
        π (s (Submodule.Quotient.mk (P z))) from (LinearMap.congr_fun hs _).symm,
        pi_eq_sum_univ' (s (Submodule.Quotient.mk (P z))), map_sum]
      rw [← Submodule.mkQ_apply _ (∑ l, coord l z • q l), map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul, map_smul, Submodule.mkQ_apply, hq]
        rfl
    obtain ⟨η, hη⟩ := (Submodule.Quotient.eq _).1 hz
    refine ⟨η, ?_⟩
    have h := congrArg (fun p => (p : LinearMap.ker (pairDiff G x)).1.1) hη
    simp only [AddSubgroupClass.coe_sub, Prod.fst_sub, Submodule.coe_sum, Submodule.coe_smul,
      Prod.fst_sum, Prod.smul_fst] at h
    change G.linearDiff 1 η = z - (σ₀ (G.linearDiff 0 z)).1 - _ at h
    rw [h, LinearMap.comp_apply, LinearMap.fst_apply]
    abel

include hx hexact hfin in
/-- **Classes of the localisation.** After multiplication by a power of `[a]` every class of the
localisation is related to one of the algebra. -/
theorem exists_pow_smul_isRelatedClass_incl [Fact (IsSemifree A)]
    (c' : DegreeTwoClass (algebra a)) :
    ∃ (N : ℕ) (c : DegreeTwoClass A),
      IsRelatedClass (incl a) c (zeroMap a (A.toZeroHomology a) ^ N • c') := by
  classical
  have hcontract := exists_contraction G x hx hexact hfin
  obtain ⟨σ, m, w, coord, hcoord, hspan⟩ := exists_finite_coordinates G hexact hx hfin
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective c'
  let φ' := classValue (generators a G) (generators a G) g'.1
  -- the values on old chains
  let val : G.LinearModule →ₛₗ[(zeroMap a).toRingHom] (algebra a).zeroHomology :=
    evalValues G (incl a) fun i => φ' (baseIndex a G i)
  choose y e hye using fun l => exists_eq_mul_inverse_pow a G (val (w l).1)
  let N : ℕ := ∑ l, e l
  let u := zeroMap a (A.toZeroHomology a)
  let y' : Fin m → A.zeroHomology := fun l => y l * A.toZeroHomology a ^ (N - e l)
  have hy' : ∀ l, zeroMap a (y' l) = u ^ N * val (w l).1 := fun l => by
    have hle : e l ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ l)
    rw [show y' l = y l * A.toZeroHomology a ^ (N - e l) from rfl, map_mul, map_pow, hye,
      ← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel,
      show u ^ (N - e l) * u ^ e l * (zeroMap a (y l) *
          (algebra a).toZeroHomology (inverse a) ^ e l) = zeroMap a (y l) * u ^ (N - e l) *
            (u * (algebra a).toZeroHomology (inverse a)) ^ e l by rw [mul_pow]; ring,
      mapZeroHomology_mul_inverse a G, one_pow, mul_one]
  let lam : G.linearPiece 1 →ₗ[A.zeroHomology] A.zeroHomology := ∑ l, y' l • coord l
  let φ : G.Index → A.zeroHomology := generatorValues G lam
  obtain ⟨g, hg⟩ := exists_homCycles_classValue G G (𝟙 A) hexact hcontract φ
    (fun i hi => dif_neg hi) fun i hi => by
      rw [evalValues_id, show G.linearPart (A.obj.d (G.gen i)) =
        (G.linearDiff 1 ⟨_, single_mem_linearPiece G hi⟩).1 by
          rw [coe_linearDiff, G.linearD_single, one_smul],
        linearCombination_generatorValues G lam (Subtype.prop _)]
      simp [lam, hcoord]
  obtain ⟨b, hb⟩ := toZeroHomology_surjective (u ^ N)
  refine ⟨N, homClass ⟨g.1, g.2⟩, ?_⟩
  rw [← hb]
  refine (isRelatedClass_iff_values G (generators a G) hexact hcontract (incl a) ⟨g.1, g.2⟩
    ⟨_, comp_mem_homCycles (add_zero _) (scalarCycle (DGModule.self (algebra a).obj) b).2 g'.2⟩).2
      ((isRelatedValues_incl_iff a G _ _).2
        ⟨fun j => if hj : G.degree j = 0 then
            -(u ^ N * val (σ ⟨_, single_mem_linearPiece G hj⟩).1) else 0, fun i hi => ?_⟩)
  rw [classValue_scalar_comp, hb, show classValue G G g.1 i = φ i from congrFun hg i,
    show classValue (generators a G) (generators a G) g'.1 (baseIndex a G i) =
      φ' (baseIndex a G i) from rfl]
  -- the defect on a chain only depends on its differential
  let e₁ : G.linearPiece 1 := ⟨_, single_mem_linearPiece G hi⟩
  obtain ⟨η, hη⟩ := hspan e₁
  have hval : val e₁.1 = φ' (baseIndex a G i) := by
    simp only [val, e₁, evalValues_single, map_one, one_mul]
  have hvalD : val (G.linearDiff 1 η).1 = 0 := by
    show evalValues G (incl a) _ _ = 0
    rw [← linearCombination_baseMap_push, coe_linearDiff, ← extendMap_push, ← linearD_baseMap]
    exact linearCombination_classValue_linearD (generators a G) g' _
  have hσ : ∀ v : G.linearPiece 0, evalValues G (incl a) (fun j => if hj : G.degree j = 0 then
      -(u ^ N * val (σ ⟨_, single_mem_linearPiece G hj⟩).1) else 0) v.1 =
      -(u ^ N * val (σ v).1) := fun v => by
    let res : G.LinearModule →ₗ[A.zeroHomology] G.linearPiece 0 :=
      Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | G.degree i = 0}
    have hres : ∀ v : G.linearPiece 0, res v.1 = v :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | G.degree i = 0})
    let T : G.LinearModule →ₛₗ[(zeroMap a).toRingHom] (algebra a).zeroHomology :=
      (-(u ^ N)) • (val.comp ((G.linearPiece 1).subtype.comp (σ.comp res)))
    have hT : ∀ z, T z = -(u ^ N * val (σ (res z)).1) := fun z => neg_mul _ _
    conv_rhs => rw [← hres v, ← hT, ← v.1.sum_single, map_finsuppSum]
    conv_lhs => rw [← v.1.sum_single, map_finsuppSum]
    refine Finsupp.sum_congr fun j hj => ?_
    have hj : G.degree j = 0 := by_contra fun hne =>
      Finsupp.mem_support_iff.1 hj ((G.mem_linearPiece).1 v.2 j hne)
    rw [evalValues_single, dif_pos hj, ← Finsupp.smul_single_one j (v.1 j),
      LinearMap.map_smulₛₗ T, hT, show res (Finsupp.single j 1) = ⟨_, single_mem_linearPiece G hj⟩
        from hres ⟨_, single_mem_linearPiece G hj⟩, smul_eq_mul]
    rfl
  rw [show G.linearPart (A.obj.d (G.gen i)) = (G.linearDiff 0 e₁).1 by
    rw [coe_linearDiff, G.linearD_single, one_smul], hσ, ← hval]
  have hφi : φ i = lam e₁ := dif_pos hi
  rw [hφi]
  have hlam : zeroMap a (lam e₁) = u ^ N * val (∑ l, coord l e₁ • w l : G.linearPiece 1).1 := by
    rw [show lam e₁ = ∑ l, y' l * coord l e₁ by simp [lam], map_sum, AddSubmonoidClass.coe_finsetSum,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hy', Submodule.coe_smul, LinearMap.map_smulₛₗ, smul_eq_mul]
    show _ = u ^ N * (zeroMap a (coord l e₁) * val (w l).1)
    ring
  have hsplit : val e₁.1 = val (σ (G.linearDiff 0 e₁)).1 +
      val (∑ l, coord l e₁ • w l : G.linearPiece 1).1 := by
    refine (congrArg (fun z : G.linearPiece 1 => val z.1) hη).trans ?_
    simp only [Submodule.coe_add, map_add, hvalD, add_zero]
  rw [hlam, hsplit]
  ring

include hx hexact hfin in
/-- **Classes related to zero.** A class related to zero is killed by a power of `[a]`. -/
theorem exists_pow_smul_eq_zero_of_isRelatedClass_incl [Fact (IsSemifree A)] (c : DegreeTwoClass A)
    (hc : IsRelatedClass (incl a) c 0) : ∃ N : ℕ, A.toZeroHomology a ^ N • c = 0 := by
  classical
  have hcontract := exists_contraction G x hx hexact hfin
  obtain ⟨σ, m, w, coord, -, hspan⟩ := exists_finite_coordinates G hexact hx hfin
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  let φ := classValue G G g.1
  obtain ⟨ψ, hψ⟩ := (isRelatedValues_incl_iff a G _ _).1
    ((isRelatedClass_iff_values G (generators a G) hexact hcontract (incl a) g 0).1 hc)
  have hψ' : ∀ z ∈ G.linearPiece 1, zeroMap a (Finsupp.linearCombination A.zeroHomology φ z) =
      evalValues G (incl a) ψ (G.linearD z) := fun z hz => by
    rw [← z.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : G.degree i = 1 := by_contra fun hne =>
      Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 hz i hne)
    rw [Finsupp.linearCombination_single, smul_eq_mul, map_mul, G.linearD_single,
      LinearMap.map_smulₛₗ, smul_eq_mul, ← hψ i hi,
      show classValue (generators a G) (generators a G)
        (0 : homCycles (differentials (algebra a)) (DGModule.self (algebra a).obj) (-1)).1
          (baseIndex a G i) = 0 from map_zero _, sub_zero]
    rfl
  -- clear the denominators on finitely many generators
  choose y e hye using fun j => exists_eq_mul_inverse_pow a G (ψ j)
  let S : Finset G.Index := Finset.univ.biUnion fun l => (G.linearDiff 0 (w l)).1.support
  let M : ℕ := ∑ j ∈ S, e j
  let u := zeroMap a (A.toZeroHomology a)
  let s : G.Index → A.zeroHomology := fun j => y j * A.toZeroHomology a ^ (M - e j)
  have hs : ∀ j ∈ S, zeroMap a (s j) = u ^ M * ψ j := fun j hj => by
    have hle : e j ≤ M := Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) hj
    rw [show s j = y j * A.toZeroHomology a ^ (M - e j) from rfl, map_mul, map_pow, hye,
      ← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel,
      show u ^ (M - e j) * u ^ e j * (zeroMap a (y j) *
          (algebra a).toZeroHomology (inverse a) ^ e j) = zeroMap a (y j) * u ^ (M - e j) *
            (u * (algebra a).toZeroHomology (inverse a)) ^ e j by rw [mul_pow]; ring,
      mapZeroHomology_mul_inverse a G, one_pow, mul_one]
  have hker : ∀ l, ∃ N : ℕ, A.toZeroHomology a ^ N * (A.toZeroHomology a ^ M *
      Finsupp.linearCombination A.zeroHomology φ (w l).1 -
        Finsupp.linearCombination A.zeroHomology s (G.linearD (w l).1)) = 0 := fun l => by
    refine exists_pow_mul_eq_zero a G ?_
    rw [map_sub, map_mul, map_pow, hψ' _ (w l).2, sub_eq_zero]
    rw [← (G.linearD (w l).1).sum_single]
    simp only [Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul,
      hs j (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hj⟩)]
    ring
  choose N' hN' using hker
  let N : ℕ := ∑ l, N' l
  have hN : ∀ l, A.toZeroHomology a ^ N * (A.toZeroHomology a ^ M *
      Finsupp.linearCombination A.zeroHomology φ (w l).1 -
        Finsupp.linearCombination A.zeroHomology s (G.linearD (w l).1)) = 0 := fun l => by
    have hle : N' l ≤ N := Finset.single_le_sum (fun i _ => Nat.zero_le (N' i)) (Finset.mem_univ l)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hN', mul_zero]
  let p := A.toZeroHomology a ^ N
  let q := A.toZeroHomology a ^ M
  -- the residual functional
  let d : G.linearPiece 1 →ₗ[A.zeroHomology] A.zeroHomology :=
    p • (q • (Finsupp.linearCombination A.zeroHomology φ).comp (G.linearPiece 1).subtype -
      ((Finsupp.linearCombination A.zeroHomology s).comp G.linearD).comp
        (G.linearPiece 1).subtype)
  have hd : ∀ z : G.linearPiece 1, d z = p * (q * Finsupp.linearCombination A.zeroHomology φ z.1 -
      Finsupp.linearCombination A.zeroHomology s (G.linearD z.1)) := fun z => rfl
  obtain ⟨b, hb⟩ := toZeroHomology_surjective (A.toZeroHomology a ^ (N + M))
  refine ⟨N + M, ?_⟩
  rw [← hb]
  refine (QuotientAddGroup.eq_zero_iff _).2 (mem_homBoundaries_of_classValue G G (𝟙 A) hexact
    hcontract (toValueModule ⟨(scalarCycle (DGModule.self A.obj) b).1.comp g.1,
      comp_mem_homCycles (add_zero _) (scalarCycle (DGModule.self A.obj) b).2 g.2⟩)
    ((fun j => p * s j) + generatorValues G (d.comp σ)) fun i hi => ?_)
  let e₁ : G.linearPiece 1 := ⟨_, single_mem_linearPiece G hi⟩
  refine (classValue_scalar_comp G b g i).trans ?_
  rw [hb, evalValues_id, show G.linearPart (A.obj.d (G.gen i)) = (G.linearDiff 0 e₁).1 by
    rw [coe_linearDiff, G.linearD_single, one_smul], Finsupp.linearCombination_apply,
    Finsupp.sum_congr (g2 := fun j c => c • (p * s j) + c • generatorValues G (d.comp σ) j)
      (fun j _ => smul_add _ _ _), Finsupp.sum_add, ← Finsupp.linearCombination_apply,
    ← Finsupp.linearCombination_apply, linearCombination_generatorValues G _ (Subtype.prop _)]
  obtain ⟨η, hη⟩ := hspan e₁
  have hdη : d (G.linearDiff 1 η) = 0 := by
    rw [hd, coe_linearDiff, G.linearD_linearD, map_zero, sub_zero,
      linearCombination_classValue_linearD, mul_zero, mul_zero]
  have hde : d (σ (G.linearDiff 0 e₁)) = d e₁ := by
    conv_rhs => rw [hη]
    rw [map_add, map_add, hdη, add_zero, map_sum, Finset.sum_eq_zero (fun l _ => by
      rw [map_smul, hd, hN l, smul_zero]), add_zero]
  rw [LinearMap.comp_apply, show (⟨(G.linearDiff 0 e₁).1, Subtype.prop _⟩ : G.linearPiece 0) =
    G.linearDiff 0 e₁ from rfl, hde, hd, coe_linearDiff]
  have hval : Finsupp.linearCombination A.zeroHomology φ e₁.1 = classValue G G g.1 i := by
    rw [Finsupp.linearCombination_single, one_smul]
  have hsum : Finsupp.linearCombination A.zeroHomology (fun j => p * s j) (G.linearD e₁.1) =
      p * Finsupp.linearCombination A.zeroHomology s (G.linearD e₁.1) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.mul_sum]
    exact Finsupp.sum_congr fun j _ => mul_left_comm _ _ _
  rw [hsum, hval, pow_add]
  ring

end Localisation

end DerivedGeometry

end
