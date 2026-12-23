/-
The central families of a finite net.
-/
import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# The summands of a finite net

An isomorphism of nets preserves the μ-index. So in a finite net the preimages of the identities of
the summands are central families with summands of finite μ-index.

## Main results

* `ConformalNet.Net.muIndex_eq_of_bijective`: isomorphic nets have the same μ-index.
* `ConformalNet.Net.isIrreducible_of_bijective`: a net isomorphic to an irreducible one is
  irreducible.
* `ConformalNet.Net.IsFinite.exists_centralFamily`: the summands of a finite net.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

/-- An isomorphism onto a net of finite μ-index gives the same μ-index. -/
theorem muIndex_eq_of_bijective {A B : Net}
    (φ : ∀ I, (A.alg I).Elements →⋆ₐ[ℂ] (B.alg I).Elements)
    (hb : ∀ I, Function.Bijective (φ I))
    (hn : ∀ {I J : Interval} (f : Interval.Emb I J) x, φ J (A.map f x) = B.map f (φ I x))
    (hμ : B.muIndex ≠ ⊤) : A.muIndex = B.muIndex := by
  obtain ⟨S⟩ : Nonempty (StandardForm (B.alg upperHalf).alg) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hμ (iInf_of_empty _)
  let ρ : NormalStarAlgHom (A.alg upperHalf).alg (B.alg upperHalf).alg :=
    ⟨φ upperHalf, isNormalMap_of_bijective (φ upperHalf) (hb upperHalf)⟩
  have h : ∀ {J : Interval} (j : Interval.Emb J upperHalf),
      A.mirroredActions (S.pullback ρ (hb upperHalf)) j = B.mirroredActions S j := by
    intro J j
    show Set.range (fun x => S.rep (φ upperHalf (A.map j x))) ∪
        (Set.range fun x => (S.right (φ upperHalf (A.map j x))).unop) = _
    simp only [hn]
    rw [mirroredActions, ← (hb J).2.range_comp (fun y => S.rep (B.map j y)),
      ← (hb J).2.range_comp (fun y => (S.right (B.map j y)).unop)]
    rfl
  rw [A.muIndex_eq (S.pullback ρ (hb upperHalf)), B.muIndex_eq S, h, h, h]
  rfl

/-- A net whose algebras are isomorphic to those of an irreducible one is irreducible. -/
theorem isIrreducible_of_bijective {A B : Net}
    (φ : ∀ I, (A.alg I).Elements →⋆ₐ[ℂ] (B.alg I).Elements)
    (hb : ∀ I, Function.Bijective (φ I)) (hirr : B.IsIrreducible) : A.IsIrreducible := fun I => by
  refine ⟨subset_antisymm (fun z hz => ?_) (Set.range_subset_iff.2 fun c =>
    ⟨(A.alg I).alg.toStarSubalgebra.algebraMap_mem c,
      (A.alg I).alg.commutant.toStarSubalgebra.algebraMap_mem c⟩)⟩
  obtain ⟨hzm, hzc⟩ := hz
  have hc : (φ I ⟨z, hzm⟩).1 ∈ (B.alg I).alg.commutant := mem_commutant_iff.2 fun g hg => by
    obtain ⟨y, hy⟩ := (hb I).2 ⟨g, hg⟩
    have h : y * ⟨z, hzm⟩ = ⟨z, hzm⟩ * y := Subtype.ext (mem_commutant_iff.1 hzc _ y.2)
    have h' := congrArg (φ I) h
    rw [_root_.map_mul, _root_.map_mul, hy] at h'
    exact congrArg Subtype.val h'
  obtain ⟨k, hk⟩ := (hirr I).inter_commutant.subset ⟨(φ I ⟨z, hzm⟩).2, hc⟩
  refine ⟨k, congrArg Subtype.val (show algebraMap ℂ (A.alg I).Elements k = ⟨z, hzm⟩ from
    (hb I).1 ((AlgHomClass.commutes (φ I) k).trans (Subtype.ext hk)))⟩

/-- **A finite net is cut by orthogonal central families of sum one into irreducible summands of
finite μ-index.** -/
theorem IsFinite.exists_centralFamily {A : Net} (h : A.IsFinite) :
    ∃ (n : ℕ) (P : Fin n → CentralFamily A),
      (∀ i, (P i).summand.muIndex ≠ ⊤ ∧ (P i).summand.IsIrreducible) ∧
      (∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) ∧
      ∀ I, ∑ i, (P i).proj I = 1 := by
  classical
  obtain ⟨n, B, hB, π, hπ, hb⟩ := h
  choose p hp using fun i I => (hb I).2 (Pi.single i 1)
  have hπp : ∀ i j I, π j I (p i I) = (Pi.single i 1 : ∀ k, ((B k).alg I).Elements) j :=
    fun i j I => congrFun (hp i I) j
  have hext : ∀ {I} {x y : (A.alg I).Elements}, (∀ j, π j I x = π j I y) → x = y :=
    fun h => (hb _).1 (funext h)
  have hcomm : ∀ i I (x : (A.alg I).Elements), Commute (p i I) x := fun i I x => hext fun j => by
    rw [_root_.map_mul, _root_.map_mul, hπp]
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same, one_mul, mul_one]
    · rw [Pi.single_eq_of_ne hij.symm, zero_mul, mul_zero]
  have hstar : ∀ i I, IsStarProjection (p i I) := fun i I => by
    refine ⟨hext fun j => ?_, hext fun j => ?_⟩
    · rw [_root_.map_mul, hπp]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, one_mul]
      · rw [Pi.single_eq_of_ne hij.symm, zero_mul]
    · rw [StarHomClass.map_star, hπp]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, star_one]
      · rw [Pi.single_eq_of_ne hij.symm, star_zero]
  let P : Fin n → CentralFamily A := fun i =>
    { proj := p i
      commute := hcomm i
      isStarProjection := hstar i
      map_proj := fun {I J} f => hext fun j => by
        rw [hπ, hπp, hπp]
        rcases eq_or_ne i j with rfl | hij
        · rw [Pi.single_eq_same, Pi.single_eq_same, (B i).map_one]
        · rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hij.symm, _root_.map_zero] }
  refine ⟨n, P, fun i => ?_, fun i j hij I => hext fun k => ?_, fun I => hext fun k => ?_⟩
  · have hone : ∀ I (x : (A.alg I).Elements),
        π i I ((P i).extend I ((P i).projection I x)) = π i I x := fun I x => by
      rw [(P i).extend_projection, _root_.map_mul, hπp, Pi.single_eq_same, mul_one]
    let φ : ∀ I, ((P i).summand.alg I).Elements →⋆ₐ[ℂ] ((B i).alg I).Elements := fun I =>
      { toFun := fun y => π i I ((P i).extend I y)
        map_one' := by
          show π i I ((P i).extend I 1) = 1
          rw [← _root_.map_one ((P i).projection I), hone, _root_.map_one]
        map_mul' := fun x y => by
          obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
          obtain ⟨y, rfl⟩ := (P i).projection_surjective I y
          show π i I ((P i).extend I ((P i).projection I x * (P i).projection I y)) = _
          rw [← _root_.map_mul ((P i).projection I), hone, hone, hone, _root_.map_mul]
        map_zero' := by
          show π i I ((P i).extend I 0) = 0
          rw [_root_.map_zero, _root_.map_zero]
        map_add' := fun x y => by
          exact (congrArg (π i I) (_root_.map_add ((P i).extend I) x y)).trans
            (_root_.map_add (π i I) _ _)
        commutes' := fun c => by
          show π i I ((P i).extend I (algebraMap ℂ _ c)) = _
          rw [← AlgHomClass.commutes ((P i).projection I) c, hone, AlgHomClass.commutes]
        map_star' := fun x => by
          obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
          show π i I ((P i).extend I (star ((P i).projection I x))) = _
          rw [← StarHomClass.map_star ((P i).projection I), hone, hone, StarHomClass.map_star] }
    have hbij : ∀ I, Function.Bijective (φ I) := fun I => by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
        obtain ⟨y, rfl⟩ := (P i).projection_surjective I y
        replace hxy : π i I x = π i I y := (hone I x).symm.trans (hxy.trans (hone I y))
        have key : x * p i I = y * p i I := hext fun j => by
          rw [_root_.map_mul, _root_.map_mul, hπp]
          rcases eq_or_ne i j with rfl | hij
          · rw [hxy]
          · rw [Pi.single_eq_of_ne hij.symm, mul_zero, mul_zero]
        have h1 := congrArg ((P i).projection I) key
        rwa [_root_.map_mul, _root_.map_mul, show (P i).projection I (p i I) = 1 from
          (P i).projection_proj I, mul_one, mul_one] at h1
      · obtain ⟨x, hx⟩ := (hb I).2 (Pi.single i y)
        refine ⟨(P i).projection I x, ?_⟩
        show π i I ((P i).extend I ((P i).projection I x)) = y
        rw [hone, show π i I x = _ from congrFun hx i, Pi.single_eq_same]
    refine ⟨?_, isIrreducible_of_bijective φ hbij (hB i).2.1⟩
    rw [muIndex_eq_of_bijective φ hbij (fun {I J} f x => ?_) (hB i).2.2]
    · exact (hB i).2.2
    · obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
      show π i J ((P i).extend J ((P i).summand.map f ((P i).projection I x))) =
        (B i).map f (π i I ((P i).extend I ((P i).projection I x)))
      rw [(P i).summand_map_projection, hone, hone, hπ]
  · show π k I (p i I * p j I) = π k I 0
    rw [_root_.map_mul, hπp, hπp, _root_.map_zero]
    rcases eq_or_ne i k with rfl | hik
    · rw [Pi.single_eq_of_ne hij, mul_zero]
    · rw [Pi.single_eq_of_ne hik.symm, zero_mul]
  · show π k I (∑ i, p i I) = π k I 1
    rw [map_sum, _root_.map_one, Finset.sum_eq_single k (fun i _ hik => by
      rw [hπp, Pi.single_eq_of_ne hik.symm]) fun h => absurd (Finset.mem_univ k) h, hπp,
      Pi.single_eq_same]

end Net

end ConformalNet
