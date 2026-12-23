import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Presentation.Koszul

/-!
# A quasi-smooth algebra is locally cut out by equations in affine space

Split pairs with respect to the class of a cycle `a` become bases of the classes of pairs of the
localisation at `a`, which is therefore connected by a map with acyclic linear fibre to the
semifree algebra of finitely many equations in affine space.

* `DerivedGeometry.Localisation.exists_koszul_map`: from split pairs;
* `DerivedGeometry.Localisation.exists_koszul_map_near`: near every prime of a quasi-smooth
  algebra.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.Localisation

open Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)
  (G : FreeGenerators A) {n : ℕ} (x : Fin n → A.zeroCycles)

/-- A chain of the localisation is an old one plus multiples of the two new generators. -/
theorem eq_baseMap_add (z : (generators a G).LinearModule) :
    z = baseMap a G (Finsupp.comapDomain (baseIndex a G) z (baseIndex_injective a G).injOn) +
        Finsupp.single (inverseIndex a G) (z (inverseIndex a G)) +
      Finsupp.single (inverterIndex a G) (z (inverterIndex a G)) := by
  ext i
  rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
  · rw [Finsupp.add_apply, Finsupp.add_apply, baseMap_apply,
      Finsupp.single_eq_of_ne (baseIndex_ne_inverseIndex a G j),
      Finsupp.single_eq_of_ne (baseIndex_ne_inverterIndex a G j), add_zero, add_zero]
    rfl
  · rw [Finsupp.add_apply, Finsupp.add_apply,
      baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G), Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (inverseIndex_ne_inverterIndex a G), zero_add, add_zero]
  · rw [Finsupp.add_apply, Finsupp.add_apply,
      baseMap_apply_of_forall_ne a G (baseIndex_ne_inverterIndex a G),
      Finsupp.single_eq_of_ne (inverseIndex_ne_inverterIndex a G).symm, Finsupp.single_eq_same,
      zero_add, zero_add]

/-- A chain of a degree above one of the localisation is an old one. -/
theorem exists_eq_baseMap {d : ℕ} (hd : 2 ≤ d) {z : (generators a G).LinearModule}
    (hz : ∀ i, (generators a G).degree i ≠ d → z i = 0) :
    ∃ z₀, (∀ i, G.degree i ≠ d → z₀ i = 0) ∧ z = baseMap a G z₀ := by
  refine ⟨Finsupp.comapDomain (baseIndex a G) z (baseIndex_injective a G).injOn,
    fun i hi => hz (baseIndex a G i) hi, (eq_baseMap_add a G z).trans ?_⟩
  rw [hz (inverseIndex a G) (by rw [degree_inverseIndex]; omega),
    hz (inverterIndex a G) (by rw [degree_inverterIndex]; omega), Finsupp.single_zero,
    Finsupp.single_zero, add_zero, add_zero]

theorem baseMap_degree {d : ℕ} {z : G.Index →₀ (algebra a).zeroHomology}
    (hz : ∀ i, G.degree i ≠ d → z i = 0) (i : (generators a G).Index)
    (hi : (generators a G).degree i ≠ d) : baseMap a G z i = 0 := by
  rcases index_cases a G i with ⟨j, rfl⟩ | rfl | rfl
  · rw [baseMap_apply]; exact hz j hi
  · exact baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G) z
  · exact baseMap_apply_of_forall_ne a G (baseIndex_ne_inverterIndex a G) z

/-- The covectors of the new coordinates. -/
theorem sum_smul_linearPart_coordinates (v : Fin (n + 1) → (algebra a).zeroHomology) :
    ∑ i, v i • (generators a G).linearPart (coordinates a x i).1 =
      baseMap a G (∑ i : Fin n, v i.castSucc •
          push (zeroMap a).toRingHom (G.linearPart (x i).1)) +
        Finsupp.single (inverseIndex a G) (v (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [coordinates, Fin.snoc_castSucc, map_smul]
    exact congrArg (v i.castSucc • ·) (linearPart_incl a G (x i).1)
  · rw [coordinates, Fin.snoc_last, ← gen_inverseIndex a G, FreeGenerators.linearPart_gen,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The chain of the new pair. -/
noncomputable def inverterPair (P : SplitPairs G x (A.toZeroHomology a)) :
    (generators a G).LinearModule :=
  Finsupp.single (inverterIndex a G) 1 - (algebra a).toZeroHomology (inverse a) •
    baseMap a G (push (zeroMap a).toRingHom (P.liftChain (G.linearPart a.1)))

/-- The covector of the new pair. -/
noncomputable def inverterCovector (P : SplitPairs G x (A.toZeroHomology a)) :
    Fin (n + 1) → (algebra a).zeroHomology :=
  Fin.snoc (fun i => -((algebra a).toZeroHomology (inverse a) *
    zeroMap a (P.liftCovector i (G.linearPart a.1)))) (zeroMap a (A.toZeroHomology a))

theorem linearD_inverterPair (P : SplitPairs G x (A.toZeroHomology a)) :
    (generators a G).linearD (inverterPair a G x P) =
      ∑ i, inverterCovector a G x P i • (generators a G).linearPart (coordinates a x i).1 := by
  have hmem : G.linearPart a.1 ∈ G.linearPiece 0 := (G.mem_linearPiece).2 fun i hi =>
    G.linearPart_apply_eq_zero a.2.1 (by exact_mod_cast hi)
  have hlift : G.linearD (P.liftChain (G.linearPart a.1)) =
      G.linearPart a.1 + ∑ i, P.liftCovector i (G.linearPart a.1) • G.linearPart (x i).1 :=
    sub_eq_iff_eq_add.1 (P.linearD_lift _ hmem)
  rw [inverterPair, map_sub, linearD_inverterIndex, one_mul, one_mul, map_smul, linearD_baseMap,
    extendMap_push, hlift, map_add, map_sum, sum_smul_linearPart_coordinates]
  simp only [inverterCovector, Fin.snoc_castSucc, Fin.snoc_last, map_smulₛₗ, map_add, map_sum,
    RingHom.id_apply, neg_smul, Finset.sum_neg_distrib, smul_add, Finset.smul_sum, smul_smul,
    map_neg]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  abel

variable [IsNoetherianRing k]

/-- **Presentation of a localisation.** Split pairs with respect to the class of `a` give a map
with acyclic linear fibre from the semifree algebra of finitely many equations in affine space
to the localisation at `a`. -/
theorem exists_koszul_map (hx : Function.Surjective (Presentation.classMap x))
    (P : SplitPairs G x (A.toZeroHomology a)) :
    ∃ (M : ℕ) (f : Fin M → MvPolynomial (Fin (n + 1 + 1)) k) (φ : Koszul.algebra f ⟶ algebra a),
      Function.Bijective (mapZeroHomology φ) ∧
        HasAcyclicLinearFibre φ (Koszul.generators f) := by
  classical
  let ψ := (zeroMap a).toRingHom
  have hg : IsUnit (ψ (A.toZeroHomology a)) := isUnit_mapZeroHomology a G
  let ω : Fin (P.rank + 1) → (generators a G).LinearModule :=
    Fin.snoc (fun j => baseMap a G (push ψ (P.ω j))) (inverterPair a G x P)
  let u : Fin (P.rank + 1) → Fin (n + 1) → (algebra a).zeroHomology :=
    Fin.snoc (fun j => Fin.snoc (fun i => ψ (P.u j i)) 0) (inverterCovector a G x P)
  have hsupp : ∀ (z : G.LinearModule) d, z ∈ G.linearPiece d →
      ∀ i, G.degree i ≠ d → push ψ z i = 0 := fun z d hz i hi => by
    rw [push_apply, (G.mem_linearPiece).1 hz i hi, map_zero]
  refine Exists.elim (Presentation.exists_koszul_map (coordinates a x) (generators a G)
    (classMap_surjective a G x hx) ω ?_ u ?_ ?_ ?_ ?_) fun f ⟨φ, h⟩ => ⟨_, f, φ, h⟩
  · intro j i hi
    induction j using Fin.lastCases with
    | cast j =>
      simp only [ω, Fin.snoc_castSucc]
      exact baseMap_degree a G (hsupp _ _ (P.isPair j).1) i hi
    | last =>
      simp only [ω, Fin.snoc_last, inverterPair, Finsupp.sub_apply, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (fun e => hi (by rw [e]; rfl)),
        baseMap_degree a G (hsupp _ _ (P.liftChain_mem _)) i hi, smul_zero, sub_zero]
  · intro j
    induction j using Fin.lastCases with
    | cast j =>
      simp only [ω, u, Fin.snoc_castSucc]
      rw [linearD_baseMap, sum_smul_linearPart_coordinates, extendMap_push, (P.isPair j).2]
      simp only [ψ, LinearMap.map_smulₛₗ, map_sum, map_smul, Fin.snoc_castSucc, Fin.snoc_last,
        Finsupp.single_zero, add_zero]
    | last =>
      simp only [ω, u, Fin.snoc_last]
      exact linearD_inverterPair a G x P
  · intro z v hz hzv
    obtain ⟨c, hc⟩ : ∃ c, z (inverterIndex a G) = c := ⟨_, rfl⟩
    have hz₀ : ∀ i, (generators a G).degree i ≠ 1 → (z - c • inverterPair a G x P) i = 0 :=
      fun i hi => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, inverterPair, Finsupp.sub_apply,
          Finsupp.smul_apply, hz i hi,
          Finsupp.single_eq_of_ne (fun e => hi (by rw [e]; rfl)),
          baseMap_degree a G (hsupp _ _ (P.liftChain_mem _)) i hi]
        simp
    have hlast : (z - c • inverterPair a G x P) (inverterIndex a G) = 0 := by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, inverterPair, Finsupp.sub_apply,
        Finsupp.smul_apply, baseMap_apply_of_forall_ne a G (baseIndex_ne_inverterIndex a G),
        Finsupp.single_eq_same, smul_zero, sub_zero, smul_eq_mul, mul_one, hc, sub_self]
    obtain ⟨z₀, hz₀', e⟩ : ∃ z₀, (∀ i, G.degree i ≠ 1 → z₀ i = 0) ∧
        z - c • inverterPair a G x P = baseMap a G z₀ := by
      refine ⟨Finsupp.comapDomain (baseIndex a G) (z - c • inverterPair a G x P)
        (baseIndex_injective a G).injOn, fun i hi => hz₀ (baseIndex a G i) hi,
        (eq_baseMap_add a G _).trans ?_⟩
      rw [hlast, hz₀ (inverseIndex a G) (by rw [degree_inverseIndex]; decide),
        Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero]
    have hw : (generators a G).linearD (baseMap a G z₀) =
        ∑ i, (v i - c * inverterCovector a G x P i) •
          (generators a G).linearPart (coordinates a x i).1 := by
      rw [← e, map_sub, map_smul, hzv, linearD_inverterPair, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, sub_smul]
    rw [linearD_baseMap, sum_smul_linearPart_coordinates] at hw
    have hv : v (Fin.last n) - c * inverterCovector a G x P (Fin.last n) = 0 := by
      have := DFunLike.congr_fun hw (inverseIndex a G)
      rw [baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G), Finsupp.add_apply,
        baseMap_apply_of_forall_ne a G (baseIndex_ne_inverseIndex a G), Finsupp.single_eq_same,
        zero_add] at this
      exact this.symm
    rw [hv, Finsupp.single_zero, add_zero] at hw
    obtain ⟨c₀, η, hη, hzc, hvc⟩ := P.exists_span ψ hg z₀ hz₀'
      (fun i => v i.castSucc - c * inverterCovector a G x P i.castSucc)
      (Finsupp.mapDomain_injective (baseIndex_injective a G) hw)
    refine ⟨Fin.snoc c₀ c, baseMap a G η, baseMap_degree a G hη, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_castSucc, linearD_baseMap]
      simp only [ω, Fin.snoc_castSucc, Fin.snoc_last]
      rw [sub_eq_iff_eq_add.1 e, hzc, map_add, map_sum]
      simp only [map_smul]
      abel
    · rw [Fin.sum_univ_castSucc]
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, mul_zero, Finset.sum_const_zero, zero_add]
        exact sub_eq_zero.1 hv
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact sub_eq_iff_eq_add.1 (hvc i)
  · intro c η hη hc hcu
    obtain ⟨η₀, hη₀, rfl⟩ := exists_eq_baseMap a G le_rfl hη
    have hlast : c (Fin.last P.rank) = 0 := by
      have := DFunLike.congr_fun hc (inverterIndex a G)
      rw [linearD_baseMap, baseMap_apply_of_forall_ne a G (baseIndex_ne_inverterIndex a G),
        Fin.sum_univ_castSucc, Finsupp.add_apply, Finsupp.finsetSum_apply] at this
      simpa [ω, inverterPair,
        baseMap_apply_of_forall_ne a G (baseIndex_ne_inverterIndex a G)] using this
    have h₀ : (fun j : Fin P.rank => c j.castSucc) = 0 := by
      refine P.eq_zero_of_relation ψ hg _ η₀ hη₀ ?_ fun i => ?_
      · refine Finsupp.mapDomain_injective (baseIndex_injective a G) ?_
        refine Eq.trans ?_ (hc.trans (linearD_baseMap a G η₀))
        rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero]
        simp only [ω, Fin.snoc_castSucc]
        show baseMap a G _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
      · have := hcu i.castSucc
        rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
        simpa [u] using this
    funext j
    induction j using Fin.lastCases with
    | cast j => exact congrFun h₀ j
    | last => exact hlast
  · intro d hd z hz hdz
    obtain ⟨z₀, hz₀, rfl⟩ := exists_eq_baseMap a G hd hz
    rw [linearD_baseMap] at hdz
    obtain ⟨η, hη, e⟩ := P.exists_linear_primitive ψ hd z₀ hz₀
      (Finsupp.mapDomain_injective (baseIndex_injective a G)
        (hdz.trans (map_zero (baseMap a G)).symm))
    exact ⟨baseMap a G η, baseMap_degree a G hη, by rw [linearD_baseMap, ← e]⟩

include G in
/-- **A quasi-smooth algebra is locally cut out by equations in affine space.** If `H₀` is
Noetherian and generated by the classes of `x` and the differentials are perfect of Tor amplitude
`[0, 1]`, then near every prime of `H₀` some localisation receives a map with acyclic linear fibre
from the semifree algebra of finitely many equations. -/
theorem exists_koszul_map_near [IsNoetherianRing A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1)
    (hx : Function.Surjective (Presentation.classMap x)) (p : Ideal A.zeroHomology) [p.IsPrime] :
    ∃ a : A.zeroCycles, A.toZeroHomology a ∉ p ∧
      ∃ (M : ℕ) (f : Fin M → MvPolynomial (Fin (n + 1 + 1)) k) (φ : Koszul.algebra f ⟶ algebra a),
        Function.Bijective (mapZeroHomology φ) ∧
          HasAcyclicLinearFibre φ (Koszul.generators f) := by
  obtain ⟨g, hg, ⟨P⟩⟩ := exists_splitPairs_of_isPerfectOfTorAmplitude G hA x hx p
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) g
  exact ⟨a, hg, exists_koszul_map a G x hx P⟩

end DerivedGeometry.Localisation
