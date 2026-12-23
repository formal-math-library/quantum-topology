import Canon.Lemmas.DerivedGeometry.Cells.Factorization
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.PairExpansion
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellValues

/-!
# Values of classes along smooth maps

A map of degree `-1` from the differentials of a semifree algebra is given by its values on the
generators of degree one, up to values coming from degree zero.  Values with coefficients in
another ring are combinations of values on the algebra.  A flat map that is smooth on `H₀` is a cell
extension with null tests in positive degrees followed by a quasi-isomorphism, so values on its
target are trivial when they are trivial on the source.

## Main results

* `DerivedGeometry.Amplitude.exists_values_combination`: values with coefficients in another ring
  are combinations of values on `A`, up to trivial ones.
* `DerivedGeometry.exists_nullTests_factorization`: the factorisation of a smooth map.
* `DerivedGeometry.exists_trivial_values_of_smooth`: triviality is detected on the source.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B)

omit [Algebra ℚ k] in
/-- The images of values on the generators, on a chain. -/
theorem evalValues_mapZeroHomology (f : A ⟶ B) (φ : GA.Index → A.zeroHomology)
    (z : GA.LinearModule) :
    evalValues GA f (fun i => mapZeroHomology f (φ i)) z =
      mapZeroHomology f (Finsupp.linearCombination A.zeroHomology φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, map_add, map_add, hp, hq]
  | single i a => rw [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul]

omit [Algebra ℚ k] in
/-- Values minus a combination of images of values. -/
theorem evalValues_sub_sum (f : A ⟶ B) {m : ℕ} (e : GA.Index → B.zeroHomology)
    (t : Fin m → B.zeroHomology) (φ : Fin m → GA.Index → A.zeroHomology) (z : GA.LinearModule) :
    evalValues GA f (fun i => e i - ∑ l, t l * mapZeroHomology f (φ l i)) z =
      evalValues GA f e z -
        ∑ l, t l * mapZeroHomology f (Finsupp.linearCombination A.zeroHomology (φ l) z) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [LinearMap.map_zero, LinearMap.map_zero]
    simp
  | add p q hp hq =>
    simp only [hp, hq, map_add, mul_add, Finset.sum_add_distrib]
    abel
  | single i a =>
    simp only [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul,
      mul_sub, Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun l _ => by ring)

namespace Amplitude

open FreeGenerators

/-- **Values are combinations of values on the source.** If the classes of pairs of `A` are
finitely generated and projective, values on the generators of degree one with coefficients in
`H₀(B)` that kill the linear differential are combinations of such values in `H₀(A)`, up to values
coming from degree zero. -/
theorem exists_values_combination [IsNoetherianRing A.zeroHomology] {n : ℕ}
    {x : Fin n → A.zeroCycles} (hx : Function.Surjective (Presentation.classMap x))
    (hexact : IsExactAfterTensor GA) (hfin : IsFiniteDegreeOne GA) (f : A ⟶ B)
    (e : GA.Index → B.zeroHomology)
    (he : ∀ i, GA.degree i = 2 → evalValues GA f e (GA.linearPart (A.obj.d (GA.gen i))) = 0) :
    ∃ (m : ℕ) (φ : Fin m → GA.Index → A.zeroHomology) (t : Fin m → B.zeroHomology)
      (ψ : GA.Index → B.zeroHomology), (∀ l i, GA.degree i ≠ 1 → φ l i = 0) ∧
      (∀ l i, GA.degree i = 2 → Finsupp.linearCombination A.zeroHomology (φ l)
        (GA.linearPart (A.obj.d (GA.gen i))) = 0) ∧
      ∀ i, GA.degree i = 1 → e i - ∑ l, t l * mapZeroHomology f (φ l i) =
        evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  obtain ⟨m, q, C, hC, hCq⟩ := exists_pairClasses_expansion GA x hx hexact hfin
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff GA x) LinearMap.id
    (surjective_pairDiff GA x hx)
  let P : GA.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology]
      LinearMap.ker (pairDiff GA x) :=
    (LinearMap.id - σ.comp (pairDiff GA x)).codRestrict _ fun w => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.id_apply, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  have hP : ∀ w : LinearMap.ker (pairDiff GA x), P w.1 = w := fun w =>
    Subtype.ext (by simp [P, LinearMap.mem_ker.1 w.2])
  let L : Fin m → Module.Dual A.zeroHomology (GA.linearPiece 1) := fun j =>
    (C j).comp (P.comp (LinearMap.inl A.zeroHomology _ _))
  let φ : Fin m → GA.Index → A.zeroHomology := fun j => generatorValues GA (L j)
  have hφL : ∀ j (z : GA.linearPiece 1),
      Finsupp.linearCombination A.zeroHomology (φ j) z.1 = L j z :=
    fun j z => linearCombination_generatorValues GA (L j) z.2
  let r : Fin m → B.zeroHomology := fun j => evalValues GA f e (q j).1.1.1
  have hed : ∀ η ∈ GA.linearPiece 2, evalValues GA f e (GA.linearD η) = 0 := fun η hη => by
    rw [← η.sum_single, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    show evalValues GA f e (GA.linearD (Finsupp.single i (η i))) = 0
    rw [GA.linearD_single, LinearMap.map_smulₛₗ, he i (by_contra fun h =>
      Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hη i h)), smul_zero]
  -- values on pairs are expanded in the generators
  have hexp : ∀ w : LinearMap.ker (pairDiff GA x),
      evalValues GA f e w.1.1.1 = ∑ j, r j * mapZeroHomology f (C j w) := fun w => by
    obtain ⟨η, hw'⟩ := hCq w
    have h₁ : w.1.1.1 = GA.linearD η.1 + ∑ j, C j w • (q j).1.1.1 := by
      conv_lhs => rw [hw']
      simp [pairBoundary, FreeGenerators.coe_linearDiff, Prod.fst_sum]
    rw [h₁, LinearMap.map_add, hed η.1 η.2, zero_add, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smulₛₗ, smul_eq_mul, mul_comm]
    rfl
  refine ⟨m, φ, r, ?_⟩
  let μ : Fin n → B.zeroHomology := fun l =>
    ∑ j, r j * mapZeroHomology f (C j (P (0, Pi.single l 1)))
  let e' : GA.Index → B.zeroHomology := fun i => e i - ∑ j, r j * mapZeroHomology f (φ j i)
  have hφd : ∀ j i, GA.degree i = 2 → Finsupp.linearCombination A.zeroHomology (φ j)
      (GA.linearPart (A.obj.d (GA.gen i))) = 0 := fun j i hi => by
    let η : GA.linearPiece 2 := ⟨Finsupp.single i 1, Finsupp.single_mem_supported _ _ hi⟩
    rw [show GA.linearPart (A.obj.d (GA.gen i)) = (GA.linearDiff 1 η).1 by
      simp [η, FreeGenerators.coe_linearDiff, GA.linearD_single], hφL]
    show C j (P ((pairBoundary GA x η).1)) = 0
    rw [hP, hC]
  -- the values left over are given on pairs by the covectors
  have hpair : ∀ w : LinearMap.ker (pairDiff GA x),
      evalValues GA f e' w.1.1.1 = ∑ i, mapZeroHomology f (w.1.2 i) * μ i := fun w => by
    have hCw : ∀ l, C l w = L l w.1.1 + ∑ i, w.1.2 i * C l (P (0, Pi.single i 1)) := fun l => by
      have hsplit : w.1 = LinearMap.inl A.zeroHomology _ _ w.1.1 +
          ∑ i, w.1.2 i • ((0 : GA.linearPiece 1), (Pi.single i 1 : Fin n → A.zeroHomology)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
        simp [Prod.snd_sum, Pi.single_apply]
      conv_lhs => rw [← hP w, hsplit]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
      rfl
    rw [evalValues_sub_sum]
    refine (congrArg (· - _) (hexp w)).trans ?_
    simp only [hCw, map_add, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      μ, hφL]
    rw [add_sub_cancel_left, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  let res : GA.LinearModule →ₗ[A.zeroHomology] GA.linearPiece 0 :=
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | GA.degree i = 0}
  let Θ : GA.LinearModule →+ B.zeroHomology := AddMonoidHom.mk'
    (fun u => evalValues GA f e' (σ (res u)).1.1 -
      ∑ i, mapZeroHomology f ((σ (res u)).2 i) * μ i) fun a b => by
    simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    abel
  have hΘ : ∀ (a : A.zeroHomology) u, Θ (a • u) = mapZeroHomology f a * Θ u := fun a u => by
    show evalValues GA f e' (σ (res (a • u))).1.1 - _ = mapZeroHomology f a * (_ - _)
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, LinearMap.map_smulₛₗ,
      Pi.smul_apply, smul_eq_mul, map_mul, mul_sub, Finset.mul_sum, mul_assoc]
    rfl
  refine ⟨fun i => Θ (Finsupp.single i 1), fun l i hi => dif_neg hi, hφd, fun i hi => ?_⟩
  let z : GA.linearPiece 1 := ⟨Finsupp.single i 1, Finsupp.single_mem_supported _ _ hi⟩
  have hdz : pairDiff GA x (z, 0) = GA.linearDiff 0 z := Subtype.ext (by
    rw [coe_pairDiff]
    simp [FreeGenerators.coe_linearDiff])
  have hres : res (GA.linearPart (A.obj.d (GA.gen i))) = GA.linearDiff 0 z := by
    rw [show GA.linearPart (A.obj.d (GA.gen i)) = (GA.linearDiff 0 z).1 by
      simp [z, FreeGenerators.coe_linearDiff, GA.linearD_single]]
    have hr : ∀ w : GA.linearPiece 0, res w.1 = w :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | GA.degree i = 0})
    exact hr _
  have h := hpair (P (z, 0))
  rw [← eq_evalValues_of_semilinear GA Θ hΘ]
  show e' i = evalValues GA f e' (σ (res _)).1.1 - _
  rw [hres, ← hdz]
  have hP₁ : (P (z, 0)).1.1.1 = z.1 - (σ (pairDiff GA x (z, 0))).1.1 := rfl
  have hP₂ : (P (z, 0)).1.2 = 0 - (σ (pairDiff GA x (z, 0))).2 := rfl
  rw [hP₁, hP₂, LinearMap.map_sub, evalValues_single, map_one, one_mul] at h
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, map_neg, neg_mul, Finset.sum_neg_distrib] at h
  rw [sub_eq_iff_eq_add'] at h
  rw [h, ← sub_eq_add_neg]

end Amplitude

variable {f : A ⟶ B}

include GA in
/-- A flat map that is smooth on `H₀` is a cell extension with null tests in positive degrees
followed by a quasi-isomorphism. -/
theorem exists_nullTests_factorization (GB : FreeGenerators B) (hflat : IsFlatMap f)
    (hs : (mapZeroHomology f).toRingHom.Smooth) :
    ∃ (E : CellExtension A) (q : E.total ⟶ B), E.incl ≫ q = f ∧
      (∀ j : ℕ, 1 ≤ j → NullTests E.incl (E.generators GA).classZero j) ∧
      (∀ (m : ℤ), ∀ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 → ∀ a ∈ B.obj.deg (m + 1),
        q.hom.toAlgHom b = B.obj.d a → ∃ c ∈ E.total.obj.deg (m + 1), E.total.obj.d c = b) ∧
      ∀ (m : ℤ), ∀ a ∈ B.obj.deg m, B.obj.d a = 0 →
        ∃ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 ∧ ∃ c ∈ B.obj.deg (m + 1),
          a = q.hom.toAlgHom b + B.obj.d c := by
  obtain ⟨E, q, hEq, hlift, hker⟩ := CellExtension.exists_factorization f
    (fun m hm a ha => GA.eq_zero_of_neg hm ha) fun m hm c hc => GB.eq_zero_of_neg hm hc
  have hinj : ∀ (m : ℤ), ∀ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 → ∀ a ∈ B.obj.deg (m + 1),
      q.hom.toAlgHom b = B.obj.d a → ∃ c ∈ E.total.obj.deg (m + 1), E.total.obj.d c = b :=
    fun m b hb hdb a ha e => by
    obtain ⟨p, hp, rfl⟩ := hlift _ a ha
    have hdp : E.total.obj.d p ∈ E.total.obj.deg m := by
      simpa using E.total.obj.d_mem hp
    obtain ⟨w, hw, -, hdw⟩ := hker m (b - E.total.obj.d p) (sub_mem hb hdp)
      (by rw [map_sub, e, q.hom.map_d, sub_self]) (by rw [map_sub, hdb, E.total.obj.d_d, sub_zero])
    exact ⟨p + w, add_mem hp hw, by rw [map_add, hdw, add_sub_cancel]⟩
  have hsurj : ∀ (m : ℤ), ∀ a ∈ B.obj.deg m, B.obj.d a = 0 →
      ∃ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 ∧ ∃ c ∈ B.obj.deg (m + 1),
        a = q.hom.toAlgHom b + B.obj.d c := fun m a ha hda => by
    obtain ⟨p, hp, rfl⟩ := hlift m a ha
    obtain ⟨w, hw, hqw, hdw⟩ := hker (m - 1) (E.total.obj.d p) (E.total.obj.d_mem hp)
      (by rw [q.hom.map_d, hda]) (E.total.obj.d_d p)
    rw [sub_add_cancel] at hw
    exact ⟨p - w, sub_mem hp hw, by rw [map_sub, hdw, sub_self], 0, zero_mem _,
      by rw [map_sub, hqw, sub_zero, map_zero, add_zero]⟩
  have hq : IsHomologyBijective q := isHomologyBijective_of_surjective q
    (surjective_of_forall_mem q hlift) (exists_kernel_primitive q hker)
  have hbij : Function.Bijective (mapZeroHomology q) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun h hh => ?_, fun h => ?_⟩
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := E.total.zeroBoundaries) h
      obtain ⟨a, ha, hda⟩ := Ideal.Quotient.eq_zero_iff_mem.1
        (show B.toZeroHomology (zeroCyclesMap q z) = 0 from hh)
      obtain ⟨c, hc, hdc⟩ := hinj 0 z.1 z.2.1 z.2.2 a (by simpa using ha) hda.symm
      exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, by simpa using hc, hdc⟩
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := B.zeroBoundaries) h
      obtain ⟨b, hb, hdb, c, hc, e⟩ := hsurj 0 z.1 z.2.1 z.2.2
      refine ⟨E.total.toZeroHomology ⟨b, hb, hdb⟩, Ideal.Quotient.eq.2 ⟨-c, ?_, ?_⟩⟩
      · exact neg_mem (by simpa using hc)
      · show B.obj.d (-c) = q.hom.toAlgHom b - z.1
        rw [e, map_neg, sub_add_cancel_left]
  have hsE : (mapZeroHomology E.incl).toRingHom.Smooth := by
    let e := RingEquiv.ofBijective (mapZeroHomology q).toRingHom hbij
    have h : (mapZeroHomology E.incl).toRingHom =
        e.symm.toRingHom.comp (mapZeroHomology f).toRingHom := RingHom.ext fun c => by
      refine (e.symm_apply_eq.2 ?_).symm
      rw [← hEq]
      exact mapZeroHomology_comp_apply E.incl q c
    rw [h]
    exact hs.comp (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
  exact ⟨E, q, hEq, fun j hj => CellExtension.nullTests_of_isFlatMap_of_smooth (E.generators GA)
    ⟨GA.Index, GA.order, GA.gen, GA.degree, GA.gen_mem,
      fun i hi => mul_self_eq_zero_of_odd hi (GA.gen_mem i), GA.basis, GA.basis_eq⟩
    (IsFlatMap.of_comp_bijective hq (hEq.symm ▸ hflat)) hsE hj, hinj, hsurj⟩

include GA in
/-- **Trivial values are detected on the source of a smooth map.** -/
theorem exists_trivial_values_of_smooth {C : CommDGAlgCat.{u} k} (hflat : IsFlatMap f)
    (hs : (mapZeroHomology f).toRingHom.Smooth) (g : B ⟶ C) (χ : GB.Index → C.zeroHomology)
    (hχ₁ : ∀ j, GB.degree j ≠ 1 → χ j = 0) (hχd : ∀ z, evalValues GB g χ (GB.linearD z) = 0)
    (ψ : GA.Index → C.zeroHomology)
    (hψ : ∀ i, GA.degree i = 1 → evalValues GB g χ (GB.linearPart (f.hom.toAlgHom (GA.gen i))) =
      evalValues GA (f ≫ g) ψ (GA.linearPart (A.obj.d (GA.gen i)))) :
    ∃ ψ' : GB.Index → C.zeroHomology, ∀ j, GB.degree j = 1 →
      χ j = evalValues GB g ψ' (GB.linearPart (B.obj.d (GB.gen j))) := by
  obtain ⟨E, q, hEq, hnull, hinj, hsurj⟩ := exists_nullTests_factorization GA GB hflat hs
  subst hEq
  let GE := E.generators GA
  let e : GE.Index → C.zeroHomology := fun j =>
    evalValues GB g χ (GB.linearPart (q.hom.toAlgHom (GE.gen j)))
  have he : ∀ z, evalValues GB g χ (linearComplexMap GB GE q z) = evalValues GE (q ≫ g) e z :=
    evalValues_linearComplexMap GE GB q g χ
  obtain ⟨ψ₁, hψ₁⟩ := CellExtension.exists_trivial_values GA (q ≫ g) (hnull 1 le_rfl) e
    (fun j hj => evalValues_eq_zero_of_degree GB hχ₁ fun l hl =>
      GB.linearPart_apply_eq_zero (q.hom.map_mem (GE.gen_mem j)) fun h => hj (by
        rw [← hl]; exact_mod_cast h.symm))
    (fun z => by rw [← he, linearComplexMap_linearD, hχd]) ψ
    fun i hi => by
      refine Eq.trans ?_ (hψ i hi)
      rfl
  obtain ⟨h', H, h₀, h₁, -⟩ := exists_quasiInverse GB hinj hsurj
  obtain ⟨ψ', hψ'⟩ := exists_evalValues_linearD_of_retraction GB GE h₀ h₁ g χ hχd ψ₁
    fun z hz => by
      rw [he, ← z.sum_single]
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : GE.degree j = 1 := by_contra fun hne =>
        Finsupp.mem_support_iff.1 hj (GE.mem_linearPiece.1 hz j hne)
      rw [evalValues_single, hψ₁ j hj, FreeGenerators.linearD_single, LinearMap.map_smulₛₗ]
      rfl
  refine ⟨ψ', fun j hj => ?_⟩
  have h := hψ' (Finsupp.single j 1)
    (GB.mem_linearPiece.2 fun l hl => Finsupp.single_eq_of_ne (fun hjl => hl (hjl ▸ hj)))
  rwa [evalValues_single, map_one, one_mul, GB.linearD_single, one_smul] at h

end DerivedGeometry
