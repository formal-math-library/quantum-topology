/-
The maximal abelian torsion of the complexes that look like a circle.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.CWComplex.ContractibleCovering
import Canon.Lemmas.CWComplex.CyclicCoveringHomology
import Canon.Lemmas.EulerStructure.TorsionHomology
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The torsion of a complex with contractible infinite cyclic covering

Let the first homology group of a finite complex be infinite cyclic, with generator `t`, and let
its maximal abelian covering be contractible.  Then the maximal abelian torsion of every Euler
structure is `± t ^ k / (t - 1)`.

* `ComplementaryLemmas.HopfExterior.subsingleton_homology_extendScalars_of_bijective`: extension of
  scalars along an isomorphism of rings creates no homology.
* `ComplementaryLemmas.HopfExterior.ne_zero_and_exists_mul_sub_one_eq`: the torsion.
-/

open AlgebraicTopology CategoryTheory Topology.CWComplex LaurentPolynomial

namespace ComplementaryLemmas.HopfExterior

section Bijective

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex.Finite (Set.univ : Set X)]
  {p : C(E, X)} {G : Type} [CommGroup G] [MulAction G E]

/-- The complex of a contractible covering has no homology in positive degrees after extension of
scalars along an isomorphism of rings. -/
theorem subsingleton_homology_extendScalars_of_bijective [ContractibleSpace E]
    (hp : IsQuotientCoveringMap p G) (f : FundamentalFamily p) {Λ : Type} [CommRing Λ]
    (ψ : MonoidAlgebra ℤ G →+* Λ) (hψ : Function.Bijective ψ) (n : ℕ) :
    Subsingleton
      ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).homology (n + 1)) := by
  have hmk : ∀ i (x : ExtendScalars ψ ((coveringCellularChainComplex hp).X i)),
      ∃ m, ExtendScalars.mk ψ m = x := by
    intro i x
    induction x using ExtendScalars.induction_on ψ with
    | h0 => exact ⟨0, map_zero _⟩
    | hmk a m =>
      obtain ⟨s, rfl⟩ := hψ.2 a
      exact ⟨s • m, ExtendScalars.mk_smul ψ s m⟩
    | hadd x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  have hinj : ∀ i (m : (coveringCellularChainComplex hp).X i),
      ExtendScalars.mk ψ m = 0 → m = 0 := by
    intro i m hm
    let e : MonoidAlgebra ℤ G ≃+* Λ := RingEquiv.ofBijective ψ hψ
    let _ : Module Λ ((coveringCellularChainComplex hp).X i) :=
      Module.compHom _ (e.symm : Λ →+* MonoidAlgebra ℤ G)
    have h := congrArg (ExtendScalars.lift ψ
      (AddMonoidHom.id ((coveringCellularChainComplex hp).X i)) fun s x => by
        change s • x = e.symm (e s) • x
        rw [e.symm_apply_apply]) hm
    rwa [ExtendScalars.lift_mk, map_zero] at h
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, rfl⟩ := Torsion.homologyπ_surjective _ (n + 1) x
  obtain ⟨z, hz⟩ := hmk (n + 1) (((ExtendScalars.complex ψ
    (coveringCellularChainComplex hp)).iCycles (n + 1)).hom c)
  have h0 : ExtendScalars.mk ψ (((coveringCellularChainComplex hp).d (n + 1) n).hom z) = 0 :=
    (congrArg ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).d (n + 1) n).hom
      hz).trans (Torsion.d_iCycles_apply _ (n + 1) n c)
  obtain ⟨w, hw⟩ := exists_d_eq_of_contractibleSpace hp f n z (hinj n _ h0)
  exact (Torsion.homologyπ_eq_zero_iff _ (n + 1) c).2 ⟨ExtendScalars.mk ψ w,
    (congrArg (ExtendScalars.mk ψ) hw).trans hz⟩

end Bijective

/-- The group ring of an infinite cyclic group is the ring of Laurent polynomials. -/
theorem bijective_groupRingHom {H : Type*} [AddCommGroup H] (g : H ≃+ ℤ) :
    Function.Bijective (Alexander.groupRingHom g.toMultiplicative.toMonoidHom) := by
  let ρ : ℤ[T;T⁻¹] →ₐ[ℤ] MonoidAlgebra ℤ (Multiplicative H) := AddMonoidAlgebra.lift ℤ _ ℤ
    ((MonoidAlgebra.of ℤ _).comp g.toMultiplicative.symm.toMonoidHom)
  have hρ : ∀ n, ρ (T n) = MonoidAlgebra.of ℤ _ (.ofAdd (g.symm n)) := fun n =>
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  refine Function.bijective_iff_has_inverse.2 ⟨ρ, fun x => ?_, fun x => ?_⟩
  · induction x using MonoidAlgebra.induction_on with
    | of h =>
      rw [Alexander.groupRingHom_of, hρ]
      exact congrArg (MonoidAlgebra.of ℤ _) (g.symm_apply_apply h)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul n x hx => rw [map_zsmul, map_zsmul, hx]
  · induction x using LaurentPolynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | C_mul_T n a =>
      rw [show (C a : ℤ[T;T⁻¹]) = a from map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) a, map_mul, map_mul,
        map_intCast, map_intCast, hρ, Alexander.groupRingHom_of]
      exact congrArg (fun m : ℤ => (a : ℤ[T;T⁻¹]) * T m) (g.apply_symm_apply n)

variable {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)]

/-- **The torsion of a complex that looks like a circle.**  Let the first homology group of the
finite complex `X` be infinite cyclic, with generator `t`, and let its maximal abelian covering be
contractible.  Then every maximal abelian torsion `q` of `X` is not zero and satisfies
`q (t - 1) = ± t ^ k`. -/
theorem ne_zero_and_exists_mul_sub_one_eq
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) ≃+ ℤ)
    (hE : ∀ (E : Type) [TopologicalSpace E] [AddAction (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E]
      (p : C(E, X)), IsMaximalAbelianCovering p → ContractibleSpace E)
    {e : EulerStructure X} {ω : HomologyOrientation X}
    {q : FractionRing (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))))}
    (hq : IsMaximalAbelianTorsion e ω q) :
    q ≠ 0 ∧ ∃ (s : ℤˣ) (k : ℤ),
      q * algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm 1)) - 1) =
        algebraMap _ _ ((s : ℤ) • MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm k))) := by
  -- the group ring is the ring of Laurent polynomials
  let ψ := g.toMultiplicative.toMonoidHom
  have hψ := bijective_groupRingHom g
  let R := RingEquiv.ofBijective _ hψ
  have hR : ∀ k : ℤ, R.symm (T k) = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (g.symm k)) :=
    fun k => R.symm_apply_eq.2 ((Alexander.groupRingHom_of ψ _).trans
      (congrArg T (g.apply_symm_apply k))).symm
  have : IsDomain (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))) :=
    R.toMulEquiv.isDomain _
  -- its ring of fractions is a field
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (FractionRing (MonoidAlgebra ℤ (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))))
  let _ := Ideal.Quotient.field I
  let φ := (Ideal.Quotient.mk I).comp (algebraMap (MonoidAlgebra ℤ (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))) _)
  have h : IsEulerTorsion φ e ω (Ideal.Quotient.mk I q) := hq ⟨I, hI⟩
  have hmk : Function.Injective (Ideal.Quotient.mk I) := (Ideal.Quotient.mk I).injective
  have hφ : Function.Injective φ := hmk.comp (IsFractionRing.injective _ _)
  have hι : (φ.comp (R.symm : ℤ[T;T⁻¹] →+* _)).comp (Alexander.groupRingHom ψ) = φ :=
    RingHom.ext fun x => congrArg φ (R.symm_apply_apply x)
  obtain ⟨E, _, _, p, hp, -⟩ := id h
  have := hE E p hp
  obtain ⟨f, -⟩ := (IsEulerTorsion.iff_ofCovering hp _ e ω _).1 h
  obtain ⟨E', _, _, p', hp', _, hΦ⟩ := exists_cyclicCovering_homology_addEquiv
    hp.1.toMultiplicative ψ g.toMultiplicative.surjective
  obtain ⟨Φ, hΦ⟩ := hΦ 0
  have h0 := Alexander.nonempty_linearEquiv_quotient_of_homology_zero _ Φ hΦ
  have hs := subsingleton_homology_extendScalars_of_bijective hp.1.toMultiplicative f _ hψ
  have := hs 0
  rw [← hι] at h
  have ha : φ (R.symm (T 1 - 1)) ≠ 0 := fun h => TwistedAlexanderB.T_one_sub_one_ne_zero
    (R.symm.injective (hφ (h.trans (map_zero φ).symm) |>.trans (map_zero R.symm).symm))
  obtain ⟨hne, u, hu⟩ := h.exists_unit_eq_det_div_of_homology hp (T 1 - 1) ha
    (0 : Matrix (Fin 0) (Fin 0) ℤ[T;T⁻¹]) (by rw [Matrix.det_isEmpty, map_one]; exact one_ne_zero)
    h0 ⟨LinearEquiv.ofSubsingleton _ _⟩ fun i hi => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hi)
      exact hs n
  rw [Matrix.det_isEmpty, map_one, mul_one] at hu
  have h1 : Ideal.Quotient.mk I q * φ (R.symm (T 1 - 1)) = φ (R.symm u) := (eq_div_iff ha).1 hu
  obtain ⟨s, j, hj⟩ : ∃ (s : ℤˣ) (j : ℤ), (u : ℤ[T;T⁻¹]) = (s : ℤ) • T j := by
    obtain ⟨j, hj | hj⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
    · exact ⟨1, j, by simp [hj]⟩
    · exact ⟨-1, j, by simp [hj]⟩
  rw [hj, map_zsmul, map_sub, map_one, hR, hR] at h1
  exact ⟨fun h => hne (by rw [h, map_zero]), s, j, hmk ((map_mul _ _ _).trans h1)⟩

end ComplementaryLemmas.HopfExterior
