import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.EtaleLift.InvertedPresentation
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCells
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.StandardSystem
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Flat

/-!
# Standard models of étale algebras

For a cdga `A` over a `ℚ`-algebra and an étale algebra `B₀` over `H₀(A)` there is a flat map
`A → E`, an extension by square cells, with `H₀(E) ≅ B₀` over `H₀(A)` and invertible Jacobian at
every solution of its equations.

## Main results

* `CommDGAlgCat.nonempty_squareExtension`: the standard extension is an extension by square cells.
* `CommDGAlgCat.exists_standard_model`: the models.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- Evaluation at the images of the variables, renamed. -/
theorem eval₂_adjoinedVariable {σ τ : Type} {T : CommDGAlgCat.{u} k}
    (g : adjoinVariables A σ ⟶ T) (v : τ → σ) (p : MvPolynomial τ (zeroCycles A)) :
    MvPolynomial.eval₂ (zeroCyclesMap (toAdjoinVariables A σ ≫ g)).toRingHom
        (fun i => zeroCyclesMap g (adjoinedVariable A σ (v i))) p =
      zeroCyclesMap g (polynomialCycle A σ (MvPolynomial.rename v p)) := by
  suffices h : MvPolynomial.eval₂Hom (zeroCyclesMap (toAdjoinVariables A σ ≫ g)).toRingHom
      (fun i => zeroCyclesMap g (adjoinedVariable A σ (v i))) =
      ((zeroCyclesMap g).toRingHom.comp (polynomialCycle A σ)).comp
        (MvPolynomial.rename v).toRingHom from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp [polynomialCycle]
    rfl
  · simp [polynomialCycle]

/-- **The standard extension is an extension by square cells.** -/
theorem nonempty_squareExtension {n : ℕ} (g : Fin n → MvPolynomial (Fin n) (zeroCycles A)) :
    Nonempty (SquareExtension (toStandardExtension g) (StandardEtale.system g)) := by
  set A' := adjoinVariables A (Option (Fin n))
  set l := standardRelations g with hl
  have hlen : n + 1 = l.length := by simp [hl, standardRelations, StandardEtale.relations]
  have hget : ∀ i : Fin (n + 1), l.get (Fin.cast hlen i) = polynomialCycle A (Option (Fin n))
      (MvPolynomial.rename (finSuccEquiv n) (StandardEtale.system g i)) := fun i => by
    rw [StandardEtale.rename_system g i (by simpa [StandardEtale.relations] using i.2)]
    simp [hl, standardRelations]
  have heq : ∀ {T : CommDGAlgCat.{u} k} (g' : A' ⟶ T) (i : Fin (n + 1)),
      MvPolynomial.eval₂ (zeroCyclesMap (toAdjoinVariables A (Option (Fin n)) ≫ g')).toRingHom
        (fun j => zeroCyclesMap g' (adjoinedVariable A _ (finSuccEquiv n j)))
        (StandardEtale.system g i) = zeroCyclesMap g' (l.get (Fin.cast hlen i)) := fun g' i => by
    rw [hget, eval₂_adjoinedVariable]
  obtain ⟨ι, Y, hι, hY, hdesc, hext⟩ := exists_oddCells l (𝟙 A')
  rw [Category.id_comp] at hι
  refine ⟨{
    x := fun i => zeroCyclesMap (standardExtension g).2 (adjoinedVariable A _ (finSuccEquiv n i))
    y := fun i => Y (Fin.cast hlen i)
    d_y := fun i => ?_
    exists_desc := fun {T} f a b hab => ?_
    hom_ext := fun {T} {h h'} h₁ h₂ h₃ => ?_ }⟩
  · exact (hY _).trans (congrArg Subtype.val (heq (standardExtension g).2 i)).symm
  · obtain ⟨f', hf', ha⟩ := exists_desc_adjoinVariables f fun o => a ((finSuccEquiv n).symm o)
    have ha' : (fun j => zeroCyclesMap f' (adjoinedVariable A _ (finSuccEquiv n j))) = a :=
      funext fun j => by rw [ha, Equiv.symm_apply_apply]
    obtain ⟨h, hh, hhY⟩ := hdesc f' (fun i => b (Fin.cast hlen.symm i)) fun i => by
      have h' := heq f' (Fin.cast hlen.symm i)
      rw [hf', ha'] at h'
      rw [hab, h', Category.id_comp]
      rfl
    refine ⟨h, ?_, fun i => ?_, fun i => ?_⟩
    · rw [← hf', ← hh, hι]
      exact Category.assoc _ _ _
    · rw [show a i = zeroCyclesMap f' (adjoinedVariable A _ (finSuccEquiv n i)) from
        (congrFun ha' i).symm, ← hh, hι]
      rfl
    · exact hhY (Fin.cast hlen i)
  · refine hext ?_ fun i => ?_
    · rw [hι]
      refine adjoinVariables_hom_ext ((Category.assoc _ _ _).symm.trans
        (h₁.trans (Category.assoc _ _ _))) fun o => ?_
      have := h₂ ((finSuccEquiv n).symm o)
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · exact h₃ (Fin.cast hlen.symm i)

omit [Algebra ℚ k] in
/-- The Jacobian of the standard system is invertible in `H₀` of an extension by it. -/
theorem exists_mul_jacobian_sub_one_mem {n : ℕ} (g : Fin n → MvPolynomial (Fin n) (zeroCycles A))
    {E : CommDGAlgCat.{u} k} {F : A ⟶ E} (P : SquareExtension F (StandardEtale.system g)) :
    ∃ t, t * P.jacobian - 1 ∈ zeroBoundaries E := by
  obtain ⟨t, ht⟩ := StandardEtale.exists_mul_det_sub_one_mem g (zeroCyclesMap F).toRingHom
    (zeroBoundaries E) P.x ⟨(P.y 0).1, (P.y 0).2, P.d_y 0⟩
  refine ⟨t, ?_⟩
  convert ht using 4
  rw [SquareExtension.jacobian]
  congr 1
  ext l i
  simp [jacobianAt, MvPolynomial.pderiv_map, MvPolynomial.eval_map, MvPolynomial.aeval_eq_eval]

omit [Algebra ℚ k] in
/-- Surjections with the same kernel have isomorphic targets. -/
theorem exists_ringEquiv_of_ker_eq {P T S : Type*} [CommRing P] [CommRing T] [CommRing S]
    (ψ : P →+* T) (χ : P →+* S) (hψ : Function.Surjective ψ) (hχ : Function.Surjective χ)
    (h : RingHom.ker ψ = RingHom.ker χ) : ∃ e : T ≃+* S, ∀ p, e (ψ p) = χ p :=
  ⟨(RingHom.quotientKerEquivOfSurjective hψ).symm.trans
      ((Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective hχ)), fun p => by
    simp [RingHom.quotientKerEquivOfSurjective_symm_apply]⟩

/-- **Standard models.** An étale algebra over `H₀(A)` is `H₀` of a flat extension by square
cells, with invertible Jacobian at every solution of its equations. -/
theorem exists_standard_model {B₀ : Type u} [CommRing B₀] (φ : A.homologyZero →+* B₀)
    (hφ : φ.Etale) :
    ∃ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) (zeroCycles A)) (E : CommDGAlgCat.{u} k)
      (F : A ⟶ E) (e : B₀ ≃+* E.homologyZero),
      (∀ c, e (φ c) = homologyZeroMap F c) ∧ IsFlatMap F ∧
        ∃ (P : SquareExtension F f) (t : zeroCycles E), t * P.jacobian - 1 ∈ zeroBoundaries E := by
  algebraize [φ]
  obtain ⟨n, f, ψ, hψ, hker⟩ :=
    exists_inverted_presentation (C := A.homologyZero) (T := B₀)
  choose g hg using fun j => MvPolynomial.map_surjective _ (zeroCycleClass_surjective (A := A))
    (f j)
  have hker' : RingHom.ker ψ.toRingHom =
      RingHom.ker (polynomialPresentation (standardExtension g).2) := by
    refine hker.trans ?_
    rw [ker_standardPresentation, funext hg]
  have hsurj := polynomialPresentation_surjective (isHomologyQuotient_standardExtension' g)
  obtain ⟨e, he⟩ := exists_ringEquiv_of_ker_eq (P := MvPolynomial (Option (Fin n)) A.homologyZero)
    (T := B₀) (S := (standardExtension g).1.homologyZero) ψ.toRingHom
    (polynomialPresentation (standardExtension g).2) hψ hsurj hker'
  have hc : ∀ c, e (φ c) = homologyZeroMap (toStandardExtension g) c := fun c => by
    refine (congrArg e (ψ.commutes c).symm).trans ((he _).trans ?_)
    exact MvPolynomial.eval₂Hom_C _ _ c
  obtain ⟨P⟩ := nonempty_squareExtension g
  refine ⟨n + 1, StandardEtale.system g, _, toStandardExtension g, e, hc,
    ⟨?_, isHomologyBaseChange_toStandardExtension g⟩, P, ?_⟩
  swap
  · exact exists_mul_jacobian_sub_one_mem g P
  rw [show homologyZeroMap (toStandardExtension g) = e.toRingHom.comp φ from
    RingHom.ext fun c => (hc c).symm]
  exact RingHom.Flat.comp (show φ.Flat from Algebra.Smooth.flat A.homologyZero B₀) (RingHom.Flat.of_bijective e.bijective)

end CommDGAlgCat
