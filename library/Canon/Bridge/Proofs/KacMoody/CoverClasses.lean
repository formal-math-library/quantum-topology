/-
The classes of shifted words over a covering lattice with finitely many colours.
-/
import Canon.Bridge.Proofs.KacMoody.KhovanovLaudaRouquier
import Canon.Bridge.Proofs.KacMoody.RouquierDiagramMap
import Canon.Bridge.Proofs.KacMoody.RouquierFibres
import Canon.Bridge.Proofs.KTheory.SplitK0
import Canon.Bridge.Proofs.QuantumGroup.Idempotented
import Canon.KacMoody.DividedPower.Idempotent
import Canon.KacMoody.StandardDatum
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Categorification.Proofs

/-!
# The classes of shifted words over a covering lattice with finitely many colours

For finitely many colours and a lattice `Y` over the weights `X`, the theorem of Khovanov and
Lauda on the slice presentation gives linear maps from the integral forms between weights of
`Y` to the classes of summands of formal sums of shifted words of Rouquier's algebra. For a
fixed source these classes are the direct sum of the images over the targets above one weight
of `X`, and every map is injective.

## Main definitions

* `KacMoody.ClassHom`: the classes of summands of formal sums of shifted words.

## Main statements

* `KacMoody.exists_coverClasses`: the maps.
-/

universe u v v' w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents PresentedBicategory

namespace KacMoody

open QuantumGroup RouquierBridge
open Canon (KLRParameters SignedIndex TwoPresentation gradedTwoKacMoody)

section ClassHom

variable {I : Type u} {X : Type v} [AddCommGroup X] {C : CartanDatum I} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- The classes of summands of formal sums of shifted words between two weights. -/
abbrev ClassHom (H : IsGradedDatum C α h k Q) (lam mu : X) :=
  letI := H.grading
  ((SplitGrothendieck.mk (Shifted.mk (PresentedBicategory.mk lam)) :
    SplitGrothendieck (Shifted (PresentedBicategory k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) (rel h α k Q)))) ⟶
    SplitGrothendieck.mk (Shifted.mk (PresentedBicategory.mk mu)))

instance (H : IsGradedDatum C α h k Q) (lam mu : X) :
    Module (LaurentPolynomial ℤ) (ClassHom H lam mu) :=
  letI := H.grading
  inferInstance

/-- The class of the word of a sequence with exponents, without shift. -/
def wordClass (H : IsGradedDatum C α h k Q) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu) : ClassHom H lam mu :=
  letI := H.grading
  SplitGrothendieck.classOf (Shifted.Hom.mk (divHom w lam mu hw) 0 :
    Shifted.Hom (Shifted.mk _) (Shifted.mk _))

end ClassHom

section Cover

variable {J : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {k : Type w} [Field k] {C : CartanDatum J} {root : J → Y} {coroot : J → Y →+ ℤ}

omit [AddCommGroup Y] in
/-- Without higher exponents a product of divided powers is the word of its letters. -/
theorem divWordFree_eq_word (w : List (ℤˣ × J × ℕ)) (hw : ∀ s ∈ w, s.2.2 ≤ 1) :
    UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w =
      UdotOver.word (RatFunc ℚ) (plainWord w) := by
  induction w with
  | nil => simp [UdotOver.divWordFree, UdotOver.word, plainWord]
  | cons s w ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw s List.mem_cons_self) with hs | hs <;>
      simp [UdotOver.divWordFree, UdotOver.word, plainWord, dividedPowerB, hs, qFactorial, qInt]
        at ih ⊢ <;>
      simp [ih fun e i a he => hw (e, i, a) (List.mem_cons_of_mem _ he)]

/-- The matrix of Khovanov and Lauda in the two parts of the library. -/
theorem standardDatum_eq_khovanovLauda :
    standardDatum k C = (KLRParameters.khovanovLauda C.toOther k).Q := by
  classical
  funext i j
  simp only [standardDatum, KLRParameters.khovanovLauda, CartanDatum.toOther_a]

/-- The classes of shifted words over a lattice with finitely many colours are the direct sum of
the integral forms over the weights of the lattice above the target. -/
theorem exists_coverClasses [Finite J] [Module.Free ℤ Y] [Module.Finite ℤ Y] {α : J → X}
    {h : J → X →+ ℤ} (hR : ∀ i j, coroot i (root j) = C.cartan i j) (π : Y →+ X)
    (hroot : ∀ i, π (root i) = α i) (hco : ∀ i y, h i (π y) = coroot i y)
    {Q : J → J → MvPolynomial (Fin 2) k} (hQ : Q = standardDatum k C)
    (H : IsGradedDatum C α h k Q) {y : Y} {lam : X} (hy : π y = lam) (mu : X) :
    ∃ e : ∀ ν : {ν : Y // π ν = mu},
        AUdot.Hom C root coroot y ν →ₗ[LaurentPolynomial ℤ] ClassHom H lam mu,
      (∀ x : ClassHom H lam mu, ∃ (S : Finset {ν : Y // π ν = mu})
        (a : ∀ ν : {ν : Y // π ν = mu}, AUdot.Hom C root coroot y ν), x = ∑ ν ∈ S, e ν (a ν)) ∧
      (∀ (S : Finset {ν : Y // π ν = mu})
        (a : ∀ ν : {ν : Y // π ν = mu}, AUdot.Hom C root coroot y ν),
        ∑ ν ∈ S, e ν (a ν) = 0 → ∀ ν ∈ S, a ν = 0) ∧
      ∀ (w : List (ℤˣ × J × ℕ)), (∀ s ∈ w, s.2.2 ≤ 1) → ∀ (ν : {ν : Y // π ν = mu})
        (hw : y + Udot.wtDiv root w = ν) (hw' : lam + Udot.wtDiv α w = mu),
        e ν (AUdot.divWord C root coroot w y ν hw) = wordClass H w lam mu hw' := by
  subst hy
  rw [standardDatum_eq_khovanovLauda] at hQ
  subst hQ
  let := H.grading
  let R := C.rootDatum root coroot hR
  let P := KLRParameters.khovanovLauda C.toOther k
  have hco' : ∀ i y, h i (π y) = R.coroot i y := hco
  have hroot' : ∀ i, π (R.root i) = α i := hroot
  have hT : ∀ ν : {ν : Y // π ν = mu},
      ∃ T : TwoPresentation.K0 (gradedTwoKacMoody R P) y ν.1 →ₗ[LaurentPolynomial ℤ]
        ClassHom H (π y) mu, ∀ A : TwoPresentation.Completion (gradedTwoKacMoody R P) y ν.1,
          T (TwoPresentation.K0.of A) = KTheory.SplitK0.of
            ((KTheory.karoubiMatMap (pathFunctor (R := R) hroot' hco' H y mu ν)).obj A) := by
    rintro ⟨ν, rfl⟩
    let F := diagramMap (Canon.TwoKacMoody.Generator.degree R) (R := R.toGeneralized) (h := h)
      hroot' hco' P.Q_self P.Q_swap
    let f := (F.toShiftedPathMap H.homogeneous
      (diagramMap_respectsDegree _ _ _ _ (degree_toGenerator (R := R) hco'))).k0Map y ν
    refine ⟨{ f with
      map_smul' := fun c x =>
        (TwoPresentation.DiagramMap.toShiftedPathMap_k0Map_smul (F := F) H.homogeneous
          (diagramMap_respectsDegree _ _ _ _ (degree_toGenerator (R := R) hco')) c x) },
      fun A => ?_⟩
    refine (TwoPresentation.PathMap.k0Map_of _ A).trans ?_
    refine KTheory.SplitK0.of_iso (Mat_.karoubiDiagonalIso (fun i => Iso.refl _) fun i j =>
      (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
    refine Subtype.ext ?_
    show F.twoCell (A.X.X i) (A.X.X j) (A.p i j) =
      (homEquiv hroot' hco' P.Q_self P.Q_swap (degree_toGenerator (R := R) hco') y (A.X.X i).path
        (A.X.X j).path ((A.X.X i).shift - (A.X.X j).shift) (A.p i j)).1
    generalize A.p i j = φ
    induction φ using Submodule.Quotient.induction_on with
    | H a => rfl
  choose T hT₀ using hT
  have hT : ∀ ν x, T ν x = (KTheory.SplitK0.equivOther _).symm
      (Canon.SplitK0.map (KTheory.karoubiMatMap (pathFunctor (R := R) hroot' hco' H y mu ν)) x) :=
    fun ν x => DFunLike.congr_fun (f := (T ν).toAddMonoidHom)
      (g := (KTheory.SplitK0.equivOther _).symm.toAddMonoidHom.comp
        (Canon.SplitK0.map (KTheory.karoubiMatMap (pathFunctor (R := R) hroot' hco' H y mu ν))))
      (Canon.SplitK0.hom_ext fun A => (hT₀ ν A).trans
        ((congrArg _ (Canon.SplitK0.map_of _ A)).trans
          (KTheory.SplitK0.equivOther_symm_of _)).symm) x
  obtain ⟨γ, -, -, h₃, h₄, -⟩ := Canon.CategorifiedQuantumGroup.exists_categorificationMap
    (R := R) (P := P) Canon.CategorifiedQuantumGroup.serreHolds_pos
    Canon.CategorifiedQuantumGroup.serreHolds_neg
    (fun _ _ s m h => Canon.CategorifiedQuantumGroup.ofPath_replicate _ _ s m h)
    fun lam mu _ _ hc hx =>
      Canon.CategorifiedQuantumGroup.eq_zero_of_smul_eq_zero _ _ lam mu hc hx
  have hbij : ∀ z, Function.Bijective (γ y z) := fun z =>
    ⟨Canon.CategorifiedQuantumGroup.injective_of_hasTopTests
      (Canon.CategorifiedQuantumGroup.hasTopTests R P y) (γ y z) (h₃ y z),
     Canon.CategorifiedQuantumGroup.surjective_of_dividedPowerSequence R P (γ y z) (h₄ y z)⟩
  let g : ∀ ν : {ν : Y // π ν = mu}, AUdot.Hom C root coroot y ν →+
      TwoPresentation.K0 (gradedTwoKacMoody R P) y ν.1 := fun ν =>
    (Canon.CategorifiedQuantumGroup.k0RouquierEquiv y ν.1).toAddEquiv.toAddMonoidHom.comp
      ((γ y ν.1).toAddMonoidHom.comp
        (AUdot.ofOther C root coroot hR y ν.1).symm.toAddMonoidHom)
  have hg : ∀ ν, Function.Bijective (g ν) := fun ν =>
    (Canon.CategorifiedQuantumGroup.k0RouquierEquiv y ν.1).bijective.comp
      ((hbij ν.1).comp (AUdot.ofOther C root coroot hR y ν.1).symm.bijective)
  let e : ∀ ν : {ν : Y // π ν = mu},
      AUdot.Hom C root coroot y ν →ₗ[LaurentPolynomial ℤ] ClassHom H (π y) mu := fun ν =>
    { toFun := fun a => T ν (g ν a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        show T ν (Canon.CategorifiedQuantumGroup.k0RouquierEquiv y ν.1
          (γ y ν.1 ((AUdot.ofOther C root coroot hR y ν.1).symm (c • a)))) = c • T ν (g ν a)
        rw [AUdot.ofOther_symm_smul, map_smul]
        show T ν (Canon.CategorifiedQuantumGroup.k0RouquierEquiv y ν.1
          (TwoPresentation.K0.laurentIso.symm (AUdot.toIntegralLaurent c) • _)) = _
        rw [show TwoPresentation.K0.laurentIso.symm (AUdot.toIntegralLaurent c) = c from
          RingEquiv.symm_apply_apply TwoPresentation.K0.laurentIso c, map_smul, map_smul]
        rfl }
  have key : ∀ (S : Finset {ν : Y // π ν = mu})
      (a : ∀ ν : {ν : Y // π ν = mu}, AUdot.Hom C root coroot y ν),
      ∑ ν ∈ S, e ν (a ν) = (KTheory.SplitK0.equivOther _).symm (∑ ν ∈ S, Canon.SplitK0.map
        (KTheory.karoubiMatMap (pathFunctor (R := R) hroot' hco' H y mu ν)) (g ν (a ν))) :=
    fun S a =>
      ((map_sum _ _ S).trans (Finset.sum_congr rfl fun ν _ => (hT ν (g ν (a ν))).symm)).symm
  let D := fibreDecomposition (R := R) hroot' hco' H y mu
  refine ⟨e, fun x => ?_, fun S a h0 ν hν => ?_, fun w hw1 ν hw hw' => ?_⟩
  · obtain ⟨S, z, hz⟩ := D.exists_eq_sum (KTheory.SplitK0.equivOther _ x)
    choose a ha using fun ν => (hg ν).2 (z ν)
    refine ⟨S, a, Eq.trans ?_ (key S a).symm⟩
    simp only [ha]
    exact ((AddEquiv.symm_apply_eq _).2 hz.symm).symm
  · rw [key] at h0
    exact (hg ν).1 ((D.eq_zero_of_sum S (fun ν => g ν (a ν))
      ((AddEquivClass.map_eq_zero_iff).1 h0) hν).trans (map_zero (g ν)).symm)
  · have hv : y + R.seqWeight ((plainWord w).map signedLetter) = ν.1 := by
      rw [C.seqWeight_map_signedLetter root coroot hR, ← hw]
      clear hw hw' hw1
      induction w with
      | nil => simp [plainWord, Udot.wtDiv]
      | cons s w ih => simp [plainWord, Udot.wtDiv, mul_smul, ← natCast_zsmul] at ih ⊢; exact ih
    have hdiv : (AUdot.ofOther C root coroot hR y ν.1).symm
        (AUdot.divWord C root coroot w y ν.1 hw) = R.integralOfSeq _ hv := by
      rw [AddEquiv.symm_apply_eq]
      refine Subtype.ext (Subtype.ext ?_)
      show UdotOver.mkFrom C root coroot _ _ y _ = UdotOver.mkFrom C root coroot _ _ y
        (freeWordEquiv.symm (Canon.RootDatum.word ((plainWord w).map signedLetter)))
      rw [← freeWordEquiv_word, AlgEquiv.symm_apply_apply, divWordFree_eq_word w hw1]
    show T ν (Canon.CategorifiedQuantumGroup.k0RouquierEquiv y ν.1 (γ y ν.1 _)) = _
    rw [show (AUdot.ofOther C root coroot hR y ν.1).symm.toAddMonoidHom
      (AUdot.divWord C root coroot w y ν.1 hw) = R.integralOfSeq _ hv from hdiv, h₃,
      Canon.CategorifiedQuantumGroup.k0RouquierEquiv_ofPath, TwoPresentation.K0.ofPath, hT₀]
    refine KTheory.SplitK0.of_iso (Mat_.karoubiDiagonalIso (fun _ => eqToIso ?_) fun i j => ?_)
    · refine Shifted.Hom.ext (Subtype.ext ?_) rfl
      show ((plainWord w).map signedLetter).map toLetter = plainWord w
      rw [List.map_map]
      exact (List.map_congr_left fun l _ => by
        obtain ⟨e, i⟩ := l
        rcases Int.units_eq_one_or e with rfl | rfl <;> rfl).trans (List.map_id _)
    · cases i; cases j
      refine (congrArg (· ≫ _) (((pathFunctor (R := R) hroot' hco' H y mu ν).congr_map
        (Mat_.id_apply_self ((Mat_.embedding _).obj _) PUnit.unit)).trans
          ((pathFunctor (R := R) hroot' hco' H y mu ν).map_id _))).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm


end Cover

end KacMoody

end
