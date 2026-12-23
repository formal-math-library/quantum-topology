/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.ConformalNets.DefectArrows
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Duality
import Canon.Lemmas.FieldTheoryResults.Dualizability.PairingRead

/-!
# Conformal nets with duals by fully isotonic defects

A defect is asked to be injective on genuinely bicoloured intervals, and it is fully isotonic when
it is injective on the white and the black intervals too. Equivalences of finite nets are fully
isotonic. So a finite net that has a dual in the homotopy category of the 3-category of conformal
nets, with fully isotonic defects as evaluation and coevaluation, is irreducible.

## Main results

* `StatementNotions.ConformalNets.isFullyIsotonic_of_isIso`: equivalences of nets are fully isotonic.
* `StatementNotions.ConformalNets.exists_satisfiesZigzag`: the zigzag equation of an exact pairing.
* `StatementNotions.ConformalNets.isIrreducible_of_exactPairing`: irreducibility.
-/

open VonNeumannAlgebra ConformalNet CategoryTheory

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  instHomCoe instElementsCoe instElementsRepCoe

namespace ConformalNet.BicolouredNet.Fusion

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  (φ : Fusion D E F) {K : Interval} {I : BiInterval}

include φ

/-- If a fusion of defects is injective on the white intervals, so is the first defect. -/
theorem white_injective (hF : F.IsFullyIsotonic) (g : BiInterval.WhiteEmb K I) :
    Function.Injective (D.white g) := by
  let I' : BiInterval := ⟨⟨I.lo, min I.hi (1 / 3), I.lo_neg.trans (lt_min I.hi_pos (by norm_num))⟩,
    I.lo_neg, lt_min I.hi_pos (by norm_num), I.positive⟩
  let f : BiInterval.Emb I' I := BiInterval.Emb.incl le_rfl (min_le_left _ _)
  let f' : BiInterval.Emb I' I.leftPart := BiInterval.Emb.incl le_rfl (min_le_right _ _)
  let g' : BiInterval.WhiteEmb K I' := ⟨g.toEmb.corestrict I'.toInterval (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(g.toFun x).2.1, (g.neg x).le.trans (le_min I.hi_pos.le (by norm_num))⟩), g.neg⟩
  have h (x) : F.white g x = φ.left I (D.map f' (D.white g' x)) :=
    (φ.left_white g (f'.compWhite g') (fun _ => rfl) x).symm.trans
      (congrArg (φ.left I) (D.map_white f' g' x))
  exact fun x y hxy => hF.white g ((h x).trans ((congrArg (fun z => φ.left I (D.map f' z))
    (D.map_injective f ((D.map_white f g' x).symm.trans (hxy.trans (D.map_white f g' y))))).trans
      (h y).symm))

/-- If a fusion of defects is injective on the black intervals, so is the second defect. -/
theorem black_injective (hF : F.IsFullyIsotonic) (g : BiInterval.BlackEmb K I) :
    Function.Injective (E.black g) := by
  let I' : BiInterval := ⟨⟨max I.lo (-(1 / 3)), I.hi, (max_lt I.lo_neg (by norm_num)).trans
    I.hi_pos⟩, max_lt I.lo_neg (by norm_num), I.hi_pos, I.positive⟩
  let f : BiInterval.Emb I' I := BiInterval.Emb.incl (le_max_left _ _) le_rfl
  let f' : BiInterval.Emb I' I.rightPart := BiInterval.Emb.incl (le_max_right _ _) le_rfl
  let g' : BiInterval.BlackEmb K I' := ⟨g.toEmb.corestrict I'.toInterval (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(max_le I.lo_neg.le (by norm_num)).trans (g.pos x).le, (g.toFun x).2.2⟩), g.pos⟩
  have h (x) : F.black g x = φ.right I (E.map f' (E.black g' x)) :=
    (φ.right_black g (f'.compBlack g') (fun _ => rfl) x).symm.trans
      (congrArg (φ.right I) (E.map_black f' g' x))
  exact fun x y hxy => hF.black g ((h x).trans ((congrArg (fun z => φ.right I (E.map f' z))
    (E.map_injective f ((E.map_black f g' x).symm.trans (hxy.trans (E.map_black f g' y))))).trans
      (h y).symm))

end ConformalNet.BicolouredNet.Fusion

/-- **A net with a fully isotonic evaluation is not zero.** -/
theorem ConformalNet.Net.TensorProduct.nontrivial_space {A B T : Net} (τ : TensorProduct A B T)
    {r : BicolouredNet T Net.trivial} (hr : r.IsFullyIsotonic) (I : Interval) :
    Nontrivial (A.alg I).space := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  let J : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let N : Interval := ⟨1 / 2, 1, by norm_num⟩
  let gJ : BiInterval.WhiteEmb J .standard := .incl le_rfl (by norm_num [J])
  let gN : BiInterval.BlackEmb N .standard := .incl (by norm_num [N]) le_rfl
  have hI : (1 : (A.alg I).Elements) = 0 :=
    Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
  have hJ : (1 : (A.alg J).Elements) = 0 := (A.map_one (Interval.affine I J)).symm.trans
    ((congrArg _ hI).trans (_root_.map_zero _))
  have hT : (1 : (T.alg J).Elements) = 0 := (_root_.map_one (τ.first J).toStarAlgHom).symm.trans
    ((congrArg _ hJ).trans (_root_.map_zero _))
  have hD : (1 : (r.alg .standard).Elements) = 0 := (r.white_oriented gJ).map_one.symm.trans
    ((congrArg _ hT).trans (_root_.map_zero _))
  have hN : (1 : (Net.trivial.alg N).Elements) = 0 := hr.black gN
    ((r.black_oriented gN).map_one.trans (hD.trans (_root_.map_zero _).symm))
  exact one_ne_zero (α := ℂ →L[ℂ] ℂ) (congrArg Subtype.val hN)

namespace StatementNotions.ConformalNets

open MonoidalCategory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.ConcreteTwoCategory

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations) {A B A' B' : FiniteNet}

/-- Defects with one class in the homotopy category are fully isotonic together. -/
theorem isFullyIsotonic_iff_of_defectArrow_eq {D E : Defect A B}
    (e : defectArrow h D = defectArrow h E) : D.net.IsFullyIsotonic ↔ E.net.IsFullyIsotonic := by
  obtain ⟨H, hH⟩ := (defectArrow_eq_iff h).1 e
  exact BicolouredNet.isFullyIsotonic_iff_of_isInvertible A.isConformal.toSatisfiesAxioms
    B.isConformal.toSatisfiesAxioms hH

/-- The class of the chosen fusion is the composite. -/
theorem defectArrow_comp {B' : FiniteNet} (D : Defect A B) (E : Defect B B') :
    defectArrow h (O.comp D E) = defectArrow h D ≫ defectArrow h E :=
  (HoCat.oneClass_eq_iff.2 ⟨(defectReading h).comp (O.fusion D E)⟩).symm

/-- The class of an identity defect is an identity. -/
theorem defectArrow_identity (A : FiniteNet) : defectArrow h (Defect.identity A) = 𝟙 _ :=
  HoCat.oneClass_eq_iff.2 ⟨((defectReading h).unit A).symm⟩

/-- **Equivalences of nets are fully isotonic.** -/
theorem isFullyIsotonic_of_isIso (D : Defect A B) [IsIso (defectArrow h D)] :
    D.net.IsFullyIsotonic := by
  obtain ⟨E, hE⟩ := exists_defectArrow h (inv (defectArrow h D))
  have h₁ : (O.comp D E).net.IsFullyIsotonic := (isFullyIsotonic_iff_of_defectArrow_eq h
    ((defectArrow_comp h D E).trans (by rw [hE, IsIso.hom_inv_id, defectArrow_identity]))).2
      (BicolouredNet.isFullyIsotonic_identity A.net)
  have h₂ : (O.comp E D).net.IsFullyIsotonic := (isFullyIsotonic_iff_of_defectArrow_eq h
    ((defectArrow_comp h E D).trans (by rw [hE, IsIso.inv_hom_id, defectArrow_identity]))).2
      (BicolouredNet.isFullyIsotonic_identity B.net)
  exact ⟨(O.fusion D E).white_injective h₁, (O.fusion E D).black_injective h₂⟩

/-- Full isotony of a defect depends on the isomorphism class of its arrow. -/
theorem isFullyIsotonic_of_arrowIso {D : Defect A B} {E : Defect A' B'}
    (e : Arrow.mk (defectArrow h D) ≅ Arrow.mk (defectArrow h E)) (hD : D.net.IsFullyIsotonic) :
    E.net.IsFullyIsotonic := by
  obtain ⟨I, hI⟩ := exists_defectArrow h (inv e.hom.left)
  obtain ⟨J, hJ⟩ := exists_defectArrow h e.hom.right
  have : IsIso (defectArrow h I) := hI ▸ inferInstance
  have : IsIso (defectArrow h J) := hJ ▸ inferInstance
  refine (isFullyIsotonic_iff_of_defectArrow_eq h (D := O.comp I (O.comp D J)) ?_).1
    ((O.fusion _ _).isFullyIsotonic A.isConformal.toSatisfiesAxioms (isFullyIsotonic_of_isIso h I)
      ((O.fusion _ _).isFullyIsotonic B.isConformal.toSatisfiesAxioms hD
        (isFullyIsotonic_of_isIso h J)))
  rw [defectArrow_comp, defectArrow_comp, hI, hJ]
  exact Arrow.inv_left_hom_right e.hom

/-- Two defects have a tensor product over any tensor products of their nets. -/
theorem exists_defect_tensorProduct {P Q : FiniteNet} (τ : Net.TensorProduct A.net A'.net P.net)
    (σ : Net.TensorProduct B.net B'.net Q.net) (D : Defect A B) (E : Defect A' B') :
    ∃ F : Defect P Q, Nonempty (BicolouredNet.TensorProduct τ σ D.net E.net F.net) := by
  obtain ⟨F, hF, ⟨φ⟩⟩ := BicolouredNet.exists_tensorProduct_alg τ σ D.net E.net
  refine ⟨⟨F, φ.isDefect D.isDefect E.isDefect D.separable E.separable, fun I => ?_⟩, ⟨φ⟩⟩
  have := D.separable I
  have := E.separable I
  rw [hF]
  exact HilbertTensor.separableSpace

variable {S : SpatialTensor} (t : HasNetTensorCells S C.toCells)

include t in
/-- **An exact pairing of nets satisfies the zigzag equation**, by defects that are its evaluation
and its coevaluation up to isomorphisms. -/
theorem exists_satisfiesZigzag (p : ExactPairing (netObject h B) (netObject h A)) :
    ∃ (T T' : FiniteNet) (τ : Net.TensorProduct A.net B.net T.net)
      (σ : Net.TensorProduct B.net A.net T'.net) (r : Defect T FiniteNet.trivial)
      (s : Defect FiniteNet.trivial T'), Net.SatisfiesZigzag τ σ r.net s.net ∧
        Nonempty (Arrow.mk p.evaluation' ≅ Arrow.mk (defectArrow h r)) ∧
        Nonempty (Arrow.mk p.coevaluation' ≅ Arrow.mk (defectArrow h s)) := by
  obtain ⟨e, m, -, hnat, hassoc, hright, hleft⟩ := exists_tensorComparisons h t
  obtain ⟨T, ⟨τ⟩⟩ := exists_finiteNet_tensor A B
  obtain ⟨T', ⟨σ⟩⟩ := exists_finiteNet_tensor B A
  obtain ⟨r, hr⟩ := exists_defectArrow h ((m τ).inv ≫ p.evaluation' ≫ e.hom)
  obtain ⟨s, hs⟩ := exists_defectArrow h (e.inv ≫ p.coevaluation' ≫ (m σ).hom)
  obtain ⟨P, ⟨π⟩⟩ := exists_finiteNet_tensor T A
  obtain ⟨π', hass⟩ := Net.TensorProduct.exists_isAssociated τ σ π
  let ρ : Net.TensorProduct A.net FiniteNet.trivial.net A.net := TensorUnit.unitRight A.net
  let κ : Net.TensorProduct FiniteNet.trivial.net A.net A.net := TensorUnit.unitLeft A.net
  obtain ⟨X, ⟨φX⟩⟩ := exists_defect_tensorProduct ρ π' (Defect.identity A) s
  obtain ⟨Y, ⟨φY⟩⟩ := exists_defect_tensorProduct π κ r (Defect.identity A)
  refine ⟨T, T', τ, σ, r, s, ?_, ⟨Arrow.isoMk (m τ) e (by simp [hr])⟩,
    ⟨Arrow.isoMk e (m σ) (by simp [hs])⟩⟩
  have hX := hnat ρ π' _ _ X φX
  have hY := hnat π κ _ _ Y φY
  rw [defectArrow_identity, id_tensorHom] at hX
  rw [defectArrow_identity, tensorHom_id] at hY
  have key := zigzag_second_of_comparisons e (m τ) (m σ) (defectArrow h r) (defectArrow h s)
    (m ρ) (m κ) (m π) (m π') (hright A ρ fun _ _ => rfl) (hleft A κ fun _ _ => rfl)
    (hassoc τ σ π π' hass) hX hY
  rw [hr, hs] at key
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at key
  have hXY : defectArrow h (O.comp X Y) = defectArrow h (Defect.identity A) := by
    rw [defectArrow_comp, defectArrow_identity, ← cancel_mono (λ_ (netObject h A)).inv,
      ← cancel_epi (ρ_ (netObject h A)).hom, Category.id_comp, Category.assoc]
    exact key.symm.trans p.coevaluation_evaluation'
  obtain ⟨H, hH⟩ := (defectArrow_eq_iff h).1 hXY
  exact ⟨P.net, ρ, κ, π, π', X.net, Y.net, φX, φY, (O.comp X Y).net, O.fusion X Y, H.sector,
    fun _ _ => rfl, fun _ _ => rfl, hass, (O.comp X Y).isDefect, hH⟩

include t in
/-- **A finite net with a dual by fully isotonic defects is irreducible** and not zero, the dual
being taken in the homotopy category and the defects being its maps up to isomorphisms. -/
theorem isIrreducible_of_exactPairing (p : ExactPairing (netObject h B) (netObject h A))
    {X Y X' Y' : FiniteNet} {r : Defect X Y} {s : Defect X' Y'} (hr : r.net.IsFullyIsotonic)
    (hs : s.net.IsFullyIsotonic) (er : Arrow.mk (defectArrow h r) ≅ Arrow.mk p.evaluation')
    (es : Arrow.mk (defectArrow h s) ≅ Arrow.mk p.coevaluation') :
    A.net.IsIrreducible ∧ ∀ I, Nontrivial (A.net.alg I).space := by
  obtain ⟨T, T', τ, σ, r', s', hz, ⟨er'⟩, ⟨es'⟩⟩ := exists_satisfiesZigzag h t p
  have hr' := isFullyIsotonic_of_arrowIso h (er ≪≫ er') hr
  exact ⟨hz.isIrreducible A.isConformal A.isFinite T.isConformal hr'
    (isFullyIsotonic_of_arrowIso h (es ≪≫ es') hs), τ.nontrivial_space hr'⟩

end StatementNotions.ConformalNets
