/-
The maps from idempotented enveloping algebras and quantum groups to the classes of `KacMoody.A`.
-/
import Canon.Bridge.Proofs.KacMoody.DividedPowerClass
import Canon.Bridge.Proofs.KacMoody.HalfDecategorification
import Canon.Bridge.Proofs.QuantumGroup.CoverUniversal
import Canon.Bridge.Proofs.QuantumGroup.EnvelopingUniversal
import Canon.Bridge.Proofs.QuantumGroup.FamilyMap
import Canon.Lemmas.KacMoody.SerreUngraded

/-!
# Idempotented enveloping algebras and quantum groups map to the classes of `KacMoody.A`

The classes of the products of divided powers of Rouquier's 2-category `A` multiply as the
sequences concatenate. On every lattice with finitely many colours they are images of the classes
in the slice presentation of Rouquier's algebra, where the other part of the library proves the relations of
the idempotented forms; so they extend to additive maps on `U₁(𝔤)` and, with the grading, to
linear maps on `AU̇`, for any colours and weights.

## Main statements

* `KacMoody.exists_hom_U1_divClass`, `KacMoody.exists_linearMap_AUdot_gradedDivClass`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

universe u v w

namespace KacMoody

open QuantumGroup.Udot (wtDiv)
open QuantumGroup.Cover (root coroot proj)
open RouquierBridge (colourDiagramMap)

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The class of the empty sequence is the identity. -/
theorem A.divClass_nil (hQ0 : ∀ i, Q i i = 0) (lam : X)
    (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    A.divClass k α h Q hQ0 [] lam lam hw = 𝟙 _ := by
  rw [A.divClass_eq_classOfIdem]
  refine Eq.trans ?_ (SplitGrothendieck.classOf_id (A.obj k α h Q lam))
  exact SplitGrothendieck.classOfIdem_congr _ (divIdem_eq_id_of_le_one [] (by simp) lam lam hw) _ _

/-- The classes multiply as the sequences concatenate. -/
theorem A.divClass_append (hQ0 : ∀ i, Q i i = 0) (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hv : lam + wtDiv α v = mu) (hu : mu + wtDiv α u = nu)
    (huv : lam + wtDiv α (u ++ v) = nu) :
    A.divClass k α h Q hQ0 (u ++ v) lam nu huv =
      A.divClass k α h Q hQ0 v lam mu hv ≫ A.divClass k α h Q hQ0 u mu nu hu := by
  simp only [A.divClass_eq_classOfIdem]
  exact classOfIdem_divHom_append hQ0 (fun _ _ _ => Set.subset_union_left) u v lam mu nu hv hu huv

section Graded

variable {C : QuantumGroup.CartanDatum I} (hC : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The graded class of the empty sequence is the identity. -/
theorem A.gradedDivClass_nil (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    letI := A.grading k α h Q C hC hQ0 hQ
    A.gradedDivClass k α h Q C hC hQ0 hQ [] lam lam hw = 𝟙 _ := by
  let _ := A.grading k α h Q C hC hQ0 hQ
  rw [A.gradedDivClass_eq_classOfShiftedIdem]
  refine Eq.trans ?_ (SplitGrothendieck.classOf_id (Shifted.mk (A.obj k α h Q lam)))
  have h1 : (KacMoody.divIdem [] lam lam hw : A.word k α h Q [] lam lam hw ⟶
      A.word k α h Q [] lam lam hw) = 𝟙 _ := divIdem_eq_id_of_le_one [] (by simp) lam lam hw
  exact SplitGrothendieck.classOfShiftedIdem_congr (B := A k α h Q) _ (by simp [divShift]) h1
    _ _ (Category.id_comp (𝟙 (A.word k α h Q [] lam lam hw))) (Grading.id_mem _)

/-- The graded classes multiply as the sequences concatenate. -/
theorem A.gradedDivClass_append (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X)
    (hv : lam + wtDiv α v = mu) (hu : mu + wtDiv α u = nu)
    (huv : lam + wtDiv α (u ++ v) = nu) :
    letI := A.grading k α h Q C hC hQ0 hQ
    A.gradedDivClass k α h Q C hC hQ0 hQ (u ++ v) lam nu huv =
      A.gradedDivClass k α h Q C hC hQ0 hQ v lam mu hv ≫
        A.gradedDivClass k α h Q C hC hQ0 hQ u mu nu hu := by
  let _ := A.grading k α h Q C hC hQ0 hQ
  simp only [A.gradedDivClass_eq_classOfShiftedIdem]
  exact SplitGrothendieck.classOfShiftedIdem_eq_comp_of_eqToHom (B := A k α h Q)
    (divHom_append u v lam mu nu hv hu huv) (by rw [divShift_append, add_comm])
    (divIdem_append u v lam mu nu hv hu huv) _ _ _ _ _ _

end Graded

variable (α h Q)

/-- A map from `U₁(𝔤)` to the classes of `KacMoody.A`: additive maps that preserve identities and
composition and send the products of divided powers to their classes, for any Cartan matrix,
colours and weights. -/
theorem exists_hom_U1_divClass (a : Matrix I I ℤ) (ha : IsCartanMatrix a)
    (hα : ∀ s t, h s (α t) = a s t) (hQ0 : ∀ s, Q s s = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-a s t).toNat) (Q s t)))
    (hQm : ∀ s t, s ≠ t → ∀ m ∈ (Q s t).support,
      m = Finsupp.single 0 (-a s t).toNat ∨ m = Finsupp.single 1 (-a t s).toNat ∨
        (m 0 < (-a s t).toNat ∧ m 1 < (-a t s).toNat)) :
    ∃ γ : ∀ lam mu : X, U1.Hom α h lam mu →+
        ((SplitGrothendieck.mk (A.obj k α h Q lam) : SplitGrothendieck (A k α h Q)) ⟶
          SplitGrothendieck.mk (A.obj k α h Q mu)),
      (∀ lam : X, γ lam lam (U1.one α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : U1.Hom α h mu nu) (y : U1.Hom α h lam mu),
        γ lam nu (U1.comp α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu),
        γ lam mu (U1.divWord α h w lam mu hw) = A.divClass k α h Q hQ0 w lam mu hw := by
  refine U1.exists_hom_of_respects ha α h hα
    (fun lam => (SplitGrothendieck.mk (A.obj k α h Q lam) : SplitGrothendieck (A k α h Q)))
    (A.divClass k α h Q hQ0) (A.divClass_nil hQ0) (A.divClass_append hQ0) fun s lam₀ => ?_
  let R := ha.coverDatum α h hα s lam₀
  let P : Canon.TwoKacMoodyParameters (ha.restrict s).toOther k :=
    ⟨fun i j => Q i j, fun i => hQ0 i, fun i j => (hQs i j).symm,
      fun i j hij => hQm i j fun e => hij (Subtype.ext e),
      fun i j hij => hQu i j fun e => hij (Subtype.ext e)⟩
  have hO : (Canon.twoKacMoodyDividedFamily R P).Respects :=
    ⟨Canon.sum_value_eq_zero_of_letterWord R P (Canon.TwoKacMoody.upwardMap P.Q _) rfl _
        (fun _ _ i r h => Canon.k0Map_upwardMap_quiverHeckeDividedPower i r R P h)
        (Canon.isDividedFamily_quiverHeckeDividedClass P),
      Canon.sum_value_eq_zero_of_letterWord R P (Canon.TwoKacMoody.downwardMap P.Q _) rfl _
        (fun _ _ i r h => Canon.k0Map_downwardMap_quiverHeckeDividedPower i r R P h)
        (Canon.isDividedFamily_quiverHeckeDividedClass P),
      Canon.twoKacMoodyDividedFamily_straighten R P
        (Canon.twoKacMoodyDividedFamily_straighten_self R P) fun lam mu _ _ a b hij h =>
          Canon.twoKacMoodyDividedFamily_value_pos_neg_comm R P hij lam mu a b h⟩
  let Φ := colourDiagramMap (R := R) (σ := ((↑) : s → I)) Subtype.val_injective
    (π := proj α s lam₀) (h := h) (α := α) (Q := Q) (QuantumGroup.Cover.proj_root α s lam₀)
    (fun _ _ => rfl) hQ0 (fun i j => (hQs i j).symm) fun _ _ => (0 : PUnit.{1})
  refine Canon.GeneralizedRootDatum.DividedFamily.respects_of_map
    (Canon.twoKacMoodyDividedFamily R P) _ (fun x y => Φ.toPathMap.k0Map x y)
    (fun x => Φ.toPathMap.k0Map_one x)
    (fun x y z u v => Φ.toPathMap.k0Map_mul (lam := x) (mu := y) (nu := z) v u)
    (fun x y l n hl => ?_) hO
  obtain (i | i) := l <;>
    exact RouquierBridge.k0Map_dividedSummand Subtype.val_injective
      (QuantumGroup.Cover.proj_root α s lam₀) (fun _ _ => rfl) hQ0 (fun i j => (hQs i j).symm)
      Canon.TwoKacMoody.isStrandGrading_zero _ n _ hl _

/-- A map from the integral form of `U̇` to the graded classes of `KacMoody.A`: maps linear over
the Laurent polynomials that preserve identities and composition and send the products of divided
powers to their classes, for any Cartan datum, colours and weights. -/
theorem exists_linearMap_AUdot_gradedDivClass (C : QuantumGroup.CartanDatum I)
    (hC : ∀ s t, h s (α t) = C.cartan s t) (hQ0 : ∀ s, Q s s = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (hQu : ∀ s t, s ≠ t →
      IsUnit (MvPolynomial.coeff (Finsupp.single 0 (-C.cartan s t).toNat) (Q s t)))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) :
    letI := A.grading k α h Q C hC hQ0 hQ
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q lam)) :
          SplitGrothendieck (Shifted (A k α h Q))) ⟶
            SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
          A.gradedDivClass k α h Q C hC hQ0 hQ w lam mu hw := by
  let _ := A.grading k α h Q C hC hQ0 hQ
  refine QuantumGroup.AUdot.exists_linearMap_of_cover C α h hC
    (fun lam => (SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q lam)) :
      SplitGrothendieck (Shifted (A k α h Q))))
    (A.gradedDivClass k α h Q C hC hQ0 hQ) (A.gradedDivClass_nil hC hQ0 hQ)
    (A.gradedDivClass_append hC hQ0 hQ) ?_
  intro s lam₀
  let R := (C.restrict s).rootDatum (root s) (coroot α h s lam₀)
    (QuantumGroup.Cover.coroot_root α h s lam₀ C hC)
  let P := klrParameters (C.restrict s) (fun i j => Q i j) (fun i => hQ0 i) (fun i j => hQs i j)
    (fun i j hij => hQu i j fun e => hij (Subtype.ext e))
    fun i j hij => hQ i j fun e => hij (Subtype.ext e)
  have hO : (Canon.gradedTwoKacMoodyFamily R P).Respects :=
    Canon.gradedTwoKacMoodyFamily_respects R P
      (fun i r _ _ h => Canon.k0Map_upwardMap_gradedQuiverHeckeDividedPower i r R P h)
      (fun i r _ _ h => Canon.k0Map_downwardMap_gradedQuiverHeckeDividedPower i r R P h)
      (Canon.gradedTwoKacMoodyFamily_straighten R P
        (Canon.gradedTwoKacMoodyFamily_straighten_self R P) fun lam mu _ _ a b hij h =>
          Canon.gradedTwoKacMoodyFamily_value_pos_neg_comm R P hij lam mu a b h)
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ PresentedBicategory.cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) lam x y →
      ∃ n, ρ ∈ PresentedBicategory.PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) n :=
    fun lam x y ρ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hC
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (invRel_homogeneous hC lam x y)
  have hgen : ∀ y G, Gen.reg (invReg fun j : s => h j) G = proj α s lam₀ y →
      Canon.TwoKacMoody.Generator.degree R y
          (RouquierBridge.toGenerator (fun j : s => h j) G) =
        Gen.deg C h (invDeg C h) (colourGen ((↑) : s → I) h G) := by
    intro y G hG
    rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
        ⟨⟨i, lam⟩, n⟩ <;>
      simp_all [RouquierBridge.toGenerator, colourGen, Gen.dot, Gen.cross,
        Gen.unit, Gen.counit, Gen.extra, Gen.deg, Gen.reg, invReg, invDeg, coroot, R,
        Canon.TwoKacMoody.Generator.degree, Canon.CartanDatum.dot, C.cartan_diag] <;> ring
  let Φ := colourDiagramMap (R := R.toGeneralized) (σ := ((↑) : s → I)) Subtype.val_injective
    (π := proj α s lam₀) (h := h) (α := α) (Q := Q) (QuantumGroup.Cover.proj_root α s lam₀)
    (fun _ _ => rfl) hQ0 (fun i j => (hQs i j).symm) (Canon.TwoKacMoody.Generator.degree R)
  have hF := RouquierBridge.colourDiagramMap_respectsDegree (R := R.toGeneralized)
    (σ := ((↑) : s → I)) Subtype.val_injective (π := proj α s lam₀) (h := h) (α := α) (Q := Q)
    (QuantumGroup.Cover.proj_root α s lam₀) (fun _ _ => rfl) hQ0 (fun i j => (hQs i j).symm)
    hgen
  let _ : Grading (PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) :=
    PresentedBicategory.grading (Gen.deg C h (invDeg C h)) hRh
  let _ := QuantumGroup.AUdot.integralLaurentLinear (SplitGrothendieck (Shifted (A k α h Q)))
  let P' := Φ.toShiftedPathMap hRh hF
  let f : ∀ x y : QuantumGroup.Cover.Lattice s, ((Canon.gradedTwoKacMoodyFamily R P).obj x ⟶
      (Canon.gradedTwoKacMoodyFamily R P).obj y) →ₗ[Canon.integralLaurent]
      ((SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q (proj α s lam₀ x))) :
        SplitGrothendieck (Shifted (A k α h Q))) ⟶
          SplitGrothendieck.mk (Shifted.mk (A.obj k α h Q (proj α s lam₀ y)))) := fun x y =>
    { toFun := fun u => P'.k0Map x y u
      map_add' := map_add (P'.k0Map x y)
      map_smul' := fun c u => by
        obtain ⟨p, rfl⟩ := QuantumGroup.AUdot.integralLaurentEquiv.surjective c
        refine (Φ.toShiftedPathMap_k0Map_smul hRh hF _ u).trans (congrArg (· • P'.k0Map x y u) ?_)
        exact (Canon.TwoPresentation.K0.laurentIso.symm_apply_apply p).trans
          (QuantumGroup.AUdot.integralLaurentEquiv.symm_apply_apply p).symm }
  refine Canon.RootDatum.DividedFamily.respects_of_map (Canon.gradedTwoKacMoodyFamily R P) _ f
    (fun x => P'.k0Map_one x)
    (fun x y z u v => P'.k0Map_mul (lam := x) (mu := y) (nu := z) v u)
    (fun x y l n hl => ?_) hO
  obtain (i | i) := l <;>
    exact RouquierBridge.k0Map_dividedSummand_graded (R := R.toGeneralized) Subtype.val_injective
      (QuantumGroup.Cover.proj_root α s lam₀) (fun _ _ => rfl) hQ0 (fun i j => (hQs i j).symm)
      C hC hQ (Canon.TwoKacMoody.isStrandGrading_degree R) hgen hRh _ n _ rfl _ _

end KacMoody
