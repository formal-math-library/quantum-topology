/-
Divided powers of the slice presentation go to divided powers of `KacMoody.A`.
-/
import Canon.Bridge.Proofs.KacMoody.DividedPowerAbsorb
import Canon.Bridge.Proofs.KacMoody.DividedPowerImage
import Canon.Bridge.Proofs.Presented.DiagramMap
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# Classes of divided powers along the map of colours into `KacMoody.A`

The map on classes of the colour map of diagrams sends the summand cut out by the idempotent of a
divided power of the slice presentation to the class of the divided power of `KacMoody.A`.

## Main statements

* `KacMoody.RouquierBridge.k0Map_dividedSummand`: the classes without the grading.
* `KacMoody.RouquierBridge.k0Map_dividedSummand_graded`: the graded classes, for the shift
  `d m (m - 1) / 2`.
-/

noncomputable section

namespace KacMoody.RouquierBridge

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation)
open Canon.TwoKacMoody (IsStrandGrading)

universe u u' v v' w w'

variable {I : Type u} {J : Type u'} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {k : Type w} [CommRing k] {C : GeneralizedCartanMatrix J}
  {R : GeneralizedRootDatum C Y} {σ : J → I} (hσ : Function.Injective σ) {α : I → X}
  {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}
  (hroot : ∀ j, π (R.root j) = α (σ j)) (hco : ∀ j y, h (σ j) (π y) = R.coroot j y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

include hQ0 in
/-- The image of the idempotent of a divided power cuts out a summand. -/
theorem dividedIdempotent_image_idem {Γ : Type w'} [AddCommGroup Γ]
    {deg : Y → Canon.TwoKacMoody.Generator J → Γ} (hbal : Canon.TwoKacMoody.IsBalanced R deg)
    (s : SignedIndex J) (m : ℕ) (t : Γ) {y z : Y}
    (hy : y + (Canon.TwoKacMoody.quiver R deg).pathWeight (List.replicate m s) = z) :
    let Φ := colourDiagramMap hσ hroot hco hQ0 hQs deg
    let M : (Canon.TwoKacMoody.presentation R deg fun i j => Q (σ i) (σ j)).ShiftedPath y z :=
      ⟨List.replicate m s, hy, t⟩
    let E := cell (Φ.word M) (Φ.word M)
      (Φ.hom y (Canon.TwoKacMoody.dividedIdempotent k R deg (fun i j => Q (σ i) (σ j)) s m))
      (Φ.mem_cells y _ _ _ (Canon.GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _
        (Canon.TwoKacMoody.dividedIdempotent_mem hbal y s m)))
    E ≫ E = E := by
  intro Φ M E
  refine (cell_comp_cell _ _).trans (cell_eq_cell_iff.2 ?_)
  rw [← map_mul, ← map_sub]
  exact Φ.mem_ideal y _ _ _
    (Canon.TwoKacMoody.isIdempotent_dividedIdempotent hbal y s m fun j => hQ0 (σ j))

/-- The class of a divided power of the slice presentation goes to the class of the divided power
of `KacMoody.A`. -/
theorem k0Map_dividedSummand {Γ : Type w'} [AddCommGroup Γ]
    {deg : Y → Canon.TwoKacMoody.Generator J → Γ} {degB : Canon.QuiverHecke.Generator J → Γ}
    (hdeg : IsStrandGrading R deg degB) (s : SignedIndex J) (m : ℕ) (t : Γ) {y z : Y}
    (hy : y + (Canon.TwoKacMoody.quiver R deg).pathWeight (List.replicate m s) = z)
    (hw : π y + QuantumGroup.Udot.wtDiv α
      [((colourLetter σ (toLetter s)).1, (colourLetter σ (toLetter s)).2, m)] = π z) :
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).toPathMap.k0Map y z
        (TwoPresentation.K0.of (Canon.TwoKacMoody.dividedSummand (k := k)
          (Q := fun i j => Q (σ i) (σ j)) hdeg.balanced (fun j => hQ0 (σ j)) s m t hy)) =
      A.divClass k α h Q hQ0
        [((colourLetter σ (toLetter s)).1, (colourLetter σ (toLetter s)).2, m)] (π y) (π z) hw := by
  obtain ⟨h₁, h₂⟩ := dividedIdempotent_image_absorb hdeg hσ hroot hco hQ0 hQs y s m
  have he := dividedIdempotent_image_idem hσ hroot hco hQ0 hQs hdeg.balanced s m t hy
  exact ((colourDiagramMap hσ hroot hco hQ0 hQs deg).toPathMap_k0Map_summand
      ⟨List.replicate m s, hy, t⟩ _ _ _ he).trans
    ((classOfIdem_eq_divIdem_of_absorb Q (fun _ _ _ => Set.subset_union_left) hQ0 _
      List.map_replicate _ h₁ h₂ he).trans
      (A.divClass_eq_classOfIdem k α h Q hQ0 _ _ _ hw).symm)

/-- The class of a graded divided power of the slice presentation goes to the graded class of
the divided power of `KacMoody.A`. -/
theorem k0Map_dividedSummand_graded (D : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = D.cartan i j)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![D.pairing i i, D.pairing j j]
      (Q i j) (-(2 * D.pairing i j)))
    {deg : Y → Canon.TwoKacMoody.Generator J → ℤ} {degB : Canon.QuiverHecke.Generator J → ℤ}
    (hdeg : IsStrandGrading R deg degB)
    (hgen : ∀ y G, Gen.reg (invReg fun j => h (σ j)) G = π y →
      deg y (toGenerator (fun j => h (σ j)) G) = Gen.deg D h (invDeg D h) (colourGen σ h G))
    (hR : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg D h (invDeg D h)) n)
    (s : SignedIndex J) (m : ℕ) (t : ℤ)
    (ht : t = (D.d (σ s.index) : ℤ) * (m.choose 2 : ℤ)) {y z : Y}
    (hy : y + (Canon.TwoKacMoody.quiver R deg).pathWeight (List.replicate m s) = z)
    (hw : π y + QuantumGroup.Udot.wtDiv α
      [((colourLetter σ (toLetter s)).1, (colourLetter σ (toLetter s)).2, m)] = π z) :
    letI := PresentedBicategory.grading (Gen.deg D h (invDeg D h)) hR
    ((colourDiagramMap hσ hroot hco hQ0 hQs deg).toShiftedPathMap hR
        (colourDiagramMap_respectsDegree hσ hroot hco hQ0 hQs hgen)).k0Map y z
        (TwoPresentation.K0.of (Canon.TwoKacMoody.dividedSummand (k := k)
          (Q := fun i j => Q (σ i) (σ j)) hdeg.balanced (fun j => hQ0 (σ j)) s m t hy)) =
      A.gradedDivClass k α h Q D hα hQ0 hQ
        [((colourLetter σ (toLetter s)).1, (colourLetter σ (toLetter s)).2, m)] (π y) (π z) hw := by
  let _ := PresentedBicategory.grading (Gen.deg D h (invDeg D h)) hR
  obtain ⟨h₁, h₂⟩ := dividedIdempotent_image_absorb hdeg hσ hroot hco hQ0 hQs y s m
  have he := dividedIdempotent_image_idem hσ hroot hco hQ0 hQs hdeg.balanced s m t hy
  have hcol : (toLetter s).2 = s.index := by cases s <;> rfl
  have hF := colourDiagramMap_respectsDegree hσ hroot hco hQ0 hQs (deg := deg)
    (gdeg := Gen.deg D h (invDeg D h)) hgen
  exact ((colourDiagramMap hσ hroot hco hQ0 hQs deg).toShiftedPathMap_k0Map_summand _ hF
      ⟨List.replicate m s, hy, t⟩ _ _ _ he (mk_mem_grading_deg _ _ _
        (hF y _ _ _ _ (Canon.TwoKacMoody.dividedIdempotent_mem hdeg.balanced y s m)))).trans
    ((classOfShiftedIdem_eq_divIdem_of_absorb Q (fun _ _ _ => Set.subset_union_left) hQ0 D
      (invDeg D h) hα _ _ List.map_replicate _ h₁ h₂ t (by rw [hcol]; exact ht) he _).trans
      (A.gradedDivClass_eq_classOfShiftedIdem k α h Q D hα hQ0 hQ _ _ _ hw).symm)

end KacMoody.RouquierBridge
