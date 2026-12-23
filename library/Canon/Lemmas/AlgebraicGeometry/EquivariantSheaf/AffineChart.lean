/-
The affine line as a diagram with one chart.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The affine line as a diagram with one chart

The line covered by itself, with coordinate of weight one, and the weights of the functions on its
product with a diagram that has none in negative weights.

## Main results

* `GradedRingDiagram.AffineChart.nontrivial_affineLine_prod_piece`
-/

open CategoryTheory Limits TensorProduct LaurentPolynomial LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.AffineChart

open ProjectiveLine

/-- The affine line covered by itself, the coordinate of weight one. -/
abbrev affineLine : GradedRingDiagram {s : Finset (Fin 1) // s.Nonempty} :=
  coneDiagram (fun _ => AddSubmonoid.nonneg ℤ) monotone_const

/-- The functions on a point have weight zero. -/
theorem eq_zero_of_mem_piece_point {d : ℤ} (hd : d ≠ 0) {r : ℂ}
    (hr : r ∈ point.piece PUnit.unit d) : r = 0 :=
  pointScalar_eq_zero (A := ⟨PUnit.unit, 0⟩) (B := ⟨PUnit.unit, d⟩) (Ne.symm hd)
    ⟨r, by rw [sub_zero]; exact hr, fun h => absurd le_rfl h⟩

/-- A product with a diagram that has nothing in negative weights has nothing there either, if
the other factor has neither. -/
theorem prod_piece_eq_zero {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram Q} {U : P × Q}
    (hX : ∀ d < 0, ∀ f ∈ X.piece U.1 d, f = 0) (hY : ∀ d < 0, ∀ f ∈ Y.piece U.2 d, f = 0)
    {d : ℤ} (hd : d < 0) {f : (X.prod Y).ring U} (hf : f ∈ (X.prod Y).piece U d) : f = 0 := by
  have key : ∀ g, (prodCoaction X Y U g).coeff d = 0 := fun g => by
    induction g using prod_induction with
    | hadd s t hs ht => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hs, ht,
        add_zero]
    | htmul i j a ha b hb =>
      rw [prodCoaction_tmul ha hb, coeff_C_mul_T]
      split_ifs with h
      · rcases lt_or_ge i 0 with hi | hi
        · rw [hX i hi a ha, zero_tmul]
        · rw [hY j (by omega) b hb, tmul_zero]
      · rfl
  have h := congrArg (fun p => p.coeff d) ((mem_piece _).1 hf)
  simp only [coeff_C_mul_T, if_true] at h
  exact h.symm.trans (key f)

/-- Over a point with weight zero the functions on the line are one line in each non-negative
weight. -/
theorem nontrivial_affineLine_prod_piece {Q : Type} [Preorder Q] {Z : GradedRingDiagram Q}
    (φ : Map affineLine Z) (S : {s : Finset (Fin 1) // s.Nonempty})
    (hZ : ∀ d < 0, ∀ f ∈ Z.piece (φ.base S) d, f = 0) (d : ℤ) :
    Nontrivial ((affineLine.prod Z).piece (S, φ.base S) d) ↔ 0 ≤ d := by
  refine ⟨fun h => ?_, fun hd => ?_⟩
  · by_contra hd
    obtain ⟨⟨f, hf⟩, hne⟩ : ∃ f : (affineLine.prod Z).piece (S, φ.base S) d, f ≠ 0 :=
      @exists_ne _ h 0
    exact hne (Subtype.ext (prod_piece_eq_zero (U := (S, φ.base S))
      (fun e he g hg => eq_zero_of_notMem (M := AddSubmonoid.nonneg ℤ)
        (fun h => absurd (AddSubmonoid.mem_nonneg.1 h) (by omega)) hg)
      hZ (lt_of_not_ge hd) hf))
  · let m : affineLine.ring S := AddMonoidAlgebra.single ⟨d, AddSubmonoid.mem_nonneg.2 hd⟩ (1 : ℂ)
    refine ⟨⟨(Map.fst affineLine Z).app (S, φ.base S) m, Map.app_mem_piece _
      ((mem_piece _).2 (coneCoaction_single _ _ _))⟩, 0, fun h => ?_⟩
    have h' := congrArg ((Map.lift (Map.id affineLine) φ).app S) (congrArg Subtype.val h)
    have h1 : ((Map.lift (Map.id affineLine) φ).app S) (m ⊗ₜ[ℂ] (1 : Z.ring (φ.base S))) = m :=
      (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans
        (by rw [map_one, mul_one]; rfl)
    exact one_ne_zero (α := ℂ) (AddMonoidAlgebra.single_eq_zero.1
      ((h1.symm.trans h').trans (map_zero _)))

/-- A module in degree zero has cohomology only there. -/
theorem isZero_homology_single {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules)
    {n : ℤ} (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact DerivedCategory.isZero_of_isGE _ 0 n hn
  · exact DerivedCategory.isZero_of_isLE _ 0 n hn

end AlgebraicGeometry.GradedRingDiagram.AffineChart

end
