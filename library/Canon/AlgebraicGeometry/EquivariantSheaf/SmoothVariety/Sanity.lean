/-
Tests for smooth and projective varieties with an action of the torus.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety
import Canon.AlgebraicGeometry.EquivariantSheaf.SmoothVariety.Witnesses.OppositeLines
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Charts
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.CuspidalCubic
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.AffineLineCover
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.SchemeDiagram
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Instances
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Action
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.ChartPoints

/-!
# Tests for smooth and projective varieties with an action of the torus

The varieties `Y_n` are examples, of dimension `n`.  The scheme glued from such a cover is smooth,
separated and quasi-compact, with the members of the cover as stable affine opens.  The schemes of
the projective varieties are all smooth projective schemes, and the charts are the preimages of the
standard charts of a projective space.  The cuspidal cubic, the line with two origins and covers
with wrong or missing intersections are no smooth varieties; affine lines are not projective, also
if they are covered by the complements of points.  The functions that cut out the charts need not be
homogeneous: on two projective lines with opposite weights they are not.
-/

noncomputable section

namespace FurtherTheory.EquivariantSheaf.SmoothVarietySanity

open AlgebraicGeometry CategoryTheory Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {P : Type} [Preorder P]

/-- The varieties `Y_n` of the source, with their action, are smooth and projective. -/
theorem isSmoothProjective_chartDiagram {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) :
    IsSmoothProjective (CautisKamnitzer.chartDiagram hn d w) :=
  inferInstance

/-- **The dimension of `Y_n` is `n`**, and it is irreducible. -/
theorem smoothOfRelativeDimension_chartDiagram {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) :
    ∃ _ : IsSmoothProjective (CautisKamnitzer.chartDiagram hn d w),
      IsIntegral (coverScheme (CautisKamnitzer.chartDiagram hn d w)) ∧
        SmoothOfRelativeDimension n (toSpecComplex (CautisKamnitzer.chartDiagram hn d w)) :=
  have h := CautisKamnitzer.geometry_of_pointsModel hn (chartPointsModel hn d w)
  ⟨inferInstance, h.2.1, h.1⟩

/-- **The schemes of the smooth projective varieties are the smooth projective schemes**, that is
the smooth closed subschemes of the projective spaces. -/
theorem exists_isSmoothProjective_iff {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) :
    (∃ (ι : Type) (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (_ : IsSmoothProjective X)
      (e : coverScheme X ≅ Y), e.hom ≫ p = toSpecComplex X) ↔
      Smooth p ∧ IsProjectiveOverComplex p :=
  FurtherNotions.EquivariantSheaf.exists_isSmoothProjective_iff p

/-- **The charts are the loci where a coordinate is not zero**, for a finite morphism to a
projective space. -/
theorem exists_isFinite {ι : Type} (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    [IsSmoothProjective X] {n : ℕ} (e : ι ≃ Fin (n + 1)) :
    ∃ f : coverScheme X ⟶ (complexProjectiveSpace n).left, IsFinite f ∧
      f ≫ (complexProjectiveSpace n).hom = toSpecComplex X ∧
      ∀ i, f ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X (e i)) = member X (chart i) :=
  FurtherNotions.EquivariantSheaf.exists_isFinite X e

/-- Products of smooth varieties are smooth varieties. -/
theorem isSmoothVariety_prod {Q : Type} [Preorder Q] (X : GradedRingDiagram P)
    (Y : GradedRingDiagram Q) [IsSmoothVariety X] [IsSmoothVariety Y] :
    IsSmoothVariety (X.prod Y) :=
  inferInstance

/-- The scheme glued from the members is smooth, separated and quasi-compact. -/
theorem smooth_isSeparated_compactSpace (X : GradedRingDiagram P) [IsSmoothVariety X] :
    Smooth (toSpecComplex X) ∧ IsSeparated (toSpecComplex X) ∧ CompactSpace (coverScheme X) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The members are affine opens that cover it, and they meet in their joins. -/
theorem isAffineOpen_iSup_inf (X : GradedRingDiagram P) [IsSmoothVariety X] :
    (∀ U, IsAffineOpen (member X U)) ∧ ⨆ U, member X U = ⊤ ∧
      ∀ U V W, IsLUB {U, V} W → member X U ⊓ member X V = member X W :=
  ⟨isAffineOpen_member X, iSup_member X, fun _ _ _ h => member_inf_member X h⟩

/-- The rings of the diagram are those of the functions on the members, with restriction. -/
theorem isIso_sectionsHom (X : GradedRingDiagram P) [IsSmoothVariety X] {U V : P} (h : U ≤ V) :
    IsIso (sectionsHom X U) ∧
      (coverScheme X).presheaf.map (homOfLE (member_anti X h)).op ≫ sectionsHom X V =
        sectionsHom X U ≫ CommRingCat.ofHom (X.res h).toRingHom :=
  ⟨inferInstance, map_sectionsHom X h⟩

open LaurentPolynomial CartesianMonoidalCategory in
/-- **The members are stable under the action**: an element `t` of the torus moves a point `x` of
`U` to a point of `U`, where a function `f` of weight `d` has the value `t ^ (-d) f x`. -/
theorem exists_lift_smulHom (X : GradedRingDiagram P) [IsSmoothVariety X] {A : Type} [CommRing A]
    [Algebra ℂ A] (t : ℂ[T;T⁻¹] →ₐ[ℂ] A) {U : P} (x : X.ring U →ₐ[ℂ] A) :
    ∃ y : X.ring U →ₐ[ℂ] A, lift (specOver t) (specOver x ≫ memberOver X U) ≫ smulHom X =
        specOver y ≫ memberOver X U ∧
      ∀ d, ∀ f ∈ X.piece U d, y f = t (T (-d)) * x f :=
  ⟨_, lift_specOver_smulHom t x, fun d f hf => by
    rw [AlgHom.comp_apply, actHom_of_mem_piece hf, Algebra.TensorProduct.productMap_apply_tmul]⟩

/-- Disjoint unions of affine lines are smooth varieties. -/
theorem isSmoothVariety_lines (ι : Type) [Finite ι] [hι : Nonempty ι] :
    IsSmoothVariety (lines ι) where
  finite := inferInstance
  nonempty := hι.map fun i => ⟨{i}, Finset.singleton_nonempty i⟩
  exists_isLUB := exists_isLUB_charts
  smooth := smooth_lines
  exists_function := exists_function_lines
  separated hU hV _ := separated_lines hU hV

/-- The line with two origins is not separated. -/
theorem not_isSmoothVariety_doubledLine : ¬IsSmoothVariety doubledLine := fun h => by
  have h1 : ∀ T : Finset (Fin 2), {0} ⊆ T → {1} ⊆ T → Finset.univ ⊆ T := by decide
  have hlub : IsLUB {(⟨{0}, by simp⟩ : {s : Finset (Fin 2) // s.Nonempty}), ⟨{1}, by simp⟩}
      ⟨Finset.univ, by simp⟩ := by
    refine ⟨?_, fun T hT => h1 _ (hT (Set.mem_insert _ _)) (hT (Set.mem_insert_of_mem _ rfl))⟩
    rintro _ (rfl | rfl) <;> exact Finset.subset_univ _
  have hle (S : {s : Finset (Fin 2) // s.Nonempty}) (hS : S.1 ≠ Finset.univ)
      (h : S ≤ ⟨Finset.univ, by simp⟩) : (doubledLine.res h).range ≤
      (toLaurentAlg (R := ℂ)).range.comap (doubledLineFunctions ⟨Finset.univ, by simp⟩).val := by
    rintro _ ⟨x, rfl⟩
    exact mem_doubledLineFunctions.1 x.2 hS
  have h2 := (h.separated (hlub.1 (Set.mem_insert _ _)) (hlub.1 (Set.mem_insert_of_mem _ rfl))
    hlub).ge.trans (sup_le (hle _ (by decide) _) (hle _ (by decide) _))
  obtain ⟨f, hf⟩ := h2 (x := ⟨LaurentPolynomial.T (-1),
    mem_doubledLineFunctions.2 fun h => absurd rfl h⟩) trivial
  refine not_isUnit_X (R := ℂ) (.of_mul_eq_one f (toLaurent_injective ?_))
  rw [map_mul, map_one, toLaurent_X, ← toLaurentAlg_apply]
  exact (congrArg _ hf).trans (LaurentPolynomial.T_add 1 (-1)).symm

/-- The cuspidal cubic is not smooth. -/
theorem not_isSmoothVariety_cuspidalCubic : ¬IsSmoothVariety cuspidalCubic := fun h =>
  not_formallySmooth_cuspRing (h.smooth PUnit.unit).formallySmooth

/-- A localisation inverts the function and kills only what a power of it kills. -/
theorem isUnit_and_exists_pow {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) {g : A} (h : letI := f.toRingHom.toAlgebra; IsLocalization.Away g B) :
    IsUnit (f g) ∧ ∀ x, f x = 0 → ∃ n : ℕ, g ^ n * x = 0 := by
  let _ := f.toRingHom.toAlgebra
  refine ⟨h.algebraMap_isUnit, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := B) g
    (show algebraMap A B x = algebraMap A B 0 from hx.trans (map_zero f).symm)
  exact ⟨n, hn.trans (mul_zero _)⟩

/-- The intersections of the members must be recorded: two affine lines, without the empty open in
which they meet, are not the cover of a smooth variety. -/
theorem not_isSmoothVariety_missingIntersection :
    ¬IsSmoothVariety (sheetCover ℂ[X]
      (fun U : {s : Finset (Fin 2) // s.card = 1} => {i | U.1 ⊆ {i}})
      fun _ _ h _ hi => Finset.Subset.trans h hi) := fun h => by
  have h1 : ∀ W : Finset (Fin 2), W.card = 1 → {0} ⊆ W → ¬{1} ⊆ W := by decide
  obtain ⟨W, hW, -⟩ := h.exists_isLUB ⟨{0}, rfl⟩ ⟨{1}, rfl⟩
  exact h1 W.1 W.2 (hW (Set.mem_insert _ _)) (hW (Set.mem_insert_of_mem _ rfl))

/-- Members must meet in their intersection. -/
theorem not_isSmoothVariety_wrongIntersection : ¬IsSmoothVariety wrongIntersection := fun h => by
  have hlub (A B : Finset (Fin 2)) : IsLUB {A, B} (A ∪ B) := isLUB_pair
  obtain ⟨g, hg⟩ := h.exists_function (Finset.empty_subset {(0 : Fin 2)})
  have h1 := (isUnit_and_exists_pow _ (hg le_rfl (Finset.empty_subset _) (hlub {0} ∅))).1
  obtain ⟨n, hn⟩ := (isUnit_and_exists_pow _ (hg (W := {1}) (Finset.empty_subset _)
    Finset.subset_union_right (hlub {0} {1}))).2 (fun i => if i.1 = 0 then 0 else 1)
    (funext fun i => if_pos (i.2 (by decide)))
  have h2 := congrFun hn ⟨1, fun h => absurd h (by decide)⟩
  have h3 := (h1.map (Pi.evalRingHom (fun _ => ℂ) ⟨1, fun h => absurd h (by decide)⟩)).ne_zero
  exact (mul_ne_zero (pow_ne_zero n h3) one_ne_zero) h2

/-- An infinite union of affine lines is excluded. -/
theorem not_isSmoothVariety_lines_nat : ¬IsSmoothVariety (lines ℕ) := fun h =>
  have := h.finite
  not_finite_iff_infinite.2 (Infinite.of_injective
    (fun n : ℕ => (⟨{n}, Finset.singleton_nonempty n⟩ : {s : Finset ℕ // s.Nonempty}))
    fun _ _ h => Finset.singleton_injective (congrArg Subtype.val h)) this

/-- So is the empty cover. -/
theorem not_isSmoothVariety_lines_empty : ¬IsSmoothVariety (lines Empty) := fun h =>
  h.nonempty.elim fun s => s.2.elim fun i _ => i.elim

/-- Affine lines are not projective. -/
theorem not_isSmoothProjective_lines (ι : Type) [hι : Nonempty ι] :
    ¬IsSmoothProjective (lines ι) := fun h => by
  classical
  obtain ⟨r, hr, -, hloc, hfin⟩ := h.exists_ratio
  obtain ⟨i⟩ := hι
  have h1 (j : ι) : r i j ∈ (⊥ : Subalgebra ℂ ((lines ι).ring (chart i))) := by
    by_cases hij : i = j
    · rw [← hij, hr]
      exact one_mem _
    · have h2 : chart i ≤ (⟨{i, j}, Finset.insert_nonempty i {j}⟩ : {s : Finset ι // s.Nonempty}) :=
        Finset.singleton_subset_iff.2 (Finset.mem_insert_self i {j})
      have h5 (k : {k : ι | {i, j} ⊆ ({k} : Finset ι)}) : i = j :=
        (Finset.mem_singleton.1 (k.2 (Finset.mem_insert_self i {j}))).trans
          (Finset.mem_singleton.1 (k.2 (by simp))).symm
      obtain ⟨n, hn⟩ := (isUnit_and_exists_pow _ (hloc i _ h2)).2 1
        (funext fun k => absurd (h5 k) hij)
      have h3 : r i j = 0 := by
        funext k
        have h4 := congrFun hn k
        rw [Finset.prod_pair hij, hr, one_mul, mul_one] at h4
        exact eq_zero_of_pow_eq_zero h4
      rw [h3]
      exact zero_mem _
  have h2 : Algebra.adjoin ℂ (Set.range (r i)) = ⊥ :=
    bot_unique (Algebra.adjoin_le (Set.range_subset_iff.2 h1))
  have h3 := hfin i
  rw [h2] at h3
  have h4 : Module.Finite ℂ (⊥ : Subalgebra ℂ ((lines ι).ring (chart i))) := Subalgebra.finite_bot
  have h5 := Module.Finite.trans (R := ℂ) (⊥ : Subalgebra ℂ ((lines ι).ring (chart i)))
    ((lines ι).ring (chart i))
  let e : (lines ι).ring (chart i) →ₗ[ℂ] ℂ[X] :=
    LinearMap.proj (φ := fun _ => ℂ[X]) ⟨i, Finset.Subset.refl _⟩
  exact Polynomial.not_finite (Module.Finite.of_surjective e fun f => ⟨fun _ => f, rfl⟩)

section AffineLine

open FurtherNotions.EquivariantSheaf

variable {ι : Type} (a : ι → ℂ)

/-- The affine line, covered by the complements of points, is a smooth variety. -/
theorem isSmoothVariety_affineLineCover [Finite ι] [hι : Nonempty ι] :
    IsSmoothVariety (affineLineCover a) where
  finite := inferInstance
  nonempty := hι.map fun i => chart i
  exists_isLUB := exists_isLUB_charts
  smooth S := smooth_regularFunctions (pointsPolynomial_ne_zero a S.1)
  exists_function := exists_function_affineLineCover a
  separated := separated_affineLineCover a

/-- It is not projective: among the ratios on the chart of the coordinate with the largest pole at
infinity none has a pole there. -/
theorem not_isSmoothProjective_affineLineCover :
    ¬IsSmoothProjective (affineLineCover a) := fun h => by
  classical
  obtain ⟨r, hr, hmul, -, hfin⟩ := h.exists_ratio
  have := finite_charts (affineLineCover a)
  obtain ⟨i₀, -⟩ := h.nonempty.some.2
  have : Nonempty ι := ⟨i₀⟩
  let v := RatFunc.inftyValuation ℂ
  have h1 (i j k : ι) : (r i j).1 * (r j k).1 = (r i k).1 :=
    congrArg Subtype.val (hmul i j k ⟨{i, j}, Finset.insert_nonempty i {j}⟩
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self i {j}))
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))))
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (r i₀ j).1
  refine not_finite_of_inftyValuation_le_one (s := Set.range (r i)) ?_ ?_ (hfin i)
  · exact (RatFunc.algebraMap_X (K := ℂ)) ▸ algebraMap_mem_regularFunctions _ X
  · rintro _ ⟨j, rfl⟩
    have h2 : v (r i₀ i).1 * v (r i j).1 = v (r i₀ j).1 := by rw [← map_mul, h1]
    have h3 : (r i₀ i).1 ≠ 0 := left_ne_zero_of_mul_eq_one ((h1 i₀ i i₀).trans
      (congrArg Subtype.val (hr i₀)))
    exact (mul_le_iff_le_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 h3))).1
      (h2.le.trans (hi j))

end AffineLine

section OppositeLines

/-- **Projective lines on which the torus acts with opposite weights** are a smooth projective
variety, with the same two charts on each line. -/
theorem isSmoothProjective_oppositeLines {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [Module.Finite ℂ R] {e : R} (he : IsIdempotentElem e) :
    IsSmoothProjective (oppositeLines he) where
  finite := inferInstance
  nonempty := ⟨chart 0⟩
  exists_isLUB := exists_isLUB_charts
  smooth := smooth_oppositeLines he
  exists_function := exists_function_oppositeLines he
  separated := separated_oppositeLines he
  exists_ratio := ⟨oppositeRatio he, oppositeRatio_self he, oppositeRatio_mul he,
    isLocalizationAway_prod_oppositeRatio he, finite_adjoin_oppositeRatio he⟩

/-- **The functions that cut out the charts need not be homogeneous**: on two projective lines with
opposite weights no homogeneous function on a chart cuts out the intersection with the other. -/
theorem exists_forall_mem_piece_not_isLocalizationAway :
    ∃ (X : GradedRingDiagram {s : Finset (Fin 2) // s.Nonempty}) (_ : IsSmoothProjective X),
      ∀ d, ∀ g ∈ X.piece (chart 0) d,
        letI := (X.res (U := chart 0) (V := ⟨Finset.univ, Finset.univ_nonempty⟩)
          (Finset.subset_univ _)).toRingHom.toAlgebra
        ¬IsLocalization.Away g (X.ring ⟨Finset.univ, Finset.univ_nonempty⟩) := by
  have he : IsIdempotentElem (Pi.single 0 1 : Fin 2 → ℂ) := funext fun i => by
    fin_cases i <;> simp
  have := smooth_pi (A := ℂ) (Fin 2)
  exact ⟨oppositeLines he, isSmoothProjective_oppositeLines he, fun d g hg =>
    not_isLocalizationAway_of_mem_piece he (by simp) (fun h => by simpa using congrFun h 1) hg _⟩

end OppositeLines

end FurtherTheory.EquivariantSheaf.SmoothVarietySanity

end
