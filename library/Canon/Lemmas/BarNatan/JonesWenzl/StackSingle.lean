/-
The product of a complex with a single tangle, as the image of the complex under stacking with it.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackEntries
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.SummandCorrespondence

/-!
# Products with a single tangle

The tensor product of a complex bounded above with a complex that has one summand in degree `0`
is the complex obtained by applying `BarNatan.stackTop`, respectively `BarNatan.stackBot`, to
every summand and every entry.

## Main results

* `BarNatan.nonempty_stackComplex_oneSummand_top`, `BarNatan.nonempty_stackComplex_oneSummand_bot`.
* `BarNatan.nonempty_stackComplex_diagramComplex_top`,
  `BarNatan.nonempty_stackComplex_diagramComplex_bot`: the same for the complex of a smoothing.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ}

attribute [local instance] additive_mapMat

/-- A complex of one summand has no differential between summands. -/
theorem summandD_oneSummand {k : ℕ} (r : ℤ) (X : ShiftedDotted R k)
    (x x' : ComplexSummand (oneSummand sh r X)) :
    summandD (oneSummand sh r X) x x' = 0 :=
  rfl

/-- A complex of one summand has one summand. -/
theorem eq_of_complexSummand_oneSummand {k : ℕ} {r : ℤ} {X : ShiftedDotted R k}
    (x x' : ComplexSummand (oneSummand sh r X)) : x = x' := by
  obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := x
  obtain ⟨⟨q, hq⟩, ⟨v⟩⟩ := x'
  obtain rfl : p = r := u
  obtain rfl : q = p := v
  rfl

/-- The entry of the identity at the summand of a complex of one summand is the identity. -/
theorem summandId_oneSummand {k : ℕ} (r : ℤ) (X : ShiftedDotted R k)
    (x x' : ComplexSummand (oneSummand sh r X)) :
    summandId (oneSummand sh r X) x x' = 𝟙 X := by
  obtain rfl := eq_of_complexSummand_oneSummand x x'
  exact dif_pos rfl

/-- **A single tangle on top**: the product is the complex with that tangle stacked on every
summand. -/
theorem nonempty_stackComplex_oneSummand_top (hc : StepsByOne sh) (X₀ : ShiftedDotted R (b + c))
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh)
    (hX : boundedAbove (oneSummand sh 0 X₀)) (hK : boundedAbove K) :
    Nonempty (stackComplex hc (oneSummand sh 0 X₀) K hX hK ≅
      ((stackTop a X₀).mapMat_.mapHomologicalComplex sh).obj K) := by
  classical
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, (K.X p).ι // t.1 = r})
    (O := fun r t => stackObj X₀ ((K.X t.1.1).X t.1.2))
    (fun r z => ⟨⟨((lowerSummand z.1).1 : ℤ), (lowerSummand z.1).2⟩, by
      have h0 : ((upperSummand z.1).1 : ℤ) = 0 := (upperSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((lowerSummand z.1).1 : ℤ) = r
      omega⟩)
    (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r z w h => ?_) (fun r z w h => ?_) (fun r z => stackSummandIso z.1)
    (fun r w => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => stackMap (𝟙 X₀) (K.d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · refine Subtype.ext (summands_ext (eq_of_complexSummand_oneSummand _ _) ?_)
    have h' := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h'
    exact Sigma.ext (Subtype.ext h1) h2
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    by_cases hp : IsZero (K.X p)
    · exact (stackTop a X₀).map_isZero (Mat_.isZero_summand hp w)
    by_cases h0 : IsZero ((oneSummand sh 0 X₀).X 0)
    · exact (stackBot c ((K.X p).X w)).map_isZero
        ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero 0 X₀ h0))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨0, h0⟩, ⟨rfl⟩⟩ ⟨⟨p, hp⟩, w⟩,
      (Fin.sum_univ_two _).trans (zero_add p)⟩)
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    exact absurd rfl (ht w)
  · refine (stackComplex_d_apply z w).trans (congrArg ((stackSummandIso z.1).hom ≫ ·) ?_)
    have h0 : ((((upperSummand z.1).1 : ℤ)).negOnePow : ℤ) = 1 :=
      (congrArg (fun q : ℤ => (q.negOnePow : ℤ)) (upperSummand z.1).2.down).trans
        (congrArg Units.val Int.negOnePow_zero)
    rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_left, zero_add,
      h0, one_smul]
    rfl
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **A single tangle below**: the product is the complex with every summand stacked on that
tangle. -/
theorem nonempty_stackComplex_oneSummand_bot (hc : StepsByOne sh) (Y₀ : ShiftedDotted R (a + b))
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh) (hK : boundedAbove K)
    (hY : boundedAbove (oneSummand sh 0 Y₀)) :
    Nonempty (stackComplex hc K (oneSummand sh 0 Y₀) hK hY ≅
      ((stackBot c Y₀).mapMat_.mapHomologicalComplex sh).obj K) := by
  classical
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, (K.X p).ι // t.1 = r})
    (O := fun r t => stackObj ((K.X t.1.1).X t.1.2) Y₀)
    (fun r z => ⟨⟨((upperSummand z.1).1 : ℤ), (upperSummand z.1).2⟩, by
      have h0 : ((lowerSummand z.1).1 : ℤ) = 0 := (lowerSummand z.1).2.down
      have := upperSummand_add_lowerSummand z
      change ((upperSummand z.1).1 : ℤ) = r
      omega⟩)
    (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r z w h => ?_) (fun r z w h => ?_) (fun r z => stackSummandIso z.1)
    (fun r w => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => stackMap (K.d t.1.1 t'.1.1 t.1.2 t'.1.2) (𝟙 Y₀))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · refine Subtype.ext (summands_ext ?_ (eq_of_complexSummand_oneSummand _ _))
    obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
    exact Sigma.ext (Subtype.ext h1) h2
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    by_cases hp : IsZero (K.X p)
    · exact (stackBot c Y₀).map_isZero (Mat_.isZero_summand hp w)
    by_cases h0 : IsZero ((oneSummand sh 0 Y₀).X 0)
    · exact (stackTop a ((K.X p).X w)).map_isZero
        ((IsZero.iff_id_eq_zero _).2 (id_eq_zero_of_isZero 0 Y₀ h0))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, w⟩ ⟨⟨0, h0⟩, ⟨rfl⟩⟩,
      (Fin.sum_univ_two _).trans (add_zero p)⟩)
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    exact absurd rfl (ht w)
  · refine (stackComplex_d_apply z w).trans (congrArg ((stackSummandIso z.1).hom ≫ ·) ?_)
    rw [stackEntry, summandD_oneSummand, summandId_oneSummand, stackMap_zero_right, smul_zero,
      add_zero]
    rfl
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The complex of a smoothing on top** of a complex acts on its summands by stacking. -/
theorem nonempty_stackComplex_diagramComplex_top (hc : StepsByOne sh) (O : Smoothing (b + c))
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh)
    (hO : boundedAbove (diagramComplex R sh O)) (hK : boundedAbove K) :
    Nonempty (stackComplex hc (diagramComplex R sh O) K hO hK ≅
      ((stackTop a (ShiftedDotted.of R O 0)).mapMat_.mapHomologicalComplex sh).obj K) :=
  (nonempty_stackComplex_oneSummand_top hc _ K (boundedAbove_oneSummand 0 _) hK).map
    ((stackComplexMapIso hc hO hK _ hK (diagramIsoOneSummand O) (Iso.refl K)).trans ·)

/-- **The complex of a smoothing below** a complex acts on its summands by stacking. -/
theorem nonempty_stackComplex_diagramComplex_bot (hc : StepsByOne sh) (O : Smoothing (a + b))
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh) (hK : boundedAbove K)
    (hO : boundedAbove (diagramComplex R sh O)) :
    Nonempty (stackComplex hc K (diagramComplex R sh O) hK hO ≅
      ((stackBot c (ShiftedDotted.of R O 0)).mapMat_.mapHomologicalComplex sh).obj K) :=
  (nonempty_stackComplex_oneSummand_bot hc _ K hK (boundedAbove_oneSummand 0 _)).map
    ((stackComplexMapIso hc hK hO hK _ (Iso.refl K) (diagramIsoOneSummand O)).trans ·)

end BarNatan

end
