/-
The laws of the complex of Deligne's weight filtration.
-/
import Canon.Lemmas.DeligneWeight.SheafForm.TotalSections

/-!
# The complex of Deligne's weight filtration

The cochains of a smooth hypercovering form a complex with the subcomplexes `W_m`, and the cochains
of `X` map to it.

## Main results

* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.coboundary_coboundary`: the coboundary squares to
  zero.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.coboundary_mem_weightSubcomplex`: `W_m` is a
  subcomplex.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.coboundary_pullback`: the pull-back of the
  cochains of `X` is a map of complexes.
-/

open CategoryTheory Opposite FurtherNotions FurtherNotions.DeligneWeight TopCat.Presheaf

noncomputable section

namespace ComparisonTheorems.DeligneWeight.SmoothHypercovering

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X)

/-- The parts of one degree of a coboundary. -/
theorem toTotal_coboundary (r : ℕ) (n : ℤ) (v : S.Cochain) :
    toTotal S r n (S.coboundary v) = (derivedLevels S r).total.d (toTotal S r (n - 1) v) := by
  rw [total_d_toTotal, sub_add_cancel]

/-- The coboundary squares to zero. -/
theorem coboundary_coboundary (v : S.Cochain) : S.coboundary (S.coboundary v) = 0 := by
  funext p b q
  refine toTotal_eq_zero_iff.1 ?_ p p.lt_succ_self b q rfl
  rw [toTotal_coboundary, toTotal_coboundary]
  exact FilteredComplex.d_d _ _

variable {S} in
/-- The coboundary keeps the subcomplexes `W_m`. -/
theorem coboundary_mem_weightSubcomplex {v : S.Cochain} {m : ℤ} (hv : v ∈ S.weightSubcomplex m) :
    S.coboundary v ∈ S.weightSubcomplex m := by
  refine mem_weightSubcomplex_iff.2 fun p b q => ?_
  refine toTotal_mem_iff (r := p + 1) (n := p + b + q).1 ?_ p p.lt_succ_self b q rfl
  rw [toTotal_coboundary]
  have h : toTotal S (p + 1) (p + b + q - 1) v ∈ (derivedLevels S (p + 1)).total.weight _ m :=
    toTotal_mem_iff.2 fun p _ b q _ => mem_weightSubcomplex_iff.1 hv p b q
  simpa only [sub_add_cancel] using FilteredComplex.d_mem _ h

/-- The pull-back to the level `p` of the sections of Godement's resolution of `ℚ` on `X`. -/
def levelSection (p i : ℕ) :
    (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤) →ₗ[ℚ]
      ∀ q, (S.directImage p q).obj (op ⊤) :=
  LinearMap.single ℚ _ i ∘ₗ
    ((godementPullback (S.augmentation p) (constantPresheaf _) (i + 1)).app (op ⊤)).hom

variable (i : ℕ) (s : (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤))

/-- The pull-back in the degree of the section. -/
theorem levelSection_self (p : ℕ) : S.levelSection p i s i =
    (godementPullback (S.augmentation p) (constantPresheaf _) (i + 1)).app (op ⊤) s :=
  Pi.single_eq_same (M := fun q => (S.directImage p q).obj (op ⊤)) i _

/-- The pull-back in the other degrees. -/
theorem levelSection_of_ne (p : ℕ) {q : ℕ} (h : q ≠ i) : S.levelSection p i s q = 0 :=
  Pi.single_eq_of_ne (M := fun q => (S.directImage p q).obj (op ⊤)) h _

/-- The cochains of `X` on the level `0`. -/
theorem pullback_level_zero :
    S.pullback i s 0 = (toDerivedSections (derivedImageCoboundary_comp (Arrow.mk (S.inclusion 0)))
      canonicalSteps).f (S.levelSection 0 i s) := by
  funext b q
  rcases b with _ | b
  · exact (Pi.apply_single (fun q => ((toDiscontinuous (S.directImage 0 q)).app (op ⊤)).hom)
      (fun q => map_zero _) i _ q).symm
  · rfl

/-- The pull-back to a level commutes with the coboundaries. -/
theorem sectionsCoboundary_levelSection (p : ℕ) :
    sectionsCoboundary (S.directImageCoboundary p) (S.levelSection p i s) =
      S.levelSection p (i + 1)
        ((godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s) := by
  funext q
  rcases q with _ | q
  · exact (S.levelSection_of_ne _ _ _ i.succ_ne_zero.symm).symm
  · change ((S.directImageCoboundary p q).app (op ⊤)).hom (S.levelSection p i s q) = _
    rcases eq_or_ne q i with rfl | h
    · rw [levelSection_self, levelSection_self]
      have h := godementCoboundary_comp_godementPullback (S.augmentation p) (constantPresheaf _)
        (q + 1)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⊤)) s).symm
    · rw [levelSection_of_ne _ _ _ _ h, map_zero, levelSection_of_ne _ _ _ _ (by omega)]

/-- The pull-backs to the levels are compatible with the faces. -/
theorem directImageFace_levelSection (p q : ℕ) (j : Fin (p + 2)) :
    (S.directImageFace p j q).app (op ⊤) (S.levelSection p i s q) =
      S.levelSection (p + 1) i s q := by
  rcases eq_or_ne q i with rfl | h
  · rw [levelSection_self, levelSection_self]
    exact (godementPullback_comp_apply (S.openFace p j) (S.augmentation p) (constantPresheaf _)
      (q + 1) ⊤ s).symm
  · rw [levelSection_of_ne _ _ _ _ h, levelSection_of_ne _ _ _ _ h]
    exact map_zero ((S.directImageFace p j q).app (op ⊤)).hom

/-- The two faces of the cochains of `X` agree. -/
theorem pullSection_pullback (b q : ℕ) (j : Fin 2) :
    pullSection (S.directImageFace 0 j) (b + 1) q (S.pullback i s 0 b q) =
      (toDerivedSections (derivedImageCoboundary_comp (Arrow.mk (S.inclusion 1)))
        canonicalSteps).f (S.levelSection 1 i s) b q := by
  rw [pullback_level_zero]
  rcases b with _ | b
  · have h := godementCoboundary_comp_resolutionPullback (S.directImageFace 0 j) 0 q
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⊤)) _).trans ?_
    exact congrArg ((toDiscontinuous (S.directImage 1 q)).app (op ⊤)).hom
      (S.directImageFace_levelSection i s 0 q j)
  · exact map_zero _

/-- The cochains of `X` map to those of the hypercovering by a map of complexes. -/
theorem coboundary_pullback :
    S.coboundary (S.pullback i s) = S.pullback (i + 1)
      ((godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s) := by
  funext p
  rcases p with _ | _ | p
  · refine (add_zero _).trans ?_
    change DerivedSections.coboundary (S.directImageCoboundary 0) (S.pullback i s 0) = _
    rw [pullback_level_zero, pullback_level_zero, ← sectionsCoboundary_levelSection]
    exact ((toDerivedSections (derivedImageCoboundary_comp (Arrow.mk (S.inclusion 0)))
      canonicalSteps).f_d _).symm
  · refine (congrArg₂ (· + ·) (map_zero (DerivedSections.coboundary (S.directImageCoboundary 1)))
      ?_).trans (add_zero (0 : DerivedSections (S.directImage 1)))
    funext b q
    have h (c : (godement (S.directImage 1 q) (b + 1)).obj (op ⊤)) :
        ∑ j : Fin 2, (-1 : ℚ) ^ (j : ℕ) • c = 0 := by
      simp [Fin.sum_univ_two]
    refine (faceCoboundary_apply S (S.pullback i s 0) b q).trans ?_
    refine (congrArg ((-1 : ℚ) ^ (b + q) • ·) ((Finset.sum_congr rfl fun (j : Fin 2) _ =>
      congrArg ((-1 : ℚ) ^ (j : ℕ) • ·) (S.pullSection_pullback i s b q j)).trans (h _))).trans ?_
    exact smul_zero _
  · exact (congrArg₂ (· + ·) (map_zero (DerivedSections.coboundary (S.directImageCoboundary _)))
      (map_zero (S.faceCoboundary _))).trans (add_zero (0 : DerivedSections (S.directImage _)))

end ComparisonTheorems.DeligneWeight.SmoothHypercovering

end
