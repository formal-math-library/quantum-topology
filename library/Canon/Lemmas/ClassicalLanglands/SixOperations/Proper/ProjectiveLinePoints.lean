import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Rational points of the projective line

A section of the projective line over a field is a closed point, determined by its image, and its
complement is an affine line: shears of the coordinates move a coordinate point to it.

## Main results

* `AlgebraicGeometry.projectiveLine.eq_of_apply_eq`
* `AlgebraicGeometry.projectiveLine.exists_affineLine_compl_point`
-/

open CategoryTheory HomogeneousLocalization MvPolynomial HomogeneousIdeal

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.projectiveLine

section Shear

variable {A : Type u} [CommRing A] (c : A) (i : Fin 2)

/-- The coordinate change fixing `X i` and adding `c * X i` to the other coordinate. -/
def shear : grading 1 A →+*ᵍ grading 1 A where
  __ := (aeval (R := A) fun j : Fin 2 => if j = i then X i else X j + C c * X i).toRingHom
  map_mem {n p} hp := by
    have := IsHomogeneous.aeval hp (fun j : Fin 2 => if j = i then X i else X j + C c * X i)
      (n := 1) fun j => by
        by_cases h : j = i
        · simpa [h] using isHomogeneous_X A i
        · simpa [h] using (isHomogeneous_X A j).add (isHomogeneous_C_mul_X c i)
    simpa using this

theorem shear_C (a : A) : shear c i (C a) = C a :=
  aeval_C _ a

theorem shear_X_self : shear c i (X i) = X i :=
  (aeval_X _ _).trans (if_pos rfl)

theorem shear_X_succ : shear c i (X (i + 1)) = X (i + 1) + C c * X i :=
  (aeval_X _ _).trans (if_neg (by fin_cases i <;> simp))

theorem shear_neg_comp : (shear (-c) i).comp (shear c i) = GradedRingHom.id (grading 1 A) := by
  refine DFunLike.ext _ _ fun p => ?_
  refine RingHom.congr_fun (f := (shear (-c) i).toRingHom.comp (shear c i).toRingHom)
    (g := RingHom.id _) (MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_) p
  · simp [shear_C]
  · obtain rfl | rfl : j = i ∨ j = i + 1 := by fin_cases i <;> fin_cases j <;> simp
    · simp [shear_X_self]
    · simp [shear_X_succ, shear_C, shear_X_self, map_add, map_mul]

theorem irrelevant_le_map_shear :
    irrelevant (grading 1 A) ≤ (irrelevant (grading 1 A)).map (shear c i) := by
  have h : (shear c i).comp (shear (-c) i) = GradedRingHom.id _ := by
    simpa using shear_neg_comp (-c) i
  refine (irrelevant_le _).2 fun n hn x hx => ?_
  have hy : shear (-c) i x ∈ irrelevant (grading 1 A) :=
    mem_irrelevant_of_mem _ hn ((shear (-c) i).map_mem hx)
  have := Ideal.mem_map_of_mem (shear c i).toRingHom hy
  rwa [show (shear c i).toRingHom (shear (-c) i x) = x from GradedRingHom.congr_fun h x] at this

/-- The automorphism of the projective line given by a shear. -/
def shearMap : (projectiveLine A).left ⟶ (projectiveLine A).left :=
  Proj.map (shear c i) (irrelevant_le_map_shear c i)

theorem shearMap_comp : shearMap c i ≫ shearMap (-c) i = 𝟙 _ := by
  have key : ∀ (f : grading 1 A →+*ᵍ grading 1 A) (hf), f = GradedRingHom.id _ →
      Proj.map f hf = 𝟙 _ := by
    rintro _ _ rfl
    exact Proj.map_id
  refine (Proj.map_comp (shear (-c) i) (shear c i) _ _).symm.trans (key _ _ ?_)
  simpa using shear_neg_comp (-c) i

instance : IsIso (shearMap c i) :=
  ⟨shearMap (-c) i, shearMap_comp c i, by simpa using shearMap_comp (-c) i⟩

@[reassoc]
theorem shearMap_hom : shearMap c i ≫ (projectiveLine A).hom = (projectiveLine A).hom := by
  refine (Proj.mapAffineOpenCover (shear c i) (irrelevant_le_map_shear c i)).openCover.hom_ext _ _
    fun s => ?_
  obtain ⟨n, t, ht⟩ := s
  change Proj.awayι (grading 1 A) (shear c i t) ((shear c i).map_mem ht) n.pos ≫
      Proj.map (shear c i) (irrelevant_le_map_shear c i) ≫ Proj.toSpecZero (grading 1 A) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (grading 1 A 0))) =
    Proj.awayι (grading 1 A) (shear c i t) ((shear c i).map_mem ht) n.pos ≫
      Proj.toSpecZero (grading 1 A) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (grading 1 A 0)))
  rw [Proj.awayι_comp_map_assoc _ _ n.pos _ ht, Proj.awayι_toSpecZero_assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  refine HomogeneousLocalization.val_injective _ ?_
  change Localization.mk (shear c i (algebraMap A _ a)) ⟨shear c i 1, _⟩ =
    Localization.mk (algebraMap A _ a) ⟨1, _⟩
  simp [MvPolynomial.algebraMap_eq, shear_C]

end Shear

/-- A chart is the open where its coordinate does not vanish. -/
theorem opensRange_chart {A : Type u} [CommRing A] (m : Fin 2) :
    (chart A m).opensRange = Proj.basicOpen (grading 1 A) (X m) := by
  change (Spec.map (chartEquiv A m).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X m) (coordinate_mem 1 A m) one_pos).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

section Field

variable (k : Type u) [Field k]

/-- A section of the projective line in a chart is evaluation at a scalar. -/
theorem exists_eq_eval (a : Spec (.of k) ⟶ (projectiveLine k).left)
    (ha : a ≫ (projectiveLine k).hom = 𝟙 _) {i : Fin 2}
    (hi : a default ∈ (chart k i).opensRange) :
    ∃ c : k, a = Spec.map (CommRingCat.ofHom (eval fun _ : Fin 1 => c)) ≫ chart k i := by
  have hsub : Set.range a ⊆ Set.range (chart k i) := by
    rintro _ ⟨p, rfl⟩
    exact Subsingleton.elim default p ▸ hi
  let l := IsOpenImmersion.lift (chart k i) a hsub
  obtain ⟨φ, hφ⟩ := Spec.map_surjective l
  refine ⟨φ.hom (X 0), ?_⟩
  rw [← IsOpenImmersion.lift_fac (chart k i) a hsub]
  congr 1
  rw [show IsOpenImmersion.lift (chart k i) a hsub = Spec.map φ from hφ.symm]
  congr 1
  have hl : l ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) = 𝟙 _ := by
    rw [← chart_hom, ← Category.assoc, IsOpenImmersion.lift_fac, ha]
  rw [← hφ, ← Spec.map_comp] at hl
  have hC := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.map_injective (hl.trans (Spec.map_id _).symm)))
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_)
  · simpa using hC r
  · simp [Subsingleton.elim j 0]

/-- The kernel of evaluation at `c` is the only prime containing `X - c`. -/
theorem X_sub_C_mem_iff (c : k) (p : PrimeSpectrum (MvPolynomial (Fin 1) k)) :
    X 0 - C c ∈ p.asIdeal ↔ p.asIdeal = RingHom.ker (eval fun _ : Fin 1 => c) := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hker : ∀ r, r - C (eval (fun _ : Fin 1 => c) r) ∈ p.asIdeal := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add r s hr hs => simpa [map_add, add_sub_add_comm] using add_mem hr hs
    | mul_X r j hr =>
      rw [Subsingleton.elim j 0, map_mul, eval_X, map_mul]
      convert add_mem (p.asIdeal.mul_mem_right (X 0) hr)
        (p.asIdeal.mul_mem_left (C (eval (fun _ : Fin 1 => c) r)) h) using 1
      ring
  refine le_antisymm (fun q hq => ?_) fun q hq => ?_
  · by_contra hq₀
    have hu : IsUnit (C (eval (fun _ : Fin 1 => c) q) : MvPolynomial (Fin 1) k) :=
      (isUnit_iff_ne_zero.2 hq₀).map C
    exact p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using sub_mem hq (hker q)) hu)
  · have := hker q
    rwa [RingHom.mem_ker.1 hq, map_zero, sub_zero] at this

/-- The image of the point under a rational evaluation is the kernel. -/
theorem asIdeal_map_default (φ : MvPolynomial (Fin 1) k →+* k) :
    (Spec.map (CommRingCat.ofHom φ) default).asIdeal = RingHom.ker φ := by
  generalize (default : Spec (.of k)) = q
  change q.asIdeal.comap φ = _
  rw [q.asIdeal.eq_bot_or_top.resolve_right q.isPrime.ne_top, ← RingHom.ker_eq_comap_bot]

/-- Sections of the projective line over a field are determined by their images. -/
theorem eq_of_apply_eq {a b : Spec (.of k) ⟶ (projectiveLine k).left}
    (ha : a ≫ (projectiveLine k).hom = 𝟙 _) (hb : b ≫ (projectiveLine k).hom = 𝟙 _)
    (h : a default = b default) : a = b := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_opensRange_chart k).ge (Set.mem_univ (a default)))
  obtain ⟨c, rfl⟩ := exists_eq_eval k a ha hi
  obtain ⟨d, rfl⟩ := exists_eq_eval k b hb (i := i) (h ▸ hi)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  have hp := congrArg PrimeSpectrum.asIdeal ((chart k i).isOpenEmbedding.injective h)
  have hc : X 0 - C c ∈ RingHom.ker (eval fun _ : Fin 1 => d) := by
    rw [show RingHom.ker (eval fun _ : Fin 1 => d) = RingHom.ker (eval fun _ : Fin 1 => c) from ?_]
    · simp
    · simpa only [asIdeal_map_default] using hp.symm
  have hd : d = c := by simpa [sub_eq_zero] using hc
  rw [hd]

/-- The complement of a section of the projective line over a field is an affine line. -/
theorem exists_affineLine_compl_point (a : Spec (.of k) ⟶ (projectiveLine k).left)
    (ha : a ≫ (projectiveLine k).hom = 𝟙 _) :
    ∃ j : Spec (.of (MvPolynomial (Fin 1) k)) ⟶ (projectiveLine k).left, IsOpenImmersion j ∧
      j ≫ (projectiveLine k).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) ∧
      ∀ z, z ∈ Set.range j ↔ z ≠ a default := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_opensRange_chart k).ge (Set.mem_univ (a default)))
  obtain ⟨c, rfl⟩ := exists_eq_eval k a ha hi
  let L : MvPolynomial (Fin 2) k := X (i + 1) - C c * X i
  have hL : L ∈ grading 1 k 1 :=
    sub_mem (coordinate_mem 1 k _) (isHomogeneous_C_mul_X c i)
  have hσ : shear c i L = X (i + 1) := by
    simp [L, map_sub, map_mul, shear_X_succ, shear_C, shear_X_self]
  let j := chart k (i + 1) ≫ shearMap c i
  refine ⟨j, inferInstanceAs (IsOpenImmersion (_ ≫ _)),
    by rw [Category.assoc, shearMap_hom, chart_hom], fun z => ?_⟩
  -- the range is the open where `L` does not vanish
  have hz : z ∈ Set.range j ↔ z ∈ Proj.basicOpen (grading 1 k) L := by
    obtain ⟨w, rfl⟩ := (shearMap c i).homeomorph.surjective z
    change _ ↔ w ∈ Proj.basicOpen (grading 1 k) (shear c i L)
    rw [hσ, ← opensRange_chart]
    refine ⟨fun ⟨v, hv⟩ => ⟨v, (shearMap c i).homeomorph.injective hv⟩, ?_⟩
    rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  -- in the chart around the point it is where `X - c` does not vanish
  have hpre : ∀ v, chart k i v ∈ Proj.basicOpen (grading 1 k) L ↔
      X 0 - C c ∉ v.asIdeal := fun v => by
    change (Spec.map (chartEquiv k i).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 k) (X i) (coordinate_mem 1 k i) one_pos) v ∈
        Proj.basicOpen (grading 1 k) L ↔ _
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage]
    rw [Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k i) one_pos hL one_pos]
    have e : Away.isLocalizationElem (coordinate_mem 1 k i) hL =
        chartEquiv k i (X 0 - C c) := by
      refine HomogeneousLocalization.val_injective _ ?_
      rw [map_sub]
      simp [chartEquiv, chartHom, L, Away.isLocalizationElem, val_coordinateFraction,
        Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, sub_mul]
      exact .inl (Localization.mk_one_eq_algebraMap _).symm
    change (chartEquiv k i).symm (Away.isLocalizationElem (coordinate_mem 1 k i) hL) ∉ v.asIdeal ↔
      _
    rw [e, RingEquiv.symm_apply_apply]
  rw [hz]
  refine ⟨fun h e => ?_, fun hne => ?_⟩
  · subst e
    rw [Scheme.Hom.comp_apply, hpre] at h
    exact h (by rw [asIdeal_map_default]; simp)
  · by_contra h
    have hzi : z ∈ (chart k i).opensRange := by
      obtain ⟨w, rfl⟩ := (shearMap c i).homeomorph.surjective z
      have h' : w ∉ Proj.basicOpen (grading 1 k) (X (i + 1)) := by
        rw [← hσ]
        exact h
      rw [opensRange_chart]
      change w ∈ Proj.basicOpen (grading 1 k) (shear c i (X i))
      rw [shear_X_self]
      obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.1
        ((iSup_opensRange_chart k).ge (Set.mem_univ w))
      rw [opensRange_chart] at hm
      obtain rfl | rfl : m = i ∨ m = i + 1 := by fin_cases i <;> fin_cases m <;> simp
      · exact hm
      · exact absurd hm h'
    obtain ⟨v, rfl⟩ := hzi
    rw [hpre, not_not] at h
    replace h := (X_sub_C_mem_iff k c v).1 h
    refine hne (congrArg (chart k i) (PrimeSpectrum.ext ?_))
    exact h.trans (asIdeal_map_default k _).symm

end Field

end AlgebraicGeometry.projectiveLine
