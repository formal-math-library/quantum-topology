import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineOverlap
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The affine line as the complement of a section of the projective line

Over every scheme `S` the projective line is smooth of relative dimension one with geometrically
irreducible fibres.  The section at infinity is a closed subscheme, isomorphic to `S`, and its
complement is the affine line over `S`, which is dense in every fibre.  This is the standard
example of an elementary fibration in the sense of Artin.

## Main definitions

* `ComplementaryLemmas.lineOver S`: the projective line over a scheme `S`.
* `ComplementaryLemmas.lineOver.affine`: the open immersion of the affine line.
* `ComplementaryLemmas.lineOver.infinity`: the section at infinity.

## Main results

* `ComplementaryLemmas.lineOver.isCompl_range`: the section at infinity is the complement of the affine
  line.
* `ComplementaryLemmas.lineOver.preimage_subset_closure`: the affine line is dense in every fibre.
* `ComplementaryLemmas.isEmpty_of_universallyClosed`: a complete curve has no such complement.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace ComplementaryLemmas

/-- A space covered by two irreducible open sets that meet is irreducible. -/
theorem irreducibleSpace_of_isOpen_union {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUi : IsIrreducible U) (hVi : IsIrreducible V)
    (hUV : (U ∩ V).Nonempty) (h : U ∪ V = Set.univ) : IrreducibleSpace X := by
  have hi : IsIrreducible (U ∩ V) :=
    ⟨hUV, hUi.isPreirreducible.open_subset (hU.inter hV) Set.inter_subset_left⟩
  have hc : closure (U ∩ V) = Set.univ := by
    refine Set.eq_univ_of_univ_subset (h ▸ Set.union_subset ?_ ?_)
    · exact subset_closure_inter_of_isPreirreducible_of_isOpen hUi.isPreirreducible hV hUV
    · rw [Set.inter_comm]
      exact subset_closure_inter_of_isPreirreducible_of_isOpen hVi.isPreirreducible hU
        (Set.inter_comm U V ▸ hUV)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hc]
  exact isIrreducible_iff_closure.2 hi

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The projective line over a ring has geometrically irreducible fibres. -/
instance geometricallyIrreducible_projectiveLine (A : Type u) [CommRing A] :
    GeometricallyIrreducible (projectiveLine A).hom := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun K _ _ => ?_⟩
  let s := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let c := Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A)))
  let q := pullback.fst (projectiveLine A).hom s
  have hc (i : Fin 2) : IsIrreducible (q ⁻¹' Set.range (projectiveLine.chart A i)) := by
    let φ : pullback c s ⟶ pullback (projectiveLine A).hom s :=
      pullback.map _ _ _ _ (projectiveLine.chart A i) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (projectiveLine.chart_hom A i).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : IrreducibleSpace ↥(pullback c s) :=
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A
        (MvPolynomial (Fin 1) A) K (MvPolynomial (Fin 1) K))).isoPullback.hom.homeomorph
          |>.irreducibleSpace_iff.1 inferInstance
    have hφ : Set.range φ = q ⁻¹' Set.range (projectiveLine.chart A i) := by
      rw [Scheme.Pullback.range_map]
      simp [q]
    rw [← hφ, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ φ.continuous.continuousOn
  let e : Spec (.of K) ⟶ Spec (.of (MvPolynomial (Fin 1) A)) :=
    Spec.map (CommRingCat.ofHom (aeval (R := A) fun _ : Fin 1 => (1 : K)).toRingHom)
  have he : (e ≫ projectiveLine.chart A 0) ≫ (projectiveLine A).hom = 𝟙 _ ≫ s := by
    rw [Category.assoc, projectiveLine.chart_hom, Category.id_comp]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (aeval (R := A) fun _ : Fin 1 => (1 : K)).comp_algebraMap)
  let t : Spec (.of K) ⟶ pullback (projectiveLine A).hom s :=
    pullback.lift (e ≫ projectiveLine.chart A 0) (𝟙 _) he
  let x : PrimeSpectrum K := default
  have ht : q (t x) = projectiveLine.chart A 0 (e x) :=
    congrArg (fun f : Spec (.of K) ⟶ _ => f x) (pullback.lift_fst _ _ he)
  have h1 : projectiveLine.chart A 0 (e x) ∈ (projectiveLine.chart A 1).opensRange := by
    rw [projectiveLine.chart_mem_opensRange_iff (zero_add 1).symm]
    change aeval (R := A) (fun _ : Fin 1 => (1 : K)) (X 0) ∉ x.asIdeal
    rw [aeval_X, ← Ideal.ne_top_iff_one]
    exact x.isPrime.ne_top
  have hcover : q ⁻¹' Set.range (projectiveLine.chart A 0) ∪
      q ⁻¹' Set.range (projectiveLine.chart A 1) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((projectiveLine.iSup_opensRange_chart A).ge (Set.mem_univ (q x)))
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  exact irreducibleSpace_of_isOpen_union
    ((projectiveLine.chart A 0).opensRange.isOpen.preimage q.continuous)
    ((projectiveLine.chart A 1).opensRange.isOpen.preimage q.continuous) (hc 0) (hc 1)
    ⟨t x, ⟨_, ht.symm⟩, by rw [Set.mem_preimage, ht]; exact h1⟩ hcover

/-- The projective line over a scheme `S`. -/
def lineOver (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) (ULift.{u} ℤ))))

namespace lineOver

variable (S : Scheme.{u})

/-- The projection of the projective line to its base. -/
def hom : lineOver S ⟶ S :=
  pullback.fst _ _

/-- The projection to the projective line over the integers. -/
def toLine : lineOver S ⟶ (projectiveLine (ULift.{u} ℤ)).left :=
  pullback.snd _ _

theorem isPullback : IsPullback (hom S) (toLine S) (terminal.from S)
    (terminal.from (projectiveLine (ULift.{u} ℤ)).left) :=
  IsPullback.of_hasPullback _ _

theorem terminal_from_line : terminal.from (projectiveLine (ULift.{u} ℤ)).left =
    (projectiveLine (ULift.{u} ℤ)).hom ≫ terminal.from (Spec (.of (ULift.{u} ℤ))) :=
  Subsingleton.elim _ _

instance isIso_terminal_from : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
  isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _

instance smoothOfRelativeDimension_hom : SmoothOfRelativeDimension 1 (hom S) := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : SmoothOfRelativeDimension 1 (terminal.from (projectiveLine (ULift.{u} ℤ)).left) := by
    rw [terminal_from_line, MorphismProperty.cancel_right_of_respectsIso
      (P := @SmoothOfRelativeDimension.{u} 1)]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} 1)
    (isPullback S).flip this

instance smooth_hom : Smooth (hom S) :=
  SmoothOfRelativeDimension.smooth 1 _

instance geometricallyIrreducible_hom : GeometricallyIrreducible (hom S) := by
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : GeometricallyIrreducible (terminal.from (projectiveLine (ULift.{u} ℤ)).left) := by
    rw [terminal_from_line, MorphismProperty.cancel_right_of_respectsIso
      (P := @GeometricallyIrreducible)]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) (isPullback S).flip this

instance isProper_hom : IsProper (hom S) := by
  have : IsProper (terminal.from (projectiveLine (ULift.{u} ℤ)).left) := by
    rw [terminal_from_line, MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback S).flip this

/-- The projective line is projective over its base. -/
theorem exists_isClosedImmersion :
    ∃ (n : ℕ) (ι : lineOver S ⟶ pullback (terminal.from S)
      (terminal.from (Proj (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))),
      IsClosedImmersion ι ∧ ι ≫ pullback.fst _ _ = hom S :=
  ⟨1, 𝟙 _, inferInstanceAs (IsClosedImmersion (𝟙 (pullback _ _))), Category.id_comp _⟩

/-- The affine line over the integers as a chart of the projective line. -/
def intChart : Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))) ⟶
    Proj (homogeneousSubmodule (Fin (1 + 1)) (ULift.{u} ℤ)) :=
  Spec.map (CommRingCat.ofHom
    (renameEquiv (ULift.{u} ℤ) (Equiv.ofUnique (Fin 1) PUnit.{u + 1})).toRingHom) ≫
      projectiveLine.chart _ 0

theorem isIso_ofHom_renameEquiv : IsIso (CommRingCat.ofHom
    (renameEquiv (ULift.{u} ℤ) (Equiv.ofUnique (Fin 1) PUnit.{u + 1})).toRingHom) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (renameEquiv _ _).bijective

instance isOpenImmersion_intChart : IsOpenImmersion intChart.{u} := by
  have := isIso_ofHom_renameEquiv.{u}
  exact inferInstanceAs (IsOpenImmersion (_ ≫ projectiveLine.chart _ 0))

/-- The affine line as an open subscheme of the projective line. -/
def affine : 𝔸(PUnit.{u + 1}; S) ⟶ lineOver S :=
  pullback.map _ _ _ _ (𝟙 S) intChart (𝟙 _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

instance isOpenImmersion_affine : IsOpenImmersion (affine S) :=
  Scheme.pullback_map_isOpenImmersion _ _ _ _ (𝟙 S) intChart (𝟙 _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

@[reassoc]
theorem affine_hom : affine S ≫ hom S = 𝔸(PUnit.{u + 1}; S) ↘ S :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem range_intChart :
    Set.range intChart.{u} = Set.range (projectiveLine.chart (ULift.{u} ℤ) 0) := by
  have := isIso_ofHom_renameEquiv.{u}
  exact congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom
      (renameEquiv (ULift.{u} ℤ) (Equiv.ofUnique (Fin 1) PUnit.{u + 1})).toRingHom))
        (projectiveLine.chart _ 0))

theorem range_affine :
    Set.range (affine S) = toLine S ⁻¹' Set.range (projectiveLine.chart (ULift.{u} ℤ) 0) := by
  refine (Scheme.Pullback.range_map _ _ _ _ (𝟙 S) intChart (𝟙 _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)).trans ?_
  rw [range_intChart]
  simp
  rfl

/-- The point at infinity of the projective line over the integers. -/
def intInfinity : ⊤_ Scheme.{u} ⟶ (projectiveLine (ULift.{u} ℤ)).left :=
  inv (terminal.from (Spec (.of (ULift.{u} ℤ)))) ≫ Spec.map (CommRingCat.ofHom
    (aeval (R := ULift.{u} ℤ) fun _ : Fin 1 => (0 : ULift.{u} ℤ)).toRingHom) ≫
      projectiveLine.chart _ 1

/-- The section at infinity of the projective line. -/
def infinity : S ⟶ lineOver S :=
  pullback.lift (𝟙 S) (terminal.from S ≫ intInfinity) (Subsingleton.elim _ _)

@[reassoc]
theorem infinity_hom : infinity S ≫ hom S = 𝟙 S :=
  pullback.lift_fst _ _ _

theorem isPullback_infinity :
    IsPullback (infinity S) (terminal.from S) (toLine S) intInfinity :=
  IsPullback.of_right (h₁₂ := hom S) (v₁₃ := terminal.from S) (h₂₂ := terminal.from _)
    (by
      rw [infinity_hom, Subsingleton.elim (intInfinity ≫ terminal.from _) (𝟙 _)]
      exact IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩)
    (pullback.lift_snd _ _ _) (isPullback S)

/-- The point at infinity is the complement of the affine line. -/
theorem range_intInfinity :
    Set.range intInfinity.{u} = (Set.range (projectiveLine.chart (ULift.{u} ℤ) 0))ᶜ := by
  let R := ULift.{u} ℤ
  let e : MvPolynomial (Fin 1) R →+* R := (aeval (R := R) fun _ : Fin 1 => (0 : R)).toRingHom
  have he : Function.Surjective e := fun r => ⟨C r, by simp [e]⟩
  have hr : Set.range (Spec.map (CommRingCat.ofHom e)) =
      {v | (X 0 : MvPolynomial (Fin 1) R) ∈ v.asIdeal} := by
    refine (range_comap_of_surjective _ e he).trans (Set.ext fun v => ?_)
    refine ⟨fun h => h (show e (X 0) = 0 by simp [e]), fun h p hp => ?_⟩
    have hv : Ideal.span (X '' (Set.univ : Set (Fin 1))) ≤ v.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rwa [Subsingleton.elim i 0]
    refine hv (mem_ideal_span_X_image.2 fun m hm => ?_)
    by_contra! h0
    have hm0 : m = 0 := Finsupp.ext fun i => h0 i (Set.mem_univ i)
    rw [hm0, mem_support_iff, ← constantCoeff_eq] at hm
    refine hm (Eq.trans ?_ (RingHom.mem_ker.1 hp))
    simp [e]
  have hs : Set.range intInfinity.{u} =
      projectiveLine.chart R 1 '' Set.range (Spec.map (CommRingCat.ofHom e)) := by
    have h1 : Function.Surjective (inv (terminal.from (Spec (.of (ULift.{u} ℤ))))) :=
      Scheme.Hom.surjective _
    rw [← Set.range_comp, ← h1.range_comp]
    rfl
  rw [hs, hr]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ h
    exact (projectiveLine.chart_mem_opensRange_iff (i := 1) (j := 0) rfl v).1 h hv
  · intro hx
    obtain ⟨i, v, rfl⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((projectiveLine.iSup_opensRange_chart R).ge (Set.mem_univ x))
    fin_cases i
    · exact absurd ⟨v, rfl⟩ hx
    · refine ⟨v, ?_, rfl⟩
      by_contra h
      exact hx ((projectiveLine.chart_mem_opensRange_iff (i := 1) (j := 0) rfl v).2 h)

/-- The section at infinity is the complement of the affine line. -/
theorem isCompl_range : IsCompl (Set.range (infinity S)) (Set.range (affine S)) := by
  have h : Set.range (infinity S) = toLine S ⁻¹' Set.range intInfinity.{u} := by
    rw [← Scheme.Pullback.range_fst, ← (isPullback_infinity S).isoPullback_hom_fst]
    exact (Scheme.Hom.surjective (isPullback_infinity S).isoPullback.hom).range_comp _
  rw [h, range_affine, range_intInfinity, Set.preimage_compl]
  exact isCompl_compl.symm

instance isClosedImmersion_infinity : IsClosedImmersion (infinity S) :=
  have : IsClosedImmersion (infinity S ≫ hom S) := by
    rw [infinity_hom]
    infer_instance
  .of_comp _ (hom S)

/-- The affine line is dense in every fibre of the projective line. -/
theorem preimage_subset_closure (s : S) :
    hom S ⁻¹' {s} ⊆ closure (Set.range (affine S) ∩ hom S ⁻¹' {s}) := by
  rw [Set.inter_comm]
  refine subset_closure_inter_of_isPreirreducible_of_isOpen
    ((hom S).isIrreducible_preimage (hom S).isOpenMap isIrreducible_singleton).isPreirreducible
    (affine S).opensRange.isOpen ?_
  obtain ⟨x, hx⟩ := (𝔸(PUnit.{u + 1}; S) ↘ S).surjective s
  rw [← affine_hom, Scheme.Hom.comp_apply] at hx
  exact ⟨_, hx, x, rfl⟩

end lineOver

/-- If the complement of a subscheme that meets every fibre is dense in the fibres, then it is not
universally closed over a nonempty base. So a complete curve is no elementary fibration. -/
theorem isEmpty_of_universallyClosed {U Y Z S : Scheme.{u}} (j : U ⟶ Y) (i : Z ⟶ Y) (h : Y ⟶ S)
    [IsOpenImmersion j] [IsSeparated h] [UniversallyClosed (j ≫ h)]
    [Surjective (i ≫ h)] (hd : ∀ s : S, h ⁻¹' {s} ⊆ closure (Set.range j ∩ h ⁻¹' {s}))
    (hij : Disjoint (Set.range i) (Set.range j)) : IsEmpty S := by
  have : UniversallyClosed j := .of_comp_of_isSeparated j h
  refine ⟨fun s => ?_⟩
  obtain ⟨z, hz⟩ := (i ≫ h).surjective s
  have hc : IsClosed (Set.range j) := j.isClosedMap.isClosed_range
  exact hij.ne_of_mem ⟨z, rfl⟩ (closure_minimal Set.inter_subset_left hc (hd s hz)) rfl

end ComplementaryLemmas
