import Canon.AlgebraicGeometry.AbelianVariety.DeRhamComplex

/-!
# The first Čech–de Rham cohomology of a family of opens

Restriction of functions and of one-forms is transitive, and the first Čech–de Rham cohomology of a
family in which one open contains all the others is that of this open.

## Main results

* `ComplementaryLemmas.DeRham.subsingleton_cechCohomologyOne`: the first Čech cohomology of the structure
  sheaf vanishes for a family with a largest member.
* `ComplementaryLemmas.DeRham.subsingleton_cohomologyOne`: so does the first Čech–de Rham cohomology if the
  largest member has no one-forms.
* `ComplementaryLemmas.DeRham.exists_globalOneForms_of_toCechCohomologyOne_eq_zero`: the kernel of the map
  from de Rham classes to classes of functions consists of the classes of global one-forms.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential

namespace ComplementaryLemmas.DeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] (X : Over (Spec (.of R)))

/-- Restriction of functions is transitive. -/
theorem restrictSections_comp {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V) (f : Γ(X.left, U)) :
    restrictSections X h' (restrictSections X h f) = restrictSections X (h'.trans h) f := by
  change ((X.left.presheaf.map (homOfLE h).op) ≫ (X.left.presheaf.map (homOfLE h').op)).hom f = _
  rw [← Functor.map_comp]; rfl

/-- Restriction of a function to its own domain changes nothing. -/
theorem restrictSections_self {U : X.left.Opens} (h : U ≤ U) (f : Γ(X.left, U)) :
    restrictSections X h f = f := by
  change (X.left.presheaf.map (𝟙 (Opposite.op U))).hom f = f
  rw [CategoryTheory.Functor.map_id]; rfl

/-- Restriction commutes with the differential of functions. -/
theorem restrictKaehler_D {U V : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U)) :
    restrictKaehler X h (D R _ f) = D R _ (restrictSections X h f) := by
  simp only [restrictKaehler, LinearMap.restrictScalars_apply, KaehlerDifferential.map_D]
  rfl

/-- Restriction of one-forms is semilinear for the restriction of functions. -/
theorem restrictKaehler_smul {U V : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U))
    (w : Ω[Γ(X.left, U)⁄R]) :
    restrictKaehler X h (f • w) = restrictSections X h f • restrictKaehler X h w := by
  simp only [restrictKaehler, LinearMap.restrictScalars_apply, map_smul]
  rfl

/-- Restriction of one-forms is transitive. -/
theorem restrictKaehler_comp {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V)
    (w : Ω[Γ(X.left, U)⁄R]) :
    restrictKaehler X h' (restrictKaehler X h w) = restrictKaehler X (h'.trans h) w := by
  have hw : w ∈ Submodule.span Γ(X.left, U) (Set.range (D R Γ(X.left, U))) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨f, rfl⟩ := hx; simp only [restrictKaehler_D, restrictSections_comp]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul f x _ hx => simp only [restrictKaehler_smul, restrictSections_comp, hx]

/-- Restriction of a one-form to its own domain changes nothing. -/
theorem restrictKaehler_self {U : X.left.Opens} (h : U ≤ U) (w : Ω[Γ(X.left, U)⁄R]) :
    restrictKaehler X h w = w := by
  have hw : w ∈ Submodule.span Γ(X.left, U) (Set.range (D R Γ(X.left, U))) := by
    rw [span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨f, rfl⟩ := hx; rw [restrictKaehler_D, restrictSections_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul f x _ hx => rw [restrictKaehler_smul, restrictSections_self, hx]

section Differentials

/-- Exact forms are closed. -/
theorem exteriorDerivative_D (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (a : S) :
    exteriorDerivative R S (D R S a) = 0 := by
  rw [← one_smul S (D R S a), exteriorDerivative_smul_D, Derivation.map_one_eq_zero, map_zero,
    zero_mul]

variable {ι : Type*} (U : ι → X.left.Opens)

/-- The Čech differentials of functions compose to zero. -/
theorem cechOne_cechZero (g : (i : ι) → Γ(X.left, U i)) : cechOne X U (cechZero X U g) = 0 := by
  funext i j k
  change restrictSections X _ (restrictSections X _ (g k) - restrictSections X _ (g j)) -
    restrictSections X _ (restrictSections X _ (g k) - restrictSections X _ (g i)) +
      restrictSections X _ (restrictSections X _ (g j) - restrictSections X _ (g i)) = 0
  simp only [map_sub, restrictSections_comp]
  abel

/-- The differentials of the Čech–de Rham complex compose to zero. -/
theorem differentialOne_differentialZero (g : (i : ι) → Γ(X.left, U i)) :
    differentialOne X U (differentialZero X U g) = 0 := by
  refine Prod.ext (funext fun i => exteriorDerivative_D R _ (g i))
    (Prod.ext (funext fun i => funext fun j => ?_) (cechOne_cechZero X U g))
  have h : restrictKaehler X (inf_le_right : U i ⊓ U j ≤ U j) (D R _ (g j)) -
      restrictKaehler X (inf_le_left : U i ⊓ U j ≤ U i) (D R _ (g i)) - D R _
        (restrictSections X (inf_le_right : U i ⊓ U j ≤ U j) (g j) -
          restrictSections X (inf_le_left : U i ⊓ U j ≤ U i) (g i)) = 0 := by
    rw [restrictKaehler_D, restrictKaehler_D, map_sub, sub_self]
  exact h

end Differentials

section Classes

variable {ι : Type*} (U : ι → X.left.Opens)

theorem CohomologyOne.mk_surjective : Function.Surjective (CohomologyOne.mk X U) :=
  Submodule.mkQ_surjective _

/-- The class of a cocycle vanishes if and only if the cocycle is the coboundary of functions. -/
theorem CohomologyOne.mk_eq_zero (c : LinearMap.ker (differentialOne X U)) :
    CohomologyOne.mk X U c = 0 ↔ ∃ g, differentialZero X U g = c.1 :=
  Submodule.Quotient.mk_eq_zero _

theorem CechCohomologyOne.mk_surjective : Function.Surjective (CechCohomologyOne.mk X U) :=
  Submodule.mkQ_surjective _

/-- The class of a cocycle of functions vanishes if and only if it is a coboundary. -/
theorem CechCohomologyOne.mk_eq_zero (c : LinearMap.ker (cechOne X U)) :
    CechCohomologyOne.mk X U c = 0 ↔ ∃ g, cechZero X U g = c.1 :=
  Submodule.Quotient.mk_eq_zero _

theorem toCechCohomologyOne_mk (c : LinearMap.ker (differentialOne X U)) :
    toCechCohomologyOne X U (CohomologyOne.mk X U c) =
      CechCohomologyOne.mk X U ⟨c.1.2, cechOne_eq_zero_of_mem_ker X U c.2⟩ := rfl

end Classes

section Cocycle

variable {X} {ι : Type*} {U : ι → X.left.Opens}

/-- The cocycle law of functions `f_ij` on the intersections. -/
theorem cocycle_functions {f : (i j : ι) → Γ(X.left, U i ⊓ U j)} (hf : cechOne X U f = 0)
    (i j k : ι) : restrictSections X (inf_le_inf_right _ inf_le_right) (f j k) -
      restrictSections X (inf_le_inf_right _ inf_le_left) (f i k) +
        restrictSections X inf_le_left (f i j) = (0 : Γ(X.left, U i ⊓ U j ⊓ U k)) :=
  congrFun (congrFun (congrFun hf i) j) k

/-- In a cocycle of the Čech–de Rham complex the one-forms are closed. -/
theorem cocycle_closed {c} (hc : c ∈ LinearMap.ker (differentialOne X U)) (i : ι) :
    exteriorDerivative R _ (c.1 i) = 0 :=
  congrFun (congrArg (fun t => t.1) (LinearMap.mem_ker.1 hc)) i

/-- In a cocycle of the Čech–de Rham complex the one-forms differ by the differentials of the
functions. -/
theorem cocycle_forms {c} (hc : c ∈ LinearMap.ker (differentialOne X U)) (i j : ι) :
    restrictKaehler X inf_le_right (c.1 j) - restrictKaehler X inf_le_left (c.1 i) =
      D R _ (c.2 i j) :=
  sub_eq_zero.1 (congrFun (congrFun (congrArg (fun t => t.2.1) (LinearMap.mem_ker.1 hc)) i) j)

variable (i₀ : ι) (h : ∀ i, U i ≤ U i₀)

include h in
/-- A cocycle of functions on a family with a largest member `U i₀` is the coboundary of its
functions `f_{i₀ i}`. -/
theorem cechZero_eq_of_cocycle {f : (i j : ι) → Γ(X.left, U i ⊓ U j)} (hf : cechOne X U f = 0) :
    cechZero X U (fun i => restrictSections X (le_inf (h i) le_rfl) (f i₀ i)) = f := by
  funext i j
  change restrictSections X _ (restrictSections X _ (f i₀ j)) -
    restrictSections X _ (restrictSections X _ (f i₀ i)) = f i j
  have := congrArg (restrictSections X (le_inf (le_inf (inf_le_left.trans (h i)) inf_le_left)
    inf_le_right : U i ⊓ U j ≤ U i₀ ⊓ U i ⊓ U j)) (cocycle_functions hf i₀ i j)
  simp only [map_add, map_sub, map_zero, restrictSections_comp, restrictSections_self] at this ⊢
  linear_combination -this

include h in
/-- If a family of opens has a largest member, its first Čech cohomology with values in the
structure sheaf vanishes. -/
theorem subsingleton_cechCohomologyOne : Subsingleton (CechCohomologyOne X U) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := CechCohomologyOne.mk_surjective X U c
  exact (CechCohomologyOne.mk_eq_zero X U _).2
    ⟨_, cechZero_eq_of_cocycle i₀ h (LinearMap.mem_ker.1 hf)⟩

include h in
/-- If a family of opens has a largest member, and this has no one-forms, its first Čech–de Rham
cohomology vanishes. -/
theorem subsingleton_cohomologyOne [Subsingleton Ω[Γ(X.left, U i₀)⁄R]] :
    Subsingleton (CohomologyOne X U) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := CohomologyOne.mk_surjective X U c
  refine (CohomologyOne.mk_eq_zero X U _).2
    ⟨fun i => restrictSections X (le_inf (h i) le_rfl) (c.2 i₀ i), Prod.ext (funext fun i => ?_)
      (cechZero_eq_of_cocycle i₀ h (cechOne_eq_zero_of_mem_ker X U hc))⟩
  change D R _ (restrictSections X _ (c.2 i₀ i)) = c.1 i
  rw [← restrictKaehler_D, ← cocycle_forms hc i₀ i, Subsingleton.elim (c.1 i₀) 0, map_zero,
    sub_zero, restrictKaehler_comp, restrictKaehler_self]

end Cocycle

section AffineOpens

variable {X}

/-- In a cocycle of the Čech–de Rham complex of the affine opens without functions, the one-forms
are the restrictions of one global one-form. -/
theorem mem_globalOneForms_of_cocycle {w : (U : X.left.affineOpens) → Ω[Γ(X.left, U.1)⁄R]}
    (hw : (w, 0) ∈ LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1)) :
    w ∈ globalOneForms X := fun U V h => by
  have := congrArg (restrictKaehler X (le_inf h le_rfl : V.1 ≤ U.1 ⊓ V.1)) (cocycle_forms hw U V)
  rw [map_sub, restrictKaehler_comp, restrictKaehler_comp, restrictKaehler_self] at this
  exact (sub_eq_zero.1 (this.trans (by
    change restrictKaehler X _ (D R _ 0) = 0
    rw [map_zero, map_zero]))).symm

/-- A de Rham class of the affine opens that vanishes in the cohomology of functions is that of a
closed global one-form. -/
theorem exists_globalOneForms_of_toCechCohomologyOne_eq_zero
    {x : CohomologyOne X fun U : X.left.affineOpens => U.1}
    (hx : toCechCohomologyOne X _ x = 0) : ∃ w : globalOneForms X,
      ∃ c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1),
        c.1 = (w.1, 0) ∧ CohomologyOne.mk X _ c = x := by
  obtain ⟨c, rfl⟩ := CohomologyOne.mk_surjective X _ x
  rw [toCechCohomologyOne_mk, CechCohomologyOne.mk_eq_zero] at hx
  obtain ⟨g, hg⟩ := hx
  let e : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1) :=
    ⟨differentialZero X _ g, differentialOne_differentialZero X _ g⟩
  have h : (c - e).1 = ((c - e).1.1, 0) := Prod.ext rfl (sub_eq_zero.2 hg.symm)
  refine ⟨⟨(c - e).1.1, mem_globalOneForms_of_cocycle (h ▸ (c - e).2)⟩, c - e, h, ?_⟩
  rw [map_sub, (CohomologyOne.mk_eq_zero X _ e).2 ⟨g, rfl⟩, sub_zero]

end AffineOpens

end ComplementaryLemmas.DeRham
