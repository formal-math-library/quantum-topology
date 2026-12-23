import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Stages
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Koszul
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# The homology of sections with support

A right adjoint of the inclusion of the modules with support in the common zeros of functions does
not change the base change to their Koszul algebra. So for a regular sequence of `m` functions on an
algebra with homology in degree zero alone, the sections with support of the algebra have homology
in degree `-m` alone.

## Main results

* `ComplementaryLemmas.LocalCohomology.exists_counit`: couniversal maps.
* `ComplementaryLemmas.LocalCohomology.homologyVanishes_baseChange_iff`: base change to the Koszul algebra.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityFoundations DerivedGeometry
open CommDGAlgCat FurtherNotions.PerfectModules
open SatakeTheory (StableHomotopy)

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

/-- A right adjoint of the inclusion of a full subcategory gives couniversal maps from its
objects. -/
theorem exists_counit {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}
    {G : C ⟶ InfinityCat.fullSubcomplex C P}
    (hG : InfinityCat.IsLeftAdjoint (InfinityCat.fullSubcomplex C P).ι G) (x : C _⦋0⦌) :
    ∃ ε : (hoObj (G.app _ x).1 : hoFunctor.obj C) ⟶ hoObj x, ∀ A ∈ P,
      Function.Bijective fun g : (hoObj A : hoFunctor.obj C) ⟶ hoObj (G.app _ x).1 => g ≫ ε := by
  have := quasicategory_fullSubcomplex P
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction
    (C := ⟨InfinityCat.fullSubcomplex C P, inferInstance⟩) (D := ⟨C, inferInstance⟩)
    (F := ObjectProperty.homMk (InfinityCat.fullSubcomplex C P).ι) (G := ObjectProperty.homMk G) hG
  let a := adj.homotopyCategoryAdjunction
  refine ⟨a.counit.app (hoObj x), fun A hA => ?_⟩
  let A' : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌ :=
    ⟨A, (vertex_mem_fullSubcomplex_iff _).2 hA⟩
  refine (Function.Bijective.of_comp_iff _ (bijective_map_ι_fullSubcomplex A' (G.app _ x))).1 ?_
  refine (iff_of_eq (congrArg Function.Bijective (funext fun g => ?_))).1
    (a.homEquiv (hoObj A') (hoObj x)).symm.bijective
  exact a.homEquiv_counit _ _ _

/-- The base change of the algebra is the new algebra. -/
theorem baseChange_unit {k : Type*} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B) :
    (SemifreeModule.unit A).baseChange φ = SemifreeModule.unit B := by
  simp only [SemifreeModule.baseChange, SemifreeModule.free]
  congr 1
  exact funext fun _ => Finsupp.mapRange_zero

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The homology of a module is the maps out of the shifts of the algebra. -/
theorem homologyVanishes_iff_subsingleton (M : SemifreeModule R.1.obj) (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔
      Subsingleton (hoModule (R := R) ((SemifreeModule.unit R.1.obj).shift n) ⟶ hoModule M) := by
  refine ⟨fun h => subsingleton_of_forall_eq (moduleClass 0) fun a => ?_, fun h x hx => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge a
    obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
    refine homMk_chainMapEdge_eq_iff.2 ((SemifreeModule.homClass_eq_iff_unitShift f 0
      PUnit.unit).2 ?_)
    rw [DGModule.zero_apply, sub_zero]
    exact h (DGModule.map_mem_cycles f (SemifreeModule.gen_mem_cycles_unitShift _))
  · obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift hx
    have h := (SemifreeModule.homClass_eq_iff_unitShift f 0 PUnit.unit).1
      (homMk_chainMapEdge_eq_iff.1 (h.elim (moduleClass (R := R) f) (moduleClass 0)))
    rw [DGModule.zero_apply, sub_zero] at h
    exact Eq.mpr (congrArg (· ∈ _) (hf PUnit.unit).symm) h

variable {m : ℕ} (f : Fin m → zeroCycles R.1)

/-- **The homology of the base change to the Koszul algebra** is the maps out of modules with
support. -/
theorem exists_homologyVanishes_baseChange_iff (n : ℤ) : ∃ D : SemifreeModule R.1.obj,
    (∀ i, D.toDGModule.IsTorsionAt (f i).1) ∧ ∀ M : SemifreeModule R.1.obj,
      (M.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes n ↔
        Subsingleton (hoModule D ⟶ hoModule M) := by
  obtain ⟨D, η, hD, hη⟩ := exists_isUniversalArrowTo f
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_moduleCategory R)
    (hD := isStableCategory_moduleCategory (koszulSemifree f))
    (preservesSmallColimits_baseChange (R := R) (S := koszulSemifree f) (koszulIncl f))
  obtain ⟨D', hD'⟩ : ∃ D', hoModule D' = (hoModule D)⟦n⟧ := exists_hoObj_moduleObject_eq (R := R) _
  refine ⟨D', fun i => (isAcyclic_baseChange_openPointIncl_iff (f i) D').1
    ((isZero_hoBaseChange_iff (S := openSemifree (f i)) (openPointIncl (f i)) D').1 ?_),
    fun M => ?_⟩
  · obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
      (hC := isStableCategory_moduleCategory R)
      (hD := isStableCategory_moduleCategory (openSemifree (f i)))
      (preservesSmallColimits_baseChange (R := R) (S := openSemifree (f i)) (openPointIncl (f i)))
    have h := (isZero_hoBaseChange_iff (S := openSemifree (f i)) (openPointIncl (f i)) D).2
      ((isAcyclic_baseChange_openPointIncl_iff (f i) D).2 (hD i))
    rw [hD']
    exact (Functor.map_isZero (shiftFunctor _ n) h).of_iso
      (((hoBaseChange (S := openSemifree (f i)) (openPointIncl (f i))).commShiftIso n).app _)
  · obtain ⟨i⟩ := StableHomotopy.nonempty_shift_iso
      (isStableCategory_moduleCategory (koszulSemifree f))
      (isShift_shift (R := koszulSemifree f) (SemifreeModule.unit (koszulAlgebra f).obj) n)
    have h : (hoBaseChange (S := koszulSemifree f) (koszulIncl f)).obj (hoModule M) =
        hoModule (M.baseChange (koszulIncl f).hom) :=
      congrArg hoObj (moduleCategoryBaseChange_moduleObject (S := koszulSemifree f) _ M)
    rw [homologyVanishes_iff_subsingleton (R := koszulSemifree f), ← h, hD']
    exact ((Equiv.ofBijective _ (hη.shift n (hoModule M))).trans
      i.homFromEquiv).symm.subsingleton_congr

variable {P : Set ((moduleCategory R) _⦋0⦌)}
  (hP : ∀ M, moduleObject R M ∈ P ↔ ∀ i, M.toDGModule.IsTorsionAt (f i).1)
  {G : moduleCategory R ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P}
  (hG : InfinityCat.IsLeftAdjoint (InfinityCat.fullSubcomplex (moduleCategory R) P).ι G)
  {M N : SemifreeModule R.1.obj}

include hP hG

/-- **Direct images from the complement have no sections with support.** -/
theorem isZeroVertex_sections_restriction {φ : R.1 ⟶ S.1}
    (hφ : Ideal.span (Set.range fun i => toZeroHomology S.1 (zeroCyclesMap φ (f i))) = ⊤)
    {H : moduleCategory S ⟶ moduleCategory R} (hH : IsRestrictionOfScalars φ H)
    (x : (moduleCategory S) _⦋0⦌) :
    IsZeroVertex (moduleCategory R) (G.app _ (H.app _ x)).1 := by
  have := quasicategory_moduleCategory R
  obtain ⟨ε, hε⟩ := exists_counit hG (H.app _ x)
  obtain ⟨a⟩ := nonempty_adjunction_restriction hH
  have hA := (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (H.app _ x)).2
  obtain ⟨A, e⟩ := exists_eq_moduleObject (G.app _ (H.app _ x)).1
  have hz : IsZeroVertex (moduleCategory S)
      ((moduleCategoryBaseChange φ).app _ (G.app _ (H.app _ x)).1) := by
    rw [e, hP] at hA
    rw [e]
    exact (isZeroVertex_baseChange_iff φ A).2 ((forall_isAcyclic_baseChange_iff f A).2 hA S φ hφ)
  have hz := (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_moduleCategory S)).1 hz
  have h₁ := (a.homEquiv (hoObj (G.app _ (H.app _ x)).1) (hoObj x)).symm.subsingleton_congr.2
    ⟨hz.eq_of_src⟩
  have h₂ := (Equiv.ofBijective _ (hε _ hA)).subsingleton_congr.2 h₁
  exact (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_moduleCategory R)).2
    ((IsZero.iff_id_eq_zero (C := StableHomotopy (isStableCategory_moduleCategory R)) _).2
      (h₂.elim _ _))

/-- **Sections with support have the same base change to the Koszul algebra.** -/
theorem homologyVanishes_baseChange_iff (hN : (G.app _ (moduleObject R M)).1 = moduleObject R N)
    (n : ℤ) : (N.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes n ↔
      (M.baseChange (koszulIncl f).hom).toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  obtain ⟨D, hD, h⟩ := exists_homologyVanishes_baseChange_iff f n
  have hε := exists_counit hG (moduleObject R M)
  rw [hN] at hε
  obtain ⟨ε, hε⟩ := hε
  rw [h, h]
  exact (Equiv.ofBijective _ (hε (moduleObject R D) ((hP D).2 hD))).subsingleton_congr

/-- **Sections with support of the algebra**, for a regular sequence of functions on an algebra with
homology in degree zero alone: they have homology in one degree alone. -/
theorem homologyVanishes_sections_iff
    (hR : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.1.homologyModule q))
    (hf : ∀ (j : Fin m) (x : R.1.zeroHomology), toZeroHomology R.1 (f j) * x ∈
        Ideal.span ((toZeroHomology R.1 ∘ f) '' Set.Iio j) →
      x ∈ Ideal.span ((toZeroHomology R.1 ∘ f) '' Set.Iio j))
    (hf' : Ideal.span (Set.range fun i => toZeroHomology R.1 (f i)) ≠ ⊤)
    (hN : (G.app _ (moduleObject R (SemifreeModule.unit R.1.obj))).1 = moduleObject R N) (q : ℤ) :
    N.toDGModule.HomologyVanishes q ↔ q ≠ -m := by
  have hK := isHomologyQuotient_koszulIncl hR f hf
  have hv := homologyVanishes_baseChange_iff f hP hG hN
  rw [baseChange_unit] at hv
  have ht : ∀ i, N.toDGModule.IsTorsionAt (f i).1 := (hP N).1 (hN ▸
    (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (moduleObject R (SemifreeModule.unit R.1.obj))).2)
  have h₁ {q : ℤ} (hq : q ≠ -m) : N.toDGModule.HomologyVanishes q := by
    have := hR (q + m) (by omega)
    have := hK.subsingleton_homologyModule (q + m)
    exact homologyVanishes_of_isTorsionAt N f ht ((hv _).2 (unit_homologyVanishes _))
  refine ⟨?_, h₁⟩
  rintro h rfl
  have : Nontrivial (koszulAlgebra f).zeroHomology :=
    hK.nontrivial_zeroHomology (by rwa [← Set.range_comp])
  refine not_unit_homologyVanishes (koszulAlgebra f) ((hv 0).1 fun x hx => ?_)
  refine SemifreeModule.mem_boundaries_baseChange _ N (fun n y hy => ?_) hx
  by_cases hn : n = -m
  · subst hn
    exact h hy
  · exact h₁ hn hy

end ComplementaryLemmas.LocalCohomology
