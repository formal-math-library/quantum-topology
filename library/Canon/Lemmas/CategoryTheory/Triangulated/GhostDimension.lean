import Canon.Lemmas.CategoryTheory.Triangulated.FrameParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension

/-!
# Long composites of maps which are zero on homology

Maps to a complex of injective objects without differentials are determined by their values on
homology.  So a composite of `n` maps which are zero on homology is zero if the injective dimension
is less than `n`.

## Main results

* `CategoryTheory.Triangulated.eq_zero_of_homologyFunctor_map`
* `CategoryTheory.Triangulated.map_eq_zero_of_ghosts`
-/

universe w

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated DerivedCategory SatakeTheory.CoarseFunctor
open CochainComplex.HomComplex

section Homology

variable {A : Type*} [Category* A] [Abelian A] {E : CochainComplex A ℤ} [∀ j, Injective (E.X j)]
  (hE : ∀ i j, E.d i j = 0)

include hE in
/-- A map to a complex of injective objects without differentials which is zero on homology is
homotopic to zero. -/
theorem nonempty_homotopy_zero {K : CochainComplex A ℤ} {f : K ⟶ E}
    (hf : ∀ j, HomologicalComplex.homologyMap f j = 0) : Nonempty (Homotopy f 0) := by
  have h (i j : ℤ) (h : i + -1 = j) : ∃ φ : K.X i ⟶ E.X j, K.d j i ≫ φ = f.f j := by
    have hij : j + 1 = i := by lia
    let S := ShortComplex.mk (K.iCycles j) (K.d j i) (K.iCycles_d j i)
    have hS : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel j i (by simpa using hij))
    have := E.isIso_homologyπ (j - 1) j (by simp) (hE _ _)
    have h₁ : HomologicalComplex.cyclesMap f j = 0 := by
      rw [← cancel_mono (E.homologyπ j), ← HomologicalComplex.homologyπ_naturality, hf, comp_zero,
        zero_comp]
    have h₂ : S.f ≫ f.f j = 0 := by
      show K.iCycles j ≫ f.f j = 0
      rw [← HomologicalComplex.cyclesMap_i, h₁, zero_comp]
    exact ⟨hS.descToInjective (f.f j) h₂, hS.comp_descToInjective _ _⟩
  choose φ hφ using h
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨Cochain.mk φ, ?_⟩⟩
  ext p
  rw [Cochain.ofHom_zero, add_zero, δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1)
    (p + 1) rfl rfl, hE, comp_zero, zero_add, Int.negOnePow_zero, one_smul, Cochain.mk_v,
    Cochain.ofHom_v, hφ]

variable [HasDerivedCategory.{w} A]

include hE in
/-- **Maps to a complex of injective objects without differentials** are zero if they are zero on
homology. -/
theorem eq_zero_of_homologyFunctor_map {K : DerivedCategory A} {x : K ⟶ Q.obj E}
    (hx : ∀ j, (homologyFunctor A j).map x = 0) : x = 0 := by
  obtain ⟨K', ⟨e⟩⟩ : ∃ K', Nonempty (K ≅ Q.obj K') :=
    ⟨Q.objPreimage K, ⟨(Q.objObjPreimageIso K).symm⟩⟩
  have := isKInjective_of_d_eq_zero E hE
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ E).surjective
    ((quotientCompQhIso A).hom.app K' ≫ e.inv ≫ x ≫ (quotientCompQhIso A).inv.app E)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hQ : Q.map g = e.inv ≫ x := by
    have h := (quotientCompQhIso A).hom.naturality g
    rw [Functor.comp_map, hg] at h
    simpa using h.symm
  obtain ⟨H⟩ := nonempty_homotopy_zero hE (f := g) fun j ↦ by
    have h := (homologyFunctorFactors A j).hom.naturality g
    rw [Functor.comp_map, hQ, Functor.map_comp, hx, comp_zero, zero_comp] at h
    exact (cancel_epi ((homologyFunctorFactors A j).hom.app K')).1 (h.symm.trans comp_zero.symm)
  have h : Q.map g = 0 := by
    rw [HomotopyCategory.eq_of_homotopy _ _ H, Functor.map_zero, Functor.map_zero] at hg
    rw [hQ]
    simpa using hg.symm
  rw [← cancel_epi e.inv, ← hQ, h, comp_zero]

end Homology

variable {C : Type*} [Category* C] {W : Type*} {D : W → Type*} [∀ w, Category* (D w)]
  [∀ w, Preadditive (D w)] {r : ∀ w, C ⥤ D w} {l : Finset W}

/-- **Long composites of maps which are zero on homology are zero**, if the injective dimension is
bounded. -/
theorem map_eq_zero_of_ghosts {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
    [HasDerivedCategory.{w} A] {n : ℕ} (hA : ∀ X : A, HasInjectiveDimensionLT X n)
    {F : C ⥤ DerivedCategory A}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (∀ w ∈ l, (r w).map f = 0) →
      ∀ j, (DerivedCategory.homologyFunctor A j).map (F.map f) = 0)
    {X Y : C} {f : X ⟶ Y} (hf : ghosts r l n f) : F.map f = 0 := by
  suffices H : ∀ (n : ℕ) {X Y : C} (f : X ⟶ Y), ghosts r l n f → ∀ (N : DerivedCategory A)
      (_ : ∀ j, HasInjectiveDimensionLT ((homologyFunctor A j).obj N) n) (ψ : F.obj Y ⟶ N),
      F.map f ≫ ψ = 0 from
    (comp_id _).symm.trans (H n f hf _ (fun j ↦ hA _) (𝟙 _))
  intro n
  induction n with
  | zero =>
    intro X Y f _ N hN ψ
    have h (j : ℤ) : IsZero ((homologyFunctor A j).obj N) :=
      (hasInjectiveDimensionLT_zero_iff_isZero _).1 (hN j)
    have : IsIso (0 : N ⟶ N) := (DerivedCategory.isIso_iff _ _).2 fun j ↦ (h j).isIso (h j) _
    exact (cancel_mono (0 : N ⟶ N)).1 (by simp)
  | succ n ih =>
    rintro X Y _ ⟨Z, g, h, hg, hh, rfl⟩ N hN ψ
    obtain ⟨E, φ, hI, hd, hE⟩ := exists_hom_mono_homology N
    obtain ⟨T, p, δ, hT⟩ := distinguished_cocone_triangle₁ φ
    have hp (j : ℤ) : (homologyFunctor A j).map p = 0 := by
      have := (hE j).2.1
      rw [← cancel_mono ((homologyFunctor A j).map φ), ← Functor.map_comp, zero_comp]
      exact (congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans (Functor.map_zero ..)
    have hepi (j : ℤ) : Epi (HomologySequence.δ (Triangle.mk p φ δ) (j - 1) j (by simp)) :=
      (HomologySequence.exact₁ _ hT (j - 1) j (by simp)).epi_f (hp j)
    have hdim (j : ℤ) : HasInjectiveDimensionLT ((homologyFunctor A j).obj T) n := by
      obtain - | n := n
      · have := hN (j - 1)
        have := (hE (j - 1)).2.2 inferInstance
        have h₀ : HomologySequence.δ (Triangle.mk p φ δ) (j - 1) j (by simp) = 0 :=
          (cancel_epi ((homologyFunctor A (j - 1)).map φ)).1
            ((HomologySequence.comp_δ _ hT _ _ _).trans comp_zero.symm)
        have := hepi j
        exact (IsZero.of_epi_eq_zero _ h₀).hasInjectiveDimensionLT_zero
      · have hS : (ShortComplex.mk ((homologyFunctor A (j - 1)).map φ)
            (HomologySequence.δ (Triangle.mk p φ δ) (j - 1) j (by simp))
            (HomologySequence.comp_δ _ hT _ _ _)).ShortExact :=
          { exact := HomologySequence.exact₃ _ hT _ _ _
            mono_f := (hE _).2.1
            epi_g := hepi j }
        have : Injective ((homologyFunctor A (j - 1)).obj (Q.obj E)) :=
          Injective.of_iso (hE _).1.some.symm (hI _)
        exact hS.hasInjectiveDimensionLT_X₃ (n + 1)
          (hasInjectiveDimensionLT_of_ge _ 1 _ (by omega)) (hN _)
    have h₀ : (F.map h ≫ ψ) ≫ φ = 0 := eq_zero_of_homologyFunctor_map hd fun j ↦ by
      rw [assoc, Functor.map_comp, hF h hh, zero_comp]
    obtain ⟨(u : F.obj Z ⟶ T), (hu : F.map h ≫ ψ = u ≫ p)⟩ := Triangle.coyoneda_exact₂ _ hT _ h₀
    rw [Functor.map_comp, assoc, hu, ← assoc, ih g hg T hdim u, zero_comp]

end CategoryTheory.Triangulated
