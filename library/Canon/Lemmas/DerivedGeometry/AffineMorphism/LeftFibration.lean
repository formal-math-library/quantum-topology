import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Base change of affine left fibrations

A section of a trivial fibration is affine, and so is a map between simplicial sets trivially
fibred over a third one.  The slices under a vertex and under its image along a map of left
fibrations over a base are trivially fibred over the slice of the base, so affine left fibrations
are stable under base change along every such map.

## Main results

* `DerivedGeometry.isAffineMorphism_of_trivialFibrations_comp`: maps over a trivial base.
* `DerivedGeometry.IsAffineMorphism.of_isPullback_over`: base change of affine left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {A B W X S T Q : SSet.{u}}

/-- Equivalent infinity-categories have strongly initial vertices at the same time. -/
theorem exists_isStronglyInitial_iff_of_isEquivalence {f : X ⟶ S} (hf : IsEquivalence f) :
    (∃ x : X _⦋0⦌, IsStronglyInitial x) ↔ ∃ y : S _⦋0⦌, IsStronglyInitial y := by
  obtain ⟨hX, hS, g, h, h'⟩ := id hf
  have hg : IsEquivalence g := ⟨hS, hX, f, h'.symm, h.symm⟩
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, hf.isStronglyInitial_app hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨_, hg.isStronglyInitial_app hy⟩⟩

/-- A trivial fibration is a left fibration. -/
theorem leftFibrations_of_trivialFibrations {t : X ⟶ S} (ht : trivialFibrations t) :
    leftFibrations t := fun _ _ i hi ↦
  have : Mono i := by
    obtain ⟨j, -⟩ := hi
    exact inferInstanceAs (Mono (Subcomplex.ι _))
  ht i this

/-- A trivial fibration is affine. -/
theorem isAffineMorphism_of_trivialFibrations [Quasicategory S] {t : X ⟶ S}
    (ht : trivialFibrations t) : IsAffineMorphism t := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs]
  exact (exists_isStronglyInitial_iff_of_trivialFibration (trivialFibrations_of_isPullback
    (IsPullback.of_hasPullback (altSlice.forget (SSet.const y : Δ[0] ⟶ S)) t).flip ht)).2 ⟨s, hs⟩

/-- **Sections of trivial fibrations.**  The base change of a section of a trivial fibration along a
left fibration is an equivalence. -/
theorem isEquivalence_pullback_fst_of_section [Quasicategory S] {t : X ⟶ S}
    (ht : trivialFibrations t) {σ : S ⟶ X} (hσ : σ ≫ t = 𝟙 S) {π : Q ⟶ X}
    (hπ : leftFibrations π) : IsEquivalence (pullback.fst π σ) := by
  have : Mono σ := mono_of_mono_fac hσ
  let R : X.Subcomplex := Subcomplex.range σ
  obtain ⟨f, hf₀, hf₁, hfR⟩ := exists_glueEnds R (fst (R : SSet.{u}) Δ[1] ≫ R.ι) (𝟙 X) (t ≫ σ)
    (by rw [ι₀_fst_assoc, Category.comp_id]) (by
      rw [ι₁_fst_assoc]
      ext n ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hx
      change σ.app n a = σ.app n (t.app n (σ.app n a))
      rw [show t.app n (σ.app n a) = a from
        ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) a])
  have := ht (R.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq f (R.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι t
      (fst X Δ[1] ≫ t) := ⟨by
    ext n y
    change t.app n (f.app n y) = t.app n y.1.1
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases i
      · rw [hf₀ n y hi]
        rfl
      · rw [hf₁ n y hi]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) (t.app n y.1.1)
    · rw [hfR n y h]
      rfl⟩
  let H := sq.lift
  have hmem : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (i : Fin 2),
      (x, endSimplex n i) ∈ (R.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj n :=
    fun n x i ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hH₀ : ι₀ ≫ H = 𝟙 X := by
    ext n x
    exact (congrArg (fun φ ↦ φ.app n ⟨(x, endSimplex n 0), hmem n x 0⟩) sq.fac_left).trans
      (hf₀ n _ rfl)
  have hHσ : σ ▷ Δ[1] ≫ H = fst S Δ[1] ≫ σ := by
    ext n ⟨a, v⟩
    exact (congrArg (fun φ ↦ φ.app n ⟨(σ.app n a, v),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨a, rfl⟩)⟩) sq.fac_left).trans
        (hfR n ⟨(σ.app n a, v),
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨a, rfl⟩)⟩ ⟨a, rfl⟩)
  have hH₁ : ι₁ ≫ H = t ≫ σ := by
    ext n x
    exact (congrArg (fun φ ↦ φ.app n ⟨(x, endSimplex n 1), hmem n x 1⟩) sq.fac_left).trans
      (hf₁ n _ rfl)
  let i : (pullback π σ : SSet.{u}) ⟶ Q := pullback.fst π σ
  obtain ⟨L, hLπ, hLi, hL₀⟩ := hπ.exists_homotopy_lift i (π ▷ Δ[1] ≫ H)
    (fst _ _ ≫ i) (𝟙 Q)
    (by
      rw [Category.assoc, pullback.condition, ← comp_whiskerRight_assoc, pullback.condition,
        comp_whiskerRight_assoc, hHσ, whiskerRight_fst_assoc])
    (by rw [ι₀_comp_assoc, hH₀, Category.id_comp, Category.comp_id])
    (by rw [ι₀_fst_assoc, Category.comp_id])
  let r : Q ⟶ pullback π σ := pullback.lift (ι₁ ≫ L) (π ≫ t) (by
    rw [Category.assoc, hLπ, ι₁_comp_assoc, hH₁, Category.assoc])
  have hir : i ≫ r = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← ι₁_comp_assoc, hLi, ι₁_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.condition_assoc, hσ, Category.id_comp,
        Category.comp_id]
  have hπt : leftFibrations (π ≫ t) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπ
      (leftFibrations_of_trivialFibrations ht)
  have := hπt.innerFibration
  have : Quasicategory Q := quasicategory_of_innerFibration (π ≫ t)
  have he : AreNaturallyEquivalent (𝟙 Q) (ι₁ ≫ L) :=
    leftFibrations.areNaturallyEquivalent_of_homotopy hπt L (p := π ≫ t) (by
      rw [reassoc_of% hLπ, sq.fac_right, whiskerRight_fst_assoc]) hL₀ rfl
  have hπσ : leftFibrations (pullback.snd π σ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) π σ hπ
  have := hπσ.innerFibration
  refine ⟨quasicategory_of_innerFibration (pullback.snd π σ), inferInstance, r, ?_, ?_⟩
  · rw [show pullback.fst π σ ≫ r = 𝟙 _ from hir]
    exact areNaturallyEquivalent_refl _
  · rw [show r ≫ pullback.fst π σ = ι₁ ≫ L from pullback.lift_fst _ _ _]
    exact he.symm

/-- A section of a trivial fibration is affine. -/
theorem isAffineMorphism_of_section [Quasicategory S] [Quasicategory X] {t : X ⟶ S}
    (ht : trivialFibrations t) {σ : S ⟶ X} (hσ : σ ≫ t = 𝟙 S) : IsAffineMorphism σ := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs]
  exact (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_pullback_fst_of_section ht hσ (altSlice.leftFibrations_forget _))).2 ⟨s, hs⟩

/-- **Maps over a trivial base.**  A map is affine if it commutes with trivial fibrations to a
third simplicial set. -/
theorem isAffineMorphism_of_trivialFibrations_comp [Quasicategory A] [Quasicategory W]
    {h : A ⟶ W} {t : W ⟶ B} (ht : trivialFibrations t) (hht : trivialFibrations (h ≫ t)) :
    IsAffineMorphism h := by
  let P := pullback (h ≫ t) t
  have h₁ : trivialFibrations (pullback.fst (h ≫ t) t) :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _).flip ht
  have h₂ : trivialFibrations (pullback.snd (h ≫ t) t) :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback _ _) hht
  have : Quasicategory P := quasicategory_of_trivialFibrations h₁
  have := (isAffineMorphism_of_section h₁ (σ := pullback.lift (𝟙 A) h (Category.id_comp _))
    (pullback.lift_fst _ _ _)).comp (isAffineMorphism_of_trivialFibrations h₂)
  rwa [pullback.lift_snd] at this

/-- **Base change of affine left fibrations.**  An affine left fibration pulls back to an affine
morphism along every map of left fibrations over a base. -/
theorem IsAffineMorphism.of_isPullback_over [Quasicategory B] {e : X ⟶ W} (he : IsAffineMorphism e)
    (hel : leftFibrations e) {G : A ⟶ W} {p : W ⟶ B} (hp : leftFibrations p)
    (hGp : leftFibrations (G ≫ p)) {G' : Q ⟶ X} {e' : Q ⟶ A} (hQ : IsPullback G' e' e G) :
    IsAffineMorphism e' := by
  have := hp.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration p
  have := hGp.innerFibration
  have : Quasicategory A := quasicategory_of_innerFibration (G ≫ p)
  refine isAffineMorphism_iff_forall_underObjects.2 fun a ↦ ?_
  obtain ⟨s, hs, hsa⟩ := exists_slice_vertex a
  let w := G.app _ a
  obtain ⟨t, ht, -⟩ := exists_slice_vertex w
  let π := altSlice.forget (SSet.const a : Δ[0] ⟶ A)
  let τ := altSlice.forget (SSet.const w : Δ[0] ⟶ W)
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  let h : altSlice (SSet.const a : Δ[0] ⟶ A) ⟶ altSlice (SSet.const w : Δ[0] ⟶ W) :=
    altSlice.postcomp G (const_comp _ _)
  let t₂ : altSlice (SSet.const w : Δ[0] ⟶ W) ⟶
      altSlice (SSet.const (p.app _ w) : Δ[0] ⟶ B) :=
    altSlice.postcomp p (const_comp _ _)
  have h₁ : trivialFibrations (h ≫ t₂) := by
    rw [show h ≫ t₂ = altSlice.postcomp (G ≫ p)
        (const_comp (X := (Δ[0] : SSet.{u})) a (G ≫ p)) from altSlice.postcomp_postcomp _ _ _ _]
    exact altSlice.trivialFibrations_postcomp_vertex hGp _ _
  have : Quasicategory (altSlice (SSet.const a : Δ[0] ⟶ A)) :=
    have := hπ.innerFibration
    quasicategory_of_innerFibration π
  have : Quasicategory (altSlice (SSet.const w : Δ[0] ⟶ W)) :=
    have := hτ.innerFibration
    quasicategory_of_innerFibration τ
  have hh : IsAffineMorphism h := isAffineMorphism_of_trivialFibrations_comp
    (altSlice.trivialFibrations_postcomp_vertex hp w _) h₁
  obtain ⟨v, hv⟩ := he.exists_isStronglyInitial_pullback hτ ht
  obtain ⟨r, hr⟩ := hh.exists_isStronglyInitial_pullback
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) τ e hel) hv
  rw [← hsa, ← exists_isStronglyInitial_pullback_iff hπ hs]
  refine (exists_isStronglyInitial_iff_of_iso ?_).1 ⟨r, hr⟩
  refine ((IsPullback.of_hasPullback (pullback.fst τ e) h).flip.paste_vert
    (IsPullback.of_hasPullback τ e)).flip.isoPullback ≪≫ ?_
  exact pullback.congrHom rfl (show h ≫ τ = π ≫ G from altSlice.postcomp_forget G _) ≪≫
    ((IsPullback.of_hasPullback π e').flip.paste_horiz hQ).isoPullback.symm

end DerivedGeometry
