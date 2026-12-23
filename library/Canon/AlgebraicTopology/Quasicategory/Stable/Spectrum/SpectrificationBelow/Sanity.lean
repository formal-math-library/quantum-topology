import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.AlgebraicTopology.Quasicategory.KanExtension.Sanity
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SpectrificationBelow
import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.PointedSpacesExample
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LocalizationAdjunction
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LocalizationBelowAdjunction
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.Uniqueness
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.GridTruncation
import Canon.Lemmas.SSet.SupportedDiagram
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Tests: spectrification below a level

* A localization keeps every entry on `Q_n`; in particular it cannot kill a
  nonzero term at level `n`, such as `ℤ` in the diagram of abelian groups supported at `(n, n)`.
* Two localizations are joined pointwise by transformations of the whole diagrams.
* In any quasi-category: evaluation at a point of `Q_n` is unchanged on all simplices, in
  particular `Ω^{∞-n} ∘ L = Ω^{∞-n}`; every transformation on `Q_n`
  into `X` gives one into `L X` of the whole diagrams, in particular the unit `X ⟶ L X`, and `L`
  is idempotent; on homotopy categories `L` is left adjoint to the inclusion of its essential
  image, the objects right Kan extended from `Q_n`, where the unit is invertible; two
  localizations give isomorphic functors, and `L` inverts what is invertible on `Q_n`.
* In the homotopy category of any quasi-category restriction to `Q_n` is bijective on the morphisms
  into `L X`, and `L L ≅ L`.
* In any quasi-category with finite limits a localization exists, its values are spectra below
  `n`, with pullback squares at all `i < n`, and these are its essential image.  The inner horn,
  which is no quasi-category, has no localization.
* With finite limits, moreover: two localizations are naturally equivalent; there are natural
  transformations `1 ⟶ L_n ⟶ L_m` for `n ≤ m`, the spectra below `m` are spectra below `n`, both
  composites of `L_n` and `L_m` are `L_m`, and `L_n`, read as a functor to the spectra below `n`,
  is left adjoint to their inclusion as a functor of quasi-categories.
* Over the point the identity is a localization.
* In the nerve of a category with a zero object every localization has zero objects at the
  diagonal points below `n`, so the identity is none; setting these values to zero is one.
  For it `X ⟶ L X` is universal among transformations to the diagrams that vanish below `n`: the
  adjunction of `L` with the inclusion of the spectra below `n`.
* Abelian groups give a localization on a pointed, finitely complete and cocomplete category that
  makes every diagonal entry below `n` zero, kills `ℤ` at `(n - 1, n - 1)` and keeps it at
  `(n, n)`.
* On pointed spaces `L_n` exists and is not zero below `n`: the entry at `(n - 1, n - 1)` can be
  the nonzero loop space of `K(ℤ/2, 1)`.
-/

namespace SSet.SpectrificationBelowSanity

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

variable {C : SSet.{u}} {n : ℤ}
  {L L' : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}

/-- On `Q_n` the diagram of `L X` is that of `X`. -/
theorem restrict_eq (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    belowInclusion n ≫ homOfVertex (L.app _ X).1 = belowInclusion n ≫ homOfVertex X.1 := by
  rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
  exact congrArg homOfVertex
    (congrArg (fun f : (prespectrumObjects C : SSet.{u}) ⟶ _ ↦ f.app _ X) h.2.1)

/-- The entries of `L X` at the points of `Q_n` are those of `X`. -/
theorem gridValue_eq (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) (p : ℤ × ℤ) (hp : p.1 ≠ p.2 ∨ n ≤ p.1) :
    gridValue C (L.app _ X).1 p = gridValue C X.1 p :=
  congrArg (fun f : nerve (ULift.{u} {q : ℤ × ℤ // q.1 ≠ q.2 ∨ n ≤ q.1}) ⟶ C ↦
    f.app _ (gridVertex ⟨p, hp⟩)) (restrict_eq h X)

/-- Two localizations give diagrams joined by a transformation. -/
theorem exists_natTrans (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C n L')
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    ∃ H : Δ[1] ⊗ _ ⟶ C, stdSimplex.δ 1 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ X).1 ∧
      stdSimplex.δ 0 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L'.app _ X).1 :=
  IsRightKanExtension.exists_natTrans _ _ (h.2.2 X) (h'.2.2 X)

/-- A localization cannot kill a nonzero term at level `n`. -/
theorem not_isZeroVertex (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌)
    (hX : ¬ IsZeroVertex C (gridValue C X.1 (n, n))) :
    ¬ IsZeroVertex C (gridValue C (L.app _ X).1 (n, n)) :=
  fun hz ↦ hX ((congrArg (IsZeroVertex C) (gridValue_eq h X (n, n) (Or.inr le_rfl))).mp hz)

/-! ### Any quasi-category -/

/-- Swapping the factors turns restriction to a vertex of `Δ¹` on the left into one on the right. -/
private theorem swap_whisker (c : Δ[0] ⟶ Δ[1]) (K : SSet.{u}) :
    c ▷ K ≫ lift (snd Δ[1] K) (fst Δ[1] K) = lift (snd Δ[0] K) (fst Δ[0] K) ≫ K ◁ c := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Evaluation at each point of `Q_n` is unchanged on morphisms and higher simplices too; at
`(n, n)` this says `Ω^{∞-n} ∘ L_n = Ω^{∞-n}` as maps of simplicial sets. -/
theorem evalAt_comp_eq (h : IsLocalizationBelow C n L) (p : ℤ × ℤ)
    (hp : p.1 ≠ p.2 ∨ n ≤ p.1) :
    L ≫ (prespectrumObjects C).ι ≫ evalAt C (gridVertex p) =
      (prespectrumObjects C).ι ≫ evalAt C (gridVertex p) := by
  let k : (nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1})) _⦋0⦌ := gridVertex ⟨p, hp⟩
  have e : evalAt C (gridVertex p) = (pre (belowInclusion n)).app C ≫ evalAt C k :=
    (pre_app_comp_evalAt (belowInclusion n) C k).symm
  rw [e, reassoc_of% h.2.1]

/-- In any quasi-category a transformation on `Q_n` from a diagram `Z`, of whatever shape, to `X`
gives a transformation from all of `Z` to `L X`. -/
theorem exists_natTrans_to (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C)
    (ε : Δ[1] ⊗ nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) ⟶ C)
    (h₀ : stdSimplex.δ 0 ▷ _ ≫ ε = snd _ _ ≫ belowInclusion n ≫ homOfVertex X.1)
    (h₁ : stdSimplex.δ 1 ▷ _ ≫ ε = snd _ _ ≫ belowInclusion n ≫ Z) :
    ∃ H : Δ[1] ⊗ _ ⟶ C, stdSimplex.δ 1 ▷ _ ≫ H = snd _ _ ≫ Z ∧
      stdSimplex.δ 0 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ X).1 := by
  obtain ⟨-, -, -, v, -, hP, hv⟩ := h.2.2 X
  let w := KanExtensionPointComma.counitVertex _ _ _ ε h₀ h₁
  have hw := (KanExtensionPointComma.counitVertex_spec _ _ _ ε h₀ h₁).2
  obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv w)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ k
  have e1 : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm w := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have e0 : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm v := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  refine ⟨lift (snd _ _) (fst _ _) ≫
    uncurry (yonedaEquiv.symm e.edge ≫ comma.toProd _ _ ≫ fst _ _), ?_, ?_⟩
  · rw [reassoc_of% swap_whisker, ← uncurry_natural_left, reassoc_of% e1]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hw).trans ?_
    rw [uncurry_curry, lift_fst_assoc]
  · rw [reassoc_of% swap_whisker, ← uncurry_natural_left, reassoc_of% e0]
    refine (congrArg (fun g => lift (snd _ _) (fst _ _) ≫ uncurry g) hP).trans ?_
    rw [uncurry_curry, lift_fst_assoc]

/-- The unit in any quasi-category: a transformation of the whole diagrams from `X` to `L X`. -/
theorem exists_unit_natTrans (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    ∃ H : Δ[1] ⊗ _ ⟶ C, stdSimplex.δ 1 ▷ _ ≫ H = snd _ _ ≫ homOfVertex X.1 ∧
      stdSimplex.δ 0 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ X).1 :=
  exists_natTrans_to h X _ (snd _ _ ≫ belowInclusion n ≫ homOfVertex X.1)
    (whiskerRight_snd_assoc _ _ _) (whiskerRight_snd_assoc _ _ _)

/-- In any quasi-category a localization is idempotent: `L (L X)` and `L X` are joined by
transformations in both directions, and `L (L X)` is a value of the localization at `X` itself. -/
theorem idempotent (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    (∃ H : Δ[1] ⊗ _ ⟶ C, stdSimplex.δ 1 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ X).1 ∧
      stdSimplex.δ 0 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ (L.app _ X)).1) ∧
    ∃ H : Δ[1] ⊗ _ ⟶ C, stdSimplex.δ 1 ▷ _ ≫ H =
        snd _ _ ≫ homOfVertex (L.app _ (L.app _ X)).1 ∧
      stdSimplex.δ 0 ▷ _ ≫ H = snd _ _ ≫ homOfVertex (L.app _ X).1 := by
  have hLL := h.2.2 (L.app _ X)
  rw [restrict_eq h X] at hLL
  exact ⟨IsRightKanExtension.exists_natTrans _ _ (h.2.2 X) hLL,
    IsRightKanExtension.exists_natTrans _ _ hLL (h.2.2 X)⟩

/-- Outside the source's setting: the inner horn `Λ[2, 1]` has no zero vertex, so no prespectrum
object, and no map is a localization for it. -/
theorem not_isLocalizationBelow_horn
    (L : (prespectrumObjects (Λ[2, 1] : SSet.{u}) : SSet.{u}) ⟶
      (prespectrumObjects (Λ[2, 1] : SSet.{u}) : SSet.{u})) :
    ¬ IsLocalizationBelow (Λ[2, 1] : SSet.{u}) n L := by
  intro h
  obtain ⟨σ, hσ⟩ := h.1.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans
        (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm)
  exact (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, hv j⟩)

/-! ### The adjunction, in the homotopy category of any quasi-category -/

open FoundationalLemmas.SpectrificationBelow in
/-- In any quasi-category `L` is left adjoint to the inclusion of its essential image, and a
prespectrum object lies in this image exactly when the unit at it is invertible: `L` is a
reflection, as `(L_n, ι_n)` is in the source. -/
theorem exists_adjunction (h : IsLocalizationBelow C n L) :
    ∃ adj : (hoMap L).essImage.lift (hoMap L) (hoMap L).obj_mem_essImage ⊣
        (hoMap L).essImage.ι,
      (∀ Z, (hoMap L).essImage Z ↔ IsIso (adj.unit.app Z)) ∧
      ∀ X, ∃ e, (restrictBelow C n).map (adj.unit.app X) = eqToHom e := by
  obtain ⟨η, h₁, -, -, h₄, adj, hadj⟩ := exists_reflection_of_isLocalizationBelow h
  exact ⟨adj, fun Z ↦ by rw [hadj]; exact h₄ Z, fun X ↦ by rw [hadj]; exact h₁ X⟩

open FoundationalLemmas.SpectrificationBelow in
/-- In any quasi-category the essential image of `L` consists, up to isomorphism, of the
prespectrum objects that are right Kan extended from their own values on `Q_n`. -/
theorem essImage_iff (h : IsLocalizationBelow C n L)
    (Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    (hoMap L).essImage (FoundationalLemmas.SpectrificationBelow.hoVertex Z) ↔
      ∃ Z' : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
        IsRightKanExtension (belowInclusion n) (belowInclusion n ≫ homOfVertex Z'.1)
            (homOfVertex Z'.1) (snd _ _ ≫ belowInclusion n ≫ homOfVertex Z'.1) ∧
          Nonempty (FoundationalLemmas.SpectrificationBelow.hoVertex Z' ≅
            FoundationalLemmas.SpectrificationBelow.hoVertex Z) :=
  (exists_reflection_of_isLocalizationBelow h).elim fun _ hη ↦ hη.2.2.1 Z

open FoundationalLemmas.SpectrificationBelow in
/-- Uniqueness in any quasi-category: two localizations give isomorphic functors on the homotopy
category. -/
theorem nonempty_hoMap_iso (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C n L') :
    Nonempty (hoMap L ≅ hoMap L') :=
  FoundationalLemmas.SpectrificationBelow.nonempty_hoMap_iso_of_isLocalizationBelow h h'

open FoundationalLemmas.SpectrificationBelow in
/-- The maps that `L` inverts include all those that are invertible on `Q_n`. -/
theorem isIso_map (h : IsLocalizationBelow C n L)
    {X Y : ((truncation 2).obj (prespectrumObjects C : SSet.{u})).HomotopyCategory} (f : X ⟶ Y)
    [IsIso ((restrictBelow C n).map f)] : IsIso ((hoMap L).map f) :=
  isIso_map_of_isIso_restrictBelow h f

open FoundationalLemmas.SpectrificationBelow in
/-- The universal property of `L X` in the homotopy category: restriction to `Q_n` is bijective on
the morphisms into it. -/
theorem bijective_restrict (h : IsLocalizationBelow C n L)
    (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌)
    (Y : ((truncation 2).obj (prespectrumObjects C : SSet.{u})).HomotopyCategory) :
    Function.Bijective fun f : Y ⟶ FoundationalLemmas.SpectrificationBelow.hoVertex (L.app _ X) ↦
      (restrictBelow C n).map f := by
  have := h.1
  have := quasicategory_prespectrumObjects (C := C)
  obtain ⟨Y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  exact bijective_restrictBelow _ (isRightKanExtension_value h X) Y

open FoundationalLemmas.SpectrificationBelow in
/-- `L` is idempotent as a functor on the homotopy category. -/
theorem nonempty_hoMap_comp_self_iso (h : IsLocalizationBelow C n L) :
    Nonempty (hoMap L ⋙ hoMap L ≅ hoMap L) := by
  obtain ⟨η, -, -, -, h₄, -⟩ := exists_reflection_of_isLocalizationBelow h
  have hη : ∀ X, IsIso (η.app ((hoMap L).obj X)) := fun X ↦
    (h₄ _).1 ((hoMap L).obj_mem_essImage X)
  exact ⟨(NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ _ (hη X))
    fun f ↦ η.naturality ((hoMap L).map f)).symm⟩

/-- The spectra below `n` among the prespectrum objects: those with pullback squares at all
`i < n`. -/
abbrev spectraBelow (C : SSet.{u}) (n : ℤ) : Set ((prespectrumObjects C : SSet.{u}) _⦋0⦌) :=
  {Z | ∀ i < n, IsPullbackSquareOf C
    ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
    ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))}

/-! ### Spectra below `n`, in a quasi-category with finite limits -/

/-- In any quasi-category with finite limits a localization exists. -/
theorem exists_isLocalizationBelow_of_finiteLimits [Quasicategory C]
    (hC : SSet.HasFiniteColimits C.op) (n : ℤ) :
    ∃ L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u}),
      IsLocalizationBelow C n L :=
  (FoundationalLemmas.Spectrification.exists_isLocalizationBelow hC n).imp fun _ h ↦ h.1

/-- Every value of a localization is a spectrum below `n`: for each `i < n` the square from
`(i, i)` to `(i + 1, i + 1)` is a pullback, so the value at `(i, i)` is the loop object of the
value at `(i + 1, i + 1)`. -/
theorem isPullbackSquareOf_below [Quasicategory C] (hC : SSet.HasFiniteColimits C.op)
    (h : IsLocalizationBelow C n L) (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) {i : ℤ}
    (hi : i < n) :
    IsPullbackSquareOf C
      ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) :=
  FoundationalLemmas.Spectrification.isPullbackSquareOf_of_isLocalizationBelow hC h X i hi

/-- The source's description gives the notion back: in any quasi-category a map that changes nothing
on `Q_n` and whose values are spectra below `n` is a localization. -/
theorem of_mem_spectraBelow [Quasicategory C]
    (hL : L ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
      (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C)
    (hs : ∀ X, L.app _ X ∈ spectraBelow C n) : IsLocalizationBelow C n L := by
  refine ⟨inferInstance, hL, fun X ↦ ?_⟩
  have e : belowInclusion n ≫ homOfVertex (L.app _ X).1 = belowInclusion n ≫ homOfVertex X.1 := by
    rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
    exact congrArg homOfVertex
      (congrArg (fun f : (prespectrumObjects C : SSet.{u}) ⟶ _ ↦ f.app _ X) hL)
  have h := FoundationalLemmas.Spectrification.isRightKanExtension_of_isPullbackSquareOf (n := n)
    (homOfVertex (L.app _ X).1) (hs X)
  rwa [e] at h

/-- With finite limits the localizations are exactly the maps that change nothing on `Q_n` and
have spectra below `n` as values. -/
theorem isLocalizationBelow_iff [Quasicategory C] (hC : SSet.HasFiniteColimits C.op) :
    IsLocalizationBelow C n L ↔
      L ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
          (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C ∧
        ∀ X, L.app _ X ∈ spectraBelow C n :=
  ⟨fun h ↦ ⟨h.2.1, fun X i hi ↦
      FoundationalLemmas.Spectrification.isPullbackSquareOf_of_isLocalizationBelow hC h X i hi⟩,
    fun h ↦ of_mem_spectraBelow h.1 h.2⟩

open FoundationalLemmas.SpectrificationBelow in
/-- The essential image of a localization consists exactly of the spectra below `n`. -/
theorem essImage_iff_isPullbackSquareOf [Quasicategory C] (hC : SSet.HasFiniteColimits C.op)
    (h : IsLocalizationBelow C n L) (Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    (hoMap L).essImage (FoundationalLemmas.SpectrificationBelow.hoVertex Z) ↔
      ∀ i < n, IsPullbackSquareOf C
        ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
        ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) :=
  FoundationalLemmas.Spectrification.mem_essImage_iff_isPullbackSquareOf hC h Z

/-- Two localizations are joined by a natural equivalence. -/
theorem exists_isInvertibleEdge_natTrans [Quasicategory C] (hC : SSet.HasFiniteColimits C.op)
    (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C n L') :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = L ∧ ι₁ ≫ H = L' ∧
        ((ihom (prespectrumObjects C : SSet.{u})).obj
          (prespectrumObjects C : SSet.{u})).IsInvertibleEdge (SSet.yonedaEquiv (curry H)) :=
  FoundationalLemmas.SpectrificationBelow.exists_isInvertibleEdge_natTrans hC h h'

/-- The unit `1 ⟶ L_n`, natural and constant on `Q_n`. -/
theorem exists_natTrans_unit [Quasicategory C] (hC : SSet.HasFiniteColimits C.op)
    (h : IsLocalizationBelow C n L) :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = L ∧
        H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C =
          fst _ _ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C :=
  FoundationalLemmas.SpectrificationBelow.exists_natTrans_unit hC h

/-- The sequence of localizations: for `n ≤ m` a natural transformation `L_n ⟶ L_m`, constant on
`Q_m`. -/
theorem exists_natTrans_of_le [Quasicategory C] (hC : SSet.HasFiniteColimits C.op) {m : ℤ}
    (hnm : n ≤ m) (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C m L') :
    ∃ H : (prespectrumObjects C : SSet.{u}) ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}),
      ι₀ ≫ H = L ∧ ι₁ ≫ H = L' ∧
        H ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C =
          fst _ _ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion m)).app C :=
  FoundationalLemmas.SpectrificationBelow.exists_natTrans_of_le hC hnm h h'

open FoundationalLemmas.SpectrificationBelow in
/-- For `n ≤ m` the spectra below `m` are spectra below `n`. -/
theorem essImage_le_of_le [Quasicategory C] (hC : SSet.HasFiniteColimits C.op) {m : ℤ}
    (hnm : n ≤ m) (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C m L') :
    (hoMap L').essImage ≤ (hoMap L).essImage :=
  FoundationalLemmas.SpectrificationBelow.essImage_le_of_le hC hnm h h'

open FoundationalLemmas.SpectrificationBelow in
/-- For `n ≤ m` both composites of `L_n` and `L_m` are `L_m`. -/
theorem nonempty_comp_iso_of_le [Quasicategory C] (hC : SSet.HasFiniteColimits C.op) {m : ℤ}
    (hnm : n ≤ m) (h : IsLocalizationBelow C n L) (h' : IsLocalizationBelow C m L') :
    Nonempty (hoMap L ⋙ hoMap L' ≅ hoMap L') ∧ Nonempty (hoMap L' ⋙ hoMap L ≅ hoMap L') :=
  FoundationalLemmas.SpectrificationBelow.nonempty_comp_iso_of_le hC hnm h h'

open InfinityCat in
/-- `(L_n, ι_n)` is an adjunction of quasi-categories between the prespectrum objects and the
spectra below `n`. -/
theorem exists_adjunction_quasicategory [Quasicategory C] (hC : SSet.HasFiniteColimits C.op)
    (h : IsLocalizationBelow C n L) :
    let P : SSet.QCat.{u} :=
      ⟨_, FoundationalLemmas.SpectrificationBelow.quasicategory_prespectrumObjects (C := C)⟩
    ∃ F : P ⟶ fullQCat P (spectraBelow C n),
      F.hom ≫ (fullQCatι _ _).hom = L ∧ Nonempty (InfinityCat.Adjunction F (fullQCatι _ _)) :=
  FoundationalLemmas.SpectrificationBelow.exists_adjunction_of_isLocalizationBelow
    (hP := FoundationalLemmas.SpectrificationBelow.quasicategory_prespectrumObjects) hC h

/-- The diagram of abelian groups supported at `(n, n)` is a prespectrum object with a nonzero
term at level `n`. -/
theorem exists_nonzero_prespectrum :
    ∃ X : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) _⦋0⦌,
      ¬ IsZeroVertex _ (gridValue _ X.1 (n, n)) := by
  have e (p : ℤ × ℤ) : IsZeroVertex (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (gridValue _ (supportedGridVertex (fun p ↦ p = (n, n))) p) ↔ ¬ p = (n, n) := by
    rw [gridValue, ← evalAt_app_eq_homOfVertex_app]
    exact isZeroVertex_evalAt_supportedGridVertex_iff (fun p ↦ p = (n, n)) p
  refine ⟨⟨supportedGridVertex (fun p ↦ p = (n, n)), (vertex_mem_fullSubcomplex_iff_pred _ _).2
    fun i j hij ↦ (e (i, j)).2 fun hp ↦ hij ?_⟩, fun hz ↦ (e (n, n)).1 hz rfl⟩
  exact (congrArg Prod.fst hp).trans (congrArg Prod.snd hp).symm

/-- The zero diagram of abelian groups is a prespectrum object; the constant functor at it is
not a localization. -/
theorem exists_not_isLocalizationBelow :
    ∃ L : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) ⟶
        (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}),
      ¬ IsLocalizationBelow _ n L := by
  obtain ⟨X, hX⟩ := exists_nonzero_prespectrum (n := n)
  have e (p : ℤ × ℤ) : IsZeroVertex (nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      (gridValue _ (supportedGridVertex (fun _ ↦ False)) p) := by
    rw [gridValue, ← evalAt_app_eq_homOfVertex_app]
    exact (isZeroVertex_evalAt_supportedGridVertex_iff (fun _ ↦ False) p).2 id
  let Z : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) _⦋0⦌ :=
    ⟨supportedGridVertex (fun _ ↦ False),
      (vertex_mem_fullSubcomplex_iff_pred _ _).2 fun i j _ ↦ e (i, j)⟩
  refine ⟨const Z, fun h ↦ hX ?_⟩
  rw [← gridValue_eq h X (n, n) (Or.inr le_rfl)]
  have hc : (const Z : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) ⟶
      _).app _ X = Z := by
    simp [const]
    rfl
  rw [hc]
  exact e (n, n)

/-! ### The point -/

/-- Over the point the identity is the localization. -/
theorem isLocalizationBelow_point :
    IsLocalizationBelow (Δ[0] : SSet.{u}) n (𝟙 _) :=
  ⟨⟨fun _ _ _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩,
    Category.id_comp _, fun _ ↦ isRightKanExtension_of_terminal _ _ _ _⟩

/-! ### The nerve of a pointed category -/

section Nerve

open GridTruncation

variable {A : Type u} [SmallCategory A] [HasZeroMorphisms A]

/-- In the nerve of a category with zero morphisms the image of every localization consists of
spectra below `n`: the values on the diagonal below `n` are zero, as loop objects are. -/
theorem isZeroVertex_below {n : ℤ}
    {L : (prespectrumObjects (nerve A) : SSet.{u}) ⟶ (prespectrumObjects (nerve A) : SSet.{u})}
    (h : IsLocalizationBelow (nerve A) n L)
    (X : (prespectrumObjects (nerve A) : SSet.{u}) _⦋0⦌) {i : ℤ} (hi : i < n) :
    IsZeroVertex (nerve A) (gridValue (nerve A) (L.app _ X).1 (i, i)) := by
  exact isZeroVertex_of_isRightKanExtension (L.app _ X) _ (restrict_eq h X) (h.2.2 X) hi

/-- So the identity is not a localization when some prespectrum object is nonzero below `n`. -/
theorem not_isLocalizationBelow_id {n i : ℤ} (hi : i < n)
    (X : (prespectrumObjects (nerve A) : SSet.{u}) _⦋0⦌)
    (hX : ¬ IsZeroVertex (nerve A) (gridValue (nerve A) X.1 (i, i))) :
    ¬ IsLocalizationBelow (nerve A) n (𝟙 _) :=
  fun h ↦ hX (isZeroVertex_below h X hi)

/-- The adjunction of a localization with the inclusion of the spectra below `n`, in the nerve of
a category: there is a transformation `η : X ⟶ L X`, and composition with it is a bijection from
the transformations `L X ⟶ Z` to the transformations `X ⟶ Z` for `Z` vanishing off the diagonal
and below `n`; it is invertible when `X` itself vanishes below `n`, so these diagrams are the
essential image. -/
theorem exists_unit {n : ℤ}
    {L : (prespectrumObjects (nerve A) : SSet.{u}) ⟶ (prespectrumObjects (nerve A) : SSet.{u})}
    (h : IsLocalizationBelow (nerve A) n L)
    (X : (prespectrumObjects (nerve A) : SSet.{u}) _⦋0⦌) :
    ∃ (F G : ULift.{u} (ℤ × ℤ) ⥤ A) (η : F ⟶ G), homOfVertex X.1 = nerveMap F ∧
      homOfVertex (L.app _ X).1 = nerveMap G ∧
      (∀ Z : ULift.{u} (ℤ × ℤ) ⥤ A, VanishesOffDiagonal Z → VanishesBelow n Z →
        Function.Bijective fun f : G ⟶ Z ↦ η ≫ f) ∧
      (VanishesBelow n F → IsIso η) := by
  obtain ⟨F, hF, hF0⟩ := exists_functor X
  obtain ⟨G, hG, hG0⟩ := exists_functor (L.app _ X)
  have hG' : VanishesBelow n G := by
    rintro ⟨i, j⟩ hp
    obtain ⟨rfl, hi⟩ : i = j ∧ i < n := hp
    have hx : nerveEquiv (gridValue _ (L.app _ X).1 (i, i)) = G.obj ⟨(i, i)⟩ :=
      congrArg (fun f : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve A ↦
        nerveEquiv (f.app _ (gridVertex (i, i)))) hG
    exact hx ▸ isZero_of_isZeroVertex (isZeroVertex_below h X hi)
  have he : inclusion n ⋙ F = inclusion n ⋙ G := by
    have e := (restrict_eq h X).symm
    rw [hF, hG] at e
    exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective
      (X := Cat.of (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1})) (Y := Cat.of A)
      (a₁ := (inclusion n ⋙ F).toCatHom) (a₂ := (inclusion n ⋙ G).toCatHom) e)
  obtain ⟨η, hη, -⟩ := exists_extension hG0 n (eqToHom he)
  have hb : ∀ Z : ULift.{u} (ℤ × ℤ) ⥤ A, VanishesOffDiagonal Z → VanishesBelow n Z →
      Function.Bijective fun f : G ⟶ Z ↦ η ≫ f := by
    refine fun Z hZ hZ' ↦ ⟨fun f f' hf ↦ ?_, fun f ↦ ?_⟩
    · refine (existsUnique_extension hZ hZ' _).unique rfl ?_
      have e := congrArg (Functor.whiskerLeft (inclusion n)) hf.symm
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, hη, cancel_epi] at e
      exact e
    · obtain ⟨g, hg, -⟩ := existsUnique_extension hZ hZ'
        (eqToHom he.symm ≫ Functor.whiskerLeft (inclusion n) f)
      refine ⟨g, (existsUnique_extension hZ hZ' _).unique ?_ rfl⟩
      rw [Functor.whiskerLeft_comp, hη, hg]
      simp
  refine ⟨F, G, η, hF, hG, hb, fun hF' ↦ ?_⟩
  obtain ⟨g, hg⟩ := (hb F hF0 hF').2 (𝟙 F)
  refine ⟨g, hg, (hb G hG0 hG').1 ?_⟩
  change η ≫ g ≫ η = η ≫ 𝟙 G
  rw [reassoc_of% (show η ≫ g = 𝟙 F from hg), Category.comp_id]

variable [HasZeroObject A]

/-- In the nerve of a category with a zero object, setting the values on the diagonal below `n`
to zero is a localization. -/
theorem exists_isLocalizationBelow (n : ℤ) :
    ∃ L : (prespectrumObjects (nerve A) : SSet.{u}) ⟶ (prespectrumObjects (nerve A) : SSet.{u}),
      IsLocalizationBelow (nerve A) n L :=
  (exists_truncation n).elim fun L h ↦ ⟨L, inferInstance, h⟩

end Nerve

/-! ### Pointed spaces -/

/-- The source's main example: pointed spaces form a quasi-category with finite limits, and `L_n`
exists on their prespectrum objects.  Below `n` it has loop spaces, not zero: some prespectrum
object goes to one with a nonzero entry at `(n - 1, n - 1)`, the loop space of `K(ℤ/2, 1)`. -/
theorem exists_isLocalizationBelow_pointedSpaces (n : ℤ) :
    ∃ (L : (prespectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}) ⟶
        (prespectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}))
      (X : (prespectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌),
      IsLocalizationBelow _ n L ∧
        ¬ IsZeroVertex _
          (gridValue infinityCategoryOfPointedSpaces.{u} (L.app _ X).1 (n - 1, n - 1)) := by
  obtain ⟨-, -, ⟨L, hL⟩, X, hX⟩ :=
    FoundationalLemmas.SpectrificationBelow.exists_isLocalizationBelow_nonzero_below.{u} n
  exact ⟨L, X, hL, hX L hL⟩

/-! ### Abelian groups -/

/-- The real example: the nerve of the category of abelian groups is a pointed quasi-category
with finite colimits and limits, and `L_n` exists on its prespectrum objects; it keeps `ℤ` at
`(n, n)`, makes every entry on the diagonal below `n` zero, though some is `ℤ`, and is not the
identity. -/
theorem exists_isLocalizationBelow_ab (n : ℤ) :
    SSet.HasFiniteColimits (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) ∧
    Limits.HasFiniteLimits (AsSmall.{1} (ModuleCat.{0} ℤ)) ∧
    ∃ (L : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) ⟶
        (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}))
      (X Y : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) _⦋0⦌),
      IsLocalizationBelow _ n L ∧
      ¬ IsZeroVertex _ (gridValue _ (L.app _ X).1 (n, n)) ∧
      ¬ IsZeroVertex _ (gridValue _ Y.1 (n - 1, n - 1)) ∧
      (∀ Z, ∀ i < n, IsZeroVertex _ (gridValue _ (L.app _ Z).1 (i, i))) ∧
      L ≠ 𝟙 _ := by
  let e : ModuleCat.{0} ℤ ≌ AsSmall.{1} (ModuleCat.{0} ℤ) := AsSmall.equiv
  have hz : HasZeroObject (AsSmall.{1} (ModuleCat.{0} ℤ)) :=
    ⟨⟨_, (AsSmall.isZero_up_obj_iff _).2 (isZero_zero (ModuleCat.{0} ℤ))⟩⟩
  have : HasZeroMorphisms (AsSmall.{1} (ModuleCat.{0} ℤ)) := IsZero.hasZeroMorphisms
    ((AsSmall.isZero_up_obj_iff _).2 (isZero_zero (ModuleCat.{0} ℤ)))
  refine ⟨hasFiniteColimits_nerve_iff_hasFiniteColimits.{1, 1}.2
    ⟨fun J _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩,
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩, ?_⟩
  obtain ⟨L, hL⟩ := exists_isLocalizationBelow (A := AsSmall.{1} (ModuleCat.{0} ℤ)) n
  obtain ⟨X, hX⟩ := exists_nonzero_prespectrum (n := n)
  obtain ⟨Y, hY⟩ := exists_nonzero_prespectrum (n := n - 1)
  refine ⟨L, X, Y, hL, not_isZeroVertex hL X hX, hY, fun Z i hi ↦ isZeroVertex_below hL Z hi, ?_⟩
  rintro rfl
  exact not_isLocalizationBelow_id (by omega) Y hY hL

/-- On abelian groups no localization is the identity. -/
theorem ne_id_ab (n : ℤ)
    {L : (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1}) ⟶
      (prespectrumObjects (nerve (AsSmall.{1} (ModuleCat.{0} ℤ))) : SSet.{1})}
    (h : IsLocalizationBelow _ n L) : L ≠ 𝟙 _ := by
  have : HasZeroMorphisms (AsSmall.{1} (ModuleCat.{0} ℤ)) := IsZero.hasZeroMorphisms
    ((AsSmall.isZero_up_obj_iff _).2 (isZero_zero (ModuleCat.{0} ℤ)))
  obtain ⟨Y, hY⟩ := exists_nonzero_prespectrum (n := n - 1)
  rintro rfl
  exact not_isLocalizationBelow_id (by omega) Y hY h

end

end SSet.SpectrificationBelowSanity
