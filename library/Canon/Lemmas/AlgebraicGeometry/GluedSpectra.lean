import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Schemes glued from spectra of localisations

Let `A` be a diagram of rings, indexed by a semilattice, whose maps are localisations at one element
and in which the ring of `i ⊔ j` is that of the intersection.  The spectra glue to a scheme with an
affine open cover that is closed under intersections.

## Main definitions and results

* `AlgebraicGeometry.GluedSpectra.glued`: the scheme; `incl`: the inclusions of the spectra.
* `AlgebraicGeometry.GluedSpectra.chart`: the affine open sets, with `iSup_chart` and `chart_sup`.
* `AlgebraicGeometry.GluedSpectra.chartIso`: the functions on them.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.GluedSpectra

variable {ι : Type u} [SemilatticeSup ι] (A : ι ⥤ CommRingCat.{u})

/-- The elements `s i j` cut the spectrum of `A j` out of that of `A i`, for `i ≤ j`, and those of
`A (j ⊔ k)` are the intersections. -/
class IsAtlas (s : outParam (∀ i, ι → A.obj i)) : Prop where
  away : ∀ {i j} (h : i ⟶ j),
    @IsLocalization.Away _ _ (s i j) (A.obj j) _ (A.map h).hom.toAlgebra
  dvd : ∀ {i j k}, i ≤ j → i ≤ k → s i (j ⊔ k) ∣ s i j * s i k

/-- The spectra of the rings. -/
abbrev spectra : ιᵒᵖ ⥤ Scheme.{u} :=
  A.op ⋙ Scheme.Spec

variable {s : ∀ i, ι → A.obj i} [hs : IsAtlas A s]

instance isOpenImmersion_spectra {i j : ιᵒᵖ} (h : i ⟶ j) :
    IsOpenImmersion ((spectra A).map h) := by
  let _ := (A.map h.unop).hom.toAlgebra
  have := hs.away h.unop
  exact IsOpenImmersion.of_isLocalization (S := A.obj i.unop) (s j.unop i.unop)

theorem range_spectra {i j : ιᵒᵖ} (h : i ⟶ j) :
    (Set.range ((spectra A).map h) : Set (Spec (A.obj j.unop))) =
      (Spec (A.obj j.unop)).basicOpen ((Scheme.ΓSpecIso _).inv (s j.unop i.unop)) := by
  let _ := (A.map h.unop).hom.toAlgebra
  have := hs.away h.unop
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.localization_away_comap_range (A.obj i.unop) (s j.unop i.unop)

theorem mem_range_spectra {i j : ιᵒᵖ} (h : i ⟶ j) (x : Spec (A.obj j.unop)) :
    (∃ y, (spectra A).map h y = x) ↔ s j.unop i.unop ∉ PrimeSpectrum.asIdeal x := by
  let _ := (A.map h.unop).hom.toAlgebra
  have := hs.away h.unop
  exact Set.ext_iff.1
    (PrimeSpectrum.localization_away_comap_range (A.obj i.unop) (s j.unop i.unop)) x

instance isLocallyDirected_spectra : (spectra A ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} fi fj xi xj h := by
    have h' : (spectra A).map fi xi = (spectra A).map fj xj := h
    let l : ιᵒᵖ := op (i.unop ⊔ j.unop)
    let fli : l ⟶ i := (homOfLE le_sup_left).op
    let flj : l ⟶ j := (homOfLE le_sup_right).op
    obtain ⟨x, hx⟩ : ∃ x, (spectra A).map (fli ≫ fi) x = (spectra A).map fi xi := by
      rw [mem_range_spectra]
      intro h0
      have hp : (PrimeSpectrum.asIdeal ((spectra A).map fi xi)).IsPrime := PrimeSpectrum.isPrime _
      rcases hp.mem_or_mem (Ideal.mem_of_dvd _ (hs.dvd (leOfHom fi.unop) (leOfHom fj.unop)) h0)
        with h1 | h1
      · exact (mem_range_spectra A fi _).1 ⟨xi, rfl⟩ h1
      · exact (mem_range_spectra A fj _).1 ⟨xj, h'.symm⟩ h1
    refine ⟨l, fli, flj, x, ?_, ?_⟩
    · refine ((spectra A).map fi).isOpenEmbedding.injective ?_
      rw [← hx, Functor.map_comp]
      rfl
    · refine ((spectra A).map fj).isOpenEmbedding.injective ?_
      rw [← h', ← hx, Subsingleton.elim (fli ≫ fi) (flj ≫ fj), Functor.map_comp]
      rfl

/-- The scheme glued from the spectra. -/
abbrev glued : Scheme.{u} :=
  colimit (spectra A)

/-- The inclusion of a spectrum. -/
abbrev incl (i : ι) : Spec (A.obj i) ⟶ glued A :=
  colimit.ι (spectra A) (op i)

/-- The open image of a spectrum. -/
def chart (i : ι) : (glued A).Opens :=
  incl A i ''ᵁ ⊤

theorem isAffineOpen_chart (i : ι) : IsAffineOpen (chart A i) :=
  (isAffineOpen_top _).image_of_isOpenImmersion _

theorem mem_chart {i : ι} {x : glued A} : x ∈ chart A i ↔ ∃ y, incl A i y = x := by
  show x ∈ (incl A i) '' _ ↔ _
  simp

theorem iSup_chart : ⨆ i, chart A i = ⊤ :=
  top_le_iff.1 fun x _ => by
    obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective _ x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i.unop, (mem_chart A).2 ⟨y, hy⟩⟩

theorem incl_naturality {i j : ι} (h : i ⟶ j) : Spec.map (A.map h) ≫ incl A i = incl A j :=
  colimit.w (spectra A) h.op

theorem chart_mono {i j : ι} (h : i ≤ j) : chart A j ≤ chart A i := fun x hx => by
  obtain ⟨y, rfl⟩ := (mem_chart A).1 hx
  refine (mem_chart A).2 ⟨Spec.map (A.map (homOfLE h)) y, ?_⟩
  rw [← incl_naturality A (homOfLE h)]
  rfl

theorem chart_sup (i j : ι) : chart A (i ⊔ j) = chart A i ⊓ chart A j := by
  refine le_antisymm (le_inf (chart_mono A le_sup_left) (chart_mono A le_sup_right)) ?_
  rintro x ⟨hi, hj⟩
  obtain ⟨y, rfl⟩ := (mem_chart A).1 hi
  obtain ⟨z, hz⟩ := (mem_chart A).1 hj
  obtain ⟨k, fi, fj, w, rfl, -⟩ := Scheme.IsLocallyDirected.ι_eq_ι_iff (spectra A) |>.1 hz.symm
  refine chart_mono A (sup_le (leOfHom fi.unop) (leOfHom fj.unop)) ((mem_chart A).2 ⟨w, ?_⟩)
  rw [← incl_naturality A fi.unop]
  rfl

/-- The functions on a chart are the ring. -/
def chartIso (i : ι) : A.obj i ≅ Γ(glued A, chart A i) :=
  (Scheme.ΓSpecIso (A.obj i)).symm ≪≫ ((incl A i).appIso ⊤).symm

theorem appIso_inv_map {X Y Z : Scheme.{u}} (k : Y ⟶ X) (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (h : k ≫ f = g) (hle : g ''ᵁ ⊤ ≤ f ''ᵁ ⊤) :
    (f.appIso ⊤).inv ≫ Z.presheaf.map (homOfLE hle).op = k.appTop ≫ (g.appIso ⊤).inv := by
  subst h
  rw [← cancel_mono ((k ≫ f).appIso ⊤).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    ← Scheme.Hom.appLE_comp_appLE k f (f ''ᵁ ⊤) ⊤ ⊤ (f.preimage_image_eq ⊤).ge k.preimage_top.ge,
    Scheme.Hom.appIso_inv_appLE_assoc, Scheme.Hom.map_appLE]
  exact Scheme.Hom.appLE_eq_app k

theorem chartIso_naturality {i j : ι} (h : i ≤ j) :
    (chartIso A i).hom ≫ (glued A).presheaf.map (homOfLE (chart_mono A h)).op =
      A.map (homOfLE h) ≫ (chartIso A j).hom := by
  have e := appIso_inv_map _ _ _ (incl_naturality A (homOfLE h)) (chart_mono A h)
  refine (Category.assoc _ _ _).trans ((congrArg _ e).trans ?_)
  exact (Scheme.ΓSpecIso_inv_naturality_assoc (A.map (homOfLE h)) _).symm

theorem chart_eq_basicOpen {i j : ι} (h : i ≤ j) :
    chart A j = (glued A).basicOpen ((chartIso A i).hom (s i j)) := by
  have e := Scheme.image_basicOpen (incl A i) ((Scheme.ΓSpecIso (A.obj i)).inv (s i j))
  refine Eq.trans (TopologicalSpace.Opens.ext ?_) e
  show incl A j '' Set.univ = incl A i '' ((Spec (A.obj i)).basicOpen _ : Set (Spec (A.obj i)))
  rw [← range_spectra A (homOfLE h).op, Set.image_univ, ← Set.range_comp,
    ← incl_naturality A (homOfLE h)]
  rfl

end AlgebraicGeometry.GluedSpectra
