/-
Uniqueness of the local maps between sections from rigidity of drawings.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.Lemmas.FloerLinks.TangleMaps.Carried

/-!
# Rigid sections

Two sections of a column are rigid when they have at most one local morphism of a degree.  One
adapted pair of drawings that is rigid shows this.  If a tangle map in one adapted pair makes its
morphism local, then sections joined by a local equivalence are rigid with the first section as it
is with itself: so over a window without critical points only the maps of one descending tangle to
itself are to be told apart.

## Main definitions

* `FloerLinks.LocalMaps.IsRigidSections`: at most one local morphism.
* `FloerLinks.LocalMaps.HasTransport`: one adapted pair makes a morphism local.
* `FloerLinks.LocalMaps.IsLocalEquiv`: local both ways and inverse.

## Main results

* `FloerLinks.LocalMaps.isRigidSections_of_isRigidAt`: rigidity of one adapted pair suffices.
* `FloerLinks.LocalMaps.IsRigidSections.of_equiv`: **rigidity of a section with itself is that
  of sections equivalent to it**.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}

/-- The two sections have at most one local morphism of degree `d`. -/
def IsRigidSections (N : ℕ) (S : K.Section s W) (S' : K.Section t W') (d : ℤ) : Prop :=
  ∀ φ ψ, locS N S S' d φ → locS N S S' d ψ → φ = ψ

/-- A morphism that in one adapted pair of drawings is a tangle map with the power of its degree is
local. -/
def HasTransport (N : ℕ) : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}
    (S : K.Section s W) (S' : K.Section t W'), T.IsColumn c r a b → T.IsSliceAt a X.link →
    ∀ {A : Drawn W.link} {B : Drawn W'.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ},
      SectionsAdapted K s t A B o ρ m →
      ∀ {d : ℤ} {f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * d)},
        TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f → IsPowerNormal d f →
        ∀ {α : (drawn W).kom N ⟶ A.kom N} {β : (drawn W').kom N ⟶ B.kom N}
          {φ : obj N W ⟶ obj N W'}, IsComparison (drawn W) A α → IsComparison (drawn W') B β →
          φ ≫ β = α ≫ FoamKom.homMk f → locS N S S' d φ

/-- A local morphism of degree zero with an inverse that is local the other way. -/
def IsLocalEquiv (S : K.Section s W) (S' : K.Section t W') (φ : obj N W ⟶ obj N W') : Prop :=
  locS N S S' 0 φ ∧ ∃ ψ, locS N S' S 0 ψ ∧ φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _

/-- Adapted drawings in the other order are adapted. -/
theorem SectionsAdapted.symm {L L' : Canon.Link} {A : Drawn L} {B : Drawn L'} {o : ℝ × ℝ}
    {ρ : ℝ} {m : ℕ} (h : SectionsAdapted K s t A B o ρ m) :
    SectionsAdapted K t s B A o ρ m where
  radius_pos := h.radius_pos
  agree := h.agree.symm
  rim := h.rim'
  rim' := h.rim
  chart_disc := h.chart_disc'
  chart_disc' := h.chart_disc
  end_eq i := by
    rw [← h.end_eq i, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  circle_eq i := by
    rw [← h.circle_eq i]
    simp only [image_image, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- The first of two adapted drawings is adapted to itself. -/
theorem SectionsAdapted.self {L L' : Canon.Link} {A : Drawn L} {B : Drawn L'} {o : ℝ × ℝ}
    {ρ : ℝ} {m : ℕ} (h : SectionsAdapted K s t A B o ρ m) :
    SectionsAdapted K s s A A o ρ m where
  radius_pos := h.radius_pos
  agree := h.agree.trans h.agree.symm
  rim := h.rim
  rim' := h.rim
  chart_disc := h.chart_disc
  chart_disc' := h.chart_disc
  end_eq i := Homeomorph.apply_symm_apply _ _
  circle_eq i := by simp only [image_image, Homeomorph.apply_symm_apply]

/-- Two sections in the order of time have adapted drawings. -/
theorem exists_sectionsAdapted (hA : HasAdaptedDrawings) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) (S : K.Section s W)
    (S' : K.Section t W') (hst : s ≤ t) :
    ∃ (A : Drawn W.link) (B : Drawn W'.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ),
      SectionsAdapted K s t A B o ρ m := by
  obtain ⟨A₀, B₀, o, ρ, m, h⟩ := hA.exists_pair hcol hX hY K
  obtain ⟨A, -, h₁⟩ := hA.exists_middle (K.start hcol hX) S (K.finish hcol hY) hcol hX
    S.time_mem.1 S.time_mem.2 h
  obtain ⟨B, h₂, -⟩ := hA.exists_middle S S' (K.finish hcol hY) hcol hX hst S'.time_mem.2 h₁
  exact ⟨A, B, o, ρ, m, h₂⟩

variable {S : K.Section s W} {S' : K.Section t W'}

/-- **One rigid adapted pair suffices.** -/
theorem isRigidSections_of_isRigidAt (hC : HasComparisons N) {A : Drawn W.link}
    {B : Drawn W'.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (h : SectionsAdapted K s t A B o ρ m)
    {d : ℤ} (hR : TangleMaps.IsRigidAt N A.diagram B.diagram (Canon.roundDisc o ρ) m
      ((1 - (N : ℤ)) * d)) : IsRigidSections N S S' d := by
  intro φ ψ hφ hψ
  obtain ⟨f, α, β, hf, ⟨p, hp, hfn, -⟩, hα, hβ, e⟩ := hφ A B o ρ m h
  obtain ⟨g, α', β', hg, ⟨q, hq, hgn, -⟩, hα', hβ', e'⟩ := hψ A B o ρ m h
  obtain rfl := hC.unique W.drawing.generic hα hα'
  obtain rfl := hC.unique W'.drawing.generic hβ hβ'
  obtain rfl : p = q := by omega
  have hfg : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f = FoamKom.homMk g :=
    FoamKom.homMk_eq_iff.2 (hR p f g hf hg hfn hgn)
  let i := comparisonIso hC W'.drawing.generic (drawn W') B
  have hi : β = i.hom :=
    hC.unique W'.drawing.generic hβ (isComparison_comparisonIso hC W'.drawing.generic _ _)
  rw [← Iso.cancel_iso_hom_right φ ψ i, ← hi, e, e', hfg]

/-- A composite through the other of two adapted drawings is local. -/
theorem locS_comp_back (hC : HasComparisons N) (hT : HasTangleAlgebra N) (hX : T.IsSliceAt a X.link)
    (hcol : T.IsColumn c r a b) (hP : HasTransport N) {A : Drawn W.link} {B : Drawn W'.link}
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (h : SectionsAdapted K s t A B o ρ m)
    {φ : obj N W ⟶ obj N W'} {ψ : obj N W' ⟶ obj N W} (hφ : locS N S S' 0 φ)
    (hψ : locS N S' S 0 ψ) : locS N S S 0 (φ ≫ ψ) := by
  obtain ⟨f, α, β, hf, hp, hα, hβ, ef⟩ := hφ A B o ρ m h
  obtain ⟨g, β', γ, hg, hq, hβ', hγ, eg⟩ := hψ B A o ρ m h.symm
  obtain rfl := hC.unique W'.drawing.generic hβ hβ'
  obtain ⟨F, hF, hFp, eF⟩ := exists_recast
    (show (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * 0 by ring) (zero_add 0)
    (hT.compose h.rim' hf hg) (hp.compose B.uncoloured A.uncoloured (.inl rfl) hq)
  refine hP S S hcol hX h.self hF hFp hα hγ ?_
  rw [eF, FoamKom.homMk_compose (Y := B.kom N), Category.assoc, eg, ← Category.assoc, ef,
    Category.assoc]

/-- **A section equivalent to one rigid with itself is rigid with it.** -/
theorem IsRigidSections.of_equiv (hC : HasComparisons N) (hA : HasAdaptedDrawings)
    (hT : HasTangleAlgebra N) (hP : HasTransport N) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) (hst : s ≤ t)
    (h : IsRigidSections N S S 0) {χ : obj N W ⟶ obj N W'} (hχ : IsLocalEquiv S S' χ) :
    IsRigidSections N S S' 0 := by
  obtain ⟨A, B, o, ρ, m, hAB⟩ := exists_sectionsAdapted hA hcol hX hY S S' hst
  obtain ⟨-, χ', hχ', -, hinv⟩ := hχ
  intro φ ψ hφ hψ
  have e := h _ _ (locS_comp_back hC hT hX hcol hP hAB hφ hχ')
    (locS_comp_back hC hT hX hcol hP hAB hψ hχ')
  calc φ = (φ ≫ χ') ≫ χ := by rw [Category.assoc, hinv, Category.comp_id]
    _ = (ψ ≫ χ') ≫ χ := by rw [e]
    _ = ψ := by rw [Category.assoc, hinv, Category.comp_id]

end FloerLinks.LocalMaps

end
