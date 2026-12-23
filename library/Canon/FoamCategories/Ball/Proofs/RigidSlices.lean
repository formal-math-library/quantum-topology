/-
Rigidity of slices over a disc passes the events apart from it.
-/
import Canon.FoamCategories.Ball.Proofs.LocalRigidity
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap
import Canon.Lemmas.FloerLinks.TangleMaps.EndRigid

/-!
# Rigid slices

A slice is rigid over a disc when in every drawing adapted to the disc the tangle maps of degree
zero from it to itself are told by the power of their root value.  A column apart from the disc
whose local morphism is an equivalence carries this from the slice before to the slice after: in
drawings adapted to both discs the maps of the one disc pass those of the other.  So rigidity over
a disc follows from rigidity of a slice in which strips were inserted next to the disc.

## Main definitions

* `FloerLinks.LocalMaps.IsSelfAdapted`: a drawing adapted to one slice and a disc.
* `FloerLinks.LocalMaps.IsRigidSlice`: rigidity of a slice over a disc.
* `FloerLinks.LocalMaps.HasSelfTransport`, `FloerLinks.LocalMaps.HasApartDrawings`,
  `FloerLinks.LocalMaps.HasRenumberEquivs`: what drawings are asked.

## Main results

* `FloerLinks.LocalMaps.IsRigidSlice.of_isRigidAt`: one drawing suffices.
* `FloerLinks.LocalMaps.IsRigidSlice.of_apart`: **rigidity passes a column apart from the
  disc.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- A drawing adapted to a slice and itself over the disc at `c` of radius `r`. -/
def IsSelfAdapted {L : Canon.Link} (c : ℝ × ℝ) (r : ℝ) (A : Drawn L) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ) :
    Prop :=
  IsAdapted c r (fun i : Empty => i.elim) (fun i : Empty => i.elim) (fun i : Empty => i.elim)
    (fun i : Empty => i.elim) A A o ρ m

/-- In every drawing adapted to the disc the tangle maps of degree zero from the slice to itself are
told by the power of their root value. -/
def IsRigidSlice (N : ℕ) (W : Canon.DrawnDiagram) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ (A : Drawn W.link) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ), IsSelfAdapted c r A o ρ m →
    TangleMaps.IsRigidAt N A.diagram A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0)

/-- Over a disc whose rim the slice crosses transversally, a tangle map of one drawing adapted to
the disc gives one of every other with the same power as root value, read through their
comparison. -/
def HasSelfTransport (N : ℕ) : Prop :=
  ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {A B : Drawn W.link} {o o' : ℝ × ℝ} {ρ ρ' : ℝ}
    {m m' : ℕ}, Adapted.CrossesRim (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) c r →
    IsSelfAdapted c r A o ρ m → IsSelfAdapted c r B o' ρ' m' →
    ∀ (p : ℤ) (f : GradedChainMap N A.diagram A.diagram ((1 - (N : ℤ)) * 0)),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f → TangleMaps.IsRootNormal p f →
      ∃ (f' : GradedChainMap N B.diagram B.diagram ((1 - (N : ℤ)) * 0))
        (α : A.kom N ⟶ B.kom N),
        TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') m' f' ∧ TangleMaps.IsRootNormal p f' ∧
          IsComparison A B α ∧ FoamKom.homMk f ≫ α = α ≫ FoamKom.homMk f'

/-- The renumberings of a diagram have balanced equivalences. -/
def HasRenumberEquivs (N : ℕ) : Prop :=
  ∀ (D : GlFoam.DrawnDiagram), D.IsUncoloured → ∀ σ : Equiv.Perm (Fin D.numCrossings),
    ∃ (u : GradedChainMap N D (renumber D σ) 0) (v : GradedChainMap N (renumber D σ) D 0)
      (q : ℤ), IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u ∧
      u.IsHomotopyInverse v ∧ TangleMaps.IsRootBalanced q u

/-- For a column apart from a disc over which the slices are in general position and whose rim
they cross transversally at no two points over one, there are drawings adapted to the column that,
with the crossings renumbered, are adapted to the disc and have one tangle in it. -/
def HasApartDrawings : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c x : ℝ × ℝ} {r r' s t : ℝ}
    {W W' : Canon.DrawnDiagram}, T.IsColumn x r' s t → T.IsSliceAt s W.link →
    T.IsSliceAt t W'.link → 0 < r → Disjoint (Canon.roundDisc c r) (Canon.roundDisc x r') →
    (∀ τ ∈ Icc s t, T.IsGenericOver τ (Canon.roundDisc c r)) →
    (∀ p ∈ T.carrier, p.2 ∈ Icc s t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ Canon.tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) →
    (∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc s t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        Canon.shadowPoint p = Canon.shadowPoint q → p = q) →
    ∀ K : T.ColumnCut x r' s t W.drawing W'.drawing,
      ∃ (A : Drawn W.link) (B : Drawn W'.link) (σ : Equiv.Perm (Fin A.diagram.numCrossings))
        (σ' : Equiv.Perm (Fin B.diagram.numCrossings)) (A₁ : Drawn W.link) (B₁ : Drawn W'.link)
        (o o' : ℝ × ℝ) (ρ ρ' : ℝ) (m m' n : ℕ),
        SectionsAdapted K s t A B o' ρ' n ∧ A₁.diagram = renumber A.diagram σ ∧
        B₁.diagram = renumber B.diagram σ' ∧ IsSelfAdapted c r A₁ o ρ m ∧
        IsSelfAdapted c r B₁ o ρ m' ∧ Disjoint (Canon.roundDisc o ρ) (Canon.roundDisc o' ρ') ∧
        SameInside (renumber A.diagram σ) (renumber B.diagram σ') (Canon.roundDisc o ρ) m m'

/-- **One drawing suffices.** -/
theorem IsRigidSlice.of_isRigidAt (hC : HasComparisons N) (hP : HasSelfTransport N)
    {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {B : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}
    (hcr : Adapted.CrossesRim (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) c r)
    (hB : IsSelfAdapted c r B o ρ m)
    (h : TangleMaps.IsRigidAt N B.diagram B.diagram (Canon.roundDisc o ρ) m
      ((1 - (N : ℤ)) * 0)) :
    IsRigidSlice N W c r := by
  intro A o' ρ' m' hA p f g hf hg hfb hgb
  obtain ⟨f', α, hf', hfb', hα, ef⟩ := hP hcr hA hB p f hf hfb
  obtain ⟨g', α', hg', hgb', hα', eg⟩ := hP hcr hA hB p g hg hgb
  obtain rfl := hC.unique W.drawing.generic hα hα'
  let i := comparisonIso hC W.drawing.generic A B
  have hi : α = i.hom :=
    hC.unique W.drawing.generic hα (isComparison_comparisonIso hC W.drawing.generic _ _)
  have e : FoamKom.homMk (X := B.kom N) (Y := B.kom N) f' = FoamKom.homMk g' :=
    FoamKom.homMk_eq_iff.2 (h p f' g' hf' hg' hfb' hgb')
  refine (FoamKom.homMk_eq_iff (X := A.kom N) (Y := A.kom N)).1 ?_
  rw [← Iso.cancel_iso_hom_right _ _ i, ← hi, ef, eg, e]

section Apart

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c x : ℝ × ℝ} {r r' s t : ℝ}
  {W W' : Canon.DrawnDiagram}

/-- **Rigidity passes a column apart from the disc** whose local morphism of degree zero is an
equivalence. -/
theorem IsRigidSlice.of_apart (hC : HasComparisons N) (hP : HasSelfTransport N)
    (hI : TangleMaps.HasInterchange N) (hR : HasRenumberEquivs N) (hD : HasApartDrawings)
    (hcol : T.IsColumn x r' s t) (hs : T.IsSliceAt s W.link) (ht : T.IsSliceAt t W'.link)
    (hr : 0 < r) (hdisj : Disjoint (Canon.roundDisc c r) (Canon.roundDisc x r'))
    (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ (Canon.roundDisc c r))
    (htrans : ∀ p ∈ T.carrier, p.2 ∈ Icc s t → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ Canon.tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc s t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        Canon.shadowPoint p = Canon.shadowPoint q → p = q)
    (K : T.ColumnCut x r' s t W.drawing W'.drawing) {φ : obj N W ⟶ obj N W'} [IsIso φ]
    (hφ : loc N K 0 φ) (h : IsRigidSlice N W c r) : IsRigidSlice N W' c r := by
  obtain ⟨A, B, σ, σ', A₁, B₁, o, o', ρ, ρ', m, m', n, hAB, eA, eB, hA₁, hB₁, hd, hsame⟩ :=
    hD hcol hs ht hr hdisj hgen htrans hinj K
  refine IsRigidSlice.of_isRigidAt hC hP
    (Adapted.crossesRim_of_rim hr htrans hinj (right_mem_Icc.2 hcol.lt.le) ht) hB₁ ?_
  obtain ⟨g, α, β, hg, ⟨q, -, -, hb⟩, hα, hβ, e⟩ := (locS_ends hcol hs ht).2 hφ A B o' ρ' n hAB
  obtain ⟨g₀, hg₀, hgh⟩ : ∃ g₀ : GradedChainMap N A.diagram B.diagram 0,
      TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') n g₀ ∧ FoamKom.IsHomotopic g₀ g := by
    have : ∀ {d' : ℤ} {g : GradedChainMap N A.diagram B.diagram d'}, d' = 0 →
        TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') n g →
        ∃ g₀ : GradedChainMap N A.diagram B.diagram 0,
          TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') n g₀ ∧ FoamKom.IsHomotopic g₀ g := by
      rintro _ g rfl hg
      exact ⟨g, hg, .refl g⟩
    exact this (mul_zero _) hg
  -- the class of the map at the drawings is invertible
  have hα' : α = (comparisonIso hC W.drawing.generic (drawn W) A).hom :=
    hC.unique W.drawing.generic hα (isComparison_comparisonIso hC W.drawing.generic _ _)
  have hβ' : β = (comparisonIso hC W'.drawing.generic (drawn W') B).hom :=
    hC.unique W'.drawing.generic hβ (isComparison_comparisonIso hC W'.drawing.generic _ _)
  subst hα' hβ'
  let i : A.kom N ≅ B.kom N := (comparisonIso hC W.drawing.generic (drawn W) A).symm ≪≫
    asIso φ ≪≫ comparisonIso hC W'.drawing.generic (drawn W') B
  have hgi : FoamKom.homMk (X := A.kom N) (Y := B.kom N) g₀ = i.hom := by
    rw [FoamKom.homMk_eq_iff.2 hgh]
    simp only [i, Iso.trans_hom, asIso_hom, Iso.symm_hom, e, Iso.inv_hom_id_assoc]
  obtain ⟨d', gi', hgi'⟩ := FoamKom.exists_homMk i.inv
  obtain ⟨gi, hinv⟩ := TangleMaps.exists_isHomotopyInverse_of_homMk g₀ gi'
    (by rw [hgi, hgi', Iso.hom_inv_id]) (by rw [hgi, hgi', Iso.inv_hom_id])
  obtain ⟨u, v, q₁, hu, huv, hub⟩ := hR A.diagram A.uncoloured σ
  obtain ⟨u', v', q₂, hu', huv', hub'⟩ := hR B.diagram B.uncoloured σ'
  have hag := hA₁.agree
  have hag' := hB₁.agree
  rw [eA] at hag
  rw [eB] at hag' ⊢
  refine TangleMaps.IsRigidAt.of_interchange hI A.uncoloured B.uncoloured hd hag hag' hsame hu
    hu' huv huv' hg₀ hinv hub hub'
    (TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hgh (hb rfl)) ?_
  rw [← eA]
  exact h A₁ o ρ m hA₁

end Apart

end FloerLinks.LocalMaps

end
