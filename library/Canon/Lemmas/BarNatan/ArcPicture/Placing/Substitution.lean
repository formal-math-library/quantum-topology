/-
Placing planar arc diagrams is placing their pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Arcs
import Canon.Lemmas.BarNatan.ArcPicture.Placing.OuterMarks
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Union
import Canon.Lemmas.BarNatan.ArcPicture.Realisation
import Canon.Lemmas.BarNatan.RegionSubstClass

/-!
# Placing planar arc diagrams is placing their pictures

## Main results

* `BarNatan.PlanarArcDiagram.isSubst_mk_iff_exists_isPlacing`: a planar arc diagram arises by
  placing diagrams into the holes of a diagram exactly when pictures of them do.
-/

namespace BarNatan

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ks : ι → ℕ}
  {k : ℕ} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {τ : (Σ i, κ i) ≃ ι'} {d : PlanarArcCode ι ks k} {e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

namespace ArcPicture

variable {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

/-- The record of a picture made by placing pictures into the holes of a picture is glued from
their records. -/
theorem IsPlacing.exists_isGluing (h : D.IsPlacing E τ F) (hd : D.IsRecord d)
    (he : ∀ i, (E i).IsRecord (e i)) (hf : F.IsRecord f) :
    ∃ J, PlanarArcCode.IsGluing d e τ f J := by
  obtain ⟨L, R, hd⟩ := hd
  choose L' R' he using he
  obtain ⟨L₁, R₁, hf⟩ := hf
  obtain ⟨J, hJ, hJ'⟩ := h.exists_regionMap hd he hf
  exact ⟨J, h.isGluing hd he hf hJ hJ'⟩

omit [Fintype ι'] [DecidableEq ι'] in
/-- Pictures can be placed into the holes of a picture, after a planar isotopy that moves their
ends. -/
theorem exists_isotopic_isPlacing (D : ArcPicture ι ks k)
    (E : ∀ i, ArcPicture (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃ E' F, (∀ i, (E i).Isotopic (E' i)) ∧ D.IsPlacing E' τ F := by
  choose E' hE' hE'' using fun i => (E i).exists_isotopic_angle_eq (D.angle_hole i)
    fun p => D.angle_mem _
  obtain ⟨F, hF⟩ := exists_isPlacing_of_angle_eq τ hE''
  exact ⟨E', F, hE', hF⟩

end ArcPicture

namespace PlanarArcDiagram

/-- **Placing planar arc diagrams into the holes of a planar arc diagram is placing their pictures
into the holes of its picture.** -/
theorem isSubst_mk_iff_exists_isPlacing :
    (mk d).IsSubst (fun i => mk (e i)) τ (mk f) ↔ ∃ (P : ArcPicture ι ks k) (Q : ∀ i, ArcPicture
      (κ i) (ls i) (ks i)) (R : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k),
        P.IsPlacing Q τ R ∧ P.IsRecord d ∧ (∀ i, (Q i).IsRecord (e i)) ∧ R.IsRecord f := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := ArcPicture.exists_picture d
    choose Q hQ using fun i => ArcPicture.exists_picture (e i)
    obtain ⟨Q', R, hQ', hR⟩ := P.exists_isotopic_isPlacing Q τ
    have hQ' i := (hQ' i).isRecord (hQ i)
    obtain ⟨r, hr⟩ := R.exists_isRecord
    have h' := isSubst_mk_iff.2 ⟨hR.toArcDiagram_eq hP hQ' hr, hR.exists_isGluing hP hQ' hr⟩
    exact ⟨P, Q', R, hR, hP, hQ', hr.of_iso (mk_eq_mk_iff.1 (h'.unique h))⟩
  · rintro ⟨P, Q, R, h, hP, hQ, hR⟩
    exact isSubst_mk_iff.2 ⟨h.toArcDiagram_eq hP hQ hR, h.exists_isGluing hP hQ hR⟩

end PlanarArcDiagram

end BarNatan
