/-
Blob complexes of plain and collared gluings along a part without boundary.
-/
import Canon.BlobComplex.BoundaryFields
import Canon.BlobComplex.DisjointUnion
import Canon.ChainFactorization.IntervalCategory
import Canon.Lemmas.ChainFactorization.Gluing.BlobNatural
import Canon.Lemmas.ChainFactorization.Gluing.CutOpen
import Canon.Lemmas.ChainFactorization.Gluing.CylinderMaps
import Canon.Lemmas.FieldTheoryResults.BlobGluing.CollarPush

/-!
# Plain and collared gluings along a closed seam

For `Y` without boundary the absorbed collar carries a split boundary value of `M ∪_Y M'` to the
one glued from the same parts on the collared gluing, and the two blob complexes are isomorphic.
For such `Y` the gluing formula therefore concerns the collared gluing alone.

## Main results

* `FieldTheoryResults.BlobGluing.exists_gluedBlobComplex_iso`: the comparison isomorphism.
* `FieldTheoryResults.BlobGluing.nonempty_homotopyEquiv_of_collared`: reduction to the collared gluing.
-/

open CategoryTheory BlobComplex BlobComplex.SystemOfFields

universe w

noncomputable section

namespace FieldTheoryResults.BlobGluing

/-- The two rests inside the boundary of a collared gluing. -/
def collaredRests {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (X : CollaredGluing p p') :
    p.rest.sum p'.rest → X.total.boundary :=
  Sum.elim
    (fun a => ⟨X.left (p.restIncl a).1, X.boundarySet_eq.ge (Or.inl (Or.inl ⟨a, rfl⟩))⟩)
    fun a => ⟨X.right (p'.restIncl a).1, X.boundarySet_eq.ge (Or.inl (Or.inr ⟨a, rfl⟩))⟩

/-- The boundary map of the identity keeps every boundary value. -/
theorem map_boundaryMap_refl {N k : ℕ} (S : SystemOfFields N) (X : Manifold (k + 1))
    (c : S.Field X.boundary) : S.map (Manifold.boundaryMap (Homeomorph.refl X)) c = c :=
  S.map_boundaryMap_eq_self (Homeomorph.refl X) (fun _ _ => rfl) c

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y} {p' : BoundaryPart M' Y}

/-- For `Y` without boundary a split boundary value `c` of the plain gluing comes from the
boundary value glued from the same parts on the collared gluing, and the blob complexes are
isomorphic. -/
theorem exists_gluedBlobComplex_iso (hY : Y.rim = ∅) (W : p.GluedAlong p')
    (X : CollaredGluing p p') {c : S.Field W.total.boundary} {cM : S.Field p.rest}
    {cM' : S.Field p'.rest} (hc : BoundaryPart.Splits W c cM cM') :
    ∃ c' : S.Field X.total.boundary,
      S.Assembles (collaredRests X) (S.sumEquiv _ _ (cM, cM')) c' ∧
        Nonempty (U.gluedBlobComplex X.total c' ≅ U.gluedBlobComplex W.total c) := by
  obtain ⟨e, hel, her⟩ := exists_homeo_absorbCollar hY W X
  obtain ⟨h, hh, hglue⟩ := hc
  let b := Manifold.boundaryMap e.symm
  refine ⟨S.map b c, ?_, ?_⟩
  · refine (Assembles.comp_homeo b ⟨h, fun _ => rfl, hglue⟩).congr_map fun r => ?_
    apply Subtype.ext
    show e.symm (h.proj r).1 = _
    rw [hh]
    rcases r with a | a
    · exact e.symm_apply_eq.2 (hel a).symm
    · exact e.symm_apply_eq.2 (her a).symm
  · have hc₁ : S.map (Manifold.boundaryMap e) (S.map b c) = c := by
      rw [← S.map_trans, show b.trans (Manifold.boundaryMap e) = Homeomorph.refl _ from
        Homeomorph.ext fun x => Subtype.ext (e.apply_symm_apply x.1), S.map_refl]
    exact ⟨{
      hom := U.blobMap e (S.map b c) c hc₁
      inv := U.blobMap e.symm c (S.map b c) rfl
      hom_inv_id := (U.blobMap_comp e e.symm (Homeomorph.refl _)
        (fun x => (e.symm_apply_apply x).symm) _ _ _ hc₁ rfl
          (map_boundaryMap_refl S _ _)).symm.trans (U.blobMap_refl' _ (fun _ => rfl) _ _)
      inv_hom_id := (U.blobMap_comp e.symm e (Homeomorph.refl _)
        (fun x => (e.apply_symm_apply x).symm) _ _ _ rfl hc₁
          (map_boundaryMap_refl S _ _)).symm.trans (U.blobMap_refl' _ (fun _ => rfl) _ _) }⟩

/-- For `Y` without boundary the gluing formula follows from its form on the collared gluing,
where the boundary value is the one glued from the two rests. -/
theorem nonempty_homotopyEquiv_of_collared (hY : Y.rim = ∅) (W : p.GluedAlong p')
    (X : CollaredGluing p p') {c : S.Field W.total.boundary} {cM : S.Field p.rest}
    {cM' : S.Field p'.rest} (hc : BoundaryPart.Splits W c cM cM')
    (T : ChainComplex (ModuleCat.{w} K) ℕ)
    (hX : ∀ c' : S.Field X.total.boundary,
      S.Assembles (collaredRests X) (S.sumEquiv _ _ (cM, cM')) c' →
        Nonempty (HomotopyEquiv (U.gluedBlobComplex X.total c') T)) :
    Nonempty (HomotopyEquiv (U.gluedBlobComplex W.total c) T) := by
  obtain ⟨c', hc', ⟨i⟩⟩ := exists_gluedBlobComplex_iso U hY W X hc
  obtain ⟨E⟩ := hX c' hc'
  exact ⟨(HomotopyEquiv.ofIso i.symm).trans E⟩

end FieldTheoryResults.BlobGluing

end
