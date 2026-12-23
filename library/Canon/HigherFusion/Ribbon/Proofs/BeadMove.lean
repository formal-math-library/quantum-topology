import Canon.HigherFusion.Ribbon.Proofs.BeadHeightGerms
import Canon.HigherFusion.Ribbon.Proofs.BeadLevels
import Canon.HigherFusion.Ribbon.Proofs.BeadRelabel
import Canon.HigherFusion.Ribbon.Proofs.BeadConfined
import Canon.HigherFusion.Ribbon.Proofs.FaceCollapse
import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.SmallInnerEnds

/-!
# First moves towards smooth tangles with beads

A family of tangles with beads over an extended simplex, smooth on some faces, deforms keeping
those faces to one with germs of heights near them and with smooth intervals: a collar is
collapsed onto the faces, the outer ends are moved by affine changes of time and the inner ends
away from the beads.

## Main definitions

* `HigherFusion.Bead.IsKeptMove`: a deformation of bead families keeping some faces.

## Main results

* `HigherFusion.Bead.exists_collapsed`
* `HigherFusion.Bead.exists_smoothIntervals`
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c l : ℕ}
  {F : Finset (Fin (l + 1))} {v w : ExtSimplex l → TangMember (beadPlane S) K}
  {W W' : ExtSimplex l × I → TangMember (beadPlane S) K}

/-- A deformation of families with beads from `v` to `w` keeping the hyperplanes of the faces
opposite to the vertices in `F`. -/
structure IsKeptMove (c : ℕ) (F : Finset (Fin (l + 1))) (v w : ExtSimplex l →
    TangMember (beadPlane S) K) (W : ExtSimplex l × I → TangMember (beadPlane S) K) : Prop where
  isBeadFamily : IsBeadFamily c W
  start : ∀ s, W (s, 0) = v s
  stop : ∀ s, W (s, 1) = w s
  keep : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s

/-- The end of a kept move is a family with beads. -/
theorem IsKeptMove.isBeadFamily_stop (h : IsKeptMove c F v w W) : IsBeadFamily c w := by
  rw [← funext h.stop]
  exact h.isBeadFamily.comp ⟨fun s ↦ (s, 1), by fun_prop⟩

/-- Over the faces the end is the start. -/
theorem IsKeptMove.stop_eq (h : IsKeptMove c F v w W) {j : Fin (l + 1)} (hj : j ∈ F)
    {s : ExtSimplex l} (hs : s.1 j = 0) : w s = v s :=
  (h.stop s).symm.trans (h.keep j hj s 1 hs)

/-- Two kept moves compose. -/
theorem IsKeptMove.trans (h : IsKeptMove c F v w W) {u : ExtSimplex l →
    TangMember (beadPlane S) K} (h' : IsKeptMove c F w u W') :
    ∃ W'', IsKeptMove c F v u W'' := by
  obtain ⟨W'', hW, hW0, hW1, hmem⟩ := exists_concat
    (IsFam := fun _ _ x ↦ IsBeadFamily c x) (fun h φ ↦ h.comp φ) (gluesFamilies_beadModel S c)
    h.isBeadFamily h'.isBeadFamily fun s ↦ (h'.start s).trans (h.stop s).symm
  refine ⟨W'', hW, fun s ↦ (hW0 s).trans (h.start s), fun s ↦ (hW1 s).trans (h'.stop s),
    fun j hj s t hs ↦ ?_⟩
  obtain ⟨t', e | e⟩ := hmem s t <;> rw [e]
  · exact h.keep j hj s t' hs
  · exact (h'.keep j hj s t' hs).trans (h.stop_eq hj hs)

/-- The end of a kept move is smooth where the start is on the faces. -/
theorem IsKeptMove.isSmoothOnFaces (h : IsKeptMove c F v w W)
    (hF : IsSmoothOnFaces 1 F fun s ↦ (v s).base) : IsSmoothOnFaces 1 F fun s ↦ (w s).base :=
  hF.congr fun _ hj _ hs ↦ congrArg TangMember.base (h.stop_eq hj hs)

/-- A smooth height gives germs of heights. -/
theorem IsSmoothHeight.hasHeightGerms {m : ℕ} {u : ExtSimplex m → TangMember (beadPlane S) K}
    (hu : IsSmoothHeight c u) : HasHeightGerms c u := fun p hp ↦ by
  obtain ⟨N, H, hN, hpN, hH, hHu⟩ := hu p hp
  have hc : Continuous fun q : Times × ExtSimplex m ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ⟨{q | (q.1, q.2.1) ∈ N}, fun q ↦ H (q.1, q.2.1), hN.preimage hc, hpN,
    (isSmoothAlongFibres_of_contDiffOn hN hH).pullback continuous_subtype_val, hHu⟩

/-- **A collapsed collar.** A family smooth on some faces deforms, keeping them, to one with germs
of heights near them. -/
theorem exists_collapsed (hv : IsBeadFamily c v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothBeadFamily c (v ∘ ExtSimplex.map f)) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _) (U : Set (ExtSimplex l)),
      IsKeptMove c F v w W ∧ IsRoomyFamily (fun s ↦ (w s).base) ∧ IsOpen U ∧
      (∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → s ∈ U) ∧
      HasHeightGerms c fun s : U ↦ w s := by
  obtain ⟨r, U, hU, hFU, hr0, hrF, hrU⟩ := ExtSimplex.exists_faceCollapse F
  let rend : C(ExtSimplex l, ExtSimplex l) := r.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  refine ⟨v ∘ rend, v ∘ r, U, ⟨hv.comp r, fun s ↦ congrArg v (hr0 s), fun s ↦ rfl,
    fun j hj s t hs ↦ congrArg v (hrF j hj s t hs)⟩, hr.comp rend, hU, hFU, ?_⟩
  let C : F → Set U := fun j ↦ {s | (rend s.1).1 j = 0}
  refine HasHeightGerms.of_closedCover
    ((hv.comp rend).isTangFamily.comp ⟨Subtype.val, continuous_subtype_val⟩) C
    (fun j ↦ isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp
      (rend.continuous.comp continuous_subtype_val))) continuous_const)
    (fun s ↦ by
      obtain ⟨j, hj, h⟩ := hrU s.1 s.2
      exact ⟨⟨j, hj⟩, h⟩) fun ⟨j, hj⟩ ↦ ?_
  rcases l with _ | l'
  · intro p _
    exact absurd ((rend p.2.1.1).2.symm.trans ((Fin.sum_univ_one _).trans
      (Fin.fin_one_eq_zero j ▸ p.2.2))) one_ne_zero
  let f := (Fin.succAboveOrderEmb j).toOrderHom
  have hj' : j ∉ range f := fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi
  choose ι hι hιc using fun x : C ⟨j, hj⟩ ↦
    ExtSimplex.exists_map_eq (Fin.succAboveOrderEmb j).injective (rend x.1.1) fun i hi ↦ by
      obtain rfl : i = j := by
        by_contra h
        exact hi (Fin.exists_succAbove_eq h)
      exact x.2
  have hιcont : Continuous ι := by
    refine continuous_induced_rng.2 ?_
    rw [show Subtype.val ∘ ι = fun x i ↦ (rend x.1.1).1 (j.succAbove i) from funext hιc]
    exact continuous_pi fun i ↦ (continuous_apply _).comp (continuous_subtype_val.comp
      (rend.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have h := (hF j hj l' f hj').2.2.hasHeightGerms.comp ⟨ι, hιcont⟩
  rwa [show (v ∘ ExtSimplex.map f) ∘ (⟨ι, hιcont⟩ : C(C ⟨j, hj⟩, ExtSimplex l')) =
    fun x : C ⟨j, hj⟩ ↦ v (rend x.1.1) from funext fun x ↦ congrArg v (hι x)] at h

/-- **Smooth intervals.** A family with germs of heights over a set of parameters deforms, keeping
faces on which it is smooth, to one with the same and with smooth intervals. -/
theorem exists_smoothIntervals (hv : IsBeadFamily c v) (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : IsSmoothOnFaces 1 F fun s ↦ (v s).base) {U : Set (ExtSimplex l)}
    (hg : HasHeightGerms c fun s : U ↦ v s) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _), IsKeptMove c F v w W ∧
      IsRoomyFamily (fun s ↦ (w s).base) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (w s).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (w s).base.hi i j) ∧
      HasHeightGerms c fun s : U ↦ w s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ :=
    exists_smoothOuterEnds hv.isTangFamily.isMemberFamily hr hF
  let W₁ : ExtSimplex l × I → TangMember (beadPlane S) K := fun q ↦
    (v q.1).affineTime (a q) (b q)
  let v₁ : ExtSimplex l → TangMember (beadPlane S) K := fun s ↦ W₁ (s, 1)
  have hM₁ : IsKeptMove c F v v₁ W₁ :=
    { isBeadFamily := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
      start := fun s ↦ by
        change (v s).affineTime (a (s, 0)) (b (s, 0)) = v s
        rw [(hab0 s).1, (hab0 s).2, TangMember.affineTime_one]
      stop := fun s ↦ rfl
      keep := fun j hj s t hs ↦ by
        change (v s).affineTime (a (s, t)) (b (s, t)) = v s
        rw [(habF j hj s t hs).1, (habF j hj s t hs).2, TangMember.affineTime_one] }
  have hv₁ := hM₁.isBeadFamily_stop
  have hg₁ : HasHeightGerms c fun s : U ↦ v₁ s :=
    hg.affineTime (a.comp ⟨fun s : U ↦ (s.1, 1), by fun_prop⟩)
      (b.comp ⟨fun s : U ↦ (s.1, 1), by fun_prop⟩) fun s ↦ ha _
  obtain ⟨B, hB, hB0, hBr, hBs, hBpart, hBF, hBC⟩ := exists_smoothInnerEnds_keeping
    hv₁.isTangFamily.isMemberFamily h₁r (hM₁.isSmoothOnFaces hF) h₁s
    (fun s μ ↦ AvoidsIntervals c (⟨μ, (v₁ s).label⟩ : TangMember (beadPlane S) K))
    (fun P _ _ _ _ φ μ hμ _ ↦ isOpen_setOf_avoidsIntervals (hv₁.isTangFamily.comp φ)
      (fun p ↦ hv₁.avoidsIntervals (φ p)) hμ)
    fun s ↦ hv₁.avoidsIntervals s
  let W₂ : ExtSimplex l × I → TangMember (beadPlane S) K := fun q ↦ ⟨B q, (v₁ q.1).label⟩
  have hM₂ : IsKeptMove c F v₁ (fun s ↦ W₂ (s, 1)) W₂ :=
    { isBeadFamily := (hv₁.comp ⟨Prod.fst, continuous_fst⟩).congr_part hB hBpart hBC
      start := fun s ↦ TangMember.ext (hB0 s) rfl
      stop := fun s ↦ rfl
      keep := fun j hj s t hs ↦ TangMember.ext (hBF j hj s t hs) rfl }
  obtain ⟨W, hW⟩ := hM₁.trans hM₂
  refine ⟨_, W, hW, hBr.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hBs, fun p hp ↦ ?_⟩
  have hp' : p ∈ timesTotal fun s : U ↦ v₁ s := by
    change inclLinear (2 + 1) 0 p.1 ∈ (v₁ p.2).base.union
    have h : inclLinear (2 + 1) 0 p.1 ∈ (B (p.2.1, 1)).union := hp
    rwa [FamilyMember.union, hBpart] at h
  obtain ⟨N, H, hN, hpN, hH, hHv⟩ := hg₁ p hp'
  exact ⟨N, H, hN, hpN, hH, fun q hq ↦ isHeight_congr_label rfl (hHv q hq)⟩

end HigherFusion.Bead

end
