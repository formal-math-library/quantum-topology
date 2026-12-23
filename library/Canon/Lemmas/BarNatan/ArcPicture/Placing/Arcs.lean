/-
The wiring diagram of a picture that is put together from pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.PlacedLoops

/-!
# The wiring diagram of the result

Pictures `E i` are placed into the holes of a picture `D`.  The wiring diagram of the result is the
composite of their wiring diagrams: those of the `E i` are placed into the holes of that of `D`.

## Main results

* `BarNatan.ArcPicture.IsPlacing.toArcDiagram_eq`: the wiring diagram of the result.
-/

open Set Metric Jordan

noncomputable section

namespace BarNatan

namespace ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

/-- The marked points of the result are those marked points of the pictures that are no seams. -/
theorem IsPlacing.mark_eq_seamMark (h : D.IsPlacing E τ F)
    (x : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) :
    F.mark x = seamMark D E (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm
      (ks := fun x : Σ i, κ i => ls x.1 x.2) τ x)) := by
  rcases x with q | ⟨c, p⟩
  exacts [h.mark_outer q, h.mark_hole c p]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι']
  [DecidableEq ι'] {d : PlanarArcCode ι ks k} {e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
  {L' : ∀ i, Fin (e i).toArcDiagram.loops → Set ℂ} {R' : ∀ i, Fin (e i).regions → Set ℂ}
  {L₁ : Fin f.toArcDiagram.loops → Set ℂ} {R₁ : Fin f.regions → Set ℂ}

/-- The arcs of the result join the marked points that the composite of the wiring diagrams
pairs. -/
theorem IsPlacing.pair_eq (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (hf : F.IsNumbering f L₁ R₁)
    (x : ArcEnd ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) : f.toArcDiagram.pair x =
      ((d.toArcDiagram.subst fun i => (e i).toArcDiagram).reindex τ).pair x := by
  have hK := fun i => (he i).pair
  obtain ⟨A, hA, h₁⟩ := hf.pair x
  have h₂ := isArc_seamCurve h.angle_eq hd.pair hK (ArcDiagram.substSeam_substIncl
    (ArcDiagram.reindexEndSymm (ks := fun x : Σ i, κ i => ls x.1 x.2) τ x))
  rw [← h.mark_eq_seamMark, ← ArcDiagram.substIncl_subst_pair] at h₂
  obtain rfl := F.disjoint_arcs.elim_set hA (h.arcs_eq hd.pair hK ▸ .inr ⟨_, rfl⟩) _ h₁.left_mem
    h₂.left_mem
  refine F.mark_injective (((h₁.symm.left_eq_or h₂).resolve_left h₁.ne.symm).trans ?_)
  rw [h.mark_eq_seamMark]
  exact congrArg (fun y => seamMark D E (ArcDiagram.substIncl y))
    (ArcDiagram.reindexEndSymm_reindexEnd τ _).symm

/-- The closed arcs of the result are those of the pictures and the closed curves that appear when
the pictures are placed into the holes. -/
theorem IsPlacing.loops_eq (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
    (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (hf : F.IsNumbering f L₁ R₁) :
    f.toArcDiagram.loops = (d.toArcDiagram.subst fun i => (e i).toArcDiagram).loops := by
  have h₁ := bijOn_placedLoop h.angle_eq hd.pair (fun i => (he i).pair) hd.closed_arcs
    fun i => (he i).closed_arcs
  rw [← h.arcs_eq hd.pair fun i => (he i).pair] at h₁
  have := hf.closed_arcs.ncard_eq.trans h₁.ncard_eq.symm
  simpa [ncard_univ, Nat.card_sum, Nat.card_eq_fintype_card, ArcDiagram.subst, add_assoc] using this

/-- **The wiring diagram of the result.** -/
theorem IsPlacing.toArcDiagram_eq (h : D.IsPlacing E τ F) (hd : D.IsRecord d)
    (he : ∀ i, (E i).IsRecord (e i)) (hf : F.IsRecord f) :
    f.toArcDiagram = (d.toArcDiagram.subst fun i => (e i).toArcDiagram).reindex τ := by
  obtain ⟨L, R, hd⟩ := hd
  choose L' R' he using he
  obtain ⟨L₁, R₁, hf⟩ := hf
  exact ArcDiagram.eq_of_pair_eq (h.pair_eq hd he hf) (h.loops_eq hd he hf)

end ArcPicture

end BarNatan
