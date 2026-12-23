/-
The two halves of the composite of two decorated bordisms.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.AttachCylinder
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence

/-!
# A composite of decorated bordisms as the union of two bordisms

The complex of a composite holds both bordisms as subcomplexes with a cylinder between them.

## Main definitions

* `FieldTheoryResults.RTDefect.leftPoint`, `FieldTheoryResults.RTDefect.rightPoint`: the two bordisms in a composite.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

section General

variable {n c c' c'' : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
  {Q : StratifiedComplex L c'} {R : StratifiedComplex L c''} {f g : ℕ → ℕ}

/-- Carrying a point along two markings in succession. -/
theorem markedPoint_markedPoint (hf : Set.InjOn f P.vertices)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (hg : Set.InjOn g Q.vertices)
    (hgs : ∀ s ∈ Q.faces, s.image g ∈ R.faces) (hgf : Set.InjOn (g ∘ f) P.vertices)
    (hgfs : ∀ s ∈ P.faces, s.image (g ∘ f) ∈ R.faces) (z : P.Space) :
    markedPoint hg hgs (markedPoint hf hfs z) = markedPoint hgf hgfs z :=
  Subtype.ext (markPoint_markPoint fun v _ hne => subset_vertexFinset
    (hfs _ z.2.2.2.1) (mem_image_of_mem f ((ne_zero_iff_mem_support z v).1 hne)))

/-- A point whose support lies in a marked simplex is a marked point. -/
theorem exists_markedPoint_eq (hf : Set.InjOn f P.vertices)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (x : Q.Space) {t : Finset ℕ} (ht : t ∈ P.faces)
    (hx : Q.support x.1 ⊆ t.image f) : ∃ z, markedPoint hf hfs z = x := by
  classical
  have hinj : Set.InjOn f t := hf.mono (coe_subset_vertices ht)
  obtain ⟨hxt, hsum⟩ := eq_markPoint_of_support x (hfs t ht) hx hinj
  let w : ℕ → ℝ := fun v => if v ∈ t then x.1 (f v) else 0
  have hw : ∀ v ∈ t, w v = x.1 (f v) := fun v hv => if_pos hv
  have hwP : w ∈ P.points := mem_points_of_mem_faces ht
    (fun v => by
      simp only [w]
      split_ifs
      exacts [x.2.1 _, le_rfl])
    (fun v hv => if_neg hv) ((sum_congr rfl hw).trans hsum)
  refine ⟨⟨w, hwP⟩, Subtype.ext ?_⟩
  show markPoint f P.vertexFinset w = x.1
  rw [hxt]
  funext p
  refine (sum_subset (filter_subset_filter _ (subset_vertexFinset ht)) fun v hv hv' => ?_).symm
    |>.trans (sum_congr rfl fun v hv => hw v (mem_filter.1 hv).1)
  exact if_neg fun hvt => hv' (mem_filter.2 ⟨hvt, (mem_filter.1 hv).2⟩)

/-- A point of a subcomplex and of the complex with the same coordinates have one support. -/
theorem support_eq_of_val_eq {Q' : StratifiedComplex L c} (x : P.Space) (y : Q'.Space)
    (h : x.1 = y.1) : P.support x.1 = Q'.support y.1 :=
  Finset.ext fun v => by rw [← ne_zero_iff_mem_support x, ← ne_zero_iff_mem_support y, h]

end General

variable {n : ℕ} {D : DefectData.{u} n} {M N K : DefectObj D}

open Prebordism

/-- The simplices of the incoming end of a decorated bordism. -/
theorem image_inMap_mem_faces (W : DefectBordism M N) :
    ∀ s ∈ M.complex.faces, s.image W.inMap ∈ W.complex.faces := fun _ hs =>
  image_in_mem_faces W.hasEnds hs

/-- The simplices of the outgoing end of a decorated bordism. -/
theorem image_outMap_mem_faces (W : DefectBordism M N) :
    ∀ s ∈ N.complex.faces, s.image W.outMap ∈ W.complex.faces := fun _ hs =>
  image_out_mem_faces W.hasEnds hs

/-- The simplices of the first bordism in a composite. -/
theorem image_left_mem_comp (W : DefectBordism M N) (V : DefectBordism N K) :
    ∀ s ∈ W.complex.faces, s.image (3 * ·) ∈ (W.comp V).complex.faces := fun s hs =>
  ((Sub.union_left _ _).trans (Sub.union_left _ _)).mem_faces
    ((mem_faces_map (P := W.complex) (injOn_three _)).2 ⟨s, hs, rfl⟩)

/-- The simplices of the second bordism in a composite. -/
theorem image_right_mem_comp (W : DefectBordism M N) (V : DefectBordism N K) :
    ∀ s ∈ V.complex.faces, s.image (3 * · + 2) ∈ (W.comp V).complex.faces := fun s hs => by
  have h := meet_right W.hasEnds V.hasEnds
  exact (Sub.union_right h.label_eq h.orient_eq).mem_faces
    ((mem_faces_map (P := V.complex) (injOn_three_add_two _)).2 ⟨s, hs, rfl⟩)

/-- The first bordism in a composite. -/
def leftPoint (W : DefectBordism M N) (V : DefectBordism N K) :
    W.complex.Space → (W.comp V).complex.Space :=
  markedPoint (injOn_three _) (image_left_mem_comp W V)

/-- The second bordism in a composite. -/
def rightPoint (W : DefectBordism M N) (V : DefectBordism N K) :
    V.complex.Space → (W.comp V).complex.Space :=
  markedPoint (injOn_three_add_two _) (image_right_mem_comp W V)

end FieldTheoryResults.RTDefect

end
