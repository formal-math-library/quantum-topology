import Canon.FoamCategories.Webster.GapSkip
import Canon.FoamCategories.Webster.Proofs.PlacedBox

/-!
# The box of a cap among the strands above it

For a triple `w` of the strands above a cap and a gap `p` between two of them with the red
strands `0, …, j - 1` on its left, the box of the cap is placed in the gap. One strand next to the
gap slides across the box from one such frame to the next.

## Main definitions

* `FloerLinks.Webster.Stendhal.boxLabels`: the labels of the red ends of the box.
* `Canon.Stendhal.Triple.IsGap`: a place of the box.
* `FloerLinks.Webster.Stendhal.frame`: the placement of the box in a gap.
* `FloerLinks.Webster.Stendhal.frameKilled`: what is killed below the box in a gap, in the
  diagrams modulo
  violated ones.

## Main statements

* `FloerLinks.Webster.Stendhal.slide_mul_idem_frame`,
  `FloerLinks.Webster.Stendhal.slideBack_mul_idem_frame`: slides lead
  from a frame to its neighbour.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open FoamCat.Webster (gapSkip)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {l : ℕ} (Λ : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) {g ν : I →₀ ℕ}

/-- The labels of the two red ends of the box. -/
abbrev boxLabels : Fin 2 → I → ℕ := ![Λ j.castSucc, Λ j.succ]

/-- The position `p` of the triple `w` is a gap for the box: it has `j` red strands on its
left. -/
def _root_.Canon.Stendhal.Triple.IsGap (w : Triple ν l) (p : ℕ) : Prop :=
  p ≤ KLR.size ν + l ∧ redCount (w.1.take p) = j

variable {j}

/-- The box inserted in a gap. -/
def insertBox (w : Triple ν l) (p : ℕ) (z : Triple g 2) : Triple (ν + g) (l + 2) :=
  ⟨w.1.take p ++ z.1 ++ w.1.drop p, by
    rw [← Multiset.coe_add, ← Multiset.coe_add, add_right_comm, Multiset.coe_add,
      List.take_append_drop, w.2, z.2, map_add, Multiset.map_add, Multiset.replicate_add]
    abel⟩

/-- The strands of a box inserted in a gap. -/
@[simp] lemma insertBox_val (w : Triple ν l) (p : ℕ) (z : Triple g 2) :
    (insertBox w p z).1 = w.1.take p ++ z.1 ++ w.1.drop p := rfl

/-- The placement of the box in a gap. -/
def frame (g : I →₀ ℕ) {w : Triple ν l} {p : ℕ} (h : w.IsGap j p) :
    Placement (boxLabels Λ j) Λ g (ν + g) where
  Context := PUnit
  pre _ := w.1.take p
  post _ := w.1.drop p
  offset := p
  length_pre _ := by rw [List.length_take, Triple.length_eq]; exact min_eq_left h.1
  place _ z := insertBox w p z
  val_place _ _ := rfl
  place_inj c c' z z' he := by
    refine ⟨rfl, Triple.ext ?_⟩
    have := congrArg Triple.val he
    simpa using this
  label _ i := funext fun a => by
    rw [h.2]
    fin_cases i
    · exact redValue_fin (m' := j.castSucc) (by simp) a
    · exact redValue_fin (m' := j.succ) (by simp) a

variable {Λ}

/-- The idempotent of a frame of the box and a triple of the box. -/
lemma idem_frame {w : Triple ν l} {p : ℕ} (h : w.IsGap j p) (z : Triple g 2) :
    (frame Λ g h).idem P z = e P Λ (insertBox w p z) :=
  Finset.sum_eq_single PUnit.unit (fun _ _ hc => absurd rfl hc) (fun hc => absurd (Finset.mem_univ _) hc)

variable {P}

/-- A slide takes a strand from behind a block of strands to its front. -/
lemma slide_mul_e_cycle : ∀ (B : List (Option I)) (o : Option I) (W W' : Triple ν l)
    (l₁ l₂ : List (Option I)) {lam : Fin l → I → ℕ}, W.1 = l₁ ++ B ++ o :: l₂ →
    W'.1 = l₁ ++ o :: B ++ l₂ →
    slide P lam ν l₁.length B.length * e P lam W =
      e P lam W' * slide P lam ν l₁.length B.length := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro o W W' l₁ l₂ lam hW hW'
    obtain rfl : W = W' := Triple.ext (by simpa [hW] using hW'.symm)
    simp [slide]
  | append_singleton B b ih =>
    intro o W W' l₁ l₂ lam hW hW'
    have hs : (W.swap (l₁.length + B.length)).1 = l₁ ++ B ++ o :: b :: l₂ :=
      Triple.swap_val_append (l₁ := l₁ ++ B) (by simpa using hW) (by simp)
    rw [List.length_append, List.length_singleton, slide, mul_assoc, StendhalAlgebra.tau_mul_e,
      ← mul_assoc, ih o _ W' l₁ (b :: l₂) hs (by simpa using hW'), mul_assoc]

/-- A slide back takes a strand from the front of a block of strands to its back. -/
lemma slideBack_mul_e_cycle : ∀ (B : List (Option I)) (o : Option I) (W W' : Triple ν l)
    (l₁ l₂ : List (Option I)) {lam : Fin l → I → ℕ}, W.1 = l₁ ++ o :: B ++ l₂ →
    W'.1 = l₁ ++ B ++ o :: l₂ →
    slideBack P lam ν l₁.length B.length * e P lam W =
      e P lam W' * slideBack P lam ν l₁.length B.length := by
  intro B
  induction B using List.reverseRecOn with
  | nil =>
    intro o W W' l₁ l₂ lam hW hW'
    obtain rfl : W = W' := Triple.ext (by simpa [hW] using hW'.symm)
    simp [slideBack]
  | append_singleton B b ih =>
    intro o W W' l₁ l₂ lam hW hW'
    let W₁ := W'.swap (l₁.length + B.length)
    have hs : W₁.1 = l₁ ++ B ++ o :: b :: l₂ :=
      Triple.swap_val_append (l₁ := l₁ ++ B) (by simpa using hW') (by simp)
    rw [List.length_append, List.length_singleton, slideBack, mul_assoc,
      ih o W W₁ l₁ (b :: l₂) (by simpa using hW) hs, ← mul_assoc, StendhalAlgebra.tau_mul_e,
      Triple.swap_swap, mul_assoc]

/-- The strand on the right of a gap slides across the box to its left. -/
theorem slide_mul_idem_frame {w : Triple ν l} {p : ℕ} {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) (z : Triple g 2) :
    slide P Λ (ν + g) p (KLR.size g + 2) * (frame Λ g h).idem P z =
      (frame Λ g h').idem P z * slide P Λ (ν + g) p (KLR.size g + 2) := by
  rw [idem_frame, idem_frame, ← z.length_eq]
  obtain ⟨hp, hv⟩ := List.getElem?_eq_some_iff.1 ho
  have := slide_mul_e_cycle (P := P) (lam := Λ) z.1 o (insertBox w p z) (insertBox w (p + 1) z)
    (w.1.take p) (w.1.drop (p + 1))
    (by rw [insertBox_val, List.drop_eq_getElem_cons hp, hv])
    (by rw [insertBox_val, List.take_succ_eq_append_getElem hp, hv]; simp)
  rwa [List.length_take, min_eq_left hp.le] at this

/-- The strand on the left of a gap slides back across the box to its right. -/
theorem slideBack_mul_idem_frame {w : Triple ν l} {p : ℕ} {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) (z : Triple g 2) :
    slideBack P Λ (ν + g) p (KLR.size g + 2) * (frame Λ g h').idem P z =
      (frame Λ g h).idem P z * slideBack P Λ (ν + g) p (KLR.size g + 2) := by
  rw [idem_frame, idem_frame, ← z.length_eq]
  obtain ⟨hp, hv⟩ := List.getElem?_eq_some_iff.1 ho
  have := slideBack_mul_e_cycle (P := P) (lam := Λ) z.1 o (insertBox w (p + 1) z)
    (insertBox w p z) (w.1.take p) (w.1.drop (p + 1))
    (by rw [insertBox_val, List.take_succ_eq_append_getElem hp, hv]; simp)
    (by rw [insertBox_val, List.drop_eq_getElem_cons hp, hv])
  rwa [List.length_take, min_eq_left hp.le] at this

variable (P Λ j) in
/-- The diagrams that vanish modulo violated ones. -/
def violatedPart : Submodule k (StendhalAlgebra P Λ (ν + g)) :=
  LinearMap.ker (TensorProductAlgebra.ofStendhal P Λ (ν + g)).toLinearMap

variable (P Λ) in
/-- What is killed below the box in a gap, modulo violated diagrams, when `R` is killed in the
box. -/
def frameKilled (R : Set (StendhalAlgebra P (boxLabels Λ j) g)) {w : Triple ν l} {p : ℕ}
    (h : w.IsGap j p) : Submodule k (StendhalAlgebra P Λ (ν + g)) :=
  placedKilled (frame Λ g h) R ⊔ violatedPart P Λ

variable {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w w' : Triple ν l} {p p' : ℕ}
  {h : w.IsGap j p} {h' : w'.IsGap j p'} {f y : StendhalAlgebra P Λ (ν + g)}

/-- The span is stable on the right. -/
lemma mul_mem_frameKilled_right (hy : y ∈ frameKilled P Λ R h)
    (z : StendhalAlgebra P Λ (ν + g)) : y * z ∈ frameKilled P Λ R h := by
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [add_mul]
  refine Submodule.add_mem_sup (mul_mem_placedKilled_right h₁ z) ?_
  simp [violatedPart, LinearMap.mem_ker, show TensorProductAlgebra.ofStendhal P Λ _ y₂ = 0 from h₂]

/-- An element that maps what the placed box kills into what is killed maps all that is killed
there. -/
lemma mul_mem_frameKilled_of_placed
    (hf : ∀ y ∈ placedKilled (frame Λ g h) R, f * y ∈ placedKilled (frame Λ g h') R)
    (hy : y ∈ frameKilled P Λ R h) : f * y ∈ frameKilled P Λ R h' := by
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [mul_add]
  refine Submodule.add_mem_sup (hf _ h₁) ?_
  simp [violatedPart, LinearMap.mem_ker, show TensorProductAlgebra.ofStendhal P Λ _ y₂ = 0 from h₂]

/-- The strand on the right of a gap keeps what is killed. -/
theorem slide_mul_mem_frameKilled (hR : HasBlackEdges R) {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) (hy : y ∈ frameKilled P Λ R h) :
    slide P Λ (ν + g) p (KLR.size g + 2) * y ∈ frameKilled P Λ R h' :=
  mul_mem_frameKilled_of_placed (fun _ hz =>
    slide_mul_mem_placedKilled hR rfl (by omega) rfl rfl (slide_mul_idem_frame h h' ho) hz) hy

/-- The strand on the left of a gap keeps what is killed. -/
theorem slideBack_mul_mem_frameKilled (hR : HasBlackEdges R) {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) (hy : y ∈ frameKilled P Λ R h') :
    slideBack P Λ (ν + g) p (KLR.size g + 2) * y ∈ frameKilled P Λ R h :=
  mul_mem_frameKilled_of_placed (fun _ hz =>
    slideBack_mul_mem_placedKilled hR rfl (by omega) rfl rfl
      (slideBack_mul_idem_frame h h' ho) hz) hy

end FloerLinks.Webster.Stendhal

end
