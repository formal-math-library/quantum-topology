/-
Homology of a translation invariant cosheaf of complexes on boxes and box-star open sets.
-/
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Translation invariant cosheaves of complexes are locally constant

A cosheaf of complexes on `ι → ℝ` is written as a family of submodules `K U` of one module with
a differential `d`. If translating a closed element of a box along an axis gives a homologous
element in the swept box, then the inclusions of boxes induce isomorphisms in homology: the
Mayer–Vietoris sequence of a box and its translate shows surjectivity, then injectivity. By
induction over finite unions of boxes through one point the same follows for every connected open
set that is star shaped for boxes about one of its points.
-/

open Set Filter Topology

namespace BoxCosheaf

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The inclusion `A ≤ B` of subcomplexes of `(M, d)` induces an isomorphism in homology. -/
structure IsQuasiInclusion (d : M →ₗ[R] M) (A B : Submodule R M) : Prop where
  le : A ≤ B
  surj : ∀ b ∈ B, d b = 0 → ∃ a ∈ A, d a = 0 ∧ ∃ w ∈ B, b - a = d w
  inj : ∀ a ∈ A, d a = 0 → ∀ w ∈ B, d w = a → ∃ u ∈ A, d u = a

namespace IsQuasiInclusion

variable {d : M →ₗ[R] M} {A B C : Submodule R M}

/-- The identity inclusion is a quasi-isomorphism. -/
theorem refl (A : Submodule R M) : IsQuasiInclusion d A A :=
  ⟨le_rfl, fun b hb h => ⟨b, hb, h, 0, zero_mem _, by simp⟩, fun _ _ _ w hw h => ⟨w, hw, h⟩⟩

/-- Composites of quasi-isomorphic inclusions are quasi-isomorphic inclusions. -/
theorem trans (h : IsQuasiInclusion d A B) (h' : IsQuasiInclusion d B C) :
    IsQuasiInclusion d A C := by
  refine ⟨h.le.trans h'.le, fun c hc hd => ?_, fun a ha hd w hw hwa => ?_⟩
  · obtain ⟨b, hb, hdb, w, hw, hcb⟩ := h'.surj c hc hd
    obtain ⟨a, ha, hda, w', hw', hba⟩ := h.surj b hb hdb
    exact ⟨a, ha, hda, w + w', add_mem hw (h'.le hw'),
      by rw [map_add, ← hcb, ← hba]; abel⟩
  · obtain ⟨u, hu, hua⟩ := h'.inj a (h.le ha) hd w hw hwa
    exact h.inj a ha hd u hu hua

/-- If the composite and the first inclusion are quasi-isomorphisms, so is the second. -/
theorem cancel_left (h : IsQuasiInclusion d A B) (h' : IsQuasiInclusion d A C) (hBC : B ≤ C) :
    IsQuasiInclusion d B C := by
  refine ⟨hBC, fun c hc hd => ?_, fun b hb hd w hw hwb => ?_⟩
  · obtain ⟨a, ha, hda, hex⟩ := h'.surj c hc hd
    exact ⟨a, h.le ha, hda, hex⟩
  · obtain ⟨a, ha, hda, u, hu, hba⟩ := h.surj b hb hd
    have hw' : d (w - u) = a := by rw [map_sub, hwb, ← hba]; abel
    obtain ⟨v, hv, hva⟩ := h'.inj a ha hda (w - u) (sub_mem hw (hBC hu)) hw'
    exact ⟨u + v, add_mem hu (h.le hv), by rw [map_add, hva, ← hba]; abel⟩

/-- If the composite and the second inclusion are quasi-isomorphisms, so is the first. -/
theorem cancel_right (h : IsQuasiInclusion d B C) (h' : IsQuasiInclusion d A C) (hAB : A ≤ B) :
    IsQuasiInclusion d A B := by
  refine ⟨hAB, fun b hb hd => ?_, fun a ha hd w hw hwa => ?_⟩
  · obtain ⟨a, ha, hda, w, hw, hba⟩ := h'.surj b (h.le hb) hd
    obtain ⟨u, hu, hub⟩ := h.inj (b - a) (sub_mem hb (hAB ha)) (by simp [hd, hda]) w hw hba.symm
    exact ⟨a, ha, hda, u, hu, hub.symm⟩
  · exact h'.inj a ha hd w (h.le hw) hwa

/-- Mayer–Vietoris: if `A ⊓ B` is quasi-isomorphic to `B` then `A` is to `A ⊔ B`. -/
theorem sup_of_inf (hA : ∀ a ∈ A, d a ∈ A) (hB : ∀ b ∈ B, d b ∈ B) (hd : ∀ x, d (d x) = 0)
    (h : IsQuasiInclusion d (A ⊓ B) B) : IsQuasiInclusion d A (A ⊔ B) := by
  refine ⟨le_sup_left, fun b hb hdb => ?_, fun a ha _ w hw hwa => ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hb
    rw [map_add] at hdb
    have hdq : d q ∈ A ⊓ B :=
      ⟨by rw [eq_neg_of_add_eq_zero_right hdb]; exact neg_mem (hA p hp), hB q hq⟩
    obtain ⟨u, hu, huq⟩ := h.inj (d q) hdq (hd q) q hq rfl
    obtain ⟨z, hz, hdz, w, hw, hqz⟩ := h.surj (q - u) (sub_mem hq hu.2) (by simp [huq])
    refine ⟨p + u + z, add_mem (add_mem hp hu.1) hz.1, ?_, w, Submodule.mem_sup_right hw, ?_⟩
    · simp [map_add, huq, hdz, hdb]
    · rw [← hqz]; abel
  · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add] at hwa
    have hw₂' : d w₂ ∈ A ⊓ B :=
      ⟨by rw [eq_sub_of_add_eq' hwa]; exact sub_mem ha (hA w₁ hw₁), hB w₂ hw₂⟩
    obtain ⟨u, hu, huw⟩ := h.inj (d w₂) hw₂' (hd w₂) w₂ hw₂ rfl
    exact ⟨w₁ + u, add_mem hw₁ hu.1, by rw [map_add, huw, hwa]⟩

end IsQuasiInclusion

variable {ι : Type*}

/-- The open box with lower corner `lo` and upper corner `hi`. -/
def box (lo hi : ι → ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Ioo (lo i) (hi i)

/-- A point lies in a box when each coordinate lies between those of the corners. -/
theorem mem_box {lo hi x : ι → ℝ} : x ∈ box lo hi ↔ ∀ i, lo i < x i ∧ x i < hi i := by
  simp [box]

/-- Boxes are open. -/
theorem isOpen_box [Finite ι] (lo hi : ι → ℝ) : IsOpen (box lo hi) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- Boxes grow with their corners. -/
theorem box_subset_box {lo hi lo' hi' : ι → ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    box lo hi ⊆ box lo' hi' :=
  fun _ hx => mem_box.2 fun i =>
    ⟨(hl i).trans_lt (mem_box.1 hx i).1, (mem_box.1 hx i).2.trans_le (hh i)⟩

/-- The intersection of two boxes is a box. -/
theorem box_inter_box (lo hi lo' hi' : ι → ℝ) :
    box lo hi ∩ box lo' hi' = box (lo ⊔ lo') (hi ⊓ hi') := by
  simp only [box, ← Set.pi_inter_distrib, Ioo_inter_Ioo]
  rfl

/-- A family `K` of subcomplexes indexed by open sets is a **compactly supported cosheaf of
complexes**: it turns intersections and unions of two opens into meets and joins, and each
element has a compact support. -/
structure IsCompactCosheaf (d : M →ₗ[R] M) (K : Set (ι → ℝ) → Submodule R M) : Prop where
  d_d : ∀ x, d (d x) = 0
  d_mem : ∀ U, IsOpen U → ∀ a ∈ K U, d a ∈ K U
  inter : ∀ U V, IsOpen U → IsOpen V → K (U ∩ V) = K U ⊓ K V
  union : ∀ U V, IsOpen U → IsOpen V → K (U ∪ V) = K U ⊔ K V
  compact : ∀ U, IsOpen U → ∀ a ∈ K U,
    ∃ C ⊆ U, IsCompact C ∧ ∀ V, IsOpen V → C ⊆ V → a ∈ K V

/-- Translations along the axes are homologically trivial: `T i t` is a chain map that takes
the elements of a box to those of its translate and each closed element to one homologous to it
in the swept box. -/
structure IsTranslationTrivial [DecidableEq ι] (d : M →ₗ[R] M)
    (K : Set (ι → ℝ) → Submodule R M) (T : ι → ℝ → M →ₗ[R] M) : Prop where
  map_d : ∀ i t x, T i t (d x) = d (T i t x)
  map_mem : ∀ i t lo hi, ∀ a ∈ K (box lo hi),
    T i t a ∈ K (box (Function.update lo i (lo i + t)) (Function.update hi i (hi i + t)))
  sub_mem : ∀ i t lo hi, ∀ a ∈ K (box lo hi), d a = 0 →
    ∃ w ∈ K (box (Function.update lo i (min (lo i) (lo i + t)))
      (Function.update hi i (max (hi i) (hi i + t)))), T i t a - a = d w

namespace IsCompactCosheaf

variable {d : M →ₗ[R] M} {K : Set (ι → ℝ) → Submodule R M}

/-- A cosheaf is monotone on open sets. -/
theorem mono (h : IsCompactCosheaf d K) {U V : Set (ι → ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) : K U ≤ K V := by
  rw [← inter_eq_left.2 hUV, h.inter U V hU hV]; exact inf_le_right

/-- The Mayer–Vietoris criterion for opens: if `U ∩ V ⊆ V` is a quasi-isomorphism, so is
`U ⊆ U ∪ V`. -/
theorem isQuasiInclusion_union (h : IsCompactCosheaf d K) {U V : Set (ι → ℝ)} (hU : IsOpen U)
    (hV : IsOpen V) (hq : IsQuasiInclusion d (K (U ∩ V)) (K V)) :
    IsQuasiInclusion d (K U) (K (U ∪ V)) := by
  rw [h.inter U V hU hV] at hq
  rw [h.union U V hU hV]
  exact IsQuasiInclusion.sup_of_inf (h.d_mem U hU) (h.d_mem V hV) h.d_d hq

end IsCompactCosheaf

section Boxes

variable [Finite ι] [DecidableEq ι] {d : M →ₗ[R] M} {K : Set (ι → ℝ) → Submodule R M}
  {T : ι → ℝ → M →ₗ[R] M}

omit [Finite ι] in
/-- Two overlapping boxes that differ along one axis cover the box of the union of the two
intervals. -/
theorem box_update_union {lo hi : ι → ℝ} {i : ι} {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (h₁ : lo₂ < hi₁) (h₂ : lo₁ < hi₂) :
    box (Function.update lo i lo₁) (Function.update hi i hi₁) ∪
        box (Function.update lo i lo₂) (Function.update hi i hi₂) =
      box (Function.update lo i (min lo₁ lo₂)) (Function.update hi i (max hi₁ hi₂)) := by
  ext x
  simp only [mem_union, mem_box]
  constructor
  · rintro (hx | hx) <;> intro j <;> rcases eq_or_ne j i with rfl | hj
    all_goals have := hx j
    · simp_all
    · simp_all
    · simp_all
    · simp_all
  · intro hx
    have hi' := hx i
    simp only [Function.update_self, min_lt_iff, lt_max_iff] at hi'
    have hor : (lo₁ < x i ∧ x i < hi₁) ∨ (lo₂ < x i ∧ x i < hi₂) := by
      rcases hi' with ⟨a | a, b | b⟩
      · exact Or.inl ⟨a, b⟩
      · exact (lt_or_ge (x i) hi₁).imp (fun c => ⟨a, c⟩) fun c => ⟨h₁.trans_le c, b⟩
      · exact (lt_or_ge lo₁ (x i)).imp (fun c => ⟨c, b⟩) fun c => ⟨a, c.trans_lt h₂⟩
      · exact Or.inr ⟨a, b⟩
    refine hor.imp ?_ ?_ <;> intro h j <;> have := hx j <;> rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simpa [Function.update_of_ne hj] using this
    · simpa using h
    · simpa [Function.update_of_ne hj] using this

omit [Finite ι] in
/-- Two boxes that differ along one axis meet in the box of the common interval. -/
theorem box_update_inter {lo hi : ι → ℝ} {i : ι} {lo₁ hi₁ lo₂ hi₂ : ℝ} :
    box (Function.update lo i lo₁) (Function.update hi i hi₁) ∩
        box (Function.update lo i lo₂) (Function.update hi i hi₂) =
      box (Function.update lo i (max lo₁ lo₂)) (Function.update hi i (min hi₁ hi₂)) := by
  rw [box_inter_box]
  congr 1 <;> funext j <;> rcases eq_or_ne j i with rfl | hj <;>
    simp_all [Function.update_of_ne]

omit [Finite ι] in
/-- Translation of a box along an axis, in the form in which the lemmas below use it. -/
theorem IsTranslationTrivial.apply_box (hT : IsTranslationTrivial d K T) (lo hi : ι → ℝ) (i : ι)
    (a b t : ℝ) {m : M} (hm : m ∈ K (box (Function.update lo i a) (Function.update hi i b))) :
    T i t m ∈ K (box (Function.update lo i (a + t)) (Function.update hi i (b + t))) ∧
      (d m = 0 → ∃ w ∈ K (box (Function.update lo i (min a (a + t)))
        (Function.update hi i (max b (b + t)))), T i t m - m = d w) := by
  have h₁ := hT.map_mem i t _ _ m hm
  have h₂ := hT.sub_mem i t _ _ m hm
  simp only [Function.update_self, Function.update_idem] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Surjectivity: if a box and an overlapping translate meet in `I`, then each homology class of
the box comes from `I`. -/
theorem exists_homologous_inter (hK : IsCompactCosheaf d K) (hT : IsTranslationTrivial d K T)
    (lo hi : ι → ℝ) (i : ι) {a b t : ℝ} (h₁ : a + t < b) (h₂ : a < b + t) {m : M}
    (hm : m ∈ K (box (Function.update lo i a) (Function.update hi i b))) (hdm : d m = 0) :
    ∃ z ∈ K (box (Function.update lo i (max a (a + t))) (Function.update hi i (min b (b + t)))),
      d z = 0 ∧ ∃ w ∈ K (box (Function.update lo i a) (Function.update hi i b)),
        m - z = d w := by
  obtain ⟨hTm, hex⟩ := hT.apply_box lo hi i a b t hm
  obtain ⟨w, hw, hwm⟩ := hex hdm
  rw [← box_update_union h₁ h₂, hK.union _ _ (isOpen_box _ _) (isOpen_box _ _),
    Submodule.mem_sup] at hw
  obtain ⟨u, hu, v, hv, rfl⟩ := hw
  refine ⟨m + d u, ?_, by simp [hdm, hK.d_d], -u, neg_mem hu, by simp⟩
  rw [← box_update_inter, hK.inter _ _ (isOpen_box _ _) (isOpen_box _ _)]
  refine ⟨add_mem hm (hK.d_mem _ (isOpen_box _ _) u hu), ?_⟩
  have : m + d u = T i t m - d v := by
    rw [map_add] at hwm
    rw [eq_sub_iff_add_eq, add_assoc, ← hwm]
    abel
  rw [this]
  exact sub_mem hTm (hK.d_mem _ (isOpen_box _ _) v hv)

/-- Surjectivity for boxes that differ along one axis. -/
theorem exists_homologous_of_update (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) (lo hi : ι → ℝ) (i : ι) {a b c e : ℝ} (hce : c < e)
    (hac : a ≤ c) (heb : e ≤ b) {m : M}
    (hm : m ∈ K (box (Function.update lo i a) (Function.update hi i b))) (hdm : d m = 0) :
    ∃ z ∈ K (box (Function.update lo i c) (Function.update hi i e)), d z = 0 ∧
      ∃ w ∈ K (box (Function.update lo i a) (Function.update hi i b)), m - z = d w := by
  obtain ⟨z₁, hz₁, hdz₁, w₁, hw₁, e₁⟩ := exists_homologous_inter hK hT lo hi i
    (a := a) (b := b) (t := e - b) (by linarith) (by linarith) hm hdm
  rw [max_eq_left (by linarith), min_eq_right (by linarith), add_sub_cancel] at hz₁
  obtain ⟨z₂, hz₂, hdz₂, w₂, hw₂, e₂⟩ := exists_homologous_inter hK hT lo hi i
    (a := a) (b := e) (t := c - a) (by linarith) (by linarith) hz₁ hdz₁
  rw [max_eq_right (by linarith), min_eq_left (by linarith), add_sub_cancel] at hz₂
  refine ⟨z₂, hz₂, hdz₂, w₁ + w₂, add_mem hw₁ (hK.mono (isOpen_box _ _) (isOpen_box _ _)
    (box_subset_box le_rfl fun j => ?_) hw₂), by rw [map_add, ← e₁, ← e₂]; abel⟩
  rcases eq_or_ne j i with rfl | hj <;> simp_all [Function.update_of_ne]

/-- Injectivity at the upper end: a closed element that bounds in the larger box bounds in the
smaller one. -/
theorem exists_boundary_of_update_hi (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) (lo hi : ι → ℝ) (i : ι) {a b e : ℝ} (hae : a < e)
    (heb : e ≤ b) {z w : M}
    (hz : z ∈ K (box (Function.update lo i a) (Function.update hi i e))) (hdz : d z = 0)
    (hw : w ∈ K (box (Function.update lo i a) (Function.update hi i b))) (hwz : d w = z) :
    ∃ u ∈ K (box (Function.update lo i a) (Function.update hi i e)), d u = z := by
  set t := e - b with ht
  obtain ⟨hTw, -⟩ := hT.apply_box lo hi i a b t hw
  obtain ⟨x, hx, hxz⟩ := (hT.apply_box lo hi i a e t hz).2 hdz
  rw [show b + t = e by linarith] at hTw
  rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hx
  set v := T i t w - x
  have hv : v ∈ K (box (Function.update lo i (a + t)) (Function.update hi i e)) := sub_mem hTw hx
  have hdv : d v = z := by simp [v, ← hT.map_d, hwz, ← hxz]
  have hun : box (Function.update lo i a) (Function.update hi i b) ∪
      box (Function.update lo i (a + t)) (Function.update hi i e) =
        box (Function.update lo i (a + t)) (Function.update hi i b) := by
    rw [box_update_union (by linarith) hae, min_eq_right (by linarith), max_eq_left heb]
  have hwv : w - v ∈ K (box (Function.update lo i (a + t)) (Function.update hi i b)) := by
    rw [← hun, hK.union _ _ (isOpen_box _ _) (isOpen_box _ _)]
    exact sub_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hv)
  obtain ⟨y, hy, -, s, hs, hys⟩ := exists_homologous_of_update hK hT lo hi i hae
    (show a + t ≤ a by linarith) heb hwv (by simp [hwz, hdv])
  rw [← hun, hK.union _ _ (isOpen_box _ _) (isOpen_box _ _), Submodule.mem_sup] at hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
  refine ⟨w - d s₁, ?_, by simp [hwz, hK.d_d]⟩
  have hI : box (Function.update lo i a) (Function.update hi i b) ∩
      box (Function.update lo i (a + t)) (Function.update hi i e) =
        box (Function.update lo i a) (Function.update hi i e) := by
    rw [box_update_inter, max_eq_left (by linarith), min_eq_right heb]
  rw [← hI, hK.inter _ _ (isOpen_box _ _) (isOpen_box _ _)]
  refine ⟨sub_mem hw (hK.d_mem _ (isOpen_box _ _) s₁ hs₁), ?_⟩
  have he : w - d s₁ = v + y + d s₂ := by
    rw [map_add] at hys
    rw [sub_eq_iff_eq_add, add_assoc, add_comm (d s₂), ← hys]
    abel
  have hy' : y ∈ K (box (Function.update lo i (a + t)) (Function.update hi i e)) := by
    rw [← hI, hK.inter _ _ (isOpen_box _ _) (isOpen_box _ _)] at hy
    exact hy.2
  rw [he]
  exact add_mem (add_mem hv hy') (hK.d_mem _ (isOpen_box _ _) s₂ hs₂)

/-- Injectivity at the lower end. -/
theorem exists_boundary_of_update_lo (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) (lo hi : ι → ℝ) (i : ι) {a b c : ℝ} (hcb : c < b)
    (hac : a ≤ c) {z w : M}
    (hz : z ∈ K (box (Function.update lo i c) (Function.update hi i b))) (hdz : d z = 0)
    (hw : w ∈ K (box (Function.update lo i a) (Function.update hi i b))) (hwz : d w = z) :
    ∃ u ∈ K (box (Function.update lo i c) (Function.update hi i b)), d u = z := by
  set t := c - a with ht
  obtain ⟨hTw, -⟩ := hT.apply_box lo hi i a b t hw
  obtain ⟨x, hx, hxz⟩ := (hT.apply_box lo hi i c b t hz).2 hdz
  rw [show a + t = c by linarith] at hTw
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
  set v := T i t w - x
  have hv : v ∈ K (box (Function.update lo i c) (Function.update hi i (b + t))) := sub_mem hTw hx
  have hdv : d v = z := by simp [v, ← hT.map_d, hwz, ← hxz]
  have hun : box (Function.update lo i a) (Function.update hi i b) ∪
      box (Function.update lo i c) (Function.update hi i (b + t)) =
        box (Function.update lo i a) (Function.update hi i (b + t)) := by
    rw [box_update_union hcb (by linarith), min_eq_left hac, max_eq_right (by linarith)]
  have hwv : w - v ∈ K (box (Function.update lo i a) (Function.update hi i (b + t))) := by
    rw [← hun, hK.union _ _ (isOpen_box _ _) (isOpen_box _ _)]
    exact sub_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hv)
  obtain ⟨y, hy, -, s, hs, hys⟩ := exists_homologous_of_update hK hT lo hi i hcb hac
    (show b ≤ b + t by linarith) hwv (by simp [hwz, hdv])
  rw [← hun, hK.union _ _ (isOpen_box _ _) (isOpen_box _ _), Submodule.mem_sup] at hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
  refine ⟨w - d s₁, ?_, by simp [hwz, hK.d_d]⟩
  have hI : box (Function.update lo i a) (Function.update hi i b) ∩
      box (Function.update lo i c) (Function.update hi i (b + t)) =
        box (Function.update lo i c) (Function.update hi i b) := by
    rw [box_update_inter, max_eq_right hac, min_eq_left (by linarith)]
  rw [← hI, hK.inter _ _ (isOpen_box _ _) (isOpen_box _ _)]
  refine ⟨sub_mem hw (hK.d_mem _ (isOpen_box _ _) s₁ hs₁), ?_⟩
  have he : w - d s₁ = v + y + d s₂ := by
    rw [map_add] at hys
    rw [sub_eq_iff_eq_add, add_assoc, add_comm (d s₂), ← hys]
    abel
  have hy' : y ∈ K (box (Function.update lo i c) (Function.update hi i (b + t))) := by
    rw [← hI, hK.inter _ _ (isOpen_box _ _) (isOpen_box _ _)] at hy
    exact hy.2
  rw [he]
  exact add_mem (add_mem hv hy') (hK.d_mem _ (isOpen_box _ _) s₂ hs₂)

/-- Boxes that differ along one axis have the same homology. -/
theorem isQuasiInclusion_update (hK : IsCompactCosheaf d K) (hT : IsTranslationTrivial d K T)
    (lo hi : ι → ℝ) (i : ι) {a b c e : ℝ} (hce : c < e) (hac : a ≤ c) (heb : e ≤ b) :
    IsQuasiInclusion d (K (box (Function.update lo i c) (Function.update hi i e)))
      (K (box (Function.update lo i a) (Function.update hi i b))) := by
  have hmid : box (Function.update lo i c) (Function.update hi i e) ⊆
      box (Function.update lo i c) (Function.update hi i b) := by
    refine box_subset_box le_rfl fun j => ?_
    rcases eq_or_ne j i with rfl | hj <;> simp_all [Function.update_of_ne]
  have hbig : box (Function.update lo i c) (Function.update hi i b) ⊆
      box (Function.update lo i a) (Function.update hi i b) := by
    refine box_subset_box (fun j => ?_) le_rfl
    rcases eq_or_ne j i with rfl | hj <;> simp_all [Function.update_of_ne]
  refine ⟨hK.mono (isOpen_box _ _) (isOpen_box _ _) (hmid.trans hbig),
    fun m hm hdm => exists_homologous_of_update hK hT lo hi i hce hac heb hm hdm,
    fun z hz hdz w hw hwz => ?_⟩
  obtain ⟨u, hu, huz⟩ := exists_boundary_of_update_lo hK hT lo hi i (hce.trans_le heb) hac
    (hK.mono (isOpen_box _ _) (isOpen_box _ _) hmid hz) hdz hw hwz
  exact exists_boundary_of_update_hi hK hT lo hi i hce heb hz hdz hu huz

/-- Nested boxes have the same homology. -/
theorem isQuasiInclusion_box (hK : IsCompactCosheaf d K) (hT : IsTranslationTrivial d K T)
    {lo hi lo' hi' : ι → ℝ} (hne : ∀ i, lo i < hi i) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    IsQuasiInclusion d (K (box lo hi)) (K (box lo' hi')) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, IsQuasiInclusion d (K (box lo hi))
      (K (box (s.piecewise lo' lo) (s.piecewise hi' hi))) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using IsQuasiInclusion.refl (K (box lo hi))
  | @insert i s hi' ih =>
    refine ih.trans ?_
    rw [Finset.piecewise_insert, Finset.piecewise_insert]
    convert isQuasiInclusion_update hK hT (s.piecewise lo' lo) (s.piecewise _ hi) i (hne i)
      (hl i) (hh i) using 3
    · simp [hi']
    · simp [hi']

/-- Nested boxes with a point have the same homology. -/
theorem isQuasiInclusion_box_of_subset (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) {lo hi lo' hi' : ι → ℝ} {c : ι → ℝ} (hc : c ∈ box lo hi)
    (hsub : box lo hi ⊆ box lo' hi') :
    IsQuasiInclusion d (K (box lo hi)) (K (box lo' hi')) := by
  have hne : ∀ i, lo i < hi i := fun i => (mem_box.1 hc i).1.trans (mem_box.1 hc i).2
  have hpt : ∀ (i : ι), ∀ y ∈ Ioo (lo i) (hi i), y ∈ Ioo (lo' i) (hi' i) := by
    intro i y hy
    have : Function.update c i y ∈ box lo hi := mem_box.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simpa [Function.update_of_ne hj] using mem_box.1 hc j
    simpa using mem_box.1 (hsub this) i
  have h := fun i => (Ioo_subset_Ioo_iff (hne i)).1 (hpt i)
  exact isQuasiInclusion_box hK hT hne (fun i => (h i).1) fun i => (h i).2

/-- A finite union of boxes through one point has the homology of any box through that point
inside it. -/
theorem isQuasiInclusion_biUnion_box (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) (c : ι → ℝ) {κ : Type*} :
    ∀ (s : Finset κ) (lo hi : κ → ι → ℝ), s.Nonempty → (∀ k ∈ s, c ∈ box (lo k) (hi k)) →
      ∀ lo₀ hi₀, c ∈ box lo₀ hi₀ → box lo₀ hi₀ ⊆ ⋃ k ∈ s, box (lo k) (hi k) →
        IsQuasiInclusion d (K (box lo₀ hi₀)) (K (⋃ k ∈ s, box (lo k) (hi k))) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun lo hi h => (Finset.not_nonempty_empty h).elim
  | @insert a s ha ih =>
    intro lo hi _ hmem lo₀ hi₀ hc₀ hsub
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [insert_empty_eq, Finset.mem_singleton, iUnion_iUnion_eq_left] at hsub ⊢
      exact isQuasiInclusion_box_of_subset hK hT hc₀ hsub
    have hmem' : ∀ k ∈ s, c ∈ box (lo k) (hi k) := fun k hk => hmem k (Finset.mem_insert_of_mem hk)
    have ha' := hmem a (Finset.mem_insert_self a s)
    set P := ⋃ k ∈ s, box (lo k) (hi k) with hP
    have hPo : IsOpen P := isOpen_biUnion fun k _ => isOpen_box _ _
    have hins : (⋃ k ∈ insert a s, box (lo k) (hi k)) = P ∪ box (lo a) (hi a) := by
      rw [Finset.set_biUnion_insert, union_comm]
    rw [hins] at hsub ⊢
    obtain ⟨k₀, hk₀⟩ := hs
    have hint : P ∩ box (lo a) (hi a) =
        ⋃ k ∈ s, box (lo k ⊔ lo a) (hi k ⊓ hi a) := by
      simp only [hP, iUnion_inter, box_inter_box]
    set l := lo₀ ⊔ lo k₀ ⊔ lo a
    set h := hi₀ ⊓ hi k₀ ⊓ hi a
    have hbox : box l h = box lo₀ hi₀ ∩ box (lo k₀) (hi k₀) ∩ box (lo a) (hi a) := by
      rw [box_inter_box, box_inter_box]
    have hcl : c ∈ box l h := hbox ▸ ⟨⟨hc₀, hmem' k₀ hk₀⟩, ha'⟩
    have hlP : box l h ⊆ P := hbox ▸ fun x hx => mem_biUnion hk₀ hx.1.2
    have hla : box l h ⊆ box (lo a) (hi a) := hbox ▸ inter_subset_right
    have h₁ : IsQuasiInclusion d (K (box l h)) (K P) :=
      ih lo hi ⟨k₀, hk₀⟩ hmem' l h hcl hlP
    have h₂ : IsQuasiInclusion d (K (box l h)) (K (P ∩ box (lo a) (hi a))) := by
      rw [hint]
      refine ih _ _ ⟨k₀, hk₀⟩ (fun k hk => ?_) l h hcl (hint ▸ subset_inter hlP hla)
      rw [← box_inter_box]; exact ⟨hmem' k hk, ha'⟩
    have h₃ : IsQuasiInclusion d (K P) (K (P ∪ box (lo a) (hi a))) :=
      hK.isQuasiInclusion_union hPo (isOpen_box _ _) (h₂.cancel_left
        (isQuasiInclusion_box_of_subset hK hT hcl hla)
        (hK.mono (hPo.inter (isOpen_box _ _)) (isOpen_box _ _) inter_subset_right))
    have h₀ : IsQuasiInclusion d (K (box l h)) (K (box lo₀ hi₀)) :=
      isQuasiInclusion_box_of_subset hK hT hcl (hbox ▸ fun x hx => hx.1.1)
    exact h₀.cancel_left (h₁.trans h₃)
      (hK.mono (isOpen_box _ _) (hPo.union (isOpen_box _ _)) hsub)

/-- An open set in which every point lies, with `c`, in a box inside it has the homology of any
box through `c` inside it. -/
theorem isQuasiInclusion_of_boxStar (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) {W : Set (ι → ℝ)} (hW : IsOpen W) {c : ι → ℝ}
    (hstar : ∀ x ∈ W, ∃ lo hi, x ∈ box lo hi ∧ c ∈ box lo hi ∧ box lo hi ⊆ W)
    {lo₀ hi₀ : ι → ℝ} (hc : c ∈ box lo₀ hi₀) (hsub : box lo₀ hi₀ ⊆ W) :
    IsQuasiInclusion d (K (box lo₀ hi₀)) (K W) := by
  classical
  choose lo hi hx hcx hboxW using hstar
  have key : ∀ m ∈ K W, ∃ P, IsOpen P ∧ P ⊆ W ∧ m ∈ K P ∧
      IsQuasiInclusion d (K (box lo₀ hi₀)) (K P) := by
    intro m hm
    obtain ⟨C, hCW, hC, hsupp⟩ := hK.compact W hW m hm
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : W => box (lo x x.2) (hi x x.2))
      (fun x => isOpen_box _ _) fun x hxC => mem_iUnion.2 ⟨⟨x, hCW hxC⟩, hx x (hCW hxC)⟩
    let lo' : Option W → ι → ℝ := fun o => o.elim lo₀ fun x => lo x x.2
    let hi' : Option W → ι → ℝ := fun o => o.elim hi₀ fun x => hi x x.2
    set P := ⋃ k ∈ s.insertNone, box (lo' k) (hi' k)
    have hP : IsOpen P := isOpen_biUnion fun k _ => isOpen_box _ _
    refine ⟨P, hP, iUnion₂_subset fun k _ => ?_, hsupp P hP fun x hxC => ?_, ?_⟩
    · cases k with
      | none => exact hsub
      | some x => exact hboxW x x.2
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hxC)
      exact mem_iUnion₂.2 ⟨some y, Finset.some_mem_insertNone.2 hy, hxy⟩
    · refine isQuasiInclusion_biUnion_box hK hT c _ lo' hi'
        ⟨none, Finset.none_mem_insertNone⟩ (fun k _ => ?_) lo₀ hi₀ hc
        fun x hx' => mem_iUnion₂.2 ⟨none, Finset.none_mem_insertNone, hx'⟩
      cases k with
      | none => exact hc
      | some x => exact hcx x x.2
  refine ⟨hK.mono (isOpen_box _ _) hW hsub, fun m hm hdm => ?_, fun z hz hdz w hw hwz => ?_⟩
  · obtain ⟨P, hP, hPW, hmP, hq⟩ := key m hm
    obtain ⟨a, ha, hda, u, hu, hua⟩ := hq.surj m hmP hdm
    exact ⟨a, ha, hda, u, hK.mono hP hW hPW hu, hua⟩
  · obtain ⟨P, -, -, hwP, hq⟩ := key w hw
    exact hq.inj z hz hdz w hwP hwz

omit [DecidableEq ι] in
/-- A small box about a point of an open set lies inside it. -/
theorem exists_box_subset {W : Set (ι → ℝ)} (hW : IsOpen W) {x : ι → ℝ} (hx : x ∈ W) :
    ∃ lo hi, x ∈ box lo hi ∧ box lo hi ⊆ W := by
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW x hx
  refine ⟨fun i => x i - ε, fun i => x i + ε, mem_box.2 fun i => ⟨by linarith, by linarith⟩,
    fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact fun i => by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(mem_box.1 hy i).1,
    (mem_box.1 hy i).2]

/-- In a connected open set that is star shaped for boxes about one point, every box has the
homology of the whole set. -/
theorem isQuasiInclusion_of_isPreconnected (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) {W : Set (ι → ℝ)} (hW : IsOpen W) (hWc : IsPreconnected W)
    {c : ι → ℝ} (hcW : c ∈ W)
    (hstar : ∀ x ∈ W, ∃ lo hi, x ∈ box lo hi ∧ c ∈ box lo hi ∧ box lo hi ⊆ W)
    {lo hi x : ι → ℝ} (hx : x ∈ box lo hi) (hsub : box lo hi ⊆ W) :
    IsQuasiInclusion d (K (box lo hi)) (K W) := by
  let P : (ι → ℝ) → Prop := fun p => ∀ lo hi, p ∈ box lo hi → box lo hi ⊆ W →
    IsQuasiInclusion d (K (box lo hi)) (K W)
  suffices ∀ p ∈ W, P p from this x (hsub hx) lo hi hx hsub
  intro p hp
  have hrel : ∀ q ∈ W, ∀ᶠ r in 𝓝[W] q, P q ↔ P r := fun q hq => by
    obtain ⟨l, h, hql, hlh⟩ := exists_box_subset hW hq
    refine eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem
      ((isOpen_box l h).mem_nhds hql) fun r hr => ?_)
    have step : ∀ s t : ι → ℝ, s ∈ box l h → t ∈ box l h → P s → P t := by
      intro s t hs ht hP lo hi hti hsubi
      have hcap : t ∈ box (lo ⊔ l) (hi ⊓ h) := box_inter_box lo hi l h ▸ ⟨hti, ht⟩
      have h₁ := isQuasiInclusion_box_of_subset hK hT hcap
        ((box_inter_box lo hi l h).symm ▸ inter_subset_right)
      have h₂ := isQuasiInclusion_box_of_subset hK hT hcap
        ((box_inter_box lo hi l h).symm ▸ inter_subset_left)
      exact h₂.cancel_left (h₁.trans (hP l h hs hlh)) (hK.mono (isOpen_box _ _) hW hsubi)
    exact ⟨step q r hql hr, step r q hr hql⟩
  have hPc : P c := fun lo hi hc hs => isQuasiInclusion_of_boxStar hK hT hW hstar hc hs
  exact (IsPreconnected.induction₂ hWc (fun q r => P q ↔ P r) hrel
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hcW hp).1 hPc

/-- Nested connected box-star open sets have the same homology. -/
theorem isQuasiInclusion_of_subset (hK : IsCompactCosheaf d K)
    (hT : IsTranslationTrivial d K T) {V W : Set (ι → ℝ)} (hV : IsOpen V)
    (hVc : IsPreconnected V) {c : ι → ℝ} (hcV : c ∈ V)
    (hstarV : ∀ x ∈ V, ∃ lo hi, x ∈ box lo hi ∧ c ∈ box lo hi ∧ box lo hi ⊆ V)
    (hW : IsOpen W) (hWc : IsPreconnected W) {c' : ι → ℝ} (hcW : c' ∈ W)
    (hstarW : ∀ x ∈ W, ∃ lo hi, x ∈ box lo hi ∧ c' ∈ box lo hi ∧ box lo hi ⊆ W)
    (hVW : V ⊆ W) : IsQuasiInclusion d (K V) (K W) := by
  obtain ⟨lo, hi, hx, hsub⟩ := exists_box_subset hV hcV
  exact (isQuasiInclusion_of_isPreconnected hK hT hV hVc hcV hstarV hx hsub).cancel_left
    (isQuasiInclusion_of_isPreconnected hK hT hW hWc hcW hstarW hx (hsub.trans hVW))
    (hK.mono hV hW hVW)

end Boxes

end BoxCosheaf
