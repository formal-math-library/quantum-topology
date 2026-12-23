/-
The diagram of a knot in short-circuit position, read off a table of its passages.
-/
import Canon.Lemmas.Braid.StrandCrossing
import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.OneBridge

/-!
# The diagram of a knot that runs along the strands of a braid

A knot that runs once along all strands of the geometric braid of a word `w`, and outside the box
of the braid lies in the plane of the picture, is seen from the front as the picture of the braid
with its closing arcs. Its double points are the crossings of the braid: at the middle of each
letter, the two strands that the letter exchanges. The knot passes through each crossing twice,
and its height is monotone on every strand, so the order of the passages along the knot is known:
by strands, and on a strand that the knot runs down by increasing letters, on a strand that it runs
up by decreasing letters.

## Main definitions

* `Braid.Traversal.natPos`, `Braid.Traversal.natTouches`, `Braid.Traversal.natRight`: the
  positions of the strands below the letters of a word, computed in natural numbers, so that they
  can be evaluated for a word on any number of strands.

## Main results

* `Braid.Traversal.strictAntiOn_height`, `Braid.Traversal.strictMonoOn_height`: the height of a
  knot on a strand is strictly monotone.
* `Braid.Traversal.exists_parameters_of_table`: the parameters at which the knot makes the
  passages of a table of the passages of the strands through the letters, listed in the order
  above and compatible with the word.
* `Braid.Traversal.isDiagramOf_of_table`: a code is a diagram of the knot as soon as such a table
  is compatible with the code.
* `Braid.Traversal.isPlanar_of_table`: a raw code with such a table is planar.
-/

open scoped Manifold ContDiff
open Set

namespace Braid

namespace Traversal

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### A knot on a strand -/

theorem contDiff_point (w : List (Fin (n - 1) × Bool)) (k : Fin n) : ContDiff ℝ ∞ (point w k) := by
  have hs : ContDiff ℝ ∞ fun s : ℝ => strand w k (w.length * s) :=
    (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hs
  · exact Complex.imCLM.contDiff.comp hs
  · exact contDiff_const.sub contDiff_id

theorem hasDerivAt_coord
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3)
    (t : ℝ) : HasDerivAt (fun u => K 0 u i) (deriv (fun u => K 0 u i) t) t :=
  ((Knot.OneBridge.contDiff_coord K i).differentiable (by simp) t).hasDerivAt

/-- On a strand the height of a knot has no critical point. -/
theorem deriv_height_ne_zero {j : Fin n} {c d : ℝ} (hcd : c < d)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) {t : ℝ} (ht : t ∈ Icc c d) :
    deriv (fun u => K 0 u 2) t ≠ 0 := by
  intro h0
  have h2 := hasDerivAt_coord K 2 t
  rw [h0] at h2
  have hg : HasDerivAt (fun u => 1 - K 0 u 2) 0 t := by
    simpa using h2.const_sub 1
  have hp : HasDerivAt (point w j) (deriv (point w j) (1 - K 0 t 2)) (1 - K 0 t 2) :=
    ((contDiff_point w j).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (point w j ∘ fun u => 1 - K 0 u 2)
      ((0 : ℝ) • deriv (point w j) (1 - K 0 t 2)) t := hp.scomp t hg
  rw [zero_smul] at hcomp
  have hK : HasDerivAt (K 0) (deriv (K 0) t) t :=
    ((K.contDiff 0).differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivWithinAt (K 0) 0 (Icc c d) t :=
    hcomp.hasDerivWithinAt.congr hon (hon t ht)
  exact K.deriv_ne_zero 0 t
    ((uniqueDiffOn_Icc hcd t ht).eq_deriv _ hK.hasDerivWithinAt h1)

/-- On a strand the height of a knot is injective. -/
theorem injOn_height {j : Fin n} {c d : ℝ} (hd : d < c + 2 * Real.pi)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) :
    InjOn (fun u => K 0 u 2) (Icc c d) := by
  intro u hu u' hu' h
  have h' : K 0 u 2 = K 0 u' 2 := h
  exact eq_of_apply_eq (K := K) (by rw [hon u hu, hon u' hu', h'])
    (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2])

/-- A knot that runs down a strand: its height decreases strictly. -/
theorem strictAntiOn_height {j : Fin n} {c d : ℝ} (hcd : c < d) (hd : d < c + 2 * Real.pi)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) (hc : K 0 c 2 = 1)
    (hd' : K 0 d 2 = 0) : StrictAntiOn (fun u => K 0 u 2) (Icc c d) := by
  rcases (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn.strictMonoOn_of_injOn_Icc'
    hcd.le (injOn_height hd hon) with h | h
  · have := h ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
    simp only [hc, hd'] at this
    linarith
  · exact h

/-- A knot that runs up a strand: its height increases strictly. -/
theorem strictMonoOn_height {j : Fin n} {c d : ℝ} (hcd : c < d) (hd : d < c + 2 * Real.pi)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) (hc : K 0 c 2 = 0)
    (hd' : K 0 d 2 = 1) : StrictMonoOn (fun u => K 0 u 2) (Icc c d) := by
  rcases (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn.strictMonoOn_of_injOn_Icc'
    hcd.le (injOn_height hd hon) with h | h
  · exact h
  · have := h ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
    simp only [hc, hd'] at this
    linarith

theorem deriv_height_neg {j : Fin n} {c d : ℝ} (hcd : c < d) (hd : d < c + 2 * Real.pi)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) (hc : K 0 c 2 = 1)
    (hd' : K 0 d 2 = 0) {t : ℝ} (ht : t ∈ Ioo c d) : deriv (fun u => K 0 u 2) t < 0 := by
  have h1 : derivWithin (fun u => K 0 u 2) (Icc c d) t ≤ 0 :=
    (strictAntiOn_height hcd hd hon hc hd').antitoneOn.derivWithin_nonpos
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h1
  exact lt_of_le_of_ne h1 (deriv_height_ne_zero hcd hon ⟨ht.1.le, ht.2.le⟩)

theorem deriv_height_pos {j : Fin n} {c d : ℝ} (hcd : c < d) (hd : d < c + 2 * Real.pi)
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) (hc : K 0 c 2 = 0)
    (hd' : K 0 d 2 = 1) {t : ℝ} (ht : t ∈ Ioo c d) : 0 < deriv (fun u => K 0 u 2) t := by
  have h1 : 0 ≤ derivWithin (fun u => K 0 u 2) (Icc c d) t :=
    (strictMonoOn_height hcd hd hon hc hd').monotoneOn.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h1
  exact lt_of_le_of_ne h1 (Ne.symm (deriv_height_ne_zero hcd hon ⟨ht.1.le, ht.2.le⟩))

/-- On a strand a knot passes through every height strictly between `0` and `1`. -/
theorem exists_height_eq {c d : ℝ} (hcd : c < d)
    (hends : (K 0 c 2 = 1 ∧ K 0 d 2 = 0) ∨ (K 0 c 2 = 0 ∧ K 0 d 2 = 1)) {h : ℝ} (h0 : 0 < h)
    (h1 : h < 1) : ∃ t ∈ Ioo c d, K 0 t 2 = h := by
  have hcont : ContinuousOn (fun u => K 0 u 2) (Icc c d) :=
    (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn
  rcases hends with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · obtain ⟨t, ht, hth⟩ := intermediate_value_Icc' hcd.le hcont
      (show h ∈ Icc (K 0 d 2) (K 0 c 2) by rw [hc, hd]; exact ⟨h0.le, h1.le⟩)
    have htc : t ≠ c := fun e => by
      rw [e] at hth
      simp only at hth
      linarith
    have htd : t ≠ d := fun e => by
      rw [e] at hth
      simp only at hth
      linarith
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm htc), lt_of_le_of_ne ht.2 htd⟩, hth⟩
  · obtain ⟨t, ht, hth⟩ := intermediate_value_Icc hcd.le hcont
      (show h ∈ Icc (K 0 c 2) (K 0 d 2) by rw [hc, hd]; exact ⟨h0.le, h1.le⟩)
    have htc : t ≠ c := fun e => by
      rw [e] at hth
      simp only at hth
      linarith
    have htd : t ≠ d := fun e => by
      rw [e] at hth
      simp only at hth
      linarith
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm htc), lt_of_le_of_ne ht.2 htd⟩, hth⟩

/-- The speed of the first coordinate of a knot on a strand, at a depth at which the first
coordinate of the strand has the speed `r`. -/
theorem hasDerivAt_first {j : Fin n} {c d : ℝ}
    (hon : ∀ u ∈ Icc c d, K 0 u = point w j (1 - K 0 u 2)) {t : ℝ} (ht : t ∈ Ioo c d) {r : ℝ}
    (hr : HasDerivAt (fun τ => (strand w j τ).re) r (w.length * (1 - K 0 t 2))) :
    HasDerivAt (fun u => K 0 u 0)
      (r * (w.length * -deriv (fun u => K 0 u 2) t)) t := by
  have h2 := hasDerivAt_coord K 2 t
  have hg : HasDerivAt (fun u => (w.length : ℝ) * (1 - K 0 u 2))
      (w.length * -deriv (fun u => K 0 u 2) t) t := by
    simpa using (h2.const_sub 1).const_mul (w.length : ℝ)
  have hcomp : HasDerivAt ((fun τ => (strand w j τ).re) ∘
      fun u => (w.length : ℝ) * (1 - K 0 u 2))
      (r * (w.length * -deriv (fun u => K 0 u 2) t)) t := hr.comp t hg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (hon u hu)

/-! ### The slots of the strands, in natural numbers -/

/-- The transposition of the positions `i` and `i + 1`. -/
def natSwap (i p : ℕ) : ℕ := if p = i then i + 1 else if p = i + 1 then i else p

/-- The position, below the letters `u`, of the strand that is at the position `j` above them. A
letter is given by the number of its left position and by its sign. -/
def natPos : List (ℕ × Bool) → ℕ → ℕ
  | [], j => j
  | a :: u, j => natPos u (natSwap a.1 j)

/-- A braid word, its letters given by natural numbers. -/
def natWord (w : List (Fin (n - 1) × Bool)) : List (ℕ × Bool) := w.map fun a => (a.1.val, a.2)

theorem natWord_length (w : List (Fin (n - 1) × Bool)) : (natWord w).length = w.length :=
  List.length_map _

theorem natWord_take (w : List (Fin (n - 1) × Bool)) (l : ℕ) :
    natWord (w.take l) = (natWord w).take l :=
  List.map_take

theorem natWord_getD (w : List (Fin (n - 1) × Bool)) (l : Fin w.length) :
    (natWord w).getD l (0, true) = ((w.get l).1.val, (w.get l).2) := by
  have h : (l : ℕ) < w.length := l.isLt
  simp [List.getD, natWord, h]

/-- The slot of a strand below a word, computed in natural numbers. -/
theorem strandPerm_val (u : List (Fin (n - 1) × Bool)) (k : Fin n) :
    (strandPerm u k).val = natPos (natWord u) k.val := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
    rw [strandPerm_cons, Equiv.Perm.mul_apply, ih]
    show natPos (natWord u) _ = natPos (natWord u) (natSwap a.1.val k.val)
    congr 1
    unfold natSwap
    split_ifs with h1 h2
    · exact adjSwap_val_left a.1 h1
    · exact adjSwap_val_right a.1 h2
    · exact adjSwap_val_other a.1 h1 h2

/-- A strand to the right of all letters of a word keeps its position. -/
theorem natPos_eq_self {u : List (ℕ × Bool)} {j : ℕ} (h : ∀ a ∈ u, a.1 + 1 < j) :
    natPos u j = j := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha := h a List.mem_cons_self
    have hs : natSwap a.1 j = j := by
      unfold natSwap
      rw [if_neg (by omega), if_neg (by omega)]
    rw [natPos, hs]
    exact ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

/-- The strand that starts at `j` is one of the two strands that the letter number `l` of the
word `v` exchanges. -/
def natTouches (v : List (ℕ × Bool)) (j l : ℕ) : Prop :=
  natPos (v.take l) j = (v.getD l (0, true)).1 ∨ natPos (v.take l) j = (v.getD l (0, true)).1 + 1

instance (v : List (ℕ × Bool)) (j l : ℕ) : Decidable (natTouches v j l) := by
  unfold natTouches
  infer_instance

/-- The strand that starts at `j` comes to the letter number `l` of the word `v` from the
right. -/
def natRight (v : List (ℕ × Bool)) (j l : ℕ) : Bool :=
  decide (natPos (v.take l) j = (v.getD l (0, true)).1 + 1)

theorem slot_val (w : List (Fin (n - 1) × Bool)) (j : Fin n) (l : Fin w.length) :
    (strandPerm (w.take l) j).val = natPos ((natWord w).take l) j.val := by
  rw [strandPerm_val, natWord_take]

theorem letter_val (w : List (Fin (n - 1) × Bool)) (l : Fin w.length) :
    (w.get l).1.val = ((natWord w).getD l (0, true)).1 := by
  rw [natWord_getD]

theorem letter_sign (w : List (Fin (n - 1) × Bool)) (l : Fin w.length) :
    (w.get l).2 = ((natWord w).getD l (0, true)).2 := by
  rw [natWord_getD]

/-! ### Consequences of a traversal -/

section Consequences

variable {a b : ℕ → ℝ}

theorem Chain.b_lt_a {m : ℕ} (hc : Chain w K a b m) {j j' : ℕ} (hjj' : j < j') (hj' : j' ≤ m) :
    b j < a j' := by
  induction j' with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjj' with h | h
    · have h1 := ih h (by omega)
      have h2 := hc.lt i (by omega)
      have h3 := hc.gap i (by omega)
      linarith
    · subst h
      exact hc.gap j (by omega)

theorem Chain.a_zero_le {m : ℕ} (hc : Chain w K a b m) {j : ℕ} (hj : j ≤ m) : a 0 ≤ a j := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact le_rfl
  · have h1 := hc.b_lt_a h hj
    have h2 := hc.lt 0 (Nat.zero_le _)
    linarith

theorem Chain.b_le_last {m : ℕ} (hc : Chain w K a b m) {j : ℕ} (hj : j ≤ m) : b j ≤ b m := by
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · have h1 := hc.b_lt_a h le_rfl
    have h2 := hc.lt m le_rfl
    linarith
  · exact le_rfl

/-- A parameter of the period that begins on the first strand is on a strand or outside the
box. -/
theorem IsTraversal.mem_or (hn : 0 < n) (htr : IsTraversal w K a b) {t : ℝ}
    (ht : t ∈ Ico (a 0) (a 0 + 2 * Real.pi)) :
    (∃ j < n, t ∈ Icc (a j) (b j)) ∨ K 0 t ∉ braidBox n := by
  rcases le_or_gt t (b (n - 1)) with h | h
  · obtain ⟨j, hj, hj'⟩ := htr.chain.exists_mem ⟨ht.1, h⟩
    rcases hj' with h1 | ⟨h1, h2⟩
    · exact Or.inl ⟨j, by omega, h1⟩
    · exact Or.inr (htr.chain.out j h1 t h2)
  · exact Or.inr (htr.out_last t ⟨h, ht.2⟩)

theorem IsTraversal.ends (htr : IsTraversal w K a b) {j : ℕ} (hj : j < n) :
    (K 0 (a j) 2 = 1 ∧ K 0 (b j) 2 = 0) ∨ (K 0 (a j) 2 = 0 ∧ K 0 (b j) 2 = 1) := by
  have h1 := htr.chain.start j (by omega)
  have h2 := htr.chain.stop j (by omega)
  by_cases he : Even j
  · rw [if_pos he] at h1 h2
    exact Or.inl ⟨h1, h2⟩
  · rw [if_neg he] at h1 h2
    exact Or.inr ⟨h1, h2⟩

theorem apply_add_zsmul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) (z : ℤ) :
    K 0 (t + z • (2 * Real.pi)) = K 0 t :=
  (K.periodic 0).zsmul z t

theorem deriv_coord_add_zsmul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3)
    (t : ℝ) (z : ℤ) :
    deriv (fun u => K 0 u i) (t + z • (2 * Real.pi)) = deriv (fun u => K 0 u i) t := by
  rw [← deriv_comp_add_const]
  congr 1
  funext u
  rw [apply_add_zsmul]

/-- The projection of a traversing knot to the plane of the picture is an immersion. -/
theorem IsTraversal.deriv_ne_zero (hn : 0 < n) (htr : IsTraversal w K a b)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0) (t : ℝ) :
    deriv (fun u => K 0 u 0) t ≠ 0 ∨ deriv (fun u => K 0 u 2) t ≠ 0 := by
  obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (a 0)
  rw [← deriv_coord_add_zsmul K 0 t z, ← deriv_coord_add_zsmul K 2 t z]
  rcases htr.mem_or hn hz with ⟨j, hj, hmem⟩ | hout
  · exact Or.inr (deriv_height_ne_zero (htr.chain.lt j (by omega))
      (htr.chain.on j hj (by omega)) hmem)
  · by_contra hboth
    push Not at hboth
    have h1 : deriv (fun u => K 0 u 1) (t + z • (2 * Real.pi)) = 0 := by
      have hopen : IsOpen {u | K 0 u ∉ braidBox n} :=
        (isClosed_braidBox n).isOpen_compl.preimage (continuous_knot K)
      have hev : (fun u => K 0 u 1) =ᶠ[nhds (t + z • (2 * Real.pi))] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hout] with u hu
        exact hplane _ (mem_iUnion.2 ⟨0, u, rfl⟩) hu
      rw [hev.deriv_eq]
      exact deriv_const _ _
    exact Knot.OneBridge.deriv_coord_ne_zero K _ hboth.1 h1 hboth.2

theorem IsTraversal.deriv_height_neg (htr : IsTraversal w K a b) {j : ℕ} (hj : j < n)
    (hev : Even j) {t : ℝ} (ht : t ∈ Ioo (a j) (b j)) : deriv (fun u => K 0 u 2) t < 0 := by
  have h1 := htr.chain.start j (by omega)
  have h2 := htr.chain.stop j (by omega)
  rw [if_pos hev] at h1 h2
  exact Traversal.deriv_height_neg (htr.chain.lt j (by omega)) (htr.chain.lt_period j (by omega))
    (htr.chain.on j hj (by omega)) h1 h2 ht

theorem IsTraversal.deriv_height_pos (htr : IsTraversal w K a b) {j : ℕ} (hj : j < n)
    (hev : ¬ Even j) {t : ℝ} (ht : t ∈ Ioo (a j) (b j)) : 0 < deriv (fun u => K 0 u 2) t := by
  have h1 := htr.chain.start j (by omega)
  have h2 := htr.chain.stop j (by omega)
  rw [if_neg hev] at h1 h2
  exact Traversal.deriv_height_pos (htr.chain.lt j (by omega)) (htr.chain.lt_period j (by omega))
    (htr.chain.on j hj (by omega)) h1 h2 ht

end Consequences

/-! ### The crossings -/

section Crossings

theorem depth_mid (l : Fin w.length) :
    (w.length : ℝ) * ((l + 1 / 2) / w.length) = l + 1 / 2 := by
  have : (0 : ℝ) < w.length := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) l.isLt
  field_simp

theorem depth_mid' (l : Fin w.length) {h : ℝ} (hh : h = 1 - (l + 1 / 2) / w.length) :
    (w.length : ℝ) * (1 - h) = l + 1 / 2 := by
  rw [hh, sub_sub_cancel, depth_mid]

/-- The first coordinate of a knot at a crossing of a strand. -/
theorem cross_first {J : Fin n} {l : Fin w.length} {t : ℝ}
    (hK : K 0 t = point w J ((l + 1 / 2) / w.length))
    (htouch : (strandPerm (w.take l) J).val = (w.get l).1.val ∨
      (strandPerm (w.take l) J).val = (w.get l).1.val + 1) :
    K 0 t 0 = (w.get l).1.val + 1 / 2 := by
  rw [hK, point_apply_zero, depth_mid, strand_mid_re w J l htouch]

/-- The second coordinate of a knot at a crossing of a strand that comes from the left. -/
theorem cross_second_left {J : Fin n} {l : Fin w.length} {t : ℝ}
    (hK : K 0 t = point w J ((l + 1 / 2) / w.length))
    (h : (strandPerm (w.take l) J).val = (w.get l).1.val) :
    K 0 t 1 = bif (w.get l).2 then 1 / 2 else -(1 / 2) := by
  rw [hK, point_apply_one, depth_mid, strand_mid_left_im w J l h]

/-- The second coordinate of a knot at a crossing of a strand that comes from the right. -/
theorem cross_second_right {J : Fin n} {l : Fin w.length} {t : ℝ}
    (hK : K 0 t = point w J ((l + 1 / 2) / w.length))
    (h : (strandPerm (w.take l) J).val = (w.get l).1.val + 1) :
    K 0 t 1 = bif (w.get l).2 then -(1 / 2) else 1 / 2 := by
  rw [hK, point_apply_one, depth_mid, strand_mid_right_im w J l h]

/-- The speed of the first coordinate of a knot at a crossing of a strand that comes from the
left. -/
theorem cross_deriv_left {J : Fin n} {l : Fin w.length} {c d : ℝ}
    (hon : ∀ u ∈ Icc c d, K 0 u = point w J (1 - K 0 u 2)) {t : ℝ} (ht : t ∈ Ioo c d)
    (hh : K 0 t 2 = 1 - (l + 1 / 2) / w.length)
    (h : (strandPerm (w.take l) J).val = (w.get l).1.val) :
    deriv (fun u => K 0 u 0) t = Real.pi * (w.length * -deriv (fun u => K 0 u 2) t) := by
  have hr := hasDerivAt_strand_re_left w J l h
  rw [← depth_mid' l hh] at hr
  exact (hasDerivAt_first hon ht hr).deriv

/-- The speed of the first coordinate of a knot at a crossing of a strand that comes from the
right. -/
theorem cross_deriv_right {J : Fin n} {l : Fin w.length} {c d : ℝ}
    (hon : ∀ u ∈ Icc c d, K 0 u = point w J (1 - K 0 u 2)) {t : ℝ} (ht : t ∈ Ioo c d)
    (hh : K 0 t 2 = 1 - (l + 1 / 2) / w.length)
    (h : (strandPerm (w.take l) J).val = (w.get l).1.val + 1) :
    deriv (fun u => K 0 u 0) t = -Real.pi * (w.length * -deriv (fun u => K 0 u 2) t) := by
  have hr := hasDerivAt_strand_re_right w J l h
  rw [← depth_mid' l hh] at hr
  exact (hasDerivAt_first hon ht hr).deriv

end Crossings

/-! ### The diagram -/

section Table

open Diagram

/-- The coordinates of a knot seen from the front: the rotation that turns the plane of the
picture into the horizontal plane sends the point `(x, y, z)` to `(x, z, -y)`. -/
theorem mapEquiv_rotX_apply
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    (K.mapEquiv (Knot.rotX (-(Real.pi / 2)))) 0 t = !₂[K 0 t 0, K 0 t 2, -(K 0 t 1)] := by
  rw [Knot.Link.mapEquiv_apply, Knot.rotX_apply]
  simp

/-- **The passages of a knot that runs along the strands of a braid.** Let the knot `K` meet the
box of the braids on `n` strands in the geometric braid of `w`, lie outside the box in the plane
of the picture, and run once along all strands. Let `v` be the word `w` with its letters numbered
by natural numbers, all of them among the first `n₀` strands. Let the tables `sj` and `sl` list
the passages of the strands through the letters in the order in which the knot makes them: the
passage `i` is that of the strand `sj i` through the letter number `sl i`, the strands come in
increasing order, and the letters of a strand in increasing order if the number of the strand is
even and in decreasing order if it is odd. Let `τ` exchange the two passages through each letter,
and let `ov` and `sgn` tell which of the two strands is in front and whether the crossing is
positive. Then there are parameters `p i` of the passages, increasing within one period, such that
the knot, seen from the front, has double points exactly at the pairs `p i`, `p (τ i)`, the
passage with `ov i` true is in front, and `sgn` is the sign of the crossing: the hypotheses of
`Diagram.PD.isDiagramOf_of_slots` and of `Diagram.RawPD.isPlanar_of_slots` on the knot. -/
theorem exists_parameters_of_table (hn : 0 < n)
    (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    {a b : ℕ → ℝ} (htr : IsTraversal w K a b)
    {v : List (ℕ × Bool)} (hv : natWord w = v) {n₀ : ℕ} (hn₀ : n₀ ≤ n)
    (hletters : ∀ x ∈ v, x.1 + 1 < n₀)
    {m : ℕ} {sj sl : Fin m → ℕ} {τ : Fin m → Fin m} {ov sgn : Fin m → Bool}
    (hsj : ∀ i, sj i < n₀) (hsl : ∀ i, sl i < v.length)
    (hpart : ∀ i, natTouches v (sj i) (sl i))
    (hord : ∀ i i', i < i' →
      sj i < sj i' ∨ (sj i = sj i' ∧ if Even (sj i) then sl i < sl i' else sl i' < sl i))
    (hτl : ∀ i, sl (τ i) = sl i) (hτj : ∀ i, sj (τ i) ≠ sj i)
    (hcomplete : ∀ j < n₀, ∀ l < v.length, natTouches v j l → ∃ i, sj i = j ∧ sl i = l)
    (hovdef : ∀ i, ov i = ((v.getD (sl i) (0, true)).2 == natRight v (sj i) (sl i)))
    (hsgndef : ∀ i, ov i = true → sgn i =
      (natRight v (sj i) (sl i) == (decide (Even (sj i)) == decide (Even (sj (τ i)))))) :
    ∃ p : Fin m → ℝ, StrictMono p ∧ (∀ i i', p i - p i' < 2 * Real.pi) ∧
      (∀ s t, K 0 s 0 = K 0 t 0 → K 0 s 2 = K 0 t 2 →
        ¬ (Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t) →
        ∃ i, (Real.sin s = Real.sin (p i) ∧ Real.cos s = Real.cos (p i)) ∧
          Real.sin t = Real.sin (p (τ i)) ∧ Real.cos t = Real.cos (p (τ i))) ∧
      (∀ i, ov i = true →
        K 0 (p i) 0 = K 0 (p (τ i)) 0 ∧ K 0 (p i) 2 = K 0 (p (τ i)) 2) ∧
      (∀ i, ov i = true → -(K 0 (p (τ i)) 1) < -(K 0 (p i) 1)) ∧
      ∀ i, ov i = true →
        (sgn i = true → 0 < deriv (fun u => K 0 u 0) (p i) * deriv (fun u => K 0 u 2) (p (τ i)) -
          deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 0) (p (τ i))) ∧
        (sgn i = false → deriv (fun u => K 0 u 0) (p i) * deriv (fun u => K 0 u 2) (p (τ i)) -
          deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 0) (p (τ i)) < 0) := by
  subst hv
  have hπ := Real.pi_pos
  have hsjn : ∀ i, sj i < n := fun i => lt_of_lt_of_le (hsj i) hn₀
  have hslN : ∀ i, sl i < w.length := fun i => by
    have := hsl i
    rwa [natWord_length] at this
  -- the strand and the letter of a passage
  obtain ⟨J, hJ⟩ : ∃ J : Fin m → Fin n, ∀ i, (J i).val = sj i :=
    ⟨fun i => ⟨sj i, hsjn i⟩, fun _ => rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ Lt : Fin m → Fin w.length, ∀ i, (Lt i).val = sl i :=
    ⟨fun i => ⟨sl i, hslN i⟩, fun _ => rfl⟩
  have hLtτ : ∀ i, Lt (τ i) = Lt i := fun i => Fin.ext (by rw [hLt, hLt, hτl])
  have hJτ : ∀ i, J (τ i) ≠ J i := fun i h => hτj i (by rw [← hJ, ← hJ, h])
  have htouch : ∀ i, (strandPerm (w.take (Lt i)) (J i)).val = (w.get (Lt i)).1.val ∨
      (strandPerm (w.take (Lt i)) (J i)).val = (w.get (Lt i)).1.val + 1 := fun i => by
    rw [slot_val, letter_val, hJ, hLt]
    exact hpart i
  have hright : ∀ i, natRight (natWord w) (sj i) (sl i) = true ↔
      (strandPerm (w.take (Lt i)) (J i)).val = (w.get (Lt i)).1.val + 1 := fun i => by
    rw [slot_val, letter_val, hJ, hLt]
    simp [natRight]
  have hsignL : ∀ i, ((natWord w).getD (sl i) (0, true)).2 = (w.get (Lt i)).2 := fun i => by
    rw [letter_sign, hLt]
  -- the strands
  have hlt : ∀ j, j < n → a j < b j := fun j hj => htr.chain.lt j (by omega)
  have hper : ∀ j, j < n → b j < a j + 2 * Real.pi := fun j hj =>
    htr.chain.lt_period j (by omega)
  have hon : ∀ (j : ℕ) (hj : j < n), ∀ t ∈ Icc (a j) (b j),
      K 0 t = point w ⟨j, hj⟩ (1 - K 0 t 2) := fun j hj => htr.chain.on j hj (by omega)
  have honJ : ∀ i, ∀ t ∈ Icc (a (sj i)) (b (sj i)), K 0 t = point w (J i) (1 - K 0 t 2) := by
    intro i t ht
    have := hon (sj i) (hsjn i) t ht
    rwa [show (⟨sj i, hsjn i⟩ : Fin n) = J i from Fin.ext (hJ i).symm] at this
  -- the heights of the crossings
  have hN : ∀ i : Fin m, (0 : ℝ) < w.length := fun i => by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (hslN i)
  have hgt0 : ∀ i, 0 < 1 - ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length ∧
      1 - ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length < 1 := by
    intro i
    have h1 : ((Lt i : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast (Lt i).isLt
    have h2 : ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length < 1 := by
      rw [div_lt_one (hN i)]
      linarith
    have h3 : 0 < ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length := by
      have : (0 : ℝ) ≤ ((Lt i : ℕ) : ℝ) := Nat.cast_nonneg _
      exact div_pos (by linarith) (hN i)
    exact ⟨by linarith, by linarith⟩
  -- the parameters of the crossings
  have hex : ∀ i, ∃ t ∈ Ioo (a (sj i)) (b (sj i)),
      K 0 t 2 = 1 - ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length := fun i =>
    exists_height_eq (hlt _ (hsjn i)) (htr.ends (hsjn i)) (hgt0 i).1 (hgt0 i).2
  choose p hpmem hph using hex
  have hpIcc : ∀ i, p i ∈ Icc (a (sj i)) (b (sj i)) := fun i => ⟨(hpmem i).1.le, (hpmem i).2.le⟩
  have hKp : ∀ i, K 0 (p i) = point w (J i) (((Lt i : ℕ) + 1 / 2 : ℝ) / w.length) := fun i => by
    have := honJ i (p i) (hpIcc i)
    rwa [hph i, sub_sub_cancel] at this
  have huniq : ∀ i t, t ∈ Icc (a (sj i)) (b (sj i)) →
      K 0 t 2 = 1 - ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length → t = p i := fun i t ht h =>
    injOn_height (hper _ (hsjn i)) (honJ i) ht (hpIcc i) (h.trans (hph i).symm)
  -- a lower letter is passed at a greater height
  have hhlt : ∀ i i', sl i < sl i' → K 0 (p i') 2 < K 0 (p i) 2 := by
    intro i i' h
    rw [hph, hph]
    have h1 : ((Lt i : ℕ) : ℝ) < ((Lt i' : ℕ) : ℝ) := by
      rw [hLt, hLt]
      exact_mod_cast h
    have h2 := div_lt_div_of_pos_right
      (show ((Lt i : ℕ) : ℝ) + 1 / 2 < (Lt i' : ℕ) + 1 / 2 by linarith) (hN i)
    linarith
  -- the order of the parameters
  have hp : StrictMono p := by
    intro i i' hii'
    rcases hord i i' hii' with h | ⟨h, h'⟩
    · have h1 := htr.chain.b_lt_a h (by have := hsjn i'; omega)
      linarith [(hpmem i).2, (hpmem i').1]
    · have hi' : p i' ∈ Icc (a (sj i)) (b (sj i)) := by
        rw [h]
        exact hpIcc i'
      have hends1 := htr.chain.start (sj i) (by have := hsjn i; omega)
      have hends2 := htr.chain.stop (sj i) (by have := hsjn i; omega)
      by_contra hle
      rw [not_lt] at hle
      by_cases hev : Even (sj i)
      · rw [if_pos hev] at h' hends1 hends2
        have h1 : K 0 (p i) 2 ≤ K 0 (p i') 2 :=
          (strictAntiOn_height (hlt _ (hsjn i)) (hper _ (hsjn i)) (hon _ (hsjn i)) hends1
            hends2).antitoneOn hi' (hpIcc i) hle
        exact absurd (hhlt i i' h') (not_lt.2 h1)
      · rw [if_neg hev] at h' hends1 hends2
        have h1 : K 0 (p i') 2 ≤ K 0 (p i) 2 :=
          (strictMonoOn_height (hlt _ (hsjn i)) (hper _ (hsjn i)) (hon _ (hsjn i)) hends1
            hends2).monotoneOn hi' (hpIcc i) hle
        exact absurd (hhlt i' i h') (not_lt.2 h1)
  have hw : ∀ i i', p i - p i' < 2 * Real.pi := by
    intro i i'
    have h1 := htr.chain.b_le_last (show sj i ≤ n - 1 by have := hsjn i; omega)
    have h2 := htr.chain.a_zero_le (show sj i' ≤ n - 1 by have := hsjn i'; omega)
    linarith [(hpmem i).2, (hpmem i').1, htr.last]
  -- the two strands of a crossing
  have hslot_ne : ∀ i, strandPerm (w.take (Lt i)) (J (τ i)) ≠ strandPerm (w.take (Lt i)) (J i) :=
    fun i h => hJτ i ((strandPerm _).injective h)
  have htouchτ : ∀ i, (strandPerm (w.take (Lt i)) (J (τ i))).val = (w.get (Lt i)).1.val ∨
      (strandPerm (w.take (Lt i)) (J (τ i))).val = (w.get (Lt i)).1.val + 1 := fun i => by
    have := htouch (τ i)
    rwa [hLtτ] at this
  have hKτ : ∀ i, K 0 (p (τ i)) = point w (J (τ i)) (((Lt i : ℕ) + 1 / 2 : ℝ) / w.length) :=
    fun i => by
      have := hKp (τ i)
      rwa [hLtτ] at this
  have hphτ : ∀ i, K 0 (p (τ i)) 2 = 1 - ((Lt i : ℕ) + 1 / 2 : ℝ) / w.length := fun i => by
    have := hph (τ i)
    rwa [hLtτ] at this
  have hτright : ∀ i, (strandPerm (w.take (Lt i)) (J i)).val = (w.get (Lt i)).1.val →
      (strandPerm (w.take (Lt i)) (J (τ i))).val = (w.get (Lt i)).1.val + 1 := fun i h => by
    rcases htouchτ i with h' | h'
    · exact absurd (Fin.ext (h'.trans h.symm)) (hslot_ne i)
    · exact h'
  have hτleft : ∀ i, (strandPerm (w.take (Lt i)) (J i)).val = (w.get (Lt i)).1.val + 1 →
      (strandPerm (w.take (Lt i)) (J (τ i))).val = (w.get (Lt i)).1.val := fun i h => by
    rcases htouchτ i with h' | h'
    · exact h'
    · exact absurd (Fin.ext (h'.trans h.symm)) (hslot_ne i)
  have hxy : ∀ i, ov i = true →
      K 0 (p i) 0 = K 0 (p (τ i)) 0 ∧ K 0 (p i) 2 = K 0 (p (τ i)) 2 := fun i _ =>
    ⟨by rw [cross_first (hKp i) (htouch i), cross_first (hKτ i) (htouchτ i)], by rw [hph, hphτ]⟩
  -- which strand is in front
  have hov : ∀ i, ov i = true → -(K 0 (p (τ i)) 1) < -(K 0 (p i) 1) := by
    intro i hi
    have hdef := hovdef i
    rw [hi, hsignL] at hdef
    rcases htouch i with h | h
    · have hnr : natRight (natWord w) (sj i) (sl i) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        have := (hright i).1 hc
        omega
      rw [hnr] at hdef
      rw [cross_second_left (hKp i) h, cross_second_right (hKτ i) (hτright i h)]
      generalize (w.get (Lt i)).2 = sg at hdef ⊢
      cases sg <;> first
        | exact absurd hdef (by decide)
        | (simp only [cond_false]; norm_num)
    · have hnr : natRight (natWord w) (sj i) (sl i) = true := (hright i).2 h
      rw [hnr] at hdef
      rw [cross_second_right (hKp i) h, cross_second_left (hKτ i) (hτleft i h)]
      generalize (w.get (Lt i)).2 = sg at hdef ⊢
      cases sg <;> first
        | exact absurd hdef (by decide)
        | (simp only [cond_true]; norm_num)
  -- the signs of the crossings
  have hdy : ∀ i, (Even (sj i) → deriv (fun u => K 0 u 2) (p i) < 0) ∧
      (¬ Even (sj i) → 0 < deriv (fun u => K 0 u 2) (p i)) := fun i =>
    ⟨fun h => htr.deriv_height_neg (hsjn i) h (hpmem i),
      fun h => htr.deriv_height_pos (hsjn i) h (hpmem i)⟩
  have hsgn : ∀ i, ov i = true →
      (sgn i = true → 0 < deriv (fun u => K 0 u 0) (p i) * deriv (fun u => K 0 u 2) (p (τ i)) -
        deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 0) (p (τ i))) ∧
      (sgn i = false → deriv (fun u => K 0 u 0) (p i) * deriv (fun u => K 0 u 2) (p (τ i)) -
        deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 0) (p (τ i)) < 0) := by
    intro i hi
    have hdef := hsgndef i hi
    have hc : (0 : ℝ) < Real.pi * w.length := mul_pos hπ (hN i)
    have hAB : ((decide (Even (sj i)) == decide (Even (sj (τ i)))) = true →
        0 < deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 2) (p (τ i))) ∧
      ((decide (Even (sj i)) == decide (Even (sj (τ i)))) = false →
        deriv (fun u => K 0 u 2) (p i) * deriv (fun u => K 0 u 2) (p (τ i)) < 0) := by
      by_cases h1 : Even (sj i) <;> by_cases h2 : Even (sj (τ i))
      · exact ⟨fun _ => mul_pos_of_neg_of_neg ((hdy i).1 h1) ((hdy (τ i)).1 h2),
          fun h => by simp [h1, h2] at h⟩
      · exact ⟨fun h => by simp [h1, h2] at h,
          fun _ => mul_neg_of_neg_of_pos ((hdy i).1 h1) ((hdy (τ i)).2 h2)⟩
      · exact ⟨fun h => by simp [h1, h2] at h,
          fun _ => mul_neg_of_pos_of_neg ((hdy i).2 h1) ((hdy (τ i)).1 h2)⟩
      · exact ⟨fun _ => mul_pos ((hdy i).2 h1) ((hdy (τ i)).2 h2),
          fun h => by simp [h1, h2] at h⟩
    rcases htouch i with h | h
    · have hnr : natRight (natWord w) (sj i) (sl i) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        have := (hright i).1 hc
        omega
      rw [hnr] at hdef
      rw [cross_deriv_left (honJ i) (hpmem i) (hph i) h,
        cross_deriv_right (honJ (τ i)) (hpmem (τ i)) (hphτ i) (hτright i h)]
      generalize deriv (fun u => K 0 u 2) (p i) = A at hAB ⊢
      generalize deriv (fun u => K 0 u 2) (p (τ i)) = B at hAB ⊢
      have e : Real.pi * (w.length * -A) * B - A * (-Real.pi * (w.length * -B)) =
          -(2 * (Real.pi * w.length) * (A * B)) := by ring
      rw [e]
      constructor
      · intro hs
        have := hAB.2 (by rw [hs] at hdef; cases hb : (decide (Even (sj i)) ==
          decide (Even (sj (τ i)))) <;> simp [hb] at hdef ⊢)
        nlinarith
      · intro hs
        have := hAB.1 (by rw [hs] at hdef; cases hb : (decide (Even (sj i)) ==
          decide (Even (sj (τ i)))) <;> simp [hb] at hdef ⊢)
        nlinarith
    · have hnr : natRight (natWord w) (sj i) (sl i) = true := (hright i).2 h
      rw [hnr] at hdef
      rw [cross_deriv_right (honJ i) (hpmem i) (hph i) h,
        cross_deriv_left (honJ (τ i)) (hpmem (τ i)) (hphτ i) (hτleft i h)]
      generalize deriv (fun u => K 0 u 2) (p i) = A at hAB ⊢
      generalize deriv (fun u => K 0 u 2) (p (τ i)) = B at hAB ⊢
      have e : -Real.pi * (w.length * -A) * B - A * (Real.pi * (w.length * -B)) =
          2 * (Real.pi * w.length) * (A * B) := by ring
      rw [e]
      constructor
      · intro hs
        have := hAB.1 (by rw [hs] at hdef; cases hb : (decide (Even (sj i)) ==
          decide (Even (sj (τ i)))) <;> simp [hb] at hdef ⊢)
        nlinarith
      · intro hs
        have := hAB.2 (by rw [hs] at hdef; cases hb : (decide (Even (sj i)) ==
          decide (Even (sj (τ i)))) <;> simp [hb] at hdef ⊢)
        nlinarith
  -- the strands lie in the box
  have hinbox : ∀ (j : ℕ), j < n → ∀ t ∈ Icc (a j) (b j), K 0 t ∈ braidBox n := by
    intro j hj t ht
    have hat : a j ∈ Icc (a j) (b j) := ⟨le_rfl, (hlt j hj).le⟩
    have hbt : b j ∈ Icc (a j) (b j) := ⟨(hlt j hj).le, le_rfl⟩
    have h01 : 0 ≤ 1 - K 0 t 2 ∧ 1 - K 0 t 2 ≤ 1 := by
      rcases htr.ends hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hanti := (strictAntiOn_height (hlt j hj) (hper j hj) (hon j hj) h1 h2).antitoneOn
        have h3 : K 0 t 2 ≤ K 0 (a j) 2 := hanti hat ht ht.1
        have h4 : K 0 (b j) 2 ≤ K 0 t 2 := hanti ht hbt ht.2
        constructor <;> linarith
      · have hmono := (strictMonoOn_height (hlt j hj) (hper j hj) (hon j hj) h1 h2).monotoneOn
        have h3 : K 0 (a j) 2 ≤ K 0 t 2 := hmono hat ht ht.1
        have h4 : K 0 t 2 ≤ K 0 (b j) 2 := hmono ht hbt ht.2
        constructor <;> linarith
    have hmem : K 0 t ∈ geometricBraid w := by
      rw [hon j hj t ht]
      exact point_mem_geometricBraid w _ h01.1 h01.2
    rw [← hbox] at hmem
    exact hmem.2
  -- a strand that meets a letter is one of the first strands
  have hlow : ∀ (l : Fin w.length) (j : ℕ) (hj : j < n),
      ((strandPerm (w.take l) ⟨j, hj⟩).val = (w.get l).1.val ∨
        (strandPerm (w.take l) ⟨j, hj⟩).val = (w.get l).1.val + 1) → j < n₀ := by
    intro l j hj h
    have hlet : (w.get l).1.val + 1 < n₀ :=
      hletters ((w.get l).1.val, (w.get l).2) (List.mem_map.2 ⟨w.get l, List.get_mem _ _, rfl⟩)
    by_contra hge
    rw [not_lt] at hge
    have hself : natPos ((natWord w).take l) j = j :=
      natPos_eq_self fun x hx => lt_of_lt_of_le (hletters x (List.mem_of_mem_take hx)) hge
    have hsv : (strandPerm (w.take l) ⟨j, hj⟩).val = natPos ((natWord w).take l) j :=
      slot_val w ⟨j, hj⟩ l
    omega
  -- the double points of the projection
  have key : ∀ s t, s ∈ Ico (a 0) (a 0 + 2 * Real.pi) → t ∈ Ico (a 0) (a 0 + 2 * Real.pi) →
      K 0 s 0 = K 0 t 0 → K 0 s 2 = K 0 t 2 → s ≠ t → ∃ i, s = p i ∧ t = p (τ i) := by
    intro s t hs ht hx hy hne
    have hclose : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hsmem : K 0 s ∈ K.carrier := mem_iUnion.2 ⟨0, s, rfl⟩
    have htmem : K 0 t ∈ K.carrier := mem_iUnion.2 ⟨0, t, rfl⟩
    -- a point outside the box is not below or above a point of a strand
    have hmixed : ∀ s t, K 0 s 0 = K 0 t 0 → K 0 s 2 = K 0 t 2 → K 0 s ∈ braidBox n →
        K 0 t ∉ braidBox n → False := by
      intro s t hx hy hsin htout
      have h1 := hplane _ (mem_iUnion.2 ⟨0, t, rfl⟩) htout
      apply htout
      obtain ⟨h0, h0', -, -, h2, h2'⟩ := hsin
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hx]; exact h0
      · rw [← hx]; exact h0'
      · rw [h1]; norm_num
      · rw [h1]; norm_num
      · rw [← hy]; exact h2
      · rw [← hy]; exact h2'
    rcases htr.mem_or hn hs with ⟨j, hj, hsj'⟩ | hsout
    · rcases htr.mem_or hn ht with ⟨j', hj', htj'⟩ | htout
      · by_cases hjj : j = j'
        · subst hjj
          exact absurd (injOn_height (hper j hj) (hon j hj) hsj' htj' hy) hne
        · have hne' : (⟨j, hj⟩ : Fin n) ≠ ⟨j', hj'⟩ := fun h => hjj (Fin.mk.inj h)
          have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (hon j hj s hsj')
          have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (hon j' hj' t htj')
          simp only [point_apply_zero] at h1 h2
          rw [← hy] at h2
          obtain ⟨l, hl, hslots⟩ := (strand_re_eq_iff w hne' _).1 (h1.symm.trans (hx.trans h2))
          have hNpos : (0 : ℝ) < w.length := by
            exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) l.isLt
          have hhs : K 0 s 2 = 1 - ((l : ℕ) + 1 / 2 : ℝ) / w.length := by
            rw [← hl]
            field_simp
            ring
          have hsv : (strandPerm (w.take l) ⟨j, hj⟩).val = natPos ((natWord w).take l) j :=
            slot_val w ⟨j, hj⟩ l
          have hj1 : (strandPerm (w.take l) ⟨j, hj⟩).val = (w.get l).1.val ∨
              (strandPerm (w.take l) ⟨j, hj⟩).val = (w.get l).1.val + 1 := by
            rcases hslots with h | h
            · exact Or.inl h.1
            · exact Or.inr h.1
          have htouchj : natTouches (natWord w) j l := by
            unfold natTouches
            rw [← hsv, ← letter_val]
            exact hj1
          obtain ⟨i, hij, hil⟩ := hcomplete j (hlow l j hj hj1) l
            (by rw [natWord_length]; exact l.isLt) htouchj
          obtain rfl : Lt i = l := Fin.ext (by rw [hLt, hil])
          have hJi : J i = ⟨j, hj⟩ := Fin.ext (by rw [hJ, hij])
          have hsi : s = p i := huniq i s (by rw [hij]; exact hsj') hhs
          have hJτi : J (τ i) = ⟨j', hj'⟩ := by
            apply (strandPerm (w.take (Lt i))).injective
            apply Fin.ext
            have h3 := htouchτ i
            have h4 := hslot_ne i
            rw [hJi] at h4
            rcases hslots with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rcases h3 with h3 | h3
              · exact absurd (Fin.ext (h3.trans ha.symm)) h4
              · exact h3.trans hb.symm
            · rcases h3 with h3 | h3
              · exact h3.trans hb.symm
              · exact absurd (Fin.ext (h3.trans ha.symm)) h4
          have hτj' : sj (τ i) = j' := by rw [← hJ, hJτi]
          have hti : t = p (τ i) := huniq (τ i) t (by rw [hτj']; exact htj')
            (by rw [hLtτ, ← hy]; exact hhs)
          exact ⟨i, hsi, hti⟩
      · exact (hmixed s t hx hy (hinbox j hj s hsj') htout).elim
    · rcases htr.mem_or hn ht with ⟨j', hj', htj'⟩ | htout
      · exact (hmixed t s hx.symm hy.symm (hinbox j' hj' t htj') hsout).elim
      · have h1 := hplane _ hsmem hsout
        have h2 := hplane _ htmem htout
        have heq : K 0 s = K 0 t := by
          ext c
          fin_cases c
          · exact hx
          · exact h1.trans h2.symm
          · exact hy
        exact absurd (eq_of_apply_eq heq hclose) hne
  have hcl : ∀ s t, K 0 s 0 = K 0 t 0 → K 0 s 2 = K 0 t 2 →
      ¬ (Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t) →
      ∃ i, (Real.sin s = Real.sin (p i) ∧ Real.cos s = Real.cos (p i)) ∧
        Real.sin t = Real.sin (p (τ i)) ∧ Real.cos t = Real.cos (p (τ i)) := by
    intro s t hx hy hne
    obtain ⟨zs, hzs, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s (a 0)
    obtain ⟨zt, hzt, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (a 0)
    have e1 : ∀ (u : ℝ) (z : ℤ), Real.sin (u + z • (2 * Real.pi)) = Real.sin u ∧
        Real.cos (u + z • (2 * Real.pi)) = Real.cos u := by
      intro u z
      rw [zsmul_eq_mul, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩
    have hne' : s + zs • (2 * Real.pi) ≠ t + zt • (2 * Real.pi) := by
      intro h
      apply hne
      rw [← (e1 s zs).1, ← (e1 s zs).2, ← (e1 t zt).1, ← (e1 t zt).2, h]
      exact ⟨rfl, rfl⟩
    obtain ⟨i, hi1, hi2⟩ := key _ _ hzs hzt
      (by rw [apply_add_zsmul, apply_add_zsmul]; exact hx)
      (by rw [apply_add_zsmul, apply_add_zsmul]; exact hy) hne'
    refine ⟨i, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← hi1, (e1 s zs).1]
    · rw [← hi1, (e1 s zs).2]
    · rw [← hi2, (e1 t zt).1]
    · rw [← hi2, (e1 t zt).2]
  exact ⟨p, hp, hw, hcl, hxy, hov, hsgn⟩

/-- **The diagram of a knot that runs along the strands of a braid.** Let the knot `K` meet the box
of the braids on `n` strands in the geometric braid of `w`, lie outside the box in the plane of
the picture, and run once along all strands. Let `v` be the word `w` with its letters numbered by
natural numbers, all of them among the first `n₀` strands. Let the tables `sj` and `sl` list the
passages of the strands through the letters in the order in which the knot makes them: the
passage `i` is that of the strand `sj i` through the letter number `sl i`, the strands come in
increasing order, and the letters of a strand in increasing order if the number of the strand is
even and in decreasing order if it is odd. Let `τ` exchange the two passages through each letter,
and let `ov` and `sgn` tell which of the two strands is in front and whether the crossing is
positive. If a code `P` with the direction `o` and a table `slot` of the passages of its darts fit
these tables as in `Diagram.PD.isDiagramOf_of_slots`, then `(P, o)` is a diagram of `K` seen from
the front: of the image of `K` under the rotation that turns the plane of the picture into the
horizontal plane. -/
theorem isDiagramOf_of_table (hn : 0 < n)
    (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    {a b : ℕ → ℝ} (htr : IsTraversal w K a b)
    {v : List (ℕ × Bool)} (hv : natWord w = v) {n₀ : ℕ} (hn₀ : n₀ ≤ n)
    (hletters : ∀ x ∈ v, x.1 + 1 < n₀)
    {m : ℕ} {sj sl : Fin m → ℕ} {τ : Fin m → Fin m} {ov sgn : Fin m → Bool}
    (hsj : ∀ i, sj i < n₀) (hsl : ∀ i, sl i < v.length)
    (hpart : ∀ i, natTouches v (sj i) (sl i))
    (hord : ∀ i i', i < i' →
      sj i < sj i' ∨ (sj i = sj i' ∧ if Even (sj i) then sl i < sl i' else sl i' < sl i))
    (hτ : ∀ i, τ (τ i) = i) (hτl : ∀ i, sl (τ i) = sl i) (hτj : ∀ i, sj (τ i) ≠ sj i)
    (hcomplete : ∀ j < n₀, ∀ l < v.length, natTouches v j l → ∃ i, sj i = j ∧ sl i = l)
    (hovdef : ∀ i, ov i = ((v.getD (sl i) (0, true)).2 == natRight v (sj i) (sl i)))
    (hsgndef : ∀ i, ov i = true → sgn i =
      (natRight v (sj i) (sl i) == (decide (Even (sj i)) == decide (Even (sj (τ i))))))
    (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    {P : PD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsDiagramOf o (K.mapEquiv (Knot.rotX (-(Real.pi / 2)))) := by
  obtain ⟨p, hp, hw, hcl, hxy, hov, hsgn⟩ := exists_parameters_of_table hn hbox hplane htr hv hn₀
    hletters hsj hsl hpart hord hτl hτj hcomplete hovdef hsgndef
  exact Diagram.PD.isDiagramOf_of_slots (K.mapEquiv (Knot.rotX (-(Real.pi / 2))))
    (x := fun t => K 0 t 0) (y := fun t => K 0 t 2) (z := fun t => -(K 0 t 1))
    (dx := fun t => deriv (fun u => K 0 u 0) t) (dy := fun t => deriv (fun u => K 0 u 2) t)
    (mapEquiv_rotX_apply K) (fun t => hasDerivAt_coord K 0 t) (fun t => hasDerivAt_coord K 2 t)
    (htr.deriv_ne_zero hn hplane) hp hw hτ hcl hov' hsgn' hxy hov hsgn hopp hpartner hover hsign
    hinj hsurj hedge hloops hcr

/-- **A raw code with the table of a knot that runs along the strands of a braid is planar.**
Under the hypotheses of `Braid.Traversal.isDiagramOf_of_table`, for a raw code `P` in the place of
the code, `P` satisfies Euler's formula for the sphere: the knot, seen from the front, is a
drawing of it. -/
theorem isPlanar_of_table (hn : 0 < n)
    (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hplane : ∀ p ∈ K.carrier, p ∉ braidBox n → p 1 = 0)
    {a b : ℕ → ℝ} (htr : IsTraversal w K a b)
    {v : List (ℕ × Bool)} (hv : natWord w = v) {n₀ : ℕ} (hn₀ : n₀ ≤ n)
    (hletters : ∀ x ∈ v, x.1 + 1 < n₀)
    {m : ℕ} {sj sl : Fin m → ℕ} {τ : Fin m → Fin m} {ov sgn : Fin m → Bool}
    (hsj : ∀ i, sj i < n₀) (hsl : ∀ i, sl i < v.length)
    (hpart : ∀ i, natTouches v (sj i) (sl i))
    (hord : ∀ i i', i < i' →
      sj i < sj i' ∨ (sj i = sj i' ∧ if Even (sj i) then sl i < sl i' else sl i' < sl i))
    (hτ : ∀ i, τ (τ i) = i) (hτl : ∀ i, sl (τ i) = sl i) (hτj : ∀ i, sj (τ i) ≠ sj i)
    (hcomplete : ∀ j < n₀, ∀ l < v.length, natTouches v j l → ∃ i, sj i = j ∧ sl i = l)
    (hovdef : ∀ i, ov i = ((v.getD (sl i) (0, true)).2 == natRight v (sj i) (sl i)))
    (hsgndef : ∀ i, ov i = true → sgn i =
      (natRight v (sj i) (sl i) == (decide (Even (sj i)) == decide (Even (sj (τ i))))))
    (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    {P : RawPD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsPlanar := by
  obtain ⟨p, hp, hw, hcl, hxy, hov, hsgn⟩ := exists_parameters_of_table hn hbox hplane htr hv hn₀
    hletters hsj hsl hpart hord hτl hτj hcomplete hovdef hsgndef
  exact Diagram.RawPD.isPlanar_of_slots (K.mapEquiv (Knot.rotX (-(Real.pi / 2))))
    (x := fun t => K 0 t 0) (y := fun t => K 0 t 2) (z := fun t => -(K 0 t 1))
    (dx := fun t => deriv (fun u => K 0 u 0) t) (dy := fun t => deriv (fun u => K 0 u 2) t)
    (mapEquiv_rotX_apply K) (fun t => hasDerivAt_coord K 0 t) (fun t => hasDerivAt_coord K 2 t)
    (htr.deriv_ne_zero hn hplane) hp hw hτ hcl hov' hsgn' hxy hov hsgn hopp hpartner hover hsign
    hinj hsurj hedge hloops hcr

end Table

end Traversal

end Braid
