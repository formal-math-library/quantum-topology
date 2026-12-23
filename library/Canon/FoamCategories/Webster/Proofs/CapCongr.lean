import Canon.FoamCategories.Webster.Proofs.CapOp

/-!
# Congruences below the box of a cap

Diagrams below a cap are compared modulo what is killed below the box. Two of them that keep
what is killed agree there when they agree below each arrangement of the box. A black strand
that goes under the cap and back is to be a scalar (`FloerLinks.Webster.Stendhal.HasFrameLoops`);
then two
strands that go under the box from opposite sides may cross on either side of it.

## Main definitions

* `FloerLinks.Webster.Stendhal.Carries`: a diagram keeps what is killed from one frame to
  another.
* `FloerLinks.Webster.Stendhal.HasFrameLoops`: the loops under the box are scalars.

## Main statements

* `FloerLinks.Webster.Stendhal.Carries.sub_mem`: agreement is checked below each arrangement of
  the box.
* `FloerLinks.Webster.Stendhal.slide_tau_slideBack_sub_mem`: two strands from opposite sides.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open FoamCat.Webster (gapSkip gapSkip_val)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w w' w'' : Triple ν l} {p p' p'' : ℕ}

variable (P Λ) in
/-- A diagram takes what is killed in one frame of the box to what is killed in another. -/
def Carries (R : Set (StendhalAlgebra P (boxLabels Λ j) g)) (h : w.IsGap j p) (h' : w'.IsGap j p')
    (f : StendhalAlgebra P Λ (ν + g)) : Prop :=
  ∀ y ∈ frameKilled P Λ R h, f * y ∈ frameKilled P Λ R h'

variable {h : w.IsGap j p} {h' : w'.IsGap j p'} {h'' : w''.IsGap j p''}
  {f f' a b : StendhalAlgebra P Λ (ν + g)}

/-- Compositions carry. -/
lemma Carries.mul (hf' : Carries P Λ R h' h'' f') (hf : Carries P Λ R h h' f) :
    Carries P Λ R h h'' (f' * f) := fun y hy => by
  rw [mul_assoc]; exact hf' _ (hf y hy)

/-- Sums carry. -/
lemma Carries.add (hf : Carries P Λ R h h' f) (hf' : Carries P Λ R h h' f') :
    Carries P Λ R h h' (f + f') := fun y hy => by
  rw [add_mul]; exact add_mem (hf y hy) (hf' y hy)

/-- Multiples carry. -/
lemma Carries.smul (c : k) (hf : Carries P Λ R h h' f) : Carries P Λ R h h' (c • f) :=
  fun y hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hf y hy)

/-- Nothing carries everything. -/
lemma carries_zero : Carries P Λ R h h' 0 := fun y _ => by rw [zero_mul]; exact zero_mem _

/-- The straight diagram carries. -/
lemma carries_one : Carries P Λ R h h 1 := fun y hy => by rwa [one_mul]

/-- Congruent diagrams stay congruent below a diagram that carries. -/
lemma Carries.mul_sub_mem (hf : Carries P Λ R h h' f) (hab : a - b ∈ frameKilled P Λ R h) :
    f * a - f * b ∈ frameKilled P Λ R h' := by
  rw [← mul_sub]; exact hf _ hab

/-- Congruent diagrams stay congruent above any diagram. -/
lemma sub_mul_mem (hab : a - b ∈ frameKilled P Λ R h) (c : StendhalAlgebra P Λ (ν + g)) :
    a * c - b * c ∈ frameKilled P Λ R h := by
  rw [← sub_mul]; exact mul_mem_frameKilled_right hab c

/-- The complement of the box is killed. -/
lemma one_sub_unit_mem (h : w.IsGap j p) :
    1 - (frame Λ g h).unit P ∈ frameKilled P Λ R h :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨1, .inl (mul_one _).symm⟩)

/-- Two diagrams that carry agree when they agree below each arrangement of the box. -/
theorem Carries.sub_mem (hf : Carries P Λ R h h' f) (hf' : Carries P Λ R h h' f')
    (H : ∀ z, (f - f') * (frame Λ g h).idem P z ∈ frameKilled P Λ R h') :
    f - f' ∈ frameKilled P Λ R h' := by
  have h1 : (f - f') * (1 - (frame Λ g h).unit P) ∈ frameKilled P Λ R h' := by
    rw [sub_mul]
    exact Submodule.sub_mem _ (hf _ (one_sub_unit_mem h)) (hf' _ (one_sub_unit_mem h))
  have h2 : (f - f') * (frame Λ g h).unit P ∈ frameKilled P Λ R h' := by
    rw [← Placement.sum_idem, Finset.mul_sum]
    exact sum_mem fun z _ => H z
  simpa [mul_sub] using add_mem h1 h2

/-- A diagram that carries is killed when it is killed below each arrangement of the box. -/
lemma Carries.mem (hf : Carries P Λ R h h' f)
    (H : ∀ z, f * e P Λ (insertBox w p z) ∈ frameKilled P Λ R h') :
    f ∈ frameKilled P Λ R h' := by
  simpa using hf.sub_mem carries_zero fun z => by simpa [idem_frame] using H z

/-- What factors through a black strand at an edge of the box is killed. -/
lemma mem_frameKilled_of_badSpan (hR : HasBlackEdges R) (h : w.IsGap j p) {q : ℕ}
    (hq : q = p ∨ q = p + (KLR.size g + 2) - 1) {y : StendhalAlgebra P Λ (ν + g)}
    (hy : y ∈ badSpan (windowAlg P Λ (ν + g) p (KLR.size g + 2)) q) :
    y ∈ frameKilled P Λ R h :=
  Submodule.mem_sup_left (mem_placedKilled_of_badSpan hR rfl rfl hq (by omega) hy)

/-- Dots away from the box carry. -/
lemma carries_x (h : w.IsGap j p) {c : ℕ} (hc : c < p ∨ p + (KLR.size g + 2) ≤ c) :
    Carries P Λ R h h (x P Λ (ν + g) c) := fun _ hy => x_mul_mem_frameKilled h hc hy

/-- Powers of dots away from the box carry. -/
lemma carries_x_pow (h : w.IsGap j p) {c : ℕ} (hc : c < p ∨ p + (KLR.size g + 2) ≤ c) :
    ∀ n : ℕ, Carries P Λ R h h (x P Λ (ν + g) c ^ n)
  | 0 => by simpa using carries_one
  | n + 1 => by rw [pow_succ]; exact (carries_x_pow h hc n).mul (carries_x h hc)

/-- Crossings on the left of the box carry. -/
lemma carries_tau_left (h : w.IsGap j p) {b : ℕ} (h' : (w.swap b).IsGap j p) (hb : b + 1 < p) :
    Carries P Λ R h h' (tau P Λ (ν + g) b) := fun _ hy => tau_mul_mem_frameKilled_left h h' hb hy

/-- Crossings on the right of the box carry. -/
lemma carries_tau_right (h : w.IsGap j p) {b : ℕ} (h' : (w.swap b).IsGap j p) (hb : p ≤ b) :
    Carries P Λ R h h' (tau P Λ (ν + g) (b + (KLR.size g + 2))) :=
  fun _ hy => tau_mul_mem_frameKilled_right h h' hb hy

/-- Crossings on the right of the box carry back. -/
lemma carries_tau_right_swap (h : w.IsGap j p) {b : ℕ} (h' : (w.swap b).IsGap j p) (hb : p ≤ b) :
    Carries P Λ R h' h (tau P Λ (ν + g) (b + (KLR.size g + 2))) := fun y hy => by
  have key : ∀ {u : Triple ν l} (hu : u.IsGap j p), u = w →
      ∀ z ∈ frameKilled P Λ R hu, z ∈ frameKilled P Λ R h := by
    rintro u hu rfl z hz
    exact hz
  exact key (h'.swap (by omega)) (Triple.swap_swap w b) _
    (tau_mul_mem_frameKilled_right h' _ hb hy)

/-- A slide carries from a frame to its neighbour. -/
lemma carries_slide (hR : HasBlackEdges R) {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) :
    Carries P Λ R h h' (slide P Λ (ν + g) p (KLR.size g + 2)) :=
  fun _ hy => slide_mul_mem_frameKilled hR h h' ho hy

/-- A slide back carries from a frame to its neighbour. -/
lemma carries_slideBack (hR : HasBlackEdges R) {o : Option I} (h : w.IsGap j p)
    (h' : w.IsGap j (p + 1)) (ho : w.1[p]? = some o) :
    Carries P Λ R h' h (slideBack P Λ (ν + g) p (KLR.size g + 2)) :=
  fun _ hy => slideBack_mul_mem_frameKilled hR h h' ho hy

/-! ### Strands beside the box -/

/-- A split triple with the box inserted on the right of its middle part. -/
lemma insertBox_val_left {l₁ M l₂ : List (Option I)} (hw : w.1 = l₁ ++ M ++ l₂)
    (hp : l₁.length + M.length ≤ p) (z : Triple g 2) :
    (insertBox w p z).1 = l₁ ++ M ++
      (l₂.take (p - (l₁ ++ M).length) ++ z.1 ++ l₂.drop (p - (l₁ ++ M).length)) := by
  rw [insertBox_val, hw, List.take_append, List.drop_append,
    List.take_of_length_le (by simpa using hp), List.drop_of_length_le (by simpa using hp)]
  simp [List.append_assoc]

/-- A split triple with the box inserted on the left of its middle part. -/
lemma insertBox_val_right {l₁ M l₂ : List (Option I)} (hw : w.1 = l₁ ++ M ++ l₂)
    (hp : p ≤ l₁.length) (z : Triple g 2) :
    (insertBox w p z).1 = (l₁.take p ++ z.1 ++ l₁.drop p) ++ M ++ l₂ := by
  rw [insertBox_val, hw, List.append_assoc l₁ M, List.take_append_of_le_length hp,
    List.drop_append_of_le_length hp]
  simp [List.append_assoc]

/-- The strands before a middle part on the right of the box. -/
lemma length_insert_right {l₁ : List (Option I)} (hp : p ≤ l₁.length) (z : Triple g 2) :
    (l₁.take p ++ z.1 ++ l₁.drop p).length = l₁.length + (KLR.size g + 2) := by
  simp [hp]
  omega

/-- The red strands before a middle part on the right of the box. -/
lemma redCount_insert_right {l₁ : List (Option I)} (z : Triple g 2) :
    redCount (l₁.take p ++ z.1 ++ l₁.drop p) = redCount l₁ + 2 := by
  have h := congrArg redCount (List.take_append_drop p l₁)
  rw [redCount_append] at h
  simp [z.redCount_eq]
  omega

/-- The red strands on the left of the box have the labels of those above. -/
lemma redCount_left_lt {l₁ M l₂ : List (Option I)} (h : w.IsGap j p)
    (hw : w.1 = l₁ ++ M ++ l₂) (hp : l₁.length + M.length ≤ p) :
    redCount l₁ + redCount M ≤ j := by
  rw [← h.2, hw, List.take_append, List.take_of_length_le (by simpa using hp)]
  simp

/-- The red strands on the right of the box come after those above on its left. -/
lemma le_redCount_right {l₁ l₂ : List (Option I)} (h : w.IsGap j p) (hw : w.1 = l₁ ++ l₂)
    (hp : p ≤ l₁.length) : (j : ℕ) ≤ redCount l₁ := by
  rw [← h.2, hw, List.take_append_of_le_length hp]
  have h := congrArg redCount (List.take_append_drop p l₁)
  rw [redCount_append] at h
  omega

/-! ### Loops under the box -/

variable (P Λ) in
/-- A black strand of colour `i` that goes under the box and back is the scalar `s i`, on either
side of the box. -/
def HasFrameLoops (R : Set (StendhalAlgebra P (boxLabels Λ j) g)) (s : I → kˣ) (ν : I →₀ ℕ) :
    Prop :=
  ∀ (w : Triple ν l) (p : ℕ) (i : I) (h : w.IsGap j p) (h' : w.IsGap j (p + 1)),
    w.1[p]? = some (some i) →
      slide P Λ (ν + g) p (KLR.size g + 2) * slideBack P Λ (ν + g) p (KLR.size g + 2) -
          (s i : k) • 1 ∈ frameKilled P Λ R h' ∧
      slideBack P Λ (ν + g) p (KLR.size g + 2) * slide P Λ (ν + g) p (KLR.size g + 2) -
          (s i : k) • 1 ∈ frameKilled P Λ R h

/-- Two strands of colours `i`, `i'` from opposite sides of the box, in the places `a` and
`a + 1` above: their crossing may be taken on the left or on the right of the box. -/
theorem slide_tau_slideBack_sub_mem (hR : HasBlackEdges R) {s : I → kˣ}
    (hs : HasFrameLoops P Λ R s ν) {i i' : I} {a : ℕ} (hi : w.1[a]? = some (some i))
    (hi' : w.1[a + 1]? = some (some i')) (h₀ : w.IsGap j a) (h₁ : w.IsGap j (a + 1))
    (h₂ : (w.swap a).IsGap j (a + 1)) :
    (slide P Λ (ν + g) a (KLR.size g + 2) * tau P Λ (ν + g) (a + (KLR.size g + 2)) *
        slideBack P Λ (ν + g) a (KLR.size g + 2)) -
      slideBack P Λ (ν + g) (a + 1) (KLR.size g + 2) * tau P Λ (ν + g) a *
        slide P Λ (ν + g) (a + 1) (KLR.size g + 2) ∈ frameKilled P Λ R h₂ := by
  have hlen : a + 1 < KLR.size ν + l := by
    simpa using (List.getElem?_eq_some_iff.1 hi').1
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ hlen
  have hsw := Triple.swap_val_append hw ha
  have hoo : o = some i ∧ o' = some i' := by
    rw [hw, ha] at hi hi'
    simp at hi hi'
    exact ⟨hi, hi'⟩
  obtain ⟨rfl, rfl⟩ := hoo
  have hs1 : (w.swap a).1[a]? = some (some i') := by rw [hsw, ha]; simp
  have hs2 : (w.swap a).1[a + 1]? = some (some i) := by rw [hsw, ha]; simp
  have hr : redCount l₁ = j := by
    have := h₀.2
    rw [hw, ha] at this
    simpa using this
  have g2 : w.IsGap j (a + 2) := ⟨hlen, by
    rw [hw, ha, List.take_length_add_append]; simp [hr]⟩
  have g2' : (w.swap a).IsGap j (a + 2) := ⟨hlen, by
    rw [hsw, ha, List.take_length_add_append]; simp [hr]⟩
  have g0' : (w.swap a).IsGap j a := ⟨by omega, by rw [hsw, ha]; simp [hr]⟩
  set S := slide P Λ (ν + g) a (KLR.size g + 2) with hS
  set S' := slide P Λ (ν + g) (a + 1) (KLR.size g + 2) with hS'
  set B := slideBack P Λ (ν + g) a (KLR.size g + 2) with hB
  set B' := slideBack P Λ (ν + g) (a + 1) (KLR.size g + 2) with hB'
  set t := tau P Λ (ν + g) a with ht
  set t' := tau P Λ (ν + g) (a + (KLR.size g + 2)) with ht'
  have cS' := carries_slide (R := R) (P := P) (Λ := Λ) hR h₁ g2 hi'
  have cB' := carries_slideBack (R := R) (P := P) (Λ := Λ) hR h₂ g2' hs2
  have ct := carries_tau_left (R := R) (P := P) (Λ := Λ) g2 (b := a) g2' (by omega)
  have A : S' * S * t' - t * (S' * S) ∈ frameKilled P Λ R g2' :=
    mem_frameKilled_of_badSpan hR g2' (.inr (by omega)) slide_slide_mul_tau
  have L : t * S' * (S * B) - t * S' * ((s i : k) • 1) ∈ frameKilled P Λ R g2' :=
    (ct.mul cS').mul_sub_mem (hs w a i h₀ h₁ hi).1
  have F : S' * (S * t' * B) - (s i : k) • (t * S') ∈ frameKilled P Λ R g2' := by
    have := add_mem (mul_mem_frameKilled_right A B) L
    convert this using 1
    simp only [sub_mul, mul_smul_comm, mul_one, mul_assoc]
    abel
  have G : B' * S' * (S * t' * B) - ((s i : k) • 1) * (S * t' * B) ∈ frameKilled P Λ R h₂ :=
    sub_mul_mem (hs (w.swap a) (a + 1) i h₂ g2' hs2).2 _
  have H := sub_mem (cB' _ F) G
  have H' : (s i : k) • (S * t' * B - B' * t * S') ∈ frameKilled P Λ R h₂ := by
    convert H using 1
    simp only [mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
    abel
  have := Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val H'
  rwa [smul_smul, Units.inv_mul, one_smul] at this

end FloerLinks.Webster.Stendhal

end
