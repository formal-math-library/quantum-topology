import Canon.FoamCategories.Webster.Proofs.StrandSlide
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Placement

/-!
# What a box placed among strands kills

A set `R` of diagrams killed in a box and a placement of the box among vertical strands give a
span `placedKilled` below the placed box. Diagrams away from the box and strands that slide
across it map these spans to one another, when `R` contains what factors through a black strand
at an edge of the box.

## Main definitions

* `FloerLinks.Webster.Stendhal.placedKilled`: what the placed box kills.

## Main statements

* `FloerLinks.Webster.Stendhal.mul_mem_placedKilled`: diagrams away from the box keep the span.
* `FloerLinks.Webster.Stendhal.slide_mul_mem_placedKilled`,
  `FloerLinks.Webster.Stendhal.slideBack_mul_mem_placedKilled`:
  strands that slide across the box keep it.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  (π π' : Placement lam Λ ν N) {a b n : ℕ} {R : Set (StendhalAlgebra P lam ν)}
  {u y h : StendhalAlgebra P Λ N}

variable (R) in
/-- The span of the complement of the placed box and of the placed images of `R`, both followed
by any diagrams. -/
def placedKilled : Submodule k (StendhalAlgebra P Λ N) :=
  Submodule.span k {y | ∃ z, y = (1 - π.unit P) * z ∨ ∃ r ∈ R, y = π.hom P r * z}

variable {π π'}

/-- The span is stable on the right. -/
lemma mul_mem_placedKilled_right (hy : y ∈ placedKilled π R) (z : StendhalAlgebra P Λ N) :
    y * z ∈ placedKilled π R := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z', rfl | ⟨r, hr, rfl⟩⟩ := hy
    · exact Submodule.subset_span ⟨z' * z, .inl (mul_assoc _ _ _)⟩
    · exact Submodule.subset_span ⟨z' * z, .inr ⟨r, hr, mul_assoc _ _ _⟩⟩
  | zero => simp
  | add y y' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul c y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- A window of the placed box commutes with its unit and gives placed diagrams. -/
lemma exists_hom_eq (hu : u ∈ windowAlg P Λ N π.offset (KLR.size ν + m)) :
    ∃ r, u * π.unit P = π.hom P r ∧ π.unit P * u = u * π.unit P := by
  induction hu using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨b, ⟨h1, h2⟩, rfl⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩ <;>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    · refine ⟨x P lam ν c, (π.hom_x P (by omega)).symm, ?_⟩
      have := (π.unit_commute_gen P (Gen.x c)).eq
      simpa [Placement.gen, insertGen, show c < KLR.size ν + m by omega] using this
    · refine ⟨tau P lam ν c, (π.hom_tau P (by omega)).symm, ?_⟩
      have := (π.unit_commute_gen P (Gen.tau c)).eq
      simpa [Placement.gen, insertGen, show c + 1 < KLR.size ν + m by omega] using this
  | algebraMap c =>
    exact ⟨c • 1, by rw [map_smul, Placement.hom_one, Algebra.smul_def], (Algebra.commutes c
        _).symm⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨⟨r, hr, hc⟩, ⟨r', hr', hc'⟩⟩ := And.intro hg hg'
    exact ⟨r + r', by rw [add_mul, map_add, hr, hr'], by rw [mul_add, add_mul, hc, hc']⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨⟨r, hr, hc⟩, ⟨r', hr', hc'⟩⟩ := And.intro hg hg'
    refine ⟨r * r', ?_, by rw [← mul_assoc, hc, mul_assoc, hc', mul_assoc]⟩
    rw [map_mul, ← hr, ← hr', mul_assoc g (π.unit P), ← mul_assoc (π.unit P), hc', mul_assoc g',
      π.unit_mul_unit, mul_assoc]

/-- Vertical strands keep what factors through a bad triple. -/
lemma e_mul_mem_badSpan {q : ℕ} (v : Triple N L) (hy : y ∈ badSpan (windowAlg P Λ N a n) q) :
    e P Λ v * y ∈ badSpan (windowAlg P Λ N a n) q := by
  suffices h : ∀ u ∈ windowAlg P Λ N a n, ∀ y, (∀ v, e P Λ v * y ∈
      badSpan (windowAlg P Λ N a n) q) →
      ∀ v, e P Λ v * (u * y) ∈ badSpan (windowAlg P Λ N a n) q by
    refine badSpan_induction (LinearMap.mulLeft k (e P Λ v)) (fun u hu w hw z => ?_) hy
    rw [LinearMap.mulLeft_apply, mul_assoc u]
    refine h u hu _ (fun v' => ?_) v
    rcases eq_or_ne v' w with rfl | hne
    · simpa [← mul_assoc, StendhalAlgebra.e_mul_self] using
        mem_badSpan (U := windowAlg P Λ N a n) (one_mem _) hw z
    · simp [← mul_assoc, StendhalAlgebra.e_mul_of_ne P Λ hne]
  intro u hu
  induction hu using Algebra.adjoin_induction with
  | mem g hg =>
    intro y hy v
    rcases hg with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [← mul_assoc, ← StendhalAlgebra.x_mul_e, mul_assoc]
      exact mul_mem_badSpan_left (x_mem_windowAlg hb.1 hb.2) (hy v)
    · rw [← mul_assoc, e_mul_tau, mul_assoc]
      exact mul_mem_badSpan_left (tau_mem_windowAlg hb.1 hb.2) (hy _)
  | algebraMap c =>
    intro y hy v
    rw [← Algebra.smul_def, mul_smul_comm]
    exact Submodule.smul_mem _ c (hy v)
  | add g g' _ _ hg hg' =>
    intro y hy v
    rw [add_mul, mul_add]
    exact add_mem (hg y hy v) (hg' y hy v)
  | mul g g' _ _ hg hg' =>
    intro y hy v
    rw [mul_assoc]
    exact hg _ (hg' y hy) v

/-- The unit of a placement keeps what factors through a bad triple. -/
lemma unit_mul_mem_badSpan {q : ℕ} (hy : y ∈ badSpan (windowAlg P Λ N a n) q) :
    π.unit P * y ∈ badSpan (windowAlg P Λ N a n) q := by
  simp only [Placement.unit, insertUnit, Finset.sum_mul]
  exact sum_mem fun c _ => sum_mem fun w _ => e_mul_mem_badSpan _ hy

/-- Placed diagrams keep what factors through a bad triple in their window. -/
lemma hom_mul_mem_badSpan (ho : π.offset = a) (hn : KLR.size ν + m = n) {q : ℕ}
    (r : StendhalAlgebra P lam ν) (hy : y ∈ badSpan (windowAlg P Λ N a n) q) :
    π.hom P r * y ∈ badSpan (windowAlg P Λ N a n) q := by
  induction r using StendhalAlgebra.induction generalizing y with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Placement.hom_one, smul_mul_assoc]
    exact Submodule.smul_mem _ c (unit_mul_mem_badSpan hy)
  | e w =>
    simp only [Placement.hom_e, Placement.idem, Finset.sum_mul]
    exact sum_mem fun c _ => e_mul_mem_badSpan _ hy
  | x b =>
    rcases lt_or_ge b (KLR.size ν + m) with hb | hb
    · rw [π.hom_x P hb, mul_assoc]
      exact mul_mem_badSpan_left (x_mem_windowAlg (by omega) (by omega))
        (unit_mul_mem_badSpan hy)
    · simp [StendhalAlgebra.x_out P lam hb]
  | tau b =>
    rcases lt_or_ge (b + 1) (KLR.size ν + m) with hb | hb
    · rw [π.hom_tau P hb, mul_assoc]
      exact mul_mem_badSpan_left (tau_mem_windowAlg (by omega) (by omega))
        (unit_mul_mem_badSpan hy)
    · simp [StendhalAlgebra.tau_out P lam hb]
  | add r r' hr hr' => rw [map_add, add_mul]; exact add_mem (hr hy) (hr' hy)
  | mul r r' hr hr' => rw [map_mul, mul_assoc]; exact hr (hr' hy)

variable (R) in
/-- `R` contains what factors through a black strand at an edge of the box. -/
def HasBlackEdges : Prop :=
  ∀ (r : StendhalAlgebra P lam ν) (w : Triple ν m),
    IsBlackAt 0 w ∨ IsBlackAt (KLR.size ν + m - 1) w → r * e P lam w ∈ R

/-- What factors through a black strand at an edge of the box is killed. -/
lemma mem_placedKilled_of_badSpan (hR : HasBlackEdges R) (ho : π.offset = a)
    (hn : KLR.size ν + m = n) {q : ℕ}
    (hq : q = a ∨ q = a + n - 1) (hn0 : 0 < n) (hy : y ∈ badSpan (windowAlg P Λ N a n) q) :
    y ∈ placedKilled π R := by
  subst ho hn
  have hsplit : ∀ y, π.unit P * y ∈ placedKilled π R → y ∈ placedKilled π R := fun y h => by
    have : (1 - π.unit P) * y ∈ placedKilled π R := Submodule.subset_span ⟨y, .inl rfl⟩
    simpa [sub_mul] using add_mem this h
  refine hsplit _ (badSpan_induction (LinearMap.mulLeft k (π.unit P)) (fun u hu v hv z => ?_) hy)
  obtain ⟨r, hr, hc⟩ := exists_hom_eq (π := π) hu
  rw [LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, hc, mul_assoc u]
  simp only [Placement.unit, insertUnit, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun c _ => sum_mem fun w _ => ?_
  rcases eq_or_ne (π.place c w) v with rfl | hne
  swap
  · simp [StendhalAlgebra.e_mul_of_ne P Λ hne]
  have hlen : w.1.length = KLR.size ν + m := w.length_eq
  obtain ⟨i, hi⟩ := hv
  rw [π.val_place, List.getElem?_append_left (by simp [π.length_pre]; omega),
    List.getElem?_append_right (by simp [π.length_pre]; omega), π.length_pre] at hi
  have hmem : r * e P lam w ∈ R := by
    refine hR r w ?_
    rcases hq with rfl | rfl
    · exact .inl ⟨i, by simpa using hi⟩
    · exact .inr ⟨i, by rw [← hi]; congr 1; omega⟩
  have he : e P Λ (π.place c w) = π.idem P w * e P Λ (π.place c w) := by
    simp only [Placement.idem, Finset.sum_mul]
    rw [Finset.sum_eq_single c (fun c' _ hc' => StendhalAlgebra.e_mul_of_ne P Λ fun h =>
      hc' (π.place_inj h).1) (by simp), StendhalAlgebra.e_mul_self]
  refine Submodule.subset_span ⟨e P Λ (π.place c w) * z, .inr ⟨_, hmem, ?_⟩⟩
  rw [map_mul, Placement.hom_e, ← hr, StendhalAlgebra.e_mul_self]
  conv_lhs => rw [he, ← π.unit_mul_idem P w]
  simp only [mul_assoc]

/-- Diagrams that intertwine two placements. -/
theorem mul_hom_eq (hidem : ∀ w, h * π.idem P w = π'.idem P w * h)
    (hx : ∀ b < KLR.size ν + m,
      h * x P Λ N (π.offset + b) = x P Λ N (π'.offset + b) * h)
    (htau : ∀ b, b + 1 < KLR.size ν + m →
      h * tau P Λ N (π.offset + b) = tau P Λ N (π'.offset + b) * h)
    (r : StendhalAlgebra P lam ν) : h * π.hom P r = π'.hom P r * h := by
  have hunit : h * π.unit P = π'.unit P * h := by
    simp only [← Placement.sum_idem, Finset.mul_sum, Finset.sum_mul, hidem]
  induction r using StendhalAlgebra.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, map_smul, hunit]
  | e w => simp [hidem]
  | x b =>
    rcases lt_or_ge b (KLR.size ν + m) with hb | hb
    · rw [π.hom_x P hb, π'.hom_x P hb, ← mul_assoc, hx b hb, mul_assoc, hunit, ← mul_assoc]
    · simp [StendhalAlgebra.x_out P lam hb]
  | tau b =>
    rcases lt_or_ge (b + 1) (KLR.size ν + m) with hb | hb
    · rw [π.hom_tau P hb, π'.hom_tau P hb, ← mul_assoc, htau b hb, mul_assoc, hunit, ← mul_assoc]
    · simp [StendhalAlgebra.tau_out P lam hb]
  | add r r' hr hr' => rw [map_add, map_add, mul_add, add_mul, hr, hr']
  | mul r r' hr hr' => rw [map_mul, map_mul, ← mul_assoc, hr, mul_assoc, hr', ← mul_assoc]

/-- Diagrams that intertwine two placements keep what they kill. -/
theorem mul_mem_placedKilled (hidem : ∀ w, h * π.idem P w = π'.idem P w * h)
    (hx : ∀ b < KLR.size ν + m,
      h * x P Λ N (π.offset + b) = x P Λ N (π'.offset + b) * h)
    (htau : ∀ b, b + 1 < KLR.size ν + m →
      h * tau P Λ N (π.offset + b) = tau P Λ N (π'.offset + b) * h)
    (hy : y ∈ placedKilled π R) : h * y ∈ placedKilled π' R := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨r, hr, rfl⟩⟩ := hy
    · refine Submodule.subset_span ⟨h * z, .inl ?_⟩
      rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, ← Placement.hom_one, mul_hom_eq hidem hx htau,
        Placement.hom_one, sub_mul 1, one_mul]
    · exact Submodule.subset_span ⟨h * z, .inr ⟨r, hr, by
        rw [← mul_assoc, mul_hom_eq hidem hx htau, mul_assoc]⟩⟩
  | zero => simp
  | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1

/-- A strand that slides across the box carries placed diagrams along, up to a bad triple. -/
theorem slide_mul_hom_sub_mem (hn : KLR.size ν + m = n) (ho : π.offset = a)
    (ho' : π'.offset = a + 1)
    (hidem : ∀ w, slide P Λ N a n * π.idem P w = π'.idem P w * slide P Λ N a n)
    (r : StendhalAlgebra P lam ν) :
    slide P Λ N a n * π.hom P r - π'.hom P r * slide P Λ N a n ∈
      badSpan (windowAlg P Λ N (a + 1) n) (a + n) := by
  have hunit : slide P Λ N a n * π.unit P = π'.unit P * slide P Λ N a n := by
    simp only [← Placement.sum_idem, Finset.mul_sum, Finset.sum_mul, hidem]
  induction r using StendhalAlgebra.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, map_smul, hunit]
  | e w => simp [hidem]
  | x b =>
    rcases lt_or_ge b (KLR.size ν + m) with hb | hb
    · rw [π.hom_x P hb, π'.hom_x P hb, mul_assoc _ (π'.unit P), ← hunit, ← mul_assoc, ← mul_assoc,
        ← sub_mul, ho, ho', Nat.add_right_comm a 1 b]
      exact mul_mem_badSpan_right (slide_mul_x (by omega) (by omega)) _
    · simp [StendhalAlgebra.x_out P lam hb]
  | tau b =>
    rcases lt_or_ge (b + 1) (KLR.size ν + m) with hb | hb
    · rw [π.hom_tau P hb, π'.hom_tau P hb, mul_assoc _ (π'.unit P), ← hunit, ← mul_assoc,
        ← mul_assoc, ← sub_mul, ho, ho', Nat.add_right_comm a 1 b]
      exact mul_mem_badSpan_right (slide_mul_tau (by omega) (by omega)) _
    · simp [StendhalAlgebra.tau_out P lam hb]
  | add r r' hr hr' =>
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm]
    exact add_mem hr hr'
  | mul r r' hr hr' =>
    rw [show slide P Λ N a n * π.hom P (r * r') - π'.hom P (r * r') * slide P Λ N a n =
      (slide P Λ N a n * π.hom P r - π'.hom P r * slide P Λ N a n) * π.hom P r' +
        π'.hom P r * (slide P Λ N a n * π.hom P r' - π'.hom P r' * slide P Λ N a n) by
      rw [map_mul, map_mul]; noncomm_ring]
    exact add_mem (mul_mem_badSpan_right hr _) (hom_mul_mem_badSpan ho' hn r hr')

/-- A strand that slides across the box keeps what it kills. -/
theorem slide_mul_mem_placedKilled (hR : HasBlackEdges R) (hn : KLR.size ν + m = n) (hn0 : 0 < n)
    (ho : π.offset = a) (ho' : π'.offset = a + 1)
    (hidem : ∀ w, slide P Λ N a n * π.idem P w = π'.idem P w * slide P Λ N a n)
    (hy : y ∈ placedKilled π R) : slide P Λ N a n * y ∈ placedKilled π' R := by
  have key : ∀ r, slide P Λ N a n * π.hom P r - π'.hom P r * slide P Λ N a n ∈
      placedKilled π' R := fun r =>
    mem_placedKilled_of_badSpan hR ho' hn (.inr (by omega)) hn0
      (slide_mul_hom_sub_mem hn ho ho' hidem r)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨r, hr, rfl⟩⟩ := hy
    · have hunit : slide P Λ N a n * π.unit P = π'.unit P * slide P Λ N a n := by
        simp only [← Placement.sum_idem, Finset.mul_sum, Finset.sum_mul, hidem]
      refine Submodule.subset_span ⟨slide P Λ N a n * z, .inl ?_⟩
      rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hunit, sub_mul 1, one_mul]
    · have h1 : π'.hom P r * (slide P Λ N a n * z) ∈ placedKilled π' R :=
        Submodule.subset_span ⟨_, .inr ⟨r, hr, rfl⟩⟩
      have h2 := add_mem (mul_mem_placedKilled_right (key r) z) h1
      rwa [sub_mul, mul_assoc _ (π.hom P r), mul_assoc _ (slide P Λ N a n), sub_add_cancel] at h2
  | zero => simp
  | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1

/-- A strand that slides back across the box carries placed diagrams along, up to a bad
triple. -/
theorem slideBack_mul_hom_sub_mem (hn : KLR.size ν + m = n) (ho : π.offset = a + 1)
    (ho' : π'.offset = a)
    (hidem : ∀ w, slideBack P Λ N a n * π.idem P w = π'.idem P w * slideBack P Λ N a n)
    (r : StendhalAlgebra P lam ν) :
    slideBack P Λ N a n * π.hom P r - π'.hom P r * slideBack P Λ N a n ∈
      badSpan (windowAlg P Λ N a n) a := by
  have hunit : slideBack P Λ N a n * π.unit P = π'.unit P * slideBack P Λ N a n := by
    simp only [← Placement.sum_idem, Finset.mul_sum, Finset.sum_mul, hidem]
  induction r using StendhalAlgebra.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, map_smul, hunit]
  | e w => simp [hidem]
  | x b =>
    rcases lt_or_ge b (KLR.size ν + m) with hb | hb
    · rw [π.hom_x P hb, π'.hom_x P hb, mul_assoc _ (π'.unit P), ← hunit, ← mul_assoc, ← mul_assoc,
        ← sub_mul, ho, ho', Nat.add_right_comm a 1 b]
      exact mul_mem_badSpan_right (slideBack_mul_x (by omega) (by omega)) _
    · simp [StendhalAlgebra.x_out P lam hb]
  | tau b =>
    rcases lt_or_ge (b + 1) (KLR.size ν + m) with hb | hb
    · rw [π.hom_tau P hb, π'.hom_tau P hb, mul_assoc _ (π'.unit P), ← hunit, ← mul_assoc,
        ← mul_assoc, ← sub_mul, ho, ho', Nat.add_right_comm a 1 b]
      exact mul_mem_badSpan_right (slideBack_mul_tau (by omega) (by omega)) _
    · simp [StendhalAlgebra.tau_out P lam hb]
  | add r r' hr hr' =>
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm]
    exact add_mem hr hr'
  | mul r r' hr hr' =>
    rw [show slideBack P Λ N a n * π.hom P (r * r') - π'.hom P (r * r') * slideBack P Λ N a n =
      (slideBack P Λ N a n * π.hom P r - π'.hom P r * slideBack P Λ N a n) * π.hom P r' +
        π'.hom P r * (slideBack P Λ N a n * π.hom P r' - π'.hom P r' * slideBack P Λ N a n) by
      rw [map_mul, map_mul]; noncomm_ring]
    exact add_mem (mul_mem_badSpan_right hr _) (hom_mul_mem_badSpan ho' hn r hr')

/-- A strand that slides back across the box keeps what it kills. -/
theorem slideBack_mul_mem_placedKilled (hR : HasBlackEdges R) (hn : KLR.size ν + m = n)
    (hn0 : 0 < n) (ho : π.offset = a + 1) (ho' : π'.offset = a)
    (hidem : ∀ w, slideBack P Λ N a n * π.idem P w = π'.idem P w * slideBack P Λ N a n)
    (hy : y ∈ placedKilled π R) : slideBack P Λ N a n * y ∈ placedKilled π' R := by
  have key : ∀ r, slideBack P Λ N a n * π.hom P r - π'.hom P r * slideBack P Λ N a n ∈
      placedKilled π' R := fun r =>
    mem_placedKilled_of_badSpan hR ho' hn (.inl rfl) hn0
      (slideBack_mul_hom_sub_mem hn ho ho' hidem r)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨r, hr, rfl⟩⟩ := hy
    · have hunit : slideBack P Λ N a n * π.unit P = π'.unit P * slideBack P Λ N a n := by
        simp only [← Placement.sum_idem, Finset.mul_sum, Finset.sum_mul, hidem]
      refine Submodule.subset_span ⟨slideBack P Λ N a n * z, .inl ?_⟩
      rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hunit, sub_mul 1, one_mul]
    · have h1 : π'.hom P r * (slideBack P Λ N a n * z) ∈ placedKilled π' R :=
        Submodule.subset_span ⟨_, .inr ⟨r, hr, rfl⟩⟩
      have h2 := add_mem (mul_mem_placedKilled_right (key r) z) h1
      rwa [sub_mul, mul_assoc _ (π.hom P r), mul_assoc _ (slideBack P Λ N a n),
        sub_add_cancel] at h2
  | zero => simp
  | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1

end FloerLinks.Webster.Stendhal

end
