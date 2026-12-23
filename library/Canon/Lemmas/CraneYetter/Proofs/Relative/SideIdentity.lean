import Canon.Lemmas.CraneYetter.Proofs.Relative.SideSum
import Canon.Lemmas.CraneYetter.Proofs.Relative.FrameChange
import Canon.Bridge.Proofs.CraneYetter.Moves.MoveSum

/-!
# The two sides of the boundary of the 5-simplex

Every set of positions splits the boundary of the 5-simplex into two parts with one boundary. Their
sums agree for all labels and indices on that boundary and all frames: this is known for one set of
positions of each size and the canonical frames, a change of one frame acts on both sums in one way,
and so does an exchange of neighbours.

## Main definitions

* `CraneYetter.Bridge.IsSideIdentity`: the sums of the two parts agree.

## Main results

* `CraneYetter.Bridge.isSideIdentity`: they do.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Canon.TraceDualPair Module

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] {J : ι → C} {M : ℕ} {E : (Fin 4 → Fin 6) → FrameFamily k J M}
  {f : (Fin 3 → Fin 6) → ι} {j : (Fin 4 → Fin 6) → Fin M} {S : Finset (Fin 6)} {c : ℤˣ}
  {b : Fin 6} {l : Fin 5}

omit [Fintype ι] in
/-- The coefficients depend on the labels of the triangles of the tetrahedron. -/
theorem frameCoeff_congr {V : Type t} {up : Bool} {e e' : FrameFamily k J M}
    {f f' : (Fin 3 → V) → ι} {q : Fin 4 → V} {n n' : Fin M}
    (h : ∀ u : Fin 3 → Fin 4, f' (q ∘ u) = f (q ∘ u)) (hn : n' = n) (m : Fin M) :
    frameCoeff up e e' f' q n' m = frameCoeff up e e' f q n m := by
  have h' : ∀ a b c, f' ![q a, q b, q c] = f ![q a, q b, q c] := fun a b c => by
    rw [← comp_vec₃, h]
  unfold frameCoeff
  rw [h', h', h', h', hn]

/-- A tetrahedron inside one part is up in one of its simplices and down in the other. -/
theorem up_iff_not_up (c : ℤˣ) (b : Fin 6) (l : Fin 5) :
    (decide (c * (-1) ^ ((b : ℕ) + 1) = 1) = true ↔ Even (l : ℕ)) ↔
      ¬(decide (c * (-1) ^ ((b.succAbove l : ℕ) + 1) = 1) = true ↔ Even (l.predAbove b : ℕ)) := by
  rcases Int.units_eq_one_or c with rfl | rfl <;> revert b l <;> decide

/-- A tetrahedron between the parts has one direction in both. -/
theorem up_iff_up_neg (c : ℤˣ) (b : Fin 6) (l : Fin 5) :
    (decide (c * (-1) ^ ((b : ℕ) + 1) = 1) = true ↔ Even (l : ℕ)) ↔
      (decide (-c * (-1) ^ ((b.succAbove l : ℕ) + 1) = 1) = true ↔ Even (l.predAbove b : ℕ)) := by
  rcases Int.units_eq_one_or c with rfl | rfl <;> revert b l <;> decide

/-- The tetrahedron between two simplices of one part is inside it. -/
theorem mem_localFaces_four (h₁ : b ∉ S) (h₂ : b.succAbove l ∉ S) :
    b.succAbove ∘ l.succAbove ∈ localFaces id S 4 := by
  have key : ∀ (b : Fin 6) (l : Fin 5) (x : Fin 6), x ≠ b → x ≠ b.succAbove l →
      ∃ m, b.succAbove (l.succAbove m) = x := by decide
  refine mem_localFaces_id.2 ⟨(Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove l),
    fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := key b l x (ne_of_mem_of_not_mem hx h₁) (ne_of_mem_of_not_mem hx h₂)
    exact Finset.mem_image.2 ⟨m, Finset.mem_univ m, hm⟩
  · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (h (Finset.mem_compl.2 h₁))
    exact Fin.succAbove_ne b _ hm

/-- A face that omits a vertex at `S` is not inside the side. -/
theorem notMem_localFaces {m : ℕ} {q : Fin m → Fin 6} {x : Fin 6} (hx : x ∈ S)
    (h : ∀ i, q i ≠ x) : q ∉ localFaces id S m := fun hq => by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((mem_localFaces_id.1 hq).2.1 hx)
  exact h i hi

/-- The sum of a side does not see the frame of a tetrahedron of none or two of its simplices. -/
theorem sideSum_update_of_mem_iff (h : b ∈ S ↔ b.succAbove l ∈ S) (e : FrameFamily k J M) :
    sideSum (Function.update E (b.succAbove ∘ l.succAbove) e) id S c f j =
      sideSum E id S c f j := by
  unfold sideSum sumStates
  refine congrArg _ (sumOn_congr fun f' _ => congrArg _ ?_)
  by_cases hb : b ∈ S
  · refine sumOn_congr fun j' _ => ?_
    have := prod_term_update_of_notMem (fun b : Fin 6 => decide (c * (-1) ^ ((b : ℕ) + 1) = 1))
      (E' := E) (g := f') (h := j') (A := Sᶜ) (b := b) (l := l) (by simpa using hb)
      (by simpa using h.1 hb) e (j' (b.succAbove ∘ l.succAbove))
    rwa [Function.update_eq_self] at this
  · have hq := mem_localFaces_four hb (mt h.2 hb)
    rw [sumOn_erase hq, sumOn_erase hq]
    exact sumOn_congr fun j' _ => sum_prod_term_update_of_mem
      (fun b : Fin 6 => decide (c * (-1) ^ ((b : ℕ) + 1) = 1)) (Finset.mem_compl.2 hb)
      (Finset.mem_compl.2 (mt h.2 hb)) (up_iff_not_up c b l) e

/-- The sum of a side in another frame of a tetrahedron of its boundary. -/
theorem sideSum_update_of_mem (h₁ : b ∉ S) (h₂ : b.succAbove l ∈ S) (e : FrameFamily k J M) :
    sideSum (Function.update E (b.succAbove ∘ l.succAbove) e) id S c f j =
      ∑ m, frameCoeff (decide (decide (c * (-1) ^ ((b : ℕ) + 1) = 1) = true ↔ Even (l : ℕ))) e
        (E (b.succAbove ∘ l.succAbove)) f (b.succAbove ∘ l.succAbove)
          (j (b.succAbove ∘ l.succAbove)) m *
        sideSum E id S c f (Function.update j (b.succAbove ∘ l.succAbove) m) := by
  have hne : ∀ i, (b.succAbove ∘ l.succAbove) i ≠ b.succAbove l := fun i hi =>
    Fin.succAbove_ne l i (Fin.succAbove_right_injective hi)
  have hq : b.succAbove ∘ l.succAbove ∉ localFaces id S 4 := notMem_localFaces h₂ hne
  unfold sideSum
  rw [Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _, ← Finset.mul_sum,
    ← sumStates_sum_update hq]
  refine congrArg _ (sumStates_congr fun f' j' hf hj => ?_)
  refine (prod_term_update_of_mem (fun b : Fin 6 => decide (c * (-1) ^ ((b : ℕ) + 1) = 1))
    (Finset.mem_compl.2 h₁) (by simpa using h₂) e).trans ?_
  refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
  have hf' : ∀ u : Fin 3 → Fin 4, f' (b.succAbove ∘ l.succAbove ∘ u) =
      f (b.succAbove ∘ l.succAbove ∘ u) := fun u =>
    hf _ (notMem_localFaces h₂ fun i => hne (u i))
  exact frameCoeff_congr hf' (hj _ hq) m

/-- The two sides at `S` have the same sum in the frames `E`. -/
def IsSideIdentity (E : (Fin 4 → Fin 6) → FrameFamily k J M) (S : Finset (Fin 6)) (c : ℤˣ) : Prop :=
  ∀ f j, sideSum E id S c f j = sideSum E id Sᶜ (-c) f j

/-- The frame of one tetrahedron between the parts may be changed. -/
theorem IsSideIdentity.update_of_mem (h : IsSideIdentity E S c) (h₁ : b ∉ S)
    (h₂ : b.succAbove l ∈ S) (e : FrameFamily k J M) :
    IsSideIdentity (Function.update E (b.succAbove ∘ l.succAbove) e) S c := fun f j => by
  rw [sideSum_update_of_mem h₁ h₂]
  have h₃ := sideSum_update_of_mem (E := E) (f := f) (j := j) (c := -c) (S := Sᶜ)
    (b := b.succAbove l) (l := l.predAbove b) (by simpa using h₂)
    (by rw [Fin.succAbove_succAbove_predAbove]; simpa using h₁) e
  rw [comp_succAbove_predAbove] at h₃
  rw [h₃]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h, decide_eq_decide.2 (up_iff_up_neg c b l)]

/-- The frame of one tetrahedron may be changed. -/
theorem IsSideIdentity.update (h : IsSideIdentity E S c) (q : Fin 4 → Fin 6)
    (e : FrameFamily k J M) : IsSideIdentity (Function.update E q e) S c := by
  by_cases hq : ∃ (b : Fin 6) (l : Fin 5), b.succAbove ∘ l.succAbove = q
  · obtain ⟨b, l, rfl⟩ := hq
    by_cases h₁ : b ∈ S <;> by_cases h₂ : b.succAbove l ∈ S
    · intro f j
      rw [sideSum_update_of_mem_iff (by simp [h₁, h₂]), sideSum_update_of_mem_iff
        (by simp [h₁, h₂]), h]
    · have := h.update_of_mem (b := b.succAbove l) (l := l.predAbove b) h₂
        (by rwa [Fin.succAbove_succAbove_predAbove]) e
      rwa [comp_succAbove_predAbove] at this
    · exact h.update_of_mem h₁ h₂ e
    · intro f j
      rw [sideSum_update_of_mem_iff (by simp [h₁, h₂]), sideSum_update_of_mem_iff
        (by simp [h₁, h₂]), h]
  · have key : ∀ S c f j, sideSum (Function.update E q e) id S c f j = sideSum E id S c f j :=
      fun S c f j => by
        unfold sideSum
        refine congrArg _ (sumStates_congr fun f' j' _ _ => Finset.prod_congr rfl fun b _ => ?_)
        exact term_congr (fun _ _ => rfl) fun l =>
          ⟨Function.update_of_ne (fun he => hq ⟨b, l, he⟩) _ _, rfl⟩
    intro f j
    rw [key, key, h]

/-- All frames may be changed. -/
theorem IsSideIdentity.of_frames (h : IsSideIdentity E S c)
    (E' : (Fin 4 → Fin 6) → FrameFamily k J M) : IsSideIdentity E' S c := by
  classical
  have key : ∀ U : Finset (Fin 4 → Fin 6),
      IsSideIdentity (fun q => if q ∈ U then E' q else E q) S c := fun U => by
    induction U using Finset.induction_on with
    | empty => simpa using h
    | @insert q U _ ih =>
      convert ih.update q (E' q) using 1
      funext p
      rcases eq_or_ne p q with rfl | hp
      · simp
      · simp [hp]
  simpa using key Finset.univ

omit [Fintype ι] in
/-- Two exchanges of the same neighbours give the labels back. -/
theorem swapLabels_swapLabels {dual : ι → ι} (hdual : Function.Involutive dual) (a : Fin 5)
    (f : (Fin 3 → Fin 6) → ι) :
    swapLabels dual a.castSucc a.succ (swapLabels dual a.castSucc a.succ f) = f := by
  funext q
  by_cases h : (∃ i, q i = a.castSucc) ∧ ∃ i, q i = a.succ
  · rw [swapLabels, if_pos h, swapLabels, if_pos h, hdual]
  · have h' : ¬((∃ i, (swapAt a ∘ q) i = a.castSucc) ∧ ∃ i, (swapAt a ∘ q) i = a.succ) := by
      simpa only [Function.comp_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right, and_comm] using h
    rw [swapLabels, if_neg h, swapLabels, if_neg h']
    exact congrArg f (funext fun i => Equiv.swap_apply_self _ _ _)

/-- Two exchanges of the same neighbours give the indices back. -/
theorem swapIndices_swapIndices (a : Fin 5) (j : (Fin 4 → Fin 6) → Fin M) :
    swapIndices a.castSucc a.succ (swapIndices a.castSucc a.succ j) = j := by
  funext q
  by_cases h : (∃ i, q i = a.castSucc) ∧ ∃ i, q i = a.succ
  · rw [swapIndices, if_pos h, swapIndices, if_pos h]
  · have h' : ¬((∃ i, (swapAt a ∘ q) i = a.castSucc) ∧ ∃ i, (swapAt a ∘ q) i = a.succ) := by
      simpa only [Function.comp_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right, and_comm] using h
    rw [swapIndices, if_neg h, swapIndices, if_neg h']
    exact congrArg j (funext fun i => Equiv.swap_apply_self _ _ _)

variable [DecidableEq ι] (hJ : IsCompleteSimpleFamily k J)

include hJ in
/-- The parts after an exchange of neighbours. -/
theorem isSideIdentity_swapAt (h : ∀ E : (Fin 4 → Fin 6) → FrameFamily k J M, IsSideIdentity E S c)
    (a : Fin 5) (E : (Fin 4 → Fin 6) → FrameFamily k J M) :
    IsSideIdentity E (S.image (swapAt a)) (-c) := fun f j => by
  obtain ⟨dual, hdual, hiso, hdim⟩ := hJ.exists_dual_involution
  let D : ∀ a, TraceDualPair (J (dual a)) (J a) := fun a =>
    ((TraceDualPair.rightDual (J a)).ofIso (hiso a).some.symm).symm
  have hc : (S.image (swapAt a))ᶜ = Sᶜ.image (swapAt a) := by
    ext x
    obtain ⟨y, rfl⟩ := (swapAt a).surjective x
    simp
  rw [← swapLabels_swapLabels hdual a f, ← swapIndices_swapIndices a j,
    sideSum_swapAt hdual hdim D, h, hc, ← sideSum_swapAt hdual hdim D]

include hJ in
/-- The parts after a permutation of the vertices. -/
theorem isSideIdentity_image (h : ∀ E : (Fin 4 → Fin 6) → FrameFamily k J M, IsSideIdentity E S c)
    (π : Equiv.Perm (Fin 6)) : ∀ E : (Fin 4 → Fin 6) → FrameFamily k J M,
    IsSideIdentity E (S.image π) (Equiv.Perm.sign π * c) := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin 5 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hπ using Submonoid.closure_induction_left with
  | one => simpa using h
  | mul_left x hx y _ ih =>
    obtain ⟨a, rfl⟩ := hx
    intro E
    have := isSideIdentity_swapAt hJ ih a E
    rw [Finset.image_image] at this
    rwa [map_mul, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, neg_one_mul, neg_mul]

include hJ in
/-- **The two sides of the boundary of the 5-simplex have one sum**, for every partition of its
faces and all labels, indices and frames. -/
theorem isSideIdentity (hN : familyDimension k J ≠ 0) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (c : ℤˣ)
    (E : (Fin 4 → Fin 6) → FrameFamily k J (frameSize k J)) : IsSideIdentity E S c := by
  have key : ∀ {S : Finset (Fin 6)}, 3 ≤ S.card → S.card ≤ 5 → ∀ c E,
      IsSideIdentity (k := k) (J := J) (M := frameSize k J) E S c := by
    intro S h₃ h₅ c
    obtain ⟨T, hT, hTS⟩ : ∃ T : Finset (Fin 6),
        (T = {0, 2, 4} ∨ T = {0, 2, 4, 5} ∨ T = {0, 2, 3, 4, 5}) ∧ T.card = S.card := by
      rcases (show S.card = 3 ∨ S.card = 4 ∨ S.card = 5 by omega) with hc | hc | hc
      · exact ⟨{0, 2, 4}, Or.inl rfl, by rw [hc]; rfl⟩
      · exact ⟨{0, 2, 4, 5}, Or.inr (Or.inl rfl), by rw [hc]; rfl⟩
      · exact ⟨{0, 2, 3, 4, 5}, Or.inr (Or.inr rfl), by rw [hc]; rfl⟩
    obtain ⟨π, hπ, hsgn⟩ := exists_perm_image_eq hTS (by omega) c
    have hcan : IsSideIdentity (fun _ => canonicalFrames k J) T 1 := fun f j => by
      have := localSum_eq_of_card hJ hN hT f j
      unfold sideSum
      simp only [one_mul, neg_mul]
      simp only [pow_succ, mul_neg, mul_one, neg_neg]
      simp only [pow_succ, mul_neg, mul_one] at this
      exact this
    have h := isSideIdentity_image hJ (fun E => hcan.of_frames E) π
    rwa [hπ, hsgn, mul_one] at h
  have hcard : Sᶜ.card = 6 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have h₁ := hS.card_pos
  have h₂ := hS'.card_pos
  rcases Nat.lt_or_ge S.card 3 with h | h
  · intro f j
    have := key (S := Sᶜ) (by omega) (by omega) (-c) E f j
    rw [compl_compl, neg_neg] at this
    exact this.symm
  · exact key h (by omega) c E

end CraneYetter.Bridge
