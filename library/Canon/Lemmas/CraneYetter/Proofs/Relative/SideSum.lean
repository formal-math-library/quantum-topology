import Canon.Lemmas.CraneYetter.Proofs.Relative.RelSum
import Canon.Lemmas.CraneYetter.Proofs.Relative.TermSwap
import Canon.Bridge.Proofs.CraneYetter.Moves.Exchange

/-!
# One side of the boundary of the 5-simplex

A set of positions splits the six faces of the 5-simplex into two parts with one boundary. The sum
over the states of the interior faces of one part, for given labels and indices on the boundary and
given frames, does not change when two neighbouring vertices change places and the orientation is
reversed.

## Main definitions

* `CraneYetter.Bridge.sideSum`: the sum of one part.

## Main results

* `CraneYetter.Bridge.sumStates_transport`: sums over states carried along bijections.
* `CraneYetter.Bridge.sideSum_swapAt`: the sum after an exchange of neighbours.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Canon.TraceDualPair Module

namespace CraneYetter.Bridge

universe w v u t i

section Transport

variable {α β α' β' ι κ R : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq α']
  [DecidableEq β'] [Fintype ι] [Fintype κ] [CommSemiring R]

/-- The sum carried along a bijection of all arguments and permutations of the values. -/
theorem sumOn_transport {A : Type*} [AddCommMonoid A] {S : Finset α} {S' : Finset α'} (e : α ≃ α')
    (v : α → ι ≃ ι) (hS : ∀ a, a ∈ S ↔ e a ∈ S') {F : (α → ι) → A} {F' : (α' → ι) → A}
    (h : ∀ f, F (fun a => v a (f (e a))) = F' f) (f : α' → ι) :
    sumOn S F (fun a => v a (f (e a))) = sumOn S' F' f := by
  let ε : S ≃ S' := e.subtypeEquiv hS
  refine (Fintype.sum_equiv ((Equiv.piCongrRight fun a : S => v a).symm.trans
    (Equiv.arrowCongr ε (Equiv.refl ι))) _ _ fun x => ?_)
  rw [← h]
  refine congrArg F (funext fun a => ?_)
  by_cases ha : a ∈ S
  · have ha' : e a ∈ S' := (hS a).1 ha
    have : ε.symm ⟨e a, ha'⟩ = ⟨a, ha⟩ := ε.symm_apply_eq.2 rfl
    simp [Function.updateFinset, ha, ha', this]
  · have ha' : e a ∉ S' := fun h => ha ((hS a).2 h)
    simp [Function.updateFinset, ha, ha']

/-- The sum over states carried along bijections of all arguments and permutations of the labels
that keep their weights. -/
theorem sumStates_transport {d : ι → R} {S : Finset α} {S' : Finset α'} {T : Finset β}
    {T' : Finset β'} (e : α ≃ α') (v : α → ι ≃ ι) (hv : ∀ a i, d (v a i) = d i) (e' : β ≃ β')
    (hS : ∀ a, a ∈ S ↔ e a ∈ S') (hT : ∀ b, b ∈ T ↔ e' b ∈ T') {t : (α → ι) → (β → κ) → R}
    {t' : (α' → ι) → (β' → κ) → R}
    (h : ∀ f j, t (fun a => v a (f (e a))) (fun b => j (e' b)) = t' f j) (f : α' → ι) (j : β' → κ) :
    sumStates d S T t (fun a => v a (f (e a))) (fun b => j (e' b)) = sumStates d S' T' t' f j := by
  refine sumOn_transport e v hS (fun f => ?_) f
  refine congrArg₂ (· * ·) ?_ (sumOn_transport e' (fun _ => Equiv.refl κ) hT (h f) j)
  exact Finset.prod_bij (fun a _ => e a) (fun a ha => (hS a).1 ha) (fun a _ b _ h => e.injective h)
    (fun b hb => ⟨e.symm b, (hS _).2 (by simpa using hb), e.apply_symm_apply b⟩) fun a _ => hv _ _

end Transport

section Positions

/-- Two neighbouring positions change places. -/
abbrev swapAt (a : Fin 5) : Equiv.Perm (Fin 6) := Equiv.swap a.castSucc a.succ

/-- An exchange of neighbours keeps the order of all other pairs. -/
theorem swapAt_lt_iff (a : Fin 5) {u v : Fin 6} (h : ¬(u = a.castSucc ∧ v = a.succ))
    (h' : ¬(u = a.succ ∧ v = a.castSucc)) : swapAt a u < swapAt a v ↔ u < v := by
  revert a u v
  decide

/-- An exchange of neighbours keeps the increasing faces. -/
theorem strictMono_swapFace_iff (a : Fin 5) {m : ℕ} {q : Fin m → Fin 6} :
    StrictMono (swapFace a.castSucc a.succ q) ↔ StrictMono q := by
  by_cases h : (∃ i, q i = a.castSucc) ∧ ∃ i, q i = a.succ
  · rw [swapFace, if_pos h]
  · rw [swapFace, if_neg h]
    refine forall₂_congr fun i l => imp_congr_right fun _ => swapAt_lt_iff a ?_ ?_
    · exact fun h' => h ⟨⟨i, h'.1⟩, l, h'.2⟩
    · exact fun h' => h ⟨⟨l, h'.2⟩, i, h'.1⟩

/-- The vertices of a face after an exchange of neighbours. -/
theorem image_swapFace (a : Fin 5) {m : ℕ} (q : Fin m → Fin 6) :
    Finset.univ.image (swapFace a.castSucc a.succ q) = (Finset.univ.image q).image (swapAt a) := by
  by_cases h : (∃ i, q i = a.castSucc) ∧ ∃ i, q i = a.succ
  · rw [swapFace, if_pos h]
    obtain ⟨⟨i, hi⟩, l, hl⟩ := h
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_)
      (Finset.card_image_of_injective _ (swapAt a).injective).ge
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩
    · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    · exact hy
  · rw [swapFace, if_neg h, Finset.image_image]

/-- The interior faces of a side, on positions. -/
theorem mem_localFaces_id {S : Finset (Fin 6)} {m : ℕ} {q : Fin m → Fin 6} :
    q ∈ localFaces id S m ↔
      StrictMono q ∧ S ⊆ Finset.univ.image q ∧ ¬Sᶜ ⊆ Finset.univ.image q := by
  simp [localFaces]

/-- The interior faces of a side after an exchange of neighbours. -/
theorem mem_localFaces_swapAt (a : Fin 5) {S : Finset (Fin 6)} {m : ℕ} (q : Fin m → Fin 6) :
    q ∈ localFaces id (S.image (swapAt a)) m ↔
      swapFace a.castSucc a.succ q ∈ localFaces id S m := by
  have key : ∀ A B : Finset (Fin 6), A.image (swapAt a) ⊆ B ↔ A ⊆ B.image (swapAt a) := by
    intro A B
    rw [← Finset.image_subset_image_iff (swapAt a).injective, Finset.image_image,
      show swapAt a ∘ swapAt a = id from funext fun _ => Equiv.swap_apply_self _ _ _,
      Finset.image_id]
  have hc : (S.image (swapAt a))ᶜ = Sᶜ.image (swapAt a) := by
    ext x
    obtain ⟨y, rfl⟩ := (swapAt a).surjective x
    simp
  rw [mem_localFaces_id, mem_localFaces_id, strictMono_swapFace_iff, image_swapFace, hc, key, key]

/-- The faces matched by an exchange, as a bijection. -/
def swapFaceEquiv {V : Type*} [LinearOrder V] (x y : V) (m : ℕ) : (Fin m → V) ≃ (Fin m → V) :=
  Function.Involutive.toPerm (swapFace x y) fun q => swapFace_swapFace q

/-- The value of the bijection. -/
theorem swapFaceEquiv_apply {V : Type*} [LinearOrder V] (x y : V) {m : ℕ} (q : Fin m → V) :
    swapFaceEquiv x y m q = swapFace x y q := rfl

/-- The number of interior faces after an exchange of neighbours. -/
theorem card_localFaces_swapAt (a : Fin 5) (S : Finset (Fin 6)) (m : ℕ) :
    (localFaces id (S.image (swapAt a)) m).card = (localFaces id S m).card :=
  Finset.card_bij (fun q _ => swapFaceEquiv a.castSucc a.succ m q)
    (fun q hq => (mem_localFaces_swapAt a q).1 hq) (fun q _ q' _ h => (Equiv.injective _) h)
    fun q hq => ⟨(swapFaceEquiv a.castSucc a.succ m).symm q, (mem_localFaces_swapAt a _).2
      (by
        change swapFaceEquiv a.castSucc a.succ m _ ∈ _
        rwa [Equiv.apply_symm_apply]), Equiv.apply_symm_apply _ _⟩

end Positions

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] {J : ι → C} {M : ℕ} {V : Type t} [DecidableEq V]

/-- The sum over the states of the interior faces of one side of the boundary of the 5-simplex `w`,
which consists of the simplices opposite to the positions outside `S`. -/
noncomputable def sideSum (E : (Fin 4 → V) → FrameFamily k J M) (w : Fin 6 → V)
    (S : Finset (Fin 6)) (c : ℤˣ) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) : k :=
  familyDimension k J ^ (((localFaces w S 1).card : ℤ) - (localFaces w S 2).card) *
    sumStates (fun a => qdim k (J a)) (localFaces w S 3) (localFaces w S 4)
      (fun f j => ∏ b ∈ Sᶜ,
        term (decide (c * (-1) ^ ((b : ℕ) + 1) = 1)) E f j (w ∘ b.succAbove)) f j

omit [Fintype ι] in
/-- The factor of a face of the 5-simplex after an exchange of neighbours. -/
theorem term_swapAt {dual : ι → ι} (D : ∀ a, TraceDualPair (J (dual a)) (J a))
    (E : (Fin 4 → Fin 6) → FrameFamily k J M) (a : Fin 5) (c : ℤˣ) (f : (Fin 3 → Fin 6) → ι)
    (j : (Fin 4 → Fin 6) → Fin M) (b : Fin 6) :
    term (decide (-c * (-1) ^ ((swapAt a b : ℕ) + 1) = 1)) E
        (swapLabels dual a.castSucc a.succ f) (swapIndices a.castSucc a.succ j)
        (swapAt a b).succAbove =
      term (decide (c * (-1) ^ ((b : ℕ) + 1) = 1)) (swapFrames D a.castSucc a.succ E) f j
        b.succAbove := by
  by_cases hb : b = a.castSucc ∨ b = a.succ
  · have hs : ∀ (a : Fin 5) (b : Fin 6), b = a.castSucc ∨ b = a.succ →
        ∀ l, (swapAt a b).succAbove l = swapAt a (b.succAbove l) := by decide
    have hsign : ∀ (a : Fin 5) (b : Fin 6), b = a.castSucc ∨ b = a.succ →
        (-1 : ℤˣ) ^ ((swapAt a b : ℕ) + 1) = -(-1) ^ ((b : ℕ) + 1) := by decide
    have hn : ∀ {m : ℕ} (u : Fin m → Fin 5), ¬((∃ i, b.succAbove (u i) = a.castSucc) ∧
        ∃ i, b.succAbove (u i) = a.succ) := by
      rintro m u ⟨⟨i, hi⟩, l, hl⟩
      rcases hb with rfl | rfl
      · exact Fin.succAbove_ne _ _ hi
      · exact Fin.succAbove_ne _ _ hl
    rw [hsign a b hb, neg_mul_neg, show (swapAt a b).succAbove = swapAt a ∘ b.succAbove from
      funext (hs a b hb), term_comp]
    have hn' : ∀ {m : ℕ} (u : Fin m → Fin 5), ¬((∃ i, swapAt a (b.succAbove (u i)) = a.castSucc) ∧
        ∃ i, swapAt a (b.succAbove (u i)) = a.succ) := fun u h => hn u
      (by simpa only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using h.symm)
    have hinv : ∀ {m : ℕ} (q : Fin m → Fin 6), swapAt a ∘ swapAt a ∘ q = q := fun q =>
      funext fun i => Equiv.swap_apply_self _ _ _
    refine term_congr (fun u _ => ?_) fun l => ⟨?_, ?_⟩
    · exact (if_neg (hn' u)).trans (congrArg f (hinv _))
    · have h := hn l.succAbove
      unfold swapFrames
      rw [if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩, if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩,
        if_neg fun e => h ⟨⟨_, e.1⟩, _, e.2⟩]
    · exact (if_neg (hn' l.succAbove)).trans (congrArg j (hinv _))
  · rw [not_or] at hb
    obtain ⟨l, h₁, h₂⟩ : ∃ l : Fin 4, b.succAbove l.castSucc = a.castSucc ∧
        b.succAbove l.succ = a.succ := by
      revert a b
      decide
    have h := term_swap D (Fin.succAbove_right_injective (p := b)) E f j l
      (decide (c * (-1) ^ ((b : ℕ) + 1) = 1))
    rw [h₁, h₂] at h
    rw [← h, show swapAt a b = b from Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    congr 1
    rw [neg_mul]
    rcases Int.units_eq_one_or (c * (-1) ^ ((b : ℕ) + 1)) with h | h <;> rw [h] <;> decide

/-- The sum of a side after an exchange of neighbours: the orientation is reversed and the frames of
the tetrahedra through both vertices are turned. -/
theorem sideSum_swapAt {dual : ι → ι} (hdual : Function.Involutive dual)
    (hdim : ∀ a, qdim k (J (dual a)) = qdim k (J a)) (D : ∀ a, TraceDualPair (J (dual a)) (J a))
    (E : (Fin 4 → Fin 6) → FrameFamily k J M) (a : Fin 5) (S : Finset (Fin 6)) (c : ℤˣ)
    (f : (Fin 3 → Fin 6) → ι) (j : (Fin 4 → Fin 6) → Fin M) :
    sideSum E id (S.image (swapAt a)) (-c) (swapLabels dual a.castSucc a.succ f)
        (swapIndices a.castSucc a.succ j) =
      sideSum (swapFrames D a.castSucc a.succ E) id S c f j := by
  have hf : ∀ f : (Fin 3 → Fin 6) → ι, swapLabels dual a.castSucc a.succ f = fun q =>
      (if (∃ i, q i = a.castSucc) ∧ ∃ i, q i = a.succ then hdual.toPerm else Equiv.refl ι)
        (f (swapFaceEquiv a.castSucc a.succ 3 q)) := fun f => funext fun q => by
    rw [swapFaceEquiv_apply, swapFace, swapLabels]
    split_ifs <;> rfl
  have hj : ∀ j : (Fin 4 → Fin 6) → Fin M, swapIndices a.castSucc a.succ j = fun q =>
      j (swapFaceEquiv a.castSucc a.succ 4 q) := fun j => funext fun q => by
    rw [swapFaceEquiv_apply, swapFace, swapIndices]
    split_ifs <;> rfl
  unfold sideSum
  rw [card_localFaces_swapAt, card_localFaces_swapAt, hf, hj]
  refine congrArg _ (sumStates_transport (swapFaceEquiv a.castSucc a.succ 3) _ (fun q i => ?_)
    (swapFaceEquiv a.castSucc a.succ 4) (fun q => mem_localFaces_swapAt a q)
    (fun q => mem_localFaces_swapAt a q) (fun f j => ?_) f j)
  · split_ifs
    · exact hdim i
    · rfl
  · rw [← hf, ← hj]
    refine (Finset.prod_bij (fun b _ => swapAt a b) (fun b hb => ?_)
      (fun b _ b' _ h => (swapAt a).injective h) (fun b hb => ?_) fun b _ => ?_).symm
    · simpa using hb
    · exact ⟨swapAt a b, by simpa [Equiv.swap_apply_eq_iff] using hb, Equiv.swap_apply_self _ _ _⟩
    · exact (term_swapAt D E a c f j b).symm

end CraneYetter.Bridge
