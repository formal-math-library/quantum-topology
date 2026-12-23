import Canon.Lemmas.CraneYetter.Proofs.Relative.SideIdentity

/-!
# The relative sum under an exchange in one 5-simplex

When a family of 4-simplices is changed in the faces of one 5-simplex, its sum with fixed boundary
states splits into the sum of the exchanged part and the factors of the rest. The sums of the old
and the new part agree, hence so do the sums of the families.

## Main results

* `CraneYetter.Bridge.sideSum_eq`: the sum of a part, on positions.
* `CraneYetter.Bridge.relSum_eq_sideSum`: splitting off the sum of the exchanged part.
* `CraneYetter.Bridge.relSum_eq_of_exchange`: the sum does not change.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] {J : ι → C} {M : ℕ} {V : Type t}

/-- A constant factor comes out of the sum. -/
theorem sumStates_const_mul {α β ι κ R : Type*} [DecidableEq α] [DecidableEq β] [Fintype ι]
    [Fintype κ] [CommSemiring R] {d : ι → R} {S : Finset α} {T : Finset β}
    {t : (α → ι) → (β → κ) → R} {f : α → ι} {j : β → κ} (c : R) :
    sumStates d S T (fun f j => c * t f j) f j = c * sumStates d S T t f j := by
  unfold sumStates
  simp only [sumOn_const_mul, mul_left_comm _ c]

/-- The sum of a side is that of the positions. -/
theorem sideSum_eq [DecidableEq V] (E : (Fin 4 → V) → FrameFamily k J M) {w : Fin 6 → V}
    (hw : Function.Injective w) (S : Finset (Fin 6)) (c : ℤˣ) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin M) :
    sideSum E w S c f j =
      sideSum (fun q => E (w ∘ q)) id S c (fun q => f (w ∘ q)) fun q => j (w ∘ q) := by
  have hinj : ∀ m, Function.Injective fun q : Fin m → Fin 6 => w ∘ q := fun m => hw.comp_left
  have himg : ∀ m, localFaces w S m = (localFaces id S m).image (w ∘ ·) := fun m => by
    simp [localFaces, Function.comp_def]
  let e : ∀ m, localFaces id S m ≃ localFaces w S m := fun m =>
    Equiv.ofBijective (fun q => ⟨w ∘ q.1, by rw [himg]; exact Finset.mem_image_of_mem _ q.2⟩)
      ⟨fun q q' h => Subtype.ext (hinj m (congrArg Subtype.val h)), fun p => by
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 (show p.1 ∈ (localFaces id S m).image (w ∘ ·) by
          rw [← himg]; exact p.2)
        exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩⟩
  have hcard : ∀ m, (localFaces w S m).card = (localFaces id S m).card := fun m => by
    rw [himg, Finset.card_image_of_injective _ (hinj m)]
  unfold sideSum
  rw [hcard, hcard]
  refine congrArg _ (sumStates_reindex (e 3) (e 4) fun x y => ?_).symm
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [term_comp _ _ _ _ w b.succAbove]
  refine term_congr (fun u _ => ?_) fun l => ⟨rfl, ?_⟩
  · have := updateFinset_comp (hinj 3) (e 3) (fun _ => rfl) f (fun a => x (e 3 a))
      (b.succAbove ∘ u)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := updateFinset_comp (hinj 4) (e 4) (fun _ => rfl) j (fun a => y (e 4 a))
      (b.succAbove ∘ l.succAbove)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

variable [LinearOrder V] {B : Set (Finset V)} {P Q : Finset (Fin 5 → V)} {w : Fin 6 → V}
  {S : Finset (Fin 6)} {σ σ' : Fin 6 → ℤˣ}

/-- A face inside a side contains the vertices at `S`. -/
theorem image_subset_of_mem_localFaces {m : ℕ} {q : Fin m → V} (hq : q ∈ localFaces w S m) :
    S.image w ⊆ Finset.univ.image q := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
  rw [← Finset.image_image]
  exact Finset.image_subset_image (Finset.mem_filter.1 hu).2.2.1

/-- A free face of a family is a face that is not in `B`. -/
theorem mem_free {m : ℕ} {q : Fin m → V} :
    q ∈ Facets.free B P m ↔ q ∈ Facets.faces P m ∧ Finset.univ.image q ∉ B := by
  classical
  unfold Facets.free
  exact Finset.mem_filter

/-- The interior faces of the exchanged part are free. -/
theorem localFaces_subset_free (h : Facets.Exchange P Q w S σ σ') (hw : StrictMono w)
    (hB : ∀ s ∈ B, ¬S.image w ⊆ s) (m : ℕ) : localFaces w S m ⊆ Facets.free B P m := fun _ hq =>
  mem_free.2 ⟨localFaces_subset h hw m hq, fun hb => hB _ hb (image_subset_of_mem_localFaces hq)⟩

/-- Outside the exchanged parts the families have the same free faces. -/
theorem free_sdiff_eq (h : Facets.Exchange P Q w S σ σ') (hw : StrictMono w) (m : ℕ) :
    Facets.free B P m \ localFaces w S m = Facets.free B Q m \ localFaces w Sᶜ m := by
  ext q
  have := Finset.ext_iff.1 (faces_sdiff_eq h hw m) q
  simp only [Finset.mem_sdiff, mem_free] at this ⊢
  tauto

/-- The sum with the sum of a side split off. -/
theorem relSum_eq_sideSum (hN : familyDimension k J ≠ 0) {c : ℤˣ}
    (h : Facets.Exchange P Q w S (fun i => c * (-1) ^ ((i : ℕ) + 1)) σ') (hw : StrictMono w)
    (hP : ∀ t ∈ Facets.faces P 5, ∀ e : Equiv.Perm (Fin 5),
      t ∘ e ∈ P ↔ (Equiv.Perm.sign e = 1 ↔ t ∈ P))
    (hB : ∀ s ∈ B, ¬S.image w ⊆ s) (E : (Fin 4 → V) → FrameFamily k J M) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin M) :
    relSum E B P f j = familyDimension k J ^ (((Facets.free B P 1 \ localFaces w S 1).card : ℤ) -
        (Facets.free B P 2 \ localFaces w S 2).card) *
      sumStates (fun a => qdim k (J a)) (Facets.free B P 3 \ localFaces w S 3)
        (Facets.free B P 4 \ localFaces w S 4) (fun f j =>
          (∏ s ∈ Facets.faces P 5 \ localFaces w S 5, term (decide (s ∈ P)) E f j s) *
            sideSum E w S c f j) f j := by
  have hsub := localFaces_subset_free h hw hB
  have hsub' := localFaces_subset h hw
  have hcard : ∀ m, ((Facets.free B P m).card : ℤ) =
      (Facets.free B P m \ localFaces w S m).card + (localFaces w S m).card := fun m => by
    rw [← Nat.cast_add, Finset.card_sdiff_add_card_eq_card (hsub m)]
  have hfac : ∀ f j, ∏ s ∈ Facets.faces P 5, term (decide (s ∈ P)) E f j s =
      (∏ s ∈ Facets.faces P 5 \ localFaces w S 5, term (decide (s ∈ P)) E f j s) *
        ∏ b ∈ Sᶜ, term (decide (c * (-1) ^ ((b : ℕ) + 1) = 1)) E f j (w ∘ b.succAbove) := by
    intro f j
    rw [← Finset.prod_sdiff (hsub' 5)]
    congr 1
    rw [localFaces_five, Finset.prod_image fun a _ b _ e =>
      Fin.succAbove_left_injective (hw.injective.comp_left e)]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hmem : w ∘ b.succAbove ∈ Facets.faces P 5 :=
      hsub' 5 (by rw [localFaces_five]; exact Finset.mem_image_of_mem _ hb)
    congr 1
    rw [decide_eq_decide]
    rcases Int.units_eq_one_or (c * (-1) ^ ((b : ℕ) + 1)) with hs | hs
    · have := (hP _ hmem 1).1 (h.left_subset (Facets.mem_side.2 ⟨b, hb, 1, by simp [hs], rfl⟩))
      simpa [hs] using this
    · have := (hP _ hmem (Equiv.swap 0 1)).1 (h.left_subset (Facets.mem_side.2
        ⟨b, hb, Equiv.swap 0 1, by simp [hs], rfl⟩))
      simpa [hs, show (-1 : ℤˣ) ≠ 1 by decide] using this
  have hout : ∀ {s : Fin 5 → V}, s ∈ Facets.faces P 5 \ localFaces w S 5 → ∀ {m : ℕ}
      (u : Fin m → Fin 5), s ∘ u ∉ localFaces w S m := fun {s} hs {m} u hc => by
    obtain ⟨hsP, hsl⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨v, hv, hvs⟩ := Finset.mem_image.1 hc
    refine hsl (mem_localFaces_five h hw hsP fun i hi => ?_)
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 ((Finset.mem_filter.1 hv).2.2.1 hi)
    exact ⟨u a, (congrFun hvs a).symm.trans (congrArg w ha)⟩
  unfold relSum sideSum
  simp only [hfac]
  conv_lhs => rw [← Finset.sdiff_union_of_subset (hsub 3), ← Finset.sdiff_union_of_subset (hsub 4)]
  rw [sumStates_union (t := fun f j => ∏ s ∈ Facets.faces P 5 \ localFaces w S 5,
      term (decide (s ∈ P)) E f j s) (t' := fun f j => ∏ b ∈ Sᶜ,
        term (decide (c * (-1) ^ ((b : ℕ) + 1) = 1)) E f j (w ∘ b.succAbove))
    Finset.sdiff_disjoint Finset.sdiff_disjoint fun f f' j j' hf hj =>
      Finset.prod_congr rfl fun s hs => term_congr (fun u _ => hf _ (hout hs u))
        fun l => ⟨rfl, hj _ (hout hs l.succAbove)⟩,
    hcard 1, hcard 2, add_sub_add_comm, zpow_add₀ hN, mul_assoc, ← sumStates_const_mul]
  exact congrArg _ (sumStates_congr fun _ _ _ _ => mul_left_comm _ _ _)

/-- **The sum with fixed boundary states does not change** when the family is changed in the faces
of one 5-simplex that are not in the boundary. -/
theorem relSum_eq_of_exchange [DecidableEq ι] (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) {c : ℤˣ}
    (h : Facets.Exchange P Q w S (fun i => c * (-1) ^ ((i : ℕ) + 1)) fun i => c * (-1) ^ (i : ℕ))
    (hw : StrictMono w)
    (hP : ∀ t ∈ Facets.faces P 5, ∀ e : Equiv.Perm (Fin 5),
      t ∘ e ∈ P ↔ (Equiv.Perm.sign e = 1 ↔ t ∈ P))
    (hQ : ∀ t ∈ Facets.faces Q 5, ∀ e : Equiv.Perm (Fin 5),
      t ∘ e ∈ Q ↔ (Equiv.Perm.sign e = 1 ↔ t ∈ Q))
    (hB : ∀ s ∈ B, ¬S.image w ⊆ s) (hB' : ∀ s ∈ B, ¬Sᶜ.image w ⊆ s)
    (E : (Fin 4 → V) → FrameFamily k J (frameSize k J)) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin (frameSize k J)) : relSum E B P f j = relSum E B Q f j := by
  have h' : Facets.Exchange Q P w Sᶜ (fun i => -c * (-1) ^ ((i : ℕ) + 1))
      fun i => c * (-1) ^ ((i : ℕ) + 1) := by
    convert h.symm using 2
    simp [pow_succ]
  rw [relSum_eq_sideSum hN h hw hP hB, relSum_eq_sideSum hN h' hw hQ hB']
  simp only [← free_sdiff_eq h hw, ← faces_sdiff_eq h hw]
  refine congrArg _ (sumStates_congr fun f j _ _ => ?_)
  rw [sideSum_eq E hw.injective, sideSum_eq E hw.injective,
    isSideIdentity hJ hN h.nonempty h.nonempty_compl]
  refine congrArg₂ _ (Finset.prod_congr rfl fun s hs => congrArg (fun d => term d _ f j s) ?_) rfl
  obtain ⟨hs', hsl⟩ := Finset.mem_sdiff.1 hs
  obtain ⟨hsQ, hslQ⟩ := Finset.mem_sdiff.1 (mem_faces_sdiff h hw hs)
  rw [decide_eq_decide]
  exact ⟨mem_of_notMem_localFaces h hw hs' hsl, mem_of_notMem_localFaces h.symm hw hsQ hslQ⟩

end CraneYetter.Bridge
