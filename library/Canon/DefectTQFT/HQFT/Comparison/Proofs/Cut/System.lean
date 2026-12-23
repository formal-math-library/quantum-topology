/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.System
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Flip

/-!
# The system of an open book cut along triangles

An open book may be cut along some triangles of its first stage: the gluing of the ends is left out
over them.  The tetrahedra of a layering then form a system on the cut book whose free faces are
those next to these triangles, and off them it is glued as the system of the layering.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCut`: the faces next to the cut.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap`: maps onto a cut book.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.cutSystem`: the system of the cut book.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.isCut_partner_and_eq`: two partner faces are both at
  the cut, with other images, or both off it, with one image.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] {U : Set Y}
  {μ : Y → Y} (L : Layering Y U μ) (S : Set (Fin L.size))

/-- A face next to one of the triangles `S` of the last stage or to its image in the first: an
upper face whose triangle stands still to the end, or a lower one whose triangle stands still from
the start. -/
def IsCut (a : Fin L.flips × Fin 4) : Prop :=
  (L.IsLower a ∧ (∀ l : Fin L.flips, l < a.1 → L.Keeps l (L.stageOf a).2) ∧
      L.closing.symm (L.stageOf a).2 ∈ S) ∨
    (¬ L.IsLower a ∧ (∀ l : Fin L.flips, a.1 < l → L.Keeps l (L.stageOf a).2) ∧
      (L.stageOf a).2 ∈ S)

/-- A map onto the book `f` cut along the triangles `S`: it separates at least as much as `f`,
collapses over the binding, glues the other triangles of the last stage to those of the first and
keeps the triangles `S` apart from their images. -/
structure IsCutMap (f : C(Y × Icc (0 : ℝ) 1, M)) (g : C(Y × Icc (0 : ℝ) 1, N)) : Prop where
  /-- The book is a quotient of the cut book. -/
  factor : ∀ x y, g x = g y → f x = f y
  /-- The cut book is covered. -/
  surjective : Surjective g
  /-- The intervals over the binding are points. -/
  collapse : ∀ p ∉ U, ∀ t t' : Icc (0 : ℝ) 1, g (p, t) = g (p, t')
  /-- Off the cut the ends are glued. -/
  glue : ∀ i ∉ S, ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
    g (L.tri L.flips i q, 1) = g (L.tri 0 (L.closing i) q, 0)
  /-- At the cut they are apart. -/
  cut : ∀ i ∈ S, ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
    g (L.tri L.flips i q, 1) ≠ g (L.tri 0 (L.closing i) q, 0)

/-- An open point of a face of a flip is at the height of its stage. -/
theorem cellPoint_face (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    (L.quad a.1 (proj (L.order a.1) (L.ratios a.1) (stdSimplex.map a.2.succAbove q)),
        L.cellHeight a.1 (stdSimplex.map a.2.succAbove q)) =
      (L.tri (L.stageOf a).1 (L.stageOf a).2 q,
        L.stageHeight (L.stageOf a).1 (L.tri (L.stageOf a).1 (L.stageOf a).2 q)) := by
  obtain ⟨k, j⟩ := a
  have hU := L.tri_mem _ (L.stageOf_le (k, j)) (L.stageOf (k, j)).2 q hq
  rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [stageOf_lowerFace] at hU ⊢
    rw [L.tri_lower] at hU ⊢
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [L.stageHeight_coe k.isLt.le]
    show L.height k _ + _ * _ = _
    by_cases hy : proj (L.order k) (L.ratios k)
        (stdSimplex.map (lowerFace (L.order k) b).succAbove q) ∈ innerSquare
    · rw [(level_eq_zero_iff _ _ _ hy).2 (Model.lowWeight_face _ _ b q), zero_mul, add_zero]
    · rw [L.height_succ_of_notMem k hU fun ⟨x, hx, e⟩ => hy (L.quad_eq k _ _ hx e ▸ hx), sub_self,
        mul_zero, add_zero]
  · simp only [stageOf_upperFace] at hU ⊢
    rw [L.tri_upper] at hU ⊢
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [L.stageHeight_coe k.isLt]
    show L.height k _ + _ * _ = _
    by_cases hy : proj (L.order k) (L.ratios k)
        (stdSimplex.map (upperFace (L.order k) b).succAbove q) ∈ innerSquare
    · rw [(level_eq_one_iff _ _ _ hy).2 (Model.highWeight_face _ _ b q), one_mul, add_sub_cancel]
    · rw [L.height_succ_of_notMem k hU fun ⟨x, hx, e⟩ => hy (L.quad_eq k _ _ hx e ▸ hx), sub_self,
        mul_zero, add_zero]

variable {L S} {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)}

open scoped Classical in
/-- The face glued to a face in the cut book. -/
def cutMate (L : Layering Y U μ) (S : Set (Fin L.size)) (a : Fin L.flips × Fin 4) :
    Option (Fin L.flips × Fin 4) :=
  if L.IsCut S a then none else some (L.partner a)

/-- A glued face is off the cut and glued to its partner. -/
theorem cutMate_eq_some {a b : Fin L.flips × Fin 4} (h : L.cutMate S a = some b) :
    ¬ L.IsCut S a ∧ L.partner a = b := by
  unfold cutMate at h
  split_ifs at h with hc
  exact ⟨hc, Option.some.inj h⟩

/-- The free faces are those at the cut. -/
theorem cutMate_eq_none {a : Fin L.flips × Fin 4} : L.cutMate S a = none ↔ L.IsCut S a := by
  unfold cutMate
  split_ifs with hc <;> simp [hc]

namespace IsCutMap

variable (hg : L.IsCutMap S f g) (hf : IsBookMap U μ f)

include hg hf in
/-- The place of a point of a tetrahedron in the cut book moves continuously. -/
theorem continuous_cell (k : Fin L.flips) : Continuous fun y : stdSimplex ℝ (Fin 4) =>
    g (L.quad k (proj (L.order k) (L.ratios k) y), L.cellHeight k y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  set P : stdSimplex ℝ (Fin 4) → Y := fun z => L.quad k (proj (L.order k) (L.ratios k) z)
  have hP : ContinuousAt P y :=
    ((L.quad k).continuous.comp (continuous_proj _ _)).continuousAt
  by_cases hp : P y ∈ U
  · exact g.continuous.continuousAt.comp₂ hP (L.continuousAt_cellHeight hf.isOpen k hp)
  intro s hs
  obtain ⟨v, hvs, hv, hyv⟩ := mem_nhds_iff.1 hs
  obtain ⟨a, b, ha, -, hpa, hb, hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := P y)) (isCompact_univ (X := Icc (0 : ℝ) 1))
    (hv.preimage g.continuous) (by
      rintro ⟨p, t⟩ ⟨rfl, -⟩
      show g (P y, t) ∈ v
      rw [hg.collapse _ hp t (L.cellHeight k y)]
      exact hyv)
  exact Filter.mem_map.2 (Filter.mem_of_superset (hP (ha.mem_nhds (hpa rfl))) fun z hz =>
    hvs (hab (mk_mem_prod hz (hb (mem_univ _)))))

/-- **The tetrahedron of a flip** in the cut book. -/
def cellMap (k : Fin L.flips) : C(stdSimplex ℝ (Fin 4), N) :=
  ⟨fun y => g (L.quad k (proj (L.order k) (L.ratios k) y), L.cellHeight k y),
    hg.continuous_cell hf k⟩

/-- An open point of a face goes to the point of its stage. -/
theorem cellMap_face (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      L.stagePoint g (L.stageOf a).1 (L.stageOf a).2 q :=
  congrArg g (L.cellPoint_face a hq)

/-- Points of tetrahedra that are one point of the cut book are one point of the book. -/
theorem bookCell_eq {k j : Fin L.flips} {y z : stdSimplex ℝ (Fin 4)}
    (h : hg.cellMap hf k y = hg.cellMap hf j z) : L.cellMap hf k y = L.cellMap hf j z :=
  hg.factor _ _ h

include hg in
/-- The ends at a triangle are apart at the cut and one elsewhere. -/
theorem stagePoint_closing {i : Fin L.size} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    (i ∈ S → L.stagePoint g L.flips i q ≠ L.stagePoint g 0 (L.closing i) q) ∧
      (i ∉ S → L.stagePoint g L.flips i q = L.stagePoint g 0 (L.closing i) q) := by
  have e₁ : L.stageHeight L.flips (L.tri L.flips i q) = 1 := Subtype.ext
    ((L.stageHeight_coe le_rfl _).trans (L.height_flips _ (L.tri_mem _ le_rfl i q hq)))
  have e₀ : L.stageHeight 0 (L.tri 0 (L.closing i) q) = 0 := Subtype.ext
    ((L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _))
  simp only [stagePoint, e₁, e₀]
  exact ⟨fun h => hg.cut i h q hq, fun h => hg.glue i h q hq⟩

/-- **Two partner faces** are both at the cut, with other images, or both off it, with one
image. -/
theorem isCut_partner_and_eq (a : Fin L.flips × Fin 4) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) :
    (L.IsCut S a ↔ L.IsCut S (L.partner a)) ∧
      (¬ L.IsCut S a ↔ hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
        hg.cellMap hf (L.partner a).1 (stdSimplex.map (L.partner a).2.succAbove q)) := by
  rw [hg.cellMap_face hf a hq, hg.cellMap_face hf (L.partner a) hq]
  obtain ⟨-, hat, hlow⟩ := L.partner_spec a
  generalize L.partner a = b at hat hlow ⊢
  have hne : ∀ c : Fin L.flips × Fin 4, ¬ L.Keeps c.1 (L.stageOf c).2 := fun c hk => by
    rcases eq_lowerFace_or_eq_upperFace (L.order c.1) c.2 with ⟨d, e⟩ | ⟨d, e⟩
    · rw [show c = (c.1, lowerFace (L.order c.1) d) from Prod.ext rfl e, stageOf_lowerFace] at hk
      exact hk d rfl
    · rw [show c = (c.1, upperFace (L.order c.1) d) from Prod.ext rfl e, stageOf_upperFace] at hk
      exact hk d rfl
  have hstage : ∀ c : Fin L.flips × Fin 4,
      (L.IsLower c → (L.stageOf c).1 = c.1) ∧ (¬ L.IsLower c → (L.stageOf c).1 = c.1 + 1) :=
    fun c => by
      rcases eq_lowerFace_or_eq_upperFace (L.order c.1) c.2 with ⟨d, e⟩ | ⟨d, e⟩
      · refine ⟨fun _ => ?_, fun h => absurd ⟨d, e⟩ h⟩
        rw [show c = (c.1, lowerFace (L.order c.1) d) from Prod.ext rfl e, stageOf_lowerFace]
      · refine ⟨fun h => absurd h ?_, fun _ => ?_⟩
        · exact fun ⟨d', e'⟩ => lowerFace_ne_upperFace _ _ _ (e'.symm.trans e)
        · rw [show c = (c.1, upperFace (L.order c.1) d) from Prod.ext rfl e, stageOf_upperFace]
  have hai := hne a
  have hsl := hstage a
  obtain ⟨hka, hku⟩ := hsl
  set k := (L.stageOf a).1 with hk'
  set i := (L.stageOf a).2 with hi'
  have hk : k ≤ L.flips := L.stageOf_le a
  -- a face next to a triangle of a stage has its triangle, and the same image
  have near : ∀ {m : ℕ} {l : Fin L.size}, m ≤ L.flips → L.AtStage m l b →
      (L.stageOf b).2 = l ∧ L.stagePoint g (L.stageOf b).1 l q = L.stagePoint g m l q ∧
      (L.IsLower b → m ≤ b.1 ∧ ∀ c : Fin L.flips, m ≤ c → c < b.1 → L.Keeps c l) ∧
      (¬ L.IsLower b → (b.1 : ℕ) < m ∧ ∀ c : Fin L.flips, b.1 < c → (c : ℕ) < m → L.Keeps c l) :=
    fun {m l} hm hs => by
      obtain ⟨j, p⟩ := b
      rcases hs with ⟨d, h, rfl, hmj, hkeep⟩ | ⟨d, h, rfl, hjm, hkeep⟩
      · dsimp only at h hmj hkeep ⊢
        subst h
        rw [stageOf_lowerFace]
        exact ⟨rfl, (L.stagePoint_eq_of_keeps g hmj j.isLt.le (fun c h h' => hkeep c h h') hq).symm,
          fun _ => ⟨hmj, hkeep⟩, fun h => absurd ⟨d, rfl⟩ h⟩
      · dsimp only at h hjm hkeep ⊢
        subst h
        rw [stageOf_upperFace]
        exact ⟨rfl, L.stagePoint_eq_of_keeps g hjm hm
          (fun c h h' => hkeep c (Fin.lt_def.2 (by omega)) h') hq,
          fun ⟨d', e⟩ => absurd e.symm (lowerFace_ne_upperFace _ _ _), fun _ => ⟨hjm, hkeep⟩⟩
  rcases hat with ha | ⟨hkeep, ha⟩ | ⟨hkeep, ha⟩
  · -- between the ends
    obtain ⟨e₁, e₂, hl, hu⟩ := near hk ha
    have hbi : ¬ L.Keeps b.1 i := e₁ ▸ hne b
    have h₁ : ¬ L.IsCut S a := by
      rintro (⟨hla, hK, -⟩ | ⟨hla, hK, -⟩)
      · exact hbi (hK _ (Fin.lt_def.2 (hka hla ▸ (hu fun h => hlow.1 h hla).1)))
      · exact hbi (hK _ (Fin.lt_def.2 (by linarith [(hl (hlow.2 hla)).1, hku hla])))
    have h₂ : ¬ L.IsCut S b := by
      rintro (⟨hlb, hK, -⟩ | ⟨hlb, hK, -⟩) <;> rw [e₁] at hK
      · exact hai (hK _ (Fin.lt_def.2 (by linarith [(hl hlb).1, hku (hlow.1 hlb)])))
      · have hla : L.IsLower a := by tauto
        exact hai (hK _ (Fin.lt_def.2 (hka hla ▸ (hu hlb).1)))
    rw [e₁, e₂]
    simp [h₁, h₂]
  · -- over the end
    have hla : ¬ L.IsLower a := fun h => hai (hkeep _ (hka h).le)
    have hlb : L.IsLower b := hlow.2 hla
    obtain ⟨e₁, e₂, hl, -⟩ := near (Nat.zero_le _) ha
    have h₁ : L.IsCut S a ↔ i ∈ S :=
      ⟨fun h => h.elim (fun h' => absurd h'.1 hla) fun h' => h'.2.2, fun h => Or.inr
        ⟨hla, fun l hl' => hkeep l (by rw [hku hla]; exact hl'), h⟩⟩
    have h₂ : L.IsCut S b ↔ i ∈ S := by
      refine ⟨fun h => h.elim (fun h' => ?_) fun h' => absurd hlb h'.1,
        fun h => Or.inl ⟨hlb, fun c hc => ?_, ?_⟩⟩
      · simpa [e₁] using h'.2.2
      · rw [e₁]
        exact (hl hlb).2 c (Nat.zero_le _) hc
      · simpa [e₁] using h
    rw [h₁, h₂, e₁, e₂, L.stagePoint_eq_of_keeps g hk le_rfl (fun l h _ => hkeep l h) hq]
    by_cases h : i ∈ S
    · simp [h, (hg.stagePoint_closing hq).1 h]
    · simp [h, (hg.stagePoint_closing hq).2 h]
  · -- over the start
    have hla : L.IsLower a := by
      by_contra h
      exact hai (hkeep _ (by rw [hku h]; exact Nat.lt_succ_self _))
    have hlb : ¬ L.IsLower b := fun h => hlow.1 h hla
    obtain ⟨e₁, e₂, -, hu⟩ := near le_rfl ha
    have h₁ : L.IsCut S a ↔ L.closing.symm i ∈ S :=
      ⟨fun h => h.elim (fun h' => h'.2.2) fun h' => absurd hla h'.1, fun h => Or.inl
        ⟨hla, fun l hl' => hkeep l (by rw [hka hla]; exact hl'), h⟩⟩
    have h₂ : L.IsCut S b ↔ L.closing.symm i ∈ S := by
      refine ⟨fun h => h.elim (fun h' => absurd h'.1 hlb) fun h' => e₁ ▸ h'.2.2,
        fun h => Or.inr ⟨hlb, fun c hc => ?_, e₁.symm ▸ h⟩⟩
      rw [e₁]
      exact (hu hlb).2 c hc c.isLt
    rw [h₁, h₂, e₁, e₂, ← L.stagePoint_eq_of_keeps g (Nat.zero_le k) hk
      (fun l _ h => hkeep l h) hq]
    have hc := hg.stagePoint_closing (i := L.closing.symm i) hq
    rw [L.closing.apply_symm_apply] at hc
    by_cases h : L.closing.symm i ∈ S
    · simp [h, (hc.1 h).symm]
    · simp [h, (hc.2 h).symm]

include hg hf in
/-- Partner faces are at the cut together. -/
theorem isCut_partner (a : Fin L.flips × Fin 4) : L.IsCut S a ↔ L.IsCut S (L.partner a) := by
  obtain ⟨q, hq⟩ := exists_pos_simplex
  exact (hg.isCut_partner_and_eq hf a hq).1

/-- Partner faces off the cut have one image. -/
theorem cellMap_partner [T2Space N] (a : Fin L.flips × Fin 4) (ha : ¬ L.IsCut S a)
    (q : stdSimplex ℝ (Fin 3)) :
    hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) =
      hg.cellMap hf (L.partner a).1 (stdSimplex.map (L.partner a).2.succAbove q) :=
  congrFun (Continuous.ext_on
    (f := fun q => hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q))
    (g := fun q => hg.cellMap hf (L.partner a).1 (stdSimplex.map (L.partner a).2.succAbove q))
    dense_pos_simplex ((map_continuous _).comp (stdSimplex.continuous_map _))
    ((map_continuous _).comp (stdSimplex.continuous_map _))
    fun _ hq => (hg.isCut_partner_and_eq hf a hq).2.1 ha) q

/-- Points of open tetrahedra and open faces are one point of the cut book by gluing only. -/
theorem cellMap_injective (k j : Fin L.flips) (y z : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : hg.cellMap hf k y = hg.cellMap hf j z) :
    (k = j ∧ y = z) ∨ ∃ l l', L.cutMate S (k, l) = some (j, l') ∧ y l = 0 ∧ z l' = 0 ∧
      ∀ i, y (l.succAbove i) = z (l'.succAbove i) := by
  rcases L.cellMap_injective hf k j y z hy (hg.bookCell_eq hf h) with
    he | ⟨l, l', hp, hl, hl', hc⟩
  · exact Or.inl he
  refine Or.inr ⟨l, l', ?_, hl, hl', hc⟩
  rw [cutMate, if_neg ?_]
  · exact hp
  obtain ⟨q, hq, rfl⟩ := exists_open_face hy hl
  obtain ⟨q', rfl⟩ := stdSimplex.exists_map_succAbove_eq l' z hl'
  obtain rfl : q = q' := stdSimplex.ext (funext fun i =>
    (stdSimplex.map_succAbove_apply l q i).symm.trans
      ((hc i).trans (stdSimplex.map_succAbove_apply l' q' i)))
  refine (hg.isCut_partner_and_eq hf (k, l) hq).2.2 ?_
  rw [Option.some.inj hp]
  exact h

include hf in
/-- **The tetrahedra cover the cut book.** -/
theorem exists_cellMap_eq [T2Space M] [T2Space N] (x : N) :
    ∃ k y, hg.cellMap hf k y = x := by
  obtain ⟨⟨p, t⟩, rfl⟩ := hg.surjective x
  set Z := ⋃ k, range (hg.cellMap hf k)
  suffices h : g (p, t) ∈ Z by simpa [Z] using h
  have hZ : IsClosed Z :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hg.cellMap hf k).continuous).isClosed
  refine (hZ.preimage g.continuous).closure_subset_iff.2
    (fun z (hz : z ∈ U ×ˢ (univ : Set (Icc (0 : ℝ) 1))) => ?_)
    ((hf.dense.prod dense_univ) (p, t))
  obtain ⟨p', t'⟩ := z
  let G : ℝ → N := fun s => g (p', projIcc 0 1 zero_le_one s)
  have hG : IsClosed (G ⁻¹' Z) := hZ.preimage (g.continuous.comp (by fun_prop))
  have hopen : Ioo (0 : ℝ) 1 ⊆ G ⁻¹' Z := fun s hs => by
    obtain ⟨k, y, e⟩ := L.exists_cellMap_eq hf (f (p', projIcc 0 1 zero_le_one s))
    rcases (hf.eq_iff p' hz.1 _ _ _).1 e.symm with ⟨e₁, e₂⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact mem_iUnion.2 ⟨k, y, congrArg g (Prod.ext e₁.symm e₂.symm)⟩
    all_goals
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] at h₁
      linarith [hs.1, hs.2, show s = _ from h₁]
  have ht : (t' : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t'.2
  simpa only [mem_preimage, G, projIcc_val] using hG.closure_subset_iff.2 hopen ht

/-- The free faces of the cut book. -/
def freeSet : Set N :=
  ⋃ a ∈ {a : Fin L.flips × Fin 4 | L.IsCut S a},
    range fun q => hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q)

/-- The free faces are exactly those on the free set. -/
theorem mem_freeSet_iff (k : Fin L.flips) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    hg.cellMap hf k y ∈ hg.freeSet hf ↔ ∃ j, y j = 0 ∧ L.cutMate S (k, j) = none := by
  simp only [freeSet, mem_iUnion, mem_ofPred_eq, mem_range, exists_prop]
  constructor
  · rintro ⟨a, ha, q, e⟩
    rcases hg.cellMap_injective hf k a.1 y _ hy e.symm with ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, hl', hc⟩
    · exact ⟨a.2, stdSimplex.map_succAbove_apply_self _ q, cutMate_eq_none.2 ha⟩
    obtain ⟨q', hq', rfl⟩ := exists_open_face hy hl
    obtain rfl : l' = a.2 := by
      by_contra hne
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have e' := hc i
      rw [hi] at e'
      exact (hq' i).ne ((stdSimplex.map_succAbove_apply_self a.2 q).symm.trans
        (e'.symm.trans (stdSimplex.map_succAbove_apply l q' i)))
    exact absurd ((hg.isCut_partner hf _).2 ((cutMate_eq_some hm).2.symm ▸ ha))
      (cutMate_eq_some hm).1
  · rintro ⟨j, hj, hm⟩
    obtain ⟨q, -, rfl⟩ := exists_open_face hy hj
    exact ⟨(k, j), cutMate_eq_none.1 hm, q, rfl⟩

end IsCutMap

/-- **The system of the cut book**, with the free faces next to the cut. -/
def cutSystem [T2Space M] [T2Space N] (hf : IsBookMap U μ f) (hg : L.IsCutMap S f g) :
    TetraSystem N (hg.freeSet hf) where
  card := L.flips
  cell := hg.cellMap hf
  positive := L.positive
  mate := L.cutMate S
  mate_symm a b h := by
    obtain ⟨ha, rfl⟩ := cutMate_eq_some h
    rw [cutMate, if_neg (mt (hg.isCut_partner hf a).2 ha), L.partner_partner hf]
  mate_ne a h := (L.partner_spec a).1 (cutMate_eq_some h).2
  cell_face a b h q := by
    obtain ⟨ha, rfl⟩ := cutMate_eq_some h
    exact hg.cellMap_partner hf a ha q
  direction a b h := (L.system hf).direction a b (congrArg some (cutMate_eq_some h).2)
  cell_injective := hg.cellMap_injective hf
  cell_surjective := hg.exists_cellMap_eq hf
  mem_boundary := hg.mem_freeSet_iff hf

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

end
