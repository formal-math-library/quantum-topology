/-
Four tetrahedra around a centre give way to one beside free faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Unstar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeFaces

/-!
# Taking out a centre beside free faces

Four tetrahedra around a centre cover a copy of the simplex that is injective on the inside.
When the inside of such a copy has no point on the part for free faces, the copy takes the place
of the four: a face of it is free exactly when the face of one of the four that it takes over is.

## Main results

* `FieldTheoryResults.Orbifold.exists_unstarSystem`: the system with the one tetrahedron.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.ModelBall (point toCentre)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
  {old : Fin 5 → Fin T.card}

/-- The face opposite the centre is a face of the simplex. -/
theorem toCentre_point_map_three (j : Fin 4) (w : stdSimplex ℝ (Fin 3)) :
    toCentre (point j.castSucc (stdSimplex.map (3 : Fin 4).succAbove w)) =
      stdSimplex.map j.succAbove w := by
  have h := ModelBall.point_face_comm (p := j.castSucc) (q := Fin.last 4)
    (Fin.castSucc_ne_last j).symm w
  have key : ∀ j : Fin 4, place j.castSucc (Fin.last 4) = 3 ∧
      place (Fin.last 4) j.castSucc = j := by decide
  rw [(key j).1, (key j).2] at h
  rw [h]
  exact ModelBall.toCentre_point_last _

/-- An inside point of the simplex is covered by the four only. -/
theorem exists_old_of_cell_eq (hpat : T.IsPattern {4}ᶜ old) (hglue : T.IsGlued) {i : Fin 4}
    {z y : stdSimplex ℝ (Fin 4)} (hy : ∀ j, y j ≠ 0) (hz : toCentre (point i.castSucc z) = y)
    {x : Fin T.card × stdSimplex ℝ (Fin 4)} (e : T.cell (old i.castSucc) z = T.cell x.1 x.2) :
    ∃ k : Fin 4, x.1 = old k.castSucc ∧ toCentre (point k.castSucc x.2) = y := by
  have hin : ∀ i : Fin 4, i.castSucc ∈ ({4} : Finset (Fin 5))ᶜ := by decide
  let inv : Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun x =>
    ∃ k : Fin 4, x.1 = old k.castSucc ∧ toCentre (point k.castSucc x.2) = y
  have step : ∀ {a b}, T.Glue a b → inv a → inv b := by
    rintro ⟨a, ya⟩ ⟨b, yb⟩ ⟨ja, jb, w, hm, rfl, rfl⟩ ⟨k, rfl, hk⟩
    dsimp only at hm hk ⊢
    have hfin : ∀ k j : Fin 4, j = 3 ∨ ∃ l : Fin 4, l ≠ k ∧
        j = place k.castSucc l.castSucc := by decide
    rcases hfin k ja with rfl | ⟨l, hlk, rfl⟩
    · refine absurd ?_ (hy k)
      rw [← hk, toCentre_point_map_three]
      exact stdSimplex.map_succAbove_apply_self _ _
    · have hne : l.castSucc ≠ k.castSucc := fun e => hlk (Fin.castSucc_injective _ e)
      rw [hpat.mate_old _ (hin k) _ (hin l) hne.symm] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ hm)
      exact ⟨l, rfl, by rw [← ModelBall.point_face_comm hne w]; exact hk⟩
  have hgen : ∀ a b, Relation.EqvGen T.Glue a b → (inv a ↔ inv b) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨step h, step (glue_symm h)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (hgen _ _ (hglue (old i.castSucc, z) x e)).1 ⟨i, rfl, hz⟩

/-- **One tetrahedron in the place of four around a centre**, beside free faces. -/
theorem exists_unstarSystem (hpat : T.IsPattern {4}ᶜ old) (hglue : T.IsGlued)
    (hB : ∀ u : C(stdSimplex ℝ (Fin 4), W),
      (∀ a b, (∀ j, a j ≠ 0) → (∀ j, b j ≠ 0) → u a = u b → a = b) →
        ∀ y, (∀ j, y j ≠ 0) → u y ∉ B) :
    ∃ (T' : TetraSystem W B) (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card),
      IsReplacement (fun p y => toCentre (point p y)) (T'.cell (new 4)) T T' {4}ᶜ old new outside ∧
      (∀ t, t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ → T'.positive (outside t) = T.positive t) ∧
      ∀ i : Fin 4, T.positive (old i.castSucc) =
        xor (T'.positive (new 4)) (decide (Even (i : ℕ))) := by
  classical
  obtain ⟨u, hu⟩ := hpat.exists_centred
  obtain ⟨σ, hσ⟩ := hpat.exists_sign ⟨0, by decide⟩
  have hin : ∀ i : Fin 4, i.castSucc ∈ ({4} : Finset (Fin 5))ᶜ := by decide
  have hold : ∀ i k : Fin 4, old i.castSucc = old k.castSucc → i = k := fun i k e =>
    Fin.castSucc_injective _ (hpat.injOn (hin i) (hin k) e)
  have himg : ∀ t, t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ ↔ ∃ i : Fin 4, old i.castSucc = t :=
    fun t => ⟨by
      rintro ⟨p, hp, rfl⟩
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i => exact ⟨i, rfl⟩, by rintro ⟨i, rfl⟩; exact ⟨_, hin i, rfl⟩⟩
  let num := (Fintype.equivFin {t : Fin T.card // t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ}).symm
  let m := Fintype.card {t : Fin T.card // t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ}
  have hnum : ∀ o, (num o).1 ∉ old '' ↑({4} : Finset (Fin 5))ᶜ := fun o => (num o).2
  have hnum' : ∀ t, t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ → ∃ o, (num o).1 = t :=
    fun t ht => ⟨num.symm ⟨t, ht⟩, by simp⟩
  -- the tetrahedra and the faces they take over
  let cell : Fin (m + 1) → C(stdSimplex ℝ (Fin 4), W) :=
    Fin.lastCases u fun o => T.cell (num o).1
  have hcell₁ : cell (Fin.last _) = u := Fin.lastCases_last ..
  have hcell₂ : ∀ o, cell o.castSucc = T.cell (num o).1 := fun o => Fin.lastCases_castSucc ..
  let φ : Fin (m + 1) × Fin 4 → Fin T.card × Fin 4 := fun a =>
    Fin.lastCases (old a.2.castSucc, 3) (fun o => ((num o).1, a.2)) a.1
  have hφ₁ : ∀ j, φ (Fin.last _, j) = (old j.castSucc, 3) := fun j => Fin.lastCases_last ..
  have hφ₂ : ∀ o j, φ (Fin.castSucc o, j) = ((num o).1, j) := fun o j =>
    Fin.lastCases_castSucc ..
  have hφ : Injective φ := by
    rintro ⟨a, j⟩ ⟨b, l⟩ e
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rw [hφ₁, hφ₁] at e; rw [hold j l (Prod.ext_iff.1 e).1]
      | cast o =>
        rw [hφ₁, hφ₂] at e
        exact absurd ((himg _).2 ⟨j, (Prod.ext_iff.1 e).1⟩) (hnum o)
    | cast o =>
      induction b using Fin.lastCases with
      | last =>
        rw [hφ₁, hφ₂] at e
        exact absurd ((himg _).2 ⟨l, (Prod.ext_iff.1 e).1.symm⟩) (hnum o)
      | cast o' =>
        rw [hφ₂, hφ₂] at e
        obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
        rw [num.injective (Subtype.ext e₁)]
  -- they are glued to each other or free
  have hrange : ∀ a b, T.mate (φ a) = some b → ∃ a', φ a' = b := by
    rintro a ⟨t, j⟩ hm
    by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
    · obtain ⟨i, rfl⟩ := (himg t).1 ht
      have hfin : ∀ i j : Fin 4, j = 3 ∨ ∃ k : Fin 4, k ≠ i ∧
          j = place i.castSucc k.castSucc ∧ place k.castSucc i.castSucc ≠ 3 := by decide
      rcases hfin i j with rfl | ⟨k, hki, hj, hne⟩
      · exact ⟨(Fin.last _, i), hφ₁ i⟩
      · exfalso
        have hinner := T.mate_symm _ _ hm
        rw [hj, hpat.mate_old _ (hin i) _ (hin k)
          (fun e => hki (Fin.castSucc_injective _ e).symm)] at hinner
        have hval := (Option.some_injective _ hinner).symm
        obtain ⟨b, l⟩ := a
        induction b using Fin.lastCases with
        | last => rw [hφ₁] at hval; exact hne (Prod.ext_iff.1 hval).2.symm
        | cast o =>
          rw [hφ₂] at hval
          exact hnum o ((himg _).2 ⟨k, (Prod.ext_iff.1 hval).1.symm⟩)
    · obtain ⟨o, rfl⟩ := hnum' t ht
      exact ⟨(o.castSucc, j), hφ₂ o j⟩
  let mate : Fin (m + 1) × Fin 4 → Option (Fin (m + 1) × Fin 4) := fun a =>
    if h : ∃ b, T.mate (φ a) = some (φ b) then some h.choose else none
  have hsome : ∀ a b, mate a = some b ↔ T.mate (φ a) = some (φ b) := fun a b => by
    constructor <;> intro h
    · by_cases h' : ∃ b, T.mate (φ a) = some (φ b)
      · rw [show mate a = some h'.choose from dif_pos h'] at h
        obtain rfl := Option.some_injective _ h
        exact h'.choose_spec
      · rw [show mate a = none from dif_neg h'] at h
        exact absurd h.symm (Option.some_ne_none b)
    · have h' : ∃ b, T.mate (φ a) = some (φ b) := ⟨b, h⟩
      rw [show mate a = some h'.choose from dif_pos h']
      exact congrArg some (hφ (Option.some_injective _ (h'.choose_spec.symm.trans h)))
  have hnone : ∀ a, mate a = none ↔ T.mate (φ a) = none := fun a => by
    cases hm : T.mate (φ a) with
    | none => exact iff_of_true (dif_neg fun ⟨b, hb⟩ => by rw [hm] at hb; cases hb) rfl
    | some b =>
      obtain ⟨a', rfl⟩ := hrange a b hm
      rw [(hsome a a').2 hm]
      simp
  -- a face is the face taken over
  have hface : ∀ a w, cell a.1 (stdSimplex.map a.2.succAbove w) =
      T.cell (φ a).1 (stdSimplex.map (φ a).2.succAbove w) := by
    rintro ⟨t, j⟩ w
    induction t using Fin.lastCases with
    | last => rw [hφ₁, hcell₁, ← toCentre_point_map_three j w, hu]
    | cast o => rw [hφ₂, hcell₂]
  -- points that stand for a point
  let R : Fin (m + 1) × stdSimplex ℝ (Fin 4) → Fin T.card × stdSimplex ℝ (Fin 4) → Prop :=
    fun a x => (∃ o, a.1 = Fin.castSucc o ∧ x = ((num o).1, a.2)) ∨
      ∃ i : Fin 4, a.1 = Fin.last _ ∧ x.1 = old i.castSucc ∧
        toCentre (point i.castSucc x.2) = a.2
  have hR : ∀ a, ∃ x, R a x ∧ T.cell x.1 x.2 = cell a.1 a.2 := by
    rintro ⟨t, y⟩
    induction t using Fin.lastCases with
    | last =>
      obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
      exact ⟨(old i.castSucc, z), Or.inr ⟨i, rfl, rfl, hz⟩, by rw [hcell₁, ← hz, hu]⟩
    | cast o => exact ⟨_, Or.inl ⟨o, rfl, rfl⟩, by rw [hcell₂]⟩
  have hlink : ∀ y, (∀ j, y j ≠ 0) → ∀ x : Fin T.card × stdSimplex ℝ (Fin 4),
      u y = T.cell x.1 x.2 → ∃ k : Fin 4, x.1 = old k.castSucc ∧
        toCentre (point k.castSucc x.2) = y := fun y hy x e => by
    obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
    exact exists_old_of_cell_eq hpat hglue hy hz ((by rw [← hu, hz] : _ = u y).trans e)
  have hback : ∀ {a x b w}, R a x → x.1 = (φ b).1 → x.2 = stdSimplex.map (φ b).2.succAbove w →
      a = (b.1, stdSimplex.map b.2.succAbove w) := by
    rintro ⟨t, y⟩ ⟨s, z⟩ ⟨b, l⟩ w h hs hz
    dsimp only at hs hz ⊢
    induction b using Fin.lastCases with
    | last =>
      rw [hφ₁] at hs hz
      dsimp only at hs hz
      rcases h with ⟨o, -, e⟩ | ⟨i, ht, hsi, hy⟩
      · exact absurd ((himg _).2 ⟨l, hs.symm.trans (Prod.ext_iff.1 e).1⟩) (hnum o)
      · dsimp only at ht hsi hy
        obtain rfl := hold _ _ (hsi.symm.trans hs)
        rw [← hy, ht, hz, toCentre_point_map_three]
    | cast o =>
      rw [hφ₂] at hs hz
      dsimp only at hs hz
      rcases h with ⟨o', ht, e⟩ | ⟨i, -, hsi, -⟩
      · dsimp only at ht e
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        dsimp only at e₁ e₂
        rw [num.injective (Subtype.ext (hs.symm.trans e₁)), ← ht, ← e₂, hz]
      · exact absurd ((himg _).2 ⟨i, hsi.symm.trans hs⟩) (hnum o)
  have huinj : ∀ a b, (∀ j, a j ≠ 0) → (∀ j, b j ≠ 0) → u a = u b → a = b := fun a b ha _ e => by
    obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre b
    obtain ⟨k, hk, hk'⟩ := hlink a ha (old i.castSucc, z) (by rw [e, ← hz, hu])
    rw [← hk', ← hold i k hk, hz]
  let pos : Fin (m + 1) → Bool := Fin.lastCases σ fun o => T.positive (num o).1
  have hdir : ∀ a, (pos a.1 == DualModel.isUpper a.2) =
      (T.positive (φ a).1 == DualModel.isUpper (φ a).2) := by
    rintro ⟨t, j⟩
    induction t using Fin.lastCases with
    | last =>
      simp only [pos, Fin.lastCases_last, hφ₁, hσ _ (hin j), Fin.val_castSucc]
      revert j
      cases σ <;> decide
    | cast o => simp only [pos, Fin.lastCases_castSucc, hφ₂]
  let T' : TetraSystem W B :=
    { card := m + 1
      cell := cell
      positive := pos
      mate := mate
      mate_symm := fun a b h => (hsome b a).2 (T.mate_symm _ _ ((hsome a b).1 h))
      mate_ne := fun a h => T.mate_ne (φ a) ((hsome a a).1 h)
      cell_face := fun a b h w => by
        rw [hface, hface]
        exact T.cell_face _ _ ((hsome a b).1 h) w
      direction := fun a b h => by
        rw [hdir, hdir]
        exact T.direction _ _ ((hsome a b).1 h)
      cell_injective := fun t t' y y' hy e => by
        obtain ⟨x', hx', hx'cell⟩ := hR (t', y')
        by_cases hzero : ∃ j, y j = 0
        · obtain ⟨j, hj⟩ := hzero
          obtain ⟨w, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
          obtain ⟨hc', only⟩ := card_zero_map_succAbove hy (φ (t, j)).2
          rcases T.cell_injective (φ (t, j)).1 x'.1 _ x'.2 hc'
              ((hface (t, j) w).symm.trans (e.trans hx'cell.symm)) with
            ⟨e₁, e₂⟩ | ⟨j₁, j₂, hm, hj₁, hj₂, hc⟩
          · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback hx' e₁.symm e₂.symm)
            exact Or.inl ⟨h₁.symm, h₂.symm⟩
          · obtain rfl := only j₁ hj₁
            obtain ⟨b, hb⟩ := hrange (t, j) _ hm
            obtain ⟨w', hw'⟩ := stdSimplex.exists_map_succAbove_eq j₂ x'.2 hj₂
            obtain rfl : w = w' := stdSimplex.ext (funext fun l => by
              have := hc l
              rw [← hw'] at this
              exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
                (this.trans (stdSimplex.map_succAbove_apply _ _ l)))
            obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback hx' (congrArg Prod.fst hb).symm
              (hw'.symm.trans (by rw [hb])))
            dsimp only at h₁ h₂
            refine Or.inr ⟨j, b.2, (hsome (t, j) (t', b.2)).2 ?_,
              stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
            · rw [h₁]
              exact hm.trans (congrArg some hb.symm)
            · rw [h₂]
              exact stdSimplex.map_succAbove_apply_self _ _
            · rw [h₂]
              exact (stdSimplex.map_succAbove_apply _ _ l).trans
                (stdSimplex.map_succAbove_apply _ _ l).symm
        push Not at hzero
        refine Or.inl ?_
        induction t using Fin.lastCases with
        | last =>
          obtain ⟨k, hk₁, hk₂⟩ := hlink y hzero x' (by rw [hx'cell, ← e, hcell₁])
          rcases hx' with ⟨o, -, ho⟩ | ⟨k', ht', hk', hk''⟩
          · exact absurd ((himg _).2 ⟨k, hk₁.symm.trans (congrArg Prod.fst ho)⟩) (hnum o)
          · obtain rfl := hold _ _ (hk₁.symm.trans hk')
            exact ⟨ht'.symm, hk₂.symm.trans hk''⟩
        | cast o =>
          rcases T.cell_injective (num o).1 x'.1 y x'.2 hy
              (by rw [hx'cell, ← e, hcell₂]) with ⟨e₁, e₂⟩ | ⟨j, -, -, hj, -⟩
          · rcases hx' with ⟨o', ho', hxo⟩ | ⟨k, -, hk, -⟩
            · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxo
              rw [num.injective (Subtype.ext (e₁.trans h₁))]
              exact ⟨ho'.symm, e₂.trans h₂⟩
            · exact absurd ((himg _).2 ⟨k, (e₁.trans hk).symm⟩) (hnum o)
          · exact absurd hj (hzero j)
      cell_surjective := fun x => by
        obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
        · obtain ⟨i, rfl⟩ := (himg t).1 ht
          exact ⟨Fin.last _, toCentre (point i.castSucc y), by rw [hcell₁, hu]⟩
        · obtain ⟨o, rfl⟩ := hnum' t ht
          exact ⟨o.castSucc, y, by rw [hcell₂]⟩
      mem_boundary := fun t y hy => by
        by_cases hzero : ∃ j, y j = 0
        · obtain ⟨j, hj⟩ := hzero
          obtain ⟨w, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
          obtain ⟨hc', only⟩ := card_zero_map_succAbove hy (φ (t, j)).2
          rw [hface (t, j) w, T.mem_boundary _ _ hc']
          constructor
          · rintro ⟨i, hi, hm⟩
            obtain rfl := only i hi
            exact ⟨j, hj, (hnone (t, j)).2 hm⟩
          · rintro ⟨i, hi, hm⟩
            obtain rfl : i = j := Finset.card_le_one.1 hy _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
            exact ⟨_, stdSimplex.map_succAbove_apply_self _ _, (hnone (t, i)).1 hm⟩
        push Not at hzero
        refine iff_of_false ?_ fun ⟨j, hj, _⟩ => hzero j hj
        induction t using Fin.lastCases with
        | last => rw [hcell₁]; exact hB u huinj y hzero
        | cast o =>
          rw [hcell₂, T.mem_boundary _ _ hy]
          exact fun ⟨j, hj, _⟩ => hzero j hj }
  let new : Fin 5 → Fin T'.card := fun _ => Fin.last _
  let outside : Fin T.card → Fin T'.card := fun t =>
    if h : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ then Fin.last _
    else Fin.castSucc (num.symm ⟨t, h⟩)
  have hout : ∀ o, outside (num o).1 = Fin.castSucc o := fun o => by
    simp only [outside, dif_neg (hnum o)]
    simp
  refine ⟨T', new, outside, ⟨fun p hp y => ?_, fun q hq y => ?_,
    fun p q y y' e => congrArg toCentre e, fun p hp q hq y y' e => ?_, fun p _ y => ?_,
    fun q hq y => ?_, fun t ht => ?_, fun q hq q' hq' _ => ?_, ?_⟩, fun t ht => ?_, fun i => ?_⟩
  · induction p using Fin.lastCases with
    | last => exact absurd hp (by decide)
    | cast i => exact ((congrArg (fun f : C(_, W) => f _) hcell₁).trans (hu i y)).symm
  · obtain rfl : q = 4 := by simpa using hq
    exact congrArg (cell _) (ModelBall.toCentre_point_last y).symm
  · obtain rfl : p = 4 := by simpa using hp
    obtain rfl : q = 4 := by simpa using hq
    simp only [ModelBall.toCentre_point_last] at e
    rw [e]
  · exact ⟨4, by decide, toCentre (point p y), ModelBall.toCentre_point_last _⟩
  · obtain rfl : q = 4 := by simpa using hq
    obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
    exact ⟨_, hin i, z, hz.trans (ModelBall.toCentre_point_last y).symm⟩
  · obtain ⟨o, rfl⟩ := hnum' t ht
    rw [hout]
    exact hcell₂ o
  · simp only [compl_compl, Finset.coe_singleton, mem_singleton_iff] at hq hq'
    rw [hq, hq']
  · refine ⟨fun t ht => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
    · obtain ⟨o, rfl⟩ := hnum' t ht
      rintro ⟨q, -, hq⟩
      rw [hout] at hq
      exact Fin.castSucc_ne_last o hq.symm
    · obtain ⟨o, rfl⟩ := hnum' t ht
      obtain ⟨o', rfl⟩ := hnum' t' ht'
      rw [hout, hout] at e
      rw [Fin.castSucc_injective _ e]
    · induction t using Fin.lastCases with
      | last => exact absurd ⟨4, by simp, rfl⟩ ht
      | cast o => exact ⟨(num o).1, hnum o, hout o⟩
  · obtain ⟨o, rfl⟩ := hnum' t ht
    rw [hout]
    show pos (Fin.castSucc o) = _
    exact Fin.lastCases_castSucc ..
  · show _ = xor (pos (Fin.last _)) _
    rw [show pos (Fin.last _) = σ from Fin.lastCases_last .., hσ _ (hin i), Fin.val_castSucc]

end FieldTheoryResults.Orbifold

end
