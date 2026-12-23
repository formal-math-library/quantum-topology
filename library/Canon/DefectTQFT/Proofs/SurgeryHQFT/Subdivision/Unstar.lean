/-
Four tetrahedra around a vertex give way to one.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.StarMove

/-!
# Taking out a centre

In a glued system without free faces four tetrahedra around a vertex, the last of the five, are
the subdivision of one tetrahedron at its centre.  The system with that one in their place is
oriented, and as its subdivision is the system itself it has the same value.

## Main results

* `DefectTQFT.TetraSystem.IsPattern.exists_unstar`: the system with the one tetrahedron.
* `DefectTQFT.SurgeryHQFT.hasSystemMove_unstar`: the move.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Topology AlgebraicTopology
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT

open TetraSystem
open ModelBall (point toCentre)

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
  {old : Fin 5 → Fin T.card} (hpat : T.IsPattern {4}ᶜ old)

include hpat in
/-- Four tetrahedra around a centre cover a copy of the simplex. -/
theorem IsPattern.exists_centred : ∃ u : C(stdSimplex ℝ (Fin 4), W),
    ∀ (i : Fin 4) z, u (toCentre (point i.castSucc z)) = T.cell (old i.castSucc) z := by
  have hK : CompactSpace (stdSimplex ℝ (Fin 4)) := isCompact_iff_compactSpace.1
    (isCompact_stdSimplex ℝ (Fin 4))
  let q : C((Σ _ : Fin 4, stdSimplex ℝ (Fin 4)), stdSimplex ℝ (Fin 4)) :=
    ⟨fun z => toCentre (point z.1.castSucc z.2), continuous_sigma fun i =>
      toCentre.continuous.comp (ModelBall.continuous_point i.castSucc)⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun y => by
    obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
    exact ⟨⟨i, z⟩, hz⟩) q.continuous
  let F : C((Σ _ : Fin 4, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => T.cell (old z.1.castSucc) z.2,
      continuous_sigma fun i => (T.cell (old i.castSucc)).continuous⟩
  have key : ∀ (i i' : Fin 4) z z',
      toCentre (point i.castSucc z) = toCentre (point i'.castSucc z') →
      T.cell (old i.castSucc) z = T.cell (old i'.castSucc) z' := fun i i' z z' e => by
    have hmem : ∀ i : Fin 4, i.castSucc ∈ ({4} : Finset (Fin 5))ᶜ := by decide
    exact hpat.cell_eq_of_point_eq (hmem i) (hmem i') (ModelBall.toCentre_injective_of_eq_zero
      ⟨i, ModelBall.point_apply_self _ _⟩ ⟨i', ModelBall.point_apply_self _ _⟩ e)
  have hF : FactorsThrough F q := fun z z' e => key z.1 z'.1 z.2 z'.2 e
  obtain ⟨u, hu⟩ : ∃ u : C(stdSimplex ℝ (Fin 4), W), u.comp q = F :=
    ⟨hq.lift F hF, hq.lift_comp F hF⟩
  refine ⟨u, fun i z => ?_⟩
  have h := congrArg (fun f : C((Σ _ : Fin 4, stdSimplex ℝ (Fin 4)), W) => f ⟨i, z⟩) hu
  simp only [ContinuousMap.comp_apply] at h
  exact h

include hpat in
/-- **One tetrahedron in the place of four around a centre.** -/
theorem IsPattern.exists_unstar (hB₀ : B = ∅) (hglue : T.IsGlued) :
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
  have himg : ∀ t, t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ ↔ ∃ i : Fin 4, old i.castSucc = t := by
    intro t
    constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i => exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, hin i, rfl⟩
  let S : Finset (Fin T.card) := Finset.univ.filter fun t => t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ
  let num : Fin S.card ≃ S := S.equivFin.symm
  have hnum : ∀ o, (num o : Fin T.card) ∉ old '' ↑({4} : Finset (Fin 5))ᶜ := fun o =>
    (Finset.mem_filter.1 (num o).2).2
  have hnum' : ∀ t, t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ → ∃ o, (num o : Fin T.card) = t :=
    fun t ht => ⟨num.symm ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩⟩, by simp⟩
  -- the tetrahedra of the new system and the faces they take over
  let cell : Fin (S.card + 1) → C(stdSimplex ℝ (Fin 4), W) :=
    Fin.lastCases u fun o => T.cell (num o)
  have hcell₁ : cell (Fin.last _) = u := Fin.lastCases_last ..
  have hcell₂ : ∀ o, cell o.castSucc = T.cell (num o) := fun o => Fin.lastCases_castSucc ..
  let φ : Fin (S.card + 1) × Fin 4 → Fin T.card × Fin 4 := fun a =>
    Fin.lastCases (old a.2.castSucc, 3) (fun o => ((num o : Fin T.card), a.2)) a.1
  have hφ₁ : ∀ j, φ (Fin.last _, j) = (old j.castSucc, 3) := fun j => Fin.lastCases_last ..
  have hφ₂ : ∀ o j, φ (Fin.castSucc o, j) = ((num o : Fin T.card), j) := fun o j =>
    Fin.lastCases_castSucc ..
  have hφ : Function.Injective φ := by
    rintro ⟨a, j⟩ ⟨b, l⟩ e
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last =>
        rw [hφ₁, hφ₁] at e
        rw [hold j l (Prod.ext_iff.1 e).1]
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
  -- the faces taken over are glued to each other
  have hrange : ∀ a, ∃ b, T.mate (φ a) = some (φ b) := by
    intro a
    obtain ⟨⟨t, j⟩, hm⟩ := T.exists_mate hB₀ (φ a)
    by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
    · obtain ⟨i, rfl⟩ := (himg t).1 ht
      have hfin : ∀ i j : Fin 4, j = 3 ∨ ∃ k : Fin 4, k ≠ i ∧
          j = place i.castSucc k.castSucc ∧ place k.castSucc i.castSucc ≠ 3 := by decide
      rcases hfin i j with rfl | ⟨k, hki, hj, hne⟩
      · exact ⟨(Fin.last _, i), by rw [hm, hφ₁]⟩
      · exfalso
        have hinner := T.mate_symm _ _ hm
        rw [hj, hpat.mate_old _ (hin i) _ (hin k)
          (fun e => hki (Fin.castSucc_injective _ e).symm)] at hinner
        have hval := (Option.some_injective _ hinner).symm
        obtain ⟨b, l⟩ := a
        induction b using Fin.lastCases with
        | last =>
          rw [hφ₁] at hval
          exact hne (Prod.ext_iff.1 hval).2.symm
        | cast o =>
          rw [hφ₂] at hval
          exact hnum o ((himg _).2 ⟨k, ((Prod.ext_iff.1 hval).1).symm⟩)
    · obtain ⟨o, rfl⟩ := hnum' t ht
      exact ⟨(o.castSucc, j), by rw [hm, hφ₂]⟩
  choose mu hmu using hrange
  -- a face is the face taken over
  have hflat : ∀ (j : Fin 4) w,
      toCentre (point j.castSucc (stdSimplex.map (3 : Fin 4).succAbove w)) =
      stdSimplex.map j.succAbove w := fun j w => by
    have h := ModelBall.point_face_comm (p := j.castSucc) (q := Fin.last 4)
      (Fin.castSucc_ne_last j).symm w
    have key : ∀ j : Fin 4, place j.castSucc (Fin.last 4) = 3 ∧
        place (Fin.last 4) j.castSucc = j := by decide
    rw [(key j).1, (key j).2] at h
    rw [h]
    exact ModelBall.toCentre_point_last _
  have hface : ∀ a w, cell a.1 (stdSimplex.map a.2.succAbove w) =
      T.cell (φ a).1 (stdSimplex.map (φ a).2.succAbove w) := by
    rintro ⟨t, j⟩ w
    induction t using Fin.lastCases with
    | last => rw [hφ₁, hcell₁, ← hflat j w, hu]
    | cast o => rw [hφ₂, hcell₂]
  -- points that stand for a point
  let R : Fin (S.card + 1) × stdSimplex ℝ (Fin 4) → Fin T.card × stdSimplex ℝ (Fin 4) → Prop :=
    fun a x => (∃ o, a.1 = Fin.castSucc o ∧ x = ((num o : Fin T.card), a.2)) ∨
      ∃ i : Fin 4, a.1 = Fin.last _ ∧ x.1 = old i.castSucc ∧
        toCentre (point i.castSucc x.2) = a.2
  have hR : ∀ a, ∃ x, R a x ∧ T.cell x.1 x.2 = cell a.1 a.2 := by
    rintro ⟨t, y⟩
    induction t using Fin.lastCases with
    | last =>
      obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
      refine ⟨(old i.castSucc, z), Or.inr ⟨i, rfl, rfl, hz⟩, ?_⟩
      rw [hcell₁, ← hz, hu]
    | cast o => exact ⟨_, Or.inl ⟨o, rfl, rfl⟩, by rw [hcell₂]⟩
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
        rw [← hy, ht, hz, hflat]
    | cast o =>
      rw [hφ₂] at hs hz
      dsimp only at hs hz
      rcases h with ⟨o', ht, e⟩ | ⟨i, -, hsi, -⟩
      · dsimp only at ht e
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        dsimp only at e₁ e₂
        rw [num.injective (Subtype.ext (hs.symm.trans e₁)), ← ht, ← e₂, hz]
      · exact absurd ((himg _).2 ⟨i, hsi.symm.trans hs⟩) (hnum o)
  have hinj : ∀ (t t' : Fin (S.card + 1)) (y y' : stdSimplex ℝ (Fin 4)),
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → cell t y = cell t' y' →
        (t = t' ∧ y = y') ∨ ∃ j j', mu (t, j) = (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
          ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
    intro t t' y y' hy e
    obtain ⟨x', hx', hx'cell⟩ := hR (t', y')
    by_cases hzero : ∃ j, y j = 0
    · obtain ⟨j, hj⟩ := hzero
      obtain ⟨w, hw⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      subst hw
      have hcard : (Finset.univ.filter fun i =>
          stdSimplex.map (φ (t, j)).2.succAbove w i = 0).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        have hw : ∀ l, w l ≠ 0 := fun l hl => Fin.succAbove_ne j l (Finset.card_le_one.1 hy _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (stdSimplex.map_succAbove_apply _ _ l).trans hl⟩) _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
        have only : ∀ a, stdSimplex.map (φ (t, j)).2.succAbove w a = 0 → a = (φ (t, j)).2 :=
          fun a ha => by
            by_contra hne
            obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
            exact hw l ((stdSimplex.map_succAbove_apply _ _ l).symm.trans ha)
        rw [only a (Finset.mem_filter.1 ha).2, only b (Finset.mem_filter.1 hb).2]
      rcases T.cell_injective (φ (t, j)).1 x'.1 _ x'.2 hcard
          ((hface (t, j) w).symm.trans (e.trans hx'cell.symm)) with
        ⟨e₁, e₂⟩ | ⟨j₁, j₂, hm, hj₁, hj₂, hc⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback hx' e₁.symm e₂.symm)
        exact Or.inl ⟨h₁.symm, h₂.symm⟩
      · obtain rfl : j₁ = (φ (t, j)).2 := Finset.card_le_one.1 hcard _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁⟩) _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩)
        obtain ⟨e₁, e₂⟩ :=
          Prod.ext_iff.1 (Option.some_injective _ (hm.symm.trans (hmu (t, j))))
        obtain ⟨w', hw'⟩ := stdSimplex.exists_map_succAbove_eq j₂ x'.2 hj₂
        obtain rfl : w = w' := stdSimplex.ext (funext fun l => by
          have := hc l
          rw [← hw'] at this
          exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
            (this.trans (stdSimplex.map_succAbove_apply _ _ l)))
        dsimp only at e₁ e₂
        rw [e₂] at hw'
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback hx' e₁ hw'.symm)
        dsimp only at h₁ h₂
        refine Or.inr ⟨j, (mu (t, j)).2, Prod.ext h₁.symm rfl,
          stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
        · rw [h₂]
          exact stdSimplex.map_succAbove_apply_self _ _
        · rw [h₂]
          exact (stdSimplex.map_succAbove_apply _ _ l).trans
            (stdSimplex.map_succAbove_apply _ _ l).symm
    push Not at hzero
    refine Or.inl ?_
    induction t using Fin.lastCases with
    | last =>
      obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
      let inv : Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun x =>
        ∃ k : Fin 4, x.1 = old k.castSucc ∧ toCentre (point k.castSucc x.2) = y
      have step : ∀ {a b}, T.Glue a b → inv a → inv b := by
        rintro ⟨a, ya⟩ ⟨b, yb⟩ ⟨ja, jb, w, hm, rfl, rfl⟩ ⟨k, rfl, hk⟩
        dsimp only at hm hk ⊢
        have hfin : ∀ k j : Fin 4, j = 3 ∨ ∃ l : Fin 4, l ≠ k ∧
            j = place k.castSucc l.castSucc := by decide
        rcases hfin k ja with rfl | ⟨l, hlk, rfl⟩
        · refine absurd ?_ (hzero k)
          rw [← hk, hflat]
          exact stdSimplex.map_succAbove_apply_self _ _
        · have hne : l.castSucc ≠ k.castSucc := fun e => hlk (Fin.castSucc_injective _ e)
          rw [hpat.mate_old _ (hin k) _ (hin l) hne.symm] at hm
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some_injective _ hm)
          exact ⟨l, rfl, by rw [← ModelBall.point_face_comm hne w]; exact hk⟩
      have hgen : ∀ a b, Relation.EqvGen T.Glue a b → (inv a ↔ inv b) := by
        intro a b hab
        induction hab with
        | rel a b h => exact ⟨step h, step (T.glue_symm h)⟩
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      have hx : T.cell (old i.castSucc) z = T.cell x'.1 x'.2 := by
        rw [hx'cell, ← e, hcell₁, ← hz, hu]
      obtain ⟨k, hk₁, hk₂⟩ := (hgen _ _ (hglue (old i.castSucc, z) x' hx)).1 ⟨i, rfl, hz⟩
      rcases hx' with ⟨o, -, ho⟩ | ⟨k', ht', hk', hk''⟩
      · exact absurd ((himg _).2 ⟨k, hk₁.symm.trans (congrArg Prod.fst ho)⟩) (hnum o)
      · obtain rfl := hold _ _ (hk₁.symm.trans hk')
        exact ⟨ht'.symm, hk₂.symm.trans hk''⟩
    | cast o =>
      have hcard : (Finset.univ.filter fun i => y i = 0).card ≤ 1 := hy
      rcases T.cell_injective (num o) x'.1 y x'.2 hcard
          (by rw [hx'cell, ← e, hcell₂]) with ⟨e₁, e₂⟩ | ⟨j, -, -, hj, -⟩
      · rcases hx' with ⟨o', ho', hxo⟩ | ⟨k, -, hk, -⟩
        · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxo
          rw [num.injective (Subtype.ext (e₁.trans h₁))]
          exact ⟨ho'.symm, e₂.trans h₂⟩
        · exact absurd ((himg _).2 ⟨k, (e₁.trans hk).symm⟩) (hnum o)
      · exact absurd hj (hzero j)
  let pos : Fin (S.card + 1) → Bool := Fin.lastCases σ fun o => T.positive (num o)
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
    { card := S.card + 1
      cell := cell
      positive := pos
      mate := fun a => some (mu a)
      mate_symm := fun a b h => by
        obtain rfl := Option.some_injective _ h
        exact congrArg some (hφ (Option.some_injective _
          ((hmu (mu a)).symm.trans (T.mate_symm _ _ (hmu a)))))
      mate_ne := fun a h => T.mate_ne (φ a) (by rw [hmu, Option.some_injective _ h])
      cell_face := fun a b h w => by
        obtain rfl := Option.some_injective _ h
        rw [hface, hface]
        exact T.cell_face _ _ (hmu a) w
      direction := fun a b h => by
        obtain rfl := Option.some_injective _ h
        rw [hdir, hdir]
        exact T.direction _ _ (hmu a)
      cell_injective := fun t t' y y' hy e =>
        (hinj t t' y y' hy e).imp_right fun ⟨j, j', hm, h⟩ => ⟨j, j', congrArg some hm, h⟩
      cell_surjective := fun x => by
        obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
        · obtain ⟨i, rfl⟩ := (himg t).1 ht
          exact ⟨Fin.last _, toCentre (point i.castSucc y), by rw [hcell₁, hu]⟩
        · obtain ⟨o, rfl⟩ := hnum' t ht
          exact ⟨o.castSucc, y, by rw [hcell₂]⟩
      mem_boundary := fun t y _ => iff_of_false (fun h => notMem_empty _ (hB₀.subset h))
        fun ⟨j, _, h⟩ => Option.some_ne_none _ h }
  let new : Fin 5 → Fin T'.card := fun _ => Fin.last _
  let outside : Fin T.card → Fin T'.card := fun t =>
    if h : ∃ o, (num o : Fin T.card) = t then Fin.castSucc h.choose else Fin.last _
  have hout : ∀ o, outside (num o) = Fin.castSucc o := fun o => by
    have h : ∃ o', (num o' : Fin T.card) = num o := ⟨o, rfl⟩
    simp only [outside, dif_pos h]
    rw [num.injective (Subtype.ext h.choose_spec)]
  refine ⟨T', new, outside, ⟨?_, ?_, fun p q y y' e => congrArg toCentre e, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro p hp y
    induction p using Fin.lastCases with
    | last => exact absurd hp (by decide)
    | cast i =>
      show _ = cell (Fin.last _) _
      rw [hcell₁, hu]
  · intro q hq y
    obtain rfl : q = 4 := by simpa using hq
    show cell _ y = cell _ _
    rw [ModelBall.toCentre_point_last]
  · intro p hp q hq y y' e
    obtain rfl : p = 4 := by simpa using hp
    obtain rfl : q = 4 := by simpa using hq
    simp only [ModelBall.toCentre_point_last] at e
    rw [e]
  · intro p _ y
    exact ⟨4, by decide, toCentre (point p y), ModelBall.toCentre_point_last _⟩
  · intro q hq y
    obtain rfl : q = 4 := by simpa using hq
    obtain ⟨i, z, hz⟩ := ModelBall.exists_point_toCentre y
    exact ⟨_, hin i, z, hz.trans (ModelBall.toCentre_point_last y).symm⟩
  · intro t ht
    obtain ⟨o, rfl⟩ := hnum' t ht
    rw [hout]
    exact hcell₂ o
  · intro q hq q' hq' _
    simp only [compl_compl, Finset.coe_singleton, mem_singleton_iff] at hq hq'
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
      | cast o => exact ⟨num o, hnum o, hout o⟩
  · intro t ht
    obtain ⟨o, rfl⟩ := hnum' t ht
    rw [hout]
    show pos (Fin.castSucc o) = _
    simp only [pos, Fin.lastCases_castSucc]
  · intro i
    show _ = xor (pos (Fin.last _)) _
    rw [show pos (Fin.last _) = σ from Fin.lastCases_last .., hσ _ (hin i), Fin.val_castSucc]

section Oriented

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A : Set M} {o : Manifold.Orientation (𝓡∂ 3) M} {T T' : TetraSystem M A}
  {old new : Fin 5 → _} {outside : Fin T.card → Fin T'.card}

/-- **The tetrahedron in the place of the four has the orientation.**  The chains differ by the
boundary of the simplex on five vertices sent to the tetrahedron. -/
theorem IsReplacement.isOriented_unstar
    (h : IsReplacement (fun p y => toCentre (point p y)) (T'.cell (new 4)) T T' {4}ᶜ old new
      outside)
    (hpat : T.IsPattern {4}ᶜ old)
    (hpos : ∀ t, t ∉ old '' ↑({4} : Finset (Fin 5))ᶜ → T'.positive (outside t) = T.positive t)
    (hsign : ∀ i : Fin 4, T.positive (old i.castSucc) =
      xor (T'.positive (new 4)) (decide (Even (i : ℕ))))
    (hT : T.IsOriented o) : T'.IsOriented o := by
  classical
  let f : ∀ R : TetraSystem M A, Fin R.card → singularChain M 3 := fun R t =>
    Finsupp.single (SingularSimplex.ofMap (R.cell t)) (if R.positive t then (-1 : ℤ) else 1)
  set r : ℤ := if T'.positive (new 4) then -1 else 1 with hr
  let u : C(stdSimplex ℝ (Fin 5), M) := (T'.cell (new 4)).comp toCentre
  -- the chain of the first system
  have hin : ∀ i : Fin 4, i.castSucc ∈ ({4} : Finset (Fin 5))ᶜ := by decide
  let emb : Fin 4 ↪ Fin T.card := ⟨fun i => old i.castSucc, fun i k e =>
    Fin.castSucc_injective _ (hpat.injOn (hin i) (hin k) e)⟩
  have hmem : ∀ t, t ∈ Finset.univ.map emb ↔ t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ := fun t => by
    constructor
    · intro ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ht
      exact ⟨_, hin i, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i => exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hc : T.chain = (∑ i : Fin 4, f T (old i.castSucc)) +
      ∑ t ∈ (Finset.univ.map emb)ᶜ, f T t := by
    refine (Finset.sum_add_sum_compl (Finset.univ.map emb) (f T)).symm.trans ?_
    rw [Finset.sum_map]
    rfl
  have hsing : ∀ q, q ∈ new '' ↑({4} : Finset (Fin 5))ᶜᶜ ↔ q = new 4 := fun q => by
    simp [eq_comm]
  have hc' : T'.chain = f T' (new 4) + ∑ t ∈ (Finset.univ.map emb)ᶜ, f T t := by
    refine (Finset.sum_add_sum_compl ({new 4} : Finset (Fin T'.card)) (f T')).symm.trans ?_
    rw [Finset.sum_singleton]
    refine congrArg (f T' (new 4) + ·) (Finset.sum_bij (fun t _ => outside t) (fun t ht => ?_)
      (fun t ht t' ht' e => ?_) (fun q hq => ?_) fun t ht => ?_).symm
    · rw [Finset.mem_compl, hmem] at ht
      simpa using fun e => h.bijOn_outside.mapsTo ht ((hsing _).2 e)
    · rw [Finset.mem_compl, hmem] at ht ht'
      exact h.bijOn_outside.injOn ht ht' e
    · obtain ⟨t, ht, rfl⟩ := h.bijOn_outside.surjOn
        (fun hmem' => Finset.notMem_singleton.1 (Finset.mem_compl.1 hq) ((hsing q).1 hmem'))
      exact ⟨t, Finset.mem_compl.2 fun h' => ht ((hmem t).1 h'), rfl⟩
    · rw [Finset.mem_compl, hmem] at ht
      simp only [f, h.cell_outside t ht, hpos t ht]
  have hb : singularChainBoundary M 4 (Finsupp.single (SingularSimplex.ofMap u) r) =
      f T' (new 4) - ∑ i : Fin 4, f T (old i.castSucc) := by
    rw [singularChainBoundary_single_eq_sum_single, Fin.sum_univ_castSucc, sub_eq_neg_add,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [SingularSimplex.δ_ofMap, ← Finsupp.single_neg]
      refine congrArg₂ Finsupp.single (congrArg SingularSimplex.ofMap
        (ContinuousMap.ext fun y => (h.cell_old _ (hin i) y).symm)) ?_
      rw [hr, hsign i]
      cases T'.positive (new 4) <;> fin_cases i <;> rfl
    · rw [SingularSimplex.δ_ofMap]
      refine congrArg₂ Finsupp.single (congrArg SingularSimplex.ofMap
        (ContinuousMap.ext fun y => congrArg (T'.cell (new 4))
          (ModelBall.toCentre_point_last y))) ?_
      rw [hr]
      norm_num
  have e : T'.chain = T.chain + singularChainBoundary M 4
      (Finsupp.single (SingularSimplex.ofMap u) r) := by
    rw [hb, hc, hc']
    abel
  show Manifold.IsFundamentalCycle o T'.chain
  rw [e]
  exact hT.add_singularChainBoundary _ rfl

end Oriented

end TetraSystem

namespace SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

omit [IsAlgClosed k] [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory] in
/-- Systems with the same tetrahedra and signs, counted in two orders, have the same values. -/
theorem IsSystemValue.of_isReindex {obj : DecoratedSurface (γ.component 1).FullSubcategory →
      ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
      DecoratedCobordism S T → (obj S ⟶ obj T)}
    {n : ℤ} {ρ : PathDegree V.carrier G}
    {T₁ T₂ : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {σ : Fin T₁.card ≃ Fin T₂.card} (hre : IsReindex T₁ T₂ σ) (hor : T₂.IsOriented V.orientation)
    (hglue : T₂.IsGlued) (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {g : obj S ⟶ obj S'}
    (h : IsSystemValue c N hN map n ρ T₁ g) : IsSystemValue c N hN map n ρ T₂ g := by
  classical
  obtain ⟨-, hglue₁, hv, f, hf, hg⟩ := h
  have hdeg : ∀ t a b, ρ.deg (T₂.edge (σ t) a b) = ρ.deg (T₁.edge t a b) := fun t a b =>
    ρ.deg_eq_of_apply_eq _ _ fun s => by rw [edge_apply, edge_apply, (hre t).1]
  have ho : ∀ a, ((ρ.labelling T₂).data c N hN).obj (σ a.1, a.2) =
      ((ρ.labelling T₁).data c N hN).obj a := fun a =>
    faceColour_congr c ((ρ.labelling T₂).trans _) ((ρ.labelling T₁).trans _)
      (fun x y _ => hdeg a.1 x y) a.2
  have hc : ∀ t, Arrow.mk (((ρ.labelling T₂).data c N hN).coupon (σ t)) =
      Arrow.mk (((ρ.labelling T₁).data c N hN).coupon t) := fun t =>
    tetraCoupon_congr c N hN ((ρ.labelling T₂).trans _) ((ρ.labelling T₁).trans _) (hre t).2
      fun x y _ => hdeg t x y
  refine ⟨hor, hglue, ⟨fun a ha => ?_, hre.marksMatch ho hv.marksMatch⟩, f,
    hre.isGraphMap ho hc hf, ?_⟩
  · obtain ⟨b, hb⟩ := T₂.exists_mate hclosed a
    rw [hb] at ha
    exact absurd ha (Option.some_ne_none b)
  have hcentre : ∀ t a b, T₂.edgeCentre (σ t) a b = T₁.edgeCentre t a b := fun t a b => by
    rw [edgeCentre, edgeCentre, (hre t).1]
  have hset : T₂.edgeCentres = T₁.edgeCentres := by
    ext p
    rw [T₂.mem_edgeCentres, T₁.mem_edgeCentres]
    constructor
    · rintro ⟨t, a, b, hab, rfl⟩
      obtain ⟨t, rfl⟩ := σ.surjective t
      exact ⟨t, a, b, hab, (hcentre t a b).symm⟩
    · rintro ⟨t, a, b, hab, rfl⟩
      exact ⟨σ t, a, b, hab, hcentre t a b⟩
  rw [hg]
  refine congrArg (fun r : k => r⁻¹ • f) ?_
  simp only [PathDegree.classProduct, hset]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨t, a, b, hab, rfl⟩ := T₁.mem_edgeCentres.1 hp
  rw [ρ.centreValue_eq _ hglue₁ hab, ← hcentre, ρ.centreValue_eq _ hglue hab, hdeg]

/-- **Four tetrahedra around a centre give way to one, with the same value.** -/
theorem hasSystemMove_unstar (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    (n : ℤ) (ρ : PathDegree V.carrier G) :
    HasSystemMove (S := S) (S' := S') c N hN Z.map n ρ ({4}ᶜ : Finset (Fin 5)) := by
  classical
  intro T old g hpat hval
  obtain ⟨T', new, outside, hrep, hpos, hsign⟩ := hpat.exists_unstar hclosed hval.2.1
  have hglue' : T'.IsGlued := hrep.isGlued hpat hval.2.1
  have hor' : T'.IsOriented V.orientation := hrep.isOriented_unstar hpat hpos hsign hval.1
  -- a map of the new system
  have hmark : ((ρ.labelling T').data c N hN).MarksMatch := by
    refine ⟨fun a ha => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨b, hb⟩ := T'.exists_mate hclosed a
      rw [hb] at ha
      exact absurd ha (Option.some_ne_none b)
    · obtain ⟨a, ha, -⟩ := hval.2.2.1.marksMatch.bottom p hp
      obtain ⟨b, hb⟩ := T.exists_mate hclosed a
      rw [hb] at ha
      exact absurd ha (Option.some_ne_none b)
    · obtain ⟨a, ha, -⟩ := hval.2.2.1.marksMatch.top p hp
      obtain ⟨b, hb⟩ := T.exists_mate hclosed a
      rw [hb] at ha
      exact absurd ha (Option.some_ne_none b)
  have hfree : ∀ a, T'.mate a ≠ none := fun a ha => by
    obtain ⟨b, hb⟩ := T'.exists_mate hclosed a
    rw [hb] at ha
    exact Option.some_ne_none b ha
  have hB : Homeomorph.refl V.carrier '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V.carrier := by simp
  obtain ⟨f, hf⟩ := TetraSystem.DualData.exists_isGraphMap
    (d := (ρ.labelling T').data c N hN) (map := Z.map) (n := n) (hB := hB)
    (IsSmoothingTrack.refl S) (IsSmoothingTrack.refl S') (fun _ => rfl) (fun _ => rfl)
    (hor'.map_of_homotopy _ hB (ContinuousMap.Homotopy.refl (ContinuousMap.id V.carrier))
      fun _ x hx => hx)
    (fun a ha => absurd ha (hfree a))
    ⟨fun a ha => absurd ha (hfree a), fun p hp => by
        obtain ⟨a, ha, -⟩ := hmark.bottom p hp
        exact absurd ha (hfree a), fun p hp => by
        obtain ⟨a, ha, -⟩ := hmark.top p hp
        exact absurd ha (hfree a)⟩
  obtain ⟨T₂, new₂, outside₂, hrep₂, hps, hpo, hval₂⟩ :=
    exists_starMove Z hD₀ hdim hpillow hball new
      (show IsSystemValue c N hN Z.map n ρ T'
          ((ρ.classProduct T' (colourDim (k := k) c))⁻¹ • f) from
        ⟨hor', hglue', ⟨fun a ha => absurd ha (hfree a), hmark⟩, f, hf, rfl⟩)
  -- the subdivision is the first system
  have hsame : ∀ t, ∃ s, T₂.cell s = T.cell t ∧ T₂.positive s = T.positive t := by
    intro t
    by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
    · obtain ⟨p, hp, rfl⟩ := ht
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i =>
        refine ⟨new₂ i.castSucc, ContinuousMap.ext fun y => ?_, (hps i).trans (hsign i).symm⟩
        rw [hrep₂.cell_new _ (by simpa using Fin.castSucc_ne_last i),
          hrep.cell_old _ hp]
    · have hne : outside t ≠ new 4 := fun e => hrep.bijOn_outside.mapsTo ht ⟨4, by simp, e.symm⟩
      refine ⟨outside₂ (outside t), ?_, (hpo _ hne).trans (hpos t ht)⟩
      rw [hrep₂.cell_outside _ (by simpa using hne), hrep.cell_outside t ht]
  choose σ hσ using hsame
  have hinj : Function.Injective σ := fun t t' e => by
    have hc : (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 := by
      rw [Finset.filter_false_of_mem fun i _ => ?_]
      · simp
      · show (1 : ℝ) / 4 ≠ 0
        norm_num
    rcases T.cell_injective t t' centre centre hc (by rw [← (hσ t).1, ← (hσ t').1, e]) with
      he | ⟨j, -, -, hj, -⟩
    · exact he.1
    · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)
  have hsurj : Function.Surjective σ := fun s => by
    have hc : (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 := by
      rw [Finset.filter_false_of_mem fun i _ => ?_]
      · simp
      · show (1 : ℝ) / 4 ≠ 0
        norm_num
    obtain ⟨t, y, hy⟩ := T.cell_surjective (T₂.cell s centre)
    refine ⟨t, ?_⟩
    rcases T₂.cell_injective s (σ t) centre y hc (by rw [(hσ t).1]; exact hy.symm) with
      he | ⟨j, -, -, hj, -⟩
    · exact he.1.symm
    · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)
  let e : Fin T.card ≃ Fin T₂.card := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  have hre : IsReindex T₂ T e.symm := IsReindex.symm hσ
  have := (IsSystemValue.of_isReindex hre hval.1 hval.2.1 hclosed hval₂)
  obtain ⟨-, -, -, f₁, hf₁, hg₁⟩ := this
  obtain ⟨-, -, -, f₀, hf₀, hg₀⟩ := id hval
  rw [hf₁.eq Z.isGraphTQFT.1 hf₀, ← hg₀] at hg₁
  exact ⟨T', new, outside, hrep.exchange, hor', hglue', ⟨fun a ha => absurd ha (hfree a), hmark⟩,
    f, hf, hg₁.symm⟩

end SurgeryHQFT

end DefectTQFT

end
