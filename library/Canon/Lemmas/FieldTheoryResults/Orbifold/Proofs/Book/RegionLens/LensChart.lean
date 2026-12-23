/-
The chart of a lens in the book.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SeamPoint
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Shift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.StraightLift

/-!
# The chart of a lens

The rounded handlebody goes to the book around a region of the seam: a point inside to the
straight point of its chart at the time of its height, a point of the surface to its triangle
just after the seam or, on the other sheet, to the triangle of the last stage just before it.

## Main results

* `FieldTheoryResults.Orbifold.exists_discPage`: the region in the first and in the last stage.
* `FieldTheoryResults.Orbifold.exists_lensChart`: the chart.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots InSpan after renameTri)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}

/-- The monodromy of the book is injective. -/
theorem injective_bookMonodromy (w : List (Fin (n - 1) × Bool)) :
    Injective fun p : page n => pageMonodromy w ((bookSchedule w).isotopy (1, p)) := fun _ _ e =>
  ((bookSchedule w).isFixedIsotopy_isotopy.bijective 1).1
    (Subtype.ext (turn_injective w _ (congrArg Subtype.val e)))

/-- The monodromy of the book keeps the inside and the boundary. -/
theorem bookMonodromy_mem_innerPage_iff (w : List (Fin (n - 1) × Bool)) (p : page n) :
    pageMonodromy w ((bookSchedule w).isotopy (1, p)) ∈ innerPage n ↔ p ∈ innerPage n := by
  rw [pageMonodromy_mem_innerPage_iff,
    (bookSchedule w).isFixedIsotopy_isotopy.mem_innerPage_iff]

/-- **The region in the first and in the last stage**, on the disc with holes. -/
theorem exists_discPage (hδ : IsRegionPattern g δ) (w : List (Fin (n - 1) × Bool)) (h : a + g ≤ n)
    (ha : 1 ≤ a) (hn : a + g < n) : ∃ ψ₀ ψ₁ : C(closedDisc g, page n),
      Injective ψ₀ ∧ (∀ u, pageMonodromy w ((bookSchedule w).isotopy (1, ψ₁ u)) = ψ₀ u) ∧
      (∀ x q, ψ₀ ⟨δ x q, hδ.mem_closedDisc x q⟩ = (bookSchedule w).tri 0 (regionTri h x) q) ∧
      ∀ x q, ψ₁ ⟨δ x q, hδ.mem_closedDisc x q⟩ = (bookSchedule w).tri (bookFlips w).length
        ((bookLayering w).closing.symm (regionTri h x)) q := by
  have hμ : ∀ i q, pageMonodromy w ((bookSchedule w).isotopy (1,
      (bookSchedule w).tri (bookFlips w).length ((bookLayering w).closing.symm i) q)) =
      (bookSchedule w).tri 0 i q := fun i q => by
    have := (bookLayering w).tri_closing ((bookLayering w).closing.symm i) q
    rwa [Equiv.apply_symm_apply] at this
  obtain ⟨ψ₀, h₀⟩ := exists_discMap hδ (fun x => (bookSchedule w).tri 0 (regionTri h x))
    fun x x' q q' e => (hδ.eq_iff_tri w h ha hn).1 e
  obtain ⟨ψ₁, h₁⟩ := exists_discMap hδ
    (fun x => (bookSchedule w).tri (bookFlips w).length
      ((bookLayering w).closing.symm (regionTri h x)))
    fun x x' q q' e => injective_bookMonodromy w
      (((hμ _ q).trans ((hδ.eq_iff_tri w h ha hn).1 e)).trans (hμ _ q').symm)
  refine ⟨ψ₀, ψ₁, fun u u' e => ?_, fun u => ?_, h₀, h₁⟩
  · obtain ⟨x, q, hu⟩ := hδ.exists_eq u.2
    obtain ⟨x', q', hu'⟩ := hδ.exists_eq u'.2
    rw [show u = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext hu.symm,
      show u' = ⟨δ x' q', hδ.mem_closedDisc x' q'⟩ from Subtype.ext hu'.symm, h₀, h₀] at e
    exact Subtype.ext (hu.symm.trans (((hδ.eq_iff_tri w h ha hn).2 e).trans hu'))
  · obtain ⟨x, q, hu⟩ := hδ.exists_eq u.2
    rw [show u = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext hu.symm, h₀, h₁]
    exact hμ _ q

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {γ : C(M, X)}
  (P : Presentation φ w t d o γ) {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}

/-- Just after the seam a first triangle is at its straight place. -/
theorem bookMap_seam_start {b : ℝ} (hbF : (bookFlips w).length * b ≤ 1 / 2)
    (hb₀ : ∀ s ≤ b, (bookSchedule w).time s = 0) {i : Fin (4 * (n + 1))}
    {q : stdSimplex ℝ (Fin 3)} (hq : (bookSchedule w).tri 0 i q ∈ innerPage n)
    {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) ≤ b) :
    P.bookMap ((bookSchedule w).tri 0 i q, s) = bookChart P.quot (bookWord w)
      (bookSchedule w).time (toSpace (rowPoint i q) s) := by
  rw [bookMap_tri_start P _ hq ⟨Or.inl rfl, Or.inr ?_⟩, hb₀ _ hs,
    show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
  · rfl
  · rw [Nat.cast_zero, zero_add]
    nlinarith [s.2.1, Nat.cast_nonneg (α := ℝ) (bookFlips w).length]

/-- Just before the seam a last triangle is at the straight place of the first one that the
monodromy takes it to, one turn earlier. -/
theorem bookMap_seam_end {b : ℝ} (hbF : (bookFlips w).length * b ≤ 1 / 2)
    (hb₁ : ∀ s, 1 - b ≤ s → (bookSchedule w).time s = (bookWord w).length)
    {i : Fin (4 * (n + 1))} {q : stdSimplex ℝ (Fin 3)}
    (hq : (bookSchedule w).tri 0 i q ∈ innerPage n) {s : Icc (0 : ℝ) 1} (hs : 1 - b ≤ (s : ℝ)) :
    P.bookMap ((bookSchedule w).tri (bookFlips w).length ((bookLayering w).closing.symm i) q, s) =
      bookChart P.quot (bookWord w) (bookSchedule w).time
        (toSpace (rowPoint i q) ((s : ℝ) - 1)) := by
  set i' := (bookLayering w).closing.symm i
  have hin' : (bookSchedule w).tri (bookFlips w).length i' q ∈ innerPage n := by
    refine (bookMonodromy_mem_innerPage_iff w _).1 ?_
    have := (bookLayering w).tri_closing i' q
    rw [show (bookLayering w).closing i' = i from (bookLayering w).closing.apply_symm_apply i]
      at this
    exact mem_of_eq_of_mem this hq
  rw [bookMap_tri_end P i' hin' ⟨Or.inr ?_, Or.inl rfl⟩, hb₁ _ hs, Cell.centres_length,
    show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
  · have hclose := Stages.bookFlips_closing w i'
    rw [show Stages.wordIndex (bookWord w) i' = i from
      (bookLayering w).closing.apply_symm_apply _] at hclose
    refine congrArg (fun z => bookChart P.quot (bookWord w) (bookSchedule w).time
      (toSpace z _)) ?_
    show ∑ l, q l • position _ _ = ∑ l, q l • position (slots n) ((rowTable n i).1 l)
    exact Finset.sum_congr rfl fun l _ => by
      rw [hclose, ← Model.position_rename]
      rfl
  · nlinarith [s.2.2, Nat.cast_nonneg (α := ℝ) (bookFlips w).length]

/-- **The chart of a lens.**  The slots of the region and the two beside it are in different
components, the margin `b` is inside the spans of the first and the last stage. -/
theorem exists_lensChart (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) (ha : 1 ≤ a)
    (hn : a + g < n)
    (hsep : ∀ k k' : Fin n, a ≤ (k : ℕ) + 1 → (k : ℕ) ≤ a + g → a ≤ (k' : ℕ) + 1 →
      (k' : ℕ) ≤ a + g → (Braid.strandPerm w).SameCycle k k' → k = k')
    {b : ℝ} (hb : b ≤ 1 / 4) (hbF : (bookFlips w).length * b ≤ 1 / 2)
    (hb₀ : ∀ s ≤ b, (bookSchedule w).time s = 0)
    (hb₁ : ∀ s, 1 - b ≤ s → (bookSchedule w).time s = (bookWord w).length)
    {κ : ℝ} (hκ : 0 < κ) (hκb : κ * Real.sqrt Canon.HandlebodyProfile.edge < b) :
    ∃ Φ : C(closedRounded g, M), Injective Φ ∧
      (∀ y : closedRounded g, y.1 ∈ openRounded g → Φ y = bookChart P.quot (bookWord w)
        (bookSchedule w).time (toSpace (K y.1) (-(κ * y.1.2.2)))) ∧
      ∀ (x : RegionIndex g) q (z : ℝ) (hz : z ^ 2 = planeProfile g (δ x q)),
        (z ≤ 0 → Φ ⟨((δ x q).1, (δ x q).2, z), hz.le⟩ =
          P.bookMap ((bookSchedule w).tri 0 (regionTri h x) q,
            projIcc 0 1 zero_le_one (-(κ * z)))) ∧
        (0 ≤ z → Φ ⟨((δ x q).1, (δ x q).2, z), hz.le⟩ =
          P.bookMap ((bookSchedule w).tri (bookFlips w).length
            ((bookLayering w).closing.symm (regionTri h x)) q,
            projIcc 0 1 zero_le_one (1 - κ * z))) := by
  classical
  obtain ⟨ψ₀, ψ₁, hinj₀, hμψ, hψ₀, hψ₁⟩ := exists_discPage hδ w h ha hn
  obtain ⟨ℓ, hℓz, hℓfix, hℓK⟩ := exists_straightLift hδ hK ha hn
  have hf := P.isBookMap_bookMap
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  have hxy : ∀ y : closedRounded g, (y.1.1, y.1.2.1) ∈ closedDisc g := fun y =>
    (sq_nonneg y.1.2.2).trans y.2
  have hsmall : ∀ y : closedRounded g, |κ * y.1.2.2| < b := fun y => by
    rw [abs_mul, abs_of_pos hκ]
    refine (mul_le_mul_of_nonneg_left ?_ hκ.le).trans_lt hκb
    exact Real.abs_le_sqrt ((show y.1.2.2 ^ 2 ≤ _ from y.2).trans
      (Canon.HandlebodyProfile.profile_le_edge g _))
  have hseam : ∀ u, P.bookMap (ψ₁ u, 1) = P.bookMap (ψ₀ u, 0) := fun u => by
    show P.quot ((bookSchedule w).isotopy (1, ψ₁ u), 1) =
      P.quot ((bookSchedule w).isotopy (0, ψ₀ u), 0)
    rw [hH.apply_zero, ← hμψ u]
    exact Cell.quot_one P (W := w) (fun _ => rfl) _
  let F₀ : C(closedRounded g, M) := ⟨fun y => P.bookMap (ψ₀ ⟨_, hxy y⟩,
    projIcc 0 1 zero_le_one (-(κ * y.1.2.2))), P.bookMap.continuous.comp
      ((ψ₀.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk
        (continuous_projIcc.comp (by fun_prop)))⟩
  let F₁ : C(closedRounded g, M) := ⟨fun y => P.bookMap (ψ₁ ⟨_, hxy y⟩,
    projIcc 0 1 zero_le_one (1 - κ * y.1.2.2)), P.bookMap.continuous.comp
      ((ψ₁.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk
        (continuous_projIcc.comp (by fun_prop)))⟩
  have hmid : ∀ y : closedRounded g, y.1.2.2 = 0 → F₀ y = F₁ y := fun y hy => by
    simp only [F₀, F₁, ContinuousMap.coe_mk, hy, mul_zero, neg_zero, sub_zero, projIcc_left,
      projIcc_right]
    exact (hseam _).symm
  let Φ₁ : C(closedRounded g, M) := ⟨fun y => if y.1.2.2 ≤ 0 then F₀ y else F₁ y,
    Continuous.if_le F₀.continuous F₁.continuous (by fun_prop) continuous_const hmid⟩
  have hbd : ∀ u : closedDisc g, ψ₀ u ∉ innerPage n → planeProfile g u = 0 := fun u hu => by
    obtain ⟨x, q, e⟩ := hδ.exists_eq u.2
    refine le_antisymm (not_lt.1 fun hpos => hu ?_) u.2
    rw [show u = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext e.symm, hψ₀]
    exact tri_zero_mem_innerPage w ((hK.profile_pos_iff x q).1 (by rw [e]; exact hpos)).2
  have htime : ∀ y : closedRounded g, y.1.2.2 ≤ 0 →
      ((projIcc 0 1 zero_le_one (-(κ * y.1.2.2)) : Icc (0 : ℝ) 1) : ℝ) = -(κ * y.1.2.2) :=
    fun y hy => congrArg Subtype.val (projIcc_of_mem _
      ⟨neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hκ.le hy),
        by linarith [(abs_lt.1 (hsmall y)).1]⟩)
  have htime' : ∀ y : closedRounded g, 0 ≤ y.1.2.2 →
      ((projIcc 0 1 zero_le_one (1 - κ * y.1.2.2) : Icc (0 : ℝ) 1) : ℝ) = 1 - κ * y.1.2.2 :=
    fun y hy => congrArg Subtype.val (projIcc_of_mem _
      ⟨by linarith [(abs_lt.1 (hsmall y)).2], sub_le_self _ (mul_nonneg hκ.le hy)⟩)
  have hinj₁ : Injective Φ₁ := fun y y' e => by
    have build : ∀ u u' : closedDisc g, u = u' → (u : ℝ × ℝ) = (y.1.1, y.1.2.1) →
        (u' : ℝ × ℝ) = (y'.1.1, y'.1.2.1) → y.1.2.2 = y'.1.2.2 → y = y' :=
      fun u u' e e₁ e₂ e₃ => by
        rw [e, e₂, Prod.mk.injEq] at e₁
        exact Subtype.ext (Prod.ext e₁.1.symm (Prod.ext e₁.2.symm e₃))
    set u : closedDisc g := ⟨_, hxy y⟩
    set u' : closedDisc g := ⟨_, hxy y'⟩
    by_cases hin : ψ₀ u ∈ innerPage n
    · have hin₁ : ψ₁ u ∈ innerPage n := (bookMonodromy_mem_innerPage_iff w _).1 (by rwa [hμψ])
      simp only [Φ₁, F₀, F₁, ContinuousMap.coe_mk] at e
      split_ifs at e with hz hz' hz'
      · rcases (hf.eq_iff _ hin _ _ _).1 e with ⟨e₁, e₂⟩ | ⟨e₁, -, -⟩ | ⟨-, e₁, -⟩
        · refine build u u' (hinj₀ e₁) rfl rfl ?_
          have := congrArg Subtype.val e₂
          rw [htime y hz, htime y' hz', neg_inj] at this
          exact mul_left_cancel₀ hκ.ne' this
        · rw [htime y hz] at e₁; linarith [(abs_lt.1 (hsmall y)).1]
        · rw [htime y' hz'] at e₁; linarith [(abs_lt.1 (hsmall y')).1]
      · have hz'' := (not_le.1 hz').le
        rcases (hf.eq_iff _ hin _ _ _).1 e with ⟨-, e₂⟩ | ⟨e₁, -, -⟩ | ⟨-, e₁, -⟩
        · have := congrArg Subtype.val e₂
          rw [htime y hz, htime' y' hz''] at this
          linarith [(abs_lt.1 (hsmall y)).1, (abs_lt.1 (hsmall y')).2]
        · rw [htime y hz] at e₁; linarith [(abs_lt.1 (hsmall y)).1]
        · rw [htime' y' hz''] at e₁
          exact absurd (nonpos_of_mul_nonpos_right (by linarith) hκ) hz'
      · have hz'' := (not_le.1 hz).le
        rcases (hf.eq_iff _ hin₁ _ _ _).1 e with ⟨-, e₂⟩ | ⟨e₁, -, -⟩ | ⟨e₁, -, -⟩
        · have := congrArg Subtype.val e₂
          rw [htime' y hz'', htime y' hz'] at this
          linarith [(abs_lt.1 (hsmall y)).2, (abs_lt.1 (hsmall y')).1]
        · rw [htime' y hz''] at e₁
          exact absurd (nonpos_of_mul_nonpos_right (by linarith) hκ) hz
        · rw [htime' y hz''] at e₁; linarith [(abs_lt.1 (hsmall y)).2]
      · have hz₁ := (not_le.1 hz).le
        have hz₂ := (not_le.1 hz').le
        rcases (hf.eq_iff _ hin₁ _ _ _).1 e with ⟨e₁, e₂⟩ | ⟨e₁, -, -⟩ | ⟨e₁, -, -⟩
        · refine build u u' (hinj₀ ?_) rfl rfl ?_
          · rw [← hμψ u, ← hμψ u', e₁]
          · have := congrArg Subtype.val e₂
            rw [htime' y hz₁, htime' y' hz₂] at this
            exact mul_left_cancel₀ hκ.ne' (by linarith)
        · rw [htime' y hz₁] at e₁
          exact absurd (nonpos_of_mul_nonpos_right (by linarith) hκ) hz
        · rw [htime' y hz₁] at e₁; linarith [(abs_lt.1 (hsmall y)).2]
    · have hbin : ∀ y' : closedRounded g, ψ₀ ⟨_, hxy y'⟩ ∉ innerPage n → y'.1.2.2 = 0 :=
        fun y' h' => pow_eq_zero_iff (n := 2) two_ne_zero |>.1
          (le_antisymm ((show y'.1.2.2 ^ 2 ≤ _ from y'.2).trans (hbd _ h').le) (sq_nonneg _))
      have hy := hbin y hin
      have hout' : ψ₀ u' ∉ innerPage n := fun h' => hin <| by
        simp only [Φ₁, F₀, F₁, ContinuousMap.coe_mk, hy, le_refl, ↓reduceIte] at e
        split_ifs at e
        · exact mem_of_book_eq hf h' e.symm
        · exact mem_of_book_eq hf ((bookMonodromy_mem_innerPage_iff w _).1 (by rwa [hμψ])) e.symm
      have hy' := hbin y' hout'
      refine build u u' (hinj₀ ?_) rfl rfl (hy.trans hy'.symm)
      simp only [Φ₁, F₀, F₁, ContinuousMap.coe_mk, hy, hy', le_refl, ↓reduceIte] at e
      have hg := Model.eqvGen_boundary (w := w) P.quot_eq_iff hH hin _ _ _ e
      refine eq_of_eqvGen_monodromy w (S := {k : Fin n | a ≤ (k : ℕ) + 1 ∧ (k : ℕ) ≤ a + g})
        (fun k hk k' hk' => hsep k k' hk.1 hk.2 hk'.1 hk'.2) ?_ ?_ (hg.mono fun a b hab =>
          ⟨hab.1, (congrArg (pageMonodromy w) (hH.fixed 1 a hab.1)).symm.trans hab.2⟩)
      all_goals
        intro k hk
      · obtain ⟨x, q, hu⟩ := hδ.exists_eq u.2
        rw [show u = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext hu.symm, hψ₀] at hk
        exact slot_mem_of_norm_eq w h hk
      · obtain ⟨x, q, hu⟩ := hδ.exists_eq u'.2
        rw [show u' = ⟨δ x q, hδ.mem_closedDisc x q⟩ from Subtype.ext hu.symm, hψ₀] at hk
        exact slot_mem_of_norm_eq w h hk
  refine ⟨Φ₁.comp ℓ, hinj₁.comp ℓ.injective, fun y hy => ?_, fun x q z hz => ?_⟩
  · have hp : (ℓ y).1 ∈ openRounded g := by
      by_contra hn
      exact hn (by rwa [ℓ.injective ((hℓfix (ℓ y) hn))])
    obtain ⟨x, q, e⟩ := hδ.exists_eq (hxy (ℓ y))
    have hKy := hℓK y x q e
    have hpos : 0 < planeProfile g (δ x q) := by
      rw [e]; exact (sq_nonneg (ℓ y).1.2.2).trans_lt hp
    have hdom := ((hK.profile_pos_iff x q).1 hpos).2
    have hin : (bookSchedule w).tri 0 (regionTri h x) q ∈ innerPage n :=
      tri_zero_mem_innerPage w hdom
    show (if (ℓ y).1.2.2 ≤ 0 then F₀ (ℓ y) else F₁ (ℓ y)) = _
    simp only [F₀, F₁, ContinuousMap.coe_mk]
    rw [show (⟨_, hxy (ℓ y)⟩ : closedDisc g) = ⟨δ x q, hδ.mem_closedDisc x q⟩ from
      Subtype.ext e.symm, hψ₀, hψ₁, hKy, ← hℓz y, regionPoint_eq_rowPoint]
    split_ifs with hz
    · have ht := htime (ℓ y) hz
      rw [bookMap_seam_start P hbF hb₀ hin (by linarith [(abs_lt.1 (hsmall (ℓ y))).1]), ht]
    · have ht := htime' (ℓ y) (not_le.1 hz).le
      rw [bookMap_seam_end P hbF hb₁ hin (by linarith [(abs_lt.1 (hsmall (ℓ y))).2]), ht,
        sub_sub_cancel_left]
  · have hfix : ℓ ⟨((δ x q).1, (δ x q).2, z), hz.le⟩ = ⟨((δ x q).1, (δ x q).2, z), hz.le⟩ :=
      hℓfix _ fun ho => (show z ^ 2 < planeProfile g (δ x q) from ho).ne hz
    refine ⟨fun hz' => ?_, fun hz' => ?_⟩ <;>
      rw [ContinuousMap.comp_apply, ContinuousMap.coe_coe, hfix] <;>
      simp only [Φ₁, F₀, F₁, ContinuousMap.coe_mk]
    · rw [if_pos hz', ← hψ₀]
    · split_ifs with h0
      · obtain rfl : z = 0 := le_antisymm h0 hz'
        simp only [mul_zero, neg_zero, sub_zero, projIcc_left, projIcc_right, ← hψ₁]
        exact (hseam _).symm
      · rw [← hψ₁]

end FieldTheoryResults.Orbifold

end
