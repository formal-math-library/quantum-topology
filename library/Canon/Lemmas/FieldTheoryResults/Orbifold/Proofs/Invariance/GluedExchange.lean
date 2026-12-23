/-
Weightings and vertices along an exchange in a glued system.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedBall

/-!
# Weights along an exchange of systems

In a side of five facets the classes of edges are met through their places, so the sums of a
system on a class are those of the other tetrahedra and those of the places of the class.
Balanced exponents turn a weighting of one system into one of the exchanged system.

## Main definitions

* `FieldTheoryResults.Orbifold.plainDegree W`: every path has the degree `1`.
* `FieldTheoryResults.Orbifold.IsPlainSide c F inner T R cells`: a side of five facets without degrees.

## Main results

* `FieldTheoryResults.Orbifold.IsPlainSide.sideShare_eq`: an inner edge of a side of a weighted system.
* `FieldTheoryResults.Orbifold.isCentreWeighting_exchange`: balanced exponents keep weightings.
* `FieldTheoryResults.Orbifold.vertexPoints_exchange`: moves of two or three tetrahedra keep the vertices.
* `FieldTheoryResults.Orbifold.exists_sideShare_eq`: exponents on a side with given totals.
-/

open Function Set Finset
open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.ModelBall (point)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- Every path has the degree `1`. -/
def plainDegree (W : Type) [TopologicalSpace W] : SurgeryHQFT.PathDegree W PUnit.{1} where
  deg _ := PUnit.unit
  deg_congr _ := rfl
  deg_trans _ _ := rfl

/-- A pair of five places leaves one of them out. -/
theorem exists_avoid (e : Fin 5 × Fin 5) : ∃ p, e.1 ≠ p ∧ e.2 ≠ p := by
  revert e
  decide

/-! ### Balanced exponents -/

section Balanced

variable {P : Finset (Fin 5)} {m : Fin 5 → Fin 4 → Fin 4 → ℕ}

/-- Balanced exponents are balanced for the opposite pattern. -/
theorem IsBalanced.compl (h : IsBalanced P m) : IsBalanced Pᶜ m := fun x y hxy => by
  rw [compl_compl]
  exact (h x y hxy).symm

/-- Two patterns with two and with at least two places have one inner edge at most. -/
theorem innerWeight_eq_zero_of_subset {x y : Fin 5} (h : P ⊆ {x, y}) :
    innerWeight Pᶜ x y = 0 := by
  refine if_neg fun h' => ?_
  have := (Finset.card_le_card (Finset.union_subset h h')).trans Finset.card_le_two
  simp at this

/-- **Exponents on a side with given totals**: any totals that vanish at the edges that avoid no
place of the side. -/
theorem exists_sideShare_eq (R : Finset (Fin 5)) (N : Fin 5 → Fin 5 → ℕ)
    (hN : ∀ x y, x < y → R ⊆ {x, y} → N x y = 0) :
    ∃ m : Fin 5 → Fin 4 → Fin 4 → ℕ, ∀ x y, x < y → sideShare m R x y = N x y := by
  classical
  have hex : ∀ x y : Fin 5, ∃ p, ¬R ⊆ {x, y} → p ∈ R ∧ x ≠ p ∧ y ≠ p := fun x y => by
    by_cases h : R ⊆ {x, y}
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨p, hp, hn⟩ := Finset.not_subset.1 h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨p, fun _ => ⟨hp, Ne.symm hn.1, Ne.symm hn.2⟩⟩
  choose owner howner using hex
  refine ⟨fun p a b => if owner (p.succAbove a) (p.succAbove b) = p then
    N (p.succAbove a) (p.succAbove b) else 0, fun x y hxy => ?_⟩
  by_cases hR : R ⊆ {x, y}
  · rw [sideShare_eq_zero _ hR, hN x y hxy hR]
  obtain ⟨hp, hxp, hyp⟩ := howner x y hR
  have hcell : ∀ p, x ≠ p → y ≠ p → ∀ e : Fin 4 → Fin 4 → ℕ,
      cellShare e p x y = e (place p x) (place p y) := by
    intro p hx hy e
    rw [cellShare, Finset.sum_eq_single (place p x, place p y) (fun c _ hne => if_neg fun h => ?_)
      fun h => absurd (Finset.mem_univ _) h]
    · rw [if_pos ⟨place_lt_place hx hy hxy, succAbove_place hx, succAbove_place hy⟩]
    · exact hne (Prod.ext (by rw [← h.2.1, place_succAbove]) (by rw [← h.2.2, place_succAbove]))
  rw [sideShare, Finset.sum_eq_single_of_mem _ hp fun p _ hne => ?_]
  · rw [hcell _ hxp hyp]
    simp [succAbove_place hxp, succAbove_place hyp]
  · by_cases h : p = x ∨ p = y
    · exact cellShare_eq_zero _ h
    · simp only [not_or] at h
      rw [hcell p (Ne.symm h.1) (Ne.symm h.2)]
      simp [succAbove_place (Ne.symm h.1), succAbove_place (Ne.symm h.2), Ne.symm hne]

end Balanced

/-! ### Sides in systems -/

section Side

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type}

/-- A side of five facets in a system, without degrees. -/
abbrev IsPlainSide (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W) (inner : Set Z)
    (T : TetraSystem W B) (R : Finset (Fin 5)) (cells : Fin 5 → Fin T.card) : Prop :=
  IsSide (plainDegree W) c F inner (fun _ _ => PUnit.unit) T R cells

variable (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W)

/-- The middle of an edge between two of the five places. -/
def edgePoint (e : Fin 5 × Fin 5) : W :=
  F (c (exists_avoid e).choose
    (edgeMiddle (place (exists_avoid e).choose e.1) (place (exists_avoid e).choose e.2)))

variable {c F}

omit [TopologicalSpace W] in
theorem edgePoint_eq (hc : ∀ p q y y', point p y = point q y' → c p y = c q y')
    {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p) :
    edgePoint c F (a, b) = F (c p (edgeMiddle (place p a) (place p b))) := by
  obtain ⟨h₁, h₂⟩ := (exists_avoid (a, b)).choose_spec
  refine congrArg F (hc _ _ _ _ ?_)
  rw [ModelBall.point_edgeMiddle h₁ h₂, ModelBall.point_edgeMiddle ha hb]

open Classical in
/-- The totals of a side at a point. -/
def sidePointShare (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W)
    (m : Fin 5 → Fin 4 → Fin 4 → ℕ) (R : Finset (Fin 5)) (x : W) : ℕ :=
  ∑ e : Fin 5 × Fin 5, if e.1 < e.2 ∧ edgePoint c F e = x then sideShare m R e.1 e.2 else 0

omit [TopologicalSpace W] in
theorem sidePointShare_congr {m m' : Fin 5 → Fin 4 → Fin 4 → ℕ} {R : Finset (Fin 5)}
    (h : ∀ a b, a < b → sideShare m R a b = sideShare m' R a b) (x : W) :
    sidePointShare c F m R x = sidePointShare c F m' R x :=
  Finset.sum_congr rfl fun e _ => by
    split_ifs with he
    · exact h _ _ he.1
    · rfl

variable {inner : Set Z} {T : TetraSystem W B} {R : Finset (Fin 5)} {cells : Fin 5 → Fin T.card}
  (h : IsPlainSide c F inner T R cells)

include h in
/-- The share of a tetrahedron of a side is that of its places. -/
theorem IsPlainSide.centreShareAt_eq {p : Fin 5} (hp : p ∈ R) (e : Fin 4 → Fin 4 → ℕ) (x : W) :
    centreShareAt T e (cells p) x = ∑ ab : Fin 5 × Fin 5,
      open Classical in
      if ab.1 < ab.2 ∧ edgePoint c F ab = x then cellShare e p ab.1 ab.2 else 0 := by
  classical
  have hsum : ∀ ab : Fin 5 × Fin 5,
      (if ab.1 < ab.2 ∧ edgePoint c F ab = x then cellShare e p ab.1 ab.2 else 0) =
        ∑ i : Fin 4 × Fin 4, if ab = (p.succAbove i.1, p.succAbove i.2) then
          (if i.1 < i.2 ∧ T.edgeCentre (cells p) i.1 i.2 = x then e i.1 i.2 else 0) else 0 := by
    rintro ⟨a, b⟩
    simp only [cellShare, Prod.mk.injEq]
    split_ifs with hab <;> first
      | refine Finset.sum_congr rfl fun i _ => ?_
      | refine (Finset.sum_eq_zero fun i _ => ?_).symm
    · by_cases hi : a = p.succAbove i.1 ∧ b = p.succAbove i.2
      · obtain ⟨rfl, rfl⟩ := hi
        have key : edgePoint c F (p.succAbove i.1, p.succAbove i.2) =
            T.edgeCentre (cells p) i.1 i.2 := by
          rw [edgePoint_eq h.coord_eq (Fin.succAbove_ne p _) (Fin.succAbove_ne p _),
            place_succAbove, place_succAbove, edgeCentre, h.cell_eq p hp]
        have h₁ : i.1 < i.2 := (Fin.strictMono_succAbove p).lt_iff_lt.1 hab.1
        simp [h₁, key ▸ hab.2]
      · rw [if_neg hi, if_neg fun h' => hi ⟨h'.2.1.symm, h'.2.2.symm⟩]
    · by_cases hi : a = p.succAbove i.1 ∧ b = p.succAbove i.2
      · obtain ⟨rfl, rfl⟩ := hi
        rw [if_pos ⟨rfl, rfl⟩, if_neg]
        rintro ⟨h₁, h₂⟩
        refine hab ⟨Fin.strictMono_succAbove p h₁, ?_⟩
        rw [edgePoint_eq h.coord_eq (Fin.succAbove_ne p _) (Fin.succAbove_ne p _),
          place_succAbove, place_succAbove, ← h.cell_eq p hp]
        exact h₂
      · rw [if_neg hi]
  rw [Finset.sum_congr rfl fun ab _ => hsum ab, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

include h in
open Classical in
/-- **The sums on a class are those of the other tetrahedra and of the places.** -/
theorem IsPlainSide.centreShare_eq (hinj : InjOn cells R) (w : Fin T.card → Fin 4 → Fin 4 → ℕ)
    (x : W) :
    centreShare T w x = (∑ t ∈ Finset.univ.filter (fun t => t ∉ cells '' ↑R),
      centreShareAt T (w t) t x) + sidePointShare c F (fun p => w (cells p)) R x := by
  have hside : sidePointShare c F (fun p => w (cells p)) R x =
      ∑ t ∈ R.image cells, centreShareAt T (w t) t x := by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl fun p hp => h.centreShareAt_eq hp _ x,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => ?_
    split_ifs <;> simp [sideShare]
  rw [hside, centreShare, ← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Set.mem_image, Finset.mem_coe, true_and, true_iff]
    exact (Classical.em _).symm
  · refine Finset.disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht'
    exact (Finset.mem_filter.1 ht).2 ⟨p, hp, rfl⟩

include h in
/-- **The sum on an inner edge of a side** is that of its places. -/
theorem IsPlainSide.centreShare_inner (hinj : InjOn cells R)
    (w : Fin T.card → Fin 4 → Fin 4 → ℕ) {p a b : Fin 5} (hp : p ∈ R) (ha : a ≠ p) (hb : b ≠ p)
    (hab : a < b) (hsub : Rᶜ ⊆ {a, b}) :
    centreShare T w (T.edgeCentre (cells p) (place p a) (place p b)) =
      sideShare (fun q => w (cells q)) R a b := by
  classical
  set x := T.edgeCentre (cells p) (place p a) (place p b) with hx
  obtain ⟨z, hz, hzx⟩ := (h.inner_centre hp ha hb hab.ne).2 hsub
  rw [h.centreShare_eq hinj, Finset.sum_eq_zero fun t ht => ?_, zero_add, sidePointShare,
    Finset.sum_eq_single (a, b) (fun e _ hne => ?_) fun h' => absurd (Finset.mem_univ _) h']
  · refine if_pos ⟨hab, ?_⟩
    rw [edgePoint_eq h.coord_eq ha hb, hx, edgeCentre, h.cell_eq p hp]
  · refine ite_eq_right_iff.2 fun he => ?_
    by_cases hR : R ⊆ {e.1, e.2}
    · exact sideShare_eq_zero _ hR
    obtain ⟨q, hq, hqn⟩ := Finset.not_subset.1 hR
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqn
    refine absurd ?_ hne
    have hF : F (c q (edgeMiddle (place q e.1) (place q e.2))) = x := by
      rw [← edgePoint_eq (F := F) h.coord_eq (Ne.symm hqn.1) (Ne.symm hqn.2)]
      exact he.2
    have e₁ := h.injective_inner _ _ hz (hzx.trans hF.symm)
    have e₂ := h.injective_inner _ _ hz (hzx.trans (by rw [edgeCentre, h.cell_eq p hp]))
    have e₃ := h.point_eq q hq p hp _ _ (e₁.symm.trans e₂)
    rw [ModelBall.point_edgeMiddle (Ne.symm hqn.1) (Ne.symm hqn.2),
      ModelBall.point_edgeMiddle ha hb] at e₃
    obtain ⟨r₁, r₂⟩ := edgeMiddle_injective he.1 hab e₃
    exact Prod.ext r₁ r₂
  · refine Finset.sum_eq_zero fun i _ => if_neg fun hi => ?_
    exact h.off_inner z hz t (Finset.mem_filter.1 ht).2 _ (hi.2.trans hzx.symm)

include h in
/-- **An inner edge of a side of a weighted system has the total `2`.** -/
theorem IsPlainSide.sideShare_eq (hinj : InjOn cells R) (hB : ∀ z ∈ inner, F z ∉ B)
    {w : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w) {a b : Fin 5} (hab : a < b)
    (hsub : Rᶜ ⊆ {a, b}) : sideShare (fun q => w (cells q)) R a b = 2 := by
  classical
  obtain ⟨p, hp, ha, hb⟩ : ∃ p ∈ R, a ≠ p ∧ b ≠ p := by
    obtain ⟨p, ha, hb⟩ := exists_avoid (a, b)
    refine ⟨p, by_contra fun hp => ?_, ha, hb⟩
    rcases Finset.mem_insert.1 (hsub (Finset.mem_compl.2 hp)) with e | e
    · exact ha e.symm
    · exact hb (Finset.mem_singleton.1 e).symm
  obtain ⟨z, hz, hzx⟩ := (h.inner_centre hp ha hb hab.ne).2 hsub
  rw [← h.centreShare_inner hinj w hp ha hb hab hsub,
    hw _ (T.mem_edgeCentres.2 ⟨_, _, _, place_lt_place ha hb hab, rfl⟩), pointWeight,
    if_neg (hzx ▸ hB z hz)]

end Side

/-! ### Exchanges -/

section Exchange

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type}
  {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W} {inner : Set Z} {T T' : TetraSystem W B}
  {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
  {outside : Fin T.card → Fin T'.card}

/-- **Balanced exponents keep weightings** along an exchange. -/
theorem isCentreWeighting_exchange (hrep : IsReplacement c F T T' P old new outside)
    (h : IsPlainSide c F inner T P old) (h' : IsPlainSide c F inner T' Pᶜ new)
    (hold : InjOn old P) (hB : ∀ z ∈ inner, F z ∉ B) {m : Fin 5 → Fin 4 → Fin 4 → ℕ}
    (hm : IsBalanced P m) {w : Fin T.card → Fin 4 → Fin 4 → ℕ}
    {w' : Fin T'.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w)
    (hwo : ∀ p ∈ P, w (old p) = m p) (hwn : ∀ q ∉ P, w' (new q) = m q)
    (hwout : ∀ t, t ∉ old '' ↑P → w' (outside t) = w t) : IsCentreWeighting T' w' := by
  classical
  have hnew : InjOn new ↑Pᶜ := hrep.injOn_new
  have hcongr : ∀ {R : Finset (Fin 5)} {u : Fin 5 → Fin 4 → Fin 4 → ℕ},
      (∀ q ∈ R, u q = m q) → ∀ a b, sideShare u R a b = sideShare m R a b :=
    fun hu a b => Finset.sum_congr rfl fun q hq => by rw [hu q hq]
  intro x hx
  obtain ⟨t, i, j, hij, rfl⟩ := T'.mem_edgeCentres.1 hx
  set x := T'.edgeCentre t i j with hxdef
  by_cases hin : x ∈ F '' inner
  · -- a new inner edge
    obtain ⟨z, hz, hzx⟩ := hin
    obtain ⟨q, hq, rfl⟩ : t ∈ new '' ↑Pᶜ :=
      by_contra fun ht => h'.off_inner z hz t ht _ hzx.symm
    obtain ⟨a, ha, rfl⟩ : ∃ a, a ≠ q ∧ place q a = i :=
      ⟨_, Fin.succAbove_ne q i, place_succAbove q i⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, b ≠ q ∧ place q b = j :=
      ⟨_, Fin.succAbove_ne q j, place_succAbove q j⟩
    have hab : a < b := by
      have := Fin.strictMono_succAbove q hij
      rwa [succAbove_place ha, succAbove_place hb] at this
    have hsub : P ⊆ {a, b} := by
      have := (h'.inner_centre hq ha hb hab.ne).1 ⟨z, hz, hzx⟩
      rwa [compl_compl] at this
    rw [hxdef, h'.centreShare_inner hnew w' hq ha hb hab (by rwa [compl_compl]),
      hcongr fun q hq => hwn q (Finset.mem_compl.1 hq)]
    have hb' := hm a b hab
    rw [innerWeight_eq_zero_of_subset hsub, sideShare_eq_zero m hsub, innerWeight,
      if_pos hsub] at hb'
    rw [← hxdef, pointWeight, if_neg (hzx ▸ hB z hz)]
    omega
  -- an edge off the inner part
  have hxT : x ∈ T.edgeCentres := by
    by_cases ht : t ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := ht
      obtain ⟨a, ha, rfl⟩ : ∃ a, a ≠ q ∧ place q a = i :=
        ⟨_, Fin.succAbove_ne q i, place_succAbove q i⟩
      obtain ⟨b, hb, rfl⟩ : ∃ b, b ≠ q ∧ place q b = j :=
        ⟨_, Fin.succAbove_ne q j, place_succAbove q j⟩
      have hab : a < b := by
        have := Fin.strictMono_succAbove q hij
        rwa [succAbove_place ha, succAbove_place hb] at this
      obtain ⟨p, hp, hpn⟩ := Finset.not_subset.1 fun hs : P ⊆ {a, b} =>
        hin ((h'.inner_centre hq ha hb hab.ne).2 (by rwa [compl_compl]))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
      refine T.mem_edgeCentres.2 ⟨old p, place p a, place p b,
        place_lt_place (Ne.symm hpn.1) (Ne.symm hpn.2) hab, ?_⟩
      rw [hxdef, edgeCentre, edgeCentre]
      refine (hrep.cell_new_eq_old hp (Finset.mem_compl.1 hq) ?_).symm
      rw [ModelBall.point_edgeMiddle ha hb,
        ModelBall.point_edgeMiddle (Ne.symm hpn.1) (Ne.symm hpn.2)]
    · obtain ⟨t₀, ht₀, rfl⟩ := hrep.bijOn_outside.surjOn ht
      exact T.mem_edgeCentres.2 ⟨t₀, i, j, hij, by
        rw [hxdef, edgeCentre, edgeCentre, hrep.cell_outside t₀ ht₀]⟩
  rw [← hw x hxT, h'.centreShare_eq hnew, h.centreShare_eq hold]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun e _ => ?_)
  · refine (Finset.sum_bij (fun t _ => outside t) (fun t ht => ?_) (fun t ht t' ht' e => ?_)
      (fun t ht => ?_) fun t ht => ?_).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hrep.bijOn_outside.mapsTo (Finset.mem_filter.1 ht).2⟩
    · exact hrep.bijOn_outside.injOn (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 ht').2 e
    · obtain ⟨t₀, ht₀, e⟩ := hrep.bijOn_outside.surjOn (Finset.mem_filter.1 ht).2
      exact ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht₀⟩, e⟩
    · have ht := (Finset.mem_filter.1 ht).2
      rw [hwout t ht]
      exact Finset.sum_congr rfl fun i _ => by
        rw [edgeCentre, edgeCentre, hrep.cell_outside t ht]
  · split_ifs with he
    swap
    · rfl
    obtain ⟨he₁, he₂⟩ := he
    have hoff : ∀ {R : TetraSystem W B} {side : Finset (Fin 5)} {cells : Fin 5 → Fin R.card},
        IsPlainSide c F inner R side cells → ∀ r ∈ side, e.1 ≠ r → e.2 ≠ r →
        ¬ sideᶜ ⊆ ({e.1, e.2} : Finset (Fin 5)) := fun hs r hr h₁ h₂ hsub => by
      refine hin ⟨_, (hs.middle_iff r hr _ _ h₁ h₂ he₁.ne).2 hsub, ?_⟩
      rw [← edgePoint_eq (F := F) hs.coord_eq h₁ h₂]
      exact he₂
    obtain ⟨r, hr₁, hr₂⟩ := exists_avoid e
    have hP : ¬P ⊆ ({e.1, e.2} : Finset (Fin 5)) := fun hsub => by
      have hr : r ∈ Pᶜ := Finset.mem_compl.2 fun hr => by
        rcases Finset.mem_insert.1 (hsub hr) with e' | e'
        exacts [hr₁ e'.symm, hr₂ (Finset.mem_singleton.1 e').symm]
      exact hoff h' r hr hr₁ hr₂ (by rwa [compl_compl])
    have hPc : ¬Pᶜ ⊆ ({e.1, e.2} : Finset (Fin 5)) := fun hsub => by
      have hr : r ∈ P := by_contra fun hr => by
        rcases Finset.mem_insert.1 (hsub (Finset.mem_compl.2 hr)) with e' | e'
        exacts [hr₁ e'.symm, hr₂ (Finset.mem_singleton.1 e').symm]
      exact hoff h r hr hr₁ hr₂ hsub
    rw [hcongr fun q hq => hwn q (Finset.mem_compl.1 hq), hcongr fun p hp => hwo p hp]
    have hb := hm e.1 e.2 he₁
    rw [innerWeight, if_neg hPc, innerWeight, if_neg hP] at hb
    omega

/-- **Moves of two or three tetrahedra keep the vertices.** -/
theorem vertexPoints_exchange (hrep : IsReplacement c F T T' P old new outside) (hP : 2 ≤ P.card)
    (hPc : 2 ≤ Pᶜ.card) : vertexPoints T' = vertexPoints T := by
  classical
  have hmove : ∀ {p q a : Fin 5}, p ∈ P → q ∉ P → a ≠ p → a ≠ q →
      T'.cell (new q) (stdSimplex.vertex (place q a)) =
        T.cell (old p) (stdSimplex.vertex (place p a)) := fun hp hq hap haq =>
    hrep.cell_new_eq_old hp hq (by
      rw [ModelBall.point, ModelBall.point, stdSimplex.map_vertex, stdSimplex.map_vertex,
        succAbove_place hap, succAbove_place haq])
  ext x
  simp only [mem_vertexPoints]
  constructor
  · rintro ⟨t, i, rfl⟩
    by_cases ht : t ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := ht
      obtain ⟨a, ha, rfl⟩ : ∃ a, a ≠ q ∧ place q a = i :=
        ⟨_, Fin.succAbove_ne q i, place_succAbove q i⟩
      obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_ne hP a
      exact ⟨old p, place p a, (hmove hp (Finset.mem_compl.1 hq) hpa.symm ha).symm⟩
    · obtain ⟨t₀, ht₀, rfl⟩ := hrep.bijOn_outside.surjOn ht
      exact ⟨t₀, i, by rw [hrep.cell_outside t₀ ht₀]⟩
  · rintro ⟨t, i, rfl⟩
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      obtain ⟨a, ha, rfl⟩ : ∃ a, a ≠ p ∧ place p a = i :=
        ⟨_, Fin.succAbove_ne p i, place_succAbove p i⟩
      obtain ⟨q, hq, hqa⟩ := Finset.exists_mem_ne hPc a
      exact ⟨new q, place q a, hmove hp (Finset.mem_compl.1 hq) ha hqa.symm⟩
    · exact ⟨outside t, i, by rw [hrep.cell_outside t ht]⟩

end Exchange

end FieldTheoryResults.Orbifold

end
