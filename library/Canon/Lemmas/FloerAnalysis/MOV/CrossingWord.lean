/-
The words in which a curve crosses disjoint two-sided sets, and its returns.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.FloerAnalysis.MOV.LetterReturn
import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Crossing words and returns

A family of pairwise disjoint open sets `N i` with functions `c i` records two-sided sets, the
walls `{x ∈ N i | c i x = 0}`: the bands of a cut system of a surface, or the collars of discs
in a handlebody. Passing the wall of the index `i` gives the letter `i` of a free group, and this
is a local cocycle. A curve kills it when values can be carried along it.

One index `none` may be special: its wall is, for a doubly pointed diagram, the band of an arc
joining the two basepoints, and it may be met in any way. The level is the exponent of this
letter. A closed curve that kills the cocycle and meets another wall returns: it crosses one
wall at two consecutive times from opposite sides, with the same level at both times.

## Main definitions

* `FloerAnalysis.Walls`, `FloerAnalysis.Walls.cocycle`: the family and its cocycle.
* `FloerAnalysis.wallLevel`: the exponent of the letter `none`.

## Main results

* `FloerAnalysis.Walls.exists_return`: the two consecutive crossings.
-/

open Set Filter Topology Function

noncomputable section

namespace FloerAnalysis

/-- Pairwise disjoint open sets with functions whose zero sets form a closed set. -/
structure Walls (X ι : Type*) [TopologicalSpace X] where
  /-- The neighbourhood of a wall. -/
  nbhd : ι → Set X
  /-- The function vanishing on a wall. -/
  coord : ι → X → ℝ
  isOpen_nbhd : ∀ i, IsOpen (nbhd i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (nbhd i) (nbhd j)
  continuousOn_coord : ∀ i, ContinuousOn (coord i) (nbhd i)
  isClosed_wall : IsClosed {x | ∃ i, x ∈ nbhd i ∧ coord i x = 0}

namespace Walls

variable {X ι : Type*} [TopologicalSpace X] (W : Walls X ι)

/-- The wall of an index. -/
def wall (i : ι) : Set X := {x | x ∈ W.nbhd i ∧ W.coord i x = 0}

/-- The index of a neighbourhood through a point is unique. -/
theorem index_eq {i j : ι} {x : X} (hi : x ∈ W.nbhd i) (hj : x ∈ W.nbhd j) : i = j := by
  by_contra h
  exact Set.disjoint_left.1 (W.pairwise_disjoint h) hi hj

/-- The side of a point of a neighbourhood: `0` where the coordinate is negative, else `1`. -/
def side (i : ι) (x : X) : ℤ := if W.coord i x < 0 then 0 else 1

/-- The side does not change near a point off the wall. -/
theorem eventually_side_eq {i : ι} {x : X} (hx : x ∈ W.nbhd i) (hw : x ∉ W.wall i) :
    ∀ᶠ y in 𝓝 x, W.side i y = W.side i x := by
  have hc := (W.continuousOn_coord i).continuousAt ((W.isOpen_nbhd i).mem_nhds hx)
  rcases lt_trichotomy (W.coord i x) 0 with h | h | h
  · filter_upwards [hc.eventually (Iio_mem_nhds h)] with y hy
    simp [side, h, hy]
  · exact absurd ⟨hx, h⟩ hw
  · filter_upwards [hc.eventually (Ioi_mem_nhds h)] with y hy
    simp [side, h.le.not_gt, hy.le.not_gt]

open scoped Classical in
/-- The letters of the walls between two nearby points. -/
def cocycle (x y : X) : FreeGroup ι :=
  if h : ∃ i, x ∈ W.nbhd i ∧ y ∈ W.nbhd i then
    FreeGroup.of h.choose ^ (W.side h.choose y - W.side h.choose x)
  else 1

/-- The cocycle within one neighbourhood. -/
theorem cocycle_eq {i : ι} {x y : X} (hx : x ∈ W.nbhd i) (hy : y ∈ W.nbhd i) :
    W.cocycle x y = FreeGroup.of i ^ (W.side i y - W.side i x) := by
  have h : ∃ j, x ∈ W.nbhd j ∧ y ∈ W.nbhd j := ⟨i, hx, hy⟩
  rw [cocycle, dif_pos h, W.index_eq h.choose_spec.1 hx]

/-- The cocycle is trivial at a point outside all neighbourhoods. -/
theorem cocycle_eq_one_of_forall_notMem {x : X} (hx : ∀ i, x ∉ W.nbhd i) (y : X) :
    W.cocycle x y = 1 :=
  dif_neg fun h => hx _ h.choose_spec.1

/-- Off the walls the cocycle is trivial nearby. -/
theorem eventually_cocycle_eq_one {x : X} (hw : ∀ i, x ∉ W.wall i) :
    ∀ᶠ y in 𝓝 x, W.cocycle x y = 1 := by
  by_cases h : ∃ i, x ∈ W.nbhd i
  · obtain ⟨i, hx⟩ := h
    filter_upwards [(W.isOpen_nbhd i).mem_nhds hx, W.eventually_side_eq hx (hw i)] with y hy he
    simp [W.cocycle_eq hx hy, he]
  · exact Eventually.of_forall (W.cocycle_eq_one_of_forall_notMem (not_exists.1 h))

/-- The letters of the walls form a local cocycle. -/
theorem isLocalCocycle : IsLocalCocycle W.cocycle := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · by_cases h : ∃ i, x ∈ W.nbhd i
    · simp [W.cocycle_eq h.choose_spec h.choose_spec]
    · exact W.cocycle_eq_one_of_forall_notMem (not_exists.1 h) x
  by_cases h : ∃ i, x ∈ W.nbhd i
  · obtain ⟨i, hx⟩ := h
    filter_upwards [(W.isOpen_nbhd i).mem_nhds hx] with y hy
    filter_upwards [(W.isOpen_nbhd i).mem_nhds hy] with z hz
    rw [W.cocycle_eq hx hz, W.cocycle_eq hx hy, W.cocycle_eq hy hz, ← zpow_add]
    congr 1
    ring
  · have hx := not_exists.1 h
    have hw : x ∉ {p | ∃ i, p ∈ W.nbhd i ∧ W.coord i p = 0} := fun hw => hx _ hw.choose_spec.1
    filter_upwards [W.isClosed_wall.isOpen_compl.mem_nhds hw] with y hy
    filter_upwards [W.eventually_cocycle_eq_one fun i hi => hy ⟨i, hi.1, hi.2⟩] with z hz
    rw [W.cocycle_eq_one_of_forall_notMem hx, W.cocycle_eq_one_of_forall_notMem hx, hz, one_mul]

/-- The curve `F` crosses the wall of the index `i` at the time `t` in the direction `δ`: from
the negative to the positive side for `true`, back for `false`. -/
def IsCrossing (F : ℝ → X) (i : ι) (δ : Bool) (t : ℝ) : Prop :=
  F t ∈ W.wall i ∧ (∀ᶠ s in 𝓝[<] t, (W.coord i (F s) < 0 ↔ δ = true)) ∧
    ∀ᶠ s in 𝓝[>] t, (W.coord i (F s) < 0 ↔ δ = false)

variable {W}

/-- A crossing has one direction. -/
theorem IsCrossing.unique {F : ℝ → X} {i : ι} {δ δ' : Bool} {t : ℝ}
    (h : W.IsCrossing F i δ t) (h' : W.IsCrossing F i δ' t) : δ = δ' := by
  obtain ⟨s, hs, hs'⟩ := (h.2.1.and h'.2.1).exists
  rw [hs] at hs'
  cases δ <;> cases δ' <;> simp_all

/-- Crossings of a periodic curve repeat. -/
theorem IsCrossing.add_int {F : ℝ → X} (hF : Periodic F 1) {i : ι} {δ : Bool} {t : ℝ}
    (h : W.IsCrossing F i δ t) (m : ℤ) : W.IsCrossing F i δ (t + m) := by
  have hm : ∀ s, F s = F (s - m) := fun s => by simpa using (hF.sub_int_mul_eq m (x := s)).symm
  have hsub : Tendsto (fun s : ℝ => s - m) (𝓝 (t + m)) (𝓝 t) := by
    simpa using (continuous_sub_right (m : ℝ)).tendsto (t + m)
  refine ⟨by rw [hm, add_sub_cancel_right]; exact h.1, ?_, ?_⟩
  · have := (tendsto_nhdsWithin_iff.2 ⟨hsub.mono_left (nhdsWithin_le_nhds (s := Iio (t + m))),
      eventually_mem_nhdsWithin.mono fun s (hs : s < t + m) => (show s - m < t by linarith)⟩
      ).eventually h.2.1
    exact this.mono fun s hs => by rwa [hm s]
  · have := (tendsto_nhdsWithin_iff.2 ⟨hsub.mono_left (nhdsWithin_le_nhds (s := Ioi (t + m))),
      eventually_mem_nhdsWithin.mono fun s (hs : t + m < s) => (show t < s - m by linarith)⟩
      ).eventually h.2.2
    exact this.mono fun s hs => by rwa [hm s]

end Walls

variable {ι : Type*}

open scoped Classical in
/-- The exponent of the letter `none`. -/
def wallLevel : FreeGroup (Option ι) →* Multiplicative ℤ :=
  FreeGroup.lift fun o => if o = none then Multiplicative.ofAdd 1 else 1

/-- The levelShift of the second index. -/
def levelShift : Multiplicative ℤ →* MulAut (FreeGroup (ι × ℤ)) where
  toFun k := FreeGroup.freeGroupCongr ((Equiv.refl ι).prodCongr (Equiv.addRight k.toAdd))
  map_one' := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun a => ?_)
    simp
  map_mul' j k := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun a => ?_)
    simp [Prod.map, add_comm j.toAdd, add_assoc]

/-- The letters `some i` remembering their levels, semidirect with the levels. -/
def levelled : FreeGroup (Option ι) →* FreeGroup (ι × ℤ) ⋊[levelShift] Multiplicative ℤ :=
  FreeGroup.lift fun o => o.elim (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    fun i => SemidirectProduct.inl (FreeGroup.of (i, (0 : ℤ)))

/-- The semidirect component of a levelled word is its wallLevel. -/
theorem levelled_right (g : FreeGroup (Option ι)) : (levelled g).right = wallLevel g := by
  have : SemidirectProduct.rightHom.comp (levelled (ι := ι)) = wallLevel :=
    FreeGroup.ext_hom _ _ fun o => by cases o <;> simp [levelled, wallLevel]
  exact DFunLike.congr_fun this g

/-- The special letter does not change the levelled word. -/
theorem levelled_left_mul_none_zpow (g : FreeGroup (Option ι)) (k : ℤ) :
    (levelled (g * FreeGroup.of none ^ k)).left = (levelled g).left := by
  have h : levelled (FreeGroup.of none : FreeGroup (Option ι)) ^ k =
      SemidirectProduct.inr (Multiplicative.ofAdd 1 ^ k) := by
    rw [map_zpow]; simp [levelled]
  rw [map_mul, map_zpow, h, SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one,
    mul_one]

/-- Another letter is appended at the level reached so far. -/
theorem levelled_left_mul_some_zpow (g : FreeGroup (Option ι)) (i : ι) (k : ℤ) :
    (levelled (g * FreeGroup.of (some i) ^ k)).left =
      (levelled g).left * FreeGroup.of (i, (wallLevel g).toAdd) ^ k := by
  have h : (levelled (FreeGroup.of (some i) : FreeGroup (Option ι)) ^ k) =
      SemidirectProduct.inl (FreeGroup.of (i, (0 : ℤ)) ^ k) := by simp [levelled]
  rw [map_mul, map_zpow, h, SemidirectProduct.mul_left, SemidirectProduct.left_inl, map_zpow,
    levelled_right]
  simp [levelShift]

/-- The word of one positive letter. -/
theorem mk_true {α : Type*} (a : α) : FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl

/-- The word of one negative letter. -/
theorem mk_false {α : Type*} (a : α) : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl

namespace Walls

variable {X : Type*} [TopologicalSpace X] {W : Walls X (Option ι)}

/-- **Returns.** A closed curve along which the cocycle can be followed periodically, which
crosses the walls other than the special one transversally and at locally finitely many times,
and at least once, crosses one of them at two consecutive times in opposite directions, with the
same level at both. -/
theorem exists_return {F : ℝ → X} (hF : Continuous F) (hper : Periodic F 1)
    {ν : ℝ → FreeGroup (Option ι)} (hν : IsLocalCocycle.Follows W.cocycle F ν)
    (hνper : Periodic ν 1)
    (hcross : ∀ t i, F t ∈ W.wall (some i) → ∃ δ, W.IsCrossing F (some i) δ t)
    (hfin : ∀ a b : ℝ, {t ∈ Icc a b | ∃ i, F t ∈ W.wall (some i)}.Finite)
    (hne : ∃ t i, F t ∈ W.wall (some i)) :
    ∃ a b i δ, a < b ∧ b < a + 1 ∧ W.IsCrossing F (some i) δ a ∧
      W.IsCrossing F (some i) (!δ) b ∧ (∀ t ∈ Ioo a b, ∀ j, F t ∉ W.wall (some j)) ∧
      wallLevel (ν a) = wallLevel (ν b) := by
  classical
  set Z := {t | ∃ i, F t ∈ W.wall (some i)}
  set σ : ℝ → FreeGroup (Option ι) := fun u => (ν u)⁻¹
  set w : ℝ → FreeGroup (ι × ℤ) := fun u => (levelled (σ u)).left
  have hσ : ∀ u, ∀ᶠ u' in 𝓝 u, σ u' = σ u * W.cocycle (F u) (F u') := fun u =>
    (hν u).mono fun u' h => by simp [σ, h, smul_eq_mul]
  -- off the crossings the levelled word is locally constant
  have hw : ∀ u, u ∉ Z → ∀ᶠ u' in 𝓝 u, w u' = w u := by
    intro u hu
    by_cases h : F u ∈ W.wall none
    · filter_upwards [hσ u, (hF.tendsto u).eventually ((W.isOpen_nbhd none).mem_nhds h.1)]
        with u' hu' hmem
      simp only [w, hu', W.cocycle_eq h.1 hmem, levelled_left_mul_none_zpow]
    · filter_upwards [hσ u, (hF.tendsto u).eventually (W.eventually_cocycle_eq_one
        fun o => o.casesOn h fun i hi => hu ⟨i, hi⟩)] with u' hu' h1
      simp only [w, hu', h1, mul_one]
  have hconst : ∀ {a b : ℝ}, (∀ u ∈ Ioo a b, u ∉ Z) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, w u = w v := by
    intro a b hfree u hu v hv
    have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
    exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun r : Ioo a b => w r)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun r =>
        (continuous_subtype_val.tendsto r).eventually (hw r (hfree r r.2))) ⟨u, hu⟩ ⟨v, hv⟩
  -- at a crossing it changes by one letter
  have hjump : ∀ t i δ, W.IsCrossing F (some i) δ t → ∃ L, (∀ᶠ u in 𝓝[<] t, w u = L) ∧
      ∀ᶠ u in 𝓝[>] t, w u = L * FreeGroup.mk [((i, (wallLevel (σ t)).toAdd), δ)] := by
    intro t i δ ht
    obtain ⟨hwall, hl, hr⟩ := ht
    set n := (wallLevel (σ t)).toAdd
    have hside : W.side (some i) (F t) = 1 := by simp [side, hwall.2]
    have hnear : ∀ᶠ u in 𝓝 t, w u =
        w t * FreeGroup.of (i, n) ^ (W.side (some i) (F u) - 1) := by
      filter_upwards [hσ t, (hF.tendsto t).eventually ((W.isOpen_nbhd _).mem_nhds hwall.1)]
        with u hu hmem
      simp only [w, hu, W.cocycle_eq hwall.1 hmem, hside, levelled_left_mul_some_zpow]
      rfl
    refine ⟨w t * FreeGroup.of (i, n) ^ (if δ then (-1 : ℤ) else 0), ?_, ?_⟩
    · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hl] with u hu hc
      rw [hu, side]
      cases δ <;> simp [hc]
    · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hr] with u hu hc
      rw [hu, side]
      cases δ <;> simp [hc, mul_assoc, mk_false, mk_true]
  obtain ⟨t₀, i₀, ht₀⟩ := hne
  have hι : Nonempty ι := ⟨i₀⟩
  choose! idx hidx using fun t (h : t ∈ Z) => h
  choose! dir hdir using fun t (h : t ∈ Z) => hcross t (idx t) (hidx t h)
  have hZper : ∀ t ∈ Z, ∀ m : ℤ, t + (m : ℝ) ∈ Z := fun t ⟨i, hi⟩ m => ⟨i, by
    simpa [show F (t + m) = F t by simpa using hper.int_mul m t] using hi⟩
  have hwper : Periodic w 1 := fun u => by simp [w, σ, hνper u]
  obtain ⟨a, ha, b, hb, hab, hb1, hfree, hi, hd⟩ := exists_opposite_letters hwper hZper hfin
    ⟨t₀, i₀, ht₀⟩ hw (p := fun t => ((idx t, (wallLevel (σ t)).toAdd), dir t))
    (fun t ht => by
      have ht1 : t + 1 ∈ Z := by simpa using hZper t ht 1
      have hidx1 : idx (t + 1) = idx t :=
        Option.some_injective _ (W.index_eq (hidx (t + 1) ht1).1 (hper t ▸ (hidx t ht).1))
      have hdir1 : dir (t + 1) = dir t := by
        have h := hdir (t + 1) ht1
        rw [hidx1] at h
        exact h.unique (by simpa using (hdir t ht).add_int hper 1)
      simp [hidx1, hdir1, σ, hνper t])
    fun t ht => hjump t (idx t) (dir t) (hdir t ht)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hi
  have hcb : W.IsCrossing F (some (idx a)) (!dir a) b := by
    rw [← hi.1, ← hd]
    exact hdir b hb
  refine ⟨a, b, idx a, dir a, hab, hb1, hdir a ha, hcb, fun u hu j hj => hfree u hu ⟨j, hj⟩, ?_⟩
  simpa [σ] using hi.2.symm

end Walls

end FloerAnalysis

end
