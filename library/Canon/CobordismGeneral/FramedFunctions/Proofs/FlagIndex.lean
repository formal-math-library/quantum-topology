import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The index along the coordinate flag

For a symmetric form and the flag of coordinate subspaces the positive index of the block of level
`j` is the largest dimension of a subspace of the first `j` coordinates on which the form is
positive; the negative index is that of the opposite form.  A nonzero nonpositive pivot of level
`j` has the count `q` when at most `q` negative directions lie in the block of level `j` and more
than `q` nonpositive ones in the next.  For data adapted to the flag the count is the negative
index of the block, vectors with one count are proportional, and each count below the number of
nonpositive directions of the form occurs at a regular block.

## Main definitions

* `CobordismGeneral.FramedFunctions.posIndex H j`.
* `CobordismGeneral.FramedFunctions.IsFlagVector H j q u`.

## Main results

* `CobordismGeneral.FramedFunctions.IsAdapted.le_posIndex_succ_add`: the nonpositive directions
  grow by at most the negative index and one.
* `CobordismGeneral.FramedFunctions.IsAdapted.exists_smul_eq_of_isFlagVector`: one line per count.
* `CobordismGeneral.FramedFunctions.IsAdapted.exists_isFlagVector`: every count occurs.
* `CobordismGeneral.FramedFunctions.isOpen_setOf_lt_posIndex`: the index is semicontinuous.
-/

open Set Filter Metric Module
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- The coordinates below `j` are the first subspace of level `j`. -/
def flagEquiv {j : ℕ} (h : j ≤ n) : flag n j ≃ₗ[ℝ] (Fin j → ℝ) where
  toFun u i := u.1 (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun i ↦ if hi : (i : ℕ) < j then x ⟨i, hi⟩ else 0,
    fun i hi ↦ dif_neg hi.not_gt⟩
  left_inv u := Subtype.ext <| funext fun i ↦ by
    by_cases hi : (i : ℕ) < j
    · simp [hi]
    · simp [hi, u.2 i (not_lt.1 hi)]
  right_inv x := funext fun i ↦ by simp [i.2]

/-- The subspace of level `j` has dimension `j`. -/
theorem finrank_flag {j : ℕ} (h : j ≤ n) : finrank ℝ (flag n j) = j := by
  simp [(flagEquiv h).finrank_eq]

variable (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)

/-- The block of a level, as a bilinear form. -/
def blockForm (j : ℕ) : LinearMap.BilinForm ℝ (flag n j) :=
  H.toBilinForm.restrict (flag n j)

/-- The positive index of the block of a level. -/
def posIndex (j : ℕ) : ℕ :=
  sigPos (blockForm H j).toQuadraticMap

/-- A nonpositive pivot of level `j` with count `q`: at most `q` negative directions in the block,
more than `q` nonpositive ones in the next. -/
def IsFlagVector (j q : ℕ) (u : Fin n → ℝ) : Prop :=
  IsPivot H j u ∧ H u u ≤ 0 ∧ posIndex (-H) j ≤ q ∧ posIndex H (j + 1) + q < j + 1

variable {H}

/-- The block reads the form. -/
@[simp] theorem blockForm_apply {j : ℕ} (x y : flag n j) :
    blockForm H j x y = H (x : Fin n → ℝ) (y : Fin n → ℝ) :=
  rfl

/-- A positive subspace of a level bounds the index below. -/
theorem finrank_le_posIndex {j : ℕ} {V : Submodule ℝ (Fin n → ℝ)} (hV : V ≤ flag n j)
    (hpos : ∀ x ∈ V, x ≠ 0 → 0 < H x x) : finrank ℝ V ≤ posIndex H j := by
  rw [← (Submodule.comapSubtypeEquivOfLe hV).finrank_eq]
  refine le_sigPos_of_posDef _ fun x hx ↦ ?_
  simpa using hpos _ x.2 fun h ↦ hx (Subtype.ext (Subtype.ext h))

variable (H) in
/-- The index is attained by a positive subspace. -/
theorem exists_posIndex (j : ℕ) :
    ∃ V ≤ flag n j, finrank ℝ V = posIndex H j ∧ ∀ x ∈ V, x ≠ 0 → 0 < H x x := by
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (blockForm H j).toQuadraticMap
  refine ⟨V.map (flag n j).subtype, Submodule.map_subtype_le _ _,
    by rw [Submodule.finrank_map_subtype_eq, hV]; rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hne
  simpa using hpos ⟨x, hx⟩ fun h ↦ hne (by simpa using congrArg Subtype.val h)

/-- The index grows with the level. -/
theorem posIndex_mono {j l : ℕ} (h : j ≤ l) : posIndex H j ≤ posIndex H l := by
  obtain ⟨V, hV, hd, hpos⟩ := exists_posIndex H j
  exact hd ▸ finrank_le_posIndex (hV.trans (flag_mono h)) hpos

variable (H) in
/-- Positive, negative and null directions make up the level. -/
theorem posIndex_add_posIndex_neg_add_radical {j : ℕ} (h : j ≤ n) :
    posIndex H j + posIndex (-H) j +
      finrank ℝ (blockForm H j).toQuadraticMap.radical = j := by
  have e : (blockForm (-H) j).toQuadraticMap = -(blockForm H j).toQuadraticMap := by
    ext x
    simp
  have := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (blockForm H j).toQuadraticMap)
  rw [finrank_flag h] at this
  rwa [posIndex, posIndex, e, sigPos_neg]

variable (H) in
/-- Positive and negative directions fit into the level. -/
theorem posIndex_add_posIndex_neg_le {j : ℕ} (h : j ≤ n) :
    posIndex H j + posIndex (-H) j ≤ j := by
  have := posIndex_add_posIndex_neg_add_radical H h
  omega

/-- The radical of a block is its kernel. -/
theorem mem_radical_blockForm_iff (hsymm : ∀ v z, H v z = H z v) {j : ℕ} {x : flag n j} :
    x ∈ (blockForm H j).toQuadraticMap.radical ↔
      ∀ v ∈ flag n j, H (x : Fin n → ℝ) v = 0 := by
  refine ⟨fun hx v hv ↦ ?_, fun hx ↦ ⟨by simp [hx x.1 x.2], LinearMap.ext fun v ↦ ?_⟩⟩
  · have := congrArg (· ⟨v, hv⟩) hx.2
    simp [QuadraticMap.polar] at this
    linarith [hsymm x.1 v]
  · simp [QuadraticMap.polar, hx v.1 v.2, hsymm v.1 x.1]

/-- A block without kernel has only positive and negative directions. -/
theorem posIndex_add_posIndex_neg (hsymm : ∀ v z, H v z = H z v) {j : ℕ} (h : j ≤ n)
    (hreg : ∀ y ∈ flag n j, (∀ v ∈ flag n j, H y v = 0) → y = 0) :
    posIndex H j + posIndex (-H) j = j := by
  have h₀ : (blockForm H j).toQuadraticMap.radical = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx ↦
      Subtype.ext (hreg _ x.2 ((mem_radical_blockForm_iff hsymm).1 hx))
  have := posIndex_add_posIndex_neg_add_radical H h
  rwa [h₀, finrank_bot, add_zero] at this

variable (H) in
/-- From one level to a higher one the index grows at most by their distance. -/
theorem posIndex_le_add {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ n) :
    posIndex H l ≤ posIndex H j + (l - j) := by
  obtain ⟨V, hV, hd, hpos⟩ := exists_posIndex H l
  have hle := finrank_le_posIndex (H := H) (j := j) (V := V ⊓ flag n j)
    inf_le_right fun x hx ↦ hpos x hx.1
  have := Submodule.finrank_sup_add_finrank_inf_eq V (flag n j)
  have hsup : finrank ℝ ↥(V ⊔ flag n j) ≤ l :=
    (Submodule.finrank_mono (sup_le hV (flag_mono hjl))).trans (finrank_flag hl).le
  rw [finrank_flag (hjl.trans hl), hd] at this
  omega

/-- A positive vector orthogonal to a largest positive subspace of the block below raises the
index. -/
theorem posIndex_lt_of_pos (hsymm : ∀ v z, H v z = H z v) {j : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    (hV : V ≤ flag n j) (hd : finrank ℝ V = posIndex H j)
    (hpos : ∀ x ∈ V, x ≠ 0 → 0 < H x x) {x : Fin n → ℝ} (hx : x ∈ flag n (j + 1))
    (hxV : ∀ v ∈ V, H x v = 0) (hxx : 0 < H x x) : posIndex H j < posIndex H (j + 1) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hxx
  have hdim : finrank ℝ ↥(V ⊔ ℝ ∙ x) = posIndex H j + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ x)
    rw [((Submodule.disjoint_span_singleton' hx0).2 fun h' ↦ hxx.ne' (hxV x h')).eq_bot,
      finrank_bot, finrank_span_singleton hx0, hd] at this
    omega
  have := finrank_le_posIndex (H := H) (j := j + 1) (V := V ⊔ ℝ ∙ x)
    (sup_le (hV.trans (flag_mono (Nat.le_succ _))) ((Submodule.span_singleton_le_iff_mem _ _).2 hx))
    fun y hy hy0 ↦ by
      obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hval : H (v + t • x) (v + t • x) = H v v + t ^ 2 * H x x := by
        simp [hxV v hv, hsymm v x]
        ring
      rw [hval]
      rcases eq_or_ne v 0 with rfl | hv0
      · simpa using mul_pos (sq_pos_of_ne_zero fun ht : t = 0 ↦ hy0 (by simp [ht])) hxx
      · exact add_pos_of_pos_of_nonneg (hpos v hv hv0) (mul_nonneg (sq_nonneg t) hxx.le)
  omega

/-- A functional of a subspace which vanishes on the kernel of a symmetric form there is given by
the form: a vector is moved along the subspace to one orthogonal to it. -/
theorem exists_sub_orthogonal (hsymm : ∀ v z, H v z = H z v) (V : Submodule ℝ (Fin n → ℝ))
    (e : Fin n → ℝ) (he : ∀ k ∈ V, (∀ x ∈ V, H k x = 0) → H e k = 0) :
    ∃ y ∈ V, ∀ x ∈ V, H (e - y) x = 0 := by
  let φ : V →ₗ[ℝ] Dual ℝ V :=
    ((ContinuousLinearMap.coeLM ℝ).comp H.toLinearMap).compl₁₂ V.subtype V.subtype
  let f : Dual ℝ V := (H e).toLinearMap.comp V.subtype
  have hf : f ∈ φ.ker.dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun k hk ↦
    he _ k.2 fun x hx ↦ congrArg (fun g : Dual ℝ V ↦ g ⟨x, hx⟩) (LinearMap.mem_ker.1 hk)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨g, hg⟩ := hf
  obtain ⟨y, rfl⟩ := (Module.evalEquiv ℝ V).surjective g
  refine ⟨y, y.2, fun x hx ↦ ?_⟩
  have : H (x : Fin n → ℝ) (y : Fin n → ℝ) = H e x :=
    congrArg (fun g : Dual ℝ V ↦ g ⟨x, hx⟩) hg
  rw [map_sub]
  simp [← this, hsymm x y.1]

/-- A regular block carries a pivot with one in the next coordinate. -/
theorem exists_pivot (hsymm : ∀ v z, H v z = H z v) (j : Fin n)
    (h : ∀ k ∈ flag n j, (∀ x ∈ flag n j, H k x = 0) → H (Pi.single j 1) k = 0) :
    ∃ e, IsPivot H j e ∧ e j = 1 := by
  obtain ⟨y, hy, hyx⟩ := exists_sub_orthogonal hsymm (flag n j) (Pi.single j 1) h
  refine ⟨Pi.single j 1 - y, ⟨?_, hyx⟩, by simp [hy j le_rfl]⟩
  refine (flag n (j + 1)).sub_mem (fun i hi ↦ ?_) (flag_mono (Nat.le_succ _) hy)
  exact Pi.single_eq_of_ne (fun e ↦ by subst e; omega) _

variable {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
  {ω : (Fin n → ℝ) →L[ℝ] ℝ}

/-- Beside an isotropic pivot all nonpositive pivots orthogonal to it are its multiples. -/
theorem IsAdapted.exists_smul_eq (h : IsAdapted H T ω) {j : ℕ} (hj : j < n) {k u : Fin n → ℝ}
    (hk : IsPivot H j k) (hk0 : H k k = 0) (hne : k ≠ 0) (hu : IsPivot H j u) (hu0 : H u u ≤ 0)
    (hku : H k u = 0) (huk : H u k = 0) : ∃ c : ℝ, u = c • k := by
  have hωk : ω k ≠ 0 := h.1 j hj k hne hk hk0.le
  refine ⟨(ω k)⁻¹ * ω u, ?_⟩
  by_contra hne'
  have hz : ω k • u - ω u • k ≠ 0 := fun h0 ↦ hne' <| by
    rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hωk, one_smul]
  refine h.1 j hj _ hz
    ⟨(flag n (j + 1)).sub_mem (Submodule.smul_mem _ _ hu.1) (Submodule.smul_mem _ _ hk.1),
      fun v hv ↦ by simp [hu.2 v hv, hk.2 v hv]⟩ ?_ (by simp [mul_comm])
  have : H (ω k • u - ω u • k) (ω k • u - ω u • k) = ω k ^ 2 * H u u := by
    simp [hku, huk, hk0]
    ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu0

/-- A vector in the kernel of a block and a nonpositive pivot of that level are proportional. -/
theorem IsAdapted.exists_smul_eq_of_kernel (h : IsAdapted H T ω) (hsymm : ∀ v z, H v z = H z v)
    {j : ℕ} (hj : j < n) {k u : Fin n → ℝ} (hk : k ∈ flag n j)
    (hker : ∀ v ∈ flag n j, H k v = 0) (hne : k ≠ 0) (hu : IsPivot H j u) (hu0 : H u u ≤ 0) :
    ∃ c : ℝ, u = c • k :=
  h.exists_smul_eq hj ⟨flag_mono j.le_succ hk, hker⟩ (hker k hk) hne hu hu0
    (by rw [hsymm]; exact hu.2 k hk) (hu.2 k hk)

set_option maxSynthPendingDepth 3 in
/-- **The count is at most the negative index.** From one block to the next the nonpositive
directions are at most one more than the negative ones before. -/
theorem IsAdapted.le_posIndex_succ_add (h : IsAdapted H T ω) (hsymm : ∀ v z, H v z = H z v)
    (j : Fin n) : (j : ℕ) ≤ posIndex H (j + 1) + posIndex (-H) j := by
  by_cases hreg : ∀ y ∈ flag n j, (∀ v ∈ flag n j, H y v = 0) → y = 0
  · have := posIndex_add_posIndex_neg hsymm j.2.le hreg
    have := posIndex_mono (H := H) (show (j : ℕ) ≤ j + 1 from Nat.le_succ _)
    omega
  push Not at hreg
  obtain ⟨k, hk, hker, hne⟩ := hreg
  obtain ⟨V, hV, hd, hpos⟩ := exists_posIndex H j
  by_contra! hlt
  have hle : posIndex H (j + 1) = posIndex H j := by
    have := posIndex_mono (H := H) (show (j : ℕ) ≤ j + 1 from Nat.le_succ _)
    -- the kernel is a line, so the block has one direction which is neither positive nor negative
    have hline : finrank ℝ (blockForm H j).toQuadraticMap.radical ≤ 1 :=
      finrank_le_one_iff.2 ⟨⟨⟨k, hk⟩, (mem_radical_blockForm_iff hsymm).2 hker⟩, fun z ↦ by
        have hzker := (mem_radical_blockForm_iff hsymm).1 z.2
        obtain ⟨c, hc⟩ := h.exists_smul_eq_of_kernel hsymm j.2 hk hker hne
          ⟨flag_mono (Nat.le_succ _) z.1.2, hzker⟩ (hzker _ z.1.2).le
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩⟩
    have := posIndex_add_posIndex_neg_add_radical H j.2.le
    omega
  have hnon : ∀ x ∈ flag n (j + 1), (∀ v ∈ V, H x v = 0) → H x x ≤ 0 := fun x hx hxV ↦
    not_lt.1 fun hxx ↦ by
      have := posIndex_lt_of_pos hsymm hV hd hpos hx hxV hxx
      omega
  -- the kernel is orthogonal to the next level
  have hke : H (Pi.single j 1) k = 0 := by
    have hsing : Pi.single j (1 : ℝ) ∈ flag n (j + 1) := fun i hi ↦
      Pi.single_eq_of_ne (fun e ↦ by subst e; omega) _
    obtain ⟨v, hv, hvx⟩ := exists_sub_orthogonal hsymm V (Pi.single j 1) fun x hx hx' ↦ by
      rcases eq_or_ne x 0 with rfl | hx0
      exacts [map_zero _, absurd (hx' x hx) (hpos x hx hx0).ne']
    set y := Pi.single j (1 : ℝ) - v
    have hy : y ∈ flag n (j + 1) :=
      (flag n (j + 1)).sub_mem hsing (flag_mono (Nat.le_succ _) (hV hv))
    have hkk : H k k = 0 := hker k hk
    have hb : H y k = H (Pi.single j 1) k := by
      simp [y, hsymm v k, hker v (hV hv)]
    rw [← hb]
    by_contra hb0
    set t : ℝ := -(H y y) / (2 * H y k) + (if 0 < H y k then 1 else -1) with ht
    have hval : H (y + t • k) (y + t • k) = H y y + 2 * t * H y k := by
      simp [hkk, hsymm k y]
      ring
    have hpos' : 0 < H y y + 2 * t * H y k := by
      rw [ht]
      have : H y y + 2 * (-(H y y) / (2 * H y k) + if 0 < H y k then 1 else -1) * H y k =
          2 * ((if 0 < H y k then 1 else -1) * H y k) := by field_simp; ring
      rw [this]
      split_ifs with hs
      · linarith
      · rcases lt_or_gt_of_ne hb0 with h' | h'
        · linarith
        · exact absurd h' hs
    have := hnon (y + t • k) ((flag n (j + 1)).add_mem hy
      (Submodule.smul_mem _ _ (flag_mono (Nat.le_succ _) hk))) fun v' hv' ↦ by
        simp [hvx v' hv', hker v' (hV hv')]
    linarith [hval ▸ this]
  obtain ⟨e, he, hej⟩ := exists_pivot hsymm j fun x hx hx' ↦ by
    obtain ⟨c, rfl⟩ := h.exists_smul_eq_of_kernel hsymm j.2 hk hker hne
      ⟨flag_mono (Nat.le_succ _) hx, hx'⟩ (hx' x hx).le
    simp [hke]
  obtain ⟨c, rfl⟩ := h.exists_smul_eq_of_kernel hsymm j.2 hk hker hne he
    (hnon e he.1 fun v hv ↦ he.2 v (hV hv))
  simp [hk j le_rfl] at hej

/-- The count of a flag vector is the negative index of its block. -/
theorem IsFlagVector.eq_posIndex_neg (h : IsAdapted H T ω) (hsymm : ∀ v z, H v z = H z v)
    {j : Fin n} {q : ℕ} {u : Fin n → ℝ} (hu : IsFlagVector H j q u) : q = posIndex (-H) j := by
  have := h.le_posIndex_succ_add hsymm j
  have := hu.2.2.1
  have := hu.2.2.2
  omega

/-- **One line per count.** -/
theorem IsAdapted.exists_smul_eq_of_isFlagVector (h : IsAdapted H T ω)
    (hsymm : ∀ v z, H v z = H z v) {j l : Fin n} {q : ℕ} {u v : Fin n → ℝ}
    (hu : IsFlagVector H j q u) (hu0 : u ≠ 0) (hv : IsFlagVector H l q v) (hv0 : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  suffices key : ∀ {j l : ℕ}, j ≤ l → l < n → ∀ {u v : Fin n → ℝ}, IsFlagVector H j q u →
      u ≠ 0 → IsFlagVector H l q v → v ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • u by
    rcases le_total (j : ℕ) l with hjl | hjl
    · exact key hjl l.2 hu hu0 hv hv0
    · obtain ⟨c, hc, rfl⟩ := key hjl j.2 hv hv0 hu hu0
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  intro j l hjl
  induction l, hjl using Nat.le_induction with
  | base =>
    intro hl u v hu hu0 hv hv0
    by_cases hreg : ∀ y ∈ flag n j, (∀ z ∈ flag n j, H y z = 0) → y = 0
    · obtain ⟨e, he, hej⟩ := exists_pivot hsymm ⟨j, hl⟩ fun x hx hx' ↦ by simp [hreg x hx hx']
      have hmul : ∀ w, IsPivot H j w → w = w ⟨j, hl⟩ • e := fun w hw ↦
        sub_eq_zero.1 (hreg _ (sub_smul_mem_flag (j := ⟨j, hl⟩) hw.1 he.1 hej)
          fun z hz ↦ by simp [hw.2 z hz, he.2 z hz])
      obtain ⟨a, ha⟩ : ∃ a : ℝ, u = a • e := ⟨_, hmul u hu.1⟩
      obtain ⟨b, hb⟩ : ∃ b : ℝ, v = b • e := ⟨_, hmul v hv.1⟩
      have ha0 : a ≠ 0 := fun h0 ↦ hu0 (by simp [ha, h0])
      have hb0 : b ≠ 0 := fun h0 ↦ hv0 (by simp [hb, h0])
      exact ⟨b * a⁻¹, mul_ne_zero hb0 (inv_ne_zero ha0),
        by rw [ha, hb, smul_smul, inv_mul_cancel_right₀ ha0]⟩
    · push Not at hreg
      obtain ⟨k, hk, hker, hne⟩ := hreg
      obtain ⟨a, rfl⟩ := h.exists_smul_eq_of_kernel hsymm hl hk hker hne hu.1 hu.2.1
      obtain ⟨b, rfl⟩ := h.exists_smul_eq_of_kernel hsymm hl hk hker hne hv.1 hv.2.1
      have ha0 := left_ne_zero_of_smul hu0
      exact ⟨b * a⁻¹, mul_ne_zero (left_ne_zero_of_smul hv0) (inv_ne_zero ha0),
        by rw [smul_smul, inv_mul_cancel_right₀ ha0]⟩
  | succ l hjl ih =>
    intro hl u v hu hu0 hv hv0
    by_cases hreg : ∀ y ∈ flag n (l + 1), (∀ z ∈ flag n (l + 1), H y z = 0) → y = 0
    · exfalso
      have := posIndex_add_posIndex_neg hsymm hl.le hreg
      have := posIndex_mono (H := H) (show j + 1 ≤ l + 1 by omega)
      have := hv.2.2.1
      have := hu.2.2.2
      have := posIndex_mono (H := -H) (show j ≤ l + 1 by omega)
      -- as many nonpositive as negative directions
      have := posIndex_le_add H (show j + 1 ≤ l + 1 by omega) hl.le
      omega
    · push Not at hreg
      obtain ⟨k, hk, hker, hne⟩ := hreg
      obtain ⟨b, rfl⟩ := h.exists_smul_eq_of_kernel hsymm hl hk hker hne hv.1 hv.2.1
      have hkp : IsFlagVector H l q k := by
        refine ⟨⟨hk, fun z hz ↦ hker z (flag_mono l.le_succ hz)⟩, (hker k hk).le, ?_, ?_⟩
        · exact (posIndex_mono (Nat.le_succ l)).trans hv.2.2.1
        · have := hu.2.2.2
          have := posIndex_le_add H (show j + 1 ≤ l + 1 by omega) hl.le
          omega
      obtain ⟨c, hc, rfl⟩ := ih (Nat.lt_of_succ_lt hl) hu hu0 hkp hne
      exact ⟨b * c, mul_ne_zero (left_ne_zero_of_smul hv0) hc, smul_smul b c u⟩

set_option maxSynthPendingDepth 3 in
/-- **Every count occurs**, at a regular block, with one in the next coordinate. -/
theorem IsAdapted.exists_isFlagVector (h : IsAdapted H T ω) (hsymm : ∀ v z, H v z = H z v)
    {q : ℕ} (hq : posIndex H n + q < n) :
    ∃ (j : Fin n) (u : Fin n → ℝ), IsFlagVector H j q u ∧ u j = 1 := by
  classical
  have hex : ∃ l, l ≤ n ∧ posIndex H l + q < l := ⟨n, le_rfl, hq⟩
  obtain ⟨hln, hl⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hj] at hl hln
  let i : Fin n := ⟨j, hln⟩
  have hmin : j ≤ posIndex H j + q := by
    by_contra! hc
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, hc⟩
  have hb := h.le_posIndex_succ_add hsymm i
  have hneg := posIndex_add_posIndex_neg_le H (show j ≤ n by omega)
  have hmono := posIndex_mono (H := H) (Nat.le_succ j)
  simp only [i] at hb
  have hreg : ∀ y ∈ flag n j, (∀ z ∈ flag n j, H y z = 0) → y = 0 := by
    intro k hk hker
    by_contra hne
    -- a kernel gives one direction neither positive nor negative
    have hone : 1 ≤ finrank ℝ (blockForm H j).toQuadraticMap.radical :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨k, hk⟩, (mem_radical_blockForm_iff hsymm).2 hker⟩,
        fun h0 ↦ hne (by simpa using congrArg (fun z ↦ z.1.1) h0)⟩
    have := posIndex_add_posIndex_neg_add_radical H (show j ≤ n by omega)
    omega
  have hsum := posIndex_add_posIndex_neg hsymm (show j ≤ n by omega) hreg
  obtain ⟨e, he, hej⟩ := exists_pivot hsymm i fun x hx hx' ↦ by simp [hreg x hx hx']
  refine ⟨i, e, ⟨he, ?_, show posIndex (-H) j ≤ q by omega, hl⟩, hej⟩
  by_contra! hpos
  obtain ⟨V, hV, hd, hVpos⟩ := exists_posIndex H j
  have := posIndex_lt_of_pos hsymm hV hd hVpos he.1 (fun v hv ↦ he.2 v (hV hv)) hpos
  omega

/-- Having more than a number of positive directions is an open condition. -/
theorem isOpen_setOf_lt_posIndex (j p : ℕ) :
    IsOpen {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ | p < posIndex H j} := by
  refine isOpen_iff_mem_nhds.2 fun H hH ↦ ?_
  obtain ⟨V, hV, hd, hpos⟩ := exists_posIndex H j
  have hc : IsCompact {x : Fin n → ℝ | x ∈ sphere (0 : Fin n → ℝ) 1 ∧ x ∈ V} :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).inter_right V.closed_of_finiteDimensional
  have hev := hc.eventually_forall_of_forall_eventually
    (P := fun (G : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) x ↦ 0 < G x x) (x₀ := H) fun x hx ↦
      (show Continuous fun z : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) × (Fin n → ℝ) ↦
        z.1 z.2 z.2 by fun_prop).continuousAt.eventually_const_lt
        (hpos x hx.2 fun h0 ↦ by simpa [h0] using hx.1)
  filter_upwards [hev] with G hG
  refine hH.trans_le (hd ▸ finrank_le_posIndex hV fun x hx hx0 ↦ ?_)
  have := hG (‖x‖⁻¹ • x) ⟨by simp [norm_smul, hx0], V.smul_mem _ hx⟩
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at this
  exact pos_of_mul_pos_right this (mul_self_nonneg _)

end CobordismGeneral.FramedFunctions
