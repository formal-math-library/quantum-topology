/-
The components of a link presented by a string picture closed behind its strings.
-/
import Canon.Lemmas.Aarhus.Closure.Vertical
import Canon.Lemmas.Kontsevich.Closing.Behind
import Canon.Lemmas.Kontsevich.Link.EdgePoint
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Plat.DatumOrder
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A string picture closed behind its strings

Let the squashed picture of a string link, closed by returning edges at the points
`p i + S I`, be presented by a link. Each component crosses the heights `1/5` and `-1/5` downwards
on the vertical lines over `p i`; between these crossings it is the string with the heights
squashed, and afterwards it runs behind the string in the plane `x = p i`.

* `Aarhus.Closure.IsWindow`: this description of one component.
* `Aarhus.Closure.exists_window`: it holds.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

open Kontsevich Kontsevich.Milnor Kontsevich.Closing Kontsevich.LinkInvariance StrandChord.Plat
  StrandChord.ClosedPlat

variable {m : ℕ}

/-- The coordinates of a point of space with the height squashed from the window to the box. -/
def squashed (h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.2.1, squash h q.2.2)

theorem continuous_squashed (h : ℝ) : Continuous (squashed h) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((contDiff_squash h).continuous.comp (continuous_snd.comp continuous_snd)))

/-- The curve `γ`, cut at `a`, `b`, `τ₁`, `τ₂`, is the `i`-th string of `T` in the window
`[-1/5, 1/5]` and returns behind it at the depth `S`. -/
structure IsWindow (T : TangleB m 0) (p : Fin m → ℝ) (M : StringPicture m) (i : Fin m) (S : ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ) (a b τ₁ τ₂ : ℝ) : Prop where
  a_lt_b : a < b
  b_lt : b < τ₁
  τ_lt : τ₁ < τ₂
  τ₂_lt : τ₂ < a + 2 * π
  top : γ a = (p i, 0, 1 / 5)
  bottom : γ b = (p i, 0, -(1 / 5))
  vertical : IsVerticalAt γ (p i) a ∧ IsVerticalAt γ (p i) b
  inside : ∀ t ∈ Ioo a b, height γ t ∈ Ioo (-(1 / 5)) (1 / 5) ∧ (γ t).1 ∈ Ioo 0 1 ∧
    (γ t).2.1 ∈ Ioo (-1) 1
  plane : ∀ t ∈ Ioo b (a + 2 * π), (γ t).1 = p i
  down : ∀ t ∈ Ioo b τ₁, deriv (height γ) t < 0
  up : ∀ t ∈ Ioo τ₁ τ₂, 0 < deriv (height γ) t
  down' : ∀ t ∈ Ioo τ₂ (a + 2 * π), deriv (height γ) t < 0
  below : ∀ t ∈ Ioc b τ₁, height γ t < -(1 / 5)
  above : ∀ t ∈ Ico τ₂ (a + 2 * π), 1 / 5 < height γ t
  depth : ∀ t ∈ Ioo b (a + 2 * π), height γ t ∈ Icc (-(1 / 5)) (1 / 5) → (γ t).2.1 = S
  image : (fun t => squashed T.height (γ t)) '' Icc a b = T.arc i '' Icc 0 1
  steep : ∀ t ∈ Icc a b, (∀ x, M.IsTip x → M.tipLevel x < squash T.height (height γ t)) ∨
    (∀ x, M.IsTip x → squash T.height (height γ t) < M.tipLevel x) → deriv (height γ) t < 0

/-- The critical level at the end of an edge is the height of its last point. -/
theorem height_eq_tipLevel {P : Invariance.Picture} {K : Knot3}
    {s : Fin (P.c + 1) → ℝ} (hP : P.PresentsBy K s) (e : Fin P.c) :
    K.height 0 (s e.succ) = P.tipLevel e := by
  have hu := hP.up e
  unfold Invariance.Picture.tipLevel
  rw [hP.lo, hP.hi]
  cases he : P.up e
  · have hle : K.height 0 (s e.succ) ≤ K.height 0 (s e.castSucc) :=
      not_lt.1 fun h' => Bool.false_ne_true (he.symm.trans (hu.2 h'))
    rw [if_neg Bool.false_ne_true, min_eq_right hle]
  · rw [if_pos rfl, max_eq_right (hu.1 he).le]

/-- Between two critical parameters the height is bounded by a critical value in between. -/
theorem exists_critical_bound {P : Invariance.Picture} {K : Knot3}
    {s : Fin (P.c + 1) → ℝ} (hP : P.PresentsBy K s) {u v : Fin (P.c + 1)} {σ : ℝ}
    (hσ : σ ∈ Icc (s u) (s v)) :
    (∃ w ∈ Icc u v, K.height 0 σ ≤ K.height 0 (s w)) ∧
      ∃ w ∈ Icc u v, K.height 0 (s w) ≤ K.height 0 σ := by
  classical
  have huv : u ≤ v := hP.strictMono.le_iff_le.1 (hσ.1.trans hσ.2)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => u ≤ j ∧ j ≤ v ∧ s j ≤ σ) id
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, huv, hσ.1⟩⟩
  obtain ⟨huj, hjv, hjσ⟩ := (Finset.mem_filter.1 hj).2
  rcases hjv.eq_or_lt with rfl | hlt
  · rw [le_antisymm hσ.2 hjσ]
    exact ⟨⟨j, ⟨huj, le_rfl⟩, le_rfl⟩, ⟨j, ⟨huj, le_rfl⟩, le_rfl⟩⟩
  · obtain ⟨e, rfl⟩ : ∃ e : Fin P.c, e.castSucc = j :=
      ⟨j.castPred (hlt.trans_le (Fin.le_last v)).ne, Fin.castSucc_castPred _ _⟩
    have hev : e.succ ≤ v := Fin.castSucc_lt_iff_succ_le.1 hlt
    have hue : u ≤ e.succ := huj.trans Fin.castSucc_lt_succ.le
    have hσe : σ ∈ Icc (s e.castSucc) (s e.succ) := ⟨hjσ, not_lt.1 fun h' =>
      (hmax e.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hue, hev, h'.le⟩)).not_gt
        Fin.castSucc_lt_succ⟩
    have he₀ : e.castSucc ∈ Icc u v := ⟨huj, hlt.le⟩
    have he₁ : e.succ ∈ Icc u v := ⟨hue, hev⟩
    have hl := left_mem_Icc.2 (hσe.1.trans hσe.2)
    have hr := right_mem_Icc.2 (hσe.1.trans hσe.2)
    cases he : P.up e
    · have hm := (hP.strictAntiOn_height he).antitoneOn
      exact ⟨⟨_, he₀, hm hl hσe hσe.1⟩, ⟨_, he₁, hm hσe hr hσe.2⟩⟩
    · have hm := (hP.strictMonoOn_height he).monotoneOn
      exact ⟨⟨_, he₁, hm hσe hr hσe.2⟩, ⟨_, he₀, hm hl hσe hσe.1⟩⟩

/-- A preconnected set of an arc that contains both ends is the whole arc. -/
theorem arc_subset_of_isPreconnected (T : TangleB m 0) (i : Fin m) {D : Set (ℝ × ℝ × ℝ)}
    (hD : IsPreconnected D) (hsub : D ⊆ T.arc i '' Icc 0 1) (h0 : T.arc i 0 ∈ D)
    (h1 : T.arc i 1 ∈ D) : T.arc i '' Icc 0 1 ⊆ D := by
  rintro _ ⟨r, hr, rfl⟩
  by_contra hnot
  have hc := (T.arc_contDiff i).continuous
  obtain ⟨x, hxD, hxA, hxB⟩ := isPreconnected_closed_iff.1 hD _ _
    (isCompact_Icc.image hc).isClosed (isCompact_Icc.image hc).isClosed
    (fun x hx => by
      obtain ⟨r', hr', rfl⟩ := hsub hx
      exact (le_total r' r).imp (fun h' => mem_image_of_mem _ ⟨hr'.1, h'⟩)
        fun h' => mem_image_of_mem _ ⟨h', hr'.2⟩)
    ⟨_, h0, 0, ⟨le_rfl, hr.1⟩, rfl⟩ ⟨_, h1, 1, ⟨hr.2, le_rfl⟩, rfl⟩
  obtain ⟨r₁, hr₁, rfl⟩ := hxA
  obtain ⟨r₂, hr₂, he⟩ := hxB
  have := (T.arc_injective i i r₂ ⟨hr.1.trans hr₂.1, hr₂.2⟩ r₁ ⟨hr₁.1, hr₁.2.trans hr.2⟩ he).2
  obtain rfl : r₁ = r := le_antisymm hr₁.2 (this ▸ hr₂.1)
  exact hnot hxD

variable {T : TangleB m 0} {p : Fin m → ℝ} {M : StringPicture m} {S : ℝ} {K : Link3 m}

/-- **A component of the closure behind the strings.** -/
theorem exists_window (hp : T.IsStringLink p) (hMT : M.Presents T)
    (hM : M.IsMorseLike T.height fun i => (p i : ℂ)) (hS : 1 ≤ S)
    (hK : ((insertFamily M T.height 1 (behindFamily (fun i => (p i : ℂ)) S) fun _ => 1).pic
      0).Presents K) (i : Fin m) :
    ∃ a b τ₁ τ₂, IsWindow T p M i S (fun t => TangleB.spaceEquiv.symm (K i t)) a b τ₁ τ₂ := by
  classical
  set F := behindFamily (fun i => (p i : ℂ)) S with hFdef
  set G := insertFamily M T.height 1 F fun _ => 1 with hGdef
  obtain ⟨P, num, s, hA, hP⟩ := LinkPicture.presents_iff.1 hK
  obtain ⟨aT, bT, hT⟩ := StringPicture.presents_iff.1 hMT
  have hh := T.height_pos
  have hi := hP i
  have hsm := hi.strictMono
  have hinj : Function.Injective fun i => ((p i : ℂ)).re := fun j k he => by
    have he' : p j = p k := by simpa using he
    exact (T.arc_injective j k 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      (by rw [(hp.2 j).1, (hp.2 k).1, he'])).1
  have hF : IsCarrier F 1 (fun i => (p i : ℂ)) 0 (fun _ => 1) univ :=
    isCarrier_behindFamily hinj (fun _ => by simp) (zero_lt_one.trans_le hS)
      (zero_lt_one.trans_le hS) univ
  have hu : (0 : ℝ) ∈ (univ : Set ℝ) := trivial
  set z : ℝ → ℝ := (K.component i).height 0 with hz
  set γ : ℝ → ℝ × ℝ × ℝ := fun t => TangleB.spaceEquiv.symm (K i t) with hγ
  have hzγ : height γ = z := rfl
  have hγc : Continuous γ :=
    TangleB.spaceEquiv.symm.continuous.comp (K.contDiff i).continuous
  -- the edges of the component
  set E : Fin (P i).c → Fin (M.c + m) := fun j => num ⟨i, j⟩ with hE
  have hlist : (List.finRange (P i).c).map E = insertOrder M.strand i := (hA.order i).symm
  obtain ⟨x₀, hx₀, hx₀i⟩ := hM.exists_isFirst i
  set L := strandList M.strand i with hL
  have hlen : (P i).c = L.length + 1 := by
    simpa [insertOrder] using congrArg List.length hlist
  have hpos : 0 < L.length := List.length_pos_of_mem (mem_strandList.mpr hx₀i)
  set jr : Fin (P i).c := ⟨L.length, by omega⟩ with hjr
  set j₀ : Fin (P i).c := ⟨0, by omega⟩ with hj₀
  have hEr : E jr = Fin.natAdd M.c i := by
    have h1 : ((List.finRange (P i).c).map E)[L.length]'(by simp [hlen]) =
        (insertOrder M.strand i)[L.length]'(by simp [insertOrder, hL]) :=
      List.getElem_of_eq hlist _
    simpa [insertOrder, hL, hjr] using h1
  have hE0 : E j₀ = Fin.castAdd m x₀ := by
    have h1 : ((List.finRange (P i).c).map E)[0]'(by simp [hlen]) =
        (insertOrder M.strand i)[0]'(by simp [insertOrder]) :=
      List.getElem_of_eq hlist _
    have h2 : L.head? = some x₀ := hL ▸ hx₀i ▸ head?_strandList hM hx₀
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 h2
    simpa [insertOrder, ← hL, hl, hj₀] using h1
  obtain ⟨xl, hxl, hxli⟩ : ∃ x, ¬ M.IsTip x ∧ M.strand x = i := hM.exists_not_isTip i
  have hEinj : Function.Injective E := fun j k he => by simpa [hE] using num.injective he
  obtain ⟨jN, hEN⟩ : ∃ j, E j = Fin.castAdd m xl := by
    obtain ⟨⟨i', j⟩, hj⟩ := num.surjective (Fin.castAdd m xl : Fin (M.c + m))
    have h1 := hA.comp ⟨i', j⟩
    rw [hj] at h1
    obtain rfl : i' = i := by
      have h2 : G.comp (Fin.castAdd m xl) = i' := h1
      simpa [G, insertFamily, insertComp, hxli] using h2.symm
    exact ⟨j, hj⟩
  have hclass : ∀ j, j = jr ∨ (j ≠ jr ∧ ∃ x, M.strand x = i ∧ E j = Fin.castAdd m x ∧
      (M.IsFirst x → j = j₀) ∧ (¬ M.IsTip x → j = jN)) := by
    intro j
    have hcomp : insertComp M.strand (E j) = i := hA.comp ⟨i, j⟩
    obtain ⟨e, he⟩ : ∃ e, e = E j := ⟨_, rfl⟩
    induction e using Fin.addCases with
    | left x =>
      rw [← he, insertComp, Fin.addCases_left] at hcomp
      refine Or.inr ⟨fun hc => ?_, x, hcomp, he.symm, fun hf => ?_, fun hl => ?_⟩
      · rw [hc, hEr] at he
        have := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · by_contra hne
        exact hM.strand_ne_of_isFirst hf hx₀
          (fun hc => hne (hEinj (by rw [← he, hE0, hc]))) (hcomp.trans hx₀i.symm)
      · by_contra hne
        exact hM.strand_ne_of_not_isTip hl hxl
          (fun hc => hne (hEinj (by rw [← he, hEN, hc]))) (hcomp.trans hxli.symm)
    | right k =>
      rw [← he, insertComp, Fin.addCases_right] at hcomp
      exact Or.inl (hEinj (by rw [← he, hEr]; exact congrArg _ hcomp))
  have hjN : (jN : ℕ) + 1 = L.length := by
    have h1 := hA.succ_apply ⟨i, jN⟩
    have h2 : G.succ (E jN) = Fin.natAdd M.c i := by
      rw [hEN, ← hxli]
      exact succ_insert_last hM hxl
    have h3 : E ((P i).succ jN) = Fin.natAdd M.c i := h1.symm.trans h2
    have h4 : ((P i).succ jN : ℕ) = L.length := by
      rw [hEinj (h3.trans hEr.symm)]
    have h5 : ((P i).succ jN : ℕ) = ((jN : ℕ) + 1) % (P i).c := val_finRotate jN
    replace h5 : L.length = ((jN : ℕ) + 1) % (L.length + 1) := by rw [← hlen, ← h5, h4]
    rcases Nat.lt_or_ge ((jN : ℕ) + 1) (L.length + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h5
      exact h5.symm
    · have : (jN : ℕ) + 1 = L.length + 1 := by have := jN.isLt; omega
      rw [this, Nat.mod_self] at h5
      omega
  -- the critical values
  have hH : 2 ≤ F.H i 0 := hF.two_le 0 hu i
  have hlevel : ∀ j, z (s i j.succ) = (G.pic 0).tipLevel (E j) := fun j =>
    (height_eq_tipLevel hi j).trans (hA.tipLevel_apply ⟨i, j⟩).symm
  have htop : z (s i jr.succ) = F.H i 0 := by
    rw [hlevel, hEr]
    exact tipLevel_insert_natAdd 0 i
  have hz0 : z (s i j₀.castSucc) = F.H i 0 := by
    rw [show j₀.castSucc = 0 from Fin.ext rfl,
      ← show z (s i 0 + 2 * π) = z (s i 0) from (K.component i).periodic_height 0 (s i 0),
      ← hi.last, show Fin.last (P i).c = jr.succ from Fin.ext (by simp [hjr, hlen]), htop]
  have hzb : z (s i jN.succ) = -F.H i 0 := by
    rw [hlevel, hEN, tipLevel_insert_last hM 0 hxl, hxli]
    rfl
  have hjrN : jr.castSucc = jN.succ := Fin.ext (by simp [hjr, hjN])
  have hcrit : ∀ w : Fin ((P i).c + 1), j₀.succ ≤ w → w ≤ jr.castSucc →
      (w = jr.castSucc ∧ z (s i w) = -F.H i 0) ∨
        (w < jr.castSucc ∧ ∃ x, M.IsTip x ∧ z (s i w) = innerLevel M T.height x) := by
    intro w h1 h2
    rcases h2.eq_or_lt with h2' | h2'
    · exact Or.inl ⟨h2', by rw [h2', hjrN, hzb]⟩
    · have hw0 : w ≠ 0 := (lt_of_lt_of_le (Fin.succ_pos _) h1).ne'
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hw0
      rcases hclass j with rfl | ⟨-, x, -, hx, -, hlast⟩
      · exact absurd h2' (by simp [Fin.lt_def])
      · have hx' : M.IsTip x := by
          by_contra hn
          rw [hlast hn, hjrN] at h2'
          exact lt_irrefl _ h2'
        exact Or.inr ⟨h2', x, hx', by
          rw [hlevel, hx]; exact tipLevel_insert_castAdd hM 0 hx'⟩
  have hlvl : ∀ x, M.IsTip x → innerLevel M T.height x ∈ Ioo (-1 / 6 : ℝ) (1 / 6) := fun x hx =>
    windowLevel_mem_Ioo (hM.tipLevel_mem x hx)
  -- the two crossings
  have hup0 : (P i).up j₀ = false := by
    rw [← hA.up ⟨i, j₀⟩, show num ⟨i, j₀⟩ = Fin.castAdd m x₀ from hE0]
    show insertUp M.up (Fin.castAdd m x₀) = false
    rw [insertUp, Fin.addCases_left, (hM.first x₀ hx₀).1]
  have hupN : (P i).up jN = false := by
    rw [← hA.up ⟨i, jN⟩, show num ⟨i, jN⟩ = Fin.castAdd m xl from hEN]
    show insertUp M.up (Fin.castAdd m xl) = false
    rw [insertUp, Fin.addCases_left, (hM.last xl hxl).1]
  have hupr : (P i).up jr = true := by
    rw [← hA.up ⟨i, jr⟩, show num ⟨i, jr⟩ = Fin.natAdd M.c i from hEr]
    show insertUp M.up (Fin.natAdd M.c i) = true
    rw [insertUp, Fin.addCases_right]
  have hz1 : z (s i j₀.succ) ≤ 1 / 6 := by
    rcases hcrit j₀.succ le_rfl (Fin.succ_le_castSucc_iff.2 (Fin.mk_lt_mk.2 hpos)) with
      ⟨-, e⟩ | ⟨-, x, hx, e⟩
    · linarith
    · linarith [(hlvl x hx).2]
  have hzN : -1 / 6 ≤ z (s i jN.castSucc) := by
    rcases Nat.eq_zero_or_pos (jN : ℕ) with h0 | h0
    · rw [show jN.castSucc = j₀.castSucc from Fin.ext h0, hz0]
      linarith
    · rcases hcrit jN.castSucc (Fin.succ_le_castSucc_iff.2 (Fin.mk_lt_mk.2 h0))
        (Fin.castSucc_le_castSucc_iff.2 (Fin.mk_le_mk.2 (by omega : (jN : ℕ) ≤ L.length)))
        with ⟨e, -⟩ | ⟨-, x, hx, e⟩
      · exact absurd (congrArg Fin.val e) (by simp [hjr]; omega)
      · linarith [(hlvl x hx).1]
  have hanti0 := hi.strictAntiOn_height hup0
  have hantiN := hi.strictAntiOn_height hupN
  have hcomp : Continuous z := ((K.component i).contDiff_height 0).continuous
  obtain ⟨a, ha, hza⟩ := intermediate_value_Ioo' (hsm Fin.castSucc_lt_succ).le
    hcomp.continuousOn (show (1 / 5 : ℝ) ∈ Ioo (z (s i j₀.succ)) (z (s i j₀.castSucc)) from
      ⟨by linarith, by linarith [hz0.symm.le, hz0.le]⟩)
  obtain ⟨b, hb, hzb'⟩ := intermediate_value_Ioo' (hsm Fin.castSucc_lt_succ).le
    hcomp.continuousOn (show (-(1 / 5) : ℝ) ∈ Ioo (z (s i jN.succ)) (z (s i jN.castSucc)) from
      ⟨by linarith, by linarith⟩)
  have hab : a < b := by
    rcases Nat.eq_zero_or_pos (jN : ℕ) with h0 | h0
    · obtain rfl : jN = j₀ := Fin.ext h0
      refine not_le.1 fun h' => ?_
      have := hanti0.antitoneOn (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) h'
      linarith
    · exact (ha.2.trans_le (hsm.monotone
        (Fin.succ_le_castSucc_iff.2 (Fin.mk_lt_mk.2 h0)))).trans hb.1
  have hsr : s i jN.succ = s i jr.castSucc := by rw [hjrN]
  have hlastr : s i jr.succ = s i j₀.castSucc + 2 * π := by
    rw [show jr.succ = Fin.last (P i).c from Fin.ext (by simp [hjr, hlen]), hi.last,
      show j₀.castSucc = 0 from Fin.ext rfl]
  have hτ : s i jr.castSucc < s i jr.succ := hsm Fin.castSucc_lt_succ
  have hab' : Icc a b ⊆ Icc (s i j₀.castSucc) (s i jr.castSucc) :=
    Icc_subset_Icc ha.1.le (hsr ▸ hb.2.le)
  -- the height between the crossings
  have hupper : ∀ t ∈ Icc (s i j₀.succ) (s i jr.castSucc),
      (∃ x, M.IsTip x ∧ z t ≤ innerLevel M T.height x) ∨ z t ≤ -2 := by
    intro t ht
    obtain ⟨⟨w, hw, hle⟩, -⟩ := exists_critical_bound hi ht
    rcases hcrit w hw.1 hw.2 with ⟨-, e⟩ | ⟨-, x, hx, e⟩
    · exact Or.inr (by linarith [hle.trans e.le])
    · exact Or.inl ⟨x, hx, hle.trans e.le⟩
  have hlower : ∀ t ∈ Icc (s i j₀.castSucc) (s i jN.castSucc),
      (∃ x, M.IsTip x ∧ innerLevel M T.height x ≤ z t) ∨ 2 ≤ z t := by
    intro t ht
    obtain ⟨-, ⟨w, hw, hle⟩⟩ := exists_critical_bound hi ht
    rcases hw.1.eq_or_lt with rfl | hw1
    · exact Or.inr (hH.trans (hz0.symm.le.trans hle))
    · rcases hcrit w (Fin.castSucc_lt_iff_succ_le.1 hw1)
        (hw.2.trans (hjrN ▸ Fin.castSucc_lt_succ.le)) with ⟨e, -⟩ | ⟨-, x, hx, e⟩
      · rw [e, hjrN] at hw
        exact absurd hw.2 Fin.castSucc_lt_succ.not_ge
      · exact Or.inl ⟨x, hx, e.symm.le.trans hle⟩
  have hfirst : ∀ t ∈ Icc a b, z t ≤ 1 / 5 ∧
      ((∀ x, M.IsTip x → innerLevel M T.height x < z t) → t ∈ Ioo (s i j₀.castSucc) (s i j₀.succ))
      := by
    intro t ht
    rcases lt_or_ge t (s i j₀.succ) with h' | h'
    · have hm : t ∈ Icc (s i j₀.castSucc) (s i j₀.succ) := ⟨ha.1.le.trans ht.1, h'.le⟩
      exact ⟨hza ▸ hanti0.antitoneOn (Ioo_subset_Icc_self ha) hm ht.1,
        fun _ => ⟨ha.1.trans_le ht.1, h'⟩⟩
    · have hcase := hupper t ⟨h', (hab' ht).2⟩
      refine ⟨?_, fun hall => ?_⟩
      · rcases hcase with ⟨x, hx, hle⟩ | hle
        · linarith [(hlvl x hx).2]
        · linarith
      · rcases hcase with ⟨x, hx, hle⟩ | hle
        · linarith [hall x hx]
        · exfalso
          rcases lt_or_ge t (s i jN.castSucc) with h'' | h''
          · rcases hlower t ⟨(hab' ht).1, h''.le⟩ with ⟨x, hx, hle'⟩ | hle'
            · linarith [(hlvl x hx).1]
            · linarith
          · have := hantiN.antitoneOn
              (⟨h'', ht.2.trans hb.2.le⟩ : t ∈ Icc (s i jN.castSucc) (s i jN.succ))
              (Ioo_subset_Icc_self hb) ht.2
            linarith
  have hlastN : ∀ t ∈ Icc a b, -(1 / 5) ≤ z t ∧
      ((∀ x, M.IsTip x → z t < innerLevel M T.height x) → t ∈ Ioo (s i jN.castSucc) (s i jN.succ))
      := by
    intro t ht
    rcases lt_or_ge (s i jN.castSucc) t with h' | h'
    · have hm : t ∈ Icc (s i jN.castSucc) (s i jN.succ) := ⟨h'.le, ht.2.trans hb.2.le⟩
      exact ⟨hzb' ▸ hantiN.antitoneOn hm (Ioo_subset_Icc_self hb) ht.2,
        fun _ => ⟨h', ht.2.trans_lt hb.2⟩⟩
    · have hcase := hlower t ⟨(hab' ht).1, h'⟩
      refine ⟨?_, fun hall => ?_⟩
      · rcases hcase with ⟨x, hx, hle⟩ | hle
        · linarith [(hlvl x hx).1]
        · linarith
      · rcases hcase with ⟨x, hx, hle⟩ | hle
        · linarith [hall x hx]
        · linarith [(hfirst t ht).1]
  -- the positions
  have hpl : ∀ j, ∀ t ∈ Ioo (s i j.castSucc) (s i j.succ),
      G.pos (E j) 0 (z t) = ⟨(γ t).1, (γ t).2.1⟩ := fun j t ht =>
    (congrFun (hA.pos ⟨i, j⟩) _).trans (hi.pos j t ht)
  have halive : ∀ j, ∀ t ∈ Ioo (s i j.castSucc) (s i j.succ), (G.pic 0).Alive (E j) (z t) :=
    fun j t ht => (hA.alive_iff ⟨i, j⟩ _).2 (hi.alive_height ht)
  have hre : ∀ (q : Fin (2 * m)) (v : ℝ), ((F.datum 0).pos q v).re = p (slot q) := by
    intro q v
    simp [hFdef, Kontsevich.Plat.slot_partner, Kontsevich.Plat.Datum.pos,
      Kontsevich.Plat.DatumFamily.datum, behindFamily, re_behindPlace]
  have hnear : ∀ x, M.strand x = i → ∀ t : ℝ, |t| ≤ 1 / 4 → t ∉ Ioo (-1 / 6 : ℝ) (1 / 6) →
      G.pos (Fin.castAdd m x) 0 t = (p i : ℂ) := by
    intro x hx t ht hn
    simp only [G, insertFamily, Fin.addCases_left]
    rw [if_neg hn, Equiv.Perm.one_apply, hF.pos_eq_Z hu _ (abs_le.1 ht)]
    have := hF.inner 0 hu (M.strand x) t (abs_le.1 ht)
    simpa [hx] using this
  have hplane : ∀ j, ∀ t ∈ Ioo (s i j.castSucc) (s i j.succ), z t ∉ Ioo (-1 / 6 : ℝ) (1 / 6) ∨
      j = jr → (γ t).1 = p i := by
    intro j t ht hcase
    have e := congrArg Complex.re (hpl j t ht)
    refine (Eq.symm e).trans ?_
    rcases hclass j with rfl | ⟨hne, x, hxi, hx, -⟩
    · rw [hEr]
      simp only [G, insertFamily, Fin.addCases_right]
      rw [hre]
      simp
    · rw [hx]
      simp only [G, insertFamily, Fin.addCases_left]
      rw [if_neg (hcase.resolve_right hne), hre]
      simp [hxi]
  have himage : ∀ t ∈ Icc a b, squashed T.height (γ t) ∈ T.arc i '' Icc 0 1 := by
    have hclosed : IsClosed (Icc a b ∩ (fun t => squashed T.height (γ t)) ⁻¹'
        (T.arc i '' Icc 0 1)) :=
      isClosed_Icc.inter ((isCompact_Icc.image (T.arc_contDiff i).continuous).isClosed.preimage
        ((continuous_squashed _).comp hγc))
    have hdense : Dense (range (s i))ᶜ := (Set.finite_range (s i)).countable.dense_compl ℝ
    have hsub : Ioo a b ∩ (range (s i))ᶜ ⊆ Icc a b ∩ (fun t => squashed T.height (γ t)) ⁻¹'
        (T.arc i '' Icc 0 1) := by
      rintro t ⟨ht, hns⟩
      refine ⟨Ioo_subset_Icc_self ht, ?_⟩
      have htI := Ioo_subset_Icc_self ht
      obtain ⟨j, hj, hjn⟩ : ∃ j, t ∈ Ioo (s i j.castSucc) (s i j.succ) ∧ j ≠ jr := by
        obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun w => s i w ≤ t) id
          ⟨j₀.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hab' htI).1⟩⟩
        have hwt := (Finset.mem_filter.1 hw).2
        have hwr : w < jr.castSucc := hsm.lt_iff_lt.1
          ((hwt.trans_lt ht.2).trans_le (hsr ▸ hb.2.le))
        obtain ⟨j, rfl⟩ : ∃ j : Fin (P i).c, j.castSucc = w :=
          ⟨w.castPred (hwr.trans_le (Fin.le_last _)).ne, Fin.castSucc_castPred _ _⟩
        refine ⟨j, ⟨lt_of_le_of_ne hwt fun he => hns ⟨_, he⟩, not_le.1 fun h' => ?_⟩,
          fun he => lt_irrefl _ (he ▸ hwr)⟩
        exact (hmax j.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).not_gt
          Fin.castSucc_lt_succ
      obtain rfl | ⟨-, x, hxi, hx, hxf, hxl'⟩ := hclass j
      · exact absurd rfl hjn
      have hb5 : -(1 / 5) ≤ z t ∧ z t ≤ 1 / 5 := ⟨(hlastN t htI).1, (hfirst t htI).1⟩
      have hal := halive j t hj
      rw [hx] at hal
      have e := hpl j t hj
      rw [hx] at e
      show (((γ t).1, (γ t).2.1, squash T.height (z t)) : ℝ × ℝ × ℝ) ∈ T.arc i '' Icc 0 1
      by_cases hw : z t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)
      · obtain ⟨r, hr, hr'⟩ := hT.exists_mem_Ioo_arcHeight_eq
          ((alive_insert_iff hM hh hF hu x hw).1 hal)
        have e' := hT.pos x r hr
        rw [hr'] at e'
        simp only [G, insertFamily, Fin.addCases_left, if_pos hw, one_smul] at e
        rw [e'] at e
        refine ⟨r, ⟨(hT.mem x).1.trans hr.1.le, hr.2.le.trans (hT.mem x).2.2⟩, ?_⟩
        rw [← hr', ← hxi]
        exact Prod.ext (congrArg Complex.re e) (Prod.ext (congrArg Complex.im e) rfl)
      · rw [hnear x hxi _ (abs_le.2 ⟨by linarith [hb5.1], by linarith [hb5.2]⟩) hw] at e
        have e1 : (γ t).1 = p i := by simpa using (congrArg Complex.re e).symm
        have e2 : (γ t).2.1 = 0 := by simpa using (congrArg Complex.im e).symm
        rw [e1, e2]
        rcases le_or_gt (1 / 6 : ℝ) (z t) with h' | h'
        · exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [squash_of_ge _ h', (hp.2 i).1]⟩
        · have h'' : z t ≤ -1 / 6 := not_lt.1 fun h'' => hw ⟨h'', h'⟩
          exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [squash_of_le _ h'', (hp.2 i).2]⟩
    intro t ht
    have h1 : Icc a b ⊆ closure (Ioo a b ∩ (range (s i))ᶜ) := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (hdense.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    exact ((closure_minimal hsub hclosed) (h1 ht)).2
  have hend : ∀ t ∈ Icc a b, z t ∉ Ioo (-1 / 6 : ℝ) (1 / 6) → (γ t).1 = p i ∧ (γ t).2.1 = 0 := by
    intro t ht hn
    obtain ⟨r, hr, he⟩ := himage t ht
    have hz' : T.arcHeight i r = squash T.height (z t) := congrArg (fun q => q.2.2) he
    have hr01 : r = 0 ∨ r = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨-, -, -, -, h5, h6⟩ := T.arc_mem_openBox i r
        ⟨lt_of_le_of_ne hr.1 hcon.1.symm, lt_of_le_of_ne hr.2 hcon.2⟩
      rcases le_or_gt (1 / 6 : ℝ) (z t) with h' | h'
      · rw [squash_of_ge _ h'] at hz'
        exact h6.ne hz'
      · rw [squash_of_le _ (not_lt.1 fun h'' => hn ⟨h'', h'⟩)] at hz'
        exact h5.ne' hz'
    have h1 : (γ t).1 = (T.arc i r).1 := (congrArg Prod.fst he).symm
    have h2 : (γ t).2.1 = (T.arc i r).2.1 := (congrArg (fun q => q.2.1) he).symm
    rcases hr01 with rfl | rfl <;> simp [h1, h2, hp.2 i]
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hγa : γ a = (p i, 0, 1 / 5) := by
    obtain ⟨e1, e2⟩ := hend a haI fun h' => by linarith [h'.2]
    exact Prod.ext e1 (Prod.ext e2 hza)
  have hγb : γ b = (p i, 0, -(1 / 5)) := by
    obtain ⟨e1, e2⟩ := hend b hbI fun h' => by linarith [h'.1]
    exact Prod.ext e1 (Prod.ext e2 hzb')
  have hvert : ∀ j t₀, j ≠ jr → t₀ ∈ Ioo (s i j.castSucc) (s i j.succ) →
      1 / 6 < |z t₀| → |z t₀| < 1 / 4 → ∀ᶠ t in 𝓝 t₀, (γ t).1 = p i ∧ (γ t).2.1 = 0 := by
    intro j t₀ hj ht₀ h1 h2
    filter_upwards [isOpen_Ioo.mem_nhds ht₀,
      (continuous_abs.comp hcomp).continuousAt.eventually_const_lt h1,
      (continuous_abs.comp hcomp).continuousAt.eventually_lt_const h2] with t ht h1' h2'
    rcases hclass j with rfl | ⟨-, x, hxi, hx, -⟩
    · exact absurd rfl hj
    have e := hpl j t ht
    rw [hx, hnear x hxi _ h2'.le
      (fun h' => absurd h1' (not_lt.2 (abs_le.2 ⟨by linarith [h'.1], h'.2.le⟩)))] at e
    exact ⟨by simpa using (congrArg Complex.re e).symm,
      by simpa using (congrArg Complex.im e).symm⟩
  have hj0r : j₀ ≠ jr := fun h' => hpos.ne (congrArg Fin.val h')
  have hjNr : jN ≠ jr := fun h' => by
    have := congrArg Fin.val h'
    simp only [hjr] at this
    omega
  have hper : ∀ t, γ (t - 2 * π) = γ t := fun t => by
    simp only [hγ]
    rw [Function.Periodic.sub_eq (K.periodic i)]
  have hperz : ∀ t, deriv z (t - 2 * π) = deriv z t := fun t =>
    (Invariance.periodic_deriv_height (K.component i)).sub_eq t
  -- the returning part
  have hplane' : ∀ j u v, Icc u v ⊆ Icc (s i j.castSucc) (s i j.succ) → u < v →
      (∀ t ∈ Ioo u v, z t ∉ Ioo (-1 / 6 : ℝ) (1 / 6) ∨ j = jr) →
      ∀ t ∈ Icc u v, (γ t).1 = p i := by
    intro j u v hsub huv hcase t ht
    have hcl : IsClosed {t | (γ t).1 = p i} :=
      isClosed_eq (continuous_fst.comp hγc) continuous_const
    have hsub' : Ioo u v ⊆ {t | (γ t).1 = p i} := fun x hx => by
      have hx' := hsub (Ioo_subset_Icc_self hx)
      refine hplane j x ⟨lt_of_le_of_ne hx'.1 fun he => ?_, lt_of_le_of_ne hx'.2 fun he => ?_⟩
        (hcase x hx)
      · linarith [(hsub (left_mem_Icc.2 huv.le)).1, hx.1]
      · linarith [(hsub (right_mem_Icc.2 huv.le)).2, hx.2]
    have := closure_minimal hsub' hcl
    rw [closure_Ioo huv.ne] at this
    exact this ht
  have hbelow : ∀ t ∈ Ioc b (s i jr.castSucc), z t < -(1 / 5) := fun t ht => hzb' ▸
    hantiN (Ioo_subset_Icc_self hb) ⟨hb.1.le.trans ht.1.le, hsr ▸ ht.2⟩ ht.1
  have habove : ∀ t ∈ Ico (s i j₀.castSucc) a, 1 / 5 < z t := fun t ht => hza ▸
    hanti0 ⟨ht.1, ht.2.le.trans ha.2.le⟩ (Ioo_subset_Icc_self ha) ht.2
  have hzper : ∀ t, z (t - 2 * π) = z t := fun t => congrArg (fun q => q.2.2) (hper t)
  refine ⟨a, b, s i jr.castSucc, s i jr.succ, hab, hsr ▸ hb.2, hτ, by linarith [ha.1], hγa, hγb,
    ⟨⟨hi.deriv_height_neg hup0 ha, hvert j₀ a hj0r ha (by rw [hza]; norm_num)
        (by rw [hza]; norm_num)⟩,
      ⟨hi.deriv_height_neg hupN hb, hvert jN b hjNr hb (by rw [hzb']; norm_num)
        (by rw [hzb']; norm_num)⟩⟩,
    fun t ht => ?_, fun t ht => ?_,
    fun t ht => hi.deriv_height_neg hupN ⟨hb.1.trans ht.1, hsr ▸ ht.2⟩,
    fun t ht => hi.deriv_height_pos hupr ht, fun t ht => ?_, hbelow, fun t ht => ?_,
    fun t ht hzt => ?_, ?_, fun t ht hcase => ?_⟩
  · have htI := Ioo_subset_Icc_self ht
    have h1 : -(1 / 5) < z t ∧ z t < 1 / 5 := by
      constructor
      · refine lt_of_le_of_ne (hlastN t htI).1 fun he => ?_
        have hm : t ∈ Ioo (s i jN.castSucc) (s i jN.succ) := (hlastN t htI).2 fun x hx => by
          linarith [(hlvl x hx).1]
        exact ht.2.ne (hi.injOn_height jN hm hb (he.symm.trans hzb'.symm))
      · refine lt_of_le_of_ne (hfirst t htI).1 fun he => ?_
        have hm : t ∈ Ioo (s i j₀.castSucc) (s i j₀.succ) := (hfirst t htI).2 fun x hx => by
          linarith [(hlvl x hx).2]
        exact ht.1.ne' (hi.injOn_height j₀ hm ha (he.trans hza.symm))
    obtain ⟨r, hr, he⟩ := himage t htI
    have e1 : (γ t).1 = (T.arc i r).1 := (congrArg Prod.fst he).symm
    have e2 : (γ t).2.1 = (T.arc i r).2.1 := (congrArg (fun q => q.2.1) he).symm
    refine ⟨h1, ?_⟩
    rw [e1, e2]
    rcases hr.1.eq_or_lt with rfl | hr0
    · have := T.arc_zero_mem i
      rw [(hp.2 i).1, hp.1] at this
      rw [(hp.2 i).1]
      exact ⟨⟨this.1, this.2.1⟩, by norm_num⟩
    rcases hr.2.eq_or_lt with rfl | hr1
    · have := T.arc_one_mem i
      rw [(hp.2 i).2, hp.1] at this
      rw [(hp.2 i).2]
      exact ⟨⟨this.1, this.2.1⟩, by norm_num⟩
    obtain ⟨g1, g2, g3, g4, -, -⟩ := T.arc_mem_openBox i r ⟨hr0, hr1⟩
    exact ⟨⟨g1, hp.1 ▸ g2⟩, g3, g4⟩
  · rcases le_or_gt t (s i jr.castSucc) with h1 | h1
    · exact hplane' jN b (s i jr.castSucc) (Icc_subset_Icc hb.1.le hsr.ge) (hsr ▸ hb.2)
        (fun x hx => Or.inl fun h' => by linarith [hbelow x ⟨hx.1, hx.2.le⟩, h'.1])
        t ⟨ht.1.le, h1⟩
    rcases le_or_gt t (s i jr.succ) with h2 | h2
    · exact hplane' jr _ _ Subset.rfl hτ (fun _ _ => Or.inr rfl) t ⟨h1.le, h2⟩
    · rw [← hper t]
      exact hplane' j₀ (s i j₀.castSucc) a (Icc_subset_Icc le_rfl ha.2.le) ha.1
        (fun x hx => Or.inl fun h' => by linarith [habove x ⟨hx.1.le, hx.2⟩, h'.2])
        _ ⟨by linarith, by linarith [ht.2]⟩
  · show deriv z t < 0
    rw [← hperz t]
    exact hi.deriv_height_neg hup0 ⟨by linarith [ht.1], by linarith [ht.2, ha.2]⟩
  · show 1 / 5 < z t
    rw [← hzper t]
    exact habove _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · replace hzt : z t ∈ Icc (-(1 / 5) : ℝ) (1 / 5) := hzt
    have htI : t ∈ Ioo (s i jr.castSucc) (s i jr.succ) := by
      refine ⟨not_le.1 fun h' => ?_, not_le.1 fun h' => ?_⟩
      · exact (hbelow t ⟨ht.1, h'⟩).not_ge hzt.1
      · have := habove (t - 2 * π) ⟨by linarith, by linarith [ht.2]⟩
        rw [hzper t] at this
        exact this.not_ge hzt.2
    have e := congrArg Complex.im (hpl jr t htI)
    rw [hEr] at e
    simp only [G, insertFamily, Fin.addCases_right, Equiv.Perm.one_apply] at e
    rw [hF.pos_eq_Z hu _ ⟨by linarith [hzt.1], by linarith [hzt.2]⟩] at e
    refine Eq.trans e.symm ?_
    simp [hFdef, behindFamily, behindPlace]
  · refine Subset.antisymm (image_subset_iff.2 himage) ?_
    refine arc_subset_of_isPreconnected T i
      (isPreconnected_Icc.image _ ((continuous_squashed _).comp hγc).continuousOn)
      (image_subset_iff.2 himage) ⟨a, haI, ?_⟩ ⟨b, hbI, ?_⟩
    · show squashed T.height (γ a) = _
      rw [hγa, (hp.2 i).1, squashed, squash_of_ge _ (by norm_num)]
    · show squashed T.height (γ b) = _
      rw [hγb, (hp.2 i).2, squashed, squash_of_le _ (by norm_num)]
  · rcases hcase with hcase | hcase
    · refine hi.deriv_height_neg hup0 ((hfirst t ht).2 fun x hx => not_le.1 fun h' => ?_)
      have := monotone_squash hh.le h'
      rw [squash_windowLevel (Ioo_subset_Icc_self (hM.tipLevel_mem x hx))] at this
      exact this.not_gt (hcase x hx)
    · refine hi.deriv_height_neg hupN ((hlastN t ht).2 fun x hx => not_le.1 fun h' => ?_)
      have := monotone_squash hh.le h'
      rw [squash_windowLevel (Ioo_subset_Icc_self (hM.tipLevel_mem x hx))] at this
      exact this.not_gt (hcase x hx)

end Aarhus.Closure

end
