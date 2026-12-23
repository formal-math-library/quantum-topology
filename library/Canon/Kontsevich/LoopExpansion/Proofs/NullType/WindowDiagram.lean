/-
The states of null claspers as tangles that differ in windows only.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SpatialWindows
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.StateBoxes
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.WindowEmbedding
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SphereToSpace
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.StateLink
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowArcs
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBand
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBox
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowColumn
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowLinks
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPerturbation
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPlace
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowStagger
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowWord
import Canon.Lemmas.Knot.Sphere

/-!
# The states of null claspers in one diagram

The cores of the states of null claspers and the knot are moved to tangles without arcs with one
shadow.  In a band of heights every node shows a window; the tangles differ in the depths of the
arcs of the windows alone, and in general position their words are those of the windows between
two common words.

## Main results

* `SkeinStructure.NullType.exists_windowTangles`
-/

open Set Function Real Filter
open scoped Manifold ContDiff Topology
open Metric (sphere)
open Autonomous.WordCat TangleB Clasper

noncomputable section

namespace SkeinStructure.NullType

/-- The arcs of a window stay in the inner box and near the origin. -/
theorem windowPlace_arc {σ : ℝ → ℝ} (hσ : StrictMono σ) (hσ0 : σ (-(33 / 25)) = -1)
    (hσ1 : σ (58 / 25) = 1) (k : Fin 3) (v : Bool) {t : ℝ} (hw : InWindow (nodeCore k t).2) :
    windowLift k (if v then 1 else 0) (nodeCore k t) ∈ innerBox ∧
      |windowPlace σ (windowLift k (if v then 1 else 0) (nodeCore k t)) 0| ≤ 2 ∧
      |windowPlace σ (windowLift k (if v then 1 else 0) (nodeCore k t)) 2| ≤ 1 ∧
      ‖windowPlace σ (windowLift k (if v then 1 else 0) (nodeCore k t))‖ ≤ 3 := by
  have hH' : windowHeight (nodeCore k t).2 ∈ Icc (-(133 / 100) : ℝ) (233 / 100) :=
    ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hs := (abs_windowSide_le_iff_inWindow hw.2).2 hw
  have hv : (if v then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases v <;> simp
  have hpin : windowLift k (if v then 1 else 0) (nodeCore k t) ∈ innerBox :=
    ⟨abs_windowLift_nodeCore_le k hv t, abs_windowSide_le_of_le hH' hs, hH'⟩
  have hH : |σ (windowHeight (windowLift k (if v then 1 else 0) (nodeCore k t)).2)| ≤ 1 := by
    rw [abs_le, ← hσ0, ← hσ1]
    exact ⟨hσ.monotone hw.2.1, hσ.monotone hw.2.2⟩
  obtain ⟨hx, hn⟩ := norm_windowPlace_le (σ := σ) hpin (hH.trans one_le_two)
  exact ⟨hpin, by simpa [windowPlace] using hx, by simpa [windowPlace, windowCoord] using hH, hn⟩

/-- **The windows of tangles with one shadow.**  Tangles with one shadow that show the arcs of
nodes in columns and nothing else irregular in a band have the words of windows there. -/
theorem exists_bandWindows {m k : ℕ} (T : (Fin m → Bool) → TangleB 0 k) (b₀ : Fin m → Bool)
    (hbox : ∀ b, (T b).width = (T b₀).width ∧ (T b).height = (T b₀).height)
    (hproj : ∀ b c t, proj ((T b).circle c t) = proj ((T b₀).circle c t))
    {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he : e₀ < e₁) (he₁ : e₁ < (T b₀).height)
    (o : Fin m → ℝ × ℝ × ℝ) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hlo : ∀ i, (o i).2.2 - η = e₀) (hhi : ∀ i, (o i).2.2 + η = e₁)
    (hwide : ∀ i, 0 < (o i).1 - 3 * η ∧ (o i).1 + 3 * η < (T b₀).width)
    (hsep : Pairwise fun i j => 12 * η < |(o i).1 - (o j).1|)
    (σ : Fin m → ℝ → ℝ) (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hσ' : ∀ i x, 0 < deriv (σ i) x) (hσs : ∀ i, Surjective (σ i))
    (hσ0 : ∀ i, σ i (-(33 / 25)) = -1) (hσ1 : ∀ i, σ i (58 / 25) = 1)
    (hord : ∀ i j, i < j → σ i (231 / 100) < σ j (-(131 / 100)))
    (core : Fin m → Fin 3 → Fin k)
    (hp : ∀ b i kk t, InWindow (nodeCore kk t).2 → (T b).circle (core i kk) (t / (2 * π)) =
      ((o i).1 + η * windowPlace (σ i) (windowLift kk (if b i then 1 else 0) (nodeCore kk t)) 0,
        (o i).2.1 + ζ * windowPlace (σ i) (windowLift kk (if b i then 1 else 0) (nodeCore kk t)) 1,
        (o i).2.2 + η * windowPlace (σ i) (windowLift kk (if b i then 1 else 0) (nodeCore kk t)) 2))
    (hc : ∀ c τ, ((T b₀).circle c τ).2.2 ∈ Icc e₀ e₁ →
      (∃ i kk, c = core i kk ∧ InWindow (nodeCore kk (2 * π * τ)).2) ∨
      ((deriv ((T b₀).circle c) τ).2.2 ≠ 0 ∧
        (∀ i, 6 * η < |((T b₀).circle c τ).1 - (o i).1|) ∧
        ∀ c' τ', proj ((T b₀).circle c' τ') = proj ((T b₀).circle c τ) →
          (T b₀).circle c' τ' = (T b₀).circle c τ)) :
    ∃ (W : Fin m → Window) (ζs : Fin m → ℝ),
      (∀ b, (T b).IsWordIn 0 (T b₀).width e₀ e₁ []
        (List.ofFn fun w => (W w).slabs (b w)).flatten) ∧
      (∀ w, ζs w ∈ Icc e₀ e₁ ∧
        (T b₀).IsLevelWord 0 (T b₀).width (ζs w) (W w).bot ∧
        (T b₀).IsWordIn 0 (T b₀).width e₀ (ζs w) []
          ((List.ofFn fun v => (W v).slabs (b₀ v)).take w).flatten ∧
        ∀ j : Fin 3, Kontsevich.Plat.IsPointAt (T b₀) (ζs w) (core w (![0, 2, 1] j))
          ((W w).left.length + j)) ∧
      Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
        (W j).left.length + 3 ≤ (W i).left.length := by
  have hmono : ∀ i, StrictMono (σ i) := fun i => strictMono_of_deriv_pos (hσ' i)
  have h2π : ∀ τ : ℝ, 2 * π * τ / (2 * π) = τ := fun τ => by field_simp
  have hinside : ∀ b i kk τ, InWindow (nodeCore kk (2 * π * τ)).2 →
      |((T b).circle (core i kk) τ).1 - (o i).1| ≤ 2 * η := fun b i kk τ hw => by
    have h := hp b i kk _ hw
    rw [h2π] at h
    rw [h]
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hη]
    nlinarith [(windowPlace_arc (hmono i) (hσ0 i) (hσ1 i) kk (b i) hw).2.1]
  have hcol : ∀ b i c τ, ((T b).circle c τ).2.2 ∈ Icc ((o i).2.2 - η) ((o i).2.2 + η) →
      |((T b).circle c τ).1 - (o i).1| ≤ 3 * η →
      ∃ kk, c = core i kk ∧ InWindow (nodeCore kk (2 * π * τ)).2 := by
    intro b i c τ hz hx
    have hp1 : ((T b).circle c τ).1 = ((T b₀).circle c τ).1 := (congrArg Prod.fst (hproj b c τ) :)
    have hp2 : ((T b).circle c τ).2.2 = ((T b₀).circle c τ).2.2 :=
      (congrArg Prod.snd (hproj b c τ) :)
    rw [hlo, hhi] at hz
    rcases hc c τ (by rwa [← hp2]) with ⟨i', kk, rfl, hw⟩ | ⟨-, hfar, -⟩
    · obtain rfl : i = i' := by
        by_contra hne
        have h := hinside b i' kk τ hw
        have h' := hsep hne
        have h'' := abs_sub_le (o i).1 ((T b).circle (core i' kk) τ).1 (o i').1
        rw [abs_sub_comm (o i).1 ((T b).circle (core i' kk) τ).1] at h''
        linarith
      exact ⟨kk, rfl, hw⟩
    · have h := hfar i
      rw [← hp1] at h
      linarith
  have hcolumn := fun b i => exists_windowColumn (T b) (core i) (b i) (o i) hη hζ
    ((hσ i).differentiable (by simp)) (hσ' i) (hσs i) (hσ0 i) (hσ1 i) (fun kk t => hp b i kk t)
    (fun j hj hz hx => by
      rcases hj with ⟨a, -⟩ | ⟨c, τ, rfl⟩
      · exact a.elim0
      obtain ⟨kk, rfl, hw⟩ := hcol b i c τ hz hx
      exact ⟨kk, _, hw, by rw [h2π]⟩)
  simp only [hlo, hhi] at hcolumn
  have hA : ∀ i, -1 < σ i (-(131 / 100)) ∧ σ i (-(131 / 100)) < σ i (231 / 100) ∧
      σ i (231 / 100) < 1 := fun i =>
    ⟨(hσ0 i).symm.trans_lt (hmono i (by norm_num)), hmono i (by norm_num),
      (hmono i (by norm_num)).trans_eq (hσ1 i)⟩
  have hband : IsColumnBand (T b₀) e₀ e₁ (3 * η) (fun i => (o i).1)
      (fun i => (o i).2.2 + η * σ i (-(131 / 100))) (fun i => (o i).2.2 + η * σ i (231 / 100))
      columnWindow :=
    { width_pos := by linarith
      band := ⟨he₀.le, he.le, he₁.le⟩
      column_mem := hwide
      disjoint := fun i j hij => by
        rcases lt_abs.1 (hsep hij) with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      height_mem := fun i => by
        obtain ⟨h1, h2, h3⟩ := hA i
        have := hlo i
        have := hhi i
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      stagger := fun i j hij => by
        have := hord i j hij
        have := hlo i
        have := hlo j
        nlinarith
      column := fun i => (hcolumn b₀ i).1
      outside := fun j hj hz hout => by
        rcases hj with ⟨a, -⟩ | ⟨c, τ, rfl⟩
        · exact a.elim0
        rcases hc c τ hz with ⟨i, kk, rfl, hw⟩ | ⟨hd, hfar, huniq⟩
        · refine absurd ?_ (hout i)
          have h := abs_le.1 (hinside b₀ i kk τ hw)
          exact ⟨by simp only; linarith [h.1], by simp only; linarith [h.2]⟩
        · refine ⟨hd, fun j' hj' hq => ?_, fun i => ?_⟩
          · rcases hj' with ⟨a, -⟩ | ⟨c', τ', rfl⟩
            · exact a.elim0
            · exact huniq c' τ' hq
          · have h := hfar i
            constructor <;> intro e <;> simp only at e <;> rw [e] at h <;>
              simp [abs_of_pos hη] at h <;> linarith }
  obtain ⟨W, -, hplaces, hword, hlev⟩ := hband.exists_windows rfl rfl (fun b => (hbox b).1)
    (fun b => (hbox b).2) hproj (fun b => b) (fun b i => (hcolumn b i).2.1)
    (fun i j => core i (![0, 2, 1] j)) fun i => (hcolumn b₀ i).2.2
  choose ζs hζs hlev using hlev
  exact ⟨W, ζs, hword, fun w => ⟨hζs w, hlev w⟩, hplaces⟩

/-- **The states in one diagram.**  The links of a knot and the cores of the states of null
claspers are, up to isotopy in the 3-sphere, the links of tangles whose words differ in the
states of windows only. -/
theorem exists_windowTangles {N : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {U : Fin N → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {node : Fin N → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {leaf : Fin N → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {twist : Fin N → Fin 3 → Bool} (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hT : ∀ J, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf J))
    (L : Finset (Fin N) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (6 * N + 1))
    (hL0 : ∀ J t, L J 0 t = K 0 t)
    (hL : ∀ J a t, L J a.succ t = stateTubes node leaf J (stateEnum N a) (t, 0)) :
    ∃ (T : (Fin N → Bool) → TangleB 0 (6 * N + 1)) (U₀ V₀ : List (Slab RibbonCat.sig))
      (W : Fin N → Window) (b₀ : Fin N → Bool) (core : Fin N → Fin 3 → Fin (6 * N + 1))
      (e : Equiv.Perm (Fin (6 * N + 1))),
      (∀ b, (T b).IsMorseWord (windowsWord U₀ W V₀ b)) ∧
      (∀ b, (T b).width = (T b₀).width ∧
        ∀ c t, proj ((T b).circle c t) = proj ((T b₀).circle c t)) ∧
      (∀ i j, ∃ ζ l, 0 < ζ ∧ ζ < (T b₀).height ∧ (T b₀).IsLevelWord 0 (T b₀).width ζ l ∧
        (T b₀).IsWordIn 0 (T b₀).width 0 ζ []
          (U₀ ++ ((List.ofFn fun j => (W j).slabs (b₀ j)).take i.val).flatten) ∧
        Kontsevich.Plat.IsPointAt (T b₀) ζ (core i j) ((W i).left.length + j)) ∧
      Injective (uncurry core) ∧ (∀ i j, core i j ≠ e 0) ∧
      (Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
        (W j).left.length + 3 ≤ (W i).left.length) ∧
      ∀ J, (L J).IsotopicB
        ((Kontsevich.circleLink3 (T fun i => !decide (i ∈ J))).toSphere.reindex e) := by
  classical
  obtain ⟨L', hL'⟩ := exists_windowLinks hF hU hn hK hT (stateEnum N) L hL0 hL
  have hwin : ∀ b i k t, L' b ((stateEnum N).symm (i, k, false)).succ t =
      node i (windowLift k (if b i then 1 else 0) (nodeCore k t)) := fun b => (hL' b).2.1
  set idx : Fin N → Fin 3 → Fin (6 * N + 1) := fun i k => ((stateEnum N).symm (i, k, false)).succ
  have hidx : Injective (uncurry idx) := fun x y h => by
    have := (stateEnum N).symm.injective (Fin.succ_injective _ h)
    simpa [Prod.ext_iff] using this
  -- the charts of the nodes in space
  have hdisj : Pairwise fun i j => Disjoint (node i '' nodeDomain) (node j '' nodeDomain) :=
    fun i j hij => (hU hij).mono (hn i).1 (hn j).1
  obtain ⟨g, V, R, Ui, -, -, hgV, hLV, hR, hiso₂, hUi⟩ := exists_projection_charts L'
    (D := fun _ => nodeDomain) (C := fun _ => outerBox) (fun _ => isOpen_nodeDomain)
    (fun _ => ⟨0, by simp [nodeDomain]⟩) (fun _ => isCompact_outerBox)
    (fun _ _ hp => mem_nodeDomain_of_mem_outerBox hp) (fun i => (hF i).smooth_node)
    (fun i => (hF i).injOn_node) hdisj fun i p hp => ((hF i).preserves_node p hp).2
  obtain ⟨σ, lo, hi, hσall, hσval, hlohi, hord⟩ := exists_windowStagger N
  have hσ0 : ∀ i, σ i (-(33 / 25)) = -1 := fun i => (hσval i).1
  have hσ1 : ∀ i, σ i (58 / 25) = 1 := fun i => (hσval i).2.1
  choose φ hφ hφr hφin hφout using fun i =>
    exists_windowEmbedding (hUi i).1 (hUi i).2.1 (hUi i).2.2.2.2.1 (hUi i).2.2.2.2.2.1
      (hUi i).2.2.2.2.2.2 (hσall i).1 (hσall i).2.1 (hσall i).2.2 (hσval i).2.2.1 (hσval i).2.2.2
  have hV : ∀ i, ∀ p ∈ outerBox, node i p ∈ V := fun i p hp =>
    (hUi i).2.2.2.1 ⟨p, (hUi i).2.1 hp, rfl⟩
  have hdφ : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, rfl⟩ := hφr i hx
    obtain ⟨q, hq, hqx⟩ := hφr j hx'
    exact (hdisj hij).ne_of_mem ⟨p, mem_nodeDomain_of_mem_outerBox hp, rfl⟩
      ⟨q, mem_nodeDomain_of_mem_outerBox hq, rfl⟩ (hgV (hV i p hp) (hV j q hq) hqx.symm)
  have hbit : ∀ v : Bool, (if v then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun v => by cases v <;> simp
  have hlift : ∀ (k : Fin 3) (v : ℝ) (p : ℝ × ℂ), (windowLift k v p).2 = p.2 := fun _ _ _ => rfl
  -- what a chart shows of a state at the heights up to `2`
  have hshow : ∀ b i y c t, |y 2| ≤ 2 → φ i y = R b c t → ∃ k, c = idx i k ∧
      y = windowPlace (σ i) (windowLift k (if b i then 1 else 0) (nodeCore k t)) ∧
      |windowSide (nodeCore k t).2| ≤ 11 / 10 ∧ ‖y‖ ≤ 3 := by
    intro b i y c t hy h
    obtain ⟨p, hp, hpy, hH, hσp⟩ := hφout i y hy
    have heq : node i p = L' b c t :=
      hgV (hV i p hp) (hLV b ⟨_, ⟨c, rfl⟩, t, rfl⟩) (by rw [← hR]; exact hpy.symm.trans h)
    obtain ⟨k, hc, hpe⟩ := (hL' b).2.2.2.2 i p (mem_nodeDomain_of_mem_outerBox hp)
      (re_slot_lt_of_mem_outerBox hp) c t heq
    obtain rfl : p = windowLift k (if b i then 1 else 0) (nodeCore k t) := hpe
    rw [hlift] at hH hσp
    have hs : |windowSide (nodeCore k t).2| ≤ 11 / 10 := hp.2.1
    have hpin : windowLift k (if b i then 1 else 0) (nodeCore k t) ∈ innerBox :=
      ⟨abs_windowLift_nodeCore_le k (hbit _) t, abs_windowSide_le_of_le hH hs, hH⟩
    have he : y = windowPlace (σ i) (windowLift k (if b i then 1 else 0) (nodeCore k t)) :=
      (hφ i).1.injective (hpy.trans (hφin i _ hpin).symm)
    refine ⟨k, hc, he, hs, he ▸ (norm_windowPlace_le hpin ?_).2⟩
    rw [hlift, hσp]
    exact hy
  set b₀ : Fin N → Bool := fun _ => false
  obtain ⟨Φ, η, M, ctr, hΦ, hη, hM, hsep, hΦφ, hband⟩ :=
    exists_windowPosition hφ hdφ (R b₀) two_pos (by norm_num : (2 : ℝ) ≤ 3)
      fun i y c t hy h => let ⟨_, _, _, _, hn⟩ := hshow b₀ i y c t hy h; hn
  -- the points of the windows
  set pl : (Fin N → Bool) → Fin N → Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun b i k t =>
    windowPlace (σ i) (windowLift k (if b i then 1 else 0) (nodeCore k t))
  have hmono : ∀ i, StrictMono (σ i) := fun i => strictMono_of_deriv_pos (hσall i).2.1
  have hpl2 : ∀ b i k t, pl b i k t 2 = σ i (windowHeight (nodeCore k t).2) := fun b i k t => by
    simp [pl, windowPlace, windowCoord, windowLift]
  have hwinB : ∀ b i k t, InWindow (nodeCore k t).2 →
      |pl b i k t 0| ≤ 2 ∧ |pl b i k t 2| ≤ 1 ∧
        Φ (R b (idx i k) t) = ctr i + η • pl b i k t := by
    intro b i k t hw
    obtain ⟨hpin, hx, h2, hnorm⟩ := windowPlace_arc (hmono i) (hσ0 i) (hσ1 i) k (b i) hw
    refine ⟨hx, h2, ?_⟩
    rw [hR, hwin, ← hΦφ i _ (hnorm.trans (by norm_num : (3 : ℝ) ≤ 2 * 3)), hφin i _ hpin]
    rfl
  have hsame : ∀ b c t, (¬∃ i k, c = idx i k ∧ InWindow (nodeCore k t).2) →
      R b c t = R b₀ c t := by
    intro b c t hnone
    rw [hR, hR]
    congr 1
    by_cases hc : ∃ i k, c = idx i k
    · obtain ⟨i, k, rfl⟩ := hc
      have hw : ¬InWindow (nodeCore k t).2 := fun h => hnone ⟨i, k, rfl, h⟩
      rw [hwin, hwin, windowLift_of_not_inWindow k _ hw, windowLift_of_not_inWindow k _ hw]
    · push Not at hc
      cases c using Fin.cases with
      | zero => rw [(hL' b).1, (hL' b₀).1]
      | succ a =>
        obtain ⟨⟨i, k, z⟩, rfl⟩ := (stateEnum N).symm.surjective a
        cases z
        · exact absurd rfl (hc i k)
        · rw [(hL' b).2.2.1, (hL' b₀).2.2.1]
  have hheight : ∀ b c t, Φ (R b c t) 0 = Φ (R b₀ c t) 0 ∧ Φ (R b c t) 2 = Φ (R b₀ c t) 2 := by
    intro b c t
    by_cases h : ∃ i k, c = idx i k ∧ InWindow (nodeCore k t).2
    · obtain ⟨i, k, rfl, hw⟩ := h
      rw [(hwinB b i k t hw).2.2, (hwinB b₀ i k t hw).2.2]
      simp [pl, windowPlace, windowCoord, windowLift]
    · rw [hsame b c t h]
      exact ⟨rfl, rfl⟩
  -- the tangles
  choose R' hR' hiso₃ using fun b => hΦ.exists_link (R b)
  obtain ⟨T, Rad, hRad, haRad, hbox, -, hcirc, hiso₄⟩ := exists_boxTangle_family R'
    (|M| + ∑ i, |ctr i 0| + 4 * η)
  have hsum : 0 ≤ ∑ i, |ctr i 0| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMη : η - M < Rad ∧ η + M < Rad :=
    ⟨by linarith [neg_abs_le M, hsum], by linarith [le_abs_self M, hsum]⟩
  have hcirc' : ∀ b c τ, (T b).circle c τ = (Φ (R b c (2 * π * τ)) 0 + Rad,
      Rad⁻¹ * Φ (R b c (2 * π * τ)) 1, Φ (R b c (2 * π * τ)) 2 + Rad) := fun b c τ => by
    rw [hcirc, hR']
  have hproj : ∀ b c τ, proj ((T b).circle c τ) = proj ((T b₀).circle c τ) := fun b c τ => by
    rw [hcirc', hcirc', show proj = fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) from rfl]
    simp [(hheight b c (2 * π * τ)).1, (hheight b c (2 * π * τ)).2]
  have h2π : ∀ t : ℝ, 2 * π * (t / (2 * π)) = t := fun t => by field_simp
  obtain ⟨W, ζ, hword, hlev, hplaces⟩ := exists_bandWindows T b₀
    (fun b => ⟨(hbox b).1.trans (hbox b₀).1.symm, (hbox b).2.trans (hbox b₀).2.symm⟩) hproj
    (e₀ := M + Rad - η) (e₁ := M + Rad + η) (by linarith) (by linarith)
    (by rw [(hbox b₀).2]; linarith)
    (fun i => (ctr i 0 + Rad, Rad⁻¹ * ctr i 1, M + Rad)) hη (mul_pos (inv_pos.2 hRad) hη)
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have h1 := Finset.single_le_sum (f := fun i => |ctr i 0|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
      have h2 := abs_le.1 h1
      rw [(hbox b₀).1]
      constructor <;> linarith [abs_nonneg M])
    (fun i j hij => by
      have h := hsep hij
      simp only [add_sub_add_right_eq_sub]
      linarith)
    σ (fun i => (hσall i).1) (fun i => (hσall i).2.1) (fun i => (hσall i).2.2) hσ0 hσ1
    (fun i j hij => by rw [← (hlohi i).2.1, ← (hlohi j).1]; exact hord i j hij) idx
    (fun b i k t hw => by
      rw [hcirc', h2π, (hwinB b i k t hw).2.2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hM, Prod.mk.injEq, pl]
      exact ⟨by ring, by ring, by ring⟩)
    (fun c τ hz => by
      rw [hcirc'] at hz
      have hz' : |Φ (R b₀ c (2 * π * τ)) 2 - M| ≤ η * (2 / 2) :=
        abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rcases hband c (2 * π * τ) hz' with ⟨i, y, -, hy, he⟩ | ⟨hd, hfar, huniq⟩
      · obtain ⟨k, rfl, hyp, hs, -⟩ := hshow b₀ i y c _ (hy.trans (by norm_num)) he
        refine Or.inl ⟨i, k, rfl, (abs_windowSide_le_iff_inWindow ?_).1 hs⟩
        have hy' : σ i (windowHeight (nodeCore k (2 * π * τ)).2) ∈ Icc (-1 : ℝ) 1 := by
          rw [← hpl2 b₀ i k]
          simp only [pl]
          rw [← hyp]
          exact abs_le.1 (hy.trans_eq (by norm_num))
        exact ⟨(hmono i).le_iff_le.1 ((hσ0 i).trans_le hy'.1),
          (hmono i).le_iff_le.1 (hy'.2.trans_eq (hσ1 i).symm)⟩
      · refine Or.inr ⟨?_, fun i => ?_, fun c' τ' hp => ?_⟩
        · rw [show deriv ((T b₀).circle c) τ = deriv (fun τ => (Φ (R b₀ c (2 * π * τ)) 0 + Rad,
            Rad⁻¹ * Φ (R b₀ c (2 * π * τ)) 1, Φ (R b₀ c (2 * π * τ)) 2 + Rad)) τ from
            congrArg (fun f => deriv f τ) (funext (hcirc' b₀ c))]
          have hs : ContDiff ℝ ∞ fun s => Φ (R b₀ c s) := by
            simpa only [← hR'] using contMDiff_iff_contDiff.1 ((R' b₀).contMDiff c)
          have h1 : HasDerivAt (fun u => Φ (R b₀ c (2 * π * u)))
              ((2 * π) • deriv (fun s => Φ (R b₀ c s)) (2 * π * τ)) τ :=
            HasDerivAt.scomp τ ((hs.differentiable (by simp)) _).hasDerivAt
              (by simpa using (hasDerivAt_id τ).const_mul (2 * π))
          have hj : ∀ j : Fin 3, HasDerivAt (fun u => Φ (R b₀ c (2 * π * u)) j)
              (((2 * π) • deriv (fun s => Φ (R b₀ c s)) (2 * π * τ)) j) τ := fun j =>
            (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt τ h1
          rw [(((hj 0).add_const Rad).prodMk
            (((hj 1).const_mul Rad⁻¹).prodMk ((hj 2).add_const Rad))).deriv]
          simpa [Real.pi_ne_zero] using hd
        · rw [hcirc', add_sub_add_right_eq_sub]
          have := hfar i
          linarith
        · rw [hcirc', hcirc'] at hp
          obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
          have := huniq c' (2 * π * τ') (add_right_cancel (hp2 :)) (add_right_cancel (hp1 :))
          rw [hcirc', hcirc', this])
  obtain ⟨T', U₀, V₀, hT', hbox', hproj', hiso₅, hZ⟩ := exists_states_isMorseWord T b₀
    (e₀ := M + Rad - η) (e₁ := M + Rad + η) (by linarith) (by linarith)
    (by rw [(hbox b₀).2]; linarith)
    (fun b => (List.ofFn fun w => (W w).slabs (b w)).flatten)
    (fun b => ⟨(hbox b).1.trans (hbox b₀).1.symm, (hbox b).2.trans (hbox b₀).2.symm⟩) hproj
    (fun b c τ hz => by
      rw [hcirc', hcirc']
      suffices h : R b c (2 * π * τ) = R b₀ c (2 * π * τ) by rw [h]
      by_cases h : ∃ i k, c = idx i k ∧ InWindow (nodeCore k (2 * π * τ)).2
      · obtain ⟨i, k, rfl, hw⟩ := h
        have hout : windowHeight (nodeCore k (2 * π * τ)).2 ≤ -(33 / 25) ∨
            58 / 25 ≤ windowHeight (nodeCore k (2 * π * τ)).2 := by
          by_contra hc
          push Not at hc
          refine hz ?_
          rw [hcirc', (hwinB b₀ i k _ hw).2.2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hM, hpl2]
          have h1 := hmono i hc.1
          have h2 := hmono i hc.2
          rw [hσ0] at h1
          rw [hσ1] at h2
          exact ⟨by nlinarith, by nlinarith⟩
        rw [hR, hR, hwin, hwin, windowLift_of_notMem k _ (Or.inr hout),
          windowLift_of_notMem k _ (Or.inr hout)]
      · exact hsame b c _ h)
    hword (Finset.univ.image ζ) (fun z hz => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
      exact (hlev w).1)
  refine ⟨T', U₀, V₀, W, b₀, fun i j => idx i (![0, 2, 1] j), 1, hT',
    fun b => ⟨(hbox' b).1.trans (hbox' b₀).1.symm, hproj' b⟩, fun i j => ?_, ?_,
    fun i j => Fin.succ_ne_zero _, hplaces, fun J => ?_⟩
  · obtain ⟨hmem, hl, hw, hpt⟩ := hlev i
    obtain ⟨hZl, hZw⟩ := hZ (ζ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hW : (T' b₀).width = (T b₀).width := (hbox' b₀).1
    refine ⟨ζ i, _, by linarith [hmem.1], by rw [(hbox' b₀).2, (hbox b₀).2]; linarith [hmem.2],
      by rw [hW]; exact (hZl _ hl).1, ?_, (hZl _ hl).2 _ _ (hpt j)⟩
    rw [hW]
    exact hZw _ hw
  · exact fun x y h => by
      have := hidx (a₁ := (x.1, ![0, 2, 1] x.2)) (a₂ := (y.1, ![0, 2, 1] y.2)) h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1
        ((show Injective (![0, 2, 1] : Fin 3 → Fin 3) by decide) this.2)
  · set b : Fin N → Bool := fun i => !decide (i ∈ J)
    have hJ : Finset.univ.filter (fun i => b i = false) = J := by ext i; simp [b]
    have h := hJ ▸ (hL' b).2.2.2.1
    exact h.trans ((hiso₂ b).trans
      (((hiso₃ b).trans ((hiso₄ b).symm.trans (hiso₅ b))).toSphere))

end SkeinStructure.NullType

end
