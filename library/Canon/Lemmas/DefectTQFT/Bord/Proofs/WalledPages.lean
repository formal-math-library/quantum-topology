/-
Homeomorphisms of decorated bordisms are made piecewise linear on the walls near the lines.
-/
import Canon.Lemmas.DefectTQFT.Bord.BareEdges
import Canon.Lemmas.DefectTQFT.Bord.Proofs.WalledPage
import Canon.Lemmas.DefectTQFT.Bord.WalledLines

/-!
# The walls near the lines

Near a point of a line the walls are finitely many pages.  A homeomorphism that keeps the labels and
is piecewise linear along the lines is made piecewise linear on one page after the other, along
finitely many segments of the lines.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOnAt_segment`: all pages, along one segment.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOnAt_pages`: all pages, along all lines.
-/

open Set DecompositionSpace Manifold3.SmoothUniqueness Topology Filter
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

section Germs

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L 0}
  {g g' : P.Space → Q.Space} {A B : Set P.Space} {x : P.Space}

/-- Piecewise linearity passes to a map that is equal near the point on a smaller set. -/
theorem IsPLOnAt.congr_mono (h : IsPLOnAt g B x) (hx : x ∈ B)
    (hA : ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ B ∧ g' y = g y) : IsPLOnAt g' A x :=
  (h.mono hx (hA.mono fun _ h hy => (h hy).1)).congr (hA.mono fun _ h hy => (h hy).2)

/-- A map that is piecewise linear on a set at a point is so at the points of the set near it. -/
theorem IsPLOnAt.eventually (h : IsPLOnAt g A x) (hx : x ∈ A) :
    ∀ᶠ y in 𝓝 x, y ∈ A → IsPLOnAt g A y := by
  obtain ⟨S, hS⟩ := (isPLOnAt_iff hx).1 h
  filter_upwards [eventually_eventually_nhds.2 hS] with y hy hyA using
    (isPLOnAt_iff hyA).2 ⟨S, hy⟩

end Germs

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0}

/-- The points of a simplex of index at most one lie in the lines. -/
theorem mem_lines_of_subset (hP : P.Frontier) {s : Finset ℕ} {y : Σ i, L i}
    (hs : P.label s = some y) (hy : (y.1 : ℕ) ≤ 1) {x : P.Space} (hx : P.support x.1 ⊆ s) :
    x ∈ P.lines := by
  obtain ⟨z, hz, -⟩ := exists_labelAt x
  refine ⟨z, hz, ?_⟩
  rcases hP hs hx hz with rfl | h
  · exact hy
  · exact (Fin.lt_def.1 h).le.trans hy

/-- The points of a simplex of index at most two lie in the walls. -/
theorem mem_walls_of_subset (hP : P.Frontier) {s : Finset ℕ} {y : Σ i, L i}
    (hs : P.label s = some y) (hy : (y.1 : ℕ) ≤ 2) {x : P.Space} (hx : P.support x.1 ⊆ s) :
    x ∈ P.walls := by
  obtain ⟨z, hz, -⟩ := exists_labelAt x
  refine ⟨z, hz, fun h => ?_⟩
  have h3 : (z.1 : ℕ) = 3 := congrArg Fin.val h
  rcases hP hs hx hz with rfl | h
  · omega
  · have := Fin.lt_def.1 h
    omega

theorem lines_subset_walls : P.lines ⊆ P.walls := fun x ⟨y, hy, h⟩ =>
  ⟨y, hy, fun h' => by have h3 : (y.1 : ℕ) = 3 := congrArg Fin.val h'; omega⟩

/-- The walls near a point of an edge lie in the edge and its pages. -/
theorem support_of_mem_walls {x : P.Space} (hx : x ∈ P.walls) {a b : ℕ} (hab : a ≠ b)
    (h : {a, b} ⊆ P.support x.1) : P.support x.1 = {a, b} ∨ ∃ v, v ≠ a ∧ v ≠ b ∧
      P.support x.1 = {a, b, v} ∧ ∃ z, P.label {a, b, v} = some z ∧ (z.1 : ℕ) = 2 := by
  obtain ⟨y, hy, h3⟩ := hx
  have h1 := P.card_le hy
  have h2 : (y.1 : ℕ) ≠ 3 := fun h => h3 (Fin.ext h)
  have h4 := y.1.isLt
  by_cases hc : P.support x.1 = {a, b}
  · exact Or.inl hc
  right
  obtain ⟨v, hv, hvn⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne (Ne.symm hc))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
  have hsub : ({a, b, v} : Finset ℕ) ⊆ P.support x.1 := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact h (by simp)
    · exact h (by simp)
    · exact hv
  have hcard : ({a, b, v} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, v, hab, Ne.symm hvn.1, Ne.symm hvn.2, rfl⟩
  have e : P.support x.1 = {a, b, v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; omega)).symm
  refine ⟨v, hvn.1, hvn.2, e, y, e ▸ hy, ?_⟩
  rw [e, hcard] at h1
  omega

/-- All pages at once, along one segment of an edge. -/
theorem exists_isotopy_isPLOnAt_segment (hP : P.Frontier) (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, Q.labelAt (g x) = P.labelAt x) {a b a' b' : ℕ} (hab : a ≠ b) (hab' : a' ≠ b')
    {z : Σ i, L i} (hz : P.label {a, b} = some z) (hz1 : (z.1 : ℕ) ≤ 1) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < 1)
    (hline : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t → Q.support (g x).1 = {a', b'})
    (hl : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t → IsPLOnAt g P.lines x)
    (he : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ ({s, t} : Set ℝ) → IsPLOnAt g P.walls x)
    {U : Set P.Space} (hU : IsOpen U)
    (hUs : ∀ x, P.support x.1 = {a, b} → x.1 b ∈ Icc s t → x ∈ U)
    (hUe : ∀ x ∈ closure U, x.1 a ≠ 0 ∧ x.1 b ≠ 0) :
    ∃ T : SupportedIsotopy P.Space U, (∀ r x, P.support (T.slice r x).1 = P.support x.1) ∧
      (∀ r, ∀ x ∈ P.lines, T.slice r x = x) ∧
      ∀ x ∈ P.lines, (P.support x.1 = {a, b} ∧ x.1 b ∈ Icc s t) ∨ IsPLOnAt g P.walls x →
        IsPLOnAt (fun y => g (T.slice 1 y)) P.walls x := by
  have hpage : ∀ {v : ℕ}, (∃ z, P.label {a, b, v} = some z ∧ (z.1 : ℕ) = 2) →
      {y : P.Space | P.support y.1 ⊆ {a, b, v}} ⊆ P.walls := fun ⟨z, hz, h⟩ y hy =>
    mem_walls_of_subset hP hz h.le hy
  have key : ∀ S : Finset ℕ,
      (∀ v ∈ S, v ≠ a ∧ v ≠ b ∧ ∃ z, P.label {a, b, v} = some z ∧ (z.1 : ℕ) = 2) →
      ∃ T : SupportedIsotopy P.Space U, (∀ r x, P.support (T.slice r x).1 = P.support x.1) ∧
        (∀ r x, (∀ v ∈ S, x.1 v = 0) → T.slice r x = x) ∧
        ∀ v ∈ S, ∀ x, P.support x.1 = {a, b} →
          (x.1 b ∈ Icc s t ∨ IsPLOnAt g {y | P.support y.1 ⊆ {a, b, v}} x) →
          IsPLOnAt (fun y => g (T.slice 1 y)) {y | P.support y.1 ⊆ {a, b, v}} x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨.refl, fun _ _ => rfl, fun _ _ _ => rfl, fun v hv => by simp at hv⟩
    | insert v S hvS ih =>
      intro hS
      obtain ⟨T, hTs, hT0, hT⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
      obtain ⟨hva, hvb, hv⟩ := hS v (Finset.mem_insert_self v S)
      have hne : ∀ w ∈ S, w ∉ ({a, b, v} : Finset ℕ) := fun w hw h => by
        obtain ⟨h1, h2, -⟩ := hS w (Finset.mem_insert_of_mem hw)
        simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, false_or] at h
        exact hvS (h ▸ hw)
      have hrest : ∀ r y, P.support y.1 ⊆ {a, b, v} → T.slice r y = y := fun r y hy =>
        hT0 r y fun w hw => eq_zero_of_support_subset y hy (hne w hw)
      have hedge : ({a, b} : Finset ℕ) ⊆ {a, b, v} := by
        intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hf : {a, b} ∈ P.faces := by
        rw [mem_faces, hz]
        rfl
      have hz' : Q.label {a', b'} = some z := by
        have h := support_edgePoint (hab := hab) (h := hf) hs (hst.trans ht)
        rw [← hline _ h (by
          simp [edgePoint_val hs.le (hst.trans ht).le, hab.symm, hst.le]), ← hz, ← h]
        exact hg _
      obtain ⟨z', hz'', h2⟩ := hv
      obtain ⟨T', hT's, hT'0, hT'⟩ := exists_isotopy_isPLOnAt_page ((T.slice 1).trans g) hab hva hvb
        hab' (by rw [mem_faces, hz'']; rfl) hs hst ht
        (fun x hx hxb => by
          change Q.support (g (T.slice 1 x)).1 = _
          rw [hrest 1 x (hx.subset.trans hedge), hline x hx hxb])
        (fun x hx => by
          have h3 : Q.label (Q.support (g (T.slice 1 x)).1) = some z' := by
            rw [← hz'', ← hx, ← hTs 1 x]
            exact hg _
          refine ⟨fun h => ?_, ?_⟩
          · change Q.support (g (T.slice 1 x)).1 = _ at h
            rw [h, hz'] at h3
            obtain rfl := Option.some_inj.1 h3
            omega
          · have := Q.card_le h3
            change (Q.support (g (T.slice 1 x)).1).card ≤ 3
            omega)
        (fun x hx hxb => (hl x hx hxb).congr_mono (mem_lines_of_subset hP hz hz1 hx.subset)
          (Eventually.of_forall fun y hy => ⟨mem_lines_of_subset hP hz hz1 hy,
            congrArg g (hrest 1 y (Subset.trans hy hedge))⟩))
        (fun x hx hxb => (he x hx hxb).congr_mono (mem_walls_of_subset hP hz (by omega) hx.subset)
          (Eventually.of_forall fun y hy => ⟨hpage ⟨z', hz'', h2⟩ hy, congrArg g (hrest 1 y hy)⟩))
        hU hUs
      have hcomp : (fun y => g ((T'.trans T).slice 1 y)) =
          fun y => (T.slice 1).trans g (T'.slice 1 y) := funext fun y => by
        rw [SupportedIsotopy.trans_slice]
        rfl
      refine ⟨T'.trans T, fun r x => ?_, fun r x hx => ?_, fun w hw x hx h => ?_⟩
      · rw [SupportedIsotopy.trans_slice, hTs, hT's]
      · rw [SupportedIsotopy.trans_slice, hT'0 r x (hx v (Finset.mem_insert_self v S)),
          hT0 r x fun w hw => hx w (Finset.mem_insert_of_mem hw)]
      have hxv : ∀ u, P.support x.1 ⊆ {a, b, u} := fun u => by
        rw [hx]
        intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hcomp]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hT' x hx (h.imp_right fun h => h.congr_mono (hxv w) (Eventually.of_forall fun y hy =>
          ⟨hy, congrArg g (hrest 1 y hy)⟩))
      · refine (hT w hw x hx h).congr_mono (hxv w) (Eventually.of_forall fun y hy => ⟨hy, ?_⟩)
        change g (T.slice 1 (T'.slice 1 y)) = _
        rw [hT'0 1 y (eq_zero_of_support_subset y hy fun h => ?_)]
        simp only [Finset.mem_insert, Finset.mem_singleton, hva, hvb, false_or] at h
        exact hvS (h ▸ hw)
  classical
  let S := P.vertexFinset.filter fun v => v ≠ a ∧ v ≠ b ∧ ∃ z, P.label {a, b, v} = some z ∧
    (z.1 : ℕ) = 2
  obtain ⟨T, hTs, hT0, hT⟩ := key S fun v hv => (Finset.mem_filter.1 hv).2
  have hS : ∀ v ∈ S, v ∉ ({a, b} : Finset ℕ) := fun v hv h => by
    obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hv).2
    simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, false_or] at h
  have hlines : ∀ r, ∀ x ∈ P.lines, T.slice r x = x := fun r x hx => by
    by_cases hxU : x ∈ U
    · have h := support_eq_of_mem_lines hab hx (hUe x (subset_closure hxU)).1
        (hUe x (subset_closure hxU)).2
      exact hT0 r x fun v hv => eq_zero_of_support_subset x h.subset (hS v hv)
    · exact T.slice_of_notMem r hxU
  refine ⟨T, hTs, hlines, fun x hx h => ?_⟩
  by_cases hxU : x ∈ closure U
  · have hxe := support_eq_of_mem_lines hab hx (hUe x hxU).1 (hUe x hxU).2
    have hxv : ∀ v, P.support x.1 ⊆ {a, b, v} := fun v => by
      rw [hxe]
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine isPLOnAt_of_cover (insert a S) (A := fun v => {y | P.support y.1 ⊆ {a, b, v}})
      (fun v hv => ⟨hxv v, ?_⟩) ?_
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · have hsub : ∀ y : P.Space, P.support y.1 ⊆ {v, b, v} → y ∈ P.lines := fun y hy =>
          mem_lines_of_subset hP hz hz1 (hy.trans (by
            intro w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto))
        rcases h with h | h
        · exact (hl x hxe h.2).congr_mono hx (Eventually.of_forall fun y hy =>
            ⟨hsub y hy, congrArg g (hlines 1 y (hsub y hy))⟩)
        · exact h.congr_mono (lines_subset_walls hx) (Eventually.of_forall fun y hy =>
            ⟨lines_subset_walls (hsub y hy), congrArg g (hlines 1 y (hsub y hy))⟩)
      · exact hT v hv x hxe (h.imp (fun h => h.2) fun h => h.congr_mono (lines_subset_walls hx)
          (Eventually.of_forall fun y hy => ⟨hpage (Finset.mem_filter.1 hv).2.2.2 hy, rfl⟩))
    · filter_upwards [eventually_support_subset x] with y hy hyw
      rcases support_of_mem_walls hyw hab (hxe ▸ hy) with h | ⟨v, hva, hvb, hv, hv2⟩
      · exact ⟨a, Finset.mem_insert_self a S, by
          rw [h]
          intro w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨(mem_support.1 (hv ▸ by simp : v ∈ P.support y.1)).1, hva, hvb, hv2⟩), hv.subset⟩
  · have h' := h.resolve_left fun h => hxU (subset_closure (hUs x h.1 h.2))
    refine h'.congr_mono (lines_subset_walls hx) ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxU] with y hy hyw
    exact ⟨hyw, congrArg g (T.slice_of_notMem 1 fun h => hy (subset_closure h))⟩

/-- Before a point off the closed set `F` there is one in the open set `G` around `F`, with no point
of `F` in between. -/
theorem exists_lt_mem_forall_notMem {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [DenselyOrdered X] [CompactSpace X] {F G : Set X} (hF : IsClosed F)
    (hG : IsOpen G) (hFG : F ⊆ G) {a r : X} (ha : a ∈ F) (har : a ≤ r) (hr : r ∉ F) :
    ∃ s < r, s ∈ G ∧ ∀ u ∈ Icc s r, u ∉ F := by
  obtain ⟨α, ⟨hα, hαr⟩, hmax⟩ := (hF.inter isClosed_Iic).isCompact.exists_isGreatest
    ⟨a, ha, mem_Iic.2 har⟩
  have hlt : α < r := lt_of_le_of_ne hαr fun h => hr (h ▸ hα)
  have : (𝓝[>] α).NeBot := nhdsGT_neBot_of_exists_gt ⟨r, hlt⟩
  obtain ⟨s, hs, hsG⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT hlt)
    (mem_nhdsWithin_of_mem_nhds (hG.mem_nhds (hFG hα))))
  exact ⟨s, hs.2, hsG, fun u hu huF => (hs.1.trans_le hu.1).not_ge (hmax ⟨huF, hu.2⟩)⟩

/-- A segment of an edge around a point off the closed set `F`, which contains the vertices, that
does not meet `F` and has its ends in the open set `G` around `F`; there `g` goes into one edge. -/
theorem exists_segment_edge (hP : P.Frontier) (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, Q.labelAt (g x) = P.labelAt x) {F G : Set P.Space} (hF : IsClosed F) (hG : IsOpen G)
    (hFG : F ⊆ G)
    (hv : ∀ x ∈ P.lines, (P.support x.1).card = 1 ∨ (Q.support (g x).1).card = 1 → x ∈ F)
    {x : P.Space} (hx : x ∈ P.lines) (hxF : x ∉ F) :
    ∃ (a b a' b' : ℕ) (s t : ℝ), a ≠ b ∧ a' ≠ b' ∧ P.support x.1 = {a, b} ∧ 0 < s ∧ t < 1 ∧
      x.1 b ∈ Ioo s t ∧ ∀ y : P.Space, P.support y.1 = {a, b} → y.1 b ∈ Icc s t → y ∉ F ∧
        Q.support (g y).1 = {a', b'} ∧ (y.1 b ∈ ({s, t} : Set ℝ) → y ∈ G) := by
  have hcard {R : StratifiedComplex L 0} {y : R.Space} (hy : y ∈ R.lines)
      (h1 : (R.support y.1).card ≠ 1) : (R.support y.1).card = 2 := by
    have := card_support_le_of_mem_lines hy
    have := Finset.card_pos.2 (nonempty_of_mem_faces y.2.2.2.1)
    omega
  obtain ⟨a, b, hab, hxs⟩ := Finset.card_eq_two.1 (hcard hx fun h => hxF (hv x hx (.inl h)))
  have hf : {a, b} ∈ P.faces := hxs ▸ x.2.2.2.1
  let γ : I → P.Space := fun u => edgePoint hab hf u
  have hγ : Continuous γ := continuous_edgePoint.comp continuous_subtype_val
  have hγb (u : I) : (γ u).1 b = u := by simp [γ, edgePoint_val u.2.1 u.2.2, hab.symm]
  have hγx (y : P.Space) (hy : P.support y.1 = {a, b}) : ∃ u : I, γ u = y ∧ (u : ℝ) = y.1 b := by
    have := (add_eq_one_iff y.2 hab).2 hy.le
    exact ⟨⟨y.1 b, y.2.1 b, by linarith [y.2.1 a]⟩, (eq_edgePoint y hy.le).symm, rfl⟩
  obtain ⟨l, hl, hl1⟩ := hx
  have hγl (u : I) : γ u ∈ P.lines :=
    mem_lines_of_subset hP (hxs ▸ hl : P.label {a, b} = some l) hl1 fun v hv => by
      by_contra h
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact (ne_zero_iff_mem_support _ v).2 hv (by simp [γ, edgePoint_val u.2.1 u.2.2, h.1, h.2])
  have hline (u : I) (hu : γ u ∉ F) : 0 < u ∧ u < 1 := by
    have h (v : ℕ) (h : (γ u).1 = Pi.single v 1) : False := hu (hv _ (hγl u) (.inl (by
      have : P.support (Pi.single v (1 : ℝ)) ⊆ {v} := fun w hw => by
        have := (mem_support.1 hw).2
        simp_all [Pi.single_apply]
      rw [h]
      exact le_antisymm ((Finset.card_le_card this).trans_eq (Finset.card_singleton v))
        (Finset.card_pos.2 (h ▸ nonempty_of_mem_faces (γ u).2.2.2.1)))))
    exact ⟨u.2.1.lt_of_ne fun h0 => h a (by simp [γ, ← h0, edgePoint_zero]),
      u.2.2.lt_of_ne fun h1 => h b (by simp [γ, h1, edgePoint_one])⟩
  have hlt {u : I} (hu : γ u ∉ F) : P.support (γ u).1 = {a, b} :=
    support_edgePoint (hline u hu).1 (hline u hu).2
  have h0 : γ 0 ∈ F := by_contra fun h => (hline 0 h).1.false
  have h1 : γ 1 ∈ F := by_contra fun h => (hline 1 h).2.false
  obtain ⟨r, hr, hrx⟩ := hγx x hxs
  have hrF : γ r ∉ F := hr ▸ hxF
  obtain ⟨s, hs, hsG, hsF⟩ := exists_lt_mem_forall_notMem (hF.preimage hγ) (hG.preimage hγ)
    (preimage_mono hFG) h0 r.2.1 hrF
  have : CompactSpace Iᵒᵈ := inferInstanceAs (CompactSpace I)
  obtain ⟨t, ht, htG, htF⟩ : ∃ t > r, γ t ∈ G ∧ ∀ u, r ≤ u → u ≤ t → γ u ∉ F := by
    obtain ⟨t, ht, htG, htF⟩ := exists_lt_mem_forall_notMem (X := Iᵒᵈ) (hF.preimage hγ)
      (hG.preimage hγ) (preimage_mono hFG) h1 r.2.2 hrF
    exact ⟨t, ht, htG, fun u h h' => htF u ⟨h', h⟩⟩
  have hst (u : I) (hu : u ∈ Icc s t) : γ u ∉ F :=
    (le_total u r).elim (fun h => hsF u ⟨hu.1, h⟩) fun h => htF u h hu.2
  have hlines (u : I) (hu : u ∈ Icc s t) : g (γ u) ∈ Q.lines :=
    ⟨l, by rw [hg, ← hl, labelAt, labelAt, hlt (hst u hu), hxs], hl1⟩
  have hQ (u : I) (hu : u ∈ Icc s t) : (Q.support (g (γ u)).1).card = 2 :=
    hcard (hlines u hu) fun h => hst u hu (hv _ (hγl u) (.inr h))
  obtain ⟨a', b', hab', hs'⟩ := Finset.card_eq_two.1 (hQ s ⟨le_rfl, (hs.trans ht).le⟩)
  refine ⟨a, b, a', b', s, t, hab, hab', hxs, (hline s (hst s ⟨le_rfl, (hs.trans ht).le⟩)).1,
    (hline t (hst t ⟨(hs.trans ht).le, le_rfl⟩)).2, hrx ▸ ⟨hs, ht⟩, fun y hy hys => ?_⟩
  obtain ⟨u, rfl, huy⟩ := hγx y hy
  rw [← huy] at hys ⊢
  refine ⟨hst u hys, ?_, ?_⟩
  · rw [← hs']
    refine isPreconnected_Icc.induction₂ (s := Icc s t)
      (fun u v => Q.support (g (γ u)).1 = Q.support (g (γ v)).1) (fun v hv => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hys ⟨le_rfl, (hs.trans ht).le⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((g.continuous.comp hγ).continuousAt.eventually (eventually_support_subset (g (γ v))))]
      with w hw hvw
    exact Finset.eq_of_subset_of_card_le hvw ((hQ w hw).trans (hQ v hv).symm).le
  · rintro (h | h)
    · exact (Subtype.ext h : u = s) ▸ hsG
    · exact (Subtype.ext h : u = t) ▸ htG

/-- **The walls near the lines.**  A homeomorphism that keeps labels, is piecewise linear along the
lines, and is piecewise linear on the walls at the points of a closed set, which contains the
vertices of the lines and what goes to vertices, becomes piecewise linear on the walls near all
lines by a motion of the source that keeps the open simplices and rests near the closed set. -/
theorem exists_isotopy_isPLOnAt_pages (hP : P.Frontier) (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, Q.labelAt (g x) = P.labelAt x) {F : Set P.Space} (hF : IsClosed F)
    (hv : ∀ x ∈ P.lines, (P.support x.1).card = 1 ∨ (Q.support (g x).1).card = 1 → x ∈ F)
    (hgF : ∀ x ∈ F, IsPLOnAt g P.walls x) (hgl : ∀ x ∈ P.lines, IsPLOnAt g P.lines x) :
    ∃ (V : Set P.Space) (T : SupportedIsotopy P.Space Vᶜ), IsOpen V ∧ F ⊆ V ∧
      (∀ t x, P.support (T.slice t x).1 = P.support x.1) ∧
      ∀ x ∈ P.lines, IsPLOnAt (fun x => g (T.slice 1 x)) P.walls x := by
  let K : Set P.Space := {x | x ∈ P.lines ∧ ¬IsPLOnAt g P.walls x}
  have hK : IsClosed K := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxl : x ∈ P.lines
    · have h : IsPLOnAt g P.walls x := by_contra fun h => hx ⟨hxl, h⟩
      filter_upwards [h.eventually (lines_subset_walls hxl)] with y hy h using
        h.2 (hy (lines_subset_walls h.1))
    · filter_upwards [(isClosed_lines hP).isOpen_compl.mem_nhds hxl] with y hy h using hy h.1)
  let p (S : Set P.Space) : Prop := ∀ f : P.Space ≃ₜ Q.Space,
    (∀ x, Q.labelAt (f x) = P.labelAt x) → (∀ x ∈ P.lines, f x = g x) →
    (∀ x ∈ P.lines, IsPLOnAt g P.walls x → IsPLOnAt f P.walls x) →
    ∃ (C : Set P.Space) (T : SupportedIsotopy P.Space C), IsClosed C ∧ C ⊆ Fᶜ ∧
      (∀ t x, P.support (T.slice t x).1 = P.support x.1) ∧
      (∀ t, ∀ x ∈ P.lines, T.slice t x = x) ∧
      ∀ x ∈ P.lines, (IsPLOnAt f P.walls x ∨ x ∈ S) →
        IsPLOnAt (fun x => f (T.slice 1 x)) P.walls x
  suffices h : p K by
    obtain ⟨C, T, hC, hCF, hT, -, h⟩ := h g hg (fun _ _ => rfl) fun _ _ h => h
    exact ⟨Cᶜ, supportedIsotopyMono T (compl_compl C).ge, hC.isOpen_compl,
      subset_compl_comm.1 hCF, hT, fun x hx => h x hx (or_iff_not_imp_left.2 fun h' => ⟨hx, h'⟩)⟩
  refine hK.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact fun f _ _ _ => ⟨∅, .refl, isClosed_empty, empty_subset _, fun _ _ => rfl,
      fun _ _ _ => rfl, fun x _ h => h.resolve_right (notMem_empty x)⟩
  · intro S S' hS h f hf hfg hfw
    obtain ⟨C, T, hC, hCF, hT, hTl, h⟩ := h f hf hfg hfw
    exact ⟨C, T, hC, hCF, hT, hTl, fun x hx h' => h x hx (h'.imp_right (@hS x))⟩
  · intro S S' h h' f hf hfg hfw
    obtain ⟨C, T, hC, hCF, hT, hTl, h⟩ := h f hf hfg hfw
    obtain ⟨C', T', hC', hCF', hT', hTl', h'⟩ := h' ((T.slice 1).trans f)
      (fun x => (hf _).trans (congrArg P.label (hT 1 x)))
      (fun x hx => (congrArg f (hTl 1 x hx)).trans (hfg x hx))
      fun x hx hx' => h x hx (.inl (hfw x hx hx'))
    let T₁ := (supportedIsotopyMono T' (P := C ∪ C') subset_union_right).trans
      (supportedIsotopyMono T subset_union_left)
    have hT₁ (t x) : T₁.slice t x = T.slice t (T'.slice t x) := SupportedIsotopy.trans_slice ..
    refine ⟨C ∪ C', T₁, hC.union hC', union_subset hCF hCF', fun t x => ?_, fun t x hx => ?_,
      fun x hx hx' => ?_⟩
    · rw [hT₁, hT, hT']
    · rw [hT₁, hTl' t x hx, hTl t x hx]
    · simp only [hT₁]
      refine h' x hx ?_
      rcases hx' with hx' | hx' | hx'
      exacts [.inl (h x hx (.inl hx')), .inl (h x hx (.inr hx')), .inr hx']
  · rintro x ⟨hx, hgx⟩
    obtain ⟨a, b, a', b', s, t, hab, hab', hxs, hs, ht, hxst, h⟩ := exists_segment_edge hP g hg hF
      hK.isOpen_compl (fun y hy h => h.2 (hgF y hy)) hv hx fun h => hgx (hgF x h)
    have hc (v : ℕ) : Continuous fun y : P.Space => y.1 v :=
      (continuous_apply v).comp continuous_subtype_val
    have hxa : x.1 a ≠ 0 := (ne_zero_iff_mem_support x a).2 (by simp [hxs])
    refine ⟨{y | y.1 a ≠ 0 ∧ y.1 b ∈ Ioo s t}, mem_nhdsWithin_of_mem_nhds ?_,
      fun f hf hfg hfw => ?_⟩
    · filter_upwards [(hc a).continuousAt.eventually_ne hxa,
        (hc b).continuousAt.eventually_mem (Ioo_mem_nhds hxst.1 hxst.2)] with y h1 h2
        using ⟨h1, h2⟩
    have hst := hxst.1.trans hxst.2
    obtain ⟨l, hl, hl1⟩ := hx
    have hsl {y : P.Space} (hy : P.support y.1 = {a, b}) : y ∈ P.lines :=
      ⟨l, by rw [← hl, labelAt, labelAt, hy, hxs], hl1⟩
    have hsupp {y : P.Space} (hy : y.1 a + y.1 b = 1 ∧ y.1 b ∈ Icc s t) :
        P.support y.1 = {a, b} :=
      (support_eq_pair_iff hab).2 ⟨hy.1, fun h0 => by linarith [hy.1, hy.2.2],
        (hs.trans_le hy.2.1).ne'⟩
    obtain ⟨U, hU, hAU, hUF⟩ := normal_exists_closure_subset
      (s := {y : P.Space | y.1 a + y.1 b = 1 ∧ y.1 b ∈ Icc s t})
      (t := Fᶜ ∩ {y | y.1 a ≠ 0 ∧ y.1 b ≠ 0})
      ((isClosed_eq ((hc a).add (hc b)) continuous_const).inter (isClosed_Icc.preimage (hc b)))
      (hF.isOpen_compl.inter ((isOpen_ne.preimage (hc a)).inter (isOpen_ne.preimage (hc b))))
      fun y hy => ⟨(h y (hsupp hy) hy.2).1, (ne_zero_iff_mem_support y a).2 (by simp [hsupp hy]),
        (ne_zero_iff_mem_support y b).2 (by simp [hsupp hy])⟩
    obtain ⟨T, hT, hTl, hTw⟩ := exists_isotopy_isPLOnAt_segment hP f hf hab hab'
      (hxs ▸ hl : P.label {a, b} = some l) hl1 hs hst ht
      (fun y hy hys => by rw [hfg y (hsl hy)]; exact (h y hy hys).2.1)
      (fun y hy hys => (hgl y (hsl hy)).congr (.of_forall fun z hz => hfg z hz))
      (fun y hy hys => hfw y (hsl hy) (by_contra fun hn => (h y hy (by
        rcases hys with hys | hys <;> rw [hys]
        exacts [⟨le_rfl, hst.le⟩, ⟨hst.le, le_rfl⟩])).2.2 hys ⟨hsl hy, hn⟩))
      hU (fun y hy hys => hAU ⟨(add_eq_one_iff y.2 hab).2 hy.le, hys⟩) fun y hy => (hUF hy).2
    exact ⟨closure U, supportedIsotopyMono T subset_closure, isClosed_closure,
      fun y hy => (hUF hy).1, hT, hTl, fun y hy hy' => hTw y hy (hy'.symm.imp_left fun h =>
        ⟨support_eq_of_mem_lines hab hy h.1 (hs.trans h.2.1).ne', Ioo_subset_Icc_self h.2⟩)⟩

end StratifiedComplex

end DefectTQFT

end
