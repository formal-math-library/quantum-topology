/-
A null clasper whose node has a loop gives the same surgery as a null Y-graph.
-/
import Canon.Knot.NullType.Witnesses.EdgeCut
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Exists
import Canon.Lemmas.FurtherNotions.NullClaspers.Trees

/-!
# Null claspers with a loop
-/

open Set Function TopologicalSpace Clasper Clasper.TreeSurgery
open FurtherTheory.NullMove FurtherTheory.HomologyCylinders FurtherTheory.SurgeryBracket
open FurtherNotions.NullClaspers FurtherNotions.NullFission
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

open scoped unitInterval in
/-- A loop which runs in the chart of a node contracts there. -/
theorem nullhomotopic_of_node {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {X : Opens M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn}
    (hX : ∀ p ∈ nodeDomain, χ (Sum.inr (Sum.inr v)) p ∈ X) {g : Circle → ℝ × ℂ}
    (hg : Continuous g) (hm : ∀ z, g z ∈ nodeDomain) {c : C(Circle, X)}
    (hc : ∀ z : Circle, (c z : M) = χ (Sum.inr (Sum.inr v)) (g z)) : c.Nullhomotopic := by
  have h1 : ∀ p : I × Circle, (1 - (p.1 : ℝ)) • g p.2 ∈ nodeDomain := fun p =>
    smul_mem_nodeDomain (hm p.2) (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1])
  let F : C(I × Circle, X) := ⟨fun p => ⟨_, hX _ (h1 p)⟩,
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hg.comp continuous_snd)) h1).subtype_mk _⟩
  refine ⟨F (1, 1), ⟨F, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · simp [F, hc]
  · simp [F]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {s l r f : ℝ × ℂ → ℝ × ℂ} {ν : Bool → ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}

/-- A clasper with one leaf and one node, which is connected, has a loop at its node. -/
theorem exists_loop {nl nd nn ne : ℕ} [IsEmpty (Fin nd)] (hl : nl = 1) (hn : nn = 1)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (hc : (incidenceGraph ends).Connected) : ∃ (v : Fin nn) (i j : Fin 3), i ≠ j ∧
      (ends (.inr (.inr (v, i)))).1 = (ends (.inr (.inr (v, j)))).1 := by
  subst hl hn
  obtain ⟨v, k, hk⟩ := exists_ends_node hc (by
    rcases nd with _ | nd
    · rfl
    · exact isEmptyElim (0 : Fin (nd + 1))) one_pos 0
  -- the other end of the edge at another slot
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ k := ⟨k + 1, by simp⟩
  obtain ⟨y, hy⟩ := ends.surjective ((ends (.inr (.inr (v, i)))).1, !(ends (.inr (.inr (v, i)))).2)
  have hne : (ends (.inl 0)).1 ≠ (ends (.inr (.inr (v, i)))).1 := fun e => by
    rcases Bool.eq_or_eq_not (ends (.inr (.inr (v, i)))).2 (ends (.inl 0)).2 with h | h
    · exact Sum.inr_ne_inl (ends.injective (Prod.ext e.symm h))
    · have : ends (.inr (.inr (v, i))) = ends (.inr (.inr (v, k))) :=
        hk ▸ Prod.ext e.symm h
      exact hi (congrArg Prod.snd (Sum.inr_injective (Sum.inr_injective (ends.injective this))))
  rcases y with a | d | ⟨u, j⟩
  · obtain rfl := Subsingleton.elim a 0
    exact absurd (congrArg Prod.fst hy) hne
  · exact isEmptyElim d
  · obtain rfl := Subsingleton.elim u v
    refine ⟨u, i, j, fun e => ?_, (congrArg Prod.fst hy).symm⟩
    subst e
    have := congrArg Prod.snd hy
    simp at this

section Tubes

variable {nl nd nn ne : ℕ} [IsEmpty (Fin nd)] {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {v : Fin nn} {i : Fin 3}

/-- The solid tori of the clasper after the cut. -/
def cutTube (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (v : Fin nn) (i : Fin 3) (s l r : ℝ × ℂ → ℝ × ℂ)
    (z : (Fin ne ⊕ Unit) × Bool) (q : ℝ × ℂ) : M :=
  χ (cutStar v (placeStar ((cutEnds ends v i).symm z)))
    (cutMove i s l r (placeStar ((cutEnds ends v i).symm z))
      (slotRot (placeSlot ((cutEnds ends v i).symm z)) (stdTube q)))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
/-- The solid tori of the new edge. -/
theorem cutTube_inr (b : Bool) : cutTube ends χ v i s l r (.inr (), b) =
    (χ (.inr (.inr v)) ∘ slotRot i) ∘ bif b then l ∘ stdTube else s ∘ stdTube := by
  funext q
  rw [cutTube, ← cutEnds_inr (ends := ends) (v := v) (i := i), Equiv.symm_apply_apply]
  cases b
  · rw [cutPlace_false]
    show χ (.inr (.inr v)) (slotRot i (s (slotRotInv i (slotRot i (stdTube q))))) = _
    rw [slotRotInv_slotRot]
    rfl
  · rw [cutPlace_true]
    show χ (.inr (.inr v)) (slotRot i (l (slotRot 0 (stdTube q)))) = _
    rw [slotRot_zero]
    rfl

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
/-- The solid torus which takes over the place of the cut. -/
theorem cutTube_self (q : ℝ × ℂ) :
    cutTube ends χ v i s l r (.inl (ends (.inr (.inr (v, i)))).1, (ends (.inr (.inr (v, i)))).2) q =
      χ (.inr (.inr v)) (slotRot i (r (stdTube q))) := by
  rw [cutTube, ← cutEnds_inl (v := v) (i := i), Equiv.symm_apply_apply, cutPlace_self]
  show χ (.inr (.inr v)) (slotRot i (r (slotRot 0 (stdTube q)))) = _
  rw [slotRot_zero]

variable [Subsingleton (Fin nn)] (h : IsLoopCut s l r f ν S)
include h

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
/-- The other solid tori stay the same. -/
theorem cutTube_of_ne {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hx : x ≠ .inr (.inr (v, i))) (t : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : cutTube ends χ v i s l r (.inl (ends x).1, (ends x).2) (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  rw [cutTube, ← cutEnds_inl (v := v) (i := i), Equiv.symm_apply_apply, cutMove_slotRot_of_ne h hx
    (.inr (stdTube_mem_tubeRegion t (hw.trans (by norm_num)))), ← endConstituent_eq_cutStar]

end Tubes

/-! ### The part of a node before the middle of its bands -/

/-- The part of the domain of a node up to the middle of its three bands. -/
def nearDomain : Set (ℝ × ℂ) := {p | p ∈ nodeDomain ∧ ∀ k, (slotRotInv k p).2.re < 13 / 5}

/-- A point of the domain of a node beyond the abscissa `13/5` at a slot lies in the band there. -/
theorem slotRotInv_mem_stdOverlap {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {k : Fin 3}
    (hx : 13 / 5 ≤ (slotRotInv k p).2.re) : slotRotInv k p ∈ stdOverlap := by
  have hh : |(slotRotInv k p).1| < 1 := by
    rcases hp with h | h
    · exact h.1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      exact hq.1
  rcases mem_disc_or_strip_of_lt_re hp (k := k) (by linarith) with h | h
  · rw [← norm_slotRotInv_snd k] at h
    have h1 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    have h2 := (Complex.re_le_norm _).trans_lt h
    exact ⟨hh, by linarith, by linarith, abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)⟩
  · exact ⟨hh, by linarith, h.2.2⟩

/-- The part before the middle of the bands is open. -/
theorem isOpen_nearDomain : IsOpen nearDomain := by
  have hc : ∀ k, Continuous (slotRotInv k) := fun k => continuous_iff_continuousAt.2 fun p =>
    (smoothPosAt_slotRotInv k p).continuousAt
  rw [nearDomain, ofPred_and]
  exact isOpen_nodeDomain.inter (by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt
      (Complex.continuous_re.comp (continuous_snd.comp (hc k))) continuous_const)

theorem slotRotInv_eq (k : Fin 3) (p : ℝ × ℂ) : slotRotInv k p = slotRot (-k) p := by
  have h := slotRotInv_slotRot_eq k 0 p
  rwa [slotRot_zero, zero_sub] at h

/-- The part before the middle of the bands is symmetric under the turns to the slots. -/
theorem slotRot_mem_nearDomain (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ nearDomain) :
    slotRot k p ∈ nearDomain := by
  refine ⟨slotRot_mem_nodeDomain' k hp.1, fun j => ?_⟩
  have h := hp.2 (j - k)
  rwa [slotRotInv_eq, neg_sub, ← slotRotInv_slotRot_eq] at h

section Exchange

variable {nl nd nn ne : ℕ} {γ : Set M} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn}
include hA

omit [T2Space M] in
/-- A point of the node off the bands is no other point of a chart. -/
theorem eq_of_apply_eq_of_notMem {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hb : ∀ k, slotRotInv k p ∉ stdOverlap) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {q : ℝ × ℂ}
    (hq : q ∈ chartDomain c) (e : χ c q = χ (.inr (.inr v)) p) : c = .inr (.inr v) ∧ q = p := by
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hq hp).1 e with h | ⟨x, y, -, -, -, -, z, hz, -, rfl⟩
  · exact h
  · have := hb (endSlot y)
    rw [slotRotInv_slotRot] at this
    exact absurd (stdOverlap_stdFlip_mem _ hz) this

omit [T2Space M] in
/-- The chart of a node is injective before the middle of the bands. -/
theorem injOn_nearDomain : InjOn (χ (.inr (.inr v))) nearDomain := by
  intro p hp q hq e
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hp.1 hq.1).1 e with h | ⟨x, y, -, -, -, -, z, hz, e1, e2⟩
  · exact h.2
  · have h1 := hp.2 (endSlot x)
    have h2 := hq.2 (endSlot y)
    rw [e1, slotRotInv_slotRot] at h1
    rw [e2, slotRotInv_slotRot] at h2
    have h3 : (stdFlip (twist (ends x).1) z).2.re = 26 / 5 - z.2.re := by
      cases twist (ends x).1 <;> simp [stdFlip]
    linarith

variable [IsEmpty (Fin nd)] [Subsingleton (Fin nn)] (h : IsLoopCut s l r f ν S)
include h

/-- **The surgery at the new edge** is realised inside the manifold; it carries the other new solid
tori to the old ones. -/
theorem exists_exchange_cut (v : Fin nn) (i : Fin 3) : ∃ (ν' : Bool → ℝ × ℂ → M) (f' : M → M),
    IsSupportedExchange o (fun b => cutTube ends χ v i s l r (.inr (), b)) ν' f'
      (χ (.inr (.inr v)) ∘ slotRot i '' S) ∧
    ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      f' (cutTube ends χ v i s l r (.inl (ends x).1, (ends x).2) (t, w)) =
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  have hS : ∀ p ∈ S, p ∈ nodeDomain ∧ ∀ k, slotRotInv k p ∉ stdOverlap := fun p hp =>
    ⟨(h.subset hp).1, fun k hk => (h.subset hp).2
      (mem_iUnion.2 ⟨k, _, hk, slotRot_slotRotInv k p⟩)⟩
  have hSn : S ⊆ nearDomain := fun p hp => ⟨(hS p hp).1, fun k => lt_of_not_ge fun hx =>
    (hS p hp).2 k (slotRotInv_mem_stdOverlap (hS p hp).1 hx)⟩
  have hj : ∀ p ∈ nearDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (χ (.inr (.inr v))) (slotRot i p) :=
    fun p hp => (hA.1 (.inr (.inr v))).contMDiffAt
      (isOpen_nodeDomain.mem_nhds (slotRot_mem_nodeDomain' i hp.1))
  have hne : nearDomain.Nonempty := ⟨0, .inl (by simp), fun k => by simp [slotRotInv]⟩
  obtain ⟨ν', f', h', hf'⟩ := exists_supportedExchange_comp (o := o) h.exchange isOpen_nearDomain
    hne hSn (j := χ (.inr (.inr v)) ∘ slotRot i)
    (fun p hp => ((hj p hp).comp p (smoothPosAt_slotRot i p).contMDiffAt).contMDiffWithinAt)
    (fun p hp q hq e => slotRot_injective i (injOn_nearDomain hA (slotRot_mem_nearDomain i hp)
      (slotRot_mem_nearDomain i hq) e))
    fun p hp => ((hA.2.1 (.inr (.inr v)) _ (slotRot_mem_nodeDomain' i hp.1)).2).comp
      (smoothPosAt_slotRot i p).preservesAt ((hj p hp).mdifferentiableAt (by simp))
      ((smoothPosAt_slotRot i p).contMDiffAt.mdifferentiableAt (by simp))
  -- a point of a chart which is moved comes from the support
  have hfix : ∀ {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {q : ℝ × ℂ}, q ∈ chartDomain c →
      (c = .inr (.inr v) → slotRotInv i q ∉ S) → f' (χ c q) = χ c q := fun {c q} hq hc => by
    refine h'.apply_of_notMem _ ?_
    rintro ⟨p, hp, e⟩
    obtain ⟨rfl, rfl⟩ := eq_of_apply_eq_of_notMem hA (slotRot_mem_nodeDomain' i (hS p hp).1)
      (fun k => by
        have := (hS p hp).2 (k - i)
        rwa [slotRotInv_eq, neg_sub, ← slotRotInv_slotRot_eq] at this) hq e.symm
    exact hc rfl (by rwa [slotRotInv_slotRot])
  refine ⟨ν', f', ?_, fun x t w hw => ?_⟩
  · convert h' using 2 with b
    rw [cutTube_inr]
  have hq := stdTube_mem_tubeRegion t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
  have hl := (stdTube_mem_leafDomain_of_norm_le_two t (hw.trans one_le_two)).1
  by_cases hx : x = .inr (.inr (v, i))
  · subst hx
    rw [cutTube_self]
    show f' (χ (.inr (.inr v)) (slotRot i (r (stdTube (t, w))))) =
      χ (.inr (.inr v)) (slotRot i (stdTube (t, w)))
    obtain ⟨-, hr, hr'⟩ := h.right _ hl
    by_cases hb : stdTube (t, w) ∈ stdOverlap
    · rw [h.right_eq _ hb]
      refine hfix (slotRot_mem_nodeDomain' i (stdOverlap_subset_nodeDomain hb)) fun _ hm => ?_
      rw [slotRotInv_slotRot] at hm
      refine (hS _ hm).2 0 ?_
      rwa [slotRotInv_eq, neg_zero, slotRot_zero]
    · have h1 : stdTube (t, w) ∈ nearDomain := ⟨by
        rw [← slotRot_zero (stdTube (t, w))]
        exact slotRot_mem_nodeDomain 0 hl.1, fun k => lt_of_not_ge fun hk => ?_⟩
      have h2 : r (stdTube (t, w)) ∈ nearDomain := ⟨hr, fun k => lt_of_not_ge fun hk => ?_⟩
      · rw [← h.map_tube t w hw] at h1
        refine (hf' _ h2 h1).trans ?_
        rw [h.map_tube t w hw]
        rfl
      · have hk' := slotRotInv_mem_stdOverlap hr hk
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [slotRotInv_eq, neg_zero, slotRot_zero] at hk'
          rw [h.right_inj (Clasper.stdOverlap_subset_leafDomain hk') hl (h.right_eq _ hk')] at hk'
          exact hb hk'
        · have := re_slotRotInv_le_of_ne hr hk0 (by rwa [slotRotInv_eq, neg_zero, slotRot_zero])
          linarith
      · have hk' := slotRotInv_mem_stdOverlap (by
          rw [← slotRot_zero (stdTube (t, w))]
          exact slotRot_mem_nodeDomain 0 hl.1) hk
        rw [slotRotInv_eq] at hk'
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [neg_zero, slotRot_zero] at hk'
          exact hb hk'
        · exact slotRot_stdTube_notMem_stdOverlap (neg_ne_zero.2 hk0) t hw hk'
  · rw [cutTube_of_ne h hx t hw]
    refine hfix (slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (hw.trans one_le_two))
      fun hc hm => ?_
    rcases x with a | d | ⟨u, k⟩
    · exact Sum.inl_ne_inr hc
    · exact isEmptyElim d
    · obtain rfl := Subsingleton.elim u v
      rw [show endSlot (.inr (.inr (u, k)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) = k from rfl,
        slotRotInv_slotRot_eq] at hm
      exact h.notMem _ (sub_ne_zero.2 fun e => hx (by rw [e])) _ hq hm

end Exchange

/-! ### The replacement -/

/-- **New solid tori.**  Let the surgery along solid tori `κ₁` give the manifold back, by a map that
carries solid tori `κ₂` to `κ`.  Then `κ₁` and `κ₂` together replace `κ`. -/
theorem isReplacement_of_exchange {α β δ : Type} {κ κ₂ : α → ℝ × ℂ → M} {κ₁ ν' : β → ℝ × ℂ → M}
    {f' : M → M} {S' U : Set M} (h₁ : IsSupportedExchange o κ₁ ν' f' S') (hS : S' ⊆ U)
    {θ : δ → ℝ × ℂ → M} (hθ : IsFramedTubes o θ) (hU : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → θ x (t, w) ∈ U)
    (e : δ ≃ β ⊕ α) (he : ∀ x, Sum.elim κ₁ κ₂ x = θ (e.symm x))
    (hκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → f' (κ₂ x (t, w)) = κ x (t, w)) : IsReplacement o U κ θ := by
  intro ι μ M' _ _ _ _ o' F ν₂ hμ hF
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hn : ∀ {q : ℝ × ℂ}, q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ↔ ‖q.2‖ ≤ 1 := by
    simp
  have hF' : IsFramedTubes o (Sum.elim κ₁ κ₂) :=
    isFramedTubes_comp_injective hθ e.symm.injective he
  have h2 : IsFramedTubes o κ₂ :=
    isFramedTubes_comp_injective hF' Sum.inr_injective fun _ => rfl
  have hU' : ∀ x q, ‖q.2‖ ≤ 1 → Sum.elim κ₁ κ₂ x q ∈ U := fun x q hq => he x ▸ hU _ q.1 q.2 hq
  have h3 : IsFramedTubes o (Sum.elim μ κ₂) := isFramedTubes_sumElim
    (isFramedTubes_comp_injective hF.1 Sum.inl_injective fun _ => rfl) h2 fun x y q hq q' hq' e' =>
      hμ x q hq (e' ▸ hU' (.inr y) q' (hn.1 hq'))
  have h4 : IsFramedSurgery o (fun y => f' ∘ Sum.elim μ κ₂ y) o' F ν₂ := by
    refine isFramedSurgery_congr hF ?_
    rintro (x | x) t w hw
    · exact h₁.apply_of_notMem _ fun hm => hμ x _ (hn.2 hw) (hS hm)
    · exact hκ x t w hw
  have h5 := isFramedSurgery_sumElim h3 (by
    rintro x (y | y) q q' hq hq' e'
    · have h := hU' (.inl x) q hq
      rw [show Sum.elim κ₁ κ₂ (.inl x) q = μ y q' from e'] at h
      exact hμ y q' (hn.2 hq') h
    · exact Sum.inl_ne_inr ((hF'.2.2.2 (.inl x) (.inr y) q (hn.2 hq) q' (hn.2 hq')).1 e').1)
    ⟨isFramedTubes_comp_injective hF' Sum.inl_injective fun _ => rfl, h₁.exchange⟩ h4
  obtain ⟨ν₃, h6⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim μ θ) h5
    (((Equiv.refl ι).sumCongr e).trans ((Equiv.sumAssoc ι β α).symm.trans
      (((Equiv.sumComm ι β).sumCongr (Equiv.refl α)).trans (Equiv.sumAssoc β ι α)))) (by
      rintro (x | x)
      · rfl
      · obtain ⟨y, rfl⟩ := e.symm.surjective x
        rcases y with y | y
        · simp [← he]
        · simp [← he])
  exact ⟨F ∘ f', ν₃, h6, fun p hp => congrArg F (h₁.apply_of_notMem p fun hm => hp (hS hm))⟩

omit [T2Space M] in
/-- A clasper with a neighbourhood off `γ` is also one for `γ`. -/
theorem exists_clasper_of_disjoint {γ V : Set M} {G : GraphClasper o (∅ : Set M)} {α : Type*}
    {e : α ≃ Fin G.numEdges} {κ : α × Bool → ℝ × ℂ → M}
    (h : G.IsSurgeryTube V fun z => κ (e.symm z.1, z.2)) (hV : Disjoint V γ) :
    ∃ (C : GraphClasper o γ) (e' : α ≃ Fin C.numEdges), C.numLeaves = G.numLeaves ∧
      C.numDiskLeaves = G.numDiskLeaves ∧ C.numNodes = G.numNodes ∧ C.carrier = G.carrier ∧
      C.IsSurgeryTube V fun z => κ (e'.symm z.1, z.2) := by
  have hT := h.mapOn (o' := o) (γ' := γ) (j := id) (fun x _ => contMDiffAt_id) (injOn_id _)
    (fun x _ => o.preservesAt_id x) (fun x _ => BoundarylessManifold.isInteriorPoint)
    (fun x hx => iff_of_false (disjoint_left.1 hV hx) (notMem_empty x)) subset_rfl
  rw [image_id] at hT
  exact ⟨_, e, rfl, rfl, rfl, (GraphClasper.carrier_mapOn ..).trans (image_id _), hT⟩

/-- **A null clasper whose node has a loop gives the same surgery as a null Y-graph** near it. -/
theorem exists_yGraph_of_loop {G : GraphClasper o K.carrier} (hG : G.IsNullClasper K)
    (hc : IsConnected G.carrier) (hn : G.numNodes = 1) (hl : G.numLeaves = 1) {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    ∃ (C : GraphClasper o K.carrier) (V : Set M) (θ : Fin C.numEdges × Bool → ℝ × ℂ → M),
      C.IsYGraph ∧ C.IsNullClasper K ∧ C.IsSurgeryTube V θ ∧ V ⊆ U ∧ IsReplacement o U κ θ := by
  obtain ⟨s, l, r, f, ν, S, h⟩ := exists_isLoopCut
  have hKU := disjoint_of_isSurgeryTube hG.1.1 hκ
  have hκ' := hκ
  obtain ⟨ends, twist, χ, hχ, hU, hχκ⟩ := hκ
  have : IsEmpty (Fin G.numDiskLeaves) := by
    rw [hG.1.1]
    infer_instance
  have : Subsingleton (Fin G.numNodes) := by
    rw [hn]
    infer_instance
  have hcon := hχ.connected_incidenceGraph hc
  obtain ⟨v, i, j, hij, he⟩ := exists_loop hl hn ends hcon
  obtain ⟨C₀, eF, hd, hN, hT, hC₀⟩ := (isStarAtlas_cut h hχ v i).exists_graphClasper
  have hT := hT (cutTube ends χ v i s l r) fun x t w _ => by
    rw [cutTube, Equiv.symm_apply_apply]
    rfl
  have hVU : (⋃ c, (χ (cutStar v c) ∘ cutMove i s l r c) '' starDomain c) ⊆ U := by
    rw [hU]
    rintro _ ⟨_, ⟨c, rfl⟩, p, hp, rfl⟩
    exact mem_iUnion.2 ⟨_, _, cutMove_mem h hp, rfl⟩
  -- the leaves are joined to the node
  have hcc : IsConnected C₀.carrier := by
    have hstep : ∀ {k : Fin 3} {x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3},
        (ends (.inr (.inr (v, k)))).1 = (ends x).1 → k ≠ i →
        ∃ a b, (cutEnds ends v i a).1 = (cutEnds ends v i b).1 ∧ placeStar a = .inr v ∧
          placeStar b = placeStar (cutPlace v i (.inl x)) := fun {k x} hk hki =>
      ⟨cutPlace v i (.inl (.inr (.inr (v, k)))), cutPlace v i (.inl x), by
        rw [cutEnds_inl, cutEnds_inl, hk], by
        rw [cutPlace_node fun e => hki (congrArg Prod.snd e)]
        rfl, rfl⟩
    refine hC₀ (.inr v) fun c => ?_
    rcases c with (a | ⟨⟨⟩⟩) | u
    · obtain ⟨u, k, hk⟩ := exists_ends_node hcon hG.1.1 (by omega) a
      obtain rfl := Subsingleton.elim u v
      have hk := congrArg Prod.fst hk
      by_cases hki : k = i
      · subst hki
        refine .single ?_
        have := hstep (he.symm.trans hk) hij.symm
        rwa [cutPlace_leaf] at this
      · refine .single ?_
        have := hstep hk hki
        rwa [cutPlace_leaf] at this
    · refine .single ?_
      have := hstep he.symm hij.symm
      rwa [cutPlace_self] at this
    · refine .single ⟨cutPlace (nd := G.numDiskLeaves) v i (.inr ((), false)),
        cutPlace (nd := G.numDiskLeaves) v i (.inr ((), true)), ?_, ?_, ?_⟩
      · rw [cutEnds_inr, cutEnds_inr]
      · rw [cutPlace_false]
        rfl
      · rw [cutPlace_true]
        rfl
    · obtain rfl := Subsingleton.elim u v
      exact .refl
  have hl₀ : C₀.numLeaves = 3 := by
    have h1 := G.two_mul_numEdges_eq
    have h2 := C₀.two_mul_numEdges_eq
    have h3 := Fintype.card_congr eF
    have h4 := hG.1.1
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nat.card_eq_fintype_card]
      at h3 hN
    omega
  -- the clasper in the complement of the knot
  obtain ⟨C, e, hCl, hCd, hCn, hCc, hθ⟩ := exists_clasper_of_disjoint hT (hKU.mono_left hVU)
  have hn' : C.numNodes = 1 := by rw [hCn, hN, Nat.card_fin, hn]
  have hc' : IsConnected C.carrier := hCc ▸ hcc
  refine ⟨C, _, _, ⟨hn', hCl.trans hl₀, hCd.trans hd, hc'⟩, ?_, hθ, hVU, ?_⟩
  · have hO : ∀ p ∈ nodeDomain, χ (.inr (.inr v)) p ∈ K.complement := fun p hp =>
      (K.mem_complement _).2 fun i t e => hχ.2.2.2.2.2.2.2.2.1 v p hp (mem_iUnion.2 ⟨i, t, e⟩)
    have hnull : ∀ {m : ℝ × ℂ → ℝ × ℂ}, (∀ t, ContinuousAt m (stdTube (t, 0)) ∧
        m (stdTube (t, 0)) ∈ nodeDomain) → ∀ {c : C(Circle, K.complement)},
        (∀ z : Circle, (c z : M) =
          χ (.inr (.inr v)) (slotRot i (m (stdTube ((z : ℂ).arg, 0))))) → IsNullLoop c :=
      fun {m} hm {c} hc => isNullLoop_of_nullhomotopic (nullhomotopic_of_node hχ hO
        ((contDiff_slotRot i).continuous.comp (continuous_iff_continuousAt.2 fun z =>
          (hm _).1.comp (f := fun z : Circle => stdTube ((z : ℂ).arg, 0))
            (continuous_stdTube_arg continuous_id continuous_const).continuousAt))
        (fun z => slotRot_mem_nodeDomain' i (hm _).2) hc)
    have hL : ∀ t, stdTube (t, 0) ∈ leafDomain := fun t =>
      (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1
    have hN' : ∀ t, stdTube (t, 0) ∈ nodeDomain := fun t => by
      rw [← slotRot_zero (stdTube (t, 0))]
      exact slotRot_mem_nodeDomain 0 (hL t).1
    refine (isNullClasper_iff_core ((GraphClasper.isAllowable_iff_of_isConnected hc').2
      ⟨hCd.trans hd, by omega⟩) (by omega) hθ).2 ?_
    rintro ⟨y, b⟩ c hc
    obtain ⟨y | ⟨⟨⟩⟩, rfl⟩ := e.surjective y <;> simp only [Equiv.symm_apply_apply] at hc
    · obtain ⟨x, hx⟩ := ends.surjective (y, b)
      obtain ⟨rfl, rfl⟩ : y = (ends x).1 ∧ b = (ends x).2 := ⟨by rw [hx], by rw [hx]⟩
      by_cases hxv : x = .inr (.inr (v, i))
      · subst hxv
        exact hnull (m := r) (fun t => ⟨(h.right _ (hL t)).1.continuousAt, (h.right _ (hL t)).2.1⟩)
          fun z => (hc z).trans (cutTube_self _)
      · exact (isNullClasper_iff_core hG.1 hG.2.1 hκ').1 hG (ends x) c fun z => (hc z).trans
          ((cutTube_of_ne h hxv _ (by simp)).trans (hχκ x _ 0 (by simp)).symm)
    · cases b
      · exact hnull (m := s) (fun t => ⟨(h.node _ (hN' t)).1.continuousAt, (h.node _ (hN' t)).2.1⟩)
          fun z => (hc z).trans (congrFun (cutTube_inr false) _)
      · exact hnull (m := l) (fun t => ⟨(h.left _ (hL t)).1.continuousAt, (h.left _ (hL t)).2.1.1⟩)
          fun z => (hc z).trans (congrFun (cutTube_inr true) _)
  · obtain ⟨ν', f', h', hf'⟩ := exists_exchange_cut hχ h v i
    refine isReplacement_of_exchange (κ₂ := fun z => cutTube ends χ v i s l r (.inl z.1, z.2)) h' ?_
      hθ.isFramedTubes (fun x t w hw => hVU (hθ.apply_mem x t hw))
      ((e.symm.prodCongr (Equiv.refl _)).trans ((Equiv.sumProdDistrib _ _ _).trans
        ((Equiv.sumComm _ _).trans ((Equiv.punitProd Bool).sumCongr (Equiv.refl _))))) ?_ ?_
    · rw [hU]
      rintro _ ⟨p, hp, rfl⟩
      exact mem_iUnion.2 ⟨_, _, slotRot_mem_nodeDomain' i (h.subset hp).1, rfl⟩
    · rintro (b | z) <;> simp
    · intro x t w hw
      obtain ⟨x, rfl⟩ := ends.surjective x
      exact (hf' x t w hw).trans (hχκ x t w hw).symm

end StatementNotions.NullType

end
