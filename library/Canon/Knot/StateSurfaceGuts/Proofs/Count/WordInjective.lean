/-
The word of a path in a disc system determines its homotopy class.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# The word of a path determines its homotopy class

Let a disc system cut a path connected space into balls.  Off the middle discs the space is
pushed onto the balls, so two paths there with the same ends are homotopic.  Choose for every
point a path to it from a base point, compatibly off the middle discs and along the upper half of
each slab.  Conjugated by these, a path has for class the image of its word under one
homomorphism from the free group on the discs: both are multiplicative and they agree on the
paths inside a slab or off the middle discs.  So two paths with the same ends and the same word
are homotopic, and the fundamental group embeds in the free group.

## Main results

* `SkeinStructure.Guts.eq_of_multiplicative_of_local`: multiplicative invariants of paths that
  agree on small paths agree.
* `SkeinStructure.Guts.DiscSystem.homotopic_of_forall_notMem_middle`.
* `SkeinStructure.Guts.DiscSystem.homotopic_of_word_eq`.
-/

open Set Topology Metric
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc refl_trans trans_refl trans_symm
  symm_trans)
open Path.Homotopic.Quotient renaming mk -> cls
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- Two multiplicative homotopy invariants of paths that agree on the paths inside the members of
an open cover agree on all paths. -/
theorem eq_of_multiplicative_of_local {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (Φ Ψ : ∀ {x y : X}, Path x y → G)
    (hΦ : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), Φ (γ.trans δ) = Φ γ * Φ δ)
    (hΨ : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), Ψ (γ.trans δ) = Ψ γ * Ψ δ)
    (hΦh : ∀ {x y : X} {γ δ : Path x y}, γ.Homotopic δ → Φ γ = Φ δ)
    (hΨh : ∀ {x y : X} {γ δ : Path x y}, γ.Homotopic δ → Ψ γ = Ψ δ)
    (hloc : ∀ (i : ι) {x y : X} (γ : Path x y), (∀ t, γ t ∈ U i) → Φ γ = Ψ γ)
    {x y : X} (γ : Path x y) : Φ γ = Ψ γ := by
  have hrefl : ∀ x : X, Φ (Path.refl x) = Ψ (Path.refl x) := fun x =>
    let ⟨i, hi⟩ := hcov x
    hloc i _ fun _ => hi
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => γ ⁻¹' U i)
      (fun i => (hU i).preimage γ.continuous) (fun s _ => mem_iUnion.2 (hcov (γ s)))
  have step : ∀ k, Φ (γ.subpath 0 (t k)) = Ψ (γ.subpath 0 (t k)) := by
    intro k
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact hrefl _
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      have h := (⟨Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))⟩ :
        Path.Homotopic _ _)
      rw [← hΦh h, ← hΨh h, hΦ, hΨ, ih, hloc i (γ.subpath (t k) (t (k + 1))) fun s => ?_]
      have hs : γ.subpath (t k) (t (k + 1)) s ∈ range (γ.subpath (t k) (t (k + 1))) :=
        mem_range_self s
      rw [Path.range_subpath_of_le γ _ _ (htm (Nat.le_succ k))] at hs
      obtain ⟨r, hr, hrs⟩ := hs
      exact hrs ▸ hi hr
  have hcast : ∀ {a b a' b' : X} (δ : Path a b) (h : a' = a) (h' : b' = b),
      Φ (δ.cast h h') = Φ δ ∧ Ψ (δ.cast h h') = Ψ δ := by
    rintro a b a' b' δ rfl rfl
    exact ⟨rfl, rfl⟩
  have h := step n
  rw [hn n le_rfl, Path.subpath_zero_one, (hcast _ _ _).1, (hcast _ _ _).2] at h
  exact h

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The height of the push onto the balls at the time `s`. -/
def pushHeight (t s : ℝ) : ℝ :=
  t + s * (t / |t|) * max 0 (1 - |t|)

/-- Off the middle disc the push moves points outwards, and at its end out of the open slab. -/
theorem pushHeight_spec {t : ℝ} (ht : t ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    pushHeight t s ≠ 0 ∧ pushHeight t 1 ∉ Ioo (-1 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ s * max 0 (1 - |t|) := mul_nonneg hs (le_max_left _ _)
  have h1 := le_max_right (0 : ℝ) (1 - |t|)
  rcases ht.lt_or_gt with h | h
  · have e : t / |t| = -1 := by rw [abs_of_neg h, div_neg, div_self ht]
    simp only [pushHeight, e, mem_Ioo, not_and_or, not_lt]
    rw [abs_of_neg h] at h0 h1 ⊢
    exact ⟨by intro h'; nlinarith, Or.inl (by nlinarith)⟩
  · have e : t / |t| = 1 := by rw [abs_of_pos h, div_self ht]
    simp only [pushHeight, e, mem_Ioo, not_and_or, not_lt]
    rw [abs_of_pos h] at h0 h1 ⊢
    exact ⟨by intro h'; nlinarith, Or.inr (by nlinarith)⟩

/-- In the closed slab of height `1` outside the open one nothing moves. -/
theorem pushHeight_of_one_le {t : ℝ} (ht : 1 ≤ |t|) (s : ℝ) : pushHeight t s = t := by
  simp [pushHeight, max_eq_left (sub_nonpos.2 ht)]

open scoped Classical in
/-- The push of the complement of the middle discs onto the balls. -/
def push (x : X) (s : ℝ) : X :=
  if h : ∃ i p, D.slab i p = x then
    D.slab h.choose (h.choose_spec.choose.1, pushHeight h.choose_spec.choose.2 s)
  else x

omit [T2Space X] in
/-- The push in a slab. -/
theorem push_slab (i : Fin m) (p : closedBall (0 : ℂ) 1 × ℝ) (s : ℝ) :
    D.push (D.slab i p) s = D.slab i (p.1, pushHeight p.2 s) := by
  have h : ∃ j q, D.slab j q = D.slab i p := ⟨i, p, rfl⟩
  rw [push, dif_pos h]
  have hj : h.choose = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne)
      ⟨_, h.choose_spec.choose_spec⟩ ⟨p, rfl⟩
  have key : ∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × ℝ), j = i → D.slab j q = D.slab i p →
      D.slab j (q.1, pushHeight q.2 s) = D.slab i (p.1, pushHeight p.2 s) := by
    rintro j q rfl hq
    rw [(D.isOpenEmbedding_slab j).injective hq]
  exact key _ _ hj h.choose_spec.choose_spec

omit [T2Space X] in
/-- Nothing moves off the slabs of height `1`. -/
theorem push_eq_self {x : X} (hx : ∀ i, x ∉ D.slab i '' {p | |p.2| < 1}) (s : ℝ) :
    D.push x s = x := by
  by_cases h : ∃ i p, D.slab i p = x
  · obtain ⟨i, p, rfl⟩ := h
    have : 1 ≤ |p.2| := not_lt.1 fun h => hx i ⟨p, h, rfl⟩
    rw [push_slab, pushHeight_of_one_le this]
  · rw [push, dif_neg h]

omit [T2Space X] in
/-- The push keeps off the middle discs and ends in the balls. -/
theorem push_mem {x : X} (hx : x ∉ D.middle) {s : ℝ} (hs : 0 ≤ s) :
    D.push x s ∉ D.middle ∧ D.push x 1 ∈ D.cut := by
  by_cases h : ∃ i p, D.slab i p = x
  · obtain ⟨i, p, rfl⟩ := h
    have hp : p.2 ≠ 0 := fun h => hx (mem_iUnion.2 ⟨i, p, h, rfl⟩)
    obtain ⟨h0, h1⟩ := pushHeight_spec hp hs
    refine ⟨?_, ?_⟩
    · simp only [middle, mem_iUnion, not_exists, push_slab]
      rintro j ⟨q, hq, e⟩
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨q, e⟩ ⟨_, rfl⟩
      exact h0 ((congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective e)).symm.trans hq)
    · rw [push_slab]
      exact (slab_mem_cut_iff i _).2 h1
  · simp only [push, dif_neg h]
    exact ⟨hx, fun i ⟨q, _, e⟩ => h ⟨i, q, e⟩⟩

/-- The push is continuous off the middle discs. -/
theorem continuous_push :
    Continuous fun z : I × ↥D.middleᶜ => D.push (z.2 : X) (z.1 : ℝ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x, hx⟩
  have hU : IsOpen (⋃ i, D.slab i '' {p | |p.2| ≤ 1})ᶜ := by
    refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
    have he : {p : closedBall (0 : ℂ) 1 × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1) 1 := by
      ext p
      simp [abs_le]
    rw [he]
    exact ((isCompact_univ.prod isCompact_Icc).image (D.isOpenEmbedding_slab i).continuous).isClosed
  by_cases hxU : x ∈ (⋃ i, D.slab i '' {p | |p.2| ≤ 1})ᶜ
  · refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr
      (Filter.eventuallyEq_of_mem
        ((hU.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hxU) fun z hz => ?_)
    exact (D.push_eq_self (fun i ⟨p, hp, e⟩ =>
      hz (mem_iUnion.2 ⟨i, p, le_of_lt (α := ℝ) hp, e⟩)) _).symm
  · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hxU)
    have he := D.isOpenEmbedding_slab i
    have hq : q.2 ≠ 0 := fun h => hx (mem_iUnion.2 ⟨i, q, h, rfl⟩)
    have : Nonempty (closedBall (0 : ℂ) 1 × ℝ) := ⟨q⟩
    set e := he.toOpenPartialHomeomorph (D.slab i) with hedef
    have hsymm : ContinuousAt e.symm (D.slab i q) :=
      e.continuousAt_symm (by simp [hedef])
    have hval : e.symm (D.slab i q) = q := by
      have h := e.left_inv (x := q) (by simp [hedef])
      simpa [hedef] using h
    have hform : ContinuousAt (fun z : I × ↥D.middleᶜ =>
        D.slab i ((e.symm (z.2 : X)).1, pushHeight (e.symm (z.2 : X)).2 z.1))
        (s, ⟨D.slab i q, hx⟩) := by
      have h2 : ContinuousAt (fun w : (closedBall (0 : ℂ) 1 × ℝ) × ℝ =>
          (w.1.1, pushHeight w.1.2 w.2)) (q, (s : ℝ)) := by
        refine continuous_fst.fst.continuousAt.prodMk ?_
        unfold pushHeight
        fun_prop (disch := simpa using hq)
      have h1 : ContinuousAt (fun z : I × ↥D.middleᶜ => (e.symm (z.2 : X), (z.1 : ℝ)))
          (s, ⟨D.slab i q, hx⟩) :=
        (hsymm.comp_of_eq (continuous_subtype_val.comp continuous_snd).continuousAt rfl).prodMk
          (continuous_subtype_val.comp continuous_fst).continuousAt
      exact he.continuous.continuousAt.comp (h2.comp_of_eq h1 (by simp [hval]))
    refine hform.congr (Filter.eventuallyEq_of_mem ((he.isOpen_range.preimage
      (continuous_subtype_val.comp continuous_snd)).mem_nhds ⟨q, rfl⟩) ?_)
    rintro ⟨s', y, hy⟩ ⟨r, hr : D.slab i r = y⟩
    have hry : e.symm y = r := by
      have h := e.left_inv (x := r) (by simp [hedef])
      rw [← hr]
      simpa [hedef] using h
    show D.slab i ((e.symm y).1, pushHeight (e.symm y).2 s') = D.push y s'
    rw [hry, ← hr, push_slab]

/-- Two paths off the middle discs with the same ends are homotopic. -/
theorem homotopic_of_forall_notMem_middle {x y : X} (γ δ : Path x y) (hγ : ∀ t, γ t ∉ D.middle)
    (hδ : ∀ t, δ t ∉ D.middle) : γ.Homotopic δ := by
  have hx : x ∉ D.middle := γ.source ▸ hγ 0
  have hy : y ∉ D.middle := γ.target ▸ hγ 1
  let a : ↥D.middleᶜ := ⟨x, hx⟩
  let b : ↥D.middleᶜ := ⟨y, hy⟩
  let incl : C(↥D.middleᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(↥D.middleᶜ, X) := ⟨fun z => D.push z 1,
    D.continuous_push.comp (by fun_prop : Continuous fun z : ↥D.middleᶜ => ((1 : I), z))⟩
  let F : ContinuousMap.Homotopy incl r :=
    { toFun := fun z => D.push z.2 z.1
      continuous_toFun := D.continuous_push
      map_zero_left := fun z => by
        show D.push (z : X) ((0 : I) : ℝ) = z
        by_cases h : ∃ i p, D.slab i p = (z : X)
        · obtain ⟨i, p, e⟩ := h
          rw [← e, push_slab]
          simp [pushHeight]
        · rw [push, dif_neg h]
      map_one_left := fun z => rfl }
  let lift : ∀ (η : Path x y), (∀ t, η t ∉ D.middle) → Path a b := fun η h =>
    { toFun := fun t => ⟨η t, h t⟩
      continuous_toFun := η.continuous.subtype_mk _
      source' := Subtype.ext η.source
      target' := Subtype.ext η.target }
  have hball : ((lift γ hγ).map r.continuous).Homotopic ((lift δ hδ).map r.continuous) := by
    set B := connectedComponentIn D.cut (r a) with hB
    have hmem : ∀ η : Path a b, ∀ t, r (η t) ∈ B := fun η t =>
      (isPreconnected_range (r.continuous.comp η.continuous)).subset_connectedComponentIn
        ⟨0, by simp⟩ (range_subset_iff.2 fun t => (D.push_mem (η t).2 zero_le_one).2) ⟨t, rfl⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    obtain ⟨e⟩ := D.nonempty_homeomorph_ball (r a) (D.push_mem a.2 zero_le_one).2
    have : ContractibleSpace ↥B := e.contractibleSpace
    let lift' : ∀ η : Path a b, Path (⟨r a, by simpa using hmem η 0⟩ : ↥B)
        ⟨r b, by simpa using hmem η 1⟩ := fun η =>
      { toFun := fun t => ⟨r (η t), hmem η t⟩
        continuous_toFun := (r.continuous.comp η.continuous).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    exact (SimplyConnectedSpace.paths_homotopic (lift' (lift γ hγ)) (lift' (lift δ hδ))).map
      ⟨Subtype.val, continuous_subtype_val⟩
  have hγ' := Path.Homotopic.map_trans_evalAt F (lift γ hγ)
  have hδ' := Path.Homotopic.map_trans_evalAt F (lift δ hδ)
  have h : (((lift γ hγ).map incl.continuous).trans (F.evalAt b)).Homotopic
      (((lift δ hδ).map incl.continuous).trans (F.evalAt b)) :=
    hγ'.trans (((Path.Homotopic.refl _).hcomp hball).trans hδ'.symm)
  have h' := congrArg
    (fun q => Path.Homotopic.Quotient.trans q (Path.Homotopic.Quotient.symm (cls (F.evalAt b))))
    (Path.Homotopic.Quotient.eq.2 h)
  simp only [mk_trans, trans_assoc, trans_symm, trans_refl] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

/-- The straight path between two points of a slab. -/
def slabPath (i : Fin m) (a b : closedBall (0 : ℂ) 1 × ℝ) : Path (D.slab i a) (D.slab i b) :=
  haveI : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  ((PathConnectedSpace.somePath a.1 b.1).prod
    (Path.segment a.2 b.2)).map (D.isOpenEmbedding_slab i).continuous

omit [T2Space X] in
/-- All paths inside one slab with the same ends are homotopic. -/
theorem homotopic_slabPath (i : Fin m) {a b : closedBall (0 : ℂ) 1 × ℝ}
    (γ : Path (D.slab i a) (D.slab i b)) (h : ∀ t, γ t ∈ range (D.slab i)) :
    γ.Homotopic (D.slabPath i a b) := by
  have he := (D.isOpenEmbedding_slab i).isEmbedding
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let δ : Path a b :=
    { toFun := fun t => he.toHomeomorph.symm ⟨γ t, h t⟩
      continuous_toFun := he.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)
      source' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext γ.source
      target' := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext γ.target }
  have e : γ = δ.map he.continuous := Path.ext (funext fun t =>
    (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨γ t, h t⟩)).symm)
  rw [e]
  exact (SimplyConnectedSpace.paths_homotopic δ _).map ⟨_, he.continuous⟩

omit [T2Space X] in
/-- Two straight paths of one slab compose to the straight one. -/
theorem mk_slabPath_trans (i : Fin m) (a b c : closedBall (0 : ℂ) 1 × ℝ) :
    (cls (D.slabPath i a b)).trans (cls (D.slabPath i b c)) = cls (D.slabPath i a c) := by
  rw [← mk_trans, Path.Homotopic.Quotient.eq]
  refine D.homotopic_slabPath i _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs <;> exact mem_range_self _

omit [T2Space X] in
/-- A straight path between heights of one strict sign misses the middle discs. -/
theorem slabPath_notMem (i : Fin m) {a b : closedBall (0 : ℂ) 1 × ℝ}
    (h : 0 < a.2 ∧ 0 < b.2 ∨ a.2 < 0 ∧ b.2 < 0) (t : I) : D.slabPath i a b t ∉ D.middle := by
  simp only [middle, mem_iUnion, not_exists]
  rintro j ⟨q, hq, e⟩
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨q, e⟩ (mem_range_self _)
  have h' := congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective e)
  have hq' : q.2 = 0 := hq
  have hseg : Path.segment a.2 b.2 t ≠ 0 := by
    have ht := t.2
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module', smul_eq_mul]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0, h1.ne']
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h1.le, mul_pos h0 h2]
    · rcases ht.1.eq_or_lt with h0 | h0
      · simp [← h0, h1.ne]
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 h1.le), mul_pos h0 (neg_pos.2 h2)]
  exact hseg (h'.symm.trans hq')

/-- **The word determines the homotopy class**: two paths with the same ends and the same word
are homotopic. -/
theorem homotopic_of_word_eq [PathConnectedSpace X] {x y : X} {γ δ : Path x y}
    (h : D.word γ = D.word δ) : γ.Homotopic δ := by
  classical
  let V := ↥D.middleᶜ
  -- compatible paths from the base point `x` off the middle discs
  let rep : V → V := fun v => (Quotient.mk (pathSetoid V) v).out
  have hjoin : ∀ v, Joined (rep v) v := fun v =>
    @Quotient.exact _ (pathSetoid V) _ _ (Quotient.out_eq _)
  let p₀ : ∀ v : X, v ∉ D.middle → Path.Homotopic.Quotient x v := fun v hv =>
    (cls (PathConnectedSpace.somePath x (rep ⟨v, hv⟩ : X))).trans
      (cls ((hjoin ⟨v, hv⟩).somePath.map continuous_subtype_val))
  have hp₀ : ∀ {a b : X} (η : Path a b) (hη : ∀ t, η t ∉ D.middle),
      (p₀ a (η.source ▸ hη 0)).trans (cls η) = p₀ b (η.target ▸ hη 1) := by
    intro a b η hη
    let a' : V := ⟨a, η.source ▸ hη 0⟩
    let b' : V := ⟨b, η.target ▸ hη 1⟩
    let η' : Path a' b' :=
      { toFun := fun t => ⟨η t, hη t⟩
        continuous_toFun := η.continuous.subtype_mk _
        source' := Subtype.ext η.source
        target' := Subtype.ext η.target }
    have hrep : rep a' = rep b' := congrArg Quotient.out (Quotient.sound ⟨η'⟩)
    show ((cls (PathConnectedSpace.somePath x (rep a' : X))).trans
        (cls ((hjoin a').somePath.map continuous_subtype_val))).trans (cls η) =
      (cls (PathConnectedSpace.somePath x (rep b' : X))).trans
        (cls ((hjoin b').somePath.map continuous_subtype_val))
    have key : ∀ (r : V), r = rep a' → ∀ c : Path r b',
        ((cls (PathConnectedSpace.somePath x (rep a' : X))).trans
          (cls ((hjoin a').somePath.map continuous_subtype_val))).trans (cls η) =
        (cls (PathConnectedSpace.somePath x (r : X))).trans
          (cls (c.map continuous_subtype_val)) := by
      rintro r rfl c
      rw [trans_assoc, ← mk_trans]
      refine congrArg _ (Path.Homotopic.Quotient.eq.2 ?_)
      refine D.homotopic_of_forall_notMem_middle _ _ (fun t => ?_) fun t => (c t).2
      rw [Path.trans_apply]
      split_ifs
      exacts [((hjoin a').somePath _).2, hη _]
    exact key _ hrep.symm _
  -- the paths to the points of the middle discs come from above
  have hup : ∀ i (z : closedBall (0 : ℂ) 1), D.slab i (z, 1) ∉ D.middle := fun i z => by
    have := D.slabPath_notMem i (a := (z, 1)) (b := (z, 1)) (Or.inl ⟨one_pos, one_pos⟩) 0
    simpa using this
  let p : ∀ v : X, Path.Homotopic.Quotient x v := fun v =>
    if hv : v ∈ D.middle then
      ((p₀ _ (hup (mem_iUnion.1 hv).choose (mem_iUnion.1 hv).choose_spec.choose.1)).trans
        (cls (D.slabPath (mem_iUnion.1 hv).choose
          ((mem_iUnion.1 hv).choose_spec.choose.1, 1)
          (mem_iUnion.1 hv).choose_spec.choose))).cast rfl
        (mem_iUnion.1 hv).choose_spec.choose_spec.2.symm
    else p₀ v hv
  -- the reference point of the side of a slab point
  let refPt : ℝ → closedBall (0 : ℂ) 1 × ℝ := fun t =>
    (⟨0, by simp⟩, if 0 ≤ t then 1 else -1)
  have hslab : ∀ i (r : closedBall (0 : ℂ) 1 × ℝ),
      p (D.slab i r) =
        (p (D.slab i (refPt r.2))).trans (cls (D.slabPath i (refPt r.2) r)) := by
    intro i r
    have hnot : ∀ t : ℝ, D.slab i (refPt t) ∉ D.middle := fun t => by
      have := D.slabPath_notMem i (a := refPt t) (b := refPt t) (by
        rcases le_or_gt 0 t with ht | ht
        · exact Or.inl ⟨by simp [refPt, ht], by simp [refPt, ht]⟩
        · exact Or.inr ⟨by simp [refPt, not_le.2 ht], by simp [refPt, not_le.2 ht]⟩) 0
      simpa using this
    by_cases hr : D.slab i r ∈ D.middle
    · have h0 : r.2 = 0 := by
        obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hr
        obtain rfl : j = i := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨q, e⟩ ⟨r, rfl⟩
        exact (congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective e)).symm.trans hq
      have key : ∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × ℝ) (e : D.slab j q = D.slab i r),
          ((p₀ _ (hup j q.1)).trans (cls (D.slabPath j (q.1, 1) q))).cast rfl e.symm =
            (p₀ _ (hup i r.1)).trans (cls (D.slabPath i (r.1, 1) r)) := by
        intro j q e
        obtain rfl : j = i := by
          by_contra hne
          exact disjoint_left.1 (D.disjoint_range hne) ⟨q, e⟩ ⟨r, rfl⟩
        obtain rfl := (D.isOpenEmbedding_slab j).injective e
        rfl
      have e1 : p (D.slab i r) = (p₀ _ (hup i r.1)).trans (cls (D.slabPath i (r.1, 1) r)) := by
        simp only [p, dif_pos hr]
        exact key _ _ (mem_iUnion.1 hr).choose_spec.choose_spec.2
      have e2 : p (D.slab i (refPt r.2)) = p₀ _ (hnot r.2) := dif_neg (hnot r.2)
      have hpos : 0 < (refPt r.2).2 := by simp [refPt, h0]
      rw [e1, e2, ← hp₀ (D.slabPath i (refPt r.2) (r.1, 1))
        (D.slabPath_notMem i (Or.inl ⟨hpos, one_pos⟩)), trans_assoc, D.mk_slabPath_trans]
    · have h0 : r.2 ≠ 0 := fun h => hr (mem_iUnion.2 ⟨i, r, h, rfl⟩)
      have hsign : 0 < (refPt r.2).2 ∧ 0 < r.2 ∨ (refPt r.2).2 < 0 ∧ r.2 < 0 := by
        rcases h0.lt_or_gt with h | h
        · exact Or.inr ⟨by simp [refPt, not_le.2 h], h⟩
        · exact Or.inl ⟨by simp [refPt, h.le], h⟩
      simp only [p, dif_neg hr, dif_neg (hnot r.2)]
      exact (hp₀ _ (D.slabPath_notMem i hsign)).symm
  -- the two invariants
  let Φ : ∀ {a b : X}, Path a b → (FundamentalGroup X x)ᵐᵒᵖ := fun {a b} η =>
    MulOpposite.op (((p a).trans (cls η)).trans (p b).symm)
  have hmul : ∀ a b : Path.Homotopic.Quotient x x,
      (MulOpposite.op (FundamentalGroup.fromPath a) : (FundamentalGroup X x)ᵐᵒᵖ) *
          MulOpposite.op (FundamentalGroup.fromPath b) =
        MulOpposite.op (FundamentalGroup.fromPath (a.trans b)) := fun a b => rfl
  have hΦ : ∀ {a b c : X} (η : Path a b) (θ : Path b c), Φ (η.trans θ) = Φ η * Φ θ := by
    intro a b c η θ
    simp only [Φ]
    rw [hmul, mk_trans]
    refine congrArg MulOpposite.op ?_
    simp only [trans_assoc]
    rw [← trans_assoc (p b).symm (p b), symm_trans, refl_trans]
  let k : Fin m → (FundamentalGroup X x)ᵐᵒᵖ := fun i =>
    Φ (D.slabPath i (refPt (-1)) (refPt 1))
  let ψ : FreeGroup (Fin m) →* (FundamentalGroup X x)ᵐᵒᵖ := FreeGroup.lift k
  have key : ∀ {a b : X} (η : Path a b), Φ η = ψ (D.word η) := fun {a b} η => by
    refine eq_of_multiplicative_of_local D.crossings.isOpen_U D.crossings.exists_mem_U
      (fun η => Φ η) (fun η => ψ (D.word η)) hΦ (fun η θ => by rw [word_trans, map_mul])
      (fun h => by simp only [Φ, Path.Homotopic.Quotient.eq.2 h])
      (fun h => by rw [D.word_eq_of_homotopic h]) (fun c {a b} η hη => ?_) η
    have hw : D.word η = (D.crossings.g c a)⁻¹ * D.crossings.g c b :=
      D.crossings.hol_eq_of_forall_mem c η hη
    match c with
    | none =>
      have hη' : ∀ t, η t ∉ D.middle := hη
      have ha : a ∉ D.middle := η.source ▸ hη' 0
      have hb : b ∉ D.middle := η.target ▸ hη' 1
      have e : p a = p₀ a ha ∧ p b = p₀ b hb := ⟨dif_neg ha, dif_neg hb⟩
      simp only [hw, crossings, Option.elim_none, inv_one, one_mul, map_one, Φ, e.1, e.2,
        hp₀ η hη']
      rw [trans_symm]
      rfl
    | some i =>
      have hη' : ∀ t, η t ∈ range (D.slab i) := hη
      obtain ⟨r, rfl⟩ : a ∈ range (D.slab i) := η.source ▸ hη' 0
      obtain ⟨r', rfl⟩ : b ∈ range (D.slab i) := η.target ▸ hη' 1
      have eη : cls η = cls (D.slabPath i r r') :=
        Path.Homotopic.Quotient.eq.2 (D.homotopic_slabPath i η hη')
      have hred : Φ η = Φ (D.slabPath i (refPt r.2) (refPt r'.2)) := by
        simp only [Φ, eη]
        refine congrArg MulOpposite.op ?_
        rw [hslab i r, hslab i r']
        simp only [trans_assoc]
        refine congrArg _ ?_
        rw [← trans_assoc, D.mk_slabPath_trans,
          ← D.mk_slabPath_trans i (refPt r.2) (refPt r'.2) r', trans_assoc]
        refine congrArg _ ?_
        generalize cls (D.slabPath i (refPt r'.2) r') = u
        generalize (p (D.slab i (refPt r'.2))) = v
        have hs : (v.trans u).symm = u.symm.trans v.symm := by
          induction v using Path.Homotopic.Quotient.ind with | mk v =>
          induction u using Path.Homotopic.Quotient.ind with | mk u =>
          rw [← mk_trans, ← mk_symm, ← mk_symm, ← mk_symm, ← mk_trans, Path.trans_symm]
        rw [hs, ← trans_assoc, trans_symm, refl_trans]
      have hk1 : ∀ s, Φ (D.slabPath i (refPt s) (refPt s)) = 1 := fun s => by
        have := hΦ (D.slabPath i (refPt s) (refPt s)) (D.slabPath i (refPt s) (refPt s))
        have e : Φ ((D.slabPath i (refPt s) (refPt s)).trans (D.slabPath i (refPt s) (refPt s))) =
            Φ (D.slabPath i (refPt s) (refPt s)) := by
          simp only [Φ, mk_trans, D.mk_slabPath_trans]
        rw [e] at this
        exact left_eq_mul.1 this
      have hk : Φ (D.slabPath i (refPt 1) (refPt (-1))) = (k i)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← hΦ, ← hk1 1]
        simp only [Φ, mk_trans, D.mk_slabPath_trans]
      have hside : ∀ (u : closedBall (0 : ℂ) 1 × ℝ),
          refPt u.2 = (if 0 ≤ u.2 then refPt 1 else refPt (-1)) ∧
          D.crossings.g (some i) (D.slab i u) = (if 0 ≤ u.2 then FreeGroup.of i else 1) := by
        intro u
        refine ⟨by split_ifs with h <;> simp [refPt, h], ?_⟩
        exact if_congr (D.isOpenEmbedding_slab i).injective.mem_set_image rfl rfl
      have hcongr : ∀ {a a' b b' : closedBall (0 : ℂ) 1 × ℝ}, a = a' → b = b' →
          Φ (D.slabPath i a b) = Φ (D.slabPath i a' b') := by
        rintro a a' b b' rfl rfl
        rfl
      rw [hred, hw, hcongr (hside r).1 (hside r').1, (hside r).2, (hside r').2]
      by_cases hr : 0 ≤ r.2 <;> by_cases hr' : 0 ≤ r'.2
      · rw [hcongr (if_pos hr) (if_pos hr'), hk1]
        simp [hr, hr']
      · rw [hcongr (if_pos hr) (if_neg hr'), hk]
        simp [hr, hr', ψ]
      · rw [hcongr (if_neg hr) (if_pos hr')]
        simp [hr, hr', ψ, k]
      · rw [hcongr (if_neg hr) (if_neg hr'), hk1]
        simp [hr, hr']
  have e : Φ γ = Φ δ := by rw [key, key, h]
  have h' := congrArg MulOpposite.unop e
  simp only [Φ, MulOpposite.unop_op] at h'
  have h'' := congrArg (fun u => (p x).symm.trans (Path.Homotopic.Quotient.trans u (p y))) h'
  simp only [trans_assoc, symm_trans, trans_refl] at h''
  rw [← trans_assoc (p x).symm, ← trans_assoc (p x).symm, symm_trans, refl_trans,
    refl_trans] at h''
  exact Path.Homotopic.Quotient.eq.1 h''

/-- A loop with the trivial word is null-homotopic. -/
theorem homotopic_refl_of_word_eq_one [PathConnectedSpace X] {x : X} {γ : Path x x}
    (h : D.word γ = 1) : γ.Homotopic (Path.refl x) := by
  refine D.homotopic_of_word_eq (h.trans ?_)
  have := D.word_trans (Path.refl x) (Path.refl x)
  rw [D.word_eq_of_homotopic (⟨Path.Homotopy.reflTrans _⟩ :
    ((Path.refl x).trans (Path.refl x)).Homotopic (Path.refl x))] at this
  exact (left_eq_mul.1 this).symm

/-- The word is injective on the fundamental group. -/
theorem eq_one_of_word_eq_one [PathConnectedSpace X] {x : X} {γ : Path x x}
    (h : D.word γ = 1) : (FundamentalGroup.fromPath (cls γ) : FundamentalGroup X x) = 1 :=
  Path.Homotopic.Quotient.eq.2 (D.homotopic_refl_of_word_eq_one h)

end DiscSystem

end SkeinStructure.Guts

end
