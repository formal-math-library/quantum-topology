import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Step
import Canon.Lemmas.Topology.ShrinkingCriterion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mixed ramified Bing–Whitehead decompositions shrink

A tower of nested solid tori is given whose stages consist of finitely many Bing components or
finitely many Whitehead components in each torus of the stage before. If the number of pairs of
chambers, decreasing by one at a Bing stage and doubling less one at a Whitehead stage, reaches
zero from every start (it does if the Bing stages, each weighted by one over two to the number of
Whitehead stages before it, have infinite total weight), then a map which identifies exactly
points staying in a common torus at every stage is a uniform limit of homeomorphisms that agree
with it outside the first stage.
-/

open Set Function Metric Topology DecompositionSpace
open scoped unitInterval

namespace BingWhitehead

variable {E : Type*} [NormedAddCommGroup E]

theorem StageKind.next_mono (K : StageKind) : Monotone K.next := fun a b h => by
  cases K <;> simp only [StageKind.next] <;> omega

theorem StageKind.le_next_succ (K : StageKind) (k : ℕ) : k ≤ K.next (k + 1) := by
  cases K <;> simp only [StageKind.next] <;> omega

/-- Stages of solid tori inside solid tori, each stage of one of the two kinds. -/
structure Tower (E : Type*) [NormedAddCommGroup E] where
  /-- The components of the `n`-th stage. -/
  Index : ℕ → Type
  /-- Each stage has finitely many components. -/
  finite : ∀ n, Finite (Index n)
  /-- The component of the stage before that contains a component. -/
  parent : ∀ n, Index (n + 1) → Index n
  /-- The kind of the stage `n + 1`. -/
  kind : ℕ → StageKind
  /-- The pattern of a component in the torus of its parent. -/
  map : ∀ n, Index (n + 1) → C(SolidTorus E, SolidTorus E)
  map_injective : ∀ n j, Injective (map n j)
  map_mem_interior : ∀ n j p, map n j p ∈ torusInterior E
  isOpen_image : ∀ n j, IsOpen (map n j '' torusInterior E)
  disjoint_map : ∀ n i j, parent n i = parent n j → i ≠ j →
    Disjoint (range (map n i)) (range (map n j))
  allows : ∀ n j, (kind n).Allows (map n j)

attribute [local instance] Tower.finite

namespace Tower

variable (T : Tower E)

/-- The tower without its first stage. -/
def shift : Tower E where
  Index n := T.Index (n + 1)
  finite n := T.finite (n + 1)
  parent n := T.parent (n + 1)
  kind n := T.kind (n + 1)
  map n := T.map (n + 1)
  map_injective n := T.map_injective (n + 1)
  map_mem_interior n := T.map_mem_interior (n + 1)
  isOpen_image n := T.isOpen_image (n + 1)
  disjoint_map n := T.disjoint_map (n + 1)
  allows n := T.allows (n + 1)

variable {X : Type*} [TopologicalSpace X]

/-- The ancestor of a component in the first stage. -/
def anc : ∀ n, T.Index n → T.Index 0
  | 0, i => i
  | n + 1, j => anc n (T.parent n j)

/-- A component in the coordinates of its ancestor in the first stage. -/
def rel : ∀ n, T.Index n → C(SolidTorus E, SolidTorus E)
  | 0, _ => ContinuousMap.id _
  | n + 1, j => (rel n (T.parent n j)).comp (T.map n j)

/-- The components of the stage `n` in `X`, from those of the first stage. -/
def torus (e : T.Index 0 → C(SolidTorus E, X)) (n : ℕ) (j : T.Index n) : C(SolidTorus E, X) :=
  (e (T.anc n j)).comp (T.rel n j)

/-- The components of the second stage in `X`. -/
def childTori (e : T.Index 0 → C(SolidTorus E, X)) (c : T.shift.Index 0) : C(SolidTorus E, X) :=
  (e (T.parent 0 c)).comp (T.map 0 c)

theorem anc_succ : ∀ n (j : T.Index (n + 1)), T.anc (n + 1) j = T.parent 0 (T.shift.anc n j)
  | 0, _ => rfl
  | n + 1, j => anc_succ n (T.parent (n + 1) j)

theorem rel_succ : ∀ n (j : T.Index (n + 1)) (p : SolidTorus E),
    T.rel (n + 1) j p = T.map 0 (T.shift.anc n j) (T.shift.rel n j p)
  | 0, _, _ => rfl
  | n + 1, j, p => rel_succ n (T.parent (n + 1) j) (T.map (n + 1) j p)

theorem torus_succ (e : T.Index 0 → C(SolidTorus E, X)) (n : ℕ) (j : T.Index (n + 1))
    (p : SolidTorus E) : T.torus e (n + 1) j p = T.shift.torus (T.childTori e) n j p := by
  show e (T.anc (n + 1) j) (T.rel (n + 1) j p) = _
  rw [T.anc_succ, T.rel_succ]
  rfl

/-- The number of pairs of chambers after `n` stages, starting with `k`. -/
def count (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => (T.kind n).next (count k n)

theorem count_succ (k : ℕ) : ∀ n, T.count k (n + 1) = T.shift.count ((T.kind 0).next k) n
  | 0 => rfl
  | n + 1 => congrArg (T.kind (n + 1)).next (count_succ k n)

theorem count_mono (n : ℕ) : Monotone fun k => T.count k n := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact (T.kind n).next_mono.comp ih

/-- The number of pairs of chambers reaches zero from every start. -/
def Exhausts : Prop := ∀ k, ∃ n, T.count k n = 0

theorem Exhausts.shift {T : Tower E} (h : T.Exhausts) : T.shift.Exhausts := fun k => by
  obtain ⟨n, hn⟩ := h (k + 1)
  cases n with
  | zero => simp [count] at hn
  | succ n =>
    refine ⟨n, Nat.le_zero.1 ?_⟩
    rw [← hn, count_succ]
    exact T.shift.count_mono n ((T.kind 0).le_next_succ k)

/-- The number of Whitehead stages among the first `n`. -/
def whiteheadCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => match T.kind n with
    | .bing => whiteheadCount n
    | .whitehead => whiteheadCount n + 1

/-- The Bing stages among the first `n`, each weighted by one over two to the number of
Whitehead stages before it. -/
noncomputable def bingWeight : ℕ → ℝ
  | 0 => 0
  | n + 1 => match T.kind n with
    | .bing => bingWeight n + 1 / 2 ^ T.whiteheadCount n
    | .whitehead => bingWeight n

theorem count_le (k : ℕ) : ∀ n, T.count k n ≠ 0 →
    (T.count k n : ℝ) ≤ 2 ^ T.whiteheadCount n * (k - T.bingWeight n)
  | 0, _ => by simp [count, whiteheadCount, bingWeight]
  | n + 1, h => by
    have h0 : T.count k n ≠ 0 := fun h0 => h (by
      show (T.kind n).next _ = 0
      rw [h0]
      cases T.kind n <;> rfl)
    have ih := count_le k n h0
    have h1 : 1 ≤ T.count k n := Nat.pos_of_ne_zero h0
    simp only [count, whiteheadCount, bingWeight]
    cases T.kind n with
    | bing =>
      simp only [StageKind.next]
      rw [Nat.cast_sub h1, Nat.cast_one, sub_add_eq_sub_sub, mul_sub, mul_one_div,
        div_self (pow_ne_zero _ two_ne_zero)]
      linarith
    | whitehead =>
      simp only [StageKind.next]
      rw [Nat.cast_sub (by omega), pow_succ]
      push_cast
      linarith

/-- **Ancel–Starbird's condition.** If the weighted Bing stages have infinite total, the tower
exhausts every number of chambers. -/
theorem exhausts_of_bingWeight (h : ∀ C : ℝ, ∃ n, C < T.bingWeight n) : T.Exhausts := fun k => by
  obtain ⟨n, hn⟩ := h k
  refine ⟨n, by_contra fun hne => ?_⟩
  have h1 := T.count_le k n hne
  have h2 : (0 : ℝ) ≤ T.count k n := Nat.cast_nonneg _
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (T.whiteheadCount n)]

/-- A finite family of disjoint embedded tori with open interiors. -/
structure IsEmbeddedFamily {ι : Type*} (e : ι → C(SolidTorus E, X)) : Prop where
  injective : ∀ i, Injective (e i)
  isOpen_image : ∀ i, IsOpen (e i '' torusInterior E)
  disjoint : Pairwise fun i j => Disjoint (range (e i)) (range (e j))

variable [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
theorem IsEmbeddedFamily.childTori [T2Space X] {T : Tower E} {e : T.Index 0 → C(SolidTorus E, X)}
    (he : IsEmbeddedFamily e) : IsEmbeddedFamily (T.childTori e) where
  injective c := (he.injective _).comp (T.map_injective 0 c)
  isOpen_image c := by
    set i := T.parent 0 c
    have hsub : T.map 0 c '' torusInterior E ⊆ torusInterior E := by
      rintro _ ⟨p, -, rfl⟩
      exact T.map_mem_interior 0 c p
    obtain ⟨O, hO, hOV⟩ := ((e i).continuous.isClosedEmbedding
      (he.injective i)).isInducing.isOpen_iff.1 (T.isOpen_image 0 c)
    have heq : T.childTori e c '' torusInterior E = O ∩ e i '' torusInterior E := by
      rw [Tower.childTori, ContinuousMap.coe_comp, image_comp]
      conv_lhs => rw [← inter_eq_left.2 hsub, image_inter (he.injective i), ← hOV,
        image_preimage_eq_inter_range, inter_assoc, inter_eq_right.2 (image_subset_range _ _)]
    rw [heq]
    exact hO.inter (he.isOpen_image i)
  disjoint a b hab := by
    by_cases hp : T.parent 0 a = T.parent 0 b
    · simp only [Tower.childTori, ContinuousMap.coe_comp, range_comp, hp]
      exact disjoint_image_of_injective (he.injective _) (T.disjoint_map 0 a b hp hab)
    · refine Disjoint.mono ?_ ?_ (he.disjoint hp)
      · rintro _ ⟨p, rfl⟩
        exact ⟨T.map 0 a p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        exact ⟨T.map 0 b p, rfl⟩

end Tower

variable [NormedSpace ℝ E] [ProperSpace E] {X : Type*} [MetricSpace X]

omit [NormedSpace ℝ E] in
/-- Any finite family of tori has small chambers when they are numerous enough. -/
theorem exists_hasChambers {ι : Type*} [Finite ι] (e : ι → C(SolidTorus E, X)) {ε : ℝ}
    (hε : 0 < ε) : ∃ k, 0 < k ∧ ∀ i, HasChambers (e i) k ε := by
  have hu : ∀ i, ∀ᶠ k : ℕ in Filter.atTop, HasChambers (e i) k ε := fun i => by
    obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (e i).continuous) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine Filter.eventually_atTop.2 ⟨N + 1, fun k hk => ⟨fun h => by omega, fun _ => ?_⟩⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkN : 1 / δ < (k : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ k))
    refine ⟨fun i => i / (2 * k), fun i _ => ?_, ?_, fun j _ => ?_⟩
    · exact div_lt_div_of_pos_right (by push_cast; linarith) (by linarith)
    · push_cast
      rw [div_self (by linarith), zero_div, zero_add]
    · refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      refine (hδe ?_).le
      rw [Prod.dist_eq]
      refine max_lt (by simpa [core] using hδ) ?_
      show dist (s : UnitAddCircle) (t : UnitAddCircle) < δ
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      refine ((round_le _ 0).trans_eq (by rw [Int.cast_zero, sub_zero])).trans_lt ?_
      have hlt : 1 / (2 * (k : ℝ)) < δ := by
        rw [div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ hδ] at hkN
        nlinarith
      have hgap : ((j + 1 : ℕ) : ℝ) / (2 * k) - j / (2 * k) = 1 / (2 * k) := by
        push_cast; ring
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  obtain ⟨k, hk, hk'⟩ := ((Filter.eventually_all.2 hu).and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨k, hk', hk⟩

/-- Once the count of chambers has reached zero at a stage, isotopies of the first stage, fixed
on the boundary, end with every component of that stage small. -/
theorem exists_small_stage {ε : ℝ} : ∀ (m : ℕ) (T : Tower E)
    (e : T.Index 0 → C(SolidTorus E, X)) (k : ℕ),
    (∀ i, HasChambers (e i) k ε) → T.count k m = 0 →
    ∃ H : T.Index 0 → SupportedIsotopy (SolidTorus E) (torusInterior E),
      ∀ j, diam (range fun p => e (T.anc m j) ((H (T.anc m j)).slice 1 (T.rel m j p))) < ε
  | 0, T, e, k, hk, hm => ⟨fun _ => .refl, fun j => (hk j).1 hm⟩
  | m + 1, T, e, k, hk, hm => by
    have hh := fun i => exists_stage (e i).continuous (hk i) (T.kind 0)
      (b := fun c : {c // T.parent 0 c = i} => ⇑(T.map 0 c.1))
      (fun c => (T.map 0 c.1).continuous) (fun c => T.map_mem_interior 0 c.1)
      (fun c => T.allows 0 c.1)
    choose h hch using hh
    let e' : T.shift.Index 0 → C(SolidTorus E, X) := fun c =>
      (e (T.parent 0 c)).comp
        (((h (T.parent 0 c)).slice 1 : C(SolidTorus E, SolidTorus E)).comp (T.map 0 c))
    obtain ⟨H', hsmall⟩ := exists_small_stage m T.shift e' ((T.kind 0).next k)
      (fun c => hch _ ⟨c, rfl⟩) (by rw [← T.count_succ]; exact hm)
    have hglue := fun i => SupportedIsotopy.exists_glue
      (e := fun c : {c // T.parent 0 c = i} => ⇑(T.map 0 c.1))
      (fun c => (T.map 0 c.1).continuous) (fun c => T.map_injective 0 c.1)
      (fun a b hab => T.disjoint_map 0 a.1 b.1 (a.2.trans b.2.symm)
        fun hh => hab (Subtype.ext hh))
      (fun c => T.isOpen_image 0 c.1) (fun c => H' c.1) (P := torusInterior E)
      (by rintro c _ ⟨q, -, rfl⟩; exact T.map_mem_interior 0 _ q)
    choose G hG _ using hglue
    refine ⟨fun i => (G i).trans (h i), fun j => ?_⟩
    convert hsmall j using 3
    funext p
    rw [SupportedIsotopy.trans_slice, T.anc_succ, T.rel_succ, hG _ ⟨T.shift.anc m j, rfl⟩]
    rfl

/-- For every stage and every `ε` an isotopy of `X`, supported in the first stage and moving
points only within tori of the given stage, ends with all components of some later stage smaller
than `ε`. -/
theorem exists_isotopy_small {ε : ℝ} (hε : 0 < ε) : ∀ (n : ℕ) (T : Tower E)
    (e : T.Index 0 → C(SolidTorus E, X)), Tower.IsEmbeddedFamily e → T.Exhausts →
    ∃ (G : SupportedIsotopy X (⋃ i, e i '' torusInterior E)) (N : ℕ),
      (∀ j, diam (G.slice 1 '' range (T.torus e N j)) < ε) ∧
      ∀ τ x, G.slice τ x = x ∨
        ∃ j, x ∈ range (T.torus e n j) ∧ G.slice τ x ∈ range (T.torus e n j)
  | 0, T, e, he, hT => by
    obtain ⟨k, -, hk⟩ := exists_hasChambers e hε
    obtain ⟨m, hm⟩ := hT k
    obtain ⟨H, hsmall⟩ := exists_small_stage m T e k hk hm
    obtain ⟨G, hG, hG0⟩ := SupportedIsotopy.exists_glue
      (e := fun i => ⇑(e i)) (fun i => (e i).continuous) he.injective he.disjoint
      he.isOpen_image H (P := ⋃ i, e i '' torusInterior E)
      (fun i => subset_iUnion (fun i => e i '' torusInterior E) i)
    refine ⟨G, m, fun j => ?_, fun τ x => ?_⟩
    · convert hsmall j using 2
      rw [← range_comp]
      congr 1
      funext p
      exact hG _ _ _
    · by_cases hx : ∃ i, x ∈ e i '' torusInterior E
      · obtain ⟨i, q, -, rfl⟩ := hx
        refine Or.inr ⟨i, ⟨q, rfl⟩, ?_⟩
        rw [hG]
        exact ⟨(H i).slice τ q, rfl⟩
      · exact Or.inl (hG0 τ x (not_exists.1 hx))
  | n + 1, T, e, he, hT => by
    obtain ⟨G, N, hsmall, hG⟩ :=
      exists_isotopy_small hε n T.shift (T.childTori e) he.childTori hT.shift
    have heq : ∀ m j, T.torus e (m + 1) j = T.shift.torus (T.childTori e) m j := fun m j =>
      ContinuousMap.ext (T.torus_succ e m j)
    have hsub : (⋃ c, T.childTori e c '' torusInterior E) ⊆ ⋃ i, e i '' torusInterior E := by
      refine iUnion_subset fun c => ?_
      rintro _ ⟨q, -, rfl⟩
      exact mem_iUnion.2 ⟨_, T.map 0 c q, T.map_mem_interior 0 c q, rfl⟩
    refine ⟨⟨G.track, G.fst_track, G.track_zero,
      fun τ x hx => G.track_of_notMem τ x fun h => hx (hsub h)⟩, N + 1, fun j => ?_, fun τ x => ?_⟩
    · rw [heq]
      exact hsmall j
    · exact (hG τ x).imp_right fun ⟨j, hj, hj'⟩ =>
        ⟨j, (heq n j).symm ▸ hj, (heq n j).symm ▸ hj'⟩

variable [CompactSpace X] {Y : Type*} [MetricSpace Y] [CompactSpace Y]

/-- **Mixed ramified Bing–Whitehead decompositions shrink.** A surjection whose nontrivial point
preimages are exactly the sets staying in one torus at every stage of an exhausting tower is
approximated by homeomorphisms which agree with it off the interiors of the first stage. -/
theorem exists_homeomorph_near (T : Tower E) (hT : T.Exhausts)
    {e : T.Index 0 → C(SolidTorus E, X)} (he : Tower.IsEmbeddedFamily e)
    {f : X → Y} (hf : Continuous f) (hs : Surjective f)
    (hfib : ∀ n x y, f x = f y → x = y ∨
      ∃ j, x ∈ range (T.torus e n j) ∧ y ∈ range (T.torus e n j))
    (hcollapse : ∀ x y, (∀ n, ∃ j, x ∈ range (T.torus e n j) ∧ y ∈ range (T.torus e n j)) →
      f x = f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, dist (f x) (g x) < ε) ∧
      EqOn g f (⋃ i, e i '' torusInterior E)ᶜ := by
  refine ShrinkingCriterion.exists_homeomorph_near_eqOn hf hs (fun δ hδ => ?_) hε
  -- the images of deep components are small
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, ∀ x ∈ range (T.torus e n j), ∀ y ∈ range (T.torus e n j),
      dist (f x) (f y) < δ := by
    by_contra hne
    simp only [not_exists, not_forall, not_lt] at hne
    let K : ℕ → Set (X × X) := fun n => {p | δ ≤ dist (f p.1) (f p.2)} ∩
      ⋃ j, range (T.torus e n j) ×ˢ range (T.torus e n j)
    have hcl : IsClosed {p : X × X | δ ≤ dist (f p.1) (f p.2)} :=
      isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
    have hKc : ∀ n, IsClosed (K n) := fun n => hcl.inter (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (T.torus e n j).continuous).isClosed.prod
        (isCompact_range (T.torus e n j).continuous).isClosed)
    have hanti : ∀ n, K (n + 1) ⊆ K n := by
      rintro n p ⟨hp, hp'⟩
      obtain ⟨j, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_iUnion.1 hp'
      exact ⟨hp, mem_iUnion.2 ⟨T.parent n j, ⟨T.map n j a, ha⟩, ⟨T.map n j b, hb⟩⟩⟩
    have hne' : ∀ n, (K n).Nonempty := fun n => by
      obtain ⟨j, x, hx, y, hy, hxy⟩ := hne n
      exact ⟨(x, y), hxy, mem_iUnion.2 ⟨j, hx, hy⟩⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti
      hne' (hKc 0).isCompact hKc
    rw [mem_iInter] at hp
    have h1 : δ ≤ dist (f p.1) (f p.2) := (hp 0).1
    rw [hcollapse p.1 p.2 fun n => mem_iUnion.1 (hp n).2, dist_self] at h1
    linarith
  obtain ⟨G, N, hsmall, hG⟩ := exists_isotopy_small (half_pos hδ) n T e he hT
  refine ⟨G.slice 1, fun x => ?_, fun y => ?_, fun x hx => ?_⟩
  · rcases hG 1 x with h | ⟨j, hj, hj'⟩
    · rw [h, dist_self]
      exact hδ
    · exact hn j _ hj' _ hj
  · refine lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hδ).le ?_) (half_lt_self hδ)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases hfib N a b ((ha : f a = y).trans (hb : f b = y).symm) with rfl | ⟨j, hja, hjb⟩
    · rw [dist_self]
      exact (half_pos hδ).le
    · exact (dist_le_diam_of_mem ((isCompact_range (T.torus e N j).continuous).image
        (G.slice 1).continuous).isBounded ⟨a, hja, rfl⟩ ⟨b, hjb, rfl⟩).trans (hsmall j).le
  · exact G.slice_of_notMem 1 hx

end BingWhitehead
