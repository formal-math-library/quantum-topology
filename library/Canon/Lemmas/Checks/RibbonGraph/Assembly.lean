import Canon.Lemmas.RibbonGraph.Witness
import Canon.RibbonGraph.InManifold

/-!
# Ribbon graphs are spaces put together from strands and squares

Cooke, *Excision of skein categories and factorisation homology*, Definition 1.1, builds a ribbon
graph from finitely many directed intervals, the ribbons, and finitely many squares, the coupons.
They meet in end points of ribbons only: such a point lies on the lower or upper side of a coupon,
or the two ends of one ribbon agree, which closes it up to an annulus.  The type `RibbonGraphB` only
records numbers, directions and lists of attached end points.  Here it is shown that nothing is
lost: the ribbon graphs, up to homeomorphisms that carry ribbons to ribbons and coupons to coupons,
correspond to these records.

## Main definitions

* `Checks.RibbonGraph.Assembly X`: the ribbon graphs in the space `X`, as in the source.
* `Checks.RibbonGraph.Records Γ G`: the record `Γ` lists what is attached in the ribbon graph `G`.
* `Checks.RibbonGraph.IsIso G G'`: two ribbon graphs are the same up to a homeomorphism.

## Main results

* `Checks.RibbonGraph.existsUnique_records`: every ribbon graph has exactly one record.
* `Checks.RibbonGraph.Records.isIso_iff`: ribbon graphs are the same if and only if their records
  are equal.

That every record is the record of a ribbon graph is shown in `AssemblyExists.lean`.
-/

open Set RibbonGraphB
open scoped unitInterval

namespace Checks.RibbonGraph

/-- The base of a strand: its point `1` for `true` and its point `0` for `false`. -/
def strandEnd (e : Bool) : I :=
  ⟨level e, level_mem_Icc e⟩

/-- The point with first coordinate `x` on a base of the unit square: on the top base for `true`
and on the bottom base for `false`. -/
def basePoint (top : Bool) (x : I) : unitSquare :=
  ⟨(x, level top), x.2, level_mem_Icc top⟩

/-- In two lists whose entries are related one by one, every entry of the first list is related to
an entry of the second one. -/
theorem exists_of_mem {α β : Type*} {R : α → β → Prop} {l : List α} {xs : List β}
    (h : List.Forall₂ R l xs) {a : α} (ha : a ∈ l) : ∃ x ∈ xs, R a x := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨x, hx, h⟩ := ih ha
      exact ⟨x, by simp [hx], h⟩

/-- In two lists whose entries are related one by one, by a relation that gives an entry of the
first list one partner at most, the first list repeats nothing when the second one does not. -/
theorem nodup_of_forall {α β : Type*} {R : α → β → Prop} {l : List α} {xs : List β}
    (hR : ∀ a b b', R a b → R a b' → b = b') (h : List.Forall₂ R l xs) (hx : xs.Nodup) :
    l.Nodup := by
  induction h with
  | nil => exact .nil
  | cons hab h ih =>
    rw [List.nodup_cons] at hx ⊢
    refine ⟨fun ha => ?_, ih hx.2⟩
    obtain ⟨x, hx', hax⟩ := exists_of_mem h ha
    exact hx.1 (hR _ _ _ hab hax ▸ hx')

/-- A relation between a finite set and a line that is one-to-one gives exactly one list of the
related elements of the finite set, in the order of the line. -/
theorem existsUnique_list {α β : Type*} [Finite α] [LinearOrder β] (R : α → β → Prop)
    (h1 : ∀ a b b', R a b → R a b' → b = b') (h2 : ∀ a a' b, R a b → R a' b → a = a') :
    ∃! l : List α, (∃ xs : List β, xs.SortedLT ∧ List.Forall₂ R l xs) ∧ ∀ a b, R a b → a ∈ l := by
  have hfin : {b | ∃ a, R a b}.Finite := by
    have : {b | ∃ a, R a b} = ⋃ a, {b | R a b} := by ext b; simp
    rw [this]
    exact finite_iUnion fun a => Set.Subsingleton.finite fun b hb b' hb' => h1 a b b' hb hb'
  have hlist : ∀ xs : List β, (∀ x ∈ xs, ∃ a, R a x) → ∃ l, List.Forall₂ R l xs := by
    intro xs hxs
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
      obtain ⟨l, hl⟩ := ih fun y hy => hxs y (by simp [hy])
      obtain ⟨a, ha⟩ := hxs x (by simp)
      exact ⟨a :: l, .cons ha hl⟩
  obtain ⟨l, hl⟩ := hlist (hfin.toFinset.sort (· ≤ ·)) fun x hx => by simpa using hx
  refine ⟨l, ⟨⟨_, Finset.sortedLT_sort _, hl⟩, fun a b hab => ?_⟩, ?_⟩
  · obtain ⟨a', ha', h'⟩ := exists_of_mem hl.flip (a := b) (by simpa using ⟨a, hab⟩)
    exact h2 a a' b hab h' ▸ ha'
  · rintro l' ⟨⟨xs, hxs, hl'⟩, hall⟩
    have hx : xs = hfin.toFinset.sort (· ≤ ·) := by
      refine hxs.eq_of_mem_iff (Finset.sortedLT_sort _) fun b => ?_
      simp only [Finset.mem_sort, Finite.mem_toFinset, mem_ofPred_eq]
      constructor
      · intro hb
        obtain ⟨a, -, h⟩ := exists_of_mem hl'.flip hb
        exact ⟨a, h⟩
      · rintro ⟨a, ha⟩
        obtain ⟨b', hb', h⟩ := exists_of_mem hl' (hall a b ha)
        exact h1 a b b' ha h ▸ hb'
    subst hx
    exact List.left_unique_forall₂' (fun a b c h h' => h2 a b c h h') hl' hl

/-- Increasing positions can be moved to any other increasing positions by an increasing
continuous map of the line. -/
theorem exists_strictMono {xs ys : List ℝ} (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (h : xs.length = ys.length) : ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ xs.map φ = ys := by
  rw [List.sortedLT_iff_pairwise] at hxs hys
  induction xs generalizing ys with
  | nil => exact ⟨id, continuous_id, strictMono_id, (List.length_eq_zero_iff.1 h.symm).symm⟩
  | cons x xs ih =>
    obtain ⟨y, ys, rfl⟩ : ∃ y l, ys = y :: l := by
      cases ys with
      | nil => simp at h
      | cons y l => exact ⟨y, l, rfl⟩
    rw [List.pairwise_cons] at hxs hys
    obtain ⟨φ, hc, hm, rfl⟩ := ih (ys := ys) hxs.2 hys.2 (by simpa using h)
    cases xs with
    | nil => exact ⟨fun t => t + (y - x), by fun_prop, fun a b hab => by simpa using hab, by simp⟩
    | cons a l =>
      have hxa : x < a := hxs.1 a (by simp)
      have hyb : y < φ a := hys.1 (φ a) (by simp)
      have hk : 0 < (φ a - y) / (a - x) := div_pos (sub_pos.2 hyb) (sub_pos.2 hxa)
      have hr : ∀ t, a ≤ t →
          φ (max t a) + (φ a - y) / (a - x) * min (t - a) 0 = φ t := fun t ht => by
        simp [max_eq_left ht, min_eq_right (sub_nonneg.2 ht)]
      refine ⟨fun t => φ (max t a) + (φ a - y) / (a - x) * min (t - a) 0, by fun_prop, ?_, ?_⟩
      · intro s t hst
        rcases lt_or_ge s a with hs | hs
        · refine add_lt_add_of_le_of_lt (hm.monotone (max_le_max_right a hst.le))
            (mul_lt_mul_of_pos_left ?_ hk)
          rw [min_eq_left (sub_nonpos.2 hs.le)]
          exact lt_min (by linarith) (by linarith)
        · simpa only [hr s hs, hr t (hs.trans hst.le)] using hm hst
      · rw [List.map_cons]
        refine congrArg₂ _ ?_ (List.map_congr_left fun t ht => hr t ?_)
        · have : a - x ≠ 0 := (sub_pos.2 hxa).ne'
          simp only [max_eq_right hxa.le, min_eq_left (sub_nonpos.2 hxa.le)]
          field_simp
          ring
        · rcases List.mem_cons.1 ht with rfl | ht
          · exact le_rfl
          · exact ((List.pairwise_cons.1 hxs.2).1 t ht).le

/-- Increasing positions inside the unit interval can be moved to any other ones by an increasing
continuous map that keeps its two ends. -/
theorem exists_strictMono_interval {xs ys : List I} (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (hx : ∀ x ∈ xs, 0 < x ∧ x < 1) (hy : ∀ y ∈ ys, 0 < y ∧ y < 1) (h : xs.length = ys.length) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      xs.map (fun x : I => φ x) = ys.map fun y : I => (y : ℝ) := by
  have key : ∀ {zs : List I}, zs.SortedLT → (∀ z ∈ zs, 0 < z ∧ z < 1) →
      (0 :: (zs.map (fun z : I => (z : ℝ)) ++ [1])).SortedLT := by
    intro zs hzs hz
    rw [List.sortedLT_iff_pairwise] at hzs ⊢
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun t ht => ?_, List.pairwise_map.2 hzs, by simp, fun t ht u hu => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 ht
        exact (hz z hz').1
      · rw [List.mem_singleton.1 ht]
        exact one_pos
    · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 ht
      rw [List.mem_singleton.1 hu]
      exact (hz z hz').2
  obtain ⟨φ, hc, hm, he⟩ := exists_strictMono (key hxs hx) (key hys hy) (by simp [h])
  rw [List.map_cons, List.map_append, List.map_map, List.map_singleton, List.cons.injEq] at he
  obtain ⟨h1, h2⟩ := List.append_inj' he.2 rfl
  exact ⟨φ, hc, hm, he.1, List.singleton_inj.1 h2, h1⟩

/-- Increasing positions inside the two bases of the unit square can be moved to any other ones by
a homeomorphism of the square that keeps the height and the order from left to right. -/
theorem exists_homeomorph_square {xs ys : Bool → List I} (hxs : ∀ top, (xs top).SortedLT)
    (hys : ∀ top, (ys top).SortedLT) (hx : ∀ top, ∀ x ∈ xs top, 0 < x ∧ x < 1)
    (hy : ∀ top, ∀ y ∈ ys top, 0 < y ∧ y < 1) (h : ∀ top, (xs top).length = (ys top).length) :
    ∃ ρ : unitSquare ≃ₜ unitSquare, (∀ q, (ρ q : ℝ × ℝ).2 = (q : ℝ × ℝ).2) ∧
      (∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 → (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 →
        (ρ q : ℝ × ℝ).1 ≤ (ρ q' : ℝ × ℝ).1) ∧
      ∀ top, (xs top).map (fun x => ρ (basePoint top x)) = (ys top).map (basePoint top) := by
  choose φ hc hm h0 h1 he using fun top =>
    exists_strictMono_interval (hxs top) (hys top) (hx top) (hy top) (h top)
  set f : ℝ → ℝ → ℝ := fun t x => (1 - t) * φ false x + t * φ true x with hf
  have hfc : Continuous fun q : ℝ × ℝ => f q.2 q.1 := by
    have := hc true
    have := hc false
    fun_prop
  have hfm : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (f t) := by
    intro t ht x y hxy
    have h1 := hm false hxy
    have h2 := hm true hxy
    have h3 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rcases ht.1.eq_or_lt with rfl | h4
    · simpa [hf] using h1
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le h3)
        (mul_lt_mul_of_pos_left h2 h4)
  have hf0 : ∀ t, f t 0 = 0 := fun t => by simp [hf, h0]
  have hf1 : ∀ t, f t 1 = 1 := fun t => by simp [hf, h1]
  have hfI : ∀ q : unitSquare, (f (q : ℝ × ℝ).2 (q : ℝ × ℝ).1, (q : ℝ × ℝ).2) ∈ unitSquare := by
    rintro ⟨⟨x, t⟩, hx, ht⟩
    exact ⟨⟨(hf0 t).symm.trans_le ((hfm t ht).monotone hx.1),
      ((hfm t ht).monotone hx.2).trans_eq (hf1 t)⟩, ht⟩
  have hbij : Function.Bijective fun q : unitSquare =>
      (⟨(f (q : ℝ × ℝ).2 (q : ℝ × ℝ).1, (q : ℝ × ℝ).2), hfI q⟩ : unitSquare) := by
    constructor
    · rintro ⟨⟨x, t⟩, hx, ht⟩ ⟨⟨x', t'⟩, hx', ht'⟩ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      simp [(hfm t ht).injective h1]
    · rintro ⟨⟨x, t⟩, hx, ht⟩
      have hft : Continuous (f t) := hfc.comp (continuous_id.prodMk continuous_const)
      obtain ⟨y, hy, rfl⟩ : x ∈ f t '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hft.continuousOn (by rwa [hf0, hf1])
      exact ⟨⟨(y, t), hy, ht⟩, rfl⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) ?_, fun q => rfl,
    fun q q' h h' => ?_, fun top => ?_⟩
  · exact ((hfc.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · change f _ _ ≤ f _ _
    rw [h]
    exact (hfm _ q'.2.2).monotone h'
  · have h2 := congrArg (List.map fun t : ℝ => (t, level top)) (he top)
    refine (List.map_injective_iff.2 (Subtype.val_injective (p := (· ∈ unitSquare)))) ?_
    simp only [List.map_map] at h2 ⊢
    refine Eq.trans (List.map_congr_left fun x _ => ?_) h2
    change (f (level top) x, level top) = (φ top x, level top)
    cases top <;> simp [level, hf]

/-- In a Hausdorff space that is the union of finitely many strands and squares a set is open if its
parts in all strands and squares are open. -/
theorem isOpen_of_preimage {X : Type*} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {s : Fin n → I → X} {q : Fin m → unitSquare → X} (hs : ∀ r, Continuous (s r))
    (hq : ∀ c, Continuous (q c)) (hX : ∀ p, (∃ r t, s r t = p) ∨ ∃ c x, q c x = p) {U : Set X}
    (hsU : ∀ r, IsOpen (s r ⁻¹' U)) (hqU : ∀ c, IsOpen (q c ⁻¹' U)) : IsOpen U := by
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hU : Uᶜ = (⋃ r, s r '' (s r ⁻¹' U)ᶜ) ∪ ⋃ c, q c '' (q c ⁻¹' U)ᶜ := by
    ext p
    simp only [mem_union, mem_iUnion, mem_image, mem_compl_iff, mem_preimage]
    constructor
    · intro hp
      rcases hX p with ⟨r, t, rfl⟩ | ⟨c, x, rfl⟩
      exacts [.inl ⟨r, t, hp, rfl⟩, .inr ⟨c, x, hp, rfl⟩]
    · rintro (⟨r, t, hp, rfl⟩ | ⟨c, x, hp, rfl⟩) <;> exact hp
  rw [← isClosed_compl_iff, hU]
  exact (isClosed_iUnion_of_finite fun r =>
    ((hsU r).isClosed_compl.isCompact.image (hs r)).isClosed).union
      (isClosed_iUnion_of_finite fun c =>
        ((hqU c).isClosed_compl.isCompact.image (hq c)).isClosed)

/-- A ribbon graph as the source constructs it, on the topological space `X`: finitely many
strands, which are copies of the unit interval, with directions, and finitely many coupons, which
are copies of the unit square.  The space is the union of them, with the topology in which they are
glued together.  They are disjoint except that the two bases of a strand may be attached to each
other, and that a base of a strand may be attached to an inner point of a base of a coupon, unless
it is attached to the other base already. -/
structure Assembly (X : Type*) [TopologicalSpace X] where
  /-- The number of ribbons. -/
  ribbons : ℕ
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The direction of a ribbon. -/
  dir (r : Fin ribbons) : Bool
  /-- The strand of a ribbon. -/
  strand (r : Fin ribbons) : I → X
  /-- The square of a coupon. -/
  square (c : Fin coupons) : unitSquare → X
  continuous_strand (r : Fin ribbons) : Continuous (strand r)
  continuous_square (c : Fin coupons) : Continuous (square c)
  covers (p : X) : (∃ r t, strand r t = p) ∨ ∃ c q, square c q = p
  isOpen_of_preimage {U : Set X} (hs : ∀ r, IsOpen (strand r ⁻¹' U))
    (hc : ∀ c, IsOpen (square c ⁻¹' U)) : IsOpen U
  eq_of_strand {r r' : Fin ribbons} {t t' : I} (h : strand r t = strand r' t') :
    r = r' ∧ (t = t' ∨ ∃ e, t = strandEnd e ∧ t' = strandEnd !e)
  eq_of_square {c c' : Fin coupons} {q q' : unitSquare} (h : square c q = square c' q') :
    c = c' ∧ q = q'
  eq_base_of_eq {r : Fin ribbons} {c : Fin coupons} {t : I} {q : unitSquare}
    (h : strand r t = square c q) : strand r 0 ≠ strand r 1 ∧
      ∃ e top x, t = strandEnd e ∧ q = basePoint top x ∧ 0 < x ∧ x < 1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The record `Γ` lists what is attached in the ribbon graph `G`: it has the same numbered
ribbons and coupons with the same directions, its annuli are the ribbons whose two bases are
attached to each other, and the list of a base of a coupon holds the bases of ribbons attached to
it, from left to right. -/
structure Records (Γ : RibbonGraphB) (G : Assembly X) : Prop where
  ribbons_eq : Γ.ribbons = G.ribbons
  coupons_eq : Γ.coupons = G.coupons
  dir_eq (r : Fin Γ.ribbons) : Γ.dir r = G.dir (r.cast ribbons_eq)
  annular_iff (r : Fin Γ.ribbons) : Γ.annular r = true ↔
    G.strand (r.cast ribbons_eq) 0 = G.strand (r.cast ribbons_eq) 1
  legs_eq (c : Fin Γ.coupons) (top : Bool) : ∃ xs : List I, xs.SortedLT ∧
    List.Forall₂ (fun b x => G.strand (b.1.cast ribbons_eq) (strandEnd b.2) =
      G.square (c.cast coupons_eq) (basePoint top x)) (Γ.legs c top) xs
  mem_legs (b : Fin Γ.ribbons × Bool) (c : Fin Γ.coupons) (top : Bool) (x : I)
    (h : G.strand (b.1.cast ribbons_eq) (strandEnd b.2) =
      G.square (c.cast coupons_eq) (basePoint top x)) : b ∈ Γ.legs c top

/-- Two ribbon graphs are the same up to the choice of their spaces: a homeomorphism carries
strands to strands and coupons to coupons, with their numbers, directions and bases. -/
def IsIso (G : Assembly X) (G' : Assembly Y) : Prop :=
  ∃ (hr : G.ribbons = G'.ribbons) (hc : G.coupons = G'.coupons) (h : X ≃ₜ Y),
    (∀ r, G.dir r = G'.dir (r.cast hr)) ∧
    (∀ r, ∃ ρ : I ≃o I, ∀ t, h (G.strand r t) = G'.strand (r.cast hr) (ρ t)) ∧
    ∀ c, IsSameCoupon (h ∘ G.square c) (G'.square (c.cast hc))

/-- A point of the two bases of the square determines the base and the place on it. -/
theorem basePoint_inj {top top' : Bool} {x x' : I} :
    basePoint top x = basePoint top' x' ↔ top = top' ∧ x = x' := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    simp only [basePoint, Prod.mk.injEq] at h1
    exact ⟨level_injective h1.2, Subtype.ext h1.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A point of the square that lies on the same bases as a point of a base lies on that base. -/
theorem exists_eq_basePoint {q : unitSquare} {top : Bool} {x : I}
    (h : ((q : ℝ × ℝ).2 = 0 ↔ (basePoint top x : ℝ × ℝ).2 = 0) ∧
      ((q : ℝ × ℝ).2 = 1 ↔ (basePoint top x : ℝ × ℝ).2 = 1)) : ∃ y, q = basePoint top y := by
  refine ⟨⟨(q : ℝ × ℝ).1, q.2.1⟩, Subtype.ext (Prod.ext rfl ?_)⟩
  cases top
  · exact h.1.2 rfl
  · exact h.2.2 rfl

/-- The lower end of a strand has the parameter `0`. -/
theorem strandEnd_false : strandEnd false = 0 :=
  Subtype.ext (by simp [strandEnd, level])

/-- The upper end of a strand has the parameter `1`. -/
theorem strandEnd_true : strandEnd true = 1 :=
  Subtype.ext (by simp [strandEnd, level])

/-- A change of parametrisation of a strand keeps its two bases. -/
theorem map_strandEnd (ρ : I ≃o I) (e : Bool) : ρ (strandEnd e) = strandEnd e := by
  cases e
  · rw [strandEnd_false]
    exact ρ.map_bot
  · rw [strandEnd_true]
    exact ρ.map_top

namespace Assembly

variable (G : Assembly X)

/-- The bases of a strand are one point only for an annulus. -/
theorem strand_eq_of_ne {r : Fin G.ribbons} {e e' : Bool} (he : e ≠ e')
    (h : G.strand r (strandEnd e) = G.strand r (strandEnd e')) : G.strand r 0 = G.strand r 1 := by
  cases e <;> cases e' <;> simp_all [strandEnd_false, strandEnd_true]

/-- A point of a coupon is attached to one base of a ribbon at most. -/
theorem eq_of_attached {c : Fin G.coupons} {q : unitSquare} {b b' : Fin G.ribbons × Bool}
    (h : G.strand b.1 (strandEnd b.2) = G.square c q)
    (h' : G.strand b'.1 (strandEnd b'.2) = G.square c q) : b = b' := by
  obtain ⟨r, e⟩ := b
  obtain ⟨r', e'⟩ := b'
  obtain rfl : r = r' := (G.eq_of_strand (h.trans h'.symm)).1
  refine Prod.ext rfl (by_contra fun he => (G.eq_base_of_eq h).1 ?_)
  exact G.strand_eq_of_ne he (h.trans h'.symm)

end Assembly

/-- Every ribbon graph has exactly one record. -/
theorem existsUnique_records (G : Assembly X) : ∃! Γ : RibbonGraphB, Records Γ G := by
  have h1 : ∀ c top (b : Fin G.ribbons × Bool) x x',
      G.strand b.1 (strandEnd b.2) = G.square c (basePoint top x) →
      G.strand b.1 (strandEnd b.2) = G.square c (basePoint top x') → x = x' :=
    fun c top b x x' h h' => (basePoint_inj.1 (G.eq_of_square (h.symm.trans h')).2).2
  choose l hl hu using fun c top => existsUnique_list _ (h1 c top)
    fun b b' x h h' => G.eq_of_attached (b := b) (b' := b') h h'
  have hatt : ∀ {c top b}, b ∈ l c top →
      ∃ x, G.strand b.1 (strandEnd b.2) = G.square c (basePoint top x) := by
    intro c top b hb
    obtain ⟨xs, -, hxs⟩ := (hl c top).1
    obtain ⟨x, -, hx⟩ := exists_of_mem hxs hb
    exact ⟨x, hx⟩
  classical
  let Γ : RibbonGraphB :=
    { ribbons := G.ribbons
      coupons := G.coupons
      dir := G.dir
      annular r := decide (G.strand r 0 = G.strand r 1)
      legs := l
      legs_nodup c top := by
        obtain ⟨xs, hs, hxs⟩ := (hl c top).1
        exact nodup_of_forall (h1 c top) hxs hs.nodup
      legs_disjoint c top c' top' h b hb hb' := by
        obtain ⟨x, hx⟩ := hatt hb
        obtain ⟨x', hx'⟩ := hatt hb'
        obtain ⟨rfl, h2⟩ := G.eq_of_square (hx.symm.trans hx')
        exact h (by rw [(basePoint_inj.1 h2).1])
      annular_not_leg r e c top h hb := by
        obtain ⟨x, hx⟩ := hatt hb
        exact (G.eq_base_of_eq hx).1 (of_decide_eq_true h) }
  refine ⟨Γ, ⟨rfl, rfl, fun _ => rfl, fun _ => decide_eq_true_iff, fun c top => (hl c top).1,
    fun b c top x h => (hl c top).2 b x h⟩, ?_⟩
  rintro ⟨n, m, d, a, l', h3, h4, h5⟩ ⟨hn, hm, hd, ha, hl', hl''⟩
  obtain rfl : n = G.ribbons := hn
  obtain rfl : m = G.coupons := hm
  obtain rfl : d = G.dir := funext hd
  obtain rfl : a = Γ.annular := funext fun r => by
    rw [Bool.eq_iff_iff]
    exact (ha r).trans decide_eq_true_iff.symm
  obtain rfl : l' = l := funext₂ fun c top =>
    hu c top _ ⟨hl' c top, fun b x h => hl'' b c top x h⟩
  rfl

/-- Two spaces that are glued from one space by the same identifications are homeomorphic. -/
theorem exists_homeomorph_of_iff {Q : Type*} [TopologicalSpace Q] {π : Q → X} {κ : Q → Y}
    (hπ : Topology.IsQuotientMap π) (hκ : Topology.IsQuotientMap κ)
    (h : ∀ a b, π a = π b ↔ κ a = κ b) : ∃ e : X ≃ₜ Y, ∀ a, e (π a) = κ a := by
  let f : C(X, Y) :=
    hπ.lift (f := ⟨π, hπ.continuous⟩) ⟨κ, hκ.continuous⟩ fun a b => (h a b).1
  let g : C(Y, X) :=
    hκ.lift (f := ⟨κ, hκ.continuous⟩) ⟨π, hπ.continuous⟩ fun a b => (h a b).2
  have hf : ∀ a, f (π a) = κ a := fun a => DFunLike.congr_fun
    (hπ.lift_comp (f := ⟨π, hπ.continuous⟩) ⟨κ, hκ.continuous⟩ fun a b => (h a b).1) a
  have hg : ∀ a, g (κ a) = π a := fun a => DFunLike.congr_fun
    (hκ.lift_comp (f := ⟨κ, hκ.continuous⟩) ⟨π, hπ.continuous⟩ fun a b => (h a b).2) a
  refine ⟨⟨⟨f, g, fun x => ?_, fun y => ?_⟩, f.continuous, g.continuous⟩, hf⟩
  · obtain ⟨a, rfl⟩ := hπ.surjective x
    rw [hf, hg]
  · obtain ⟨a, rfl⟩ := hκ.surjective y
    rw [hg, hf]

namespace Records

variable {Γ : RibbonGraphB} {G : Assembly X} {G' : Assembly Y}

/-- The record tells when two points of the strands are the same point of the space. -/
theorem strand_eq_iff (h : Records Γ G) {r r' : Fin Γ.ribbons} {t t' : I} :
    G.strand (r.cast h.ribbons_eq) t = G.strand (r'.cast h.ribbons_eq) t' ↔
      r = r' ∧ (t = t' ∨ Γ.annular r = true ∧ ∃ e, t = strandEnd e ∧ t' = strandEnd !e) := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := G.eq_of_strand he
    obtain rfl : r = r' := Fin.cast_injective _ h1
    refine ⟨rfl, h2.imp_right ?_⟩
    rintro ⟨e, rfl, rfl⟩
    exact ⟨(h.annular_iff r).2 (G.strand_eq_of_ne (by simp) he), e, rfl, rfl⟩
  · rintro ⟨rfl, rfl | ⟨ha, e, rfl, rfl⟩⟩
    · rfl
    · have := (h.annular_iff r).1 ha
      cases e
      · simpa [strandEnd_false, strandEnd_true] using this
      · simpa [strandEnd_false, strandEnd_true] using this.symm

/-- Ribbon graphs with the same record are the same up to the choice of their spaces. -/
theorem isIso (h : Records Γ G) (h' : Records Γ G') : IsIso G G' := by
  choose xs hxs hf using h.legs_eq
  choose ys hys hg using h'.legs_eq
  have hx : ∀ c top, ∀ x ∈ xs c top, 0 < x ∧ x < 1 := by
    intro c top x hx
    obtain ⟨b, -, hb⟩ := exists_of_mem (hf c top).flip hx
    obtain ⟨-, e, top', x', -, hq, h0⟩ := G.eq_base_of_eq hb
    exact (basePoint_inj.1 hq).2 ▸ h0
  have hy : ∀ c top, ∀ y ∈ ys c top, 0 < y ∧ y < 1 := by
    intro c top x hx
    obtain ⟨b, -, hb⟩ := exists_of_mem (hg c top).flip hx
    obtain ⟨-, e, top', x', -, hq, h0⟩ := G'.eq_base_of_eq hb
    exact (basePoint_inj.1 hq).2 ▸ h0
  choose ρ hρ2 hρm hρ using fun c => exists_homeomorph_square (hxs c) (hys c) (hx c) (hy c)
    fun top => (hf c top).length_eq.symm.trans (hg c top).length_eq
  have key : ∀ {b c top}, b ∈ Γ.legs c top → ∃ x y,
      G.strand (b.1.cast h.ribbons_eq) (strandEnd b.2) =
        G.square (c.cast h.coupons_eq) (basePoint top x) ∧
      G'.strand (b.1.cast h'.ribbons_eq) (strandEnd b.2) =
        G'.square (c.cast h'.coupons_eq) (basePoint top y) ∧
      ρ c (basePoint top x) = basePoint top y := by
    intro b c top hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have h1 := (hf c top).length_eq ▸ hi
    have h2 := (hg c top).length_eq ▸ hi
    refine ⟨(xs c top)[i], (ys c top)[i], (hf c top).get hi h1, (hg c top).get hi h2, ?_⟩
    have h3 := List.getElem_of_eq (hρ c top) (i := i) (by simpa using h1)
    simpa using h3
  let π : (Fin Γ.ribbons × I) ⊕ (Fin Γ.coupons × unitSquare) → X :=
    Sum.elim (fun p => G.strand (p.1.cast h.ribbons_eq) p.2)
      fun p => G.square (p.1.cast h.coupons_eq) p.2
  let κ : (Fin Γ.ribbons × I) ⊕ (Fin Γ.coupons × unitSquare) → Y :=
    Sum.elim (fun p => G'.strand (p.1.cast h'.ribbons_eq) p.2)
      fun p => G'.square (p.1.cast h'.coupons_eq) (ρ p.1 p.2)
  have hπ : Continuous π := continuous_sum_dom.2
    ⟨continuous_prod_of_discrete_left.2 fun r => G.continuous_strand (r.cast h.ribbons_eq),
      continuous_prod_of_discrete_left.2 fun c => G.continuous_square (c.cast h.coupons_eq)⟩
  have hκ : Continuous κ := continuous_sum_dom.2
    ⟨continuous_prod_of_discrete_left.2 fun r => G'.continuous_strand (r.cast h'.ribbons_eq),
      continuous_prod_of_discrete_left.2 fun c =>
        (G'.continuous_square (c.cast h'.coupons_eq)).comp (ρ c).continuous⟩
  have hπs : Function.Surjective π := by
    intro p
    rcases G.covers p with ⟨r, t, rfl⟩ | ⟨c, q, rfl⟩
    · exact ⟨.inl (r.cast h.ribbons_eq.symm, t), rfl⟩
    · exact ⟨.inr (c.cast h.coupons_eq.symm, q), rfl⟩
  have hκs : Function.Surjective κ := by
    intro p
    rcases G'.covers p with ⟨r, t, rfl⟩ | ⟨c, q, rfl⟩
    · exact ⟨.inl (r.cast h'.ribbons_eq.symm, t), rfl⟩
    · exact ⟨.inr (c.cast h'.coupons_eq.symm, (ρ (c.cast h'.coupons_eq.symm)).symm q),
        by simp [κ]⟩
  have hmix : ∀ r t c q, π (.inl (r, t)) = π (.inr (c, q)) ↔ κ (.inl (r, t)) = κ (.inr (c, q)) := by
    intro r t c q
    constructor
    · intro he
      obtain ⟨-, e, top, x, rfl, rfl, -⟩ := G.eq_base_of_eq he
      obtain ⟨x', y, h1, h2, h3⟩ := key (h.mem_legs (r, e) c top x he)
      obtain rfl := (basePoint_inj.1 (G.eq_of_square (h1.symm.trans he)).2).2
      exact h2.trans (congrArg _ h3.symm)
    · intro he
      obtain ⟨-, e, top, y, rfl, hq, -⟩ := G'.eq_base_of_eq he
      obtain ⟨x, y', h1, h2, h3⟩ := key (h'.mem_legs (r, e) c top y (he.trans (congrArg _ hq)))
      have h4 := (G'.eq_of_square (h2.symm.trans he)).2
      obtain rfl := (ρ c).injective (h3.trans h4)
      exact h1
  have hker : ∀ a b, π a = π b ↔ κ a = κ b := by
    rintro (⟨r, t⟩ | ⟨c, q⟩) (⟨r', t'⟩ | ⟨c', q'⟩)
    · exact h.strand_eq_iff.trans h'.strand_eq_iff.symm
    · exact hmix r t c' q'
    · exact eq_comm.trans ((hmix r' t' c q).trans eq_comm)
    · constructor <;> intro he
      · obtain ⟨h1, rfl⟩ := G.eq_of_square he
        obtain rfl := Fin.cast_injective _ h1
        rfl
      · obtain ⟨h1, h2⟩ := G'.eq_of_square he
        obtain rfl := Fin.cast_injective _ h1
        obtain rfl : q = q' := (ρ c).injective h2
        rfl
  have hπq : Topology.IsQuotientMap π := ⟨Topology.isCoinducing_iff.2 fun U => ⟨fun hU =>
    G.isOpen_of_preimage
      (fun r => hU.preimage (f := fun t => .inl (r.cast h.ribbons_eq.symm, t)) (by fun_prop))
      fun c => hU.preimage (f := fun q => .inr (c.cast h.coupons_eq.symm, q)) (by fun_prop),
    fun hU => hU.preimage hπ⟩, hπs⟩
  have hκq : Topology.IsQuotientMap κ := ⟨Topology.isCoinducing_iff.2 fun U => ⟨fun hU =>
    G'.isOpen_of_preimage
      (fun r => hU.preimage (f := fun t => .inl (r.cast h'.ribbons_eq.symm, t)) (by fun_prop))
      fun c => by
        simpa [κ, Set.preimage_preimage] using hU.preimage (f := fun q =>
          .inr (c.cast h'.coupons_eq.symm, (ρ (c.cast h'.coupons_eq.symm)).symm q)) (by fun_prop),
    fun hU => hU.preimage hκ⟩, hκs⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_iff hπq hκq hker
  refine ⟨h.ribbons_eq.symm.trans h'.ribbons_eq, h.coupons_eq.symm.trans h'.coupons_eq, e,
    fun r => ?_, fun r => ⟨.refl _, fun t => ?_⟩, fun c => ?_⟩
  · exact (h.dir_eq (r.cast h.ribbons_eq.symm)).symm.trans (h'.dir_eq (r.cast h.ribbons_eq.symm))
  · exact he (.inl (r.cast h.ribbons_eq.symm, t))
  · set c' : Fin Γ.coupons := c.cast h.coupons_eq.symm
    refine ⟨(ρ c').symm, fun q => ?_, fun q => ?_, fun q q' hq _ hqq => ?_⟩
    · exact (congrArg _ ((ρ c').apply_symm_apply q)).symm.trans
        (he (.inr (c', (ρ c').symm q))).symm
    · have := hρ2 c' ((ρ c').symm q)
      rw [(ρ c').apply_symm_apply] at this
      rw [this]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · by_contra hlt
      have h2 := fun q => (ρ c').apply_symm_apply q ▸ hρ2 c' ((ρ c').symm q)
      have h1 := hρm c' _ _ ((h2 q').symm.trans (hq.symm.trans (h2 q))) (not_le.1 hlt).le
      rw [(ρ c').apply_symm_apply, (ρ c').apply_symm_apply] at h1
      obtain rfl : q = q' := Subtype.ext (Prod.ext (hqq.antisymm h1) hq)
      exact hlt le_rfl

/-- A ribbon graph that is another one up to the choice of its space has the same record. -/
theorem of_isIso (h : Records Γ G) (hi : IsIso G G') : Records Γ G' := by
  obtain ⟨hr, hc, e, hd, hs, hq⟩ := hi
  have hs' : ∀ r b, e (G.strand r (strandEnd b)) = G'.strand (r.cast hr) (strandEnd b) := by
    intro r b
    obtain ⟨ρ, hρ⟩ := hs r
    rw [hρ, map_strandEnd]
  refine ⟨h.ribbons_eq.trans hr, h.coupons_eq.trans hc, fun r => ?_, fun r => ?_,
    fun c top => ?_, fun b c top x hx => ?_⟩
  · exact (h.dir_eq r).trans (hd _)
  · have h0 := hs' (r.cast h.ribbons_eq) false
    have h1 := hs' (r.cast h.ribbons_eq) true
    rw [strandEnd_false] at h0
    rw [strandEnd_true] at h1
    rw [h.annular_iff, ← e.injective.eq_iff, h0, h1]
    rfl
  · obtain ⟨xs, hxs, hf⟩ := h.legs_eq c top
    obtain ⟨ρ, hρ, hρ2, hρm⟩ := hq (c.cast h.coupons_eq)
    have hsym : ∀ x, ∃ y, ρ.symm (basePoint top x) = basePoint top y := fun x => by
      have h1 := hρ2 (ρ.symm (basePoint top x))
      rw [ρ.apply_symm_apply] at h1
      exact exists_eq_basePoint ⟨h1.1.symm, h1.2.symm⟩
    choose τ hτ using hsym
    refine ⟨xs.map τ, ?_, List.forall₂_map_right_iff.2 (hf.imp fun b x hbx => ?_)⟩
    · rw [List.sortedLT_iff_pairwise] at hxs ⊢
      refine List.pairwise_map.2 (hxs.imp fun {x x'} hlt => lt_of_not_ge fun hle => ?_)
      have := hρm (basePoint top (τ x')) (basePoint top (τ x)) rfl
        (by cases top <;> simp [basePoint, level]) hle
      rw [← hτ, ← hτ, ρ.apply_symm_apply, ρ.apply_symm_apply] at this
      exact not_lt_of_ge this hlt
    · have h1 := congrArg e hbx
      rw [hs'] at h1
      refine h1.trans ?_
      have h2 := hρ (basePoint top (τ x))
      rw [← hτ, ρ.apply_symm_apply] at h2
      exact h2.symm.trans (by rw [hτ]; rfl)
  · obtain ⟨ρ, hρ, hρ2, hρm⟩ := hq (c.cast h.coupons_eq)
    obtain ⟨y, hy⟩ := exists_eq_basePoint (hρ2 (basePoint top x))
    refine h.mem_legs b c top y (e.injective ?_)
    rw [hs', ← hy]
    exact hx.trans (hρ _)

/-- The records are the ribbon graphs up to the choice of their spaces: two ribbon graphs are the
same if and only if their records are equal. -/
theorem isIso_iff {Γ' : RibbonGraphB} (h : Records Γ G)
    (h' : Records Γ' G') : IsIso G G' ↔ Γ = Γ' := by
  constructor
  · exact fun hi => (existsUnique_records G').unique (h.of_isIso hi) h'
  · rintro rfl
    exact h.isIso h'

end Records

end Checks.RibbonGraph
