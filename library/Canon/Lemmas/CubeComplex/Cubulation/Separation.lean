import Canon.Lemmas.CubeComplex.Cubulation.Bounded
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Walls that separate deeply

If every geodesic of some fixed length has a half with its two ends deep on opposite sides, then
the number of walls between two vertices grows linearly in their distance and vertices of the
dual complex have finite stabilisers. It suffices that every bi-infinite geodesic has two
vertices deep on opposite sides of some half.

## Main results

* `CubeComplex.WallFamily.div_le_ncard_separating`: the linear count.
* `CubeComplex.WallFamily.finite_setOf_smul_eq_of_count`,
  `CubeComplex.WallFamily.finite_setOf_smul_eq`: vertices have finite stabilisers.
* `CubeComplex.WallFamily.exists_separatesDeeply`: the criterion for bi-infinite geodesics.
-/

open SimpleGraph SurfaceSubgroups.Pocset
open scoped Pointwise

namespace CubeComplex.WallFamily

variable {G V : Type*} [Group G] [MulAction G V] {W : WallFamily G V} {Γ : SimpleGraph V}
  {A : Set V} {k : ℝ} {κ D L R : ℕ} {o u v : V}

variable (W) in
/-- Every two vertices at distance `L` are deep by `κ` on opposite sides of some half. -/
def SeparatesDeeply (Γ : SimpleGraph V) (κ L : ℕ) : Prop :=
  ∀ u v, Γ.dist u v = L →
    ∃ A : W.Half, u ∈ A.1 ∧ v ∉ A.1 ∧ Deep Γ κ A.1 u ∧ Deep Γ κ A.1 v

omit [Group G] [MulAction G V] in
/-- Depth decreases with the bound. -/
theorem Deep.mono {R' : ℕ} (h : Deep Γ R A v) (hR : R' ≤ R) : Deep Γ R' A v :=
  fun x hx => hR.trans_lt (h x hx)

omit [Group G] [MulAction G V] in
/-- Between two vertices of a walk on different sides lies a vertex of the frontier. -/
theorem exists_getVert_frontier (p : Γ.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (h : ¬(p.getVert i ∈ A ↔ p.getVert j ∈ A)) :
    ∃ a, i ≤ a ∧ a ≤ j ∧ p.getVert a ∈ frontier Γ A := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ j hij ih =>
    by_cases hij' : p.getVert i ∈ A ↔ p.getVert j ∈ A
    · exact ⟨j, hij, j.le_succ, p.getVert (j + 1), p.adj_getVert_succ hj,
        fun e => h (hij'.trans e)⟩
    · obtain ⟨a, h₁, h₂, h₃⟩ := ih (Nat.le_of_succ_le hj) hij'
      exact ⟨a, h₁, h₂.trans j.le_succ, h₃⟩

omit [Group G] [MulAction G V] in
/-- A vertex of a geodesic between two changes of side is not deep. -/
theorem not_deep_between (hG : Γ.Connected)
    (hqc : ∀ x ∈ frontier Γ A, ∀ y ∈ frontier Γ A, ∀ p : Γ.Walk x y,
      p.length = Γ.dist x y → ∀ z ∈ p.support, ∃ w ∈ frontier Γ A, Γ.dist z w ≤ κ)
    (p : Γ.Walk u v) (hp : p.length = Γ.dist u v) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (hl : l ≤ p.length) (h₁ : ¬(p.getVert i ∈ A ↔ p.getVert j ∈ A))
    (h₂ : ¬(p.getVert j ∈ A ↔ p.getVert l ∈ A)) : ¬Deep Γ κ A (p.getVert j) := by
  intro hdeep
  obtain ⟨a, -, haj, ha⟩ := exists_getVert_frontier p hij (hjl.trans hl) h₁
  obtain ⟨c, hjc, hcl, hc⟩ := exists_getVert_frontier p hjl hl h₂
  have hac : a ≤ c := haj.trans hjc
  let q : Γ.Walk (p.getVert a) (p.getVert c) :=
    ((p.take c).drop a).copy (by simp [Walk.take_getVert, min_eq_right hac]) rfl
  have hq : q.length = Γ.dist (p.getVert a) (p.getVert c) := by
    rw [p.dist_getVert_getVert_of_length_eq_dist hp hG hac (hcl.trans hl)]
    simp [q, Walk.take_length, min_eq_left (hcl.trans hl)]
  have hmem : p.getVert j ∈ q.support := by
    have : q.getVert (j - a) = p.getVert j := by
      simp [q, Walk.take_getVert, Nat.add_sub_cancel' haj, min_eq_right hjc]
    exact this ▸ q.getVert_mem_support _
  obtain ⟨w, hw, hwd⟩ := hqc _ ha _ hc q hq _ hmem
  exact absurd (hdeep w hw) (not_lt.2 hwd)

/-- A length that separates deeply is positive. -/
theorem SeparatesDeeply.pos (hsep : W.SeparatesDeeply Γ κ L) (o : V) : 0 < L := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨A, hA, hA', -⟩ := hsep o o (by simp [h])
  exact hA' hA

/-- The walls between two vertices grow linearly with their distance. -/
theorem div_le_ncard_separating (hG : Γ.Connected) (hqc : W.HasQuasiconvexFrontiers Γ κ)
    (hloc : W.IsLocallyFinite Γ) (hsep : W.SeparatesDeeply Γ κ L) (u v : V) :
    Γ.dist u v / L ≤ {A : W.Half | u ∈ A.1 ∧ v ∉ A.1}.ncard := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  set n := Γ.dist u v / L
  have hle : ∀ {i : ℕ}, i ≤ n → i * L ≤ p.length := fun hi =>
    hp ▸ (Nat.mul_le_mul_right L hi).trans (Nat.div_mul_le_self _ L)
  have hseg : ∀ i : Fin n, ∃ A : W.Half, p.getVert (i * L) ∈ A.1 ∧
      p.getVert ((i + 1) * L) ∉ A.1 ∧ Deep Γ κ A.1 (p.getVert (i * L)) ∧
        Deep Γ κ A.1 (p.getVert ((i + 1) * L)) := fun i => hsep _ _ (by
    rw [p.dist_getVert_getVert_of_length_eq_dist hp hG
      (Nat.mul_le_mul_right L (Nat.le_succ _)) (hle i.2), Nat.succ_mul, Nat.add_sub_cancel_left])
  choose A hmem hnotMem hdi hdj using hseg
  have hinj : Function.Injective A := by
    intro i j he
    by_contra hne
    wlog hij : (i : ℕ) < j generalizing i j
    · exact this he.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hij) fun e => hne (Fin.ext e.symm))
    refine not_deep_between hG (hqc _ (A i).2) p hp (i := i * L) (l := j * L)
      (Nat.mul_le_mul_right L (Nat.le_succ _)) (Nat.mul_le_mul_right L hij) (hle j.2.le)
      (fun h => hnotMem i (h.1 (hmem i))) (fun h => hnotMem i (h.2 ?_)) (hdj i)
    exact he ▸ hmem j
  have hends : ∀ i, u ∈ (A i).1 ∧ v ∉ (A i).1 := by
    intro i
    constructor
    · by_contra hu
      refine not_deep_between hG (hqc _ (A i).2) p hp (i := 0) (l := (i + 1) * L)
        (Nat.zero_le _) (Nat.mul_le_mul_right L (Nat.le_succ _)) (hle i.2) ?_
        (fun h => hnotMem i (h.1 (hmem i))) (hdi i)
      exact fun h => hu (by simpa using h.2 (hmem i))
    · intro hv
      refine not_deep_between hG (hqc _ (A i).2) p hp (i := i * L) (l := p.length)
        (Nat.mul_le_mul_right L (Nat.le_succ _)) (hle i.2) le_rfl
        (fun h => hnotMem i (h.1 (hmem i))) ?_ (hdj i)
      exact fun h => hnotMem i (h.2 (by simpa using hv))
  calc n = (Set.range A).ncard := by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.2 hends)
        ((hloc.finite_separating hG u v).subset fun B hB h => hB.2 (h.1 hB.1))

/-- If a vertex has finite stabiliser and balls are finite, only finitely many group elements
move it a bounded distance. -/
theorem finite_setOf_dist_smul_le (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hstab : {g : G | g • o = o}.Finite) (n : ℕ) : {g : G | Γ.dist o (g • o) ≤ n}.Finite := by
  refine ((hball o n).biUnion fun w _ => (?_ : {g : G | g • o = w}.Finite)).subset fun g hg =>
    Set.mem_iUnion₂.2 ⟨g • o, hg, rfl⟩
  rcases Set.eq_empty_or_nonempty {g : G | g • o = w} with h | ⟨g₀, hg₀⟩
  · rw [h]; exact Set.finite_empty
  refine (hstab.image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  simp only [Set.mem_ofPred_eq] at hg hg₀ ⊢
  rw [mul_smul, hg, ← hg₀, inv_smul_smul]

/-- If the walls between two vertices grow linearly with their distance, every vertex of the dual
complex has finite stabiliser. -/
theorem finite_setOf_smul_eq_of_count (hG : Γ.Connected)
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite) (hloc : W.IsLocallyFinite Γ) (hL : 0 < L)
    (hcount : ∀ u v, Γ.dist u v / L ≤ {A : W.Half | u ∈ A.1 ∧ v ∉ A.1}.ncard)
    (hstab : {g : G | g • o = o}.Finite)
    {ω : Set W.Half} (hω : IsCube (base hG hloc o) ω) (hfree : free (base hG hloc o) ω = ∅) :
    {g : G | g • ω = ω}.Finite := by
  set C := (base hG hloc o).carrier
  have hor := hω.isOrientation hfree
  have hfin : (C \ ω).Finite := (hω.finite_diff.image (·ᶜ)).subset fun A hA =>
    ⟨Aᶜ, ⟨(hor.compl_mem_iff A).2 hA.2,
      ((base hG hloc o).isOrientation.mem_iff A).1 hA.1⟩, compl_compl' A⟩
  refine (finite_setOf_dist_smul_le hball hstab
    (((C \ ω).ncard + (ω \ C).ncard + 1) * L)).subset fun g hg => ?_
  have hsub : {A : W.Half | o ∈ A.1 ∧ g • o ∉ A.1} ⊆ (C \ ω) ∪ g • (ω \ C) := by
    rintro A ⟨hoA, hgA⟩
    by_cases hA : A ∈ ω
    · refine Or.inr (Set.mem_smul_set_iff_inv_smul_mem.2 ⟨?_, fun h => hgA ?_⟩)
      · rw [← Set.mem_smul_set_iff_inv_smul_mem, hg]
        exact hA
      · exact Set.mem_inv_smul_set_iff.1 h
    · exact Or.inl ⟨hoA, hA⟩
  have hcard := ((hcount o (g • o)).trans
    (Set.ncard_le_ncard hsub (hfin.union hω.finite_diff.smul_set))).trans
      (Set.ncard_union_le _ _)
  have himg : (g • (ω \ C)).ncard = (ω \ C).ncard :=
    Set.ncard_image_of_injective _ (MulAction.injective g)
  rw [himg] at hcard
  exact ((Nat.div_lt_iff_lt_mul hL).1 (Nat.lt_succ_of_le hcard)).le

/-- With deep separation every vertex of the dual complex has finite stabiliser. -/
theorem finite_setOf_smul_eq (hG : Γ.Connected)
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hsep : W.SeparatesDeeply Γ κ L) (hstab : {g : G | g • o = o}.Finite)
    {ω : Set W.Half} (hω : IsCube (base hG hloc o) ω) (hfree : free (base hG hloc o) ω = ∅) :
    {g : G | g • ω = ω}.Finite :=
  finite_setOf_smul_eq_of_count hG hball hloc (hsep.pos o)
    (div_le_ncard_separating hG hqc hloc hsep) hstab hω hfree

/-- The side and depth of the start of a geodesic, read from a deep vertex before a change of
side. -/
theorem mem_iff_and_deep_start (h : Γ.IsCentredHyperbolic k)
    (hqc : ∀ x ∈ frontier Γ A, ∀ y ∈ frontier Γ A, ∀ p : Γ.Walk x y,
      p.length = Γ.dist x y → ∀ z ∈ p.support, ∃ w ∈ frontier Γ A, Γ.dist z w ≤ κ)
    (p : Γ.Walk u v) (hp : p.length = Γ.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hne : ¬(p.getVert i ∈ A ↔ p.getVert j ∈ A))
    (hdeep : Deep Γ (7 * ⌊k⌋₊ + κ) A (p.getVert i)) :
    (u ∈ A ↔ p.getVert i ∈ A) ∧ Deep Γ κ A u := by
  classical
  have hG := h.1
  refine ⟨by_contra fun hne' => not_deep_between hG hqc p hp (i := 0) (Nat.zero_le i) hij hj
    (by simpa using hne') hne (hdeep.mono (Nat.le_add_left _ _)), fun z hz => ?_⟩
  by_contra hzu
  obtain ⟨c, hic, hcj, hc⟩ := exists_getVert_frontier p hij hj hne
  have hpc : (p.take c).length = Γ.dist u (p.getVert c) := by
    rw [(p.dist_getVert_of_length_eq_dist hp hG (hcj.trans hj)).1, Walk.take_length,
      min_eq_left (hcj.trans hj)]
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u z
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist (p.getVert c) z
  have hmem : p.getVert i ∈ (p.take c).support := by
    have : (p.take c).getVert i = p.getVert i := by
      rw [Walk.take_getVert, min_eq_right hic]
    exact this ▸ Walk.getVert_mem_support _ _
  obtain ⟨w, hw, hwd⟩ := exists_dist_le_union_of_centred hG h.exists_nat_centre (p.take c) q r
    hpc hq hr hmem
  rcases hw with hw | hw
  · obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    obtain ⟨-, h1⟩ := q.dist_getVert_of_length_eq_dist hq hG hn
    have h2 := hG.dist_triangle (u := p.getVert i) (v := q.getVert n) (w := z)
    have := hdeep z hz
    omega
  · obtain ⟨z', hz', hzd⟩ := hqc _ hc z hz r hr w hw
    have h2 := hG.dist_triangle (u := p.getVert i) (v := w) (w := z')
    have := hdeep z' hz'
    omega

/-- If every bi-infinite geodesic has two vertices deep on opposite sides of some half, then the
walls separate deeply. -/
theorem exists_separatesDeeply (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D)
    (hline : ∀ γ : ℤ → V, (∀ i j, (Γ.dist (γ i) (γ j) : ℤ) = |i - j|) →
      ∃ (A : W.Half) (i j : ℤ), γ i ∈ A.1 ∧ γ j ∉ A.1 ∧
        Deep Γ (7 * ⌊k⌋₊ + κ) A.1 (γ i) ∧ Deep Γ (7 * ⌊k⌋₊ + κ) A.1 (γ j)) :
    ∃ L, W.SeparatesDeeply Γ κ L := by
  have hG := h.1
  by_contra hnone
  simp only [SeparatesDeeply, not_exists, not_forall] at hnone
  choose u v huv hbad using fun m : ℕ => hnone (2 * m)
  choose p hp using fun m => hG.exists_walk_length_eq_dist (u m) (v m)
  have hlen : ∀ m, (p m).length = 2 * m := fun m => (hp m).trans (huv m)
  choose g hg using fun m => hcob ((p m).getVert m)
  let f : ℕ → ℤ → V := fun m i => (g m)⁻¹ • (p m).getVert (m + i).toNat
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU : ∀ N, ∀ᶠ m in (U : Filter ℕ), N ≤ m := fun N =>
    Ultrafilter.of_le Filter.atTop (Filter.eventually_ge_atTop N)
  have hγ : ∀ i : ℤ, ∃ w, ∀ᶠ m in (U : Filter ℕ), f m i = w := by
    intro i
    have hev : ∀ᶠ m in (U : Filter ℕ), f m i ∈ {w | Γ.dist o w ≤ D + i.natAbs} := by
      refine (hU i.natAbs).mono fun m hm => ?_
      rw [Set.mem_ofPred_eq, ← dist_smul hadj hG (g m), smul_inv_smul]
      have h1 := hG.dist_triangle (u := g m • o) (v := (p m).getVert m)
        (w := (p m).getVert (m + i).toNat)
      have h2 : Γ.dist ((p m).getVert m) ((p m).getVert (m + i).toNat) ≤ i.natAbs := by
        rcases le_total m (m + i).toNat with hle | hle
        · rw [(p m).dist_getVert_getVert_of_length_eq_dist (hp m) hG hle (by rw [hlen]; omega)]
          omega
        · rw [Γ.dist_comm, (p m).dist_getVert_getVert_of_length_eq_dist (hp m) hG hle
            (by rw [hlen]; omega)]
          omega
      have := hg m
      omega
    have hcover : (⋃ w ∈ {w | Γ.dist o w ≤ D + i.natAbs}, {m | f m i = w}) ∈ U :=
      Filter.mem_of_superset hev fun m hm => Set.mem_iUnion₂.2 ⟨f m i, hm, rfl⟩
    obtain ⟨w, -, hw⟩ := (Ultrafilter.finite_biUnion_mem_iff (hball o _)).1 hcover
    exact ⟨w, hw⟩
  choose γ hγ using hγ
  have hgeo : ∀ i j, (Γ.dist (γ i) (γ j) : ℤ) = |i - j| := by
    intro i j
    wlog hij : i ≤ j generalizing i j
    · rw [Γ.dist_comm, this j i (le_of_not_ge hij), abs_sub_comm]
    obtain ⟨m, ⟨⟨hi, hj⟩, hm⟩⟩ :=
      (((hγ i).and (hγ j)).and (hU (i.natAbs + j.natAbs))).exists
    rw [← hi, ← hj, dist_smul hadj hG, (p m).dist_getVert_getVert_of_length_eq_dist (hp m) hG
      (by omega) (by rw [hlen]; omega)]
    rw [abs_of_nonpos (by omega)]
    omega
  obtain ⟨A, i, j, hiA, hjA, hid, hjd⟩ := hline γ hgeo
  wlog hij : i ≤ j generalizing A i j
  · exact this Aᶜ j i hjA (fun hc => hc hiA) (deep_compl.2 hjd) (deep_compl.2 hid)
      (le_of_not_ge hij)
  obtain ⟨m, ⟨⟨hi, hj⟩, hm⟩⟩ :=
    (((hγ i).and (hγ j)).and (hU (i.natAbs + j.natAbs))).exists
  -- the translated half separates the ends of the segment deeply
  have hback : ∀ l : ℤ, g m • f m l = (p m).getVert (m + l).toNat := fun l =>
    smul_inv_smul _ _
  have key : ∀ (l : ℤ), f m l = γ l → ((p m).getVert (m + l).toNat ∈ (g m • A).1 ↔ γ l ∈ A.1) ∧
      (Deep Γ (7 * ⌊k⌋₊ + κ) A.1 (γ l) →
        Deep Γ (7 * ⌊k⌋₊ + κ) (g m • A).1 ((p m).getVert (m + l).toNat)) := by
    intro l hl
    rw [← hback l, hl, coe_smul]
    exact ⟨Set.smul_mem_smul_set_iff, (deep_smul_iff hadj hG (g m)).2⟩
  obtain ⟨hi₁, hi₂⟩ := key i hi
  obtain ⟨hj₁, hj₂⟩ := key j hj
  set a := (m + i).toNat
  set b := (m + j).toNat
  have hab : a ≤ b := by omega
  have hb : b ≤ (p m).length := by rw [hlen]; omega
  have hne : ¬((p m).getVert a ∈ (g m • A).1 ↔ (p m).getVert b ∈ (g m • A).1) := fun e =>
    hjA (hj₁.1 (e.1 (hi₁.2 hiA)))
  obtain ⟨hu, hud⟩ := mem_iff_and_deep_start h (hqc _ (g m • A).2) (p m) (hp m) hab hb hne
    (hi₂ hid)
  have hb' : (p m).reverse.getVert ((p m).length - b) = (p m).getVert b := by
    rw [Walk.getVert_reverse, Nat.sub_sub_self hb]
  have ha' : (p m).reverse.getVert ((p m).length - a) = (p m).getVert a := by
    rw [Walk.getVert_reverse, Nat.sub_sub_self (hab.trans hb)]
  obtain ⟨hv, hvd⟩ := mem_iff_and_deep_start h (hqc _ (g m • A).2) (p m).reverse
    (by rw [Walk.length_reverse, hp m, SimpleGraph.dist_comm])
    (i := (p m).length - b) (j := (p m).length - a) (Nat.sub_le_sub_left hab _)
    (by rw [Walk.length_reverse]; omega) (by rw [ha', hb']; exact fun e => hne e.symm)
    (by rw [hb']; exact hj₂ hjd)
  rw [hb'] at hv
  exact hbad m (g m • A) ⟨hu.2 (hi₁.2 hiA), fun e => hjA (hj₁.1 (hv.1 e)), hud, hvd⟩

end CubeComplex.WallFamily
