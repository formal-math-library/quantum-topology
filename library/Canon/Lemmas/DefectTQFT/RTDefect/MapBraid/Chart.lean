/-
Charts of a decorated sphere in which the equator is the real line.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.EdgeCircle
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.LineChart
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Sides
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Charts of a decorated sphere

Every decorated sphere with punctures has a chart in which the equator is the real line with
infinity and the punctures are the first natural numbers.

## Main results

* `DefectTQFT.RTDefect.exists_isEquatorChart`: this chart.
-/

open CategoryTheory FurtherNotions.RTDefect DefectTQFT.StratifiedComplex
open scoped OnePoint Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section List

variable {α : Type*} {a : α} {l : List α}

/-- Neighbours in a cycle. -/
theorem pair_infix_cycle {u w : α} : [u, w] <:+: a :: l ++ [a] ↔
    ∃ i, (a :: l)[i % (l.length + 1)]? = some u ∧ (a :: l)[(i + 1) % (l.length + 1)]? = some w := by
  have key (i : ℕ) (hi : i < l.length + 1) :
      (a :: l ++ [a])[i + 1]? = (a :: l)[(i + 1) % (l.length + 1)]? := by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [h, Nat.mod_self, List.getElem?_append_right (by simp)]
      simp
    · rw [Nat.mod_eq_of_lt h, List.getElem?_append_left (by simpa using h)]
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi : i < l.length + 1 := by simp at hi; omega
    have h₀ := h 0 (by simp)
    have h₁ := h 1 (by simp)
    rw [zero_add, List.getElem?_append_left (by simpa using hi)] at h₀
    refine ⟨i, (Nat.mod_eq_of_lt hi).symm ▸ h₀, ?_⟩
    rw [← key i hi, add_comm]
    exact h₁
  · rintro ⟨i, h₀, h₁⟩
    have hi : i % (l.length + 1) < l.length + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    refine ⟨i % (l.length + 1), by simp; omega, fun j hj => ?_⟩
    have hj : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj with rfl | rfl
    · rw [zero_add, List.getElem?_append_left (by simpa using hi)]
      exact h₀
    · rw [add_comm, key _ hi, Nat.mod_add_mod]
      exact h₁

end List

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

variable (left right) in
/-- The vertices of the equator from the right end on. -/
def equatorList (d : SphereDrawing P E) : List ℕ :=
  right :: ((d.marks false).reverse ++ left :: d.marks true)

theorem length_equatorList : (equatorList left right d).length = size d.marks + 2 := by
  simp [equatorList, size]
  omega

variable (left right) in
/-- They are counted again and again. -/
def equatorAt (d : SphereDrawing P E) (i : ℕ) : ℕ :=
  (equatorList left right d).getD (i % (size d.marks + 2)) 0

theorem getElem?_equatorList (i : ℕ) : (equatorList left right d)[i % (size d.marks + 2)]? =
    some (equatorAt left right d i) := by
  have h : i % (size d.marks + 2) < (equatorList left right d).length := by
    rw [length_equatorList]
    exact Nat.mod_lt _ (Nat.succ_pos _)
  rw [equatorAt, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]

/-- The edges of the equator. -/
theorem isEquatorEdge_iff_exists {u w : ℕ} : IsEquatorEdge left right d u w ↔
    ∃ i, equatorAt left right d i = u ∧ equatorAt left right d (i + 1) = w := by
  have h := pair_infix_cycle (a := right) (l := (d.marks false).reverse ++ left :: d.marks true)
    (u := u) (w := w)
  have e : right :: ((d.marks false).reverse ++ left :: d.marks true) ++ [right] =
      right :: (d.marks false).reverse ++ left :: (d.marks true ++ [right]) := by simp
  rw [e, pair_infix_append_cons] at h
  have e' : [w, u] <:+: left :: d.marks false ++ [right] ↔
      [u, w] <:+: right :: (d.marks false).reverse ++ [left] := by
    rw [← List.reverse_infix]
    simp
  rw [isEquatorEdge_iff, or_comm, e']
  refine h.trans (exists_congr fun i => ?_)
  rw [← List.length_cons (a := right), ← equatorList, length_equatorList, getElem?_equatorList,
    getElem?_equatorList, Option.some_inj, Option.some_inj]

/-- The vertices of the equator are different. -/
theorem IsEquator.equatorAt_eq_iff (h : IsEquator d left right back) (i j : ℕ) :
    equatorAt left right d i = equatorAt left right d j ↔
      i ≡ j [MOD size d.marks + 2] := by
  have hn : (equatorList left right d).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 h.toEquatorialSphere.nodup_circle
    exact List.perm_append_comm (l₁ := left :: d.marks true)
      (l₂ := right :: (d.marks false).reverse)
  rw [← Option.some_inj, ← getElem?_equatorList, ← getElem?_equatorList,
    List.getElem?_inj (by rw [length_equatorList]; exact Nat.mod_lt _ (Nat.succ_pos _)) hn]
  rfl

theorem IsEquator.equatorAt_ne (h : IsEquator d left right back) (i : ℕ) :
    equatorAt left right d i ≠ equatorAt left right d (i + 1) := fun e => by
  have := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' (by omega)).1 ((h.equatorAt_eq_iff _ _).1 e))
  omega

/-- Neighbours on the equator are joined by an edge. -/
theorem IsEquator.pair_mem_faces (h : IsEquator d left right back) {u w : ℕ}
    (huw : IsEquatorEdge left right d u w) : {u, w} ∈ d.sphere.faces := by
  have key {b : Bool} {u w : ℕ} (huw : [u, w] <:+: left :: d.marks b ++ [right]) :
      {u, w} ∈ d.sphere.faces := by
    obtain ⟨r, hr⟩ := exists_region_of_infix h.toEquatorialSphere b huw
    exact mem_faces.2 (by rw [hr]; rfl)
  rcases isEquatorEdge_iff.1 huw with huw | huw
  · exact key huw
  · exact Finset.pair_comm w u ▸ key huw

/-- The places of the vertices of the equator on the real line.  The left end is the vertex `m + 1`,
between the two rows. -/
def equatorPlace (m : ℕ) (x : ℝ) : ℝ :=
  max (x - 2) (min (x - 1) ((x + m) / 2 - 1))

theorem continuous_equatorPlace (m : ℕ) : Continuous (equatorPlace m) := by
  unfold equatorPlace
  fun_prop

theorem strictMono_equatorPlace (m : ℕ) : StrictMono (equatorPlace m) := fun x y h =>
  max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith))

/-- The punctures on the equator. -/
theorem exists_equatorAt_eq (q : Puncture d.marks) : ∃ i, 1 ≤ i ∧ i ≤ size d.marks + 1 ∧
    equatorAt left right d i = (d.marks q.1)[q.2] ∧
      equatorPlace (d.marks false).length i = (place q : ℕ) := by
  have key {i : ℕ} (hi : i ≤ size d.marks + 1) {v : ℕ}
      (hv : (equatorList left right d)[i]? = some v) : equatorAt left right d i = v := by
    have h := getElem?_equatorList (left := left) (right := right) (d := d) i
    rw [Nat.mod_eq_of_lt (by omega), hv] at h
    exact (Option.some_inj.1 h).symm
  obtain ⟨b, i⟩ := q
  have hi := i.isLt
  cases b
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hi
    refine ⟨j + 1, by omega, by simp only [size]; omega, key (by simp only [size]; omega) ?_, ?_⟩
    · change _ = some (d.marks false)[i.1]
      rw [equatorList, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
        List.getElem?_reverse (by omega), ← List.getElem?_eq_getElem]
      congr 1
      omega
    · have h : (place ⟨false, i⟩ : Fin (size d.marks)).1 = j := by
        simp only [place, Fin.val_castAdd, Fin.val_rev]
        omega
      rw [h, hj, equatorPlace, min_eq_left (by
        push_cast
        linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i)]), max_eq_right (by linarith)]
      push_cast
      ring
  · refine ⟨(d.marks false).length + 1 + i + 1, by omega, by simp only [size]; omega, key (by
      simp only [size]; omega) ?_, ?_⟩
    · rw [equatorList, List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega)]
      have h : (d.marks false).length + 1 + i.1 - (d.marks false).reverse.length = i + 1 := by
        simp
        omega
      rw [h, List.getElem?_cons_succ]
      exact List.getElem?_eq_getElem hi
    · have h : (place ⟨true, i⟩ : Fin (size d.marks)).1 = (d.marks false).length + i := rfl
      rw [h, equatorPlace, max_eq_left (min_le_of_right_le (by
        push_cast
        linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i)]))]
      push_cast
      ring

/-- If the triangle on the left of an edge of the equator lies on one side of the real line, so does
the triangle on the left of the next edge. -/
theorem IsEquator.mem_halfPlane_succ (h : IsEquator d left right back) (hN : 0 < size d.marks)
    {c : d.sphere.Space → OnePoint ℂ} (hc : Continuous c)
    (hoff : ∀ x : d.sphere.Space, (∀ u w, IsEquatorEdge left right d u w →
      ¬ d.sphere.support x.1 ⊆ {u, w}) → ∃ z : ℂ, c x = z ∧ z.im ≠ 0) {up : Bool} {i : ℕ}
    (hi : ∀ t (x : d.sphere.Space),
      IsTri d.sphere 1 (equatorAt left right d i) (equatorAt left right d (i + 1)) t →
        d.sphere.support x.1 =
          {equatorAt left right d i, equatorAt left right d (i + 1), t} →
            c x ∈ halfPlane up) (t : ℕ) (x : d.sphere.Space)
    (ht : IsTri d.sphere 1 (equatorAt left right d (i + 1))
      (equatorAt left right d (i + 1 + 1)) t)
    (hx : d.sphere.support x.1 =
      {equatorAt left right d (i + 1), equatorAt left right d (i + 1 + 1), t}) :
    c x ∈ halfPlane up := by
  have hv := h.equatorAt_eq_iff
  have hS := isDefectSphere_sphere h.toEquatorialSphere
  have hab : equatorAt left right d i ≠ equatorAt left right d (i + 1 + 1) := fun e => by
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 ((hv _ _).1 e))
    omega
  have hfa := h.pair_mem_faces (isEquatorEdge_iff_exists.2 ⟨i, rfl, rfl⟩)
  have hfb := h.pair_mem_faces (isEquatorEdge_iff_exists.2 ⟨i + 1, rfl, rfl⟩)
  have hedge {m : ℕ} (hma : m ≠ equatorAt left right d i)
      (hmb : m ≠ equatorAt left right d (i + 1 + 1)) {y : d.sphere.Space}
      (hy : {equatorAt left right d (i + 1), m} ⊆ d.sphere.support y.1)
      (hzm : equatorAt left right d (i + 1) ≠ m) : ∃ w : ℂ, c y = w ∧ w.im ≠ 0 := by
    refine hoff y fun u w huw hs => ?_
    obtain ⟨j, rfl, rfl⟩ := isEquatorEdge_iff_exists.1 huw
    have hs := hy.trans hs
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at hs
    obtain ⟨hz | hz, hm | hm⟩ := hs
    · exact hzm (hz.trans hm.symm)
    · exact hmb (hm.trans ((hv _ _).2 (((hv _ _).1 hz).symm.add_right 1)))
    · exact hma (hm.trans ((hv _ _).2 (Nat.ModEq.add_right_cancel' 1 ((hv _ _).1 hz)).symm))
    · exact hzm (hz.trans hm.symm)
  have hza := h.equatorAt_ne i
  have hzb := h.equatorAt_ne (i + 1)
  generalize equatorAt left right d (i + 1) = z at *
  generalize equatorAt left right d i = a at *
  generalize equatorAt left right d (i + 1 + 1) = b at *
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hfb (Finset.mem_insert_self z _))
  have ha : a ∈ (d.sphere.link z).vertices :=
    mem_faces_link.2 ⟨by simpa using hza.symm, by simp, Finset.pair_comm a z ▸ hfa⟩
  have hb : b ∈ (d.sphere.link z).vertices := mem_faces_link.2 ⟨by simpa using hzb, by simp, hfb⟩
  obtain ⟨_, h₃, h₄, h₅, h₆⟩ := C.exists_star ha hb hab (-1)
  obtain ⟨_, h₃, h₄, -, h₆⟩ := exists_star h₃ h₄ h₅ h₆
  obtain ⟨M, M', rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h₃)
  rw [Cycle.chain_coe_cons] at h₆
  have hn : (z :: a :: (M ++ [b])).Nodup := h₄.sublist (by simp)
  have hM := isChain_isTri hn (h₆.prefix ⟨M' ++ [a], by simp⟩)
  have hlast := (List.isChain_append.1 (show ((a :: M) ++ [b]).IsChain _ from hM)).2.2 _
    (List.getLast_mem_getLast? (by simp)) b (by simp)
  have ht' : t ∈ a :: M := ht.swap.rotate.unique hS.1 hlast.rotate ▸ List.getLast_mem _
  have hfirst {t : ℕ} (ht : IsTri d.sphere (-1) z a t) : IsTri d.sphere 1 a z t := by
    simpa using ht.swap.rotate
  rcases List.mem_cons.1 ht' with rfl | ht'
  · refine hi b x (hfirst ht.swap) (hx.trans ?_)
    rw [Finset.pair_comm b, Finset.insert_comm]
  · rw [List.nodup_cons, List.nodup_cons, List.nodup_append] at hn
    refine mem_halfPlane_of_isChain hc hM (fun m hm y hy => hedge (fun e => hn.2.1 ?_)
      (fun e => hn.2.2.2.2 m hm b (by simp) e) hy fun e => hn.1 ?_)
      (fun t x ht hx => hi t x (hfirst ht) (hx.trans (Finset.insert_comm _ _ _))) t ht' x ?_
    · simp [← e, hm]
    · simp [e, hm]
    · rw [hx]
      exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)

/-- A decorated sphere is the sphere. -/
theorem nonempty_homeomorph_onePoint {D : DefectTQFT.DefectData.{v} 3}
    {S : StratifiedComplex D.Label 1} (hS : IsDefectSphere D.adjacency (i := 0) S) :
    Nonempty (S.Space ≃ₜ OnePoint ℂ) := by
  obtain ⟨f⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
  exact ⟨f.trans (onePointEquivSphereOfFinrankEq (by simp)).symm⟩

/-- The equator is the real line in a chart, with given places. -/
theorem IsEquator.exists_lineChart (h : IsEquator d left right back) (hN : 0 < size d.marks) :
    ∃ c : d.sphere.Space ≃ₜ OnePoint ℂ,
      (∀ x, (∃ z : ℂ, c x = z ∧ z.im ≠ 0) ↔
        ∀ u w, IsEquatorEdge left right d u w → ¬ d.sphere.support x.1 ⊆ {u, w}) ∧
      (∀ x, d.sphere.support x.1 = {right} → c x = ∞) ∧
      (∀ x q, d.sphere.support x.1 = {(d.marks q.1)[q.2]} → c x = ((place q : ℂ) : OnePoint ℂ)) ∧
      ∀ u w, IsEquatorEdge left right d u w → ∀ x y : d.sphere.Space,
        d.sphere.support x.1 ⊆ {u, w} → d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w →
          ∀ a b : ℂ, c x = a → c y = b → a.re < b.re := by
  have hv := h.equatorAt_eq_iff
  have hf (i : ℕ) := h.pair_mem_faces (isEquatorEdge_iff_exists.2 ⟨i, rfl, rfl⟩)
  have hne := h.equatorAt_ne
  obtain ⟨E, hE, hE₀, hinj, hedge⟩ := exists_edgeCircle (by omega) hv hf
  have hf' := nonempty_homeomorph_onePoint (isDefectSphere_sphere h.toEquatorialSphere)
  obtain ⟨f⟩ : Nonempty (d.sphere.Space ≃ₜ OnePoint ℂ) := hf'
  have hn : (0 : ℝ) < (size d.marks + 2 : ℕ) := by positivity
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := DefectTQFT.RTDefect.exists_lineChart f hn hE hE₀ hinj
    (continuous_equatorPlace (d.marks false).length) (strictMono_equatorPlace _)
  have hpt (i : ℕ) (x : d.sphere.Space) (hx : d.sphere.support x.1 ⊆
      {equatorAt left right d i, equatorAt left right d (i + 1)}) :
      x = E ((i % (size d.marks + 2) : ℕ) + x.1 (equatorAt left right d (i + 1))) := by
    have h₀ := sum_eq_one d.sphere x (subset_vertexFinset (hf i)) hx
    rw [Finset.sum_pair (hne i)] at h₀
    have h₁ : x.1 (equatorAt left right d (i + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨x.2.1 _, by linarith [x.2.1 (equatorAt left right d i)]⟩
    refine Subtype.ext ?_
    rw [hedge _ (Nat.mod_lt _ (by omega)) _ h₁, (hv _ i).2 (Nat.mod_modEq i _),
      (hv _ (i + 1)).2 ((Nat.mod_modEq i _).add_right 1), ← edgePoint_val (hab := hne i) (h := hf i)
        h₁.1 h₁.2, ← eq_edgePoint x hx]
  have hi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ size d.marks + 1) :
      c (E i) = ((equatorPlace (d.marks false).length i : ℂ) : OnePoint ℂ) := by
    have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h₂ : (i : ℝ) + 1 ≤ (size d.marks + 2 : ℕ) := by exact_mod_cast Nat.succ_le_succ hi'
    rw [hc₁ i ⟨by linarith, by linarith⟩, linePlace, min_eq_right h₁, min_eq_right (by linarith)]
    simp
  have hle (i : ℕ) (x : d.sphere.Space) : ((i % (size d.marks + 2) : ℕ) : ℝ) +
      x.1 (equatorAt left right d (i + 1)) ∈ Set.Icc (0 : ℝ) (size d.marks + 2 : ℕ) := by
    have h₁ : ((i % (size d.marks + 2) : ℕ) : ℝ) + 1 ≤ (size d.marks + 2 : ℕ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt i (by omega))
    have h₂ : x.1 (equatorAt left right d (i + 1)) ≤ 1 := x.2.2.2.2 ▸
      Finset.single_le_sum (fun v _ => x.2.1 v) (subset_vertexFinset (hf i) (by simp))
    exact ⟨add_nonneg (Nat.cast_nonneg _) (x.2.1 _), by linarith⟩
  have hzero {i : ℕ} {x : d.sphere.Space}
      (hx : d.sphere.support x.1 = {equatorAt left right d i}) :
      x = E (i % (size d.marks + 2) : ℕ) := by
    have h₁ : x.1 (equatorAt left right d (i + 1)) = 0 :=
      eq_zero_of_support_subset x hx.subset (by simpa using (hne i).symm)
    have h₂ := hpt i x (hx.subset.trans (by simp))
    rwa [h₁, add_zero] at h₂
  refine ⟨c, fun x => (hc₂ x).trans ⟨fun H u w huw hs => ?_, fun H t ht => ?_⟩, fun x hx => ?_,
    fun x q hx => ?_, fun u w huw x y hx hy hxy a b ha hb => ?_⟩
  · obtain ⟨i, rfl, rfl⟩ := isEquatorEdge_iff_exists.1 huw
    have hx := hpt i x hs
    have ht := hle i x
    rcases ht.2.eq_or_lt with h₁ | h₁
    · exact H 0 ⟨le_rfl, hn⟩ (hE₀.trans ((congrArg E h₁.symm).trans hx.symm))
    · exact H _ ⟨ht.1, h₁⟩ hx.symm
  · rintro rfl
    refine H _ _ (isEquatorEdge_iff_exists.2 ⟨⌊t⌋₊, rfl, rfl⟩) fun u hu => ?_
    have h₁ := hedge ⌊t⌋₊ ((Nat.floor_lt ht.1).2 ht.2) (t - ⌊t⌋₊) ⟨sub_nonneg.2 (Nat.floor_le ht.1),
      by linarith [Nat.lt_floor_add_one t]⟩
    rw [add_sub_cancel] at h₁
    by_contra hu'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
    refine (ne_zero_iff_mem_support _ _).2 hu ?_
    rw [h₁]
    simp [hu'.1, hu'.2]
  · rw [hzero (i := 0) hx, Nat.zero_mod, Nat.cast_zero]
    exact hc₀
  · obtain ⟨i, h₁, h₂, hq, hp⟩ := exists_equatorAt_eq (left := left) (right := right) q
    rw [hzero (hx.trans (congrArg _ hq.symm)), Nat.mod_eq_of_lt (by omega), hi i h₁ h₂, hp]
    simp
  · obtain ⟨i, rfl, rfl⟩ := isEquatorEdge_iff_exists.1 huw
    have hx := hpt i x hx
    have hy := hpt i y hy
    have hx' := hle i x
    have hy' := hle i y
    have h₁ : ((i % (size d.marks + 2) : ℕ) : ℝ) + x.1 (equatorAt left right d (i + 1)) ≠ 0 :=
      fun e => by
        rw [e] at hx
        exact OnePoint.infty_ne_coe _ (hc₀.symm.trans ((congrArg c hx.symm).trans ha))
    have h₂ : ((i % (size d.marks + 2) : ℕ) : ℝ) + y.1 (equatorAt left right d (i + 1)) ≠
        (size d.marks + 2 : ℕ) := fun e => by
      rw [e, ← hE₀] at hy
      exact OnePoint.infty_ne_coe _ (hc₀.symm.trans ((congrArg c hy.symm).trans hb))
    have hxy' := add_lt_add_right hxy ((i % (size d.marks + 2) : ℕ) : ℝ)
    have hx'' := lt_of_le_of_ne hx'.1 h₁.symm
    have hy'' := lt_of_le_of_ne hy'.2 h₂
    have h₃ := hc₁ _ ⟨hx'', hxy'.trans hy''⟩
    have h₄ := hc₁ _ ⟨hx''.trans hxy', hy''⟩
    rw [← hx, ha] at h₃
    rw [← hy, hb] at h₄
    rw [OnePoint.coe_injective h₃, OnePoint.coe_injective h₄, Complex.ofReal_re, Complex.ofReal_re]
    exact strictMonoOn_linePlace (strictMono_equatorPlace _) ⟨hx'', hxy'.trans hy''⟩
      ⟨hx''.trans hxy', hy''⟩ hxy'

/-- **Charts of decorated spheres.**  A decorated sphere with punctures has a chart in which the
equator is the real line with infinity, with the punctures at `0, 1, …`, along which one moves from
the left to the right. -/
theorem exists_isEquatorChart (h : IsEquator d left right back) (hN : 0 < size d.marks) :
    ∃ c, IsEquatorChart h c ∧ ∀ u w, IsEquatorEdge left right d u w → ∀ x y : d.sphere.Space,
      d.sphere.support x.1 ⊆ {u, w} → d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w →
        ∀ a b : ℂ, c x = a → c y = b → a.re < b.re := by
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := h.exists_lineChart hN
  have hS := (isDefectSphere_sphere h.toEquatorialSphere).1
  have h₀ : ∃ up, ∀ t (x : d.sphere.Space),
      IsTri d.sphere 1 (equatorAt left right d 0) (equatorAt left right d (0 + 1)) t →
        d.sphere.support x.1 =
          {equatorAt left right d 0, equatorAt left right d (0 + 1), t} →
            c x ∈ halfPlane up := by
    by_cases H : ∀ t (x : d.sphere.Space),
      IsTri d.sphere 1 (equatorAt left right d 0) (equatorAt left right d (0 + 1)) t →
        d.sphere.support x.1 =
          {equatorAt left right d 0, equatorAt left right d (0 + 1), t} →
            c x ∈ halfPlane true
    · exact ⟨true, H⟩
    · push Not at H
      obtain ⟨t, x, ht, hx, hx'⟩ := H
      refine ⟨false, fun t' y ht' hy => ?_⟩
      obtain rfl := ht.unique hS ht'
      have hoff (z : d.sphere.Space) (hz : d.sphere.support x.1 ⊆ d.sphere.support z.1) :
          ∃ w : ℂ, c z = w ∧ w.im ≠ 0 := by
        refine (hc₁ z).2 fun u w _ hs => ?_
        have h₁ := Finset.card_le_card (hz.trans hs)
        have h₂ := List.toFinset_card_of_nodup ht.1
        have h₃ := Finset.card_le_two (a := u) (b := w)
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, ← hx, List.length_cons,
          List.length_nil] at h₂
        omega
      refine (mem_halfPlane_iff_of_support_subset c.continuous (hx.trans hy.symm).subset hoff
        _).1 ?_
      obtain ⟨z, hz, hz'⟩ := hoff x subset_rfl
      exact ⟨z, hz, lt_of_le_of_ne (not_lt.1 fun h => hx' ⟨z, hz, h⟩) hz'⟩
  obtain ⟨up, h₀⟩ := h₀
  have hall : ∀ i t (x : d.sphere.Space),
      IsTri d.sphere 1 (equatorAt left right d i) (equatorAt left right d (i + 1)) t →
        d.sphere.support x.1 =
          {equatorAt left right d i, equatorAt left right d (i + 1), t} →
            c x ∈ halfPlane up := by
    intro i
    induction i with
    | zero => exact h₀
    | succ i ih => exact h.mem_halfPlane_succ hN c.continuous (fun x => (hc₁ x).2) ih
  have hall {u w : ℕ} (huw : IsEquatorEdge left right d u w) {t : ℕ} {x : d.sphere.Space}
      (ht : IsTri d.sphere 1 u w t) (hx : d.sphere.support x.1 = {u, w, t}) :
      c x ∈ halfPlane up := by
    obtain ⟨i, rfl, rfl⟩ := isEquatorEdge_iff_exists.1 huw
    exact hall i t x ht hx
  cases up
  · have hconj (x : d.sphere.Space) (z : ℂ) :
        c.trans Complex.conjCLE.toHomeomorph.onePointCongr x = z ↔ c x = (starRingEnd ℂ z : ℂ) := by
      change Complex.conjCLE.toHomeomorph.onePointCongr (c x) = z ↔ _
      induction c x using OnePoint.rec with
      | infty => exact iff_of_false (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _)
      | coe w =>
        change ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) = z ↔ _
        rw [OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, starRingEnd_apply, star_eq_iff_star_eq,
          eq_comm, starRingEnd_apply]
    refine ⟨c.trans Complex.conjCLE.toHomeomorph.onePointCongr, ⟨fun x => ?_, fun x hx => ?_,
      fun x q hx => ?_, fun x u w t huw ht hx => ?_⟩, fun u w huw x y hx hy hxy a b ha hb => ?_⟩
    · refine Iff.trans ?_ (hc₁ x)
      simp only [hconj]
      exact ⟨fun ⟨z, hz, hz'⟩ => ⟨_, hz, by simpa using hz'⟩,
        fun ⟨z, hz, hz'⟩ => ⟨starRingEnd ℂ z, by simpa using hz, by simpa using hz'⟩⟩
    · exact congrArg Complex.conjCLE.toHomeomorph.onePointCongr (hc₂ x hx)
    · rw [hconj, hc₃ x q hx, Complex.conj_natCast]
    · obtain ⟨z, hz, hz'⟩ := hall huw ht hx
      exact ⟨starRingEnd ℂ z, (hconj _ _).2 (by simpa using hz), by simpa using hz'⟩
    · simpa using hc₄ u w huw x y hx hy hxy _ _ ((hconj _ _).1 ha) ((hconj _ _).1 hb)
  · exact ⟨c, ⟨hc₁, hc₂, hc₃, fun x u w t huw ht hx => hall huw ht hx⟩, hc₄⟩

end DefectTQFT.RTDefect
