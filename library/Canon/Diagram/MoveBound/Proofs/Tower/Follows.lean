/-
Families of closed curves that follow one another, and break points for piecewise linear maps.
-/
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite

/-!
# Curves that follow one another

A family of closed curves follows another under a map when, componentwise, it is the map along
the other family after an increasing reparametrisation of degree one. This is the relation of
`LowDimensionalTopology.Tower.IsImage` without the restriction to polygons with equally many vertices in
every component. The image of a polygon under a piecewise linear map is followed by a polygon
once enough parameters are taken as break points.

## Main definitions

* `LowDimensionalTopology.Tower.Follows`, `LowDimensionalTopology.Tower.SimpleFamily`.

## Main results

* `LowDimensionalTopology.Tower.Follows.reverse`, `LowDimensionalTopology.Tower.Follows.simpleFamily`.
* `LowDimensionalTopology.Tower.isEmbedded_iff_simpleFamily`.
* `LowDimensionalTopology.Tower.exists_follows_of_breaks`, `LowDimensionalTopology.Tower.exists_enumeration`,
  `LowDimensionalTopology.Tower.exists_breaks`.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k : ℕ} {E F G : Type*}

/-- The curves of a family pass through no point twice in one period. -/
def SimpleFamily (c : Fin k → ℝ → E) (per : Fin k → ℝ) : Prop :=
  ∀ i j s t, c i s = c j t → i = j ∧ ∃ z : ℤ, t = s + z * per i

/-- The family `c'` runs along the image of the family `c` under `f`, component by component,
with an increasing reparametrisation of degree one. -/
def Follows (f : E → F) (c : Fin k → ℝ → E) (per : Fin k → ℝ) (c' : Fin k → ℝ → F)
    (per' : Fin k → ℝ) : Prop :=
  ∀ i, ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, φ (t + per' i) = φ t + per i) ∧
    ∀ t, c' i t = f (c i (φ t))

theorem Follows.refl (c : Fin k → ℝ → E) (per : Fin k → ℝ) : Follows id c per c per :=
  fun _ => ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩

theorem Follows.trans {f : E → F} {g : F → G} {c : Fin k → ℝ → E} {per : Fin k → ℝ}
    {c' : Fin k → ℝ → F} {per' : Fin k → ℝ} {c'' : Fin k → ℝ → G} {per'' : Fin k → ℝ}
    (h : Follows f c per c' per') (h' : Follows g c' per' c'' per'') :
    Follows (g ∘ f) c per c'' per'' := fun i => by
  obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := h i
  obtain ⟨ψ, hψc, hψm, hψp, hψ⟩ := h' i
  exact ⟨φ ∘ ψ, hφc.comp hψc, hφm.comp hψm, fun t => by
    simp [Function.comp_apply, hψp, hφp], fun t => by simp [hψ, hφ]⟩

private theorem apply_add_intCast_mul {φ : ℝ → ℝ} {a b : ℝ} (h : ∀ t, φ (t + a) = φ t + b)
    (z : ℤ) (t : ℝ) : φ (t + z * a) = φ t + z * b := by
  induction z using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih => push_cast at ih ⊢; rw [add_one_mul, ← add_assoc, h, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    rw [show t + (-(n : ℝ) - 1) * a = t - a + -(n : ℝ) * a by ring, ih]
    have := h (t - a)
    rw [sub_add_cancel] at this
    linarith

/-- Following is symmetric along a map with a left inverse. -/
theorem Follows.reverse {f : E → F} {g : F → E} (hg : ∀ x, g (f x) = x) {c : Fin k → ℝ → E}
    {per : Fin k → ℝ} {c' : Fin k → ℝ → F} {per' : Fin k → ℝ} (hper : ∀ i, 0 < per i)
    (h : Follows f c per c' per') : Follows g c' per' c per := fun i => by
  obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := h i
  have hsurj : Function.Surjective φ := by
    intro y
    refine intermediate_value_univ ((⌊(y - φ 0) / per i⌋ : ℝ) * per' i)
      ((⌈(y - φ 0) / per i⌉ : ℝ) * per' i) hφc ⟨?_, ?_⟩
    all_goals rw [← zero_add (_ * per' i), apply_add_intCast_mul hφp]
    · have := (le_div_iff₀ (hper i)).1 (Int.floor_le ((y - φ 0) / per i))
      linarith
    · have := (div_le_iff₀ (hper i)).1 (Int.le_ceil ((y - φ 0) / per i))
      linarith
  let e := StrictMono.orderIsoOfSurjective φ hφm hsurj
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun t => ?_, fun t => ?_⟩
  · apply hφm.injective
    rw [hφp]
    show e (e.symm _) = e (e.symm t) + _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · rw [hφ]
    show c i t = g (f (c i (e (e.symm t))))
    rw [e.apply_symm_apply, hg]

/-- A family that follows a simple one along an injective map is simple. -/
theorem Follows.simpleFamily {f : E → F} (hf : Function.Injective f) {c : Fin k → ℝ → E}
    {per : Fin k → ℝ} {c' : Fin k → ℝ → F} {per' : Fin k → ℝ} (h : Follows f c per c' per')
    (hc : SimpleFamily c per) : SimpleFamily c' per' := by
  intro i j s t hst
  obtain ⟨φ, -, hφm, hφp, hφ⟩ := h i
  obtain ⟨ψ, -, -, -, hψ⟩ := h j
  obtain ⟨rfl, -⟩ := hc i j (φ s) (ψ t) (hf ((hφ s).symm.trans (hst.trans (hψ t))))
  obtain ⟨-, z, hz⟩ := hc i i (φ s) (φ t) (hf ((hφ s).symm.trans (hst.trans (hφ t))))
  exact ⟨rfl, z, hφm.injective (by rw [apply_add_intCast_mul hφp, hz])⟩

section Polygon

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- A configuration is embedded when the curves of its polygons form a simple family. -/
theorem isEmbedded_iff_simpleFamily [NeZero m] (v : Fin k × ZMod m → E) :
    IsEmbedded (cyclicNext (Fin k) m) v ↔ SimpleFamily (polyCurve v) fun _ => (m : ℝ) := by
  constructor
  · intro h i j s t hst
    rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint] at hst
    obtain ⟨hab, hf⟩ := h _ _ _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hst
    obtain ⟨rfl, hz⟩ := Prod.mk.inj hab
    obtain ⟨z, hz'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 hz
    refine ⟨rfl, z, ?_⟩
    have hz'' : (⌊t⌋ : ℝ) - ⌊s⌋ = m * z := by exact_mod_cast hz'
    rw [← Int.floor_add_fract s, ← Int.floor_add_fract t, hf]
    linarith
  · intro h a b s hs t ht hst
    rw [← polyCurve_val_add v a ⟨hs.1, hs.2.le⟩, ← polyCurve_val_add v b ⟨ht.1, ht.2.le⟩] at hst
    obtain ⟨hab, z, hz⟩ := h _ _ _ _ hst
    exact (samePoint_val_add_iff a b hs ht).1 ⟨hab, z, hz⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The piecewise linear function through increasing values is increasing, and a piecewise
linear path through points of a curve follows the curve where the map is affine in between. -/
theorem exists_follows_of_breaks [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (c : ℝ → E) {P : ℝ} {M : ℕ} (T : ℤ → ℝ) (hT : StrictMono T)
    (hTp : ∀ j, T (j + M) = T j + P) (W : ℤ → F)
    (hW : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      f (c (T j + s * (T (j + 1) - T j))) = W j + s • (W (j + 1) - W j)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, φ (t + (M : ℝ)) = φ t + P) ∧
      ∀ t, polyPath W t = f (c (φ t)) := by
  refine ⟨polyPath T, continuous_polyPath T, fun x y hxy => ?_, fun t => ?_, fun t => ?_⟩
  · have hd : ∀ j, 0 < T (j + 1) - T j := fun j => sub_pos.2 (hT (lt_add_one j))
    simp only [polyPath, smul_eq_mul]
    rcases (Int.floor_mono hxy.le).eq_or_lt with he | hlt
    · rw [he]
      have : Int.fract x < Int.fract y := by
        have := Int.floor_add_fract x
        have := Int.floor_add_fract y
        rw [he] at *
        linarith
      nlinarith [hd ⌊y⌋]
    · have h1 : T (⌊x⌋ + 1) ≤ T ⌊y⌋ := hT.monotone (by omega)
      nlinarith [hd ⌊x⌋, hd ⌊y⌋, Int.fract_lt_one x, Int.fract_nonneg y]
  · have hcast : t + (M : ℝ) = t + ((M : ℤ) : ℝ) := by norm_cast
    simp only [hcast, polyPath, Int.floor_add_intCast, Int.fract_add_intCast, smul_eq_mul]
    rw [hTp, show ⌊t⌋ + (M : ℤ) + 1 = ⌊t⌋ + 1 + M by ring, hTp]
    ring
  · simp only [polyPath, smul_eq_mul]
    exact (hW ⌊t⌋ (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).symm

/-- A finite set of numbers in `[0, P)` and its translates by `P` are numbered in increasing
order by the integers. -/
theorem exists_enumeration {P : ℝ} (S : Finset ℝ) (hS : ↑S ⊆ Ico 0 P) (hne : S.Nonempty) :
    ∃ T : ℤ → ℝ, StrictMono T ∧ (∀ j, T (j + S.card) = T j + P) ∧
      (∀ j, ∃ e ∈ S, ∃ z : ℤ, T j = e + z * P) ∧ ∀ e ∈ S, ∀ z : ℤ, ∃ j, T j = e + z * P := by
  set M := S.card with hM
  have hMpos : 0 < (M : ℤ) := by exact_mod_cast hne.card_pos
  let r : ℤ → Fin M := fun j =>
    ⟨(j % M).toNat, by
      have := Int.emod_lt_of_pos j hMpos; have := Int.emod_nonneg j hMpos.ne'; omega⟩
  let e := S.orderEmbOfFin hM.symm
  have hmem : ∀ x, e x ∈ Ico (0 : ℝ) P := fun x => hS (Finset.orderEmbOfFin_mem S hM.symm x)
  refine ⟨fun j => e (r j) + (j / M : ℤ) * P, ?_, fun j => ?_,
    fun j => ⟨_, Finset.orderEmbOfFin_mem S hM.symm _, _, rfl⟩, fun x hx z => ?_⟩
  · refine strictMono_int_of_lt_succ fun j => ?_
    have h0 := Int.emod_nonneg j hMpos.ne'
    have h1 := Int.emod_lt_of_pos j hMpos
    have hj := Int.emod_add_mul_ediv j (M : ℤ)
    rcases lt_or_ge (j % M + 1) (M : ℤ) with hlt | hge
    · have hq : (j + 1) / (M : ℤ) = j / M := by
        rw [← hj, show j % ↑M + ↑M * (j / ↑M) + 1 = (j % ↑M + 1) + ↑M * (j / ↑M) by ring,
          Int.add_mul_ediv_left _ _ hMpos.ne', Int.ediv_eq_zero_of_lt (by omega) hlt, zero_add, hj]
      have hr : (j + 1) % (M : ℤ) = j % M + 1 := by
        have := Int.emod_add_mul_ediv (j + 1) (M : ℤ); rw [hq] at this; linarith
      simp only [hq, add_lt_add_iff_right, OrderEmbedding.lt_iff_lt, Fin.lt_def, r, hr]
      omega
    · have hq : (j + 1) / (M : ℤ) = j / M + 1 := by
        rw [← hj, show j % ↑M + ↑M * (j / ↑M) + 1 = 0 + ↑M * (j / ↑M + 1) by linarith,
          Int.add_mul_ediv_left _ _ hMpos.ne', Int.zero_ediv, zero_add, hj]
      simp only [hq]
      push_cast
      linarith [(hmem (r j)).2, (hmem (r (j + 1))).1]
  · have hq : (j + M) / (M : ℤ) = j / M + 1 := by
      rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hMpos.ne']
    have hr : r (j + M) = r j := by simp [r]
    simp only [hq, hr]
    push_cast
    ring
  · obtain ⟨i, rfl⟩ : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    have hi : ((i : ℕ) : ℤ) < M := by exact_mod_cast i.isLt
    refine ⟨z * M + i, ?_⟩
    have hq : (z * M + (i : ℕ) : ℤ) / M = z := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hMpos.ne',
        Int.ediv_eq_zero_of_lt (by positivity) hi, zero_add]
    have hr : r (z * M + (i : ℕ)) = i := by
      ext
      simp [r, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi]
    simp only [hq, hr]

/-- Given finitely many affine functions whose sign regions cut the map `h` into affine pieces,
there are, for every closed polygon, few parameters between which `h` is affine along it. The
set contains prescribed parameters, any number of points is allowed, and inside an edge other
than the last it has only prescribed points where no function changes sign. -/
theorem exists_breaks [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → F)
    (s : Finset (E →ᵃ[ℝ] ℝ))
    (hh : ∀ p q : E, (∀ g ∈ s, 0 ≤ g p ∧ 0 ≤ g q ∨ g p ≤ 0 ∧ g q ≤ 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, h (p + t • (q - p)) = h p + t • (h q - h p))
    {n M : ℕ} (hn : 0 < n) (Q : ℤ → E) (hQ : ∀ j, Q (j + n) = Q j) (X : Finset ℝ)
    (hX : ↑X ⊆ Ico (0 : ℝ) n) (hM : n * (s.card + 1) + X.card ≤ M) :
    ∃ S : Finset ℝ, S.card = M ∧ ↑S ⊆ Ico (0 : ℝ) n ∧ X ⊆ S ∧
      (∀ j : ℕ, j < n → (j : ℝ) ∈ S) ∧
      (∀ e ∈ S, ∀ j : ℕ, j + 1 < n → (j : ℝ) < e → e < j + 1 →
        e ∈ X ∨ ∃ g ∈ s, g (Q j) * g (Q (j + 1)) < 0) ∧
      ∀ a b, a < b → (∀ e ∈ S, ∀ z : ℤ, e + z * n ∉ Ioo a b) → ∀ t ∈ Icc (0 : ℝ) 1,
        h (polyPath Q (a + t * (b - a))) =
          h (polyPath Q a) + t • (h (polyPath Q b) - h (polyPath Q a)) := by
  classical
  let zero : ℕ → (E →ᵃ[ℝ] ℝ) → ℝ := fun j g => j + g (Q j) / (g (Q j) - g (Q (j + 1)))
  let zeros : ℕ → Finset ℝ := fun j =>
    (s.filter fun g => g (Q j) * g (Q (j + 1)) < 0).image (zero j)
  let B : Finset ℝ := ((Finset.range n).biUnion fun j => insert (j : ℝ) (zeros j)) ∪ X
  have hzero : ∀ (j : ℕ) g, g (Q j) * g (Q (j + 1)) < 0 →
      (j : ℝ) < zero j g ∧ zero j g < (j : ℝ) + 1 := by
    intro j g hneg
    rcases mul_neg_iff.1 hneg with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · simp only [zero]
      constructor
      · linarith [div_pos hp (show 0 < g (Q j) - g (Q (j + 1)) by linarith)]
      · linarith [(div_lt_one (show 0 < g (Q j) - g (Q (j + 1)) by linarith)).2
          (show g (Q j) < g (Q j) - g (Q (j + 1)) by linarith)]
    · simp only [zero]
      constructor
      · linarith [div_pos_of_neg_of_neg hp (show g (Q j) - g (Q (j + 1)) < 0 by linarith)]
      · linarith [(div_lt_one_of_neg (show g (Q j) - g (Q (j + 1)) < 0 by linarith)).2
          (show g (Q j) - g (Q (j + 1)) < g (Q j) by linarith)]
  have hB : ↑B ⊆ Ico (0 : ℝ) n := by
    intro e he
    simp only [B, zeros, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at he
    rcases he with ⟨j, hj, rfl | ⟨g, ⟨-, hneg⟩, rfl⟩⟩ | he
    · exact ⟨j.cast_nonneg, by exact_mod_cast hj⟩
    · have := hzero j g hneg
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      exact ⟨by linarith [(j : ℕ).cast_nonneg (α := ℝ)], by linarith⟩
    · exact hX he
  have hcard : B.card ≤ M := by
    refine le_trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) hM
    refine (Finset.card_biUnion_le_card_mul _ _ (s.card + 1) fun j _ => ?_).trans
      (by rw [Finset.card_range])
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)
  obtain ⟨Z, hZ, hZcard⟩ := ((Ioo_infinite (show (n : ℝ) - 1 < n by linarith)).sdiff
    B.finite_toSet).exists_subset_card_eq (M - B.card)
  have hdisj : Disjoint B Z := Finset.disjoint_left.2 fun e he he' => (hZ he').2 he
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨B ∪ Z, by rw [Finset.card_union_of_disjoint hdisj, hZcard]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact hB he
    · exact ⟨by linarith [(hZ he).1.1], (hZ he).1.2⟩
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_insert_self _ _⟩))
  · intro e he j hj hje hej
    rcases Finset.mem_union.1 he with he | he
    · simp only [B, zeros, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at he
      rcases he with ⟨i, hi, rfl | ⟨g, ⟨hg, hneg⟩, rfl⟩⟩ | he
      · exfalso
        have h1 : j < i := by exact_mod_cast hje
        have h2 : i < j + 1 := by exact_mod_cast hej
        omega
      · have := hzero i g hneg
        have h1 : (j : ℝ) < (i + 1 : ℕ) := by push_cast; linarith
        have h2 : (i : ℝ) < (j + 1 : ℕ) := by push_cast; linarith
        have h1' : j < i + 1 := by exact_mod_cast h1
        have h2' : i < j + 1 := by exact_mod_cast h2
        obtain rfl : i = j := by omega
        exact .inr ⟨g, hg, hneg⟩
      · exact .inl he
    · have h1 : ((j + 1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hj
      push_cast at h1
      linarith [(hZ he).1.1]
  · intro a b hab hfree t ht
    have hb1 : b ≤ ⌊a⌋ + 1 := by
      by_contra hlt
      obtain ⟨z, j, hjn, hz⟩ : ∃ (z : ℤ) (j : ℕ), j < n ∧ ⌊a⌋ + 1 = j + z * n := by
        have h0 := Int.emod_nonneg (⌊a⌋ + 1) (show (n : ℤ) ≠ 0 by omega)
        have h1 := Int.emod_lt_of_pos (⌊a⌋ + 1) (show 0 < (n : ℤ) by omega)
        refine ⟨(⌊a⌋ + 1) / n, ((⌊a⌋ + 1) % n).toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg h0, mul_comm, Int.emod_add_mul_ediv]
      have hz' : ((⌊a⌋ : ℝ) + 1) = j + z * n := by exact_mod_cast hz
      exact hfree j (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨j, Finset.mem_range.2 hjn, Finset.mem_insert_self _ _⟩))) z
        ⟨by rw [← hz']; exact Int.lt_floor_add_one a, by rw [← hz']; linarith⟩
    have ha1 := Int.floor_le a
    have hpath : ∀ u ∈ Icc (0 : ℝ) 1, polyPath Q (a + u * (b - a)) =
        polyPath Q a + u • (polyPath Q b - polyPath Q a) := fun u hu => by
      rw [polyPath_of_mem Q ha1 (by linarith), polyPath_of_mem Q (k := ⌊a⌋) (x := b)
        (by linarith) hb1,
        polyPath_of_mem Q (k := ⌊a⌋) (x := a + u * (b - a)) (by nlinarith [hu.1])
          (by nlinarith [hu.2])]
      module
    rw [hpath t ht]
    refine hh _ _ (fun g hg => ?_) t ht
    obtain ⟨z, j, hjn, hz⟩ : ∃ (z : ℤ) (j : ℕ), j < n ∧ ⌊a⌋ = j + z * n := by
      have h0 := Int.emod_nonneg ⌊a⌋ (show (n : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos ⌊a⌋ (show 0 < (n : ℤ) by omega)
      refine ⟨⌊a⌋ / n, (⌊a⌋ % n).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h0, mul_comm, Int.emod_add_mul_ediv]
    have hperQ : ∀ i : ℤ, Q (i + z * n) = Q i := fun i =>
      Function.Periodic.int_mul (f := Q) hQ z i
    have hval : ∀ x : ℝ, (⌊a⌋ : ℝ) ≤ x → x ≤ ⌊a⌋ + 1 →
        g (polyPath Q x) = g (Q j) + (x - ⌊a⌋) * (g (Q (j + 1)) - g (Q j)) := fun x hx hx' => by
      rw [polyPath_of_mem Q hx hx', hz, hperQ,
        show (j : ℤ) + z * n + 1 = (j + 1) + z * n by ring, hperQ, add_comm (Q j), ← vadd_eq_add,
        AffineMap.map_vadd, map_smul, ← vsub_eq_sub (Q (j + 1)), AffineMap.linearMap_vsub]
      simp [vsub_eq_sub, add_comm]
    by_contra hcon
    simp only [not_or, not_and_or, not_le] at hcon
    rw [hval a ha1 (by linarith), hval b (by linarith) hb1] at hcon
    set p := g (Q j)
    set q := g (Q (j + 1)) - g (Q j) with hq
    have hq0 : q ≠ 0 := fun h0 => by
      rw [h0] at hcon
      rcases hcon with ⟨h1 | h1, h2 | h2⟩ <;> nlinarith
    have hzval : zero j g + z * n = ⌊a⌋ + -p / q := by
      have hz' : (⌊a⌋ : ℝ) = j + z * n := by exact_mod_cast hz
      simp only [zero]
      rw [hz', show g (Q j) - g (Q (j + 1)) = -q by rw [hq]; ring, div_neg, neg_div]
      ring
    have hroot : p + (-p / q) * q = 0 := by rw [div_mul_cancel₀ _ hq0]; ring
    have hmid : a < ⌊a⌋ + -p / q ∧ ⌊a⌋ + -p / q < b := by
      rcases lt_or_gt_of_ne hq0 with hq' | hq' <;> rcases hcon with ⟨h1 | h1, h2 | h2⟩ <;>
        constructor <;> nlinarith
    have hneg : g (Q j) * g (Q (j + 1)) < 0 := by
      have hu1 : 0 < -p / q := by linarith [hmid.1]
      have hu2 : -p / q < 1 := by linarith [hmid.2]
      have hq2 : 0 < q * q := mul_self_pos.2 hq0
      rw [show g (Q (j + 1)) = p + q by rw [hq]; ring]
      rw [show p * (p + q) = -((-p / q) * (1 - -p / q) * (q * q)) by field_simp; ring,
        neg_lt_zero]
      exact mul_pos (mul_pos hu1 (sub_pos.2 hu2)) hq2
    refine hfree _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_range.2 hjn, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hg, hneg⟩))⟩))) z ?_
    rw [hzval]
    exact hmid

end Polygon

end LowDimensionalTopology.Tower
