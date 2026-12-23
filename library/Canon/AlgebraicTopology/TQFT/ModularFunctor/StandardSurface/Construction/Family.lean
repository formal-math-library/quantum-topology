import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Planar
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# The chart of the triangulated sphere with holes

The triangulation `Kn n` and the plane model `Raw.modelSurface n` are cut into corresponding
pieces: `n` polar collars and two discs, which are the closed stars of the hubs on one side and
the halves of the core on the other. A point of the disjoint union of these pieces thus gives a
point of the surface and a point of the plane. Both maps are surjective, and two parameters have
the same image in the surface exactly when they have the same image in the plane
(`Family.Pieces.surf_eq_iff`); as the parameter space is compact, this yields the chart
(`chartEx`).

The identifications happen only along rims. The rim of a hub is a cycle of `4 n` edges, four for
every hole `j`: two of them (the port) lie on the inner edge of the collar of `j`, the other two
join the collars of `j` and of the next hole through the vertex `vS j` and are common to the two
hubs.
-/

noncomputable section

open Set Topology ExtendedSurface ModularFunctor
open scoped Real ComplexConjugate Classical

namespace StandardSurfaceConstruction

open Raw

/-- A map to a compact space and a map to a Hausdorff space out of one compact space, with the
same fibres and both surjective, differ by a homeomorphism. -/
private theorem exists_homeomorph_of_fibres {X A B : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] {f : X → A} {g : X → B}
    (hf : Continuous f) (hg : Continuous g) (f_surj : Function.Surjective f)
    (g_surj : Function.Surjective g) (fibres : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : A ≃ₜ B, ∀ x, e (f x) = g x := by
  let F : A → B := g ∘ Function.surjInv f_surj
  have hF : ∀ x, F (f x) = g x := fun x =>
    (fibres _ _).1 (Function.surjInv_eq f_surj (f x))
  have F_cont : Continuous F := by
    rw [(hf.isClosedMap.isQuotientMap hf f_surj).continuous_iff]
    exact hg.congr fun x => (hF x).symm
  have F_bij : Function.Bijective F := by
    constructor
    · intro a a' h
      obtain ⟨x, rfl⟩ := f_surj a
      obtain ⟨y, rfl⟩ := f_surj a'
      rw [hF, hF] at h
      exact (fibres x y).2 h
    · intro b
      obtain ⟨x, rfl⟩ := g_surj b
      exact ⟨f x, hF x⟩
  have : CompactSpace A := f_surj.compactSpace hf
  exact ⟨F_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F F_bij), hF⟩

namespace Family

variable {n : ℕ}

/-! ### Rims and cells of the triangulation -/

/-- The sign of the imaginary parts on a side of the real axis. -/
def side : Bool → ℝ
  | true => 1
  | false => -1

theorem side_cases : ∀ b, side b = 1 ∨ side b = -1
  | true => Or.inl rfl
  | false => Or.inr rfl

/-- The vertex coned off in the upper (`true`) or lower (`false`) half of the core. -/
def hub (b : Bool) : Vx n :=
  Sum.inr (Sum.inr (Sum.inr b))

/-- The vertices around a hub, four for each hole. -/
def rim (b : Bool) (i : Fin n × Fin 4) : Vx n :=
  ![vI i.1 3, vI i.1 (bif b then 0 else 2), vI i.1 1, vS i.1] i.2

/-- The cyclic order of the rim. -/
def after (i : Fin n × Fin 4) : Fin n × Fin 4 :=
  ![(i.1, 1), (i.1, 2), (i.1, 3), (finRotate n i.1, 0)] i.2

/-- The vertices of a square of a collar. -/
def square (j : Fin n) (m : Fin 4) : Set (Vx n) :=
  {vB j m, vB j (m + 1), vI j m, vI j (m + 1)}

/-- The vertices of a triangle around a hub. -/
def sector (b : Bool) (i : Fin n × Fin 4) : Set (Vx n) :=
  {hub b, rim b i, rim b (after i)}

theorem rim_ne_hub (b b' : Bool) (i : Fin n × Fin 4) : rim b i ≠ hub b' := by
  obtain ⟨j, r⟩ := i
  fin_cases r <;> simp [rim, hub, vI, vS]

theorem rim_injective (b : Bool) : Function.Injective (rim (n := n) b) := by
  rintro ⟨j, r⟩ ⟨k, r'⟩ h
  cases b <;> fin_cases r <;> fin_cases r' <;> simp [rim, vI, vS] at h ⊢ <;> assumption

theorem after_ne (i : Fin n × Fin 4) : after i ≠ i := by
  obtain ⟨j, r⟩ := i
  fin_cases r <;> simp [after, Prod.ext_iff]

theorem rim_after_ne (b : Bool) (i : Fin n × Fin 4) : rim b i ≠ rim b (after i) :=
  fun h => after_ne i (rim_injective b h).symm

/-- Each generating triangle lies in a square of a collar or around a hub. -/
theorem gen_cell {a b c : Vx n} (h : Gen n a b c) :
    (∃ j m, a ∈ square j m ∧ b ∈ square j m ∧ c ∈ square j m) ∨
      ∃ e i, a ∈ sector e i ∧ b ∈ sector e i ∧ c ∈ sector e i := by
  cases h with
  | c1 j m | c2 j m | c3 j m | c4 j m => exact Or.inl ⟨j, m, by simp [square]⟩
  | f1 j => exact Or.inr ⟨true, (j, 0), by simp [sector, rim, after, hub, vF]⟩
  | f2 j => exact Or.inr ⟨true, (j, 1), by simp [sector, rim, after, hub, vF]⟩
  | k1 j => exact Or.inr ⟨false, (j, 1), by simp [sector, rim, after, hub, vK]⟩
  | k2 j => exact Or.inr ⟨false, (j, 0), by simp [sector, rim, after, hub, vK]⟩
  | s1 j => exact Or.inr ⟨false, (j, 2), by simp [sector, rim, after, hub, vK]⟩
  | s2 j => exact Or.inr ⟨true, (j, 2), by simp [sector, rim, after, hub, vF]⟩
  | s3 j => exact Or.inr ⟨true, (j, 3), by simp [sector, rim, after, hub, vF]⟩
  | s4 j => exact Or.inr ⟨false, (j, 3), by simp [sector, rim, after, hub, vK]⟩

/-- Each triangle lies in one cell. -/
theorem pos_cell {f : Fin 3 → Vx n} (h : (Kn n).pos f) :
    (∃ j m, range f ⊆ square j m) ∨ ∃ e i, range f ⊆ sector e i := by
  have key : ∀ s : Set (Vx n), f 0 ∈ s → f 1 ∈ s → f 2 ∈ s → range f ⊆ s := by
    rintro s h₀ h₁ h₂ _ ⟨k, rfl⟩
    fin_cases k <;> assumption
  rcases h with h | h | h <;>
    rcases gen_cell h with ⟨j, m, x, y, z⟩ | ⟨e, i, x, y, z⟩
  all_goals first
    | exact Or.inl ⟨j, m, key _ (by assumption) (by assumption) (by assumption)⟩
    | exact Or.inr ⟨e, i, key _ (by assumption) (by assumption) (by assumption)⟩

/-- Consecutive vertices of a rim span a triangle with their hub. -/
theorem sector_pos (b : Bool) (i : Fin n × Fin 4) :
    (Kn n).pos ![hub b, rim b i, rim b (after i)] ∨
      (Kn n).pos ![hub b, rim b (after i), rim b i] := by
  obtain ⟨j, r⟩ := i
  cases b <;> fin_cases r
  · exact Or.inr (Or.inr (Or.inl (Gen.k2 j)))
  · exact Or.inr (Or.inr (Or.inl (Gen.k1 j)))
  · exact Or.inr (Or.inr (Or.inr (Gen.s1 j)))
  · exact Or.inr (Or.inr (Or.inl (Gen.s4 j)))
  · exact Or.inl (Or.inr (Or.inl (Gen.f1 j)))
  · exact Or.inl (Or.inr (Or.inl (Gen.f2 j)))
  · exact Or.inl (Or.inr (Or.inl (Gen.s2 j)))
  · exact Or.inl (Or.inr (Or.inr (Gen.s3 j)))

/-- The link of a hub is its rim. -/
theorem link_hub (good : (Kn n).Good) (b : Bool) (a c : Vx n) :
    ((Kn n).pos ![hub b, a, c] ∨ (Kn n).pos ![hub b, c, a]) ↔
      ∃ i, (a = rim b i ∧ c = rim b (after i)) ∨ (c = rim b i ∧ a = rim b (after i)) := by
  constructor
  · intro h
    obtain ⟨f, hf, h₀, h₁, h₂⟩ :
        ∃ f, (Kn n).pos f ∧ hub b ∈ range f ∧ a ∈ range f ∧ c ∈ range f := by
      rcases h with h | h
      · exact ⟨_, h, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
      · exact ⟨_, h, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩
    have ne : a ≠ hub b ∧ c ≠ hub b ∧ a ≠ c := by
      rcases h with h | h <;> have := good.inj _ h
      · exact ⟨this.ne (show (1 : Fin 3) ≠ 0 by decide), this.ne (show (2 : Fin 3) ≠ 0 by decide),
          this.ne (show (1 : Fin 3) ≠ 2 by decide)⟩
      · exact ⟨this.ne (show (2 : Fin 3) ≠ 0 by decide), this.ne (show (1 : Fin 3) ≠ 0 by decide),
          this.ne (show (2 : Fin 3) ≠ 1 by decide)⟩
    rcases pos_cell hf with ⟨j, m, hs⟩ | ⟨e, i, hs⟩
    · simpa [square, hub, vB, vI] using hs h₀
    · have he : e = b := by
        rcases hs h₀ with h | h | h
        · simpa [hub, eq_comm] using h
        · exact absurd h.symm (rim_ne_hub e b i)
        · exact absurd h.symm (rim_ne_hub e b _)
      subst he
      refine ⟨i, ?_⟩
      rcases hs h₁ with h | h | h <;> rcases hs h₂ with h' | h' | h' <;> simp_all
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact sector_pos b i
    · exact (sector_pos b i).symm

/-- No triangle reaches across an arc on the real axis. -/
theorem not_across {f : Fin 3 → Vx n} (h : (Kn n).pos f) (j k : Fin n)
    (hj : vI j 1 ∈ range f) : vI k 3 ∉ range f := by
  intro hk
  rcases pos_cell h with ⟨l, m, hs⟩ | ⟨e, ⟨l, r⟩, hs⟩
  · have h₁ := hs hj
    have h₃ := hs hk
    fin_cases m <;> simp [square, vI, vB] at h₁ h₃
  · have h₁ := hs hj
    have h₃ := hs hk
    cases e <;> fin_cases r <;> simp [sector, rim, after, hub, vI, vS] at h₁ h₃

/-! ### Weights -/

/-- Weights on the two ends of an edge. -/
def edgeWeight (p q : Vx n) (u : ℝ) : Vx n → ℝ :=
  Pi.single p (1 - u) + Pi.single q u

/-- Weights on the four corners of a square. -/
def squareWeight (j : Fin n) (m : Fin 4) (a b c d : ℝ) : Vx n → ℝ :=
  Pi.single (vB j m) a + Pi.single (vB j (m + 1)) b + Pi.single (vI j m) c +
    Pi.single (vI j (m + 1)) d

theorem sum_single_smul {E : Type} [AddCommGroup E] [Module ℝ E] (p : Vx n) (x : ℝ)
    (g : Vx n → E) : ∑ v, (Pi.single p x : Vx n → ℝ) v • g v = x • g p := by
  rw [Finset.sum_eq_single p (fun v _ hv => by simp [hv]) (by simp), Pi.single_eq_same]

theorem single_nonneg (p : Vx n) {x : ℝ} (hx : 0 ≤ x) (v : Vx n) :
    0 ≤ (Pi.single p x : Vx n → ℝ) v := by
  rw [Pi.single_apply]; split_ifs <;> first | exact hx | exact le_rfl

theorem edgeWeight_isPt {Y : ExtendedSurface} (R : Rz (Kn n) Y) {x : Y.carrier} (p q : Vx n)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) =
      (1 - u) • R.vtx p + u • R.vtx q) : R.IsPt x (edgeWeight p q u) := by
  refine ⟨fun v => add_nonneg (single_nonneg p (sub_nonneg.2 hu.2) v) (single_nonneg q hu.1 v),
    ?_, ?_⟩
  · simp [edgeWeight, Finset.sum_add_distrib]
  · simpa [edgeWeight, add_smul, Finset.sum_add_distrib, sum_single_smul] using hx

theorem squareWeight_isPt {Y : ExtendedSurface} (R : Rz (Kn n) Y) {j : Fin n} {m : Fin 4}
    {a b c d : ℝ} {x : Y.carrier} (h : InSq R j m a b c d x) :
    R.IsPt x (squareWeight j m a b c d) := by
  obtain ⟨ha, hb, hc, hd, hsum, hx⟩ := h
  refine ⟨fun v => ?_, ?_, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (single_nonneg _ ha v) (single_nonneg _ hb v))
      (single_nonneg _ hc v)) (single_nonneg _ hd v)
  · simpa [squareWeight, Finset.sum_add_distrib] using hsum
  · simpa [squareWeight, add_smul, Finset.sum_add_distrib, sum_single_smul] using hx

/-- The weights of a point of a collar determine its hole and its polar coordinates. -/
theorem squareWeight_coords {j k : Fin n} {m m' : Fin 4} {a b c d a' b' c' d' : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (pd : 0 ≤ d) (pa' : 0 ≤ a') (pb' : 0 ≤ b')
    (pc' : 0 ≤ c') (pd' : 0 ≤ d') (hs : a + b + c + d = 1) (hs' : a' + b' + c' + d' = 1)
    (h : squareWeight j m a b c d = squareWeight k m' a' b' c' d') :
    j = k ∧ c + d = c' + d' ∧
      ∃ q : ℤ, ((m : ℕ) : ℝ) + (b + d) = (m' : ℕ) + (b' + d') + 4 * q := by
  have B₀ := congrFun h (vB j 0); have B₁ := congrFun h (vB j 1)
  have B₂ := congrFun h (vB j 2); have B₃ := congrFun h (vB j 3)
  have I₀ := congrFun h (vI j 0); have I₁ := congrFun h (vI j 1)
  have I₂ := congrFun h (vI j 2); have I₃ := congrFun h (vI j 3)
  by_cases hjk : j = k
  · subst hjk
    refine ⟨rfl, ?_⟩
    fin_cases m <;> fin_cases m' <;>
      simp [squareWeight, vB, vI] at B₀ B₁ B₂ B₃ I₀ I₁ I₂ I₃ <;>
      refine ⟨by linarith, ?_⟩ <;>
      first
      | exact ⟨0, by norm_num; linarith⟩
      | exact ⟨1, by norm_num; linarith⟩
      | exact ⟨-1, by norm_num; linarith⟩
  · exfalso
    fin_cases m <;> simp [squareWeight, vB, vI, hjk] at B₀ B₁ B₂ B₃ I₀ I₁ I₂ I₃ <;>
      linarith

/-- Turning by a multiple of four quarters changes nothing in polar coordinates. -/
theorem pol_period (j : Fin n) (θ s : ℝ) (q : ℤ) : Pol n j (θ + 4 * q) s = Pol n j θ s := by
  have turn : ∀ x y : ℝ, y = x + q * (2 * π) → Circle.exp y = Circle.exp x := by
    rintro x _ rfl
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  unfold Pol
  split_ifs
  · rw [turn (π / 2 * (θ + s)) _ (by ring)]
  · rw [turn (π / 2 * (θ - s)) _ (by ring)]

theorem exists_reduced (θ : ℝ) : ∃ θ' ∈ Icc (0 : ℝ) 4, ∃ q : ℤ, θ = θ' + 4 * q :=
  ⟨θ - 4 * ⌊θ / 4⌋, ⟨by linarith [Int.floor_le (θ / 4)],
    by linarith [Int.lt_floor_add_one (θ / 4)]⟩, ⌊θ / 4⌋, by ring⟩

/-- The point of the unit circle at distance `v` into the `j`-th group of four rim edges. -/
def onCircle (j : Fin n) (v : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * π * (4 * (j : ℕ) + v) / (4 * n)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The point of the unit circle at the fraction `u` of a rim edge. -/
def onEdge (i : Fin n × Fin 4) (u : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  onCircle i.1 ((i.2 : ℕ) + u)

theorem onCircle_four (j : Fin n) : onCircle j 4 = onCircle (finRotate n j) 0 := by
  apply Subtype.ext
  cases n with
  | zero => exact j.elim0
  | succ k =>
    change (Circle.exp _ : ℂ) = Circle.exp _
    congr 1
    rw [coe_finRotate]
    split_ifs with h
    · subst h
      rw [Fin.val_last, show 2 * π * (4 * (k : ℕ) + 4) / (4 * (k + 1 : ℕ)) = 2 * π by
        push_cast; field_simp]
      simp
      rfl
    · congr 1
      push_cast
      ring

/-- Positions of rim edges among the `4 n` of them follow the cyclic order. -/
theorem position_after [NeZero (n * 4)] (i : Fin n × Fin 4) :
    (finProdFinEquiv i : Fin (n * 4)) + 1 = finProdFinEquiv (after i) := by
  obtain ⟨j, r⟩ := i
  have hj := j.2
  have one : ((1 : Fin (n * 4)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt]; omega
  have rot : (finRotate n j : ℕ) = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
    cases n with
    | zero => exact j.elim0
    | succ k =>
      rw [coe_finRotate]
      simp only [Fin.ext_iff, Fin.val_last]
      split_ifs <;> omega
  apply Fin.ext
  rw [Fin.val_add, one]
  by_cases hlast : (j : ℕ) + 1 = n
  · rw [if_pos hlast] at rot
    fin_cases r <;> simp [after, finProdFinEquiv, rot, -finRotate_apply]
    any_goals (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have full : 3 + 4 * (j : ℕ) + 1 = n * 4 := by omega
    rw [full, Nat.mod_self]
  · rw [if_neg hlast] at rot
    fin_cases r <;> simp [after, finProdFinEquiv, rot, -finRotate_apply] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-! ### The pieces and their gluing -/

/-- A realisation of `Kn n` with parametrisations of its collars and hub stars, and
parametrisations of the two halves of the core of the plane model that agree with them. -/
structure Pieces (n : ℕ) where
  n_pos : 0 < n
  Y : ExtendedSurface
  R : Rz (Kn n) Y
  collar : Fin n → ℝ → ℝ → Y.carrier
  collar_continuousOn : ∀ j,
    ContinuousOn (fun q : ℝ × ℝ => collar j q.1 q.2) (univ ×ˢ Icc (0 : ℝ) 1)
  collar_square : ∀ j m a b c d x, InSq R j m a b c d x →
    x = collar j ((m : ℕ) + b + d) (c + d)
  collar_period : ∀ j θ s, collar j (θ + 4) s = collar j θ s
  collar_mem : ∀ j (m : Fin 4) (u s : ℝ), u ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
    ∃ a b c d, InSq R j m a b c d (collar j ((m : ℕ) + u) s) ∧ b + d = u ∧ c + d = s
  cell : ∀ b : Bool, Metric.closedBall (0 : ℂ) 1 ≃ₜ halfCore n (side b)
  cell_port : ∀ b j v, v ∈ Icc (0 : ℝ) 2 →
    (cell b (onCircle j v) : ℂ) = Pol n j (3 + side b * v) 1
  cell_axis : ∀ b j v, v ∈ Icc (0 : ℝ) 2 → (cell b (onCircle j (2 + v)) : ℂ) =
    ((1 - v / 2 : ℝ) : ℂ) * Pol n j 1 1 + ((v / 2 : ℝ) : ℂ) * Pol n (finRotate n j) 3 1
  star : Bool → C(Metric.closedBall (0 : ℂ) 1, Y.carrier)
  star_injective : ∀ b, Function.Injective (star b)
  mem_range_star : ∀ b x w, R.IsPt x w →
    (x ∈ range (star b) ↔ ∃ i, ∀ y, y ∉ sector b i → w y = 0)
  star_onEdge : ∀ b i u, u ∈ Icc (0 : ℝ) 1 →
    R.IsPt (star b (onEdge i u)) (edgeWeight (rim b i) (rim b (after i)) u)

/-- The parameter space: a square for each collar and a disc for each hub. -/
abbrev Param (n : ℕ) : Type :=
  (Fin n × ↥(Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1)) ⊕ (Bool × Metric.closedBall (0 : ℂ) 1)

namespace Pieces

variable (D : Pieces n)

/-- The point of the surface with a given parameter. -/
def surf : Param n → D.Y.carrier :=
  Sum.elim (fun p => D.collar p.1 p.2.1.1 p.2.1.2) fun p => D.star p.1 p.2

/-- The point of the plane with a given parameter. -/
def plane : Param n → ℂ :=
  Sum.elim (fun p => Pol n p.1 p.2.1.1 p.2.1.2) fun p => D.cell p.1 p.2

theorem continuous_surf : Continuous D.surf := by
  refine Continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => ?_)
    (continuous_prod_of_discrete_left.2 fun b => (D.star b).continuous)
  exact (D.collar_continuousOn j).comp_continuous continuous_subtype_val
    fun q => ⟨trivial, q.2.2⟩

theorem continuous_plane : Continuous D.plane := by
  refine Continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => ?_)
    (continuous_prod_of_discrete_left.2 fun b =>
      continuous_subtype_val.comp (D.cell b).continuous)
  simp only [Pol]
  split_ifs <;> fun_prop

theorem collar_int (j : Fin n) (θ s : ℝ) (q : ℤ) :
    D.collar j (θ + 4 * q) s = D.collar j θ s := by
  have up : ∀ (k : ℕ) (t : ℝ), D.collar j (t + 4 * k) s = D.collar j t s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro t
      rw [show t + 4 * ((k + 1 : ℕ) : ℝ) = t + 4 * k + 4 by push_cast; ring, D.collar_period, ih]
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · simpa using up k θ
  · have h := up k (θ + 4 * ((-(k : ℤ) : ℤ) : ℝ))
    rw [show θ + 4 * ((-(k : ℤ) : ℤ) : ℝ) + 4 * (k : ℕ) = θ by push_cast; ring] at h
    exact h.symm

theorem collar_weights (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (m : Fin 4) (a b c d : ℝ) (q : ℤ), InSq D.R j m a b c d (D.collar j θ s) ∧
      c + d = s ∧ θ = (m : ℕ) + (b + d) + 4 * q := by
  obtain ⟨θ', hθ', q, rfl⟩ := exists_reduced θ
  obtain ⟨m, u, hu, rfl⟩ : ∃ (m : Fin 4) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ θ' = (m : ℕ) + u := by
    obtain ⟨h₀, h₄⟩ := hθ'
    by_cases h₁ : θ' ≤ 1
    · exact ⟨0, θ', ⟨h₀, h₁⟩, by simp⟩
    by_cases h₂ : θ' ≤ 2
    · exact ⟨1, θ' - 1, ⟨by linarith, by linarith⟩, by simp⟩
    by_cases h₃ : θ' ≤ 3
    · exact ⟨2, θ' - 2, ⟨by linarith, by linarith⟩, by simp⟩
    · exact ⟨3, θ' - 3, ⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨a, b, c, d, hsq, hbd, hcd⟩ := D.collar_mem j m u s hu hs
  rw [collar_int]
  exact ⟨m, a, b, c, d, q, hsq, hcd, by rw [hbd]⟩

theorem star_eq_of_edge (facts : RealFacts) (good : (Kn n).Good) (b : Bool) (i : Fin n × Fin 4)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : D.Y.carrier} {p q : Vx n} (hp : rim b i = p)
    (hq : rim b (after i) = q) (hx : D.R.IsPt x (edgeWeight p q u)) :
    D.star b (onEdge i u) = x := by
  subst hp hq
  exact (facts _ _ _ _ D.R good).2.2.1 _ _ _ (D.star_onEdge b i u hu) hx

/-- On a port, a hub star meets its collar as the half of the core meets the polar collar. -/
theorem star_port (facts : RealFacts) (good : (Kn n).Good) (b : Bool) (j : Fin n) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 2) :
    D.star b (onCircle j v) = D.collar j (3 + side b * v) 1 := by
  have inner : ∀ (m : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      D.R.IsPt (D.collar j ((m : ℕ) + t) 1) (edgeWeight (vI j m) (vI j (m + 1)) t) := by
    intro m t ht
    obtain ⟨a, b, c, d, hsq, hbd, hcd⟩ := D.collar_mem j m t 1 ht ⟨zero_le_one, le_rfl⟩
    obtain ⟨ha, hb, -, -, hsum, hx⟩ := hsq
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    obtain rfl : d = t := by linarith
    obtain rfl : c = 1 - d := by linarith
    exact edgeWeight_isPt D.R _ _ ht (by simpa using hx)
  have flip : ∀ (p q : Vx n) (t : ℝ), edgeWeight p q t = edgeWeight q p (1 - t) := by
    intro p q t
    simp [edgeWeight, add_comm]
  rcases le_total v 1 with hv₁ | hv₁
  · have hu : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv₁⟩
    rw [show onCircle j v = onEdge (j, 0) v by simp [onEdge]]
    cases b
    · refine star_eq_of_edge D facts good _ _ hu (p := vI j 3) (q := vI j 2) rfl rfl ?_
      rw [flip, show 3 + side false * v = (((2 : Fin 4) : ℕ) : ℝ) + (1 - v) by simp [side]; ring]
      exact inner 2 _ ⟨by linarith, by linarith [hv.1]⟩
    · refine star_eq_of_edge D facts good _ _ hu (p := vI j 3) (q := vI j 0) rfl rfl ?_
      rw [show 3 + side true * v = (((3 : Fin 4) : ℕ) : ℝ) + v by simp [side]]
      exact inner 3 v hu
  · have hu : v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hv.2]⟩
    rw [show onCircle j v = onEdge (j, 1) (v - 1) by simp [onEdge]]
    cases b
    · refine star_eq_of_edge D facts good _ _ hu (p := vI j 2) (q := vI j 1) rfl rfl ?_
      rw [flip, show 3 + side false * v = (((1 : Fin 4) : ℕ) : ℝ) + (1 - (v - 1)) by
        simp [side]; ring]
      exact inner 1 _ ⟨by linarith [hv.2], by linarith⟩
    · refine star_eq_of_edge D facts good _ _ hu (p := vI j 0) (q := vI j 1) rfl rfl ?_
      rw [show 3 + side true * v = (((0 : Fin 4) : ℕ) : ℝ) + (v - 1) + 4 by simp [side]; ring,
        D.collar_period]
      exact inner 0 _ hu

/-- The two hub stars agree on the arcs along the real axis. -/
theorem star_axis (facts : RealFacts) (good : (Kn n).Good) (b b' : Bool) (j : Fin n) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 2) :
    D.star b (onCircle j (2 + v)) = D.star b' (onCircle j (2 + v)) := by
  rcases le_total v 1 with hv₁ | hv₁
  · rw [show onCircle j (2 + v) = onEdge (j, 2) v by simp [onEdge]]
    exact star_eq_of_edge D facts good b _ ⟨hv.1, hv₁⟩ rfl rfl (D.star_onEdge b' _ v ⟨hv.1, hv₁⟩)
  · have hu : v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hv.2]⟩
    rw [show onCircle j (2 + v) = onEdge (j, 3) (v - 1) by simp [onEdge]; ring_nf]
    exact star_eq_of_edge D facts good b _ hu rfl rfl (D.star_onEdge b' _ _ hu)

/-- A point of a hub star at which the hub has no weight is on the rim. -/
theorem exists_onEdge (facts : RealFacts) (good : (Kn n).Good) (b : Bool)
    {ω : Metric.closedBall (0 : ℂ) 1} {w : Vx n → ℝ} (hw : D.R.IsPt (D.star b ω) w)
    (h₀ : w (hub b) = 0) :
    ∃ i u, u ∈ Icc (0 : ℝ) 1 ∧ ω = onEdge i u ∧ w = edgeWeight (rim b i) (rim b (after i)) u := by
  obtain ⟨i, hi⟩ := (D.mem_range_star b _ w hw).1 ⟨ω, rfl⟩
  let p := rim b i
  let q := rim b (after i)
  have hne : p ≠ q := rim_after_ne b i
  have zero : ∀ y, y ≠ p → y ≠ q → w y = 0 := by
    intro y hp hq
    by_cases hy : y = hub b
    · rw [hy, h₀]
    · exact hi y (by simp [sector, hy, p, q, hp, hq])
  have total : w p + w q = 1 := by
    rw [← hw.2.1, ← Finset.sum_pair hne]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact zero y hy.1 hy.2
  have hu : w q ∈ Icc (0 : ℝ) 1 := ⟨hw.1 q, by linarith [hw.1 p]⟩
  have hweight : w = edgeWeight p q (w q) := by
    funext y
    by_cases hp : y = p
    · subst hp
      simp [edgeWeight, hne]
      linarith
    by_cases hq : y = q
    · subst hq
      simp [edgeWeight, hne]
    · simp [edgeWeight, hp, hq, zero y hp hq]
  refine ⟨i, w q, hu, D.star_injective b ?_, hweight⟩
  exact (star_eq_of_edge D facts good b i hu rfl rfl (hweight ▸ hw)).symm

/-- Two collar parameters give the same point of the surface exactly when they give the same
point of the plane. -/
theorem collar_eq_iff (facts : RealFacts) (good : (Kn n).Good) (cover : ModelCover) {j k : Fin n}
    {θ s θ' s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    D.collar j θ s = D.collar k θ' s' ↔ Pol n j θ s = Pol n k θ' s' := by
  constructor
  · intro h
    obtain ⟨m, a, b, c, d, q, hsq, rfl, rfl⟩ := D.collar_weights j θ s hs
    obtain ⟨m', a', b', c', d', q', hsq', rfl, rfl⟩ := D.collar_weights k θ' s' hs'
    rw [h] at hsq
    have hw := (facts _ _ _ _ D.R good).2.2.2.1 _ _ _ (squareWeight_isPt D.R hsq)
      (squareWeight_isPt D.R hsq')
    obtain ⟨pa, pb, pc, pd, hsum, -⟩ := hsq
    obtain ⟨pa', pb', pc', pd', hsum', -⟩ := hsq'
    obtain ⟨rfl, hr, r, hangle⟩ :=
      squareWeight_coords pa pb pc pd pa' pb' pc' pd' hsum hsum' hw
    rw [pol_period, pol_period, hangle, hr, pol_period]
  · intro h
    obtain ⟨rfl, rfl, q, rfl⟩ := (cover n D.n_pos).2.1 j k θ s θ' s' hs hs' h
    exact (D.collar_int j θ s q).symm

/-- Collars and hub stars meet as polar collars and halves of the core do. -/
theorem collar_star_eq_iff (facts : RealFacts) (good : (Kn n).Good) (cover : ModelCover)
    (ports : PortFacts) (j : Fin n) (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (b : Bool)
    (ω : Metric.closedBall (0 : ℂ) 1) :
    D.collar j θ s = D.star b ω ↔ Pol n j θ s = D.cell b ω := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have atPort : ∀ (k : Fin n) (v : ℝ), v ∈ Icc (0 : ℝ) 2 →
      (D.collar j θ s = D.star b (onCircle k v) ↔
        Pol n j θ s = D.cell b (onCircle k v)) := by
    intro k v hv
    rw [star_port D facts good b k hv, D.cell_port b k v hv]
    exact collar_eq_iff D facts good cover hs one
  constructor
  · intro h
    obtain ⟨m, a, b', c, d, q, hsq, -, -⟩ := D.collar_weights j θ s hs
    have hw := squareWeight_isPt D.R hsq
    rw [h] at hw
    obtain ⟨⟨k, r⟩, u, hu, rfl, hweight⟩ :=
      exists_onEdge D facts good b hw (by simp [squareWeight, hub, vB, vI])
    have noS : edgeWeight (rim b (k, r)) (rim b (after (k, r))) u (vS k) = 0 := by
      rw [← hweight]
      simp [squareWeight, vS, vB, vI]
    obtain ⟨l, v, hv, e⟩ : ∃ l v, v ∈ Icc (0 : ℝ) 2 ∧ onEdge (k, r) u = onCircle l v := by
      fin_cases r
      · exact ⟨k, u, ⟨hu.1, by linarith [hu.2]⟩, by simp [onEdge]⟩
      · exact ⟨k, 1 + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [onEdge]⟩
      · obtain rfl : u = 0 := by simpa [edgeWeight, rim, after, vI, vS] using noS
        exact ⟨k, 2, ⟨by norm_num, le_rfl⟩, by simp [onEdge]⟩
      · obtain rfl : u = 1 := by
          have := noS
          simp [edgeWeight, rim, after, vI, vS, -finRotate_apply] at this
          linarith
        refine ⟨finRotate n k, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [← onCircle_four]
        norm_num [onEdge]
    rw [e] at h ⊢
    exact (atPort l v hv).1 h
  · intro h
    have core : Pol n j θ s ∈ halfCore n (side b) := h ▸ (D.cell b ω).2
    obtain rfl : s = 1 := (cover n D.n_pos).2.2.1 j θ s _ hs (side_cases b) core
    obtain ⟨v, hv, q, hq⟩ := ((ports n D.n_pos).1 j θ _ (side_cases b)).1 core
    have hω : ω = onCircle j v := (D.cell b).injective <| Subtype.ext <| by
      rw [← h, D.cell_port b j v hv, hq, pol_period]
    rw [hω] at h ⊢
    exact (atPort j v hv).2 h

/-- The two hub stars meet as the two halves of the core do. -/
theorem star_eq_iff (facts : RealFacts) (good : (Kn n).Good) (cover : ModelCover)
    (ports : PortFacts) (b b' : Bool) (ω ω' : Metric.closedBall (0 : ℂ) 1) :
    D.star b ω = D.star b' ω' ↔ (D.cell b ω : ℂ) = D.cell b' ω' := by
  rcases eq_or_ne b b' with rfl | hne
  · rw [(D.star_injective b).eq_iff, Subtype.coe_inj, (D.cell b).injective.eq_iff]
  constructor
  · intro h
    obtain ⟨w, -, hw, -, -⟩ := (facts _ _ _ _ D.R good).1 (D.star b ω)
    obtain ⟨i, hi⟩ := (D.mem_range_star b' _ w hw).1 ⟨ω', h.symm⟩
    have h₀ : w (hub b) = 0 := hi _ <| by
      simp only [sector, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by simpa [hub] using hne, (rim_ne_hub b' b i).symm, (rim_ne_hub b' b _).symm⟩
    obtain ⟨⟨k, r⟩, u, hu, rfl, -⟩ := exists_onEdge D facts good b hw h₀
    by_cases hr : (r : ℕ) < 2
    · have low : ((r : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hr
      have hv : ((r : ℕ) : ℝ) + u ∈ Icc (0 : ℝ) 2 :=
        ⟨add_nonneg (Nat.cast_nonneg _) hu.1, by linarith [hu.2]⟩
      rw [onEdge, star_port D facts good b k hv] at h
      rw [onEdge, D.cell_port b k _ hv]
      exact (collar_star_eq_iff D facts good cover ports k _ ⟨zero_le_one, le_rfl⟩ b' ω').1 h
    · obtain ⟨v, hv, e⟩ : ∃ v ∈ Icc (0 : ℝ) 2, onEdge (k, r) u = onCircle k (2 + v) := by
        have low : (2 : ℝ) ≤ (r : ℕ) := by exact_mod_cast not_lt.1 hr
        have high : ((r : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ r.2
        exact ⟨((r : ℕ) : ℝ) + u - 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [onEdge]⟩
      rw [e] at h ⊢
      rw [star_axis D facts good b b' k hv] at h
      rw [← D.star_injective b' h, D.cell_axis b k v hv, D.cell_axis b' k v hv]
  · intro h
    obtain ⟨j, t, ht, hz⟩ : ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (D.cell b ω : ℂ) =
        ((1 - t : ℝ) : ℂ) * Pol n j 1 1 + (t : ℂ) * Pol n (finRotate n j) 3 1 := by
      have both : ∀ c, (D.cell b ω : ℂ) ∈ halfCore n (side c) := by
        intro c
        rcases eq_or_ne c b with rfl | hc
        · exact (D.cell c ω).2
        · obtain rfl : c = b' := by
            revert hne hc
            cases b <;> cases b' <;> cases c <;> simp
          exact h ▸ (D.cell c ω').2
      exact (ports n D.n_pos).2.1 _ (both true) (both false)
    have hv : 2 * t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have place : ∀ c x, (D.cell c x : ℂ) = D.cell b ω → x = onCircle j (2 + 2 * t) :=
      fun c x hx => (D.cell c).injective <| Subtype.ext <| by
        rw [hx, hz, D.cell_axis c j _ hv, show 2 * t / 2 = t by ring]
    rw [place b ω rfl, place b' ω' h.symm]
    exact star_axis D facts good b b' j hv

/-- The surface and the plane model identify the same parameters. -/
theorem surf_eq_iff (facts : RealFacts) (good : (Kn n).Good) (cover : ModelCover)
    (ports : PortFacts) : ∀ p p', D.surf p = D.surf p' ↔ D.plane p = D.plane p' := by
  rintro (⟨j, q⟩ | ⟨b, ω⟩) (⟨j', q'⟩ | ⟨b', ω'⟩)
  · exact collar_eq_iff D facts good cover q.2.2 q'.2.2
  · exact collar_star_eq_iff D facts good cover ports j _ q.2.2 b' ω'
  · exact eq_comm.trans
      ((collar_star_eq_iff D facts good cover ports j' _ q'.2.2 b ω).trans eq_comm)
  · exact star_eq_iff D facts good cover ports b b' ω ω'

theorem range_plane (cover : ModelCover) : range D.plane = modelSurface n := by
  ext z
  rw [(cover n D.n_pos).1]
  constructor
  · rintro ⟨⟨j, q⟩ | ⟨b, ω⟩, rfl⟩
    · exact Or.inr (Or.inr ⟨j, _, _, q.2.2, rfl⟩)
    · cases b
      · exact Or.inr (Or.inl (D.cell false ω).2)
      · exact Or.inl (D.cell true ω).2
  · rintro (h | h | ⟨j, θ, s, hs, rfl⟩)
    · exact ⟨.inr (true, (D.cell true).symm ⟨z, h⟩),
        congrArg Subtype.val ((D.cell true).apply_symm_apply ⟨z, h⟩)⟩
    · exact ⟨.inr (false, (D.cell false).symm ⟨z, h⟩),
        congrArg Subtype.val ((D.cell false).apply_symm_apply ⟨z, h⟩)⟩
    · obtain ⟨θ', hθ', q, rfl⟩ := exists_reduced θ
      exact ⟨.inl (j, ⟨(θ', s), hθ', hs⟩), (pol_period j θ' s q).symm⟩

theorem surjective_surf (facts : RealFacts) (good : (Kn n).Good) :
    Function.Surjective D.surf := by
  intro x
  obtain ⟨w, f, hw, hf, hsupp⟩ := (facts _ _ _ _ D.R good).1 x
  rcases pos_cell hf with ⟨j, m, hs⟩ | ⟨e, i, hs⟩
  · let a := w (vB j m)
    let b := w (vB j (m + 1))
    let c := w (vI j m)
    let d := w (vI j (m + 1))
    have hweight : w = squareWeight j m a b c d := by
      funext y
      by_cases hy : y ∈ square j m
      · rcases hy with rfl | rfl | rfl | rfl <;>
          fin_cases m <;> simp [squareWeight, a, b, c, d, vB, vI]
      · rw [hsupp y fun h => hy (hs h)]
        simp only [square, mem_insert_iff, mem_singleton_iff, not_or] at hy
        simp [squareWeight, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    obtain ⟨ha, hb, hc, hd⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d :=
      ⟨hw.1 _, hw.1 _, hw.1 _, hw.1 _⟩
    have hsum := hw.2.1
    have hx := hw.2.2
    rw [hweight] at hsum hx
    simp [squareWeight, Finset.sum_add_distrib, add_smul] at hsum hx
    have high : ((m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ m.2
    have hθ : ((m : ℕ) : ℝ) + b + d ∈ Icc (0 : ℝ) 4 := ⟨by positivity, by linarith⟩
    refine ⟨.inl (j, ⟨((m : ℕ) + b + d, c + d), hθ, by linarith, by linarith⟩), ?_⟩
    exact (D.collar_square j m a b c d x ⟨ha, hb, hc, hd, hsum, hx⟩).symm
  · obtain ⟨ω, rfl⟩ := (D.mem_range_star e x w hw).2
      ⟨i, fun y hy => hsupp y fun h => hy (hs h)⟩
    exact ⟨.inr (e, ω), rfl⟩

theorem exists_chart (facts : RealFacts) (good : (Kn n).Good) (cover : ModelCover)
    (ports : PortFacts) (laws : IsoLaws) :
    ∃ e : D.Y.carrier ≃ₜ modelSurface n, ∀ p, (e (D.surf p) : ℂ) = D.plane p := by
  have : CompactSpace ↥(Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : T2Space D.Y.carrier := (laws.2.2.2 D.Y).2
  let g : Param n → modelSurface n := fun p =>
    ⟨D.plane p, range_plane D cover ▸ mem_range_self p⟩
  have g_surj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := (range_plane D cover).symm ▸ hz
    exact ⟨p, rfl⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres D.continuous_surf
    (D.continuous_plane.subtype_mk _ : Continuous g) (surjective_surf D facts good) g_surj
    fun p p' => (surf_eq_iff D facts good cover ports p p').trans
      (Subtype.ext_iff (a1 := g p) (a2 := g p')).symm
  exact ⟨e, fun p => congrArg Subtype.val (he p)⟩

/-- A map that sends parameters of the surface to those of the plane is polar on the collars. -/
theorem chart_collar {e : D.Y.carrier → ℂ} (he : ∀ p, e (D.surf p) = D.plane p) (j : Fin n)
    (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : e (D.collar j θ s) = Pol n j θ s := by
  obtain ⟨θ', hθ', q, rfl⟩ := exists_reduced θ
  rw [collar_int, pol_period]
  exact he (.inl (j, ⟨(θ', s), hθ', hs⟩))

theorem pol_boundary (j : Fin n) (t : stdPLCircle) :
    Pol n j (4 * ang t / 3) 0 = modelParam n j (circ t) :=
  have angle : π / 2 * (4 * ang t / 3) = 2 * π * ang t / 3 := by ring
  by simp only [Pol, modelParam, circ, zero_mul, sub_zero, add_zero, Complex.ofReal_one, one_mul,
    angle]

theorem chart_param {e : D.Y.carrier → ℂ} (he : ∀ p, e (D.surf p) = D.plane p) (laws : CircLaws)
    (j : Fin n) (t : stdPLCircle) :
    e (D.Y.param (D.R.idx j) t) = modelParam n j (circ t) := by
  obtain ⟨h₀, h₃⟩ := laws.2.1 t
  let α := 4 * ang t / 3
  have hα₀ : 0 ≤ α := by positivity
  have hα₄ : α < (4 : ℕ) := by push_cast; simp only [α]; linarith
  let m : Fin 4 := ⟨⌊α⌋₊, (Nat.floor_lt hα₀).2 hα₄⟩
  have lo : ((m : ℕ) : ℝ) ≤ α := Nat.floor_le hα₀
  have hi : α ≤ (m : ℕ) + 1 := (Nat.lt_floor_add_one α).le
  have hsq : InSq D.R j m ((m : ℕ) + 1 - α) (α - (m : ℕ)) 0 0 (D.Y.param (D.R.idx j) t) :=
    ⟨sub_nonneg.2 hi, sub_nonneg.2 lo, le_rfl, le_rfl, by ring,
      by simpa [α, Kn] using D.R.param j t m lo hi⟩
  rw [D.collar_square _ _ _ _ _ _ _ hsq, add_zero, add_zero, add_sub_cancel,
    chart_collar D he j α ⟨le_rfl, zero_le_one⟩, pol_boundary]

theorem chart_axis (facts : RealFacts) (good : (Kn n).Good) {e : D.Y.carrier → ℂ}
    (he : ∀ p, e (D.surf p) = D.plane p) (j : Fin n) {a b c : ℝ} (x : D.Y.carrier)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hx : (D.Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin D.Y.pl.N)) = a • D.R.vtx (vI j 1) +
      b • D.R.vtx (vS j) + c • D.R.vtx (vI (finRotate n j) 3)) :
    e x = ((a + b / 2 : ℝ) : ℂ) * Pol n j 1 1 +
      (↑(c + b / 2) : ℂ) * Pol n (finRotate n j) 3 1 := by
  have onArc : ∀ v, v ∈ Icc (0 : ℝ) 2 → x = D.star true (onCircle j (2 + v)) →
      e x = ((1 - v / 2 : ℝ) : ℂ) * Pol n j 1 1 +
        ((v / 2 : ℝ) : ℂ) * Pol n (finRotate n j) 3 1 := fun v hv h =>
    h ▸ (he (.inr (true, onCircle j (2 + v)))).trans (D.cell_axis true j v hv)
  obtain rfl | rfl : a = 0 ∨ c = 0 := by
    by_contra hac
    rw [not_or] at hac
    obtain ⟨w, f, hw, hf, hsupp⟩ := (facts _ _ _ _ D.R good).1 x
    let W : Vx n → ℝ :=
      Pi.single (vI j 1) a + Pi.single (vS j) b + Pi.single (vI (finRotate n j) 3) c
    have hW : D.R.IsPt x W := by
      refine ⟨fun v => add_nonneg (add_nonneg (single_nonneg _ ha v) (single_nonneg _ hb v))
        (single_nonneg _ hc v), ?_, ?_⟩
      · simpa [W, Finset.sum_add_distrib] using hsum
      · simpa [W, add_smul, Finset.sum_add_distrib, sum_single_smul] using hx
    obtain rfl : w = W := (facts _ _ _ _ D.R good).2.2.2.1 x _ _ hw hW
    refine not_across hf j (finRotate n j) ?_ ?_
    · by_contra h
      exact hac.1 (by simpa [W, vI, vS] using hsupp _ h)
    · by_contra h
      exact hac.2 (by simpa [W, vI, vS, -finRotate_apply] using hsupp _ h)
  · have hu : c ∈ Icc (0 : ℝ) 1 := ⟨hc, by linarith⟩
    obtain rfl : b = 1 - c := by linarith
    rw [onArc (1 + c) ⟨by linarith, by linarith [hu.2]⟩]
    · congr 3 <;> ring
    · rw [show onCircle j (2 + (1 + c)) = onEdge (j, 3) c by simp [onEdge]; ring_nf]
      exact (star_eq_of_edge D facts good true (j, 3) hu rfl rfl
        (edgeWeight_isPt D.R _ _ hu (by simpa [rim, after] using hx))).symm
  · have hu : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    obtain rfl : a = 1 - b := by linarith
    rw [onArc b ⟨hb, by linarith⟩]
    · congr 3 <;> ring
    · rw [show onCircle j (2 + b) = onEdge (j, 2) b by simp [onEdge]]
      exact (star_eq_of_edge D facts good true (j, 2) hu rfl rfl
        (edgeWeight_isPt D.R _ _ hu (by simpa [rim, after] using hx))).symm

end Pieces

theorem exists_pieces (realise : RealEx) (good : (Kn n).Good) (halves : HalfCell)
    (stars : StarDisc) (collars : CollarEx) (hn : 0 < n) :
    ∃ D : Pieces n, D.Y.form = 0 ∧ D.Y.lagrangian = ⊤ := by
  have rimSize : NeZero (n * 4) := ⟨Nat.mul_ne_zero hn.ne' (by decide)⟩
  obtain ⟨Y, ⟨R⟩, form, lag⟩ := realise _ _ (Kn n) good (crossFree_Kn n)
  obtain ⟨κ, cont, square', period, mem⟩ := collars n Y R hn
  choose E hE using fun b => halves n hn (side b) (side_cases b)
  let e : Fin n × Fin 4 ≃ Fin (n * 4) := finProdFinEquiv
  have step : ∀ i, e.symm (e i + 1) = after i := fun i => by
    rw [position_after, e.symm_apply_apply]
  have hlink : ∀ (b : Bool) (a c : Vx n),
      ((Kn n).pos ![hub b, a, c] ∨ (Kn n).pos ![hub b, c, a]) ↔
      ∃ i, (a = rim b (e.symm i) ∧ c = rim b (e.symm (i + 1))) ∨
        (c = rim b (e.symm i) ∧ a = rim b (e.symm (i + 1))) := by
    intro b a c
    rw [link_hub good, ← e.exists_congr_right]
    simp only [e.symm_apply_apply, step]
  choose disc inj mem_range weights using fun b => stars _ _ (Kn n) Y R (hub b) (n * 4)
    (fun i => rim b (e.symm i)) good (by omega)
    ((rim_injective b).comp e.symm.injective) (fun i => rim_ne_hub b b _) (hlink b)
  refine ⟨⟨hn, Y, R, κ, cont, square', period, mem, E, ?_, ?_, disc, inj, ?_, ?_⟩, form, lag⟩
  · exact fun b j v hv => (hE b j v _ hv).1 rfl
  · intro b j v hv
    refine (hE b j v _ hv).2 ?_
    simp [onCircle, add_assoc]
  · intro b x w hw
    rw [mem_range b x w hw, ← e.exists_congr_right]
    simp only [e.symm_apply_apply, step, sector, mem_insert_iff, mem_singleton_iff, not_or,
      and_imp]
  · intro b i u hu
    have hw := weights b (e i) 0 u (onEdge i u) ⟨le_rfl, zero_le_one⟩ hu (by
      obtain ⟨j, r⟩ := i
      simp only [onEdge, onCircle, sub_zero, Complex.ofReal_one, one_mul, e, finProdFinEquiv,
        Equiv.coe_fn_mk]
      congr 2
      push_cast
      ring)
    simp only [e.symm_apply_apply, step, sub_zero, one_mul] at hw
    convert hw using 1
    funext y
    by_cases hp : y = rim b i
    · subst hp
      simp [edgeWeight, rim_ne_hub, rim_after_ne]
    by_cases hq : y = rim b (after i)
    · subst hq
      simp [edgeWeight, rim_ne_hub, hp]
    · simp [edgeWeight, hp, hq]

end Family

/-- The triangulation `Kn n` is realised by an extended surface with a chart onto the plane
model that is polar on the collars and linear on the arcs along the real axis. -/
theorem chartEx : RealEx → RealFacts → KnGood → CircLaws → IsoLaws → ModelCover → PortFacts →
    HalfCell → StarDisc → CollarEx → ChartEx := by
  intro realise facts goodK circLaws laws cover ports halves stars collars n hn
  have good := (goodK n hn).1
  obtain ⟨D, form, lag⟩ := Family.exists_pieces realise good halves stars collars hn
  obtain ⟨e, he⟩ := D.exists_chart facts good cover ports laws
  refine ⟨D.Y, D.R, e, form, lag, D.chart_param (e := fun y => (e y : ℂ)) he circLaws, ?_, fun j a b c x =>
    D.chart_axis facts good (e := fun y => (e y : ℂ)) he j x⟩
  intro j m a b c d x ha hb hc hd hsum hx
  rw [D.collar_square j m a b c d x ⟨ha, hb, hc, hd, hsum, hx⟩]
  exact D.chart_collar (e := fun y => (e y : ℂ)) he j _ ⟨by linarith, by linarith⟩

end StandardSurfaceConstruction

end
