import Canon.AlgebraicTopology.Operad.Equivariant.Coinduction
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators

namespace HT.Witnesses.AlgebraicTopology.Operad.Equivariant.Coinduction

/-- The composite of the embeddings `x ↦ p.1 + p.2 x` and `x ↦ q.1 + q.2 x`. -/
def emb (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2 * q.1, p.2 * q.2)

/-- `p` is a little interval: `s > 0` and `[a - s, a + s] ⊆ [-1, 1]`. -/
def IsLittle (p : ℝ × ℝ) : Prop := 0 < p.2 ∧ |p.1| + p.2 ≤ 1

/-- A configuration of `n` little intervals with pairwise disjoint interiors. -/
def IsConfig {n : ℕ} (c : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, IsLittle (c i)) ∧ ∀ i j, i ≠ j → (c i).2 + (c j).2 ≤ |(c i).1 - (c j).1|

/-- The space `K₁(n)` of configurations of `n` little intervals in `[-1, 1]`. -/
abbrev Intervals (n : ℕ) : Type := {c : Fin n → ℝ × ℝ // IsConfig c}

theorem emb_little {p q : ℝ × ℝ} (hp : IsLittle p) (hq : IsLittle q) : IsLittle (emb p q) := by
  obtain ⟨hs, hp⟩ := hp
  obtain ⟨ht, hq⟩ := hq
  refine ⟨mul_pos hs ht, ?_⟩
  have h1 : |p.1 + p.2 * q.1| ≤ |p.1| + p.2 * |q.1| := by
    calc |p.1 + p.2 * q.1| ≤ |p.1| + |p.2 * q.1| := abs_add_le _ _
      _ = |p.1| + p.2 * |q.1| := by rw [abs_mul, abs_of_pos hs]
  have h2 := mul_le_mul_of_nonneg_left hq hs.le
  show |p.1 + p.2 * q.1| + p.2 * q.2 ≤ 1
  nlinarith

theorem emb_disjoint_outer {p p' q q' : ℝ × ℝ} (hp : IsLittle p) (hp' : IsLittle p')
    (hq : IsLittle q) (hq' : IsLittle q') (h : p.2 + p'.2 ≤ |p.1 - p'.1|) :
    (emb p q).2 + (emb p' q').2 ≤ |(emb p q).1 - (emb p' q').1| := by
  show p.2 * q.2 + p'.2 * q'.2 ≤ |p.1 + p.2 * q.1 - (p'.1 + p'.2 * q'.1)|
  have e : p.1 - p'.1 = (p.1 + p.2 * q.1 - (p'.1 + p'.2 * q'.1)) + -(p.2 * q.1) + p'.2 * q'.1 := by
    ring
  have h3 : |p.1 - p'.1| ≤ |p.1 + p.2 * q.1 - (p'.1 + p'.2 * q'.1)| + p.2 * |q.1| +
      p'.2 * |q'.1| := by
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp.1, abs_of_pos hp'.1]
  have h4 := mul_le_mul_of_nonneg_left hq.2 hp.1.le
  have h5 := mul_le_mul_of_nonneg_left hq'.2 hp'.1.le
  nlinarith

theorem emb_disjoint_inner {p q q' : ℝ × ℝ} (hp : IsLittle p) (h : q.2 + q'.2 ≤ |q.1 - q'.1|) :
    (emb p q).2 + (emb p q').2 ≤ |(emb p q).1 - (emb p q').1| := by
  show p.2 * q.2 + p.2 * q'.2 ≤ |p.1 + p.2 * q.1 - (p.1 + p.2 * q'.1)|
  rw [show p.1 + p.2 * q.1 - (p.1 + p.2 * q'.1) = p.2 * (q.1 - q'.1) by ring, abs_mul,
    abs_of_pos hp.1, ← mul_add]
  exact mul_le_mul_of_nonneg_left h hp.1.le

/-- The composite `γ(c; d₁, …, dₖ)`: the `(i, l)`-th interval is `cᵢ ∘ (dᵢ)ₗ`. -/
def comp {k : ℕ} (js : Fin k → ℕ) (c : Intervals k) (d : ∀ i, Intervals (js i)) :
    Intervals (∑ i, js i) :=
  ⟨fun m ↦ emb (c.1 (finSigmaFinEquiv.symm m).1)
      ((d (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2), by
    refine ⟨fun m ↦ emb_little (c.2.1 _) ((d _).2.1 _), fun m m' hmm' ↦ ?_⟩
    have hne : finSigmaFinEquiv.symm m ≠ finSigmaFinEquiv.symm m' := fun h ↦
      hmm' (finSigmaFinEquiv.symm.injective h)
    beta_reduce
    generalize finSigmaFinEquiv.symm m = p at hne ⊢
    generalize finSigmaFinEquiv.symm m' = p' at hne ⊢
    obtain ⟨i, l⟩ := p
    obtain ⟨i', l'⟩ := p'
    by_cases hi : i = i'
    · subst hi
      have hl : l ≠ l' := fun h ↦ hne (h ▸ rfl)
      exact emb_disjoint_inner (c.2.1 i) ((d i).2.2 l l' hl)
    · exact emb_disjoint_outer (c.2.1 i) (c.2.1 i') ((d i).2.1 l) ((d i').2.1 l')
        (c.2.2 i i' hi)⟩

theorem comp_val {k : ℕ} (js : Fin k → ℕ) (c : Intervals k) (d : ∀ i, Intervals (js i))
    (i : Fin k) (l : Fin (js i)) :
    (comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩) = emb (c.1 i) ((d i).1 l) := by
  unfold comp
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- The unit `1 ∈ K₁(1)`: the identity embedding `(0, 1)`. -/
def one : Intervals 1 :=
  ⟨fun _ ↦ (0, 1), fun _ ↦ ⟨one_pos, by norm_num⟩, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩

instance : Unique (Intervals 0) where
  default := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

theorem abs_units (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `u ∈ ℤˣ = C₂` acts on a configuration by the sign representation: `(a, s) ↦ (u a, s)`. -/
instance (n : ℕ) : SMul ℤˣ (Intervals n) where
  smul u c := ⟨fun i ↦ (((u : ℤ) : ℝ) * (c.1 i).1, (c.1 i).2), fun i ↦ by
      refine ⟨(c.2.1 i).1, ?_⟩
      simpa only [abs_mul, abs_units, one_mul] using (c.2.1 i).2,
    fun i j h ↦ by
      simpa only [← mul_sub, abs_mul, abs_units, one_mul] using c.2.2 i j h⟩

theorem smul_val {n : ℕ} (u : ℤˣ) (c : Intervals n) (i : Fin n) :
    (u • c).1 i = (((u : ℤ) : ℝ) * (c.1 i).1, (c.1 i).2) := rfl

instance (n : ℕ) : MulAction ℤˣ (Intervals n) where
  one_smul c := Subtype.ext <| funext fun i ↦ by rw [smul_val]; simp
  mul_smul u v c := Subtype.ext <| funext fun i ↦ by
    simp only [smul_val, Units.val_mul, Int.cast_mul, mul_assoc]

theorem cast_val {n m : ℕ} (h : n = m) (c : Intervals n) (x : Fin m) (y : Fin n)
    (hxy : (x : ℕ) = y) : (cast (congrArg Intervals h) c).1 x = c.1 y := by
  subst h
  rw [Fin.ext hxy]
  rfl

/-- Lexicographic positions are associative: `(i, l, j)` has the same position in
`⊔ᵢ ⊔ₗ Fin (ls (i, l))` as in `⊔_{(i, l)} Fin (ls (i, l))`. -/
theorem finSigmaFinEquiv_assoc_val {k : ℕ} (ms : Fin k → ℕ) (ls : Fin (∑ i, ms i) → ℕ)
    (i : Fin k) (l : Fin (ms i)) (j : Fin (ls (finSigmaFinEquiv ⟨i, l⟩))) :
    (finSigmaFinEquiv (n := ls) ⟨finSigmaFinEquiv ⟨i, l⟩, j⟩ : ℕ) =
      finSigmaFinEquiv (n := fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))
        ⟨i, finSigmaFinEquiv (n := fun l => ls (finSigmaFinEquiv ⟨i, l⟩)) ⟨l, j⟩⟩ := by
  let F : ℕ → ℕ := fun r => if h : r < ∑ i, ms i then ls ⟨r, h⟩ else 0
  let M : ℕ → ℕ := fun r => if h : r < k then ms ⟨r, h⟩ else 0
  have hP (i : Fin k) (l : Fin (ms i)) :
      (finSigmaFinEquiv ⟨i, l⟩ : ℕ) = ∑ r ∈ Finset.range i, M r + l := by
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    refine congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_)
    simp only [M, dif_pos (r.2.trans i.2)]
    rfl
  have hF (r : Fin (∑ i, ms i)) : ls r = F r := by simp only [F, dif_pos r.2]
  have hsplit (a : ℕ) : ∑ r ∈ Finset.range (∑ r ∈ Finset.range a, M r), F r =
      ∑ i' ∈ Finset.range a, ∑ l' ∈ Finset.range (M i'),
        F (∑ r ∈ Finset.range i', M r + l') := by
    induction a with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]
    | succ a ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [finSigmaFinEquiv_apply (n := fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)),
    finSigmaFinEquiv_apply (n := fun l => ls (finSigmaFinEquiv ⟨i, l⟩)), ← add_assoc]
  refine (finSigmaFinEquiv_apply (n := ls) _).trans (congrArg (· + (j : ℕ)) ?_)
  have e1 : ∑ t : Fin (finSigmaFinEquiv ⟨i, l⟩ : ℕ), ls (Fin.castLE (Fin.is_lt _).le t) =
      ∑ r ∈ Finset.range (∑ r ∈ Finset.range i, M r + l), F r := by
    rw [← hP i l, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => hF _
  refine e1.trans ?_
  rw [Finset.sum_range_add, hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hM : M t = ms (Fin.castLE i.2.le t) := dif_pos _
    rw [hM, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [hF, hP]
    rfl
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hF, hP]
    rfl

/-- The non-Σ little intervals operad in the sign representation `σ` of `C₂ = ℤˣ`: `C(j)` the
configurations of `j` disjoint little intervals in `[-1, 1]`, `γ` composition of embeddings,
`C₂` acting by conjugation with the reflection `x ↦ -x`; `C(0)` is the empty configuration.
This is May's little `1`-cubes operad `K₁` (Σ-actions forgotten) in the `C₂`-representation `σ`,
i.e. the little `σ`-disks `G`-operad `D_σ` of Guillou–May.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367-368 (non-Σ operads);
May, The geometry of iterated loop spaces, §4 (little cubes).
Catalogue: ht-def-non-symmetric-operad-2. -/
def littleIntervalsSign : NonSigmaGOperad.{0, 0} ℤˣ where
  ops := Intervals
  continuous_smul n := by
    have hu : Continuous fun u : ℤˣ ↦ ((u : ℤ) : ℝ) :=
      (continuous_of_discreteTopology (f := fun z : ℤ ↦ (z : ℝ))).comp Units.continuous_val
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    have hv : Continuous fun p : ℤˣ × Intervals n ↦ p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact ((hu.comp continuous_fst).mul hv.fst).prodMk hv.snd
  one := one
  comp := comp
  continuous_comp {k} js := by
    refine Continuous.subtype_mk (continuous_pi fun m ↦ ?_) _
    have hc : Continuous fun p : Intervals k × (∀ i, Intervals (js i)) ↦
        p.1.1 (finSigmaFinEquiv.symm m).1 :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    have hd : Continuous fun p : Intervals k × (∀ i, Intervals (js i)) ↦
        (p.2 (finSigmaFinEquiv.symm m).1).1 (finSigmaFinEquiv.symm m).2 :=
      (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply _).comp continuous_snd))
    exact (hc.fst.add (hc.snd.mul hd.fst)).prodMk (hc.snd.mul hd.snd)
  one_comp {j} c := Subtype.ext <| funext fun m ↦ by
    rw [cast_val (Fin.sum_univ_one fun _ ↦ j).symm c m (finSigmaFinEquiv.symm m).2 (by
      have h := finSigmaFinEquiv_one (n := fun _ ↦ j) (finSigmaFinEquiv.symm m)
      rwa [Equiv.apply_symm_apply] at h)]
    show emb (0, 1) _ = _
    simp only [emb, one_mul, zero_add]
  comp_one {k} c := Subtype.ext <| funext fun m ↦ by
    rw [cast_val (by simp : k = ∑ _ : Fin k, 1) c m (finSigmaFinEquiv.symm m).1 (by
      have h := finSigmaFinEquiv_apply (n := fun _ : Fin k ↦ 1) (finSigmaFinEquiv.symm m)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
      simp)]
    show emb _ (0, 1) = _
    simp only [emb, mul_zero, add_zero, mul_one]
  comp_assoc {k} js ls c d e := Subtype.ext <| funext fun m ↦ by
    obtain ⟨⟨x, n⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    rw [cast_val ((Fintype.sum_sigma fun p ↦ ls (finSigmaFinEquiv p)).symm.trans
      (Fintype.sum_equiv finSigmaFinEquiv _ ls fun _ ↦ rfl)) _ _ _
      (finSigmaFinEquiv_assoc_val js ls i l n), comp_val, comp_val, comp_val, comp_val]
    simp only [emb, Prod.mk.injEq]
    constructor <;> ring
  smul_one u := Subtype.ext <| funext fun _ ↦ by
    rw [smul_val]
    simp [one]
  smul_comp u k js c d := Subtype.ext <| funext fun m ↦ by
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
    rw [smul_val, comp_val, comp_val, smul_val, smul_val]
    simp only [emb, Prod.mk.injEq]
    exact ⟨by ring, trivial⟩

end HT.Witnesses.AlgebraicTopology.Operad.Equivariant.Coinduction
