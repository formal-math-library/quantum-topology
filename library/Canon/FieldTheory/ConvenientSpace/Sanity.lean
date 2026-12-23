/-
Tests for convenient vector spaces.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Canon.Lemmas.FurtherNotions.MathlibLinks.ScalarlyBounded

/-!
# Sanity checks for convenient vector spaces

All sequences of real numbers form a convenient vector space under the coordinates; the sequences
with finite support do not, as their truncations of a fixed sequence are Mackey Cauchy.  A
functional that does not separate points is refused, and a map is bounded or not with respect to
the functionals chosen.  With the continuous functionals of a locally convex space the scalarly
bounded sets are the bounded sets of Mathlib.  Of the laws of a convenient space that on scalars
follows from the others.
-/

namespace ConvenientSpaceTests

open Filter Topology

noncomputable section

/-- The coordinates of a sequence. -/
def coord (i : ℕ) (x : ℕ → ℝ) : ℝ := x i

/-- A sequence of reals whose differences are bounded by a null double sequence converges. -/
theorem exists_limit {x : ℕ → ℝ} {t : ℕ → ℕ → ℝ} {C : ℝ}
    (ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0))
    (h : ∀ j k, |x j - x k| ≤ |t j k| * C) : ∃ a, Tendsto x atTop (𝓝 a) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_)
  have h0 : Tendsto (fun p : ℕ × ℕ => |t p.1 p.2| * C) atTop (𝓝 0) := by
    simpa using (ht.abs).mul_const C
  exact squeeze_zero (fun p => dist_nonneg) (fun p => by rw [Real.dist_eq]; exact h p.1 p.2) h0

theorem isConvenientOn_sequences : IsConvenientOn coord (Set.univ : Set (ℕ → ℝ)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl
  eq_zero x _ h := funext h
  exists_tendsto x t B _ _ hB ht hx := by
    have h : ∀ i, ∃ a, Tendsto (fun j => coord i (x j)) atTop (𝓝 a) := by
      intro i
      obtain ⟨C, hC⟩ := hB i
      refine exists_limit ht (C := C) fun j k => ?_
      obtain ⟨b, hb, e⟩ := hx j k
      have e' : x j i - x k i = t j k * b i := congrFun e i
      simp only [coord] at hC ⊢
      rw [e', abs_mul]
      exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
    choose a ha using h
    exact ⟨a, trivial, ha⟩

/-- Bounded asks for a bound under each functional, not one for all of them: a single sequence,
however fast it grows, makes a bounded set. -/
theorem isScalarlyBounded_singleton :
    IsScalarlyBounded coord {fun i : ℕ => (i : ℝ)} :=
  fun i => ⟨|(i : ℝ)|, by rintro _ rfl; exact le_rfl⟩

/-- The sequences with finite support. -/
def finiteSupport : Set (ℕ → ℝ) := {x | ∃ N, ∀ i, N ≤ i → x i = 0}

/-- The sequence `1, 1, …` cut off after `j` places. -/
def truncation (j : ℕ) : ℕ → ℝ := fun i => if i < j then 1 else 0

theorem not_isConvenientOn_finiteSupport : ¬IsConvenientOn coord finiteSupport := by
  intro h
  let t : ℕ → ℕ → ℝ := fun j k => 1 / ((min j k : ℕ) + 1 : ℝ)
  have ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) := by
    have hmin : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b, b), fun p hp => le_min hp.1 hp.2⟩
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hmin
  obtain ⟨a, ⟨N, hN⟩, ha⟩ := h.exists_tendsto truncation t
    {b | b ∈ finiteSupport ∧ ∀ i : ℕ, |b i| ≤ i + 1}
    (fun j => ⟨j, fun i hi => if_neg (Nat.not_lt.2 hi)⟩) (fun b hb => hb.1)
    (fun i => ⟨i + 1, fun b hb => hb.2 i⟩) ht
    (fun j k => by
      refine ⟨((min j k : ℕ) + 1 : ℝ) • (truncation j - truncation k), ⟨⟨max j k, fun i hi => ?_⟩,
        fun i => ?_⟩, ?_⟩
      · have h1 : truncation j i = 0 := if_neg (by omega)
        have h2 : truncation k i = 0 := if_neg (by omega)
        simp [h1, h2]
      · rcases lt_or_ge i (min j k) with hi | hi
        · have h1 : truncation j i = 1 := if_pos (by omega)
          have h2 : truncation k i = 1 := if_pos (by omega)
          simp [h1, h2]
          positivity
        · have hb : |truncation j i - truncation k i| ≤ 1 := by
            unfold truncation
            split_ifs <;> norm_num
          have hm : ((min j k : ℕ) : ℝ) ≤ i := by exact_mod_cast hi
          rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (by positivity)]
          calc ((min j k : ℕ) + 1 : ℝ) * |truncation j i - truncation k i|
              ≤ ((min j k : ℕ) + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
            _ ≤ i + 1 := by linarith
      · rw [smul_smul, one_div_mul_cancel (by positivity), one_smul])
  have h1 : Tendsto (fun j => coord N (truncation j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨N + 1, fun j hj => (if_pos (show N < j by omega)).symm⟩)
  have h2 := tendsto_nhds_unique h1 (ha N)
  exact one_ne_zero (h2.trans (hN N le_rfl))

/-- One coordinate does not separate the points of the plane. -/
theorem not_isConvenientOn_nonseparating :
    ¬IsConvenientOn (fun (_ : Unit) (x : ℝ × ℝ) => x.1) Set.univ := by
  intro h
  exact one_ne_zero (congrArg Prod.snd (h.eq_zero (0, 1) trivial fun _ => rfl))

/-- The empty set is no vector space. -/
theorem not_isConvenientOn_empty :
    ¬IsConvenientOn (fun (_ : Unit) (x : ℝ) => x) (∅ : Set ℝ) := fun h => h.zero_mem

/-- Neither is the union of the two axes of the plane. -/
theorem not_isConvenientOn_axes :
    ¬IsConvenientOn (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) {x | x 0 * x 1 = 0} := fun h => by
  have h1 := h.add_mem ![1, 0] (by simp) ![0, 1] (by simp)
  norm_num at h1

/-- The integers in the line are closed under differences and complete, but no subspace. -/
theorem not_isConvenientOn_integers :
    ¬IsConvenientOn (fun (_ : Unit) (x : ℝ) => x) (Set.range ((↑) : ℤ → ℝ)) := fun h => by
  obtain ⟨m, hm⟩ := h.smul_mem (1 / 2) 1 ⟨1, by simp⟩
  rw [smul_eq_mul, mul_one, eq_div_iff two_ne_zero] at hm
  have h2 : m * 2 = 1 := by exact_mod_cast hm
  omega

/-- The cube is no linear functional. -/
theorem not_isConvenientOn_cube :
    ¬IsConvenientOn (fun (_ : Unit) (x : ℝ) => x ^ 3) Set.univ := fun h => by
  have h2 := h.map_add () 1 trivial 1 trivial
  norm_num at h2

/-- Neither is a function of the plane that is continuous and commutes with scalars, but not with
sums. -/
theorem not_isConvenientOn_homogeneous :
    ¬IsConvenientOn (fun (i : Option (Fin 2)) (x : Fin 2 → ℝ) =>
      i.elim (x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)) x) Set.univ := fun h => by
  have h2 := h.map_add none ![1, 0] trivial ![0, 1] trivial
  norm_num at h2

/-- **Additive functionals are linear here**: the law `map_smul` follows from the others, as an
additive function of a real variable that has limits along convergent sequences is linear. -/
theorem isConvenientOn_of_map_add {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ}
    {S : Set V} (zero_mem : 0 ∈ S) (add_mem : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (smul_mem : ∀ (c : ℝ), ∀ x ∈ S, c • x ∈ S)
    (map_add : ∀ i, ∀ x ∈ S, ∀ y ∈ S, φ i (x + y) = φ i x + φ i y)
    (eq_zero : ∀ x ∈ S, (∀ i, φ i x = 0) → x = 0)
    (exists_tendsto : ∀ (x : ℕ → V) (t : ℕ → ℕ → ℝ) (B : Set V), (∀ j, x j ∈ S) → B ⊆ S →
      IsScalarlyBounded φ B → Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) →
        (∀ j k, ∃ b ∈ B, x j - x k = t j k • b) →
          ∃ a ∈ S, ∀ i, Tendsto (fun j => φ i (x j)) atTop (𝓝 (φ i a))) :
    IsConvenientOn φ S := by
  refine ⟨zero_mem, add_mem, smul_mem, map_add, fun i c x hx => ?_, eq_zero, exists_tendsto⟩
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun c => φ i (c • x)) fun c d => by
    rw [add_smul, map_add i _ (smul_mem c x hx) _ (smul_mem d x hx)]
  have hg : Continuous g := by
    refine continuous_of_continuousAt_zero g (tendsto_of_seq_tendsto fun u hu => ?_)
    -- between the members of a null sequence zeros are put
    let v : ℕ → ℝ := fun j => if Even j then u (j / 2) else 0
    have hv : Tendsto v atTop (𝓝 0) :=
      (hu.comp (Nat.tendsto_div_const_atTop two_ne_zero)).if' tendsto_const_nhds
    obtain ⟨a, -, ha⟩ := exists_tendsto (fun j => v j • x) (fun j k => v j - v k) {x}
      (fun j => smul_mem _ x hx) (Set.singleton_subset_iff.2 hx) (fun i => ⟨|φ i x|, by simp⟩)
      (by
        rw [← sub_self (0 : ℝ), ← prod_atTop_atTop_eq]
        exact (hv.comp tendsto_fst).sub (hv.comp tendsto_snd))
      fun j k => ⟨x, rfl, (sub_smul _ _ x).symm⟩
    have h1 : Tendsto (fun j : ℕ => g (v (2 * j + 1))) atTop (𝓝 (φ i a)) :=
      (ha i).comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id)
    have h2 : Tendsto (fun j : ℕ => g (v (2 * j))) atTop (𝓝 (φ i a)) :=
      (ha i).comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id)
    have h3 : φ i a = 0 := tendsto_nhds_unique h1 (by simp [v])
    simpa [v, h3, Function.comp_def] using h2
  simpa [g] using map_real_smul g hg c 1

/-- The shift of sequences is bounded. -/
theorem isScalarlyBoundedMap_shift :
    IsScalarlyBoundedMap coord coord Set.univ (fun x : ℕ → ℝ => fun i => x (i + 1)) := by
  intro B _ hB i
  obtain ⟨C, hC⟩ := hB (i + 1)
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

/-- Bounded is with respect to the functionals: the identity is not bounded from the first
coordinate to the second. -/
theorem not_isScalarlyBoundedMap_second :
    ¬IsScalarlyBoundedMap (fun (_ : Unit) (x : ℝ × ℝ) => x.1) (fun (_ : Unit) (x : ℝ × ℝ) => x.2)
      Set.univ id := by
  intro h
  obtain ⟨C, hC⟩ := h {x | x.1 = 0} (Set.subset_univ _)
    (fun _ => ⟨0, fun x hx => by simp [show x.1 = 0 from hx]⟩) ()
  have h1 := hC (0, |C| + 1) ⟨_, rfl, rfl⟩
  have h2 : (0 : ℝ) ≤ |C| + 1 := by positivity
  simp only [abs_of_nonneg h2] at h1
  linarith [le_abs_self C]

/-- The interval is scalarly bounded and the line is not. -/
theorem isScalarlyBounded_interval :
    IsScalarlyBounded (fun (_ : Unit) (x : ℝ) => x) (Set.Icc (-2) 1) ∧
      ¬IsScalarlyBounded (fun (_ : Unit) (x : ℝ) => x) Set.univ := by
  constructor
  · exact fun _ => ⟨2, fun x hx => abs_le.2 ⟨hx.1, hx.2.trans one_le_two⟩⟩
  · intro h
    obtain ⟨C, hC⟩ := h ()
    have := hC (|C| + 1) trivial
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self C]

/-- The half line `x ≤ 0` is not bounded: a bound on one side is not enough. -/
theorem not_isScalarlyBounded_halfLine :
    ¬IsScalarlyBounded (fun (_ : Unit) (x : ℝ) => x) (Set.Iic 0) := fun h => by
  obtain ⟨C, hC⟩ := h ()
  have h1 := hC (-(|C| + 1)) (Set.mem_Iic.2 (neg_nonpos.2 (by positivity)))
  rw [abs_neg, abs_of_nonneg (by positivity)] at h1
  linarith [le_abs_self C]

/-- In a normed space the bounded sets of the continuous dual are those bounded in norm. -/
theorem isScalarlyBounded_dual_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Set V) :
    IsScalarlyBounded (fun (f : StrongDual ℝ V) (x : V) => f x) B ↔ ∃ C, ∀ x ∈ B, ‖x‖ ≤ C := by
  constructor
  · intro hB
    obtain ⟨C, hC⟩ := banach_steinhaus
      (g := fun b : B => NormedSpace.inclusionInDoubleDual ℝ V b) fun f => by
        obtain ⟨C, hC⟩ := hB f
        exact ⟨C, fun b => hC b b.2⟩
    exact ⟨C, fun b hb => by
      rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := V)).norm_map b]
      exact hC ⟨b, hb⟩⟩
  · rintro ⟨C, hC⟩ f
    exact ⟨‖f‖ * C, fun x hx => (Real.norm_eq_abs (f x) ▸ f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg f))⟩

/-- In a Banach space the Mackey Cauchy sequences converge in norm: by the uniform boundedness
principle the scalarly bounded sets are bounded in norm. -/
theorem exists_tendsto_of_isScalarlyBounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {x : ℕ → V} {t : ℕ → ℕ → ℝ} {B : Set V}
    (hB : IsScalarlyBounded (fun (f : StrongDual ℝ V) (x : V) => f x) B)
    (ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0))
    (hx : ∀ j k, ∃ b ∈ B, x j - x k = t j k • b) : ∃ a, Tendsto x atTop (𝓝 a) := by
  obtain ⟨C, hn⟩ := (isScalarlyBounded_dual_iff B).1 hB
  have h0 : Tendsto (fun p : ℕ × ℕ => |t p.1 p.2| * C) atTop (𝓝 0) := by
    simpa using ht.abs.mul_const C
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0)
  obtain ⟨b, hb, e⟩ := hx p.1 p.2
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hn b hb) (abs_nonneg _)

/-- A Banach space with the functionals of its dual is convenient.  It need not be weakly
sequentially complete, as the null sequences show. -/
theorem isConvenientOn_banach (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] :
    IsConvenientOn (fun (f : StrongDual ℝ V) (x : V) => f x) Set.univ where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add f x _ y _ := map_add f x y
  map_smul f c x _ := map_smul f c x
  eq_zero _ _ h := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) h
  exists_tendsto x t B _ _ hB ht hx := by
    obtain ⟨a, ha⟩ := exists_tendsto_of_isScalarlyBounded hB ht hx
    exact ⟨a, trivial, fun f => (f.continuous.tendsto a).comp ha⟩

/-- A closed subspace of a Banach space is convenient, with the functionals of the whole space:
only the sequences in the subspace have to converge in it. -/
theorem isConvenientOn_closedSubspace (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (S : Submodule ℝ V) (hS : IsClosed (S : Set V)) :
    IsConvenientOn (fun (f : StrongDual ℝ V) (x : V) => f x) (S : Set V) where
  zero_mem := S.zero_mem
  add_mem _ hx _ hy := S.add_mem hx hy
  smul_mem c _ hx := S.smul_mem c hx
  map_add f x _ y _ := map_add f x y
  map_smul f c x _ := map_smul f c x
  eq_zero _ _ h := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) h
  exists_tendsto x t B hxS _ hB ht hx := by
    obtain ⟨a, ha⟩ := exists_tendsto_of_isScalarlyBounded hB ht hx
    exact ⟨a, hS.mem_of_tendsto ha (Eventually.of_forall hxS),
      fun f => (f.continuous.tendsto a).comp ha⟩

/-- Only the values of the functionals on the subspace count. -/
theorem isConvenientOn_congr {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ ψ : ι → V → ℝ}
    {S : Set V} (h : ∀ i, ∀ x ∈ S, φ i x = ψ i x) (hφ : IsConvenientOn φ S) :
    IsConvenientOn ψ S where
  zero_mem := hφ.zero_mem
  add_mem := hφ.add_mem
  smul_mem := hφ.smul_mem
  map_add i x hx y hy := by
    rw [← h i _ (hφ.add_mem x hx y hy), ← h i x hx, ← h i y hy, hφ.map_add i x hx y hy]
  map_smul i c x hx := by
    rw [← h i _ (hφ.smul_mem c x hx), ← h i x hx, hφ.map_smul i c x hx]
  eq_zero x hx h0 := hφ.eq_zero x hx fun i => (h i x hx).trans (h0 i)
  exists_tendsto x t B hxS hBS hB ht hx := by
    obtain ⟨a, ha, hlim⟩ := hφ.exists_tendsto x t B hxS hBS
      (fun i => (hB i).imp fun C hC b hb => (congrArg abs (h i b (hBS hb))).trans_le (hC b hb)) ht hx
    refine ⟨a, ha, fun i => ?_⟩
    simpa only [h i _ (hxS _), h i a ha] using hlim i

/-- Only the sets in the subspace are tested: the second coordinate is bounded, for the first, on
the first axis. -/
theorem isScalarlyBoundedMap_second_on_axis :
    IsScalarlyBoundedMap (fun (_ : Unit) (x : ℝ × ℝ) => x.1) (fun (_ : Unit) (x : ℝ × ℝ) => x.2)
      {x | x.2 = 0} id := by
  intro B hB _ _
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp [show x.2 = 0 from hB hx]

/-- Bounded sets are stable under subsets and unions. -/
theorem isScalarlyBounded_union {V ι : Type} {φ : ι → V → ℝ} {B B' D : Set V}
    (hB : IsScalarlyBounded φ B) (hB' : IsScalarlyBounded φ B') (hD : D ⊆ B ∪ B') :
    IsScalarlyBounded φ D := fun i => by
  obtain ⟨C, hC⟩ := hB i
  obtain ⟨C', hC'⟩ := hB' i
  exact ⟨max C C', fun x hx => (hD hx).elim (fun h => (hC x h).trans (le_max_left _ _))
    fun h => (hC' x h).trans (le_max_right _ _)⟩

/-- Continuous linear maps are bounded. -/
theorem isScalarlyBoundedMap_continuousLinearMap {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) :
    IsScalarlyBoundedMap (fun (f : StrongDual ℝ V) (x : V) => f x)
      (fun (f : StrongDual ℝ W) (x : W) => f x) Set.univ A := fun B _ hB f => by
  obtain ⟨C, hC⟩ := hB (f.comp A)
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩

/-- Bounded maps compose. -/
theorem isScalarlyBoundedMap_comp {U V W ι κ μ : Type} {φ : ι → U → ℝ} {ψ : κ → V → ℝ}
    {χ : μ → W → ℝ} {S : Set U} {T : Set V} {f : U → V} {g : V → W}
    (hf : IsScalarlyBoundedMap φ ψ S f) (hg : IsScalarlyBoundedMap ψ χ T g)
    (hST : Set.MapsTo f S T) : IsScalarlyBoundedMap φ χ S (g ∘ f) := fun B hBS hB => by
  rw [Set.image_comp]
  exact hg _ (fun _ ⟨x, hx, e⟩ => e ▸ hST (hBS hx)) (hf B hBS hB)

end

/-- In a locally convex space, with its continuous functionals, the scalarly bounded sets are the
bounded sets of Mathlib. -/
theorem isScalarlyBounded_strongDual_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    (B : Set V) :
    IsScalarlyBounded (fun (f : StrongDual ℝ V) (x : V) => f x) B ↔
      Bornology.IsVonNBounded ℝ B :=
  FurtherNotions.MathlibLinks.isScalarlyBounded_strongDual_iff B

end ConvenientSpaceTests
