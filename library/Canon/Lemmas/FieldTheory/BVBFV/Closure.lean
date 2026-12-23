/-
Operations that keep the formal functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Closure properties of the formal functionals

Insertions, twists, products, exponentials and substitutions of formal functionals are formal
functionals.

## Main results

* `BVBFV.insertion_mem`, `BVBFV.twist_mem`, `BVBFV.mul_mem`, `BVBFV.exp_mem`, `BVBFV.comap_mem`.
-/

universe u w u'

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- An insertion of a formal functional is a formal functional. -/
theorem insertion_mem {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (x : W.Point) :
    insertion x f ∈ formalFunctionals W R :=
  ⟨fun pre => hf.1 (x :: pre), fun pre => hf.2.1 (x :: pre), fun pre => hf.2.2 (x :: pre)⟩

omit [Algebra ℝ R] in
/-- Equal degrees give equal degrees of longer lists. -/
theorem listDegree_append (l l' : List W.Point) :
    W.listDegree (l ++ l') = W.listDegree l + W.listDegree l' := by
  simp [GradedSpace.listDegree]

/-- A twist of a formal functional is a formal functional. -/
theorem twist_mem {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (a : ℤ) :
    twist a f ∈ formalFunctionals W R := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [twist, listDegree_append, listDegree_cons, hf.1, mul_add]
  · simp only [twist, listDegree_append, listDegree_cons, hf.2.1, Algebra.mul_smul_comm]
  · simp only [twist, listDegree_append, listDegree_cons]
    rw [hf.2.2 pre post x y, add_left_comm (W.degree y.1)]
    ring

/-- The constant one is a formal functional. -/
theorem one_mem : (one : List W.Point → R) ∈ formalFunctionals W R :=
  ⟨fun pre post i v v' => by simp [one], fun pre post i c v => by simp [one],
    fun pre post x y => by simp [one]⟩

/-- **The product of formal functionals is a formal functional.** -/
theorem mul_mem {f g : List W.Point → R} (hf : f ∈ formalFunctionals W R)
    (hg : g ∈ formalFunctionals W R) : mul f g ∈ formalFunctionals W R := by
  refine ⟨fun pre => ?_, fun pre => ?_, fun pre => ?_⟩
  · induction pre generalizing f g with
    | nil =>
      intro post i v v'
      have e : ∀ {p : List W.Point → R}, p ∈ formalFunctionals W R →
          insertion ⟨i, v + v'⟩ p = insertion ⟨i, v⟩ p + insertion ⟨i, v'⟩ p :=
        fun hp => funext fun m => hp.1 [] m i v v'
      simp only [List.nil_append, mul_cons, e hf, e hg, add_mul', mul_add', Pi.add_apply]
      abel
    | cons x pre ih =>
      intro post i v v'
      simp only [List.cons_append, mul_cons, ih (insertion_mem hf x) hg,
        ih (twist_mem hf _) (insertion_mem hg x)]
      abel
  · induction pre generalizing f g with
    | nil =>
      intro post i c v
      have e : ∀ {p : List W.Point → R}, p ∈ formalFunctionals W R →
          insertion ⟨i, c • v⟩ p = algebraMap ℝ R c • insertion ⟨i, v⟩ p :=
        fun hp => funext fun m => (hp.2.1 [] m i c v).trans (Algebra.smul_def c _)
      simp only [List.nil_append, mul_cons, e hf, e hg, smul_mul', mul_smul', Pi.smul_apply,
        smul_eq_mul, Algebra.smul_def, mul_add]
    | cons x pre ih =>
      intro post i c v
      simp only [List.cons_append, mul_cons, ih (insertion_mem hf x) hg,
        ih (twist_mem hf _) (insertion_mem hg x), smul_add]
  · induction pre generalizing f g with
    | nil =>
      intro post x y
      have e : ∀ {p : List W.Point → R}, p ∈ formalFunctionals W R → insertion y (insertion x p) =
          koszulSign R (W.degree x.1) (W.degree y.1) • insertion x (insertion y p) :=
        fun hp => funext fun m => hp.2.2 [] m x y
      simp only [List.nil_append]
      rw [mul_cons, mul_cons, mul_cons, mul_cons, mul_cons, mul_cons, insertion_twist,
        insertion_twist, e hf, e hg, twist_twist, twist_twist, add_comm (W.degree y.1),
        koszulSign_comm (W.degree y.1) (W.degree x.1)]
      simp only [smul_mul', mul_smul', Pi.smul_apply, smul_eq_mul]
      linear_combination
        -(mul (twist (W.degree y.1) (insertion x f)) (insertion y g) post) *
          koszulSign_mul_self (R := R) (W.degree x.1) (W.degree y.1)
    | cons z pre ih =>
      intro post x y
      simp only [List.cons_append, mul_cons, ih (insertion_mem hf z) hg post x y,
        ih (twist_mem hf _) (insertion_mem hg z) post x y, mul_add]

/-- The powers of a formal functional are formal functionals. -/
theorem pow_mem {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) (m : ℕ) :
    pow f m ∈ formalFunctionals W R := by
  induction m with
  | zero => exact one_mem
  | succ m ih => exact mul_mem hf ih

/-- **The exponential of a formal functional is a formal functional.** -/
theorem exp_mem {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) :
    exp f ∈ formalFunctionals W R := by
  have hf₀ : (fun k : List W.Point => if k.length = 0 then 0 else f k) ∈
      formalFunctionals W R := by
    rw [show (fun k : List W.Point => if k.length = 0 then 0 else f k) = f - f [] • one from
      funext fun k => by rcases k with _ | ⟨x, k⟩ <;> simp [one]]
    exact Submodule.sub_mem _ hf (Submodule.smul_mem _ _ one_mem)
  have hF : ∀ N, (∑ m ∈ Finset.range N, algebraMap ℝ R (m.factorial : ℝ)⁻¹ •
      pow (fun k : List W.Point => if k.length = 0 then 0 else f k) m) ∈
        formalFunctionals W R :=
    fun N => Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (pow_mem hf₀ m)
  have he : ∀ l : List W.Point, exp f l = (∑ m ∈ Finset.range (l.length + 1),
      algebraMap ℝ R (m.factorial : ℝ)⁻¹ •
        pow (fun k : List W.Point => if k.length = 0 then 0 else f k) m) l := fun l => by
    simp [exp, Finset.sum_apply, Algebra.smul_def]
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).1 pre post i v v'
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).2.1 pre post i c v
  · simp only [he, List.length_append, List.length_cons]
    exact (hF _).2.2 pre post x y

/-- **The substitution of a formal functional is a formal functional.** -/
theorem comap_mem (L : GradedMap W' W 0) {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) : comap L f ∈ formalFunctionals W' R := by
  refine ⟨fun pre => ?_, fun pre => ?_, fun pre => ?_⟩
  · induction pre generalizing f with
    | nil =>
      intro post i v v'
      simp only [List.nil_append, comap_cons, GradedMap.apply, List.map_map, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      have e : insertion ⟨c.1, c.2 (v + v')⟩ f =
          insertion ⟨c.1, c.2 v⟩ f + insertion ⟨c.1, c.2 v'⟩ f :=
        funext fun m => by
          simp only [insertion, Pi.add_apply, map_add]
          exact hf.1 [] m c.1 _ _
      exact (congrArg (comap L · post) e).trans (congrFun (comap_add L _ _) post)
    | cons x pre ih =>
      intro post i v v'
      simp only [List.cons_append, comap_cons, ← List.sum_map_add]
      exact congrArg List.sum
        (List.map_congr_left fun y _ => ih (insertion_mem hf y) post i v v')
  · induction pre generalizing f with
    | nil =>
      intro post i c v
      simp only [List.nil_append, comap_cons, GradedMap.apply, List.map_map, Algebra.smul_def,
        ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
      have e : insertion ⟨d.1, d.2 (c • v)⟩ f =
          algebraMap ℝ R c • insertion ⟨d.1, d.2 v⟩ f :=
        funext fun m => by
          simp only [insertion, Pi.smul_apply, map_smul, smul_eq_mul, ← Algebra.smul_def]
          exact hf.2.1 [] m d.1 c _
      exact (congrArg (comap L · post) e).trans (congrFun (comap_smul L _ _) post)
    | cons x pre ih =>
      intro post i c v
      simp only [List.cons_append, comap_cons, Algebra.smul_def, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y _ =>
        (ih (insertion_mem hf y) post i c v).trans (Algebra.smul_def c _))
  · induction pre generalizing f with
    | nil =>
      intro post x y
      simp only [List.nil_append, comap_cons, ← List.sum_map_mul_left]
      have hswap : ∀ (A B : List W.Point) (F : W.Point → W.Point → R),
          (A.map fun a => (B.map fun b => F a b).sum).sum =
            (B.map fun b => (A.map fun a => F a b).sum).sum := by
        intro A B F
        induction A with
        | nil => simp
        | cons a A ih => simp [ih, List.sum_map_add]
      rw [hswap (L.apply y)]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      have e : insertion b (insertion a f) =
          koszulSign R (W'.degree x.1) (W'.degree y.1) • insertion a (insertion b f) :=
        funext fun m => by
          have h := hf.2.2 [] m a b
          rw [L.degree_of_mem_apply ha, L.degree_of_mem_apply hb, add_zero, add_zero] at h
          exact h
      rw [e, comap_smul]
      rfl
    | cons z pre ih =>
      intro post x y
      simp only [List.cons_append, comap_cons, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun w _ => ih (insertion_mem hf w) post x y)

end BVBFV
