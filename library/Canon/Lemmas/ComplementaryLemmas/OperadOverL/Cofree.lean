import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeSpectrum

/-!
# The cofree spectrum of a commutative monoid as an algebra over every operad

For a commutative monoid with zero `M` the functions `V^⊥ → M` form a spectrum, with indiscrete
levels. Every operad over the linear isometries operad acts on it: an operation over the isometry
`c : Uⁿ → U` sends `(f₁, …, fₙ)` to the function with the value `f₁(a₁) ⋯ fₙ(aₙ)` at `c(a₁, …, aₙ)`,
zero off the image of `c`.

## Main results

* `ComplementaryLemmas.OperadOverL.cofreeAction`: the action.
* `ComplementaryLemmas.OperadOverL.cofreeMul_apply`: its values.
-/

universe u v w

open CategoryTheory CoordinateFree FoundationalLemmas.CofreeMonoid OnePoint
open CoordinateFree.IndexingSet (imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.OperadOverL

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {M : Type v}
  [CommMonoidWithZero M] {n : ℕ}

/-- A vector of `Uⁿ` with image orthogonal to the image of `V₁ ⊕ ⋯ ⊕ Vₙ` has coordinates orthogonal
to the `Vᵢ`. -/
theorem apply_mem_orthogonal_iff (c : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)
    (V : Fin n → (IndexingSet.univ : IndexingSet U)) (a : PiLp 2 fun _ : Fin n => U) :
    c a ∈ (imageLevel c V).1ᗮ ↔ ∀ i, a i ∈ (V i).1ᗮ := by
  classical
  constructor
  · intro h i v hv
    let y : ∀ j, (V j).1 := Pi.single i ⟨v, hv⟩
    have hy : inner ℝ (toLp 2 fun j => (y j : U)) a = (0 : ℝ) :=
      (c.toLinearIsometry.inner_map_map _ a).symm.trans
        (h _ (Submodule.mem_map_of_mem (f := c.toLinearIsometry.toLinearMap) ⟨y, rfl⟩))
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ i) h] at hy
    · simpa [y] using hy
    · simp [y, Pi.single_eq_of_ne hj]
  · rintro h _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine (c.toLinearIsometry.inner_map_map _ a).trans ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => h i _ (y i).2

variable {c : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U}
  {V : Fin n → (IndexingSet.univ : IndexingSet U)} {W : (IndexingSet.univ : IndexingSet U)}

/-- The product of functions over the isometry `c`: `f₁(a₁) ⋯ fₙ(aₙ)` at `c(a₁, …, aₙ)`, and zero
off the image of `c`. -/
def cofreeMul (hW : W.1 = (imageLevel c V).1) (x : ∀ i, Level M (V i)) : Level M W where
  val := Function.extend c (fun a => ∏ i, (x i).val (a i)) 0
  eq_zero z hz := by
    by_cases h : ∃ a, c a = z
    · obtain ⟨a, rfl⟩ := h
      rw [c.toLinearIsometry.injective.extend_apply]
      rw [hW, apply_mem_orthogonal_iff] at hz
      push Not at hz
      obtain ⟨i, hi⟩ := hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((x i).eq_zero _ hi)
    · exact extend_eq_zero _ h

/-- The value of the product on the image of the isometry. -/
theorem cofreeMul_apply (hW : W.1 = (imageLevel c V).1) (x : ∀ i, Level M (V i))
    (a : PiLp 2 fun _ : Fin n => U) : (cofreeMul hW x).val (c a) = ∏ i, (x i).val (a i) :=
  c.toLinearIsometry.injective.extend_apply (fun a => ∏ i, (x i).val (a i)) 0 a

/-- The value of the product off the image of the isometry. -/
theorem cofreeMul_of_notMem (hW : W.1 = (imageLevel c V).1) (x : ∀ i, Level M (V i)) {z : U}
    (hz : ¬∃ a, c a = z) : (cofreeMul hW x).val z = 0 :=
  extend_eq_zero (fun a : PiLp 2 fun _ : Fin n => U => ∏ i, (x i).val (a i)) hz

/-- A function is the product if it has its values on the image of the isometry, and is zero off the
image. -/
theorem eq_cofreeMul (hW : W.1 = (imageLevel c V).1) (x : ∀ i, Level M (V i)) {f : Level M W}
    (h : ∀ a, f.val (c a) = ∏ i, (x i).val (a i)) (h0 : ∀ z, (¬∃ a, c a = z) → f.val z = 0) :
    f = cofreeMul hW x := by
  refine Level.ext (funext fun z => ?_)
  by_cases hz : ∃ a, c a = z
  · obtain ⟨a, rfl⟩ := hz
    rw [h, cofreeMul_apply]
  · rw [h0 z hz, cofreeMul_of_notMem hW x hz]

/-- The product of translated functions is the translated product. -/
theorem cofreeMul_shift {V' : Fin n → (IndexingSet.univ : IndexingSet U)}
    {W' : (IndexingSet.univ : IndexingSet U)} (hW : W.1 = (imageLevel c V).1)
    (hW' : W'.1 = (imageLevel c V').1) (x : ∀ i, Level M (V i)) (a : Fin n → U) :
    cofreeMul hW' (fun i => (x i).shift (V' i) (a i)) =
      (cofreeMul hW x).shift W' (c (toLp 2 a)) := by
  refine (eq_cofreeMul hW' _ (fun z => ?_) fun z hz => ?_).symm
  · by_cases hz : c z ∈ W'.1ᗮ
    · rw [Level.shift_val_of_mem _ hz, ← map_add, cofreeMul_apply]
      rw [hW', apply_mem_orthogonal_iff] at hz
      exact Finset.prod_congr rfl fun i _ => (Level.shift_val_of_mem _ (hz i)).symm
    · rw [Level.shift_val_of_notMem _ hz]
      rw [hW', apply_mem_orthogonal_iff] at hz
      push Not at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) ((x i).shift_val_of_notMem hi)).symm
  · by_cases hz' : z ∈ W'.1ᗮ
    · rw [Level.shift_val_of_mem _ hz']
      refine cofreeMul_of_notMem hW x ?_
      rintro ⟨y, hy⟩
      refine hz ⟨y - toLp 2 a, ?_⟩
      rw [map_sub, hy, add_sub_cancel_left]
    · exact Level.shift_val_of_notMem _ hz'

variable (M) in
/-- The maps `C(n) ⋉ E^(n) → E` of the cofree spectrum `E` of a commutative monoid with zero. -/
def cofreeFamily (C : OperadOverL.{u, w} U) (n : ℕ) :
    SmashFamily (C.aug n) (fun _ => (spectrum (U := U) M).obj) (spectrum M).obj where
  map _ _ _ hW x := cofreeMul hW x
  map_base t V W hW x i hi := by
    refine (eq_cofreeMul hW x (f := Level.zero W) (fun a => ?_) fun _ _ => rfl).symm
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    exact congrArg (fun f : Level M (V i) => f.val (a i)) hi
  map_structureMap t V V' hV W W' hW hW' h x a b hb :=
    (cofreeMul_shift hW hW' x fun i => (a i : U)).trans
      (congrArg ((cofreeMul hW x).shift W') hb.symm)
  continuous_map _ _ _ _ _ _ _ _ _ := continuous_top

variable (M) in
/-- The cofree spectrum of a commutative monoid with zero is an algebra over every operad over the
linear isometries operad. -/
def cofreeAction (C : OperadOverL.{u, w} U) : C.Action (spectrum (U := U) M) where
  family := cofreeFamily M C
  map_act {n} c σ V W hW hW' x := by
    refine eq_cofreeMul hW x (fun a => ?_) fun z hz => ?_
    · have h : C.aug n c a = C.aug n (C.act c σ) (toLp 2 fun i => a (σ i)) := by
        rw [C.aug_act]
        exact congrArg (C.aug n c) (PiLp.ext fun i => congrArg a.ofLp (σ.apply_symm_apply i).symm)
      rw [h]
      exact (cofreeMul_apply hW' (fun i => x (σ i)) _).trans
        (Equiv.prod_comp σ fun i => Level.val (x i) (a i))
    · refine cofreeMul_of_notMem hW' (fun i => x (σ i)) ?_
      rintro ⟨a, rfl⟩
      refine hz ⟨toLp 2 fun i => a (σ.symm i), ?_⟩
      rw [C.aug_act]
      rfl
  map_one V hV x := by
    refine (eq_cofreeMul hV (fun _ => x) (fun a => ?_) fun z hz => ?_).symm
    · rw [C.aug_one]
      exact (Fin.prod_univ_one fun i => Level.val x (a i)).symm
    · exact absurd ⟨toLp 2 fun _ => z, C.aug_one _⟩ hz
  map_comp {k} js c d V V' W hV hW hW' x := by
    refine (eq_cofreeMul hW' x (fun a => ?_) fun z hz => ?_).symm
    · rw [C.aug_comp]
      refine (cofreeMul_apply hW _ _).trans ?_
      refine (Finset.prod_congr rfl fun i _ => cofreeMul_apply (hV i) _ _).trans ?_
      refine (Fintype.prod_sigma fun s : Σ i, Fin (js i) =>
        Level.val (x (finSigmaFinEquiv s)) (a (finSigmaFinEquiv s))).symm.trans ?_
      exact Equiv.prod_comp finSigmaFinEquiv fun m => Level.val (x m) (a m)
    · by_cases h : ∃ b, C.aug k c b = z
      · obtain ⟨b, rfl⟩ := h
        refine (cofreeMul_apply hW _ b).trans ?_
        have : ∃ i, ¬∃ y, C.aug (js i) (d i) y = b i := by
          by_contra hn
          push Not at hn
          choose y hy using hn
          refine hz ⟨toLp 2 fun m => y (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2, ?_⟩
          rw [C.aug_comp]
          refine congrArg (C.aug k c) (PiLp.ext fun i => Eq.trans ?_ (hy i))
          exact congrArg (C.aug (js i) (d i)) (PiLp.ext fun l => congrArg
            (fun s : Σ i, Fin (js i) => y s.1 s.2) (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩))
        obtain ⟨i, hi⟩ := this
        exact Finset.prod_eq_zero (Finset.mem_univ i) (cofreeMul_of_notMem (hV i) _ hi)
      · exact cofreeMul_of_notMem hW _ h

end ComplementaryLemmas.OperadOverL
