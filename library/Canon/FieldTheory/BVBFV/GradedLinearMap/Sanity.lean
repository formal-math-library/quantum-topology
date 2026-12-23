import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for linear maps of graded spaces

Between families of vector spaces indexed by the integers they are the families of linear maps that
shift the index.  The composite with a formal function is linear in the images and respects
products.  A derivation obeys the signed Leibniz rule, and an odd one squares to the derivation of
the square.
-/

noncomputable section

namespace BVBFV.GradedLinearMapSanity

variable {W W' : GradedSpace.{0}} {m s s' : ℤ} {F G : List W.Point → ℝ}

/-! ### The maps -/

open Classical in
/-- The component of a map to a homogeneous part in this part. -/
theorem toDegreePart_same {X : Type} [AddCommGroup X] [Module ℝ X] (i : W.Index)
    (h : W.degree i = m) (φ : X →ₗ[ℝ] W.space i) (v : X) :
    toDegreePart i h φ v ⟨i, h⟩ = φ v :=
  DFinsupp.single_eq_same

/-- The graded space of a family `V` of vector spaces, the vectors of `V k` having degree `k`: the
coordinate on `V k` has degree `-k`. -/
@[reducible] def family (V : ℤ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] :
    GradedSpace.{0} where
  Index := ℤ
  space := V
  degree k := -k

/-- **In the degrees of vectors**, the negatives of those of coordinates, the families of linear maps
`V' k → V (k + r)` are the maps that raise the degrees of coordinates by `-r`. -/
theorem exists_equiv_family {V' V : ℤ → Type} [∀ k, AddCommGroup (V' k)] [∀ k, Module ℝ (V' k)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] (r : ℤ) :
    ∃ e : (∀ k, V' k →ₗ[ℝ] V (k + r)) ≃ GradedLinearMap (family V') (family V) (-r),
      ∀ φ k, (e φ).toFun k =
        toDegreePart (W := family V) (k + r) (show -(k + r) = -k + -r by ring) (φ k) := by
  classical
  let F (φ : ∀ k, V' k →ₗ[ℝ] V (k + r)) : GradedLinearMap (family V') (family V) (-r) :=
    ⟨fun k => toDegreePart (W := family V) (k + r) (show -(k + r) = -k + -r by ring) (φ k)⟩
  refine ⟨Equiv.ofBijective F ⟨fun φ φ' h => funext fun k => LinearMap.ext fun v => ?_,
    fun L => ?_⟩, fun _ _ => rfl⟩
  · have h1 := congrArg (fun L : GradedLinearMap (family V') (family V) (-r) =>
      L.toFun k v ⟨k + r, show -(k + r) = -k + -r by ring⟩) h
    exact (toDegreePart_same (W := family V) _ _ (φ k) v).symm.trans
      (h1.trans (toDegreePart_same (W := family V) _ _ (φ' k) v))
  · let φ (k : ℤ) : V' k →ₗ[ℝ] V (k + r) :=
      DirectSum.component ℝ {i : ℤ // -i = -k + -r} (fun i => V i)
        ⟨k + r, show -(k + r) = -k + -r by ring⟩ ∘ₗ L.toFun k
    refine ⟨φ, ?_⟩
    obtain ⟨L⟩ := L
    refine congrArg GradedLinearMap.mk (funext fun k => LinearMap.ext fun v => ?_)
    refine DFinsupp.ext fun i => ?_
    obtain rfl : i = ⟨k + r, show -(k + r) = -k + -r by ring⟩ :=
      Subtype.ext (neg_injective (i.2.trans (show -k + -r = -(k + r) by ring)))
    exact toDegreePart_same (W := family V) _ _ (φ k) v

open Classical in
/-- **A linear map that raises the degrees of coordinates by `r` is a family of linear maps** from the
vectors with coordinates of degree `n` to those with coordinates of degree `n + r`. -/
theorem exists_equiv_degreeParts (W' W : GradedSpace.{0}) (r : ℤ) :
    ∃ e : GradedLinearMap W' W r ≃ ∀ n, W'.degreePart n →ₗ[ℝ] W.degreePart (n + r),
      ∀ L i v, e L (W'.degree i) (toDegreePart i rfl LinearMap.id v) = L.toFun i v := by
  let F (φ : ∀ n, W'.degreePart n →ₗ[ℝ] W.degreePart (n + r)) : GradedLinearMap W' W r :=
    ⟨fun i => φ (W'.degree i) ∘ₗ toDegreePart i rfl LinearMap.id⟩
  have hF : Function.Bijective F := by
    refine ⟨fun φ φ' h => funext fun n => DirectSum.linearMap_ext ℝ ?_, fun L => ?_⟩
    · rintro ⟨i, rfl⟩
      exact congrFun (congrArg GradedLinearMap.toFun h) i
    · let φ (n : ℤ) (i : {i // W'.degree i = n}) : W'.space i.1 →ₗ[ℝ] W.degreePart (n + r) :=
        Eq.mp (congrArg (fun m => (W'.space i.1 →ₗ[ℝ] W.degreePart (m + r))) i.2) (L.toFun i.1)
      exact ⟨fun n => DirectSum.toModule ℝ _ _ (φ n), congrArg GradedLinearMap.mk
        (funext fun i => LinearMap.ext fun v =>
          DirectSum.toModule_lof (φ := φ (W'.degree i)) ℝ ⟨i, rfl⟩ v)⟩
  refine ⟨(Equiv.ofBijective F hF).symm, fun L i v => ?_⟩
  exact LinearMap.congr_fun (congrFun (congrArg GradedLinearMap.toFun
    ((Equiv.ofBijective F hF).apply_symm_apply L)) i) v

/-! ### Sums over the components of an image -/

/-- A property of all vectors of the shifted degree may be used in a sum over the components. -/
theorem sumImage_congr (L : GradedLinearMap W' W s) (x : W'.Point) {g g' : W.Point → ℝ}
    (h : ∀ y : W.Point, W.degree y.1 = W'.degree x.1 + s → g y = g' y) :
    L.sumImage x g = L.sumImage x g' :=
  Finset.sum_congr rfl fun i _ => h ⟨i, _⟩ i.2

theorem sumImage_add (L : GradedLinearMap W' W s) (x : W'.Point) (g g' : W.Point → ℝ) :
    L.sumImage x (fun y => g y + g' y) = L.sumImage x g + L.sumImage x g' :=
  Finset.sum_add_distrib

theorem sumImage_mul (L : GradedLinearMap W' W s) (x : W'.Point) (c : ℝ) (g : W.Point → ℝ) :
    L.sumImage x (fun y => c * g y) = c * L.sumImage x g :=
  (Finset.mul_sum ..).symm

theorem sum_mul_left {ι : Type} (T : Finset ι) (p : ι → List W.Point → ℝ) (g : List W.Point → ℝ)
    (l : List W.Point) : ∑ i ∈ T, mul (p i) g l = mul (fun k => ∑ i ∈ T, p i k) g l := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (congrFun (zero_mul' g) l).symm
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha, ih]
    exact (congrFun (add_mul' _ _ g) l).symm

theorem sum_mul_right {ι : Type} (T : Finset ι) (f : List W.Point → ℝ) (p : ι → List W.Point → ℝ)
    (l : List W.Point) : ∑ i ∈ T, mul f (p i) l = mul f (fun k => ∑ i ∈ T, p i k) l := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (congrFun (mul_zero' f) l).symm
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha, ih]
    exact (congrFun (mul_add' f _ _) l).symm

/-! ### Derivations -/

theorem derivation_nil (L : GradedLinearMap W W s) (F : List W.Point → ℝ) :
    L.derivation F [] = 0 := rfl

theorem derivation_cons (L : GradedLinearMap W W s) (F : List W.Point → ℝ) (x : W.Point)
    (l : List W.Point) :
    L.derivation F (x :: l) = L.sumImage x (fun y => F (y :: l)) +
      koszulSign ℝ s (W.degree x.1) * L.derivation (insertion x F) l := rfl

theorem derivation_add (L : GradedLinearMap W W s) (F G : List W.Point → ℝ) :
    L.derivation (F + G) = L.derivation F + L.derivation G := by
  funext l
  induction l generalizing F G with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    have e : insertion x (F + G) = insertion x F + insertion x G := rfl
    simp only [derivation_cons, e, ih, Pi.add_apply, sumImage_add]
    ring

theorem derivation_smul (L : GradedLinearMap W W s) (c : ℝ) (F : List W.Point → ℝ) :
    L.derivation (c • F) = c • L.derivation F := by
  funext l
  induction l generalizing F with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    have e : insertion x (c • F) = c • insertion x F := rfl
    simp only [derivation_cons, e, ih, Pi.smul_apply, smul_eq_mul, sumImage_mul]
    ring

theorem derivation_twist (L : GradedLinearMap W W s) (a : ℤ) (F : List W.Point → ℝ) :
    L.derivation (twist a F) = koszulSign ℝ a s • twist a (L.derivation F) := by
  funext l
  induction l generalizing F with
  | nil => simp [twist, derivation_nil]
  | cons x l ih =>
    have h : L.sumImage x (fun y => twist a F (y :: l)) =
        koszulSign ℝ a (W.degree x.1) * koszulSign ℝ a s * koszulSign ℝ a (W.listDegree l) *
          L.sumImage x fun y => F (y :: l) := by
      rw [← sumImage_mul]
      exact sumImage_congr L x fun y hy => by
        simp only [twist, listDegree_cons, hy, koszulSign_add_right]
    rw [derivation_cons, h, insertion_twist, derivation_smul, Pi.smul_apply, ih]
    simp only [Pi.smul_apply, smul_eq_mul, twist, derivation_cons, listDegree_cons,
      koszulSign_add_right]
    ring

theorem derivation_mul' (L : GradedLinearMap W W s) (F G : List W.Point → ℝ) :
    L.derivation (mul F G) = mul (L.derivation F) G + mul (twist s F) (L.derivation G) := by
  funext l
  induction l generalizing F G with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    set a := W.degree x.1
    have hD : ∀ p : List W.Point → ℝ, insertion x (L.derivation p) =
        (fun k => L.sumImage x fun y => insertion y p k) +
          koszulSign ℝ s a • L.derivation (insertion x p) :=
      fun p => funext fun k => derivation_cons L p x k
    have hins : insertion x (mul F G) = mul (insertion x F) G + mul (twist a F) (insertion x G) :=
      funext fun k => mul_cons F G x k
    have hsum : L.sumImage x (fun y => mul F G (y :: l)) =
        L.sumImage x (fun y => mul (insertion y F) G l) +
          L.sumImage x fun y => mul (twist (a + s) F) (insertion y G) l := by
      rw [← sumImage_add]
      exact sumImage_congr L x fun y hy => by rw [mul_cons, hy]
    have h1 : L.sumImage x (fun y => mul (insertion y F) G l) =
        mul (fun k => L.sumImage x fun y => insertion y F k) G l := sum_mul_left ..
    have h2 : L.sumImage x (fun y => mul (twist (a + s) F) (insertion y G) l) =
        mul (twist (a + s) F) (fun k => L.sumImage x fun y => insertion y G k) l :=
      sum_mul_right ..
    rw [derivation_cons, hsum, h1, h2, hins, derivation_add, Pi.add_apply, ih, ih,
      derivation_twist, twist_twist]
    simp only [Pi.add_apply]
    rw [mul_cons, mul_cons, hD, hD, insertion_twist, add_mul', mul_add', twist_twist]
    simp only [smul_mul', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [show W.degree x.1 = a from rfl, show s + a = a + s from add_comm s a,
      koszulSign_comm a s]
    linear_combination mul (twist a (L.derivation F)) (insertion x G) l *
      koszulSign_mul_self (R := ℝ) s a

/-- **The signed Leibniz rule** for a function `F` of degree `m`. -/
theorem derivation_mul (L : GradedLinearMap W W s) (hF : HasDegree m F) :
    L.derivation (mul F G) =
      mul (L.derivation F) G + koszulSign ℝ s m • mul F (L.derivation G) := by
  rw [derivation_mul', twist_of_hasDegree hF, smul_mul']

open Classical in
/-- The sum of the values of linear forms is the value of their linear extension on the image. -/
theorem sumImage_eq (L : GradedLinearMap W' W s) (x : W'.Point) (φ : ∀ i, W.space i →ₗ[ℝ] ℝ) :
    L.sumImage x (fun y => φ y.1 y.2) =
      DirectSum.toModule ℝ {i // W.degree i = W'.degree x.1 + s} ℝ (fun i => φ i.1)
        (L.toFun x.1 x.2) :=
  (DFinsupp.sumAddHom_apply (fun i : {i // W.degree i = W'.degree x.1 + s} =>
    (φ i.1).toAddMonoidHom) (L.toFun x.1 x.2)).symm

open Classical in
theorem toModule_toDegreePart {X : Type} [AddCommGroup X] [Module ℝ X] (i : W.Index)
    (h : W.degree i = m) (ψ : X →ₗ[ℝ] W.space i) (φ : ∀ i, W.space i →ₗ[ℝ] ℝ) (v : X) :
    DirectSum.toModule ℝ {i // W.degree i = m} ℝ (fun i => φ i.1) (toDegreePart i h ψ v) =
      φ i (ψ v) :=
  DirectSum.toModule_lof ..

/-- The value of a formal function as a linear form in one entry. -/
def entry (hF : F ∈ formalFunctions W ℝ) (pre post : List W.Point) (i : W.Index) :
    W.space i →ₗ[ℝ] ℝ where
  toFun v := F (pre ++ ⟨i, v⟩ :: post)
  map_add' := hF.1 pre post i
  map_smul' := hF.2.1 pre post i

/-- **A derivation of a formal function of degree `m`** is a formal function, of degree `m - s`. -/
theorem derivation_mem (L : GradedLinearMap W W s) (hF : F ∈ formalFunctions W ℝ) :
    L.derivation F ∈ formalFunctions W ℝ ∧ (HasDegree m F → HasDegree (m - s) (L.derivation F)) := by
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun hm l => ?_⟩
  · induction pre generalizing F with
    | nil =>
      have e (v : W.space i) := sumImage_eq L ⟨i, v⟩ (entry hF [] post)
      have h : insertion ⟨i, v + v'⟩ F = insertion ⟨i, v⟩ F + insertion ⟨i, v'⟩ F :=
        funext fun k => hF.1 [] k i v v'
      simp only [entry, LinearMap.coe_mk, AddHom.coe_mk, List.nil_append] at e
      simp only [List.nil_append, derivation_cons, h, derivation_add, Pi.add_apply, e, map_add]
      ring
    | cons z pre ih =>
      have e : L.sumImage z (fun y => F (y :: (pre ++ ⟨i, v + v'⟩ :: post))) =
          L.sumImage z (fun y => F (y :: (pre ++ ⟨i, v⟩ :: post))) +
            L.sumImage z (fun y => F (y :: (pre ++ ⟨i, v'⟩ :: post))) := by
        rw [← sumImage_add]
        exact sumImage_congr L z fun y _ => hF.1 (y :: pre) post i v v'
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hF z), e]
      ring
  · induction pre generalizing F with
    | nil =>
      have e (v : W.space i) := sumImage_eq L ⟨i, v⟩ (entry hF [] post)
      have h : insertion ⟨i, c • v⟩ F = c • insertion ⟨i, v⟩ F :=
        funext fun k => hF.2.1 [] k i c v
      simp only [entry, LinearMap.coe_mk, AddHom.coe_mk, List.nil_append] at e
      simp only [List.nil_append, derivation_cons, h, derivation_smul, Pi.smul_apply, e, map_smul,
        smul_eq_mul]
      ring
    | cons z pre ih =>
      have e : L.sumImage z (fun y => F (y :: (pre ++ ⟨i, c • v⟩ :: post))) =
          c * L.sumImage z (fun y => F (y :: (pre ++ ⟨i, v⟩ :: post))) := by
        rw [← sumImage_mul]
        exact sumImage_congr L z fun y _ => hF.2.1 (y :: pre) post i c v
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hF z), e, smul_eq_mul]
      ring
  · induction pre generalizing F with
    | nil =>
      have e : ∀ x y : W.Point, L.sumImage x (fun z => F (z :: y :: post)) =
          koszulSign ℝ (W.degree x.1) (W.degree y.1) * koszulSign ℝ s (W.degree y.1) *
            L.sumImage x fun z => insertion y F (z :: post) := fun x y => by
        rw [← sumImage_mul]
        refine sumImage_congr L x fun z hz => (hF.2.2 [] post z y).trans ?_
        rw [hz, koszulSign_add_left]
        rfl
      have h : insertion y (insertion x F) =
          koszulSign ℝ (W.degree x.1) (W.degree y.1) • insertion x (insertion y F) :=
        funext fun k => hF.2.2 [] k x y
      simp only [List.nil_append, derivation_cons, h, derivation_smul, Pi.smul_apply, smul_eq_mul,
        e x y, e y x, koszulSign_comm (W.degree y.1) (W.degree x.1)]
      linear_combination (-(koszulSign ℝ s (W.degree x.1) *
        L.sumImage y fun z => insertion x F (z :: post))) *
          koszulSign_mul_self (R := ℝ) (W.degree x.1) (W.degree y.1)
    | cons z pre ih =>
      have e : L.sumImage z (fun k => F (k :: (pre ++ x :: y :: post))) =
          koszulSign ℝ (W.degree x.1) (W.degree y.1) *
            L.sumImage z fun k => F (k :: (pre ++ y :: x :: post)) := by
        rw [← sumImage_mul]
        exact sumImage_congr L z fun k _ => hF.2.2 (k :: pre) post x y
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hF z), e]
      ring
  · induction l generalizing F m with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro hl
      rw [listDegree_cons] at hl
      have hx : HasDegree (m - W.degree x.1) (insertion x F) := fun k hk =>
        hm (x :: k) (by rw [listDegree_cons]; omega)
      have h0 : L.sumImage x (fun y => F (y :: l)) = L.sumImage x fun _ => 0 :=
        sumImage_congr L x fun y hy => hm _ (by rw [listDegree_cons, hy]; omega)
      rw [derivation_cons, ih (insertion_mem hF x) hx (by omega), h0]
      simpa using sumImage_mul L x 0 fun _ => 0

/-- The Euler field, which sends every vector to itself. -/
def euler (W : GradedSpace.{0}) : GradedLinearMap W W 0 where
  toFun i := toDegreePart i (add_zero _).symm LinearMap.id

open Classical in
/-- A sum over the components of a vector with one component. -/
theorem sumImage_single {R : Type} [CommRing R] (L : GradedLinearMap W' W s) {i : W'.Index}
    {j : W.Index} {h : W.degree j = W'.degree i + s} {φ : W'.space i →ₗ[ℝ] W.space j}
    (hL : L.toFun i = toDegreePart j h φ) (v : W'.space i) {g : W.Point → R} (h0 : g ⟨j, 0⟩ = 0) :
    L.sumImage ⟨i, v⟩ g = g ⟨j, φ v⟩ := by
  simp only [GradedLinearMap.sumImage, hL]
  exact DFinsupp.sum_single_index h0

open Classical in
theorem sumImage_zero {R : Type} [CommRing R] (L : GradedLinearMap W' W s) {i : W'.Index}
    (hL : L.toFun i = 0) (v : W'.space i) (g : W.Point → R) : L.sumImage ⟨i, v⟩ g = 0 := by
  simp only [GradedLinearMap.sumImage, hL]
  exact DFinsupp.sum_zero_index

/-- **Euler's identity**: the derivation of the Euler field counts the letters, whatever their
parity. -/
theorem derivation_euler (hF : F ∈ formalFunctions W ℝ) (l : List W.Point) :
    (euler W).derivation F l = l.length * F l := by
  induction l generalizing F with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    have h : (euler W).sumImage x (fun y => F (y :: l)) = F (x :: l) :=
      sumImage_single (euler W) (φ := LinearMap.id) rfl x.2 (by simpa using hF.2.1 [] l x.1 0 0)
    rw [derivation_cons, ih (insertion_mem hF x), h]
    simp [insertion]
    ring

open Classical in
/-- The composite of two linear vector fields, the first applied first. -/
def composite (L : GradedLinearMap W W s) (L' : GradedLinearMap W W s') :
    GradedLinearMap W W (s + s') where
  toFun i := DirectSum.toModule ℝ {j // W.degree j = W.degree i + s} _ (fun j =>
    DirectSum.toModule ℝ {k // W.degree k = W.degree j.1 + s'} _ (fun k =>
      toDegreePart k.1 (by rw [k.2, j.2, add_assoc]) LinearMap.id) ∘ₗ L'.toFun j.1) ∘ₗ L.toFun i

/-- The images under a composite. -/
theorem sumImage_composite (L : GradedLinearMap W W s) (L' : GradedLinearMap W W s')
    (φ : ∀ i, W.space i →ₗ[ℝ] ℝ) (x : W.Point) :
    (composite L L').sumImage x (fun y => φ y.1 y.2) =
      L.sumImage x fun y => L'.sumImage y fun z => φ z.1 z.2 := by
  classical
  simp only [sumImage_eq L']
  refine (sumImage_eq (composite L L') x φ).trans
    (Eq.trans ?_ (sumImage_eq L x fun j => DirectSum.toModule ℝ
      {k // W.degree k = W.degree j + s'} ℝ (fun k => φ k.1) ∘ₗ L'.toFun j).symm)
  simp only [composite, LinearMap.comp_apply]
  generalize L.toFun x.1 x.2 = u
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun (DirectSum.linearMap_ext ℝ fun j => LinearMap.ext fun v => ?_) u
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
  generalize L'.toFun j.1 v = w
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun (DirectSum.linearMap_ext ℝ fun k => LinearMap.ext fun z => ?_) w
  simp [toDegreePart]

theorem derivation_sum (L : GradedLinearMap W W s) {ι : Type} (T : Finset ι)
    (p : ι → List W.Point → ℝ) (l : List W.Point) :
    L.derivation (fun k => ∑ i ∈ T, p i k) l = ∑ i ∈ T, L.derivation (p i) l := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : L.derivation (0 : List W.Point → ℝ) l = 0 := by
      simpa using congrFun (derivation_smul L 0 0) l
    exact h
  | insert a T ha ih =>
    have h : (fun k => ∑ i ∈ insert a T, p i k) = p a + fun k => ∑ i ∈ T, p i k :=
      funext fun k => Finset.sum_insert ha
    rw [h, derivation_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- A product of two derivations on a longer list. -/
theorem derivation_derivation_cons (L : GradedLinearMap W W s) (L' : GradedLinearMap W W s')
    (hF : F ∈ formalFunctions W ℝ) (x : W.Point) (l : List W.Point) :
    L.derivation (L'.derivation F) (x :: l) =
      (composite L L').sumImage x (fun y => F (y :: l)) +
        koszulSign ℝ s' (W.degree x.1 + s) * L.sumImage x (fun y => L'.derivation (insertion y F) l) +
        koszulSign ℝ s (W.degree x.1) * L'.sumImage x (fun y => L.derivation (insertion y F) l) +
        koszulSign ℝ s (W.degree x.1) * koszulSign ℝ s' (W.degree x.1) *
          L.derivation (L'.derivation (insertion x F)) l := by
  have h1 : L.sumImage x (fun y => L'.derivation F (y :: l)) =
      L.sumImage x (fun y => L'.sumImage y fun z => F (z :: l)) +
        koszulSign ℝ s' (W.degree x.1 + s) *
          L.sumImage x fun y => L'.derivation (insertion y F) l := by
    rw [← sumImage_mul, ← sumImage_add]
    exact sumImage_congr L x fun y hy => by rw [derivation_cons, hy]
  have h2 : insertion x (L'.derivation F) = (fun k => L'.sumImage x fun y => insertion y F k) +
      koszulSign ℝ s' (W.degree x.1) • L'.derivation (insertion x F) :=
    funext fun k => derivation_cons L' F x k
  have h3 : L.derivation (fun k => L'.sumImage x fun y => insertion y F k) l =
      L'.sumImage x fun y => L.derivation (insertion y F) l := derivation_sum L ..
  have h4 := sumImage_composite L L' (entry hF [] l) x
  simp only [entry, LinearMap.coe_mk, AddHom.coe_mk, List.nil_append] at h4
  rw [derivation_cons, h1, h2, derivation_add, Pi.add_apply, h3, derivation_smul, h4,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The derivations are closed under the graded commutator**, which is the derivation of the
graded commutator of the vector fields; so an odd derivation squares to that of the square. -/
theorem derivation_commutator (L : GradedLinearMap W W s) (L' : GradedLinearMap W W s')
    (hF : F ∈ formalFunctions W ℝ) :
    L.derivation (L'.derivation F) - koszulSign ℝ s s' • L'.derivation (L.derivation F) =
        (composite L L').derivation F - koszulSign ℝ s s' • (composite L' L).derivation F ∧
      (Odd s → L.derivation (L.derivation F) = (composite L L).derivation F) := by
  have key {s s' : ℤ} (L : GradedLinearMap W W s) (L' : GradedLinearMap W W s') :
      L.derivation (L'.derivation F) - koszulSign ℝ s s' • L'.derivation (L.derivation F) =
        (composite L L').derivation F - koszulSign ℝ s s' • (composite L' L).derivation F := by
    funext l
    induction l generalizing F with
    | nil => simp [derivation_nil]
    | cons x l ih =>
      have h := ih (insertion_mem hF x)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [derivation_derivation_cons L L' hF, derivation_derivation_cons L' L hF, derivation_cons,
        derivation_cons]
      simp only [koszulSign_add_right, koszulSign_add_left, koszulSign_comm s' s]
      linear_combination (koszulSign ℝ s (W.degree x.1) * koszulSign ℝ s' (W.degree x.1)) * h -
        (koszulSign ℝ s (W.degree x.1) * L'.sumImage x fun y => L.derivation (insertion y F) l) *
          koszulSign_mul_self (R := ℝ) s s'
  refine ⟨key L L', fun hs => ?_⟩
  have h := key L L
  have hsign : koszulSign ℝ s s = -1 := by simp [koszulSign, Int.negOnePow_odd _ (hs.mul hs)]
  rw [hsign] at h
  funext l
  have h' := congrFun h l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
  linarith

theorem derivation_zero (L : GradedLinearMap W W s) (hL : ∀ i, L.toFun i = 0)
    (F : List W.Point → ℝ) : L.derivation F = 0 := by
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons, ih, sumImage_zero L (hL x.1) x.2]
    simp

/-- **The differential of a cochain complex** `V` is a vector field of odd degree, and the derivation
that it gives squares to zero. -/
theorem derivation_differential {V : ℤ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (d : ∀ k, V k →ₗ[ℝ] V (k + 1)) (hd : ∀ k v, d (k + 1) (d k v) = 0)
    {F : List (family V).Point → ℝ} (hF : F ∈ formalFunctions (family V) ℝ) :
    let L : GradedLinearMap (family V) (family V) (-1) :=
      ⟨fun k => toDegreePart (W := family V) (k + 1) (show -(k + 1) = -k + -1 by ring) (d k)⟩
    L.derivation (L.derivation F) = 0 := by
  intro L
  rw [(derivation_commutator L L hF).2 (by decide)]
  refine derivation_zero _ (fun k => LinearMap.ext fun v => ?_) F
  have h : L.toFun (k + 1) (d k v) = 0 := by
    show toDegreePart (W := family V) (k + 1 + 1) _ (d (k + 1)) (d k v) = 0
    rw [toDegreePart, LinearMap.comp_apply, hd, map_zero]
  simp only [composite, LinearMap.comp_apply]
  erw [DirectSum.toModule_lof]
  rw [LinearMap.comp_apply]
  erw [h]
  rw [map_zero, LinearMap.zero_apply]

/-! ### Composites -/

theorem comap_cons (L : GradedLinearMap W' W 0) (F : List W.Point → ℝ) (x : W'.Point)
    (l : List W'.Point) :
    L.comap F (x :: l) = L.sumImage x fun y => L.comap (insertion y F) l := rfl

/-- **The composite with a linear map**: where it sends each part to one part, the value on a list is
that of the function on the list of the images. -/
theorem comap_apply (L : GradedLinearMap W' W 0) (hF : F ∈ formalFunctions W ℝ)
    (τ : W'.Index → W.Index) (hτ : ∀ i, W.degree (τ i) = W'.degree i + 0)
    (φ : ∀ i, W'.space i →ₗ[ℝ] W.space (τ i)) (hL : ∀ i, L.toFun i = toDegreePart (τ i) (hτ i) (φ i))
    (l : List W'.Point) :
    L.comap F l = F (l.map fun x => ⟨τ x.1, φ x.1 x.2⟩) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [comap_cons, sumImage_single L (hL x.1) x.2, ih (insertion_mem hF _)]
    · rfl
    · rw [ih (insertion_mem hF _)]
      simpa [insertion] using hF.2.1 [] (l.map fun x => ⟨τ x.1, φ x.1 x.2⟩) (τ x.1) 0 0

theorem comap_add (L : GradedLinearMap W' W 0) (F G : List W.Point → ℝ) :
    L.comap (F + G) = L.comap F + L.comap G := by
  funext l
  induction l generalizing F G with
  | nil => rfl
  | cons x l ih =>
    have e (y : W.Point) : insertion y (F + G) = insertion y F + insertion y G := rfl
    simp only [comap_cons, e, ih, Pi.add_apply, sumImage_add]

theorem comap_smul (L : GradedLinearMap W' W 0) (c : ℝ) (F : List W.Point → ℝ) :
    L.comap (c • F) = c • L.comap F := by
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have e (y : W.Point) : insertion y (c • F) = c • insertion y F := rfl
    simp only [comap_cons, e, ih, Pi.smul_apply, smul_eq_mul, sumImage_mul]

theorem comap_twist (L : GradedLinearMap W' W 0) (a : ℤ) (F : List W.Point → ℝ) :
    L.comap (twist a F) = twist a (L.comap F) := by
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [comap_cons, twist, comap_cons, ← sumImage_mul]
    refine sumImage_congr L x fun y hy => ?_
    rw [insertion_twist, comap_smul, Pi.smul_apply, ih, hy, add_zero, smul_eq_mul, twist,
      listDegree_cons, koszulSign_add_right]
    ring

/-- **The composite with a linear map respects products.** -/
theorem comap_mul (L : GradedLinearMap W' W 0) (F G : List W.Point → ℝ) :
    L.comap (mul F G) = mul (L.comap F) (L.comap G) := by
  funext l
  induction l generalizing F G with
  | nil => simp [GradedLinearMap.comap]
  | cons x l ih =>
    have hins : ∀ p : List W.Point → ℝ, insertion x (L.comap p) =
        fun k => L.sumImage x fun y => L.comap (insertion y p) k := fun p => rfl
    have h1 : L.sumImage x (fun y => mul (L.comap (insertion y F)) (L.comap G) l) =
        mul (fun k => L.sumImage x fun y => L.comap (insertion y F) k) (L.comap G) l :=
      sum_mul_left ..
    have h2 : L.sumImage x (fun y => mul (twist (W'.degree x.1) (L.comap F))
          (L.comap (insertion y G)) l) =
        mul (twist (W'.degree x.1) (L.comap F))
          (fun k => L.sumImage x fun y => L.comap (insertion y G) k) l := sum_mul_right ..
    rw [comap_cons, mul_cons, hins, hins, ← h1, ← h2, ← sumImage_add]
    refine sumImage_congr L x fun y hy => ?_
    have e : insertion y (mul F G) = mul (insertion y F) G +
        mul (twist (W'.degree x.1) F) (insertion y G) := funext fun k => by
      refine (mul_cons F G y k).trans ?_
      rw [hy, add_zero]
      rfl
    rw [e, comap_add, Pi.add_apply, ih, ih, comap_twist]

/-! ### Lines -/

/-- Lines with the given degrees. -/
@[reducible] def lines {n : ℕ} (d : Fin n → ℤ) : GradedSpace.{0} where
  Index := Fin n
  space _ := ℝ
  degree := d

/-- The basis vector of a line. -/
@[reducible] def unit {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : (lines d).Point := ⟨i, (1 : ℝ)⟩

/-- The coordinate on a line. -/
def coord {n : ℕ} (d : Fin n → ℤ) (i : Fin n) : List (lines d).Point → ℝ
  | [⟨j, v⟩] => if j = i then v else 0
  | _ => 0

theorem koszulSign_eq (a b : ℤ) : koszulSign ℝ a b = if Odd (a * b) then -1 else 1 := by
  rcases Int.even_or_odd (a * b) with h | h
  · simp [koszulSign, Int.negOnePow_even _ h, Int.not_odd_iff_even.2 h]
  · simp [koszulSign, Int.negOnePow_odd _ h, h]

/-- A line of degree `a` has a map other than zero to one of degree `b` just if it raises degrees by
`b - a`. -/
theorem exists_map_iff (a b s : ℤ) :
    (∃ (L : GradedLinearMap (lines ![a]) (lines ![b]) s) (g : (lines ![b]).Point → ℝ),
      L.sumImage (unit ![a] 0) g ≠ 0) ↔ b = a + s := by
  constructor
  · rintro ⟨L, g, hL⟩
    by_contra h
    refine hL ((sumImage_congr L _ (g' := fun _ => 0) fun y hy => ?_).trans
      (by simpa using sumImage_mul L (unit ![a] 0) 0 fun _ => 0))
    obtain ⟨i, v⟩ := y
    fin_cases i
    exact absurd hy (by simpa using h)
  · rintro rfl
    let L : GradedLinearMap (lines ![a]) (lines ![a + s]) s :=
      ⟨fun i => toDegreePart (W := lines ![a + s]) 0 (by fin_cases i; rfl) LinearMap.id⟩
    refine ⟨L, fun y => y.2, fun h => one_ne_zero (α := ℝ) ?_⟩
    exact (sumImage_single L (i := 0) rfl (1 : ℝ) (g := fun y => (y.2 : ℝ)) rfl).symm.trans h

/-- The diagonal of the plane. -/
def diagonal : GradedLinearMap (lines ![0]) (lines ![0, 0]) 0 where
  toFun i := toDegreePart (W := lines ![0, 0]) 0 (by fin_cases i; rfl) LinearMap.id +
    toDegreePart (W := lines ![0, 0]) 1 (by fin_cases i; rfl) LinearMap.id

/-- The coordinate on a line as a linear form. -/
def coordForm {n : ℕ} (d : Fin n → ℤ) (i j : Fin n) : (lines d).space j →ₗ[ℝ] ℝ :=
  if j = i then LinearMap.id else 0

theorem coord_single {n : ℕ} (d : Fin n → ℤ) (i : Fin n) (y : (lines d).Point) :
    coord d i [y] = coordForm d i y.1 y.2 := by
  obtain ⟨j, v⟩ := y
  by_cases h : j = i <;> simp [coord, coordForm, h]

/-- On the diagonal of the plane both coordinates are that of the line, and their product is its
square, with the second derivative two. -/
theorem comap_diagonal :
    (∀ i, diagonal.comap (coord ![0, 0] i) = coord ![0] 0) ∧
      diagonal.comap (mul (coord ![0, 0] 0) (coord ![0, 0] 1)) [unit ![0] 0, unit ![0] 0] = 2 := by
  have h (i : Fin 2) : diagonal.comap (coord ![0, 0] i) = coord ![0] 0 := by
    funext l
    rcases l with _ | ⟨⟨j, v⟩, _ | ⟨z, l⟩⟩
    · rfl
    · classical
      refine (sumImage_congr diagonal ⟨j, v⟩ fun y _ => coord_single ![0, 0] i y).trans
        ((sumImage_eq diagonal ⟨j, v⟩ (coordForm ![0, 0] i)).trans ?_)
      obtain rfl : j = 0 := Subsingleton.elim ..
      refine (map_add _ _ _).trans ((congrArg₂ (· + ·)
        (toModule_toDegreePart (W := lines ![0, 0]) (0 : Fin 2) _ LinearMap.id _ (v : ℝ))
        (toModule_toDegreePart (W := lines ![0, 0]) (1 : Fin 2) _ LinearMap.id _ (v : ℝ))).trans ?_)
      fin_cases i <;> simp [coord, coordForm]
    · have h0 (y : (lines ![0, 0]).Point) (y' : (lines ![0, 0]).Point) :
          insertion y' (insertion y (coord ![0, 0] i)) = (0 : ℝ) • 0 := by
        funext k
        simp [insertion, coord]
      rw [comap_cons]
      refine (sumImage_congr diagonal ⟨j, v⟩ (g' := fun _ => 0) fun y _ => ?_).trans
        (show _ = (0 : ℝ) by simpa using sumImage_mul diagonal ⟨j, v⟩ 0 fun _ => 0)
      rw [comap_cons]
      refine (sumImage_congr diagonal z (g' := fun _ => 0) fun y' _ => ?_).trans
        (by simpa using sumImage_mul diagonal z 0 fun _ => 0)
      rw [h0, comap_smul]
      simp
  refine ⟨h, ?_⟩
  rw [comap_mul, h, h]
  norm_num [mul, splits, coord, unit, koszulSign, GradedSpace.listDegree]

/-- The vector field sending the coordinate on the second line, of degree zero, to the one on
the first, of degree one. -/
def shift : GradedLinearMap (lines ![1, 0, 1]) (lines ![1, 0, 1]) (-1) where
  toFun
    | 0 => toDegreePart (W := lines ![1, 0, 1]) 1 (by simp) LinearMap.id
    | 1 => 0
    | 2 => 0

/-- The derivation of an odd vector field `D` with `D x = θ` gives `D (x ξ) = θ ξ` and
`D (ξ x) = - ξ θ`, and `D (x ^ 2) = 2 x θ`: moving it past an entry costs a sign just if the entry is
odd. -/
theorem derivation_shift :
    shift.derivation (mul (coord ![1, 0, 1] 1) (coord ![1, 0, 1] 2))
      [unit ![1, 0, 1] 0, unit ![1, 0, 1] 2] = 1 ∧
    shift.derivation (mul (coord ![1, 0, 1] 2) (coord ![1, 0, 1] 1))
      [unit ![1, 0, 1] 2, unit ![1, 0, 1] 0] = -1 ∧
    shift.derivation (mul (coord ![1, 0, 1] 1) (coord ![1, 0, 1] 1))
      [unit ![1, 0, 1] 1, unit ![1, 0, 1] 0] = 2 := by
  have h0 (g : (lines ![1, 0, 1]).Point → ℝ) (h : g ⟨1, (0 : ℝ)⟩ = 0) :
      shift.sumImage (unit ![1, 0, 1] 0) g = g (unit ![1, 0, 1] 1) :=
    sumImage_single shift (i := 0) (j := 1) (φ := LinearMap.id) rfl (1 : ℝ) h
  have h1 (g : (lines ![1, 0, 1]).Point → ℝ) : shift.sumImage (unit ![1, 0, 1] 1) g = 0 :=
    sumImage_zero shift (i := 1) rfl (1 : ℝ) g
  have h2 (g : (lines ![1, 0, 1]).Point → ℝ) : shift.sumImage (unit ![1, 0, 1] 2) g = 0 :=
    sumImage_zero shift (i := 2) rfl (1 : ℝ) g
  refine ⟨?_, ?_, ?_⟩
  · rw [derivation_cons, derivation_cons, h0, h2] <;>
      simp [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree, derivation_nil]
  · rw [derivation_cons, derivation_cons, h0, h2] <;>
      simp [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree, derivation_nil,
        insertion]
  · rw [derivation_cons, derivation_cons, h0, h1] <;>
      norm_num [mul, splits, coord, unit, koszulSign_eq, GradedSpace.listDegree, derivation_nil,
        insertion]

end BVBFV.GradedLinearMapSanity

end
