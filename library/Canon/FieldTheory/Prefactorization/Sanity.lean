/-
Tests of prefactorization algebras and of their products of finite families.
-/
import Canon.FieldTheory.Prefactorization
import Canon.Models.FieldTheory.MonoidAlgebraPrefactorization
import Canon.Models.FieldTheory.SubmodulePrefactorization
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Sanity checks for prefactorization algebras

The Koszul complex on two odd variables, placed constantly on every open, is a prefactorization
algebra in which the signs of the Leibniz rule and of the symmetry both matter. The products of
finite families specialise to the extension maps and the binary products and do not depend on
their bracketing. For an algebra of a monoid the products of intervals of the line are the
products of the algebra, taken from left to right, and need not commute.
-/

namespace PrefactorizationAlgebra.Sanity

open CategoryTheory TopologicalSpace

noncomputable section

universe v u w

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} R X)

/-- The product of one open is the extension map. -/
theorem prod_single {U : Fin 1 → Opens X} {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin 1 → ℤ}
    (hr : ∑ i, p i = p 0) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a = (F.extend (hU 0)).f (p 0) (a 0) := by
  have e0 : (⨆ i : Fin 0, U i.succ) = ⊥ := iSup_of_empty _
  have key : ∀ (E : Opens X) (e : E = ⊥) (hE : E ≤ W) (hd : Disjoint (U 0) E) (s : ℤ)
      (hs : 0 = s) (hps : p 0 + s = p 0),
      F.mul (hU 0) hE hd hps (a 0)
        ((F.extend (bot_le (a := E))).f s (((F.obj ⊥).XIsoOfEq hs).hom F.one)) =
        (F.extend (hU 0)).f (p 0) (a 0) := by
    rintro E rfl hE hd s rfl hps
    simp only [F.extend_refl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    rw [F.mul_comm, mul_zero, Int.negOnePow_zero, one_smul]
    exact F.one_mul (hU 0) (a 0)
  simp only [prod]
  exact key _ e0 _ _ _ (by simp) _

/-- The unit is an identity: inside one open its product with an element is the element. -/
theorem one_mul_self {U : Opens X} {p : ℤ} (a : (F.obj U).X p) :
    F.mul bot_le le_rfl disjoint_bot_left (zero_add p) F.one a = a := by
  rw [F.one_mul, F.extend_refl]
  rfl

/-- The unit is closed, because the products are chain maps. -/
theorem d_one_eq_zero : (F.obj ⊥).d 0 1 F.one = 0 :=
  F.d_one

/-- The product of two disjoint opens is natural in the target. -/
theorem prod_extend {k : ℕ} {U : Fin k → Opens X} {W W' : Opens X} (hU : ∀ i, U i ≤ W)
    (hW : W ≤ W') (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    (F.extend hW).f r (F.prod U hU h hr a) =
      F.prod U (fun i => (hU i).trans hW) h hr a := by
  cases k with
  | zero =>
    simp only [prod]
    rw [← F.extend_trans bot_le hW]
    simp
  | succ k =>
    simp only [prod]
    exact F.extend_mul _ _ _ _ _ _ _

theorem prod_degree {k : ℕ} {U : Fin k → Opens X} {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r s : ℤ}
    (hr : ∑ i, p i = r) (e : r = s) (a : ∀ i, (F.obj (U i)).X (p i)) :
    ((F.obj W).XIsoOfEq e).hom (F.prod U hU h hr a) = F.prod U hU h (hr.trans e) a := by
  subst e
  simp

/-- The product of a pair of opens is the binary product, first factor on the left. -/
theorem prod_pair {U : Fin 2 → Opens X} {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin 2 → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (hr' : p 0 + p 1 = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a = F.mul (hU 0) (hU 1) (h (by decide)) hr' (a 0) (a 1) := by
  have key : ∀ (Y : Opens X) (hY : Y ≤ W) (h1 : U 1 ≤ Y) (hd : Disjoint (U 0) Y) (s : ℤ)
      (hs : p 0 + s = r) (e : s = p 1) (z : (F.obj Y).X s)
      (_ : (((F.obj Y).XIsoOfEq e).hom) z = (F.extend h1).f (p 1) (a 1)),
      F.mul (hU 0) hY hd hs (a 0) z = F.mul (hU 0) (hU 1) (h (by decide)) hr' (a 0) (a 1) := by
    intro Y hY h1 hd s hs e z hz
    subst e
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq] at hz
    subst hz
    have h0 : a 0 = (F.extend (le_refl (U 0))).f (p 0) (a 0) := by simp [F.extend_refl]
    conv_lhs => rw [h0]
    exact F.mul_extend _ _ _ _ _ _ _ _
  have hs : (∑ i : Fin 1, p i.succ) = p 1 := by simp
  rw [prod.eq_def]
  refine key _ _ (le_iSup (fun i : Fin 1 => U i.succ) 0) _ _ _ hs _ ?_
  have h1 := prod_single F (U := fun i => U i.succ) (W := ⨆ i : Fin 1, U i.succ)
    (fun i => le_iSup (fun j : Fin 1 => U j.succ) i)
    (fun _ _ hij => h fun e => hij (Fin.succ_injective _ e)) (p := fun i => p i.succ) (by simp)
    (fun i => a i.succ)
  exact (prod_degree F _ _ _ hs _).trans h1

/-- The product of a family is that of its first member with the product of the others, formed in
any open that contains them and is disjoint from the first. -/
theorem prod_succ {k : ℕ} {U : Fin (k + 1) → Opens X} {W S : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) (hS : ∀ i : Fin k, U i.succ ≤ S) (hSW : S ≤ W)
    (hd : Disjoint (U 0) S) {p : Fin (k + 1) → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a = F.mul (hU 0) hSW hd ((Fin.sum_univ_succ p).symm.trans hr) (a 0)
      (F.prod (fun i : Fin k => U i.succ) hS
        (fun _ _ hij => h fun e => hij (Fin.succ_injective _ e)) rfl fun i => a i.succ) := by
  have h0 : a 0 = (F.extend (le_refl (U 0))).f (p 0) (a 0) := by simp [F.extend_refl]
  refine Eq.trans ?_ (congrArg (F.mul (hU 0) hSW hd _ (a 0))
    (prod_extend F (fun i => le_iSup (fun j : Fin k => U j.succ) i) (iSup_le hS) _ _ _))
  conv_rhs => rw [h0]
  refine Eq.trans ?_ (F.mul_extend (le_refl (U 0)) (iSup_le hS) (hU 0) hSW hd _ _ _).symm
  rw [prod.eq_def]

/-- The product of three opens can be bracketed to the left in any intermediate open. -/
theorem prod_three {U : Fin 3 → Opens X} {W S : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) (h0 : U 0 ≤ S) (h1 : U 1 ≤ S) (hSW : S ≤ W)
    (hd : Disjoint S (U 2)) {p : Fin 3 → ℤ} {s r : ℤ} (hs : p 0 + p 1 = s) (hr : ∑ i, p i = r)
    (hr' : s + p 2 = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a =
      F.mul hSW (hU 2) hd hr' (F.mul h0 h1 (h (by decide)) hs (a 0) (a 1)) (a 2) := by
  have hT : ∀ i : Fin 2, U i.succ ≤ U 1 ⊔ U 2 := fun i => by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hd' : Disjoint (U 0) (U 1 ⊔ U 2) :=
    disjoint_sup_right.2 ⟨h (by decide), h (by decide)⟩
  rw [prod_succ F hU h hT (sup_le (hU 1) (hU 2)) hd' hr a]
  refine (congrArg (F.mul (hU 0) (sup_le (hU 1) (hU 2)) hd' _ (a 0))
    (prod_pair F (U := fun i : Fin 2 => U i.succ) hT _ (r := ∑ i : Fin 2, p i.succ) rfl
      (Fin.sum_univ_two (fun i : Fin 2 => p i.succ)).symm _)).trans ?_
  exact (F.mul_assoc h0 h1 _ le_sup_left le_sup_right (h (by decide)) hSW (hU 2) hd (hU 0)
    (sup_le (hU 1) (hU 2)) hd' hs (Fin.sum_univ_two (fun i : Fin 2 => p i.succ)).symm hr'
    (a 0) (a 1) (a 2)).symm

/-- Exchanging the first two of three opens costs their Koszul sign. -/
theorem prod_three_swap {U : Fin 3 → Opens X} {W S : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) (h0 : U 0 ≤ S) (h1 : U 1 ≤ S) (hSW : S ≤ W)
    (hd : Disjoint S (U 2)) {p : Fin 3 → ℤ} {s r : ℤ} (hs : p 1 + p 0 = s) (hr : ∑ i, p i = r)
    (hr' : s + p 2 = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a = (p 0 * p 1).negOnePow •
      F.mul hSW (hU 2) hd hr' (F.mul h1 h0 (h (by decide)) hs (a 1) (a 0)) (a 2) := by
  rw [prod_three F hU h h0 h1 hSW hd (s := s) (by omega) hr hr' a,
    F.mul_comm h0 h1 _ _ (a 0) (a 1), Units.smul_def, map_zsmul, LinearMap.smul_apply]
  rfl

/-- An element of even degree commutes with everything. -/
theorem mul_comm_even {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {q : ℤ}
    (a : (F.obj U).X 0) (b : (F.obj V).X q) :
    F.mul hU hV h (zero_add q) a b = F.mul hV hU h.symm (add_zero q) b a := by
  rw [F.mul_comm]
  simp

/-- Multiplying by a closed element from the right commutes with the differential, without a
sign, whatever its degree. -/
theorem d_mul_of_d_eq_zero {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) {b : (F.obj V).X q}
    (hb : (F.obj V).d q (q + 1) b = 0) :
    (F.obj W).d r (r + 1) (F.mul hU hV h hr a b) =
      F.mul hU hV h (by omega) ((F.obj U).d p (p + 1) a) b := by
  rw [F.d_mul, hb, map_zero, smul_zero, add_zero]

/-- The value in degree `p` of the Koszul complex on two odd variables of degree `-1`: the
coordinates of `1`, the two variables and their product. -/
def koszulSubmodule (p : ℤ) : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {x | (p ≠ 0 → x 0 = 0) ∧ (p ≠ -1 → x 1 = 0 ∧ x 2 = 0) ∧ (p ≠ -2 → x 3 = 0)}
  add_mem' := by
    rintro x y ⟨a, b, c⟩ ⟨a', b', c'⟩
    exact ⟨fun h => by simp [a h, a' h], fun h => by simp [b h, b' h],
      fun h => by simp [c h, c' h]⟩
  zero_mem' := by simp
  smul_mem' t x := by
    rintro ⟨a, b, c⟩
    exact ⟨fun h => by simp [a h], fun h => by simp [b h], fun h => by simp [c h]⟩

/-- The differential of the Koszul complex: both variables go to `1`. -/
def koszulDifferential : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 1 + x 2, -x 3, x 3, 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' t x := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The exterior product on two variables. -/
def koszulProduct : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y => ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0,
      x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1])
    (fun x x' y => by funext i; fin_cases i <;> simp <;> ring)
    (fun t x y => by funext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by funext i; fin_cases i <;> simp <;> ring)
    (fun t x y => by funext i; fin_cases i <;> simp <;> ring)

theorem koszul_cases {p : ℤ} {x : Fin 4 → ℝ} (h : x ∈ koszulSubmodule p) :
    (p = 0 ∧ x = ![x 0, 0, 0, 0]) ∨ (p = -1 ∧ x = ![0, x 1, x 2, 0]) ∨
      (p = -2 ∧ x = ![0, 0, 0, x 3]) ∨ x = 0 := by
  obtain ⟨a, b, c⟩ := h
  by_cases h0 : p = 0
  · have hb := b (by omega)
    have hc := c (by omega)
    exact Or.inl ⟨h0, by funext i; fin_cases i <;> simp [hb, hc]⟩
  by_cases h1 : p = -1
  · have ha := a (by omega)
    have hc := c (by omega)
    exact Or.inr (Or.inl ⟨h1, by funext i; fin_cases i <;> simp [ha, hc]⟩)
  by_cases h2 : p = -2
  · have ha := a (by omega)
    have hb := b (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨h2, by funext i; fin_cases i <;> simp [ha, hb]⟩))
  · exact Or.inr (Or.inr (Or.inr (by funext i; fin_cases i <;> simp [a h0, b h1, c h2])))

/-- The Koszul complex on two odd variables on every open of the real line. -/
def koszulData : SubmoduleData ℝ ℝ where
  E := Fin 4 → ℝ
  S _ p := koszulSubmodule p
  δ := koszulDifferential
  m := koszulProduct
  one := ![1, 0, 0, 0]
  mono _ _ := le_rfl
  δ_mem {U p q} hpq {x} hx := by
    subst hpq
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      (rw [ex]; simp [koszulSubmodule, koszulDifferential])
  δ_δ {U p x} _ := by
    funext i
    fin_cases i <;> simp [koszulDifferential]
  m_mem {U V W} _ _ _ {p q r} hpq {x y} hx hy := by
    subst hpq
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      rcases koszul_cases hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ey <;>
        (rw [ex, ey]; simp [koszulSubmodule, koszulProduct])
  one_mem := by simp [koszulSubmodule]
  leibniz {U V} _ {p q x y} hx hy := by
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      (rw [ex]; funext i;
        fin_cases i <;> simp [koszulDifferential, koszulProduct, Int.negOnePow] <;> ring)
  comm {U V} _ {p q x y} hx hy := by
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      rcases koszul_cases hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ey <;>
        (rw [ex, ey]; funext i;
          fin_cases i <;> simp [koszulProduct, Int.negOnePow] <;> ring)
  assoc {U V W} _ _ _ {p q r x y z} _ _ _ := by
    funext i
    fin_cases i <;> simp [koszulProduct] <;> ring
  one_m {U p x} _ := by
    funext i
    fin_cases i <;> simp [koszulProduct]

/-- The constant Koszul prefactorization algebra of the line. -/
def koszul : PrefactorizationAlgebra ℝ ℝ := koszulData.algebra

/-- Two disjoint open intervals. -/
def leftOpen : Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩

/-- Two disjoint open intervals. -/
def rightOpen : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

theorem disjoint_left_right : Disjoint leftOpen rightOpen := by
  rw [disjoint_iff]
  ext x
  simp [leftOpen, rightOpen]
  exact fun h => h.le

theorem mem_first : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ koszulSubmodule (-1) :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩

theorem mem_second : (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ koszulSubmodule (-1) :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩

/-- The differential is a signed derivation: a product of two differentials of elements of
degree `-1` need not vanish, though it is a boundary. With an unsigned rule twice this product
would vanish. -/
theorem exists_mul_d_d_ne_zero : ∃ (G : PrefactorizationAlgebra.{0} ℝ ℝ)
    (a : (G.obj leftOpen).X (-1)) (b : (G.obj rightOpen).X (-1)),
    G.mul le_top le_top disjoint_left_right (W := ⊤) (r := 0) (by omega)
      ((G.obj leftOpen).d (-1) 0 a) ((G.obj rightOpen).d (-1) 0 b) ≠ 0 := by
  refine ⟨koszul, ⟨![0, 1, 0, 0], mem_first⟩,
    ⟨![0, 1, 0, 0], mem_first⟩, fun h => ?_⟩
  have e : ∀ (U : Opens ℝ) (x : koszulData.S U (-1)),
      Subtype.val (show koszulData.S U 0 from (koszul.obj U).d (-1) 0 x) =
        koszulDifferential x.1 := fun U x => koszulData.complex_d U (-1) x
  have h' := congrArg (fun z : koszulData.S ⊤ 0 => z.1 0) h
  change koszulProduct _ _ 0 = 0 at h'
  rw [e, e] at h'
  simp [koszulProduct, koszulDifferential] at h'

/-- Two elements of odd degree anticommute, so their product can fail to be closed. -/
theorem exists_odd_product_not_closed : ∃ (G : PrefactorizationAlgebra.{0} ℝ ℝ)
    (a : (G.obj leftOpen).X (-1)) (b : (G.obj rightOpen).X (-1)),
    (G.obj ⊤).d (-2) (-2 + 1) (G.mul le_top le_top disjoint_left_right (W := ⊤) (by omega) a b)
      ≠ 0 := by
  refine ⟨koszul, ⟨![0, 1, 0, 0], mem_first⟩,
    ⟨![0, 0, 1, 0], mem_second⟩, fun h => ?_⟩
  have h' := congrArg (fun z : koszulData.S ⊤ (-2 + 1) => z.1 2) h
  have e := congrFun (koszulData.complex_d ⊤ (-2)
    (koszul.mul le_top le_top disjoint_left_right (W := ⊤) (r := -2) (by omega)
      (⟨![0, 1, 0, 0], mem_first⟩ : koszulData.S leftOpen (-1))
      (⟨![0, 0, 1, 0], mem_second⟩ : koszulData.S rightOpen (-1)))) 2
  have hz := e.symm.trans h'
  change koszulDifferential (koszulProduct ![0, 1, 0, 0] ![0, 0, 1, 0]) 2 = 0 at hz
  simp [koszulProduct, koszulDifferential] at hz

/-- An odd closed factor on the right leaves the sign of the differential: in the Koszul complex
of `e₁` and `e₂` the difference `e₁ - e₂` is closed, and the differential of `e₁ * (e₁ - e₂)` is
`e₁ - e₂`, not its negative. -/
theorem exists_d_mul_closed_ne_zero : ∃ (G : PrefactorizationAlgebra.{0} ℝ ℝ)
    (a : (G.obj leftOpen).X (-1)) (b : (G.obj rightOpen).X (-1)),
    (G.obj rightOpen).d (-1) (-1 + 1) b = 0 ∧
      (G.obj ⊤).d (-2) (-2 + 1) (G.mul le_top le_top disjoint_left_right (by omega) a b) =
        G.mul le_top le_top disjoint_left_right (by omega)
          ((G.obj leftOpen).d (-1) (-1 + 1) a) b ∧
      G.mul le_top le_top disjoint_left_right (W := ⊤) (r := -2 + 1) (by omega)
          ((G.obj leftOpen).d (-1) (-1 + 1) a) b ≠ 0 := by
  have hb : (![0, 1, -1, 0] : Fin 4 → ℝ) ∈ koszulSubmodule (-1) :=
    ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩
  have e (U : Opens ℝ) (x : koszulData.S U (-1)) :
      Subtype.val (show koszulData.S U (-1 + 1) from (koszul.obj U).d (-1) (-1 + 1) x) =
        koszulDifferential x.1 := koszulData.complex_d U (-1) x
  have h₀ : (koszul.obj rightOpen).d (-1) (-1 + 1)
      (⟨![0, 1, -1, 0], hb⟩ : koszulData.S rightOpen (-1)) = 0 :=
    Subtype.ext ((e _ _).trans (show koszulDifferential ![0, 1, -1, 0] = 0 by
      funext i
      fin_cases i <;> simp [koszulDifferential]))
  refine ⟨koszul, ⟨![0, 1, 0, 0], mem_first⟩, ⟨![0, 1, -1, 0], hb⟩, h₀,
    d_mul_of_d_eq_zero koszul _ _ _ _ _ h₀, fun h => ?_⟩
  have h' := congrArg (fun z : koszulData.S ⊤ (-2 + 1) => z.1 1) h
  change koszulProduct _ _ 1 = 0 at h'
  rw [e] at h'
  simp [koszulProduct, koszulDifferential] at h'

/-- The empty product is not zero in general: it is the unit. -/
theorem exists_prod_empty_ne_zero : ∃ G : PrefactorizationAlgebra.{0} ℝ ℝ,
    G.prod (k := 0) Fin.elim0 (W := ⊥) (fun i => i.elim0) (fun i => i.elim0)
      (p := Fin.elim0) (r := 0) (by simp) (fun i => i.elim0) ≠ 0 := by
  refine ⟨koszul, fun h => ?_⟩
  simp only [prod, koszul.extend_refl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at h
  have h' := congrArg (fun z : koszulData.S ⊥ 0 => z.1 0) h
  change (1 : ℝ) = 0 at h'
  exact _root_.one_ne_zero h'

/-- The unit of the constant Koszul algebra is not zero. -/
theorem one_ne_zero : koszul.one ≠ 0 := fun h => by
  have := congrArg (fun z : koszulData.S ⊥ 0 => z.1 0) h
  change (1 : ℝ) = 0 at this
  exact _root_.one_ne_zero this

/-- Over the empty set, which is disjoint from itself, the product of degree zero is
associative: the values there form an algebra. -/
theorem mul_assoc_bot (G : PrefactorizationAlgebra.{0} ℝ ℝ) (a b c : (G.obj ⊥).X 0) :
    G.mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0)
        (G.mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0) a b) c =
      G.mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0) a
        (G.mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0) b c) :=
  G.mul_assoc _ _ disjoint_bot_left _ _ disjoint_bot_left _ _ disjoint_bot_left _ _
    disjoint_bot_left _ _ (zero_add 0) a b c

section MonoidAlgebra

open MonoidLine

variable {G : Type} [Monoid G]

/-- An open interval. -/
def interval (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

theorem disjoint_interval {a b c d : ℝ} (h : b ≤ c) : Disjoint (interval a b) (interval c d) := by
  rw [disjoint_iff]
  ext x
  simp [interval]
  intro _ hx hc
  linarith

theorem interval_le {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : interval a b ≤ interval a' b' :=
  Set.Ioo_subset_Ioo ha hb

theorem outside_left (a b : ℝ) : Outside (interval a b) (a : EReal) := fun t ht hmem => by
  obtain rfl : t = a := EReal.coe_eq_coe_iff.1 ht
  exact lt_irrefl t hmem.1

theorem outside_right (a b : ℝ) : Outside (interval a b) (b : EReal) := fun t ht hmem => by
  obtain rfl : t = b := EReal.coe_eq_coe_iff.1 ht
  exact lt_irrefl t hmem.2

theorem outside_cases {a b : ℝ} {x : EReal} (h : Outside (interval a b) x) :
    x ≤ (a : EReal) ∨ (b : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => exact Or.inl bot_le
  | top => exact Or.inr le_top
  | coe t =>
    rcases le_or_gt t a with h' | h'
    · exact Or.inl (EReal.coe_le_coe_iff.2 h')
    · exact Or.inr (EReal.coe_le_coe_iff.2 (not_lt.1 fun hb => h t rfl ⟨h', hb⟩))

/-- On an interval a configuration is determined by the product of all its labels. -/
theorem class_ext {a b : ℝ} {c c' : Config G (interval a b)}
    (h : c.value a b = c'.value a b) : c ≈ c' := by
  intro x y hx hy
  by_cases hxy : x ≤ (a : EReal) ∧ (b : EReal) ≤ y
  · have key : ∀ e : Config G (interval a b), e.value x y = e.value a b := fun e => by
      unfold Config.value
      congr 1
      refine Finset.filter_congr fun t ht => ?_
      obtain ⟨h1, h2⟩ := e.points_mem t ht
      exact ⟨fun _ => ⟨EReal.coe_lt_coe_iff.2 h1, EReal.coe_lt_coe_iff.2 h2⟩,
        fun _ => ⟨hxy.1.trans_lt (EReal.coe_lt_coe_iff.2 h1),
          (EReal.coe_lt_coe_iff.2 h2).trans_le hxy.2⟩⟩
    rw [key, key, h]
  · have key : ∀ e : Config G (interval a b), e.value x y = 1 := fun e => word_eq_one fun t ht => by
      obtain ⟨hm, hxt, hty⟩ := Finset.mem_filter.1 ht
      obtain ⟨h1, h2⟩ := e.points_mem t hm
      exfalso
      refine hxy ⟨(outside_cases hx).resolve_right fun hb => ?_,
        (outside_cases hy).resolve_left fun ha => ?_⟩
      · exact lt_asymm (hb.trans_lt hxt) (EReal.coe_lt_coe_iff.2 h2)
      · exact lt_asymm (hty.trans_le ha) (EReal.coe_lt_coe_iff.2 h1)
    rw [key, key]

/-- One labelled point in the middle of an interval. -/
def point {a b : ℝ} (h : a < b) (g : G) : Config G (interval a b) where
  points := {(a + b) / 2}
  label t := if t = (a + b) / 2 then g else 1
  label_eq_one t ht := if_neg (by simpa using ht)
  points_mem t ht := by
    obtain rfl := Finset.mem_singleton.1 ht
    exact ⟨by linarith, by linarith⟩

/-- Between the end points of the interval the value of one point is its label. -/
theorem value_point {a b : ℝ} (h : a < b) (g : G) : (point h g).value a b = g := by
  have hm := (point h g).points_mem _ (Finset.mem_singleton_self _)
  unfold Config.value
  rw [Finset.filter_true_of_mem fun t ht => by
    obtain rfl := Finset.mem_singleton.1 ht
    exact ⟨EReal.coe_lt_coe_iff.2 hm.1, EReal.coe_lt_coe_iff.2 hm.2⟩]
  simp [word, point]

/-- The classes on an interval are the elements of the monoid. -/
def classEquiv {a b : ℝ} (h : a < b) : Class G (interval a b) ≃ G where
  toFun := Quotient.lift (fun c => c.value a b) fun _ _ hc => hc _ _ (outside_left a b)
    (outside_right a b)
  invFun g := Quotient.mk _ (point h g)
  left_inv := Quotient.ind fun c => Quotient.sound (class_ext (value_point h _))
  right_inv := value_point h

/-- The algebra, as the value of an interval in degree zero. -/
def intervalEquiv {a b : ℝ} (h : a < b) :
    (G →₀ ℝ) ≃ₗ[ℝ] ((MonoidLine.algebra G).obj (interval a b)).X 0 :=
  (Finsupp.domLCongr (R := ℝ) (classEquiv h).symm).trans
    { toFun := fun x => (⟨x, fun hp => absurd rfl hp⟩ : values G (interval a b) 0)
      invFun := fun x => Subtype.val (show values G (interval a b) 0 from x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An associative algebra gives a prefactorization algebra on the line whose value on every
interval is the algebra, with inclusions of intervals as identities and the product of an interval
and one to its right as the product of the algebra in that order. Here the algebra is that of a
monoid. -/
theorem exists_monoidAlgebra_prefactorization (G : Type) [Monoid G] :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ ℝ)
      (e : ∀ {a b : ℝ}, a < b → ((G →₀ ℝ) ≃ₗ[ℝ] (F.obj (interval a b)).X 0)),
      (∀ (a b a' b' : ℝ) (h : a < b) (h' : a' < b') (hle : interval a b ≤ interval a' b') (g : G),
        (F.extend hle).f 0 (e h (Finsupp.single g 1)) = e h' (Finsupp.single g 1)) ∧
      ∀ (a b c d : ℝ) (h : a < b) (hbc : b ≤ c) (h' : c < d) (g g' : G),
        F.mul (interval_le (le_refl a) (hbc.trans h'.le))
          (interval_le (h.le.trans hbc) (le_refl d)) (disjoint_interval hbc) (zero_add 0)
          (e h (Finsupp.single g 1)) (e h' (Finsupp.single g' 1)) =
        e (h.trans_le (hbc.trans h'.le)) (Finsupp.single (g * g') 1) := by
  refine ⟨MonoidLine.algebra G, fun h => intervalEquiv h, fun a b a' b' h h' hle g => ?_,
    fun a b c d h hbc h' g g' => ?_⟩
  · refine Subtype.ext ?_
    change Finsupp.lmapDomain ℝ ℝ (Class.extend hle)
        (Finsupp.domLCongr (R := ℝ) (classEquiv h).symm (Finsupp.single g (1 : ℝ))) =
      Finsupp.domLCongr (R := ℝ) (classEquiv h').symm (Finsupp.single g (1 : ℝ))
    rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    refine congrArg (Finsupp.single · _) (Quotient.sound (class_ext ?_))
    rw [value_point]
    have hm := (point h g).points_mem _ (Finset.mem_singleton_self _)
    have hm' := hle hm
    unfold Config.value
    simp only [Config.extend]
    rw [Finset.filter_true_of_mem fun t ht => by
      obtain rfl := Finset.mem_singleton.1 ht
      exact ⟨EReal.coe_lt_coe_iff.2 hm'.1, EReal.coe_lt_coe_iff.2 hm'.2⟩]
    simp [word, point]
  · refine Subtype.ext ?_
    change mulLinear _ _ (disjoint_interval hbc)
        (Finsupp.domLCongr (R := ℝ) (classEquiv h).symm (Finsupp.single g (1 : ℝ)))
        (Finsupp.domLCongr (R := ℝ) (classEquiv h').symm (Finsupp.single g' (1 : ℝ))) =
      Finsupp.domLCongr (R := ℝ) (classEquiv _).symm (Finsupp.single (g * g') (1 : ℝ))
    rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
      mulLinear_single, _root_.one_mul]
    refine congrArg (Finsupp.single · _) (Quotient.sound (class_ext ?_))
    rw [value_point]
    unfold Config.value
    simp only [Config.mul, point]
    have hlt : (a + b) / 2 < (c + d) / 2 := by linarith
    rw [Finset.filter_true_of_mem fun t ht => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_coe_iff.2 (by linarith)⟩]
    have e₁ : ({(a + b) / 2, (c + d) / 2} : Finset ℝ).filter (· < (a + b) / 2) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun t ht => by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact lt_irrefl _
        · rw [Finset.mem_singleton.1 ht]
          exact hlt.not_gt
    have e₂ : ({(a + b) / 2, (c + d) / 2} : Finset ℝ).filter ((a + b) / 2 < ·) = {(c + d) / 2} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_left h.2.ne', fun h => ⟨Or.inr h, h ▸ hlt⟩⟩
    rw [show ({(a + b) / 2} ∪ {(c + d) / 2} : Finset ℝ) = {(a + b) / 2, (c + d) / 2} from rfl,
      word_split (s := (a + b) / 2) _ (by simp), e₁, e₂]
    simp [word, hlt.ne, hlt.ne']

/-- The product of elements sitting left and right is not symmetric: exchanging them can change
it. -/
theorem exists_ordered_noncommutative : ∃ (F : PrefactorizationAlgebra.{0} ℝ ℝ)
    (l : Bool → (F.obj (interval 0 1)).X 0) (r : Bool → (F.obj (interval 2 3)).X 0),
    (∀ x, (F.extend (interval_le (le_refl 0) (by norm_num : (1 : ℝ) ≤ 3))).f 0 (l x) =
      (F.extend (interval_le (by norm_num : (0 : ℝ) ≤ 2) (le_refl 3))).f 0 (r x)) ∧
    F.mul (W := interval 0 3) (interval_le le_rfl (by norm_num)) (interval_le (by norm_num) le_rfl)
        (disjoint_interval one_le_two) (zero_add 0) (l true) (r false) ≠
      F.mul (W := interval 0 3) (interval_le le_rfl (by norm_num))
        (interval_le (by norm_num) le_rfl) (disjoint_interval one_le_two) (zero_add 0) (l false)
        (r true) := by
  obtain ⟨F, e, he, hm⟩ := exists_monoidAlgebra_prefactorization (Equiv.Perm (Fin 3))
  let g : Bool → Equiv.Perm (Fin 3) := fun x => if x then Equiv.swap 0 1 else Equiv.swap 1 2
  refine ⟨F, fun x => e zero_lt_one (Finsupp.single (g x) 1),
    fun x => e (by norm_num : (2 : ℝ) < 3) (Finsupp.single (g x) 1),
    fun x => ?_, ?_⟩
  · rw [he 0 1 0 3 _ (by norm_num), he 2 3 0 3 _ (by norm_num)]
  · rw [hm 0 1 2 3 _ one_le_two, hm 0 1 2 3 _ one_le_two]
    intro h
    have h' := Finsupp.single_left_injective (one_ne_zero' ℝ) ((e _).injective h)
    exact absurd h' (by decide)

end MonoidAlgebra

end

end PrefactorizationAlgebra.Sanity
