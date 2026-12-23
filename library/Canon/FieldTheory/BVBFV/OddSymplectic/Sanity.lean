import Canon.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.FieldTheory.BVBFV.OddSymplectic
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis
import Canon.Lemmas.FurtherNotions.BVBFV.HalfDensityProduct
import Canon.Lemmas.FurtherNotions.BVBFV.ProductFunctions
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian
import Canon.Lemmas.FurtherNotions.BVBFV.VolumeHalfDensity
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for odd symplectic spaces

The space with one coordinate `x` of degree `0` and one, `ξ`, of degree `-1` is odd symplectic.
Its Laplacian takes `x ξ` to `1` and `x x` to `0`; the Berezinian of `x ↦ 2 x` is two and that of
`ξ ↦ 2 ξ` a half; half-densities scale by the square root.  Odd coordinates and odd parameters
anticommute.  The Laplacian is the same in every graded basis.

Darboux coordinates exist, and in them the Laplacian is `∑ ± ∂/∂x ∂/∂ξ`; on the residual fields of a
manifold it has the signs of the source.  It keeps the formal functions, raises degrees by one,
squares to zero and is of second order.  Graded bases exist on the spaces with finite-dimensional
parts, and over an odd symplectic form each has one dual.  Half-densities form a line, such as the
square roots of volumes; those of a product are the products, and those of a shifted cotangent space
are the densities of its base, as for the torsion.  The graded Euler field of any graded basis tells
the degree of a function.
-/

noncomputable section

open Module

namespace BVBFV.OddSymplecticSanity

/-- The dimensions of the pair. -/
@[reducible] def dim (g : ℤ) : ℕ := if g = 0 ∨ g = -1 then 1 else 0

/-- A line in degree `0` and a line in degree `-1`. -/
@[reducible] def pair (g : ℤ) : Type := Fin (dim g) → ℝ

/-- The pairing of the two lines. -/
def form (g h : ℤ) : pair g →ₗ[ℝ] pair h →ₗ[ℝ] ℝ :=
  if g + h = -1 then
    LinearMap.mk₂ ℝ (fun v w => (∑ i, v i) * ∑ j, w j)
      (fun v v' w => by simp [Finset.sum_add_distrib, add_mul])
      (fun c v w => by simp [← Finset.mul_sum, mul_assoc])
      (fun v w w' => by simp [Finset.sum_add_distrib, mul_add])
      (fun c v w => by simp [← Finset.mul_sum, mul_left_comm])
  else 0

theorem sum_pair {g : ℤ} (h : dim g = 1) (v : pair g) (i : Fin (dim g)) : ∑ j, v j = v i := by
  have hs : Subsingleton (Fin (dim g)) := by rw [h]; infer_instance
  exact Fintype.sum_subsingleton _ i

/-- The pair is odd symplectic. -/
theorem isOddSymplectic_pair : IsOddSymplectic form := by
  refine ⟨fun g => inferInstance, ?_, fun g h hgh => by simp [form, hgh], fun g h v w => ?_,
    fun g v hv => funext fun i => ?_⟩
  · refine (Set.toFinite ({0, -1} : Set ℤ)).subset fun g hg => ?_
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hne
    have : dim g = 0 := if_neg hne
    have : IsEmpty (Fin (dim g)) := by rw [this]; infer_instance
    have : Nontrivial (pair g) := hg
    exact not_subsingleton (pair g) inferInstance
  · by_cases hgh : g + h = -1
    · simp [form, hgh, show h + g = -1 by omega, mul_comm]
    · simp [form, hgh, show ¬ (h + g = -1) by omega]
  · have hg : g = 0 ∨ g = -1 := by
      by_contra hg
      exact (Fin.cast (if_neg hg) i).elim0
    have h1 : dim g = 1 := if_pos hg
    have h2 : dim (-1 - g) = 1 := if_pos (by omega)
    have h := hv (-1 - g) (fun _ => 1)
    rw [form, if_pos (by omega), LinearMap.mk₂_apply, sum_pair h1 v i,
      sum_pair h2 (fun _ => (1 : ℝ)) ⟨0, by omega⟩] at h
    simpa using h

/-- The zero form is not odd symplectic. -/
theorem not_isOddSymplectic_zero :
    ¬ IsOddSymplectic (fun g h => (0 : pair g →ₗ[ℝ] pair h →ₗ[ℝ] ℝ)) := by
  intro hb
  exact one_ne_zero (α := ℝ) (congrFun (hb.2.2.2.2 0 (fun _ => 1) fun _ _ => rfl) ⟨0, by decide⟩)

/-- The form on the pair with the value `s g h` on the basis vectors of the degrees `g` and `h`. -/
def valueForm (s : ℤ → ℤ → ℝ) (g h : ℤ) : pair g →ₗ[ℝ] pair h →ₗ[ℝ] ℝ :=
  s g h • (LinearMap.mul ℝ ℝ).compl₁₂ (∑ i, LinearMap.proj i) (∑ i, LinearMap.proj i)

/-- A form that pairs every coordinate with itself is even, not odd symplectic. -/
theorem not_isOddSymplectic_even :
    ¬ IsOddSymplectic (valueForm fun g h => if g = h then 1 else 0) := by
  intro hb
  have h := LinearMap.congr_fun₂ (hb.2.2.1 0 0 (by norm_num)) (fun _ => 1) fun _ => 1
  norm_num [valueForm, dim] at h

/-- A skew-symmetric pairing of `x` and `ξ` is not odd symplectic. -/
theorem not_isOddSymplectic_skew :
    ¬ IsOddSymplectic (valueForm fun g h => if g + h = -1 then g - h else 0) := by
  intro hb
  have h := hb.2.2.2.1 0 (-1) (fun _ => 1) fun _ => 1
  norm_num [valueForm, dim] at h

/-- One coordinate in every degree is too much: the graded space is not finite dimensional. -/
theorem not_isOddSymplectic_all : ¬ IsOddSymplectic (V := fun _ => ℝ) fun g h =>
    if g + h = -1 then LinearMap.mul ℝ ℝ else 0 := by
  intro hb
  exact Set.infinite_univ (hb.2.1.subset fun _ _ => inferInstanceAs (Nontrivial ℝ))

/-- No parameters. -/
@[reducible] def point : GradedSpace.{0} := GradedSpace.ofDegrees fun _ => PUnit

/-- The coordinate of degree `g` on the pair. -/
def coord (g : ℤ) : List ((GradedSpace.ofDegrees pair).prod point).Point → ℝ
  | [⟨Sum.inl ⟨h⟩, v⟩] => if h = g then ∑ i, (v : pair h) i else 0
  | _ => 0

theorem mul_coord_apply (a b g h : ℤ) (v : pair g) (w : pair h) :
    mul (coord a) (coord b) [leftPoint point w, leftPoint point v] =
      (if h = a ∧ g = b then (∑ i, w i) * ∑ i, v i else 0) +
        if g = a ∧ h = b then koszulSign ℝ h g * ((∑ i, v i) * ∑ i, w i) else 0 := by
  simp only [mul, splits, coord, leftPoint, GradedSpace.listDegree, GradedSpace.prod,
    GradedSpace.ofDegrees, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Sum.elim_inl, koszulSign]
  split_ifs <;> simp_all [mul_comm]
  ring

/-- The Laplacian takes `x ξ` to one and `x x` to zero. -/
theorem laplacian_pair :
    laplacian form (mul (coord 0) (coord (-1))) [] = 1 ∧
      laplacian form (mul (coord 0) (coord 0)) [] = 0 := by
  constructor
  · have key : ∀ g, (∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (pair g),
        mul (coord 0) (coord (-1))
          [leftPoint point (dualVector form g ((Basis.ofVectorSpace ℝ (pair g)).coord i)),
            leftPoint point (Basis.ofVectorSpace ℝ (pair g) i)]) =
        if g = 0 ∨ g = -1 then 1 else 0 := by
      intro g
      rw [finsum_eq_sum_of_fintype]
      have hterm : ∀ i, mul (coord 0) (coord (-1))
          [leftPoint point (dualVector form g ((Basis.ofVectorSpace ℝ (pair g)).coord i)),
            leftPoint point (Basis.ofVectorSpace ℝ (pair g) i)] = (1 : ℝ) := by
        intro i
        have hd := (isOddSymplectic_pair.dualVector_spec g
          ((Basis.ofVectorSpace ℝ (pair g)).coord i)).1 (Basis.ofVectorSpace ℝ (pair g) i)
        rw [form, if_pos (by omega), LinearMap.mk₂_apply] at hd
        simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at hd
        simp only [Basis.coe_ofVectorSpace] at hd ⊢
        have hg : g = 0 ∨ g = -1 := by
          by_contra hg
          have : IsEmpty (Fin (dim g)) := by rw [dim, if_neg hg]; infer_instance
          simp at hd
        rw [mul_coord_apply]
        rcases hg with rfl | rfl <;> norm_num [koszulSign] <;>
          first | exact hd | exact (mul_comm _ _).trans hd
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← finrank_eq_card_basis (Basis.ofVectorSpace ℝ (pair g)), finrank_fin_fun]
      simp [dim]
    simp only [laplacian, key]
    rw [finsum_eq_sum_of_support_subset (s := {0, -1}) _ ?_]
    · rw [Finset.sum_pair (by norm_num)]
      norm_num
    · intro g hg
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero] at hg
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
  · simp only [laplacian, mul_coord_apply]
    simp [show ∀ g : ℤ, ¬ (-1 - g = 0 ∧ g = 0) ∧ ¬ (g = 0 ∧ -1 - g = 0) from fun g => by omega]

/-- The standard graded basis of the pair. -/
def standard : GradedBasis pair := fun g =>
  (Pi.basisFun ℝ (Fin (dim g))).reindex (finCongr (finrank_fin_fun ℝ).symm)

/-- The standard basis with the vector of degree `0` multiplied by two and that of degree `-1` by
four. -/
def scaled : GradedBasis pair := fun g =>
  (standard g).unitsSMul fun _ =>
    if g = 0 then Units.mk0 2 two_ne_zero else Units.mk0 4 four_ne_zero

theorem berezinian_eq (e e' : GradedBasis pair) :
    berezinian e e' = (e 0).det (e' 0) * ((e (-1)).det (e' (-1)))⁻¹ := by
  have h : Function.mulSupport (fun g : ℤ =>
      (e g).det (e' g) ^ ((g.negOnePow : ℤˣ) : ℤ)) ⊆ (({0, -1} : Finset ℤ) : Set ℤ) := by
    intro g hg
    by_contra hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hne
    have : IsEmpty (Fin (finrank ℝ (pair g))) := by
      rw [finrank_fin_fun, dim, if_neg hne]; infer_instance
    exact hg (by simp)
  rw [berezinian, finprod_eq_prod_of_mulSupport_subset _ h, Finset.prod_pair (by norm_num)]
  simp

theorem det_standard_scaled (g : ℤ) :
    (standard g).det (scaled g) = (if g = 0 then (2 : ℝ) else 4) ^ dim g := by
  rw [Basis.det_apply]
  rw [show (standard g).toMatrix (scaled g) =
      Matrix.diagonal fun _ => if g = 0 then (2 : ℝ) else 4 from ?_,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, finrank_fin_fun]
  ext i j
  rw [Basis.toMatrix_apply, Matrix.diagonal_apply]
  simp only [scaled, Basis.unitsSMul_apply, Units.smul_def, map_smul, Finsupp.smul_apply,
    smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h3 <;> simp_all

/-- A coordinate of degree `0` counts in the numerator, one of degree `-1` in the denominator. -/
theorem berezinian_scaled : berezinian standard scaled = 1 / 2 := by
  rw [berezinian_eq, det_standard_scaled, det_standard_scaled]
  norm_num [dim]

/-- The square root of the Berezinian from a fixed basis is a half-density. -/
theorem isHalfDensity_sqrt :
    IsHalfDensity (fun e : GradedBasis pair => |berezinian standard e| ^ (1 / 2 : ℝ)) := by
  intro e e'
  have h : ∀ g, (standard g).det (e' g) = (standard g).det (e g) * (e g).det (e' g) := fun g => by
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
      Basis.toMatrix_mul_toMatrix]
  show |berezinian standard e'| ^ (1 / 2 : ℝ) =
    |berezinian e e'| ^ (1 / 2 : ℝ) * |berezinian standard e| ^ (1 / 2 : ℝ)
  rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, berezinian_eq standard e',
    berezinian_eq standard e, berezinian_eq e e', h 0, h (-1)]
  congr 2
  rw [mul_inv]; ring

/-- A constant that is not zero is no half-density. -/
theorem not_isHalfDensity_one : ¬ IsHalfDensity (fun _ : GradedBasis pair => (1 : ℝ)) := by
  intro h
  have h1 := h standard scaled
  rw [berezinian_scaled] at h1
  have h2 : |(1 : ℝ) / 2| ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (abs_nonneg _) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_one] at h1
  linarith

/-- The pair with a second copy of it as parameters. -/
@[reducible] def doubled : GradedSpace.{0} :=
  (GradedSpace.ofDegrees pair).prod (GradedSpace.ofDegrees pair)

/-- The odd coordinate of the pair in the doubled space. -/
def oddCoord : List doubled.Point → ℝ
  | [⟨Sum.inl ⟨h⟩, v⟩] => if h = -1 then ∑ i, (v : pair h) i else 0
  | _ => 0

/-- The odd coordinate of the copy of parameters. -/
def oddParameter : List doubled.Point → ℝ
  | [⟨Sum.inr ⟨h⟩, v⟩] => if h = -1 then ∑ i, (v : pair h) i else 0
  | _ => 0

/-- The coordinate of degree `-1` squares to zero. -/
theorem mul_self_oddCoord (v : pair (-1)) :
    mul (coord (-1)) (coord (-1)) [leftPoint point v, leftPoint point v] = 0 := by
  rw [mul_coord_apply]
  simp [koszulSign]

/-- An odd parameter anticommutes with an odd coordinate. -/
theorem mul_oddCoord_oddParameter :
    mul oddCoord oddParameter
        [⟨Sum.inr ⟨-1⟩, fun _ => (1 : ℝ)⟩, ⟨Sum.inl ⟨-1⟩, fun _ => (1 : ℝ)⟩] = -1 := by
  simp [mul, splits, oddCoord, oddParameter, GradedSpace.listDegree, koszulSign]
  show (-1 : ℝ) ^ ((-1 : ℤ) * (-1)).natAbs = -1
  norm_num

/-- The Laplacian of an odd symplectic space may be computed in any graded basis. -/
theorem laplacian_eq_sum_of_graded_basis {V : ℤ → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] {B : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R) (e : GradedBasis V)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    laplacian b f l = (2⁻¹ : ℝ) • ∑ᶠ g : ℤ, ∑ i,
      f (leftPoint B (dualVector b g ((e g).coord i)) :: leftPoint B (e g i) :: l) := by
  refine congrArg _ (finsum_congr fun g => ?_)
  have := hb.1 g
  rw [finsum_eq_sum_of_fintype]
  set c := Basis.ofVectorSpace ℝ (V g)
  let F : V (-1 - g) →ₗ[ℝ] V g →ₗ[ℝ] R :=
    LinearMap.mk₂ ℝ (fun x v => f (leftPoint B x :: leftPoint B v :: l))
      (fun x x' _ => hf.1 [] _ (Sum.inl ⟨-1 - g⟩) x x')
      (fun a x _ => hf.2.1 [] _ (Sum.inl ⟨-1 - g⟩) a x)
      (fun x v v' => hf.1 [leftPoint B x] l (Sum.inl ⟨g⟩) v v')
      (fun a x v => hf.2.1 [leftPoint B x] l (Sum.inl ⟨g⟩) a v)
  have hdual : ∀ j, ∑ i, (e g).coord j (c i) • dualVector b g (c.coord i) =
      dualVector b g ((e g).coord j) := fun j => (hb.dualVector_spec g _).2 _ fun v => by
    conv_rhs => rw [← c.sum_repr v, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [(hb.dualVector_spec g _).1, Basis.coord_apply, mul_comm]
  show ∑ i, F (dualVector b g (c.coord i)) (c i) =
    ∑ j, F (dualVector b g ((e g).coord j)) (e g j)
  simp only [← hdual, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← (e g).sum_repr (c i), map_sum]
  simp only [map_smul, Basis.coord_apply]

/-! ### The spaces of the source -/

/-- **The residual fields of a manifold** are odd symplectic for their pairing. -/
theorem isOddSymplectic_residualFields {n : ℕ} (P : PolarisedManifold n) :
    ∃ b, IsResidualPairing P b ∧ IsOddSymplectic b :=
  (exists_unique_isResidualPairing P).exists.imp fun _ hb => ⟨hb, hb.isOddSymplectic⟩

section Spaces

open FurtherNotions.OddSymplectic

variable {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]

/-- The shifted cotangent space `T^*[-1] V` of a finite-dimensional graded space `V` is odd
symplectic for the evaluation pairing. -/
theorem isOddSymplectic_cotangent [∀ g, FiniteDimensional ℝ (V g)]
    (hfin : {g | Nontrivial (V g)}.Finite) : IsOddSymplectic (cotangentForm (A := V)) :=
  isOddSymplectic_cotangentForm hfin

/-- The product of two odd symplectic spaces is odd symplectic for the sum of the forms. -/
theorem isOddSymplectic_prod {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b') :
    IsOddSymplectic (prodForm b b') :=
  isOddSymplectic_prodForm hb hb'

/-- **The form has degree `-1`**: the degrees of two coordinates that it pairs add up to `-1`. -/
theorem listDegree_eq_neg_one {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    {x y : (GradedSpace.ofDegrees V).Point} (h : b x.1.down y.1.down x.2 y.2 ≠ 0) :
    (GradedSpace.ofDegrees V).listDegree [x, y] = -1 := by
  change x.1.down + (y.1.down + 0) = -1
  by_contra hne
  exact h (by rw [hb.2.2.1 _ _ (by rwa [add_zero] at hne)]; rfl)

/-- A vector of one of two factors, as a vector of the sum in its degree. -/
def inSum : ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point →
    (GradedSpace.ofDegrees fun g => V g × V' g).Point
  | ⟨Sum.inl g, v⟩ => ⟨g, ((v, 0) : V g.down × V' g.down)⟩
  | ⟨Sum.inr g, v⟩ => ⟨g, ((0, v) : V g.down × V' g.down)⟩

/-- **The product is the sum in every degree**: the formal functions on the graded space with the
parts `V g × V' g` are, by restriction to the vectors of the two factors, those on the product. -/
theorem bijOn_functions_product : Set.BijOn
    (fun (f : List (GradedSpace.ofDegrees fun g => V g × V' g).Point → ℝ)
      (l : List ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point) =>
        f (l.map inSum))
    (formalFunctions (GradedSpace.ofDegrees fun g => V g × V' g) ℝ)
    (formalFunctions ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')) ℝ) := by
  have h : (inSum : _ → (GradedSpace.ofDegrees fun g => V g × V' g).Point) = ofFactor V V' := by
    funext x
    obtain ⟨g | g, v⟩ := x <;> rfl
  rw [h]
  exact bijOn_map_ofFactor

/-- The product keeps degrees: a function of degree `m` on the graded space with the parts
`V g × V' g` has degree `m` on the product. -/
theorem hasDegree_product {m : ℤ} {f : List (GradedSpace.ofDegrees fun g => V g × V' g).Point → ℝ}
    (hf : HasDegree m f) :
    HasDegree m fun l : List ((GradedSpace.ofDegrees V).prod (GradedSpace.ofDegrees V')).Point =>
      f (l.map inSum) := by
  refine fun l hl => hf _ fun h => hl (Eq.trans ?_ h)
  rw [GradedSpace.listDegree, GradedSpace.listDegree, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  obtain ⟨g | g, v⟩ := x <;> rfl

end Spaces

/-! ### The Laplacian in coordinates -/

section Coordinates

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] {B : GradedSpace.{0}}
  {R : Type} [CommRing R] [Algebra ℝ R] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- **Darboux coordinates**: if `x i` and `ξ i` are the vectors of coordinates in which the form is
`∑ ε i δξᵢ δxᵢ`, the Laplacian is `∑ ε i ∂/∂xᵢ ∂/∂ξᵢ`. -/
theorem laplacian_darboux {ι : Type} [Fintype ι] [DecidableEq ι] {deg deg' : ι → ℤ}
    {x : ∀ i, V (deg i)} {ξ : ∀ i, V (deg' i)} {ε : ι → ℝ} (hb : IsOddSymplectic b)
    (h : FurtherNotions.OddSymplectic.IsDarbouxBasis b x ξ ε)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    laplacian b f l = ∑ i, ε i • f (leftPoint B (ξ i) :: leftPoint B (x i) :: l) := by
  rw [h.laplacian_eq hb hf, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => algebraMap_smul R (ε i) _

/-- **Darboux coordinates exist** on every odd symplectic space, with all signs one. -/
theorem exists_darboux (hb : IsOddSymplectic b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (deg deg' : ι → ℤ) (x : ∀ i, V (deg i))
      (ξ : ∀ i, V (deg' i)), FurtherNotions.OddSymplectic.IsDarbouxBasis b x ξ fun _ => 1 :=
  FurtherNotions.OddSymplectic.exists_isDarbouxBasis hb

/-- **The Laplacian is of second order**: on a product, with a first factor of degree `m`, it fails
the Leibniz rule by the antibracket. -/
theorem laplacian_mul {ι : Type} [Fintype ι] [DecidableEq ι] {deg deg' : ι → ℤ}
    {x : ∀ i, V (deg i)} {ξ : ∀ i, V (deg' i)} {ε : ι → ℝ} (hb : IsOddSymplectic b)
    (h : FurtherNotions.OddSymplectic.IsDarbouxBasis b x ξ ε)
    {f g : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R)
    (hg : g ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R) {m : ℤ} (hm : HasDegree m f) :
    laplacian b (mul f g) = mul (laplacian b f) g + koszulSign R 1 m • mul f (laplacian b g) +
      ∑ i, algebraMap ℝ R (ε i) • (koszulSign R (deg i) m •
          mul (insertion (leftPoint B (ξ i)) f) (insertion (leftPoint B (x i)) g) +
        koszulSign R (deg' i) m •
          mul (insertion (leftPoint B (x i)) f) (insertion (leftPoint B (ξ i)) g)) :=
  h.laplacian_mul hb hf hg hm

open FurtherNotions.OddSymplectic in
/-- **The Laplacian of a product** is the sum of the Laplacians of the factors. -/
theorem laplacian_prod {V' : ℤ → Type} [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
    {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] {d e : κ → ℤ} {d' e' : κ' → ℤ} {x : ∀ i, V (d i)} {ξ : ∀ i, V (e i)}
    {x' : ∀ j, V' (d' j)} {ξ' : ∀ j, V' (e' j)} {ε : κ → ℝ} {ε' : κ' → ℝ} (hb : IsOddSymplectic b)
    (hb' : IsOddSymplectic b') (h : IsDarbouxBasis b x ξ ε) (h' : IsDarbouxBasis b' x' ξ' ε')
    {f : List ((GradedSpace.ofDegrees fun g => V g × V' g).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees fun g => V g × V' g).prod B) R) :
    laplacian (prodForm b b') f =
      ∑ i, algebraMap ℝ R (ε i) •
        insertion (leftPoint (V := fun g => V g × V' g) B (g := d i) (x i, 0))
          (insertion (leftPoint (V := fun g => V g × V' g) B (g := e i) (ξ i, 0)) f) +
      ∑ j, algebraMap ℝ R (ε' j) •
        insertion (leftPoint (V := fun g => V g × V' g) B (g := d' j) (0, x' j))
          (insertion (leftPoint (V := fun g => V g × V' g) B (g := e' j) (0, ξ' j)) f) :=
  h.laplacian_prodForm h' hb hb' hf

/-- **The residual fields of a manifold**: in the coordinates `z^i`, `z⁺_i` of a basis of
`H(M, ∂₁M)` and its dual basis of `H(M, ∂₂M)` the Laplacian is
`∑ (-1) ^ (k + (d - k) deg z^i) ∂/∂z^i ∂/∂z⁺_i` with `k = 1`. -/
theorem laplacian_residualFields {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    (c : ResidualBases gf)
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees (ResidualFields P)).prod B) R)
    (l : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point) :
    laplacian b f l = ∑ p : Fin (n + 2), ∑ i : Fin (c.rank p),
      (((1 + n * (1 - p.1) : ℤ).negOnePow : ℤˣ) : ℤ) •
        f (leftPoint B (residualB P (n + 1 - p) (c.basisB p i)) ::
          leftPoint B (residualA P p (c.basisA p i)) :: l) := by
  have hs : ∀ p : ℕ, (1 + n * (1 - p) : ℤ).negOnePow = ((1 + n * (1 + p) : ℕ) : ℤ).negOnePow :=
    fun p => (Int.negOnePow_eq_iff _ _).2 ⟨-(n * p), by push_cast; ring⟩
  rw [FurtherNotions.OddSymplectic.laplacian_residualFields hb c hf]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  push_cast
  rfl

/-- The Laplacian keeps the formal functions, raises degrees by one and squares to zero. -/
theorem laplacian_isDifferential (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R ∧
      (∀ m, HasDegree m f → HasDegree (m + 1) (laplacian b f)) ∧ laplacian b (laplacian b f) = 0 :=
  ⟨FurtherNotions.OddSymplectic.laplacian_mem hb hf,
    fun _ => FurtherNotions.OddSymplectic.hasDegree_laplacian,
    FurtherNotions.OddSymplectic.laplacian_laplacian hb hf⟩

end Coordinates

/-! ### Graded bases and half-densities -/

section Bases

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A graded space has a graded basis exactly when its parts are finite dimensional. -/
theorem nonempty_gradedBasis_iff : Nonempty (GradedBasis V) ↔ ∀ g, FiniteDimensional ℝ (V g) :=
  FurtherNotions.OddSymplectic.nonempty_gradedBasis_iff

/-- Every graded basis of an odd symplectic space has exactly one dual graded basis. -/
theorem exists_dual_gradedBasis {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (e : GradedBasis V) : ∃! e' : GradedBasis V, ∀ g h, g + h = -1 → ∀ i j,
      b g h (e g i) (e' h j) = if (i : ℕ) = j then 1 else 0 :=
  FurtherNotions.OddSymplectic.exists_dual_gradedBasis hb e

/-- **The bases of the source**: a basis `[χ_i]` of `H(M, ∂₁M)` and its dual basis `[χ^i]` of
`H(M, ∂₂M)` are together a graded basis of the residual fields. -/
theorem exists_gradedBasis_residualFields {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) : ∃ e : GradedBasis (ResidualFields P), ∀ g v, v ∈ Set.range (e g) ↔
      ∃ (p : Fin (n + 2)) (i : Fin (c.rank p)),
        (⟨g, v⟩ : Σ g, ResidualFields P g) = ⟨_, residualA P p (c.basisA p i)⟩ ∨
        (⟨g, v⟩ : Σ g, ResidualFields P g) = ⟨_, residualB P (n + 1 - p) (c.basisB p i)⟩ :=
  FurtherNotions.OddSymplectic.exists_gradedBasis_residualFields c

/-- On finite-dimensional graded spaces the Berezinian is multiplicative. -/
theorem berezinian_mul_berezinian (hfin : {g | Nontrivial (V g)}.Finite)
    (e e' e'' : GradedBasis V) :
    berezinian e e' * berezinian e' e'' = berezinian e e'' :=
  BVBFV.berezinian_mul_berezinian hfin e e' e''

/-- With one even and one odd part the Berezinian is `det a / det b`. -/
theorem berezinian_eq_det_mul_inv {p q : ℤ} (hp : Even p) (hq : Odd q)
    (h : ∀ g, g ≠ p → g ≠ q → Subsingleton (V g)) (e e' : GradedBasis V) :
    berezinian e e' = (e p).det (e' p) * ((e q).det (e' q))⁻¹ :=
  FurtherNotions.OddSymplectic.berezinian_eq_det_mul_inv hp hq h e e'

/-- The half-densities on a finite-dimensional graded space are the multiples of the half-density
of a fixed basis. -/
theorem isHalfDensity_iff (hfin : {g | Nontrivial (V g)}.Finite) (e₀ : GradedBasis V)
    (Ψ : GradedBasis V → X) :
    IsHalfDensity Ψ ↔ ∃ x, Ψ = fun e => |berezinian e₀ e| ^ (1 / 2 : ℝ) • x :=
  FurtherNotions.OddSymplectic.isHalfDensity_iff hfin e₀ Ψ

open MeasureTheory in
/-- **Half-densities are square roots of volumes**: where the only part has even degree, the root of
the volume of the parallelepiped of a basis is one, for every translation invariant measure. -/
theorem isHalfDensity_sqrt_volume {p : ℤ} (hp : Even p) (h : ∀ g ≠ p, Subsingleton (V g))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (φ : V p ≃ₗ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsHalfDensity fun e : GradedBasis V =>
      (μ (parallelepiped fun i => φ (e p i))).toReal ^ (1 / 2 : ℝ) :=
  FurtherNotions.OddSymplectic.isHalfDensity_sqrt_measure hp h φ μ

/-- With infinitely many non-zero parts only zero is a half-density. -/
theorem isHalfDensity_eq_zero (hinf : {g | Nontrivial (V g)}.Infinite) {Ψ : GradedBasis V → X}
    (h : IsHalfDensity Ψ) : Ψ = 0 :=
  FurtherNotions.OddSymplectic.eq_zero_of_infinite hinf h

open FurtherNotions.OddSymplectic in
/-- **The transformation of the torsion**: on `A ⊕ A^*` a half-density is multiplied by the absolute
value of the Berezinian of a change of basis of `A` when the basis of `A^*` changes to the dual
one. -/
theorem isHalfDensity_cotangent [∀ g, FiniteDimensional ℝ (V g)]
    (hfin : {g | Nontrivial (V g)}.Finite) {Ψ : GradedBasis (Cotangent V) → X}
    (h : IsHalfDensity Ψ) (u u' : GradedBasis V) :
    Ψ (cotangentBasis u') = |berezinian u u'| • Ψ (cotangentBasis u) :=
  FurtherNotions.OddSymplectic.apply_cotangentBasis hfin h u u'

/-- **Half-densities multiply**: those of two spaces have exactly one product, a half-density on the
product of the spaces. -/
theorem isHalfDensity_prod {V' : ℤ → Type} [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
    [∀ g, FiniteDimensional ℝ (V g)] [∀ g, FiniteDimensional ℝ (V' g)]
    (hfin : {g | Nontrivial (V g)}.Finite) (hfin' : {g | Nontrivial (V' g)}.Finite)
    {Ψ : GradedBasis V → ℝ} {Ψ' : GradedBasis V' → ℝ} (h : IsHalfDensity Ψ)
    (h' : IsHalfDensity Ψ') :
    ∃! Φ : GradedBasis (fun g => V g × V' g) → ℝ, IsHalfDensity Φ ∧ ∀ e e' f,
      (∀ g, Set.range (f g) = Set.range (fun i => ((e g i, 0) : V g × V' g)) ∪
        Set.range (fun i => ((0, e' g i) : V g × V' g))) → Φ f = Ψ e * Ψ' e' :=
  FurtherNotions.OddSymplectic.existsUnique_isHalfDensity_prod hfin hfin' h h'

end Bases

/-! ### The graded Euler field -/

section Euler

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The coordinate that belongs to the vector `e g i` of a graded basis. -/
def coordinate (e : GradedBasis V) (g : ℤ) (i : Fin (finrank ℝ (V g))) :
    List (GradedSpace.ofDegrees V).Point → ℝ
  | [⟨⟨h⟩, v⟩] => if hg : h = g then (e g).coord i (hg ▸ v) else 0
  | _ => 0

/-- A coordinate on the part `V g` is linear of degree `g`. -/
theorem hasDegree_coordinate (e : GradedBasis V) (g : ℤ) (i : Fin (finrank ℝ (V g))) :
    HasDegree g (coordinate e g i) := by
  intro l hl
  match l with
  | [] | _ :: _ :: _ => rfl
  | [⟨⟨h⟩, v⟩] =>
    exact dif_neg fun hg => hl (by simpa [GradedSpace.listDegree, GradedSpace.ofDegrees] using hg)

private theorem isLinearFunctional_coordinate (e : GradedBasis V) (g : ℤ) (i : Fin (finrank ℝ (V g))) :
    IsLinearFunctional (coordinate e g i) g := by
  refine ⟨fun l hl => ?_, fun b => funext fun l => ?_⟩
  · match l with
    | [] | _ :: _ :: _ => rfl
    | [_] => exact absurd rfl hl
  · by_cases h : (GradedSpace.ofDegrees V).listDegree l = g
    · rw [twist, h]; rfl
    · simp [twist, hasDegree_coordinate e g i l h]

private theorem sum_mul_coordinate (e : GradedBasis V) (g : ℤ) (l : List (GradedSpace.ofDegrees V).Point)
    {f : List (GradedSpace.ofDegrees V).Point → ℝ}
    (hf : f ∈ formalFunctions (GradedSpace.ofDegrees V) ℝ) :
    ∑ i, mul (coordinate e g i) (fun k => f (⟨⟨g⟩, e g i⟩ :: k)) l =
      (l.map fun y => y.1.down).count g * f l := by
  induction l generalizing f with
  | nil => simp [mul_linear_nil (isLinearFunctional_coordinate e g _)]
  | cons y l ih =>
    have key : ∀ i, mul (coordinate e g i) (fun k => f (⟨⟨g⟩, e g i⟩ :: k)) (y :: l) =
        coordinate e g i [y] * f (⟨⟨g⟩, e g i⟩ :: l) +
          mul (coordinate e g i) (fun k => f (y :: ⟨⟨g⟩, e g i⟩ :: k)) l := fun i => by
      rw [mul_linear_cons (isLinearFunctional_coordinate e g i)]
      congr 1
      have : insertion y (fun k => f (⟨⟨g⟩, e g i⟩ :: k)) =
          koszulSign ℝ g y.1.down • fun k => f (y :: ⟨⟨g⟩, e g i⟩ :: k) :=
        funext fun k => hf.2.2 [] k ⟨⟨g⟩, e g i⟩ y
      rw [this, mul_smul']
      show koszulSign ℝ g y.1.down * (koszulSign ℝ g y.1.down * _) = _
      rw [← mul_assoc, koszulSign_mul_self, one_mul]
    simp only [key, Finset.sum_add_distrib]
    refine (congrArg _ (ih (insertion_mem hf y))).trans ?_
    obtain ⟨⟨h⟩, v⟩ := y
    by_cases hg : h = g
    · subst hg
      let F : V h →ₗ[ℝ] ℝ :=
        { toFun := fun v => f (⟨⟨h⟩, v⟩ :: l)
          map_add' := fun v v' => hf.1 [] l ⟨h⟩ v v'
          map_smul' := fun a v => hf.2.1 [] l ⟨h⟩ a v }
      have hF : ∑ i, coordinate e h i [⟨⟨h⟩, v⟩] * F (e h i) = F v := by
        conv_rhs => rw [← (e h).sum_repr v, map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (congrArg (· * F (e h i)) (dif_pos rfl)).trans (map_smul F _ _).symm
      refine (congrArg (· + _) hF).trans ?_
      rw [List.map_cons, List.count_cons_self, Nat.cast_succ, add_mul, one_mul, add_comm]
      rfl
    · simp [coordinate, hg, insertion]

/-- **The graded Euler field** `∑ |xⁱ| xⁱ ∂/∂xⁱ`, in the coordinates of any graded basis, tells the
degree: a formal function has degree `m` exactly when the field multiplies it by `m`. -/
theorem hasDegree_iff_euler (e : GradedBasis V) {f : List (GradedSpace.ofDegrees V).Point → ℝ}
    (hf : f ∈ formalFunctions (GradedSpace.ofDegrees V) ℝ) (m : ℤ) :
    HasDegree m f ↔ ∀ l, ∑ᶠ g : ℤ,
      g * ∑ i, mul (coordinate e g i) (fun k => f (⟨⟨g⟩, e g i⟩ :: k)) l = m * f l := by
  have key : ∀ l, ∑ᶠ g : ℤ, g * ∑ i, mul (coordinate e g i) (fun k => f (⟨⟨g⟩, e g i⟩ :: k)) l =
      (GradedSpace.ofDegrees V).listDegree l * f l := fun l => by
    simp only [sum_mul_coordinate e _ l hf]
    rw [finsum_eq_sum_of_support_subset (s := (l.map fun y => y.1.down).toFinset)]
    · rw [GradedSpace.listDegree, show (l.map fun y => (GradedSpace.ofDegrees V).degree y.1) =
        l.map fun y => y.1.down from rfl, Finset.sum_list_count]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by simp; ring
    · intro g hg
      by_contra h
      exact hg (by simp [List.count_eq_zero.2 fun hm => h (List.mem_toFinset.2 hm)])
  refine ⟨fun h l => ?_, fun h l hl => ?_⟩
  · rw [key]
    by_cases hl : (GradedSpace.ofDegrees V).listDegree l = m
    · rw [hl]
    · rw [h l hl, mul_zero, mul_zero]
  · have := (key l).symm.trans (h l)
    rw [← sub_eq_zero, ← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by exact_mod_cast hl))

end Euler

end BVBFV.OddSymplecticSanity

end
