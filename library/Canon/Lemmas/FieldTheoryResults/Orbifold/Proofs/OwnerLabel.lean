/-
Where the weight of an edge may act at a tetrahedron of the dual graph.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weights

/-!
# The weight of an edge at either leg of a coupon

At a tetrahedron every edge lies on two of the four triangles, and the region of the edge is
one of the three regions beside each of the two lines.  A power of `ψ` on that region may act on
either line: the six laws of `α` and of `ᾱ` as maps of multimodules move it.

Exponents are recorded by rows: for each of the two lines on a base of a coupon the powers of
the weights of its three regions `left`, first sheet, second sheet.

## Main definitions

* `FieldTheoryResults.Orbifold.rowWeight D u`: the weights `u` on two lines.
* `FieldTheoryResults.Orbifold.weightedCoupon D ε u v`: `α` or `ᾱ` between two rows of weights.
* `FieldTheoryResults.Orbifold.couponLabel D ε n`: the colour of a coupon with the power `n i j` for the
  edge `ij`, weights in the places of `DefectTQFT.SpecialOrbifoldDatum.tetrahedronLabel`.

## Main results

* `FieldTheoryResults.Orbifold.couponLabel_add_edge`: the power of an edge may be added at either leg.
* `FieldTheoryResults.Orbifold.tetrahedronLabel_eq`: the colour of a coupon of the dual graph has this
  form.
-/

open CategoryTheory MonoidalCategory DefectTQFT DGGPR BordismB

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

section Powers

variable {C : Type u} [Category.{v} C]

/-- A relation between single weights around a morphism gives one between their powers. -/
theorem semiconj_pow {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y} {h : X ⟶ Y} (e : f ≫ h = h ≫ g)
    (m : ℕ) : (End.of f ^ m : End X) ≫ h = h ≫ (End.of g ^ m : End Y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, End.mul_def, Category.assoc]
    rw [ih]
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker e _).trans (Category.assoc _ _ _))

/-- Two commuting maps that agree before a morphism have powers that agree before it. -/
theorem pow_comp_eq {X Y : C} {f g : X ⟶ X} {h : X ⟶ Y} (e : f ≫ h = g ≫ h)
    (c : f ≫ g = g ≫ f) (m : ℕ) : (End.of f ^ m : End X) ≫ h = (End.of g ^ m : End X) ≫ h := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : f ≫ (End.of g ^ m : End X) = (End.of g ^ m : End X) ≫ f :=
      (semiconj_pow c.symm m).symm
    calc
      _ = f ≫ (End.of f ^ m : End X) ≫ h := by
        simp only [pow_succ, End.mul_def, Category.assoc]
      _ = (End.of g ^ m : End X) ≫ f ≫ h := by rw [ih, reassoc_of% hc]
      _ = _ := by rw [e]; simp only [pow_succ', End.mul_def, Category.assoc]

/-- Two commuting maps that agree after a morphism have powers that agree after it. -/
theorem comp_pow_eq {X Y : C} {f g : Y ⟶ Y} {h : X ⟶ Y} (e : h ≫ f = h ≫ g)
    (c : f ≫ g = g ≫ f) (m : ℕ) : h ≫ (End.of f ^ m : End Y) = h ≫ (End.of g ^ m : End Y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : (End.of g ^ m : End Y) ≫ f = f ≫ (End.of g ^ m : End Y) :=
      semiconj_pow c.symm m
    calc
      _ = h ≫ (End.of f ^ m : End Y) ≫ f := by
        simp only [pow_succ', End.mul_def]
      _ = h ≫ f ≫ (End.of g ^ m : End Y) := by rw [reassoc_of% ih, hc]
      _ = _ := by rw [reassoc_of% e]; simp only [pow_succ, End.mul_def]

variable [MonoidalCategory C]

/-- Powers of whiskered maps. -/
theorem whiskerRight_pow {X : C} (f : End X) (Y : C) (m : ℕ) :
    (f ^ m : End X) ▷ Y = (End.of (f ▷ Y) ^ m : End (X ⊗ Y)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, End.mul_def, comp_whiskerRight, ← ih]

/-- Powers of whiskered maps, on the left. -/
theorem whiskerLeft_pow {X : C} (f : End X) (Y : C) (m : ℕ) :
    Y ◁ (f ^ m : End X) = (End.of (Y ◁ f) ^ m : End (Y ⊗ X)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, End.mul_def, MonoidalCategory.whiskerLeft_comp, ← ih]

end Powers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The weight of one of the three regions beside a line: `0` the left one, `1` and `2` the two
sheets. -/
def regionWeight (a : Fin 3) : End D.T :=
  ![End.of D.leftWeight.hom, End.of (D.sheetWeight 0).hom, End.of (D.sheetWeight 1).hom] a

/-- The weights of the regions commute. -/
theorem regionWeight_commute (a b : Fin 3) : Commute (regionWeight D a) (regionWeight D b) := by
  have h : ∀ i j : Fin 2, (D.sheetWeight i).hom ≫ (D.sheetWeight j).hom =
      (D.sheetWeight j).hom ≫ (D.sheetWeight i).hom := fun i j =>
    actRightBy_naturality (D.actAt_sheetWeight j i) _
  fin_cases a <;> fin_cases b <;>
    simp only [Commute, SemiconjBy, regionWeight, End.mul_def] <;>
    first
      | rfl
      | exact D.leftWeight_sheetWeight _
      | exact (D.leftWeight_sheetWeight _).symm
      | exact h _ _

/-- The weights `x` of the three regions of one line. -/
def lineWeight (x : Fin 3 → ℕ) : End D.T :=
  regionWeight D 0 ^ x 0 * regionWeight D 1 ^ x 1 * regionWeight D 2 ^ x 2

/-- No weights. -/
theorem lineWeight_zero : lineWeight D 0 = 1 := by
  simp [lineWeight]

/-- Weights of one line multiply by adding exponents. -/
theorem lineWeight_add (x y : Fin 3 → ℕ) :
    lineWeight D (x + y) = lineWeight D x * lineWeight D y := by
  have c : ∀ a b : Fin 3, ∀ m n : ℕ,
      Commute (regionWeight D a ^ m) (regionWeight D b ^ n) := fun a b m n =>
    (regionWeight_commute D a b).pow_pow m n
  simp only [lineWeight, Pi.add_apply, pow_add]
  have h1 := c 1 0 (x 1) (y 0)
  have h2 := c 2 0 (x 2) (y 0)
  have h3 := c 2 1 (x 2) (y 1)
  calc
    _ = regionWeight D 0 ^ x 0 * (regionWeight D 0 ^ y 0 * regionWeight D 1 ^ x 1) *
        (regionWeight D 1 ^ y 1 * regionWeight D 2 ^ x 2) * regionWeight D 2 ^ y 2 := by
      simp only [mul_assoc]
    _ = regionWeight D 0 ^ x 0 * (regionWeight D 1 ^ x 1 * regionWeight D 0 ^ y 0) *
        (regionWeight D 2 ^ x 2 * regionWeight D 1 ^ y 1) * regionWeight D 2 ^ y 2 := by
      rw [h1.eq, h3.eq]
    _ = regionWeight D 0 ^ x 0 * regionWeight D 1 ^ x 1 *
        (regionWeight D 0 ^ y 0 * regionWeight D 2 ^ x 2) * regionWeight D 1 ^ y 1 *
          regionWeight D 2 ^ y 2 := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← h2.eq]; simp only [mul_assoc]

/-- The weight of one region. -/
theorem lineWeight_single (a : Fin 3) (m : ℕ) :
    lineWeight D (Pi.single a m) = regionWeight D a ^ m := by
  fin_cases a <;> simp [lineWeight]

/-- Exponents of the weights on the regions of two lines side by side. -/
abbrev Row : Type := Fin 2 → Fin 3 → ℕ

/-- The power `m` on the region `a` of the line `p` of a row, and nothing elsewhere. -/
def Row.single (p : Fin 2) (a : Fin 3) (m : ℕ) : Row :=
  Pi.single p (Pi.single a m)

/-- The weights of a row. -/
def rowWeight (u : Row) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (lineWeight D (u 0) : D.T ⟶ D.T) ⊗ₘ (lineWeight D (u 1) : D.T ⟶ D.T)

/-- Rows multiply by adding exponents. -/
theorem rowWeight_add (u v : Row) : rowWeight D (u + v) = rowWeight D u ≫ rowWeight D v := by
  simp only [rowWeight, Pi.add_apply, MonoidalCategory.tensorHom_comp_tensorHom]
  congr 1 <;> rw [add_comm, lineWeight_add] <;> rfl

/-- No weights on a row. -/
theorem rowWeight_zero : rowWeight D 0 = 𝟙 _ := by
  simp [rowWeight, lineWeight_zero]

/-- A power on the first line. -/
theorem rowWeight_single_zero (a : Fin 3) (m : ℕ) :
    rowWeight D (Row.single 0 a m) = (regionWeight D a ^ m : End D.T) ▷ D.T := by
  simp only [rowWeight, Row.single, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), lineWeight_single, lineWeight_zero]
  exact tensorHom_id _ _

/-- A power on the second line. -/
theorem rowWeight_single_one (a : Fin 3) (m : ℕ) :
    rowWeight D (Row.single 1 a m) = D.T ◁ (regionWeight D a ^ m : End D.T) := by
  simp only [rowWeight, Row.single, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), lineWeight_single, lineWeight_zero]
  exact id_tensorHom _ _

/-- The colour `α` or `ᾱ` between two rows of weights. -/
def weightedCoupon (ε : ℤˣ) (u v : Row) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  rowWeight D u ≫ (if ε = 1 then D.alpha else D.alphaBar) ≫ rowWeight D v

/-- A weight put below the coupon joins the lower row. -/
theorem rowWeight_weightedCoupon (ε : ℤˣ) (x u v : Row) :
    rowWeight D x ≫ weightedCoupon D ε u v = weightedCoupon D ε (u + x) v := by
  rw [add_comm u x, weightedCoupon, weightedCoupon, rowWeight_add, Category.assoc]

/-- A weight put above the coupon joins the upper row. -/
theorem weightedCoupon_rowWeight (ε : ℤˣ) (x u v : Row) :
    weightedCoupon D ε u v ≫ rowWeight D x = weightedCoupon D ε u (v + x) := by
  simp only [weightedCoupon, rowWeight_add, Category.assoc]

/-- A relation at the bare coupon holds between all rows. -/
theorem weightedCoupon_move {ε : ℤˣ} {x y x' y' : Row}
    (h : weightedCoupon D ε x y = weightedCoupon D ε x' y') (u v : Row) :
    weightedCoupon D ε (u + x) (v + y) = weightedCoupon D ε (u + x') (v + y') := by
  have e : ∀ a b, weightedCoupon D ε (u + a) (v + b) =
      rowWeight D u ≫ weightedCoupon D ε a b ≫ rowWeight D v := fun a b => by
    rw [weightedCoupon_rowWeight, rowWeight_weightedCoupon, add_comm a u, add_comm b v]
  rw [e, e, h]

/-- The six laws: for `α` and `ᾱ`, the two places of each edge of the tetrahedron agree.  The
row `x` lies on the lines `013, 123` and `y` on `023, 012`, whichever of them is below. -/
theorem edge_moves (ε : ℤˣ) (m : ℕ) :
    let F := fun x y : Row => if ε = 1 then weightedCoupon D ε x y else weightedCoupon D ε y x
    F (Row.single 0 0 m) 0 = F 0 (Row.single 0 0 m) ∧
    F (Row.single 0 1 m) 0 = F 0 (Row.single 1 1 m) ∧
    F (Row.single 1 1 m) 0 = F 0 (Row.single 1 2 m) ∧
    F (Row.single 1 2 m) 0 = F 0 (Row.single 0 2 m) ∧
    F (Row.single 0 2 m) 0 = F (Row.single 1 0 m) 0 ∧
    F 0 (Row.single 0 1 m) = F 0 (Row.single 1 0 m) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  all_goals
    simp only [show ((-1 : ℤˣ) = 1) = False from eq_false (by decide), if_true, if_false,
      weightedCoupon, rowWeight_zero, Category.id_comp, Category.comp_id, rowWeight_single_zero,
      rowWeight_single_one, whiskerRight_pow, whiskerLeft_pow]
  · have h13 : (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha = D.T ◁ D.leftWeight.hom ≫ D.alpha :=
      D.sheetWeight_comp 1 D.contraction_alpha
    have h02 : D.alpha ≫ (D.sheetWeight 0).hom ▷ D.T = D.alpha ≫ D.T ◁ D.leftWeight.hom := by
      rw [show D.alpha = D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft from
        D.alpha_contraction.symm, Category.assoc, Category.assoc]
      exact congrArg _ (contraction_actRightBy (D.actAt_mul 0) D.bimodule.mul_actLeft
        D.isCentralEnd_psi)
    refine ⟨semiconj_pow D.alpha_leftWeight m, semiconj_pow D.alpha_sheetWeight_first m,
      semiconj_pow D.alpha_sheetWeight_second m, semiconj_pow D.alpha_sheetWeight_third m,
      ?_, ?_⟩
    · exact pow_comp_eq h13 (whisker_exchange _ _).symm m
    · exact comp_pow_eq h02 (whisker_exchange _ _).symm m
  · have hL : D.leftWeight.hom ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ D.leftWeight.hom ▷ D.T := by
      have h := actLeftBy_naturality D.alphaBar_left.symm D.psi.hom
      rwa [actLeftBy_actFirstLeft] at h
    have h01 : D.T ◁ (D.sheetWeight 0).hom ≫ D.alphaBar =
        D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T := by
      have h := actRightBy_naturality D.alphaBar_right_first.symm D.psi.hom
      rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
    have h12 : D.T ◁ (D.sheetWeight 1).hom ≫ D.alphaBar =
        D.alphaBar ≫ D.T ◁ (D.sheetWeight 0).hom := by
      have h := actRightBy_naturality D.alphaBar_right_second.symm D.psi.hom
      rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
    have h23 : (D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar =
        D.alphaBar ≫ D.T ◁ (D.sheetWeight 1).hom := by
      have h := actRightBy_naturality D.alphaBar_right_third.symm D.psi.hom
      rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h
    have h02 : (D.sheetWeight 0).hom ▷ D.T ≫ D.alphaBar =
        D.T ◁ D.leftWeight.hom ≫ D.alphaBar :=
      D.sheetWeight_comp 0 D.contraction_alphaBar
    have h13 : D.alphaBar ≫ (D.sheetWeight 1).hom ▷ D.T =
        D.alphaBar ≫ D.T ◁ D.leftWeight.hom := by
      rw [show D.alphaBar = D.alphaBar ≫ contraction (D.actAt 1) D.bimodule.actLeft from
        D.alphaBar_contraction.symm, Category.assoc, Category.assoc]
      exact congrArg _ (contraction_actRightBy (D.actAt_mul 1) D.bimodule.mul_actLeft
        D.isCentralEnd_psi)
    refine ⟨(semiconj_pow hL m).symm, (semiconj_pow h01 m).symm, (semiconj_pow h12 m).symm,
      (semiconj_pow h23 m).symm, ?_, ?_⟩
    · exact comp_pow_eq h13 (whisker_exchange _ _).symm m
    · exact pow_comp_eq h02 (whisker_exchange _ _).symm m

/-- Single weights add. -/
theorem Row.single_add (p : Fin 2) (a : Fin 3) (m n : ℕ) :
    Row.single p a (m + n) = Row.single p a m + Row.single p a n := by
  simp only [Row.single, Pi.single_add]

/-- No weight. -/
theorem Row.single_zero (p : Fin 2) (a : Fin 3) : Row.single p a 0 = 0 := by
  simp only [Row.single, Pi.single_zero]

/-- The weights that the colour of a coupon carries on the lines `013` and `123`. -/
def lowRow (n : Fin 4 → Fin 4 → ℕ) : Row :=
  Row.single 1 0 (n 1 3)

/-- The weights that the colour of a coupon carries on the lines `023` and `012`. -/
def highRow (n : Fin 4 → Fin 4 → ℕ) : Row :=
  Row.single 0 0 (n 0 3) + Row.single 0 2 (n 2 3) + Row.single 1 0 (n 0 2) +
    Row.single 1 1 (n 0 1) + Row.single 1 2 (n 1 2)

/-- The weights of the lines `013, 123` add. -/
theorem lowRow_add (n n' : Fin 4 → Fin 4 → ℕ) : lowRow (n + n') = lowRow n + lowRow n' :=
  Row.single_add _ _ _ _

/-- The weights of the lines `023, 012` add. -/
theorem highRow_add (n n' : Fin 4 → Fin 4 → ℕ) : highRow (n + n') = highRow n + highRow n' := by
  simp only [highRow, Pi.add_apply, Row.single_add]
  abel

/-- The coupon between the row `x` on `013, 123` and the row `y` on `023, 012`. -/
def orientedCoupon (ε : ℤˣ) (x y : Row) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  if ε = 1 then weightedCoupon D ε x y else weightedCoupon D ε y x

/-- A relation at the bare coupon holds between all rows on the faces. -/
theorem orientedCoupon_move {ε : ℤˣ} {x y x' y' : Row}
    (h : orientedCoupon D ε x y = orientedCoupon D ε x' y') (u v : Row) :
    orientedCoupon D ε (u + x) (v + y) = orientedCoupon D ε (u + x') (v + y') := by
  unfold orientedCoupon at h ⊢
  split_ifs at h ⊢ with hε
  · exact weightedCoupon_move D h u v
  · exact weightedCoupon_move D h v u

/-- The colour of a coupon of sign `ε` with the power `n i j` of `ψ` for the edge `ij`. -/
def couponLabel (ε : ℤˣ) (n : Fin 4 → Fin 4 → ℕ) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  orientedCoupon D ε (lowRow n) (highRow n)

/-- The position on its base of the line towards the face without the vertex `f`. -/
def legPos (f : Fin 4) : Fin 2 := ![1, 0, 0, 1] f

/-- Whether that line leaves the coupon at the top. -/
def legTop (ε : ℤˣ) (f : Fin 4) : Bool := decide (f = 1 ∨ f = 3) == decide (ε = 1)

/-- The positions are those of `legFaces`. -/
theorem legFaces_legPos (ε : ℤˣ) (f : Fin 4) :
    (SpecialOrbifoldDatum.legFaces ε (legTop ε f))[(legPos f : ℕ)]? = some f := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases f <;> rfl

/-- The first vertex of the edge of the region `a` in the face without `f`. -/
def edgeStart (f : Fin 4) (a : Fin 3) : Fin 4 := f.succAbove (![0, 0, 1] a)

/-- The last vertex of the edge of the region `a` in the face without `f`. -/
def edgeEnd (f : Fin 4) (a : Fin 3) : Fin 4 := f.succAbove (![2, 1, 2] a)

/-- The exponent `m` at the edge `ij` and nothing elsewhere. -/
def edgeExponent (i j : Fin 4) (m : ℕ) : Fin 4 → Fin 4 → ℕ :=
  fun i' j' => if i' = i ∧ j' = j then m else 0

/-- The coupon with the weight `g` put on the line towards the face without `f`. -/
def insertOnLeg (ε : ℤˣ) (f : Fin 4) (g : D.T ⟶ D.T) (x : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  let h : D.T ⊗ D.T ⟶ D.T ⊗ D.T := if legPos f = 0 then g ▷ D.T else D.T ◁ g
  if legTop ε f then x ≫ h else h ≫ x

/-- A weight on a leg joins the row of that leg. -/
theorem insertOnLeg_regionWeight (ε : ℤˣ) (f : Fin 4) (a : Fin 3) (m : ℕ) (u v : Row) :
    insertOnLeg D ε f (regionWeight D a ^ m : End D.T) (orientedCoupon D ε u v) =
      if f = 0 ∨ f = 2 then orientedCoupon D ε (u + Row.single (legPos f) a m) v
      else orientedCoupon D ε u (v + Row.single (legPos f) a m) := by
  have key : (if legPos f = 0 then (regionWeight D a ^ m : End D.T) ▷ D.T
      else D.T ◁ (regionWeight D a ^ m : End D.T)) = rowWeight D (Row.single (legPos f) a m) := by
    rcases (show legPos f = 0 ∨ legPos f = 1 by omega) with h | h <;> rw [h]
    · exact (rowWeight_single_zero D a m).symm
    · exact (rowWeight_single_one D a m).symm
  unfold insertOnLeg orientedCoupon
  dsimp only
  rw [key]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases f <;>
    simp [legTop, rowWeight_weightedCoupon, weightedCoupon_rowWeight]

/-- **The weight of an edge may act at either leg**: adding the power `m` to the edge of the
region `a` in the face without `f` is the weight `ψ ^ m` on that region of the line towards
that face. -/
theorem couponLabel_add_edge (ε : ℤˣ) (f : Fin 4) (a : Fin 3) (n : Fin 4 → Fin 4 → ℕ) (m : ℕ) :
    couponLabel D ε (n + edgeExponent (edgeStart f a) (edgeEnd f a) m) =
      insertOnLeg D ε f (regionWeight D a ^ m : End D.T) (couponLabel D ε n) := by
  obtain ⟨r03, r01, r12, r23, r13, r02⟩ := edge_moves D ε m
  have move : ∀ {x y x' y' : Row}, orientedCoupon D ε x y = orientedCoupon D ε x' y' →
      orientedCoupon D ε (lowRow n + x) (highRow n + y) =
        orientedCoupon D ε (lowRow n + x') (highRow n + y') :=
    fun h => orientedCoupon_move D h _ _
  have q03 := move r03
  have q01 := move r01
  have q12 := move r12
  have q23 := move r23
  have q13 := move r13
  have q02 := move r02
  simp only [add_zero] at q03 q01 q12 q23 q13 q02
  rw [couponLabel, couponLabel, insertOnLeg_regionWeight, lowRow_add, highRow_add]
  fin_cases f <;> fin_cases a <;>
    simp [lowRow, highRow, edgeExponent, edgeStart, edgeEnd, legPos, Row.single_zero,
      Fin.succAbove, Fin.ext_iff] <;>
    first
      | assumption
      | (symm; assumption)

/-- Powers of the surface weight are central. -/
theorem isCentralEnd_psiPow (n : ℕ) : IsCentralEnd (D.psiPow n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [SpecialOrbifoldDatum.psiPow, End.one_def]
  | succ n ih =>
    have e : D.psiPow (n + 1) = D.psi.hom ≫ D.psiPow n := by
      simp only [SpecialOrbifoldDatum.psiPow, pow_succ, End.mul_def]
    rw [e]
    exact D.isCentralEnd_psi.comp ih

/-- A power of the surface weight acting from the left is the power of the left weight. -/
theorem actLeftBy_psiPow (n : ℕ) :
    actLeftBy D.bimodule.actLeft (D.psiPow n) = (regionWeight D 0 ^ n : End D.T) := by
  induction n with
  | zero =>
    simp only [SpecialOrbifoldDatum.psiPow, pow_zero, End.one_def]
    exact actLeftBy_id D.bimodule.one_actLeft
  | succ n ih =>
    have e : D.psiPow (n + 1) = D.psi.hom ≫ D.psiPow n := by
      simp only [SpecialOrbifoldDatum.psiPow, pow_succ, End.mul_def]
    rw [e, ← actLeftBy_comp D.bimodule.mul_actLeft _ (isCentralEnd_psiPow D n).mul_right, ih,
      pow_succ, End.mul_def]
    rfl

/-- A power of the surface weight acting through a sheet is the power of the weight of that
sheet. -/
theorem actRightBy_psiPow (i : Fin 2) (n : ℕ) :
    actRightBy (D.actAt i) (D.psiPow n) = (regionWeight D i.succ ^ n : End D.T) := by
  induction n with
  | zero =>
    simp only [SpecialOrbifoldDatum.psiPow, pow_zero, End.one_def]
    exact actRightBy_id (D.actAt_one i)
  | succ n ih =>
    have e : D.psiPow (n + 1) = D.psi.hom ≫ D.psiPow n := by
      simp only [SpecialOrbifoldDatum.psiPow, pow_succ, End.mul_def]
    rw [e, ← actRightBy_comp (D.actAt_mul i) _ (isCentralEnd_psiPow D n).mul_left, ih,
      pow_succ, End.mul_def]
    fin_cases i <;> rfl

section Owner

variable {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ')

/-- The exponents that a choice of owners gives to the edges of a tetrahedron. -/
def ownerExponent (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) (i j : Fin 4) : ℕ :=
  if h : i < j then SpecialOrbifoldDatum.psiExponent t owner s i j h else 0

/-- **The colour of a coupon of the dual graph** is the coupon with these exponents. -/
theorem tetrahedronLabel_eq (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) :
    D.tetrahedronLabel t owner s =
      Arrow.mk (couponLabel D (t.sign s) (ownerExponent t owner s)) := by
  have h0 : actRightBy D.actFst = actRightBy (D.actAt 0) := rfl
  have h1 : actRightBy D.actSnd = actRightBy (D.actAt 1) := rfl
  unfold SpecialOrbifoldDatum.tetrahedronLabel
  dsimp only
  simp only [h0, h1, actLeftBy_psiPow, actRightBy_psiPow]
  have hl : rowWeight D (lowRow (ownerExponent t owner s)) =
      D.T ◁ (regionWeight D 0 ^ ownerExponent t owner s 1 3 : End D.T) :=
    rowWeight_single_one D 0 _
  have hh : rowWeight D (highRow (ownerExponent t owner s)) =
      (((regionWeight D 0 ^ ownerExponent t owner s 0 3 : End D.T) : D.T ⟶ D.T) ≫
        (regionWeight D 2 ^ ownerExponent t owner s 2 3 : End D.T)) ⊗ₘ
      (((regionWeight D 0 ^ ownerExponent t owner s 0 2 : End D.T) : D.T ⟶ D.T) ≫
        (regionWeight D 1 ^ ownerExponent t owner s 0 1 : End D.T) ≫
          (regionWeight D 2 ^ ownerExponent t owner s 1 2 : End D.T)) := by
    simp only [highRow, rowWeight_add, rowWeight_single_zero, rowWeight_single_one]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  unfold couponLabel orientedCoupon
  by_cases hε : t.sign s = 1
  · rw [if_pos hε, if_pos hε, weightedCoupon, if_pos hε, hl, hh]
    rfl
  · rw [if_neg hε, if_neg hε, weightedCoupon, if_neg hε, hl, hh]
    rfl

end Owner

end FieldTheoryResults.Orbifold
