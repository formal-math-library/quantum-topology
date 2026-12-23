import Canon.Lemmas.DerivedGeometry.ModuleDescentNerve
import Canon.Lemmas.DerivedGeometry.ModuleDescentUnits
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Elements
import Mathlib.RingTheory.Grassmannian

/-!
# The sheaves `O(d)` as descent data

A row with an entry one over an algebra is a point of a projective space, the kernel of the linear
form with these values.  Two rows over one point are proportional, and the powers of the factor glue
the rings of a family of rows to the sheaf `O(d)`.  On the projective line with its two affine lines
the sections are the polynomials of degree at most `d`.

## Main definitions and results

* `DerivedGeometry.rowPoint`: the point of a row.
* `DerivedGeometry.rowTwist h d`: the sheaf `O(d)` along the points of a family of rows.
* `DerivedGeometry.exists_section_iff`: the sections on the projective line.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

section Rows

open TensorProduct Module.Grassmannian

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {σ : Type} [Fintype σ]

/-- The linear form with given values. -/
def rowMap (a : σ → A) : A ⊗[k] (σ → k) →ₗ[A] A :=
  (Fintype.linearCombination k a).liftBaseChange A

theorem rowMap_tmul (a : σ → A) (b : A) (x : σ → k) :
    rowMap a (b ⊗ₜ x) = b * ∑ m, x m • a m := by
  rw [rowMap, LinearMap.liftBaseChange_tmul, Fintype.linearCombination_apply, smul_eq_mul]

/-- Proportional forms have one kernel. -/
theorem ker_rowMap_mul {a b : σ → A} (c : Aˣ) (h : ∀ m, a m = c * b m) :
    LinearMap.ker (rowMap (k := k) a) = LinearMap.ker (rowMap b) := by
  have h' (x : A ⊗[k] (σ → k)) : rowMap (k := k) a x = c * rowMap b x := by
    refine LinearMap.congr_fun (f := rowMap (k := k) a) (g := (c : A) • rowMap b) ?_ x
    refine TensorProduct.AlgebraTensorModule.ext fun r x => ?_
    rw [LinearMap.smul_apply, rowMap_tmul, rowMap_tmul, smul_eq_mul, mul_left_comm]
    refine congrArg (r * ·) ((Finset.sum_congr rfl fun m _ => ?_).trans (Finset.mul_sum ..).symm)
    rw [h, mul_smul_comm]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, h', Units.mul_right_eq_zero]

variable [DecidableEq σ]

theorem rowMap_single (a : σ → A) (b : A) (m : σ) :
    rowMap (k := k) a (b ⊗ₜ Pi.single m 1) = b * a m := by
  rw [rowMap_tmul]
  simp [Pi.single_apply]

/-- A row with an entry one, as a point of projective space: the kernel of its form, whose quotient
is a line. -/
def rowPoint (a : σ → A) {m : σ} (h : a m = 1) : G(1, (A ⊗[k] (σ → k)); A) :=
  have e := (rowMap (k := k) a).quotKerEquivOfSurjective fun b =>
    ⟨b ⊗ₜ Pi.single m 1, by rw [rowMap_single, h, mul_one]⟩
  { toSubmodule := LinearMap.ker (rowMap a)
    finite_quotient := Module.Finite.equiv e.symm
    projective_quotient := Module.Projective.of_equiv e.symm
    rankAtStalk_eq p := by
      have := p.2
      have : Nontrivial A := p.nontrivial
      rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_self]
      rfl }

theorem map_rowPoint {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (a : σ → A) {m : σ}
    (h : a m = 1) :
    (map f (rowPoint (k := k) a h)).toSubmodule = LinearMap.ker (rowMap (f ∘ a)) := by
  let _ : Algebra A B := f.toAlgebra
  have : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq k A B)
  let N := LinearMap.ker (rowMap (k := k) a)
  let e : ((A ⊗[k] (σ → k)) ⧸ N) ≃ₗ[A] A := (rowMap (k := k) a).quotKerEquivOfSurjective fun b =>
    ⟨b ⊗ₜ Pi.single m 1, by rw [rowMap_single, h, mul_one]⟩
  have key : rowMap (f ∘ a) =
      ((e.baseChange A B).trans (AlgebraTensorModule.rid A B B)).toLinearMap ∘ₗ
        baseChangeMkQ B N := by
    refine TensorProduct.AlgebraTensorModule.ext fun b x => ?_
    rw [rowMap_tmul]
    have h₁ : (e.baseChange A B) (b ⊗ₜ[A] N.mkQ ((1 : A) ⊗ₜ[k] x)) =
        b ⊗ₜ[A] (rowMap a ((1 : A) ⊗ₜ[k] x)) := rfl
    refine Eq.trans ?_ (congrArg (AlgebraTensorModule.rid A B B) h₁).symm
    rw [AlgebraTensorModule.rid_tmul, rowMap_tmul, one_mul, Algebra.smul_def, mul_comm b]
    refine congrArg (· * b) ?_
    change _ = f _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => (map_smul f _ _).symm
  refine (map_toSubmodule f (rowPoint (k := k) a h)).trans ?_
  rw [key, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _)]
  rfl

/-- Rows with one kernel differ by a factor. -/
theorem eq_mul_of_ker_eq {a b : σ → A} {n : σ} (hb : b n = 1)
    (h : LinearMap.ker (rowMap (k := k) a) = LinearMap.ker (rowMap b)) (m : σ) :
    a m = a n * b m := by
  have hx : (1 : A) ⊗ₜ[k] Pi.single m (1 : k) - b m ⊗ₜ[k] Pi.single n (1 : k) ∈
      LinearMap.ker (rowMap (k := k) b) := by
    rw [LinearMap.mem_ker, map_sub, rowMap_single, rowMap_single, hb, one_mul, mul_one, sub_self]
  rw [← h, LinearMap.mem_ker, map_sub, rowMap_single, rowMap_single, one_mul, sub_eq_zero] at hx
  rw [hx, mul_comm]

end Rows

section Twist

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {σ : Type} [Fintype σ]
  [DecidableEq σ] {ι : Type (u + 1)} {a : ι → σ → A} {n : ι → σ} (h : ∀ i, a i (n i) = 1)

variable (k σ) in
/-- The algebras with a point of a projective space, a quotient line of a free module. -/
abbrev ProjectivePoints : Type (u + 1) :=
  (Module.Grassmannian.functor (R := k) (M := σ → k) 1 ⋙ uliftFunctor.{u + 1}).Elements

variable (k σ) in
/-- The rings of the points. -/
abbrev projectiveRings : nerve (ProjectivePoints k σ) ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π _)

variable (k) in
/-- The points of a family of rows. -/
abbrev rowChart (i : ι) : ProjectivePoints k σ :=
  ⟨CommAlgCat.of k A, ⟨rowPoint (a i) (h i)⟩⟩

/-- The points over `z` of a member of the family. -/
abbrev ChartPoint (i : ι) (z : (nerve (ProjectivePoints k σ)) _⦋0⦌) : Type (u + 1) :=
  PointOver (nervePoint (rowChart k h)) i z

variable {h} {i j : ι} {z : (nerve (ProjectivePoints k σ)) _⦋0⦌}

/-- The map of rings of a point of a chart. -/
abbrev chartMap (x : ChartPoint h i z) : A →+* pointRing (𝟙 _) (projectiveRings k σ) z :=
  projectionMap (𝟙 _) (projectiveRings k σ) (nervePoint (rowChart k h)) x

theorem chartMap_eq (x : ChartPoint h i z) : chartMap x = (pointHom x).1.hom.toRingHom :=
  projectionMap_nerveMap (CategoryOfElements.π _) x

/-- A coordinate at a point of a chart. -/
abbrev rowValue (x : ChartPoint h i z) (m : σ) : pointRing (𝟙 _) (projectiveRings k σ) z :=
  chartMap x (a i m)

theorem rowValue_self (x : ChartPoint h i z) : rowValue x (n i) = 1 :=
  (congrArg _ (h i)).trans (map_one _)

/-- The point of the projective space below a point of a chart. -/
theorem ker_rowValue (x : ChartPoint h i z) :
    LinearMap.ker (rowMap (k := k) (rowValue x)) = (nerveEquiv z).2.down.toSubmodule := by
  have e : Module.Grassmannian.map (pointHom x).1.hom (rowPoint (a i) (h i)) =
      (nerveEquiv z).2.down := congrArg ULift.down (pointHom x).2
  refine Eq.trans ?_ (congrArg Module.Grassmannian.toSubmodule e)
  refine Eq.trans ?_ (map_rowPoint (pointHom x).1.hom (a i) (h i)).symm
  refine congrArg (fun a => LinearMap.ker (rowMap (k := k) a)) (funext fun m => ?_)
  exact RingHom.congr_fun (chartMap_eq x) _

/-- The coordinates at two points over one are proportional. -/
theorem rowValue_eq_mul (x : ChartPoint h i z) (y : ChartPoint h j z) (m : σ) :
    rowValue x m = rowValue x (n j) * rowValue y m :=
  eq_mul_of_ker_eq (k := k) (rowValue_self y) ((ker_rowValue x).trans (ker_rowValue y).symm) m

/-- The factor between the coordinates at two points over one. -/
def rowFactor (x : ChartPoint h i z) (y : ChartPoint h j z) :
    (pointRing (𝟙 _) (projectiveRings k σ) z)ˣ where
  val := rowValue x (n j)
  inv := rowValue y (n i)
  val_inv := (rowValue_eq_mul x y (n i)).symm.trans (rowValue_self x)
  inv_val := (rowValue_eq_mul y x (n j)).symm.trans (rowValue_self y)

variable (k h) in
/-- The powers of the factor between the coordinates. -/
def rowUnits (d : ℤ) :
    OverlapUnits (𝟙 _) (projectiveRings k σ) (nervePoint (rowChart k h)) where
  unit _ _ w := rowFactor (overlap.fst w) (overlap.snd w) ^ (-d)
  natural i j w w' e := by
    let g := (pointMap (𝟙 _) (projectiveRings k σ) (overlap.edge e)).hom.toRingHom
    have hg : Units.map g.toMonoidHom (rowFactor (overlap.fst w) (overlap.snd w)) =
        rowFactor (overlap.fst w') (overlap.snd w') :=
      Units.ext (RingHom.congr_fun (overlap.projectionMap_fst (𝟙 _) (projectiveRings k σ) e) _).symm
    exact congrArg Units.val ((map_zpow (Units.map g.toMonoidHom) _ (-d)).trans
      (congrArg (· ^ (-d)) hg))
  cocycle i j l w := by
    refine Eq.trans (congrArg (· ^ (-d)) (Units.ext ?_)) (mul_zpow _ _ (-d))
    exact rowValue_eq_mul (overlap.fst (tripleOverlap.p₁₂ w))
      (overlap.fst (tripleOverlap.p₂₃ w)) (n l)

variable (k h) in
/-- The sheaf `O(d)` along the points of a family of rows: the rings, glued by the powers of the
factor between the coordinates. -/
abbrev rowTwist (d : ℤ) :
    ModuleDescentDatum (𝟙 _) (projectiveRings k σ) (nervePoint (rowChart k h)) :=
  (rowUnits k h d).datum

/-- The gluing of `O(d)` multiplies `1 ⊗ 1` by a power of the factor between the coordinates. -/
theorem rowTwist_glue (d : ℤ)
    (w : (overlap (nervePoint (rowChart k h)) i j : SSet.{u + 1}) _⦋0⦌) :
    ((rowTwist k h d).glue i j w).hom (extendOne _) =
      (rowFactor (overlap.fst w) (overlap.snd w) ^ (-d)).val •
        extendOne (chartMap (overlap.snd w)) :=
  unitIso_extendOne _ _ _

/-- Sections of `O(d)` on the members that correspond on the overlaps form a global one. -/
theorem exists_hom_rowTwist_iff (d : ℤ) (r : ι → A) :
    (∃ f : rowTwist k h 0 ⟶ rowTwist k h d, ∀ i, f.hom i (1 : A) = r i) ↔
      ∀ (i j : ι) (z : (nerve (ProjectivePoints k σ)) _⦋0⦌) (x : ChartPoint h i z)
        (y : ChartPoint h j z),
        chartMap x (r i) = (rowFactor x y ^ d).val * chartMap y (r j) := by
  refine (OverlapUnits.exists_hom_iff (rowUnits k h 0) (rowUnits k h d) r).trans ?_
  have key {B : Type u} [CommRing B] (c : Bˣ) (b b' : B) :
      b * (c ^ (-d) : Bˣ) = (c ^ (-0 : ℤ) : Bˣ) * b' ↔ b = (c ^ d : Bˣ) * b' := by
    rw [zpow_neg, neg_zero, zpow_zero, Units.val_one, one_mul, Units.mul_inv_eq_iff_eq_mul,
      mul_comm]
  refine ⟨fun H i j z x y => (key _ _ _).1 (H i j ⟨(z, x.1, y.1), x.2, y.2⟩), fun H i j w =>
    (key _ _ _).2 (H i j _ (overlap.fst w) (overlap.snd w))⟩

end Twist

section Line

open Polynomial LaurentPolynomial TensorProduct

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} {a : ι → Fin 2 → k[X]} {n : ι → Fin 2}
  {h : ∀ i, a i (n i) = 1}

/-- The value at a row of the form of degree `d` with the coefficients of a polynomial. -/
def rowForm (d : ℤ) (p : k[X]) (a : Fin 2 → k[X]) : k[X] :=
  ∑ m ∈ p.support, Polynomial.C (p.coeff m) * (a 0 ^ (d - m).toNat * a 1 ^ m)

/-- The values of a form at proportional rows differ by a power of the factor. -/
theorem map_rowForm {B : Type u} [CommRing B] [Algebra k B] {f g : k[X] →+* B}
    {a b : Fin 2 → k[X]} {c : Bˣ} (hf : ∀ r, f (Polynomial.C r) = algebraMap k B r)
    (hg : ∀ r, g (Polynomial.C r) = algebraMap k B r) (h : ∀ m, f (a m) = c * g (b m)) {d : ℤ}
    {p : k[X]} (hp : ∀ m ∈ p.support, (m : ℤ) ≤ d) :
    f (rowForm d p a) = ((c ^ d : Bˣ) : B) * g (rowForm d p b) := by
  rw [rowForm, rowForm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : c ^ d = c ^ (d - m).toNat * c ^ m := by
    rw [← pow_add, ← zpow_natCast, Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.2 (hp m hm)),
      sub_add_cancel]
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hf, hg, h, h, hd,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  ring

theorem coeff_toLaurent_natCast (p : k[X]) (m : ℕ) : (toLaurent p).coeff (m : ℤ) = p.coeff m :=
  Finsupp.mapDomain_apply Nat.castEmbedding.injective p.toFinsupp.coeff m

theorem coeff_toLaurent_of_neg (p : k[X]) {m : ℤ} (h : m < 0) : (toLaurent p).coeff m = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ <| by
    rintro ⟨m, rfl⟩
    exact (Int.natCast_nonneg m).not_gt h

theorem coeff_T_mul (d m : ℤ) (f : k[T;T⁻¹]) : (T d * f).coeff m = f.coeff (m - d) :=
  (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - d) fun _ _ => by omega).trans (one_mul _)

theorem val_zpow_T (t : k[T;T⁻¹]ˣ) (h : (t : k[T;T⁻¹]) = T 1) (d : ℤ) :
    ((t ^ d : k[T;T⁻¹]ˣ) : k[T;T⁻¹]) = T d := by
  induction d with
  | zero => rfl
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, h, T_add]
  | pred i ih =>
    have : T (-1) * (t : k[T;T⁻¹]) = 1 := by rw [h, ← T_add]; rfl
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add,
      Units.inv_eq_of_mul_eq_one_left this]

/-- The overlap of the affine lines `[1 : X]` and `[X : 1]`: the coordinates are inverse to each
other. -/
theorem exists_laurentPoint {i j : ι} (hi : a i = ![1, X]) (hj : a j = ![X, 1]) (d : ℤ)
    (p q : k[X]) :
    ∃ (z : (nerve (ProjectivePoints k (Fin 2))) _⦋0⦌) (x : ChartPoint h i z) (y : ChartPoint h j z),
      chartMap x p = (rowFactor x y ^ d).val * chartMap y q →
        toLaurent p = T d * invert (toLaurent q) := by
  let f₀ : k[X] →ₐ[k] k[T;T⁻¹] := toLaurentAlg
  let f₁ : k[X] →ₐ[k] k[T;T⁻¹] := (invert (R := k)).toAlgHom.comp toLaurentAlg
  let t : k[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩
  let Z : ProjectivePoints k (Fin 2) :=
    ⟨CommAlgCat.of k k[T;T⁻¹], ⟨Module.Grassmannian.map f₀ (rowPoint (a i) (h i))⟩⟩
  have hf (m : Fin 2) : f₀ (a i m) = t * f₁ (a j m) := by
    rw [hi, hj]
    fin_cases m
    · change toLaurent 1 = (T 1 : k[T;T⁻¹]) * invert (toLaurent X)
      rw [toLaurent_X, invert_T, ← T_add, map_one]
      rfl
    · change toLaurent X = (T 1 : k[T;T⁻¹]) * invert (toLaurent 1)
      rw [toLaurent_X, map_one, map_one, mul_one]
  let g₀ : rowChart k h i ⟶ Z := ⟨CommAlgCat.ofHom f₀, rfl⟩
  let g₁ : rowChart k h j ⟶ Z :=
    ⟨CommAlgCat.ofHom f₁, by
      refine ULift.ext _ _ (Module.Grassmannian.ext ?_)
      refine (map_rowPoint f₁ (a j) (h j)).trans ?_
      exact (ker_rowMap_mul t hf).symm.trans (map_rowPoint f₀ (a i) (h i)).symm⟩
  obtain ⟨x, hx⟩ := exists_pointHom (a := rowChart k h) g₀
  obtain ⟨y, hy⟩ := exists_pointHom (a := rowChart k h) g₁
  refine ⟨_, x, y, fun H => ?_⟩
  have hx' : chartMap x = f₀.toRingHom :=
    (chartMap_eq x).trans (congrArg (fun g : rowChart k h i ⟶ Z => g.1.hom.toRingHom) hx)
  have hy' : chartMap y = f₁.toRingHom :=
    (chartMap_eq y).trans (congrArg (fun g : rowChart k h j ⟶ Z => g.1.hom.toRingHom) hy)
  have ht : rowFactor x y = t := Units.ext <| by
    have e₁ : rowValue y 1 = 1 := (congrArg _ (congrFun hj 1)).trans (map_one _)
    have e₂ := rowValue_eq_mul x y 1
    rw [e₁, mul_one] at e₂
    exact e₂.symm.trans ((congrArg _ (congrFun hi 1)).trans
      ((RingHom.congr_fun hx' X).trans toLaurent_X))
  rw [← val_zpow_T t rfl d]
  exact (RingHom.congr_fun hx' p).symm.trans (H.trans (congrArg₂
    (fun (c : k[T;T⁻¹]ˣ) b => (c ^ d).val * b) ht (RingHom.congr_fun hy' q)))

/-- On the overlap of the two affine lines the values of a section correspond. -/
theorem toLaurent_section {i j : ι} (hi : a i = ![1, X]) (hj : a j = ![X, 1]) {d : ℤ}
    (f : rowTwist k h 0 ⟶ rowTwist k h d) :
    toLaurent (f.hom i (1 : k[X]) : k[X]) =
      T d * invert (toLaurent (f.hom j (1 : k[X]) : k[X])) := by
  obtain ⟨z, x, y, hxy⟩ := exists_laurentPoint (h := h) hi hj d (f.hom i (1 : k[X]))
    (f.hom j (1 : k[X]))
  exact hxy ((exists_hom_rowTwist_iff d fun i => f.hom i (1 : k[X])).1 ⟨f, fun _ => rfl⟩ i j z x y)

/-- **Sections of `O(d)` on the projective line.**  On the affine line `[1 : X]` they are the
polynomials of degree at most `d`. -/
theorem exists_section_iff {i j : ι} (hi : a i = ![1, X]) (hj : a j = ![X, 1]) (d : ℤ) (p : k[X]) :
    (∃ f : rowTwist k h 0 ⟶ rowTwist k h d, f.hom i (1 : k[X]) = p) ↔
      ∀ m ∈ p.support, (m : ℤ) ≤ d := by
  constructor
  · rintro ⟨f, hf⟩ m hm
    have e := toLaurent_section hi hj f
    by_contra! hd
    refine mem_support_iff.1 hm ?_
    rw [← coeff_toLaurent_natCast, ← hf, e, coeff_T_mul, invert_apply]
    exact coeff_toLaurent_of_neg _ (by omega)
  · intro hp
    obtain ⟨f, hf⟩ := (exists_hom_rowTwist_iff (h := h) d fun i => rowForm d p (a i)).2
      fun i j z x y => map_rowForm
        (fun r => AlgHom.commutes (CommAlgCat.Hom.hom (pointMap (𝟙 _) (projectiveRings k _) _)) r)
        (fun r => AlgHom.commutes (CommAlgCat.Hom.hom (pointMap (𝟙 _) (projectiveRings k _) _)) r)
        (rowValue_eq_mul x y) hp
    refine ⟨f, (hf i).trans ?_⟩
    rw [hi]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans p.as_sum_support_C_mul_X_pow.symm
    rw [Matrix.cons_val_zero, one_pow, one_mul]
    rfl

/-- A section of `O(d)` is determined by its values on one affine line. -/
theorem hom_ext_rowTwist {i j : ι} (hi : a i = ![1, X]) (hj : a j = ![X, 1])
    (hι : ∀ l, l = i ∨ l = j) {d : ℤ} {f g : rowTwist k h 0 ⟶ rowTwist k h d}
    (hfg : f.hom i (1 : k[X]) = g.hom i (1 : k[X])) : f = g := by
  have e := (toLaurent_section hi hj f).symm.trans
    ((congrArg toLaurent hfg).trans (toLaurent_section hi hj g))
  have e' : f.hom j (1 : k[X]) = g.hom j (1 : k[X]) :=
    toLaurent_injective ((invert (R := k)).injective ((isUnit_T d).mul_left_cancel e))
  refine ModuleDescentDatum.Hom.ext (funext fun l => ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  obtain rfl | rfl := hι l
  exacts [hfg, e']

end Line

end DerivedGeometry
