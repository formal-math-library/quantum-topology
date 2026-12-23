import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellFormsLayers
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellShift
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Layers

/-!
# Adjoining one cell preserves Moore equivalences

Let `φ : A → Z₀(R ⊗ Ω(Δ^•))` be a Moore equivalence, let `A'` adjoin an `n`-cell `x` freely to `A`
and `R'` a generator `e` of degree `n` to `R`, and let `φ'` extend `φ`, with `x` going to `e` times
the class of the simplex plus a form with coefficients in `R`. Filter by the degree in the cell and
by the number of factors `e`: the layers are the cell pairings, so `φ'` is a Moore equivalence.

* `DerivedGeometry.IsMooreEquivalence.of_cell`.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial
open DerivedGeometry.CellCoordinates

noncomputable section

namespace DerivedGeometry

section LevelSubgroup

variable {X Y : SimplicialObject AddCommGrpCat.{u}} (S : ∀ d, AddSubgroup (X.obj d))
  (hS : ∀ d e (g : d ⟶ e), ∀ x ∈ S d, X.map g x ∈ S e)

/-- Subgroups in all dimensions that the operators preserve, as a simplicial group. -/
def levelSubgroup : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (S d)
  map {d e} g := AddCommGrpCat.ofHom
    (((X.map g).hom.comp (S d).subtype).codRestrict (S e) fun x => hS d e g x.1 x.2)
  map_id d := by
    ext x
    exact ConcreteCategory.congr_hom (X.map_id d) x.1
  map_comp g g' := by
    ext x
    exact ConcreteCategory.congr_hom (X.map_comp g g') x.1

/-- The inclusion. -/
def levelSubgroupIncl : levelSubgroup S hS ⟶ X where
  app d := AddCommGrpCat.ofHom (S d).subtype
  naturality _ _ _ := rfl

theorem levelSubgroupIncl_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((levelSubgroupIncl S hS).app d) :=
  Subtype.val_injective

/-- A map with values in the subgroups. -/
def levelSubgroupLift (f : Y ⟶ X) (h : ∀ d y, f.app d y ∈ S d) : Y ⟶ levelSubgroup S hS where
  app d := AddCommGrpCat.ofHom ((f.app d).hom.codRestrict (S d) (h d))
  naturality _ _ g := by
    ext y
    exact Subtype.ext (NatTrans.naturality_apply f g y)

end LevelSubgroup

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R R' : CommDGAlgCat.{u} k} {i : R ⟶ R'}
  {A A' : SimplicialObject (CommAlgCat.{u} k)} {ι : A ⟶ A'} {n : ℕ} {x : A' _⦋n⦌}
  {φ : A ⟶ cycleAlgebra R} {φ' : A' ⟶ cycleAlgebra R'}

/-- The pullbacks of `x` along the operators that are not onto come from `A`. -/
def HasFacesFrom (ι : A ⟶ A') (x : A' _⦋n⦌) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (θ : d.unop ⟶ ⦋n⦌), ¬CoversVertices Set.univ θ →
    ∃ a, (ι.app d).hom a = (A'.map θ.op).hom x

/-- `φ'` extends `φ` and takes `x` to `e` times the class plus a form with coefficients in `R`. -/
structure IsCellExtensionMap (c : CellCoordinates i n) (ι : A ⟶ A') (x : A' _⦋n⦌)
    (φ : A ⟶ cycleAlgebra R) (φ' : A' ⟶ cycleAlgebra R') : Prop where
  extends_base : ∀ d a,
    ((φ'.app d).hom ((ι.app d).hom a)).1 = mapForms i d ((φ.app d).hom a).1
  cell_value : ∃ y ∈ (Level R (op ⦋n⦌)).obj.deg 0, ((φ'.app _).hom x).1 =
    c.genForms _ * mapForms i _ (simplexClass R n) + mapForms i _ y

variable (ι x φ') in
/-- The value of `φ'` on a polynomial in the cells, as a form. -/
def cellForms (d : SimplexCategoryᵒᵖ) : CellPolynomial A n d →+* (Level R' d).obj.carrier :=
  (CommDGAlgCat.zeroCycles (Level R' d)).val.toRingHom.comp
    ((φ'.app d).hom.toRingHom.comp (cellEval ι x d))

variable {c : CellCoordinates i n} (hφ' : IsCellExtensionMap c ι x φ φ') {d : SimplexCategoryᵒᵖ}
include hφ'

omit [Algebra ℚ k] in
theorem IsCellExtensionMap.cellForms_C (a : A.obj d) :
    cellForms ι x φ' d (C a) = mapForms i d ((φ.app d).hom a).1 :=
  (congrArg (fun z => ((φ'.app d).hom z).1) (cellEval_C a)).trans (hφ'.extends_base d a)

omit [Algebra ℚ k] in
theorem IsCellExtensionMap.cellForms_cellVariable {θ : d.unop ⟶ ⦋n⦌}
    (h : CoversVertices Set.univ θ) :
    ∃ y ∈ (Level R d).obj.deg 0, cellForms ι x φ' d (cellVariable θ) =
      c.genForms d * mapForms i d (((tensorForms R).map θ.op).hom.toAlgHom (simplexClass R n)) +
        mapForms i d y := by
  obtain ⟨y, hy, hxy⟩ := hφ'.cell_value
  refine ⟨((tensorForms R).map θ.op).hom.toAlgHom y, ((tensorForms R).map θ.op).hom.map_mem hy,
    (congrArg (fun z => ((φ'.app d).hom z).1) (cellEval_cellVariable h)).trans ?_⟩
  refine (congrArg Subtype.val (NatTrans.naturality_apply φ' θ.op x)).trans ?_
  show ((tensorForms R').map θ.op).hom.toAlgHom ((φ'.app _).hom x).1 = _
  have hmap : ∀ u, ((tensorForms R').map θ.op).hom.toAlgHom (mapForms i (op ⦋n⦌) u) =
      mapForms i d (((tensorForms R).map θ.op).hom.toAlgHom u) := fun u =>
    (congrArg (fun f : (tensorForms R).obj (op ⦋n⦌) ⟶ (tensorForms R').obj d => f.hom.toAlgHom u)
      ((tensorFormsHom i).naturality θ.op)).symm
  rw [hxy, map_add, map_mul, hmap, hmap]
  exact congrArg (fun e => e * _ + _) (congrArg (fun w => CommDGAlgCat.tm c.gen w)
    (map_one ((polynomialForms k).map θ.op).hom.toAlgHom))

omit [Algebra ℚ k] in
/-- A product of `w` cells has at most `w` factors `e`, with the pairing as coefficient of `eʷ`. -/
theorem IsCellExtensionMap.cellForms_cellProduct (w : ℕ) (t : (cellPowers A n w).obj d) :
    c.HasFewFactors (w + 1) (cellForms ι x φ' d (cellProduct A n w d t)) ∧
      c.coeffForms w d (cellForms ι x φ' d (cellProduct A n w d t)) =
        if Odd n → w ≤ 1 then pairingForm n φ w d t else 0 := by
  induction w with
  | zero =>
    have h0 : cellForms ι x φ' d (cellProduct A n 0 d t) =
        c.genForms d ^ 0 * mapForms i d ((φ.app d).hom t).1 := by
      rw [pow_zero, one_mul]
      exact hφ'.cellForms_C t
    rw [h0, if_pos fun _ => Nat.zero_le 1, c.coeffForms_genForms_pow_mul,
      if_pos ⟨rfl, fun _ => Nat.zero_le 1⟩]
    exact ⟨hasFewFactors_genForms_pow_mul 0 _, rfl⟩
  | succ w ih =>
    change simplexCells.Carrier (cellPowers A n w) Set.univ d at t
    suffices H : ∀ s, w + 1 ≤ s →
        c.coeffForms s d (cellForms ι x φ' d (cellProduct A n (w + 1) d t)) =
          if s = w + 1 ∧ (Odd n → w + 1 ≤ 1) then pairingForm n φ (w + 1) d t else 0 by
      refine ⟨fun s hs => ?_, (H _ le_rfl).trans (if_congr (and_iff_right rfl) rfl rfl)⟩
      rw [H s (by omega), if_neg (by omega)]
    intro s hs
    induction t using Finsupp.induction_linear with
    | zero =>
      erw [map_zero (cellProduct A n (w + 1) d), map_zero (pairingForm n φ (w + 1) d)]
      rw [map_zero, map_zero, ite_self]
    | add a b ha hb =>
      erw [map_add (cellProduct A n (w + 1) d), map_add (pairingForm n φ (w + 1) d)]
      rw [map_add, map_add, ha, hb]
      split_ifs
      exacts [rfl, add_zero 0]
    | single θ z =>
      obtain ⟨y, hy, hX⟩ := hφ'.cellForms_cellVariable θ.2
      obtain ⟨hfew, htop⟩ := ih z
      rw [← simplexCells.cell_of_covers θ.2, cellProduct_cell, pairingForm_cell, map_mul, hX]
      conv_lhs => rw [hfew.eq_sum, Finset.mul_sum, map_sum]
      rw [Finset.sum_eq_single_of_mem w (Finset.self_mem_range_succ w) fun r hr hrw => by
        have := Finset.mem_range.1 hr
        rw [c.coeffForms_cell_mul (((tensorForms R).map θ.1.op).hom.map_mem (simplexClass_mem n))
          hy (by omega), if_neg (by omega)]]
      rw [c.coeffForms_cell_mul (((tensorForms R).map θ.1.op).hom.map_mem (simplexClass_mem n))
        hy (by omega)]
      by_cases h : s = w + 1 ∧ (Odd n → w + 1 ≤ 1)
      · obtain ⟨rfl, h⟩ := h
        rw [if_pos ⟨rfl, h⟩, if_pos ⟨rfl, h⟩, htop, if_pos fun ho => (Nat.le_succ w).trans (h ho)]
      · have h' : ¬(s = w + 1 ∧ (Odd n → s ≤ 1)) := fun h' => h ⟨h'.1, h'.1 ▸ h'.2⟩
        rw [if_neg h', if_neg h]

/-- The coefficient of `eʷ` of a product is the pairing with the symmetrised tensor. -/
theorem IsCellExtensionMap.coeffForms_cellForms {w : ℕ} {P : CellPolynomial A n d}
    (hP : P.IsHomogeneous w) :
    c.HasFewFactors (w + 1) (cellForms ι x φ' d P) ∧
      c.coeffForms w d (cellForms ι x φ' d P) = pairingForm n φ w d (cellSection A n w d P) := by
  obtain ⟨h₁, h₂⟩ := hφ'.cellForms_cellProduct w (cellSection A n w d P)
  rw [cellProduct_cellSection w hP] at h₁ h₂
  refine ⟨h₁, h₂.trans ?_⟩
  split_ifs with h
  exacts [rfl, (cellPairing_cellSection_eq_zero h P).symm]

theorem IsCellExtensionMap.hasFewFactors {w : ℕ} {P : CellPolynomial A n d}
    (hP : HasDegreeLT w P) : c.HasFewFactors w (cellForms ι x φ' d P) := by
  induction w generalizing P with
  | zero => exact hasDegreeLT_zero_iff.1 hP ▸ (map_zero (cellForms ι x φ' d)).symm ▸ .zero 0
  | succ w ih =>
    rw [← add_sub_cancel (homogeneousComponent w P) P, map_add]
    exact (hφ'.coeffForms_cellForms (homogeneousComponent_isHomogeneous w P)).1.add
      ((ih hP.sub_homogeneousComponent).mono (Nat.le_succ w))

theorem IsCellExtensionMap.coeffForms_top {w : ℕ} {P : CellPolynomial A n d}
    (hP : HasDegreeLT (w + 1) P) :
    c.coeffForms w d (cellForms ι x φ' d P) =
      pairingForm n φ w d (cellSection A n w d (homogeneousComponent w P)) := by
  conv_lhs => rw [← add_sub_cancel (homogeneousComponent w P) P, map_add, map_add]
  rw [(hφ'.coeffForms_cellForms (homogeneousComponent_isHomogeneous w P)).2,
    hφ'.hasFewFactors hP.sub_homogeneousComponent w le_rfl, add_zero]

omit hφ'

namespace CellLayer

variable (hx : HasFacesFrom ι x) (hev : ∀ d, Function.Bijective (cellEval ι x d))

variable (ι x) in
/-- The polynomial of an element. -/
def polynomial (d : SimplexCategoryᵒᵖ) : A'.obj d →+* CellPolynomial A n d :=
  (RingEquiv.ofBijective (cellEval ι x d) (hev d)).symm.toRingHom

omit [Algebra ℚ k] in
theorem cellEval_polynomial (a : A'.obj d) : cellEval ι x d (polynomial ι x hev d a) = a :=
  (RingEquiv.ofBijective (cellEval ι x d) (hev d)).apply_symm_apply a

omit [Algebra ℚ k] in
theorem polynomial_cellEval (P : CellPolynomial A n d) :
    polynomial ι x hev d (cellEval ι x d P) = P :=
  (RingEquiv.ofBijective (cellEval ι x d) (hev d)).symm_apply_apply P

variable (ι x) in
/-- The elements of degree less than `w` in the cell. -/
def degreeSubgroup (w : ℕ) (d : SimplexCategoryᵒᵖ) : AddSubgroup ((additiveGroups A').obj d) where
  carrier := {a | HasDegreeLT w (polynomial ι x hev d a)}
  zero_mem' := by
    show HasDegreeLT w (polynomial ι x hev d (0 : A'.obj d))
    rw [map_zero]
    exact HasDegreeLT.zero w
  add_mem' {a b} ha hb := by
    show HasDegreeLT w (polynomial ι x hev d ((show A'.obj d from a) + (show A'.obj d from b)))
    rw [map_add]
    exact ha.add hb
  neg_mem' {a} ha := by
    show HasDegreeLT w (polynomial ι x hev d (-(show A'.obj d from a)))
    rw [map_neg, ← zero_sub]
    exact (HasDegreeLT.zero w).sub ha

include hx in
theorem exists_polynomial_map {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) {w : ℕ} {a : A'.obj d}
    (ha : HasDegreeLT w (polynomial ι x hev d a)) :
    HasDegreeLT w (polynomial ι x hev e ((A'.map g).hom a)) ∧
      ∀ v, v + 1 = w → homogeneousComponent v (polynomial ι x hev e ((A'.map g).hom a)) =
        cellPolynomialMap g (homogeneousComponent v (polynomial ι x hev d a)) := by
  obtain ⟨Q, hQ, h, htop⟩ := exists_cellEval_eq hx g ha
  rw [cellEval_polynomial] at h
  rw [h, polynomial_cellEval]
  exact ⟨hQ, htop⟩

variable (ι x) in
/-- The filtration by the degree in the cell. -/
abbrev degreePart (w : ℕ) : SimplicialObject AddCommGrpCat.{u} :=
  levelSubgroup (degreeSubgroup ι x hev w) fun _ _ g _ ha => (exists_polynomial_map hx hev g ha).1

variable (c) in
/-- The cycles with fewer than `w` factors `e`. -/
def factorSubgroup (w : ℕ) (d : SimplexCategoryᵒᵖ) :
    AddSubgroup ((additiveGroups (cycleAlgebra R')).obj d) where
  carrier := {z | c.HasFewFactors w (show (cycleAlgebra R').obj d from z).1}
  zero_mem' := HasFewFactors.zero w
  add_mem' ha hb := ha.add hb
  neg_mem' {a} ha := by
    show c.HasFewFactors w (-(show (cycleAlgebra R').obj d from a).1)
    rw [← zero_sub]
    exact (HasFewFactors.zero w).sub ha

variable (c) in
/-- The filtration by the number of factors `e`. -/
abbrev factorPart (w : ℕ) : SimplicialObject AddCommGrpCat.{u} :=
  levelSubgroup (factorSubgroup c w) fun _ _ g _ hz => hz.map g

variable (R n) in
/-- The possible coefficients of `eʷ`. -/
def layerSubgroup (w : ℕ) (d : SimplexCategoryᵒᵖ) :
    AddSubgroup ((cyclesObj (formsComplex R) (-((n * w : ℕ) : ℤ))).obj d) where
  carrier := {z | ¬(Odd n → w ≤ 1) → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

variable (R n) in
/-- The layer of the forms. -/
abbrev layer (w : ℕ) : SimplicialObject AddCommGrpCat.{u} :=
  levelSubgroup (layerSubgroup R n w) fun _ _ _ _ hz h => (congrArg _ (hz h)).trans (map_zero _)

omit [Algebra ℚ k] in
theorem coeff_mem_deg {w : ℕ} (z : (cycleAlgebra R').obj d) :
    c.coeffForms w d z.1 ∈ (Level R d).obj.deg (-((n * w : ℕ) : ℤ)) := by
  have h := c.coeffForms_mem z.2.1 w
  rwa [show (0 : ℤ) - n * w = -((n * w : ℕ) : ℤ) by push_cast; ring] at h

omit [Algebra ℚ k] in
theorem d_coeff {w : ℕ} {z : (cycleAlgebra R').obj d} (hz : c.HasFewFactors (w + 1) z.1) :
    (Level R d).obj.d (c.coeffForms w d z.1) = 0 := by
  have h := c.coeffForms_d hz (le_refl w)
  rw [z.2.2, map_zero, if_pos rfl] at h
  have h' := congrArg ((((n : ℤ) * w).negOnePow : ℤ) • ·) h.symm
  simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    smul_zero] using h'

variable (c) in
/-- The coefficient of `eʷ`. -/
def topCoeff (w : ℕ) : factorPart c (w + 1) ⟶ layer R n w where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z : factorSubgroup c (w + 1) d =>
      ⟨⟨⟨c.coeffForms w d (show (cycleAlgebra R').obj d from z.1).1,
          coeff_mem_deg (show (cycleAlgebra R').obj d from z.1)⟩,
        AddSubgroup.mem_iInf.2 (mem_cycles_formsComplex (d_coeff z.2))⟩,
        fun h => Subtype.ext (Subtype.ext (c.coeffForms_eq_zero_of_not_le h _))⟩)
    fun a b => Subtype.ext (Subtype.ext (Subtype.ext
      (map_add (c.coeffForms w d) (show (cycleAlgebra R').obj d from a.1).1
        (show (cycleAlgebra R').obj d from b.1).1))))
  naturality d e g := by
    ext z
    exact Subtype.ext (Subtype.ext (Subtype.ext (c.map_coeffForms w g _).symm))

variable (ι x) in
/-- The component of the top degree. -/
def topComponent (w : ℕ) : degreePart ι x hx hev (w + 1) ⟶ cellLayer A n w where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun a : degreeSubgroup ι x hev (w + 1) d =>
      (⟨homogeneousComponent w (polynomial ι x hev d a.1),
        homogeneousComponent_isHomogeneous w _⟩ : homogeneousSubmodule (CellIndex n d) (A.obj d) w))
    fun a b => Subtype.ext ((congrArg _ (map_add (polynomial ι x hev d) a.1 b.1)).trans
      (map_add (homogeneousComponent w) _ _)))
  naturality d e g := by
    ext a : 2
    exact Subtype.ext ((exists_polynomial_map hx hev g a.2).2 w rfl)

variable (φ n) in
/-- The map of layers. -/
def layerMap (w : ℕ) : cellLayer A n w ⟶ layer R n w :=
  levelSubgroupLift _ _ (cellLayerSection A n w ≫ cellPairing n φ w) fun _ H h =>
    Subtype.ext (Subtype.ext
      (cellPairing_cellSection_eq_zero (φ := φ) h (H : homogeneousSubmodule _ _ w).1))

variable (hR : ∀ p : ℤ, p < 0 → ∀ a ∈ R.obj.deg p, R.obj.d a = 0 →
  ∃ b ∈ R.obj.deg (p + 1), R.obj.d b = a)

include hR in
theorem topCoeff_surjective (w : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((topCoeff c w).app d) := fun u => by
  by_cases h : Odd n → w ≤ 1
  swap
  · exact ⟨0, (map_zero _).trans (Subtype.ext (u.2 h)).symm⟩
  let u' : layerSubgroup R n w d := u
  let v : (Level R d).obj.carrier := u'.1.1.1
  have hv : (Level R d).obj.d v = 0 := d_val_cycle u'.1
  have hvm : v ∈ (Level R d).obj.deg (-((n * w : ℕ) : ℤ)) := u'.1.1.2
  let q := c.genForms d ^ w * mapForms i d v
  have hq : q ∈ (Level R' d).obj.deg 0 := by
    have hm := SetLike.mul_mem_graded (c.genForms_pow_mem d w)
      (((tensorFormsHom i).app d).hom.map_mem hvm)
    rwa [show (n : ℤ) * w + -((n * w : ℕ) : ℤ) = 0 by push_cast; ring] at hm
  have hdq : (Level R' d).obj.d q ∈ (Level R' d).obj.deg (0 - 1) := (Level R' d).obj.d_mem hq
  have hfew : c.HasFewFactors w ((Level R' d).obj.d q) := fun r hr => by
    rw [c.coeffForms_d (hasFewFactors_genForms_pow_mul w v) hr, c.coeffForms_genForms_pow_mul]
    split_ifs
    exacts [by rw [hv, smul_zero], by rw [map_zero, smul_zero], rfl]
  obtain ⟨y, hy, hyw, hyq⟩ := c.exists_primitive_hasFewFactors hR (by omega) w hdq
    ((Level R' d).obj.d_d q) hfew
  have hy0 : y ∈ (Level R' d).obj.deg 0 := by rwa [sub_add_cancel] at hy
  let z : (cycleAlgebra R').obj d :=
    ⟨q - y, sub_mem hq hy0, by rw [map_sub, hyq, sub_self]⟩
  let z' : factorSubgroup c (w + 1) d :=
    ⟨z, (hasFewFactors_genForms_pow_mul w v).sub (hyw.mono (Nat.le_succ w))⟩
  refine ⟨z', (?_ : (topCoeff c w).app d z' = u')⟩
  refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
  show c.coeffForms w d (q - y) = v
  rw [map_sub, hyw w le_rfl, sub_zero, c.coeffForms_genForms_pow_mul, if_pos ⟨rfl, h⟩]

include hφ' hR in
theorem isMooreEquivalence_layerMap
    (hφ : IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k))) (w : ℕ) :
    IsMooreEquivalence (layerMap n φ w) := by
  have he := isMooreEquivalence_cellPairing (n := n) hR hφ w
  by_cases h : Odd n → w ≤ 1
  · let L : cyclesObj (formsComplex R) (-((n * w : ℕ) : ℤ)) ⟶ layer R n w :=
      levelSubgroupLift _ _ (𝟙 _) fun _ _ h' => absurd h h'
    have hL : ∀ d, Function.Bijective (L.app d) := fun d =>
      ⟨fun _ _ e => congrArg Subtype.val e, fun u => ⟨u.1, rfl⟩⟩
    refine IsMooreEquivalence.of_section (μ := cellLayerProduct A n w) (cellLayerSection_product w)
      ?_ rfl (he.comp (.of_bijective hL))
    ext d t
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    show pairingForm n φ w d (cellSection A n w d (cellProduct A n w d t)) = pairingForm n φ w d t
    have h₁ := (hφ'.coeffForms_cellForms (isHomogeneous_cellProduct w t)).2
    rw [(hφ'.cellForms_cellProduct w t).2, if_pos h] at h₁
    exact h₁.symm
  · refine ⟨fun m H hH _ => ?_, fun m u hu => ⟨0, ?_, ?_⟩⟩
    · have h0 : (cellPairing n φ w).app _ ((cellLayerSection A n w).app _ H) = 0 :=
        Subtype.ext (Subtype.ext (cellPairing_cellSection_eq_zero (φ := φ) h
          (H : homogeneousSubmodule _ _ w).1))
      have hn := (he.injective _ (hH.map (cellLayerSection A n w))
        (h0 ▸ IsMooreNull.zero)).map (cellLayerProduct A n w)
      rwa [show (cellLayerProduct A n w).app _ ((cellLayerSection A n w).app _ H) = H from
        ConcreteCategory.congr_hom (NatTrans.congr_app (cellLayerSection_product w) _) H] at hn
    · cases m with
      | zero => trivial
      | succ m => exact fun l => map_zero _
    · have h0 : u = 0 := Subtype.ext (u.2 h)
      rw [map_zero, sub_zero, h0]
      exact IsMooreNull.zero

variable (ι x φ' c) in
/-- The map on a step of the filtrations. -/
def partMap (hφ' : IsCellExtensionMap c ι x φ φ') (w : ℕ) :
    degreePart ι x hx hev w ⟶ factorPart c w :=
  levelSubgroupLift _ _
    (levelSubgroupIncl _ _ ≫ Functor.whiskerRight φ' (additiveGroupFunctor k)) fun d a => by
      have h := hφ'.hasFewFactors a.2
      rwa [show cellForms ι x φ' d (polynomial ι x hev d a.1) =
        ((φ'.app d).hom a.1).1 from congrArg (fun b => ((φ'.app d).hom b).1)
          (cellEval_polynomial hev a.1)] at h

include hφ' hR in
theorem isMooreEquivalence_partMap
    (hφ : IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k))) (w : ℕ) :
    IsMooreEquivalence (partMap ι x φ' c hx hev hφ' w) := by
  induction w with
  | zero =>
    refine .of_bijective fun d => ⟨fun a b _ => ?_, fun z => ⟨0, ?_⟩⟩
    · refine Subtype.ext ((RingEquiv.ofBijective (cellEval ι x d) (hev d)).symm.injective ?_)
      exact (hasDegreeLT_zero_iff.1 a.2).trans (hasDegreeLT_zero_iff.1 b.2).symm
    · rw [map_zero]
      exact Subtype.ext (Subtype.ext (hasFewFactors_zero_iff.1 z.2).symm)
  | succ w ih =>
    let ιA : degreePart ι x hx hev w ⟶ degreePart ι x hx hev (w + 1) :=
      levelSubgroupLift _ _ (levelSubgroupIncl _ _) fun _ a => a.2.mono (Nat.le_succ w)
    let ιB : factorPart c w ⟶ factorPart c (w + 1) :=
      levelSubgroupLift _ _ (levelSubgroupIncl _ _) fun _ z => z.2.mono (Nat.le_succ w)
    refine IsMooreEquivalence.of_exact ιA (topComponent ι x hx hev w) ιB (topCoeff c w)
      (fun d a b e => Subtype.ext (congrArg (fun z => z.1) e))
      (fun d a b e => Subtype.ext (congrArg (fun z => z.1) e))
      (fun d H => ?_) (topCoeff_surjective hR w) (fun d a => ⟨fun h0 => ?_, ?_⟩)
      (fun d z => ⟨fun h0 => ?_, ?_⟩) rfl ?_ ih (isMooreEquivalence_layerMap hφ' hR hφ w)
    · let H' : homogeneousSubmodule (CellIndex n d) (A.obj d) w := H
      refine ⟨⟨cellEval ι x d H'.1, ?_⟩, Subtype.ext ?_⟩
      · show HasDegreeLT _ _
        rw [polynomial_cellEval]
        exact hasDegreeLT_of_isHomogeneous H'.2
      · show homogeneousComponent w (polynomial ι x hev d (cellEval ι x d H'.1)) = H'.1
        rw [polynomial_cellEval, homogeneousComponent_eq_self H'.2]
    · have h := (show HasDegreeLT (w + 1) _ from a.2).sub_homogeneousComponent
      rw [show homogeneousComponent w (polynomial ι x hev d a.1) = 0 from
        congrArg Subtype.val h0, sub_zero] at h
      exact ⟨⟨a.1, h⟩, rfl⟩
    · rintro ⟨a', rfl⟩
      exact Subtype.ext (HasDegreeLT.homogeneousComponent_eq_zero a'.2)
    · refine ⟨⟨z.1, fun r hr => ?_⟩, rfl⟩
      rcases hr.eq_or_lt with rfl | hr
      · exact congrArg (fun u => u.1.1.1) h0
      · exact z.2 r hr
    · rintro ⟨z', rfl⟩
      exact Subtype.ext (Subtype.ext (Subtype.ext (z'.2 w le_rfl)))
    · ext d a
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      refine Eq.trans ?_ (hφ'.coeffForms_top a.2)
      exact congrArg (c.coeffForms w d)
        (congrArg (fun b => ((φ'.app d).hom b).1) (cellEval_polynomial hev a.1)).symm

end CellLayer

open CellLayer in
/-- **Adjoining a cell.** If `φ` is a Moore equivalence, so is its extension over a freely adjoined
cell that goes to the adjoined generator times the class of the simplex. -/
theorem IsMooreEquivalence.of_cell (hx : HasFacesFrom ι x)
    (hev : ∀ d, Function.Bijective (cellEval ι x d))
    (hR : ∀ p : ℤ, p < 0 → ∀ a ∈ R.obj.deg p, R.obj.d a = 0 →
      ∃ b ∈ R.obj.deg (p + 1), R.obj.d b = a)
    (hφ' : IsCellExtensionMap c ι x φ φ')
    (hφ : IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k))) :
    IsMooreEquivalence (Functor.whiskerRight φ' (additiveGroupFunctor k)) :=
  IsMooreEquivalence.of_union (partMap ι x φ' c hx hev hφ')
    (fun _ => levelSubgroupIncl _ _) (fun _ => levelSubgroupIncl _ _)
    (fun _ => levelSubgroupIncl_injective _ _) (fun _ => levelSubgroupIncl_injective _ _)
    (fun _ => rfl)
    (fun d a => ⟨(polynomial ι x hev d a).totalDegree + 1, fun _ hw =>
      ⟨⟨a, (hasDegreeLT_totalDegree _).mono hw⟩, rfl⟩⟩)
    (fun d z => by
      obtain ⟨w, hw⟩ := c.hasFewFactors_of_eventually (show (cycleAlgebra R').obj d from z).1
      exact ⟨w, fun w' h => ⟨⟨z, hw w' h⟩, rfl⟩⟩)
    (isMooreEquivalence_partMap hφ' hx hev hR hφ)

end DerivedGeometry

end
