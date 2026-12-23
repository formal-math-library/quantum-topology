import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The sequence of Mayer and Vietoris, and theories without products

The boundary map of the sequence of Mayer and Vietoris kills exactly the sums of classes restricted
from the two parts. With it we find that a multiplicative cohomology theory whose boundary maps are
linear has nonzero products of classes of nonzero degree, or is zero: on the product of a space `Y`
with the punctured plane the product with a class of degree `1` that comes from the plane is an
injective map.

## Main results

* `ComplementaryLemmas.mayerVietorisBoundary_eq_zero_iff`: exactness.
* `ComplementaryLemmas.isBoundaryLinear`: the boundary maps of a multiplicative theory are linear.
* `ComplementaryLemmas.one_eq_zero_of_mul_eq_zero`: a multiplicative theory in which all products of classes
  of nonzero degree are zero is itself zero.
-/

universe u

open CategoryTheory Opposite TopPair

namespace ComplementaryLemmas

/-- The restriction of a class along a map of spaces. -/
abbrev pull (E : CohomologyTheory.{u}) (n : ℤ) {S T : TopCat.{u}} (f : S ⟶ T) :
    (incl.op ⋙ E.A n).obj (op T) →+ (incl.op ⋙ E.A n).obj (op S) :=
  ((incl.op ⋙ E.A n).map f.op).hom

/-- Restriction along a composite. -/
theorem pull_pull (E : CohomologyTheory.{u}) (n : ℤ) {R S T : TopCat.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (x : (incl.op ⋙ E.A n).obj (op T)) : pull E n f (pull E n g x) = pull E n (f ≫ g) x :=
  congrArg (fun q => q.hom x) ((incl.op ⋙ E.A n).map_comp g.op f.op).symm

/-- Homotopic maps of spaces restrict classes in the same way. -/
theorem pull_eq_of_homotopic (E : CohomologyTheory.{u}) (n : ℤ) {S T : TopCat.{u}} {f g : S ⟶ T}
    (h : f.hom.Homotopic g.hom) (x : (incl.op ⋙ E.A n).obj (op T)) :
    pull E n f x = pull E n g x := by
  obtain ⟨H⟩ := h
  exact congrArg (fun q => q.hom x) (E.homotopy n (g₀ := incl.map f) (g₁ := incl.map g)
    ⟨{ fst := H, snd := .refl _, w := by ext x; exact x.1.elim }⟩)

/-- Exactness of the sequence of Mayer and Vietoris at `Eⁿ(B − U)`. -/
theorem mayerVietorisBoundary_eq_zero_iff (E : CohomologyTheory.{u}) {X : TopCat.{u}}
    {B U : Set X} (h : closure U ⊆ interior B) (n : ℤ)
    (u : (incl.op ⋙ E.A n).obj (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)).snd)) :
    mayerVietorisBoundary E h n u = 0 ↔
      ∃ (a : (incl.op ⋙ E.A n).obj (op (TopCat.of ↥Uᶜ)))
        (b : (incl.op ⋙ E.A n).obj (op (TopCat.of ↥B))),
        u = pull E n (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)).map a +
          pull E n (Hom.snd (GeneralizedCohomologyTheory.excisionMap X B U)) b := by
  have hE := E.excision (n + 1) X B U h
  let exc := GeneralizedCohomologyTheory.excisionMap X B U
  let A : Set (TopCat.of ↥Uᶜ) := Subtype.val ⁻¹' B
  have hi (x) : (inv ((E.A (n + 1)).map exc.op)).hom (((E.A (n + 1)).map exc.op).hom x) = x :=
    congrArg (fun q => q.hom x) (IsIso.hom_inv_id ((E.A (n + 1)).map exc.op))
  have hi' (x) : ((E.A (n + 1)).map exc.op).hom ((inv ((E.A (n + 1)).map exc.op)).hom x) = x :=
    congrArg (fun q => q.hom x) (IsIso.inv_hom_id ((E.A (n + 1)).map exc.op))
  have hn (b : (incl.op ⋙ E.A n).obj (op (TopCat.of ↥B))) :
      ((E.δ n).app (op (ofSubset A))).hom (pull E n (Hom.snd exc) b) =
        ((E.A (n + 1)).map exc.op).hom (((E.δ n).app (op (ofSubset B))).hom b) :=
    congrArg (fun q => q.hom b) ((E.δ n).naturality exc.op)
  constructor
  · intro hu
    obtain ⟨b, hb⟩ := (E.exact_right n (ofSubset B) _).1 hu
    obtain ⟨a, ha⟩ := (E.exact_mid n (ofSubset A) (u - pull E n (Hom.snd exc) b)).1
      ((map_sub _ _ _).trans (sub_eq_zero.2 ((hi' _).symm.trans
        ((congrArg _ hb.symm).trans (hn b).symm))))
    exact ⟨a, b, eq_add_of_sub_eq ha.symm⟩
  · rintro ⟨a, b, rfl⟩
    rw [map_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · refine (congrArg (fun x => ((E.A (n + 1)).map (j (ofSubset B)).op).hom
        ((inv ((E.A (n + 1)).map exc.op)).hom x)) ((E.exact_mid n (ofSubset A) _).2 ⟨a, rfl⟩)).trans
          ((congrArg _ (map_zero _)).trans (map_zero _))
    · exact (congrArg ((E.A (n + 1)).map (j (ofSubset B)).op).hom
        ((congrArg _ (hn b)).trans (hi _))).trans ((E.exact_right n (ofSubset B) _).2 ⟨b, rfl⟩)

/-- The product of a space with the plane without the origin. -/
abbrev punctured (Y : TopCat.{u}) : TopCat.{u} := TopCat.of {p : Y × ℝ × ℝ // p.2 ≠ 0}

/-- The lower half of the axis. -/
def lowerAxis (Y : TopCat.{u}) : Set (punctured Y) := {p | p.1.2.1 = 0 ∧ p.1.2.2 < 0}

/-- The complement of the upper half of the axis. -/
def offUpperAxis (Y : TopCat.{u}) : Set (punctured Y) := {p | p.1.2.1 ≠ 0 ∨ p.1.2.2 < 0}

/-- The two sets satisfy the condition of excision. -/
theorem closure_lowerAxis_subset (Y : TopCat.{u}) :
    closure (lowerAxis Y) ⊆ interior (offUpperAxis Y) := by
  have h₁ : Continuous fun p : punctured Y => p.1.2.1 := by fun_prop
  have h₂ : Continuous fun p : punctured Y => p.1.2.2 := by fun_prop
  have ho : IsOpen (offUpperAxis Y) :=
    (isOpen_ne_fun h₁ continuous_const).union (isOpen_lt h₂ continuous_const)
  have hc : lowerAxis Y = {p | p.1.2.1 = 0 ∧ p.1.2.2 ≤ 0} := by
    ext p
    refine and_congr_right fun h => ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun h'' => p.2 ?_⟩
    exact Prod.ext h h''
  have hcl : IsClosed (lowerAxis Y) := by
    rw [hc]
    exact (isClosed_eq h₁ continuous_const).inter (isClosed_le h₂ continuous_const)
  rw [hcl.closure_eq, ho.interior_eq]
  exact fun p h => .inr h.2

/-- The part off the whole axis. -/
abbrev offAxis (Y : TopCat.{u}) : TopCat.{u} :=
  (ofSubset (X := TopCat.of ↥(lowerAxis Y)ᶜ) (Subtype.val ⁻¹' (offUpperAxis Y))).snd

/-- A copy of the space off the axis. -/
def offAxisSide (Y : TopCat.{u}) (r : ℝ) (hr : r ≠ 0) : Y ⟶ offAxis Y :=
  TopCat.ofHom ⟨fun y => ⟨⟨⟨(y, r, 0), fun h => hr (congrArg Prod.fst h)⟩, fun h => hr h.1⟩,
    .inl hr⟩, by fun_prop⟩

/-- A class off the axis with boundary zero has equal restrictions to the two sides: one path
through the upper half of the axis joins the sides, and one through the lower half. -/
theorem pull_side_eq (E : CohomologyTheory.{u}) (n : ℤ) (Y : TopCat.{u})
    (w : (incl.op ⋙ E.A n).obj (op (offAxis Y)))
    (hw : mayerVietorisBoundary E (closure_lowerAxis_subset Y) n w = 0) :
    pull E n (offAxisSide Y 1 one_ne_zero) w = pull E n (offAxisSide Y (-1) (by norm_num)) w := by
  obtain ⟨a, b, rfl⟩ := (mayerVietorisBoundary_eq_zero_iff E _ n w).1 hw
  have hI (t : unitInterval) (h : 1 - 2 * (t : ℝ) = 0) : (t : ℝ) * (1 - t) = 1 / 4 := by
    obtain ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht]
    norm_num
  let H₁ : C(unitInterval × Y, ↥(lowerAxis Y)ᶜ) :=
    ⟨fun q => ⟨⟨(q.2, 1 - 2 * q.1.1, q.1.1 * (1 - q.1.1)), fun h => by
      have h₀ := hI q.1 (congrArg Prod.fst h)
      have h₁ : q.1.1 * (1 - q.1.1) = 0 := congrArg Prod.snd h
      linarith⟩, fun h => by
        have h₀ := hI q.1 h.1
        have h₁ : q.1.1 * (1 - q.1.1) < 0 := h.2
        linarith⟩, by fun_prop⟩
  let H₂ : C(unitInterval × Y, ↥(offUpperAxis Y)) :=
    ⟨fun q => ⟨⟨(q.2, 1 - 2 * q.1.1, - (q.1.1 * (1 - q.1.1))), fun h => by
      have h₀ := hI q.1 (congrArg Prod.fst h)
      have h₁ : - (q.1.1 * (1 - q.1.1)) = 0 := congrArg Prod.snd h
      linarith⟩, by
        refine or_iff_not_imp_left.2 fun h => ?_
        have h₀ := hI q.1 (not_not.1 h)
        change - (q.1.1 * (1 - q.1.1)) < 0
        linarith⟩, by fun_prop⟩
  have h₀ : (1 : ℝ) - 2 * (0 : unitInterval).1 = 1 := by simp
  have h₁ : (1 : ℝ) - 2 * (1 : unitInterval).1 = -1 := by norm_num
  have h₂ : (0 : unitInterval).1 * (1 - (0 : unitInterval).1) = (0 : ℝ) := by simp
  have h₃ : (1 : unitInterval).1 * (1 - (1 : unitInterval).1) = (0 : ℝ) := by simp
  refine (map_add _ _ _).trans ((congrArg₂ (· + ·) ?_ ?_).trans (map_add _ _ _).symm)
  · refine (pull_pull E n _ _ a).trans (.trans (pull_eq_of_homotopic E n
      ⟨⟨H₁, fun y => ?_, fun y => ?_⟩⟩ a) (pull_pull E n _ _ a).symm)
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h₀ h₂)))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h₁ h₃)))
  · refine (pull_pull E n _ _ b).trans (.trans (pull_eq_of_homotopic E n
      ⟨⟨H₂, fun y => ?_, fun y => ?_⟩⟩ b) (pull_pull E n _ _ b).symm)
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl
        (Prod.ext h₀ ((congrArg Neg.neg h₂).trans neg_zero))))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl
        (Prod.ext h₁ ((congrArg Neg.neg h₃).trans neg_zero))))

/-- The class that is `1` on one side of the axis and `0` on the other. -/
theorem exists_class_side (E : MultiplicativeCohomologyTheory.{u}) (Y : TopCat.{u}) :
    ∃ w : (incl.op ⋙ E.A 0).obj (op (offAxis Y)),
      pull E.toCohomologyTheory 0 (offAxisSide Y 1 one_ne_zero) w = E.one Y ∧
        pull E.toCohomologyTheory 0 (offAxisSide Y (-1) (by norm_num)) w = 0 := by
  let pt : TopCat.{u} := TopCat.of PUnit
  obtain ⟨e, he⟩ := (E.additive 0 (ULift.{u} Bool) fun _ => pt).2
    fun b => if b.down then E.one pt else 0
  let s : Set (offAxis Y) := {p | 0 < p.1.1.1.2.1}
  have hs : IsClopen s := by
    have h : Continuous fun p : offAxis Y => p.1.1.1.2.1 := by fun_prop
    have hs' : s = {p | 0 ≤ p.1.1.1.2.1} := by
      ext p
      have hp : p.1.1.1.2.1 ≠ 0 := p.2.elim id fun h₁ h₂ => p.1.2 ⟨h₂, h₁⟩
      exact ⟨fun h' => le_of_lt (show 0 < p.1.1.1.2.1 from h'),
        fun h' => lt_of_le_of_ne h' hp.symm⟩
    exact ⟨hs' ▸ isClosed_le continuous_const h, isOpen_lt continuous_const h⟩
  let g : ULift.{u} Bool → Σ _ : ULift.{u} Bool, pt := fun b => ⟨b, ⟨⟩⟩
  let f : offAxis Y ⟶ TopCat.of (Σ _ : ULift.{u} Bool, pt) :=
    TopCat.ofHom ⟨fun p => g ⟨s.boolIndicator p⟩, by
      exact (continuous_of_discreteTopology (f := g ∘ ULift.up)).comp
        ((continuous_boolIndicator_iff_isClopen s).2 hs)⟩
  let t : Y ⟶ pt := TopCat.ofHom ⟨fun _ => ⟨⟩, continuous_const⟩
  have key (b : ULift.{u} Bool) (i : Y ⟶ offAxis Y) (hi : ∀ y, s.boolIndicator (i y) = b.down) :
      pull E.toCohomologyTheory 0 i (pull E.toCohomologyTheory 0 f e) =
        pull E.toCohomologyTheory 0 t (if b.down then E.one pt else 0) := by
    have h : i ≫ f = t ≫ TopCat.sigmaι.{u, u} (fun _ : ULift.{u} Bool => pt) b := by
      refine TopCat.hom_ext (ContinuousMap.ext fun y => ?_)
      exact congrArg (fun c => g ⟨c⟩) (hi y)
    refine (pull_pull E.toCohomologyTheory 0 i f e).trans ?_
    rw [h]
    exact (pull_pull E.toCohomologyTheory 0 t _ e).symm.trans
      (congrArg (pull E.toCohomologyTheory 0 t) (congrFun he b))
  refine ⟨pull E.toCohomologyTheory 0 f e, (key ⟨true⟩ _ fun y => ?_).trans (E.map_one t),
    (key ⟨false⟩ _ fun y => ?_).trans (map_zero _)⟩
  · exact (s.mem_iff_boolIndicator _).1 (show (0 : ℝ) < 1 from one_pos)
  · exact (s.notMem_iff_boolIndicator _).1 (by
      change ¬ (0 : ℝ) < -1
      norm_num)

/-- The boundary maps of a multiplicative cohomology theory are linear over the ring of the space. -/
theorem isBoundaryLinear (E : MultiplicativeCohomologyTheory.{u}) : IsBoundaryLinear E := by
  intro X B U h n m k hk hk' x y
  have hE := E.excision (n + 1) X B U h
  have hE' := E.excision (k + 1) X B U h
  let exc := GeneralizedCohomologyTheory.excisionMap X B U
  have hi' (z) : ((E.A (n + 1)).map exc.op).hom ((inv ((E.A (n + 1)).map exc.op)).hom z) = z :=
    congrArg (fun q => q.hom z) (IsIso.inv_hom_id ((E.A (n + 1)).map exc.op))
  have hz : ((E.A (n + 1)).map exc.op).hom ((inv ((E.A (n + 1)).map exc.op)).hom
      (((E.δ n).app (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)))).hom x)) =
      ((E.δ n).app (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)))).hom x :=
    hi' _
  obtain ⟨w, hw, hj⟩ := E.δ_mul exc hk hk' x y _ hz
  have hi : (inv ((E.A (k + 1)).map exc.op)).hom (((E.A (k + 1)).map exc.op).hom w) = w :=
    congrArg (fun q => q.hom w) (IsIso.hom_inv_id ((E.A (k + 1)).map exc.op))
  have hw' := (congrArg (inv ((E.A (k + 1)).map exc.op)).hom hw).symm.trans hi
  exact (congrArg ((E.A (k + 1)).map (ofSubset (X := X) B).j.op).hom hw').trans hj

/-- The products of classes of nonzero degree cannot all be zero in a multiplicative cohomology
theory, unless the theory is zero. -/
theorem one_eq_zero_of_mul_eq_zero (E : MultiplicativeCohomologyTheory.{u})
    (h : ∀ (Y : TopCat.{u}) (n m k : ℤ) (hk : n + m = k), n ≠ 0 → m ≠ 0 →
      ∀ (x : (incl.op ⋙ E.A n).obj (op Y)) (y : (incl.op ⋙ E.A m).obj (op Y)),
        E.mul Y hk x y = 0) :
    E.one (TopCat.of PUnit) = 0 := by
  have hv (Y : TopCat.{u}) (v : (incl.op ⋙ E.A 1).obj (op Y)) : v = 0 := by
    obtain ⟨w, hw, hw'⟩ := exists_class_side E Y
    let p : punctured Y ⟶ Y := TopCat.ofHom ⟨fun q => q.1.1, by fun_prop⟩
    let q : offAxis Y ⟶ punctured Y := Hom.snd (GeneralizedCohomologyTheory.excisionMap
      (punctured Y) (offUpperAxis Y) (lowerAxis Y)) ≫ (ofSubset (offUpperAxis Y)).map
    let v' := pull E.toCohomologyTheory 1 q (pull E.toCohomologyTheory 1 p v)
    have h₁ : mayerVietorisBoundary E.toCohomologyTheory (closure_lowerAxis_subset Y) 1
        (E.mul _ (zero_add 1) w v') = 0 := by
      refine Eq.trans (isBoundaryLinear E (closure_lowerAxis_subset Y) (zero_add 1) rfl w
        (pull E.toCohomologyTheory 1 p v)) ?_
      exact h (punctured Y) (0 + 1) 1 (1 + 1) rfl (by norm_num) (by norm_num) _ _
    have key (r : ℝ) (hr : r ≠ 0) : pull E.toCohomologyTheory 1 (offAxisSide Y r hr) v' = v :=
      (pull_pull E.toCohomologyTheory 1 _ q _).trans ((pull_pull E.toCohomologyTheory 1 _ p v).trans
        (congrArg (fun q => q.hom v) ((incl.op ⋙ E.A 1).map_id (op Y))))
    have h₂ := pull_side_eq E.toCohomologyTheory 1 Y _ h₁
    refine .trans ?_ (h₂.trans ?_)
    · refine .trans ?_ (E.map_mul (offAxisSide Y 1 one_ne_zero) (zero_add 1) w v').symm
      exact (E.one_mul Y _ v).symm.trans
        (congrArg₂ (fun a b => E.mul Y (zero_add 1) a b) hw.symm (key _ _).symm)
    · refine (E.map_mul (offAxisSide Y (-1) (by norm_num)) (zero_add 1) w v').trans ?_
      refine (congrArg (fun a => E.mul Y (zero_add 1) a _) hw').trans ?_
      rw [map_zero]
      rfl
  obtain ⟨w, hw, hw'⟩ := exists_class_side E (TopCat.of PUnit)
  exact hw.symm.trans ((pull_side_eq E.toCohomologyTheory 0 _ w (hv _ _)).trans hw')

end ComplementaryLemmas
