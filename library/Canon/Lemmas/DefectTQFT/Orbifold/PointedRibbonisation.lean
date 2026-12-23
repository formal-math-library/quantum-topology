/-
The numbers on the coupons of ribbonisations, for data on lines.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.PointedDatum
import Canon.Lemmas.DefectTQFT.Orbifold.RibbonisationCoupons
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation

/-!
# The numbers on the coupons of a ribbonisation, for a datum on a line

In a pointed category all morphisms are numbers.  For a special orbifold datum on a line the numbers
on the coupons of a ribbonisation of a foam multiply to those on the points of the foam and its discs.

## Main results

* `DefectTQFT.SpecialDatumSanity.prod_scalar_coupon`: the product for any labels.
* `DefectTQFT.SpecialDatumSanity.scalar_discLabel`, `DefectTQFT.SpecialDatumSanity.scalar_pointLabel`:
  the numbers of the labels of the datum.
-/

noncomputable section

universe v u

open BordismB CategoryTheory MonoidalCategory RibbonDiagramB TensorCat TensorCat.Pointed

namespace DefectTQFT.SpecialDatumSanity

attribute [local instance] FrobeniusObj.instTensorUnit

section Rows

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] {b : Bicharacter G k}

theorem scalar_tensorListAppend_hom : ∀ l m : List (Pointed b),
    scalar (tensorListAppend l m).hom = (1 : k)
  | [], _ => scalar_leftUnitor_inv _
  | [_], [] => scalar_rightUnitor_inv _
  | [_], _ :: _ => scalar_id _
  | a :: a' :: l, m => (scalar_comp (a ◁ (tensorListAppend (a' :: l) m).hom) (α_ _ _ _).inv).trans (by
    rw [scalar_whiskerLeft, scalar_tensorListAppend_hom (a' :: l) m, scalar_associator_inv, mul_one])

theorem scalar_rowIso_hom : ∀ X : FreeMonoidalCategory (Pointed b × Bool),
    scalar (rowIso X).hom = (1 : k)
  | .of _ => scalar_id _
  | .unit => scalar_id _
  | .tensor X Y => (scalar_comp (tensorListAppend _ _).hom ((rowIso X).hom ⊗ₘ (rowIso Y).hom)).trans (by
    rw [scalar_tensorListAppend_hom, scalar_tensorHom, scalar_rowIso_hom X, scalar_rowIso_hom Y,
      mul_one, mul_one])

/-- The morphism on the square of a coupon has the number of the coupon. -/
theorem scalar_rowIso_comp {X Y : FreeMonoidalCategory (Pointed b × Bool)} (f : obj X ⟶ obj Y) :
    scalar ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) = scalar f := by
  have h : scalar (rowIso Y).hom * scalar (rowIso Y).inv = (1 : k) := by
    rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
  rw [scalar_rowIso_hom, one_mul] at h
  rw [scalar_comp, scalar_comp, scalar_rowIso_hom, h, one_mul, mul_one]

theorem couponProduct_coupon {X Y : FreeMonoidalCategory (Pointed b × Bool)} (f : obj X ⟶ obj Y) :
    couponProduct (fun f => scalar f.hom) (RibbonDiagramB.coupon X Y f) = scalar f :=
  scalar_rowIso_comp f

end Rows

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] {b : Bicharacter G k} {g : G} {c : kˣ}

/-- The number on a network is that of its points. -/
theorem couponProduct_of_isNetwork {γ : (pointedDatum b g c).A ⟶ (pointedDatum b g c).A}
    {X Y : FreeMonoidalCategory (Pointed b × Bool)} {N : RibbonDiagramB (Pointed b) X Y} {n : ℕ}
    (h : IsNetwork γ N n) : couponProduct (fun f => scalar f.hom) N = scalar γ ^ n := by
  refine h (fun N n => couponProduct (fun f => scalar f.hom) N = scalar γ ^ n) (fun _ => (pow_zero _).symm)
    ?_ ?_ ?_ (fun hf hg => ?_) fun hf hg => ?_
  · exact (couponProduct_coupon _).trans ((scalar_unit_comul b).trans (pow_zero _).symm)
  · exact (couponProduct_coupon _).trans ((scalar_unit_mul b).trans (pow_zero _).symm)
  · exact (couponProduct_coupon _).trans (pow_one _).symm
  · exact (congrArg₂ (· * ·) hf hg).trans (pow_add _ _ _).symm
  · exact (congrArg₂ (· * ·) hf hg).trans (pow_add _ _ _).symm

/-- Every action of the trivial algebra, and every coaction, is the number 1. -/
theorem scalar_lineLabel (L : (pointedDatum b g c).LineLabel) :
    scalar L.2.actLeft = (1 : k) ∧ scalar L.2.actRight = (1 : k) := by
  have h1 : scalar (MonObj.one : 𝟙_ (Pointed b) ⟶ (pointedDatum b g c).A) = (1 : k) := rfl
  have h2 : scalar (MonObj.one : 𝟙_ (Pointed b) ⟶
      (pointedDatum b g c).A ⊗ (pointedDatum b g c).A) = (1 : k) := by
    simp [MonObj.tensorObj.one_def, h1]
  constructor
  · have h := congrArg scalar L.2.one_actLeft
    simpa [h1] using h
  · have h := congrArg scalar L.2.actRight_one
    simpa [h2] using h

variable {R R' : DGGPR.DecoratedSurface (Pointed b)} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {Γ : DGGPR.CobordismGraph (S := R) (S' := R') W}

/-- The number on a line with networks is that of the points of these networks. -/
theorem couponProduct_lineWithNetworks
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2}
    {γ : t.toTriangulation.Simplex 1 → ((pointedDatum b g c).A ⟶ (pointedDatum b g c).A)}
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB (Pointed b)
      (FreeMonoidalCategory.of ((pointedDatum b g c).A, true))
      (FreeMonoidalCategory.of ((pointedDatum b g c).A, true))}
    (hN : ∀ e, IsNetwork (γ e) (N e) 1) (L : (pointedDatum b g c).LineLabel)
    (F : t.toTriangulation.Simplex 2) :
    couponProduct (fun f => scalar f.hom) ((pointedDatum b g c).lineWithNetworks t f N L F) =
      ∏ i, if f (F.face i) = F then scalar (γ (F.face i)) else 1 := by
  have h1 : scalar (MonObj.one : 𝟙_ (Pointed b) ⟶ (pointedDatum b g c).A) = (1 : k) := rfl
  have h2 : scalar (ComonObj.comul : (pointedDatum b g c).A ⟶ _) = (1 : k) := scalar_unit_comul b
  obtain ⟨hl, hr⟩ := scalar_lineLabel L
  have hr1 : scalar (actFactorFst (A := (pointedDatum b g c).A) L.2.actRight) = (1 : k) := by
    simp [actFactorFst, h1, hr]
  have hr2 : scalar (actFactorSnd (A := (pointedDatum b g c).A) L.2.actRight) = (1 : k) := by
    simp [actFactorSnd, h1, hr]
  have hcr {r : L.1 ⊗ (pointedDatum b g c).A ⟶ L.1} (h : scalar r = (1 : k)) :
      scalar (coRight (A := (pointedDatum b g c).A) r) = (1 : k) := by
    simp [coRight, h1, h2, h]
  have hcl {r : (pointedDatum b g c).A ⊗ L.1 ⟶ L.1} (h : scalar r = (1 : k)) :
      scalar (coLeft (A := (pointedDatum b g c).A) r) = (1 : k) := by
    simp [coLeft, h1, h2, h]
  let a := FreeMonoidalCategory.of ((pointedDatum b g c).A, true)
  let l := FreeMonoidalCategory.of (L.1, true)
  have hn e := (couponProduct_of_isNetwork (hN e)).trans (pow_one _)
  have right {r : L.1 ⊗ (pointedDatum b g c).A ⟶ L.1} (h : scalar r = (1 : k)) (e) :
      couponProduct (fun f => scalar f.hom) ((RibbonDiagramB.coupon l (l.tensor a)
        (coRight (A := (pointedDatum b g c).A) r)).comp (((RibbonDiagramB.id l).tensor (N e)).comp
          (RibbonDiagramB.coupon (l.tensor a) l r))) = scalar (γ e) := by
    refine (congrArg₂ (· * ·) ((couponProduct_coupon (X := l) (Y := l.tensor a) _).trans (hcr h))
      (congrArg₂ (· * ·) (congrArg (1 * ·) (hn e))
        ((couponProduct_coupon (X := l.tensor a) (Y := l) r).trans h))).trans ?_
    simp only [one_mul, mul_one]
  have left {r : (pointedDatum b g c).A ⊗ L.1 ⟶ L.1} (h : scalar r = (1 : k)) (e) :
      couponProduct (fun f => scalar f.hom) ((RibbonDiagramB.coupon l (a.tensor l)
        (coLeft (A := (pointedDatum b g c).A) r)).comp (((N e).tensor (RibbonDiagramB.id l)).comp
          (RibbonDiagramB.coupon (a.tensor l) l r))) = scalar (γ e) := by
    refine (congrArg₂ (· * ·) ((couponProduct_coupon (X := l) (Y := a.tensor l) _).trans (hcl h))
      (congrArg₂ (· * ·) (congrArg (· * 1) (hn e))
        ((couponProduct_coupon (X := a.tensor l) (Y := l) r).trans h))).trans ?_
    simp only [one_mul, mul_one]
  rw [Fin.prod_univ_three]
  refine (one_mul _).trans ((mul_one _).trans (Eq.trans (congrArg₂ (· * ·) ?_
    (congrArg₂ (· * ·) ?_ ?_)) (mul_assoc _ _ _).symm)) <;> beta_reduce <;> split_ifs <;> try rfl
  exacts [right hr2 _, left hl _, right hr1 _]

/-- **The numbers on the coupons** of a ribbonisation of a foam multiply to those on the points of the
foam and on the points of its discs. -/
theorem prod_scalar_coupon {m : t.toTriangulation.Simplex 2 → (pointedDatum b g c).LineLabel}
    {γ : t.toTriangulation.Simplex 1 → ((pointedDatum b g c).A ⟶ (pointedDatum b g c).A)}
    {a : t.toTriangulation.Simplex 3 → Arrow (Pointed b)}
    (h : (pointedDatum b g c).IsRibbonisation t m γ a Γ) :
    ∏ i, scalar (Γ.diagram.colouring.coupon i) = (∏ s, scalar (a s).hom) * ∏ e, scalar (γ e) := by
  obtain ⟨f, N, hf, h⟩ := (pointedDatum b g c).prod_coupon_of_isRibbonisation
    (fun f => scalar f.hom) h
  rw [← TriangulationB.prod_ite_face fun e => (hf e).1]
  refine Eq.trans h (congrArg _ (Finset.prod_congr rfl fun F _ => ?_))
  exact couponProduct_lineWithNetworks (fun e => (hf e).2) (m F) F

section Labels

variable {X Y : ClosedOrientedManifold 2} {V : BordismB X Y} {ρ : OrderedTriangulation X}
  {ρ' : OrderedTriangulation Y} {u : BordismTriangulation V ρ ρ'}

/-- The number on the point of a disc is `c²`, and `c` on a half-disc. -/
theorem scalar_discLabel (e : u.toTriangulation.Simplex 1) :
    scalar ((pointedDatum b g c).discLabel u e) =
      (c : k) ^ SpecialOrbifoldDatum.dualWeight u e.1 := by
  have hpow : ∀ n, scalar ((pointedDatum b g c).psiPow n) = (c : k) ^ n := fun n => by
    induction n with
    | zero =>
      rw [SpecialOrbifoldDatum.psiPow, pow_zero, pow_zero]
      exact scalar_id _
    | succ n ih =>
      rw [SpecialOrbifoldDatum.psiPow, pow_succ', pow_succ, ← ih, SpecialOrbifoldDatum.psiPow]
      exact (scalar_comp _ _).trans rfl
  exact hpow _

/-- The number on the point of a tetrahedron is `1 / (q c²)` if it is positive and `q / c²` if it is
negative. -/
theorem scalar_pointLabel (s : u.toTriangulation.Simplex 3) :
    scalar ((pointedDatum b g c).pointLabel u s).hom = if u.sign s = 1 then
      (((b.toFun g g * c ^ 2)⁻¹ : kˣ) : k) else ((b.toFun g g * (c ^ 2)⁻¹ : kˣ) : k) :=
  apply_ite (fun f : Arrow (Pointed b) => scalar f.hom) (u.sign s = 1)
    (Arrow.mk (pointedDatum b g c).alpha) (Arrow.mk (pointedDatum b g c).alphaBar)

end Labels

section Sphere

variable (b g c)

/-- Every simplex of the boundary of the 4-simplex is inside the 3-sphere. -/
theorem dualWeight_sphere (e : Finset (Fin SphereModel.bordism.toTriangulation.numVertices)) :
    SpecialOrbifoldDatum.dualWeight SphereModel.bordism e = 2 :=
  if_neg (by rintro (⟨s, hs, -⟩ | ⟨s, hs, -⟩) <;> exact hs.elim)

/-- The five 3-strata of the 3-sphere give `c⁻¹⁰`. -/
theorem volumeFactor_sphere : (pointedDatum b g c).volumeFactor SphereModel.bordism =
    (c : k)⁻¹ ^ 10 := by
  have h : ∑ v, SpecialOrbifoldDatum.dualWeight SphereModel.bordism {v} = 10 :=
    (Finset.sum_congr rfl fun v _ => dualWeight_sphere {v}).trans (by simp; rfl)
  rw [SpecialOrbifoldDatum.volumeFactor, h]
  show (((c⁻¹ : kˣ) ^ 10 : kˣ) : k) = _
  simp

/-- The ten discs of the 3-sphere give `c²⁰`. -/
theorem prod_scalar_discLabel_sphere :
    ∏ e, scalar ((pointedDatum b g c).discLabel SphereModel.bordism e) = (c : k) ^ 20 := by
  have he : ∀ e : SphereModel.bordism.toTriangulation.Simplex 1,
      scalar ((pointedDatum b g c).discLabel SphereModel.bordism e) = (c : k) ^ 2 := fun e =>
    (scalar_discLabel e).trans (congrArg ((c : k) ^ ·) (dualWeight_sphere _))
  have h : ∀ s : Finset (Fin 5), s.card = 2 → s.Nonempty ∧ s ≠ Finset.univ := by decide
  have hc : Fintype.card (SphereModel.bordism.toTriangulation.Simplex 1) = 10 := by
    have e : SphereModel.bordism.toTriangulation.Simplex 1 ≃
        {s : Finset (Fin 5) // s ∈ Finset.univ.powersetCard 2} :=
      Equiv.subtypeEquivRight fun s => ⟨fun hs => Finset.mem_powersetCard_univ.2 hs.2,
        fun hs => ⟨h s (Finset.mem_powersetCard_univ.1 hs), Finset.mem_powersetCard_univ.1 hs⟩⟩
    refine (Fintype.card_congr e).trans ?_
    rw [Fintype.card_coe, Finset.card_powersetCard]
    rfl
  rw [Finset.prod_congr rfl fun e _ => he e, Finset.prod_const, Finset.card_univ, hc, ← pow_mul]

/-- The five points of the 3-sphere, of which three are positive, give `q⁻¹ c⁻¹⁰`. -/
theorem prod_scalar_pointLabel_sphere :
    ∏ s, scalar ((pointedDatum b g c).pointLabel SphereModel.bordism s).hom =
      (b.toFun g g : k)⁻¹ * (c : k)⁻¹ ^ 10 := by
  have hs : ∀ a : Fin 5, SphereModel.bordism.sign (TriangulationB.simplexBoundaryB.facet a) =
      (-1) ^ (a : ℕ) := fun a => TriangulationB.simplexBoundaryB.orientation_sign_facet (n := 3) a
  have hp : ∏ s, scalar ((pointedDatum b g c).pointLabel SphereModel.bordism s).hom =
      ∏ a : Fin 5, if (-1 : ℤˣ) ^ (a : ℕ) = 1 then (((b.toFun g g * c ^ 2)⁻¹ : kˣ) : k)
        else ((b.toFun g g * (c ^ 2)⁻¹ : kˣ) : k) :=
    ((TriangulationB.simplexBoundaryB.facetEquiv 3).prod_comp _).symm.trans
      (Finset.prod_congr rfl fun a _ => (scalar_pointLabel _).trans
        (if_congr (iff_of_eq (congrArg (· = 1) (hs a))) rfl rfl))
  rw [hp, Fin.prod_univ_five]
  have hq := (b.toFun g g).ne_zero
  have hc := c.ne_zero
  simp (decide := true)
  field_simp

end Sphere

end DefectTQFT.SpecialDatumSanity

end
