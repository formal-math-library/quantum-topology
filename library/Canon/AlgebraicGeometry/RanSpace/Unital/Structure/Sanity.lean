import Canon.AlgebraicGeometry.RanSpace.Unital.Structure
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Smooth.Basic

namespace AlgebraicGeometry.UnitalRanStructureSanity

universe v w u

open CategoryTheory Prestack ComplementaryLemmas
open scoped TensorProduct

section Ran

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- `Ran^untl(S)`: there is a morphism `x ⟶ y` iff `x ⊆ y` (not `y ⊆ x`).
Catalogue: rt-def-unital-ran-space. -/
theorem unitalRan_nonempty_hom_iff (S : (AffineOver B)ᵒᵖ) (x y : (ran p).obj S) :
    Nonempty (((ranToUnitalRan p).obj ⟨S, x⟩).fiber ⟶ ((ranToUnitalRan p).obj ⟨S, y⟩).fiber) ↔
      x.1 ⊆ y.1 :=
  ⟨fun ⟨f⟩ => f.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- Every point of `Ran^untl(S)` is a non-empty set (`∅` is not a point of `Ran^untl`).
Catalogue: rt-def-unital-ran-space. -/
theorem unitalRan_fiber_nonempty (x : Grothendieck (unitalRan p)) :
    (@id {s : Set ((redPointsOver p).obj x.base) // s.Finite ∧ s.Nonempty} x.fiber).1.Nonempty :=
  (@id {s : Set ((redPointsOver p).obj x.base) // s.Finite ∧ s.Nonempty} x.fiber).2.2

/-- `∅` is initial in `Ran^untl,*(S)`: it maps to every point.
Catalogue: rt-def-unital-ran-space. -/
theorem unitalRanStar_empty_hom (x : Grothendieck (unitalRanStar p)) :
    Nonempty (@id ((unitalRanStar p).obj x.base) ⟨∅, Set.finite_empty⟩ ⟶ x.fiber) :=
  ⟨⟨⟨Set.empty_subset _⟩⟩⟩

variable {p} {Z : (AffineOver B)ᵒᵖ ⥤ Type u} {f : Z ⟶ ran p}

/-- A unital structure supplies `Z_∅` and `ins.unit_{∅ ⊂ x} : Z_∅ → Z_x`.
Catalogue: rt-def-unital-structure-prestack-ran. -/
theorem RanUnitalStructure.nonempty_insUnit_empty (U : RanUnitalStructure f)
    (x : (ran p).Elements) :
    Nonempty (U.ext.obj ((Grothendieck.ι (unitalRanStar p) x.1).obj ⟨∅, Set.finite_empty⟩) →
      (ranFibres f).obj x) :=
  ⟨fun z => U.iso.hom.app x (U.ext.map ((Grothendieck.ι (unitalRanStar p) x.1).map
    (X := ⟨∅, Set.finite_empty⟩) (Y := ⟨x.2.1, x.2.2.1⟩) ⟨⟨Set.empty_subset _⟩⟩) z)⟩

/-- §C.6.1: `ins.unit_{x ⊆ x'} ∘ ins.unit_{∅ ⊂ x} = ins.unit_{∅ ⊂ x'}` on `Z_∅`.
Catalogue: rt-def-unital-structure-prestack-ran. -/
theorem RanUnitalStructure.insUnit_comp (U : RanUnitalStructure f) (S : (AffineOver B)ᵒᵖ)
    (x x' : (unitalRanStar p).obj S) (h : x ⟶ x') :
    U.ext.map ((Grothendieck.ι (unitalRanStar p) S).map
        (⟨⟨Set.empty_subset _⟩⟩ : (⟨∅, Set.finite_empty⟩ : (unitalRanStar p).obj S) ⟶ x)) ≫
      U.ext.map ((Grothendieck.ι (unitalRanStar p) S).map h) =
    U.ext.map ((Grothendieck.ι (unitalRanStar p) S).map
        (⟨⟨Set.empty_subset _⟩⟩ : (⟨∅, Set.finite_empty⟩ : (unitalRanStar p).obj S) ⟶ x')) := by
  rw [← Functor.map_comp]
  congr 1

/-- Non-instance: if `x ⊆ x'`, `Z_x` is non-empty and `Z_{x'}` is empty, then `Z_Ran` has no
unital structure (`ins.unit_{x ⊆ x'} : Z_x → Z_{x'}` cannot exist).
Catalogue: rt-def-unital-structure-prestack-ran. -/
theorem RanUnitalStructure.isEmpty_of_fibres (S : (AffineOver B)ᵒᵖ) {x x' : (ran p).obj S}
    (h : x.1 ⊆ x'.1) (hx : Nonempty ((ranFibres f).obj ⟨S, x⟩))
    (hx' : IsEmpty ((ranFibres f).obj ⟨S, x'⟩)) : IsEmpty (RanUnitalStructure f) :=
  ⟨fun U => hx.elim fun z => hx'.false (U.iso.hom.app ⟨S, x'⟩
    (U.ext.map ((Grothendieck.ι (unitalRanStar p) S).map
      (X := ⟨x.1, x.2.1⟩) (Y := ⟨x'.1, x'.2.1⟩) ⟨⟨h⟩⟩) (U.iso.inv.app ⟨S, x⟩ z)))⟩

/-- A morphism of `PreStk^untl_/Ran` is determined by its map of extensions over `Ran^untl,*`:
the map `Z_Ran → Z'_Ran` is its restriction along `t`.
Catalogue: rt-def-unital-structure-prestack-ran. -/
theorem UnitalPrestackOverRan.hom_ext_of_extMap {P Q : UnitalPrestackOverRan p} (φ ψ : P ⟶ Q)
    (h : φ.extMap = ψ.extMap) : φ = ψ := by
  have hf : ranFibresMap φ.map φ.w = ranFibresMap ψ.map ψ.w := by
    rw [← cancel_epi P.U.iso.hom, ← φ.comm, ← ψ.comm, h]
  refine UnitalPrestackOverRan.Hom.ext ?_ h
  ext S z
  exact congrArg Subtype.val
    (ConcreteCategory.congr_hom (NatTrans.congr_app hf ⟨S, P.f.app S z⟩) ⟨z, rfl⟩)

/-- Along a morphism `g` of `Ran` itself, `α_W = ext(t g)` is the restriction map of `W_Ran`.
Catalogue: rt-def-unital-structure-relative-scheme-ran. -/
theorem RanRelUnitalStructure.alpha_ran (U : RanRelUnitalStructure f)
    {e e' : (ran p).Elements} (g : e ⟶ e') :
    U.iso.inv.app e ≫ U.ext.map ((ranToUnitalRan p).map g) ≫ U.iso.hom.app e' =
      (ranFibres f).map g := by
  have hn := U.iso.hom.naturality g
  calc U.iso.inv.app e ≫ U.ext.map ((ranToUnitalRan p).map g) ≫ U.iso.hom.app e'
      = U.iso.inv.app e ≫ U.iso.hom.app e ≫ (ranFibres f).map g :=
        congrArg (U.iso.inv.app e ≫ ·) hn
    _ = (ranFibres f).map g := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Non-instance: if `x ⊆ x'`, `W_x` is non-empty and `W_{x'}` is empty, then `W_Ran` has no
unital structure over `Ran^untl` (`α_W : W_x → W_{x'}` cannot exist).
Catalogue: rt-def-unital-structure-relative-scheme-ran. -/
theorem RanRelUnitalStructure.isEmpty_of_fibres (S : (AffineOver B)ᵒᵖ) {x x' : (ran p).obj S}
    (h : x.1 ⊆ x'.1) (hx : Nonempty ((ranFibres f).obj ⟨S, x⟩))
    (hx' : IsEmpty ((ranFibres f).obj ⟨S, x'⟩)) : IsEmpty (RanRelUnitalStructure f) :=
  ⟨fun U => hx.elim fun z => hx'.false (U.iso.hom.app ⟨S, x'⟩
    (U.ext.map ((Grothendieck.ι (unitalRan p) S).map (X := x) (Y := x') ⟨⟨h⟩⟩)
      (U.iso.inv.app ⟨S, x⟩ z)))⟩

/-- The transition `α_W : W_{x₁} → W_{x₂}` for `x₁ ⊆ x₂` in `Ran^untl(S)`.
Catalogue: rt-def-unital-structure-relative-scheme-ran. -/
theorem RanRelUnitalStructure.nonempty_transition (U : RanRelUnitalStructure f)
    (S : (AffineOver B)ᵒᵖ) (x y : (ran p).obj S) (h : x.1 ⊆ y.1) :
    Nonempty ((ranFibres f).obj ⟨S, x⟩ → (ranFibres f).obj ⟨S, y⟩) :=
  ⟨fun z => U.iso.hom.app ⟨S, y⟩ (U.ext.map ((Grothendieck.ι (unitalRan p) S).map
    (X := x) (Y := y) ⟨⟨h⟩⟩) (U.iso.inv.app ⟨S, x⟩ z))⟩

variable (p) in
/-- Degenerate case: for the point diagram the limit over `∫Ran` is at most a point.
Catalogue: rt-def-ran-parametrized-category-qcoh-co-ran. -/
theorem ranStrictSections_point_subsingleton :
    Subsingleton (ranStrictSections ((Functor.const (ran p).Elements).obj
      (Cat.of (Discrete PUnit.{1})))) :=
  ⟨fun a b => by
    obtain ⟨⟨ao, am, _, _⟩, _⟩ := a
    obtain ⟨⟨bo, bm, _, _⟩, _⟩ := b
    have h1 : ao = bo := funext fun _ => Discrete.ext (Subsingleton.elim _ _)
    subst h1
    have h2 : @am = @bm := by
      funext j j' φ
      exact ULift.ext _ _ (Subsingleton.elim _ _)
    subst h2
    rfl⟩

variable (p) in
/-- A limit, not a lax limit: for the constant diagram at the poset `Prop`, an object of the limit
takes equal values at the two ends of every arrow of `∫Ran` (so a lax section `False → True` is
excluded).
Catalogue: rt-def-ran-parametrized-category-qcoh-co-ran. -/
theorem ranStrictSections_const_obj_eq
    (F : ranStrictSections ((Functor.const (ran p).Elements).obj (Cat.of Prop)))
    {a b : (ran p).Elements} (φ : a ⟶ b) : F.obj.obj a = F.obj.obj b := by
  have h₁ : @Quiver.Hom Prop _ (F.obj.obj a) (F.obj.obj b) := F.obj.map φ
  have h₂ : @Quiver.Hom Prop _ (F.obj.obj b) (F.obj.obj a) :=
    @inv _ _ _ _ (F.obj.map φ) (F.property φ)
  exact propext ⟨fun h => leOfHom h₁ h, fun h => leOfHom h₂ h⟩

end Ran

section Horizontal

/-- The étale coordinate `(t, d/dt)` of `X = 𝔸¹ = Spec ℤ[t]`. -/
noncomputable def ddt : CurveCoordinate ℤ (Polynomial ℤ) where
  coord := Polynomial.X
  deriv := Polynomial.derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := Polynomial.derivation_ext (by simp)

/-- `X = Spec ℤ[t]` itself as a D-scheme over `X`. -/
noncomputable def curveSelf : DAlgCat ddt :=
  ⟨CommRingCat.of (Polynomial ℤ), RingHom.id _, ddt.deriv.toLinearMap.toAddMonoidHom,
    fun a b => ddt.deriv.leibniz a b, fun _ => rfl⟩

/-- The structure map of `T`, a horizontal section of `X` over `T`. -/
def selfSection (T : DAlgCat ddt) : curveSelf.sections T :=
  ⟨T.structureMap, RingHom.comp_id _, fun b => (T.deriv_structureMap b).symm⟩

/-- A section of `X` over `T` is the structure map of `T`. -/
theorem eq_selfSection {T : DAlgCat ddt} (φ : curveSelf.sections T) : φ = selfSection T :=
  Subtype.ext ((RingHom.comp_id φ.1).symm.trans φ.2.1)

section Poly
open Polynomial

variable {R₀ : Type} [CommRing R₀]

/-- Coefficientwise `D` on `R₀[y]`. -/
noncomputable def polyMap (D : R₀ →+ R₀) : R₀[X] →+ R₀[X] where
  toFun q := ⟨⟨Finsupp.mapRange D D.map_zero q.toFinsupp.coeff⟩⟩
  map_zero' := by ext n; exact D.map_zero
  map_add' q r := by ext n; exact D.map_add _ _

theorem coeff_polyMap (D : R₀ →+ R₀) (q : R₀[X]) (n : ℕ) :
    (polyMap D q).coeff n = D (q.coeff n) :=
  rfl

theorem polyMap_mul (D : R₀ →+ R₀) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (q r : R₀[X]) :
    polyMap D (q * r) = q * polyMap D r + r * polyMap D q := by
  ext n
  rw [coeff_polyMap, coeff_add, mul_comm r, coeff_mul, coeff_mul, coeff_mul, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [hD, coeff_polyMap, coeff_polyMap]
  ring

theorem polyMap_C (D : R₀ →+ R₀) (b : R₀) : polyMap D (C b) = C (D b) := by
  ext n
  rw [coeff_polyMap, coeff_C, coeff_C]
  split_ifs <;> simp

theorem polyMap_X (D : R₀ →+ R₀) (hD : D 1 = 0) : polyMap D X = 0 := by
  ext n
  rw [coeff_polyMap, coeff_X, coeff_zero]
  split_ifs <;> simp [hD]

/-- `d/dt` on `ℤ[t]` as an additive map. -/
noncomputable abbrev dt : Polynomial ℤ →+ Polynomial ℤ := derivative.toAddMonoidHom

theorem dt_mul (a b : Polynomial ℤ) : dt (a * b) = a * dt b + b * dt a := by
  change derivative (a * b) = a * derivative b + b * derivative a
  rw [derivative_mul]
  ring

/-- The constant line `Spec ℤ[t][y]` over `X`, `∇ = d/dt` on coefficients, `∇y = 0`. -/
noncomputable def constLine : DAlgCat ddt where
  ring := CommRingCat.of (Polynomial ℤ)[X]
  structureMap := C
  deriv := polyMap dt
  deriv_mul a b := polyMap_mul dt dt_mul a b
  deriv_structureMap a := polyMap_C dt a

theorem constLine_deriv_X : constLine.deriv X = 0 := polyMap_X dt (by simp)

end Poly

/-- Degenerate: `Sect_∇(X, X)(R)` is one point, the structure map of `X_R`.
Catalogue: rt-def-prestack-horizontal-sections-sect. -/
theorem horizontalSect_self_unique (R : CommAlgCat.{0} ℤ) :
    Nonempty (Unique ((DAlgCat.horizontalSect curveSelf).obj R)) :=
  ⟨{ default := selfSection _, uniq := eq_selfSection }⟩

/-- Non-instance: no horizontal section of the constant line (`∇y = 0`) over `X_ℤ` sends `y` to
`t ⊗ 1` (as `∇(t ⊗ 1) = 1 ≠ 0`), though `y ↦ t ⊗ 1` is a map under `A`.
Catalogue: rt-def-prestack-horizontal-sections-sect. -/
theorem horizontalSect_constLine_ne
    (φ : (DAlgCat.horizontalSect constLine).obj (CommAlgCat.of ℤ ℤ)) :
    φ.1 Polynomial.X ≠ Polynomial.X ⊗ₜ[ℤ] (1 : ℤ) := by
  intro hv
  have h2 := φ.2.2 Polynomial.X
  rw [constLine_deriv_X, map_zero, hv] at h2
  change (0 : Polynomial ℤ ⊗[ℤ] ℤ) = ddt.deriv.toLinearMap.rTensor ℤ (Polynomial.X ⊗ₜ 1) at h2
  rw [LinearMap.rTensor_tmul] at h2
  change (0 : Polynomial ℤ ⊗[ℤ] ℤ) = ddt.deriv Polynomial.X ⊗ₜ[ℤ] (1 : ℤ) at h2
  rw [show ddt.deriv Polynomial.X = 1 from ddt.deriv_coord, ← Algebra.TensorProduct.one_def] at h2
  have h3 := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℤ (Polynomial ℤ))
    (Algebra.ofId ℤ (Polynomial ℤ))) h2
  rw [map_zero, map_one] at h3
  exact zero_ne_one h3

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- Degenerate: `Sect_∇(X − x, X)(R)` is one point, for every `D` and `x ∈ Ran(R)`.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
theorem sectionsPunctured_self_unique (D : RanDiskData ddt) (R : Type) [CommRing R]
    [Algebra ℤ R] (x : RanPoints (Polynomial ℤ →ₐ[ℤ] R)) :
    Nonempty (Unique (D.sectionsPunctured curveSelf R x)) :=
  ⟨{ default := selfSection _, uniq := eq_selfSection }⟩

/-- A horizontal section on `X_R` restricts to one on `X_R − x` (the complement of `x`, not the
punctured formal disk `D_x − x`).
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
theorem sectionsPunctured_restrict (D : RanDiskData c) (Z : DAlgCat c) (R : Type u) [CommRing R]
    [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    ∃ r : Z.sections (DAlgCat.curve c R) → D.sectionsPunctured Z R x,
      ∀ φ, (r φ).1 = (D.curveRestrict R x).toRingHom.comp φ.1 :=
  ⟨DAlgCat.Hom.mapSections (D.curveRestrict R x) Z, fun _ => rfl⟩

/-- The value of the prestack `Sect_∇(X − x, Y)` at `R` is `Sect_∇(X_R − x_R, Y)(R)`, the
horizontal sections over the complement of `x_R` in `X_R` (not over `X_R`, not over `D_x − x`).
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
theorem sectionsPuncturedFunctor_obj (D : RanDiskData c) (Z : DAlgCat c)
    (x : RanPoints (A →ₐ[k] k)) (R : CommAlgCat.{u} k) :
    (D.sectionsPuncturedFunctor Z x).obj R = D.sectionsPunctured Z R (ranBaseChange x R) :=
  rfl

/-- `g(x_R) = x_{R'}` for `g : R →ₐ[k] R'` (restated here: the module proves it inline in
`sectionsPuncturedFunctor`). -/
theorem ranMap_ranBaseChange (x : RanPoints (A →ₐ[k] k)) {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R') :
    ranMap g (ranBaseChange x R) = ranBaseChange x R' :=
  Subtype.ext ((Set.image_image _ _ x.1).trans
    (congrArg (· '' x.1) (funext fun a => AlgHom.ext fun b => g.commutes (a b))))

/-- Base change of `X_R − x` restricts to base change of `X_R` (restated here: the module
proves it inline in `sectionsPuncturedFunctor` and `sectionsGenUntlFunctor`). -/
theorem curveRestrict_complementBaseChange (D : RanDiskData c) {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R))
    (y : RanPoints (A →ₐ[k] R')) (h : ranMap g x = y) :
    D.curveRestrict R x ≫ D.complementBaseChange g x y h =
      DAlgCat.curveMap g ≫ D.curveRestrict R' y := by
  subst h
  rw [RanDiskData.complementBaseChange, eqToHom_refl, Category.comp_id,
    D.curveRestrict_complementMap]

/-- Base change in `Sect_∇(X − x, Y)` commutes with restriction from `X_R`: restricting a section
over `X_R` to `X_R − x_R` and base changing along `g : R → R'` is base changing to `X_{R'}` and
restricting to `X_{R'} − x_{R'}`.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
theorem sectionsPuncturedFunctor_map_restrict (D : RanDiskData c) (Z : DAlgCat c)
    (x : RanPoints (A →ₐ[k] k)) {R R' : CommAlgCat.{u} k} (g : R ⟶ R')
    (φ : Z.sections (DAlgCat.curve c R)) :
    (D.sectionsPuncturedFunctor Z x).map g
        (DAlgCat.Hom.mapSections (D.curveRestrict R (ranBaseChange x R)) Z φ) =
      DAlgCat.Hom.mapSections (D.curveRestrict R' (ranBaseChange x R')) Z
        (DAlgCat.Hom.mapSections (DAlgCat.curveMap g.hom) Z φ) := by
  change DAlgCat.Hom.mapSections
      (D.curveRestrict R _ ≫ D.complementBaseChange g.hom _ _ (ranMap_ranBaseChange x g.hom)) Z φ =
    DAlgCat.Hom.mapSections (DAlgCat.curveMap g.hom ≫ D.curveRestrict R' _) Z φ
  rw [curveRestrict_complementBaseChange]

/-- At `R = ℤ` the value of `Sect_∇(X − x, X)` is one point, the structure map
`O(X) → O(X_ℤ − x_ℤ)` (the only horizontal section of `X` itself over `X_ℤ − x_ℤ`; neither empty
nor the structure map of `X_ℤ`), for every `x ∈ Ran(ℤ)` of the line and every `D`.
Catalogue: rt-def-prestack-horizontal-sections-punctures-sect. -/
theorem sectionsPuncturedFunctor_self_obj (D : RanDiskData ddt)
    (x : RanPoints (Polynomial ℤ →ₐ[ℤ] ℤ)) :
    Nonempty ((D.sectionsPuncturedFunctor curveSelf x).obj (CommAlgCat.of ℤ ℤ)) ∧
      ∀ φ : (D.sectionsPuncturedFunctor curveSelf x).obj (CommAlgCat.of ℤ ℤ),
        φ.1 = (D.complement ℤ (ranBaseChange x ℤ)).structureMap :=
  ⟨⟨selfSection _⟩, fun φ => congrArg Subtype.val (eq_selfSection φ)⟩

/-- `Sect_∇(X^gen, Z)_{Ran^untl} → Ran^untl` is co-Cartesian with discrete fibres: over an arrow
`x → x'` of `Ran^untl(R)` every `(x, z)` has a unique arrow to some `(x', z')`.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem sectionsGenUntl_existsUnique_lift (D : RanDiskData c) (Z : DAlgCat c) {R : Type u}
    [CommRing R] [Algebra k R] (q : D.SectionsGenUntl Z R) (x' : RanPoints (A →ₐ[k] R))
    (h : RanUntlLE q.pt x') : ∃! z : Z.sections (D.complement R x'), q ≤ ⟨x', z⟩ := by
  obtain ⟨r, hr, hu⟩ := D.complement_universal R q.pt _ _
    (h.map_ranIdeal_eq_top (D.map_curveRestrict R x'))
  refine ⟨DAlgCat.Hom.mapSections r Z q.sect, ⟨h, r, hr, rfl⟩, ?_⟩
  rintro z ⟨-, r', hr', hz⟩
  exact hz.symm.trans (congrArg (fun r₀ => DAlgCat.Hom.mapSections r₀ Z q.sect) (hu r' hr'))

/-- The fibre over `x` is discrete: `(x, z) ≤ (x, z')` forces `z = z'`.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem sectionsGenUntl_eq_of_le (D : RanDiskData c) (Z : DAlgCat c) {R : Type u} [CommRing R]
    [Algebra k R] (x : RanPoints (A →ₐ[k] R)) (z z' : Z.sections (D.complement R x))
    (h : (⟨x, z⟩ : D.SectionsGenUntl Z R) ≤ ⟨x, z'⟩) : z = z' := by
  obtain ⟨-, r, hr, hz⟩ := h
  obtain ⟨s, -, hs⟩ := D.complement_universal R x _ _ (D.map_curveRestrict R x)
  have e : r = 𝟙 _ := (hs r hr).trans (hs (𝟙 _) (Category.comp_id _)).symm
  subst e
  exact (Subtype.ext (RingHom.id_comp _).symm).trans hz

/-- Nilpotent differences do not count: if `x` and `x'` have the same reduction, then each `(x, z)`
is isomorphic to `(x', z')` for exactly one `z'`. Fails if the sets of points with values in `R`
themselves are compared.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem sectionsGenUntl_existsUnique_iso (D : RanDiskData c) (Z : DAlgCat c) {R : Type u}
    [CommRing R] [Algebra k R] (q : D.SectionsGenUntl Z R) (x' : RanPoints (A →ₐ[k] R))
    (h : ranReduction q.pt = ranReduction x') :
    ∃! z : Z.sections (D.complement R x'), q ≤ ⟨x', z⟩ ∧ (⟨x', z⟩ : D.SectionsGenUntl Z R) ≤ q := by
  obtain ⟨z, hz, hu⟩ := sectionsGenUntl_existsUnique_lift D Z q x' (congrArg Subtype.val h).subset
  refine ⟨z, ⟨hz, ?_⟩, fun z' hz' => hu z' hz'.1⟩
  obtain ⟨w, hw, -⟩ := sectionsGenUntl_existsUnique_lift D Z (⟨x', z⟩ : D.SectionsGenUntl Z R) q.pt
    (congrArg Subtype.val h).superset
  have e : q.sect = w := sectionsGenUntl_eq_of_le D Z q.pt q.sect w (hz.trans hw)
  exact hw.trans_eq (congrArg (RanDiskData.SectionsGenUntl.mk q.pt) e.symm)

/-- There is an arrow `x → y` in `Ran^untl(R)` if each point of `x` differs from some point of `y`
by nilpotents. -/
theorem ranUntlLE_iff {R : Type u} [CommRing R] [Algebra k R] {x y : RanPoints (A →ₐ[k] R)} :
    RanUntlLE x y ↔ ∀ a ∈ x.1, ∃ b ∈ y.1, ∀ f, a f - b f ∈ nilradical R := by
  refine Set.image_subset_iff.trans (forall₂_congr fun a _ => exists_congr fun b =>
    and_congr_right fun _ => ?_)
  refine AlgHom.ext_iff.trans (forall_congr' fun f => ?_)
  exact eq_comm.trans (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _)

/-- Over a reduced ring there is an arrow `x → x'` of `Ran^untl(R)` just when `x ⊆ x'`. -/
theorem ranUntlLE_iff_subset_of_isReduced {R : Type u} [CommRing R] [_root_.IsReduced R]
    [Algebra k R] (x x' : RanPoints (A →ₐ[k] R)) : RanUntlLE x x' ↔ x.1 ⊆ x'.1 := by
  rw [ranUntlLE_iff]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h ha, fun f => by simp⟩⟩
  obtain ⟨b, hb, hab⟩ := h a ha
  have e : a = b := AlgHom.ext fun f => sub_eq_zero.1 (mem_nilradical.1 (hab f)).eq_zero
  exact e ▸ hb

/-- The order of `Sect_∇(X^gen, Z)_{Ran^untl}(R)` lies over the arrows of `Ran^untl(R)`, and base
change along `g : R → R'` lies over `Ran^untl(R) → Ran^untl(R')`: the point of `g(x, z)` is `g(x)`,
and `(x, z) ≤ (x', z')` gives arrows `x → x'` and `g(x) → g(x')`.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem sectionsGenUntlFunctor_map_pt (D : RanDiskData c) (Z : DAlgCat c)
    {R R' : CommAlgCat.{u} k} (g : R ⟶ R') (q q' : (D.sectionsGenUntlFunctor Z).obj R)
    (h : q ≤ q') :
    RanUntlLE q.pt q'.pt ∧ ((D.sectionsGenUntlFunctor Z).map g q).pt = ranMap g.hom q.pt ∧
      RanUntlLE ((D.sectionsGenUntlFunctor Z).map g q).pt
        ((D.sectionsGenUntlFunctor Z).map g q').pt :=
  ⟨h.1, rfl, ((D.sectionsGenUntlFunctor Z).map g).hom.monotone h |>.1⟩

/-- At `R = ℤ` the value of `Sect_∇(X^gen, X)_{Ran^untl}` is the poset `Ran^untl(ℤ)` of
the line: `(x, z) ≤ (x', z')` iff `x ⊆ x'` (inclusion, not reverse inclusion, not equality), since
`X` has exactly one horizontal section over each `X_ℤ − x`.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem sectionsGenUntlFunctor_self_le_iff (D : RanDiskData ddt)
    (q q' : (D.sectionsGenUntlFunctor curveSelf).obj (CommAlgCat.of ℤ ℤ)) :
    q ≤ q' ↔ q.pt.1 ⊆ q'.pt.1 := by
  refine ⟨fun h => (ranUntlLE_iff_subset_of_isReduced _ _).1 h.1, fun h => ?_⟩
  obtain ⟨z, hz, -⟩ := sectionsGenUntl_existsUnique_lift D curveSelf q q'.pt
    ((ranUntlLE_iff_subset_of_isReduced _ _).2 h)
  have e : (⟨q'.pt, z⟩ : D.SectionsGenUntl curveSelf ℤ) = q' := by
    obtain ⟨x', z'⟩ := q'
    exact congrArg _ ((eq_selfSection z).trans (eq_selfSection z').symm)
  exact e ▸ hz

/-- A point of a smooth `X` with values in `R_red` comes from one with values in `R`. -/
theorem exists_comp_mk_eq [Algebra.Smooth k A] {R : Type u} [CommRing R] [Algebra k R]
    (a : A →ₐ[k] R ⧸ nilradical R) :
    ∃ b : A →ₐ[k] R, (Ideal.Quotient.mkₐ k (nilradical R)).comp b = a := by
  obtain ⟨n, f, hf, hfg⟩ := Algebra.FinitePresentation.out (R := k) (A := A)
  obtain ⟨r, hr⟩ := (Ideal.Quotient.mk_surjective (I := nilradical R)).comp_left
    fun i => a (f (MvPolynomial.X i))
  let g : MvPolynomial (Fin n) k →ₐ[k] R := MvPolynomial.aeval r
  have hg : (Ideal.Quotient.mkₐ k (nilradical R)).comp g = a.comp f :=
    MvPolynomial.algHom_ext fun i => by
      simpa [g] using congrFun hr i
  let J : Ideal R := (RingHom.ker f.toRingHom).map g.toRingHom
  have hJ : J ≤ nilradical R := Ideal.map_le_iff_le_comap.2 fun p hp => by
    have h1 := DFunLike.congr_fun hg p
    have h2 : f p = 0 := hp
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h2, map_zero] at h1
    exact (Ideal.Quotient.eq_zero_iff_mem (I := nilradical R) (a := g p)).1 h1
  have hJn : IsNilpotent J := (Ideal.FG.isNilpotent_iff_le_nilradical (hfg.map _)).2 hJ
  let a₁ : A →ₐ[k] R ⧸ J := AlgHom.liftOfSurjective f hf ((Ideal.Quotient.mkₐ k J).comp g)
    fun p hp => (Ideal.Quotient.eq_zero_iff_mem (I := J) (a := g p)).2 (Ideal.mem_map_of_mem _ hp)
  obtain ⟨b, hb⟩ := Algebra.FormallySmooth.exists_lift J hJn a₁
  refine ⟨b, AlgHom.ext fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hf x
  have h1 : Ideal.Quotient.mk J (b (f p)) = Ideal.Quotient.mk J (g p) :=
    (DFunLike.congr_fun hb (f p)).trans (AlgHom.liftOfSurjective_apply f hf _ _ p)
  have h2 := hJ (Ideal.Quotient.eq.1 h1)
  exact (Ideal.Quotient.eq.2 h2).trans (DFunLike.congr_fun hg p)

/-- Over a smooth curve every finite set of points with values in `R_red`, that is, every point of
`Ran^untl(R)`, is the reduction of a finite set of points with values in `R`. So no object of the
source is missing.
Catalogue: rt-con-unital-versions-sections-spaces-ran-projection-ran-untl. -/
theorem exists_ranReduction_eq [Algebra.Smooth k A] {R : Type u} [CommRing R] [Algebra k R]
    (x : RanPoints (A →ₐ[k] R ⧸ nilradical R)) :
    ∃ y : RanPoints (A →ₐ[k] R), ranReduction y = x := by
  choose f hf using fun a : A →ₐ[k] R ⧸ nilradical R => exists_comp_mk_eq a
  exact ⟨⟨f '' x.1, x.2.1.image f, x.2.2.image f⟩, Subtype.ext ((Set.image_image _ _ _).trans
    ((Set.image_congr fun a _ => hf a).trans (Set.image_id x.1)))⟩

/-- The points `0` and `ε` of the line over `ℚ[ε]` differ by a nilpotent: each lies below the other
in `Ran^untl(ℚ[ε])`. Fails if points are compared with their values in `R` itself. -/
theorem ranUntlLE_zero_eps :
    RanUntlLE (RanPoints.singleton (Polynomial.aeval (R := ℚ) (0 : DualNumber ℚ)))
        (RanPoints.singleton (Polynomial.aeval DualNumber.eps)) ∧
      RanUntlLE (RanPoints.singleton (Polynomial.aeval DualNumber.eps))
        (RanPoints.singleton (Polynomial.aeval (R := ℚ) (0 : DualNumber ℚ))) := by
  have h : (Ideal.Quotient.mkₐ ℚ (nilradical (DualNumber ℚ))).comp
      (Polynomial.aeval (0 : DualNumber ℚ)) =
        (Ideal.Quotient.mkₐ ℚ (nilradical (DualNumber ℚ))).comp (Polynomial.aeval DualNumber.eps) :=
    Polynomial.algHom_ext (Ideal.Quotient.eq.2 (by
      change Polynomial.aeval (0 : DualNumber ℚ) Polynomial.X -
        Polynomial.aeval (DualNumber.eps : DualNumber ℚ) Polynomial.X ∈ _
      rw [Polynomial.aeval_X, Polynomial.aeval_X, zero_sub, neg_mem_iff]
      exact mem_nilradical.2 ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩))
  constructor
  · rintro _ ⟨_, rfl, rfl⟩
    exact ⟨_, rfl, h.symm⟩
  · rintro _ ⟨_, rfl, rfl⟩
    exact ⟨_, rfl, h⟩

end Horizontal

end AlgebraicGeometry.UnitalRanStructureSanity
