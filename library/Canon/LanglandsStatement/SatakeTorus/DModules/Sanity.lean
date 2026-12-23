import Canon.LanglandsSatake.Torus.Convolution.Sanity
import Canon.LanglandsStatement.SatakeTorus.DModules
import Canon.Lemmas.StatementNotions.SatakeTorus.ConstantCrystal
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionIdentity
import Canon.Lemmas.StatementNotions.SatakeTorus.StalksConvolution
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests for the Satake category on the affine Grassmannian of a torus

* For every affine group scheme a point has one translate by a loop, `[g u, y] = [g, u y]` in the
  convolution Grassmannian, and a constant crystal is equivariant; the arcs do not act by doubling
  (`existsUnique_isTranslate`, `isTwistedClass_mul_arc`, `constantEquivariance`,
  `not_equivariance_double`).
* The `O`-module that underlies an equivariant D-module is equivariant: the arcs over each algebra
  act on its values at the points over that algebra (`exists_action_underlying`).
* For the group `μ₂`, which is not connected, the constant crystal of rank one has two equivariant
  structures, and they give different twisted external products (`exists_equivariance_ne`,
  `exists_twistedProduct_ne`).
* The arcs of a torus act by the identity, so a crystal has one equivariant structure and every map
  of crystals respects it; an object is determined by the dimensions of its fibres
  (`exists_crystal_eq_iff`, `equivariance_unique`, `exists_lift_map`, `nonempty_iso_iff`).
* The delta module at each rational point exists, its value is the field there and zero at the
  other points (`deltaModule`, `finrank_fibre_delta`, `subsingleton_fibre_delta`).
* A constant crystal does not have finite support, and one of infinite rank is not holonomic, so
  they underlie no object (`not_isFiniteHolonomic_constant`, `not_isFiniteHolonomic_infiniteRank`,
  `not_exists_crystal_eq_constant`).
* An equivalence with the category of stalks respects the fibres; a functor with vanishing stalks
  does not, and one that does has the stalks of delta where they belong and is that equivalence
  up to isomorphism (`exists_fibrewise_equivalence`, `not_isFibrewise_vanishing`,
  `nontrivial_stalk_delta`, `isFibrewise_iff`).
* The twisted external product of constant crystals is constant; for a torus it exists and is unique
  up to one isomorphism, and for the deltas at `a` and `b` it is a line at the point over `a` with
  image `a + b` (`constantTwistedProduct`, `existsUnique_twistedProduct_iso`,
  `finrank_twistedProduct_delta`).
* Every two objects have a convolution product, unique up to isomorphism; that of the deltas at `a`
  and `b` is the delta at `a + b` and no other (`exists_convolutionProduct`,
  `nonempty_convolutionProduct_iff`, `nonempty_convolutionProduct_delta_iff`).
* Convolution is a monoidal structure with unit the delta at `0`, its fibre at `y` is the sum of the
  `A a ⊗ B (y - a)`, and any two choices of it agree (`nonempty_convolutionStructure`,
  `nonempty_unit_iso_delta`, `nonempty_tensor_delta_iso`, `nonempty_fibre_tensorObj_iso`,
  `exists_convolutionStructure_unique`, `nonempty_identity_monoidal`).
* The products of objects and of maps do not fix the associativity constraint, and the products of
  objects with this constraint do not fix those of maps (`exists_wrong_associator`,
  `exists_wrong_maps`).
* An equivalence by the values at the rational points respects convolution, for every choice of the
  products; one that moves the points by a translation does not (`exists_isConvolution`,
  `isConvolution_iff`, `not_isConvolution_translate`, `exists_not_isConvolution`).
* One that moves the points by a permutation only does if the permutation is additive, so it is not
  enough that the unit goes to the unit (`map_add_of_isConvolution`,
  `exists_unit_not_isConvolution`).
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory Limits AlgebraicGeometry LanglandsStatement
  HopfAlgebra
open scoped Classical TensorProduct

namespace StatementNotions.SatakeTorus.DModulesSanity

/-! ### Every affine group scheme -/

section General

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}

/-- **A point has exactly one translate by a loop.** -/
theorem existsUnique_isTranslate (g : LoopGroup k H R) (y : (loopQuotient k H).obj R) :
    ∃! z, IsTranslate g y z :=
  ⟨loopSMul g y, isTranslate_iff.2 rfl, fun _ h => isTranslate_iff.1 h⟩

/-- The translate of the class of `l` by `g` is the class of `g l`. -/
theorem isTranslate_point (g l : LoopGroup k H R) :
    IsTranslate g (loopQuotientPoint k H R l) (loopQuotientPoint k H R (g * l)) :=
  isTranslate_iff.2 (loopSMul_point g l).symm

/-- The class of the loops `g` and `l` is that of the loop `g` and the class of `l`. -/
theorem isTwistedClass_point (g l : LoopGroup k H R) :
    IsTwistedClass g (loopQuotientPoint k H R g) (loopQuotientPoint k H R l)
      (loopQuotientPoint k H R (g * l)) (twistedSquarePoint k H R g l) :=
  ⟨rfl, isTranslate_point g l, twistedFst_point k H R g l, convolutionMul_point k H R g l⟩

/-- **A loop and a point have exactly one class in the convolution Grassmannian.** -/
theorem existsUnique_isTwistedClass (g : LoopGroup k H R) (y : (loopQuotient k H).obj R) :
    ∃! p, IsTwistedClass g (loopQuotientPoint k H R g) y (loopSMul g y) p := by
  obtain ⟨p, hp⟩ := (bijective_twistedFst_convolutionMul (k := k) (H := H) R).2
    (loopQuotientPoint k H R g, loopSMul g y)
  exact ⟨p, ⟨rfl, isTranslate_iff.2 rfl, Prod.ext_iff.1 hp⟩, fun q hq =>
    twistedSquare_ext (hq.2.2.1.trans (Prod.ext_iff.1 hp).1.symm)
      (hq.2.2.2.trans (Prod.ext_iff.1 hp).2.symm)⟩

/-- **The classes `[g u, y]` and `[g, u y]` are equal** for an arc `u`. -/
theorem isTwistedClass_mul_arc {g : LoopGroup k H R} {u : ArcGroup k H R}
    {x y y' z : (loopQuotient k H).obj R} {p : (twistedSquare k H).obj R}
    (hu : IsTranslate (ArcGroup.toLoopGroup k H R u) y y') (h : IsTwistedClass g x y' z p) :
    IsTwistedClass (g * ArcGroup.toLoopGroup k H R u) x y z p := by
  refine ⟨?_, isTranslate_iff.2 ?_, h.2.2⟩
  · exact (congrArg cosetPoint (QuotientGroup.mk_mul_of_mem g ⟨u, rfl⟩)).trans h.1
  · rw [isTranslate_iff.1 h.2.1, isTranslate_iff.1 hu, loopSMul_mul]

variable (k H) in
/-- **The constant crystal is equivariant**, for every affine group scheme. -/
def constantEquivariance (ι : Type u) : Equivariance (constantCrystal (loopQuotient k H) ι) where
  act {R _ _ _} _ := LinearEquiv.refl R (ι →₀ R)
  natural _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl

/-- **The arcs do not act by doubling.** -/
theorem not_equivariance_double [Nontrivial k] :
    ¬ ∃ E : Equivariance (constantCrystal (loopQuotient k H) PUnit.{u + 1}),
      ∀ {R : CommAlgCat.{u} k} {g : ArcGroup k H (Red R)} {y z : (loopQuotient k H).obj (Red R)}
        (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) y z)
        (v : (constantCrystal (loopQuotient k H) PUnit).value R y),
        E.act h v = (2 : R) • v := by
  rintro ⟨E, hE⟩
  let y : (loopQuotient k H).obj (Red (CommAlgCat.of k k)) := loopQuotientPoint k H _ 1
  let v : PUnit.{u + 1} →₀ k := Finsupp.single PUnit.unit 1
  have h : IsTranslate (ArcGroup.toLoopGroup k H _ 1) y y :=
    isTranslate_iff.2 (by rw [map_one, loopSMul_one])
  have e : v = (2 : k) • v := (E.act_one h v).symm.trans (hE h v)
  have e' : (1 : k) = 2 := by simpa [v] using congrArg (fun v => v PUnit.unit) e
  exact one_ne_zero (α := k) (by linear_combination -e')

/-- The structure along an arc that is equal to the unit is the identity. -/
theorem act_of_eq_one {A : Crystal (loopQuotient k H)} (E : Equivariance A)
    {g : ArcGroup k H (Red R)} (hg : g = 1) {y : (loopQuotient k H).obj (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) y y) (v : A.value R y) : E.act h v = v := by
  subst hg
  exact E.act_one h v

/-- The structure along an arc that is equal to a product is the composite. -/
theorem act_of_eq_mul {A : Crystal (loopQuotient k H)} (E : Equivariance A)
    {g g' g'' : ArcGroup k H (Red R)} (hg : g'' = g * g')
    {y z w : (loopQuotient k H).obj (Red R)}
    (h' : IsTranslate (ArcGroup.toLoopGroup k H _ g') y z)
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) z w)
    (h'' : IsTranslate (ArcGroup.toLoopGroup k H _ g'') y w) (v : A.value R y) :
    E.act h'' v = E.act h (E.act h' v) := by
  subst hg
  exact E.act_mul h' h h'' v

/-- An equivariant structure twisted by a character of the arcs. -/
def twist {A : Crystal (loopQuotient k H)} (E : Equivariance A)
    (χ : ∀ R : CommAlgCat.{u} k, ArcGroup k H (Red R) →* Rˣ)
    (hχ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : ArcGroup k H (Red R)),
      χ S ((arcGroupFunctor k H).map (redMap f) g) = Units.map (f.hom : R →* S) (χ R g)) :
    Equivariance A where
  act {R g _ _} h := E.act h ≪≫ₗ LinearEquiv.smulOfUnit (χ R g)
  natural {R S} f {g g'} _ _ _ _ h h' hg hy hz v := by
    subst hg
    refine (congrArg _ (E.natural f h h' rfl hy hz v)).trans ?_
    refine (congrArg (fun c : Sˣ => (c : S) • A.transition f hz (E.act h v)) (hχ f g)).trans ?_
    exact ((A.transition f hz).map_smulₛₗ (χ R g : R) (E.act h v)).symm
  act_one {R _} h v :=
    (congrArg (fun c : Rˣ => (c : R) • E.act h v) (map_one (χ R))).trans
      ((one_smul R _).trans (E.act_one h v))
  act_mul {R g g' _ _ _} h' h hh' v := by
    refine (congrArg (fun c : Rˣ => (c : R) • E.act hh' v) (map_mul (χ R) g g')).trans ?_
    refine (congrArg _ (E.act_mul h' h hh' v)).trans
      ((mul_smul (χ R g : R) (χ R g' : R) _).trans ?_)
    exact congrArg (fun w => (χ R g : R) • w) ((E.act h).map_smul (χ R g' : R) (E.act h' v)).symm

/-- An equivariant structure moves an element along an arc and back. -/
theorem act_inv_act {A : Crystal (loopQuotient k H)} (E : Equivariance A)
    {g : ArcGroup k H (Red R)} {y z : (loopQuotient k H).obj (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k H _ g) y z)
    (h' : IsTranslate (ArcGroup.toLoopGroup k H _ g⁻¹) z y) (v : A.value R y) :
    E.act h' (E.act h v) = v := by
  have hh : IsTranslate (ArcGroup.toLoopGroup k H _ (g⁻¹ * g)) y y :=
    isTranslate_iff.2 (by rw [inv_mul_cancel, map_one, loopSMul_one])
  exact (E.act_mul h h' hh v).symm.trans (act_of_eq_one E (inv_mul_cancel g) hh v)

section Underlying

variable {S : CommAlgCat.{u} k}

/-- The point over the reduction. -/
abbrev reducePoint (y : (loopQuotient k H).obj R) : (loopQuotient k H).obj (Red R) :=
  (loopQuotient k H).map ((CommAlgCat.toReduction k).app R) y

/-- The arc over the reduction. -/
abbrev reduceArc (g : ArcGroup k H R) : ArcGroup k H (Red R) :=
  (arcGroupFunctor k H).map ((CommAlgCat.toReduction k).app R) g

/-- Reduction of points commutes with maps of algebras. -/
theorem map_reducePoint (f : R ⟶ S) (y : (loopQuotient k H).obj R) :
    (loopQuotient k H).map (redMap f) (reducePoint y) =
      reducePoint ((loopQuotient k H).map f y) :=
  ((Functor.map_comp_apply (loopQuotient k H) _ _ y).symm.trans
    (congrArg (fun h => (loopQuotient k H).map h y)
      ((CommAlgCat.toReduction k).naturality f).symm)).trans
    (Functor.map_comp_apply (loopQuotient k H) _ _ y)

/-- Reduction commutes with maps of algebras, for the points of a presheaf of groups. -/
theorem map_redMap (F : CommAlgCat.{u} k ⥤ GrpCat.{u}) (f : R ⟶ S) (g : F.obj R) :
    F.map (redMap f) (F.map ((CommAlgCat.toReduction k).app R) g) =
      F.map ((CommAlgCat.toReduction k).app S) (F.map f g) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp]
  exact congrArg (fun h => F.map h g) ((CommAlgCat.toReduction k).naturality f).symm

/-- The reduction of a translate is the translate by the reduction. -/
theorem isTranslate_reducePoint {g : ArcGroup k H R} {y z : (loopQuotient k H).obj R}
    (h : IsTranslate (ArcGroup.toLoopGroup k H R g) y z) :
    IsTranslate (ArcGroup.toLoopGroup k H (Red R) (reduceArc g)) (reducePoint y)
      (reducePoint z) := by
  have e := ConcreteCategory.congr_hom
    ((arcGroupToLoopGroup k H).naturality ((CommAlgCat.toReduction k).app R)) g
  exact e ▸ h.map ((CommAlgCat.toReduction k).app R)

/-- **The `O`-module that underlies an equivariant D-module is equivariant**: the arcs over each
algebra act on its values at the points over that algebra, compatibly with maps of algebras. -/
theorem exists_action_underlying {A : Crystal (loopQuotient k H)} (E : Equivariance A) :
    ∃ act : ∀ {R : CommAlgCat.{u} k} {g : ArcGroup k H R} {y z : (loopQuotient k H).obj R},
        IsTranslate (ArcGroup.toLoopGroup k H R g) y z →
          (A.value R (reducePoint y) ≃ₗ[R] A.value R (reducePoint z)),
      (∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {g : ArcGroup k H R}
        {y z : (loopQuotient k H).obj R} (h : IsTranslate (ArcGroup.toLoopGroup k H R g) y z)
        (h' : IsTranslate (ArcGroup.toLoopGroup k H S ((arcGroupFunctor k H).map f g))
          ((loopQuotient k H).map f y) ((loopQuotient k H).map f z))
        (v : A.value R (reducePoint y)),
        act h' (A.transition f (map_reducePoint f y) v) =
          A.transition f (map_reducePoint f z) (act h v)) ∧
      (∀ {R : CommAlgCat.{u} k} {y : (loopQuotient k H).obj R}
        (h : IsTranslate (ArcGroup.toLoopGroup k H R 1) y y) (v : A.value R (reducePoint y)),
        act h v = v) ∧
      ∀ {R : CommAlgCat.{u} k} {g g' : ArcGroup k H R} {x y z : (loopQuotient k H).obj R}
        (h' : IsTranslate (ArcGroup.toLoopGroup k H R g') x y)
        (h : IsTranslate (ArcGroup.toLoopGroup k H R g) y z)
        (hh' : IsTranslate (ArcGroup.toLoopGroup k H R (g * g')) x z)
        (v : A.value R (reducePoint x)), act hh' v = act h (act h' v) :=
  ⟨fun h => E.act (isTranslate_reducePoint h),
    fun f _ _ _ h h' v => E.natural f (isTranslate_reducePoint h) (isTranslate_reducePoint h')
      (map_redMap (arcGroupFunctor k H) f _) _ _ v,
    fun h v => act_of_eq_one E (map_one _) (isTranslate_reducePoint h) v,
    fun h' h hh' v => act_of_eq_mul E (map_mul _ _ _) (isTranslate_reducePoint h')
      (isTranslate_reducePoint h) (isTranslate_reducePoint hh') v⟩

/-- The isomorphisms `act` of the values of `A` at the points over each algebra, along the arcs over
that algebra, are an action that commutes with the maps of algebras. -/
def IsArcAction (A : Crystal (loopQuotient k H))
    (act : ∀ (R : CommAlgCat.{u} k) (g : ArcGroup k H R) (y z : (loopQuotient k H).obj R),
      IsTranslate (ArcGroup.toLoopGroup k H R g) y z →
        (A.value R (reducePoint y) ≃ₗ[R] A.value R (reducePoint z))) : Prop :=
  (∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {g : ArcGroup k H R}
    {y z : (loopQuotient k H).obj R} (h : IsTranslate (ArcGroup.toLoopGroup k H R g) y z)
    (h' : IsTranslate (ArcGroup.toLoopGroup k H S ((arcGroupFunctor k H).map f g))
      ((loopQuotient k H).map f y) ((loopQuotient k H).map f z))
    (v : A.value R (reducePoint y)),
    act _ _ _ _ h' (A.transition f (map_reducePoint f y) v) =
      A.transition f (map_reducePoint f z) (act _ _ _ _ h v)) ∧
  (∀ {R : CommAlgCat.{u} k} {y : (loopQuotient k H).obj R}
    (h : IsTranslate (ArcGroup.toLoopGroup k H R 1) y y) (v : A.value R (reducePoint y)),
    act _ _ _ _ h v = v) ∧
  ∀ {R : CommAlgCat.{u} k} {g g' : ArcGroup k H R} {x y z : (loopQuotient k H).obj R}
    (h' : IsTranslate (ArcGroup.toLoopGroup k H R g') x y)
    (h : IsTranslate (ArcGroup.toLoopGroup k H R g) y z)
    (hh' : IsTranslate (ArcGroup.toLoopGroup k H R (g * g')) x z)
    (v : A.value R (reducePoint x)), act _ _ _ _ hh' v = act _ _ _ _ h (act _ _ _ _ h' v)

/-- The arcs act on the values of an equivariant D-module at the points over each algebra. -/
theorem exists_isArcAction {A : Crystal (loopQuotient k H)} (E : Equivariance A) :
    ∃ act, IsArcAction A act :=
  let ⟨act, h⟩ := exists_action_underlying E
  ⟨fun _ _ _ _ h' => act h', h⟩

end Underlying

/-- **The value at the class of two loops.**  The class of `g` and `l` lies over that of `g` and is
carried to that of `g l`, and the value there is the tensor product of those of `A` at the class of
`g` and of `B` at that of `l`. -/
theorem exists_isTwistedClass_point (g l : LoopGroup k H (Red R)) :
    ∃ h : IsTwistedClass g (loopQuotientPoint k H _ g) (loopQuotientPoint k H _ l)
        (loopQuotientPoint k H _ (g * l)) (twistedSquarePoint k H _ g l),
      ∀ {A B : Crystal (loopQuotient k H)} {θ : Equivariance B} (T : TwistedProduct A θ),
        Function.Bijective (T.iso h) :=
  ⟨isTwistedClass_point g l, fun T => (T.iso _).bijective⟩

variable (k H) in
/-- **The twisted external product of constant crystals is constant**, for every affine group
scheme. -/
def constantTwistedProduct (ι κ : Type u) :
    TwistedProduct (constantCrystal (loopQuotient k H) ι) (constantEquivariance k H κ) where
  crystal := constantCrystal (twistedSquare k H) (ι × κ)
  iso {R _ _ _ _ _} _ := finsuppTensorFinsupp' R ι κ
  natural {R S} f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b := Finsupp.ext fun i =>
    ((finsuppTensorFinsupp'_apply_apply S ι κ (coefficientMap ι f.hom.toRingHom a)
        (coefficientMap κ f.hom.toRingHom b) i.1 i.2).trans
      (map_mul f.hom _ _).symm).trans
        (congrArg f.hom (finsuppTensorFinsupp'_apply_apply R ι κ a b i.1 i.2).symm)
  balanced _ _ _ _ _ := rfl

end General

/-! ### A group that is not connected -/

section Signs

/-- A square root of one gives an idempotent if two is invertible. -/
theorem isIdempotentElem_of_sq {R : Type*} [CommRing R] {t a : R} (ht : 2 * t = 1)
    (ha : a ^ 2 = 1) : IsIdempotentElem (t * (1 + a)) := by
  rw [IsIdempotentElem]
  linear_combination t * (1 + a) * ht + t ^ 2 * ha

/-- If two is invertible, square roots of one lift uniquely along nilpotents. -/
theorem bijective_reduce_signs {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    Function.Bijective (restrictRootsOfUnity (Ideal.Quotient.mk (nilradical R)) 2) := by
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (nilradical R)), IsNilpotent x := fun x hx =>
    mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  obtain ⟨t, ht⟩ := h2.exists_right_inv
  have sq : ∀ {S : Type _} [CommRing S] (a : rootsOfUnity 2 S), ((a : Sˣ) : S) ^ 2 = 1 :=
    fun a => (Units.val_pow_eq_pow_val _ _).symm.trans
      (congrArg Units.val ((mem_rootsOfUnity 2 _).1 a.2))
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · have hab' : Ideal.Quotient.mk (nilradical R) ((a : Rˣ) : R) =
        Ideal.Quotient.mk (nilradical R) ((b : Rˣ) : R) :=
      congrArg Units.val (congrArg Subtype.val hab)
    have e := eq_of_isNilpotent_sub_of_isIdempotentElem (isIdempotentElem_of_sq ht (sq a))
      (isIdempotentElem_of_sq ht (sq b)) (hker _ (by
        rw [RingHom.mem_ker, map_sub, map_mul, map_mul, map_add, map_add, hab', sub_self]))
    exact Subtype.ext (Units.ext (by linear_combination 2 * e - ((a : Rˣ) - (b : Rˣ) : R) * ht))
  · have ht' : 2 * Ideal.Quotient.mk (nilradical R) t = 1 := by
      rw [← map_ofNat (Ideal.Quotient.mk (nilradical R)) 2, ← map_mul, ht, map_one]
    obtain ⟨e, he, hc⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
      (Ideal.Quotient.mk (nilradical R)) hker _ (Ideal.Quotient.mk_surjective _)
      (isIdempotentElem_of_sq ht' (sq c))
    have hs : (2 * e - 1) * (2 * e - 1) = 1 := by
      rw [IsIdempotentElem] at he
      linear_combination 4 * he
    refine ⟨⟨⟨2 * e - 1, 2 * e - 1, hs, hs⟩, (mem_rootsOfUnity 2 _).2 (Units.ext ?_)⟩,
      Subtype.ext (Units.ext ?_)⟩
    · change (2 * e - 1) ^ 2 = 1
      rw [pow_two, hs]
    · change Ideal.Quotient.mk (nilradical R) (2 * e - 1) = _
      rw [map_sub, map_mul, hc, map_one, map_ofNat]
      linear_combination (1 + ((c : (R ⧸ nilradical R)ˣ) : R ⧸ nilradical R)) * ht'

variable {k : Type} [Field k]

/-- The sign of an arc of `μ₂`: its constant term at the generator of the characters. -/
def arcSign (R : CommAlgCat.{0} k) :
    ArcGroup k (AddMonoidAlgebra k (ZMod 2)) R →* rootsOfUnity 2 R :=
  (restrictRootsOfUnity (PowerSeries.constantCoeff (R := R)) 2).comp
    { toFun g := ⟨charactersEval k (ZMod 2) (PowerSeries R) g (.ofAdd 1),
        (mem_rootsOfUnity 2 _).2 ((map_pow _ _ 2).symm.trans (map_one _))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' g g' := Subtype.ext (by simp) }

/-- The sign commutes with maps of algebras. -/
theorem arcSign_map {R S : CommAlgCat.{0} k} (f : R ⟶ S)
    (g : ArcGroup k (AddMonoidAlgebra k (ZMod 2)) R) :
    arcSign S ((arcGroupFunctor k _).map f g) =
      restrictRootsOfUnity f.hom.toRingHom 2 (arcSign R g) := by
  refine Subtype.ext (Units.ext ?_)
  change PowerSeries.constantCoeff (PowerSeries.mapAlgHom f.hom
      (charactersEval k (ZMod 2) (PowerSeries R) g (.ofAdd 1) : PowerSeries R)) =
    f.hom (PowerSeries.constantCoeff
      (charactersEval k (ZMod 2) (PowerSeries R) g (.ofAdd 1) : PowerSeries R))
  rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

variable [NeZero (2 : k)]

/-- Square roots of one in an algebra are those in its reduced quotient. -/
def signsEquiv (R : CommAlgCat.{0} k) : rootsOfUnity 2 R ≃* rootsOfUnity 2 (Red R) :=
  MulEquiv.ofBijective _ (bijective_reduce_signs (R := R) (by
    have := (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k R)
    rwa [map_ofNat] at this))

/-- The square roots of one that lift the signs of arcs over the reduced quotient. -/
def liftedSign (R : CommAlgCat.{0} k) :
    ArcGroup k (AddMonoidAlgebra k (ZMod 2)) (Red R) →* rootsOfUnity 2 R :=
  (signsEquiv R).symm.toMonoidHom.comp (arcSign (Red R))

/-- Lifts of square roots of one commute with maps of algebras. -/
theorem signsEquiv_symm_map {R S : CommAlgCat.{0} k} (f : R ⟶ S) (c : rootsOfUnity 2 (Red R)) :
    (signsEquiv S).symm (restrictRootsOfUnity (redMap f).hom.toRingHom 2 c) =
      restrictRootsOfUnity f.hom.toRingHom 2 ((signsEquiv R).symm c) := by
  obtain ⟨c, rfl⟩ := (signsEquiv R).surjective c
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_eq]
  rfl

/-- The lifted signs commute with maps of algebras. -/
theorem liftedSign_map {R S : CommAlgCat.{0} k} (f : R ⟶ S)
    (g : ArcGroup k (AddMonoidAlgebra k (ZMod 2)) (Red R)) :
    liftedSign S ((arcGroupFunctor k _).map (redMap f) g) =
      restrictRootsOfUnity f.hom.toRingHom 2 (liftedSign R g) :=
  (congrArg (signsEquiv S).symm (arcSign_map (redMap f) g)).trans (signsEquiv_symm_map f _)

variable (k) in
/-- The equivariant structure on the constant crystal of rank one by the sign character of `μ₂`. -/
def signEquivariance :
    Equivariance (constantCrystal (loopQuotient k (AddMonoidAlgebra k (ZMod 2))) PUnit) :=
  twist (constantEquivariance k _ PUnit) (fun R => (rootsOfUnity 2 R).subtype.comp (liftedSign R))
    fun f g => congrArg Subtype.val (liftedSign_map f g)

variable (k) in
/-- An arc of `μ₂` with the sign `-1`. -/
theorem exists_liftedSign_eq_neg :
    ∃ u, ((liftedSign (CommAlgCat.of k k) u : kˣ) : k) = -1 := by
  let S := PowerSeries (Red (CommAlgCat.of k k))
  let f : { f : ℤ →+ Additive Sˣ // f (2 : ℕ) = 0 } :=
    ⟨zmultiplesHom (Additive Sˣ) (.ofMul (-1)), by
      change ((-1 : Sˣ) ^ (2 : ℤ)) = 1
      rw [zpow_two, neg_mul_neg, one_mul]⟩
  obtain ⟨u, hu⟩ := (charactersEval_bijective (R := S) k (ZMod 2)).2
    (AddMonoidHom.toMultiplicativeLeft (ZMod.lift 2 f))
  have h : liftedSign (CommAlgCat.of k k) u = ⟨-1, (mem_rootsOfUnity 2 _).2 (by simp)⟩ := by
    refine (signsEquiv _).injective (((signsEquiv _).apply_symm_apply _).trans
      (Subtype.ext (Units.ext ?_)))
    have e : charactersEval k (ZMod 2) S u (.ofAdd 1) = -1 := by
      rw [hu]
      exact congrArg Additive.toMul ((ZMod.lift_coe 2 f 1).trans (one_zsmul (Additive.ofMul (-1))))
    refine (congrArg (fun c : Sˣ => PowerSeries.constantCoeff (c : S)) e).trans ?_
    change PowerSeries.constantCoeff (-1 : S) = Ideal.Quotient.mk (nilradical k) (-1)
    rw [map_neg, map_one, map_neg, map_one]
    rfl
  exact ⟨u, congrArg (fun c : rootsOfUnity 2 k => ((c : kˣ) : k)) h⟩

/-- The generator of the constant crystal of rank one at a point over `k`. -/
abbrev generator (k : Type) [Field k] : PUnit →₀ k := Finsupp.single PUnit.unit 1

/-- **Equivariance is a structure for a group that is not connected**: on the constant crystal of
rank one there are two for the group `μ₂`. -/
theorem exists_equivariance_ne :
    ∃ (E E' : Equivariance (constantCrystal (loopQuotient k (AddMonoidAlgebra k (ZMod 2))) PUnit))
      (u : ArcGroup k (AddMonoidAlgebra k (ZMod 2)) (Red (CommAlgCat.of k k)))
      (y : (loopQuotient k (AddMonoidAlgebra k (ZMod 2))).obj (Red (CommAlgCat.of k k)))
      (h : IsTranslate (ArcGroup.toLoopGroup k _ _ u) y y),
      E.act h (generator k) ≠ E'.act h (generator k) := by
  obtain ⟨u, hu⟩ := exists_liftedSign_eq_neg k
  refine ⟨constantEquivariance k _ PUnit, signEquivariance k, u, loopQuotientPoint k _ _ 1,
    isTranslate_arc_iff.2 rfl, fun e => ?_⟩
  have e' : generator k = ((liftedSign (CommAlgCat.of k k) u : kˣ) : k) • generator k := e
  rw [hu] at e'
  have e'' : (1 : k) = -1 := by simpa using congrArg (fun v : PUnit →₀ k => v PUnit.unit) e'
  exact two_ne_zero (α := k) (by linear_combination e'')

/-- **The twisted external product depends on the equivariant structure**: with the two structures
for `μ₂` on the constant crystal of rank one, no map carries the one identification with the
external product on `LG × Gr` to the other. -/
theorem exists_twistedProduct_ne :
    ∃ (A : Crystal (loopQuotient k (AddMonoidAlgebra k (ZMod 2)))) (E E' : Equivariance A)
      (T : TwistedProduct A E), ∀ (T' : TwistedProduct A E') (φ : T.crystal ⟶ T'.crystal),
        ¬ ∀ {R : CommAlgCat.{0} k} {g : LoopGroup k (AddMonoidAlgebra k (ZMod 2)) (Red R)}
          {x y z : (loopQuotient k (AddMonoidAlgebra k (ZMod 2))).obj (Red R)}
          {p : (twistedSquare k (AddMonoidAlgebra k (ZMod 2))).obj (Red R)}
          (h : IsTwistedClass g x y z p) (a : A.value R x) (b : A.value R y),
          Crystal.valueMap φ R p (T.iso h (a ⊗ₜ b)) = T'.iso h (a ⊗ₜ b) := by
  refine ⟨_, constantEquivariance k _ PUnit, signEquivariance k, constantTwistedProduct k _ _ _,
    fun T' φ hφ => ?_⟩
  obtain ⟨u, hu⟩ := exists_liftedSign_eq_neg k
  obtain ⟨p, h, -⟩ := existsUnique_isTwistedClass
    (1 : LoopGroup k (AddMonoidAlgebra k (ZMod 2)) (Red (CommAlgCat.of k k)))
    (loopQuotientPoint k _ _ 1)
  have hy : IsTranslate (ArcGroup.toLoopGroup k _ _ u) (loopQuotientPoint k _ _ 1)
      (loopQuotientPoint k (AddMonoidAlgebra k (ZMod 2)) (Red (CommAlgCat.of k k)) 1) :=
    isTranslate_arc_iff.2 rfl
  have h' := isTwistedClass_mul_arc hy h
  have e : T'.iso h (generator k ⊗ₜ (signEquivariance k).act hy (generator k)) =
      T'.iso h (generator k ⊗ₜ generator k) :=
    (T'.balanced hy h h' (generator k) (generator k)).trans
      ((hφ h' (generator k) (generator k)).symm.trans (hφ h (generator k) (generator k)))
  have e' : (generator k ⊗ₜ (((liftedSign (CommAlgCat.of k k) u : kˣ) : k) • generator k) :
      (PUnit →₀ k) ⊗[k] (PUnit →₀ k)) = generator k ⊗ₜ generator k := (T'.iso h).injective e
  rw [hu] at e'
  have e'' : (-1 : k) = 1 := by
    simpa using congrArg (fun t => finsuppTensorFinsupp' k PUnit PUnit t (.unit, .unit)) e'
  exact two_ne_zero (α := k) (by linear_combination -e'')

end Signs

/-! ### Crystals on the affine Grassmannian of a torus -/

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The point of the fibre functor is the constant coset. -/
theorem fibre_point (y : TorusGrassmannianPoints k M) :
    (loopCosetFunctor k (AddMonoidAlgebra k M)).map
        ((CommAlgCat.toReduction k).app (CommAlgCat.of k k))
        (Additive.toMul (α := AffineGrassmannian k (AddMonoidAlgebra k M) k) y) =
      constCoset (CommAlgCat.of k k) y := by
  have h : (CommAlgCat.toReduction k).app (CommAlgCat.of k k) =
      CommAlgCat.ofHom (Algebra.ofId k (Red (CommAlgCat.of k k))) :=
    CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)
  rw [h]
  rfl

/-- A rational point outside the set of support carries the value zero. -/
theorem subsingleton_of_notMem {A : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    {S : Set (DRPoint k M (CommAlgCat.of k k))}
    (hS : ∀ R : CommAlgCat.{u} k, Algebra.FiniteType k R → ∀ y,
      (∀ L : CommAlgCat.{u} k, IsField L → Module.Finite k L → ∀ (f : R ⟶ L), ∀ s ∈ S,
          pullPoint f y ≠ pullPoint (CommAlgCat.ofHom (Algebra.ofId k L)) s) →
        Subsingleton (A.value R y))
    {y : TorusGrassmannianPoints k M} (hy : constPoint (CommAlgCat.of k k) y ∉ S) :
    Subsingleton (rationalValue A y) :=
  hS _ inferInstance _ fun L hL _ f s hs h => hy <| by
    obtain ⟨a, rfl⟩ := exists_eq_constPoint s
    have : Nontrivial L := hL.nontrivial
    rw [pullPoint_constPoint f y, pullPoint_constPoint _ a] at h
    rwa [constPoint_injective h]

/-- **The constant crystal of rank one is not in the category**: its support is all of the
infinitely many points. -/
theorem not_isFiniteHolonomic_constant (k : Type) [Field k] :
    ¬ IsFiniteHolonomic k (AddMonoidAlgebra k ℤ)
        (constantCrystal (loopQuotient k (AddMonoidAlgebra k ℤ)) PUnit.{1}) := by
  rintro ⟨-, S, hS, h⟩
  have hinj : Function.Injective fun n : ℤ =>
      constPoint (CommAlgCat.of k k)
        (cocharacterEquiv k ℤ (zmultiplesHom ℤ n) : TorusGrassmannianPoints k ℤ) :=
    fun a b e => by
      have e' := (cocharacterEquiv k ℤ).injective (constPoint_injective e)
      simpa using congrArg (fun l : ℤ →+ ℤ => l 1) e'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, constPoint (CommAlgCat.of k k)
      (cocharacterEquiv k ℤ (zmultiplesHom ℤ n) : TorusGrassmannianPoints k ℤ) ∉ S := by
    by_contra hc
    exact Set.infinite_univ ((hS.preimage hinj.injOn).subset fun n _ =>
      not_not.1 fun hn => hc ⟨n, hn⟩)
  have : Subsingleton (PUnit.{1} →₀ k) := subsingleton_of_notMem h hn
  exact one_ne_zero (α := k) (by
    simpa using congrArg (fun v => v PUnit.unit)
      (Subsingleton.elim (Finsupp.single PUnit.unit (1 : k)) 0))

/-- **A crystal of infinite rank is not in the category**, even on the point. -/
theorem not_isFiniteHolonomic_infiniteRank (k : Type) [Field k] :
    ¬ IsFiniteHolonomic k (AddMonoidAlgebra k PUnit.{1})
        (constantCrystal (loopQuotient k (AddMonoidAlgebra k PUnit.{1})) ℕ) := by
  rintro ⟨h, -⟩
  have : Module.Finite k (ℕ →₀ k) := h (constPoint (CommAlgCat.of k k) 0)
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

/-- **An equivariant structure is unique.** -/
theorem equivariance_unique [CharZero k] {A : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    (E E' : Equivariance A) : E = E' :=
  Subsingleton.elim E E'

/-- **The arcs act by the identity.** -/
theorem act_eq_congr [CharZero k] {A : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    (E : Equivariance A) {R : CommAlgCat.{u} k} {g : ArcGroup k (AddMonoidAlgebra k M) (Red R)}
    {y : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k _ _ g) y y) (v : A.value R y) : E.act h v = v :=
  E.act_apply h v

/-- **Twisted external products are unique up to a unique isomorphism.** -/
theorem existsUnique_twistedProduct_iso {A B : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    {θ : Equivariance B} (T T' : TwistedProduct A θ) :
    ∃! φ : T.crystal ⟶ T'.crystal, IsIso φ ∧ ∀ {R : CommAlgCat.{u} k}
      {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
      {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
      (a : A.value R x) (b : B.value R y),
      Crystal.valueMap φ R p (T.iso h (a ⊗ₜ b)) = T'.iso h (a ⊗ₜ b) :=
  ⟨(T.comparison T').hom, ⟨inferInstance, fun h _ _ => T.compareAt_iso T' h _⟩, fun _ hψ =>
    T.hom_ext fun h a b => (hψ.2 h a b).trans (T.compareAt_iso T' h _).symm⟩

/-! ### The Satake category of a torus -/

variable [IsAlgClosed k] [CharZero k]

/-- The fibre is the value at the constant point. -/
def fibreIso (A : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    (TorusDModule.fibre y).obj A ≅ rationalValue A.crystal y :=
  eqToIso (congrArg (A.value (CommAlgCat.of k k)) (fibre_point y))

section Delta

/-- The stalks of the delta module. -/
abbrev deltaFamily (y : TorusGrassmannianPoints k M) :
    TorusGrassmannianPoints k M → ModuleCat.{u} k :=
  (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k))

/-- **The delta module at a rational point**: one copy of the field there, the arcs acting by the
identity. -/
def deltaModule (y : TorusGrassmannianPoints k M) : TorusDModule k M where
  crystal := crystalOfFamily (deltaFamily y)
  isFiniteHolonomic := isFiniteHolonomic_crystalOfFamily (deltaFamily y)
    (TorusSatakeCat.isTorusSatakeFamily_single y).1
    (TorusSatakeCat.isTorusSatakeFamily_single y).2.1
  equivariance := trivialEquivariance _

/-- The fibres of the delta module are its stalks. -/
def fibreDelta (y μ : TorusGrassmannianPoints k M) :
    (TorusDModule.fibre μ).obj (deltaModule y) ≅ deltaFamily y μ :=
  fibreIso (deltaModule y) μ ≪≫ (familyValueEquiv (deltaFamily y) μ).toModuleIso.symm

/-- The delta module at `y` has a line at `y`. -/
theorem finrank_fibre_delta (y : TorusGrassmannianPoints k M) :
    Module.finrank k ((TorusDModule.fibre y).obj (deltaModule y)) = 1 := by
  rw [LinearEquiv.finrank_eq (fibreDelta y y).toLinearEquiv]
  rw [LinearEquiv.finrank_eq
    (GradedObject.singleObjApplyIso y (𝟙_ (ModuleCat.{u} k))).toLinearEquiv]
  exact Module.finrank_self k

/-- The delta module at `y` is zero at every other point. -/
theorem subsingleton_fibre_delta {y μ : TorusGrassmannianPoints k M} (h : μ ≠ y) :
    Subsingleton ((TorusDModule.fibre μ).obj (deltaModule y)) := by
  have : Subsingleton (deltaFamily y μ) := ModuleCat.subsingleton_of_isZero
    ((GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) μ h).isZero)
  exact (fibreDelta y μ).toLinearEquiv.toEquiv.subsingleton

end Delta

/-- **Every holonomic crystal with finite support underlies an object of the category**: it has an
equivariant structure. -/
theorem exists_crystal_eq_iff {A : Crystal (loopQuotient k (AddMonoidAlgebra k M))} :
    (∃ X : TorusDModule k M, X.crystal = A) ↔ IsFiniteHolonomic k (AddMonoidAlgebra k M) A :=
  ⟨fun ⟨X, h⟩ => h ▸ X.isFiniteHolonomic, fun h => ⟨⟨A, h, trivialEquivariance A⟩, rfl⟩⟩

/-- **A constant crystal underlies no object**: one of rank one on the Grassmannian of the torus of
rank one has infinite support, and one of infinite rank is not holonomic, even on the point. -/
theorem not_exists_crystal_eq_constant (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    (¬ ∃ X : TorusDModule k ℤ, X.crystal = constantCrystal _ PUnit.{1}) ∧
      ¬ ∃ X : TorusDModule k PUnit.{1}, X.crystal = constantCrystal _ ℕ :=
  ⟨fun ⟨X, h⟩ => not_isFiniteHolonomic_constant k (h ▸ X.isFiniteHolonomic),
    fun ⟨X, h⟩ => not_isFiniteHolonomic_infiniteRank k (h ▸ X.isFiniteHolonomic)⟩

/-- **An object is determined by the dimensions of its fibres**, up to isomorphism. -/
theorem nonempty_iso_iff {A B : TorusDModule k M} :
    Nonempty (A ≅ B) ↔ ∀ y, Module.finrank k ((TorusDModule.fibre y).obj A) =
      Module.finrank k ((TorusDModule.fibre y).obj B) := by
  refine ⟨fun ⟨i⟩ y => ((TorusDModule.fibre y).mapIso i).toLinearEquiv.finrank_eq, fun h => ?_⟩
  have e (y) : rationalValue A.crystal y ≃ₗ[k] rationalValue B.crystal y := by
    have := A.isFiniteHolonomic.1 (constPoint _ y)
    have := B.isFiniteHolonomic.1 (constPoint _ y)
    exact LinearEquiv.ofFinrankEq _ _ ((fibreIso A y).toLinearEquiv.finrank_eq.symm.trans
      ((h y).trans (fibreIso B y).toLinearEquiv.finrank_eq))
  exact ⟨(rationalValues k M).preimageIso ((IsTorusSatakeFamily (k := k) (M := M)).isoMk
    (GradedObject.isoMk _ _ fun y => (e y).toModuleIso))⟩

/-- Every map of crystals between objects of the category is a map of the category. -/
theorem exists_lift_map {A B : TorusDModule k M} (φ : A.crystal ⟶ B.crystal) :
    ∃! ψ : A ⟶ B, ψ.1 = φ :=
  ⟨⟨φ, A.equivariance.valueMap_comm B.equivariance φ⟩, rfl, fun _ h => Subtype.ext h⟩

section Fibres

variable (k M)

/-- The fibres of an object are finite-dimensional and almost all zero. -/
theorem isTorusSatakeFamily_fibres (A : TorusDModule k M) :
    IsTorusSatakeFamily (fun y => (TorusDModule.fibre y).obj A) := by
  obtain ⟨hfin, S, hS, h⟩ := A.isFiniteHolonomic
  refine ⟨fun y => hfin _, ((hS.preimage (constPoint_injective
    (R := CommAlgCat.of k k)).injOn)).subset fun y hy => ?_, fun y _ g => arc_smul_eq g y⟩
  by_contra hc
  have := subsingleton_of_notMem h hc
  exact not_nontrivial_iff_subsingleton.2 (fibreIso A y).toLinearEquiv.toEquiv.subsingleton hy

/-- **The values at the rational points identify the category with that of stalks, compatibly
with the fibres.** -/
theorem exists_fibrewise_equivalence :
    ∃ c : TorusDModule k M ≌ TorusSatakeCat k M, IsFibrewise c.functor :=
  ⟨dModuleEquivalence k M, isFibrewise_dModuleEquivalence⟩

/-- **A functor respects the fibres exactly when it is that of the equivalence.** -/
theorem isFibrewise_iff (Φ : TorusDModule k M ⥤ TorusSatakeCat k M) :
    IsFibrewise Φ ↔ Nonempty (Φ ≅ (dModuleEquivalence k M).functor) := by
  refine ⟨fun h => ?_, fun ⟨i⟩ y => ?_⟩
  · let S := TorusSatakeCat.stalks (k := k) (M := M)
    let e (y : TorusGrassmannianPoints k M) :
        Φ ⋙ S ⋙ GradedObject.eval y ≅
          (dModuleEquivalence k M).functor ⋙ S ⋙ GradedObject.eval y :=
      (h y).some ≪≫ (isFibrewise_dModuleEquivalence y).some.symm
    let η : Φ ⋙ S ≅ (dModuleEquivalence k M).functor ⋙ S :=
      NatIso.ofComponents (fun A => GradedObject.isoMk _ _ fun y => (e y).app A)
        fun φ => funext fun y => (e y).hom.naturality φ
    exact ⟨((LanglandsSatake.Torus.stalksFullyFaithful (k := k) (M := M)).whiskeringRight
      (TorusDModule k M)).preimageIso η⟩
  · exact ⟨Functor.isoWhiskerRight i _ ≪≫ (isFibrewise_dModuleEquivalence y).some⟩

variable {k M}

/-- A functor which respects the fibres has the stalk of the delta module at its point. -/
theorem nontrivial_stalk_delta {Φ : TorusDModule k M ⥤ TorusSatakeCat k M} (hΦ : IsFibrewise Φ)
    (y : TorusGrassmannianPoints k M) :
    Nontrivial ((TorusSatakeCat.stalks (k := k) (M := M)).obj (Φ.obj (deltaModule y)) y) := by
  obtain ⟨e⟩ := hΦ y
  refine (e.app (deltaModule y)).toLinearEquiv.toEquiv.nontrivial_congr.2 ?_
  exact Module.nontrivial_of_finrank_eq_succ (finrank_fibre_delta y)

/-- A functor with vanishing stalks does not respect the fibres. -/
theorem not_isFibrewise_vanishing {Φ : TorusDModule k M ⥤ TorusSatakeCat k M}
    (h : ∀ A y, Subsingleton ((TorusSatakeCat.stalks (k := k) (M := M)).obj (Φ.obj A) y)) :
    ¬ IsFibrewise Φ := fun hΦ =>
  not_nontrivial_iff_subsingleton.2 (h (deltaModule 0) 0) (nontrivial_stalk_delta hΦ 0)

end Fibres

/-! ### Twisted external products -/

section Twisted

/-- **Every two objects have a twisted external product.** -/
theorem nonempty_twistedProduct (A B : TorusDModule k M) :
    Nonempty (TwistedProduct A.crystal B.equivariance) :=
  ⟨twistedTensor A.crystal B.equivariance⟩

/-- The delta module at `y` is a line at `y` and zero at the other rational points. -/
theorem finrank_rationalValue_delta (y μ : TorusGrassmannianPoints k M) :
    Module.finrank k (rationalValue (deltaModule y).crystal μ) = if μ = y then 1 else 0 := by
  refine (fibreIso (deltaModule y) μ).toLinearEquiv.finrank_eq.symm.trans ?_
  split_ifs with h
  · rw [h]
    exact finrank_fibre_delta y
  · have := subsingleton_fibre_delta (k := k) h
    exact Module.finrank_zero_of_subsingleton

/-- **The twisted external product of the deltas at `a` and `b` is a line at the rational point over
`a` with image `a + b`**, and zero at the others. -/
theorem finrank_twistedProduct_delta {a b : TorusGrassmannianPoints k M}
    (T : TwistedProduct (deltaModule a).crystal (deltaModule b).equivariance)
    {p : TwistedDRPoint k M (CommAlgCat.of k k)} {c d : TorusGrassmannianPoints k M}
    (hc : basePoint p = constPoint _ c) (hd : totalPoint p = constPoint _ (c + d)) :
    Module.finrank k (T.crystal.value (CommAlgCat.of k k) p) =
      if c = a ∧ d = b then 1 else 0 := by
  obtain ⟨g, h⟩ := exists_isTwistedClass p
  have hy : fibrePoint p = constPoint _ d := eq_constPoint fun q => by
    rw [degree_fibrePoint, hc, hd, degree_constPoint, degree_constPoint]
    exact add_sub_cancel_left (G := TorusGrassmannianPoints k M) _ _
  rw [hc, hy] at h
  have h' := (T.iso h).finrank_eq.symm.trans (Module.finrank_tensorProduct ..)
  refine h'.trans ((congrArg₂ (· * ·) (finrank_rationalValue_delta a c)
    (finrank_rationalValue_delta b d)).trans ?_)
  split_ifs <;> simp_all

/-- **The zero crystal is not a twisted external product of two delta modules.** -/
theorem nontrivial_twistedProduct_delta {a b : TorusGrassmannianPoints k M}
    (T : TwistedProduct (deltaModule a).crystal (deltaModule b).equivariance) :
    ∃ p, Nontrivial (T.crystal.value (CommAlgCat.of k k) p) :=
  ⟨rationalTwisted a b, Module.nontrivial_of_finrank_eq_succ
    ((finrank_twistedProduct_delta T (basePoint_rationalTwisted a b)
      (totalPoint_rationalTwisted a b)).trans (if_pos ⟨rfl, rfl⟩))⟩

end Twisted

/-! ### Convolution products -/

section Convolution

variable {A B C C' : TorusDModule k M}

/-- An object isomorphic to a convolution product is one. -/
def convolutionProductOfIso (c : ConvolutionProduct A B C) (i : C ≅ C') :
    ConvolutionProduct A B C' where
  twisted := c.twisted
  directImage := c.directImage.ofIsoObj
    ⟨i.inv.1, i.hom.1, congrArg Subtype.val i.inv_hom_id, congrArg Subtype.val i.hom_inv_id⟩

/-- **A convolution product is unique up to isomorphism.** -/
theorem nonempty_convolutionProduct_iff (c : ConvolutionProduct A B C) :
    Nonempty (ConvolutionProduct A B C') ↔ Nonempty (C ≅ C') :=
  ⟨fun ⟨c'⟩ => ⟨c.comparison c'⟩, fun ⟨i⟩ => ⟨convolutionProductOfIso c i⟩⟩

variable (k M) in
/-- **Convolution is a monoidal structure on the Satake category.** -/
theorem nonempty_convolutionStructure : Nonempty (ConvolutionStructure k M) :=
  (isConvolution_dModuleEquivalence (k := k) (M := M)).nonempty

/-- **Every two objects have a convolution product.** -/
theorem exists_convolutionProduct (A B : TorusDModule k M) :
    ∃ C, Nonempty (ConvolutionProduct A B C) := by
  obtain ⟨c⟩ := nonempty_convolutionStructure k M
  exact ⟨_, ⟨c.product A B⟩⟩

/-- **Any two choices of the convolution products give the same monoidal category.** -/
theorem nonempty_identity_monoidal (c c' : ConvolutionStructure k M) :
    Nonempty (@Functor.Monoidal _ _ c.toMonoidalCategory _ _ c'.toMonoidalCategory
      (𝟭 (TorusDModule k M))) :=
  Convolved.nonempty_monoidal_identity c c'

/-- An equivalence which respects the fibres carries the delta module to that of stalks. -/
theorem nonempty_obj_delta_iso {e : TorusDModule k M ≌ TorusSatakeCat k M}
    (he : IsFibrewise e.functor) (y : TorusGrassmannianPoints k M) :
    Nonempty (e.functor.obj (deltaModule y) ≅ TorusSatakeCat.delta y) := by
  have i (μ) := (he μ).some.app (deltaModule y) ≪≫ fibreDelta y μ
  refine LanglandsSatake.ConvolutionTests.nonempty_iso_delta
    ⟨i y ≪≫ GradedObject.singleObjApplyIso y _⟩ fun μ h => ?_
  exact (GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) μ h).isZero.of_iso (i μ)

/-- **The unit of convolution is the delta module at the base point.** -/
theorem nonempty_unit_iso_delta (c : ConvolutionStructure k M) :
    Nonempty (c.tensorUnit ≅ deltaModule 0) := by
  let _ := c.toMonoidalCategory
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  obtain ⟨_⟩ := (isConvolution_dModuleEquivalence (k := k) (M := M)).nonempty_monoidal c
  obtain ⟨i⟩ := nonempty_obj_delta_iso (isFibrewise_dModuleEquivalence (k := k) (M := M)) 0
  exact ⟨(dModuleEquivalence k M).functor.preimageIso
    ((Functor.Monoidal.εIso (dModuleEquivalence k M).functor).symm ≪≫ i.symm)⟩

/-- **The convolution of the deltas at `a` and `b` is the delta at `a + b`.** -/
theorem nonempty_tensor_delta_iso (c : ConvolutionStructure k M)
    (a b : TorusGrassmannianPoints k M) :
    Nonempty (c.tensorObj (deltaModule a) (deltaModule b) ≅ deltaModule (a + b)) := by
  let _ := c.toMonoidalCategory
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  obtain ⟨_⟩ := (isConvolution_dModuleEquivalence (k := k) (M := M)).nonempty_monoidal c
  have h := nonempty_obj_delta_iso (isFibrewise_dModuleEquivalence (k := k) (M := M))
  obtain ⟨j⟩ := LanglandsSatake.ConvolutionTests.nonempty_tensorObj_delta_iso (k := k) (M := M) a b
  exact ⟨(dModuleEquivalence k M).functor.preimageIso
    ((Functor.Monoidal.μIso (dModuleEquivalence k M).functor _ _).symm ≪≫
      ((h a).some ⊗ᵢ (h b).some) ≪≫ j ≪≫ (h (a + b)).some.symm)⟩

/-- **The fibre of a convolution at `y` is the sum of the `A a ⊗ B (y - a)`.** -/
theorem nonempty_fibre_tensorObj_iso (c : ConvolutionStructure k M) (A B : TorusDModule k M)
    (y : TorusGrassmannianPoints k M) :
    Nonempty ((TorusDModule.fibre y).obj (c.tensorObj A B) ≅
      ∐ fun a => (TorusDModule.fibre a).obj A ⊗ (TorusDModule.fibre (y - a)).obj B) := by
  let _ := c.toMonoidalCategory
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  obtain ⟨_⟩ := (isConvolution_dModuleEquivalence (k := k) (M := M)).nonempty_monoidal c
  have e (y) := (isFibrewise_dModuleEquivalence (k := k) (M := M) y).some
  obtain ⟨i⟩ := LanglandsSatake.ConvolveTests.nonempty_stalks_convolve_iso_sum
    ((dModuleEquivalence k M).functor.obj A) ((dModuleEquivalence k M).functor.obj B) y
  exact ⟨((e y).app (A ⊗ B)).symm ≪≫ (TorusSatakeCat.stalks ⋙ GradedObject.eval y).mapIso
    (Functor.Monoidal.μIso (dModuleEquivalence k M).functor A B).symm ≪≫ i ≪≫
      Sigma.mapIso fun a => (e a).app A ⊗ᵢ (e (y - a)).app B⟩

variable (k M) in
/-- **Convolution exists, its fibre at `y` is the sum of the `A a ⊗ B (y - a)`, and every other
choice of it has the same products of maps**: these commute with the maps that carry `a ⋆ b` to
`a ⋆ b`. -/
theorem exists_convolutionStructure_unique :
    ∃ c : ConvolutionStructure k M,
      (∀ (A B : TorusDModule k M) (y : TorusGrassmannianPoints k M),
        Nonempty ((TorusDModule.fibre y).obj (c.tensorObj A B) ≅
          ∐ fun a => (TorusDModule.fibre a).obj A ⊗ (TorusDModule.fibre (y - a)).obj B)) ∧
      ∀ (c' : ConvolutionStructure k M) {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B')
        (i : c.tensorObj A B ⟶ c'.tensorObj A B) (i' : c.tensorObj A' B' ⟶ c'.tensorObj A' B'),
        (∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
          {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
          {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
          (a : A.crystal.value R x) (b : B.crystal.value R y),
          Crystal.valueMap i.1 R z ((c.product A B).mul h a b) = (c'.product A B).mul h a b) →
        (∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
          {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
          {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
          (a : A'.crystal.value R x) (b : B'.crystal.value R y),
          Crystal.valueMap i'.1 R z ((c.product A' B').mul h a b) = (c'.product A' B').mul h a b) →
        c.tensorHom φ ψ ≫ i' = i ≫ c'.tensorHom φ ψ := by
  obtain ⟨c⟩ := nonempty_convolutionStructure k M
  refine ⟨c, nonempty_fibre_tensorObj_iso c, fun c' A A' B B' φ ψ i i' hi hi' =>
    (c.product A B).hom_ext fun {R g x y z p} h a b => ?_⟩
  refine (congrArg (Crystal.valueMap i'.1 R z) (c.natural φ ψ h a b)).trans ((hi' h _ _).trans ?_)
  exact ((congrArg (Crystal.valueMap (c'.tensorHom φ ψ).1 R z) (hi h a b)).trans
    (c'.natural φ ψ h a b)).symm

/-- The map `i` between two convolution products of `A` and `B` carries each `a ⋆ b` to `a ⋆ b`. -/
def IsComparison {A B C C' : TorusDModule k M} (c : ConvolutionProduct A B C)
    (c' : ConvolutionProduct A B C') (i : C ⟶ C') : Prop :=
  ∀ {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
    (a : A.crystal.value R x) (b : B.crystal.value R y),
    Crystal.valueMap i.1 R z (c.mul h a b) = c'.mul h a b

/-- **Any two choices of convolution have the same products of maps**: these commute with the
comparisons. -/
theorem tensorHom_comp_comparison (c c' : ConvolutionStructure k M) {A A' B B' : TorusDModule k M}
    (φ : A ⟶ A') (ψ : B ⟶ B') {i : c.tensorObj A B ⟶ c'.tensorObj A B}
    {i' : c.tensorObj A' B' ⟶ c'.tensorObj A' B'}
    (hi : IsComparison (c.product A B) (c'.product A B) i)
    (hi' : IsComparison (c.product A' B') (c'.product A' B') i') :
    c.tensorHom φ ψ ≫ i' = i ≫ c'.tensorHom φ ψ :=
  (c.product A B).hom_ext fun {_ _ _ _ z _} h a b =>
    (congrArg (Crystal.valueMap i'.1 _ z) (c.natural φ ψ h a b)).trans ((hi' h _ _).trans
      ((congrArg (Crystal.valueMap (c'.tensorHom φ ψ).1 _ z) (hi h a b)).trans
        (c'.natural φ ψ h a b)).symm)

/-- **The deltas at `a` and `b` have the delta at `a + b` as convolution product**, and no other
delta. -/
theorem nonempty_convolutionProduct_delta_iff (a b d : TorusGrassmannianPoints k M) :
    Nonempty (ConvolutionProduct (deltaModule a) (deltaModule b) (deltaModule d)) ↔ d = a + b := by
  obtain ⟨c⟩ := nonempty_convolutionStructure k M
  rw [nonempty_convolutionProduct_iff (c.product (deltaModule a) (deltaModule b))]
  refine ⟨fun ⟨i⟩ => by_contra fun h => ?_, fun h => h ▸ nonempty_tensor_delta_iso c a b⟩
  obtain ⟨j⟩ := nonempty_tensor_delta_iso c a b
  have := subsingleton_fibre_delta (k := k) h
  have h' := ((TorusDModule.fibre d).mapIso (j.symm ≪≫ i)).toLinearEquiv.finrank_eq
  rw [Module.finrank_zero_of_subsingleton, finrank_fibre_delta] at h'
  exact zero_ne_one h'

end Convolution

/-! ### The associativity constraint -/

section Reassociated

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor product with the associativity constraint changed by automorphisms of the objects. -/
@[reducible] def reassociatedStruct (s : ∀ X : C, X ≅ X) : MonoidalCategoryStruct C where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom := tensorHom
  tensorUnit := 𝟙_ C
  associator X Y Z :=
    ((whiskerRightIso (s (X ⊗ Y)) Z).symm ≪≫ ((whiskerRightIso (s X) Y).symm ⊗ᵢ .refl Z)) ≪≫
      α_ X Y Z ≪≫ (.refl X ⊗ᵢ whiskerRightIso (s Y) Z) ≪≫ whiskerRightIso (s X) (Y ⊗ Z)
  leftUnitor X := ((whiskerRightIso (s (𝟙_ C)) X).symm ≪≫ ((Iso.refl _).symm ⊗ᵢ .refl _)) ≪≫ λ_ X
  rightUnitor X := ((whiskerRightIso (s X) (𝟙_ C)).symm ≪≫ (.refl _ ⊗ᵢ (Iso.refl _).symm)) ≪≫ ρ_ X

variable {s : ∀ X : C, X ≅ X} (hs : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (s Y).hom = (s X).hom ≫ f)

include hs

theorem tensorHom_actFirst {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = (whiskerRightIso (s X) Y).inv ≫ (f ⊗ₘ g) ≫ (whiskerRightIso (s X') Y').hom := by
  simp only [whiskerRightIso_inv, whiskerRightIso_hom, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, hs, Iso.inv_hom_id_assoc]

theorem whiskerLeft_actFirst (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g = (whiskerRightIso (s X) Y).inv ≫ X ◁ g ≫ (whiskerRightIso (s X) Y').hom := by
  have h := tensorHom_actFirst hs (𝟙 X) g
  rwa [id_tensorHom] at h

theorem whiskerRight_actFirst {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y = (whiskerRightIso (s X) Y).inv ≫ f ▷ Y ≫ (whiskerRightIso (s X') Y).hom := by
  have h := tensorHom_actFirst hs f (𝟙 Y)
  rwa [tensorHom_id] at h

/-- A natural family of automorphisms changes the associativity constraint. -/
@[reducible] def reassociated : MonoidalCategory C :=
  @Monoidal.induced C _ _ C _ (reassociatedStruct s) (𝟭 C) inferInstance
    (@Monoidal.InducingFunctorData.mk C _ _ C _ (reassociatedStruct s) (𝟭 C)
      (fun X Y => whiskerRightIso (s X) Y) (whiskerLeft_actFirst hs) (whiskerRight_actFirst hs)
      (tensorHom_actFirst hs) (.refl _) (fun _ _ _ => rfl) (fun _ => rfl) fun _ => rfl)

/-- If the automorphisms are trivial on the unit, the associativity constraint only stays the same
if they are trivial. -/
theorem eq_id_of_reassociated (h₁ : (s (𝟙_ C)).hom = 𝟙 _)
    (h : ∀ X : C, (reassociated hs).associator X (𝟙_ C) (𝟙_ C) = α_ X (𝟙_ C) (𝟙_ C)) (X : C) :
    (s X).hom = 𝟙 X := by
  have e : (((s (X ⊗ 𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((s X).inv ▷ 𝟙_ C ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (𝟙 X ⊗ₘ (s (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (s X).hom ▷ (𝟙_ C ⊗ 𝟙_ C) =
        (α_ X (𝟙_ C) (𝟙_ C)).hom := congrArg Iso.hom (h X)
  rw [h₁, id_whiskerRight, id_tensorHom_id, Category.id_comp, tensorHom_id, Category.assoc,
    associator_naturality_left_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id, ← cancel_mono (α_ X (𝟙_ C) (𝟙_ C)).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, whiskerRight_id, ← Category.assoc, Iso.comp_inv_eq, Category.id_comp] at e
  have e₁ : (s (X ⊗ 𝟙_ C)).hom = 𝟙 _ := by
    rw [← cancel_epi (s (X ⊗ 𝟙_ C)).inv, Iso.inv_hom_id, Category.comp_id]
    exact ((cancel_epi (ρ_ (X ⊗ 𝟙_ C)).hom).1 (e.trans (Category.comp_id _).symm)).symm
  have e₂ := hs (ρ_ X).hom
  rwa [e₁, Category.id_comp, ← Iso.eq_inv_comp, Iso.inv_hom_id] at e₂

end Reassociated

section Scaled

/-- A family of vector spaces multiplied by a family of scalars. -/
def scaledFamily (l : TorusGrassmannianPoints k M → kˣ)
    (V : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory) : V ≅ V :=
  (IsTorusSatakeFamily (k := k) (M := M)).isoMk
    (GradedObject.isoMk _ _ fun y => (LinearEquiv.smulOfUnit (l y)).toModuleIso)

omit [Module.Free ℤ M] [Module.Finite ℤ M] [IsAlgClosed k] [CharZero k] in
theorem comp_scaledFamily (l : TorusGrassmannianPoints k M → kˣ)
    {V W : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory} (f : V ⟶ W) :
    f ≫ (scaledFamily l W).hom = (scaledFamily l V).hom ≫ f :=
  ObjectProperty.hom_ext _ (funext fun y => ModuleCat.hom_ext (LinearMap.ext fun v =>
    ((f.hom y).hom.map_smul (l y : k) v).symm))

/-- Multiplication of the values at the rational points by scalars, as an automorphism. -/
def scaled (l : TorusGrassmannianPoints k M → kˣ) (A : TorusDModule k M) : A ≅ A :=
  (rationalValues k M).preimageIso (scaledFamily l ((rationalValues k M).obj A))

theorem map_scaled (l : TorusGrassmannianPoints k M → kˣ) (A : TorusDModule k M) :
    (rationalValues k M).map (scaled l A).hom = (scaledFamily l _).hom :=
  (rationalValues k M).map_preimage _

/-- The multiplication is natural. -/
theorem comp_scaled (l : TorusGrassmannianPoints k M → kˣ) {A B : TorusDModule k M} (f : A ⟶ B) :
    f ≫ (scaled l B).hom = (scaled l A).hom ≫ f :=
  (rationalValues k M).map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, map_scaled, map_scaled, comp_scaledFamily]

/-- On a delta module it is the identity exactly if the scalar of its point is one. -/
theorem scaled_delta (l : TorusGrassmannianPoints k M → kˣ) (y : TorusGrassmannianPoints k M) :
    (scaled l (deltaModule y)).hom = 𝟙 _ ↔ l y = 1 := by
  rw [← (rationalValues k M).map_injective.eq_iff, map_scaled, CategoryTheory.Functor.map_id]
  refine ⟨fun h => ?_, fun h => ObjectProperty.hom_ext _ (funext fun μ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => ?_))⟩
  · have : Nontrivial (rationalValue (deltaModule y).crystal y) :=
      Module.nontrivial_of_finrank_eq_succ
        ((finrank_rationalValue_delta (k := k) y y).trans (if_pos rfl))
    obtain ⟨v, hv⟩ := exists_ne (0 : rationalValue (deltaModule y).crystal y)
    have e : (l y : k) • v = v := congrArg (fun f => (f.hom y).hom v) h
    have e' : ((l y : k) - 1) • v = 0 := by rw [sub_smul, e, one_smul, sub_self]
    exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right hv))
  · by_cases hμ : μ = y
    · subst hμ
      exact (congrArg (fun c : kˣ => (c : k) • v) h).trans (one_smul k v)
    · have := subsingleton_fibre_delta (k := k) hμ
      exact (fibreIso (deltaModule y) μ).toLinearEquiv.symm.injective (Subsingleton.elim _ _)

/-- If the scalar of the base point is one, it is the identity on each module isomorphic to the
delta module there. -/
theorem scaled_eq_id {l : TorusGrassmannianPoints k M → kˣ} (hl : l 0 = 1)
    {A : TorusDModule k M} (i : A ≅ deltaModule 0) : (scaled l A).hom = 𝟙 A := by
  have h := comp_scaled l i.hom
  rw [(scaled_delta l 0).2 hl, Category.comp_id] at h
  exact ((cancel_mono i.hom).1 (h.symm.trans (Category.id_comp _).symm))

/-- The affine Grassmannian of the multiplicative group has a rational point other than the base
point. -/
theorem exists_rationalPoint_ne_zero (k : Type) [Field k] :
    ∃ t : TorusGrassmannianPoints k ℤ, t ≠ 0 :=
  ⟨cocharacterEquiv k ℤ (AddMonoidHom.id ℤ), fun h => one_ne_zero (α := ℤ) <|
    congrArg (fun l : ℤ →+ ℤ => l 1)
      ((cocharacterEquiv k ℤ).injective (h.trans (map_zero _).symm))⟩

/-- **The associativity constraint is not determined by the convolution products**: there is a
monoidal structure with the same products of objects and of maps that no convolution structure
has. -/
theorem exists_wrong_associator (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (m : MonoidalCategory (TorusDModule k ℤ))
      (P : ∀ A B : TorusDModule k ℤ, ConvolutionProduct A B (m.tensorObj A B)),
      (∀ {A A' B B' : TorusDModule k ℤ} (φ : A ⟶ A') (ψ : B ⟶ B') {R : CommAlgCat k}
        {g : LoopGroup k (AddMonoidAlgebra k ℤ) (Red R)}
        {x y z : (loopQuotient k (AddMonoidAlgebra k ℤ)).obj (Red R)}
        {p : (twistedSquare k (AddMonoidAlgebra k ℤ)).obj (Red R)} (h : IsTwistedClass g x y z p)
        (a : A.crystal.value R x) (b : B.crystal.value R y),
        Crystal.valueMap (m.tensorHom φ ψ).1 R z ((P A B).mul h a b) =
          (P A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b)) ∧
      ∀ c : ConvolutionStructure k ℤ, c.toMonoidalCategory = m → ¬ HEq c.product P := by
  obtain ⟨c⟩ := nonempty_convolutionStructure k ℤ
  let _ := c.toMonoidalCategory
  obtain ⟨t, ht⟩ := exists_rationalPoint_ne_zero k
  let l : TorusGrassmannianPoints k ℤ → kˣ := fun y => if y = 0 then 1 else -1
  refine ⟨reassociated (comp_scaled l), c.product, c.natural, ?_⟩
  rintro ⟨m, P, hn, ha⟩ rfl hP
  have hP' := eq_of_heq hP
  subst hP'
  have h := eq_id_of_reassociated (comp_scaled l)
    (scaled_eq_id (if_pos rfl) (nonempty_unit_iso_delta c).some) (fun X => Iso.ext <|
      (c.product X _).hom_ext₃ (c.product _ _) fun h h' j j' a b t =>
        (ha _ _ _ h h' j j' a b t).trans (c.mul_assoc _ _ _ h h' j j' a b t).symm)
  have h' := (scaled_delta l t).1 (h (deltaModule t))
  have h'' : (-1 : k) = 1 := congrArg Units.val ((if_neg ht).symm.trans h')
  norm_num at h''

end Scaled

section WrongMaps

variable {A B C : TorusDModule k M}

theorem map_sign {F V W : Type*} [AddCommGroup V] [AddCommGroup W] [FunLike F V W]
    [AddMonoidHomClass F V W] (f : F) (u : ℤˣ) (v : V) : f (u • v) = u • f v :=
  map_zsmul f (u : ℤ) v

/-- A convolution product with a sign in front. -/
def signedProduct (u : ℤˣ) (c : ConvolutionProduct A B C) : ConvolutionProduct A B C where
  twisted :=
    { crystal := c.twisted.crystal
      iso := fun h => c.twisted.iso h ≪≫ₗ DistribMulAction.toLinearEquiv _ _ u
      natural := fun f _ _ _ _ _ _ _ _ _ _ h h' hg hx hy hp a b =>
        (congrArg (u • ·) (c.twisted.natural f h h' hg hx hy hp a b)).trans
          (map_sign (c.twisted.crystal.transition f hp) u _).symm
      balanced := fun hu h h' a b => congrArg (u • ·) (c.twisted.balanced hu h h' a b) }
  directImage := c.directImage

variable {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
  {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
  {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)

/-- The convolution of elements as a linear map. -/
def mulMap (c : ConvolutionProduct A B C) :
    c.twisted.crystal.value R p →ₗ[R] C.crystal.value R z :=
  (eqToHom (congrArg (C.crystal.value R) h.2.2.2)).hom ∘ₗ
    (Crystal.valueMap (c.directImage.homEquiv (𝟙 _)) R p).hom

theorem mul_sign (c : ConvolutionProduct A B C) (u : ℤˣ) (a : A.crystal.value R x)
    (b : B.crystal.value R y) : c.mul h (u • a) b = u • c.mul h a b :=
  (congrArg (fun t => mulMap h c (c.twisted.iso h t)) (TensorProduct.smul_tmul' u a b).symm).trans
    ((congrArg (mulMap h c) (map_sign (c.twisted.iso h) u _)).trans (map_sign (mulMap h c) u _))

theorem mul_sign' (c : ConvolutionProduct A B C) (u : ℤˣ) (a : A.crystal.value R x)
    (b : B.crystal.value R y) : c.mul h a (u • b) = u • c.mul h a b :=
  (congrArg (fun t => mulMap h c (c.twisted.iso h t)) (TensorProduct.tmul_smul u a b)).trans
    ((congrArg (mulMap h c) (map_sign (c.twisted.iso h) u _)).trans (map_sign (mulMap h c) u _))

theorem mul_signedProduct (u : ℤˣ) (c : ConvolutionProduct A B C) (a : A.crystal.value R x)
    (b : B.crystal.value R y) : (signedProduct u c).mul h a b = u • c.mul h a b :=
  map_sign (mulMap h c) u _

/-- Two delta modules at different points are no retracts of each other. -/
theorem comp_ne_id_delta {y z : TorusGrassmannianPoints k M} (h : y ≠ z)
    (f : deltaModule y ⟶ deltaModule z) (g : deltaModule z ⟶ deltaModule y) : f ≫ g ≠ 𝟙 _ := by
  intro e
  let l : TorusGrassmannianPoints k M → kˣ := fun a => if a = z then 1 else -1
  have h₁ := comp_scaled l f
  rw [(scaled_delta l z).2 (if_pos rfl), Category.comp_id] at h₁
  have h₂ : (scaled l (deltaModule y)).hom = 𝟙 _ := by
    rw [← Category.comp_id (scaled l (deltaModule y)).hom, ← e, ← Category.assoc, ← h₁]
  have h₃ := congrArg Units.val ((scaled_delta l y).1 h₂)
  rw [show l y = -1 from if_neg h] at h₃
  norm_num at h₃

/-- The sum of two families of vector spaces. -/
def sumFamily (V W : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory) :
    (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory where
  obj y := ModuleCat.of k (V.obj y × W.obj y)
  property := by
    have key (y) (h : Nontrivial (V.obj y × W.obj y)) :
        Nontrivial (V.obj y) ∨ Nontrivial (W.obj y) := by
      by_contra! H
      obtain ⟨_, _⟩ := H
      exact not_subsingleton_iff_nontrivial.2 h inferInstance
    refine ⟨fun y => ?_, (V.property.2.1.union W.property.2.1).subset key, fun y h =>
      (key y h).elim (V.property.2.2 y) (W.property.2.2 y)⟩
    have := V.property.1 y
    have := W.property.1 y
    exact Module.Finite.prod

omit [Module.Free ℤ M] [Module.Finite ℤ M] [IsAlgClosed k] [CharZero k] in
theorem exists_retracts_family (V W : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory) :
    ∃ (i : V ⟶ sumFamily V W) (p : sumFamily V W ⟶ V) (j : W ⟶ sumFamily V W)
      (q : sumFamily V W ⟶ W), i ≫ p = 𝟙 V ∧ j ≫ q = 𝟙 W :=
  ⟨ObjectProperty.homMk fun y => ModuleCat.ofHom (LinearMap.inl k (V.obj y) (W.obj y)),
    ObjectProperty.homMk fun y => ModuleCat.ofHom (LinearMap.fst k (V.obj y) (W.obj y)),
    ObjectProperty.homMk fun y => ModuleCat.ofHom (LinearMap.inr k (V.obj y) (W.obj y)),
    ObjectProperty.homMk fun y => ModuleCat.ofHom (LinearMap.snd k (V.obj y) (W.obj y)), rfl, rfl⟩

/-- Every two objects are retracts of one. -/
theorem exists_retracts (A B : TorusDModule k M) :
    ∃ (S : TorusDModule k M) (i : A ⟶ S) (p : S ⟶ A) (j : B ⟶ S) (q : S ⟶ B),
      i ≫ p = 𝟙 A ∧ j ≫ q = 𝟙 B := by
  let F := rationalValues k M
  obtain ⟨i, p, j, q, h, h'⟩ := exists_retracts_family (F.obj A) (F.obj B)
  let e := F.objObjPreimageIso (sumFamily (F.obj A) (F.obj B))
  exact ⟨_, F.preimage (i ≫ e.inv), F.preimage (e.hom ≫ p), F.preimage (j ≫ e.inv),
    F.preimage (e.hom ≫ q), F.map_injective (by simp [h]), F.map_injective (by simp [h'])⟩

/-- The sign `-1` for the delta module at the base point and `1` for the others. -/
def deltaSign (A : TorusDModule k M) : ℤˣ := if Nonempty (A ≅ deltaModule 0) then -1 else 1

theorem deltaSign_congr (i : A ≅ B) : deltaSign A = deltaSign B :=
  if_congr ⟨fun ⟨j⟩ => ⟨i.symm ≪≫ j⟩, fun ⟨j⟩ => ⟨i ≪≫ j⟩⟩ rfl rfl

theorem sign_cocycle (u₁ u₂ u₃ u₄ u₅ u₆ : ℤˣ) :
    u₄ * u₃ * u₆ * (u₁ * u₂ * u₄) = u₁ * u₅ * u₆ * (u₂ * u₃ * u₅) := by
  rcases Int.units_eq_one_or u₄ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₅ with rfl | rfl <;> simp [mul_comm, mul_left_comm]

/-- The convolution product with signs that depend on the objects alone. -/
def wrongProduct (c : ConvolutionStructure k M) (A B : TorusDModule k M) :
    ConvolutionProduct A B (c.tensorObj A B) :=
  signedProduct (deltaSign A * deltaSign B * deltaSign (c.tensorObj A B)) (c.product A B)

theorem mul_wrongProduct (c : ConvolutionStructure k M) (A B : TorusDModule k M)
    (a : A.crystal.value R x) (b : B.crystal.value R y) : (wrongProduct c A B).mul h a b =
      (deltaSign A * deltaSign B * deltaSign (c.tensorObj A B)) • (c.product A B).mul h a b :=
  mul_signedProduct h _ _ a b

/-- The signs respect the associativity constraint. -/
theorem wrongProduct_assoc (c : ConvolutionStructure k M) (A B C : TorusDModule k M)
    {R : CommAlgCat.{u} k} {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y w xy yw xyw : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {p p' q q' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)}
    (h : IsTwistedClass g x y xy p) (h' : IsTwistedClass (g * g') xy w xyw p')
    (j : IsTwistedClass g' y w yw q) (j' : IsTwistedClass g x yw xyw q')
    (a : A.crystal.value R x) (b : B.crystal.value R y) (d : C.crystal.value R w) :
    Crystal.valueMap (c.associator A B C).hom.1 R xyw
        ((wrongProduct c (c.tensorObj A B) C).mul h' ((wrongProduct c A B).mul h a b) d) =
      (wrongProduct c A (c.tensorObj B C)).mul j' a ((wrongProduct c B C).mul j b d) := by
  rw [mul_wrongProduct, mul_wrongProduct, mul_wrongProduct, mul_wrongProduct, mul_sign, mul_sign',
    smul_smul, smul_smul, deltaSign_congr (c.associator A B C)]
  exact (map_sign (Crystal.valueMap (c.associator A B C).hom.1 R xyw).hom _ _).trans
    (congrArg₂ (· • ·) (sign_cocycle _ _ _ _ _ _) (c.mul_assoc A B C h h' j j' a b d))

omit [IsAlgClosed k] in
theorem eq_zero_of_eq_neg {R : CommAlgCat.{u} k} {V : ModuleCat.{u} R} {v : V} (h : v = -v) :
    v = 0 := by
  have h2 : IsUnit (2 : R) := by
    have := (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k R)
    rwa [map_ofNat] at this
  refine h2.smul_eq_zero.1 ?_
  rw [two_smul]
  nth_rw 1 [h]
  exact neg_add_cancel v

theorem deltaSign_zero : deltaSign (deltaModule (0 : TorusGrassmannianPoints k M)) = -1 :=
  if_pos ⟨.refl _⟩

theorem not_nonempty_iso_delta {t : TorusGrassmannianPoints k M} (ht : t ≠ 0)
    {i : deltaModule t ⟶ A} {p : A ⟶ deltaModule t} (h : i ≫ p = 𝟙 _) :
    ¬ Nonempty (A ≅ deltaModule 0) :=
  fun ⟨f⟩ => comp_ne_id_delta ht (i ≫ f.hom) (f.inv ≫ p) <| by
    rw [Category.assoc, f.hom_inv_id_assoc, h]

/-- The sign is `1` if the delta module at another point is a retract. -/
theorem deltaSign_eq_one {t : TorusGrassmannianPoints k M} (ht : t ≠ 0) {i : deltaModule t ⟶ A}
    {p : A ⟶ deltaModule t} (h : i ≫ p = 𝟙 _) : deltaSign A = 1 :=
  if_neg (not_nonempty_iso_delta ht h)

theorem nonempty_unit_tensor_delta_iso (c : ConvolutionStructure k M)
    (t : TorusGrassmannianPoints k M) :
    Nonempty (c.tensorObj (deltaModule 0) (deltaModule t) ≅ deltaModule t) := by
  have h := nonempty_tensor_delta_iso c 0 t
  have e : (0 : TorusGrassmannianPoints k M) + t = t := zero_add t
  rwa [e] at h

theorem whiskerRight_retract {C : Type*} [Category* C] [MonoidalCategory C] {A S B D : C}
    {i : A ⟶ S} {p : S ⟶ A} (h : i ≫ p = 𝟙 _) (e : A ⊗ B ≅ D) :
    (e.inv ≫ i ▷ B) ≫ p ▷ B ≫ e.hom = 𝟙 D := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp, e.inv_hom_id]

theorem deltaSign_tensor {t : TorusGrassmannianPoints k M} (ht : t ≠ 0)
    (c : ConvolutionStructure k M) {i : deltaModule 0 ⟶ A} {p : A ⟶ deltaModule 0}
    (h : i ≫ p = 𝟙 _) : deltaSign (c.tensorObj A (deltaModule t)) = 1 := by
  obtain ⟨e⟩ := nonempty_unit_tensor_delta_iso c t
  exact deltaSign_eq_one ht (@whiskerRight_retract _ _ c.toMonoidalCategory _ _ _ _ _ _ h e)

/-- If the signs differ and the products of maps are convolutions, then the convolutions vanish. -/
theorem convolution_eq_zero {c : ConvolutionStructure k M} {A A' B : TorusDModule k M} {i : A ⟶ A'}
    {p : A' ⟶ A} (hi : i ≫ p = 𝟙 _)
    (u : deltaSign A * deltaSign B * deltaSign (c.tensorObj A B) = -1)
    (u' : deltaSign A' * deltaSign B * deltaSign (c.tensorObj A' B) = 1)
    {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
    {q : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z q)
    (a : A.crystal.value R x) (b : B.crystal.value R y)
    (hn : Crystal.valueMap (c.tensorHom i (𝟙 B)).1 R z ((wrongProduct c A B).mul h a b) =
      (wrongProduct c A' B).mul h (Crystal.valueMap i.1 R x a)
        (Crystal.valueMap (𝟙 B : B ⟶ B).1 R y b)) :
    (c.product A B).mul h a b = 0 := by
  rw [mul_wrongProduct, mul_wrongProduct, u, u', one_smul] at hn
  have e₁ := c.natural i (𝟙 B) h a b
  have e₂ := (map_sign (Crystal.valueMap (c.tensorHom i (𝟙 B)).1 R z).hom (-1)
    ((c.product A B).mul h a b)).symm.trans (hn.trans e₁.symm)
  rw [Units.neg_smul, one_smul] at e₂
  have e₃ := eq_zero_of_eq_neg e₂.symm
  have e₄ : c.tensorHom i (𝟙 B) ≫ c.tensorHom p (𝟙 B) = 𝟙 _ := by
    let _ := c.toMonoidalCategory
    rw [tensorHom_comp_tensorHom, hi, Category.comp_id, id_tensorHom_id]
  have e₅ : Crystal.valueMap (c.tensorHom i (𝟙 B) ≫ c.tensorHom p (𝟙 B)).1 R z
      ((c.product A B).mul h a b) = (c.product A B).mul h a b := by
    rw [e₄]
    rfl
  exact e₅.symm.trans ((congrArg (Crystal.valueMap (c.tensorHom p (𝟙 B)).1 R z).hom e₃).trans
    (map_zero _))

/-- With these signs the products of maps are not convolutions. -/
theorem not_natural_wrongProduct {t : TorusGrassmannianPoints k M} (ht : t ≠ 0)
    (c : ConvolutionStructure k M)
    (hn : ∀ {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B') {R : CommAlgCat.{u} k}
      {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
      {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
      {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
      (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap (c.tensorHom φ ψ).1 R z ((wrongProduct c A B).mul h a b) =
        (wrongProduct c A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b)) :
    False := by
  obtain ⟨S, i, p, j, q, hi, hj⟩ := exists_retracts (deltaModule (0 : TorusGrassmannianPoints k M))
    (deltaModule t)
  obtain ⟨e⟩ := nonempty_unit_tensor_delta_iso c t
  have h₁ : deltaSign (deltaModule (0 : TorusGrassmannianPoints k M)) * deltaSign (deltaModule t) *
      deltaSign (c.tensorObj (deltaModule 0) (deltaModule t)) = -1 := by
    rw [deltaSign_zero, deltaSign_eq_one ht (Category.comp_id (𝟙 _)),
      deltaSign_eq_one ht e.inv_hom_id, mul_one, mul_one]
  have h₂ : deltaSign S * deltaSign (deltaModule t) * deltaSign (c.tensorObj S (deltaModule t)) =
      1 := by
    rw [deltaSign_eq_one ht hj, deltaSign_eq_one ht (Category.comp_id (𝟙 _)),
      deltaSign_tensor ht c hi, mul_one, mul_one]
  let l : TorusGrassmannianPoints k M → kˣ := fun _ => -1
  have h₃ : e.hom ≫ (scaled l (deltaModule t)).hom = e.hom ≫ 𝟙 _ :=
    (c.product _ _).hom_ext fun {R g x y z q} h a b => by
      rw [convolution_eq_zero hi h₁ h₂ h a b (hn i (𝟙 _) h a b)]
      exact (map_zero _).trans (map_zero _).symm
  have h₄ := congrArg Units.val ((scaled_delta l t).1 ((cancel_epi e.hom).1 h₃))
  norm_num [l] at h₄

/-- **The products of maps are not determined by the convolution products**: there is a monoidal
structure with the same products of objects and the same associativity constraint that no
convolution structure has. -/
theorem exists_wrong_maps (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (m : MonoidalCategory (TorusDModule k ℤ))
      (P : ∀ A B : TorusDModule k ℤ, ConvolutionProduct A B (m.tensorObj A B)),
      (∀ (A B C : TorusDModule k ℤ) {R : CommAlgCat k}
        {g g' : LoopGroup k (AddMonoidAlgebra k ℤ) (Red R)}
        {x y w xy yw xyw : (loopQuotient k (AddMonoidAlgebra k ℤ)).obj (Red R)}
        {p p' q q' : (twistedSquare k (AddMonoidAlgebra k ℤ)).obj (Red R)}
        (h : IsTwistedClass g x y xy p) (h' : IsTwistedClass (g * g') xy w xyw p')
        (j : IsTwistedClass g' y w yw q) (j' : IsTwistedClass g x yw xyw q')
        (a : A.crystal.value R x) (b : B.crystal.value R y) (d : C.crystal.value R w),
        Crystal.valueMap (m.associator A B C).hom.1 R xyw
            ((P (m.tensorObj A B) C).mul h' ((P A B).mul h a b) d) =
          (P A (m.tensorObj B C)).mul j' a ((P B C).mul j b d)) ∧
      ∀ c : ConvolutionStructure k ℤ, c.toMonoidalCategory = m → ¬ HEq c.product P := by
  obtain ⟨c⟩ := nonempty_convolutionStructure k ℤ
  obtain ⟨t, ht⟩ := exists_rationalPoint_ne_zero k
  refine ⟨c.toMonoidalCategory, wrongProduct c, wrongProduct_assoc c, ?_⟩
  rintro ⟨m, P, hn, ha⟩ rfl hP
  have hP' := eq_of_heq hP
  subst hP'
  exact not_natural_wrongProduct ht c hn

end WrongMaps

/-! ### Comparisons that respect convolution -/

section Translate

variable (k M)

/-- Translation by `t` of the families of stalks. -/
def translateFamilies (t : TorusGrassmannianPoints k M) :
    (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory ≌
      (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory :=
  (GradedObject.comapEquiv (C := ModuleCat.{u} k) (Equiv.addRight t)).congrFullSubcategory
    (Q := IsTorusSatakeFamily) <| by
      ext V
      refine ⟨fun h => ⟨fun y => ?_, ?_, fun y _ g => arc_smul_eq g y⟩,
        fun h => ⟨fun y => h.1 _,
          h.2.1.preimage (f := (Equiv.addRight t).symm) (Equiv.injective _).injOn,
          fun y _ g => arc_smul_eq g y⟩⟩
      · exact (congrArg (fun z => Module.Finite k (V z)) (add_neg_cancel_right y t)).mp
          (h.1 (y + t))
      · exact (h.2.1.preimage (f := Equiv.addRight t) (Equiv.injective _).injOn).subset
          fun y hy => (congrArg (fun z => Nontrivial (V z)) (add_neg_cancel_right y t)).mpr hy

/-- Translation by `t` of the category of stalks. -/
def translate (t : TorusGrassmannianPoints k M) : TorusSatakeCat k M ≌ TorusSatakeCat k M :=
  (familyEquivalence.{u} k M).symm.trans
    ((translateFamilies k M t).trans (familyEquivalence.{u} k M))

variable {k M}

/-- The stalks of a translate. -/
def stalksTranslate (t : TorusGrassmannianPoints k M) (X : TorusSatakeCat k M)
    (μ : TorusGrassmannianPoints k M) :
    (TorusSatakeCat.stalks (k := k) (M := M)).obj ((translate k M t).functor.obj X) μ ≅
      (TorusSatakeCat.stalks (k := k) (M := M)).obj X (μ - t) :=
  (GradedObject.eval μ).mapIso ((IsTorusSatakeFamily.{u} (k := k) (M := M)).ι.mapIso
    ((familyEquivalence.{u} k M).unitIso.app _).symm) ≪≫
      eqToIso (congrArg (((familyEquivalence.{u} k M).inverse.obj X).obj ·)
        (sub_eq_add_neg μ t).symm)

/-- **An equivalence with the category of stalks respects the fibres and convolution.** -/
theorem exists_isConvolution :
    ∃ c : TorusDModule k M ≌ TorusSatakeCat k M, IsFibrewise c.functor ∧ IsConvolution c :=
  ⟨dModuleEquivalence k M, isFibrewise_dModuleEquivalence, isConvolution_dModuleEquivalence⟩

/-- **An equivalence that respects convolution is monoidal for every choice of the convolution
products.** -/
theorem isConvolution_iff {e : TorusDModule k M ≌ TorusSatakeCat k M} :
    letI := LanglandsSatake.Torus.convolutionMonoidal k M
    IsConvolution e ↔ ∀ c : ConvolutionStructure k M,
      Nonempty (@Functor.Monoidal _ _ c.toMonoidalCategory _ _ _ e.functor) :=
  ⟨fun h c => h.nonempty_monoidal c, fun h =>
    ⟨(nonempty_convolutionStructure k M).some, h _⟩⟩

/-- **An equivalence that moves the points by a translation does not respect convolution.** -/
theorem not_isConvolution_translate {c : TorusDModule k M ≌ TorusSatakeCat k M}
    (hc : IsFibrewise c.functor) {t : TorusGrassmannianPoints k M} (ht : t ≠ 0) :
    ¬ IsConvolution (c.trans (translate k M t)) := by
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  let e := c.trans (translate k M t)
  rintro ⟨s, ⟨_⟩⟩
  let _ := s.toMonoidalCategory
  obtain ⟨i⟩ := nonempty_unit_iso_delta s
  have j : 𝟙_ (TorusSatakeCat k M) ≅ e.functor.obj (deltaModule 0) :=
    Functor.Monoidal.εIso e.functor ≪≫ e.functor.mapIso i
  have h := stalksTranslate t (c.functor.obj (deltaModule 0)) t ≪≫
    (hc (t - t)).some.app (deltaModule 0)
  have h0 : Subsingleton ((TorusDModule.fibre (t - t)).obj
      (deltaModule (0 : TorusGrassmannianPoints k M))) := ModuleCat.subsingleton_of_isZero <|
    (LanglandsSatake.ConvolutionTests.isZero_stalks_unit ht).of_iso (h.symm ≪≫
      (GradedObject.eval t).mapIso ((TorusSatakeCat.stalks (k := k) (M := M)).mapIso j.symm))
  rw [show t - t = 0 from sub_self (G := TorusGrassmannianPoints k M) t] at h0
  have h1 := finrank_fibre_delta (0 : TorusGrassmannianPoints k M)
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- **Not every equivalence with the category of stalks respects convolution.** -/
theorem exists_not_isConvolution (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ e : TorusDModule k ℤ ≌ TorusSatakeCat k ℤ, ¬ IsConvolution e := by
  obtain ⟨c, hc⟩ := exists_fibrewise_equivalence k ℤ
  obtain ⟨t, ht⟩ := exists_rationalPoint_ne_zero k
  exact ⟨_, not_isConvolution_translate hc ht⟩

end Translate

section Permute

variable (k M)

/-- A permutation of the rational points, on families of stalks. -/
def permuteFamilies (σ : Equiv.Perm (TorusGrassmannianPoints k M)) :
    (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory ≌
      (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory :=
  (GradedObject.comapEquiv (C := ModuleCat.{u} k) σ).congrFullSubcategory
    (Q := IsTorusSatakeFamily) <| by
      ext V
      refine ⟨fun h => ⟨fun y => ?_, ?_, fun y _ g => arc_smul_eq g y⟩,
        fun h => ⟨fun y => h.1 _, h.2.1.preimage (f := σ.symm) σ.symm.injective.injOn,
          fun y _ g => arc_smul_eq g y⟩⟩
      · exact (congrArg (fun z => Module.Finite k (V z)) (σ.symm_apply_apply y)).mp (h.1 (σ y))
      · exact (h.2.1.preimage (f := σ) σ.injective.injOn).subset fun y hy =>
          (congrArg (fun z => Nontrivial (V z)) (σ.symm_apply_apply y)).mpr hy

/-- A permutation of the rational points, on the category of stalks. -/
def permute (σ : Equiv.Perm (TorusGrassmannianPoints k M)) :
    TorusSatakeCat k M ≌ TorusSatakeCat k M :=
  (familyEquivalence.{u} k M).symm.trans
    ((permuteFamilies k M σ).trans (familyEquivalence.{u} k M))

variable {k M}

/-- The stalks after a permutation. -/
def stalksPermute (σ : Equiv.Perm (TorusGrassmannianPoints k M)) (X : TorusSatakeCat k M)
    (μ : TorusGrassmannianPoints k M) :
    (TorusSatakeCat.stalks (k := k) (M := M)).obj ((permute k M σ).functor.obj X) μ ≅
      (TorusSatakeCat.stalks (k := k) (M := M)).obj X (σ.symm μ) :=
  (GradedObject.eval μ).mapIso ((IsTorusSatakeFamily.{u} (k := k) (M := M)).ι.mapIso
    ((familyEquivalence.{u} k M).unitIso.app _).symm)

/-- A permutation moves the delta modules as it moves the points. -/
theorem nonempty_permute_delta_iso {c : TorusDModule k M ≌ TorusSatakeCat k M}
    (hc : IsFibrewise c.functor) (σ : Equiv.Perm (TorusGrassmannianPoints k M))
    (y : TorusGrassmannianPoints k M) :
    Nonempty ((c.trans (permute k M σ)).functor.obj (deltaModule y) ≅
      TorusSatakeCat.delta (σ y)) := by
  have i (μ) := stalksPermute σ (c.functor.obj (deltaModule y)) μ ≪≫
    (hc (σ.symm μ)).some.app (deltaModule y) ≪≫ fibreDelta y (σ.symm μ)
  refine LanglandsSatake.ConvolutionTests.nonempty_iso_delta
    ⟨i (σ y) ≪≫ GradedObject.singleObjApplyIsoOfEq y _ _ (σ.symm_apply_apply y)⟩ fun μ h => ?_
  exact (GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) _
    fun h' => h (σ.symm_apply_eq.1 h')).isZero.of_iso (i μ)

omit [Module.Free ℤ M] [Module.Finite ℤ M] [IsAlgClosed k] in
/-- Delta modules at different points are not isomorphic. -/
theorem eq_of_nonempty_delta_iso {y z : TorusGrassmannianPoints k M}
    (h : Nonempty (TorusSatakeCat.delta (k := k) y ≅ TorusSatakeCat.delta z)) : y = z := by
  by_contra hne
  obtain ⟨i⟩ := h
  have i' := (GradedObject.singleObjApplyIso y (𝟙_ (ModuleCat.{u} k))).symm ≪≫
    (GradedObject.eval y).mapIso ((TorusSatakeCat.stalksDeltaIso y).symm ≪≫
      (TorusSatakeCat.stalks (k := k) (M := M)).mapIso i ≪≫ TorusSatakeCat.stalksDeltaIso z)
  have := ModuleCat.subsingleton_of_isZero
    ((GradedObject.isInitialSingleObjApply z (𝟙_ (ModuleCat.{u} k)) y hne).isZero.of_iso i')
  exact one_ne_zero (α := k) (Subsingleton.elim (α := k) _ _)

/-- **An equivalence that moves the points by a permutation only respects convolution if the
permutation is additive.** -/
theorem map_add_of_isConvolution {c : TorusDModule k M ≌ TorusSatakeCat k M}
    (hc : IsFibrewise c.functor) {σ : Equiv.Perm (TorusGrassmannianPoints k M)}
    (h : IsConvolution (c.trans (permute k M σ))) (a b : TorusGrassmannianPoints k M) :
    σ (a + b) = σ a + σ b := by
  let _ := LanglandsSatake.Torus.convolutionMonoidal k M
  obtain ⟨s, ⟨_⟩⟩ := h
  let _ := s.toMonoidalCategory
  have i (y) := (nonempty_permute_delta_iso hc σ y).some
  exact eq_of_nonempty_delta_iso ⟨(i (a + b)).symm ≪≫
    (c.trans (permute k M σ)).functor.mapIso (nonempty_tensor_delta_iso s a b).some.symm ≪≫
      (Functor.Monoidal.μIso (c.trans (permute k M σ)).functor _ _).symm ≪≫ (i a ⊗ᵢ i b) ≪≫
        (LanglandsSatake.ConvolutionTests.nonempty_tensorObj_delta_iso _ _).some⟩

/-- **An equivalence that carries the unit to the unit need not respect convolution**: exchange the
points `t` and `t ^ 2`. -/
theorem exists_unit_not_isConvolution (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ e : TorusDModule k ℤ ≌ TorusSatakeCat k ℤ,
      Nonempty (e.functor.obj (deltaModule 0) ≅ TorusSatakeCat.delta 0) ∧ ¬ IsConvolution e := by
  obtain ⟨c, hc⟩ := exists_fibrewise_equivalence k ℤ
  let p := cocharacterEquiv k ℤ
  let l := AddMonoidHom.id ℤ
  let σ : Equiv.Perm (TorusGrassmannianPoints k ℤ) := Equiv.swap (p l) (p (l + l))
  have ne {m : ℤ →+ ℤ} (h : m 1 ≠ 0) : 0 ≠ p m := fun e =>
    h (congrArg (fun m : ℤ →+ ℤ => m 1) (p.injective (e.symm.trans (map_zero p).symm)))
  have h0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (ne one_ne_zero) (ne two_ne_zero)
  have i := nonempty_permute_delta_iso hc σ 0
  rw [h0] at i
  refine ⟨_, i, fun h => ?_⟩
  have e := map_add_of_isConvolution hc h (p l) (p l)
  rw [← map_add, Equiv.swap_apply_right, Equiv.swap_apply_left, ← map_add] at e
  exact absurd (congrArg (fun m : ℤ →+ ℤ => m 1) (p.injective e)) (by decide)

end Permute

end StatementNotions.SatakeTorus.DModulesSanity

end
