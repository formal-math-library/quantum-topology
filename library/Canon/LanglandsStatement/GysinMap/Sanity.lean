import Canon.LanglandsStatement.GysinMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.CupGysin
import Canon.Lemmas.LanglandsStatement.FundamentalClassCodimension
import Canon.Lemmas.SatakeTheory.CohomologyNotions.GysinComposition
import Canon.Lemmas.SatakeTheory.CohomologyNotions.GysinPoints
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Tests of Gysin maps

In pure dimension the Gysin map of a class `γ` sends `x` to `γ · i_* x`, so the unit class goes to
`γ`. Gysin maps compose, and cup products obey the projection formula. The totalled map is the Gysin
map in each degree.

A closed immersion has a fundamental class in degree `c` exactly when its codimension is `c`
everywhere, and it is unique up to an automorphism of `O`. For one point of the affine line the
fundamental classes are those that are not zero, for more points there are others.
-/

namespace LanglandsStatement.GysinMapSanity

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
open ClassicalLanglands DirectSum

noncomputable section

attribute [local instance] SheafOfModules.hasExt

section General

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {i : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule i)]
  [PreservesFiniteColimits (pushforwardDModule i)] {c : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c)

/-- The Gysin map carries the component at dimension `n` of a class in `H^e`, pushed forward and
composed with the given class, to the component at dimension `n + c`. -/
theorem gysinMap_apply {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (x : (pointPushforward X e).obj M) (n : ℕ) {l m : ℕ} (hl : (l : ℤ) = n + e)
    (hm : (m : ℤ) = (n + c : ℕ) + e) (h : c + l = m) :
    ((gysinMap γ e).app M).hom x (n + c) ⟨m, hm⟩ = (gysinClassPart γ (n + c) n).comp
      ((x n ⟨l, hl⟩).mapExactFunctor (pushforwardDModule i)) h :=
  SatakeTheory.gysinMap_apply_component γ x n hl hm h

/-- Nothing goes to the components of `Y` of dimension less than `c`, nor to extensions of degree
less than `c`. -/
theorem gysinMap_apply_of_lt {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (x : (pointPushforward X e).obj M) {p : ℕ} (m : { m : ℕ // (m : ℤ) = p + e })
    (h : p < c ∨ m.1 < c) : ((gysinMap γ e).app M).hom x p m = 0 := by
  let x' : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) := x
  change gysinPart γ e p M x' m = 0
  rw [gysinPart]
  split_ifs with hp
  · rw [LinearMap.comp_apply, gysinInDegree, LinearMap.pi_apply,
      dif_neg (h.resolve_left hp.not_gt).not_ge]
    rfl
  · rfl

section PureDimension

variable (d : ℕ) [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension (d + c) Y.hom]

/-- **In pure dimension the Gysin map sends `x` to `γ · i_* x`.** -/
theorem gysinMap_eq_comp {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ} {m n : ℕ}
    (hm : (m : ℤ) = d + e) (hn : (n : ℤ) = (d + c : ℕ) + e) (h : c + m = n)
    (x : Ext (structureModule X) M m) :
    SatakeTheory.pointPushforwardEquiv Y (d + c) ((pushforwardDModule i).obj M) hn
        (((gysinMap γ e).app M).hom ((SatakeTheory.pointPushforwardEquiv X d M hm).symm x)) =
      γ.comp (x.mapExactFunctor (pushforwardDModule i)) h :=
  SatakeTheory.pointPushforwardEquiv_gysinMap γ d hm hn h x

/-- **The Gysin map sends the unit class to the class itself.** -/
theorem gysinMap_unitClass :
    SatakeTheory.pointPushforwardEquiv Y (d + c) ((pushforwardDModule i).obj (structureModule X))
      (m := c) (by push_cast; omega)
      (((gysinMap γ (-d)).app (structureModule X)).hom (SatakeTheory.unitClass X d)) = γ :=
  SatakeTheory.gysinMap_unitClass γ d

end PureDimension

/-- **Along an isomorphism, and whenever `i_*` is an equivalence, the isomorphisms `O_Y ≅ i_* O_X`
are fundamental classes.** -/
theorem isFundamentalClass_mk₀ {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension d Y.hom] [(pushforwardDModule i).IsEquivalence]
    (g : structureModule Y ⟶ (pushforwardDModule i).obj (structureModule X)) [IsIso g] :
    IsFundamentalClass (Ext.mk₀ g) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  refine (SatakeTheory.isFundamentalClass_iff (c := 0) (Ext.mk₀ g) d).2 fun M =>
    ⟨fun m n h => ?_, fun n hn => absurd hn n.not_lt_zero⟩
  obtain rfl : m = n := by omega
  let f : Ext ((pushforwardDModule i).obj (structureModule X)) ((pushforwardDModule i).obj M) m →
      Ext (structureModule Y) ((pushforwardDModule i).obj M) m :=
    fun z => (Ext.mk₀ g).comp z (zero_add m)
  have hf : Function.Bijective f := Function.bijective_iff_has_inverse.2
    ⟨fun z => (Ext.mk₀ (inv g)).comp z (zero_add m), fun z => by simp [f], fun z => by simp [f]⟩
  exact hf.comp ((pushforwardDModule i).mapExt_bijective_of_preservesInjectiveObjects
    (structureModule X) M m)

/-- In each degree the totalled map is the Gysin map. -/
theorem totalGysinMap_lof (e : ℤ) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (x : (pointPushforward X e).obj M) :
    ((totalGysinMap γ).app M).hom
        (lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x) =
      lof k ℤ (fun e => ((pointPushforward Y e).obj ((pushforwardDModule i).obj M) : Type u)) e
        (((gysinMap γ e).app M).hom x) :=
  DirectSum.lmap_lof (fun e => ((gysinMap γ e).app M).hom) e x

/-- The totalled map keeps the degree. -/
theorem totalGysinMap_mem (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    (z : (totalPointPushforward X).obj M) (hz : z ∈ (totalPointPushforwardGrading X).part M e) :
    ((totalGysinMap γ).app M).hom z ∈
      (totalPointPushforwardGrading Y).part ((pushforwardDModule i).obj M) e := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨((gysinMap γ e).app M).hom y, (totalGysinMap_lof γ e M y).symm⟩

/-- For a fundamental class it is bijective. -/
theorem bijective_totalGysinMap {γ} (hγ : IsFundamentalClass γ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((totalGysinMap (i := i) (c := c) γ).app M).hom :=
  ⟨(DirectSum.lmap_injective fun e => ((gysinMap γ e).app M).hom).2 fun e => (hγ e M).1,
    (DirectSum.lmap_surjective fun e => ((gysinMap γ e).app M).hom).2 fun e => (hγ e M).2⟩

/-- In particular for the isomorphisms `O_Y ≅ i_* O_X` of `isFundamentalClass_mk₀`. -/
theorem bijective_totalGysinMap_mk₀ {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension d Y.hom] [(pushforwardDModule i).IsEquivalence]
    (g : structureModule Y ⟶ (pushforwardDModule i).obj (structureModule X)) [IsIso g]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((totalGysinMap (Ext.mk₀ g)).app M).hom :=
  bijective_totalGysinMap (isFundamentalClass_mk₀ (d := d) g) M

/-- The zero class is not fundamental, unless `X` is empty. -/
theorem not_isFundamentalClass_zero [Nonempty X.left] : ¬ IsFundamentalClass
    (0 : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X.left›
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_dimensionLocus X).ge (TopologicalSpace.Opens.mem_top x))
  refine LanglandsSatake.not_isZero_structureModuleOfDim
    (fun h0 => (h0 ▸ hn : x ∈ (⊥ : X.left.Opens))) ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (Ext.mk₀_bijective _ _).1 ((LanglandsSatake.bijective_parts_of_isFundamentalClass i h n _
    (add_zero c)).1 (by simp [gysinClassPart]))

omit [CharZero k] in
/-- Endomorphisms of `O` commute with the classes of de Rham cohomology. -/
theorem comp_mk₀_comm {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {a : ℕ}
    (c : Ext (structureModule Z) (structureModule Z) a)
    (f : structureModule Z ⟶ structureModule Z) :
    c.comp (Ext.mk₀ f) (add_zero a) = (Ext.mk₀ f).comp c (zero_add a) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Z)
  obtain ⟨θ, rfl⟩ := LanglandsSatake.exists_natTrans_app_structureModule f
  exact SatakeTheory.comp_app_eq_app_comp θ c

/-- **The projection formula** `i_*(c_X ∪ x) = c_Y ∪ i_* x` for classes of degree two that agree
along `i`. -/
theorem pointPushforwardCup_comp_totalGysinMap (cX : Ext (structureModule X) (structureModule X) 2)
    (cY : Ext (structureModule Y) (structureModule Y) 2)
    (h : cY.comp γ (rfl : 2 + c = 2 + c) =
      γ.comp (cX.mapExactFunctor (pushforwardDModule i)) (add_comm c 2)) :
    pointPushforwardCup X cX ≫ totalGysinMap γ =
      totalGysinMap γ ≫ Functor.whiskerLeft (pushforwardDModule i) (pointPushforwardCup Y cY) :=
  LanglandsSatake.pointPushforwardCup_comp_totalGysinMap i γ cX cY fun p _ =>
    LanglandsSatake.classOfDim_comp_gysinClassPart i γ cX cY (comp_mk₀_comm cX) (comp_mk₀_comm cY) h
      p _

end General

section Composition

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z}
  [PreservesFiniteLimits (pushforwardDModule f)] [PreservesFiniteColimits (pushforwardDModule f)]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [PreservesFiniteLimits (pushforwardDModule (f ≫ g))]
  [PreservesFiniteColimits (pushforwardDModule (f ≫ g))]
  (φ : pushforwardDModule f ⋙ pushforwardDModule g ≅ pushforwardDModule (f ≫ g)) {b c : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule f).obj (structureModule X)) b)
  (δ : Ext (structureModule Z) ((pushforwardDModule g).obj (structureModule Y)) c)

/-- **Gysin maps compose**: in pure dimension, that of `δ · g_* γ` is that of `γ` followed by that
of `δ`. -/
theorem gysinMap_comp (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + b) Y.hom] [SmoothOfRelativeDimension (d + b + c) Z.hom] {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (x : (pointPushforward X e).obj M) :
    ((gysinMap ((δ.comp (γ.mapExactFunctor (pushforwardDModule g)) (add_comm c b)).comp
        (Ext.mk₀ (φ.hom.app (structureModule X))) (add_zero (b + c))) e).app M).hom x =
      ((pointPushforward Z e).map (φ.hom.app M)).hom
        (((gysinMap δ e).app ((pushforwardDModule f).obj M)).hom
          (((gysinMap γ e).app M).hom x)) :=
  SatakeTheory.gysinMap_gysinProduct φ γ δ d x

/-- So products of fundamental classes are fundamental. -/
theorem isFundamentalClass_comp (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + b) Y.hom] [SmoothOfRelativeDimension (d + b + c) Z.hom]
    (hγ : IsFundamentalClass γ) (hδ : IsFundamentalClass δ) :
    IsFundamentalClass ((δ.comp (γ.mapExactFunctor (pushforwardDModule g)) (add_comm c b)).comp
      (Ext.mk₀ (φ.hom.app (structureModule X))) (add_zero (b + c))) :=
  SatakeTheory.isFundamentalClass_gysinProduct φ hγ hδ d

/-- Classes `γ` and `δ` along morphisms `f` and `g` with exact direct images, of smooth schemes of
pure dimension `d`, `d + b` and `d + b + c`. -/
structure ComposableClasses (k : Type u) [Field k] [CharZero k] (d b c : ℕ) where
  (X Y Z : Over (Spec (CommRingCat.of k)))
  [smooth_X : Smooth X.hom]
  [smooth_Y : Smooth Y.hom]
  [smooth_Z : Smooth Z.hom]
  [dimension_X : SmoothOfRelativeDimension d X.hom]
  [dimension_Y : SmoothOfRelativeDimension (d + b) Y.hom]
  [dimension_Z : SmoothOfRelativeDimension (d + b + c) Z.hom]
  (f : X ⟶ Y)
  (g : Y ⟶ Z)
  [limits_f : PreservesFiniteLimits (pushforwardDModule f)]
  [colimits_f : PreservesFiniteColimits (pushforwardDModule f)]
  [limits_g : PreservesFiniteLimits (pushforwardDModule g)]
  [colimits_g : PreservesFiniteColimits (pushforwardDModule g)]
  [limits_fg : PreservesFiniteLimits (pushforwardDModule (f ≫ g))]
  [colimits_fg : PreservesFiniteColimits (pushforwardDModule (f ≫ g))]
  φ : pushforwardDModule f ⋙ pushforwardDModule g ≅ pushforwardDModule (f ≫ g)
  γ : Ext (structureModule Y) ((pushforwardDModule f).obj (structureModule X)) b
  δ : Ext (structureModule Z) ((pushforwardDModule g).obj (structureModule Y)) c

namespace ComposableClasses

attribute [local instance] smooth_X smooth_Y smooth_Z dimension_X dimension_Y dimension_Z limits_f
  colimits_f limits_g colimits_g limits_fg colimits_fg

variable {d : ℕ} (S : ComposableClasses k d b c)

/-- The product `δ · g_* γ`, a class along `f ≫ g`. -/
def product : Ext (structureModule S.Z)
    ((pushforwardDModule (S.f ≫ S.g)).obj (structureModule S.X)) (b + c) :=
  (S.δ.comp (S.γ.mapExactFunctor (pushforwardDModule S.g)) (add_comm c b)).comp
    (Ext.mk₀ (S.φ.hom.app (structureModule S.X))) (add_zero (b + c))

/-- The Gysin map of the product is that of `γ` followed by that of `δ`. -/
theorem gysinMap_product {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf S.X)}
    (x : (pointPushforward S.X e).obj M) : ((gysinMap S.product e).app M).hom x =
      ((pointPushforward S.Z e).map (S.φ.hom.app M)).hom
        (((gysinMap S.δ e).app _).hom (((gysinMap S.γ e).app M).hom x)) :=
  gysinMap_comp S.φ S.γ S.δ d x

/-- The product of fundamental classes is fundamental. -/
theorem isFundamentalClass_product (hγ : IsFundamentalClass S.γ) (hδ : IsFundamentalClass S.δ) :
    IsFundamentalClass S.product :=
  isFundamentalClass_comp S.φ S.γ S.δ d hγ hδ

end ComposableClasses

end Composition

section ClosedImmersion

attribute [local instance] preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] (i : X ⟶ Y)
  [IsClosedImmersion i.left] {c : ℕ}

/-- **A closed immersion has a fundamental class in degree `c` exactly when its codimension is `c`**
everywhere: the components of dimension `n` of `X` lie on components of dimension `n + c` of `Y`. -/
theorem exists_isFundamentalClass_iff [IsAlgClosed k] :
    (∃ γ : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c,
      IsFundamentalClass γ) ↔ ∀ n, dimensionLocus X n ≤ i.left ⁻¹ᵁ dimensionLocus Y (n + c) :=
  ⟨fun ⟨_, hγ⟩ n => dimensionLocus_le_of_isFundamentalClass i hγ n,
    LanglandsSatake.exists_isFundamentalClass i⟩

/-- **Two fundamental classes differ by an automorphism of `O_X`**, on each component a non-zero
multiple. -/
theorem exists_iso_of_isFundamentalClass
    {γ γ' : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (hγ' : IsFundamentalClass γ') :
    ∃ a : structureModule X ≅ structureModule X,
      γ' = γ.comp (Ext.mk₀ ((pushforwardDModule i).map a.hom)) (add_zero c) :=
  LanglandsSatake.exists_iso_of_isFundamentalClass i
    (fun n => dimensionLocus_le_of_isFundamentalClass i hγ n) hγ hγ'

end ClosedImmersion

section Points

attribute [local instance] preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion

open SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- For one point of the affine line the fundamental classes are those that are not zero. -/
theorem isFundamentalClass_iff_ne_zero (a : Fin 1 ↪ k) (γ : Ext (structureModule (affineLineOver k))
    ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1) :
    IsFundamentalClass γ ↔ γ ≠ 0 :=
  isFundamentalClass_pointInLine_iff a γ

/-- So each class that is not zero identifies the cohomology of every module on the point with that
of its direct image. -/
theorem bijective_totalGysinMap_of_ne_zero (a : Fin 1 ↪ k)
    {γ : Ext (structureModule (affineLineOver k))
      ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1} (hγ : γ ≠ 0)
    (M : SheafOfModules (differentialOperatorSheaf _)) :
    Function.Bijective ((totalGysinMap γ).app M).hom :=
  bijective_totalGysinMap ((isFundamentalClass_iff_ne_zero a γ).2 hγ) M

/-- **The cohomology of the delta module is the ground field**: over one point of the affine line it
is spanned by the image of the unit class. -/
theorem bijective_smul_gysinMap_unitClass (a : Fin 1 ↪ k)
    {γ : Ext (structureModule (affineLineOver k))
      ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1}
    (hγ : IsFundamentalClass γ) : Function.Bijective fun r : k =>
      r • ((gysinMap γ (-(0 : ℕ))).app (structureModule _)).hom (unitClass _ 0) :=
  have : IsDomain (Fin 1 → k) := (RingEquiv.piUnique fun _ : Fin 1 => k).toMulEquiv.isDomain k
  have : IrreducibleSpace (DifferentialOperatorSheafTests.specOver k (Fin 1 → k)).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Fin 1 → k)))
  SatakeTheory.bijective_smul_gysinMap_unitClass γ hγ 0

/-- For more points there is a class that is not zero and not fundamental. -/
theorem exists_ne_zero_and_not_isFundamentalClass {n : ℕ} [Nontrivial (Fin n)] (a : Fin n ↪ k) :
    ∃ γ : Ext (structureModule (affineLineOver k))
      ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1,
      γ ≠ 0 ∧ ¬ IsFundamentalClass γ :=
  SatakeTheory.exists_ne_zero_and_not_isFundamentalClass a

end Points

end

end LanglandsStatement.GysinMapSanity
