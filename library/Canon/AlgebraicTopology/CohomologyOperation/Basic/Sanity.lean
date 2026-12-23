import Canon.AlgebraicTopology.CohomologyOperation.Basic
import Mathlib.Data.ZMod.Basic

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CohomologyOperationSanity

open SSet.SymmetricSpectrum

/-- `H⁰(X, A; 𝔽₂)` of a pair of discrete spaces `A → X`, the functions `X → 𝔽₂` vanishing
on the image of `A`. -/
def discreteH0 : (Arrow Type)ᵒᵖ ⥤ Type where
  obj f := {φ : f.unop.right → Bool // ∀ a, φ (f.unop.hom a) = false}
  map ψ := TypeCat.ofHom fun s => ⟨fun x => s.1 (ψ.unop.right x), fun a =>
    (congrArg s.1 (ConcreteCategory.congr_hom (Arrow.w ψ.unop) a)).symm.trans (s.2 _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `S⁰ = {false, true}` based at `false`. -/
def boolPointed : Under (PUnit.{1} : Type) := Under.mk (TypeCat.ofHom fun _ => false)

/-- `Ẽ⁰(S⁰) = E⁰(S⁰, ∗)`, not `E⁰(S⁰, S⁰) = 0`: for `H⁰(−; 𝔽₂)` of discrete pairs it contains both
`0` and the indicator of the non-base point. -/
theorem reducedCohomology_boolPointed_nontrivial :
    Nontrivial ((AlgebraicTopology.reducedCohomology (PUnit.{1} : Type) discreteH0).obj
      (op boolPointed)) :=
  ⟨⟨Subtype.mk (fun _ => false) fun _ => rfl, Subtype.mk id fun _ => rfl,
    fun h => Bool.false_ne_true (congrFun (congrArg Subtype.val h) true)⟩⟩

/-- The constant graded theory `E^k = ZMod k.toNat` (`E⁰ = ℤ`, `E² = ℤ/2`). -/
def constTheory : ℤ → (Discrete PUnit.{1})ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  fun k => (Functor.const _).obj (AddCommGrpCat.of (ZMod k.toNat))

/-- An operation of type `0`, degree `0` on `constTheory`, as a function `ℤ → ℤ`. -/
def asFun (θ : AlgebraicTopology.CohomologyOperation constTheory constTheory 0 0) : ℤ → ℤ :=
  fun x => θ.app (op ⟨PUnit.unit⟩) x

/-- Cohomology operations need not be additive: squaring on `E⁰ = ℤ` is one. -/
theorem exists_nonadditive_cohomologyOperation :
    ∃ θ : AlgebraicTopology.CohomologyOperation constTheory constTheory 0 0,
      asFun θ (1 + 1) ≠ asFun θ 1 + asFun θ 1 :=
  ⟨{ app _ := TypeCat.ofHom fun x : ℤ => x * x
     naturality _ _ _ := rfl },
    show ((1 : ℤ) + 1) * (1 + 1) ≠ 1 * 1 + 1 * 1 by decide⟩

/-- An operation of type `0`, degree `2` on `constTheory`, as a function `ℤ → ℤ/2`. -/
def asFunTwo (θ : AlgebraicTopology.CohomologyOperation constTheory constTheory 0 2) :
    ℤ → ZMod 2 :=
  fun x => θ.app (op ⟨PUnit.unit⟩) x

/-- The degree shifts the target to `E^{0+2} = ℤ/2`: reduction mod `2` is a non-zero operation. -/
theorem exists_degreeTwo_cohomologyOperation :
    ∃ θ : AlgebraicTopology.CohomologyOperation constTheory constTheory 0 2, asFunTwo θ 1 ≠ 0 :=
  ⟨{ app _ := TypeCat.ofHom fun x : ℤ => (x : ZMod 2)
     naturality _ _ _ := rfl }, show ((1 : ℤ) : ZMod 2) ≠ 0 by decide⟩

/-- Test (May, §19.1): if `E` vanishes on pairs `(Y, Y)` (as exactness forces), then `Ẽ(∗) = 0`
for the one-point based object `𝟙 T`. -/
theorem reducedCohomology_point_isZero {C : Type u} [Category.{v} C] (T : C)
    (E : (Arrow C)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (hE : ∀ Y : C, Limits.IsZero (E.obj (op (Arrow.mk (𝟙 Y))))) :
    Limits.IsZero ((AlgebraicTopology.reducedCohomology T E).obj (op (Under.mk (𝟙 T)))) :=
  hE T

/-- `H̃ⁿ(∗; A) = Hⁿ(∗, ∗; A)` has at most one element (it is the zero group). -/
theorem reducedCohomology_point_subsingleton (A : Type u) [AddCommGroup A] (n : ℕ) :
    Subsingleton ((PointedSSet.reducedCohomology A n).obj (op (Under.mk (𝟙 (𝟙_ SSet))))) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  congr 1
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  change 𝟙 (𝟙_ SSet) ▷ _ ≫ x = _ at hx
  change 𝟙 (𝟙_ SSet) ▷ _ ≫ y = _ at hy
  rw [MonoidalCategory.id_whiskerRight] at hx hy
  exact Subtype.ext (((Category.id_comp x).symm.trans hx).trans
    ((Category.id_comp y).symm.trans hy).symm)

/-- `Map((X, ∗), (Y, ∗))` at the basepoint arrow of `X` is `Map_∗(X, Y)`. -/
theorem relMappingSpace_arrowMk_hom (X Y : PointedSSet.{u}) :
    SSet.relMappingSpace (Arrow.mk X.hom) Y = PointedSSet.mappingSpaceObj X Y :=
  rfl

/-- The suspension commutes with transport along an equality of degrees. -/
theorem cohomologySuspension_eqToHom (A : Type u) [AddCommGroup A] (m k : ℕ) (h : m = k)
    (X : PointedSSet) (x : (PointedSSet.reducedCohomology A m).obj (op X)) :
    PointedSSet.cohomologySuspension A k X
        ((eqToHom (congrArg (PointedSSet.reducedCohomology A) h)).app (op X) x) =
      (eqToHom (congrArg (PointedSSet.reducedCohomology A) (congrArg (· + 1) h))).app
        (op X.smashCircle) (PointedSSet.cohomologySuspension A m X x) := by
  subst h
  rfl

/-- The identity family is a stable operation of type `(A, A)` and degree `0`. -/
theorem exists_identity_stableOperation (A : Type u) [AddCommGroup A] :
    ∃ s : PointedSSet.StableCohomologyOperation A A 0, ∀ n,
      s.τ n = eqToHom (congrArg (PointedSSet.reducedCohomology A) (zero_add n).symm) :=
  ⟨⟨fun n => eqToHom (congrArg (PointedSSet.reducedCohomology A) (zero_add n).symm),
    fun n X x => (cohomologySuspension_eqToHom A n (0 + n) (zero_add n).symm X x).symm⟩,
    fun _ => rfl⟩

/-- The suspension `[g] ↦ [σ ∘ (g ∧ S¹)]` sends the basepoint class `0` to `0`. -/
theorem cohomologySuspension_zero (A : Type u) [AddCommGroup A] (n : ℕ) (X : PointedSSet.{u}) :
    PointedSSet.cohomologySuspension A n X 0 = 0 := by
  have h0 : ∀ m (Y : PointedSSet.{u}), (0 : (PointedSSet.reducedCohomology A m).obj (op Y)) =
      SSet.π₀.mk (X := SSet.relMappingSpace (Arrow.mk Y.hom) ((eilenbergMacLane A).pointedLevel m)) 0 :=
    fun _ _ => rfl
  rw [h0, h0]
  refine (SSet.mapπ₀_mk (X := SSet.relMappingSpace (Arrow.mk X.hom) ((eilenbergMacLane A).pointedLevel n))
    ((eilenbergMacLane A).circleSuspension n X) 0).trans (congrArg SSet.π₀.mk (Subtype.ext ?_))
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun zs => ?_)
  obtain ⟨z, s⟩ := zs
  induction z using Quotient.ind with | _ p => ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((eilenbergMacLane A).σ_base n) k)
    ⟨PUnit.unit, p.2 0⟩
  have e1 : ((0 : (SSet.relMappingSpace (Arrow.mk X.hom) ((eilenbergMacLane A).pointedLevel n)) _⦋0⦌).1.app
      k ⟨p.1, s⟩) = ((eilenbergMacLane A).base n).app k PUnit.unit := rfl
  have e2 : ((0 : (SSet.relMappingSpace (Arrow.mk X.smashCircle.hom)
      ((eilenbergMacLane A).pointedLevel (n + 1))) _⦋0⦌).1.app k (⟦p⟧, s)) =
      ((eilenbergMacLane A).base (n + 1)).app k PUnit.unit := rfl
  change ((eilenbergMacLane A).σ n).app k
      ⟨(0 : (SSet.relMappingSpace (Arrow.mk X.hom) ((eilenbergMacLane A).pointedLevel n)) _⦋0⦌).1.app
        k ⟨p.1, s⟩, p.2 0⟩ = (0 : (SSet.relMappingSpace (Arrow.mk X.smashCircle.hom)
      ((eilenbergMacLane A).pointedLevel (n + 1))) _⦋0⦌).1.app k (⟦p⟧, s)
  rw [e1, e2]
  exact h

/-- Addition in `StOp(A, B, i)` is pointwise in `H̃ⁱ⁺ⁿ(X; B)`. -/
theorem stableCohomologyOperation_add_τ_app {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {i : ℕ} (s t : PointedSSet.StableCohomologyOperation A B i) (n : ℕ) (X : PointedSSet.{u})
    (x : (PointedSSet.reducedCohomology A n).obj (op X)) :
    ((s + t).τ n).app (op X) x = (s.τ n).app (op X) x + (t.τ n).app (op X) x :=
  rfl

/-- If `τₙ = 0` then `τₙ₊₁` kills every suspension class: stability relates `τₙ₊₁` to `τₙ` in every
degree `n`. -/
theorem stableCohomologyOperation_τ_succ_suspension_eq_zero {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] {i : ℕ} (s : PointedSSet.StableCohomologyOperation A B i) (n : ℕ)
    (h : ∀ (X : PointedSSet.{u}) (x : (PointedSSet.reducedCohomology A n).obj (op X)),
      (s.τ n).app (op X) x = 0)
    (X : PointedSSet.{u}) (x : (PointedSSet.reducedCohomology A n).obj (op X)) :
    (s.τ (n + 1)).app (op X.smashCircle) (PointedSSet.cohomologySuspension A n X x) = 0 := by
  rw [s.comm n X x, h X x]
  exact cohomologySuspension_zero B (i + n) X

/-- The identity of a symmetric spectrum is a degree-`0` map (`fₙ = id` up to `0 + n = n`). -/
theorem exists_identity_gradedHom (E : SSet.SymmetricSpectrum) :
    ∃ f : E.GradedHom E 0, ∀ n, f.app n = eqToHom (congrArg E.X (zero_add n).symm) := by
  have hb : ∀ m k (h : m = k), E.base m ≫ eqToHom (congrArg E.X h) = E.base k := by
    intro m k h; subst h; simp only [eqToHom_refl, Category.comp_id]
  have hσ : ∀ m k (h : m = k), E.σ m ≫ eqToHom (congrArg E.X (congrArg (· + 1) h)) =
      (eqToHom (congrArg E.X h) ▷ SSet.stdSimplex.obj ⟨1⟩) ≫ E.σ k := by
    intro m k h; subst h
    simp only [eqToHom_refl, Category.comp_id, id_whiskerRight, Category.id_comp]
  exact ⟨⟨fun n => eqToHom (congrArg E.X (zero_add n).symm),
    fun n => hb _ _ (zero_add n).symm, fun n => hσ n (0 + n) (zero_add n).symm⟩, fun _ => rfl⟩

/-- Postcomposition `relMappingSpacePost` preserves composition. -/
theorem relMappingSpacePost_comp {Y Y' Y'' : PointedSSet} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    SSet.relMappingSpacePost (f ≫ g) =
      SSet.relMappingSpacePost f ≫ SSet.relMappingSpacePost g := by
  ext
  rfl

/-- `ev(f)ₙ[g] = [fₙ ∘ g]`. -/
theorem evaluation_τ_app_mk {A B : Type u} [AddCommGroup A] [AddCommGroup B] {i : ℕ}
    (f : (eilenbergMacLane A).GradedHom (eilenbergMacLane B) i) (n : ℕ) (X : PointedSSet.{u})
    (g : (SSet.relMappingSpace (Arrow.mk X.hom) ((eilenbergMacLane A).pointedLevel n)) _⦋0⦌) :
    (f.evaluation.τ n).app (op X) (SSet.π₀.mk g) =
      SSet.π₀.mk (X := SSet.relMappingSpace (Arrow.mk X.hom) ((eilenbergMacLane B).pointedLevel (i + n)))
        ⟨g.1 ≫ f.app n, by
          have hg : X.hom ▷ _ ≫ g.1 = toUnit _ ≫ (eilenbergMacLane A).base n := g.2
          change X.hom ▷ _ ≫ g.1 ≫ f.app n = toUnit _ ≫ (eilenbergMacLane B).base (i + n)
          rw [reassoc_of% hg, f.base]⟩ :=
  rfl

/-- `ev(id) = id`: the evaluation of the identity degree-`0` map of `HA` is the identity family. -/
theorem evaluation_of_identity (A : Type u) [AddCommGroup A]
    (f : (eilenbergMacLane A).GradedHom (eilenbergMacLane A) 0)
    (hf : ∀ n, f.app n = eqToHom (congrArg (eilenbergMacLane A).X (zero_add n).symm)) (n : ℕ) :
    f.evaluation.τ n = eqToHom (congrArg (PointedSSet.reducedCohomology A) (zero_add n).symm) := by
  have key : ∀ k (h : n = k) (a : (eilenbergMacLane A).X n ⟶ (eilenbergMacLane A).X k)
      (ha : (eilenbergMacLane A).base n ≫ a = (eilenbergMacLane A).base k),
      a = eqToHom (congrArg (eilenbergMacLane A).X h) →
      (Functor.whiskerLeft (Under.toArrow (𝟙_ SSet.{u})).op (Functor.whiskerRight
        (SSet.relMappingSpacePost (Under.homMk a ha)) SSet.π₀Functor) :
          PointedSSet.reducedCohomology A n ⟶ PointedSSet.reducedCohomology A k) =
        eqToHom (congrArg (PointedSSet.reducedCohomology A) h) := by
    rintro k rfl a ha rfl
    refine NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  exact key (0 + n) (zero_add n).symm (f.app n) (f.base n) (hf n)

namespace Mod2

section

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The coefficient change `A[K] → B[K]`, `Σ aᵢ xᵢ ↦ Σ φ(aᵢ) xᵢ`. -/
noncomputable def coeffMap (φ : A →+ B) (K : Type u) (k₀ : K) :
    ReducedLinearization A K k₀ →+ ReducedLinearization B K k₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapRange.addMonoidHom φ) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ a, by
      rw [Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.singleAddHom_apply, Finsupp.mapRange_single]⟩)

/-- The levelwise map `A[Sⁿ] → B[Sⁿ]` of Eilenberg–MacLane spectra. -/
noncomputable def levelMap (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).X n ⟶ (eilenbergMacLane B).X n where
  app k := TypeCat.ofHom (coeffMap φ _ _)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_mapRange _ F φ φ.map_zero φ.map_add).symm

/-- The levelwise map is pointed. -/
theorem levelMap_base (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).base n ≫ levelMap φ n = (eilenbergMacLane B).base n :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg QuotientAddGroup.mk (Finsupp.mapRange_zero (f := φ) (hf := φ.map_zero)))

/-- The levelwise map commutes with the structure maps. -/
theorem levelMap_σ (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).σ n ≫ levelMap φ (n + 1) =
      (levelMap φ n ▷ Δ[1]) ≫ (eilenbergMacLane B).σ n :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_mapRange _ F φ φ.map_zero φ.map_add).symm)

/-- The components `A[Sⁿ] → B[S^{0+n}]` of the coefficient change. -/
noncomputable def coeffApp (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).X n ⟶ (eilenbergMacLane B).X (0 + n) :=
  levelMap φ n ≫ eqToHom (congrArg (eilenbergMacLane B).X (zero_add n).symm)

/-- The components `coeffApp` are pointed. -/
theorem coeffApp_base (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).base n ≫ coeffApp φ n = (eilenbergMacLane B).base (0 + n) := by
  have hb : ∀ m k (h : m = k), (eilenbergMacLane B).base m ≫
      eqToHom (congrArg (eilenbergMacLane B).X h) = (eilenbergMacLane B).base k := by
    intro m k h; subst h; simp only [eqToHom_refl, Category.comp_id]
  rw [coeffApp, reassoc_of% (levelMap_base φ n)]
  exact hb _ _ (zero_add n).symm

/-- The components `coeffApp` commute with the structure maps. -/
theorem coeffApp_σ (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).σ n ≫ coeffApp φ (n + 1) =
      (coeffApp φ n ▷ Δ[1]) ≫ (eilenbergMacLane B).σ (0 + n) := by
  have hσ : ∀ m k (h : m = k), (eilenbergMacLane B).σ m ≫
      eqToHom (congrArg (eilenbergMacLane B).X (congrArg (· + 1) h)) =
      (eqToHom (congrArg (eilenbergMacLane B).X h) ▷ Δ[1]) ≫ (eilenbergMacLane B).σ k := by
    intro m k h; subst h
    simp only [eqToHom_refl, Category.comp_id, id_whiskerRight, Category.id_comp]
  rw [coeffApp, coeffApp, reassoc_of% (levelMap_σ φ n), comp_whiskerRight, Category.assoc,
    ← hσ n (0 + n) (zero_add n).symm]

end

/-- The reduction map on generators: `a · v ∈ ℤ[Sⁿ]` goes to `(a mod 2) · v ∈ 𝔽₂[Sⁿ]`. -/
theorem levelMap_of (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : ℤ)
    (v : (sphereSpectrum.{0}.X n).obj k) :
    (levelMap (Int.castAddHom (ZMod 2)) n).app k (ReducedLinearization.of ℤ
        ((sphereSpectrum.{0}.X n).obj k) ((sphereSpectrum.{0}.base n).app k PUnit.unit) a v) =
      ReducedLinearization.of (ZMod 2) ((sphereSpectrum.{0}.X n).obj k)
        ((sphereSpectrum.{0}.base n).app k PUnit.unit) (a : ZMod 2) v :=
  congrArg QuotientAddGroup.mk
    (Finsupp.mapRange_single (hf := map_zero (Int.castAddHom (ZMod 2))))

/-- `1 · v ≠ 0` in `𝔽₂[K]` for `v` not the basepoint. -/
theorem of_one_ne_zero {K : Type u} {k₀ v : K} (hv : v ≠ k₀) :
    ReducedLinearization.of (ZMod 2) K k₀ 1 v ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
  have h1 := congrArg (fun F : K →₀ ZMod 2 => F v) ha
  rw [Finsupp.singleAddHom_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv] at h1
  exact zero_ne_one h1

/-- The non-base `0`-simplex of `S⁰`, the empty interior tuple. -/
def sphereZeroPt : (sphereSpectrum.{0}.X 0).obj (op ⦋0⦌) :=
  some ⟨Fin.elim0, fun i => i.elim0⟩

/-- The generator `1 · v ∈ ℤ[S⁰]₀` at the non-base vertex `v` of `S⁰`. -/
noncomputable def intGenerator : ((eilenbergMacLane ℤ).X 0).obj (op ⦋0⦌) :=
  ReducedLinearization.of ℤ _ ((sphereSpectrum.{0}.base 0).app _ PUnit.unit) 1 sphereZeroPt

/-- `S⁰` is discrete: every simplicial operator acts on `Option (OpenCube 0 k)` by
keeping `none` and the unique non-base simplex. -/
theorem sphereZero_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (s : (sphereSpectrum.{0}.X 0).obj k) :
    (sphereSpectrum.{0}.X 0).map θ s =
      s.map fun _ => (⟨Fin.elim0, fun i => i.elim0⟩ : SSet.OpenCube.{0} 0 k') := by
  cases s with
  | none => rfl
  | some v =>
    change SSet.OpenCube.normalize.{0} (n := 0) (k := k')
      (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)) = _
    rw [SSet.OpenCube.normalize, dif_pos fun i : Fin 0 => i.elim0]
    exact congrArg Option.some (Subtype.ext (funext fun i : Fin 0 => i.elim0))

/-- In `B[S⁰]` the two faces of a `1`-simplex agree. -/
theorem emZero_δ_eq {B : Type} [AddCommGroup B] (y : ((eilenbergMacLane B).X 0) _⦋1⦌) :
    ((eilenbergMacLane B).X 0).δ 1 y = ((eilenbergMacLane B).X 0).δ 0 y := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact congrArg QuotientAddGroup.mk (congrArg (Finsupp.mapDomain · F) (funext fun s =>
    (sphereZero_map _ s).trans (sphereZero_map _ s).symm))

/-- The value of a vertex `g : L × Δ[0] → B[S⁰]` of a mapping space at `(x, ∗)`. -/
def evalVertex {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌)
    (g : (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) _⦋0⦌) :
    ((eilenbergMacLane B).X 0) _⦋0⦌ :=
  g.1.app _ (x, SSet.stdSimplex.const 0 0 _)

/-- `evalVertex` is constant along edges, since `B[S⁰]` is discrete. -/
theorem evalVertex_edge {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌)
    {g₀ g₁ : (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) _⦋0⦌}
    (e : SSet.Edge g₀ g₁) : evalVertex f x g₀ = evalVertex f x g₁ := by
  refine (congrArg (evalVertex f x) e.src_eq.symm).trans
    (Eq.trans ?_ (congrArg (evalVertex f x) e.tgt_eq))
  have key : ∀ i : Fin 2, e.edge.1.app _ (x, (SSet.stdSimplex.map (SimplexCategory.δ i)).app _
      (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = ((eilenbergMacLane B).X 0).δ i
        (e.edge.1.app _ (f.right.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
    intro i
    refine Eq.trans (congrArg (e.edge.1.app _) ?_) (NatTrans.naturality_apply e.edge.1 _ _)
    refine Prod.ext ?_ ?_
    · fin_cases i
      · exact (SSet.δ_comp_σ_self_apply (0 : Fin 1) x).symm
      · exact (SSet.δ_comp_σ_succ_apply (0 : Fin 1) x).symm
    · ext j : 1
      fin_cases j
      rfl
  exact (key 1).trans ((emZero_δ_eq _).trans (key 0).symm)

/-- `H̃⁰(−; B) → B[S⁰]₀`, `[g] ↦ g(x, ∗)`, well defined on components. -/
noncomputable def evalClass {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌) :
    SSet.π₀ (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) →
      ((eilenbergMacLane B).X 0) _⦋0⦌ :=
  SSet.π₀.lift (evalVertex f x) fun _ _ e => evalVertex_edge f x e

/-- The based simplicial set `ℤ[S⁰]`, level `0` of `Hℤ`. -/
noncomputable abbrev intLevelZero : PointedSSet.{0} := (eilenbergMacLane ℤ).pointedLevel 0

/-- The tautological class `ι ∈ H̃⁰(ℤ[S⁰]; ℤ)`, represented by the projection
`ℤ[S⁰] × Δ[0] → ℤ[S⁰]`. -/
noncomputable def tautologicalVertex :
    (SSet.relMappingSpace (Arrow.mk intLevelZero.hom)
      ((eilenbergMacLane ℤ).pointedLevel 0)) _⦋0⦌ :=
  ⟨CartesianMonoidalCategory.fst _ _, by
    change intLevelZero.hom ▷ _ ≫ CartesianMonoidalCategory.fst _ _ =
      CartesianMonoidalCategory.toUnit _ ≫ intLevelZero.hom
    rw [CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.toUnit _)]⟩

end Mod2

/-- The reduction map `Hℤ → H(ℤ/2)` of Eilenberg–MacLane spectra, a degree-`0` map: levelwise
`ℤ[Sⁿ] → 𝔽₂[Sⁿ]`, `Σ aᵢ vᵢ ↦ Σ (aᵢ mod 2) vᵢ`, induced by `ℤ → ℤ/2`. Not the basepoint map:
`mod2GradedHom_prepWitness_app_zero_ne_zero`.
Catalogue: ht-con-evaluation-map-from-graded-morphisms-of-eilenberg-maclane-sp. -/
noncomputable def mod2GradedHom_prepWitness :
    (eilenbergMacLane ℤ).GradedHom (eilenbergMacLane (ZMod 2)) 0 where
  app := Mod2.coeffApp (Int.castAddHom (ZMod 2))
  base := Mod2.coeffApp_base (Int.castAddHom (ZMod 2))
  σ := Mod2.coeffApp_σ (Int.castAddHom (ZMod 2))

/-- The stable cohomology operation ⸢reduction mod `2`⸣, `H̃ⁿ(−; ℤ) → H̃ⁿ(−; ℤ/2)`, of type
`(ℤ, ℤ/2)` and degree `0`: the evaluation of the reduction map `Hℤ → H(ℤ/2)`. Non-zero:
`mod2Op_prepWitness_τ_zero_ne_zero`.
Catalogue: ht-def-stable-cohomology-operation-3. -/
noncomputable def mod2Op_prepWitness : PointedSSet.StableCohomologyOperation ℤ (ZMod 2) 0 :=
  mod2GradedHom_prepWitness.evaluation

/-- The reduction map is not the basepoint map: at level `0` it sends the generator
`1 · v ∈ ℤ[S⁰]` to `1 · v ≠ 0` in `𝔽₂[S⁰]`. -/
theorem mod2GradedHom_prepWitness_app_zero_ne_zero :
    (mod2GradedHom_prepWitness.app 0).app (op ⦋0⦌) Mod2.intGenerator ≠ 0 := by
  have h := Mod2.levelMap_of 0 (op ⦋0⦌) 1 Mod2.sphereZeroPt
  change (Mod2.levelMap (Int.castAddHom (ZMod 2)) 0).app (op ⦋0⦌) Mod2.intGenerator ≠ 0
  rw [Mod2.intGenerator, h]
  exact Mod2.of_one_ne_zero (Option.some_ne_none _)

/-- Reduction mod `2` is a non-zero stable operation: it sends the tautological class
`ι ∈ H̃⁰(ℤ[S⁰]; ℤ)` to a non-zero class of `H̃⁰(ℤ[S⁰]; ℤ/2)`. -/
theorem mod2Op_prepWitness_τ_zero_ne_zero :
    (mod2Op_prepWitness.τ 0).app (op Mod2.intLevelZero)
      (SSet.π₀.mk Mod2.tautologicalVertex) ≠ 0 := by
  intro h
  have h1 := congrArg (Mod2.evalClass (B := ZMod 2) (Arrow.mk Mod2.intLevelZero.hom)
    Mod2.intGenerator) h
  change (mod2GradedHom_prepWitness.app 0).app (op ⦋0⦌) Mod2.intGenerator =
    ((eilenbergMacLane (ZMod 2)).base 0).app _ PUnit.unit at h1
  exact mod2GradedHom_prepWitness_app_zero_ne_zero h1

/-- The coefficient change `A[Sⁿ] → B[Sⁿ]` of any `φ : A →+ B` (levelwise pointed maps commuting
with the structure maps) is a degree-`0` map `HA → HB`; no levelwise injectivity is asked (the
reduction `ℤ[Sⁿ] → 𝔽₂[Sⁿ]` is not injective). Catches a `GradedHom` with an extra field.
Catalogue: ht-con-evaluation-map-from-graded-morphisms-of-eilenberg-maclane-sp. -/
theorem coeffGradedHom_app {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (n : ℕ) :
    ({ app := Mod2.coeffApp φ, base := Mod2.coeffApp_base φ, σ := Mod2.coeffApp_σ φ } :
      (eilenbergMacLane A).GradedHom (eilenbergMacLane B) 0).app n = Mod2.coeffApp φ n :=
  rfl

/-- The constant graded theory `E^k = ℤ/2` on the one-object category. -/
def modTwoTheory : ℤ → (Discrete PUnit.{1})ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  fun _ => (Functor.const _).obj (AddCommGrpCat.of (ZMod 2))

/-- An operation `E⁰ = ℤ → F⁰ = ℤ/2` from `constTheory` to `modTwoTheory`, as a function. -/
def asFunMod2 (θ : AlgebraicTopology.CohomologyOperation constTheory modTwoTheory 0 0) :
    ℤ → ZMod 2 :=
  fun x => θ.app (op ⟨PUnit.unit⟩) x

/-- Operations go between two possibly different theories: reduction `ℤ → ℤ/2` is a non-zero
operation from the `ℤ`-valued theory to the `ℤ/2`-valued one. Catches operations of a single
theory to itself.
Catalogue: ht-def-cohomology-operation-2. -/
theorem exists_reduction_cohomologyOperation :
    ∃ θ : AlgebraicTopology.CohomologyOperation constTheory modTwoTheory 0 0, asFunMod2 θ 1 ≠ 0 :=
  ⟨{ app _ := TypeCat.ofHom fun x : ℤ => (x : ZMod 2)
     naturality _ _ _ := rfl }, show ((1 : ℤ) : ZMod 2) ≠ 0 by simp⟩

/-- `StOp(A, B, i)` is a group: negation is pointwise in `H̃ⁱ⁺ⁿ(X; B)`. Catches a `StOp` carrying
only a commutative monoid structure.
Catalogue: ht-def-stable-cohomology-operation-3. -/
theorem stableCohomologyOperation_neg_τ_app {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {i : ℕ} (s : PointedSSet.StableCohomologyOperation A B i) (n : ℕ) (X : PointedSSet.{u})
    (x : (PointedSSet.reducedCohomology A n).obj (op X)) :
    ((-s).τ n).app (op X) x = -((s.τ n).app (op X) x) :=
  rfl

end CohomologyOperationSanity
