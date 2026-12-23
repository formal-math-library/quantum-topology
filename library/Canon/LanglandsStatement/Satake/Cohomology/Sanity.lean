import Canon.CategoryTheory.StableSystem.Descent.Sanity
import Canon.LanglandsStatement.CompactSupportDeRham.Sanity
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.LanglandsStatement.Satake.LoopPoint.Sanity
import Canon.LanglandsStatement.Satake.SchubertVariety.Sanity
import Canon.LanglandsStatement.Satake.WeightFunctor.Sanity
import Canon.LanglandsStatement.TotalPushforward.Sanity
import Canon.Lemmas.LanglandsSatake.CentralLines
import Canon.Lemmas.LanglandsSatake.Fibre.DeterminantGysin
import Canon.Lemmas.LanglandsSatake.Fibre.GysinRestriction
import Canon.Lemmas.LanglandsSatake.Pinning.CupComponent
import Canon.Lemmas.LanglandsSatake.Pinning.LowestDetection
import Canon.Lemmas.LanglandsSatake.Pinning.SeparatingPlace
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact
import Canon.Lemmas.LanglandsSatake.Semisimple.SystemWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightFunctorExact
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.TrivialGroupSystem
import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientRestriction
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Levels
import Canon.Lemmas.SatakeTheory.CohomologyNotions.WeightBridge
import Canon.Lemmas.SatakeTheory.PinningPart2.CupProduct.Levels
import Canon.SatakeTheory.GrassmannianClass

/-!
# Tests of cohomology on the Satake category

The cohomology is the colimit of the levels: every class comes from a level, agrees with its image
at the next, which for a fundamental class is its Gysin image, and whatever the classes given the
cohomology is the group of any level from the start on. So two choices of them give naturally
isomorphic functors on the objects that live from a level on, degree by degree. Classes keep their
degree, and the part of weight `l` lies in degree `⟨2ρ, l⟩`.

On a Satake module the subspaces of weight `l` are the spaces `F_l` and decompose the cohomology;
they give its filtrations by restriction to the boundaries of the semi-infinite orbits and by
support in the closures of the opposite orbits. In its degree each of them consists of the classes
that vanish on the closures of the other orbits, and of the classes with support in the closure of
the opposite orbit, for any choice of it. So the parts of weight `l` decompose the cohomology of an
object. The highest weight `μ` of `IC_μ` has a line, all of the degree `⟨2ρ, μ⟩`, the weights
in its orbit have as many dimensions as there are components of `S_l` in the closure of the orbit,
and the whole is a line exactly if `μ` is orthogonal to the roots. For `GL₂` the cohomology of
`IC_(1,0)` has the weights `(1, 0)` in degree `1` and `(0, 1)` in degree `-1`.

A family of classes commutes with the Gysin maps of fundamental classes exactly when each class is
the restriction of the next. The determinant classes do so for all choices of the Gysin maps, give a
class on the affine Grassmannian and act as that class does, nilpotently and in degree two. For the
trivial group they act as zero; for `GL₂` one of them does not kill the class of weight `(0, 1)`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DerivedGeometry ClassicalLanglands
open scoped DirectSum

namespace LanglandsStatement.Satake.CohomologyTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Germs

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, Category (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type*} [Category D]
  {k : Type u} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{u} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} (G : D ⥤ StableSystemCat R F)

/-- The germ of an element of a level, read on a composite with the descended functor. -/
abbrev germAt (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) (A : D) {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n) :
    (H n).obj (StableSystem.obj (G.obj A) n) →ₗ[k]
      (G ⋙ StableSystemCat.descend (R := R) H τ).obj A :=
  LanglandsSatake.levelPrecomp H τ G A hn

theorem germAt_succ (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n)
    (x : (H n).obj (StableSystem.obj (G.obj A) n)) :
    germAt G τ A (hn.trans n.le_succ) (((H (n + 1)).map (StableSystem.iso (G.obj A) n hn).hom).hom
        (((τ n).app (StableSystem.obj (G.obj A) n)).hom x)) = germAt G τ A hn x :=
  StableSystemCat.DescentTests.ofLevel_succ (R := R) (G.obj A) hn x

theorem bijective_germAt [∀ n, IsIso (τ n)] (A : D) {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n) : Function.Bijective (germAt G τ A hn) :=
  StableSystemCat.DescentTests.bijective_ofLevel (R := R) (G.obj A) hn

variable {ι : Type*} (g : ∀ n, (H n).Grading ι)
  (hg : ∀ n (Z : C n) (i : ι) (x : (H n).obj Z),
    x ∈ (g n).part Z i → ((τ n).app Z).hom x ∈ (g (n + 1)).part ((F n).obj Z) i)

theorem germAt_mem_part (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n) {i : ι}
    {x : (H n).obj (StableSystem.obj (G.obj A) n)}
    (hx : x ∈ (g n).part (StableSystem.obj (G.obj A) n) i) :
    germAt G τ A hn x ∈
      ((StableSystemCat.descendGrading (R := R) H τ g hg).precomp G).part A i :=
  (StableSystemCat.DescentTests.mem_descendGrading_iff (R := R) (hg := hg) (G.obj A)).2
    ⟨n, hn, x, hx, rfl⟩

theorem germsInPrecomp_le_part (A : D) (i : ι)
    (S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj A) n)))
    (h : ∀ n, S n ≤ (g n).part (StableSystem.obj (G.obj A) n) i) :
    StableSystemCat.germsInPrecomp H τ G A S ≤
      ((StableSystemCat.descendGrading (R := R) H τ g hg).precomp G).part A i :=
  Submodule.map_mono fun _ hy => hy.imp fun _ hm n hn => h n (hm n hn)

theorem germsInPrecomp_eq_part (A : D) (i : ι)
    (S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj A) n))) {m : ℕ}
    (h : ∀ n, m ≤ n → S n = (g n).part (StableSystem.obj (G.obj A) n) i) :
    StableSystemCat.germsInPrecomp H τ G A S =
      ((StableSystemCat.descendGrading (R := R) H τ g hg).precomp G).part A i :=
  le_antisymm
    (Submodule.map_mono fun _ ⟨m', hm⟩ => ⟨max m m', fun n hn =>
      (h n ((le_max_left _ _).trans hn)).le (hm n ((le_max_right _ _).trans hn))⟩)
    (Submodule.map_mono fun _ ⟨m', hm⟩ => ⟨max m m', fun n hn =>
      (h n ((le_max_left _ _).trans hn)).ge (hm n ((le_max_right _ _).trans hn))⟩)

theorem germsInPrecomp_eq_bot (A : D)
    (S : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj A) n))) {m : ℕ}
    (h : ∀ n, m ≤ n → S n = ⊥) : StableSystemCat.germsInPrecomp H τ G A S = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m', hm⟩ := StableSystemCat.mk_mem_germsIn_iff.1 hz
  exact StableSystemCat.germ_eq_zero_iff.2 ⟨max m m', fun n hn =>
    (Submodule.mem_bot k).1 (h n ((le_max_left _ _).trans hn) ▸ hm n ((le_max_right _ _).trans hn))⟩

variable {η : ∀ n, H n ⟶ H n}
  (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))

theorem descendMap_germAt (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n)
    (x : (H n).obj (StableSystem.obj (G.obj A) n)) :
    ((Functor.whiskerLeft G (StableSystemCat.descendMap (R := R) η hη)).app A).hom
        (germAt G τ A hn x) = germAt G τ A hn (((η n).app _).hom x) :=
  StableSystemCat.DescentTests.descendMap_ofLevel (R := R) (hη := hη) (G.obj A) hn x

end Germs

section Transport

variable {R : Type*} [Ring R] {C : Type*} [Category C] {K K' : C ⥤ ModuleCat R} (hK : K = K')
  {A : C} {M N : ModuleCat R} {l : M →ₗ[R] K.obj A} {l' : M →ₗ[R] K'.obj A} (hl : HEq l l')

include hK hl

/-- A bijective map stays so in an equal functor. -/
theorem bijective_of_heq (h : Function.Bijective l') : Function.Bijective l := by
  subst hK
  exact eq_of_heq hl ▸ h

/-- An equation between values stays true in an equal functor. -/
theorem apply_eq_of_heq {m : N →ₗ[R] K.obj A} {m' : N →ₗ[R] K'.obj A} (hm : HEq m m') {x : M}
    {y : N} (h : l' x = m' y) : l x = m y := by
  subst hK
  rw [eq_of_heq hl, eq_of_heq hm]
  exact h

/-- The action of an endomorphism stays the same on an equal functor. -/
theorem app_apply_eq_of_heq {η : K ⟶ K} {η' : K' ⟶ K'} (hη : HEq η η') {x y : M}
    (h : (η'.app A).hom (l' x) = l' y) : (η.app A).hom (l x) = l y := by
  subst hK
  rw [eq_of_heq hl, eq_of_heq hη]
  exact h

omit hK hl in
/-- The parts of a grading stay the same on an equal functor. -/
theorem mem_part_of_heq {R : Type*} [CommRing R] {C : Type*} [Category C] {K K' : C ⥤ ModuleCat R}
    (hK : K = K') {A : C} {M : ModuleCat R} {l : M →ₗ[R] K.obj A} {l' : M →ₗ[R] K'.obj A}
    (hl : HEq l l') {ι : Type*} {g : K.Grading ι} {g' : K'.Grading ι} (hg : HEq g g') {x : M}
    {i : ι} (h : l' x ∈ g'.part A i) : l x ∈ g.part A i := by
  subst hK
  rw [eq_of_heq hl, eq_of_heq hg]
  exact h

omit hK hl in
/-- A comparison with a part of a grading stays true in an equal functor. -/
theorem part_of_heq {R : Type*} [CommRing R] {C : Type*} [Category C] {K K' : C ⥤ ModuleCat R}
    (hK : K = K') {A : C} {ι : Type*} {g : K.Grading ι} {g' : K'.Grading ι} (hg : HEq g g')
    {S : Submodule R (K.obj A)} {S' : Submodule R (K'.obj A)} (hS : HEq S S') (i : ι) :
    (S' ≤ g'.part A i → S ≤ g.part A i) ∧ (S' = g'.part A i → S = g.part A i) ∧
      (S' = ⊥ → S = ⊥) := by
  subst hK
  rw [eq_of_heq hg, eq_of_heq hS]
  exact ⟨id, id, id⟩

end Transport

section Zero

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {i : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule i)]
  [PreservesFiniteColimits (pushforwardDModule i)]

/-- The cup product with the class zero is zero. -/
theorem pointPushforwardCup_zero (a : ℕ) :
    pointPushforwardCup X (0 : Ext (structureModule X) (structureModule X) a) = 0 := by
  have h : ∀ (n : ℕ) (i j : ℤ) (hij : i + a = j)
      (M : SheafOfModules.{u} (differentialOperatorSheaf X)),
      cupInDegree X (classOfDim X (0 : Ext (structureModule X) (structureModule X) a) n) i j hij M
        = 0 := by
    intro n i j hij M
    have hz : classOfDim X (0 : Ext (structureModule X) (structureModule X) a) n = 0 := by
      simp [classOfDim]
    rw [hz]
    refine LinearMap.ext fun x => funext fun m => ?_
    simp only [cupInDegree, LinearMap.pi_apply]
    split_ifs
    · simp [Ext.precompOfLinear, Ext.bilinearCompOfLinear]
    · rfl
  refine NatTrans.ext (funext fun M => ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e =>
    LinearMap.ext fun x => ?_))
  refine (TotalPushforwardSanity.pointPushforwardCup_lof _ _ M e x).trans ?_
  refine ((congrArg _ (funext fun n => ?_)).trans (map_zero _)).trans rfl
  rw [h]
  rfl

/-- The cup product with a class of degree `a` raises degrees by `a`. -/
theorem pointPushforwardCup_mem_part {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {e : ℤ}
    {x : (totalPointPushforward X).obj M}
    (hx : x ∈ (totalPointPushforwardGrading X).part M e) :
    ((pointPushforwardCup X c).app M).hom x ∈
      (totalPointPushforwardGrading X).part M (e + a) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (TotalPushforwardSanity.pointPushforwardCup_lof X c M e y).symm⟩

/-- The Gysin map of a fundamental class is not zero on a non-zero element. -/
theorem totalGysinMap_ne_zero {c : ℕ}
    {g : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c}
    (hg : IsFundamentalClass g) {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ}
    {x : (pointPushforward X e).obj M} (hx : x ≠ 0) : totalGysinMap g ≠ 0 := fun h => by
  have h1 : DirectSum.lmap (fun e => ((gysinMap g e).app M).hom)
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h M)) _
  rw [DirectSum.lmap_lof] at h1
  exact hx ((hg e M).1 ((DirectSum.of_injective e (h1.trans (map_zero _).symm)).trans
    (map_zero _).symm))

end Zero

/-- The transition to the next level is invertible, whatever the classes. -/
theorem isIso_levelTransition {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) (d n)) (n : ℕ) :
    IsIso (ρ.levelTransition γ n) := by
  unfold MatrixRealisation.levelTransition
  split_ifs with hγ
  · exact LanglandsSatake.isIso_totalGysinMap hγ
  · exact LanglandsSatake.isIso_totalGysinMap
      (ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose_spec

attribute [local instance]
  MatrixRealisation.preservesFiniteLimits_pushforward_ambientInclusion
  MatrixRealisation.preservesFiniteColimits_pushforward_ambientInclusion

section Support

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  {T : Set X.left} (hT : IsClosed T) {e : ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A class comes from the cohomology with support in `T` exactly if its components do. -/
theorem mem_classesWithSupport_iff {x : (pointPushforward X e).obj M} :
    x ∈ classesWithSupport X hT e M ↔ ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
      ∃ b : Ext ((extendByZero hT.isLocallyClosed).obj (structureModuleOfDim X n)) M m.1,
        (Ext.mk₀ (restrictToClosed (structureModuleOfDim X n) hT)).comp b (zero_add m.1) =
          x n m := by
  constructor
  · rintro ⟨b, rfl⟩ n m
    exact ⟨b n m, rfl⟩
  · intro h
    choose b hb using h
    exact ⟨b, funext fun n => funext fun m => hb n m⟩

/-- All classes come from the cohomology with support in the whole scheme. -/
theorem classesWithSupport_eq_top (h : T = Set.univ) : classesWithSupport X hT e M = ⊤ := by
  refine eq_top_iff.2 fun x _ => (mem_classesWithSupport_iff X hT).2 fun n m => ?_
  have : IsIso (restrictToClosed (structureModuleOfDim X n) hT) :=
    SheafOfModules.isIso_of_stalkAb _ fun y =>
      isIso_stalkAb_restrictToClosed hT _ (h ▸ Set.mem_univ y)
  exact ⟨(Ext.mk₀ (inv (restrictToClosed (structureModuleOfDim X n) hT))).comp (x n m)
    (zero_add m.1), by rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]⟩

/-- Only the zero class comes from the cohomology with support in the empty set. -/
theorem classesWithSupport_eq_bot (h : T = ∅) : classesWithSupport X hT e M = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun n => funext fun m => ?_
  obtain ⟨b, hb⟩ := (mem_classesWithSupport_iff X hT).1 hx n m
  have h0 : restrictToClosed (structureModuleOfDim X n) hT = 0 :=
    IsZero.eq_of_tgt (SheafOfModules.isZero_of_stalkAb _ fun y =>
      isZero_stalkAb_extendByZero hT.isLocallyClosed _ (h ▸ Set.notMem_empty y)) _ _
  rw [← hb, h0, Ext.mk₀_zero, Ext.zero_comp]
  rfl

variable [IsProper X.hom]

/-- A class vanishes on a closed subset exactly if its image in the total cohomology does. -/
theorem totalRestriction_lof_iff {Z : Set X.left} (hZ : IsClosed Z)
    {x : (pointPushforward X e).obj M} : SatakeTheory.totalRestriction X M hZ
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x) = 0 ↔
        ((deRhamRestriction X hZ e).app M).hom x = 0 := by
  refine Eq.congr_left (DirectSum.lmap_lof (fun e => ((deRhamRestriction X hZ e).app M).hom) e x)
    |>.trans (map_eq_zero_iff _ (DirectSum.of_injective e))

/-- A class that vanishes on a closed subset vanishes on the smaller ones. -/
theorem restriction_eq_zero_of_subset {Z Z' : Set X.left} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (h : Z' ⊆ Z) {x : (pointPushforward X e).obj M}
    (hx : ((deRhamRestriction X hZ e).app M).hom x = 0) :
    ((deRhamRestriction X hZ' e).app M).hom x = 0 :=
  (totalRestriction_lof_iff X hZ').1 <| SatakeTheory.totalRestriction_eq_zero_of_subset hZ hZ' h
    ((totalRestriction_lof_iff X hZ).2 hx)

/-- Classes with support in `T` vanish on the closed subsets that miss `T`. -/
theorem restriction_eq_zero_of_disjoint {Z : Set X.left} (hZ : IsClosed Z) (h : Disjoint T Z)
    {x : (pointPushforward X e).obj M} (hx : x ∈ classesWithSupport X hT e M) :
    ((deRhamRestriction X hZ e).app M).hom x = 0 := by
  refine (totalRestriction_lof_iff X hZ).1 (SatakeTheory.totalRestriction_eq_zero_of_disjoint hT hZ h
    fun e' n m => ?_)
  by_cases he : e' = e
  · subst he
    rw [SatakeTheory.cohomologyComponent_lof_self]
    exact (mem_classesWithSupport_iff_classesOutside X hT).1 hx n m
  · rw [SatakeTheory.cohomologyComponent_lof_of_ne _ _ he]
    exact zero_mem _

end Support

section General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- A class for the inclusion of each level into the next. -/
abbrev InclusionClasses (ρ : MatrixRealisation k H) (d : ℕ → ℕ) :=
  ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)

/-- A class of degree `a` on the ambient variety of each level. -/
abbrev AmbientClasses (ρ : MatrixRealisation k H) (a : ℕ) :=
  ∀ n, Ext (structureModule (ρ.latticeAmbient n k)) (structureModule (ρ.latticeAmbient n k)) a

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {d : ℕ → ℕ}
  (γ : InclusionClasses ρ d)

/-- The class in the cohomology of an element of a level from the start on. -/
def classAt (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n) :
    (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n) →ₗ[k]
      (ρ.cohomology P γ).obj A :=
  LanglandsSatake.cohomologyLevel γ A hn

/-- The class of an element is its germ. -/
theorem classAt_heq (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n) :
    HEq (classAt ρ P γ A hn)
      (germAt (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (ρ.IsSatakeSystem P).ι (ρ.levelTransition γ) A hn) :=
  LanglandsSatake.cohomologyLevel_heq P ρ γ A hn

set_option maxHeartbeats 1000000 in
-- the two types of gradings are compared by unfolding
/-- The grading on the germs. -/
theorem cohomologyGrading_heq :
    HEq (ρ.cohomologyGrading P γ) ((ρ.systemGrading γ).precomp (ρ.IsSatakeSystem P).ι) :=
  HEq.rfl

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The part of weight `l` in the germs. -/
theorem cohomologyWeightPart_heq (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    HEq (ρ.cohomologyWeightPart P γ A l) (StableSystemCat.germsInPrecomp (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A
      fun n => ρ.weightSubspaceTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :=
  HEq.rfl

/-- An element and its image at the next level give the same class. -/
theorem classAt_succ (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    classAt ρ P γ A (n := n + 1) (hn.trans (Nat.le_add_right n 1))
        (((totalPointPushforward (ρ.latticeAmbient (n + 1) k)).map
          (StableSystem.iso A.obj n hn).hom).hom
            (((ρ.levelTransition γ n).app (StableSystem.obj A.obj n)).hom x)) =
      classAt ρ P γ A hn x :=
  apply_eq_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (classAt_heq ρ P γ A _)
    (classAt_heq ρ P γ A hn) <|
    germAt_succ (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
      (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι A hn x

/-- For a fundamental class the image at the next level is its own Gysin image. -/
theorem transition_eq_gysin {n : ℕ} (hγ : IsFundamentalClass (γ n)) :
    ρ.levelTransition γ n = totalGysinMap (γ n) :=
  ρ.levelTransition_eq γ hγ

/-- The cohomology is that of any level from the start on. -/
theorem bijective_classAt (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) : Function.Bijective (classAt ρ P γ A hn) := by
  have := isIso_levelTransition ρ γ
  exact bijective_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (classAt_heq ρ P γ A hn) <|
    bijective_germAt (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
      (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι A hn

/-- Every class comes from a level. -/
theorem exists_classAt_eq (A : ρ.SatakeCategory P) (z : (ρ.cohomology P γ).obj A) :
    ∃ (n : ℕ) (hn : StableSystem.start A.obj ≤ n)
      (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)),
      classAt ρ P γ A hn x = z :=
  ⟨_, le_rfl, (bijective_classAt ρ P γ A le_rfl).2 z⟩

/-- An element of degree `e` of a level gives a class of degree `e`. -/
theorem classAt_mem_grading (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) {e : ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)}
    (hx : x ∈ (totalPointPushforwardGrading (ρ.latticeAmbient n k)).part _ e) :
    classAt ρ P γ A hn x ∈ (ρ.cohomologyGrading P γ).part A e :=
  mem_part_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ)
    (classAt_heq ρ P γ A hn) (cohomologyGrading_heq ρ P γ) <|
      germAt_mem_part (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι
        (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
        (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx) A hn hx

/-- The classes from a level of degree `i` are all of degree `i` of the cohomology. -/
theorem map_classAt_part (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n)
    (i : ℤ) : ((totalPointPushforwardGrading (ρ.latticeAmbient n k)).part
      (StableSystem.obj A.obj n) i).map (classAt ρ P γ A hn) =
      (ρ.cohomologyGrading P γ).part A i := by
  let S := fun i => ((totalPointPushforwardGrading (ρ.latticeAmbient n k)).part
    (StableSystem.obj A.obj n) i).map (classAt ρ P γ A hn)
  let B := (ρ.cohomologyGrading P γ).part A
  have hle : ∀ j, S j ≤ B j := by
    rintro j _ ⟨x, hx, rfl⟩
    exact classAt_mem_grading ρ P γ A hn hx
  have hS : ⨆ j, S j = ⊤ := by
    rw [← Submodule.map_iSup, (totalPointPushforwardGrading (ρ.latticeAmbient n k)).iSup_eq_top,
      Submodule.map_top, LinearMap.range_eq_top]
    exact (bijective_classAt ρ P γ A hn).2
  have hsup : ⊤ ≤ S i ⊔ ⨆ (j) (_ : j ≠ i), B j := hS ▸ iSup_le fun j => by
    rcases eq_or_ne j i with rfl | hj
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j hj (hle j))
  refine le_antisymm (hle i) (Eq.le ?_)
  calc B i = (S i ⊔ ⨆ (j) (_ : j ≠ i), B j) ⊓ B i := by rw [top_le_iff.1 hsup, top_inf_eq]
    _ = S i ⊔ (⨆ (j) (_ : j ≠ i), B j) ⊓ B i := sup_inf_assoc_of_le _ (hle i)
    _ = S i := by
      rw [inf_comm, ((ρ.cohomologyGrading P γ).independent A i).eq_bot, sup_bot_eq]

/-- A map of two objects that live from a level on is compatible from there on. -/
theorem exists_compatibleFrom {A B : ρ.SatakeCategory P} {n : ℕ}
    (hA : StableSystem.start A.obj ≤ n) (hB : StableSystem.start B.obj ≤ n) (g : A ⟶ B) :
    ∃ f : StableSystem.compatibleFamilies k A.obj B.obj, StableSystemCat.germ f = g.hom ∧
      StableSystem.CompatibleFrom A.obj B.obj n f.1 := by
  have key : ∀ i (f : StableSystem.compatibleFamilies k A.obj B.obj),
      StableSystemCat.germ f = g.hom → StableSystem.CompatibleFrom A.obj B.obj (n + i) f.1 →
      ∃ f : StableSystem.compatibleFamilies k A.obj B.obj, StableSystemCat.germ f = g.hom ∧
        StableSystem.CompatibleFrom A.obj B.obj n f.1 := by
    intro i
    induction i with
    | zero => exact fun f hf hc => ⟨f, hf, hc⟩
    | succ i ih =>
      intro f hf hc
      have hA' := hA.trans (Nat.le_add_right n i)
      have hB' := hB.trans (Nat.le_add_right n i)
      have := ρ.isClosedImmersion_ambientInclusion (n + i) k
      obtain ⟨h, hh⟩ := (bijective_map_pushforwardDModule (ρ.ambientInclusion (n + i) k) _ _).2
        ((StableSystem.iso A.obj (n + i) hA').hom ≫ f.1 (n + i + 1) ≫
          (StableSystem.iso B.obj (n + i) hB').inv)
      obtain ⟨f', rfl, hc'⟩ := StableSystemCat.exists_germ_extend (R := k) hA' hB' h
      refine ih f' (Eq.trans ?_ hf) hc'
      refine StableSystemCat.germ_eq_of_eq (n := n + i + 1) (hA'.trans (Nat.le_add_right _ 1))
        (hB'.trans (Nat.le_add_right _ 1)) (fun j hj => hc' j (by omega)) hc ?_
      have e := hc' (n + i) le_rfl hA' hB'
      rw [hh, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
      exact ((cancel_epi _).1 e).symm
  obtain ⟨f, hf⟩ := StableSystemCat.exists_germ_eq g.hom
  obtain ⟨m, hm⟩ := f.2
  exact key m f hf fun j hj => hm j (by omega)

/-- **The cohomology does not depend on the classes**: on the objects that live from a level on,
two choices of them give naturally isomorphic functors, degree by degree. -/
theorem exists_linearEquiv_of_classes {d' : ℕ → ℕ} (γ' : InclusionClasses ρ d') (n : ℕ) :
    ∃ f : ∀ A : ρ.SatakeCategory P, StableSystem.start A.obj ≤ n →
        (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ').obj A,
      (∀ A hA i, ((ρ.cohomologyGrading P γ).part A i).map (f A hA).toLinearMap =
        (ρ.cohomologyGrading P γ').part A i) ∧
      ∀ (A B : ρ.SatakeCategory P) hA hB (g : A ⟶ B) (z : (ρ.cohomology P γ).obj A),
        f B hB (((ρ.cohomology P γ).map g).hom z) = ((ρ.cohomology P γ').map g).hom (f A hA z) := by
  let a := fun (A : ρ.SatakeCategory P) (hA : StableSystem.start A.obj ≤ n) =>
    LinearEquiv.ofBijective _ (bijective_classAt ρ P γ A hA)
  let a' := fun (A : ρ.SatakeCategory P) (hA : StableSystem.start A.obj ≤ n) =>
    LinearEquiv.ofBijective _ (bijective_classAt ρ P γ' A hA)
  have ha : ∀ A hA x, a' A hA ((a A hA).symm (classAt ρ P γ A hA x)) = classAt ρ P γ' A hA x :=
    fun A hA x => congrArg (a' A hA) ((a A hA).symm_apply_apply x)
  refine ⟨fun A hA => (a A hA).symm.trans (a' A hA), fun A hA i => ?_, fun A B hA hB g z => ?_⟩
  · rw [← map_classAt_part ρ P γ A hA i, ← map_classAt_part ρ P γ' A hA i, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (ha A hA))
  · obtain ⟨x, rfl⟩ := (a A hA).surjective z
    obtain ⟨f, hf, hc⟩ := exists_compatibleFrom ρ P hA hB g
    have h := LanglandsSatake.cohomology_map_cohomologyLevel P ρ γ g f hf hc hA hB x
    have h' := LanglandsSatake.cohomology_map_cohomologyLevel P ρ γ' g f hf hc hA hB x
    exact ((congrArg (fun y => a' B hB ((a B hB).symm y)) h).trans (ha B hB _)).trans
      ((congrArg ((ρ.cohomology P γ').map g).hom (ha A hA x)).trans h').symm

/-- The part of weight `l` lies in degree `⟨2ρ, l⟩`. -/
theorem cohomologyWeightPart_le (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    ρ.cohomologyWeightPart P γ A l ≤ (ρ.cohomologyGrading P γ).part A (l P.twoRho) :=
  (part_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (cohomologyGrading_heq ρ P γ)
    (cohomologyWeightPart_heq ρ P γ A l) _).1 <|
      germsInPrecomp_le_part (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι
        (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
        (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx) A _ _
        fun _ _ ⟨y, _, hy⟩ => ⟨y, hy⟩

/-- If the orbit `S_l` has no boundary and every opposite orbit fills the level, all classes of its
degree are of weight `l`. -/
theorem weightSubspace_eq_top (n : ℕ) (l : X →+ ℤ) (hb : ρ.semiInfiniteBoundary P n l = ∅)
    (hc : ∀ P' : HopfAlgebra.BorelTorus k H X, ρ.semiInfiniteClosure P' n l = Set.univ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    ρ.weightSubspace P n l M = ⊤ := by
  refine eq_top_iff.2 (le_inf (fun x _ => ?_) (le_iInf fun P' => le_iInf₂ fun _ _ => ?_))
  · refine (compactDeRham_subsingleton_empty _ ?_ _ M).elim _ _
    rw [MatrixRealisation.semiInfiniteCell, Set.sdiff_sdiff_right_self, hb, Set.inter_empty]
  · rw [classesWithSupport_eq_top _ _ (hc P')]

/-- The classes of weight `l` vanish on the closure of `S_l` at a level at which the orbit has no
point. -/
theorem restriction_eq_zero_of_cell_eq_empty (n : ℕ) (l : X →+ ℤ)
    (h : ρ.semiInfiniteCell P n l = ∅)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (x : (pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj M)
    (hx : x ∈ ρ.weightSubspace P n l M) :
    ((deRhamRestriction (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P n l)
      (l P.twoRho)).app M).hom x = 0 :=
  restriction_eq_zero_of_subset _ _ _ (by rw [h, Set.sdiff_empty]) hx.1

/-- If all classes of a degree are of weight `l` at every level, they are so in the cohomology. -/
theorem cohomologyWeightPart_eq (A : ρ.SatakeCategory P) (l : X →+ ℤ)
    (h : ∀ n, ρ.weightSubspace P n l (StableSystem.obj A.obj n) = ⊤) :
    ρ.cohomologyWeightPart P γ A l = (ρ.cohomologyGrading P γ).part A (l P.twoRho) :=
  (part_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (cohomologyGrading_heq ρ P γ)
    (cohomologyWeightPart_heq ρ P γ A l) _).2.1 <|
      germsInPrecomp_eq_part (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι
        (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
        (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx) A _ _
        (m := 0) fun n _ => (congrArg (Submodule.map _) (h n)).trans (Submodule.map_top _)

variable {a : ℕ} (c : AmbientClasses ρ a)

/-- Commuting says that the Gysin maps carry a cup product to the cup product. -/
theorem commutes_apply (hc : ρ.CommutesWithCup γ c) (n : ℕ) (hγ : IsFundamentalClass (γ n))
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj M) :
    ((totalGysinMap (γ n)).app M).hom
        (((pointPushforwardCup (ρ.latticeAmbient n k) (c n)).app M).hom x) =
      ((pointPushforwardCup (ρ.latticeAmbient (n + 1) k) (c (n + 1))).app
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj M)).hom
          (((totalGysinMap (γ n)).app M).hom x) := by
  rw [← ρ.levelTransition_eq γ hγ]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app (hc n) M)) x

/-- Every family of Gysin maps commutes with the classes zero. -/
theorem commutes_of_cup_zero (h : ∀ n, c n = 0) : ρ.CommutesWithCup γ c := by
  intro n
  rw [h n, h (n + 1), pointPushforwardCup_zero, pointPushforwardCup_zero, Limits.zero_comp]
  ext M : 2
  simp

/-- Every family of Gysin maps commutes with the identities. -/
theorem commutes_id :
    ρ.CommutesWithCup γ fun n => Ext.mk₀ (𝟙 (structureModule (ρ.latticeAmbient n k))) := by
  intro n
  rw [TotalPushforwardSanity.pointPushforwardCup_id, TotalPushforwardSanity.pointPushforwardCup_id,
    Category.id_comp]
  ext M : 2
  simp

/-- A family that is zero at one level and the identity at the next does not commute with a Gysin
map that is not zero. -/
theorem not_commutes {c : AmbientClasses ρ 0} {n : ℕ} (h0 : c n = 0)
    (h1 : c (n + 1) = Ext.mk₀ (𝟙 (structureModule (ρ.latticeAmbient (n + 1) k))))
    (hγ : IsFundamentalClass (γ n)) (hne : totalGysinMap (γ n) ≠ 0) :
    ¬ ρ.CommutesWithCup γ c := by
  intro hc
  refine hne ?_
  have h := hc n
  rw [h0, h1, pointPushforwardCup_zero, TotalPushforwardSanity.pointPushforwardCup_id,
    Limits.zero_comp, ρ.levelTransition_eq γ hγ] at h
  ext M : 2
  simpa using (NatTrans.congr_app h M).symm

/-- **The determinant classes commute with every family of Gysin maps**: they are classes on the
ind-variety. -/
theorem commutes_determinantClass (j : Fin ρ.count) :
    ρ.CommutesWithCup γ fun n => ρ.determinantClass j n := fun n => by
  obtain ⟨e, δ, -, hδ⟩ := ρ.exists_levelTransition_eq γ n
  rw [hδ]
  exact LanglandsSatake.pointPushforwardCup_comp_totalGysinMap (ρ.ambientInclusion n k) δ _ _
    (ρ.classOfDim_determinantClass_comp j n δ)

/-- **The commuting families are the classes on the ind-variety**: for fundamental classes `γ` a
family commutes with the Gysin maps exactly when each class is the restriction of the next. -/
theorem commutesWithCup_iff (hγ : ∀ n, IsFundamentalClass (γ n)) :
    ρ.CommutesWithCup γ c ↔ ∀ n, (c (n + 1)).comp (γ n) rfl = (γ n).comp
      ((c n).mapExactFunctor (pushforwardDModule (ρ.ambientInclusion n k))) (add_comm _ _) :=
  forall_congr' fun n => by
    have := ρ.isClosedImmersion_ambientInclusion n k
    rw [ρ.levelTransition_eq γ (hγ n)]
    exact LanglandsSatake.pointPushforwardCup_comp_totalGysinMap_iff (ρ.ambientInclusion n k) (γ n)
      (SatakeTheory.dimensionLocus_le_of_isFundamentalClass (hγ n)) (hγ n)

variable {γ} {j : Fin ρ.count} (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n)

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The cup map on the germs. -/
theorem cohomologyCupMap_heq : HEq (ρ.cohomologyCupMap P hc)
    (Functor.whiskerLeft (ρ.IsSatakeSystem P).ι (StableSystemCat.descendMap (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (ρ.determinantClass j n)) hc)) :=
  HEq.rfl

/-- The determinant class acts on the class of an element by cup product at its level. -/
theorem cohomologyCupMap_classAt (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    ((ρ.cohomologyCupMap P hc).app A).hom (classAt ρ P γ A hn x) =
      classAt ρ P γ A hn (((pointPushforwardCup (ρ.latticeAmbient n k)
        (ρ.determinantClass j n)).app _).hom x) :=
  app_apply_eq_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (classAt_heq ρ P γ A hn)
    (cohomologyCupMap_heq ρ P hc) <|
      descendMap_germAt (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι hc A hn x

/-- So it raises degrees by two. -/
theorem cohomologyCupMap_mem_grading (A : ρ.SatakeCategory P) {e : ℤ}
    {z : (ρ.cohomology P γ).obj A} (hz : z ∈ (ρ.cohomologyGrading P γ).part A e) :
    ((ρ.cohomologyCupMap P hc).app A).hom z ∈ (ρ.cohomologyGrading P γ).part A (e + 2) := by
  obtain ⟨x, hx, rfl⟩ := (map_classAt_part ρ P γ A le_rfl e).ge hz
  rw [cohomologyCupMap_classAt]
  exact classAt_mem_grading ρ P γ A le_rfl (pointPushforwardCup_mem_part _ _ hx)

/-- Where the determinant classes of all levels are zero they act as zero. -/
theorem cohomologyCupMap_zero (h : ∀ n, ρ.determinantClass j n = 0) (A : ρ.SatakeCategory P)
    (z : (ρ.cohomology P γ).obj A) : ((ρ.cohomologyCupMap P hc).app A).hom z = 0 := by
  obtain ⟨n, hn, x, rfl⟩ := exists_classAt_eq _ _ _ _ z
  rw [cohomologyCupMap_classAt, h n, pointPushforwardCup_zero]
  exact map_zero _

/-- A class that the determinant class does not kill has, at some level, a cup product with it that
is not zero. -/
theorem exists_classAt_of_ne_zero {A : ρ.SatakeCategory P} {z : (ρ.cohomology P γ).obj A}
    (hz : ((ρ.cohomologyCupMap P hc).app A).hom z ≠ 0) :
    ∃ (n : ℕ) (hn : StableSystem.start A.obj ≤ n)
      (x y : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)),
      ((pointPushforwardCup (ρ.latticeAmbient n k) (ρ.determinantClass j n)).app _).hom x = y ∧
      classAt ρ P γ A hn y ≠ 0 ∧
      ((ρ.cohomologyCupMap P hc).app A).hom (classAt ρ P γ A hn x) = classAt ρ P γ A hn y := by
  obtain ⟨n, hn, x, rfl⟩ := exists_classAt_eq ρ P γ A z
  have h := cohomologyCupMap_classAt ρ P hc A hn x
  exact ⟨n, hn, x, _, rfl, h ▸ hz, h⟩

/-- **The square acts as the square**: to act twice is to act by the cup product of the class with
itself. -/
theorem cohomologyCupMap_cohomologyCupMap (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    ((ρ.cohomologyCupMap P hc).app A).hom
        (((ρ.cohomologyCupMap P hc).app A).hom (classAt ρ P γ A hn x)) =
      classAt ρ P γ A hn (((pointPushforwardCup (ρ.latticeAmbient n k)
        ((ρ.determinantClass j n).comp (ρ.determinantClass j n) rfl)).app _).hom x) := by
  rw [cohomologyCupMap_classAt, cohomologyCupMap_classAt,
    TotalPushforwardSanity.pointPushforwardCup_comp]
  rfl

/-- **The action does not depend on the classes of the inclusions**: the isomorphism between the
cohomologies for two choices carries the one action to the other. -/
theorem exists_linearEquiv_cohomologyCupMap {d' : ℕ → ℕ} {γ' : InclusionClasses ρ d'}
    (hc' : ρ.CommutesWithCup γ' fun n => ρ.determinantClass j n) (A : ρ.SatakeCategory P) :
    ∃ f : (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ').obj A,
      (∀ i, ((ρ.cohomologyGrading P γ).part A i).map f.toLinearMap =
        (ρ.cohomologyGrading P γ').part A i) ∧
      ∀ z, f (((ρ.cohomologyCupMap P hc).app A).hom z) =
        ((ρ.cohomologyCupMap P hc').app A).hom (f z) := by
  let a := LinearEquiv.ofBijective _ (bijective_classAt ρ P γ A (le_refl _))
  let f := a.symm.trans (LinearEquiv.ofBijective _ (bijective_classAt ρ P γ' A (le_refl _)))
  have hf : ∀ x, f (classAt ρ P γ A (le_refl _) x) = classAt ρ P γ' A (le_refl _) x := fun x =>
    congrArg (classAt ρ P γ' A (le_refl _)) (a.symm_apply_apply x)
  refine ⟨f, fun i => ?_, fun z => ?_⟩
  · rw [← map_classAt_part ρ P γ A (le_refl _) i, ← map_classAt_part ρ P γ' A (le_refl _) i,
      ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext hf)
  · obtain ⟨x, rfl⟩ := (bijective_classAt ρ P γ A (le_refl _)).2 z
    rw [hf, cohomologyCupMap_classAt, cohomologyCupMap_classAt, hf]

/-- The class of an element of degree `e` of a level. -/
theorem levelClass_eq (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n) (e : ℤ)
    (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n)) :
    SatakeTheory.levelClass ρ γ P A hn e h = classAt ρ P γ A hn (DirectSum.lof k ℤ (fun e =>
      ((pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n) : Type u)) e h) :=
  rfl

/-- The classes of elements of one degree span the cohomology. -/
theorem eq_of_levelClass (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n)
    {V : Type*} [AddCommGroup V] [Module k V] {f g : (ρ.cohomology P γ).obj A →ₗ[k] V}
    (h : ∀ e v, f (SatakeTheory.levelClass ρ γ P A hn e v) =
      g (SatakeTheory.levelClass ρ γ P A hn e v)) : f = g := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (bijective_classAt ρ P γ A hn).2 z
  exact LinearMap.congr_fun (DirectSum.linearMap_ext k (ψ := f.comp (classAt ρ P γ A hn))
    (ψ' := g.comp (classAt ρ P γ A hn)) fun e => LinearMap.ext fun v => h e v) y

attribute [local instance] HasDerivedCategory.standard in
set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- **The cup map is the action of a class in `H²(Gr)`**: the restrictions of the determinant
classes to the parts `Gr^(n)` of the levels form a class on the affine Grassmannian, and the cup map
is the only endomorphism that is its action by cup product. -/
theorem exists_isActionOf_iff :
    ∃ x ∈ SatakeTheory.grassmannianCohomology ρ γ 2,
      (∀ η, SatakeTheory.IsActionOf ρ γ P x η ↔ η = ρ.cohomologyCupMap P hc) ∧
      ∀ n, SatakeTheory.toConstantComplex _ (SatakeTheory.isClosed_grassmannianPart ρ n) ≫ x n =
        (ρ.determinantClass j n).hom ≫ (SatakeTheory.toConstantComplex _
          (SatakeTheory.isClosed_grassmannianPart ρ n))⟦((2 : ℕ) : ℤ)⟧' := by
  choose x hx using fun n => (SatakeTheory.existsUnique_classRestriction
    (SatakeTheory.isClosed_grassmannianPart ρ n) (ρ.determinantClass j n)).exists
  have key : ∀ (A : ρ.SatakeCategory P) (n : ℕ) (hn : StableSystem.start A.obj ≤ n) (e : ℤ)
      (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n)),
      ((ρ.cohomologyCupMap P hc).app A).hom (SatakeTheory.levelClass ρ γ P A hn e h) =
        SatakeTheory.levelClass ρ γ P A hn (e + (2 : ℕ)) fun m =>
          cupInDegree _ (classOfDim _ (ρ.determinantClass j n) m) _ _ (add_assoc _ _ _) _ (h m) :=
    fun A n hn e h =>
    (congrArg ((ρ.cohomologyCupMap P hc).app A).hom (levelClass_eq ρ P A hn e h)).trans <|
      (cohomologyCupMap_classAt ρ P hc A hn _).trans <|
        (congrArg (classAt ρ P γ A hn)
          (TotalPushforwardSanity.pointPushforwardCup_lof _ _ _ e h)).trans
            (levelClass_eq ρ P A hn (e + (2 : ℕ)) _).symm
  refine ⟨x, fun n => ?_, fun η => ⟨fun h => ?_, ?_⟩, hx⟩
  · have := ρ.isClosedImmersion_ambientInclusion n k
    have hf : IsFundamentalClass (SatakeTheory.inclusionClass ρ γ n).2 ∧
        ρ.levelTransition γ n = totalGysinMap (SatakeTheory.inclusionClass ρ γ n).2 := by
      by_cases h : IsFundamentalClass (γ n)
      · rw [show SatakeTheory.inclusionClass ρ γ n = ⟨_, γ n⟩ from if_pos h]
        exact ⟨h, if_pos h⟩
      · rw [show SatakeTheory.inclusionClass ρ γ n = ⟨_, _⟩ from if_neg h]
        exact ⟨(ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose_spec, if_neg h⟩
    have hr := (LanglandsSatake.pointPushforwardCup_comp_totalGysinMap_iff
      (ρ.ambientInclusion n k) _ (SatakeTheory.dimensionLocus_le_of_isFundamentalClass hf.1) hf.1
        (c := ρ.determinantClass j n) (c' := ρ.determinantClass j (n + 1))).1 (hf.2 ▸ hc n)
    exact SatakeTheory.isRestriction_of_comp_eq (SatakeTheory.CupTransfer.mem_grassmannianPart_succ n)
      hr (hx n) (hx (n + 1))
  · refine NatTrans.ext (funext fun A => ModuleCat.hom_ext ?_)
    obtain ⟨b, hb⟩ := A.property
    suffices hs : ∀ e v, (η.app A).hom (SatakeTheory.levelClass ρ γ P A
        (le_max_right b (StableSystem.start A.obj)) e v) = ((ρ.cohomologyCupMap P hc).app A).hom
          (SatakeTheory.levelClass ρ γ P A (le_max_right b (StableSystem.start A.obj)) e v) from
      eq_of_levelClass ρ P A _ hs
    intro e v
    have hsat := hb _ (le_max_left b (StableSystem.start A.obj))
    obtain ⟨v', hv', hη⟩ := h A _ (le_max_right b _) hsat e v
    have hM := SatakeTheory.livesOnPart_of_isSatakeModule hsat
    rw [(SatakeTheory.isCupProduct_iff_cupInDegree (hx _) hM.1 hM.2 v v').1 hv'] at hη
    exact hη.trans (key A _ _ e v).symm
  · rintro rfl A n hn hsat e h
    have hM := SatakeTheory.livesOnPart_of_isSatakeModule hsat
    exact ⟨_, (SatakeTheory.isCupProduct_iff_cupInDegree (hx n) hM.1 hM.2 h _).2 rfl, key A n hn e h⟩

end General

section Reductive

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X)

/-- **The subspace of weight `l` is `F_l`**: on a Satake module restriction to the closure of
`S_l` carries it bijectively to the cohomology of the closure, onto which `F_l` maps
bijectively. -/
theorem bijOn_restriction_weightSubspace (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ) :
    Set.BijOn ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom
        (ρ.weightSubspace P n l A) Set.univ ∧
      Function.Bijective ((ρ.weightFunctorToClosure P n l).app A).hom := by
  rw [ρ.weightSubspace_eq_closureWeights P hG hA l]
  exact (LanglandsSatake.weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l).symm

/-- **The decomposition by semi-infinite orbits**: every degree of the cohomology of a Satake module
is the direct sum of the `F_m` of that degree, and the subspace of weight `l` is the summand
`F_l`. -/
theorem exists_decomposition (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) :
    ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient n k) e).obj A) ≃ₗ[k]
        ⨁ m : {m : X →+ ℤ // m P.twoRho = e}, (ρ.weightFunctor P n m.1).obj A,
      ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj A),
        a ∈ ρ.weightSubspace P n l A ↔
          ∀ m : {m : X →+ ℤ // m P.twoRho = l P.twoRho}, m.1 ≠ l → f (l P.twoRho) a m = 0 := by
  obtain ⟨f, hf⟩ := LanglandsSatake.exists_closureWeights_equiv ρ P hG hA
  exact ⟨f, fun l a => ρ.weightSubspace_eq_closureWeights P hG hA l ▸ hf l a⟩

/-- **The weights by restriction**: on a Satake module the classes of weight `l` are those that
vanish on the closures of the other orbits of its degree. -/
theorem weightSubspace_eq_iInf_ker (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ) :
    ρ.weightSubspace P n l A = ⨅ (m : X →+ ℤ) (_ : m ≠ l) (_ : m P.twoRho = l P.twoRho),
      LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n m) (l P.twoRho)).app A).hom :=
  (ρ.weightSubspace_eq_closureWeights P hG hA l).trans (ρ.closureWeights_eq_of_surjective P n l A
    ((LanglandsSatake.weightClauses hG ρ P n hA).2.1 l).2)

/-- **The weights by support**: one opposite Borel subgroup is enough, as there is one and all give
the same classes. -/
theorem weightSubspace_eq_classesWithSupport (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ) :
    (∃ P' : HopfAlgebra.BorelTorus k H X, P'.torus = P.torus ∧
      ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) ∧
    ∀ P' : HopfAlgebra.BorelTorus k H X, P'.torus = P.torus →
      (∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) →
        ρ.weightSubspace P n l A = classesWithSupport (ρ.latticeAmbient n k)
          (ρ.isClosed_semiInfiniteClosure P' n l) (l P.twoRho) A := by
  have := hG.1
  obtain ⟨P₁, h₁, h₂, -⟩ := LanglandsSatake.exists_oppositeBorel hG P
  exact ⟨⟨P₁, h₁, h₂⟩, fun P' ht hn => (ρ.weightSubspace_eq_closureWeights P hG hA l).trans
    (SetLike.ext fun x => (ρ.mem_classesWithSupport_opposite_iff P hG hA ht hn).symm)⟩

/-- A class that some other weight of the degree does not kill is not of weight `l`. -/
theorem notMem_weightSubspace (hG : HopfAlgebra.IsReductive k H) (n : ℕ) {l m : X →+ ℤ} (h : m ≠ l)
    (h' : m P.twoRho = l P.twoRho)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (x : (pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj M)
    (hx : ((deRhamRestriction (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P n m)
      (l P.twoRho)).app M).hom x ≠ 0) :
    x ∉ ρ.weightSubspace P n l M := fun hmem => by
  have := hG.1
  obtain ⟨P₁, h₁, h₂, -⟩ := LanglandsSatake.exists_oppositeBorel hG P
  have h3 := hmem.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf] at h3
  exact hx (restriction_eq_zero_of_disjoint _ _ _ (ρ.disjoint_opposite_closure hG n h₁ h₂ fun hd =>
    (P.twoRho_ne_of_dominanceLE hG hd h.symm).1 h'.symm) (h3 P₁ h₁ h₂))

/-- At a level which is a point, a weight of degree zero has not all of that degree if the orbit
of another such weight fills the point. -/
theorem exists_weightSubspace_ne_top (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    [IsIso (ρ.latticeAmbient n k).hom] {l m : X →+ ℤ}
    (h : m ≠ l) (hl : l P.twoRho = 0) (hm : m P.twoRho = 0)
    (hZ : ρ.semiInfiniteClosure P n m = Set.univ) :
    ∃ M, ρ.weightSubspace P n l M ≠ ⊤ := by
  obtain ⟨M, x, hx⟩ := RationalPoint.exists_restriction_ne_zero (ρ.latticeAmbient n k)
    (ρ.isClosed_semiInfiniteClosure P n m) hZ hl
  exact ⟨M, fun h0 => notMem_weightSubspace ρ P hG n h (hm.trans hl.symm) M x hx
    (Submodule.eq_top_iff'.1 h0 x)⟩

/-- So its dimension is that of `F_l`. -/
theorem finrank_weightSubspace (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ) :
    Module.finrank k (ρ.weightSubspace P n l A) =
      Module.finrank k ((ρ.weightFunctor P n l).obj A) := by
  obtain ⟨⟨-, hinj, hsurj⟩, hb⟩ := bijOn_restriction_weightSubspace ρ P hG n hA l
  let r := ((deRhamRestriction (ρ.latticeAmbient n k) (ρ.isClosed_semiInfiniteClosure P n l)
    (l P.twoRho)).app A).hom
  have hr : Function.Bijective (r.domRestrict (ρ.weightSubspace P n l A)) :=
    ⟨fun a b h => Subtype.ext (hinj a.2 b.2 h),
      fun y => let ⟨x, hx, hxy⟩ := hsurj (Set.mem_univ y); ⟨⟨x, hx⟩, hxy⟩⟩
  exact (LinearEquiv.ofBijective _ hr).finrank_eq.trans
    (LinearEquiv.ofBijective _ hb).finrank_eq.symm

/-- **The weights in the orbit of `μ`**: once `t^μ` has level `n` the module `IC_μ` exists there,
and every `l` with `t^l` in the orbit of `t^μ` is a weight of its cohomology. -/
theorem exists_weightSubspace_ne_bot (hG : HopfAlgebra.IsReductive k H) (n : ℕ) {μ l : X →+ ℤ}
    (hμ : P.IsDominant μ) (hb : ρ.IsBounded n (P.loopPoint μ))
    (hl : P.grassmannianPoint l ∈ P.arcOrbit μ) :
    ∃ A, ρ.IsIntersectionCohomology P n μ A ∧ ρ.weightSubspace P n l A ≠ ⊥ := by
  obtain ⟨⟨A, hA, hsat⟩, -⟩ := WeightFunctorTests.finrank_weightFunctor_self ρ P n hG hμ hb
  refine ⟨A, hA, fun h0 => ?_⟩
  have h := (LanglandsSatake.finrank_weightFunctor_intersectionCohomology hG P ρ n l hμ hA hl).2
  rw [← finrank_weightSubspace ρ P hG n hsat l, h0, finrank_bot] at h
  exact h.false

/-- So it is zero where `F_l` is. -/
theorem weightSubspace_eq_bot (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ)
    [Subsingleton ((ρ.weightFunctor P n l).obj A)] : ρ.weightSubspace P n l A = ⊥ := by
  obtain ⟨⟨-, hinj, -⟩, -, hsurj⟩ := bijOn_restriction_weightSubspace ρ P hG n hA l
  refine (Submodule.eq_bot_iff _).2 fun x hx => hinj hx (Submodule.zero_mem _) ?_
  obtain ⟨y, hy⟩ := hsurj (((deRhamRestriction (ρ.latticeAmbient n k)
    (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom x)
  rw [← hy, Subsingleton.elim y 0, map_zero, map_zero]

/-- It is all of the degree of `l` where the other weight functors of that degree vanish. -/
theorem weightSubspace_eq_top_of_subsingleton (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hA : ρ.IsSatakeModule P n A) (l : X →+ ℤ)
    (h : ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
      Subsingleton ((ρ.weightFunctor P n m).obj A)) : ρ.weightSubspace P n l A = ⊤ := by
  have hb := (LanglandsSatake.weightClauses hG ρ P n hA).2.1
  have key : ∀ (e : ℤ) (m : X →+ ℤ), m P.twoRho = e →
      Subsingleton ((ρ.weightFunctor P n m).obj A) →
      LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n m) e).app A).hom = ⊤ := by
    rintro _ m rfl hm
    refine eq_top_iff.2 fun x _ => LinearMap.mem_ker.2 ?_
    obtain ⟨y, hy⟩ := (hb m).2 (((deRhamRestriction (ρ.latticeAmbient n k)
      (ρ.isClosed_semiInfiniteClosure P n m) (m P.twoRho)).app A).hom x)
    rw [← hy, Subsingleton.elim y 0, map_zero]
  rw [weightSubspace_eq_iInf_ker ρ P hG n hA l]
  simp only [iInf_eq_top]
  exact fun m hne he => key _ m he (h m hne he)

section Filtrations

variable {n : ℕ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}

/-- The inclusion of the degree `e` in the cohomology of all degrees. -/
abbrev inclusion (e : ℤ) : (pointPushforward (ρ.latticeAmbient n k) e).obj A →ₗ[k]
    (totalPointPushforward (ρ.latticeAmbient n k)).obj A :=
  DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj A : Type u)) e

variable (hG : HopfAlgebra.IsReductive k H) (hA : ρ.IsSatakeModule P n A)

include hG hA

/-- **The weight spaces decompose the cohomology of a Satake module** `A`: compactly supported
cohomology on `S_l` lives in the degree `⟨2ρ, l⟩` alone, and `H*(A)` is the direct sum of the
subspaces of weight `l`. -/
theorem isInternal_weightSubspace [DecidableEq (X →+ ℤ)] :
    (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho → Subsingleton ((compactDeRham (ρ.latticeAmbient n k)
      (ρ.isLocallyClosed_semiInfiniteCell P n l) j).obj A)) ∧
    DirectSum.IsInternal fun l : X →+ ℤ =>
      (ρ.weightSubspace P n l A).map (inclusion ρ (l P.twoRho)) :=
  ⟨(LanglandsSatake.weightClauses hG ρ P n hA).1, by
    simp only [ρ.weightSubspace_eq_closureWeights P hG hA]
    exact LanglandsSatake.isInternal_closureWeightsTotal ρ P hG hA⟩

/-- **The filtration by restriction**: the classes that vanish on the boundary of `S_m` are the sums
of classes of weights that are not smaller than `m`. -/
theorem ker_restriction_boundary (m : X →+ ℤ) :
    LinearMap.ker (SatakeTheory.totalRestriction (ρ.latticeAmbient n k) A
      (ρ.isClosed_semiInfiniteBoundary P n m)) =
      ⨆ (l) (_ : P.DominanceLE l m → l = m),
        (ρ.weightSubspace P n l A).map (inclusion ρ (l P.twoRho)) := by
  simp only [ρ.weightSubspace_eq_closureWeights P hG hA]
  exact SatakeTheory.ker_totalRestriction_boundary hG hA m

/-- **The filtrations are complementary**: in its degree the subspace of weight `l` is a complement
of the classes that vanish on the closure of `S_l`. -/
theorem isCompl_weightSubspace (l : X →+ ℤ) :
    IsCompl (ρ.weightSubspace P n l A) (LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
      (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom) :=
  ρ.weightSubspace_eq_closureWeights P hG hA l ▸ SatakeTheory.isCompl_closureWeights_ker hG hA l

/-- **The filtration by support**: for the opposite Borel subgroup the classes that come from
cohomology with support in the closure of its orbit `S_m⁻` are the sums of classes of weights `l`
with `m ≤ l`. -/
theorem mem_supportedClasses_iff {P' : HopfAlgebra.BorelTorus k H X} (htorus : P'.torus = P.torus)
    (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) (m : X →+ ℤ)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj A) :
    x ∈ SatakeTheory.supportedClasses (ρ.latticeAmbient n k) A
        (ρ.isClosed_semiInfiniteClosure P' n m) ↔
      x ∈ ⨆ (l) (_ : P.DominanceLE m l),
        (ρ.weightSubspace P n l A).map (inclusion ρ (l P.twoRho)) := by
  simp only [ρ.weightSubspace_eq_closureWeights P hG hA]
  exact SatakeTheory.mem_supportedClasses_closure_iff hG hA htorus hneg

end Filtrations

variable {d : ℕ → ℕ} (γ : InclusionClasses ρ d)

/-- **Cohomology is an exact and faithful functor to finite-dimensional vector spaces.** -/
theorem exact_faithful_cohomology (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) :
    PreservesFiniteLimits (ρ.cohomology P γ) ∧ PreservesFiniteColimits (ρ.cohomology P γ) ∧
      (ρ.cohomology P γ).Faithful ∧ ∀ A, Module.Finite k ((ρ.cohomology P γ).obj A) :=
  have h := LanglandsSatake.exact_cohomology hG P ρ γ hγ
  ⟨h.1, h.2, LanglandsSatake.faithful_cohomology hG P ρ γ hγ,
    LanglandsSatake.finite_cohomology hG P ρ γ hγ⟩

variable {γ} in
/-- **The determinant class acts nilpotently.** -/
theorem isNilpotent_cohomologyCupMap (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) {j : Fin ρ.count}
    (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n) (A : ρ.SatakeCategory P) :
    IsNilpotent (R := Module.End k ((ρ.cohomology P γ).obj A))
      ((ρ.cohomologyCupMap P hc).app A).hom := by
  let T : Module.End k ((ρ.cohomology P γ).obj A) := ((ρ.cohomologyCupMap P hc).app A).hom
  let V := (ρ.cohomologyGrading P γ).part A
  have := LanglandsSatake.finite_cohomology hG P ρ γ hγ A
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep ((ρ.cohomologyGrading P γ).independent A)
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨b', hb'⟩ := hfin.bddBelow
  have hpow : ∀ (N : ℕ) (e : ℤ) z, z ∈ V e → (T ^ N) z ∈ V (e + N * 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro e z hz
      rw [pow_succ', Module.End.mul_apply]
      have h := cohomologyCupMap_mem_grading ρ P hc A (ih e z hz)
      rwa [add_assoc, ← add_one_mul, ← Nat.cast_succ] at h
  refine ⟨(b - b' + 1).toNat, LinearMap.ext fun z => ?_⟩
  refine Submodule.iSup_induction V (motive := fun z => (T ^ (b - b' + 1).toNat) z = 0)
    (((ρ.cohomologyGrading P γ).iSup_eq_top A).ge trivial) (fun e z hz => ?_) (map_zero _)
    fun x y hx hy => by rw [map_add, hx, hy, add_zero]
  by_contra h0
  have h1 := hb' (a := e) fun h => h0 (by
    rw [(Submodule.mem_bot k).1 (h ▸ hz : z ∈ (⊥ : Submodule k _)), map_zero])
  have h2 := hb (a := e + (b - b' + 1).toNat * 2) fun h =>
    h0 ((Submodule.mem_bot k).1 (h ▸ hpow _ e z hz))
  omega

/-- **The support of the weights**: the object `IC_μ` exists and its cohomology has no part of
weight `l` unless `l` is below `μ`. -/
theorem cohomologyWeightPart_eq_bot_of_not_le (hG : HopfAlgebra.IsReductive k H) {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) :
    (∃ A : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P μ A) ∧
      ∀ A : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P μ A →
        ∀ l : X →+ ℤ, ¬ P.DominanceLE l μ → ρ.cohomologyWeightPart P γ A l = ⊥ := by
  refine ⟨MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ hμ,
    fun A hA l hl => ?_⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := A.property
  refine (part_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (cohomologyGrading_heq ρ P γ)
    (cohomologyWeightPart_heq ρ P γ A l) 0).2.2 <| germsInPrecomp_eq_bot (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι A _ (m := max a b) fun n hn => ?_
  have := WeightFunctorTests.weightFunctor_subsingleton_of_not_le ρ P n hG hμ hl
    (ha n ((le_max_left _ _).trans hn))
  exact (congrArg (Submodule.map _)
    (weightSubspace_eq_bot ρ P hG n (hb n ((le_max_right _ _).trans hn)) l)).trans
      (Submodule.map_bot _)

/-- **A weight of `IC_μ` alone in its degree**: if no other weight of that degree is below `μ`,
the part of weight `l` is all of that degree and has the dimension of `F_l` at a high level. -/
theorem cohomologyWeightPart_eq_part (hG : HopfAlgebra.IsReductive k H) {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P μ A) (l : X →+ ℤ)
    (h : ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho → ¬ P.DominanceLE m μ) :
    ρ.cohomologyWeightPart P γ A l = (ρ.cohomologyGrading P γ).part A (l P.twoRho) ∧
      ∃ n, ρ.IsIntersectionCohomology P n μ (StableSystem.obj A.obj n) ∧
        Module.finrank k (ρ.cohomologyWeightPart P γ A l) =
          Module.finrank k ((ρ.weightFunctor P n l).obj (StableSystem.obj A.obj n)) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := A.property
  let N := max (max a b) (StableSystem.start A.obj)
  have haN : a ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hbN : b ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have htop : ∀ n, N ≤ n → ρ.weightSubspace P n l (StableSystem.obj A.obj n) = ⊤ := fun n hn =>
    weightSubspace_eq_top_of_subsingleton ρ P hG n (hb n (hbN.trans hn)) l fun m hne he =>
      WeightFunctorTests.weightFunctor_subsingleton_of_not_le ρ P n hG hμ (h m hne he)
        (ha n (haN.trans hn))
  have heq : ρ.cohomologyWeightPart P γ A l = (ρ.cohomologyGrading P γ).part A (l P.twoRho) :=
    (part_of_heq (LanglandsSatake.cohomology_eq_comp P ρ γ) (cohomologyGrading_heq ρ P γ)
      (cohomologyWeightPart_heq ρ P γ A l) _).2.1 <| germsInPrecomp_eq_part (R := k)
        (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
        (τ := ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι
        (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
        (fun n M e x hx => ρ.levelTransition_mem_part γ n M e x hx) A _ _
        (m := N) fun n hn => (congrArg (Submodule.map _) (htop n hn)).trans (Submodule.map_top _)
  refine ⟨heq, N, ha N haN, ?_⟩
  let f : ((pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj (StableSystem.obj A.obj N))
      →ₗ[k] (totalPointPushforward (ρ.latticeAmbient N k)).obj (StableSystem.obj A.obj N) :=
    DirectSum.lof k ℤ (fun e =>
      ((pointPushforward (ρ.latticeAmbient N k) e).obj (StableSystem.obj A.obj N) : Type u))
      (l P.twoRho)
  have hN : StableSystem.start A.obj ≤ N := le_max_right _ _
  have hf : Function.Injective ((classAt ρ P γ A hN).comp f) :=
    (bijective_classAt ρ P γ A hN).1.comp (DirectSum.of_injective _)
  have hp : LinearMap.range ((classAt ρ P γ A hN).comp f) =
      (ρ.cohomologyGrading P γ).part A (l P.twoRho) :=
    (LinearMap.range_comp f _).trans (map_classAt_part ρ P γ A hN _)
  rw [heq, ← hp, LinearMap.finrank_range_of_inj hf,
    ← finrank_weightSubspace ρ P hG N (hb N hbN) l, htop N le_rfl, finrank_top]

/-- **The highest weight**: the part of weight `μ` of the cohomology of `IC_μ` is a line, and it is
all of the degree `⟨2ρ, μ⟩`. -/
theorem cohomologyWeightPart_self (hG : HopfAlgebra.IsReductive k H) {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ρ.cohomologyWeightPart P γ A μ = (ρ.cohomologyGrading P γ).part A (μ P.twoRho) ∧
      Module.finrank k (ρ.cohomologyWeightPart P γ A μ) = 1 := by
  obtain ⟨heq, n, hn, hd⟩ := cohomologyWeightPart_eq_part ρ P γ hG hμ hA μ fun m hne he hle => by
    obtain ⟨j, hj, hj0⟩ := P.exists_twoRho_eq_two_mul hG hle
    rw [AddMonoidHom.sub_apply, he, sub_self] at hj
    exact hne (sub_eq_zero.1 (hj0 (by omega))).symm
  exact ⟨heq, hd.trans (LanglandsSatake.finrank_weightFunctor_self hG P ρ hμ hn).2⟩

/-- **The weights decompose cohomology**: the cohomology of an object is the direct sum of its parts
of weight `l`, and those with `⟨2ρ, l⟩ = e` make up the degree `e`. -/
theorem isInternal_cohomologyWeightPart [DecidableEq (X →+ ℤ)] (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) (A : ρ.SatakeCategory P) :
    (DirectSum.IsInternal fun l => ρ.cohomologyWeightPart P γ A l) ∧
      ∀ e, ⨆ (l : X →+ ℤ) (_ : l P.twoRho = e), ρ.cohomologyWeightPart P γ A l =
        (ρ.cohomologyGrading P γ).part A e := by
  simp only [ρ.cohomologyWeightPart_eq_closureWeightPart P hG γ A]
  exact ⟨LanglandsSatake.isInternal_closureWeightPart ρ P γ hG hγ A,
    LanglandsSatake.biSup_closureWeightPart_eq ρ P γ hG hγ A⟩

attribute [local instance] zariskiTopologyPoints in
/-- **Mirković–Vilonen cycles**: for `t^l` in the orbit of `t^μ` the part of weight `l` of the
cohomology of `IC_μ` has the number of components of `S_l` in the closure of that orbit as
dimension. -/
theorem finrank_cohomologyWeightPart_eq_card (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) {μ l : X →+ ℤ} (hμ : P.IsDominant μ)
    {A : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P μ A)
    (hl : P.grassmannianPoint l ∈ P.arcOrbit μ) :
    Module.finrank k (ρ.cohomologyWeightPart P γ A l) =
      Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit μ))) := by
  obtain ⟨n, hn, h⟩ :=
    LanglandsSatake.exists_forall_finrank_closureWeightPart hG P ρ γ hγ hA
  rw [ρ.cohomologyWeightPart_eq_closureWeightPart P hG γ A]
  exact (h l).trans
    (LanglandsSatake.finrank_weightFunctor_intersectionCohomology hG P ρ n l hμ hn hl).1

/-- **Lines**: the cohomology of `IC_μ` is one-dimensional exactly if `μ` is orthogonal to the
roots, as all `μ` are for a torus. -/
theorem finrank_cohomology_eq_one_iff (hG : HopfAlgebra.IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n)) {μ : X →+ ℤ} (hμ : P.IsDominant μ)
    {A : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    Module.finrank k ((ρ.cohomology P γ).obj A) = 1 ↔ ∀ α ∈ P.positiveRoots, μ α = 0 := by
  let wt := LanglandsSatake.weightGrading ρ P γ hG hγ
  constructor
  · intro h1
    by_contra! hne
    obtain ⟨a, b, hab, ha, hb⟩ :=
      LanglandsSatake.exists_two_closureWeightPart_ne_bot hG P ρ γ hγ hμ hne hA
    exact hab (LanglandsSatake.degree_unique_of_finrank_eq_one wt h1 ha hb)
  · intro hc
    have htop : ρ.cohomologyWeightPart P γ A μ = ⊤ := by
      rw [ρ.cohomologyWeightPart_eq_closureWeightPart P hG γ A]
      refine eq_top_iff.2 ((wt.iSup_eq_top A).ge.trans (iSup_le fun l => ?_))
      by_cases hl : l = μ
      · exact hl ▸ le_rfl
      · exact (not_not.1 fun h => hl (LanglandsSatake.eq_of_grassmannianPoint_mem_central hG P ρ
          hc (LanglandsSatake.mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ hμ hA
            h))).le.trans bot_le
    rw [← finrank_top, ← htop]
    exact (cohomologyWeightPart_self ρ P γ hG hμ hA).2

end Reductive

/-- So some object has a line as its part of weight `μ`, for every dominant `μ`. -/
theorem exists_cohomologyWeightPart_line {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
    (P : HopfAlgebra.BorelTorus k H X)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (structureModule (ρ.latticeAmbient n k))) (d n))
    (hG : HopfAlgebra.IsReductive k H) {μ : X →+ ℤ} (hμ : P.IsDominant μ) :
    ∃ A : ρ.SatakeCategory P,
      ρ.cohomologyWeightPart P γ A μ = (ρ.cohomologyGrading P γ).part A (μ P.twoRho) ∧
      Module.finrank k ((ρ.cohomologyGrading P γ).part A (μ P.twoRho)) = 1 :=
  have ⟨A, hA⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ hμ
  have h := cohomologyWeightPart_self ρ P γ hG hμ hA
  ⟨A, h.1, h.1 ▸ h.2⟩

section Trivial

open TrivialGroup

attribute [local instance] isIso_pointAmbient_hom preservesFiniteLimits_pointPushforward
  preservesFiniteColimits_pointPushforward

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
/-- The orbit of weight zero of the trivial group has no boundary. -/
theorem trivial_boundary_eq_empty (n : ℕ) :
    (pointRealisation k).semiInfiniteBoundary (borelTorus k) n 0 = ∅ := by
  have h1 : ∀ g : LoopGroup k k k,
      loopQuotientPoint k k (CommAlgCat.of k k) g ∈ (borelTorus k).semiInfiniteOrbit 0 :=
    fun g => ⟨g, fun a ha => by rw [(Submodule.mem_bot k).1 ha, map_zero],
      congrArg _ (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩
  rw [MatrixRealisation.semiInfiniteBoundary,
    Set.eq_empty_of_forall_notMem (s := (pointRealisation k).levelPoints n _)
      (by rintro _ ⟨g, hg, -⟩; exact hg.2.2 (h1 g)), closure_empty]

omit [CharZero k] in
/-- It fills every level, whatever Borel subgroup is taken. -/
theorem trivial_closure_eq_univ (P' : HopfAlgebra.BorelTorus k k PUnit.{u + 1}) (n : ℕ) :
    (pointRealisation k).semiInfiniteClosure P' n 0 = Set.univ := by
  have := RationalPoint.subsingleton ((pointRealisation k).latticeAmbient n k)
  have hb : (pointRealisation k).IsBounded n (1 : LoopGroup k k k) :=
    map_one (ArcGroup.toLoopGroup k k k) ▸
      LoopPointTests.isBounded_arc (pointRealisation k) n (1 : ArcGroup k k k)
  have hm : loopQuotientPoint k k (CommAlgCat.of k k) 1 ∈ P'.semiInfiniteOrbit 0 :=
    ⟨1, fun a ha => by
      show algebraMap k (LaurentSeries k) (Coalgebra.counit (R := k) a) = 0
      rw [P'.isUnipotentRadical.1.2.1.1.counit_eq_zero ha, map_zero],
      congrArg _ (by rw [SchubertVarietyTests.loopPoint_zero, mul_one])⟩
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((pointRealisation k).loopClosedPoint n 1)]
  exact WeightFunctorTests.mem_closure_of_mem _ _ hb hm

/-- For the trivial group weight zero takes all of degree zero at every level. -/
theorem trivial_weightSubspace_eq_top (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf
      ((pointRealisation k).latticeAmbient n k))) :
    (pointRealisation k).weightSubspace (borelTorus k) n 0 M = ⊤ :=
  weightSubspace_eq_top _ _ n 0 (trivial_boundary_eq_empty k n)
    (fun P' => trivial_closure_eq_univ k P' n) M

/-- For the trivial group the unit has non-zero cohomology of degree zero and weight zero. -/
theorem trivial_exists_ne_zero :
    ∃ z : ((pointRealisation k).cohomology (borelTorus k) (levelClass k)).obj (unitObject k),
      z ∈ ((pointRealisation k).cohomologyGrading (borelTorus k) (levelClass k)).part _ 0 ∧
      z ∈ (pointRealisation k).cohomologyWeightPart (borelTorus k) (levelClass k) _ 0 ∧
      z ≠ 0 := by
  obtain ⟨x, hx⟩ :=
    RationalPoint.exists_degreeZero_ne_zero ((pointRealisation k).latticeAmbient 0 k)
  let y : (totalPointPushforward ((pointRealisation k).latticeAmbient 0 k)).obj
      (StableSystem.obj (unitObject k).obj 0) :=
    DirectSum.lof k ℤ (fun e => ((pointPushforward ((pointRealisation k).latticeAmbient 0 k) e).obj
      (structureModule ((pointRealisation k).latticeAmbient 0 k)) : Type u)) 0 x
  have hmem := classAt_mem_grading _ (borelTorus k) (levelClass k) (unitObject k) (n := 0) le_rfl
    (e := 0) (x := y) ⟨x, rfl⟩
  refine ⟨classAt _ _ _ (unitObject k) (n := 0) le_rfl y, hmem, ?_, fun h => hx ?_⟩
  · rw [cohomologyWeightPart_eq _ _ _ _ 0 fun n => trivial_weightSubspace_eq_top k n _]
    simpa using hmem
  · have hy : y = 0 := (bijective_classAt _ _ _ _ _).1
      (h.trans (map_zero _).symm)
    exact ((DirectSum.component.lof_self k (M := fun e =>
      ((pointPushforward ((pointRealisation k).latticeAmbient 0 k) e).obj
        (structureModule ((pointRealisation k).latticeAmbient 0 k)) : Type u)) 0 x).symm.trans
      ((congrArg (DirectSum.component k ℤ (fun e =>
        ((pointPushforward ((pointRealisation k).latticeAmbient 0 k) e).obj
          (structureModule ((pointRealisation k).latticeAmbient 0 k)) : Type u)) 0) hy).trans
            (map_zero _)))

/-- The grading puts that class in degree zero only. -/
theorem trivial_notMem_of_ne (z : ((pointRealisation k).cohomology (borelTorus k)
    (levelClass k)).obj (unitObject k))
    (hz : z ∈ ((pointRealisation k).cohomologyGrading (borelTorus k) (levelClass k)).part _ 0)
    (h0 : z ≠ 0) {e : ℤ} (he : e ≠ 0) :
    z ∉ ((pointRealisation k).cohomologyGrading (borelTorus k) (levelClass k)).part _ e :=
  fun h => h0 (Submodule.disjoint_def.1
    ((((pointRealisation k).cohomologyGrading (borelTorus k) (levelClass k)).independent
      _).pairwiseDisjoint he) z h hz)

/-- For the trivial group the classes of the levels commute with the identities. -/
theorem trivial_commutes :
    (pointRealisation k).CommutesWithCup (levelClass k) fun n =>
      Ext.mk₀ (𝟙 (structureModule ((pointRealisation k).latticeAmbient n k))) :=
  commutes_id _ _

/-- The classes of the levels do not commute with a family which is zero at level zero only. -/
theorem trivial_not_commutes :
    ¬ (pointRealisation k).CommutesWithCup (levelClass k) fun n => if n = 0 then 0 else
      Ext.mk₀ (𝟙 (structureModule ((pointRealisation k).latticeAmbient n k))) := by
  obtain ⟨x, hx⟩ :=
    RationalPoint.exists_degreeZero_ne_zero ((pointRealisation k).latticeAmbient 0 k)
  exact not_commutes _ _ (n := 0) (if_pos rfl) (if_neg Nat.one_ne_zero)
    (isFundamentalClass_levelClass k 0)
    (totalGysinMap_ne_zero (isFundamentalClass_levelClass k 0) hx)

/-- The determinant classes of the trivial group commute and act as zero. -/
theorem trivial_cohomologyCupMap_determinantClass (j : Fin (pointRealisation k).count)
    (hc : (pointRealisation k).CommutesWithCup (levelClass k)
      (fun n => (pointRealisation k).determinantClass j n))
    (z : ((pointRealisation k).cohomology (borelTorus k) (levelClass k)).obj (unitObject k)) :
    (((pointRealisation k).cohomologyCupMap (borelTorus k) hc).app (unitObject k)).hom z = 0 :=
  cohomologyCupMap_zero _ _ hc (determinantClass_eq_zero k j) _ z

/-- The determinant classes of the trivial group commute with the classes of the levels. -/
theorem trivial_commutes_determinantClass (j : Fin (pointRealisation k).count) :
    (pointRealisation k).CommutesWithCup (levelClass k)
      (fun n => (pointRealisation k).determinantClass j n) :=
  commutes_of_cup_zero _ _ _ (determinantClass_eq_zero k j)

end Trivial

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- At level zero the closure of the orbit of weight zero of `GL₂` is the point. -/
theorem glTwo_closure_zero :
    (standard k).semiInfiniteClosure (glTwo k) 0 0 = Set.univ := by
  have := (standard k).isIso_latticeAmbient_zero_hom k
  have := RationalPoint.subsingleton ((standard k).latticeAmbient 0 k)
  have hb : (standard k).IsBounded 0 (1 : LoopGroup k (G k) k) :=
    map_one (ArcGroup.toLoopGroup k (G k) k) ▸
      LoopPointTests.isBounded_arc (standard k) 0 (1 : ArcGroup k (G k) k)
  have hm : loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∈ (glTwo k).semiInfiniteOrbit 0 :=
    ⟨1, fun a ha => by
      show algebraMap k (LaurentSeries k) (Coalgebra.counit (R := k) a) = 0
      rw [(glTwo k).isUnipotentRadical.1.2.1.1.counit_eq_zero ha, map_zero],
      congrArg _ (by rw [SchubertVarietyTests.loopPoint_zero, mul_one])⟩
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((standard k).loopClosedPoint 0 1)]
  exact WeightFunctorTests.mem_closure_of_mem _ _ hb hm

/-- For `GL₂` at level zero the weight `(1, 1)` has not all of degree zero, as the weight zero
does not kill the class of the base point. -/
theorem glTwo_weightSubspace_ne_top :
    ∃ M, (standard k).weightSubspace (glTwo k) 0 (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) M
      ≠ ⊤ := by
  let l : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  have hl : l (glTwo k).twoRho = 0 := by simp [l, WeightFunctorTests.twoRho_glTwo]
  have hne : (0 : ℤ × ℤ →+ ℤ) ≠ l := fun h0 => by
    simpa [l] using DFunLike.congr_fun h0 ((1, 0) : ℤ × ℤ)
  have := (standard k).isIso_latticeAmbient_zero_hom k
  have := LanglandsSatake.connectedSpace_glTwo k
  exact exists_weightSubspace_ne_top (standard k) (glTwo k) (LanglandsSatake.isReductive_glTwo k) 0
    hne hl (AddMonoidHom.zero_apply _) (glTwo_closure_zero k)

/-- For `GL₂` at level one the cohomology of `IC_(1,0)`, that of a projective line in the degrees
`1` and `-1`, has the line of weight `(1, 0)`, a non-zero part of weight `(0, 1)` and none of
weight zero. -/
theorem glTwo_weightSubspace_minuscule :
    ∃ A, (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) A ∧
      Module.finrank k ((standard k).weightSubspace (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) A) = 1 ∧
      0 < Module.finrank k
        ((standard k).weightSubspace (glTwo k) 1 (AddMonoidHom.snd ℤ ℤ) A) ∧
      Module.finrank k ((standard k).weightSubspace (glTwo k) 1 0 A) = 0 := by
  have hG := LanglandsSatake.isReductive_glTwo k
  have hm : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)
  have hb := LanglandsSatake.isBounded_glTwo_loopPoint k 1 (l := AddMonoidHom.fst ℤ ℤ) fun i => by
    fin_cases i <;> simp [e]
  obtain ⟨⟨A, hA, hsat⟩, -⟩ :=
    WeightFunctorTests.finrank_weightFunctor_self (standard k) (glTwo k) 1 hG hm hb
  obtain ⟨h1, h2, h3⟩ := (WeightFunctorTests.glTwo_minuscule k).2.2 A hA
  refine ⟨A, hA, ?_⟩
  simp only [finrank_weightSubspace (standard k) (glTwo k) hG 1 hsat]
  exact ⟨h1, h2, h3⟩

/-- **The cohomology of a projective line**: for `GL₂` the system `IC_(1,0)` exists, its part of
weight `(1, 0)` is a line and all of degree `1`, and its part of weight `(0, 1)` is not zero and
all of degree `-1`. -/
theorem glTwo_cohomology_minuscule {d : ℕ → ℕ} (γ : InclusionClasses (standard k) d) :
    ∃ A, (standard k).IsIntersectionCohomologySystem (glTwo k) (AddMonoidHom.fst ℤ ℤ) A ∧
      (standard k).cohomologyWeightPart (glTwo k) γ A (AddMonoidHom.fst ℤ ℤ) =
        ((standard k).cohomologyGrading (glTwo k) γ).part A 1 ∧
      Module.finrank k (((standard k).cohomologyGrading (glTwo k) γ).part A 1) = 1 ∧
      (standard k).cohomologyWeightPart (glTwo k) γ A (AddMonoidHom.snd ℤ ℤ) =
        ((standard k).cohomologyGrading (glTwo k) γ).part A (-1) ∧
      0 < Module.finrank k (((standard k).cohomologyGrading (glTwo k) γ).part A (-1)) := by
  let := zariskiTopologyPoints (F := loopQuotient k (G k))
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hm : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)
  obtain ⟨A, hA⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem hG (glTwo k)
    (standard k) hm
  have h1 : (AddMonoidHom.fst ℤ ℤ) (glTwo k).twoRho = 1 := by
    simp [WeightFunctorTests.twoRho_glTwo]
  have h2 : (AddMonoidHom.snd ℤ ℤ) (glTwo k).twoRho = -1 := by
    simp [WeightFunctorTests.twoRho_glTwo]
  obtain ⟨e1, d1⟩ := cohomologyWeightPart_self (standard k) (glTwo k) γ hG hm hA
  obtain ⟨e2, n, hn, d2⟩ := cohomologyWeightPart_eq_part (standard k) (glTwo k) γ hG hm hA
    (AddMonoidHom.snd ℤ ℤ) fun m hne he hle => hne <| AddMonoidHom.ext fun p => by
      have hs := (LanglandsSatake.glTwo_sum_positiveCoroots k hle).1
      rw [h2, WeightFunctorTests.twoRho_glTwo, show ((1, -1) : ℤ × ℤ) = (1, 0) - (0, 1) by simp,
        map_sub] at he
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_fst] at hs
      rw [show p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • (0, 1) by ext <;> simp, map_add, map_zsmul,
        map_zsmul, show m (1, 0) = 0 by omega, show m (0, 1) = 1 by omega]
      simp
  rw [h1] at e1
  rw [h2] at e2
  refine ⟨A, hA, e1, e1 ▸ d1, e2, e2 ▸ ?_⟩
  obtain ⟨hfin, -, hcard⟩ := LanglandsSatake.finrank_weightFunctor_eq_card_of_avoids_smaller hG
    (glTwo k) (standard k) hm hn (AddMonoidHom.snd ℤ ℤ) fun ν hν hle hne =>
      absurd (LanglandsSatake.eq_fst_of_dominanceLE k hν hle) hne
  have : Nonempty (irreducibleComponents ↥((glTwo k).semiInfiniteOrbit (AddMonoidHom.snd ℤ ℤ) ∩
      closure ((glTwo k).arcOrbit (AddMonoidHom.fst ℤ ℤ)))) :=
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents ⟨_,
      HopfAlgebra.GrassmannianOrbitSanity.point_mem_semiInfiniteOrbit _ _,
        subset_closure (HopfAlgebra.GrassmannianOrbitSanity.point_snd_mem_arcOrbit_fst k)⟩⟩⟩
  rw [d2, hcard]
  exact Nat.card_pos

set_option maxHeartbeats 1000000 in
-- the members of a system are read through the inclusion of the Satake category
/-- **The determinant line on a projective line**: for `GL₂` some determinant class carries a
class of weight `(0, 1)` of the cohomology of `IC_(1,0)`, in degree `-1`, to a non-zero class of
degree `1`. -/
theorem glTwo_cupMap_ne_zero {d : ℕ → ℕ} (γ : InclusionClasses (standard k) d) :
    ∃ A, (standard k).IsIntersectionCohomologySystem (glTwo k) (AddMonoidHom.fst ℤ ℤ) A ∧
      ∃ (j : Fin (standard k).count)
        (hc : (standard k).CommutesWithCup γ fun n => (standard k).determinantClass j n),
        ∃ z ∈ (standard k).cohomologyWeightPart (glTwo k) γ A (AddMonoidHom.snd ℤ ℤ),
          (((standard k).cohomologyCupMap (glTwo k) hc).app A).hom z ≠ 0 ∧
          (((standard k).cohomologyCupMap (glTwo k) hc).app A).hom z ∈
            ((standard k).cohomologyGrading (glTwo k) γ).part A 1 := by
  let := zariskiTopologyPoints (F := loopQuotient k (G k))
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hm : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)
  have hy : (glTwo k).IsDominant (-AddMonoidHom.snd ℤ ℤ) :=
    (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)
  have hyμ := HopfAlgebra.GrassmannianOrbitSanity.point_snd_mem_arcOrbit_fst k
  have hne : (AddMonoidHom.fst ℤ ℤ) ≠ AddMonoidHom.snd ℤ ℤ := fun h => by
    simpa using DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)
  have h2 : (AddMonoidHom.snd ℤ ℤ) (glTwo k).twoRho = -1 := by
    simp [WeightFunctorTests.twoRho_glTwo]
  obtain ⟨A, hA, -, -, hsnd, -⟩ := glTwo_cohomology_minuscule k γ
  refine ⟨A, hA, ?_⟩
  obtain ⟨b, hb⟩ := A.property
  obtain ⟨a, ha⟩ := hA
  let N := max (max a b) (StableSystem.start A.obj)
  have hN : StableSystem.start A.obj ≤ N := le_max_right _ _
  have hIC := ha N ((le_max_left a b).trans (le_max_left _ _))
  have hsat := hb N ((le_max_right a b).trans (le_max_left _ _))
  have hby : (standard k).IsBounded N ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ)) := by
    obtain ⟨g, hg⟩ := hyμ
    exact (standard k).isBounded_of_class_eq hG (glTwo k) hg
      ((standard k).isBounded_toLoopGroup_mul hIC.1 g)
  obtain ⟨j, hj⟩ :=
    LanglandsSatake.exists_window_loopPoint_ne hG (glTwo k) (standard k) hIC.1 hby hne
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (standard k).weightSubspace (glTwo k) N (AddMonoidHom.snd ℤ ℤ)
      (StableSystem.obj A.obj N), v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have hpos := (LanglandsSatake.finrank_weightFunctor_intersectionCohomology hG (glTwo k)
      (standard k) N (AddMonoidHom.snd ℤ ℤ) hm hIC hyμ).2
    rw [← finrank_weightSubspace (standard k) (glTwo k) hG N hsat, h0, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨n, i, hi⟩ := LanglandsSatake.exists_determinantClass_comp_ne_zero hG (glTwo k)
    (standard k) hm hy hyμ hIC hby j hj (v := v) fun h0 => hv0
      ((bijOn_restriction_weightSubspace (standard k) (glTwo k) hG N hsat _).1.injOn hv
        (Submodule.zero_mem _) (h0.trans (map_zero _).symm))
  have hc := commutes_determinantClass (standard k) γ j
  let y : (totalPointPushforward ((standard k).latticeAmbient N k)).obj
      (StableSystem.obj A.obj N) :=
    DirectSum.lof k ℤ (fun e => ((pointPushforward ((standard k).latticeAmbient N k) e).obj
      (StableSystem.obj A.obj N) : Type)) ((AddMonoidHom.snd ℤ ℤ) (glTwo k).twoRho) v
  have hz := classAt_mem_grading (standard k) (glTwo k) γ A hN
    (e := (AddMonoidHom.snd ℤ ℤ) (glTwo k).twoRho) (x := y) ⟨v, rfl⟩
  rw [h2] at hz
  refine ⟨j, hc, _, hsnd.ge hz, fun h0 => ?_, ?_⟩
  · rw [cohomologyCupMap_classAt] at h0
    exact LanglandsSatake.pointPushforwardCup_lof_ne_zero _ v i hi
      ((bijective_classAt _ _ _ _ _).1 (h0.trans (map_zero _).symm))
  · simpa using cohomologyCupMap_mem_grading (standard k) (glTwo k) hc A hz

/-- So the determinant class need not act as zero. -/
theorem exists_cupMap_determinantClass_ne_zero :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra k H) (ρ : MatrixRealisation k H)
      (P : HopfAlgebra.BorelTorus k H (ℤ × ℤ)) (γ : InclusionClasses ρ fun _ => 0)
      (j : Fin ρ.count) (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n),
      ρ.cohomologyCupMap P hc ≠ 0 := by
  obtain ⟨A, -, j, hc, z, -, h0, -⟩ := glTwo_cupMap_ne_zero k (d := fun _ => 0) fun _ => 0
  refine ⟨_, _, _, standard k, glTwo k, _, j, hc, fun h => h0 ?_⟩
  rw [h]
  rfl

/-- **With no sign and no factor**: some element of a level has a cup product with the determinant
class whose class is not zero, and the determinant class carries the one class to the other. -/
theorem exists_cupMap_classAt_ne_zero :
    ∃ (H X : Type) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : AddCommGroup X)
      (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (ρ : MatrixRealisation k H)
      (P : HopfAlgebra.BorelTorus k H X) (γ : InclusionClasses ρ fun _ => 0) (j : Fin ρ.count)
      (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n) (A : ρ.SatakeCategory P) (n : ℕ)
      (hn : StableSystem.start A.obj ≤ n)
      (x y : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)),
      ((pointPushforwardCup (ρ.latticeAmbient n k) (ρ.determinantClass j n)).app _).hom x = y ∧
      classAt ρ P γ A hn y ≠ 0 ∧
      ((ρ.cohomologyCupMap P hc).app A).hom (classAt ρ P γ A hn x) = classAt ρ P γ A hn y := by
  obtain ⟨A, -, j, hc, z, -, h0, -⟩ := glTwo_cupMap_ne_zero k (d := fun _ => 0) fun _ => 0
  obtain ⟨n, hn, x, y, h⟩ := exists_classAt_of_ne_zero (standard k) (glTwo k) hc (A := A) h0
  exact ⟨_, _, _, _, _, _, _, standard k, glTwo k, _, j, hc, A, n, hn, x, y, h⟩

end GLTwo

end LanglandsStatement.Satake.CohomologyTests

end
