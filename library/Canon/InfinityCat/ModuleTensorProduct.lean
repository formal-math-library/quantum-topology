import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.PresentablyMonoidal

/-!
# Tensor products of modules over a symmetric monoidal infinity-category

The fibre product of two modules over their symmetric monoidal infinity-category `q` is read over
an index, which gives a finite set with one marked point for each of them.  Intervals are the index
of the two-sided bar construction, whose steps act on the object of the one module or on that of the
other.  The sets with two marked points are another: a point sent to the first marked point acts on
the first object and one sent to the second on the second.

A functor of pairs with values in a third module gives a functor on the bar construction with values
in the underlying infinity-category, by letting all steps act.  The third module is the tensor
product over `q` if this functor is universal among the balanced functors that preserve small
colimits in each variable.

## Main definitions

* `InfinityCat.TwoSidedIndex`: an index of pairs of objects of two modules.
* `InfinityCat.bilinearDomain`: the fibre product of two modules over an index.
* `InfinityCat.IsCocontinuousModuleFunctor` and `InfinityCat.cocontinuousModuleFunctors`.
* `InfinityCat.IsBilinearFunctor` and `InfinityCat.bilinearFunctors`.
* `InfinityCat.rightRestrictionToMonoidal`: a module with its action from the right.
* `InfinityCat.modulePairs.IsBalancedValue`: the functor on the bar construction that a functor of
  pairs gives.
* `InfinityCat.IsModuleTensorProduct`: a functor of pairs exhibits its target as the tensor product
  over `q`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Make the base point the first of two marked points, the marked one becoming the second. -/
def MarkedPos.markBase {n : ℕ} (x : MarkedPos Unit n) : MarkedPos (Fin 2) n :=
  match x with
  | .base => .marked 0
  | .marked _ => .marked 1
  | .elem i => .elem i

namespace MarkedFin

/-- The functor that makes the base point a further marked point and adds a new base point. -/
def markBase : MarkedFin.{u} Unit ⥤ MarkedFin.{u} (Fin 2) where
  obj x := of x.card
  map f := fun i => MarkedPos.markBase (f i)
  map_id _ := rfl
  map_comp {_ _ z} f g := funext fun i => by
    change MarkedPos.markBase ((f i).bind g) =
      (MarkedPos.markBase (f i)).bind fun j => MarkedPos.markBase (n := z.card) (g j)
    rcases f i with _ | _ | j <;> rfl

/-- For a functor to the sets with one marked point whose maps send no ordinary point to the base
point, sending all points to the marked one is natural. -/
def absorb {C : Type u} [Category.{0} C] (K : C ⥤ MarkedFin.{u} Unit)
    (hK : ∀ {x y : C} (f : x ⟶ y) (i : Fin (K.obj x).card), K.map f i ≠ MarkedPos.base) :
    K ⟶ (Functor.const C).obj (MarkedFin.of 0) where
  app _ := fun _ => MarkedPos.marked ()
  naturality x y f := by
    funext i
    change (K.map f i).bind (fun _ => MarkedPos.marked ()) = MarkedPos.marked ()
    rcases h : K.map f i with _ | a | j
    · exact absurd h (hK f i)
    · rfl
    · rfl

end MarkedFin

namespace NMarked

/-- Of two marked points keep the first, the second becoming the base point. -/
def keepFst (i : Fin 2) : Option Unit :=
  if i = 0 then some () else none

/-- Of two marked points keep the second, the first becoming the base point. -/
def keepSnd (i : Fin 2) : Option Unit :=
  if i = 1 then some () else none

/-- Both marked points become the one. -/
def keepBoth (_ : Fin 2) : Option Unit :=
  some ()

/-- Exchange two marked points. -/
def otherPoint (i : Fin 2) : Option (Fin 2) :=
  some i.rev

/-- The map from `N(Δᵒᵖ)` that sends `[n]` to the set of its `n` steps with two marked points: along
a map of intervals a step goes to the step covering it, to the first marked point if it lies before
the image, and to the second if it lies after it. -/
def cutBetween : NDelta.{u} 1 ⟶ NMarked.{u} (Fin 2) :=
  nerveMap (MarkedFin.cut ⋙ MarkedFin.markBase)

/-- The map from `N(Δᵒᵖ)` for actions from the right: the steps before the image of a map of
intervals go to the marked point, those after it to the base point. -/
def cutFirst : NDelta.{u} 1 ⟶ NMarked.{u} Unit :=
  cutBetween ≫ relabel keepFst

/-- If all uncovered steps are forgotten, this is the cut map to pointed finite sets. -/
theorem cutFirst_comp_collapse : cutFirst.{u} ≫ collapse = NDelta.cut 1 := by
  rw [← cut_collapse]
  change nerveMap (MarkedFin.cut ⋙ MarkedFin.markBase ⋙ MarkedFin.relabel.{u} keepFst ⋙
    MarkedFin.collapse) = nerveMap (MarkedFin.cut ⋙ MarkedFin.collapse)
  refine congrArg (fun F => nerveMap (MarkedFin.cut ⋙ F))
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (funext fun i => ?_))
  change ((MarkedPos.markBase (f i)).relabel keepFst).elem? = (f i).elem?
  rcases f i with _ | _ | j <;> rfl

/-- All steps of an interval go to the one marked point. -/
noncomputable def absorbSteps : NDelta.{u} 1 ⊗ Δ[1] ⟶ NMarked.{u} Unit :=
  nerveHomotopy (MarkedFin.absorb (MarkedFin.cut ⋙ MarkedFin.markBase ⋙ MarkedFin.relabel keepBoth)
    fun f i => by
      change (MarkedPos.markBase (MarkedFin.cut.map f i)).relabel keepBoth ≠ MarkedPos.base
      rcases MarkedFin.cut.map f i with _ | a | j <;>
        simp [MarkedPos.markBase, MarkedPos.relabel, keepBoth])

end NMarked

/-- An index of pairs of objects of two modules: a simplicial set with maps to the finite sets with
one marked point, for the object of the first module and for that of the second.  A map of indices
says for each point on which of the two objects it acts. -/
abbrev TwoSidedIndex : Type (u + 1) :=
  (B : SSet.{u}) × (B ⟶ NMarked.{u} Unit) × (B ⟶ NMarked.{u} Unit)

/-- The intervals, for the two-sided bar construction: the steps before the image of a map act on
the object of the first module, from the right, and those after it on that of the second, from the
left. -/
abbrev TwoSidedIndex.intervals : TwoSidedIndex.{u} :=
  ⟨_, NMarked.cutFirst, NMarked.cut⟩

/-- The finite sets with two marked points, the first for the first module and the second for the
second. -/
abbrev TwoSidedIndex.twoPoints : TwoSidedIndex.{u} :=
  ⟨_, NMarked.relabel NMarked.keepFst, NMarked.relabel NMarked.keepSnd⟩

variable {V N M T : SSet.{u}} (q : V ⟶ NFin.{u})
  (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V) (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)
  (sT : T ⟶ NMarked.{u} Unit) (rT : T ⟶ V)

/-- An object of a module over an index, with its image in the algebra and its index. -/
noncomputable def overIndex {B : SSet.{u}} (b : B ⟶ NMarked.{u} Unit) : pullback sN b ⟶ V ⊗ B :=
  lift (pullback.fst _ _ ≫ rN) (pullback.snd _ _)

/-- The index of an object of a module over it. -/
@[reassoc (attr := simp)]
theorem overIndex_snd {B : SSet.{u}} (b : B ⟶ NMarked.{u} Unit) :
    overIndex sN rN b ≫ snd _ _ = pullback.snd _ _ :=
  lift_snd _ _

/-- The image in the algebra of an object of a module over an index. -/
@[reassoc (attr := simp)]
theorem overIndex_fst {B : SSet.{u}} (b : B ⟶ NMarked.{u} Unit) :
    overIndex sN rN b ≫ fst _ _ = pullback.fst _ _ ≫ rN :=
  lift_fst _ _

/-- The fibre product of two modules over their algebra, read over an index: an index together with
an object of each module over it, the two having the same image in the algebra.  Over the intervals,
which are taken if no index is given, it is the two-sided bar construction `N ×_V M`.  The sets with
two marked points are another index, for functors of pairs with values in a module.  For
infinity-categories tensored over a monoidal one from the right and from the left, as in the source,
it is their fibre product over the latter: `InfinityCat.isPullback_tensored_intervals`.

See more: lurie-ha p.733 ; lurie-ha p.734 ; lurie-ha p.594
Convention: for modules over a commutative algebra, over any index: the intervals give the two-sided bar construction over `N(Δ)ᵒᵖ`; for bilinear maps it is replaced by their index, the sets with two marked points, whose maps say for each point on which variable it acts; it is defined for any maps. -/
noncomputable abbrev bilinearDomain (I : TwoSidedIndex.{u} := .intervals) : SSet.{u} :=
  pullback (overIndex sN rN I.2.1) (overIndex sM rM I.2.2)

/-- The pairs of an object of each of two modules, over the sets with two marked points. -/
noncomputable abbrev modulePairs : SSet.{u} :=
  bilinearDomain sN rN sM rM .twoPoints

namespace bilinearDomain

/-- The projection to the first module. -/
noncomputable def fstVar (I : TwoSidedIndex.{u} := .twoPoints) :
    bilinearDomain sN rN sM rM I ⟶ N :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The projection to the second module. -/
noncomputable def sndVar (I : TwoSidedIndex.{u} := .twoPoints) :
    bilinearDomain sN rN sM rM I ⟶ M :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The map to the index, such as the sets with two marked points. -/
noncomputable def toBase (I : TwoSidedIndex.{u} := .twoPoints) :
    bilinearDomain sN rN sM rM I ⟶ I.1 :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The map to the commutative algebra. -/
noncomputable def toAlgebra (I : TwoSidedIndex.{u} := .twoPoints) :
    bilinearDomain sN rN sM rM I ⟶ V :=
  fstVar sN rN sM rM I ≫ rN

/-- The second projection has the same index. -/
theorem toBase_eq (I : TwoSidedIndex.{u} := .twoPoints) :
    toBase sN rN sM rM I =
      (pullback.snd _ _ ≫ pullback.snd _ _ : bilinearDomain sN rN sM rM I ⟶ _) := by
  have := congrArg (· ≫ snd _ _) (pullback.condition :
    pullback.fst (overIndex sN rN I.2.1) (overIndex sM rM I.2.2) ≫ _ = _)
  simp only [Category.assoc, overIndex_snd] at this
  exact this

/-- The projection to the first module lies over the first map of the index. -/
theorem fstVar_comp_index (I : TwoSidedIndex.{u}) :
    fstVar sN rN sM rM I ≫ sN = toBase sN rN sM rM I ≫ I.2.1 := by
  rw [fstVar, Category.assoc, pullback.condition, toBase, Category.assoc]

/-- The projection to the second module lies over the second map of the index. -/
theorem sndVar_comp_index (I : TwoSidedIndex.{u}) :
    sndVar sN rN sM rM I ≫ sM = toBase sN rN sM rM I ≫ I.2.2 := by
  rw [sndVar, toBase_eq _ _ _ _ I, Category.assoc, pullback.condition, Category.assoc]

/-- The projection to the first module lies over forgetting the second marked point. -/
theorem fstVar_comp :
    fstVar sN rN sM rM ≫ sN = toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepFst :=
  fstVar_comp_index sN rN sM rM _

/-- The projection to the second module lies over forgetting the first marked point. -/
theorem sndVar_comp :
    sndVar sN rN sM rM ≫ sM = toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepSnd :=
  sndVar_comp_index sN rN sM rM _

/-- The two variables have the same image in the algebra. -/
theorem sndVar_comp_algebra (I : TwoSidedIndex.{u} := .twoPoints) :
    sndVar sN rN sM rM I ≫ rM = toAlgebra sN rN sM rM I := by
  have := congrArg (· ≫ fst _ _) (pullback.condition :
    pullback.fst (overIndex sN rN I.2.1) (overIndex sM rM I.2.2) ≫ _ = _)
  simp only [Category.assoc, overIndex_fst] at this
  simp only [sndVar, toAlgebra, fstVar, Category.assoc]
  exact this.symm

/-- Over an object of the index, the pair of the two variables. -/
noncomputable def endsAt (I : TwoSidedIndex.{u}) (i : I.1 _⦋0⦌) :
    (fibre (toBase sN rN sM rM I) i : SSet.{u}) ⟶
      (fibre sN (I.2.1.app _ i) : SSet.{u}) ⊗ (fibre sM (I.2.2.app _ i) : SSet.{u}) :=
  lift (fibreMapOver I.2.1 _ (fstVar_comp_index sN rN sM rM I) i)
    (fibreMapOver I.2.2 _ (sndVar_comp_index sN rN sM rM I) i)

/-- Over the empty set, the pair of the two variables. -/
noncomputable def ends :
    (fibre (toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) ⟶
      (fibre sN (NMarked.pt 0) : SSet.{u}) ⊗ (fibre sM (NMarked.pt 0) : SSet.{u}) :=
  endsAt sN rN sM rM .twoPoints (NMarked.pt 0)

end bilinearDomain

/-- A map `F : N ⟶ T` between modules `(sN, rN)` and `(sT, rT)` over `q` is a *colimit-preserving
linear functor* if it commutes with the two structure maps, carries coCartesian edges to
coCartesian edges and its functor of underlying infinity-categories, the fibres over the empty
set, preserves small colimits.  The condition is written for any maps `sN`, `rN`, `sT`, `rT`: that
these are modules over a symmetric monoidal infinity-category is no part of it.

See more: lurie-ha p.623 ; lurie-ha p.594
Convention: small means `w`-small; linearity is taken with the coherence of a commutative algebra, and commuting with the structure maps is an equality of maps, these being isofibrations for modules. -/
def IsCocontinuousModuleFunctor (F : N ⟶ T) : Prop :=
  F ≫ rT = rN ∧ ∃ h : F ≫ sT = sN,
    (∀ e : N _⦋1⦌, IsCoCartesianEdge sN e → IsCoCartesianEdge sT (F.app _ e)) ∧
      SSet.PreservesSmallColimits.{w} (fibreMap F h (NMarked.pt 0))

/-- The infinity-category of colimit-preserving linear functors between two modules: in the
simplicial set of maps, the simplices over the structure maps all of whose vertices are
colimit-preserving linear functors.  It too is defined for any structure maps, of modules or not.

See more: lurie-ha p.623
Convention: as for a single functor, small means `w`-small and linearity has the coherence of a commutative algebra. -/
noncomputable def cocontinuousModuleFunctors : ((ihom N).obj T).Subcomplex :=
  fibre ((ihom N).map (lift sT rT)) (homVertexEquiv N _ (lift sN rN)) ⊓
    fullSubcomplex _
      {x | IsCocontinuousModuleFunctor.{w} sN rN sT rT ((homVertexEquiv N T).symm x)}

/-- A functor `F` from the fibre product of two modules over `V`, over an index, to `T` is a
*bilinear functor that preserves small colimits in each variable* if it carries the edges that are
coCartesian over the index to such edges of `T`, and over the objects of the index without points is
naturally equivalent to a functor of two variables that preserves small colimits in each.  Here `T`
may lie over a base `B` and an algebra `W`, to which the index and `V` map by `b` and `a`, and `F`
lies over these maps.

If `B` and `W` are points, `T` is any infinity-category and `F` inverts the coCartesian edges.  If
`T` is a module over `V`, then `F` is a bilinear map of modules.

For infinity-categories tensored over a monoidal one from the right and from the left, the bilinear
functors over the intervals with values over a point are the balanced functors preserving small
colimits in each variable: `InfinityCat.isBilinearFunctor_tensored_iff`.

That `V` is symmetric monoidal and `N`, `M` and `T` are modules or infinity-categories is no part of
the condition.

See more: lurie-ha p.734 ; lurie-ha p.714 ; lurie-ha p.594
Convention: colimits are asked over the objects without points, as `[0]`; over `[n]` this follows by the first condition when the actions preserve them, as in the source; the intervals, with points for `B` and `W`, give the source's functors; with values in a module they are the bilinear maps of modules (4.4.1), linear over the commutative algebra; small means `w`-small. -/
def IsBilinearFunctor {B W : SSet.{u}} (tB : T ⟶ B) (tW : T ⟶ W) (I : TwoSidedIndex.{u})
    (b : I.1 ⟶ B) (a : V ⟶ W) (F : bilinearDomain sN rN sM rM I ⟶ T) : Prop :=
  F ≫ tW = bilinearDomain.toAlgebra sN rN sM rM I ≫ a ∧
    ∃ h : F ≫ tB = bilinearDomain.toBase sN rN sM rM I ≫ b,
      (∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM I) e →
        IsCoCartesianEdge tB (F.app _ e)) ∧
      ∀ i, I.2.1.app _ i = NMarked.pt 0 → I.2.2.app _ i = NMarked.pt 0 →
        ∃ H : (fibre sN (I.2.1.app _ i) : SSet.{u}) ⊗ (fibre sM (I.2.2.app _ i) : SSet.{u}) ⟶
            fibre tB (b.app _ i),
          PreservesColimitsInEachVariable.{w} H ∧
            AreNaturallyEquivalent (fibreMapOver b F h i)
              (bilinearDomain.endsAt sN rN sM rM I i ≫ H)

/-- The infinity-category of bilinear functors that preserve small colimits in each variable: in the
simplicial set of maps from the fibre product of two modules to `T`, the simplices over the maps to
`B` and `W` all of whose vertices are such functors.  It too is defined for any structure maps, of
modules or not, and for any simplicial set `T`.

See more: lurie-ha p.734 ; lurie-ha p.714 ; lurie-ha p.573
Convention: as for a single functor, over any index and with values over any base: over the intervals, with values over a point, this is the source's full subcategory; with values in a module it consists of the bilinear maps of modules (4.4.1), linear over the commutative algebra; small means `w`-small. -/
noncomputable def bilinearFunctors {B W : SSet.{u}} (tB : T ⟶ B) (tW : T ⟶ W)
    (I : TwoSidedIndex.{u}) (b : I.1 ⟶ B) (a : V ⟶ W) :
    ((ihom (bilinearDomain sN rN sM rM I)).obj T).Subcomplex :=
  fibre ((ihom (bilinearDomain sN rN sM rM I)).map (lift tB tW))
      (homVertexEquiv _ _ (lift (bilinearDomain.toBase sN rN sM rM I ≫ b)
        (bilinearDomain.toAlgebra sN rN sM rM I ≫ a))) ⊓
    fullSubcomplex _
      {x | IsBilinearFunctor.{w} sN rN sM rM tB tW I b a ((homVertexEquiv _ T).symm x)}

namespace modulePairs

/-- The bilinear functors with values in a module over the same algebra. -/
abbrev IsBilinearFunctor (F : modulePairs sN rN sM rM ⟶ T) : Prop :=
  InfinityCat.IsBilinearFunctor.{w} sN rN sM rM sT rT .twoPoints
    (NMarked.relabel NMarked.keepBoth) (𝟙 V) F

/-- The infinity-category of bilinear functors with values in a module over the same algebra. -/
noncomputable abbrev bilinearFunctors : ((ihom (modulePairs sN rN sM rM)).obj T).Subcomplex :=
  InfinityCat.bilinearFunctors.{w} sN rN sM rM sT rT .twoPoints
    (NMarked.relabel NMarked.keepBoth) (𝟙 V)

/-- The only set with two marked points that has no others is the empty one. -/
theorem eq_pt_zero {i : (NMarked.{u} (Fin 2)) _⦋0⦌} {φ : Fin 2 → Option Unit}
    (h : (NMarked.relabel φ).app _ i = NMarked.pt 0) : i = NMarked.pt 0 := by
  obtain ⟨⟨n⟩, rfl⟩ := ComposableArrows.mk₀_surjective i
  obtain rfl : n = 0 :=
    congrArg (fun σ : ComposableArrows (MarkedFin.{u} Unit) 0 => (σ.obj 0).card) h
  rfl

variable {sN rN sM rM sT rT} in
/-- With values in a module the colimit condition is one over the empty set. -/
theorem isBilinearFunctor_iff {F : modulePairs sN rN sM rM ⟶ T} :
    IsBilinearFunctor.{w} sN rN sM rM sT rT F ↔
      F ≫ rT = bilinearDomain.toAlgebra sN rN sM rM ∧
        ∃ h : F ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth,
          (∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
            IsCoCartesianEdge sT (F.app _ e)) ∧
          ∃ H : (fibre sN (NMarked.pt 0) : SSet.{u}) ⊗ (fibre sM (NMarked.pt 0) : SSet.{u}) ⟶
              fibre sT (NMarked.pt 0),
            PreservesColimitsInEachVariable.{w} H ∧
              AreNaturallyEquivalent
                (fibreMapOver (NMarked.relabel NMarked.keepBoth) F h
                  (NMarked.pt.{u} (ι := Fin 2) 0))
                (bilinearDomain.ends sN rN sM rM ≫ H) := by
  refine and_congr (by rw [Category.comp_id]) (exists_congr fun h => and_congr Iff.rfl ?_)
  constructor
  · intro k
    exact k (NMarked.pt 0) rfl rfl
  · rintro k i hi -
    obtain rfl := eq_pt_zero hi
    exact k

end modulePairs

/-- A module over `q` with the action from the right of the monoidal infinity-category underlying
`q`: the steps before the image of a map of intervals act on its object. -/
noncomputable def rightRestrictionToMonoidal (hM : rM ≫ q = sM ≫ NMarked.collapse) :
    pullback sM NMarked.cutFirst.{u} ⟶ associativeMonoidalTotal q :=
  pullback.lift (pullback.fst _ _ ≫ rM) (pullback.snd _ _) (by
    rw [Category.assoc, hM, pullback.condition_assoc, NMarked.cutFirst_comp_collapse])

/-- Let `P` be a functor of pairs of objects of `N` and `M` with values in `T`.  A functor `Q` from
the two-sided bar construction `M ×_V N` to the underlying infinity-category of `T` is the *balanced
value* of `P` if natural coCartesian edges lead from the values of `P` to those of `Q`, which let
all steps of an interval act.  Here `j` takes an object of the bar construction to the same pair,
over the steps of its interval: those before the image of a map go to the point of `M`. -/
def modulePairs.IsBalancedValue (hN : rN ≫ q = sN ≫ NMarked.collapse)
    (hM : rM ≫ q = sM ≫ NMarked.collapse) (P : modulePairs sN rN sM rM ⟶ T)
    (Q : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ (fibre sT (NMarked.pt 0) : SSet.{u})) :
    Prop :=
  ∃ (j : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⟶ modulePairs sN rN sM rM)
    (G : pullback (rightRestrictionToMonoidal q sM rM hM)
      (commutativeModuleRestrictionToMonoidal q sN rN hN) ⊗ Δ[1] ⟶ T),
    (j ≫ bilinearDomain.sndVar sN rN sM rM = pullback.fst _ _ ≫ pullback.fst _ _ ∧
      j ≫ bilinearDomain.fstVar sN rN sM rM = pullback.snd _ _ ≫ pullback.fst _ _ ∧
      j ≫ bilinearDomain.toBase sN rN sM rM =
        barToBase (associativeMonoidal q) _ _ ≫ NMarked.cutBetween ≫
          NMarked.relabel NMarked.otherPoint) ∧
    G ≫ sT = barToBase (associativeMonoidal q) _ _ ▷ Δ[1] ≫ NMarked.absorbSteps ∧
    ι₀ ≫ G = j ≫ P ∧ ι₁ ≫ G = Q ≫ (fibre sT (NMarked.pt 0)).ι ∧
    ∀ x, IsCoCartesianEdge sT (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))

/-- A functor `P` of pairs of objects of modules `(sN, rN)` and `(sM, rM)` over `q` with values in a
module `(sT, rT)` *exhibits it as the tensor product of `M` and `N` over `q` in presentable
infinity-categories*: the infinity-category underlying the target is the geometric realisation of
the bar construction `[n] ↦ M ⊗ Vⁿ ⊗ N` among those with small colimits, as the first source defines
it, by `InfinityCat.BarRealization.isModuleTensorProduct_iff_isColimitCocone`. The tensor product
exists, by `InfinityCat.exists_isModuleTensorProduct`, and every such realisation is one, by
`InfinityCat.exists_isModuleTensorProduct_of_isColimitCocone`.

Here `q` is presentably symmetric monoidal, all three are modules in presentable
infinity-categories, `P` is linear in each variable and its balanced value `Q : M ×_V N ⟶ T`, on the
two-sided bar construction, is universal: it is balanced and preserves small colimits in each
variable, and for every infinity-category `E` with small colimits precomposition with `Q` is an
equivalence from the infinity-category of colimit-preserving functors `T ⟶ E` to that of balanced
functors `M ×_V N ⟶ E` that preserve small colimits in each variable.

Convention: the relative tensor product over a commutative algebra is given by its universal property for balanced functors, which are the bilinear ones; that the realisation of the bar construction has it is a theorem of the source, not part of this definition; small means `w`-small, for the colimits of given shapes in the source, the test infinity-categories being in the universe of `N` and `M`; the module structure of the tensor product is fixed by the linearity of `P`.

See more: lurie-ha p.734 ; lurie-ha p.598 ; ben-zvi-francis-nadler-integral-transforms p.12 -/
def IsModuleTensorProduct (P : modulePairs sN rN sM rM ⟶ T) : Prop :=
  (∃ hq, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, hq⟩) ∧
  ∃ (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM),
    IsPresentableCommutativeModule.{w} q sT rT ∧
    (P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM ∧
      P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth ∧
      ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
        IsCoCartesianEdge sT (P.app _ e)) ∧
    ∃ Q, modulePairs.IsBalancedValue q sN rN sM rM sT hN.1.comp_eq hM.1.comp_eq P Q ∧
      IsBalancedCocontinuous.{w} (associativeMonoidal q)
        (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q ∧
      ∀ (E : SSet.{u}) (_ : E.Quasicategory), HasSmallColimits.{w} E →
        ∃ R : (cocontinuousFunctors.{w} (fibre sT (NMarked.pt 0)) E : SSet.{u}) ⟶
            balancedFunctors.{w} (associativeMonoidal q)
              (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
              (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) E,
          R ≫ (balancedFunctors.{w} (associativeMonoidal q) _ _ E).ι =
              (cocontinuousFunctors.{w} (fibre sT (NMarked.pt 0)) E).ι ≫
                (MonoidalClosed.pre Q).app E ∧
            IsEquivalence R

end InfinityCat
