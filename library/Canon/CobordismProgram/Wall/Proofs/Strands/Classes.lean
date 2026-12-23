import Canon.CobordismLow.DimensionOne.Proofs.Lists.Walks
import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismProgram.Wall.Proofs.Strands.Regrading

/-!
# The classes of strands crossing a wall once, upwards

A strand over `k + 1` cut levels which meets a wall at most once, and then upwards, away from the
levels, is on the upper side exactly at the levels from its class on, where a class is one of the
`k + 2` slabs cut out by the levels.  So families of such strands with `m` labels are families of
points with `m (k + 2)` labels, and this regrading of the indices takes tuples of labels to tuples
of labels.

## Main definitions

* `CobordismProgram.Strands.classIndex`: the regrading `(⟨m⟩, [k]) ↦ ⟨m (k + 2)⟩`.

## Main results

* `CobordismProgram.Strands.isLocal_sigmaDesc_labelsHom_classIndex`: it keeps the labels local.
* `CobordismProgram.Strands.isLocal_whiskerLeft_classIndex`: restriction along it keeps local
  maps.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat
open CartesianMonoidalCategory (toUnit)
open CobordismLow
open CobordismLow.DimensionOne.Lists (slabMap slabMap_le slabMap_id slabMap_comp)
open CobordismLow.Local (Diagram Index IsTarget IsLocal corep corepMap sigmaDiagram sigmaι
  sigmaDesc segalIndex)

noncomputable section

namespace CobordismProgram.Strands

/-- The number of intervals between the cut levels of an index. -/
abbrev levels (U : Index 1) : ℕ :=
  (U.2.unop 0).len

/-- The number of labels times the number of classes. -/
abbrev classCount (U : Index 1) : ℕ :=
  Semiadditive.rank U.1 * (levels U + 2)

variable {U V W : Index 1}

/-- The class of a strand seen by the new levels of a map of indices. -/
def classSlab (f : U ⟶ V) (c : Fin (levels U + 2)) : Fin (levels V + 2) :=
  ⟨slabMap (f.2.unop 0).toOrderHom c, Nat.lt_succ_of_le (slabMap_le _ _)⟩

/-- The action of a map of indices on labels with classes. -/
def classFun (f : U ⟶ V) (β : Fin (classCount U)) : Fin (classCount V + 1) :=
  Fin.cases 0 (fun a ↦ (finProdFinEquiv (a, classSlab f (finProdFinEquiv.symm β).2)).succ)
    (f.1.hom.toFun (finProdFinEquiv.symm β).1.succ)

/-- The identity keeps labels with classes. -/
theorem classFun_id (β : Fin (classCount U)) : classFun (𝟙 U) β = β.succ := by
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective β
  have hc : classSlab (𝟙 U) c = c := Fin.ext (slabMap_id (Nat.lt_succ_iff.1 c.isLt))
  simp only [classFun, Equiv.symm_apply_apply]
  exact (Fin.cases_succ a).trans (by rw [hc])

/-- Classes of composites. -/
theorem classSlab_comp (f : U ⟶ V) (g : V ⟶ W) (c : Fin (levels U + 2)) :
    classSlab (f ≫ g) c = classSlab g (classSlab f c) :=
  Fin.ext (slabMap_comp (f.2.unop 0).toOrderHom (g.2.unop 0).toOrderHom c)

/-- Composites act on labels with classes one after the other. -/
theorem classFun_comp (f : U ⟶ V) (g : V ⟶ W) (β : Fin (classCount U)) :
    classFun (f ≫ g) β = (SegalGamma.ofFun (classFun g)).hom.toFun (classFun f β) := by
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective β
  change Fin.cases 0 _ (g.1.hom.toFun (f.1.hom.toFun _)) =
    (SegalGamma.ofFun (classFun g)).hom.toFun (Fin.cases 0 _ (f.1.hom.toFun _))
  simp only [Equiv.symm_apply_apply, classSlab_comp]
  generalize f.1.hom.toFun a.succ = x
  cases x using Fin.cases with
  | zero =>
    rw [show g.1.hom.toFun 0 = 0 from g.1.hom.map_point]
    rfl
  | succ b =>
    change Fin.cases 0 _ (g.1.hom.toFun b.succ) = classFun g (finProdFinEquiv (b, classSlab f c))
    simp only [classFun, Equiv.symm_apply_apply]

/-- **The regrading by classes.** A label at `k + 1` levels is `k + 2` labels of points, one for
each class. -/
def classIndex : Index 1 ⥤ Index 0 where
  obj U := Local.Index.mk (classCount U) ![]
  map f := (SegalGamma.ofFun (classFun f), 𝟙 _)
  map_id U := Prod.ext (SegalGamma.hom_ext fun j ↦ by
    cases j using Fin.cases with
    | zero => rfl
    | succ β => exact classFun_id β) rfl
  map_comp f g := Prod.ext (SegalGamma.hom_ext fun j ↦ by
    cases j using Fin.cases with
    | zero => rfl
    | succ β => exact classFun_comp f g β) (Category.comp_id _).symm

/-- Maps of indices without directions are given by their maps of labels. -/
theorem hom_ext_zero {A B : Index 0} {f g : A ⟶ B} (h : f.1 = g.1) : f = g :=
  Prod.ext h (Quiver.Hom.unop_inj (funext fun i ↦ i.elim0))

/-- There is one map from a single label to an index without labels. -/
theorem subsingleton_hom_origin (r : ℕ) (k : Fin 0 → SimplexCategory)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Subsingleton (Local.Index.mk r k ⟶ classIndex.obj (Semiadditive.origin, K)) :=
  ⟨fun f g ↦ hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ Fin.ext (by
    have h := ((Semiadditive.valuesEquiv _ _) f.1 β).isLt
    have h' := ((Semiadditive.valuesEquiv _ _) g.1 β).isLt
    change _ < 0 * _ + 1 at h
    change _ < 0 * _ + 1 at h'
    omega)))⟩

/-- The zero map of an index without directions. -/
abbrev zeroHom (A B : Index 0) : A ⟶ B :=
  (Semiadditive.zeroMap A.1 B.1, ⟨fun i ↦ i.elim0⟩)

/-- The inclusion of one label into a tuple. -/
abbrev inclHom (r : ℕ) (k : Fin 0 → SimplexCategory) (β : Fin r) :
    Local.Index.mk 1 k ⟶ Local.Index.mk r k :=
  (SegalGamma.ofFun fun _ ↦ β.succ, 𝟙 _)

/-- The inclusion of a label followed by a Segal morphism. -/
theorem inclHom_segalIndex (r : ℕ) (k : Fin 0 → SimplexCategory) (γ β : Fin r) :
    inclHom r k γ ≫ segalIndex r k β =
      if γ = β then 𝟙 _ else zeroHom (Local.Index.mk 1 k) (Local.Index.mk 1 k) := by
  refine hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_))
  obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
  change (if γ.succ.val = β.succ.val then (1 : Fin 2) else 0) = _
  by_cases h : γ = β
  · subst h
    simp only [if_true]
    rfl
  · rw [if_neg h, if_neg fun e ↦ h (Fin.succ_injective _ (Fin.ext e))]
    rfl

/-- The base point: the zero map out of one label. -/
def labelBase (k : Fin 0 → SimplexCategory) :
    (Functor.const (Index 1)).obj (𝟙_ SSet.{0}) ⟶ classIndex ⋙ corep (Local.Index.mk 1 k) where
  app U := SSet.const (zeroHom (Local.Index.mk 1 k) (classIndex.obj U))
  naturality _ _ f := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (hom_ext_zero (Semiadditive.zeroMap_comp (classIndex.map f).1)).symm

/-- **Regrading by classes keeps the labels local.** -/
theorem isLocal_sigmaDesc_labelsHom_classIndex (r : ℕ) (k : Fin 0 → SimplexCategory) :
    IsLocal (sigmaDesc (labelsHom classIndex r k)) := by
  classical
  let X : Fin r → Diagram 1 := fun _ ↦ classIndex ⋙ corep (Local.Index.mk 1 k)
  refine Coproduct.isLocal_sigmaDesc_of_axes (X := X) (fun _ ↦ labelBase k) (fun t K ↦ ?_) _
    (Coproduct.prodLift X fun γ ↦ Functor.whiskerLeft classIndex (corepMap (inclHom r k γ)))
    (fun U ↦ ?_) fun C _ t ↦ ?_
  · have := subsingleton_hom_origin 1 k K
    have : IsIso (toUnit ((X t).obj (Semiadditive.origin, K))) :=
      ⟨SSet.const (zeroHom _ _), SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        this.elim _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩
    exact isWeakEquivalence_of_isIso _
  · let proj : ∀ γ, (classIndex ⋙ corep (Local.Index.mk r k)).obj U ⟶ (X γ).obj U := fun γ ↦
      (Functor.whiskerLeft classIndex (corepMap (inclHom r k γ))).app U
    have hi : IsIso (Pi.lift proj) := by
      let val : ∀ {l}, (∏ᶜ fun γ ↦ (X γ).obj U).obj l → Fin r → Fin (classCount U + 1) :=
        fun {l} y γ ↦ Semiadditive.valuesEquiv _ _
          ((Pi.π (fun γ ↦ (X γ).obj U) γ).app l y).1 0
      let inv : (∏ᶜ fun γ ↦ (X γ).obj U) ⟶
          (classIndex ⋙ corep (Local.Index.mk r k)).obj U :=
        { app := fun l ↦ ↾fun y ↦ (SegalGamma.ofFun (val y), ⟨fun i ↦ i.elim0⟩)
          naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun y ↦ hom_ext_zero
            (congrArg SegalGamma.ofFun (funext fun γ ↦ congrArg
              (fun u : Local.Index.mk 1 k ⟶ classIndex.obj U ↦ Semiadditive.valuesEquiv _ _ u.1 0)
              (NatTrans.naturality_apply (Pi.π (fun γ ↦ (X γ).obj U) γ) a y))) }
      refine ⟨inv, SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_,
        Pi.hom_ext _ _ fun γ ↦ ?_⟩
      · refine hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun γ ↦ ?_))
        exact congrArg (fun u : Local.Index.mk 1 k ⟶ classIndex.obj U ↦
          Semiadditive.valuesEquiv _ _ u.1 0)
          (ConcreteCategory.congr_hom (congrArg (NatTrans.app · l) (Pi.lift_π proj γ)) f)
      · rw [Category.assoc, Pi.lift_π, Category.id_comp]
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
          hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_))
        obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    exact (Canon.IsWeakEquivalence.of_isIso (Pi.lift proj) |>
      (HigherCat.Bridge.isWeakEquivalence_iff _).1)
  · refine congrArg (fun u ↦ HomotopyClass.mk (Canon.mapSpace.precomp u (Local.model C)))
      (Semiadditive.prodDiagram_hom_ext _ fun γ ↦ ?_)
    rw [Category.assoc, Coproduct.prodLift_prodProj]
    by_cases h : γ = t
    · subst h
      rw [Semiadditive.axisIncl_prodProj]
      refine NatTrans.ext (funext fun U ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun u ↦ ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u)
        ((inclHom_segalIndex r k γ γ).trans (if_pos rfl))).trans (Category.id_comp _))
    · refine NatTrans.ext (funext fun U ↦ ?_)
      rw [Semiadditive.axisIncl_prodProj_of_ne _ _ h U]
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u)
        ((inclHom_segalIndex r k γ t).trans (if_neg h))).trans ?_)
      exact hom_ext_zero (Semiadditive.zeroMap_comp u.1)

/-- **Restriction along the regrading by classes keeps local maps.** -/
theorem isLocal_whiskerLeft_classIndex {X Y : Diagram 0} {α : X ⟶ Y} (hα : IsLocal α) :
    IsLocal (Functor.whiskerLeft classIndex α) :=
  isLocal_whiskerLeft_of_segal isLocal_sigmaDesc_labelsHom_classIndex hα

end CobordismProgram.Strands
