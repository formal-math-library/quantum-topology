import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# The part with duals of a target of any size, as a subdiagram

Let `C` be a `Γ`-object in a universe `w`. A vertex of `C` is a dual value when its path component
meets the image of a map to `C` from the lift of a small symmetric monoidal complete space with
duals. The simplices whose vertices are dual values form a subdiagram, included by path
components, through which every such map factors.

## Main definitions

* `CobordismLurie.DualizablePart.IsDualValue`
* `CobordismLurie.DualizablePart.dualPart C`: the subdiagram.

## Main results

* `CobordismLurie.DualizablePart.isComponentInclusion_dualPartIncl`
* `CobordismLurie.DualizablePart.exists_lift_dualPart`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie.AnyUniverse
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The path component of the vertex `c` meets the image of a map to `C` from the lift of a small
symmetric monoidal complete space with duals. -/
def IsDualValue (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (c : ((Functor.uncurry.obj C).obj d) _⦋0⦌) : Prop :=
  ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (h : liftGamma.{u} P ⟶ C),
    IsSymmetricMonoidalComplete P ∧ HasDuals P ∧
      ∃ p, SSet.π₀.mk (((Functor.uncurry.map h).app d).app (op ⦋0⦌) p) = SSet.π₀.mk c

variable {C}

/-- Dual values are closed under paths. -/
theorem IsDualValue.congr {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {c c' : ((Functor.uncurry.obj C).obj d) _⦋0⦌} (e : SSet.π₀.mk c = SSet.π₀.mk c')
    (h : IsDualValue C d c) : IsDualValue C d c' := by
  obtain ⟨P, f, hP, hd, p, hp⟩ := h
  exact ⟨P, f, hP, hd, p, hp.trans e⟩

/-- The structure maps keep dual values. -/
theorem IsDualValue.map {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    {c : ((Functor.uncurry.obj C).obj d) _⦋0⦌} (h : IsDualValue C d c) :
    IsDualValue C d' (((Functor.uncurry.obj C).map g).app (op ⦋0⦌) c) := by
  obtain ⟨P, f, hP, hd, p, hp⟩ := h
  refine ⟨P, f, hP, hd, ((Functor.uncurry.obj (liftGamma.{u} P)).map g).app (op ⦋0⦌) p, ?_⟩
  refine (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) p))
    ((Functor.uncurry.map f).naturality g)).trans ?_
  have e := congrArg (SSet.mapπ₀ ((Functor.uncurry.obj C).map g)) hp
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

variable (C)

/-- The simplices of `C` whose vertices are dual values. -/
def dualPart : SubDiagram (Functor.uncurry.obj C) where
  obj a := {s | ∀ v : op a.2.unop ⟶ op ⦋0⦌,
    IsDualValue C a.1 (((Functor.uncurry.obj C).obj a.1).map v s)}
  map := by
    rintro ⟨d, l⟩ ⟨d', l'⟩ ⟨g, φ⟩ s hs v
    refine Eq.mp (congrArg (IsDualValue C d') ?_) (IsDualValue.map g (hs (φ ≫ v)))
    show _ = ((Functor.uncurry.obj C).obj d').map v ((total (Functor.uncurry.obj C)).map
      ((g, φ) : (d, l) ⟶ (d', l')) s)
    exact (NatTrans.naturality_apply ((Functor.uncurry.obj C).map g) (φ ≫ v) s).trans
      (Functor.map_comp_apply _ φ v _)

/-- The part with duals, as a functor of two variables. -/
abbrev dualPartGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n := (dualPart C).curried

/-- Its inclusion. -/
abbrev dualPartIncl : dualPartGamma C ⟶ C := (dualPart C).curriedIncl

/-- A vertex lies in the part exactly when it is a dual value. -/
theorem mem_dualPart_zero_iff (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (c : ((Functor.uncurry.obj C).obj d) _⦋0⦌) :
    c ∈ (dualPart C).obj (d, op ⦋0⦌) ↔ IsDualValue C d c := by
  refine ⟨fun h => ?_, fun h v => ?_⟩
  · have e := h (𝟙 _)
    simp only [CategoryTheory.Functor.map_id] at e
    exact e
  · rw [show v = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    simp only [CategoryTheory.Functor.map_id]
    exact h

/-- **The part is a union of path components of every level.** -/
theorem isComponentInclusion_dualPartIncl (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((dualPartIncl C).app m).app K) where
  injective l := (dualPart C).curriedIncl_injective m K l
  mem_range := by
    rintro k s v ⟨⟨a, ha⟩, e : a = _⟩
    refine ⟨⟨s, fun w => ?_⟩, rfl⟩
    refine IsDualValue.congr ?_ ((mem_dualPart_zero_iff C (m, K) a).1 ha)
    rw [e]
    show SSet.π₀.mk (((C.obj m).obj K).map v.op s) = SSet.π₀.mk (((C.obj m).obj K).map w s)
    rw [show w = w.unop.op from rfl, SimplexCategory.eq_const_of_zero v,
      SimplexCategory.eq_const_of_zero w.unop]
    exact π₀_mk_vertex_eq s _ _

/-- A map into `C` all whose vertices are dual values lands in the part. -/
theorem mem_range_dualPartIncl_of_isDualValue {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {c : ((C.obj m).obj K) _⦋0⦌}
    (h : IsDualValue C (m, K) c) :
    c ∈ Set.range (((dualPartIncl C).app m).app K |>.app (op ⦋0⦌)) :=
  ⟨⟨c, (mem_dualPart_zero_iff C (m, K) c).2 h⟩, rfl⟩

/-- **Maps from lifts of small spaces with duals factor through the part.** -/
theorem exists_lift_dualPart {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hP : IsSymmetricMonoidalComplete P) (hd : HasDuals P) (f : liftGamma.{u} P ⟶ C) :
    ∃ g : liftGamma.{u} P ⟶ dualPartGamma C, g ≫ dualPartIncl C = f := by
  obtain ⟨g, hg⟩ := (dualPart C).exists_lift (Functor.uncurry.map f) fun d l x v =>
    ⟨P, f, hP, hd, _, congrArg SSet.π₀.mk
      (NatTrans.naturality_apply ((Functor.uncurry.map f).app d) v x)⟩
  refine ⟨(Functor.currying.unitIso.app _).hom ≫ Functor.curry.map g, ?_⟩
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  exact congrArg (fun t => t.app (m, K)) hg

/-- The levels of the part of a space with Kan levels are Kan complexes. -/
theorem kanComplex_dualPartGamma (hK : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((dualPartGamma C).obj m).obj K) :=
  have := hK m K
  (isComponentInclusion_dualPartIncl C m K).kanComplex

/-- The lift of an inclusion of path components is one. -/
theorem isComponentInclusion_uliftFunctor_map {A X : SSet.{0}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) :
    IsComponentInclusion (SSet.uliftFunctor.{u, 0}.map i) where
  injective l := by
    intro a b e
    exact ULift.ext _ _ (hi.injective l (congrArg ULift.down e))
  mem_range := by
    rintro k s v ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hi.mem_range s.down v ⟨a.down, congrArg ULift.down ha⟩
    exact ⟨ULift.up b, congrArg ULift.up hb⟩

end CobordismLurie.DualizablePart
