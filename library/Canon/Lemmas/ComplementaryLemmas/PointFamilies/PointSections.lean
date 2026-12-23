import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PointFamily
import Canon.Lemmas.InfinityCat.BilinearDomain.PointTarget
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.RelativeNerveSections

/-!
# Sections of the families indexed by the maps to an object

A map `K ⟶ pointFamily D p` over a map from `K` to the nerve of `C` is a map to `D` from the
simplices of `K` with a map from their last object to `p`.  So coCartesian sections extend as soon
as functors to `D` that invert all edges do.

## Main results

* `ComplementaryLemmas.PointFamilies.pointFamily.extends_of_pointed`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Monadicity MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat.RelativeNerve (overObj)

noncomputable section

namespace ComplementaryLemmas.PointFamilies.pointFamily

variable {C : Type (u + 1)} [Category.{u} C] {D : SSet.{u + 1}} {p : C} {K : SSet.{u + 1}}
  {b : K ⟶ nerve (AsSmall.{u + 1} C)}

/-- The functor that a section gives. -/
def values (φ : Family b (pointPowers D p)) : overObj b (AsSmall.up.obj p) ⟶ D where
  app _ := ↾fun a => φ.val _ a.simplex (AsSmall.down.map a.hom)
  naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun a =>
    congrFun (φ.compat ψ.unop a.simplex) (AsSmall.down.map a.hom)

/-- The section that a functor gives. -/
def ofValues (g : overObj b (AsSmall.up.obj p) ⟶ D) : Family b (pointPowers D p) where
  val _ a x := g.app _ ⟨a, AsSmall.up.map x⟩
  compat ψ a := funext fun x => NatTrans.naturality_apply g ψ.op ⟨a, AsSmall.up.map x⟩

variable (b p) in
/-- The simplex of a simplex with a map from its last object. -/
def forget : overObj b (AsSmall.up.obj p) ⟶ K where
  app _ := ↾fun a => a.simplex

variable [Quasicategory D] {v : K ⟶ nerve C} {P : K.Subcomplex}

/-- **Sections extend as soon as functors do** that invert all edges. -/
theorem extends_of_pointed (h : MarkedPair.Extends (toPoint D) (toPoint _)
      (P.preimage (forget p (v ≫ nerveToAsSmall C))) ⊤) :
    MarkedPair.Extends (proj D p) v P ⊤ := by
  refine ⟨le_top, fun T T' f hf => ?_⟩
  have hF (c : AsSmall.{u + 1} C) : Quasicategory ((pointPowers D p).obj c) :=
    inferInstanceAs (Quasicategory (power D _))
  let b₀ := v ≫ nerveToAsSmall C
  have hb : f ≫ Export.relativeNerve.proj (pointPowers D p) =
      (MarkedPair.rim P ⊤ T').ι ≫ fst K T ≫ b₀ :=
    congrArg (· ≫ nerveToAsSmall C) hf.comp
  let φ := Family.ofHom f hb
  let g : (MarkedPair.rim (P.preimage (forget p b₀)) ⊤ T' : SSet.{u + 1}) ⟶ D :=
    { app _ := ↾fun a => φ.val _ ⟨(a.1.1.simplex, a.1.2), a.2⟩ (AsSmall.down.map a.1.1.hom)
      naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun a =>
        congrFun (φ.compat ψ.unop ⟨(a.1.1.simplex, a.1.2), a.2⟩) (AsSmall.down.map a.1.1.hom) }
  obtain ⟨G, hG, hGg⟩ := h.2 T T' g ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun e he => by
    have h₁ : IsCoCartesianEdge (proj D p ≫ nerveToAsSmall C)
        (f.app _ ⟨(e.1.1.simplex, e.1.2), e.2⟩) :=
      isCoCartesianEdge_comp_iso _ (hf.edge ⟨(e.1.1.simplex, e.1.2), e.2⟩ he)
    have h₂ := isInvertibleEdge_lastValue hF h₁ (congrArg
      (fun c : ComposableArrows (AsSmall.{u + 1} C) 1 => c.obj (Fin.last 1))
        (simplexAt_chain f hb ⟨(e.1.1.simplex, e.1.2), e.2⟩))
    exact (isCoCartesianEdge_toPoint_iff _).2
      (CoreKan.isInvertibleEdge_of_invStruct
        (power.isInvertibleEdge_iff.1 h₂ (AsSmall.down.map e.1.1.hom)).some)⟩
  let b₁ := (MarkedPair.over T (⊤ : K.Subcomplex)).ι ≫ fst K T ≫ b₀
  let G' : overObj b₁ (AsSmall.up.obj p) ⟶ D :=
    { app _ := ↾fun a => G.app _ ⟨(⟨a.simplex.1.1, a.hom⟩, a.simplex.1.2), trivial⟩
      naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun a =>
        NatTrans.naturality_apply G ψ ⟨(⟨a.simplex.1.1, a.hom⟩, a.simplex.1.2), trivial⟩ }
  have hG' (k) (a : (MarkedPair.over T (⊤ : K.Subcomplex) : SSet.{u + 1}).obj (op k)) :
      (Family.ofHom (ofValues G').toHom (Family.toHom_proj _)).val k a = (ofValues G').val k a :=
    congrArg (fun φ : Family b₁ _ => φ.val k a) (Family.ofHom_toHom _)
  refine ⟨(ofValues G').toHom, ⟨rfl, fun e he => ?_⟩, fun Δ x hx => ?_⟩
  · refine isCoCartesianEdge_comp_iso (nerveOfAsSmall C) (isCoCartesianEdge_proj hF _ ?_)
    refine power.isInvertibleEdge_iff.2 fun x => ?_
    refine (congrArg (fun a => D.IsInvertibleEdge (a x)) (hG' ⦋1⦌ e)).mpr ?_
    exact ((isCoCartesianEdge_toPoint_iff _).1
      (hG.edge ⟨(⟨e.1.1, AsSmall.up.map x⟩, e.1.2), trivial⟩ he)).nonempty_invStruct
  · let r : (MarkedPair.rim P ⊤ T' : SSet.{u + 1}) ⟶ MarkedPair.over T (⊤ : K.Subcomplex) :=
      Subcomplex.homOfLE inf_le_left
    have key : r ≫ (ofValues G').toHom = f := hom_ext rfl hb fun k a =>
      (hG' k (r.app _ a)).trans (funext fun x => hGg _ (⟨a.1.1, AsSmall.up.map x⟩, a.1.2) a.2)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app key Δ) ⟨x, hx⟩

end ComplementaryLemmas.PointFamilies.pointFamily
