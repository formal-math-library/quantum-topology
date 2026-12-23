/-
The open subsets of a surface as a diagram in the ∞-category of surfaces.
-/
import Canon.FactorizationHomology.SurfacePreimage
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Mathlib.Order.WithBot

/-!
# The open subsets of a surface as a diagram of surfaces

The open subsets of a surface `M`, ordered by inclusion and followed by `M` itself, form a
diagram in the underlying ∞-category of surfaces: an open subset is the surface that it is, and
the inclusions are the strict embeddings.  Colimits over ordered sets of open subsets are read
along this diagram.

## Main definitions

* `FactorizationHomology.Surface.OpensOver M`: the open subsets of `M` followed by `M`.
* `FactorizationHomology.Mfld2Op.opensMap M`: the diagram.

## Main results

* `FactorizationHomology.Mfld2Op.opensMap_top`: its value at `M`.
-/

universe u

open CategoryTheory TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool} (M : Surface.{u} s)

/-- The open subsets of `M` followed by one further greatest element, which stands for `M`. -/
abbrev OpensOver : Type (u + 1) :=
  WithTop (ULift.{u + 1} (Opens M))

/-- The surface that an element of `OpensOver M` is. -/
def opensSurface : M.OpensOver → Surface.{u} s
  | some U => M.restrict U.down
  | none => M

/-- The strict embedding between the surfaces of two comparable elements. -/
def opensHom : {a b : M.OpensOver} → a ≤ b → (M.opensSurface a ⟶ M.opensSurface b)
  | some U, some V, h =>
    M.homOfLE (show U ≤ V from WithTop.coe_le_coe.1 h)
  | some U, none, _ => M.ofRestrict U.down
  | none, none, _ => 𝟙 M
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

theorem opensHom_refl : ∀ a : M.OpensOver, M.opensHom (le_refl a) = 𝟙 (M.opensSurface a)
  | some U => M.homOfLE_refl U.down
  | none => rfl

theorem opensHom_comp : ∀ {a b c : M.OpensOver} (h : a ≤ b) (h' : b ≤ c),
    M.opensHom h ≫ M.opensHom h' = M.opensHom (h.trans h')
  | some _, some _, some _, _, _ => M.homOfLE_comp _ _
  | some _, some _, none, _, _ => M.homOfLE_ofRestrict _
  | some _, none, none, _, _ => Category.comp_id _
  | none, none, none, _, _ => Category.comp_id _
  | none, some _, _, h, _ => absurd h (WithTop.not_top_le_coe _)
  | _, none, some _, _, h' => absurd h' (WithTop.not_top_le_coe _)

/-- The strict embeddings between one-member families. -/
def opensFunctor : M.OpensOver ⥤
    OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) where
  obj a := OperadicNerve.Fam.singleObj _ _ (M.opensSurface a)
  map f := ⟨fun _ ↦ Sum.inr ⟨0, M.opensHom (leOfHom f)⟩,
    fun _ _ g hg ↦ by
      obtain ⟨rfl, hg'⟩ := Sigma.mk.inj (Sum.inr.inj hg)
      obtain rfl := eq_of_heq hg'
      exact (Surface.Hom.isEmbedding _).1,
    fun i i' _ _ _ hii' _ _ ↦ absurd (Subsingleton.elim i i') hii'⟩
  map_id a := Subtype.ext (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact congrArg (fun g : M.opensSurface a ⟶ M.opensSurface a ↦
      (Sum.inr ⟨(0 : Fin 1), g⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (_ ⟶ _))))
      (M.opensHom_refl a))
  map_comp {a _ c} f g := Subtype.ext (funext fun _ ↦
    congrArg (fun g : M.opensSurface a ⟶ M.opensSurface c ↦
      (Sum.inr ⟨(0 : Fin 1), g⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (_ ⟶ _))))
      (M.opensHom_comp (leOfHom f) (leOfHom g)).symm)

theorem opensFunctor_comp_indexFunctor {a b : M.OpensOver} (f : a ⟶ b) :
    (OperadicNerve.Fam.indexFunctor (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)).map
      (M.opensFunctor.map f) = 𝟙 (FinPtd.of.{u + 1} 1) :=
  funext fun _ ↦ congrArg some (Subsingleton.elim (α := Fin 1) _ _)

end Surface

namespace Mfld2Op

open Simplicial

variable {s : Bool} (M : Surface.{u} s)

/-- A chain of open subsets of `M`, as a chain of families of surfaces. -/
def opensChains : nerve M.OpensOver ⟶
    nerve (OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) where
  app _ := ↾fun c ↦ c ⋙ M.opensFunctor
  naturality _ _ _ := rfl

theorem opensChains_comp_proj :
    (opensChains M ≫ Mfld2Op.ofNerve s) ≫ (Mfld2Op.{u} s).2 =
      SSet.const (InfinityCat.NFin.pt 1) := by
  ext d c
  refine (Mfld2Op.proj_ofNerve s d _).trans ?_
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq
    ((M.opensFunctor_comp_indexFunctor
      ((show ComposableArrows M.OpensOver d.unop.len from c).map f)).trans rfl)

/-- The diagram of the open subsets of `M`, followed by `M`, in the underlying ∞-category of
surfaces. -/
def opensMap : nerve M.OpensOver ⟶ (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (opensChains M ≫ Mfld2Op.ofNerve s)
    (range_le_fibre _ _ _ (opensChains_comp_proj M))

theorem opensMap_ι :
    opensMap M ≫ (underlying (Mfld2Op.{u} s).2).ι = opensChains M ≫ Mfld2Op.ofNerve s :=
  SSet.Subcomplex.lift_ι _ _

/-- The diagram sends an element to the object that its surface is. -/
theorem opensMap_app (a : M.OpensOver) :
    (opensMap M).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ a) = Mfld2Op.vertex (M.opensSurface a) :=
  Subtype.ext (congrArg ((Mfld2Op.ofNerve s).app _)
    (ComposableArrows.ext₀ (show OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) (M.opensSurface a) = _ from rfl)))

theorem opensMap_top :
    (opensMap M).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (⊤ : M.OpensOver)) = Mfld2Op.vertex M :=
  opensMap_app M none

end Mfld2Op

end FactorizationHomology

end
