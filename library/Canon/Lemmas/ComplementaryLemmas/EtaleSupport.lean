import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Stalks of étale sheaves outside a closed subscheme

The stalk of `i_* G` at a geometric point that does not lie on the closed subscheme `i : Z ⟶ X` is
zero, and the germ of the section `1` of a constant sheaf is nonzero at every geometric point.

## Main results

* `ComplementaryLemmas.EtaleSupport.eq_zero_of_notMem_range`: the stalk of `i_* G` outside `Z`.
* `ComplementaryLemmas.EtaleSupport.germ_constantSection_eq_zero_iff`: germs of constant sections.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.EtaleSupport

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The empty family covers an étale scheme over `X` without points. -/
theorem bot_mem_smallEtaleTopology (Y : X.Etale) [IsEmpty Y.left] :
    ⊥ ∈ X.smallEtaleTopology Y := by
  have := (ofArrows_mem_smallEtaleTopology_iff (X := X) (W := Y) (ι := PEmpty.{1})
    (Z := fun a => a.elim) (fun a => a.elim)).2 (Set.eq_univ_of_forall fun x => isEmptyElim x)
  refine X.smallEtaleTopology.superset_covering ?_ this
  rintro Z f ⟨W, g, h, ⟨a⟩, -⟩
  exact a.elim

/-- A sheaf has only the section `0` over an étale scheme without points. -/
theorem section_eq_zero_of_isEmpty {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (Y : X.Etale)
    [IsEmpty Y.left] (t : G.obj.obj (op Y)) : t = 0 := by
  have h := Sheaf.isTerminalOfBotCover G Y (bot_mem_smallEtaleTopology Y)
  have e : 𝟙 (G.obj.obj (op Y)) = 0 := h.hom_ext _ _
  exact congrArg (fun k : G.obj.obj (op Y) ⟶ G.obj.obj (op Y) => k.hom t) e

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The stalk of the presheaf `i_* G` at a geometric point outside the closed subscheme `Z` is
zero. -/
theorem germ_eq_zero_of_notMem_range {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) (hs : s default ∉ Set.range i)
    (g : ((pointSmallEtale s).presheafFiber (A := AddCommGrpCat.{u})).obj
      ((i.etaleDirectImage AddCommGrpCat.{u}).obj G.obj)) : g = 0 := by
  obtain ⟨U, u, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective g
  let UL : Scheme.{u} := U.left
  let q : UL ⟶ X := U.hom
  let v : Spec (.of Ω) ⟶ UL := u.left
  have hv : v ≫ q = s := Over.w u
  let W : UL.Opens := ⟨q ⁻¹' (Set.range i)ᶜ,
    (i.isClosedEmbedding.isClosed_range.isOpen_compl).preimage q.continuous⟩
  have hu : Set.range v ⊆ Set.range W.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Opens.range_ι]
    change q (v a) ∉ Set.range i
    rwa [show q (v a) = s a by rw [← hv, Hom.comp_apply], Subsingleton.elim a default]
  have : Etale q := U.prop
  let Y : X.Etale := Etale.mk (W.ι ≫ q)
  let f : Y ⟶ U := MorphismProperty.Over.homMk W.ι rfl
  let y : (pointSmallEtale s).fiber.obj Y := Over.homMk (IsOpenImmersion.lift W.ι v hu) (by
    change _ ≫ W.ι ≫ q = s
    rw [IsOpenImmersion.lift_fac_assoc]; exact hv)
  have hy : (pointSmallEtale s).fiber.map f y = u :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι v hu)
  rw [← hy, ← GrothendieckTopology.Point.toPresheafFiber_w_apply]
  have : IsEmpty (i.etaleBaseChange.obj Y).left := ⟨fun z => by
    let z' : ↑(pullback (W.ι ≫ q) i) := z
    have h : q (W.ι (pullback.fst (W.ι ≫ q) i z')) = i (pullback.snd (W.ι ≫ q) i z') :=
      congrArg (fun k : pullback (W.ι ≫ q) i ⟶ X => k z')
        (pullback.condition (f := W.ι ≫ q) (g := i))
    exact (pullback.fst (W.ι ≫ q) i z').2 ⟨_, h.symm⟩⟩
  have e := section_eq_zero_of_isEmpty (G := G) (i.etaleBaseChange.obj Y)
    ((((i.etaleDirectImage AddCommGrpCat.{u}).obj G.obj).map f.op) t)
  exact (congrArg _ e).trans (map_zero _)

/-- The stalk of the sheaf `i_* G` at a geometric point outside the closed subscheme `Z` is zero. -/
theorem eq_zero_of_notMem_range {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) (hs : s default ∉ Set.range i)
    (g : ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((sheafToPresheaf _ _ ⋙ i.etaleDirectImage AddCommGrpCat.{u} ⋙ presheafToSheaf _ _).obj G)) :
    g = 0 := by
  obtain ⟨g', rfl⟩ := (pointSmallEtale s).toPresheafFiber_map_surjective (A := AddCommGrpCat.{u})
    (toSheafify X.smallEtaleTopology ((i.etaleDirectImage AddCommGrpCat.{u}).obj G.obj)) g
  rw [germ_eq_zero_of_notMem_range s i G hs g']
  exact map_zero _

variable (A : AddCommGrpCat.{u})

/-- The constant section of the constant sheaf of `A` over `U` with value `a`. -/
def constantSection (U : X.Etale) :
    A →+ ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).obj.obj (op U) :=
  ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app (op U)).hom

/-- The germ of a constant section is zero exactly when its value is. -/
theorem germ_constantSection_eq_zero_iff (U : X.Etale) (x : (pointSmallEtale s).fiber.obj U)
    (a : A) : (pointSmallEtale s).toPresheafFiber U x
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).obj
        (constantSection A U a) = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero]⟩
  have h₁ := (pointSmallEtale s).toPresheafFiber_naturality_apply
    (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)) U x a
  have h₂ := (pointSmallEtale s).toPresheafFiber_map_injective (A := AddCommGrpCat.{u})
    (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A))
    ((h₁.trans h).trans (map_zero _).symm)
  obtain ⟨Y, f, y, -, h₃⟩ := ((pointSmallEtale s).toPresheafFiber_eq_iff'
    (P := (Functor.const X.Etaleᵒᵖ).obj A) U x a 0).1
    (h₂.trans (map_zero ((pointSmallEtale s).toPresheafFiber U x
      ((Functor.const X.Etaleᵒᵖ).obj A)).hom).symm)
  exact h₃

end ComplementaryLemmas.EtaleSupport
