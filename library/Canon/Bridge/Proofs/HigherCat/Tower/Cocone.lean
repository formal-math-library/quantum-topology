import Canon.Bridge.Proofs.HigherCat.Tower.Fibrations
import Canon.Bridge.Proofs.HigherCat.Tower.Shift
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Coherent transformations out of the colimit of a sequence

For a tower of Kan fibrations the homotopy limit is the limit: a cone that is one up to a weak
equivalence induces a weak equivalence from the homotopy limit of the constant tower. In
particular coherent transformations out of a diagram weakly equivalent to the colimit of a
sequence of monomorphisms are the homotopy limit of the coherent transformations out of the
stages, also after repeating stages.

## Main results

* `Canon.mapSpace.isIso_coneMap`: maps out of the point into a diagram form its limit.
* `HigherCat.Bridge.isWeakEquivalence_postcomp_cone`
* `HigherCat.Bridge.isWeakEquivalence_postcomp_cocone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{u}}

/-- The map from the point of a cone to the maps out of the point into the diagram. -/
def coneMap (c : Cone Y) : c.pt ⟶ mapSpace (𝟙_ (J ⥤ SSet.{u})) Y where
  app l := ↾fun y ↦
    { app := fun j ↦ snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ c.π.app j
      naturality := fun i j a ↦ by
        change (𝟙_ (J ⥤ SSet.{u})).map a ▷ SSet.stdSimplex.obj l.unop ≫ snd _ _ ≫
            SSet.yonedaEquiv.symm y ≫ c.π.app j =
          (snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ c.π.app i) ≫ Y.map a
        rw [whiskerRight_snd_assoc, Category.assoc, Category.assoc, c.w] }
  naturality l l' f := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ NatTrans.ext (funext fun j ↦ ?_)
    change snd _ _ ≫ SSet.yonedaEquiv.symm (c.pt.map f y) ≫ c.π.app j =
      _ ◁ SSet.stdSimplex.map f.unop ≫ snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ c.π.app j
    rw [whiskerLeft_snd_assoc]
    exact congrArg (snd _ _ ≫ ·) ((congrArg (· ≫ c.π.app j)
      (SSet.yonedaEquiv_symm_naturality_left f.unop y).symm).trans (Category.assoc _ _ _))

/-- The map of cones is natural in maps of cones. -/
theorem comp_coneMap {c c' : Cone Y} (f : c.pt ⟶ c'.pt) (h : ∀ j, f ≫ c'.π.app j = c.π.app j) :
    f ≫ coneMap c' = coneMap c := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    NatTrans.ext (funext fun j ↦ ?_)
  change snd _ _ ≫ SSet.yonedaEquiv.symm (f.app l y) ≫ c'.π.app j =
    snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ c.π.app j
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, h]

/-- The map of cones is natural in maps of diagrams. -/
theorem coneMap_postcomp (c : Cone Y) {Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y') :
    coneMap c ≫ postcomp _ g = coneMap ((Cone.postcompose g).obj c) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    NatTrans.ext (funext fun j ↦ ?_)
  change (snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ c.π.app j) ≫ g.app j = _
  rw [Category.assoc, Category.assoc]
  rfl

/-- Maps out of the point into a diagram form its limit. -/
theorem isIso_coneMap {c : Cone Y} (hc : IsLimit c) : IsIso (coneMap c) := by
  suffices ∀ l, IsIso ((coneMap c).app l) from NatIso.isIso_of_isIso_app _
  intro l
  rw [isIso_iff_bijective]
  let e := SSet.stdSimplex.obj l.unop
  refine ⟨fun y y' h ↦ SSet.yonedaEquiv.symm.injective (hc.hom_ext fun j ↦ ?_), fun φ ↦ ?_⟩
  · refine (cancel_epi (λ_ e).hom).1 ?_
    exact congrArg (fun φ : 𝟙_ (J ⥤ SSet.{u}) ⋙ tensorRight e ⟶ Y ↦ φ.app j) h
  · let s : Cone Y :=
      { pt := e
        π :=
          { app := fun j ↦ (λ_ e).inv ≫ φ.app j
            naturality := fun i j a ↦ by
              change 𝟙 e ≫ (λ_ e).inv ≫ φ.app j = ((λ_ e).inv ≫ φ.app i) ≫ Y.map a
              rw [Category.id_comp, Category.assoc]
              refine congrArg ((λ_ e).inv ≫ ·) (Eq.trans ?_ (φ.naturality a))
              exact ((congrArg (· ≫ φ.app j) (id_whiskerRight _ _)).trans
                (Category.id_comp _)).symm } }
    refine ⟨SSet.yonedaEquiv (hc.lift s), NatTrans.ext (funext fun j ↦ ?_)⟩
    change snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (hc.lift s)) ≫ c.π.app j = φ.app j
    rw [Equiv.symm_apply_apply, hc.fac]
    exact (λ_ e).hom_inv_id_assoc (φ.app j)

end Canon.mapSpace

namespace HigherCat.Bridge

attribute [local instance] IsFiltered.isConnected IsCofiltered.isConnected

/-- A cone over a tower of Kan fibrations that is a limit cone up to a weak equivalence induces a
weak equivalence from the homotopy limit of the constant tower. -/
theorem isWeakEquivalence_postcomp_cone {Y : ℕᵒᵖ ⥤ SSet.{u}}
    (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op)) {c : Cone Y} (hc : IsLimit c)
    (s : Cone Y) [SSet.KanComplex s.pt] (hs : IsWeakEquivalence (hc.lift s)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) s.π) := by
  have hconst := isWeakEquivalence_postcomp_unit (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
    (Y := (Functor.const ℕᵒᵖ).obj s.pt) (fun _ ↦ ‹_›)
    (fun _ ↦ inferInstanceAs (Fibration (𝟙 s.pt)))
  have hlim := isWeakEquivalence_postcomp_unit (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) hY hp
  refine hconst.of_comp_left ?_
  have sq : (Canon.mapSpace.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (Canon.InjectiveReplacement.unit ((Functor.const ℕᵒᵖ).obj s.pt)) ≫
        (coherentNatIso _ _).inv) ≫ coherentNat.postcomp _ s.π =
      Canon.mapSpace.postcomp _ s.π ≫
        Canon.mapSpace.postcomp _ (Canon.InjectiveReplacement.unit Y) ≫
          (coherentNatIso _ _).inv := by
    rw [Category.assoc, postcomp_eq, Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc,
      ← Canon.mapSpace.postcomp_comp, ← Canon.mapSpace.postcomp_comp,
      Canon.InjectiveReplacement.unit_map]
  rw [sq]
  refine IsWeakEquivalence.comp ?_ hlim
  let cst : Cone ((Functor.const ℕᵒᵖ).obj s.pt) := constCone ℕᵒᵖ s.pt
  have := Canon.mapSpace.isIso_coneMap (isLimitConstCone ℕᵒᵖ s.pt)
  have := Canon.mapSpace.isIso_coneMap hc
  refine (isWeakEquivalence_of_isIso (Canon.mapSpace.coneMap cst)).of_comp_left ?_
  rw [Canon.mapSpace.coneMap_postcomp, ← Canon.mapSpace.comp_coneMap
    (c := (Cone.postcompose s.π).obj cst) (c' := c) (hc.lift s)
    fun j ↦ (hc.fac s j).trans (Category.id_comp (s.π.app j)).symm]
  exact hs.comp (isWeakEquivalence_of_isIso _)

variable {D : Type} [SmallCategory D]

/-- Coherent transformations out of a cocone, weakly equivalent to the colimit, under a sequence
of monomorphisms are the homotopy limit of those out of the stages repeated along a cofinal
monotone map. -/
theorem isWeakEquivalence_postcomp_cocone {E : ℕ ⥤ D ⥤ SSet.{u}}
    (hE : ∀ j : ℕ, Mono (E.map (homOfLE (Nat.le_succ j)))) (ψ : ℕ ⥤ ℕ)
    (hψ : ∀ j, ∃ n, j ≤ ψ.obj n) (hψ' : ∀ n, ψ.obj (n + 1) ≤ ψ.obj n + 1) (s : Cocone E)
    (hs : ∀ (c : Cocone E) (hc : IsColimit c) (d : D), IsWeakEquivalence ((hc.desc s).app d))
    {G : D ⥤ SSet.{u}} (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (Functor.whiskerLeft ψ.op ((coherentNatFunctor G).mapCone s.op).π)) := by
  have : ψ.Final := Functor.final_of_exists_of_isFiltered ψ
    (fun j ↦ (hψ j).imp fun n hn ↦ ⟨homOfLE hn⟩) fun {_ c} _ _ ↦ ⟨c, 𝟙 c, Subsingleton.elim _ _⟩
  let hc := colimit.isColimit E
  let hc' := (Functor.Final.isColimitWhiskerEquiv ψ (colimit.cocone E)).symm hc
  let T := (coherentNatFunctor G).mapCone ((colimit.cocone E).whisker ψ).op
  have hY : ∀ n, SSet.KanComplex ((ψ.op ⋙ E.op ⋙ coherentNatFunctor G).obj n) :=
    fun _ ↦ kanComplex_coherentNat _ hG
  have hp : ∀ n : ℕ, Fibration
      ((ψ.op ⋙ E.op ⋙ coherentNatFunctor G).map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    have : Mono (E.map (ψ.map (homOfLE (Nat.le_succ n)))) := by
      rcases Nat.lt_or_ge (ψ.obj n) (ψ.obj (n + 1)) with h | h
      · have e : ψ.obj (n + 1) = ψ.obj n + 1 := le_antisymm (hψ' n) h
        rw [show ψ.map (homOfLE (Nat.le_succ n)) =
          homOfLE (Nat.le_succ (ψ.obj n)) ≫ eqToHom e.symm from Subsingleton.elim _ _, E.map_comp]
        have := hE (ψ.obj n)
        infer_instance
      · have e : ψ.obj n = ψ.obj (n + 1) :=
          le_antisymm (leOfHom (ψ.map (homOfLE (Nat.le_succ n)))) h
        rw [show ψ.map (homOfLE (Nat.le_succ n)) = eqToHom e from Subsingleton.elim _ _]
        infer_instance
    exact fibration_precomp (E.map (ψ.map (homOfLE (Nat.le_succ n)))) hG
  have hlimit := isLimitMapConeCoherentNat hc' G
  have : SSet.KanComplex (((coherentNatFunctor G).mapCone s.op).whisker ψ.op).pt :=
    kanComplex_coherentNat s.pt hG
  refine isWeakEquivalence_postcomp_cone (c := T) hY hp hlimit
    (((coherentNatFunctor G).mapCone s.op).whisker ψ.op) ?_
  have e : hlimit.lift (((coherentNatFunctor G).mapCone s.op).whisker ψ.op) =
      coherentNat.precomp (hc.desc s) G := by
    refine (hlimit.uniq (((coherentNatFunctor G).mapCone s.op).whisker ψ.op) _ fun n ↦ ?_).symm
    exact (coherentNat.precomp_comp _ _ _).symm.trans
      (congrArg (coherentNat.precomp · G) (hc.fac s (ψ.obj n.unop)))
  rw [e]
  exact isWeakEquivalence_precomp (hs _ hc) hG

end HigherCat.Bridge
