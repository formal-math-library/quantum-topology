import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismGeneral.Values.Proofs.Targets.FixFirst
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Extruding diagrams along a first direction

A diagram `W` in `n` directions is extruded along a simplex `q` to one in `n + 1` directions, the
product of the maps of the first index into `q` with `W` on the others. Extrusion is left adjoint
to fixing the first index at `q`, so maps out of an extrusion are maps into the fixed diagram.

## Main definitions

* `CobordismGeneral.Values.fixIndex q`, `tailIndex`, `extrude q`.
* `CobordismGeneral.Values.extrudeAdjunction q`.

## Main results

* `CobordismGeneral.Values.isInjectivelyFibrant_fixIndex`: fixing keeps injective fibrancy.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- An index with the simplex `q` put in front. -/
abbrev fixIndex (q : SimplexCategory) (n : ℕ) : Local.Index n ⥤ Local.Index (n + 1) :=
  (𝟭 SegalGamma).prod (consIndex q n).op

/-- The functor forgetting the first entry of a multi-index. -/
abbrev tailFunctor (n : ℕ) : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  CategoryTheory.Pi.comap (fun _ : Fin (n + 1) ↦ SimplexCategory) Fin.succ

/-- An index without its first entry. -/
abbrev tailIndex (n : ℕ) : Local.Index (n + 1) ⥤ Local.Index n :=
  (𝟭 SegalGamma).prod (tailFunctor n).op

/-- The maps of the first index to `q`, as a diagram. -/
abbrev headHom (q : SimplexCategory) (n : ℕ) : Local.Diagram (n + 1) :=
  CategoryTheory.Prod.snd _ _ ⋙ (Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) 0).op ⋙
    yoneda.obj q ⋙ discrete

/-- The extrusion of a diagram along `q`: a simplex at an index is a map of its first entry to
`q` with a simplex at the other entries. -/
noncomputable abbrev extrude (q : SimplexCategory) (n : ℕ) :
    Local.Diagram n ⥤ Local.Diagram (n + 1) :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (tailIndex n) ⋙ tensorLeft (headHom q n)

/-- The map to an index from its tail with `q` in front, given by a map of its first entry to
`q`. -/
def frontHom {q : SimplexCategory} (d : Local.Index (n + 1)) (f : d.2.unop 0 ⟶ q) :
    (fixIndex q n).obj ((tailIndex n).obj d) ⟶ d :=
  (𝟙 d.1, Quiver.Hom.op (Fin.cases f fun j ↦ 𝟙 (d.2.unop j.succ) :
    d.2.unop ⟶ (consIndex q n).obj ((tailFunctor n).obj d.2.unop)))

/-- The maps from tails commute with maps of indices. -/
theorem frontHom_naturality {q : SimplexCategory} {d d' : Local.Index (n + 1)} (a : d ⟶ d')
    (f : d.2.unop 0 ⟶ q) :
    (fixIndex q n).map ((tailIndex n).map a) ≫ frontHom d' (a.2.unop 0 ≫ f) =
      frontHom d f ≫ a := by
  refine Prod.ext ((Category.comp_id a.1).trans (Category.id_comp a.1).symm)
    (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
  induction j using Fin.cases with
  | zero =>
    change (a.2.unop 0 ≫ f) ≫ 𝟙 q = a.2.unop 0 ≫ f
    exact Category.comp_id _
  | succ j =>
    change 𝟙 (d'.2.unop j.succ) ≫ a.2.unop j.succ = a.2.unop j.succ ≫ 𝟙 (d.2.unop j.succ)
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The map from the tail of an index beginning with `q` is the identity. -/
theorem frontHom_self (q : SimplexCategory) (x : Local.Index n) :
    frontHom ((fixIndex q n).obj x) (𝟙 q) = 𝟙 ((fixIndex q n).obj x) :=
  Prod.ext rfl (Quiver.Hom.unop_inj (funext fun j ↦ by induction j using Fin.cases <;> rfl))

/-- Off the first entry the maps from tails are identities. -/
theorem tailIndex_map_frontHom {q : SimplexCategory} (d : Local.Index (n + 1))
    (f : d.2.unop 0 ⟶ q) : (tailIndex n).map (frontHom d f) = 𝟙 ((tailIndex n).obj d) :=
  rfl

/-- Extrusion is left adjoint to fixing the first index. -/
noncomputable def extrudeAdjunction (q : SimplexCategory) (n : ℕ) :
    extrude q n ⊣ (Functor.whiskeringLeft _ _ SSet.{0}).obj (fixIndex q n) where
  unit :=
    { app := fun W ↦
        { app := fun x ↦
            ({ app := fun l ↦ ↾fun w : (W.obj x).obj l ↦
                  (show ((headHom q n).obj ((fixIndex q n).obj x)).obj l ×
                    (W.obj x).obj l from (𝟙 q, w))
               naturality := fun _ _ _ ↦ rfl } :
              W.obj x ⟶ ((extrude q n).obj W).obj ((fixIndex q n).obj x))
          naturality := fun x y f ↦ by
            ext l w
            refine Prod.ext ?_ rfl
            change (𝟙 q : q ⟶ q) = 𝟙 q ≫ 𝟙 q
            exact (Category.comp_id (𝟙 q)).symm }
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun A ↦
        { app := fun d ↦
            { app := fun l ↦ ↾fun z ↦ (A.map (frontHom d z.1)).app l z.2
              naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
                NatTrans.naturality_apply (A.map (frontHom d z.1)) g z.2 }
          naturality := fun d d' a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            change (A.map (frontHom d' (a.2.unop 0 ≫ z.1))).app l
                ((A.map ((fixIndex q n).map ((tailIndex n).map a))).app l z.2) =
              (A.map a).app l ((A.map (frontHom d z.1)).app l z.2)
            rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp]
            exact congrArg (fun t ↦ (A.map t).app l z.2) (frontHom_naturality a z.1) }
      naturality := fun A B φ ↦ by
        ext d l z
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality (frontHom d z.1)) l) z.2).symm }
  left_triangle_components W := by
    ext d l z
    refine Prod.ext ?_ ?_
    · exact Category.comp_id z.1
    · change (W.map ((tailIndex n).map (frontHom d z.1))).app l z.2 = z.2
      exact (congrArg (fun t ↦ (W.map t).app l z.2) (tailIndex_map_frontHom d z.1)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id _) l) z.2)
  right_triangle_components A := by
    ext x l w
    change (A.map (frontHom ((fixIndex q n).obj x) (𝟙 q))).app l w = w
    exact (congrArg (fun t ↦ (A.map t).app l w) (frontHom_self q x)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) w)

instance (q : SimplexCategory) {W W' : Local.Diagram n} (i : W ⟶ W') [Mono i] :
    Mono ((extrude q n).map i) := by
  have : ∀ d, Mono (((extrude q n).map i).app d) := fun d ↦ by
    have : ∀ l, Mono ((((extrude q n).map i).app d).app l) := fun l ↦
      (mono_iff_injective _).2 fun z z' e ↦ Prod.ext (congrArg Prod.fst e :)
        ((mono_iff_injective _).1 (inferInstanceAs (Mono ((i.app ((tailIndex n).obj d)).app l)))
          (congrArg Prod.snd e :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Extrusion keeps levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_extrude (q : SimplexCategory) {W W' : Local.Diagram n}
    {i : W ⟶ W'} (h : Canon.IsLevelwiseWeakEquivalence i) :
    Canon.IsLevelwiseWeakEquivalence ((extrude q n).map i) := fun d ↦
  (h ((tailIndex n).obj d)).whiskerLeft ((headHom q n).obj d)

/-- Fixing the first index keeps injective fibrancy. -/
theorem isInjectivelyFibrant_fixIndex {A : Local.Diagram (n + 1)}
    (hA : Canon.IsInjectivelyFibrant A) (q : SimplexCategory) :
    Canon.IsInjectivelyFibrant (fixIndex q n ⋙ A) := fun P Q i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hA ((extrude q n).map i) inferInstance
    (isLevelwiseWeakEquivalence_extrude q hw) (((extrudeAdjunction q n).homEquiv P A).symm u)
  exact ⟨(extrudeAdjunction q n).homEquiv Q A v,
    ((extrudeAdjunction q n).homEquiv P A).symm.injective
      (((extrudeAdjunction q n).homEquiv_naturality_left_symm _ _).trans
        ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

end CobordismGeneral.Values
