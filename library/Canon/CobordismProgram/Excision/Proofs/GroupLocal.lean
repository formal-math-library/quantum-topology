import Canon.CobordismProgram.Excision.Proofs.LocalEquivalence
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.Strictification

/-!
# Maps that grouplike targets see as equivalences

A target is grouplike when all its objects are invertible. A map is group-local when coherent
transformations into every grouplike target see it as an equivalence. Local maps are group-local.
In dimension zero a group-local map between diagrams whose Kan replacements are grouplike targets
is a levelwise weak equivalence.

## Main definitions

* `CobordismProgram.Excision.IsGrouplikeTarget`, `IsGroupLocal`
* `CobordismProgram.Excision.kanModel A`: the levelwise Kan replacement of a diagram.
* `CobordismProgram.Excision.IsGrouplikeSpecial A`: its Kan replacement is a grouplike target.

## Main results

* `CobordismProgram.Excision.IsGroupLocal.pushout_map`
* `CobordismProgram.Excision.IsGrouplikeSpecial.isWeakEquivalence_app`, `isTarget_kanModel`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram.Excision

variable {N : ℕ} {X Y W X' Y' : Local.Diagram N}

/-- A target all whose objects are invertible. -/
structure IsGrouplikeTarget (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) : Prop where
  /-- It is a target of locality. -/
  target : Local.IsTarget C
  /-- Its objects have inverses for the product. -/
  invertible : ∀ x, IsInvertibleObj C x

/-- Precomposition with the map is a weak equivalence of the spaces of coherent transformations
into every grouplike target. -/
def IsGroupLocal (α : X ⟶ Y) : Prop :=
  ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N, IsGrouplikeTarget C →
    HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj C))

/-- Local maps are group-local. -/
theorem isGroupLocal_of_isLocal {α : X ⟶ Y} (h : Local.IsLocal α) : IsGroupLocal α :=
  fun C hC => h C hC.target

/-- Composites of group-local maps are group-local. -/
theorem IsGroupLocal.comp {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsGroupLocal α) (hβ : IsGroupLocal β) :
    IsGroupLocal (α ≫ β) := fun C hC => by
  rw [coherentNat.precomp_comp]
  exact (hβ C hC).comp (hα C hC)

/-- Group-local maps cancel on the left of a composite. -/
theorem IsGroupLocal.of_comp_left {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsGroupLocal α)
    (h : IsGroupLocal (α ≫ β)) : IsGroupLocal β := fun C hC => by
  have h' := h C hC
  rw [coherentNat.precomp_comp] at h'
  exact IsWeakEquivalence.of_comp_right (hα C hC) h'

/-- In a commutative square with group-local sides the fourth map is group-local when the
opposite one is. -/
theorem IsGroupLocal.of_square {a : X ⟶ Y} {b : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    (w : a ≫ v = u ≫ b) (hu : IsGroupLocal u) (hv : IsGroupLocal v) (ha : IsGroupLocal a) :
    IsGroupLocal b :=
  hu.of_comp_left (w ▸ ha.comp hv)

/-- Group-locality read on mapping spaces into the cobar constructions. -/
theorem isGroupLocal_iff {α : X ⟶ Y} :
    IsGroupLocal α ↔ ∀ C, IsGrouplikeTarget C →
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (Local.model C)) := by
  refine forall₂_congr fun C _ => ?_
  rw [← HigherCat.Bridge.isWeakEquivalence_iff, HigherCat.Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]

open Limits in
/-- A map of pushouts along monomorphisms which is group-local at three corners is group-local at
the fourth: mapping spaces into a fibrant diagram turn the squares into homotopy pullbacks. -/
theorem IsGroupLocal.pushout_map {Q R S P Q' R' S' P' : Local.Diagram N} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} {a' : P' ⟶ Q'} {b' : P' ⟶ R'} {c' : Q' ⟶ S'} {d' : R' ⟶ S'}
    (sq : IsPushout a b c d) (sq' : IsPushout a' b' c' d') [Mono b] [Mono b']
    {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'} {s : S ⟶ S'} (wa : a ≫ q = p ≫ a')
    (wb : b ≫ r = p ≫ b') (wc : c ≫ s = q ≫ c') (wd : d ≫ s = r ≫ d') (hp : IsGroupLocal p)
    (hq : IsGroupLocal q) (hr : IsGroupLocal r) : IsGroupLocal s :=
  isGroupLocal_iff.2 fun C hC => by
  let Z := Local.model C
  have := Local.fibration_precomp_model b hC.target
  have := Local.fibration_precomp_model b' hC.target
  have := Local.kanComplex_mapSpace_model hC.target P
  have := Local.kanComplex_mapSpace_model hC.target P'
  have := Local.kanComplex_mapSpace_model hC.target Q
  have := Local.kanComplex_mapSpace_model hC.target Q'
  have h₁ := (Canon.mapSpace.isPullback_precomp sq Z).flip
  have h₂ := (Canon.mapSpace.isPullback_precomp sq' Z).flip
  have w₁ : Canon.mapSpace.precomp b' Z ≫ Canon.mapSpace.precomp p Z =
      Canon.mapSpace.precomp r Z ≫ Canon.mapSpace.precomp b Z := by
    simp only [← Canon.mapSpace.precomp_comp, wb]
  have w₂ : Canon.mapSpace.precomp a' Z ≫ Canon.mapSpace.precomp p Z =
      Canon.mapSpace.precomp q Z ≫ Canon.mapSpace.precomp a Z := by
    simp only [← Canon.mapSpace.precomp_comp, wa]
  have hm := Canon.IsWeakEquivalence.pullback_map w₁ w₂ (isGroupLocal_iff.1 hr C hC)
    (isGroupLocal_iff.1 hq C hC) (isGroupLocal_iff.1 hp C hC)
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (g := h₁.isoPullback.hom) (Canon.IsWeakEquivalence.of_isIso _)).1 ?_
  have e : Canon.mapSpace.precomp s Z ≫ h₁.isoPullback.hom = h₂.isoPullback.hom ≫
      pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    apply pullback.hom_ext <;>
      simp only [pullback.map, Category.assoc, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_snd, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        ← Canon.mapSpace.precomp_comp, wc, wd]
  exact e ▸ (Canon.IsWeakEquivalence.of_isIso h₂.isoPullback.hom).comp hm

/-- The levelwise Kan replacement of a diagram. -/
noncomputable abbrev kanModel (A : Local.Diagram N) : SegalGamma ⥤ NUpleSimplicialSpace.{0} N :=
  Functor.curry.obj (A ⋙ kanReplacement)

/-- A diagram maps to its Kan replacement. -/
noncomputable def toKanModel (A : Local.Diagram N) : A ⟶ Functor.uncurry.obj (kanModel A) where
  app d := kanReplacementUnit.app (A.obj d)
  naturality d d' f := by
    simp only [Functor.uncurry_obj_map, Functor.curry_obj_map_app, Functor.curry_obj_obj_map,
      Functor.comp_map, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    exact kanReplacementUnit.naturality (A.map f)

/-- A diagram whose Kan replacement is a grouplike target. -/
def IsGrouplikeSpecial (A : Local.Diagram N) : Prop := IsGrouplikeTarget (kanModel A)

variable {A B : Local.Diagram N}

/-- The map to the Kan replacement is local. -/
theorem isLocal_toKanModel (A : Local.Diagram N) : Local.IsLocal (toKanModel A) :=
  Local.isLocal_of_levelwise fun d => isWeakEquivalence_kanReplacementUnit_app (A.obj d)

/-- **The principle.** A group-local map between grouplike special diagrams is a levelwise weak
equivalence. -/
theorem IsGrouplikeSpecial.isWeakEquivalence_app (hA : IsGrouplikeSpecial A)
    (hB : IsGrouplikeSpecial B) {α : A ⟶ B} (h : IsGroupLocal α) (d : Local.Index N) :
    HigherCat.IsWeakEquivalence (α.app d) := by
  let β : Functor.uncurry.obj (kanModel A) ⟶ Functor.uncurry.obj (kanModel B) :=
    Functor.uncurry.map (Functor.curry.map (Functor.whiskerRight α kanReplacement))
  have w : α ≫ toKanModel B = toKanModel A ≫ β := by
    ext1
    ext1 d
    exact kanReplacementUnit.naturality (α.app d)
  have hβ : IsGroupLocal β := IsGroupLocal.of_square w
    (isGroupLocal_of_isLocal (isLocal_toKanModel A))
    (isGroupLocal_of_isLocal (isLocal_toKanModel B)) h
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_kanReplacementUnit_app (B.obj d)) ?_
  show HigherCat.IsWeakEquivalence ((α ≫ toKanModel B).app d)
  rw [w, NatTrans.comp_app]
  exact (isWeakEquivalence_kanReplacementUnit_app (A.obj d)).comp
    (isWeakEquivalence_app_of_precomp hA.target hB.target (hβ _ hA) (hβ _ hB) d)

/-- A diagram on `Γ` whose Segal maps are weak equivalences has a target as Kan replacement. -/
theorem isTarget_kanModel {A : Local.Diagram 0}
    (h : ∀ (m : ℕ) (k : Fin 0 → SimplexCategory), HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => A.map
        ((SegalGamma.segalMorphism m β, 𝟙 (op k)) : Local.Index.mk m k ⟶ Local.Index.mk 1 k))) :
    Local.IsTarget (kanModel A) where
  kan _ := kanComplex_kanReplacement_obj _
  segal _ i := i.elim0
  special m k := by
    obtain ⟨k⟩ := k
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_kanReplacementUnit_app (A.obj (Local.Index.mk m k))) ?_
    have e : kanReplacementUnit.app (A.obj (Local.Index.mk m k)) ≫
        (Limits.Pi.lift fun β : Fin m =>
          ((kanModel A).map (SegalGamma.segalMorphism m β)).app (op k)) =
        (Limits.Pi.lift fun β : Fin m => A.map
          ((SegalGamma.segalMorphism m β, 𝟙 (op k)) :
            Local.Index.mk m k ⟶ Local.Index.mk 1 k)) ≫
          Limits.Pi.map fun _ => kanReplacementUnit.app (A.obj (Local.Index.mk 1 k)) :=
      Limits.Pi.hom_ext _ _ fun β => by
        rw [Category.assoc, Category.assoc, Limits.Pi.lift_π]
        erw [Limits.Pi.map_π]
        rw [← Category.assoc, Limits.Pi.lift_π]
        exact (kanReplacementUnit.naturality (A.map _)).symm
    exact e ▸ (h m k).comp (IsWeakEquivalence.of_anodyneExtensions
      (anodyneExtensions_pi_map _ fun _ => anodyneExtensions_kanReplacementUnit_app _))

end CobordismProgram.Excision
