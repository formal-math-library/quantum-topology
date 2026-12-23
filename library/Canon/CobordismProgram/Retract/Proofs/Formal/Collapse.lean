import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.HigherCat.LoopGamma

/-!
# Collapsing a part of a diagram to the point

The point is the diagram corepresented by the index with no labels and no intervals.  A diagram
with a part collapsed is the pushout of the inclusion of the part along its map to the point, and
the maps out of it into a replacement are the maps whose restriction to the part comes from the
contractible space of maps out of the point.  A weak equivalence in the middle of two composites
which are weak equivalences is one.

## Main definitions

* `CobordismProgram.Retract.point N`, `toPoint X`: the point and the map to it.
* `CobordismProgram.Retract.IsEquivFor C f`: maps into the replacement of `C` see `f` as an
  equivalence.
* `CobordismProgram.Retract.collapse i`: the diagram with the image of `i` collapsed.

## Main results

* `CobordismProgram.Retract.IsEquivFor.collapse_map`: invariance of collapsing.
* `CobordismProgram.Retract.IsEquivFor.of_sections`: two sections of one map.
* `CobordismProgram.Retract.isEquivFor_of_retraction`: the criterion for a retraction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Retract

variable {N : ℕ} {X Y Z W X' Y' : Diagram N}

/-- The index with no labels and no intervals. -/
abbrev pointIndex (N : ℕ) : Index N := Index.mk 0 (zeroIndex N)

/-- The point: the diagram corepresented by it. -/
abbrev point (N : ℕ) : Diagram N := corep (pointIndex N)

/-- It is initial among the indices. -/
instance subsingleton_hom_pointIndex (d : Index N) : Subsingleton (pointIndex N ⟶ d) where
  allEq f g := by
    have : Subsingleton ((pointIndex N).1 ⟶ d.1) := ⟨fun u v => InducedCategory.hom_ext
      (Pointed.Hom.ext (funext fun x : Fin 1 => by
        rw [Subsingleton.elim x 0]
        exact u.hom.map_point.trans v.hom.map_point.symm))⟩
    refine Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext fun i => ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- A map from the point to every index. -/
def pointHom (d : Index N) : pointIndex N ⟶ d :=
  (SegalGamma.unitHom d.1, (toZero d.2.unop).op)

/-- The map of a diagram to the point. -/
def toPoint (X : Diagram N) : X ⟶ point N where
  app d := { app := fun _ => ↾fun _ => pointHom d, naturality := fun _ _ _ => rfl }
  naturality d d' f := by
    ext l x
    exact Subsingleton.elim (α := pointIndex N ⟶ d') _ _

/-- Maps to the point are equal. -/
theorem point_hom_ext (f g : X ⟶ point N) : f = g := by
  ext d l x
  exact Subsingleton.elim (α := pointIndex N ⟶ d) _ _

/-- Restriction along the map is a weak equivalence of the maps into the replacement of `C`. -/
def IsEquivFor (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (f : X ⟶ Y) : Prop :=
  Canon.IsWeakEquivalence (Canon.mapSpace.precomp f (model C))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- A weak equivalence in the middle of two composites which are weak equivalences. -/
theorem isWeakEquivalence_middle {A B A' B' : SSet.{0}} {f : A ⟶ B} {g : B ⟶ A'} {h : A' ⟶ B'}
    (hfg : Canon.IsWeakEquivalence (f ≫ g)) (hgh : Canon.IsWeakEquivalence (g ≫ h)) :
    Canon.IsWeakEquivalence g := fun V hV => by
  have h₁ := hfg V hV
  have h₂ := hgh V hV
  rw [MonoidalClosed.pre_map] at h₁ h₂
  rw [NatTrans.comp_app] at h₁ h₂
  refine ⟨fun x y e => h₁.1 ?_, fun y => ?_⟩
  · rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, e]
  · obtain ⟨x, hx⟩ := h₂.2 y
    exact ⟨_, (SSet.mapπ₀_comp_apply _ _ x).symm.trans hx⟩

/-- Local maps are equivalences for every target. -/
theorem IsEquivFor.of_isLocal {f : X ⟶ Y} (h : IsLocal f) (hC : IsTarget C) : IsEquivFor C f :=
  h.isWeakEquivalence hC

/-- Composites. -/
theorem IsEquivFor.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEquivFor C f) (hg : IsEquivFor C g) :
    IsEquivFor C (f ≫ g) := by
  rw [IsEquivFor, Canon.mapSpace.precomp_comp]
  exact Canon.IsWeakEquivalence.comp hg hf

/-- Cancellation of the first map. -/
theorem IsEquivFor.of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEquivFor C f)
    (h : IsEquivFor C (f ≫ g)) : IsEquivFor C g := by
  rw [IsEquivFor, Canon.mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left hf).1 h

/-- Cancellation of the second map. -/
theorem IsEquivFor.of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsEquivFor C g)
    (h : IsEquivFor C (f ≫ g)) : IsEquivFor C f := by
  rw [IsEquivFor, Canon.mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_right hg).1 h

/-- An equivalence in the middle of two composites which are equivalences. -/
theorem IsEquivFor.middle {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} (hfg : IsEquivFor C (f ≫ g))
    (hgh : IsEquivFor C (g ≫ h)) : IsEquivFor C g := by
  rw [IsEquivFor, Canon.mapSpace.precomp_comp] at hfg hgh
  exact isWeakEquivalence_middle hgh hfg

/-- Of two sections of one map, with the first an equivalence, composites with one map are
equivalences together. -/
theorem IsEquivFor.of_sections (hC : IsTarget C) {d d' : X ⟶ Y} {s : Y ⟶ X}
    (hd : IsEquivFor C d) (hs : d ≫ s = 𝟙 X) (hs' : d' ≫ s = 𝟙 X) {σ : Y ⟶ Z}
    (h : IsEquivFor C (d ≫ σ)) : IsEquivFor C (d' ≫ σ) := by
  have hid : IsEquivFor C (𝟙 X) := .of_isLocal (isLocal_of_isIso _) hC
  have hs₀ : IsEquivFor C s := hd.of_comp_left (hs ▸ hid)
  exact (hs₀.of_comp_right (hs' ▸ hid)).comp (hd.of_comp_left h)

/-- Of two maps with the same composite, the first an equivalence and with it the composite,
composites with one map are equivalences together. -/
theorem IsEquivFor.of_fork {d d' : X ⟶ Y} {s : Y ⟶ W} (hd : IsEquivFor C d)
    (hs : IsEquivFor C (d ≫ s)) (e : d ≫ s = d' ≫ s) {σ : Y ⟶ Z}
    (h : IsEquivFor C (d ≫ σ)) : IsEquivFor C (d' ≫ σ) :=
  ((hd.of_comp_left hs).of_comp_right (e ▸ hs)).comp (hd.of_comp_left h)

/-- The diagram with the image of a part collapsed to the point. -/
abbrev collapse (i : X ⟶ Y) : Diagram N := pushout i (toPoint X)

/-- The map of collapsed diagrams of a map of the diagrams and one of the parts. -/
abbrev collapseMap {i : X ⟶ Y} {i' : X' ⟶ Y'} (φ : X ⟶ X') (ψ : Y ⟶ Y') (w : i ≫ ψ = φ ≫ i') :
    collapse i ⟶ collapse i' :=
  pushout.map i (toPoint X) i' (toPoint X') ψ (𝟙 _) φ w (point_hom_ext _ _)

/-- On the diagram it is the map of diagrams. -/
theorem inl_collapseMap {i : X ⟶ Y} {i' : X' ⟶ Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'}
    (w : i ≫ ψ = φ ≫ i') :
    pushout.inl i (toPoint X) ≫ collapseMap φ ψ w = ψ ≫ pushout.inl i' (toPoint X') :=
  pushout.inl_desc _ _ _

/-- On the point it is the identity. -/
theorem inr_collapseMap {i : X ⟶ Y} {i' : X' ⟶ Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'}
    (w : i ≫ ψ = φ ≫ i') :
    pushout.inr i (toPoint X) ≫ collapseMap φ ψ w = pushout.inr i' (toPoint X') :=
  (pushout.inr_desc _ _ _).trans (Category.id_comp _)

/-- Maps out of a collapsed diagram agree when they agree on the diagram and on the point. -/
theorem collapse_hom_ext {i : X ⟶ Y} {f g : collapse i ⟶ Z}
    (h₁ : pushout.inl i (toPoint X) ≫ f = pushout.inl i (toPoint X) ≫ g)
    (h₂ : pushout.inr i (toPoint X) ≫ f = pushout.inr i (toPoint X) ≫ g) : f = g :=
  pushout.hom_ext h₁ h₂

/-- Two maps of collapsed diagrams with composite the identity on the diagrams. -/
theorem collapseMap_comp_eq_id {i : X ⟶ Y} {i' : X' ⟶ Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'}
    {φ' : X' ⟶ X} {ψ' : Y' ⟶ Y} (w : i ≫ ψ = φ ≫ i') (w' : i' ≫ ψ' = φ' ≫ i)
    (h : ψ ≫ ψ' = 𝟙 Y) : collapseMap φ ψ w ≫ collapseMap φ' ψ' w' = 𝟙 _ :=
  collapse_hom_ext
    (by rw [← Category.assoc, inl_collapseMap, Category.assoc, inl_collapseMap, ← Category.assoc,
      h, Category.id_comp, Category.comp_id])
    (by rw [← Category.assoc, inr_collapseMap, inr_collapseMap, Category.comp_id])

/-- The maps out of collapsed diagrams are compared corner by corner. -/
theorem IsEquivFor.collapse_map (hC : IsTarget C) {i : X ⟶ Y} [Mono i] {i' : X' ⟶ Y'} [Mono i']
    {φ : X ⟶ X'} {ψ : Y ⟶ Y'} (w : i ≫ ψ = φ ≫ i') (hφ : IsEquivFor C φ)
    (hψ : IsEquivFor C ψ) :
    IsEquivFor C (collapseMap φ ψ w) := by
  let Z := model C
  let pre {U V : Diagram N} (f : U ⟶ V) := Canon.mapSpace.precomp f Z
  have := fibration_precomp_model i hC
  have := fibration_precomp_model i' hC
  have := kanComplex_mapSpace_model hC X
  have := kanComplex_mapSpace_model hC X'
  have := kanComplex_mapSpace_model hC (point N)
  let sq := IsPushout.of_hasPushout i (toPoint X)
  let sq' := IsPushout.of_hasPushout i' (toPoint X')
  have h₁ := Canon.mapSpace.isPullback_precomp sq Z
  have h₂ := Canon.mapSpace.isPullback_precomp sq' Z
  have w₁ : pre i' ≫ pre φ = pre ψ ≫ pre i := by
    simp only [pre, ← Canon.mapSpace.precomp_comp, w]
  have w₂ : pre (toPoint X') ≫ pre φ = pre (𝟙 (point N)) ≫ pre (toPoint X) := by
    simp only [pre, ← Canon.mapSpace.precomp_comp,
      point_hom_ext (φ ≫ toPoint X') (toPoint X ≫ 𝟙 _)]
  have hm := Canon.IsWeakEquivalence.pullback_map w₁ w₂ hψ
    (IsEquivFor.of_isLocal (isLocal_of_isIso _) hC) hφ
  let s := collapseMap φ ψ w
  have e : pre s ≫ h₁.isoPullback.hom = h₂.isoPullback.hom ≫
      pullback.map _ _ _ _ (pre ψ) (pre (𝟙 (point N))) (pre φ) w₁ w₂ := by
    apply pullback.hom_ext <;>
      simp only [pre, s, pullback.map, Category.assoc, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_snd, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        ← Canon.mapSpace.precomp_comp, pushout.inl_desc, pushout.inr_desc]
  have h := (Canon.IsWeakEquivalence.of_isIso h₂.isoPullback.hom).comp hm
  rw [← e] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h

/-- **A retraction is an equivalence.** Let `q : Q ⟶ B` and `b : B ⟶ Q` have a composite
`b ≫ q` which is an equivalence, and let `j` and `j ≫ q ≫ b` be equivalences.  Then `q` and
`j ≫ q` are equivalences. -/
theorem isEquivFor_of_retraction {R Q B : Diagram N} {q : Q ⟶ B} {b : B ⟶ Q} {j : R ⟶ Q}
    (hbq : IsEquivFor C (b ≫ q)) (hj : IsEquivFor C j) (hjqb : IsEquivFor C (j ≫ q ≫ b)) :
    IsEquivFor C (j ≫ q) := by
  have hqb : IsEquivFor C (q ≫ b) := hj.of_comp_left hjqb
  have hb : IsEquivFor C b := IsEquivFor.middle hqb hbq
  exact hj.comp (hb.of_comp_right hqb)

end CobordismProgram.Retract
