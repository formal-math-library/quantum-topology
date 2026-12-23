import Canon.TangleGeneral.Labels.Proofs.LabelTheories
import Canon.TangleGeneral.Labels.Proofs.UnionTransfer

/-!
# Coherent transformations out of subdiagrams indexed by open sets

Subdiagrams that grow with an open set give a presheaf of spaces of coherent transformations into
a diagram of Kan complexes.  It is excisive when the subdiagram of an intersection is the
intersection and the unions over two open sets and over increasing sequences are not seen by the
transformations.

## Main definitions

* `HigherFusion.subMaps s hs C`: the presheaf.
* `HigherFusion.subMapsMap φ h C`: its functoriality.

## Main results

* `HigherFusion.isExcisive_subMaps`
-/

open CategoryTheory Simplicial Opposite Limits TopologicalSpace HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral TangleGeneral.Labels
open TangleGeneral.Local (Sub)

noncomputable section

namespace HigherFusion

variable {N : ℕ} {X : Type} [TopologicalSpace X] {F G : Local.Diagram N}
  (s : Opens X → Sub F) (hs : Monotone s)

/-- **The coherent transformations out of the subdiagrams of the open sets.** -/
def subMaps (C : NUpleSimplicialSpace.{0} N) : (Opens X)ᵒᵖ ⥤ SSet.{0} where
  obj U := coherentNat (s U.unop).toDiagram C
  map h := coherentNat.precomp (Sub.homOfLE (hs (leOfHom h.unop))) C
  map_id U := coherentNat.precomp_id (s U.unop).toDiagram C
  map_comp f g := coherentNat.precomp_comp (Sub.homOfLE (hs (leOfHom g.unop)))
    (Sub.homOfLE (hs (leOfHom f.unop))) C

variable {s} in
/-- A map which carries the subdiagrams into each other restricts their transformations. -/
def subMapsMap {t : Opens X → Sub G} {ht : Monotone t} (φ : F ⟶ G)
    (h : ∀ U {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      (s U).Mem z → (t U).Mem ((φ.app d).app l z))
    (C : NUpleSimplicialSpace.{0} N) : subMaps t ht C ⟶ subMaps s hs C where
  app U := coherentNat.precomp (Sub.restrictAlong φ (h U.unop)) C
  naturality U V f := by
    have e : Sub.restrictAlong φ (h V.unop) ≫ Sub.homOfLE (ht (leOfHom f.unop)) =
        Sub.homOfLE (hs (leOfHom f.unop)) ≫ Sub.restrictAlong φ (h U.unop) :=
      (cancel_mono (t U.unop).ι).1 rfl
    change coherentNat.precomp (Sub.homOfLE (ht (leOfHom f.unop))) C ≫
        coherentNat.precomp (Sub.restrictAlong φ (h V.unop)) C =
      coherentNat.precomp (Sub.restrictAlong φ (h U.unop)) C ≫
        coherentNat.precomp (Sub.homOfLE (hs (leOfHom f.unop))) C
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, e]

/-- Restrictions compose. -/
theorem subMaps_map_comp (C : NUpleSimplicialSpace.{0} N) {W : Opens X} {r : Sub F} {U : Opens X}
    (hr : r ≤ s W) (hU : U ≤ W) (hUr : s U ≤ r) :
    coherentNat.precomp (Sub.homOfLE hr) C ≫ coherentNat.precomp (Sub.homOfLE hUr) C =
      (subMaps s hs C).map (homOfLE hU).op :=
  (coherentNat.precomp_comp (Sub.homOfLE hUr) (Sub.homOfLE hr) C).symm

variable {C : NUpleSimplicialSpace.{0} N}

/-- When the union is not seen, two open sets give a fibre product. -/
theorem isWeakEquivalence_restrictionPair_subMaps
    (hinter : ∀ U V {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (F.obj d).obj l), (s U).Mem z → (s V).Mem z → (s (U ⊓ V)).Mem z) (U V : Opens X)
    (hsup : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Sub.homOfLE (show Sub.union (s U) (s V) ≤ s (U ⊔ V) from fun _ _ z h ↦
        h.elim (hs le_sup_left z) (hs le_sup_right z))) C)) :
    HigherCat.IsWeakEquivalence (restrictionPair (subMaps s hs C) U V) := by
  have sq := Local.isPullback_coherentNat_precomp (Sub.isPushout_union
    (hs (inf_le_left : U ⊓ V ≤ U)) (hs (inf_le_right : U ⊓ V ≤ V)) fun z ↦ hinter U V z) C
  have key := fun q ↦ subMaps_map_comp s hs C (W := U ⊔ V) (r := Sub.union (s U) (s V))
    (fun _ _ z h ↦ h.elim (hs le_sup_left z) (hs le_sup_right z)) (U := q)
  rw [show restrictionPair (subMaps s hs C) U V =
      coherentNat.precomp (Sub.homOfLE _) C ≫ sq.isoPullback.hom from ?_]
  · exact hsup.comp (@isWeakEquivalence_of_isIso _ _ sq.isoPullback.hom sq.isoPullback.isIso_hom)
  · refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (coherentNat.precomp _ C ≫ ·) sq.isoPullback_hom_fst).symm
      exact (key U le_sup_left (Sub.le_union_left _ _)).symm
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (coherentNat.precomp _ C ≫ ·) sq.isoPullback_hom_snd).symm
      exact (key V le_sup_right (Sub.le_union_right _ _)).symm

/-- When the union is not seen, an increasing sequence gives a limit. -/
theorem isWeakEquivalence_restrictionLimit_subMaps {U : ℕ → Opens X} (hU : Monotone U)
    (hiSup : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Sub.homOfLE (show Sub.iUnion (fun m ↦ s (U m)) ≤ s (⨆ m, U m) from fun _ _ z ⟨m, h⟩ ↦
        hs (le_iSup U m) z h)) C)) :
    HigherCat.IsWeakEquivalence (restrictionLimit (subMaps s hs C) hU) := by
  have hs' : Monotone fun m ↦ s (U m) := fun _ _ h ↦ hs (hU h)
  have hl := HigherCat.Bridge.isLimitMapConeCoherentNat (Sub.isColimitChainCocone hs') C
  let c : Cone ((openSequence hU).op ⋙ subMaps s hs C) :=
    (HigherCat.Bridge.coherentNatFunctor C).mapCone (Sub.chainCocone hs').op
  rw [show restrictionLimit (subMaps s hs C) hU =
      coherentNat.precomp (Sub.homOfLE _) C ≫ limit.lift _ c from ?_]
  · exact hiSup.comp
      (isWeakEquivalence_of_isIso (hl.conePointUniqueUpToIso (limit.isLimit _)).hom)
  · refine limit.hom_ext fun m ↦ (limit.lift_π _ m).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (coherentNat.precomp _ C ≫ ·) (limit.lift_π c m)).symm
    exact (subMaps_map_comp s hs C (W := ⨆ m, U m) (r := Sub.iUnion fun m ↦ s (U m)) _
      (le_iSup U m.unop) fun _ _ _ h ↦ ⟨m.unop, h⟩).symm

/-- **The transformations out of growing subdiagrams are excisive.** -/
theorem isExcisive_subMaps
    (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hinter : ∀ U V {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (F.obj d).obj l), (s U).Mem z → (s V).Mem z → (s (U ⊓ V)).Mem z)
    (hsup : ∀ (U V : Opens X) (h : Sub.union (s U) (s V) ≤ s (U ⊔ V)),
      HigherCat.IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE h) C))
    (hiSup : ∀ U : ℕ → Opens X, Monotone U →
      ∀ h : Sub.iUnion (fun m ↦ s (U m)) ≤ s (⨆ m, U m),
        HigherCat.IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE h) C)) :
    IsExcisive (subMaps s hs C) where
  kanComplex _ := HigherCat.Bridge.kanComplex_coherentNat _ hK
  fibration h := HigherCat.Bridge.fibration_precomp (Sub.homOfLE (hs h)) hK
  sup U V := isWeakEquivalence_restrictionPair_subMaps s hs hinter U V (hsup U V _)
  iSup {_} hU := isWeakEquivalence_restrictionLimit_subMaps s hs hU (hiSup _ hU _)

end HigherFusion

end
