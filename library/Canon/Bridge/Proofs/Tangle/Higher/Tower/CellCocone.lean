import Canon.Bridge.Proofs.Tangle.Higher.Tower.WhiskerRight
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceCocone
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The sequences of framed tangles times a diagram

Stabilisation is injective on simplices, so the maps of the shifted sequences of framed tangles
are monomorphisms, also after multiplying with a diagram of simplicial sets. The product with a
diagram keeps colimits and levelwise weak equivalences, so a cocone that is a colimit up to a
levelwise weak equivalence stays one.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_whiskerRight`
* `HigherCat.Bridge.isWeakEquivalence_desc_tensorRight`
* `HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence_tensorRight`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace HigherCat.Bridge

/-- The product with an object keeps monomorphisms. -/
theorem mono_whiskerRight {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y : C}
    (f : X ⟶ Y) [Mono f] (A : C) : Mono (f ▷ A) where
  right_cancellation g h e := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono f).1 ?_) ?_
    · simpa using e =≫ fst Y A
    · simpa using e =≫ snd Y A

variable {J : Type} [SmallCategory J] {D : Type} [SmallCategory D] {T : J ⥤ D ⥤ SSet.{u}}

/-- The product with a diagram keeps colimit cocones. -/
noncomputable def isColimitMapCoconeTensorRight {c : Cocone T} (hc : IsColimit c)
    (P : D ⥤ SSet.{u}) : IsColimit ((tensorRight P).mapCocone c) :=
  evaluationJointlyReflectsColimits _ fun d =>
    isColimitOfPreserves (tensorRight (P.obj d)) (isColimitOfPreserves ((evaluation D _).obj d) hc)

/-- If a cocone is a colimit up to a levelwise weak equivalence, then so is its product with a
diagram. -/
theorem isWeakEquivalence_desc_tensorRight {s : Cocone T}
    (hs : ∀ (c : Cocone T) (hc : IsColimit c) (d : D), IsWeakEquivalence ((hc.desc s).app d))
    (P : D ⥤ SSet.{u}) (c : Cocone (T ⋙ tensorRight P)) (hc : IsColimit c) (d : D) :
    IsWeakEquivalence ((hc.desc ((tensorRight P).mapCocone s)).app d) := by
  let hT := isColimitMapCoconeTensorRight (colimit.isColimit T) P
  have e : hc.desc ((tensorRight P).mapCocone s) =
      (hc.coconePointUniqueUpToIso hT).hom ≫ (colimit.isColimit T).desc s ▷ P := by
    refine (hc.uniq ((tensorRight P).mapCocone s) _ fun j => ?_).symm
    rw [← Category.assoc, hc.comp_coconePointUniqueUpToIso_hom]
    exact (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ P) ((colimit.isColimit T).fac s j))
  rw [e, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_whiskerRight (hs _ (colimit.isColimit T) d) (P.obj d))

end HigherCat.Bridge

namespace HigherTangle.Bridge

open HigherBord HigherCat

variable {r m k l : ℕ}

/-- Putting in the standard intervals is injective. -/
theorem insertIntervals_injective (K : Fin (m + k) → SimplexCategory) :
    Function.Injective (insertIntervals (l := l) K) := by
  intro I I' h
  funext j
  have key : ∀ o, o = some j → insertAux K I o = insertAux K I' o → I j = I' j := by
    rintro _ rfl e
    exact e
  exact key _ (insertSlot_skipNew j) (congrFun h (skipNew m k j))

/-- A point of the old coordinates is the point with zero in the new coordinate, forgetting it. -/
theorem exists_dropNew_eq (x : Total r (m + k) l) :
    ∃ y : Total r (m + 1 + k) l, dropNew y = x ∧ y.2.1 (newCoord m k) = 0 :=
  ⟨(x.1, fun i => (insertSlot m k i).elim 0 x.2.1, x.2.2),
    Prod.ext rfl (Prod.ext (funext fun j => by simp [dropNew]) rfl), by simp⟩

/-- Putting a set into the hyperplane is injective. -/
theorem insertSet_injective :
    Function.Injective (insertSet : Set (Total r (m + k) l) → Set (Total r (m + 1 + k) l)) := by
  intro M M' h
  ext x
  obtain ⟨y, rfl, hy⟩ := exists_dropNew_eq x
  have := Set.ext_iff.1 h y
  simpa [insertSet, hy] using this

/-- Putting a coordinate in is injective on simplices of framed tangles. -/
theorem insertCoord_injective {K : Fin (m + k) → SimplexCategory} :
    Function.Injective
      (TangSimplex.insertCoord (r := r) (m := m) (k := k) (l := l) (K := K)) := by
  intro σ τ h
  have hI : σ.I = τ.I := insertIntervals_injective K
    (congrArg (fun σ' => σ'.toPBordSimplex.I) h)
  have hM : σ.M = τ.M := insertSet_injective (congrArg (fun σ' => σ'.toPBordSimplex.M) h)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s v hv hv' t => ?_
  have hw : ∀ {N : Set (Total r (m + k) l)}, v ∈ fibre N s →
      inclNew r m k v ∈ fibre (insertSet N) s := fun {N} hN => by
    rw [show fibre (insertSet N) s = _ from fibre_insert N s]
    exact ⟨by rwa [Set.mem_preimage, StarProjection.adjoint_linearIsometry_apply],
      inner_linearIsometry_eq_zero _ adjoint_inclNew_newVec v⟩
  have key : ∀ (σ' : TangSimplex r (m + 1) k (fun i => (((insertIndex m k).obj K) i).len) l)
      (_ : σ.insertCoord = σ') (h₁ : inclNew r m k v ∈ fibre σ.insertCoord.M s)
      (h₂ : inclNew r m k v ∈ fibre σ'.M s),
      (σ.insertCoord.framing s).toFun ⟨_, h₁⟩ t = (σ'.framing s).toFun ⟨_, h₂⟩ t := by
    rintro _ rfl h₁ h₂
    rfl
  have e := StarProjection.mapAddLine_injective _ _
    (congrArg Subtype.val (key _ h (hw hv) (hw hv')))
  exact Subtype.ext ((congrArg (fun x => ((σ.framing s).toFun x t).1)
      (Subtype.ext (StarProjection.adjoint_linearIsometry_apply _ v).symm)).trans
    (e.trans (congrArg (fun x => ((τ.framing s).toFun x t).1)
      (Subtype.ext (StarProjection.adjoint_linearIsometry_apply _ v)))))

variable (m k)

/-- The maps of the shifted sequences of framed tangles are monomorphisms. -/
theorem mono_tangStageMap (j : ℕ) : Mono (tangStageMap m k j) := by
  suffices ∀ X, Mono ((tangStageMap m k j).app X) from NatTrans.mono_of_mono_app _
  rintro ⟨a, K⟩
  obtain ⟨h₀, h₁⟩ := Tang.stabilisationPointed_app (m + j) k
    ((insertIndexIter m k j).op.obj K)
  suffices ∀ L, Mono (((tangStageMap m k j).app (a, K)).app L) from NatTrans.mono_of_mono_app _
  intro L
  rw [mono_iff_injective]
  fin_cases a
  · change Function.Injective
      (((Tang.stabilisationPointed (m + j) k).app ((0 : Fin 2), _)).app L)
    rw [h₀]
    exact insertIntervals_injective _
  · change Function.Injective
      (((Tang.stabilisationPointed (m + j) k).app ((1 : Fin 2), _)).app L)
    rw [h₁]
    exact insertCoord_injective

/-- If framed bordisms are the colimits of the framed tangles up to weak equivalence at every
level, they stay so after multiplying with a diagram. -/
theorem isWeakEquivalence_desc_tangSequence_tensorRight
    (h : ∀ (c : Cocone (tangSequence m k)) (hc : IsColimit c)
      (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app X))
    (P : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (c : Cocone (tangSequence m k ⋙ tensorRight P)) (hc : IsColimit c)
    (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hc.desc ((tensorRight P).mapCocone (tangSequenceCocone m k))).app X) :=
  HigherCat.Bridge.isWeakEquivalence_desc_tensorRight h P c hc X

end HigherTangle.Bridge
