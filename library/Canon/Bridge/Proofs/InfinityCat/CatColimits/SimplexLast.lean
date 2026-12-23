import Canon.Bridge.Proofs.InfinityCat.CatColimits.TransportFibrations
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.LastVertex
import Canon.Lemmas.InfinityCat.CompactObjects.LastVertexSlice
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategoryMaps
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Restriction to the last vertex of a simplex

Over a simplex, restriction to the last vertex is an equivalence both for the maps out of
elements that invert transport and for the cocones with a fixed apex: the elements retract onto
those over the last vertex, and the inclusion of the last vertex is orthogonal to the slices.

## Main results

* `InfinityCat.isEquivalence_transportRestrict_last`,
  `InfinityCat.isEquivalence_transportFamily_last`: maps out of elements.
* `InfinityCat.isEquivalence_coconeFamily_last`: cocones.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

/-- The inclusion of the last vertex of a simplex. -/
noncomputable abbrev lastMap (n : ℕ) : (Δ[0] : SSet.{w}) ⟶ Δ[n] :=
  SSet.const (CatTransfer.lastVertex n)

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- A simplex of the shape, over the shape, restricted to its last vertex. -/
noncomputable abbrev lastOver {n : ℕ} (s : (Δ[n] : SSet.{w}) ⟶ K) :
    Over.mk (lastMap n ≫ s) ⟶ Over.mk s :=
  Over.homMk (lastMap n)

/-- A map out of the point is injective. -/
theorem mono_lastMap (n : ℕ) : Mono (lastMap.{w} n) :=
  ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

section Transport

variable {n : ℕ} (s : (Δ[n] : SSet.{w}) ⟶ K)

/-- The elements over the last vertex lie in the fibre of the elements over it. -/
theorem elementsRebase_last_comp_proj :
    elementsRebase CatObj.forget p (lastMap n) (Over.w (lastOver s)) ≫
      catElements.proj (overDiagram p (Over.mk s)) = SSet.const (CatTransfer.lastVertex n) := by
  ext d c
  rfl

/-- The elements over the last vertex, in the fibre of the elements of the simplex over it. -/
noncomputable def lastElements :
    overElements p (Over.mk (lastMap n ≫ s)) ⟶
      (fibre (catElements.proj (overDiagram p (Over.mk s))) (CatTransfer.lastVertex n) :
        SSet.{w}) :=
  Subcomplex.lift (elementsRebase CatObj.forget p (lastMap n) (Over.w (lastOver s)))
    (range_le_fibre _ _ _ (elementsRebase_last_comp_proj p s))

/-- The elements over the last vertex are the fibre over it. -/
theorem isIso_lastElements : IsIso (lastElements p s) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro a b h
    have h' : (elementsRebase CatObj.forget p (lastMap n) (Over.w (lastOver s))).app d a =
        (elementsRebase CatObj.forget p (lastMap n) (Over.w (lastOver s))).app d b :=
      congrArg Subtype.val h
    refine elementsPull_ext CatObj.forget p _ (stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_
    exact (elementsPull_elementsRebase CatObj.forget p _ (Over.w (lastOver s)) a).symm.trans
      ((congrArg ((elementsPull CatObj.forget s p).app d) h').trans
        (elementsPull_elementsRebase CatObj.forget p _ (Over.w (lastOver s)) b))
  · rintro ⟨c, hc⟩
    let z : (Δ[0] : SSet.{w}).obj d :=
      stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
    have hz : (lastMap n).app d z = c.1 := by
      obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hc
      exact (congrArg (fun h : d.unop ⟶ ⦋0⦌ => (Δ[n] : SSet.{w}).map h.op _)
        (Subsingleton.elim _ _)).trans hg
    refine ⟨liftElement CatObj.forget p _ z ((elementsPull CatObj.forget s p).app d c)
      (congrArg (s.app d) hz), Subtype.ext (elementsPull_ext CatObj.forget p _ hz ?_)⟩
    exact (elementsPull_elementsRebase CatObj.forget p _ (Over.w (lastOver s)) _).trans
      (elementsPull_liftElement CatObj.forget p _ _ _ _)

/-- Restriction of maps out of elements that invert transport from a simplex to its last vertex
is an equivalence. -/
theorem isEquivalence_transportRestrict_last :
    IsEquivalence (transportRestrict p T (lastOver s)) := by
  have : Quasicategory T.carrier := T.property
  have := isIso_lastElements p s
  obtain ⟨r, G, hir, hG₀, hG₁, hG, hr⟩ :=
    CatTransfer.exists_retraction_last
      (isCoCartesianFibration_catElementsProj (overDiagram p (Over.mk s)))
  let j := lastElements p s
  have : KanComplex (transportMaps p T (Over.mk s) : SSet.{w}) := kanComplex_invertingMaps
  have : KanComplex (transportMaps p T (Over.mk (lastMap n ≫ s)) : SSet.{w}) :=
    kanComplex_invertingMaps
  have hj : j ≫ (fibre _ _).ι =
      elementsRebase CatObj.forget p (lastMap n) (Over.w (lastOver s)) := Subcomplex.lift_ι _ _
  exact CatTransfer.isEquivalence_invertingRestrict_of_retraction _ _ (r ≫ inv j)
    ((congrArg (· ≫ r ≫ inv j) hj).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) ((reassoc_of% hir) (inv j))).trans (IsIso.hom_inv_id j))))
    (fun c hc => LocalizationExistence.isInvertibleEdge_app (inv j)
      (hr c ((isCoCartesianEdge_iff_isTransportEdge _).2 hc)))
    G hG₀ (hG₁.trans ((congrArg (r ≫ ·) (IsIso.inv_hom_id_assoc j _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg ((r ≫ inv j) ≫ ·) hj))))
    fun k t => (isCoCartesianEdge_iff_isTransportEdge _).1 (hG k t)

/-- Restriction to the last vertex in the family of maps out of elements that invert transport,
in the universe of cocones, is an equivalence. -/
theorem isEquivalence_transportFamily_last :
    IsEquivalence ((transportFamily p T ⋙ SSet.uliftFunctor.{w + 1, w}).map (lastOver s).op) :=
  CatTransfer.isEquivalence_uliftMap (isEquivalence_transportRestrict_last p T s)

end Transport

section Cocone

/-- Restriction of cocones along a monomorphism that is orthogonal to the slices is a trivial
fibration. -/
theorem trivialFibrations_restrict_of_isOrth {D M N N' : SSet.{w}} [Quasicategory D] {π : M ⟶ D}
    (i : N' ⟶ N) [Mono i] {q : N ⟶ D} {q' : N' ⟶ D} (h : i ≫ q = q')
    (ho : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ D)) q i) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (sliceOver.restrict π i h) := by
  subst h
  refine (sliceOver.leftFibrations_restrict i rfl).rlp_monomorphisms_of_fibres fun t m u hu => ?_
  exact sliceOver.exists_lift_of_isOrth i q ho ∂Δ[m] u (SSet.const t)
    (hu.trans (comp_const _ _).symm) (const_comp t _)

/-- The last vertex of a lifted simplex is orthogonal to maps that lift homotopies from the end
`1`. -/
theorem isOrth_uliftMap_lastMap {R D : SSet.{w + 1}} {π : R ⟶ D} (hπ : LiftsHomotopiesFromOne π)
    (n : ℕ) (q : SSet.uliftFunctor.{w + 1, w}.obj Δ[n] ⟶ D) :
    IsOrth π q (SSet.uliftFunctor.{w + 1, w}.map (lastMap n)) := by
  let e := LeftStraighten.Family.uliftStdSimplexIso.{w}
  refine IsOrth.of_retract (sA := (e ⦋0⦌).hom) (rA := (e ⦋0⦌).inv) (sW := (e ⦋n⦌).hom)
    (rW := (e ⦋n⦌).inv) (Iso.hom_inv_id _) (Iso.hom_inv_id _) ?_ ?_
    (sliceOver.isOrth_lastVertex hπ n ((e ⦋n⦌).inv ≫ q))
  · rfl
  · rfl

/-- Restriction of cocones from a simplex to its last vertex is an equivalence. -/
theorem isEquivalence_coconeFamily_last {n : ℕ} (s : (Δ[n] : SSet.{w}) ⟶ K) :
    IsEquivalence ((coconeFamily p T).map (lastOver s).op) := by
  have := Straightening.quasicategory_catInfty.{w}
  have := mono_lastMap.{w} n
  have : Mono (SSet.uliftFunctor.{w + 1, w}.map (lastMap n)) :=
    SplitMono.mono ⟨SSet.uliftFunctor.{w + 1, w}.map (stdSimplex.isTerminalObj₀.from _),
      ((SSet.uliftFunctor.{w + 1, w}).map_comp _ _).symm.trans (by
        rw [stdSimplex.isTerminalObj₀.hom_ext (lastMap n ≫ _) (𝟙 _), CategoryTheory.Functor.map_id])⟩
  have := kanComplex_coconeFamily p T
  refine isEquivalence_of_trivialFibration _ fun m => ?_
  exact trivialFibrations_restrict_of_isOrth (π := apexMap T)
    (SSet.uliftFunctor.{w + 1, w}.map (lastMap n))
    (overDiagram_comp p (lastOver s))
    (fun z => isOrth_uliftMap_lastMap (LiftsHomotopiesFromOne.altSliceOver_forget z) n _) _
    (MorphismProperty.monomorphisms.infer_property _)

end Cocone

end InfinityCat
