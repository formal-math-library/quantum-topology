import Canon.CobordismLow.DimensionOne.Proofs.Pairing.CellMaps
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.EdgeRelations
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Universal arrows give universal pairings

Over given data at the start, the boundary of the cell of the universal property is a morphism
out of the fold of the object at the start, and the cell is, up to homotopy, a morphism of the
second labels.  Restriction sends such a morphism to its fold, over the identity of the first
labels, followed by the arrow of the datum, so it is bijective on components when the arrow is
universal.  As this holds in every power, the cell is determined by its boundary.

## Main results

* `CobordismLow.DimensionOne.bijective_mapπ₀_restriction`: bijectivity on components.
* `CobordismLow.DimensionOne.isUniversalPairing_of_isUniversalArrow`: the pairing datum of
  universal arrows is universal.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat NUpleSimplicialSpace
open HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram}

/-- Composition with a map of targets commutes with restriction. -/
theorem postcomp_comp_precomp {X X' Y Y' : Diagram} (f : X ⟶ X') (g : Y ⟶ Y') :
    mapSpace.postcomp X' g ≫ mapSpace.precomp f Y' =
      mapSpace.precomp f Y ≫ mapSpace.postcomp X g := by
  ext l φ
  exact (Category.assoc _ _ g).symm

/-- Restriction of maps over given data is a base change of restriction. -/
theorem isPullback_restriction {X₀ X X' : Diagram} {i : X₀ ⟶ X} {i' : X₀ ⟶ X'} {j : X ⟶ X'}
    (w : i ≫ j = i') {s : (Δ[0] : SSet.{0}) ⟶ mapSpace X₀ G}
    {r : pullback (mapSpace.precomp i' G) s ⟶ pullback (mapSpace.precomp i G) s}
    (hr : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp j G) :
    IsPullback (pullback.fst _ _) r (mapSpace.precomp j G) (pullback.fst _ _) := by
  refine IsPullback.of_bot ?_ hr.symm (IsPullback.of_hasPullback _ _)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (r ≫ pullback.snd _ _) (pullback.snd _ _),
    ← Canon.mapSpace.precomp_comp, w]
  exact IsPullback.of_hasPullback _ _

/-- The values at a restriction over given data. -/
theorem valueAt_restriction {X₀ X X' : Diagram} {i : X₀ ⟶ X} {i' : X₀ ⟶ X'} {j : X ⟶ X'}
    {s : (Δ[0] : SSet.{0}) ⟶ mapSpace X₀ G}
    {r : pullback (mapSpace.precomp i' G) s ⟶ pullback (mapSpace.precomp i G) s}
    (hr : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp j G)
    {d : Index} (f : corep d ⟶ X) (v : (pullback (mapSpace.precomp i' G) s : SSet) _⦋0⦌) :
    (pullback.fst (mapSpace.precomp i G) s ≫ mapSpace.precomp f G ≫
        (evalLevel G d).hom).app _ (r.app _ v) =
      valueAt (f ≫ j) ((pullback.fst (mapSpace.precomp i' G) s).app _ v) := by
  rw [← NatTrans.comp_app_apply, reassoc_of% hr]
  exact valueAt_precomp _ _ _

/-- A point over given data restricts to it. -/
theorem precomp_fst_app {X₀ X : Diagram} (i : X₀ ⟶ X) (u : (mapSpace X₀ G) _⦋0⦌)
    (v : (pullback (mapSpace.precomp i G) (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) : SSet) _⦋0⦌) :
    (mapSpace.precomp i G).app _ ((pullback.fst (mapSpace.precomp i G)
        (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)).app _ v) = u := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := mapSpace.precomp i G) (g := (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _))) (op ⦋0⦌)) v).trans ?_
  change (mapSpace X₀ G).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op u = u
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- Folds of lifts over a fixed first part followed by a universal arrow are bijective in the
second parts. -/
theorem exists_bijective_fold {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (hA : IsSymmetricMonoidal A) {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}
    (hf : IsUniversalArrow A f) (S : hoCat (A.obj (2 : ℕ)))
    (j : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj S ≅
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T) :
    ∃ F : ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S ⟶
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T) →
        ((hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj S ⟶ U),
      Function.Bijective F ∧ ∀ Φ : S ⟶ T,
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map Φ = j.hom →
          F ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map Φ) =
            (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ ≫ f := by
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  have : P.IsEquivalence := Bridge.isEquivalence_segalPair hA
  let L (β : (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj S ⟶
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T) : S ⟶ T :=
    P.preimage (X := S) (Y := T) (j.hom, β)
  have hL : ∀ β, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map (L β) = j.hom ∧
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map (L β) = β := fun β ↦
    Prod.mk.inj (P.map_preimage (X := S) (Y := T) (j.hom, β))
  have hL' : ∀ Φ : S ⟶ T, (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map Φ = j.hom →
      L ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map Φ) = Φ := fun Φ h ↦
    P.map_injective ((P.map_preimage _).trans (Prod.ext h.symm rfl))
  refine ⟨fun β ↦ (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map (L β) ≫ f,
    ⟨fun β β' h ↦ ?_, fun g ↦ ?_⟩, fun Φ h ↦ by simp only [hL' Φ h]⟩
  · obtain ⟨Φ, -, huniq⟩ := hf S j
      ((hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map (L β) ≫ f)
    rw [← (hL β).2, ← (hL β').2, huniq _ ⟨(hL β).1, rfl⟩, huniq _ ⟨(hL β').1, h.symm⟩]
  · obtain ⟨Φ, ⟨h₀, h₁⟩, -⟩ := hf S j g
    exact ⟨(hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map Φ,
      by simp only [hL' Φ h₀]; exact h₁⟩

section Over

variable {q : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌}
  {u : (mapSpace startPart.toDiagram G) _⦋0⦌}
  (hu : (mapSpace.precomp baseToStart G).app _ u =
    (mapSpace.precomp (collapse 1 (LowerSet.Iic {Fin.last 1})) G).app _ q)

include hu

/-- The values over the base are those of the datum. -/
theorem valueAt_baseToStart {d : Index} (f : corep d ⟶ (outerBase 1).toDiagram) :
    valueAt (f ≫ baseToStart) u =
      valueAt (f ≫ collapse 1 (LowerSet.Iic {Fin.last 1})) q := by
  rw [← valueAt_precomp, hu, valueAt_precomp]

/-- The folded edge goes from the fold of the object at the start to the target of the datum. -/
theorem endAt_foldedAttach :
    endAt ((mapSpace.precomp foldedAttach G).app _ u) 0 =
        objMap ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
          (SegalGamma.ofFun ![1, 1])) (valueAt startPoint u) ∧
      endAt ((mapSpace.precomp foldedAttach G).app _ u) 1 = edgeEnd (datumEdge q) := by
  refine ⟨(valueAt_precomp (cornerMap 0) _ u).trans
      ((congrArg (valueAt · u) cornerMap_zero_foldedAttach).trans (map_valueAt _ _ u).symm),
    (valueAt_precomp (cornerMap 1) _ u).trans
      ((congrArg (valueAt · u) cornerMap_one_foldedAttach).trans
        ((map_valueAt _ _ u).symm.trans ?_))⟩
  rw [valueAt_baseToStart hu, baseEdge_collapse]

/-- The child goes between the second labels of the object at the start and of that of the
datum. -/
theorem endAt_childAttach :
    endAt ((mapSpace.precomp childAttach G).app _ u) 0 =
        objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1)) (valueAt startPoint u) ∧
      endAt ((mapSpace.precomp childAttach G).app _ u) 1 =
        objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1)) (datumPoint q) := by
  refine ⟨(valueAt_precomp (cornerMap 0) _ u).trans
      ((congrArg (valueAt · u) cornerMap_zero_childAttach).trans (map_valueAt _ _ u).symm),
    (valueAt_precomp (cornerMap 1) _ u).trans
      ((congrArg (valueAt · u) cornerMap_one_childAttach).trans
        ((map_valueAt _ _ u).symm.trans ?_))⟩
  rw [valueAt_baseToStart hu, basePoint_collapse]
  rfl

/-- The first label of the object at the start is that of the object of the datum. -/
theorem objMap_segal_startPoint :
    objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 0)) (valueAt startPoint u) =
      objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 0)) (datumPoint q) := by
  refine (map_valueAt (segalIndex 2 0 0) startPoint u).trans ?_
  rw [segal_zero_startPoint, ← map_valueAt, valueAt_baseToStart hu, baseStrand_collapse,
    ← map_valueAt, ← NatTrans.comp_app_apply, ← Functor.map_comp, vertexIndex_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ (0 : Fin 1)) (𝟙 _),
    ← map_valueAt]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id _) _) _

/-- A cell over the start gives a morphism to the object of the datum which is the identity on
first labels, the child on second labels and whose fold followed by the arrow of the datum is
the folded edge at the start. -/
theorem exists_cellHom (z : (mapSpace (outerCell 1).toDiagram G) _⦋0⦌)
    (hz : (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G).app _ z = u) :
    ∃ Φ : hoCat.mk (X := atLabels G 2) (valueAt startPoint u) ⟶ datumObj q,
      (hoCat.map ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 0))).map Φ =
          eqToHom (congrArg hoCat.mk (objMap_segal_startPoint hu)) ∧
      (∃ hs ht, (hoCat.map ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1))).map Φ =
        edgeClass (x := objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1))
            (valueAt startPoint u))
          (y := objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1)) (datumPoint q))
          (valueAt (Sub.lift childEdge childPart mem_childPart_childEdge ≫
          Sub.homOfLE childPart_le_outerCell) z) hs ht) ∧
      ∃ hs ht, (hoCat.map ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
          (SegalGamma.ofFun ![1, 1]))).map Φ ≫ datumHom q =
        edgeClass (x := objMap ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
            (SegalGamma.ofFun ![1, 1])) (valueAt startPoint u)) (y := edgeEnd (datumEdge q))
          (valueAt (Sub.lift foldedEdge (outerBoundary 1) mem_outerBoundary_foldedEdge ≫
          Sub.homOfLE (outerBoundary_le_outerCell 1)) z) hs ht := by
  have inBase : ∀ {d : Index} (f : corep d ⟶ (outerBase 1).toDiagram),
      valueAt (f ≫ baseToStart ≫ Sub.homOfLE startPart_le_outerCell) z =
        valueAt (f ≫ collapse 1 (LowerSet.Iic {Fin.last 1})) q := fun f ↦ by
    rw [← Category.assoc, ← valueAt_precomp, hz, valueAt_baseToStart hu]
  let e := valueAt cellBottom z
  have hs : edgeStart e = valueAt startPoint u := by
    refine (map_valueAt _ cellBottom z).trans ?_
    rw [vertex_zero_cellBottom, ← valueAt_precomp, hz]
  have ht : edgeEnd e = datumPoint q := by
    refine (map_valueAt _ cellBottom z).trans ?_
    rw [vertex_one_cellBottom, inBase, basePoint_collapse]
  have hfs := fun f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) ↦
    (map_vertexIndex_labelsIndex f 0 e).trans (congrArg _ hs)
  have hft := fun f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) ↦
    (map_vertexIndex_labelsIndex f 1 e).trans (congrArg _ ht)
  refine ⟨edgeClass e hs ht, ?_, ?_, ?_⟩
  · refine (map_edgeClass_label _ e hs ht).trans
      (edgeClass_degenerate (objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 0))
        (datumPoint q)) ?_ (objMap_segal_startPoint hu).symm rfl _ _)
    refine Eq.trans ?_ (map_valueAt (segalIndex 2 1 0) cellBottom z).symm
    rw [segal_zero_cellBottom, inBase, baseStrand_collapse, ← map_valueAt, ← map_valueAt]
    rfl
  · have hv : (G.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app _ e =
        valueAt (Sub.lift childEdge childPart mem_childPart_childEdge ≫
          Sub.homOfLE childPart_le_outerCell) z :=
      (map_valueAt (segalIndex 2 1 1) cellBottom z).trans
        (congrArg (valueAt · z) segal_one_cellBottom)
    exact ⟨_, _, (map_edgeClass_label _ e hs ht).trans (edgeClass_congr hv _ _)⟩
  · let t := valueAt cellTriangle z
    have t₂ : (G.map (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app _ t =
        (G.map (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1)).app _ e :=
      (map_valueAt _ cellTriangle z).trans
        ((congrArg (valueAt · z) side_two_cellTriangle).trans (map_valueAt _ cellBottom z).symm)
    have t₀ : (G.map (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app _ t = datumEdge q := by
      rw [map_valueAt, side_zero_cellTriangle, inBase, baseEdge_collapse]
    have t₁ : (G.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app _ t =
        valueAt (Sub.lift foldedEdge (outerBoundary 1) mem_outerBoundary_foldedEdge ≫
          Sub.homOfLE (outerBoundary_le_outerCell 1)) z :=
      (map_valueAt _ cellTriangle z).trans (congrArg (valueAt · z) side_one_cellTriangle)
    have hv : ∀ (t : (G.obj (Index.mk 1 2)) _⦋0⦌) (j j' : Fin 3) (i i' : Fin 2),
        SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.δ j =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ i' ≫ SimplexCategory.δ j' →
        (G.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app _
            ((G.map (vertexIndex 1 (SimplexCategory.δ j))).app _ t) =
          (G.map (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i'))).app _
            ((G.map (vertexIndex 1 (SimplexCategory.δ j'))).app _ t) := fun t j j' i i' h ↦ by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
        ← Functor.map_comp, vertexIndex_comp, vertexIndex_comp, h]
    have hcs : edgeStart (valueAt (Sub.lift foldedEdge (outerBoundary 1)
          mem_outerBoundary_foldedEdge ≫ Sub.homOfLE (outerBoundary_le_outerCell 1)) z) =
        objMap ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
          (SegalGamma.ofFun ![1, 1])) (valueAt startPoint u) := by
      rw [← t₁, ← hfs (SegalGamma.ofFun (m' := 1) ![1, 1]), ← t₂]
      exact hv t 1 2 0 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
    have hct : edgeEnd (valueAt (Sub.lift foldedEdge (outerBoundary 1)
          mem_outerBoundary_foldedEdge ≫ Sub.homOfLE (outerBoundary_le_outerCell 1)) z) =
        edgeEnd (datumEdge q) := by
      rw [← t₁, ← t₀]
      exact hv t 1 0 1 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
    refine ⟨hcs, hct, (congrArg (· ≫ datumHom q) (map_edgeClass_label _ e hs ht)).trans ?_⟩
    exact edgeClass_comp_of_triangle t t₂ t₀ t₁ (hfs _) (hft _) (edgeStart_datumEdge q) rfl hcs hct

/-- Over given data, the folded edge is a bijective function of the child. -/
theorem exists_bijective_classFold (hG : IsTarget G)
    (hq : IsUniversalArrow (levelsOf G) (datumHom q)) :
    ∃ F : (hoCat.mk (objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1))
            (valueAt startPoint u)) ⟶
          hoCat.mk (objMap ((Functor.curry.obj G).map (SegalGamma.segalMorphism 2 1))
            (datumPoint q))) →
        (hoCat.mk (objMap ((Functor.curry.obj G).map (X := (2 : ℕ)) (Y := (1 : ℕ))
            (SegalGamma.ofFun ![1, 1])) (valueAt startPoint u)) ⟶
          hoCat.mk (edgeEnd (datumEdge q))),
      Function.Bijective F ∧ ∀ z : (mapSpace (outerCell 1).toDiagram G) _⦋0⦌,
        (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G).app _ z = u →
          ∀ hs ht hs' ht',
            F (edgeClass (valueAt (Sub.lift childEdge childPart mem_childPart_childEdge ≫
                Sub.homOfLE childPart_le_outerCell) z) hs ht) =
              edgeClass (valueAt (Sub.lift foldedEdge (outerBoundary 1)
                mem_outerBoundary_foldedEdge ≫ Sub.homOfLE (outerBoundary_le_outerCell 1)) z)
                hs' ht' := by
  obtain ⟨F, hF, hF'⟩ := exists_bijective_fold hG.isSymmetricMonoidal hq
    (hoCat.mk (valueAt startPoint u)) (eqToIso (congrArg hoCat.mk (objMap_segal_startPoint hu)))
  refine ⟨F, hF, fun z hz hs ht hs' ht' ↦ ?_⟩
  obtain ⟨Φ, h₀, ⟨_, _, h₁⟩, _, _, h₂⟩ := exists_cellHom hu z hz
  exact (congrArg F h₁.symm).trans ((hF' Φ h₀).trans h₂)

end Over

/-- Restriction over a point is bijective on components when the arrow of the datum is
universal. -/
theorem bijective_mapπ₀_restriction (hG : IsTarget G)
    (q : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌)
    (hq : IsUniversalArrow (levelsOf G) (datumHom q))
    (u : (mapSpace startPart.toDiagram G) _⦋0⦌)
    (hu : (mapSpace.precomp baseToStart G).app _ u =
      (mapSpace.precomp (collapse 1 (LowerSet.Iic {Fin.last 1})) G).app _ q)
    {s : (Δ[0] : SSet.{0}) ⟶ mapSpace startPart.toDiagram G} (hs : s = SSet.const u)
    (r : pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G) s ⟶
      pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G) s)
    (hr : r ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell 1)) G) :
    Function.Bijective (SSet.mapπ₀ r) := by
  subst hs
  obtain ⟨cA, hcA, hcA'⟩ := exists_bijective_edgeClass hG isPushout_outerBoundary_edge u
    (endAt_foldedAttach hu).1 (endAt_foldedAttach hu).2
  obtain ⟨cC, hcC, hcC'⟩ := exists_bijective_edgeClass hG isPushout_childPart_edge u
    (endAt_childAttach hu).1 (endAt_childAttach hu).2
  obtain ⟨F, hF, hF'⟩ := exists_bijective_classFold hu hG hq
  obtain ⟨r', hr'⟩ : ∃ r' : pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G)
        (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) ⟶
      pullback (mapSpace.precomp (Sub.homOfLE startPart_le_childPart) G)
        (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _), r' ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (Sub.homOfLE childPart_le_outerCell) G :=
    ⟨pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp (Sub.homOfLE childPart_le_outerCell) G)
      (pullback.snd _ _) (by
        rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp, pullback.condition]),
      pullback.lift_fst _ _ _⟩
  have hb : Function.Bijective (SSet.mapπ₀ r') :=
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
      (MorphismProperty.of_isPullback (isPullback_restriction (Sub.homOfLE_comp _ _) hr')
        (hG.rlp _ isLocal_childPart)))).bijective_mapπ₀
  have key : cA ∘ SSet.mapπ₀ r = F ∘ cC ∘ SSet.mapπ₀ r' := by
    funext c
    obtain ⟨v, rfl⟩ := c.mk_surjective
    change cA (SSet.mapπ₀ r (SSet.π₀.mk v)) = F (cC (SSet.mapπ₀ r' (SSet.π₀.mk v)))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    obtain ⟨-, -, ⟨hs₁, ht₁, -⟩, hs₂, ht₂, -⟩ :=
      exists_cellHom hu _ (precomp_fst_app (Sub.homOfLE startPart_le_outerCell) u v)
    have eC := valueAt_restriction hr' (Sub.lift childEdge childPart mem_childPart_childEdge) v
    have eA := valueAt_restriction hr
      (Sub.lift foldedEdge (outerBoundary 1) mem_outerBoundary_foldedEdge) v
    rw [hcA' _ (eA ▸ hs₂) (eA ▸ ht₂), hcC' _ (eC ▸ hs₁) (eC ▸ ht₁), edgeClass_congr eA,
      edgeClass_congr eC]
    exact (hF' _ (precomp_fst_app (Sub.homOfLE startPart_le_outerCell) u v) _ _ _ _).symm
  exact (Function.Bijective.of_comp_iff' hcA _).1 (key ▸ hF.comp (hcC.comp hb))

/-- A pairing datum whose arrow is universal in every power is universal. -/
theorem isUniversalPairing_of_isUniversalArrow (hG : IsTarget G)
    (p : (mapSpace (outerCell 0).toDiagram G) _⦋0⦌)
    (h : ∀ L : SSet.{0}, IsUniversalArrow (levelsOf (G ⋙ ihom L))
      (datumHom ((mapSpace.postcomp _ (constPower G L)).app _ p))) :
    IsUniversalPairing p := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := Canon.kanComplex_point
  have hA : LowerSet.Iio (Finset.univ : Finset (Fin (1 + 1))) ≤ LowerSet.Iic Finset.univ :=
    fun U hU ↦ LowerSet.mem_Iic_iff.2 (LowerSet.mem_Iio_iff.1 hU).le
  have hL : LowerSet.Iic {Fin.last 1} ≤ LowerSet.Iio (Finset.univ : Finset (Fin (1 + 1))) :=
    fun U hU ↦ LowerSet.mem_Iio_iff.2 (lt_of_le_of_ne (Finset.subset_univ U) fun h ↦
      absurd (Finset.mem_singleton.1 (LowerSet.mem_Iic_iff.1 hU
        (h ▸ Finset.mem_univ (0 : Fin 2)))) (by decide))
  refine ⟨hL, hA, ?_⟩
  have := fibration_restrictOver (s := baseData 1 p) (hQ := isShape_outerPart 1) hG hL hA
  rw [SSet.rlp_monomorphisms]
  intro A₁ A₂ i hi
  obtain ⟨m⟩ := hi
  refine ⟨fun {v w} sq ↦ ?_⟩
  obtain ⟨l, hl, hl'⟩ := Canon.exists_lift_of_fibre v w sq.w (by
    let a : (Δ[0] : SSet.{0}) ⟶
        mapsOver (isShape_outerPart 1) (baseData 1 p) (LowerSet.Iio Finset.univ) hL :=
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) ≫ w
    let u := SSet.yonedaEquiv (a ≫ pullback.fst _ _ ≫
      mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G)
    have ha : a ≫ pullback.fst _ _ ≫
        mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G = SSet.const u :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const u).symm
    have hu : (mapSpace.precomp baseToStart G).app _ u =
        (mapSpace.precomp (collapse 1 (LowerSet.Iic {Fin.last 1})) G).app _ p := by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [show (a ≫ pullback.fst _ _ ≫
            mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G) ≫
              mapSpace.precomp baseToStart G =
          a ≫ pullback.fst _ _ ≫
            mapSpace.precomp (Sub.homOfLE ((isShape_outerPart 1).mono hL)) G from
          (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Canon.mapSpace.precomp_comp _ _ G).symm))),
        pullback.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (a ≫ pullback.snd _ _) (𝟙 _), Category.id_comp,
        SSet.yonedaEquiv_const]
    let r : pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G)
          (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) ⟶
        pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G)
          (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) :=
      pullback.lift (pullback.fst _ _ ≫
          mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell 1)) G) (pullback.snd _ _) (by
        rw [Category.assoc, ← Canon.mapSpace.precomp_comp, Sub.homOfLE_comp, pullback.condition])
    have sqr := isPullback_restriction (G := G) (Sub.homOfLE_comp _ _)
      (pullback.lift_fst _ _ _ : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell 1)) G)
    have hw : Canon.IsWeakEquivalence r := by
      refine isWeakEquivalence_restriction_of_powers (Z := G)
        (i := Sub.homOfLE startPart_le_outerBoundary) (i' := Sub.homOfLE startPart_le_outerCell)
        (s := SSet.const u) (Sub.homOfLE (outerBoundary_le_outerCell 1))
        (Sub.homOfLE_comp _ _) r (pullback.lift_fst _ _ _) fun L ↦ ?_
      intro rL hrL
      refine bijective_mapπ₀_restriction (hG.power L) _ (h L) _ ?_ (SSet.const_comp _ _) rL hrL
      have e := fun {X X' : Diagram} (f : X ⟶ X') (x : (mapSpace X' G) _⦋0⦌) ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (postcomp_comp_precomp f (constPower G L)) (op ⦋0⦌)) x
      refine (e baseToStart u).trans ?_
      refine (congrArg ((mapSpace.postcomp _ (constPower G L)).app (op ⦋0⦌)) hu).trans ?_
      exact (e (collapse 1 (LowerSet.Iic {Fin.last 1})) p).symm
    have := hG.fibration_precomp (Sub.homOfLE (outerBoundary_le_outerCell 1))
    have : Fibration r := (SSet.modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.of_isPullback (P := J.rlp) sqr
        ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
    have hk := hG.kanComplex
    have hkan : ∀ {X : Diagram} (f : startPart.toDiagram ⟶ X) [Mono f],
        SSet.KanComplex (pullback (mapSpace.precomp f G) (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)) :=
      fun f _ ↦ by
        have := hG.fibration_precomp f
        have := Canon.fibration_pullback_snd (mapSpace.precomp f G)
          (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _)
        exact isFibrant_of_fibration (pullback.snd _ _)
    have := hkan (Sub.homOfLE startPart_le_outerBoundary)
    have := hkan (Sub.homOfLE startPart_le_outerCell)
    let k : pullback (restrictOver (isShape_outerPart 1) (baseData 1 p) hL hA) a ⟶
        pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerCell) G)
          (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) :=
      pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
        rw [← ha, ← reassoc_of% (pullback.condition (f := restrictOver (isShape_outerPart 1)
          (baseData 1 p) hL hA) (g := a)), pullback.lift_fst_assoc, Category.assoc, Category.assoc,
          ← Canon.mapSpace.precomp_comp]
        rfl)
    let a' : (Δ[0] : SSet.{0}) ⟶
        pullback (mapSpace.precomp (Sub.homOfLE startPart_le_outerBoundary) G)
          (SSet.const u : (Δ[0] : SSet.{0}) ⟶ _) :=
      pullback.lift (a ≫ pullback.fst _ _) (𝟙 _) (by rw [Category.assoc, ha, Category.id_comp])
    have key : IsPullback k (pullback.snd _ _) r a' := by
      refine IsPullback.of_right ?_ ?_ sqr
      · rw [pullback.lift_fst, pullback.lift_fst]
        exact (IsPullback.of_hasPullback (restrictOver (isShape_outerPart 1) (baseData 1 p) hL hA)
          a).paste_horiz (isPullback_restrictOver hL hA)
      · apply pullback.hom_ext
        · simp only [k, r, a', Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          rw [← reassoc_of% (pullback.condition (f := restrictOver (isShape_outerPart 1)
            (baseData 1 p) hL hA) (g := a)), pullback.lift_fst]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact MorphismProperty.of_isPullback key (Canon.IsWeakEquivalence.rlp_of_fibration hw))
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

end CobordismLow.DimensionOne
