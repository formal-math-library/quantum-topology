import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Snake

/-!
# The pairings that come from the diagram of lists are exact

A vertex of the maps out of the diagram of lists is a map of diagrams.  Its restriction along the
pairing of two points and a cap is, in the homotopy category of the target, the evaluation of an
exact pairing of the two points.

## Main results

* `CobordismLow.DimensionOne.exists_exactPairing_precomp_baseToList`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

open Lists

variable {X G : Diagram}

/-- The value of a map of diagrams after a map of levels, at a family. -/
theorem vertexNatTrans_map_familyVertex {m k : ℕ} {d : Index} (φ : (mapSpace listsDiagram G) _⦋0⦌)
    (u : Index.mk m k ⟶ d) (F : Family m k) :
    (G.map u).app (op ⦋0⦌) (((vertexNatTrans φ).app _).app (op ⦋0⦌) (familyVertex F)) =
      ((vertexNatTrans φ).app d).app (op ⦋0⦌)
        ((listsDiagram.map u).app (op ⦋0⦌) (familyVertex F)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((vertexNatTrans φ).naturality u) (op ⦋0⦌))
    (familyVertex F)).symm

/-- The pairing of the restriction at a corner is the value at its family. -/
theorem evalCorep_baseToList_eq {m k : ℕ} (f : corep (Index.mk m k) ⟶ dualBase) (F : Family m k)
    (h : f ≫ baseToList = corepAt (familyVertex F)) (φ : (mapSpace listsDiagram G) _⦋0⦌) :
    (Canon.mapSpace.precomp f G ≫ (Canon.mapSpace.evalCorep (Index.mk m k) G).hom).app (op ⦋0⦌)
        ((Canon.mapSpace.precomp baseToList G).app (op ⦋0⦌) φ) =
      ((vertexNatTrans φ).app _).app (op ⦋0⦌) (familyVertex F) := by
  refine Eq.trans ?_ ((evalCorep_precomp_eq_vertexNatTrans (f ≫ baseToList) φ).trans
    (congrArg (((vertexNatTrans φ).app _).app (op ⦋0⦌)) ?_))
  · rw [Canon.mapSpace.precomp_comp]
    rfl
  · rw [h, corepAt_app, CategoryTheory.Functor.map_id]
    rfl

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- An exact pairing with a given evaluation moves along equalities of its objects. -/
theorem exists_exactPairing_of_eq {x x' y y' : D} (hx : x' = x) (hy : y' = y)
    {e : x ⊗ y ⟶ 𝟙_ D} (h : ∃ p : ExactPairing y x, p.evaluation' = e)
    {e' : x' ⊗ y' ⟶ 𝟙_ D} (he : (eqToHom hx.symm ⊗ₘ eqToHom hy.symm) ≫ e' = e) :
    ∃ p : ExactPairing y' x', p.evaluation' = e' := by
  subst hx hy
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by simpa [← he] using hp⟩

/-- The restriction along the pairing of a map out of the diagram of lists is the evaluation of
an exact pairing, for every symmetric monoidal structure read off the target. -/
theorem exists_exactPairing_precomp_baseToList (hG : IsSymmetricMonoidal (levelsOf G))
    [MonoidalCategory (hoCat ((levelsOf G).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((levelsOf G).obj (1 : ℕ)))]
    (h : InducedComparisons (n := 0) (levelsOf G)) (φ : (mapSpace listsDiagram G) _⦋0⦌)
    (υ : 𝟙_ (hoCat ((levelsOf G).obj (1 : ℕ))) ≅
      (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).obj
        (hoCat.mk (X := (levelsOf G).obj (0 : ℕ))
          (pairingUnit ((Canon.mapSpace.precomp baseToList G).app (op ⦋0⦌) φ)))) :
    let T := hoCat.mk (X := (levelsOf G).obj (2 : ℕ))
      (pairingPoints ((Canon.mapSpace.precomp baseToList G).app (op ⦋0⦌) φ))
    ∃ q : ExactPairing ((hoLabels (levelsOf G) Labels.pr₁).obj T)
        ((hoLabels (levelsOf G) Labels.pr₀).obj T),
      q.evaluation' = h.tensorIso.hom.app T ≫
        pairingHom ((Canon.mapSpace.precomp baseToList G).app (op ⦋0⦌) φ) ≫ υ.inv := by
  intro T
  let p := (Canon.mapSpace.precomp baseToList G).app (op ⦋0⦌) φ
  let z : listsGamma ⟶ levelsOf G := Functor.curry.map (vertexNatTrans φ)
  have hpts : pairingPoints p = familyObj z (capPoints posName_ne_negName) :=
    evalCorep_baseToList_eq _ _ points_baseToList φ
  have hunit : pairingUnit p = familyObj z noPoint :=
    evalCorep_baseToList_eq _ _ unit_baseToList φ
  have hT : T = pointClass z (capPoints posName_ne_negName) := congrArg hoCat.mk hpts
  have hcap : levelEdge (pairingArrow p) = familyCell z (capFamily posName_ne_negName) := by
    refine (congrArg ((G.map arrowLevel).app (op ⦋0⦌))
      (evalCorep_baseToList_eq _ _ arrow_baseToList φ)).trans
        ((vertexNatTrans_map_familyVertex φ arrowLevel _).trans ?_)
    refine congrArg (((vertexNatTrans φ).app _).app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
    exact (congrArg (fun ψ => (capFamily posName_ne_negName).pull ψ _) (labelMap_id _)).trans
      Family.pull_id
  have hU : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).obj
      (hoCat.mk (X := (levelsOf G).obj (0 : ℕ)) (pairingUnit p)) =
        pointClass z (Family.empty 1 0) := by
    rw [hunit]
    refine (hoMap_obj_pointClass z _ noPoint).trans (congrArg (pointClass z) ?_)
    exact Family.pull_empty _ _
  refine exists_exactPairing_of_eq
    ((congrArg (hoLabels (levelsOf G) Labels.pr₀).obj hT).trans
      ((hoMap_obj_pointClass z Labels.pr₀ _).trans (congrArg (pointClass z) capPoints_first)))
    ((congrArg (hoLabels (levelsOf G) Labels.pr₁).obj hT).trans
      ((hoMap_obj_pointClass z Labels.pr₁ _).trans (congrArg (pointClass z) capPoints_second)))
    (exists_exactPairing_cap hG h z (υ ≪≫ eqToIso hU)) ?_
  have hF : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T =
      pointClass z ((capPoints posName_ne_negName).pull (Lists.labelMap gammaFold) OrderHom.id) :=
    (congrArg (hoLabels (levelsOf G) gammaFold).obj hT).trans
      (hoMap_obj_pointClass z gammaFold _)
  have hhom : pairingHom p = eqToHom hF ≫
      arrowClass z (capFamily posName_ne_negName) capFamily_face_one capFamily_face_zero ≫
        eqToHom hU.symm := by
    refine (hoCat.homOfEdge_eq_eqToHom_comp _ (hoCat.mk_bijective.1 hF)
      (hoCat.mk_bijective.1 hU) _ _ _ (hcap ▸ edgeSource_familyCell z capFamily_face_one)
      (hcap ▸ edgeTarget_familyCell z capFamily_face_zero)).trans ?_
    rw [hoCat.homOfEdge_congr _ hcap _ _ (edgeSource_familyCell z capFamily_face_one)
      (edgeTarget_familyCell z capFamily_face_zero)]
    rfl
  rw [hhom, NatTrans.congr h.tensorIso.hom hT]
  simp [capPairing, tensorHom_comp_tensorHom_assoc, eqToHom_map]

end CobordismLow.DimensionOne
