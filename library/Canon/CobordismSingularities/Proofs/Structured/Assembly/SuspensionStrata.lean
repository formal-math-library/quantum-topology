import Canon.CobordismSingularities.Collar.Proofs.EncodeProduct
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SuspensionConfig
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SuspensionGraphs
import Canon.CobordismSingularities.Structured.ProductGraphs

/-!
# The configuration of a suspended bordism

A simplex of the suspension of the bordisms with free boundary is a morphism to the cell of the
looped directions and a bordism in the other directions.  Its configuration of the point is the
encoded bordism of the point datum of this bordism put at the time `1/2` of the looped directions,
over the intervals selected along the morphism.

## Main results

* `CobordismSingularities.Structured.exists_pointTuple_suspensionConfig`: the configuration.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (frontGraph pointGraphs pointShape sourceSub)
open CobordismSingularities.Looping (halfEndDatum restrictIndex shiftPlace towerValue
  towerMorphism suspensionIso sourceTower)
open CobordismSingularities.Test (unlabel)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k d : ℕ}

/-- A change of name of a multi-index keeps the values of morphisms into it. -/
theorem comp_eqToHom_val {M : ℕ} {c t t' : Fin M → SimplexCategory} (φ : c ⟶ t) (h : t = t')
    (i : Fin M) (x : Fin ((c i).len + 1)) :
    (((φ ≫ eqToHom h) i).toOrderHom x : ℕ) = ((φ i).toOrderHom x : ℕ) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- A simplex of a product is the image of its preimage under an isomorphism that ends in a change
of names. -/
theorem val_eq_of_iso {M : ℕ} {c c' : Fin M → SimplexCategory} {B : UnitPart c} {B' : UnitPart c'}
    {F F' D₀ : Local.Diagram M} (ι : D₀ ≅ pointedProduct B F) (u : c ≅ c')
    (hu : ∀ ⦃l : Fin M → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ u.hom) ↔ B.Mem φ) (e : F ≅ F')
    (X : Local.Index M) (L : SimplexCategoryᵒᵖ) (p : ((pointedProduct B' F').obj X).obj L) :
    p.1 =
      (((ι.hom.app X).app L
          (((ι ≪≫ Looping.pointedProductIso u hu e).inv.app X).app L p)).1.1 ≫ u.hom,
        (e.hom.app X).app L ((ι.hom.app X).app L
          (((ι ≪≫ Looping.pointedProductIso u hu e).inv.app X).app L p)).1.2) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (ι ≪≫ Looping.pointedProductIso u hu e).inv_hom_id X) L) p
  exact (congrArg Subtype.val h).symm

/-- Reading the directions along another name keeps intervals and graphs. -/
theorem transport_directions {M : ℕ} {σ σ' : Fin (d + 1) → Fin M} (hσ : σ = σ')
    (X : Local.Index M) (L : SimplexCategoryᵒᵖ)
    (v : ((restrictIndex σ ⋙ Functor.uncurry.obj (halfEndDatum d).bord).obj X).obj L) :
    (∀ β, (((eqToHom (congrArg (fun σ => restrictIndex σ ⋙
        Functor.uncurry.obj (halfEndDatum d).bord) hσ)).app X).app L v).1.2 0 β = v.1.2 0 β) ∧
      ∀ P : ∀ i : Fin M, IntSimplex (X.2.unop i).len L.unop.len,
        (∀ j, P (σ j) = v.1.1 j) → ∀ j, P (σ' j) = (((eqToHom (congrArg (fun σ =>
          restrictIndex σ ⋙ Functor.uncurry.obj (halfEndDatum d).bord) hσ)).app X).app L v).1.1 j
    := by
  subst hσ
  exact ⟨fun β => rfl, fun P h => h⟩

/-- A change of name of the dimension keeps the intervals and renames the graphs. -/
theorem sourceSub_eqToHom {j j' N : ℕ} (h : j = j') (X : Local.Index N) (L : SimplexCategoryᵒᵖ)
    (q : ((sourceSub j N).toDiagram.obj X).obj L) :
    ((((eqToHom (congrArg (fun j => (sourceSub j N).toDiagram) h)).app X).app L q).1.1.1.1 =
        q.1.1.1.1) ∧
      ∀ β, (((eqToHom (congrArg (fun j => (sourceSub j N).toDiagram) h)).app X).app L q).1.1.1.2 β =
        h ▸ q.1.1.1.2 β := by
  subst h
  exact ⟨rfl, fun β => rfl⟩

/-- In the looped directions the intervals of a link over a parameter are the ends. -/
theorem linkIntervalsOver_reindex {q l : ℕ} (i : Fin n) (hi : (i : ℕ) < k)
    (g : Fin (q + 1) →o Fin ((morphismIndex n k i).len + 1)) (x : Fin (q + 1)) (s : ExtSimplex l) :
    ((StructuredSingularityDatum.linkIntervalsOver n k l i).reindex g).a x s =
        (if (g x : ℕ) = 0 then 0 else 3 / 4) ∧
      ((StructuredSingularityDatum.linkIntervalsOver n k l i).reindex g).b x s =
        (if (g x : ℕ) = 0 then 1 / 4 else 1) := by
  unfold StructuredSingularityDatum.linkIntervalsOver linkIntervals
  rw [if_pos hi]
  exact ⟨rfl, rfl⟩

/-- **The configuration of a suspended bordism**: the encoded bordism of the point datum of the
bordism at the time `1/2` of the looped directions. -/
theorem exists_pointTuple_suspensionConfig (hn : n = d + 1 + k) (e : k + (d + 1) = n)
    (hd : d = n - (k + 1)) (hk : k + 1 ≤ n) (X : Local.Index n) (L : SimplexCategoryᵒᵖ)
    (p : ((boundaryDiagram d e).obj X).obj L) :
    ∃ P : (pointShape n k).Tuple X.1 (fun i => (X.2.unop i).len) L.unop.len,
      (((suspensionConfig hn e).app X).app L p).1 =
        CobordismSingularities.Excision.encodeFields (a := L.unop) hk P ∧
      (∀ i : Fin n, (i : ℕ) < k →
        P.1.1 i = (StructuredSingularityDatum.linkIntervalsOver n k L.unop.len i).reindex
          (p.1.1 i).toOrderHom) ∧
      (∀ q : Fin (d + 1), P.1.1 (lastDirection e q) = p.1.2.1.1 q) ∧
      ∀ j β, P.1.2 j β = pointGraphs n k
        (hd ▸ (frontGraph e '' (unlabel '' p.1.2.1.2 0 β) ∩
          {z | z.1.1.2 ∈ boxFamily P.1.1})) j := by
  subst hn
  let A := Functor.uncurry.obj (halfEndDatum d).bord
  let q := ((suspensionIso e A).inv.app X).app L p
  have hσ : shiftPlace (d + 1) k = lastDirection e := Looping.shiftPlace_eq_lastDirection e
  have hp : p.1 = (towerMorphism q ≫ eqToHom (Looping.towerIndex_morphismIndex_zero (d + 1) k),
      ((eqToHom (congrArg (fun σ => restrictIndex σ ⋙ A) hσ)).app X).app L (towerValue q)) :=
    val_eq_of_iso (Looping.iterSuspProductIso A k)
      (eqToIso (Looping.towerIndex_morphismIndex_zero (d + 1) k))
      (Looping.mem_looped_towerIndex (d + 1) k)
      (eqToIso (Looping.restrictIndex_shiftPlace_comp e A)) X L p
  have hφ : p.1.1 = towerMorphism q ≫ eqToHom (Looping.towerIndex_morphismIndex_zero (d + 1) k) :=
    congrArg Prod.fst hp
  have hv : p.1.2 = ((eqToHom (congrArg (fun σ => restrictIndex σ ⋙ A) hσ)).app X).app L
      (towerValue q) := congrArg Prod.snd hp
  obtain ⟨hg₀, hI₀⟩ := transport_directions hσ X L (towerValue q)
  obtain ⟨h₁, h₂⟩ := Looping.sourceTower_intervals k X L q
  obtain ⟨hI, hG⟩ := sourceSub_eqToHom hd X L (((sourceTower d k).app X).app L q)
  refine ⟨((Collar.pointBordHom hk).app X).app L
    (((eqToHom (congrArg (fun j => (sourceSub j (d + 1 + k)).toDiagram) hd)).app X).app L
      (((sourceTower d k).app X).app L q)), rfl, fun i hi => ?_, fun j => ?_, fun j β => ?_⟩
  · suffices h : ∀ x s,
        _ = ((StructuredSingularityDatum.linkIntervalsOver (d + 1 + k) k L.unop.len i).reindex
          (p.1.1 i).toOrderHom).a x s ∧
        _ = ((StructuredSingularityDatum.linkIntervalsOver (d + 1 + k) k L.unop.len i).reindex
          (p.1.1 i).toOrderHom).b x s from
      (congrFun hI i).trans
        (IntSimplex.ext (funext₂ fun x s => (h x s).1) (funext₂ fun x s => (h x s).2))
    intro x s
    obtain ⟨ha, hb⟩ := h₂ i hi x s
    obtain ⟨ha', hb'⟩ := linkIntervalsOver_reindex (l := L.unop.len) i hi (p.1.1 i).toOrderHom x s
    have e' : ((p.1.1 i).toOrderHom x : ℕ) = ((towerMorphism q i).toOrderHom x : ℕ) := by
      rw [hφ]
      exact comp_eqToHom_val _ _ i x
    rw [ha, hb, ha', hb', e']
    exact ⟨rfl, rfl⟩
  · refine (congrFun hI _).trans ?_
    rw [hv]
    exact hI₀ _ h₁ j
  · show pointGraphs _ k _ j = _
    refine congrArg (fun GW => pointGraphs _ k GW j) ((hG β).trans ?_)
    congr 1
    rw [Looping.sourceTower_graphs k X L q β]
    exact congrArg₂ (fun G B => frontGraph e '' (unlabel '' G) ∩ {z | z.1.1.2 ∈ boxFamily B})
      (((congrArg (fun v => v.1.2 0 β) hv).trans (hg₀ β)).symm) hI.symm

end CobordismSingularities.Structured
