import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Margins
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Marks

/-!
# Margins are natural in the simplices

The centres of a face of a family are those of the family over it, so sections of centres are
natural in the simplices, and then so are the margins: they form margins of a map of simplicial
sets into families with Morse centres.

## Main results

* `CobordismGeneral.Generation.exists_natural_centres`: natural sections of centres.
* `CobordismGeneral.Generation.allowsMargin_reindex_iff`: a face has the margins of the family.
* `CobordismGeneral.Generation.morseMargins`: the margins of a map into such families.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Sites (familyOf)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

variable {n m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a b : SimplexCategory}

section Centres

variable {D : FieldType (n + 1)} (σ : StructuredFamily (fieldStructure D) m k₀ a) (f : b ⟶ a)

/-- The points of a face are those of the family over them. -/
theorem mem_total_reindex_iff (e : Ambient (n + 1)) (t : Canon.TopologicalSimplex b.len) :
    (e, t) ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total ↔
      (e, Canon.TopologicalSimplex.map f t) ∈ σ.family.total := by
  refine ⟨fun h ↦ (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f).mem_total _ h,
    fun h ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
  exact (σ.reindex some (fun _ ↦ OrderHom.id) f).family.mem_total_of_mem_part
    ((σ.family.mem_reindex_part (fun _ ↦ OrderHom.id) f).2
      ⟨(σ.family.isBordismFamily γ).mem_box _ hγ, hγ⟩)

/-- A face has the tangent spaces of the family. -/
theorem verticalTangent_reindex {e : Ambient (n + 1)} {t : Canon.TopologicalSimplex b.len}
    (he : (e, t) ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total) :
    verticalTangent (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total (e, t) =
      verticalTangent σ.family.total (e, Canon.TopologicalSimplex.map f t) :=
  (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f).verticalTangent_eq he

/-- The centres of a face are those of the family over them. -/
theorem isCentre_reindex_iff (e : Ambient (n + 1)) (t : Canon.TopologicalSimplex b.len) :
    IsCentre (σ.reindex some (fun _ ↦ OrderHom.id) f) e t ↔
      IsCentre σ e (Canon.TopologicalSimplex.map f t) :=
  ⟨fun h ↦ ⟨(mem_total_reindex_iff σ f e t).1 h.1, verticalTangent_reindex σ f h.1 ▸ h.2⟩,
    fun h ↦ ⟨(mem_total_reindex_iff σ f e t).2 h.1,
      (verticalTangent_reindex σ f ((mem_total_reindex_iff σ f e t).2 h.1)).symm ▸ h.2⟩⟩

/-- So are its fold points. -/
theorem isFoldPoint_reindex_iff (k : ℕ) (e : Ambient (n + 1))
    (t : Canon.TopologicalSimplex b.len) :
    IsFoldPoint (σ.reindex some (fun _ ↦ OrderHom.id) f) t k e ↔
      IsFoldPoint σ (Canon.TopologicalSimplex.map f t) k e :=
  ⟨fun h ↦ ⟨(mem_total_reindex_iff σ f e t).1 h.1, verticalTangent_reindex σ f h.1 ▸ h.2⟩,
    fun h ↦ ⟨(mem_total_reindex_iff σ f e t).2 h.1,
      (verticalTangent_reindex σ f ((mem_total_reindex_iff σ f e t).2 h.1)).symm ▸ h.2⟩⟩

/-- A map into families with one centre in each member has natural sections of centres. -/
theorem exists_natural_centres {d : Local.Index (n + 1)} {K : SSet.{0}}
    (τ : K ⟶ (fieldBord D).obj d)
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      ∃ c : Canon.TopologicalSimplex L.unop.len → Ambient (n + 1), Continuous c ∧
        ∀ q : Point (n + 1) L.unop.len, IsCentre (familyOf τ x) q.1 q.2 ↔ q.1 = c q.2) :
    ∃ c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
        C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)),
      (∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) (q : Point (n + 1) L.unop.len),
        IsCentre (familyOf τ x) q.1 q.2 ↔ q.1 = c x q.2) ∧
      ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) t,
        c (K.map f x) t = c x (Canon.TopologicalSimplex.map f.unop t) := by
  choose c hcont hc using h
  refine ⟨fun L x ↦ ⟨c x, hcont x⟩, hc, fun L L' f x t ↦ ?_⟩
  have hτ : familyOf τ (K.map f x) = (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) f.unop :=
    NatTrans.naturality_apply τ f x
  refine (hc x (c (K.map f x) t, Canon.TopologicalSimplex.map f.unop t)).1 ?_
  rw [← isCentre_reindex_iff, ← hτ]
  exact (hc (K.map f x) (c (K.map f x) t, t)).2 rfl

end Centres

section Margins

variable (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a) (f : b ⟶ a) {k : ℕ}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}
  {c' : Canon.TopologicalSimplex b.len → Ambient (n + 1)}

/-- **A face has the margins of the family.** -/
theorem allowsMargin_reindex_iff (h : HasMorseCentre σ c k)
    (h' : HasMorseCentre (σ.reindex some (fun _ ↦ OrderHom.id) f) c' k)
    {t : Canon.TopologicalSimplex b.len} (hc : c' t = c (Canon.TopologicalSimplex.map f t))
    (ρ : ℝ) :
    AllowsMargin (σ.reindex some (fun _ ↦ OrderHom.id) f) c' k t ρ ↔
      AllowsMargin σ c k (Canon.TopologicalSimplex.map f t) ρ := by
  set τ := σ.reindex some (fun _ ↦ OrderHom.id) f
  have hp : Stage.IsPiece 0 σ τ (Canon.TopologicalSimplex.map f) :=
    Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f
  have hall : ∀ e, (e, Canon.TopologicalSimplex.map f t) ∈ σ.family.total →
      (e, t) ∈ τ.family.total := fun e he ↦ (mem_total_reindex_iff σ f e t).2 he
  have hσ := h.isPatchedAround
  refine and_congr (allowsRowScale_congr (hσ.heightAt_piece hp h'.isPatchedAround hc hall)
    (T := timedAt σ c k) (T' := timedAt τ c' k)
    (fun y ↦ funext fun j ↦ congrFun (hσ.lowerAt_piece hp h'.isPatchedAround hc hall y) j)
    (hσ.mem_coordDomain_piece_iff hp h'.isPatchedAround hc hall) ?_ ρ) ?_
  · show 1 + zoomBound τ c' k t = 1 + zoomBound σ c k _
    unfold zoomBound
    rw [hc]
    rfl
  · unfold AllowsRows zoomedRows
    rw [hc]
    refine forall₂_congr fun x _ ↦ exists_congr fun e ↦ ?_
    rw [isFoldPoint_reindex_iff σ f]
    rfl

variable {d : Local.Index (n + 1)} {K : SSet.{0}}
  (τ : K ⟶ (fieldBord (labelType (n + 1))).obj d) (k : ℕ)
  (c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    C(Canon.TopologicalSimplex L.unop.len, Ambient (n + 1)))
  (hM : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), HasMorseCentre (familyOf τ x) (c x) k)
  (hcnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (g : L ⟶ L') (x : K.obj L) t,
    c (K.map g x) t = c x (Canon.TopologicalSimplex.map g.unop t))

/-- **The margins of a map into families with Morse centres.** -/
def morseMargins : CobordismLow.Sites.Margins K where
  Allows _ x s r := AllowsMargin (familyOf τ x) (c x) k s r
  map_iff L L' g x s r := by
    have hτ : familyOf τ (K.map g x) = (familyOf τ x).reindex some (fun _ ↦ OrderHom.id) g.unop :=
      NatTrans.naturality_apply τ g x
    rw [hτ]
    exact allowsMargin_reindex_iff _ g.unop (hM x) (hτ ▸ hM (K.map g x)) (hcnat g x s) r
  isOpen _ x := (hM x).isOpen_allowsMargin
  ordConnected _ x s := (hM x).ordConnected_allowsMargin s
  exists_allows _ x s := (hM x).exists_allowsMargin s

end Margins

end CobordismGeneral.Generation
