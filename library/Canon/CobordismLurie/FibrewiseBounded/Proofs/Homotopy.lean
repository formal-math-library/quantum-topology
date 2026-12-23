import Canon.CobordismLurie.FibrewiseBounded.Proofs.Calculus
import Canon.CobordismLurie.FibrewiseBounded.Proofs.GraphMap
import Canon.CobordismLurie.FibrewiseBounded.Proofs.Structure
import Canon.CobordismLurie.FibrewiseBounded.Proofs.Weighted
import Canon.CobordismLurie.FibrewiseBounded

/-!
# The inclusion of the uniformly bounded bordisms is a weak equivalence

The compression at time `1` sends a fibrewise bounded tuple to a uniformly bounded one.  The
compressions at the times given by values at the vertices join it to the identity, and they keep
uniform boundedness; so the inclusion has an inverse up to homotopy at every level.
-/

open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismLurie.Compression

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
variable {n d l l' m : ℕ} {k : Fin d → ℕ}

/-- A compressed tuple of fibrewise bounded bordisms is one. -/
theorem fib_property (w : Fin (l + 1) → ℝ) (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : FibStrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = graph w '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (graph w '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, pairwise_disjoint_support_graph w (inf_injective w) hdisj⟩
  obtain ⟨σ, hI, hG⟩ := h β
  obtain ⟨τ, hτI, hτG⟩ := exists_fibStrSimplex σ w
  exact ⟨τ, hτI.trans hI, by rw [hτG, hG]⟩

/-- A compressed tuple of uniformly bounded bordisms is one. -/
theorem bounded_property (w : Fin (l + 1) → ℝ) (p : StableStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = graph w '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (graph w '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, pairwise_disjoint_support_graph w (inf_injective w) hdisj⟩
  obtain ⟨σ, hI, hG⟩ := h β
  obtain ⟨σ', hσI, hσG⟩ := FibStrSimplex.exists_of_strSimplex σ
  have hM : σ'.M = σ.M := Total.toInf_injective.image_injective (by
    rw [← σ'.image_graphInf, hσG, σ.image_graphInf])
  obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex σ' w
    (isBounded_fst_image_total w (by rw [hM]; exact σ.isBounded))
  exact ⟨τ, hτI.trans (hσI.trans hI), by rw [hτG, hσG, hG]⟩

/-- A fibrewise bounded tuple compressed at time `1` is uniformly bounded. -/
theorem retract_property (p : FibStrTuple F E n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d k l,
        σ.I = p.1.1 ∧ σ.graphInf = graph (fun _ => 1) '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (graph (fun _ => 1) '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, pairwise_disjoint_support_graph _ (inf_injective _) hdisj⟩
  obtain ⟨σ, hI, hG⟩ := h β
  obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex σ _ (isBounded_fst_image_total_one σ.M)
  exact ⟨τ, hτI.trans hI, by rw [hτG, hG]⟩

/-- The compression of fibrewise bounded tuples. -/
noncomputable def fibTuple (w : Fin (l + 1) → ℝ) (p : FibStrTuple F E n d m k l) :
    FibStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => graph w '' p.1.2 β), fib_property w p⟩

/-- The compression of uniformly bounded tuples. -/
noncomputable def boundedTuple (w : Fin (l + 1) → ℝ) (p : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => graph w '' p.1.2 β), bounded_property w p⟩

/-- The compression at time `1` of fibrewise bounded tuples to uniformly bounded ones. -/
noncomputable def retract (p : FibStrTuple F E n d m k l) : StableStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => graph (fun _ => 1) '' p.1.2 β), retract_property p⟩

/-- Compressing fibrewise bounded tuples commutes with the spatial structure maps. -/
theorem fibTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (p : FibStrTuple F E n d m k l) :
    (fibTuple w p).spatial f = fibTuple (w ∘ f) (p.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => preimage_map_graph f w _))

/-- Compressing uniformly bounded tuples commutes with the spatial structure maps. -/
theorem boundedTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (p : StableStrTuple F E n d m k l) :
    (boundedTuple w p).spatial f = boundedTuple (w ∘ f) (p.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => preimage_map_graph f w _))

/-- The compression at time `1` commutes with the spatial structure maps. -/
theorem retract_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : FibStrTuple F E n d m k l) :
    (retract p).spatial f = retract (p.spatial f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => preimage_map_graph f _ _))

/-- With the value `0` at all vertices a fibrewise bounded tuple stays. -/
theorem fibTuple_zero (p : FibStrTuple F E n d m k l) : fibTuple (fun _ => 0) p = p :=
  Subtype.ext (Prod.ext rfl (funext fun _ => image_graph_zero _))

/-- With the value `0` at all vertices a uniformly bounded tuple stays. -/
theorem boundedTuple_zero (p : StableStrTuple F E n d m k l) : boundedTuple (fun _ => 0) p = p :=
  Subtype.ext (Prod.ext rfl (funext fun _ => image_graph_zero _))

/-- **The inclusion of the uniformly bounded into the fibrewise bounded bordisms is a weak
homotopy equivalence at every level of every value.** -/
theorem isWeakEquivalence_toFib_app (n d : ℕ) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((PBordStrGamma.toFib F E n d).app m).app K) :=
  isWeakEquivalence_of_weighted _
    { app := fun _ => TypeCat.ofHom retract
      naturality := fun _ _ f => by
        ext p : 3
        exact (retract_spatial f.unop.toOrderHom p).symm }
    (fun _ p w => boundedTuple w p)
    (fun f p w => boundedTuple_spatial f.unop.toOrderHom w p)
    (fun _ p => boundedTuple_zero p) (fun _ _ => rfl)
    (fun _ p w => fibTuple w p)
    (fun f p w => fibTuple_spatial f.unop.toOrderHom w p)
    (fun _ p => fibTuple_zero p) (fun _ _ => rfl)

end CobordismLurie.Compression
