/-
The conditions on a generic structure, together.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedGenericity
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumBound

/-!
# The conditions on a generic structure

For the structures of a dense `G_δ` set of those split over a neighbourhood of the puncture three
conditions hold at once: no non-trivial simple curve has weight below one, the spaces of
tautological maps of index one and two are manifolds of that dimension, and at the maps of index
one the kernels of models centred at a curve move by translation.  In genus zero there is no map
of non-zero index.

## Main results

* `BorderedFloer.Strips.genus_pos_of_mem_tautMaps`: non-zero index needs positive genus.
* `BorderedFloer.Strips.exists_isGδ_dense_generic`: the conditions, together.
-/

open scoped Manifold Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A tautological map of non-zero index needs positive genus: in genus zero the symmetric
product is a point. -/
theorem genus_pos_of_mem_tautMaps {J : H.StructureFamily} {x y : H.Generator}
    {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hindex : H.embeddedIndex x y n ρs ≠ 0)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H J x y n ρs) : 0 < H.genus := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨z, z', hne⟩ := exists_ne_of_mem_tautMaps hindex hw
  obtain ⟨a, ha⟩ := SymmetricProductSpace.mk_surjective (w z)
  obtain ⟨a', ha'⟩ := SymmetricProductSpace.mk_surjective (w z')
  have : IsEmpty (Fin H.genus) := by rw [h0]; infer_instance
  exact hne (by rw [← ha, ← ha', Subsingleton.elim a a'])

variable {V : Set H.Surface}

/-- **Generic structures.**  For a dense `G_δ` set of the structures split over `V` the weights of
non-trivial simple curves are at least one, the spaces of tautological maps of index one and two
have charts at each map, and at those of index one the kernels move by translation. -/
theorem exists_isGδ_dense_generic {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧ ∀ K ∈ G,
      (∀ W : H.Surface → ℂ, IsAngularField H W →
        ∀ (a b : H.Generator) (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
          [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
          (u : X → H.Surface) (v : X → ℂ)
          (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
          (m : H.Surface → ℤ),
          IsSimpleCurve H (K.1 : H.StructureFamily) a b σ Pm Pp E u v →
          IsTautological H Pm Pp u v w → H.IsDomain u m → (∀ ρ ∈ σ, ρ.Nonempty) →
          (∃ q, u q ∉ a.1) → 1 ≤ levelWeight H W a b m σ Pm Pp v) ∧
      (∀ (x y : H.Generator) (n : H.Surface → ℤ)
        (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = 1 ∨ m = 2 →
        H.embeddedIndex x y n ρs = m →
        ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
          ∃ Θ : OpenPartialHomeomorph (tautMaps H (K.1 : H.StructureFamily) x y n ρs)
            (EuclideanSpace ℝ (Fin m)), w ∈ Θ.source) ∧
      ∀ (x y : H.Generator) (n : H.Surface → ℤ)
        (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex x y n ρs = 1 →
        ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs, MovesByTranslation
          (fun K' : H.structuresSplitOver V => tautMaps H (K'.1 : H.StructureFamily) x y n ρs)
          p K w := by
  have := baireSpace_structuresSplitOver (H := H) (V := V)
  obtain ⟨G₁, hG₁, hd₁, hgen⟩ := exists_isGδ_dense_levelWeight (H := H) hV hVc
  rcases Nat.eq_zero_or_pos H.genus with h0 | hg
  · exact ⟨G₁, hG₁, hd₁, fun K hK => ⟨hgen K hK,
      fun x y n ρs m hm hi w => absurd (genus_pos_of_mem_tautMaps
        (by rcases hm with rfl | rfl <;> simp [hi]) w.2) h0.le.not_gt,
      fun x y n ρs hi w hw => absurd (genus_pos_of_mem_tautMaps (by simp [hi]) hw) h0.le.not_gt⟩⟩
  obtain ⟨W, hW⟩ := Adjunction.exists_isAngularField H
  obtain ⟨G₂, hG₂, hd₂, hgood⟩ := exists_isGδ_dense_goodMaps hp hp' hV hVc hW hg
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, hd₁.inter_of_Gδ hG₁ hG₂ hd₂, fun K hK =>
    ⟨hgen K hK.1, fun x y n ρs m _ hi w => ?_, fun x y n ρs hi w hw => ?_⟩⟩
  · exact (hgood K hK.2 x y n ρs m hi w.1 w.2 n hi w.2).1
  · exact (hgood K hK.2 x y n ρs 1 (by simpa using hi) w hw n (by simpa using hi) hw).2 rfl

end BorderedFloer.Strips
