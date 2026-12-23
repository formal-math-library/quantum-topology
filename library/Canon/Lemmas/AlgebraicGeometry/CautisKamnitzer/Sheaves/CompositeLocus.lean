/-
The ideals of composed incidence loci over the chart diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.CechFinite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.LocusIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeIdeal

/-!
# The ideals of composed incidence loci over the chart diagrams

Let two relations have a composite in which the middle chain is determined and exists.  Over every
pair of intersections of charts of the outer chains there are functions, one for each chart of the
middle chains, which generate the unit ideal with that of the composite, and over an intersection of
middle charts the sum of the pulled back ideals of the two loci is that of the composite with their
product inverted.

## Main results

* `CautisKamnitzer.exists_rel_compositeLocusIdeal`: a composable triple over the quotient.
* `CautisKamnitzer.exists_compositeCover`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  (Rel₁ : ChainRelation N a N b) (Rel₂ : ChainRelation N b N c) (Rel₃ : ChainRelation N a N c)

/-- The ideal of the composable triples over the chart diagrams. -/
abbrev compositeLocusIdeal (U : ChartSet b × ChartSet a × ChartSet c) :=
  compositeIdeal (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w)
    (locusIdeal ha hb Rel₁) (locusIdeal hb hc Rel₂) U

/-- Pairs related by a relation of this kind are those killing an ideal. -/
def IsClosedRelation {n m : ℕ} (Rel : ChainRelation N n N m) : Prop :=
  ∀ (A : Type) [CommRing A] (K : Chain A N n) (L : Chain A N m) (s : Frame N n) (t : Frame N m),
    K.IsFramedBy s → L.IsFramedBy t → ∃ I : Ideal A,
      ∀ (B : Type) [CommRing B] (φ : A →+* B),
        (∀ x ∈ I, φ x = 0) ↔ Rel B (K.map φ) (L.map φ)

variable {Rel₁ Rel₂ Rel₃}

/-- A point killing the ideal of the composable triples gives one. -/
theorem exists_rel_compositeLocusIdeal (hex₁ : IsClosedRelation Rel₁)
    (hex₂ : IsClosedRelation Rel₂) (U : ChartSet b × ChartSet a × ChartSet c) {C : Type}
    [CommRing C] [Algebra ℂ C]
    (θ : chartOverlap hb U.1 ⊗[ℂ] (chartOverlap ha U.2.1 ⊗[ℂ] chartOverlap hc U.2.2) →ₐ[ℂ] C)
    (hθ : ∀ x ∈ compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ U, θ x = 0) :
    ∃ (M : Chain C N a) (L : Chain C N c),
      Rel₁ C M ((chartChain hb U.1).map (θ.comp Algebra.TensorProduct.includeLeft).toRingHom) ∧
        Rel₂ C ((chartChain hb U.1).map (θ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          L := by
  have h := (forall_mem_tripleIdeal_iff (M₀ := chartChain ha U.2.1) (K₀ := chartChain hb U.1)
    (L₀ := chartChain hc U.2.2) (fun A _ _ φ => forall_mem_locusIdeal_iff hex₁ (U.2.1, U.1) φ)
    (fun A _ _ φ => forall_mem_locusIdeal_iff hex₂ (U.1, U.2.2) φ) θ).1 hθ
  exact ⟨_, _, h.1, h.2⟩

/-- **A determined middle chain cuts the outer locus into pieces over the middle charts**, and
these cover it. -/
theorem exists_compositeCover (hex₁ : IsClosedRelation Rel₁) (hex₂ : IsClosedRelation Rel₂)
    (hex₃ : IsClosedRelation Rel₃) (hnat₁ : Rel₁.IsNatural) (hnat₂ : Rel₂.IsNatural)
    (hcomp : ∀ (A : Type) [CommRing A] (M : Chain A N a) (K : Chain A N b) (L : Chain A N c),
      Rel₁ A M K → Rel₂ A K L → Rel₃ A M L)
    (huniq : ∀ (A : Type) [CommRing A] (M : Chain A N a) (K K' : Chain A N b) (L : Chain A N c),
      Rel₁ A M K → Rel₂ A K L → Rel₁ A M K' → Rel₂ A K' L → K = K')
    (hlift : ∀ (A : Type) [CommRing A] (M : Chain A N a) (L : Chain A N c) (v : Fin a → Fin 2)
      (v' : Fin c → Fin 2), M.IsFramedBy (wordFrame ha v) → L.IsFramedBy (wordFrame hc v') →
        Rel₃ A M L → ∃ K : Chain A N b, Rel₁ A M K ∧ Rel₂ A K L ∧ ∃ s, K.IsFramedBy s)
    (V : ChartSet a × ChartSet c) :
    ∃ g : (Fin b → Fin 2) → ((chartDiagram ha d w).prod (chartDiagram hc d w)).ring V,
      Ideal.span (Set.range g) ⊔ locusIdeal ha hc Rel₃ V = ⊤ ∧ ∀ T : ChartSet b,
        IsAwayPiece (sndRing (chartDiagram hb d w)
            ((chartDiagram ha d w).prod (chartDiagram hc d w)) V T)
          (locusIdeal ha hc Rel₃ V) (∏ v ∈ T.1, g v)
          (compositeLocusIdeal ha hb hc d w Rel₁ Rel₂ (T, V)) := by
  classical
  obtain ⟨v, hv⟩ := V.1.2
  obtain ⟨v', hv'⟩ := V.2.2
  obtain ⟨g, hspan, hg⟩ := exists_tripleCover (Rel₁ := Rel₁) (Rel₂ := Rel₂)
    (isUniversalFor_chartChain ha V.1) (isUniversalFor_chartChain hc V.2)
    (fun A _ _ φ => forall_mem_locusIdeal_iff hex₃ V φ) hb hnat₁ hnat₂ hcomp huniq
    fun A _ M L hM hL => hlift A M L v v' (hM _ (Finset.mem_image_of_mem _ hv))
      (hL _ (Finset.mem_image_of_mem _ hv'))
  refine ⟨fun u => g (wordFrame hb u), ?_, fun T => ?_⟩
  · refine top_le_iff.1 (hspan ▸ sup_le_sup_right (Ideal.span_mono ?_) _)
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨fun k : Fin b => u k, congrArg g (wordFrame_restrict hb u)⟩
  · have h := hg (chartOverlap hb T) (chartChain hb T) (chartFrames hb T)
      (locusIdeal ha hb Rel₁ (V.1, T)) (locusIdeal hb hc Rel₂ (T, V.2))
      (isUniversalFor_chartChain hb T) (fun A _ _ φ => forall_mem_locusIdeal_iff hex₁ (V.1, T) φ)
      fun A _ _ φ => forall_mem_locusIdeal_iff hex₂ (T, V.2) φ
    rw [show ∏ t ∈ chartFrames hb T, g t = ∏ u ∈ T.1, g (wordFrame hb u) from
      Finset.prod_image fun u _ u' _ h => wordFrame_injective hb h] at h
    exact h

end CautisKamnitzer

end
