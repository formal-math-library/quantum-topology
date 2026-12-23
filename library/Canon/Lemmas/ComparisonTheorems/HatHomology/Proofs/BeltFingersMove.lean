/-
Moving the upper circles of a diagram and of an added pair.
-/
import Canon.Lemmas.FloerAnalysis.BP.AddPair
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Moving the upper circles of a pair

A diffeomorphism of the surface of a diagram that fixes the basepoints carries the upper circles of
the diagram, and that of an added pair, to upper circles of another diagram and another pair.

## Main results

* `ComparisonTheorems.HatHomology.exists_movedPair`: the moved pair.
-/

open Set Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy HeegaardFloer Manifold3

variable {D : PointedDiagram}

/-- Components with one basepoint each are carried along by a homeomorphism that fixes the
basepoints. -/
theorem existsUnique_mem_component_image {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X) {A : Set X}
    {k : ℕ} {w : Fin k → X} (hw : ∀ m, e (w m) = w m)
    (h : ∀ q ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ q) :
    ∀ q ∉ e '' A, ∃! m, w m ∈ connectedComponentIn (e '' A)ᶜ q := by
  intro q hq
  obtain ⟨x, rfl⟩ := e.surjective q
  have hx : x ∉ A := fun hx => hq (mem_image_of_mem e hx)
  have hc : connectedComponentIn (e '' A)ᶜ (e x) = e '' connectedComponentIn Aᶜ x := by
    rw [e.image_connectedComponentIn (mem_compl hx), e.image_compl]
  have hm : ∀ m, w m ∈ connectedComponentIn (e '' A)ᶜ (e x) ↔ w m ∈ connectedComponentIn Aᶜ x :=
    fun m => by
      rw [hc]
      nth_rw 1 [← hw m]
      exact e.injective.mem_set_image
  simpa only [hm] using h x hx

/-- **The moved pair.**  A diffeomorphism that fixes the basepoints moves the upper circles of a
diagram and that of a pair to those of another diagram and another pair, if they still cross the
lower circles and miss the new one. -/
theorem exists_movedPair (P : PairData D) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    {c : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses D.lower c) (hce : ∀ j, range (c j) = e '' range (D.upper j))
    (hp : e P.p = P.p) (hw : ∀ m, e (D.w m) = D.w m)
    (ha : ∀ j, Disjoint (range P.a) (range (c j)))
    (hab : ∀ s t, P.a s = (e ∘ P.b) t →
      (conj (velocity P.a s) * velocity (e ∘ P.b) t).im ≠ 0)
    (hlb : ∀ i s t, D.lower i s = (e ∘ P.b) t →
      (conj (velocity (D.lower i) s) * velocity (e ∘ P.b) t).im ≠ 0) :
    ∃ P' : PairData (withCircles (isDiagramFamily_lower D) hc hx),
      P'.a = P.a ∧ P'.b = e ∘ P.b ∧ P'.p = P.p := by
  have hcU : ⋃ j, range (c j) = e '' ⋃ j, range (D.upper j) := by
    rw [image_iUnion]
    exact iUnion_congr hce
  have hbr : range (e ∘ P.b) = e '' range P.b := range_comp e P.b
  have hpn := P.p_notMem
  simp only [mem_union, not_or] at hpn
  have hfix : ∀ {x : D.Surface} {T : Set D.Surface}, e x = x → x ∉ T → x ∉ e '' T :=
    fun hx hT hn => hT (e.injective.mem_set_image.1 (hx.symm ▸ hn))
  exact ⟨{
    a := P.a
    b := e ∘ P.b
    p := P.p
    a_isSmoothEmbedding := P.a_isSmoothEmbedding
    b_isSmoothEmbedding := P.b_isSmoothEmbedding.diffeomorph_comp e
    a_disjoint := P.a_disjoint
    b_disjoint := fun j => by
      rw [hbr, show range ((withCircles (isDiagramFamily_lower D) hc hx).upper j) = _ from hce j]
      exact disjoint_image_of_injective e.injective (P.b_disjoint j)
    a_disjoint_upper := ha
    transverse := hab
    lower_transverse := hlb
    p_notMem := by
      simp only [mem_union, not_or]
      exact ⟨⟨hpn.1.1, hbr ▸ hfix hp hpn.1.2⟩, hpn.2.1, hcU ▸ hfix hp hpn.2.2⟩
    w_notMem := fun m hn => hn.elim (fun hn => P.w_notMem m (Or.inl hn)) fun hn =>
      hfix (hw m) (fun h => P.w_notMem m (Or.inr h)) (hbr ▸ hn)
    p_ne := P.p_ne
    lower_component := P.lower_component
    upper_component := by
      show ∀ q ∉ range (e ∘ P.b) ∪ ⋃ j, range (c j), ∃! m,
        (Fin.cons P.p D.w : Fin (D.k + 1) → D.Surface) m ∈
          connectedComponentIn (range (e ∘ P.b) ∪ ⋃ j, range (c j))ᶜ q
      rw [hbr, hcU, ← image_union]
      exact existsUnique_mem_component_image e.toHomeomorph (Fin.cases hp hw) P.upper_component },
    rfl, rfl, rfl⟩

end ComparisonTheorems.HatHomology
