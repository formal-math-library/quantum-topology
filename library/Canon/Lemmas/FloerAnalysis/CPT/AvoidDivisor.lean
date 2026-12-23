/-
Holomorphic discs of classes free of the basepoints miss a neighbourhood of them.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Discs away from the basepoints

Let the open set `V` of nearly symmetric data contain the divisors of the basepoints `w i`.  Then
there is an open set `W` about the basepoints, off the curves, such that a holomorphic disc of a
class with multiplicity zero at every `w i` has no point in `W`: near `w i` the multiplicity of
the class is still zero and the divisors still lie in `V`, so positivity applies.  The set does
not depend on the class, the path of structures or the disc.

## Main results

* `FloerAnalysis.exists_avoid_basepoints_of_field`, `FloerAnalysis.exists_avoid_basepoints`: for two
  families of closed curves.
* `FloerAnalysis.AnalyticData.exists_avoid_basepoints`: for a pointed diagram with data.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The points of a compact surface whose divisor lies in an open subset of the symmetric product
form an open set. -/
theorem isOpen_setOf_divisor_subset [T2Space S] [CompactSpace S]
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V) :
    IsOpen {p : S | ∀ q : Fin d → S, (∃ k, q k = p) → SymmetricProductSpace.mk q ∈ V} := by
  have h : {p : S | ∀ q : Fin d → S, (∃ k, q k = p) → SymmetricProductSpace.mk q ∈ V} =
      (⋃ k : Fin d, (fun q : Fin d → S => q k) '' (SymmetricProductSpace.mk ⁻¹' Vᶜ))ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, mem_preimage, not_exists,
      not_and, forall_exists_index]
    exact ⟨fun h k q hq hk => hq (h q k hk), fun h q k hk => by_contra fun hq => h k q hq hk⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun k =>
    ((hV.isClosed_compl.preimage SymmetricProductSpace.isQuotientMap_mk.continuous).isCompact.image
      (continuous_apply k)).isClosed).isOpen_compl

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **Avoidance of the basepoints for fields.** About points `w i` off two families of closed curves whose
divisors lie in the open set `V` there is an open set `W` off the curves that no holomorphic
disc of a class with multiplicity zero at every `w i` meets, for any structures, one for each
point of the open disc, equal to the complex structure on `V`. -/
theorem exists_avoid_basepoints_of_field [CompactSpace S] {a b : Fin d → Set S}
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∉ ⋃ j, a j ∪ b j) {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hwV : ∀ i (q : Fin d → S), (∃ j, q j = w i) → SymmetricProductSpace.mk q ∈ V) :
    ∃ W : Set S, IsOpen W ∧ (∀ i, w i ∈ W) ∧ Disjoint W (⋃ j, a j ∪ b j) ∧
      ∀ (F : ℂ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
        (∀ ζ ∈ ball (0 : ℂ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, F ζ x v = Complex.I • v) →
        ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y),
          IsWFree a b w φ → ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
            (hu : IsWhitneyDisk (torus a) (torus b) x y u), Quot.mk _ ⟨u, hu⟩ = φ →
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) →
            (∀ ζ ∈ ball (0 : ℂ) 1, diskExtension u ζ ∈ V →
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) ζ Complex.I =
                F ζ (diskExtension u ζ)
                  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) ζ (1 : ℂ))) →
            ∀ z (q : Fin d → S), SymmetricProductSpace.mk q = u z → ∀ j, q j ∉ W := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set O : Set S := (⋃ j, a j ∪ b j)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j => (ha j).union (hb j)).isOpen_compl
  set G : Set S := {p | ∀ q : Fin d → S, (∃ j, q j = p) → SymmetricProductSpace.mk q ∈ V}
  refine ⟨(⋃ i, connectedComponentIn O (w i)) ∩ G,
    (isOpen_iUnion fun i => hOo.connectedComponentIn).inter (isOpen_setOf_divisor_subset hV),
    fun i => ⟨mem_iUnion.2 ⟨i, mem_connectedComponentIn (hw i)⟩, hwV i⟩, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun p hp hpc => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    exact connectedComponentIn_subset O (w i) hi hpc
  intro F hF x y φ hφ u hwd hcls hsm heq z q hq j hj
  obtain ⟨hcomp, hG⟩ := hj
  obtain ⟨i, hi⟩ := mem_iUnion.1 hcomp
  have hp0 : HasClassMultiplicity SymmetricProductSpace.mk a b (q j) φ 0 :=
    CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb (hw i) hi ((hφ i 0).2 rfl)
  have hoff : q j ∈ O := connectedComponentIn_subset O (w i) hi
  simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hoff
  obtain ⟨S', hS', hline, hwind⟩ := (CLS.hasClassMultiplicity_iff_exists_hasWinding
    (fun l => (hoff l).1) (fun l => (hoff l).2) hwd).1 (hcls ▸ hp0)
  have hbd : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 →
      u ζ ∉ SymmetricProductSpace.mk '' {p | ∃ l, p l = q j} := by
    rintro ζ hζ ⟨p, ⟨l, hl⟩, hp⟩
    rcases le_total 0 (ζ : ℂ).re with hre | hre
    · obtain ⟨p', hp', hpp'⟩ := hwd.2.2.1 ζ hζ hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (hpp'.trans hp.symm)
      exact (hoff (σ l)).1 (hl ▸ hp' (σ l))
    · obtain ⟨p', hp', hpp'⟩ := hwd.2.2.2 ζ hζ hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (hpp'.trans hp.symm)
      exact (hoff (σ l)).2 (hl ▸ hp' (σ l))
  refine (Polygon.nonneg_of_hasWinding (J := F) hV ?_ hF hsm heq hbd hS' hline hwind).2 rfl z
    ⟨q, ⟨j, rfl⟩, hq⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hG p hp

/-- **Avoidance of the basepoints.** About points `w i` off two families of closed curves whose
divisors lie in the open set `V` there is an open set `W` off the curves that no holomorphic
disc of a class with multiplicity zero at every `w i` meets, for any path of structures equal to
the complex structure on `V`. -/
theorem exists_avoid_basepoints [CompactSpace S] {a b : Fin d → Set S}
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∉ ⋃ j, a j ∪ b j) {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hwV : ∀ i (q : Fin d → S), (∃ j, q j = w i) → SymmetricProductSpace.mk q ∈ V) :
    ∃ W : Set S, IsOpen W ∧ (∀ i, w i ∈ W) ∧ Disjoint W (⋃ j, a j ∪ b j) ∧
      ∀ (J : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) →
        ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y),
          IsWFree a b w φ → ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ,
            ∀ z (q : Fin d → S), SymmetricProductSpace.mk q = u z → ∀ j, q j ∉ W := by
  obtain ⟨W, hW, hwW, hdisj, hmain⟩ := exists_avoid_basepoints_of_field ha hb hw hV hwV
  refine ⟨W, hW, hwW, hdisj, fun J hJ x y φ hφ u hu => ?_⟩
  obtain ⟨-, hwd, hcls, hhol⟩ := hu
  exact hmain (fun ζ => J (stripCoordinate ζ))
    (fun ζ hζ => hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hζ)) x y φ hφ u hwd hcls hhol.1
    fun ζ hζ _ => hhol.2 ζ hζ

/-- **Avoidance of the basepoints in a diagram.** For data whose marked points include the
basepoints there is an open set about the basepoints, off all circles, that no disc of a
`w`-free class holomorphic for a nearly symmetric path meets. -/
theorem AnalyticData.exists_avoid_basepoints {D : PointedDiagram} (A : AnalyticData D) :
    ∃ W : Set D.Surface, IsOpen W ∧ (∀ i, D.w i ∈ W) ∧
      Disjoint W ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) ∧
      ∀ J, A.IsPath J → ∀ (x y : SymmetricProductSpace D.Surface D.d)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x y φ,
            ∀ z (q : Fin D.d → D.Surface), SymmetricProductSpace.mk q = u z → ∀ j, q j ∉ W := by
  obtain ⟨J₀, ⟨-, -, hVo, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨W, hWo, hwW, hdisj, hW⟩ := FloerAnalysis.exists_avoid_basepoints
    (a := range ∘ D.lower) (b := range ∘ D.upper) (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  exact ⟨W, hWo, hwW, by rw [← iUnion_union_distrib]; exact hdisj,
    fun J hJ => hW J hJ.2.1⟩

end FloerAnalysis
