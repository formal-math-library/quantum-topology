/-
The torus as a surface with a single piece.
-/
import Canon.Export.TQFT.SurfaceStateSpace
import Canon.Lemmas.Export.TQFT.CliffordExists
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Skein.ClopenParts
import Canon.Lemmas.WRT.SplittingTransport

/-!
# The torus as a surface with one piece

## Main results

* `Export.CliffordTorus.exists_linearEquiv_surfaceStateSpace`: for the torus as its own single piece
  and the splitting along the Clifford torus, the state space is that of the splitting, and the
  operator of a cylinder is that of its link.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Skein WRT

namespace Export.CliffordTorus

/-- With the torus as one piece, split along the Clifford torus, the state space is the space of the
splitting, and the operator of a cylinder is the operator of its link. -/
theorem exists_linearEquiv_surfaceStateSpace :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, HeegaardSplitting (oU i) 1) (s₀ : HeegaardSplitting Surface.torusOrientation 1),
      s₀.lower = Clifford.lower ∧ s₀.bicollar = Clifford.bicollar ∧ ∀ (K : Type) [Field K] (A : Kˣ),
        ∃ e : surfaceStateSpace s K A ≃ₗ[K] BHMVSpace s₀ K A,
          e (PiTensorProduct.tprod K fun i => BHMVSpace.ofLink (s i) K A ∅) =
            BHMVSpace.ofLink s₀ K A ∅ ∧
          ∀ L, ∃ T : Module.End K (surfaceStateSpace s K A),
            IsCylinderOperator Surface.torusOrientation s L T ∧
              ∀ v, e (T v) = skeinOperator s₀ K A (SkeinModule.mk _ K A L) (e v) := by
  obtain ⟨s₀, -, hl₀, hb₀⟩ := exists_isCliffordSplitting
  let φ := (Manifold.diffeomorphOpensTop ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).symm
  obtain ⟨s₁, hl, ho, hb⟩ := s₀.exists_splitting_of_diffeomorph φ
    (Surface.torusOrientation.restrictOpens_preserves ⊤)
  refine ⟨fun _ => ⊤, fun _ => Surface.torusOrientation.restrictOpens ⊤, fun _ => s₁, s₀, hl₀, hb₀,
    fun K _ A => ?_⟩
  have hΦ : s₁.orientation.Preserves s₀.orientation (Diffeomorph.refl (𝓡 3) _ ∞) :=
    ho ▸ Manifold.Orientation.preserves_diffeomorph_refl _
  obtain ⟨e, he, hop⟩ := HeegaardSplitting.exists_linearEquiv_of_bicollar hΦ
    (fun x => by rw [hl]; rfl) (φ := φ.toEquiv) (fun q => hb q) K A
  let f := PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => BHMVSpace s₁ K A) 0
  have hU : ∀ x : Circle × Circle,
      ∃! i : Fin 1, x ∈ (fun _ => (⊤ : TopologicalSpace.Opens (Circle × Circle))) i :=
    fun x => ⟨0, trivial, fun j _ => Subsingleton.elim j 0⟩
  refine ⟨f.trans e, ?_, fun L => ⟨_, ⟨hU, fun _ => Surface.torusOrientation.restrictOpens_preserves
    ⊤, L.clopenPart hU, fun _ => rfl, rfl⟩, ?_⟩⟩
  · rw [LinearEquiv.trans_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact he ∅ ∅ (by simp only [FramedLink.coe_empty, Set.image_empty])
  · have hL : (L : Set ((Circle × Circle) × ℝ)) = Prod.map φ id '' (L.clopenPart hU 0 : Set _) :=
      Set.ext fun q => ⟨fun hq => ⟨(⟨q.1, trivial⟩, q.2), hq, rfl⟩, fun ⟨_, hp, h⟩ => h ▸ hp⟩
    refine LinearMap.congr_fun (f := (f.trans e).toLinearMap.comp _)
      (g := (skeinOperator s₀ K A (SkeinModule.mk _ K A L)).comp (f.trans e).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun w => ?_))
    have h1 := hop (L.clopenPart hU 0) L hL (w 0)
    simpa [f] using h1

end Export.CliffordTorus

end
