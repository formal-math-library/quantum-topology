/-
Coherent systems of orientations pulled back along an open embedding of the target.
-/
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerApplications.Sutured.SystemRestriction

/-!
# Systems pulled back along an open embedding

A diffeomorphism `Δ` of `X₀` onto an open subset `W` of `X` that carries two subsets to the traces
of `Tα`, `Tβ`, with a continuous map `P` of paths that carries each path to one equal to its
conjugate on `W`, pulls a coherent system of orientations on `X` back to one on `X₀`: a framing has
the sign of the carried one.  Rigid discs have the signs of their images.

## Main definitions and results

* `FarFloer.Sutured.embeddingOrientation`: the system pulled back.
* `FarFloer.Sutured.hasDiskSign_embedding_iff`: discs keep their signs.
-/

open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis SingularInstanton

variable {d : ℕ} {X₀ X : Type*} [TopologicalSpace X₀] [ChartedSpace (Fin d → ℂ) X₀]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X₀]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Opens X}
  {Δ : X₀ ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ W}
  {Tα₀ Tβ₀ : Set X₀} {Tα Tβ : Set X}
  {𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hα : Δ '' Tα₀ = ((↑) : W → X) ⁻¹' Tα) (hβ : Δ '' Tβ₀ = ((↑) : W → X) ⁻¹' Tβ)
  (hP : MapsTo P 𝒥₀ 𝒥) (hPc : ContinuousOn P 𝒥₀)
  (hac : ∀ J ∈ 𝒥₀, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P J))
  (hPi : ∀ J ∈ 𝒥₀, Intertwines Δ J (restrictPath W (P J))) (o : CoherentOrientation 𝒥 Tα Tβ)

/-- The image of a point of intersection. -/
def embPoint (x : ↥(Tα₀ ∩ Tβ₀)) : ↥(Tα ∩ Tβ) :=
  inclPoint W (intersectionImage hα hβ x)

/-- The image of a class of discs. -/
def embClass {x y : X₀} (φ : WhitneyClass Tα₀ Tβ₀ x y) :
    WhitneyClass Tα Tβ (Δ x : X) (Δ y) :=
  inclClass W (classImage hα hβ rfl rfl φ)

/-- At one path: restricted to the open set and pulled back. -/
def embeddingAt {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀} (hJ : J ∈ 𝒥₀) :
    CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀)) Tα₀ Tβ₀ :=
  pullbackOrientation hα hβ (P := fun _ => restrictPath W (P J))
    (𝒥' := {restrictPath W (P J)}) (fun _ _ => rfl)
    continuousOn_const (fun K hK => by rw [show K = J from hK]; exact hPi J hJ)
    (restrictOrientation W (hP hJ) (hac J hJ) o)

include hP hPc hac hPi in
/-- **The system pulled back.** -/
def embeddingOrientation : CoherentOrientation 𝒥₀ Tα₀ Tβ₀ where
  sign x y φ J r b :=
    o.sign (x := embPoint hα hβ x) (y := embPoint hα hβ y) (embClass hα hβ φ) (P J)
      (inclRep (pushRep Δ r)) b
  sign_eq_one_or x y φ J r b hJ hr hb :=
    (embeddingAt hα hβ hP hac hPi o hJ).sign_eq_one_or φ J r b rfl hr hb
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' :=
    (embeddingAt hα hβ hP hac hPi o hJ).sign_mul_relSign φ J r b b' rfl hr hb hb'
  sign_transport x y φ J r b b' σ hJr hJ hr hb hb' hσ := by
    have e : ∀ τ ∈ Icc (0 : ℝ) 1,
        (inclRep (pushRep Δ (r τ))).operator (P (J τ)) = (r τ).operator (J τ) := fun τ hτ => by
      rw [operator_inclRep, operator_pushRep (hPi _ (hJr τ hτ).1)]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    exact o.sign_transport (x := embPoint hα hβ x) (y := embPoint hα hβ y) (embClass hα hβ φ)
      (fun τ => P (J τ)) (fun τ => inclRep (pushRep Δ (r τ))) b b' σ
      (fun τ hτ => ⟨hP (hJr τ hτ).1, isOver_inclRep (isOver_pushRep hα hβ rfl rfl (hJr τ hτ).2)⟩)
      (hPc.comp hJ fun τ hτ => (hJr τ hτ).1)
      (isContinuousFamily_inclRep (isContinuousFamily_pushRep hr fun τ hτ => (hJr τ hτ).2))
      ((e 0 h0).symm ▸ hb) ((e 1 h1).symm ▸ hb')
      (FloerAnalysis.Orientation.transportSign_congr
        (fun τ hτ ξ _ => (congrFun (e τ hτ) ξ).symm) hσ)
  sign_reframe x y φ J r q b hJ hr hq hmap hop hb :=
    (embeddingAt hα hβ hP hac hPi o hJ).sign_reframe φ J r q b rfl hr hq hmap hop hb
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hst hst' hseam hb hb' :=
    (embeddingAt hα hβ hP hac hPi o hJ).sign_glue φ φ' J r r' b b' R rfl hr hr' hst hst' hseam
      hb hb'
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hS hQ hb hb' :=
    (embeddingAt hα hβ hP hac hPi o hJ).sign_sphereSum φ φ' J r r' b n M p v Q rfl hr hr' hS hQ
      hb hb'

variable {x y : ↥(Tα₀ ∩ Tβ₀)} {φ : WhitneyClass Tα₀ Tβ₀ (x : X₀) y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X₀}

variable (Δ) in
/-- A disc of `X₀` in `X`. -/
abbrev embDisk (u : C(closedBall (0 : ℂ) 1, X₀)) : C(closedBall (0 : ℂ) 1, X) :=
  inclDisk (compEquiv Δ u)

/-- **Discs keep their signs.** -/
theorem hasDiskSign_embedding_iff (hJ : J ∈ 𝒥₀) {u₀ : C(closedBall (0 : ℂ) 1, X₀)}
    (hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα₀ Tβ₀ (x : X₀) y φ) {ε : ℤ} :
    (embeddingOrientation hα hβ hP hPc hac hPi o).HasDiskSign J φ {v | IsTranslate u₀ v} ε ↔
      o.HasDiskSign (x := embPoint hα hβ x) (y := embPoint hα hβ y) (P J) (embClass hα hβ φ)
        {v | IsTranslate (embDisk Δ u₀) v} ε := by
  have hmem : compEquiv Δ u₀ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath W (P J))
      (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) (Δ x) (Δ y)
      (classImage hα hβ rfl rfl φ) := by
    obtain ⟨hac₀, hW, rfl, hol⟩ := hu₀
    exact ⟨isAlmostComplexPath_of_intertwines (hPi J hJ) hac₀,
      MaslovTransport.isWhitneyDisk_comp (Δ.toHomeomorph : C(X₀, W))
        (mapsTo_iff_image_subset.2 hα.le) (mapsTo_iff_image_subset.2 hβ.le) rfl rfl hW, rfl,
      isHolomorphicDisk_comp (hPi J hJ) hol⟩
  refine Iff.trans ?_ (hasDiskSign_restrict_iff (hP hJ) (hac J hJ) o
    (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) hmem)
  rw [← image_setOf_isTranslate Δ u₀]
  refine Iff.trans ?_ (hasDiskSign_pullback_iff hα hβ (P := fun _ => restrictPath W (P J))
    (𝒥 := {J}) (𝒥' := {restrictPath W (P J)})
    (fun _ _ => rfl) continuousOn_const (fun K hK => by rw [show K = J from hK]; exact hPi J hJ)
    (restrictOrientation W (hP hJ) (hac J hJ) o) (J := J) rfl)
  simp only [CoherentOrientation.HasDiskSign, mem_singleton_iff, hJ, true_and]
  rfl

/-- The sign of a disc is that of its image. -/
theorem diskSign_embedding (hJ : J ∈ 𝒥₀) {u₀ : C(closedBall (0 : ℂ) 1, X₀)}
    (hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα₀ Tβ₀ (x : X₀) y φ) :
    (embeddingOrientation hα hβ hP hPc hac hPi o).diskSign J φ {v | IsTranslate u₀ v} =
      o.diskSign (x := embPoint hα hβ x) (y := embPoint hα hβ y) (P J) (embClass hα hβ φ)
        {v | IsTranslate (embDisk Δ u₀) v} := by
  classical
  have h := fun ε => hasDiskSign_embedding_iff hα hβ hP hPc hac hPi o hJ hu₀ (ε := ε)
  exact if_congr (h 1) rfl (if_congr (h (-1)) rfl rfl)

end FarFloer.Sutured
