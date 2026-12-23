import Canon.Bridge.Proofs.Gauge.SplittingTorsion.ChartAutomorphism
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ClosedModel
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.FixedPointDegree
import Canon.Lemmas.DefectTQFT.AGS.LiftMul
import Canon.Lemmas.Surface.PointPush.Exists

/-!
# Every diffeomorphism has a lift

An orientation-preserving diffeomorphism of a closed surface of positive genus with a fat graph
is homotopic to one fixing a point off the graph, which acts on the free group of the complement
of the point by an automorphism fixing the word around the cilium.

## Main results

* `DefectTQFT.AGS.exists_isLift`
-/

open Set Function Topology FactorizationHomology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath Concat)

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [T2Space S] in
/-- A homeomorphism fixing the point off the loops, of local degree one from its disc to a second
one, acts by an automorphism taking the word around the cilium to the rim of the second disc. -/
theorem exists_automorphism_of_fixed {D : EuclideanSpace ℝ (Fin 2) → S}
    (P : C(GluingPattern.Carrier.{0} (standardPattern g), ↥({D 0}ᶜ : Set S)))
    {x : ↥({D 0}ᶜ : Set S)} (w : Path (P (basePoint (standardPattern g))) x) (ℓ : Path x x)
    {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)}
    (hP : (P (basePoint (standardPattern g)) : S) = e (basePoint (standardPattern g)))
    (hD : IsOpenEmbedding D)
    (hℓ : ∀ t : I, (ℓ t : S) = D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hbij : Bijective ((Concat.map P rfl).comp (graphClassHom (standardPattern g))))
    (hR : Concat.map P rfl (graphClassHom (standardPattern g) (boundaryWord g)) =
      Concat.mk ((w.trans ℓ).trans w.symm))
    (hval : ∀ a, Concat.map ⟨Subtype.val, continuous_subtype_val⟩ hP
        (Concat.map P rfl (graphClassHom (standardPattern g) a)) =
      Concat.map e rfl (graphClassHom (standardPattern g) a))
    {f : S ≃ₜ S} (hfix : f (D 0) = D 0) {D₁ : EuclideanSpace ℝ (Fin 2) → S}
    (hD₁ : IsOpenEmbedding D₁)
    (hD₁0 : D₁ 0 = D 0) {ℓ₁ : Path x x}
    (hℓ₁ : ∀ t : I, (ℓ₁ t : S) = D₁ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hor : Canon.IsOrientationPreservingAt
      (fun v => (hD₁.toOpenPartialHomeomorph D₁).symm (f (D v))) 0) :
    ∃ (α : MulAut (FreeGroup (Fin (2 * g))))
      (γ : Path (f (e (basePoint (standardPattern g)))) (e (basePoint (standardPattern g)))),
      Concat.map P rfl (graphClassHom (standardPattern g) (α (boundaryWord g))) =
          Concat.mk ((w.trans ℓ₁).trans w.symm) ∧
        ∀ a, Concat.map e rfl (graphClassHom (standardPattern g) (α a)) =
          Concat.basepointChange γ (Concat.map (f : C(S, S)) rfl
            (Concat.map e rfl (graphClassHom (standardPattern g) a))) := by
  let Q : FreeGroup (Fin (2 * g)) ≃* Concat ↥({D 0}ᶜ : Set S) (P (basePoint (standardPattern g))) :=
    MulEquiv.ofBijective _ hbij
  let θ := Q.trans (MulEquiv.inv' _).symm
  have hθ : ∀ a, θ a⁻¹ = (Q a).unop := fun a => by
    show ((Q a⁻¹).unop)⁻¹ = _
    rw [map_inv, MulOpposite.unop_inv, inv_inv]
  obtain ⟨α, p, hαR, hα⟩ := Gauge.SplittingTorsion.exists_relatorAutomorphism_of_chart hD rfl hD₁
    hD₁0 θ (R := (boundaryWord g)⁻¹) w ℓ ℓ₁ hℓ hℓ₁
    (by rw [hθ]; exact congrArg MulOpposite.unop hR)
    f hfix hor
  rw [map_inv α, hθ] at hαR
  refine ⟨α, p.cast (congrArg f hP.symm) hP.symm, MulOpposite.unop_injective hαR, fun a => ?_⟩
  rw [← hval, ← hval]
  obtain ⟨l, hl⟩ : ∃ l, Concat.mk l = Q a := by
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (Q a).unop)
    exact ⟨l, congrArg MulOpposite.op hl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, Concat.mk l₁ = Q (α a) := by
    obtain ⟨l, hl⟩ :=
      Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (Q (α a)).unop)
    exact ⟨l, congrArg MulOpposite.op hl⟩
  have h := hα a⁻¹
  rw [map_inv α, hθ, hθ, ← hl, ← hl₁] at h
  have h1 : (l₁.map continuous_subtype_val).Homotopic
      (p.symm.trans (((l.map continuous_subtype_val).map f.continuous).trans p)) :=
    Path.Homotopic.Quotient.eq.1 h
  show Concat.map _ hP (Q (α a)) = Concat.basepointChange _ (Concat.map _ _ (Concat.map _ hP (Q a)))
  rw [← hl, ← hl₁, map_concat_mk_cast, map_concat_mk_cast, map_concat_mk]
  refine congrArg MulOpposite.op (congrArg fromPath ((Path.Homotopic.Quotient.eq.2
    (h1.pathCast hP.symm hP.symm)).trans (congrArg Path.Homotopic.Quotient.mk ?_)))
  ext t
  simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
  rfl

omit [CompactSpace S] [T2Space S] in
/-- A diffeomorphism fixing the point off the loops has a lift. -/
theorem exists_isLift_of_fixed {D : EuclideanSpace ℝ (Fin 2) → S}
    (P : C(GluingPattern.Carrier.{0} (standardPattern g), ↥({D 0}ᶜ : Set S)))
    {x : ↥({D 0}ᶜ : Set S)} (w : Path (P (basePoint (standardPattern g))) x) (ℓ : Path x x)
    {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)}
    (hP : (P (basePoint (standardPattern g)) : S) = e (basePoint (standardPattern g)))
    (hD : IsOpenEmbedding D)
    (hℓ : ∀ t : I, (ℓ t : S) = D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hbij : Bijective ((Concat.map P rfl).comp (graphClassHom (standardPattern g))))
    (hR : Concat.map P rfl (graphClassHom (standardPattern g) (boundaryWord g)) =
      Concat.mk ((w.trans ℓ).trans w.symm))
    (hval : ∀ a, Concat.map ⟨Subtype.val, continuous_subtype_val⟩ hP
        (Concat.map P rfl (graphClassHom (standardPattern g) a)) =
      Concat.map e rfl (graphClassHom (standardPattern g) a))
    {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o (∅ : Set S)) (hfix : f (D 0) = D 0) :
    ∃ ρ, IsLiftAlong g e f ρ := by
  obtain ⟨α, γ, hαR, hα⟩ := exists_automorphism_of_fixed P w ℓ hP hD hℓ hbij hR hval hfix hD rfl
    hℓ (isOrientationPreservingAt_of_mem_diffeoGroup hf hD hfix)
  exact ⟨α, hbij.1 (hαR.trans hR.symm), γ, hα⟩

/-- **Every diffeomorphism has a lift.** -/
theorem exists_isLift (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ ρ, IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ := by
  obtain ⟨D, P, x, w, ℓ, hP, hD, hℓ, hbij, hR, hval, -, -⟩ := exists_graphModel hg hS e
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, p, hF, hFs, hF0, hp, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath ((f : S ≃ₜ S) (D 0)) (D 0))
    fun _ => BoundarylessManifold.isInteriorPoint
  have hfix : (F 1 * (f : S ≃ₜ S)) (D 0) = D 0 := by
    have h := hp 1
    rw [Path.target] at h
    exact h.symm
  obtain ⟨ρ, hρ⟩ := exists_isLift_of_fixed P w ℓ hP hD hℓ hbij hR hval (mul_mem (hF 1) f.2) hfix
  exact ⟨ρ, hρ.of_homotopy
    { toFun := fun q => F q.1 ((f : S ≃ₜ S) q.2)
      continuous_toFun := hFs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((f : S ≃ₜ S).continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hF0]
      map_one_left := fun y => rfl }⟩

end DefectTQFT.AGS
