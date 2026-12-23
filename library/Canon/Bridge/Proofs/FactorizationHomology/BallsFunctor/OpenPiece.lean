import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Submanifold
import Canon.FactorizationHomology.FramedOperad
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension

/-!
# Framed submanifolds of a vector space as framed manifolds

An injective linear map `L` of a space `E` into some `ℝ^r × ℝ^n` turns a framed submanifold of `E`
into a framed manifold in `ℝ^∞ × ℝ^n`, and so every open subset of it.

## Main definitions and results

* `Canon.FramedSubmanifold.toFramedManifold`: the framed manifold, with
  `carrierHomeomorph`, its points, and `mem_toFramedManifold_iff`, its graph.
* `Canon.FramedSubmanifold.openPiece`: that of an open subset, with `openPieceHomeomorph` and
  `openPiece_graph_mono`.
-/

open Set Topology TopologicalSpace
open HigherBord (tangentSpace)
open FactorizationHomology (Inf FrGraph toInf IsFramingGraph)

noncomputable section

namespace Canon

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FramedSubmanifold

variable (M : FramedSubmanifold n E)

/-- The vector with given coordinates in the framing at a point. -/
def frameMap (p : M.carrier) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ b, ContinuousLinearMap.smulRight
    (ContinuousLinearMap.proj b : (Fin n → ℝ) →L[ℝ] ℝ) (M.vec p b)

theorem frameMap_apply (p : M.carrier) (w : Fin n → ℝ) :
    M.frameMap p w = ∑ b, w b • M.vec p b := by
  simp [frameMap]

theorem continuous_frameMap : Continuous M.frameMap :=
  continuous_finsetSum _ fun b _ ↦
    (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E (ContinuousLinearMap.proj b)).continuous.comp
      ((continuous_apply b).comp M.continuous_vec)

theorem frameMap_injective (p : M.carrier) : Function.Injective (M.frameMap p) :=
  (injective_iff_map_eq_zero _).2 fun w hw ↦
    funext (Fintype.linearIndependent_iff.1 (M.linearIndependent p) w
      ((M.frameMap_apply p w).symm.trans hw))

theorem range_frameMap (p : M.carrier) :
    LinearMap.range (M.frameMap p : (Fin n → ℝ) →ₗ[ℝ] E) =
      Submodule.span ℝ (tangentConeAt ℝ M.carrier p.1) := by
  rw [← M.span_eq p]
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, frameMap_apply,
    Submodule.mem_span_range_iff_exists_fun]

variable (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ))

/-- The triples of a point, a tangent vector and its coordinates, seen in `ℝ^∞ × ℝ^n`. -/
def framingGraph : FrGraph n :=
  {g | ∃ (p : M.carrier) (w : Fin n → ℝ), g = (toInf r n (L p), toInf r n (L (M.frameMap p w)), w)}

variable (hL : Function.Injective L)

include hL in
theorem mem_framingGraph_iff (p : M.carrier) (u : Inf n) (w : Fin n → ℝ) :
    (toInf r n (L p), u, w) ∈ M.framingGraph L ↔ u = toInf r n (L (M.frameMap p w)) := by
  refine ⟨fun ⟨q, v, h⟩ ↦ ?_, fun h ↦ ⟨p, w, by rw [h]⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ : toInf r n (L p) = toInf r n (L q) ∧
      u = toInf r n (L (M.frameMap q v)) ∧ w = v :=
    ⟨congrArg Prod.fst h, congrArg (fun z ↦ z.2.1) h, congrArg (fun z ↦ z.2.2) h⟩
  obtain rfl : p = q :=
    Subtype.ext (hL (FactorizationHomology.toInf_injective r n h₁))
  rw [h₂, h₃]

include hL in
theorem isEmbedding_toInf_comp : IsEmbedding fun e : E ↦ toInf r n (L e) :=
  (FactorizationHomology.isEmbedding_toInf r n).comp
    (LinearMap.isClosedEmbedding_of_injective (f := (L : E →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ)))
      (LinearMap.ker_eq_bot.2 hL)).isEmbedding

include hL in
theorem isFramingGraph_framingGraph : IsFramingGraph (M.framingGraph L) := by
  have hLe : IsEmbedding L := (LinearMap.isClosedEmbedding_of_injective
    (f := (L : E →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ))) (LinearMap.ker_eq_bot.2 hL)).isEmbedding
  let pt : M.carrier ≃ₜ (L '' M.carrier : Set _) := hLe.homeomorphImage M.carrier
  have hpt : ∀ p, (pt p : (Fin r → ℝ) × (Fin n → ℝ)) = L p.1 := fun _ ↦ rfl
  have hback : ∀ y : (L '' M.carrier : Set _), L (pt.symm y).1 = y.1 := fun y ↦
    (hpt _).symm.trans (congrArg Subtype.val (pt.apply_symm_apply y))
  let G : ∀ y : (L '' M.carrier : Set _), (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    fun y ↦ L.comp (M.frameMap (pt.symm y))
  have hG : Continuous G :=
    continuous_const.clm_comp (M.continuous_frameMap.comp pt.symm.continuous)
  have hGinj : ∀ y, Function.Injective (G y) := fun y ↦
    hL.comp (M.frameMap_injective (pt.symm y))
  have hrange : ∀ y : (L '' M.carrier : Set _),
      LinearMap.range (G y : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) =
        tangentSpace (L '' M.carrier) (y : (Fin r → ℝ) × (Fin n → ℝ)) := fun y ↦ by
    rw [← hback y, HigherBord.tangentSpace_image_of_isFibrewiseSubmanifold M.isSubmanifold L hL
      (pt.symm y).2, ← range_frameMap, ← LinearMap.range_comp]
    rfl
  let φ : ∀ y : (L '' M.carrier : Set _),
      tangentSpace (L '' M.carrier) (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) := fun y ↦
    ((LinearEquiv.ofInjective (G y).toLinearMap (hGinj y)).trans
      (LinearEquiv.ofEq _ _ (hrange y))).symm
  have hφ : ∀ (y : (L '' M.carrier : Set _)) (u), G y (φ y u) = u.1 := fun y u ↦
    congrArg Subtype.val (((LinearEquiv.ofInjective (G y).toLinearMap (hGinj y)).trans
      (LinearEquiv.ofEq _ _ (hrange y))).apply_symm_apply u)
  have hφ' : ∀ (y : (L '' M.carrier : Set _)) (w) (h : G y w ∈ tangentSpace (L '' M.carrier)
      (y : (Fin r → ℝ) × (Fin n → ℝ))), φ y ⟨G y w, h⟩ = w := fun y w h ↦
    hGinj y (hφ y ⟨G y w, h⟩)
  have hmem : ∀ (y : (L '' M.carrier : Set _)) (w), G y w ∈ tangentSpace (L '' M.carrier)
      (y : (Fin r → ℝ) × (Fin n → ℝ)) := fun y w ↦
    hrange y ▸ LinearMap.mem_range_self (G y).toLinearMap w
  refine ⟨r, L '' M.carrier, φ,
    HigherBord.isSubmanifold_image_of_isFibrewiseSubmanifold M.isSubmanifold L hL, ?_, ?_⟩
  · refine isHomeomorph_iff_exists_inverse.2 ⟨?_, fun z ↦ ⟨(z.1, G z.1 z.2), hmem z.1 z.2⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (hφ p.1.1 ⟨p.1.2, p.2⟩)),
      fun z ↦ Prod.ext rfl (hφ' z.1 z.2 _), ?_⟩
    · refine (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_iff_continuousAt.2 fun p₀ ↦ ?_)
      obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective (G p₀.1.1).toLinearMap
        (LinearMap.ker_eq_bot.2 (hGinj p₀.1.1))
      let P := P₀.toContinuousLinearMap
      let T := {p : (L '' M.carrier : Set _) × ((Fin r → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace (L '' M.carrier) (p.1 : (Fin r → ℝ) × (Fin n → ℝ))}
      let Q : T → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun p ↦ P.comp (G p.1.1)
      have hQ : Continuous Q :=
        continuous_const.clm_comp (hG.comp (continuous_fst.comp continuous_subtype_val))
      have hQ₀ : Q p₀ = ((1 : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ) : _ →L[ℝ] _) :=
        ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hP₀ w
      have hunit : ∀ᶠ p in 𝓝 p₀, IsUnit (Q p) :=
        hQ.continuousAt.eventually (Units.isOpen.mem_nhds (hQ₀ ▸ Units.isUnit _))
      have hinv : ContinuousAt (fun p ↦ Ring.inverse (Q p) (P p.1.2)) p₀ := by
        have hI : ContinuousAt (Ring.inverse : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) → _) (Q p₀) := by
          rw [hQ₀]
          exact NormedRing.inverse_continuousAt 1
        exact (hI.comp hQ.continuousAt).clm_apply
          (P.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      refine hinv.congr (hunit.mono fun p hp ↦ ?_)
      have h₁ : Q p (φ p.1.1 ⟨p.1.2, p.2⟩) = P p.1.2 := congrArg P (hφ p.1.1 ⟨p.1.2, p.2⟩)
      show Ring.inverse (Q p) (P p.1.2) = _
      rw [← h₁, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        Ring.inverse_mul_cancel _ hp]
      rfl
    · exact (continuous_fst.prodMk
        ((hG.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _
  · ext g
    constructor
    · rintro ⟨p, w, rfl⟩
      refine ⟨pt p, ⟨_, hmem (pt p) w⟩, ?_⟩
      rw [hφ']
      simp [G, hpt]
    · rintro ⟨y, u, rfl⟩
      refine ⟨pt.symm y, φ y u, ?_⟩
      exact Prod.ext (congrArg (toInf r n) (hback y).symm)
        (Prod.ext (congrArg (toInf r n) (hφ y u).symm) rfl)

/-- A framed submanifold of `E` as a framed manifold in `ℝ^∞ × ℝ^n`. -/
def toFramedManifold : FactorizationHomology.FramedManifold n :=
  ⟨M.framingGraph L, M.isFramingGraph_framingGraph L hL⟩

theorem mem_toFramedManifold_iff (p : M.carrier) (u : Inf n) (w : Fin n → ℝ) :
    (toInf r n (L p), u, w) ∈ (M.toFramedManifold L hL).graph ↔
      u = toInf r n (L (M.frameMap p w)) :=
  M.mem_framingGraph_iff L hL p u w

theorem support_toFramedManifold :
    (M.toFramedManifold L hL).support = (fun e ↦ toInf r n (L e)) '' M.carrier :=
  Set.ext fun y ↦ ⟨fun ⟨_, _, p, w, h⟩ ↦ ⟨p, p.2, (congrArg Prod.fst h).symm⟩,
    fun ⟨e, he, h⟩ ↦ h ▸ ⟨_, 0, ⟨e, he⟩, 0, rfl⟩⟩

/-- The points of a framed submanifold as those of the framed manifold. -/
def carrierHomeomorph : M.carrier ≃ₜ (M.toFramedManifold L hL).support :=
  ((isEmbedding_toInf_comp L hL).homeomorphImage M.carrier).trans
    (Homeomorph.setCongr (M.support_toFramedManifold L hL).symm)

/-- An open subset of a framed submanifold as a framed manifold. -/
def openPiece (U : Opens M.carrier) : FactorizationHomology.FramedManifold n :=
  (M.restrictOpen U).toFramedManifold L hL

/-- The points of an open subset as those of its framed manifold. -/
def openPieceHomeomorph (U : Opens M.carrier) : U ≃ₜ (M.openPiece L hL U).support :=
  (IsEmbedding.subtypeVal.homeomorphImage (U : Set M.carrier)).trans
    ((M.restrictOpen U).carrierHomeomorph L hL)

theorem mem_openPiece_iff (U : Opens M.carrier) (p : U) (u : Inf n) (w : Fin n → ℝ) :
    (toInf r n (L p.1.1), u, w) ∈ (M.openPiece L hL U).graph ↔
      u = toInf r n (L (M.frameMap p.1 w)) :=
  (M.restrictOpen U).mem_toFramedManifold_iff L hL ⟨p.1.1, p.1, p.2, rfl⟩ u w

theorem openPiece_graph_mono {U V : Opens M.carrier} (h : U ≤ V) :
    (M.openPiece L hL U).graph ⊆ (M.openPiece L hL V).graph := by
  rintro _ ⟨⟨e, p, hp, rfl⟩, w, rfl⟩
  exact ⟨⟨p.1, p, h hp, rfl⟩, w, rfl⟩

theorem isOpenEmbedding_openPiece_inclusion {U V : Opens M.carrier} (h : U ≤ V) :
    IsOpenEmbedding (Set.inclusion (FactorizationHomology.Emb1.support_mono
      (M.openPiece_graph_mono L hL h))) := by
  have he : Set.inclusion (FactorizationHomology.Emb1.support_mono
      (M.openPiece_graph_mono L hL h)) =
      M.openPieceHomeomorph L hL V ∘ Set.inclusion h ∘ (M.openPieceHomeomorph L hL U).symm := by
    funext y
    obtain ⟨p, rfl⟩ := (M.openPieceHomeomorph L hL U).surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    rfl
  rw [he]
  exact (M.openPieceHomeomorph L hL V).isOpenEmbedding.comp
    ((IsOpenEmbedding.inclusion h (U.2.preimage continuous_subtype_val)).comp
      (M.openPieceHomeomorph L hL U).symm.isOpenEmbedding)

/-- The inclusion of an open subset in a larger one, as a framed embedding. -/
def openPieceIncl {U V : Opens M.carrier} (h : U ≤ V) :
    FactorizationHomology.Emb1 (Sum.inr (M.openPiece L hL U) : FactorizationHomology.Piece n)
      (Sum.inr (M.openPiece L hL V)) :=
  FactorizationHomology.Emb1.incl _ _ (M.openPiece_graph_mono L hL h)
    (M.isOpenEmbedding_openPiece_inclusion L hL h)

end FramedSubmanifold

end Canon
