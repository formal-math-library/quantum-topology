/-
Flips and mapping classes on the principal bundle of an ideal triangulation: proof.
-/
import Canon.Lemmas.FurtherTheorems.PennerBundle.ChartDegree
import Canon.Lemmas.FurtherTheorems.PennerBundle.Classes
import Canon.Lemmas.FurtherTheorems.PennerBundle.EdgeAction
import Canon.Lemmas.FurtherTheorems.PennerBundle.SameOrientation
import Canon.Lemmas.FurtherTheorems.PennerBundle.TwoForm
import Canon.FurtherTheorems.PennerBundle.Statements
import Canon.Teichmuller.IdealArc.Proofs

/-!
# Flips and mapping classes preserve the two-form and the fibre action: proof

* `FurtherTheorems.PennerBundle.flip_mappingClass_preserve_proved`.
-/

open Topology Filter Set Teichmuller Surface FurtherTheory
open Teichmuller.DecoratedSpace (lambdaCoord lambdaPoint coe_lambdaCoord)

namespace FurtherTheorems.PennerBundle

universe u

variable {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {τ : Set (IsotopyClass S)}

/-- The factor by which a function of the punctures multiplies the number of an arc. -/
theorem endValue_mk (hS : IsPuncturedSurface ι g n) (f : Puncture ι → {r : ℝ // 0 < r})
    {a : C(ℝ, S)} (ha : IsEmbedding a) {q₀ q₁ : Puncture ι}
    (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1))
    (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1)) :
    endValue ι f (IsotopyClass.mk (range a)) = f q₀ * f q₁ := by
  have h : ∃ q : Puncture ι × Puncture ι, Connects ι (IsotopyClass.mk (range a)) q.1 q.2 :=
    ⟨(q₀, q₁), a, ha, rfl, h₀, h₁⟩
  rw [endValue, dif_pos h]
  obtain ⟨b, hb, hba, hb₀, hb₁⟩ := h.choose_spec
  rcases eq_or_swap_of_mk_eq hS ha hb hba.symm h₀ h₁ hb₀ hb₁ with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e']
  · rw [e, e', mul_comm]

/-- The fibre action on lambda lengths changes the horocycles. -/
theorem smul_lambdaCoord (hS : IsPuncturedSurface ι g n)
    (hτ : IsotopyClass.IsIdealTriangulation τ) (f : Puncture ι → {r : ℝ // 0 < r})
    (x : DecoratedSpace ι) :
    letI := fibreAction ι τ
    f • lambdaCoord τ x = lambdaCoord τ (rescale f x) := by
  refine funext fun ⟨c, hc⟩ => ?_
  obtain ⟨F, E, T, h⟩ := id hτ
  obtain ⟨e, rfl⟩ : c ∈ range fun e => IsotopyClass.mk (T.edgeSet e) := h ▸ hc
  obtain ⟨a, ha, har, ⟨q₀, hq₀, h₀⟩, q₁, hq₁, h₁⟩ := T.exists_embedding_edgeSet hS e
  simp only [← har] at hc ⊢
  refine Eq.trans ?_ (lambdaCoord_rescale hS hτ f x ha (q₀ := ⟨q₀, hq₀⟩) (q₁ := ⟨q₁, hq₁⟩)
    h₀ h₁ hc).symm
  exact congrArg (· * lambdaCoord τ x _) (endValue_mk hS f ha (q₀ := ⟨q₀, hq₀⟩)
    (q₁ := ⟨q₁, hq₁⟩) h₀ h₁)

/-- The orbits of the fibre action form a principal bundle. -/
theorem isPrincipalBundle_fibreAction (hS : IsPuncturedSurface ι g n) {F : Type}
    (T : IdealTriangulation S F τ) (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    letI := fibreAction ι τ
    IsPrincipalBundle (Puncture ι → {r : ℝ // 0 < r}) (Quotient.mk
      (MulAction.orbitRel (Puncture ι → {r : ℝ // 0 < r}) (τ → {r : ℝ // 0 < r}))) := by
  let := fibreAction ι τ
  obtain ⟨pt, hpt, hside⟩ := exists_cornerPuncture hS T
  refine isPrincipalBundle_edgeAction (side := T.side) (pt := pt) T.side_surjective hpt
    fun c y f k => ?_
  obtain ⟨a, ha, har, h₀, h₁⟩ := hside f k
  refine congrArg (· * y _) ?_
  rw [← hT, ← har]
  exact endValue_mk hS c ha h₀ h₁

/-- The lambda lengths of a triangulation labelled by the classes of its edges. -/
theorem lambdaLength_edgeSet (hS : IsPuncturedSurface ι g n) {F : Type}
    (T : IdealTriangulation S F τ) (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c)
    (x : DecoratedSpace ι) (c : τ) : x.lambdaLength (T.edgeSet c) = lambdaCoord τ x c := by
  have h : IsotopyClass.mk (T.edgeSet c) ∈ τ := (hT c).symm ▸ c.2
  rw [← show (⟨_, h⟩ : τ) = c from Subtype.ext (hT c), coe_lambdaCoord hS τ x h]
  simp only [hT]
  rfl

/-- An analytic diffeomorphism between positive orthants is continuous. -/
theorem continuous_of_isPositiveAnalyticDiffeomorphism {σ τ : Type*}
    {P : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}} (h : IsPositiveAnalyticDiffeomorphism P) :
    Continuous P := by
  obtain ⟨_, _, -, -, -, ⟨G, hG, h⟩, -⟩ := h
  refine continuous_pi fun c => continuous_induced_rng.2 ?_
  have hc : Continuous fun f : σ → {r : ℝ // 0 < r} => G fun c => f c :=
    hG.continuousOn.comp_continuous (by fun_prop) fun f c => (f c).2
  exact ((continuous_apply c).comp hc).congr fun f => congrFun (h f) c


/-- **Flips and mapping classes preserve the two-form and the fibre action.**

Route: lambda lengths are coordinates of decorated Teichmüller space.  There a flip is the change
between the coordinates of two triangulations (`isPtolemyMove_iff`), a mapping class acts through
decorated points (`Teichmuller.DecoratedSpace.lambdaLength_mappingClass_proved`), and the fibre
action changes the horocycles (`smul_lambdaCoord`).  A corner with the sides `a`, `b` and the
opposite side `c` trivialises the bundle by `√(a b / c)` (`isPrincipalBundle_edgeAction`).  Changes
of coordinates between triangulations with one orientation keep the two-form, which is half the
Weil–Petersson form (`pullbackTwoForm_triangleTwoForm`); for a mapping class `m` these are the
image of `T` under `m` and `T`, which have one orientation when `m` preserves an orientation in
singular homology (`positiveCharts_congr_of_preservesOn`).  The arcs of a flipped triangulation have
faces with the orientation of `T` (`exists_idealTriangulation_positiveCharts_eq`). -/
theorem flip_mappingClass_preserve_proved (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) {F : Type} [Fintype F] {τ : Set (IsotopyClass S)} [Fintype τ]
    (T : Surface.IdealTriangulation S F τ) (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    let V := {q : Sbar // q ∉ Set.range ι}
    let Pos := {r : ℝ // 0 < r}
    letI _act (σ : Set (IsotopyClass S)) : MulAction (V → Pos) (σ → Pos) := fibreAction ι σ
    let orbit (σ : Set (IsotopyClass S)) : (σ → Pos) → _ :=
      Quotient.mk (MulAction.orbitRel (V → Pos) (σ → Pos))
    (∀ (σ : Set (IsotopyClass S)) [Fintype σ],
      (∃ x y, IsotopyClass.IsPtolemyMove ⟨τ, x⟩ ⟨σ, y⟩) →
      let OrientsAsT {F' : Type} (T' : Surface.IdealTriangulation S F' σ) : Prop :=
        (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) ∧ positiveCharts T' = positiveCharts T
      (∃ (F' : Type) (T' : Surface.IdealTriangulation S F' σ), OrientsAsT T') ∧
      ∃ P : (τ → Pos) → σ → Pos,
        IsPtolemyMap P ∧ IsPositiveAnalyticDiffeomorphism P ∧
        IsPrincipalBundleMorphism (V → Pos) (orbit τ) (orbit σ) P ∧
        (∃ (F' : Type) (_ : Fintype F') (T' : Surface.IdealTriangulation S F' σ),
          (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) ∧ positiveCharts T' = positiveCharts T) ∧
        ∀ (F' : Type) [Fintype F'] (T' : Surface.IdealTriangulation S F' σ),
          (∀ c : σ, IsotopyClass.mk (T'.edgeSet c) = c) → positiveCharts T' = positiveCharts T →
          ∀ Φ : (τ → ℝ) → σ → ℝ, (∀ x c, Φ (fun e => x e) c = P x c) → ∀ (x : τ → Pos) v w,
            pullbackTwoForm Φ (triangleTwoForm T') (fun e => x e) v w =
              triangleTwoForm T (fun e => x e) v w) ∧
    ∃ ρ : Homeomorph.MappingClassGroup S → (τ → Pos) → τ → Pos, ∀ m : S ≃ₜ S,
      IsMappingClassMap ι m (some τ) (ρ (.mk m)) ∧ IsPositiveAnalyticDiffeomorphism (ρ (.mk m)) ∧
      (∃ π : Equiv.Perm V, IsPuncturePermutation ι m π ∧
        ∀ (f : V → Pos) (x : τ → Pos), ρ (.mk m) (f • x) = (f ∘ π.symm) • ρ (.mk m) x) ∧
      ∀ o : TopManifold.Orientation 2 S, o.PreservesOn o m Set.univ →
        ∀ Φ : (τ → ℝ) → τ → ℝ, (∀ x c, Φ (fun e => x e) c = ρ (.mk m) x c) →
          ∀ (x : τ → Pos) v w,
            pullbackTwoForm Φ (triangleTwoForm T) (fun e => x e) v w =
              triangleTwoForm T (fun e => x e) v w := by
  intro V Pos orbit
  have hτ := isIdealTriangulation_of_edgeSet T hT
  have hbij := (DecoratedSpace.lambdaCoord_bijective hS (hasLambdaCoordinates hS) hτ).2
  have hcoord : ∀ x : DecoratedSpace ι, (fun e => x.lambdaLength (T.edgeSet e)) =
      fun e => (lambdaCoord τ x e : ℝ) := fun x => funext (lambdaLength_edgeSet hS T hT x)
  refine ⟨fun σ _ hflip => ?_, ?_⟩
  · obtain ⟨_, _, F₁, E₁, -, T₁, -, -, -, -, -, -, -, -, -, hσ, -⟩ := id hflip
    have hσ : IsotopyClass.IsIdealTriangulation σ := ⟨F₁, E₁, T₁, hσ⟩
    obtain ⟨P, hPan, hP⟩ := exists_changeMap hS hτ hσ
    obtain ⟨F₀, T₀, hT₀, hTT₀⟩ := exists_idealTriangulation_positiveCharts_eq hS T hσ
    have := T₀.finite_faces
    refine ⟨⟨F₀, T₀, hT₀, hTT₀⟩, P, fun x y => ?_, hPan, ⟨isPrincipalBundle_fibreAction hS T hT,
      isPrincipalBundle_fibreAction hS T₀ hT₀, ?_, fun f x => ?_⟩,
      ⟨F₀, .ofFinite F₀, T₀, hT₀, hTT₀⟩, fun F' _ T' hT' hTT' Φ hΦ x v w => ?_⟩
    · obtain ⟨x, rfl⟩ := hbij x
      rw [hP]
      exact isPtolemyMove_iff hS hflip x y
    · exact continuous_of_isPositiveAnalyticDiffeomorphism hPan
    · obtain ⟨x, rfl⟩ := hbij x
      rw [hP]
      exact (congrArg P (smul_lambdaCoord hS hτ f x)).trans
        ((hP _).trans (smul_lambdaCoord hS hσ f x).symm)
    · refine (pullbackTwoForm_triangleTwoForm hS hgn T T' hTT' (fun x => ?_) fun e => (x e).2).2 v w
      rw [hcoord, funext (lambdaLength_edgeSet hS T' hT' x)]
      exact funext fun c => (hΦ _ c).trans (by rw [hP])
  · obtain ⟨-, -, -, _, ρ₀, -, hρ₀⟩ := DecoratedSpace.lambdaLength_mappingClass_proved hS hn hgn
    obtain ⟨ρ, hρ, han⟩ : ∃ ρ : Homeomorph.MappingClassGroup S → (τ → Pos) → τ → Pos,
        (∀ (m : S ≃ₜ S) (x : DecoratedSpace ι),
          ρ (.mk m) (lambdaCoord τ x) = lambdaCoord τ (DecoratedSpace.map m x)) ∧
        ∀ a, IsPositiveAnalyticDiffeomorphism (ρ a) :=
      ⟨ρ₀ τ, fun m x => ((hρ₀ τ hτ).2.1 m x _ _ fun A hA _ =>
        ⟨coe_lambdaCoord hS _ x hA, coe_lambdaCoord hS _ _ hA⟩).symm, (hρ₀ τ hτ).2.2.2.2.1⟩
    refine ⟨ρ, fun m => ⟨fun x y => ?_, han _, ?_, fun o hm Φ hΦ x v w => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := hbij x
      rw [hρ]
      have h := DecoratedSpace.reflTransGen_isPtolemyMove_iff hS (hasPtolemyRelation hS)
        (PtolemyRepresentation.isIdealTriangulation_mapWeights (a := lambdaPoint τ x) hτ m) hτ
        (DecoratedSpace.map m x) y
      rwa [← mapWeights_lambdaPoint hS] at h
    · refine ⟨⟨_, _, DecoratedSpace.punctureMap_symm_apply hS m,
        DecoratedSpace.punctureMap_symm_apply hS m.symm⟩, DecoratedSpace.tendsto_punctureMap hS m,
        fun f x => ?_⟩
      obtain ⟨x, rfl⟩ := hbij x
      rw [hρ]
      refine (congrArg (ρ _) (smul_lambdaCoord hS hτ f x)).trans ((hρ m _).trans ?_)
      rw [map_rescale]
      exact (smul_lambdaCoord hS hτ _ _).symm
    · refine (pullbackTwoForm_triangleTwoForm hS hgn (T.congr m) T
        (positiveCharts_congr_of_preservesOn hS T hm).symm (fun x => ?_) fun e => (x e).2).2 v w
      have hx : DecoratedSpace.map m (DecoratedSpace.map m.symm x) = x :=
        DecoratedSpace.map_symm_map hS m.symm x
      have hlen : (fun e => x.lambdaLength ((T.congr m).edgeSet e)) =
          fun e => (lambdaCoord τ (DecoratedSpace.map m.symm x) e : ℝ) := by
        rw [← hcoord]
        refine funext fun e => congrArg (fun δ => √2 * Real.exp (δ / 2)) ?_
        rw [T.congr_edgeSet, ← DecoratedSpace.signedLength_map_image hS m (.map m.symm x), hx]
      rw [hlen, hcoord]
      exact funext fun c => (hΦ _ c).trans (by rw [hρ, hx])

end FurtherTheorems.PennerBundle
