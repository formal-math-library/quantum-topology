/-
Idealizations of continuous maps as equivariant maps of the lifted vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ClosedLift
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.Triangulation.OrderedGluingCycle

/-!
# Vertex maps of idealizations

If the lifts of an idealization extend to the closed tetrahedra, its points at infinity are given by
an equivariant map at the corners over points of hyperbolic space and are the parabolic fixed points
at the others. Conversely lifts of the closed tetrahedra and such a map give an idealization.

## Main definitions and results

* `Hyperbolic.IdealizationData.exists_vertexMap`
* `Hyperbolic.IdealizationData.ofVertexMap`
-/

noncomputable section

open Filter Topology Set
open scoped MatrixGroups OnePoint

namespace Hyperbolic

/-- The point at infinity given to a point of the enlarged space by a map `ψ`: `ψ x` at a point of
hyperbolic space, and a parabolic fixed point itself at that point. -/
def CuspidalHalfSpace.idealPoint {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (ψ : UpperHalfSpace → OnePoint ℂ) : CuspidalHalfSpace Γ → OnePoint ℂ
  | Sum.inl x => ψ x
  | Sum.inr p => p.1

/-- Translation moves the points given by an equivariant map. -/
theorem CuspidalHalfSpace.idealPoint_translate {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {ψ : UpperHalfSpace → OnePoint ℂ} {g : SL(2, ℂ)} (hg : moebius g ∈ Γ)
    (hψ : ∀ x, ψ (moebius g x) = moebiusAtInfinity g (ψ x)) (x : CuspidalHalfSpace Γ) :
    idealPoint ψ (translate g hg x) = moebiusAtInfinity g (idealPoint ψ x) := by
  rcases x with x | p
  exacts [hψ x, rfl]

/-- The point of hyperbolic space that a point of the enlarged space is; a fixed point if it is a
parabolic fixed point. -/
def CuspidalHalfSpace.toPoint {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} :
    CuspidalHalfSpace Γ → UpperHalfSpace
  | Sum.inl x => x
  | Sum.inr _ => UpperHalfSpace.mk 0 1 one_pos

/-- It is this point. -/
theorem CuspidalHalfSpace.ofPoint_toPoint {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : CuspidalHalfSpace Γ} (hx : x ∈ range ofPoint) : ofPoint x.toPoint = x := by
  obtain ⟨y, rfl⟩ := hx
  rfl

/-- **The vertex map of an idealization.** If the lifts extend to the corners, then the points at
infinity of the corners are given by an equivariant map at the corners over hyperbolic space and are
the parabolic fixed points at the others. -/
theorem IdealizationData.exists_vertexMap {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ}
    (D : IdealizationData S.Γ K φ)
    {L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)}
    (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      L t x = CuspidalHalfSpace.ofPoint (D.lift t x))
    (hLp : ∀ t i p, L t (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp p → D.point t i = p.1) :
    ∃ ψ : K.Space → UpperHalfSpace → OnePoint ℂ,
      (∀ g : SL(2, ℂ), moebius g ∈ S.Γ → ∀ w x,
        ψ w (moebius g x) = moebiusAtInfinity g (ψ w x)) ∧
      ∀ t i, CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
        (L t (stdSimplex.vertex i)) = D.point t i := by
  let _ := CompleteStructure.infinityAction hΓ
  have hfree : ∀ (γ : S.Γ) (q : UpperHalfSpace), γ • q = q → γ = 1 := fun γ q hq =>
    Subtype.ext (S.free γ.1 γ.2 q hq)
  have hinf (g : SL(2, ℂ)) (hg : moebius g ∈ S.Γ) (p : OnePoint ℂ) :
      (⟨moebius g, hg⟩ : S.Γ) • p = moebiusAtInfinity g p :=
    SiteCells.moebiusAtInfinity_eq_of_moebius_eq
      (CompleteStructure.moebius_lift hΓ ⟨moebius g, hg⟩) p
  choose u hu hux using fun w : K.Space => EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun (q : UpperHalfSpace) (y : OnePoint ℂ) => ∀ t i (γ : S.Γ),
      K.toSpace t (stdSimplex.vertex i) = w →
      L t (stdSimplex.vertex i) = CuspidalHalfSpace.ofPoint (γ⁻¹ • q) → y = γ • D.point t i)
    (fun γ q y hy t i δ hw he => by
      rw [hy t i (γ⁻¹ * δ) hw (by rw [he, mul_inv_rev, inv_inv, mul_smul]), ← mul_smul,
        mul_inv_cancel_left])
    (fun q => by
      by_cases hex : ∃ t i, ∃ γ : S.Γ, K.toSpace t (stdSimplex.vertex i) = w ∧
        L t (stdSimplex.vertex i) = CuspidalHalfSpace.ofPoint (γ⁻¹ • q)
      · obtain ⟨t, i, γ, hw, he⟩ := hex
        refine ⟨γ • D.point t i, fun t' i' δ hw' he' => ?_, fun δ hδ => by
          rw [hfree δ q hδ, one_smul]⟩
        obtain ⟨g, hg, h₁, h₂⟩ := D.exists_translate_vertex_eq hL (hw.trans hw'.symm)
        rw [he, he', CuspidalHalfSpace.translate_ofPoint] at h₁
        rw [← h₂, ← hinf g hg, ← mul_smul]
        have h₃ : (⟨moebius g, hg⟩ : S.Γ) • γ⁻¹ • q = δ⁻¹ • q := Sum.inl_injective h₁
        rw [← mul_smul, eq_inv_smul_iff, ← mul_smul, ← mul_assoc] at h₃
        rw [mul_inv_eq_one.1 (hfree _ q h₃)]
      · exact ⟨∞, fun t i γ hw he => (hex ⟨t, i, γ, hw, he⟩).elim, fun δ hδ => by
          rw [hfree δ q hδ, one_smul]⟩)
  refine ⟨u, fun g hg w q => (hu w ⟨moebius g, hg⟩ q).trans (hinf g hg _), fun t i => ?_⟩
  rcases h : L t (stdSimplex.vertex i) with q | p
  · exact (hux _ q t i 1 rfl (by rw [inv_one, one_smul]; exact h)).trans (one_smul _ _)
  · exact (hLp t i p h).symm

/-- **An idealization from a vertex map.** Lifts of the closed tetrahedra that send only corners to
parabolic fixed points and an equivariant assignment of points at infinity to the lifted vertices,
with distinct values on each tetrahedron, give an idealization. -/
def IdealizationData.ofVertexMap {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ}
    (L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ))
    (hL : ∀ t x, CuspCompactification.mk (L t x) = φ (K.toSpace t x))
    (hp : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → L t x ∈ range CuspidalHalfSpace.ofPoint)
    (ψ : K.Space → UpperHalfSpace → OnePoint ℂ)
    (hψ : ∀ g : SL(2, ℂ), moebius g ∈ S.Γ → ∀ w x,
      ψ w (moebius g x) = moebiusAtInfinity g (ψ w x))
    (hd : ∀ t, Function.Injective fun i =>
      CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
        (L t (stdSimplex.vertex i))) :
    IdealizationData S.Γ K φ where
  regime := ⟨hΓ, S.free, S.properlyDiscontinuous⟩
  lift t x := (L t x).toPoint
  continuousOn_lift t := CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.continuousOn_iff.2
    ((L t).continuous.continuousOn.congr fun x hx => CuspidalHalfSpace.ofPoint_toPoint (hp t x hx))
  lift_spec t x hx := by rw [CuspidalHalfSpace.ofPoint_toPoint (hp t x hx), hL]
  point t i := CuspidalHalfSpace.idealPoint (ψ (K.toSpace t (stdSimplex.vertex i)))
    (L t (stdSimplex.vertex i))
  distinct := hd
  tendsto_lift t i := by
    have ht : Tendsto (fun x => CuspidalHalfSpace.ofPoint (L t x).toPoint)
        (𝓝[≠] stdSimplex.vertex i) (𝓝 (L t (stdSimplex.vertex i))) := by
      refine ((L t).continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx
      exact (CuspidalHalfSpace.ofPoint_toPoint (hp t x hx)).symm
    rcases h : L t (stdSimplex.vertex i) with q | q
    · rw [h] at ht
      exact .inr ⟨q, CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.tendsto_nhds_iff.2 ht⟩
    · rw [h] at ht
      exact .inl (CuspidalHalfSpace.tendsto_idealNhds ht)
  exists_glue a := by
    have hm {n : Fin 4} {x : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x ≠ stdSimplex.vertex j) :=
      stdSimplex.map_ne_vertex (Fin.succAbove_right_injective (p := n)) hx
    have hs (x : stdSimplex ℝ (Fin 3)) : K.toSpace a.1 (stdSimplex.map a.2.succAbove x) =
        K.toSpace (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x) :=
      K.toSpace_face_partner a x
    obtain ⟨g, hg, h⟩ := S.exists_translate_eq_of_mk_eq_simplex hΓ
      ⟨fun x => L a.1 (stdSimplex.map a.2.succAbove x),
        (L a.1).continuous.comp (stdSimplex.continuous_map _)⟩
      ⟨fun x => L (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x),
        (L (K.partner a).1).continuous.comp (stdSimplex.continuous_map _)⟩
      (fun x hx => hp _ _ (hm (stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 3) ≠ 1 by decide)
        (hx 0).ne' (hx 1).ne')))
      fun x => (hL _ _).trans ((congrArg φ (hs x)).trans (hL _ _).symm)
    refine ⟨g, hg, fun x hx => ?_, fun j => ?_⟩
    · have e := h x
      simp only [ContinuousMap.coe_mk] at e
      rw [← CuspidalHalfSpace.ofPoint_toPoint (hp _ _ (hm hx)),
        ← CuspidalHalfSpace.ofPoint_toPoint (hp (K.partner a).1 _ (hm hx))] at e
      exact Sum.inl_injective e
    · have e := h (stdSimplex.vertex j)
      have e' := hs (stdSimplex.vertex j)
      simp only [ContinuousMap.coe_mk, stdSimplex.map_vertex] at e e'
      rw [← e, ← e', CuspidalHalfSpace.idealPoint_translate hg (hψ g hg _)]

end Hyperbolic

end
