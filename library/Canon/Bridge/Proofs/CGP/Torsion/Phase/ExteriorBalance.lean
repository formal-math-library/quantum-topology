/-
The balance of a field representing a charge on a chain in the exterior.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorTwist
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorOpposite

/-!
# The balance of a charge field

A field of the exterior of a tube whose Chern class is the class of a knot has on a spanning
chain of a component the balance given by the linking number of the knot with the component.

## Main results

* `Knot.Tube.SpaceReading.exists_hasBalance_of_hasChernClassOn`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Canon.FieldDegree Manifold3.IsChargeStructure

namespace Knot.Tube.SpaceReading

theorem neg_rimVec (β γ : ℝ) : -rimVec β γ = rimVec (-β) (-γ) := by
  rw [rimVec, rimVec, neg_vec, neg_zero]
  congr 1
  rw [← mul_neg]
  congr 1
  exact Complex.ext (by simp) (by simp)

theorem rimVec_ne_zero {β : ℝ} (hβ : β ≠ 0) : rimVec β 0 ≠ 0 := fun h => by
  have h' := congrArg Complex.re (vec_eq_zero.1 h).2
  simp [hβ] at h'

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  {l : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The balance of a field with the Chern class of a knot.** -/
theorem exists_hasBalance_of_hasChernClassOn
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {k : Fin n → ℤ} (hk : HasLinkingVector L l k) {V : Tube l}
    (hp : ∀ t, l 0 t ≠ S.toDiffeo.symm spherePole)
    {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hu : HasChernClassOn (range fun j => collar T j 1) T.exterior V u)
    (hu1 : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (u (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * ((-1 : ℝ) : ℂ)))
    (i : Fin n) (c : Fin S.link.numComponents → ℤ)
    {S₀ : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS₀ : S₀ ∈ chainsWithin S.spaceExterior 2)
    (hS₀b : singularBoundary _ 1 S₀ = tubeBoundary g.tubes (S.index i) c (1 / 8)) :
    ∃ Sc ∈ chainsWithin S.spaceExterior 2,
      singularBoundary _ 1 Sc = tubeBoundary g.tubes (S.index i) c (1 / 8) ∧
      g.HasBalance (S.index i) c (show (0 : ℝ) < 1 / 8 by norm_num) (S.read u) Sc
        (rimVec (-1) 0) (k i) := by
  obtain ⟨ū, ⟨u', huu', hopp⟩, uo, tw, hūo, htwist, htwu⟩ := hu
  have hū1 : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (ū (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * ((-1 / 2 : ℝ) : ℂ)) := by
    intro j x w hw
    rw [(isOppositeOn_apply_of_norm T hopp j x ⟨hw.ge, by rw [hw]; norm_num⟩).2,
      mfderiv_prod_eq_self]
    simp [hw, mul_comm w]
  have hu'1 : ∀ (j : Fin n) (x : ℝ) (w : ℂ), ‖w‖ = 1 →
      (u' (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w) (-(0 : ℝ), w * ((-1 / 2 : ℝ) : ℂ)) := by
    intro j x w hw
    rw [(isOppositeOn_apply_of_norm T hopp j x ⟨hw.ge, by rw [hw]; norm_num⟩).1,
      mfderiv_prod_eq_self]
    simp [hw, mul_comm w]
  obtain ⟨Sc, hSc, hScb, hdeg⟩ := S.exists_chain_twist g hs hk V hp hūo htwu.1 htwist
    (show (-1 / 2 : ℝ) < 0 by norm_num) hū1 i c hS₀ hS₀b
  refine ⟨Sc, hSc, hScb, ?_⟩
  have h03 : ∀ a x, S.read tw (g.rimLoop (S.index i) (1 / 8) a x) =
      S.read uo (g.rimLoop (S.index i) (1 / 8) a x) := fun a x => by
    refine S.read_congr (htwist.2.2 _ (S.rimLoop_mem g _ a x) fun hV => ?_)
    obtain ⟨j', b, w, hw, e'⟩ := S.exists_spaceMap_rimLoop g (S.index i) a x
    exact T.apply_notMem_interior_exterior j' b hw (e' ▸ htwist.1 hV)
  have hadd := S.degreeClass_read_add g (S.index i) c hs htwu hūo
    (show (-1 : ℝ) < 0 by norm_num) (show (-1 / 2 : ℝ) < 0 by norm_num) hu1 hū1 h03 hSc hScb
  have hop := S.degreeClass_read_opposite g (S.index i) c hs hopp huu'.2.1 hūo.1 hSc hScb
  have hhom := S.degreeClass_read_sub g (S.index i) c hs huu' (show (-1 : ℝ) < 0 by norm_num)
    (show (-1 / 2 : ℝ) < 0 by norm_num) hu1 hu'1 hSc hScb
  have hρ : rimVec (-1) 0 ≠ 0 := rimVec_ne_zero (by norm_num)
  have hρ' : rimVec (-1 / 2) 0 ≠ 0 := rimVec_ne_zero (by norm_num)
  have hhom' := congrArg negClass hhom
  rw [map_sub, ← degreeClass_fieldPush_neg (S.continuousOn_read huu'.2.1.1) hSc,
    ← degreeClass_fieldPush_neg (S.continuousOn_read huu'.1.1) hSc,
    g.negClass_rimArc (S.index i) c _ hρ hρ'] at hhom'
  rw [show rimVec (1 / 2) 0 = -rimVec (-1 / 2) 0 by rw [neg_rimVec]; norm_num] at hop
  show HasDegree _ _
  have hb : degreeClass (fieldPush (S.read u) 2 Sc) -
      degreeClass (fieldPush (fun y => -S.read u y) 2 Sc) +
        g.rimArc (S.index i) c (show (0 : ℝ) < 1 / 8 by norm_num) (rimVec (-1) 0)
          (-rimVec (-1) 0) =
      degreeClass (fieldPush (S.read tw) 2 Sc) - degreeClass (fieldPush (S.read uo) 2 Sc) := by
    have t1 := g.rimArc_trans (S.index i) c (show (0 : ℝ) < 1 / 8 by norm_num)
      (neg_ne_zero.2 hρ') hρ' hρ
    have t2 := g.rimArc_trans (S.index i) c (show (0 : ℝ) < 1 / 8 by norm_num)
      (neg_ne_zero.2 hρ) (neg_ne_zero.2 hρ') hρ
    have t3 := g.rimArc_trans (S.index i) c (show (0 : ℝ) < 1 / 8 by norm_num)
      (neg_ne_zero.2 hρ) hρ (neg_ne_zero.2 hρ)
    rw [g.rimArc_self (S.index i) c _ (neg_ne_zero.2 hρ)] at t3
    linear_combination (norm := abel) hadd + hop + hhom' + t1 + t2 + t3
  rw [hb]
  exact hdeg

end Knot.Tube.SpaceReading
