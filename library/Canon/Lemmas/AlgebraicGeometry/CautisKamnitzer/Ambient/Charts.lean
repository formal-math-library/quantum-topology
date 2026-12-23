/-
The charts of the varieties of chains under a change of the ambient space.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Chains

/-!
# Charts in a larger ambient space

For `n ≤ N ≤ M` the variety `Y_n` in blocks of length `N` is the one in blocks of length `M`: the
rings of the intersections of charts agree, with the restrictions and the actions of the torus.

## Main definitions and results

* `CautisKamnitzer.ambientAlgEquiv`: the isomorphism of rings on an intersection of charts.
* `CautisKamnitzer.ambientMap`: the isomorphism of diagrams of graded rings.
-/

open LaurentPolynomial LaurentCoaction AlgebraicGeometry

noncomputable section

namespace CautisKamnitzer

open Chain

variable {N M n : ℕ} (h : N ≤ M) (hN : n ≤ N) (hM : n ≤ M)

theorem frame_extend_wordFrame (v : Fin n → Fin 2) :
    Frame.extend h (wordFrame hN v) = wordFrame hM v :=
  rfl

theorem mem_chartFrames_iff (U : ChartSet n) (t : Frame M n) :
    t ∈ chartFrames hM U ↔ ∃ s ∈ chartFrames hN U, Frame.extend h s = t := by
  simp [chartFrames, frame_extend_wordFrame h hN hM]

/-- The universal chain of the smaller space is universal in the larger. -/
theorem isUniversalFor_extend_chartChain (U : ChartSet n) :
    ((chartChain hN U).extend h).IsUniversalFor (chartFrames hM U) :=
  (isUniversalFor_chartChain hN U).extend h hN (mem_chartFrames_iff h hN hM U)

/-- **The rings of intersections of charts do not depend on the ambient space.** -/
def ambientAlgEquiv (U : ChartSet n) : chartOverlap hM U ≃ₐ[ℂ] chartOverlap hN U :=
  Exists.choose ((isUniversalFor_chartChain hM U).exists_algEquiv
    (isUniversalFor_extend_chartChain h hN hM U))

/-- The isomorphism carries one universal chain to the other. -/
theorem map_ambientAlgEquiv (U : ChartSet n) :
    (chartChain hM U).map (ambientAlgEquiv h hN hM U).toAlgHom.toRingHom =
      (chartChain hN U).extend h :=
  Exists.choose_spec ((isUniversalFor_chartChain hM U).exists_algEquiv
    (isUniversalFor_extend_chartChain h hN hM U))

/-- It commutes with the restrictions. -/
theorem ambientAlgEquiv_chartRes {U V : ChartSet n} (hUV : U ≤ V) :
    (chartRes hN hUV).comp (ambientAlgEquiv h hN hM U).toAlgHom =
      (ambientAlgEquiv h hN hM V).toAlgHom.comp (chartRes hM hUV) := by
  refine (isUniversalFor_chartChain hM U).algHom_ext ?_
  refine Eq.trans (((chartChain hM U).map_map (ambientAlgEquiv h hN hM U).toAlgHom.toRingHom
    (chartRes hN hUV).toRingHom).symm.trans ?_)
      ((chartChain hM U).map_map (chartRes hM hUV).toRingHom
        (ambientAlgEquiv h hN hM V).toAlgHom.toRingHom)
  rw [map_ambientAlgEquiv, map_chartRes, map_ambientAlgEquiv, map_extend, map_chartRes]

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- It commutes with the actions of the torus. -/
theorem chartCoaction_ambientAlgEquiv (U : ChartSet n) :
    (chartCoaction hN d w U).comp (ambientAlgEquiv h hN hM U).toAlgHom =
      (GradedRingDiagram.mapCoeff (ambientAlgEquiv h hN hM U).toAlgHom).comp
        (chartCoaction hM d w U) := by
  let e := (ambientAlgEquiv h hN hM U).toAlgHom
  refine (isUniversalFor_chartChain hM U).algHom_ext ?_
  show (chartChain hM U).map ((chartCoaction hN d w U).toRingHom.comp e.toRingHom) =
    (chartChain hM U).map ((eval₂ (C.comp e.toRingHom) (unitT _)).comp
      (chartCoaction hM d w U).toRingHom)
  have hC : (eval₂ (C.comp e.toRingHom) (unitT (chartOverlap hN U))).comp C =
      C.comp e.toRingHom :=
    RingHom.ext fun x => eval₂_C _ _ x
  have hT : Units.map (eval₂ (C.comp e.toRingHom) (unitT (chartOverlap hN U)) :
      (chartOverlap hM U)[T;T⁻¹] →* (chartOverlap hN U)[T;T⁻¹]) (unitT (chartOverlap hM U)) =
        unitT (chartOverlap hN U) := Units.ext <| by
    show eval₂ _ _ (unitT (chartOverlap hM U) : (chartOverlap hM U)[T;T⁻¹]) = _
    rw [coe_unitT, eval₂_T, zpow_one]
  rw [← map_map, ← map_map, map_ambientAlgEquiv, map_extend,
    (chartCoaction_spec hN d w U).1, (chartCoaction_spec hM d w U).1,
    scale_zpow_map (isWeight_neg_torusWeight d w),
    map_map C, hC, ← map_map, map_ambientAlgEquiv, map_extend]
  exact (scale_extend h _ _ (fun p => by rw [hT]; rfl) _).symm

/-- **`Y_n` does not depend on the ambient space**: the isomorphism of diagrams of graded rings. -/
def ambientMap : GradedRingDiagram.Map (chartDiagram hN d w) (chartDiagram hM d w) where
  base U := U
  base_monotone := monotone_id
  app U := (ambientAlgEquiv h hN hM U).toAlgHom
  natural hUV f := DFunLike.congr_fun (ambientAlgEquiv_chartRes h hN hM hUV) f
  equivariant U f := DFunLike.congr_fun (chartCoaction_ambientAlgEquiv h hN hM d w U) f

theorem bijective_ambientMap_app (U : ChartSet n) :
    Function.Bijective ((ambientMap h hN hM d w).app U) :=
  (ambientAlgEquiv h hN hM U).bijective

end CautisKamnitzer

end
