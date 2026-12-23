import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Levels
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleWirthmuller.Representatives

/-!
# Representatives given by maps on the plane

For indexing spaces `W` and `V` of the circle with complement the plane, the maps of a point of
`S^{W-T}`, a parameter and a point of the sphere `S^ℂ` that give representatives on `V`, for the
circle and for the roots of unity.
-/

open CategoryTheory OrthogonalGSpectrum Topology

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse Circle U}
  {s : ℕ+} {T W : 𝒰.indexingSet} (E : PlaneExtension s W) {A : Type} [TopologicalSpace A]
  {B : Set A}

/-- A map on `S^{W-T} × A × S^ℂ`, in the coordinate of the complement. -/
def coordMap {Z : Type*} [TopologicalSpace Z]
    (K : C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℂ, Z)) :
    C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × A × OnePoint ↥(E.V.1 ⊓ W.1ᗮ), Z) :=
  K.comp ⟨fun x => ((x.1, x.2.1), E.coord.symm.onePointCongr x.2.2),
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (E.coord.symm.onePointCongr.continuous.comp (continuous_snd.comp continuous_snd))⟩

theorem sphereAct_some {z : Circle} {q q' : ↥(W.1 ⊓ T.1ᗮ)} (h : (q' : U) = 𝒰.act z q) :
    sphereAct W T z (.some q) = .some q' :=
  congrArg OnePoint.some (Subtype.ext h.symm)

theorem turnSphere_coord {z : Circle} {r r' : ↥(E.V.1 ⊓ W.1ᗮ)} (h : (r' : U) = 𝒰.act z r) :
    turnSphere (z ^ (s : ℕ)) (.some (E.coord.symm r)) = .some (E.coord.symm r') := by
  refine congrArg OnePoint.some (E.coord.injective (Subtype.ext ((E.act_coord z _).symm.trans ?_)))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact h.symm

theorem isJoinable_circle {X : GPrespectrum.{0, 0, 0} 𝒰}
    {K : C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℂ, X.space E.V)}
    (h₁ : ∀ y v, K ((.infty, y), v) = X.base E.V) (h₂ : ∀ p, K (p, .infty) = X.base E.V)
    (h₃ : ∀ q, ∀ y ∈ B, ∀ v, K ((q, y), v) = X.base E.V)
    (h₄ : ∀ z q y v, K ((sphereAct W T z q, y), turnSphere (z ^ (s : ℕ)) v) =
      X.act E.V z (K ((q, y), v))) : IsJoinable B (coordMap E K) where
  left y _ := h₁ y _
  right q y := h₂ (q, y)
  base q y hy _ := h₃ q y hy _
  act z q _ y r _ hq hr := (congrArg₂ (fun q v => K ((q, y), v)) (sphereAct_some hq)
    (turnSphere_coord E hr)).symm.trans (h₄ z (.some q) y (.some (E.coord.symm r)))

theorem isJoinable_roots {X : GPrespectrum.{0, 0, 0} (restrictUniverse (rootsOfUnity s) 𝒰)}
    {K : C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) × OnePoint ℂ, X.space (restrictIndex _ E.V))}
    (h₁ : ∀ y v, K ((.infty, y), v) = X.base (restrictIndex _ E.V))
    (h₂ : ∀ p, K (p, .infty) = X.base (restrictIndex _ E.V))
    (h₃ : ∀ q, ∀ y ∈ B, ∀ v, K ((q, y), v) = X.base (restrictIndex _ E.V))
    (h₄ : ∀ (h : rootsOfUnity s) q y v, K ((sphereAct W T h q, y), v) =
      X.act (restrictIndex _ E.V) h (K ((q, y), v))) :
    IsJoinable (T := restrictIndex _ T) (W := restrictIndex _ W) (V := restrictIndex _ E.V) B
      (coordMap E K) where
  left y _ := h₁ y _
  right q y := h₂ (q, y)
  base q y hy _ := h₃ q y hy _
  act h q _ y r r' hq hr := by
    have hh : ((h : Circle) ^ (s : ℕ) : Circle) = 1 := h.2
    have e := turnSphere_coord E (z := h) (r := r) (r' := r') hr
    rw [hh, turnSphere_one] at e
    exact (congrArg₂ (fun q v => K ((q, y), v)) (sphereAct_some hq) e).symm.trans
      (h₄ h (.some q) y (.some (E.coord.symm r)))

end ComplementaryLemmas.TransferMaps
