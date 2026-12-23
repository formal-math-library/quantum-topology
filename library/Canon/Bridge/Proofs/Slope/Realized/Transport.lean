/-
Straight surfaces under reflection and change of tube.
-/
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Realized
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.Tube.TameUniqueness

/-!
# Straight surfaces under reflection and change of tube

The reflection of the three-sphere carries a straight surface of slope `a` to one of slope `-a`,
and an injective surface of given slope and ratio passes to every preferred tube, smooth or not,
about a knot with ambient isotopic image.

## Main results

* `Canon.CableSurface.HasInjectiveSurface.mirror`
* `Canon.CableSurface.HasInjectiveSurface.of_areAmbientIsotopic`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable {τ : SolidTorus → SphereThree} {hτ : IsTube τ} {a : ℤ}

theorem meridianFlip_meridianFlip (x : Torus) : meridianFlip (meridianFlip x) = x :=
  Prod.ext rfl (inv_inv x.2)

theorem lineAngle_meridianFlip (a : ℤ) (x : Torus) :
    lineAngle a (meridianFlip x) = (lineAngle (-a) x)⁻¹ := by
  simp [lineAngle, meridianFlip, zpow_neg, mul_comm]

namespace StraightSurface

variable (S : StraightSurface hτ a)

/-- The reflected straight surface. -/
def mirror : StraightSurface (isTube_mirrorTube hτ) (-a) where
  carrier := mirrorExterior τ '' S.carrier
  numCircles := S.numCircles
  numCircles_pos := S.numCircles_pos
  numCircles_le := S.numCircles_le
  value := S.value⁻¹
  collar y := mirrorExterior τ (S.collar (meridianFlip y.1, y.2))
  isOpenEmbedding_collar := (mirrorExterior τ).isOpenEmbedding.comp
    (S.isOpenEmbedding_collar.comp (meridianFlip.isOpenEmbedding.prodMap .id))
  collar_zero x := by
    rw [S.collar_zero, ← boundaryTorus_mirrorTube hτ, meridianFlip_meridianFlip]
  collar_mem_iff x r := by
    rw [(mirrorExterior τ).injective.mem_set_image, S.collar_mem_iff, lineAngle_meridianFlip,
      inv_pow, inv_eq_iff_eq_inv]
  width y := mirrorExterior τ (S.width (((mirrorExterior τ).image S.carrier).symm y.1, y.2))
  isOpenEmbedding_width := (mirrorExterior τ).isOpenEmbedding.comp
    (S.isOpenEmbedding_width.comp
      (((mirrorExterior τ).image S.carrier).symm.isOpenEmbedding.prodMap .id))
  width_zero x := by
    rw [S.width_zero]
    exact congrArg Subtype.val (((mirrorExterior τ).image S.carrier).apply_symm_apply x)
  side z := -S.side z⁻¹
  side_eq z hz := by
    rcases S.side_eq z⁻¹ (by rw [inv_pow, hz, inv_inv]) with h | h
    · exact .inr (congrArg Neg.neg h)
    · exact .inl (by rw [h, neg_neg])
  side_ne z z' hz hz' hne := by
    rw [S.side_ne z⁻¹ z'⁻¹ (by rw [inv_pow, hz, inv_inv]) (by rw [inv_pow, hz', inv_inv])
      fun h => hne (inv_injective h)]
  drift := -S.drift
  width_collar x r t h := by
    have h' : lineAngle a (meridianFlip x) ^ S.numCircles = S.value := by
      rw [lineAngle_meridianFlip, inv_pow, h, inv_inv]
    have hw : ((mirrorExterior τ).image S.carrier).symm
        ⟨mirrorExterior τ (S.collar (meridianFlip x, r)),
          mem_image_of_mem _ ((S.collar_mem_iff _ _).2 h')⟩ =
          ⟨S.collar (meridianFlip x, r), (S.collar_mem_iff _ _).2 h'⟩ :=
      ((mirrorExterior τ).image S.carrier).symm_apply_eq.2 (Subtype.ext rfl)
    rw [hw, S.width_collar _ _ _ h']
    simp only [lineAngle_meridianFlip]
    refine congrArg (fun y => mirrorExterior τ (S.collar (y, r))) (Prod.ext ?_ ?_)
    · simp [meridianFlip]
    · simp only [meridianFlip, Homeomorph.coe_prodCongr, Prod.map_snd, Homeomorph.coe_inv, mul_inv,
        ← Circle.exp_neg]
      congr 2
      push_cast
      ring
  isClosed_carrier := (mirrorExterior τ).isClosedMap _ S.isClosed_carrier
  isConnected_carrier :=
    S.isConnected_carrier.image _ (mirrorExterior τ).continuous.continuousOn
  isSurface := S.isSurface.of_homeomorph ((mirrorExterior τ).image S.carrier)
  euler := S.euler
  hasEulerChar := S.hasEulerChar.of_homeomorph ((mirrorExterior τ).image S.carrier)

variable {S}

/-- The reflected surface is boundary injective when the surface is. -/
theorem IsBoundaryInjective.mirror (h : S.IsBoundaryInjective) :
    S.mirror.IsBoundaryInjective := by
  intro x y α β hβ hαβ
  let e := mirrorExterior τ
  let i := e.image S.carrier
  have hrange : ∀ z, e z ∈ range ((isTube_mirrorTube hτ).isTubeFamily.boundaryTorus ()) ↔
      z ∈ range (hτ.isTubeFamily.boundaryTorus ()) := fun z => by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨meridianFlip u, e.injective ?_⟩
      rw [← boundaryTorus_mirrorTube hτ, meridianFlip_meridianFlip, hu]
    · rintro ⟨u, rfl⟩
      exact ⟨meridianFlip u, boundaryTorus_mirrorTube hτ u⟩
  obtain ⟨γ, hγ, hH⟩ := h (i.symm x) (i.symm y) (α.map i.symm.continuous)
    (β.map e.symm.continuous) (fun t => (hrange _).1 (by
      show e (e.symm (β t)) ∈ _
      rw [e.apply_symm_apply]
      exact hβ t))
    (hαβ.map ⟨e.symm, e.symm.continuous⟩)
  refine ⟨(γ.map i.continuous).cast (i.apply_symm_apply x).symm (i.apply_symm_apply y).symm,
    fun t => (hrange _).2 (hγ t), ?_⟩
  obtain ⟨H⟩ := hH
  exact ⟨{
    toFun := fun u => i (H u)
    continuous_toFun := i.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congrArg i (H.apply_zero t)).trans (i.apply_symm_apply _)
    map_one_left := fun t => congrArg i (H.apply_one t)
    prop' := fun s t ht => (congrArg i (H.prop' s t ht)).trans (i.apply_symm_apply _) }⟩

end StraightSurface

/-- The reflection changes the sign of the slope and keeps the ratio. -/
theorem HasInjectiveSurface.mirror {s x : ℚ} (h : HasInjectiveSurface hτ s x) :
    HasInjectiveSurface (isTube_mirrorTube hτ) (-s) x := by
  obtain ⟨a, S, hinj, hbd, rfl, rfl⟩ := h
  exact ⟨-a, S.mirror, hinj.image _, hbd.mirror, by push_cast; rfl, rfl⟩

/-- An injective surface passes to every preferred tube about an ambient isotopic core. -/
theorem HasInjectiveSurface.of_areAmbientIsotopic {s x : ℚ} (h : HasInjectiveSurface hτ s x)
    (ho : IsOrientationPreservingTube τ) (hn : IsSeifertFramed τ)
    {τ' : SolidTorus → SphereThree} {hτ' : IsTube τ'} (ho' : IsOrientationPreservingTube τ')
    (hn' : IsSeifertFramed τ') (hA : AreAmbientIsotopic (tubeCore τ) (tubeCore τ')) :
    HasInjectiveSurface hτ' s x := by
  obtain ⟨g, hg, hgK⟩ := hA
  have h1 : HasInjectiveSurface (hτ.homeomorph_comp g) s x :=
    h.map (knotExteriorHomeomorph g τ) (one_mul 1) fun u => Subtype.ext (by rw [zpow_one]; rfl)
  obtain ⟨e, ψ, hψ, he⟩ := exists_homeomorph_knotExterior_eq (hτ.homeomorph_comp g) hτ'
    (ho.homeomorph_comp hg.isOrientationPreservingEmbedding) ho' (hn.homeomorph_comp g) hn'
    (by rw [tubeCore_homeomorph_comp, hgK])
  rcases hψ with rfl | rfl
  · exact h1.map e (one_mul 1) fun u => by rw [zpow_one]; exact (he u).symm
  · exact h1.map e (show (-1 : ℤ) * -1 = 1 by norm_num) fun u => by
      rw [zpow_neg_one]; exact (he u).symm

end Canon.CableSurface

end
