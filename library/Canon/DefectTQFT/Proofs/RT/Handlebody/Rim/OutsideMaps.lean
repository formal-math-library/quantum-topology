/-
Maps of space carrying the outside of the handlebody onto itself, as diffeomorphisms of it.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceMaps
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain

/-!
# Diffeomorphisms of the outside from maps of space

A map of space that carries the outside of the handlebody onto itself, keeps its inside, is
smooth there with its inverse and moves nothing far from the origin is, read through the
inversion, a diffeomorphism of the outside that keeps the orientation.

## Main definitions

* `DefectTQFT.HandlebodyModel.outsideMap`: a map of space read through the inversion.
* `DefectTQFT.HandlebodyModel.surfacePlace`: a point of the surface in space.

## Main results

* `DefectTQFT.HandlebodyModel.exists_diffeo_of_outsideMaps`: the diffeomorphism and its
  restriction to the surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB
open DGGPR.StateSpace (Handlebody.solid Handlebody.openSolid)
open DGGPR.StateSpace.SphereGluing (turnInv turnInv_turnInv turnInv_ne_zero sq_sum_pos)
open DGGPR.StateSpace
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

open Classical in
/-- A map of space read through the inversion, with the origin fixed. -/
def outsideMap (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p = 0 then 0 else turnInv (G (turnInv p))

/-- A point of the surface in space. -/
def surfacePlace (g : ℕ) (y : (Handlebody.surface g).carrier) : ℝ × ℝ × ℝ :=
  Handlebody.toSpace g ((Handlebody.bordism g).outEnd y)

theorem rounded_surfacePlace (y : (Handlebody.surface g).carrier) :
    rounded (g + 1) (Skein.ofCoords3 (surfacePlace g y)) =
      Canon.StandardCollar.level (g + 1) / 2 := by
  show rounded (g + 1) (Skein.ofCoords3 (Handlebody.toSpace g
    ((Handlebody.bordism g).outCollar (Manifold.halfLineMk 0, y)))) = _
  rw [Handlebody.toSpace_outCollar, Skein.ofCoords3_coords3,
    Canon.DoubleModel.rounded_spaceCollar]
  show Canon.DoubleModel.collarLevel (g + 1) (Manifold.halfLineCoord (Manifold.halfLineMk 0)) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, Canon.DoubleModel.collarLevel_zero]

theorem surfacePlace_notMem (y : (Handlebody.surface g).carrier) :
    surfacePlace g y ∉ Handlebody.openSolid g := fun h =>
  lt_irrefl _ (lt_of_lt_of_eq (show Canon.StandardCollar.level (g + 1) / 2 <
    rounded (g + 1) (Skein.ofCoords3 (surfacePlace g y)) from h) (rounded_surfacePlace y))

theorem surfacePlace_mem (y : (Handlebody.surface g).carrier) :
    surfacePlace g y ∈ Handlebody.solid g :=
  (rounded_surfacePlace y).ge

theorem injective_surfacePlace : Injective (surfacePlace g) := fun _ _ h =>
  congrArg Prod.snd ((Handlebody.bordism g).isOpenEmbedding_outCollar.injective
    (Handlebody.injective_toSpace g h) :
      ((Manifold.halfLineMk 0, _) : EuclideanHalfSpace 1 × _) = (Manifold.halfLineMk 0, _))

theorem contMDiff_surfacePlace : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (surfacePlace g) :=
  (Handlebody.contMDiff_toSpace g).comp (Handlebody.bordism g).contMDiff_outEnd

/-- The foot of a point of the boundary is the point of the surface over it. -/
theorem surfacePlace_collarCoord {p : ℝ × ℝ × ℝ} (h : p ∉ Handlebody.openSolid g)
    (h' : p ∈ Handlebody.solid g) : surfacePlace g (collarCoord g p).1 = p :=
  (toSpace_outEnd_collarCoord (le_antisymm (not_lt.1 h) h')).2

/-- The end of the outside over the surface is the inverted surface. -/
theorem toSpace_inEnd (y : (Handlebody.surface g).carrier) :
    Complement.toSpace g ((Complement.bordism g).inEnd y) = turnInv (surfacePlace g y) := by
  show Complement.toSpace g ((Complement.bordism g).inCollar (Manifold.halfLineMk 0, y)) =
    turnInv (Handlebody.toSpace g ((Handlebody.bordism g).outCollar (Manifold.halfLineMk 0, y)))
  have e : (Manifold.halfLineMk (0 : ℝ)).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rw [Complement.toSpace_inCollar, Handlebody.toSpace_outCollar, e, neg_zero]

variable {G G' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem outsideMap_turnInv {q : ℝ × ℝ × ℝ} (hq : q ≠ 0) :
    outsideMap G (turnInv q) = turnInv (G q) := by
  rw [outsideMap, if_neg (turnInv_ne_zero hq), turnInv_turnInv]

theorem ne_zero_of_notMem {q : ℝ × ℝ × ℝ} (hq : q ∉ Handlebody.openSolid g) : q ≠ 0 :=
  fun e => hq (e ▸ SphereGluing.zero_mem_openSolid g)

theorem mapsTo_outsideMap
    (hG : ∀ p ∉ Handlebody.openSolid g, G p ∉ Handlebody.openSolid g) :
    MapsTo (outsideMap G) (Complement.solid g) (Complement.solid g) := by
  intro p hp
  by_cases h : p = 0
  · exact Or.inl (by rw [outsideMap, if_pos h])
  · rw [outsideMap, if_neg h]
    exact Or.inr (by rw [turnInv_turnInv]; exact hG _ (hp.resolve_left h))

theorem outsideMap_outsideMap
    (hG : ∀ p ∉ Handlebody.openSolid g, G p ∉ Handlebody.openSolid g)
    (hl : ∀ p ∉ Handlebody.openSolid g, G' (G p) = p) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Complement.solid g) : outsideMap G' (outsideMap G p) = p := by
  by_cases h : p = 0
  · simp [outsideMap, h]
  · have hq := hp.resolve_left h
    rw [outsideMap, outsideMap, if_neg h, if_neg (turnInv_ne_zero (ne_zero_of_notMem (hG _ hq))),
      turnInv_turnInv, hl _ hq, turnInv_turnInv]

/-- Near the origin the inverted map is the identity. -/
theorem outsideMap_eventuallyEq {M : ℝ}
    (hfar : ∀ p : ℝ × ℝ × ℝ, M ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → G p = p) :
    outsideMap G =ᶠ[𝓝 0] id := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by fun_prop
  have h0 : (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) 0 < 1 / (|M| + 1) := by
    simp only [Prod.fst_zero, Prod.snd_zero]
    have : 0 < |M| + 1 := by positivity
    simpa using this
  filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds h0)] with p hp
  by_cases h : p = 0
  · simp [outsideMap, h]
  have hs := sq_sum_pos h
  rw [outsideMap, if_neg h, hfar _ ?_, turnInv_turnInv, id]
  have e : (turnInv p).1 ^ 2 + (turnInv p).2.1 ^ 2 + (turnInv p).2.2 ^ 2 =
      1 / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
    simp only [turnInv]
    field_simp
  rw [e, le_div_iff₀ hs]
  rw [lt_div_iff₀ (by positivity)] at hp
  nlinarith [le_abs_self M]

theorem contDiffWithinAt_outsideMap {M : ℝ}
    (hs : ∀ p ∉ Handlebody.openSolid g,
      ContDiffWithinAt ℝ ∞ G (Handlebody.openSolid g)ᶜ p)
    (hG : ∀ p ∉ Handlebody.openSolid g, G p ∉ Handlebody.openSolid g)
    (hfar : ∀ p : ℝ × ℝ × ℝ, M ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → G p = p)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Complement.solid g) :
    ContDiffWithinAt ℝ ∞ (outsideMap G) (Complement.solid g) p := by
  by_cases h : p = 0
  · subst h
    exact (contDiffAt_id.congr_of_eventuallyEq
      (outsideMap_eventuallyEq hfar)).contDiffWithinAt
  have hq := hp.resolve_left h
  have h1 : ContDiffAt ℝ ∞ turnInv p := (contMDiffAt_turnInv h).contDiffAt
  have h2 : ContDiffAt ℝ ∞ turnInv (G (turnInv p)) :=
    (contMDiffAt_turnInv (ne_zero_of_notMem (hG _ hq))).contDiffAt
  have h3 : ContDiffWithinAt ℝ ∞ (fun x => turnInv (G (turnInv x)))
      (Complement.solid g ∩ {0}ᶜ) p :=
    h2.comp_contDiffWithinAt (f := fun x => G (turnInv x)) p
      ((hs _ hq).comp (s := Complement.solid g ∩ {0}ᶜ) p h1.contDiffWithinAt
        fun _ hx => hx.1.resolve_left hx.2)
  refine (h3.congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds h)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [outsideMap, if_neg (show ¬ x = 0 from hx.2)]
  · rw [outsideMap, if_neg h]

/-- A map of space keeping the outside gives a smooth map of it. -/
theorem contMDiff_outsideLift {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : MapsTo H (Complement.solid g) (Complement.solid g))
    (hs : ∀ p ∈ Complement.solid g, ContDiffWithinAt ℝ ∞ H (Complement.solid g) p) :
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      fun w => Complement.ofSpace g (H (Complement.toSpace g w)) := by
  have hmem : ∀ w, Complement.toSpace g w ∈ Complement.solid g := fun w =>
    Complement.range_toSpace g ▸ mem_range_self w
  intro w
  have h1 : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun w => H (Complement.toSpace g w)) w :=
    ((hs _ (hmem w)).contMDiffWithinAt.comp w
      (Complement.contMDiff_toSpace g).contMDiffAt.contMDiffWithinAt
      fun v (_ : v ∈ univ) => hmem v).contMDiffAt univ_mem
  let f₀ : (Complement.bordism g).carrier → (Complement.domain g).Space := fun v =>
    Complement.toDomain g (Complement.ofSpace g (H (Complement.toSpace g v)))
  have e : ∀ v, (Complement.domain g).val (f₀ v) = Skein.ofCoords3 (H (Complement.toSpace g v)) :=
    fun v => by
    have h := Complement.toSpace_ofSpace g (hH (hmem v))
    exact (Skein.ofCoords3_coords3 _).symm.trans (congrArg Skein.ofCoords3 h)
  have h2 : ContMDiffWithinAt (𝓡∂ (2 + 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ f₀ univ w :=
    (Complement.domain g).contMDiffWithinAt_of_val
      (((Skein.ofCoords3.contMDiff.contMDiffAt.comp w h1).congr_of_eventuallyEq
        (Eventually.of_forall e)).contMDiffWithinAt)
  refine (((Complement.spaceDiffeomorph g).contMDiff.contMDiffAt).comp w
    (h2.contMDiffAt univ_mem)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  exact ((Complement.spaceDiffeomorph g).apply_symm_apply _).symm

variable (hG : ∀ p ∉ Handlebody.openSolid g,
    G p ∉ Handlebody.openSolid g ∧ (G p ∈ Handlebody.solid g ↔ p ∈ Handlebody.solid g))
  (hG' : ∀ p ∉ Handlebody.openSolid g,
    G' p ∉ Handlebody.openSolid g ∧ (G' p ∈ Handlebody.solid g ↔ p ∈ Handlebody.solid g))
  (hs : ∀ p ∉ Handlebody.openSolid g, ContDiffWithinAt ℝ ∞ G (Handlebody.openSolid g)ᶜ p)

include hG hs in
theorem contMDiff_footLift :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun y : (Handlebody.surface g).carrier =>
      (collarCoord g (G (surfacePlace g y))).1 := by
  intro y
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  obtain ⟨a1, a2⟩ := hG _ (surfacePlace_notMem y)
  have e : rounded (g + 1) (Skein.ofCoords3 (G (surfacePlace g y))) =
      Canon.StandardCollar.level (g + 1) / 2 :=
    le_antisymm (not_lt.1 a1) (a2.2 (surfacePlace_mem y))
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y => G (surfacePlace g y)) y :=
    ((hs _ (surfacePlace_notMem y)).contMDiffWithinAt.comp y
      contMDiff_surfacePlace.contMDiffAt.contMDiffWithinAt
      fun v (_ : v ∈ univ) => surfacePlace_notMem v).contMDiffAt univ_mem
  exact (contMDiffAt_fst.comp _ (contMDiffAt_collarCoord
    (by rw [e]; linarith) (by rw [e]; linarith))).comp y h1

include hG hG' hs in
/-- **A map of space carrying the outside onto itself is a diffeomorphism of it**, and so is its
restriction to the surface. -/
theorem exists_diffeo_of_outsideMaps
    (hs' : ∀ p ∉ Handlebody.openSolid g, ContDiffWithinAt ℝ ∞ G' (Handlebody.openSolid g)ᶜ p)
    (hl : ∀ p ∉ Handlebody.openSolid g, G' (G p) = p)
    (hr : ∀ p ∉ Handlebody.openSolid g, G (G' p) = p) {M : ℝ}
    (hfar : ∀ p : ℝ × ℝ × ℝ, M ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → G p = p ∧ G' p = p) :
    ∃ (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (Complement.bordism g).carrier)
      (f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier),
      (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ ∧
      (∀ w, Complement.toSpace g (Ψ w) = outsideMap G (Complement.toSpace g w)) ∧
      (∀ w, Complement.toSpace g (Ψ.symm w) = outsideMap G' (Complement.toSpace g w)) ∧
      (∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y)) ∧
      ∀ y, surfacePlace g (f y) = G (surfacePlace g y) := by
  have hmem : ∀ w, Complement.toSpace g w ∈ Complement.solid g := fun w =>
    Complement.range_toSpace g ▸ mem_range_self w
  have hm := mapsTo_outsideMap fun p hp => (hG p hp).1
  have hm' := mapsTo_outsideMap fun p hp => (hG' p hp).1
  have hts := fun p => Complement.toSpace_ofSpace g (p := p)
  let Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (Complement.bordism g).carrier :=
    { toFun := fun w => Complement.ofSpace g (outsideMap G (Complement.toSpace g w))
      invFun := fun w => Complement.ofSpace g (outsideMap G' (Complement.toSpace g w))
      left_inv := fun w => by
        simp only [hts _ (hm (hmem w)), outsideMap_outsideMap (fun p hp => (hG p hp).1) hl (hmem w),
          Complement.ofSpace_toSpace]
      right_inv := fun w => by
        simp only [hts _ (hm' (hmem w)),
          outsideMap_outsideMap (fun p hp => (hG' p hp).1) hr (hmem w),
          Complement.ofSpace_toSpace]
      contMDiff_toFun := contMDiff_outsideLift hm fun _ hp =>
        contDiffWithinAt_outsideMap hs (fun p hp => (hG p hp).1) (fun p h => (hfar p h).1) hp
      contMDiff_invFun := contMDiff_outsideLift hm' fun _ hp =>
        contDiffWithinAt_outsideMap hs' (fun p hp => (hG' p hp).1) (fun p h => (hfar p h).2) hp }
  have hfoot : ∀ {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, (∀ p ∉ Handlebody.openSolid g,
      H p ∉ Handlebody.openSolid g ∧ (H p ∈ Handlebody.solid g ↔ p ∈ Handlebody.solid g)) → ∀ y,
      surfacePlace g (collarCoord g (H (surfacePlace g y))).1 = H (surfacePlace g y) :=
    fun hH y => surfacePlace_collarCoord (hH _ (surfacePlace_notMem y)).1
      ((hH _ (surfacePlace_notMem y)).2.2 (surfacePlace_mem y))
  let f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier :=
    { toFun := fun y => (collarCoord g (G (surfacePlace g y))).1
      invFun := fun y => (collarCoord g (G' (surfacePlace g y))).1
      left_inv := fun y => injective_surfacePlace (by
        rw [hfoot hG', hfoot hG, hl _ (surfacePlace_notMem y)])
      right_inv := fun y => injective_surfacePlace (by
        rw [hfoot hG, hfoot hG', hr _ (surfacePlace_notMem y)])
      contMDiff_toFun := contMDiff_footLift hG hs
      contMDiff_invFun := contMDiff_footLift hG' hs' }
  refine ⟨Ψ, f, ?_, fun w => hts _ (hm (hmem w)), fun w => hts _ (hm' (hmem w)), fun y => ?_,
    fun y => hfoot hG y⟩
  · have := Complement.connectedSpace g
    intro w
    have h0 : (0 : ℝ × ℝ × ℝ) ∈ Complement.solid g := Or.inl rfl
    have h₀ : (Complement.bordism g).orientation.PreservesAt (Complement.bordism g).orientation
        Ψ (Complement.ofSpace g 0) := by
      refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
      have ht : Tendsto (Complement.toSpace g) (𝓝 (Complement.ofSpace g 0)) (𝓝 0) := by
        have := (Complement.contMDiff_toSpace g).continuous.tendsto (Complement.ofSpace g 0)
        rwa [hts _ h0] at this
      filter_upwards [ht.eventually (outsideMap_eventuallyEq fun p h => (hfar p h).1)] with v hv
      show v = Complement.ofSpace g (outsideMap G (Complement.toSpace g v))
      rw [hv]
      exact (Complement.ofSpace_toSpace g v).symm
    exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
      (fun v _ => Ψ.isLocalDiffeomorph v) (mem_univ _) (mem_univ w)
  · apply Complement.injective_toSpace g
    rw [toSpace_inEnd]
    refine (hts _ (hm (hmem _))).trans ?_
    rw [toSpace_inEnd, outsideMap_turnInv (ne_zero_of_notMem (surfacePlace_notMem y))]
    exact congrArg turnInv (hfoot hG y).symm

end DefectTQFT.HandlebodyModel

end
