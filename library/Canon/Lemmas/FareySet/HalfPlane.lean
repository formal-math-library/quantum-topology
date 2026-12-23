/-
Ideal triangulations moved to another model of the universal cover, and the Farey tessellation of
the upper half plane.
-/
import Canon.Lemmas.FareySet.Horoballs
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.Teichmuller.Penner.Developed

/-!
# The Farey tessellation of the upper half plane

An ideal triangulation on a Farey set is moved along a homeomorphism of the universal cover which
respects the action of the group and the cusps.  If the lifted edges are those of the Farey
tessellation, then the universal cover is developed onto the upper half plane by the primitive
vectors of the cusps.  So the Farey tessellation is an ideal triangulation of the quotient of the
upper half plane by the group, the neighbourhoods of a cusp being its horoballs.

## Main results

* `FareySet.IdealTriangulation.ofCover`: the triangulation in another model of the universal cover.
* `FareySet.Modular.exists_label_halfPlane`: the Farey tessellation of the upper half plane.
-/

open Filter Topology UpperHalfPlane Teichmuller
open scoped MatrixGroups

namespace FareySet

namespace IdealTriangulation

variable {S S' E E' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace E]
  [TopologicalSpace E'] {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [MulAction G E'] {p : E → S} {p' : E' → S'} {cusp : C → Filter E} {cusp' : C → Filter E'}

/-- A homeomorphism of covers that respects the action of the group gives a homeomorphism of the
surface with the space of orbits. -/
theorem exists_homeomorph_orbits (hp : IsQuotientCoveringMap p G) (Ψ : E ≃ₜ E')
    (hG : ∀ (g : G) (e : E), Ψ (g • e) = g • Ψ e) :
    ∃ Φ : S ≃ₜ MulAction.orbitRel.Quotient G E', ∀ e, Quotient.mk'' (Ψ e) = Φ (p e) := by
  have hk : ∀ e₁ e₂, (Quotient.mk'' (Ψ e₁) : MulAction.orbitRel.Quotient G E') =
      Quotient.mk'' (Ψ e₂) ↔ p e₁ = p e₂ := fun e₁ e₂ => by
    rw [hp.apply_eq_iff_mem_orbit, Quotient.eq'', MulAction.orbitRel_apply]
    refine ⟨fun ⟨g, h⟩ => ⟨g, Ψ.injective ((hG g e₂).trans h)⟩, fun ⟨g, h⟩ => ⟨g, ?_⟩⟩
    exact (hG g e₂).symm.trans (congrArg Ψ h)
  let q : C(E, MulAction.orbitRel.Quotient G E') :=
    ⟨fun e => Quotient.mk'' (Ψ e), continuous_quotient_mk'.comp Ψ.continuous⟩
  let r : C(E, S) := ⟨p, hp.continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'.comp Ψ.isQuotientMap
  have hr : IsQuotientMap r := hp.toIsQuotientMap
  have h₁ : ∀ e, hr.lift q (fun _ _ h => (hk _ _).2 h) (p e) = q e := fun e =>
    DFunLike.congr_fun (hr.lift_comp q fun _ _ h => (hk _ _).2 h) e
  have h₂ : ∀ e, hq.lift r (fun _ _ h => (hk _ _).1 h) (q e) = p e := fun e =>
    DFunLike.congr_fun (hq.lift_comp r fun _ _ h => (hk _ _).1 h) e
  exact ⟨⟨⟨hr.lift q fun _ _ h => (hk _ _).2 h, hq.lift r fun _ _ h => (hk _ _).1 h,
    hr.surjective.forall.2 fun e => (congrArg _ (h₁ e)).trans (h₂ e),
    hq.surjective.forall.2 fun e => (congrArg _ (h₂ e)).trans (h₁ e)⟩,
    map_continuous _, map_continuous _⟩, fun e => (h₁ e).symm⟩

/-- The covering map in another model of the cover is a quotient covering map. -/
theorem isQuotientCoveringMap_ofCover (h : IsQuotientCoveringMap p G) (Φ : S ≃ₜ S') (Ψ : E ≃ₜ E')
    (hp : ∀ e, p' (Ψ e) = Φ (p e)) (hG : ∀ (g : G) (e : E), Ψ (g • e) = g • Ψ e) :
    IsQuotientCoveringMap p' G := by
  have e₁ : p' = Φ ∘ p ∘ Ψ.symm := funext fun e => by
    rw [Function.comp_apply, Function.comp_apply, ← hp, Ψ.apply_symm_apply]
  have e₂ : ∀ (g : G) (e : E'), g • e = Ψ (g • Ψ.symm e) := fun g e => by
    rw [hG, Ψ.apply_symm_apply]
  have := h.toContinuousConstSMul
  refine ⟨e₁ ▸ Φ.isQuotientMap.comp (h.toIsQuotientMap.comp Ψ.symm.isQuotientMap),
    ⟨fun g => ?_⟩, fun {x y} => ?_, fun e => ?_⟩
  · simp only [e₂]
    exact Ψ.continuous.comp ((continuous_const_smul g).comp Ψ.symm.continuous)
  · rw [e₁, Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Φ.injective.eq_iff, h.apply_eq_iff_mem_orbit]
    refine exists_congr fun g => ?_
    change g • Ψ.symm y = Ψ.symm x ↔ g • y = x
    rw [e₂, ← Ψ.symm.injective.eq_iff, Ψ.symm_apply_apply]
  · obtain ⟨U, hU, hd⟩ := h.disjoint (Ψ.symm e)
    refine ⟨Ψ.symm ⁻¹' U, Ψ.symm.continuous.continuousAt hU, fun g ⟨y, ⟨x, hx, hxy⟩, hy⟩ =>
      hd g ⟨Ψ.symm y, ⟨Ψ.symm x, hx, ?_⟩, hy⟩⟩
    rw [← hxy]
    change _ = Ψ.symm (g • x)
    rw [e₂, Ψ.symm_apply_apply]

variable [SimplyConnectedSpace E] [SimplyConnectedSpace E']

/-- An ideal triangulation in another model `E'` of the universal cover, given with homeomorphisms
of the surfaces and of the covers that respect the covering maps, the group and the cusps. -/
def ofCover (T : IdealTriangulation G p cusp ι) (Φ : S ≃ₜ S') (Ψ : E ≃ₜ E')
    (hp : ∀ e, p' (Ψ e) = Φ (p e)) (hG : ∀ (g : G) (e : E), Ψ (g • e) = g • Ψ e)
    (hc : ∀ c, map Ψ (cusp c) = cusp' c) : IdealTriangulation G p' cusp' ι where
  disjoint_cusp c d h := by
    rw [← hc, ← hc, disjoint_map Ψ.injective]
    exact T.disjoint_cusp c d h
  cusp_neBot c := by
    have := T.cusp_neBot c
    exact hc c ▸ map_neBot
  tendsto_cusp c := by
    rw [← hc, tendsto_map'_iff, show p' ∘ Ψ = Φ ∘ p from funext hp]
    exact Φ.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c)
  exists_isPreconnected_cusp c A hA := by
    rw [← hc] at hA ⊢
    obtain ⟨B, hB, hBA, hB'⟩ := T.exists_isPreconnected_cusp c _ (mem_map.1 hA)
    exact ⟨Ψ '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
      hB'.image _ Ψ.continuous.continuousOn⟩
  map_smul_cusp g c := by
    rw [← hc, ← hc, ← T.map_smul_cusp, map_map, map_map]
    exact congrArg (map · (cusp c)) (funext fun e => (hG g e).symm)
  exists_le_cusp F hF hF' hF'' := by
    obtain ⟨c, hcF⟩ := T.exists_le_cusp (map Ψ.symm F) map_neBot
      (by
        rw [tendsto_map'_iff, show p ∘ Ψ.symm = Φ.symm ∘ p' from funext fun e => by
          rw [Function.comp_apply, Function.comp_apply, ← Φ.symm_apply_apply (p _), ← hp,
            Ψ.apply_symm_apply]]
        exact Φ.symm.isClosedEmbedding.tendsto_cocompact.comp hF')
      (fun A hA => by
        obtain ⟨B, hB, hBA, hB'⟩ := hF'' _ (mem_map.1 hA)
        exact ⟨Ψ.symm '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
          hB'.image _ Ψ.symm.continuous.continuousOn⟩)
    refine ⟨c, ?_⟩
    rw [← hc]
    refine le_trans (le_of_eq ?_) (map_mono hcF)
    rw [map_map, Ψ.self_comp_symm, map_id]
  isQuotientCoveringMap := isQuotientCoveringMap_ofCover T.isQuotientCoveringMap Φ Ψ hp hG
  exists_disc := by
    obtain ⟨h, θ, h₁, h₂, h₃, h₄, h₅⟩ := T.exists_disc
    refine ⟨h ∘ Ψ.symm, θ, h₁.comp Ψ.symm.continuous, h₂.comp Ψ.symm.injective, fun e => h₃ _,
      fun c => ?_, h₅⟩
    rw [← hc, tendsto_map'_iff, Function.comp_assoc, Ψ.symm_comp_self]
    exact h₄ c
  eq_one_of_smul_eq := T.eq_one_of_smul_eq
  eq_one_of_pow_eq_one := T.eq_one_of_pow_eq_one
  btw_smul := T.btw_smul
  label := T.label
  label_smul := T.label_smul
  exists_smul_eq := T.exists_smul_eq
  exists_label_eq := T.exists_label_eq
  label_eq_none_of_isDiag := T.label_eq_none_of_isDiag
  not_crosses := T.not_crosses
  finite_crosses := T.finite_crosses
  exists_crosses := T.exists_crosses
  exists_three := T.exists_three
  exists_surface := by
    obtain ⟨n, T₀, π, h₁, h₂, h₃, h₄, h₅⟩ := T.exists_surface
    refine ⟨n, T₀.congr Φ, π, h₁, h₂, h₃, h₄, fun v x y h => ?_⟩
    obtain ⟨L, hL, hL', l₀, l₁, l₂⟩ := h₅ v x y h
    refine ⟨Ψ ∘ L, Ψ.continuous.comp hL, fun z => (hp _).trans (congrArg Φ (hL' z)), ?_⟩
    rw [← hc, ← hc, ← hc]
    exact ⟨tendsto_map.comp l₀, tendsto_map.comp l₁, tendsto_map.comp l₂⟩

end IdealTriangulation

namespace Modular

/-- The primitive vector of a cusp, in the plane. -/
def planeVec (c : Cusp) : ℝ × ℝ := ((vec c).1, (vec c).2)

/-- The horoballs at a cusp, by the function `Teichmuller.horoHeight` of its vector. -/
theorem comap_horoHeight (c : Cusp) :
    comap (fun z => horoHeight z (planeVec c)) (𝓝 0) = horoballs c := by
  have e : (fun z => horoHeight z (planeVec c)) = fun z => (height c z)⁻¹ := funext fun z => by
    rw [horoHeight, height, inv_div, Complex.sq_norm, Complex.normSq_apply]
    simp [planeVec]
    ring
  have h : ∀ z, horoHeight z (planeVec c) ∈ Set.Ioi 0 := fun z => horoHeight_pos z fun h =>
    vec_ne_zero c (Prod.ext (Int.cast_eq_zero.1 (congrArg Prod.fst h))
      (Int.cast_eq_zero.1 (congrArg Prod.snd h)))
  have h₁ : comap (fun z => horoHeight z (planeVec c)) (𝓝[>] 0) =
      comap (fun z => horoHeight z (planeVec c)) (𝓝 0) := by
    rw [nhdsWithin, comap_inf, comap_principal,
      Set.preimage_eq_univ_iff.2 (Set.range_subset_iff.2 h), principal_univ, inf_top_eq]
  rw [← h₁, e, horoballs, ← inv_nhdsGT_zero, ← Filter.comap_inv, comap_comap]
  rfl

/-- The determinant of the vectors of two cusps. -/
theorem vecDet_planeVec (a b : Cusp) : vecDet (planeVec a) (planeVec b) = det (vec a) (vec b) := by
  simp only [vecDet, planeVec, det, Int.cast_sub, Int.cast_mul]

variable {Γ : Subgroup SL(2, ℤ)} [IsFareyAction Γ Cusp] {S E ι : Type*} [TopologicalSpace S]
  [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E] {p : E → S} {cusp : Cusp → Filter E}

/-- **The Farey tessellation of the upper half plane**: an ideal triangulation whose lifted edges
are the edges of the Farey triangulation is one of the quotient of the upper half plane by the
group, with the horoballs as neighbourhoods of the cusps. -/
theorem exists_label_halfPlane (T : IdealTriangulation Γ p cusp ι)
    (hT : ∀ x y, T.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1) :
    ∃ T' : IdealTriangulation Γ (Quotient.mk'' : ℍ → MulAction.orbitRel.Quotient Γ ℍ) horoballs ι,
      T'.label = T.label := by
  have hd : ∀ a b, T.IsEdge s(a, b) → |vecDet (planeVec a) (planeVec b)| = 1 := fun a b h => by
    rw [vecDet_planeVec, ← Int.cast_abs, (hT a b).1 h, Int.cast_one]
  obtain ⟨Ψ, hc, hG⟩ := exists_homeomorph_developed (u := planeVec) T
    (fun a b h => exists_sbtw_of_ne fun e => by
      rw [e, hT, det_self, abs_zero] at h
      exact zero_ne_one h)
    (fun a b c _ h => by
      rw [vecDet3, vecDet_planeVec, vecDet_planeVec, vecDet_planeVec]
      exact_mod_cast (sbtw_iff_det a c b).1 h)
    one_pos (fun a b h => (hd a b h).ge) fun a b h => (hd a b h).le
  have hG' : ∀ (g : Γ) (e : E), Ψ (g • e) = g • Ψ e := fun g =>
    hG g (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g) fun c => by
      rcases vec_smul g c with h | h
      · exact Or.inl (by simp [mobVec, planeVec, Subgroup.smul_def, h, act])
      · refine Or.inr (by simp [mobVec, planeVec, Subgroup.smul_def, h, act])
  obtain ⟨Φ, hΦ⟩ := IdealTriangulation.exists_homeomorph_orbits T.isQuotientCoveringMap Ψ hG'
  exact ⟨T.ofCover Φ Ψ hΦ hG' fun c => (hc c).trans (comap_horoHeight c), rfl⟩

end Modular

end FareySet
