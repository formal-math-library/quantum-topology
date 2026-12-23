/-
The stable letter in the setting of the doubled split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledSetting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.SecondPiece

/-!
# The stable letter in the setting

The setting fixes the side of the even circles up to a sign; turning the collar round, and
inverting the map to the circle with it, puts them on the level `-1`.  So for each odd annulus the
group of the manifold is an HNN extension of the first piece of the split along the pushed tube,
at any point of the torus on its surface.

## Main results

* `CyclicSurgery.Split.IsDoubled.exists_isBandSplit`: the band split.
* `CyclicSurgery.Split.IsDoubled.exists_stableLetter`: the stable letter, the second piece and the
  degrees.
-/

open Set Function Topology Real
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M]

/-- The band of a collar turned round. -/
theorem collarBand_neg (E C : Canon.TwoSidedCut M) (hS : C.surface = E.surface)
    (hc : ∀ (y : C.surface) (t : ℝ), C.collar (y, t) = E.collar (⟨y, hS.subset y.2⟩, -t))
    (T : Set ℝ) : collarBand C T = collarBand E (Neg.neg ⁻¹' T) := by
  ext z
  constructor
  · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(⟨y, hS.subset y.2⟩, -t), ⟨trivial, by simpa using ht⟩, (hc y t).symm⟩
  · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(⟨y, hS.symm.subset y.2⟩, -t), ⟨trivial, ht⟩, ?_⟩
    rw [hc, neg_neg]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace Split.IsDoubled

variable {τ : C(Circle × Circle, M)} {r : ℤ × ℤ}
  {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
  {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}

/-- **The band split.** The collar, turned round if need be, and the map to the circle with it. -/
theorem exists_isBandSplit (h : P.IsDoubled τ r φ E f R Ψ) :
    ∃ (C : Canon.TwoSidedCut M) (g : C(M, Circle)), IsBandSplit P C R ∧
      C.surface = E.surface ∧ (g = f ∨ g = f⁻¹) ∧ (∀ y ∉ C.surface, g y ≠ 1) ∧
      ∀ y : C.surface, ∀ t ∈ Icc (-1 : ℝ) 1, g (C.collar (y, t)) = Circle.exp (π * t) := by
  have hrange : range P.torus = range τ := by
    rw [show (P.torus : Circle × Circle → M) = τ ∘ Ψ from funext h.torus_eq,
      Ψ.surjective.range_comp]
  have hmap : ∀ q, R (P.torus q) = P.torus q := fun q => by rw [h.torus_eq, h.apply_torus]
  have hrel : R.HomotopicRel (ContinuousMap.id M) (range P.torus) := hrange ▸ h.homotopicRel
  obtain ⟨sg, hsg, hcirc⟩ := h.circle_mem
  rcases hsg with rfl | rfl
  · let C : Canon.TwoSidedCut M :=
      { E with
        collar := fun q => E.collar (q.1, -q.2)
        isOpenEmbedding := E.isOpenEmbedding.comp
          ((Homeomorph.refl ↥E.surface).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
        collar_zero := fun s => by rw [neg_zero, E.collar_zero] }
    have hb := collarBand_neg E C rfl fun y t => rfl
    have hIoo : Neg.neg ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by ext; simp [and_comm, neg_lt]
    have hIcc : Neg.neg ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by ext; simp [and_comm, neg_le]
    have hsing : ∀ c : ℝ, Neg.neg ⁻¹' ({c} : Set ℝ) = {-c} := fun c => by
      ext; simp
    refine ⟨C, f⁻¹, ⟨by rw [hb, hIoo]; exact h.pieceOne_eq, by rw [hb, hIcc]; exact h.pieceTwo_eq,
      hmap, hrel, h.exists_section, fun k u => ?_, fun c => ?_, h.isPathConnected_pieceOne,
      h.isPathConnected_pieceTwo, h.isPi1Injective_preimage⟩, rfl, .inr rfl,
      fun y hy h1 => h.ne_one y hy (inv_eq_one.1 h1), fun y t ht => ?_⟩
    · rw [hb, hsing, pow_succ, mul_neg_one, neg_neg]
      simpa using hcirc k u
    · rw [hb, hsing]
      exact h.isPathConnected_half _
    · show (f (E.collar (y, -t)))⁻¹ = _
      rw [h.collar_eq y (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_neg, Circle.exp_neg,
        inv_inv]
  · exact ⟨E, f, ⟨h.pieceOne_eq, h.pieceTwo_eq, hmap, hrel, h.exists_section,
      fun k u => by rw [pow_succ]; exact hcirc k u, h.isPathConnected_half,
      h.isPathConnected_pieceOne, h.isPathConnected_pieceTwo, h.isPi1Injective_preimage⟩, rfl,
      .inl rfl, h.ne_one, h.collar_eq⟩

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]

/-- **The stable letter of the setting.** At a point of the torus on the surface of the split
along the pushed tube of an odd annulus, the group of the manifold is the HNN extension of the
first piece along two injective images of the group of the surface in that of the new surface;
the second piece lies in the group of that surface and the stable letter; the map to the circle in
the class has degree one up to sign on the stable letter and zero on the piece. -/
theorem exists_stableLetter (h : P.IsDoubled τ r φ E f R Ψ) {l : ℕ} {hl : Odd l}
    {hn : 2 ≤ P.num} (x₀ : (P.tubeSplit hl hn).surface) (hx₀ : (x₀ : M) ∈ range τ) :
    ∃ (s : E.surface)
      (jm jp : FundamentalGroup E.surface s →*
        FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀))
      (θ : jm.range ≃* jp.range) (t : FundamentalGroup M (x₀ : M))
      (hconj : ∀ a : jm.range, t * (P.tubeSplit hl hn).pieceHomOne x₀ a =
        (P.tubeSplit hl hn).pieceHomOne x₀ (θ a : _) * t),
      Injective jm ∧ Injective jp ∧
      jm.range ≤ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧
      jp.range ≤ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧
      (∀ d, θ ⟨jm d, d, rfl⟩ = ⟨jp d, d, rfl⟩) ∧
      Injective ((P.tubeSplit hl hn).pieceHomOne x₀) ∧
      Bijective (HNNExtension.lift ((P.tubeSplit hl hn).pieceHomOne x₀) t hconj) ∧
      ((P.tubeSplit hl hn).pieceHomTwo x₀).range ≤
        ((P.tubeSplit hl hn).surfaceHomOne x₀).range.map ((P.tubeSplit hl hn).pieceHomOne x₀) ⊔
          Subgroup.zpowers t ∧
      (Canon.windingHom f (x₀ : M) t = Multiplicative.ofAdd 1 ∨
        Canon.windingHom f (x₀ : M) t = Multiplicative.ofAdd (-1)) ∧
      ∀ g, Canon.windingHom f (x₀ : M) ((P.tubeSplit hl hn).pieceHomOne x₀ g) = 1 := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨C, g, hD, hCE, hgf, hg1, hgb⟩ := h.exists_isBandSplit
  have hxT : (x₀ : M) ∈ range P.torus := by
    rwa [show (P.torus : Circle × Circle → M) = τ ∘ Ψ from funext h.torus_eq,
      Ψ.surjective.range_comp]
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hS : IsPathConnected C.surface := hCE ▸ h.isPathConnected
  have hinj : Canon.IsPi1Injective C.surface := hCE ▸ h.isPi1Injective
  obtain ⟨s, σm, σp, jm, jp, θ, hconj, hm, hp, -, -, hmi, hpi, hml, hpl, hθ, hinj', hbij⟩ :=
    hD.exists_stableLetter hxT hM hinj hS (h.isPathConnected_tubedAt l)
  have hP := hD.pieceHomTwo_range_le (hl := hl) (hn := hn) hxT hS
    (h.isPathConnected_tubedAt l) hm hp
  have h1 := hD.windingHom_crossClass hl (hD.mem_compl_surface hxT) g hg1 hgb hm hp
  have h0 := hD.windingHom_pieceHomOne hxT hM hinj g hg1
  obtain ⟨hd1, hd0⟩ : (Canon.windingHom f (x₀ : M) (crossClass C σm σp) = Multiplicative.ofAdd 1 ∨
      Canon.windingHom f (x₀ : M) (crossClass C σm σp) = Multiplicative.ofAdd (-1)) ∧
      ∀ u, Canon.windingHom f (x₀ : M) ((P.tubeSplit hl hn).pieceHomOne x₀ u) = 1 := by
    rcases hgf with rfl | rfl
    · exact ⟨.inl h1, h0⟩
    · rw [Canon.windingHom_inv] at h1
      refine ⟨.inr ?_, fun u => ?_⟩
      · rw [MonoidHom.inv_apply, inv_eq_iff_eq_inv] at h1
        rw [h1, ← ofAdd_neg]
      · have h0' := h0 u
        rw [Canon.windingHom_inv, MonoidHom.inv_apply, inv_eq_one] at h0'
        exact h0'
  -- read the group of the surface in the given cut
  let ι : C(E.surface, C.surface) :=
    ⟨fun y => ⟨y, hCE.symm.subset y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let κ : C(C.surface, E.surface) :=
    ⟨fun y => ⟨y, hCE.subset y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let e : FundamentalGroup E.surface (κ s) →* FundamentalGroup C.surface s :=
    FundamentalGroup.map ι (κ s)
  have he : Bijective e := by
    refine bijective_iff_has_inverse.2 ⟨FundamentalGroup.map κ s, fun u => ?_, fun u => ?_⟩
    all_goals induction u using Path.Homotopic.Quotient.ind with | mk p => ?_; rfl
  have hrm : (jm.comp e).range = jm.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 he.2, ← MonoidHom.range_eq_map]
  have hrp : (jp.comp e).range = jp.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 he.2, ← MonoidHom.range_eq_map]
  let θ' : (jm.comp e).range ≃* (jp.comp e).range :=
    ((MulEquiv.subgroupCongr hrm).trans θ).trans (MulEquiv.subgroupCongr hrp).symm
  refine ⟨κ s, jm.comp e, jp.comp e, θ', crossClass C σm σp,
    fun a => hconj (MulEquiv.subgroupCongr hrm a), hmi.comp he.1, hpi.comp he.1,
    hrm.trans_le hml, hrp.trans_le hpl, fun d => Subtype.ext ?_, hinj', ?_, hP, hd1, hd0⟩
  · show ((θ ⟨jm (e d), e d, rfl⟩ : jp.range) : FundamentalGroup _ _) = jp (e d)
    rw [hθ]
  · exact IsBandSplit.lift_bijective_of_mulEquiv (A' := (jm.comp e).range) (φ' := θ')
      (MulEquiv.refl _) hbij (fun _ => rfl) (fun u => by rw [hrm]; rfl) (fun a => rfl) _

end Split.IsDoubled

end CyclicSurgery

end
