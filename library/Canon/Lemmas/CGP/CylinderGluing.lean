/-
The identity cylinder of a decorated surface is a gluing of itself with itself.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.IdentityCylinder

/-!
# Gluing the identity cylinder to itself

The model identity cylinder of a decorated surface `S` is a gluing of itself with itself along
`S`, in the sense of `CGP.DecoratedCobordism.IsGluing`: the lower copy is pushed into the part of
the cylinder below a middle level by a shift of the out-collar, the upper copy fills the part
above it, and the vertical ribbons over the marked points of the two copies are joined at the
marked points of the middle surface.  This is a gluing through marked points, with the class of
`S` on both sides of the seam.

Both maps move the points along the vertical segments, `cylinderPoint t x ↦ cylinderPoint (θ t) x`
with `θ` of positive derivative, so they carry vertical ribbons to vertical ribbons, with their
directions and framings, and commute with the projection to `S`.

## Main results

* `BordismB.isGluing_collarTwist_cylinderToOutCollar`: the right unit law for gluing of bordisms,
  with its two maps.
* `CGP.exists_height_collarTwist`, `CGP.exists_height_cylinderToOutCollar`: on the cylinder these
  maps move the points along the vertical segments.
* `CGP.verticalFigure_cylinderPoint_comp`: the vertical ribbons of a part of the cylinder.
* `CGP.verticalFigure_eq_map_union_map`: the vertical ribbons of a cylinder cut in two.
* `CGP.MarkDiscs.isGluing_identityCylinder`: the model identity cylinder is a gluing of itself
  with itself.
* `CGP.DecoratedCobordism.exists_isMappingCylinder_refl_isGluing`: every decorated surface has
  an identity cylinder which is a gluing of itself with itself.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Manifold QuantumGroup.UnrolledSl2

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Maslov index of three subspaces vanishes when the first two are one subspace on which
the form vanishes: the quadratic form of the triple is then zero. -/
theorem maslovIndex_eq_zero_of_isotropic (B : LinearMap.BilinForm ℝ V) {L : Submodule ℝ V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, B a b = 0) (L₃ : Submodule ℝ V) : B.maslovIndexB L L L₃ = 0 := by
  have h0 : maslovForm B L L L₃ = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L ∧ x₂ ∈ L ∧ x₁ + x₂ ∈ L₃ := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    have h := hL x₂ hx'.2.1 (x₁ + x₂) (L.add_mem hx'.1 hx'.2.1)
    simpa [maslovForm] using h
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L L L₃)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L L L₃)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L L L₃)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

end LinearMap.BilinForm

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) (C : BordismB N N)
  (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × N.carrier))
  {σ β : ℝ → ℝ}

/-- **Right unit law, with the maps.**  Let `C` be a bordism from `N` to itself which is
diffeomorphic to `[0, 1] × N` in such a way that its collars become the collars of the cylinder.
Then every bordism `W` from `M` to `N` is a gluing of `W` and `C` along `N`, by the shift of the
out-collar of `W` by a collar shift and the map from `C` into this collar given by a cylinder
reparametrisation. -/
theorem isGluing_collarTwist_cylinderToOutCollar (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β)
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p) :
    IsGluing W C W (collarTwist W.outCollar σ) (cylinderToOutCollar W C e β) := by
  have hseam : ∀ w : C.carrier, w ∉ C.inCollar '' {p | p.1.1 0 = 0} → 0 < ((e w).1 : ℝ) := by
    intro w hw
    rcases (e w).1.2.1.lt_or_eq with h | h
    · exact h
    · exact absurd ((mem_inCollar_image_iff_of_cylinder C e hin w).2 h.symm) hw
  exact IsGluing.mk
    (continuous_collarTwist_outCollar W hσ) (continuous_cylinderToOutCollar W C e hβ)
    (injective_collarTwist_outCollar W hσ) (injective_cylinderToOutCollar W C e hβ)
    (range_union_cylinder_right W C e hσ hβ)
    (collarTwist_eq_cylinderToOutCollar_iff W C e hσ hβ hin)
    (fun w hw => isLocalDiffeomorphAt_collarTwist_outCollar W hσ hw)
    (fun w hw => preservesAt_collarTwist_outCollar W hσ hw)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar W C e hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right W C e hσ hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) σ⟩
    ⟨1 / 14, by norm_num, fun p hp =>
      cylinderToOutCollar_outCollar W C e hβ hout p (le_of_lt hp)⟩

end BordismB

namespace CGP

variable (F : ClosedOrientedManifold 2) {σ β : ℝ → ℝ}

/-- The point of the cylinder at a height is the point at the height clamped to `[0, 1]`. -/
theorem cylinderPoint_projIcc (t : ℝ) (x : F.carrier) :
    cylinderPoint F (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) x = cylinderPoint F t x := by
  unfold cylinderPoint
  rw [projIcc_val]

/-- **The upper map of the cylinder into itself moves the points along the segments.**  The map
of the cylinder into its out-collar given by a cylinder reparametrisation `β` carries the point
of height `t` over `x` to the point of a height `θ t` over `x`, where `θ` maps the open interval
`(0, 1)` into itself with positive derivative and fixes `1`. -/
theorem exists_height_cylinderToOutCollar (hβ : IsCylinderReparam β) :
    ∃ θ : ℝ → ℝ, (∀ t x, cylinderToOutCollar (BordismB.cylinder F) (BordismB.cylinder F)
        (cylinderDiffeomorph F) β (cylinderPoint F t x) = cylinderPoint F (θ t) x) ∧
      θ 1 = 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ d t := by
  refine ⟨fun t => 1 - collarProfile (1 - β (projIcc (0 : ℝ) 1 zero_le_one t)), ?_, ?_, ?_⟩
  · intro t x
    unfold cylinderToOutCollar
    rw [cylinderDiffeomorph_cylinderPoint]
    exact cylinder_outCollar_eq F
      (sub_nonneg.2 (hβ.le_one (projIcc (0 : ℝ) 1 zero_le_one t).2.2)) x
  · show 1 - collarProfile (1 - β (projIcc (0 : ℝ) 1 zero_le_one 1)) = 1
    rw [projIcc_right]
    show 1 - collarProfile (1 - β 1) = 1
    rw [hβ.apply_one, sub_self, collarProfile_zero, sub_zero]
  · intro t ht
    have hproj : ∀ s ∈ Ioo (0 : ℝ) 1, ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) = s :=
      fun s hs => congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))
    have h0 : 0 < β t := hβ.pos ht.1
    have h1 : β t < 1 := hβ.lt_one ht.2
    have hc0 : 0 < collarProfile (1 - β t) := by
      rcases (collarProfile_nonneg (sub_nonneg.2 h1.le)).lt_or_eq with h | h
      · exact h
      · have := (collarProfile_eq_zero_iff (sub_nonneg.2 h1.le)).1 h.symm
        linarith
    have hc1 := collarProfile_lt_half (sub_nonneg.2 h1.le)
    refine ⟨?_, 1 / (1 + 2 * (1 - β t)) ^ 2 * deriv β t, ?_, ?_⟩
    · show 1 - collarProfile (1 - β (projIcc (0 : ℝ) 1 zero_le_one t)) ∈ Ioo (0 : ℝ) 1
      rw [hproj t ht]
      exact ⟨by linarith, by linarith⟩
    · have := hβ.deriv_pos t
      have h2 : (0 : ℝ) < 1 + 2 * (1 - β t) := by linarith
      positivity
    · have hβd : HasDerivAt β (deriv β t) t :=
        (hβ.contDiff.differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun s => 1 - β s) (-deriv β t) t := hβd.const_sub 1
      have h3 : HasDerivAt (collarProfile ∘ fun s => 1 - β s)
          (1 / (1 + 2 * (1 - β t)) ^ 2 * -deriv β t) t :=
        HasDerivAt.comp t (hasDerivAt_collarProfile (t := 1 - β t) (by linarith)) h2
      have h4 : HasDerivAt (fun s => 1 - collarProfile (1 - β s))
          (1 / (1 + 2 * (1 - β t)) ^ 2 * deriv β t) t := by
        have := h3.const_sub 1
        rwa [mul_neg, neg_neg] at this
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      show 1 - collarProfile (1 - β (projIcc (0 : ℝ) 1 zero_le_one s)) = _
      rw [hproj s hs]

/-- **The lower map of the cylinder into itself moves the points along the segments.**  The
shift of the out-collar of the cylinder by a collar shift `σ` carries the point of height `t`
over `x` to the point of a height `θ t` over `x`, where `θ` maps the open interval `(0, 1)` into
itself with positive derivative and fixes `0`. -/
theorem exists_height_collarTwist (hσ : IsCollarShift σ) :
    ∃ θ : ℝ → ℝ, (∀ t x, collarTwist (BordismB.cylinder F).outCollar σ (cylinderPoint F t x) =
        cylinderPoint F (θ t) x) ∧
      θ 0 = 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ d t := by
  -- the formula on the collar, and the height
  let φ : ℝ → ℝ := fun s => 1 - collarProfile (σ (collarProfileInv (1 - s)))
  let θ : ℝ → ℝ := fun t =>
    if 1 / 2 < ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) then
      φ (projIcc (0 : ℝ) 1 zero_le_one t)
    else (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hproj : ∀ s ∈ Icc (0 : ℝ) 1, ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) = s :=
    fun s hs => congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  have hθ₁ : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < s → θ s = φ s := by
    intro s hs h
    show (if 1 / 2 < ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) then
      φ (projIcc (0 : ℝ) 1 zero_le_one s) else (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) = φ s
    rw [hproj s hs, if_pos h]
  have hθ₂ : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → θ s = s := by
    intro s hs h
    show (if 1 / 2 < ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) then
      φ (projIcc (0 : ℝ) 1 zero_le_one s) else (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) = s
    rw [hproj s hs, if_neg (not_lt.2 h)]
  -- the collar parameter of a height above `1/2`
  have hu : ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → 0 ≤ collarProfileInv (1 - s) := by
    intro s h1 h2
    unfold collarProfileInv
    exact div_nonneg (by linarith) (by linarith)
  have hφ : ∀ s : ℝ, 1 / 2 < s → s < 4 / 7 → φ s = s := by
    intro s h1 h2
    have h3 : 3 ≤ collarProfileInv (1 - s) := by
      unfold collarProfileInv
      rw [le_div_iff₀ (by linarith)]
      linarith
    show 1 - collarProfile (σ (collarProfileInv (1 - s))) = s
    rw [hσ.eq_self _ h3, collarProfile_collarProfileInv (by linarith)]
    ring
  refine ⟨θ, ?_, hθ₂ 0 ⟨le_rfl, zero_le_one⟩ (by norm_num), ?_⟩
  · intro t x
    rw [← cylinderPoint_projIcc F t x]
    set s : ℝ := ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) with hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
    have hθt : θ t = θ s := by
      show (if 1 / 2 < ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) then
        φ (projIcc (0 : ℝ) 1 zero_le_one t) else (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) =
        (if 1 / 2 < ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ) then
        φ (projIcc (0 : ℝ) 1 zero_le_one s) else (projIcc (0 : ℝ) 1 zero_le_one s : ℝ))
      rw [hproj s hs01]
    rw [hθt]
    by_cases h : 1 / 2 < s
    · rw [hθ₁ s hs01 h]
      have h0 := hu s h hs01.2
      have hcp : collarProfile (collarProfileInv (1 - s)) = 1 - s :=
        collarProfile_collarProfileInv (by linarith)
      have hpt : cylinderPoint F s x =
          (BordismB.cylinder F).outCollar (halfLineMk (collarProfileInv (1 - s)), x) := by
        rw [cylinder_outCollar_eq F h0 x, hcp, sub_sub_cancel]
      rw [hpt, collarTwist_apply (BordismB.cylinder F).injective_outCollar, halfLineMap_mk σ h0]
      exact cylinder_outCollar_eq F (hσ.nonneg h0) x
    · rw [hθ₂ s hs01 (not_lt.1 h)]
      refine collarTwist_of_notMem_range ?_ σ
      rintro ⟨q, hq⟩
      have h1 := congrArg (fun z => ((cylinderDiffeomorph F z).1 : ℝ)) hq
      simp only [cylinderDiffeomorph_outCollar, cylinderDiffeomorph_cylinderPoint] at h1
      rw [hproj s hs01] at h1
      have := cylinderOutCollar_fst_gt (X := F.carrier) q
      linarith
  · intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    by_cases h : t < 4 / 7
    · -- near `t` the height is the identity
      have hid : ∀ s ∈ Ioo (0 : ℝ) (4 / 7), θ s = s := by
        intro s hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, by linarith [hs.2]⟩
        by_cases h' : 1 / 2 < s
        · rw [hθ₁ s hs01 h', hφ s h' hs.2]
        · exact hθ₂ s hs01 (not_lt.1 h')
      refine ⟨by rw [hid t ⟨ht.1, h⟩]; exact ht, 1, one_pos, ?_⟩
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0 : ℝ) (4 / 7) from ⟨ht.1, h⟩)] with s hs
      exact hid s hs
    · -- near `t` the height is given by the formula on the collar
      have h12 : 1 / 2 < t := by linarith
      have hu0 : 0 < collarProfileInv (1 - t) := by
        unfold collarProfileInv
        exact div_pos (by linarith [ht.2]) (by linarith)
      have hσ1 : 1 < σ (collarProfileInv (1 - t)) := hσ.one_lt hu0
      have hc0 : 0 < collarProfile (σ (collarProfileInv (1 - t))) := by
        unfold collarProfile
        exact div_pos (by linarith) (by linarith)
      have hc1 := collarProfile_lt_half (t := σ (collarProfileInv (1 - t))) (by linarith)
      refine ⟨?_, 1 / (1 + 2 * σ (collarProfileInv (1 - t))) ^ 2 *
        (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2)), ?_, ?_⟩
      · rw [hθ₁ t ht01 h12]
        show 1 - collarProfile (σ (collarProfileInv (1 - t))) ∈ Ioo (0 : ℝ) 1
        exact ⟨by linarith, by linarith⟩
      · have h1 := hσ.deriv_pos (collarProfileInv (1 - t))
        have h2 : (0 : ℝ) < 1 + 2 * σ (collarProfileInv (1 - t)) := by linarith
        have h3 : (0 : ℝ) < 1 - 2 * (1 - t) := by linarith
        positivity
      · have e1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        have e2 : HasDerivAt (collarProfileInv ∘ fun s : ℝ => 1 - s)
            (1 / (1 - 2 * (1 - t)) ^ 2 * -1) t :=
          HasDerivAt.comp t (hasDerivAt_collarProfileInv (s := 1 - t) (by linarith)) e1
        have e3 : HasDerivAt (σ ∘ collarProfileInv ∘ fun s : ℝ => 1 - s)
            (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2 * -1)) t :=
          HasDerivAt.comp t (hσ.contDiff.differentiable (by simp) _).hasDerivAt e2
        have e4 : HasDerivAt (collarProfile ∘ σ ∘ collarProfileInv ∘ fun s : ℝ => 1 - s)
            (1 / (1 + 2 * σ (collarProfileInv (1 - t))) ^ 2 *
              (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2 * -1))) t :=
          HasDerivAt.comp t
            (hasDerivAt_collarProfile (t := σ (collarProfileInv (1 - t))) (by linarith)) e3
        have e5 : HasDerivAt φ (1 / (1 + 2 * σ (collarProfileInv (1 - t))) ^ 2 *
            (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2))) t := by
          have h6 : (1 / (1 + 2 * σ (collarProfileInv (1 - t))) ^ 2 *
              (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2))) =
              -(1 / (1 + 2 * σ (collarProfileInv (1 - t))) ^ 2 *
              (deriv σ (collarProfileInv (1 - t)) * (1 / (1 - 2 * (1 - t)) ^ 2 * -1))) := by
            ring
          rw [h6]
          exact e4.const_sub 1
        refine e5.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (1 / 2 : ℝ) 1 from ⟨h12, ht.2⟩)]
          with s hs
        exact hθ₁ s ⟨by linarith [hs.1], hs.2.le⟩ hs.1

variable {r : ℕ}

/-- The vertical segment over a point of the surface is differentiable at the heights strictly
between `0` and `1`. -/
theorem mdifferentiableAt_cylinderPoint_left (F : ClosedOrientedManifold 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint F s x) t := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun s : ℝ => (s, x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × F.carrier => cylinderPoint F p.1 p.2) (t, x) :=
    (contMDiffOn_cylinderPoint F).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have h3 := ContMDiffAt.comp t h2 h1
  exact h3.mdifferentiableAt (by simp)

/-- **The vertical ribbons reparametrised.**  If `θ` maps the open interval `(0, 1)` into itself
with positive derivative, the vertical ribbons for the parametrisation
`(t, x) ↦ cylinderPoint (θ t) x` of a part of the cylinder are the parts of the vertical ribbons
of the cylinder at the heights `θ t`, with the same directions and framings. -/
theorem verticalFigure_cylinderPoint_comp (S : DecoratedSurface r) {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ d t) :
    (verticalFigure S (fun t x => cylinderPoint S.surface (θ t) x)).1 =
      {z ∈ (verticalFigure S (cylinderPoint S.surface)).1 |
        ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, z.1 = cylinderPoint S.surface (θ t) x} := by
  -- the chain rule along the segments
  have key : ∀ (p : MarkedPoint r S.surface) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → ∀ d : ℝ,
      HasDerivAt θ d t →
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface (θ s) p.pt) t 1 =
        d • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s p.pt) (θ t) 1 := by
    intro p t ht d hd
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t := hd.differentiableAt.mdifferentiableAt
    have h2 := mdifferentiableAt_cylinderPoint_left S.surface (hθ t ht).1 p.pt
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        ((fun s => cylinderPoint S.surface s p.pt) ∘ θ) t =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s p.pt) (θ t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t) := mfderiv_comp t h2 h1
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ t = ContinuousLinearMap.toSpanSingleton ℝ d :=
      mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s p.pt) (θ t) with hL
    have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        ((fun s => cylinderPoint S.surface s p.pt) ∘ θ) t =
        L.comp (ContinuousLinearMap.toSpanSingleton ℝ d) :=
      h3.trans (congrArg (fun A : ℝ →L[ℝ] ℝ => L.comp A) h4)
    have h6 : L.comp (ContinuousLinearMap.toSpanSingleton ℝ d) 1 = d • L 1 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ← L.map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => A 1) h5).trans h6
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨hθt, d, hd, hder⟩ := hθ t ht
    refine ⟨⟨p, hp, θ t, hθt, a * d, mul_pos ha hd, b, hb, c * d, ?_⟩, t, ht, p.pt, rfl⟩
    refine MarkDiscs.figurePoint_ext rfl ?_ ?_ _
    · rw [key p t ht d hder, smul_smul]
      congr 1
      ring
    · rw [key p t ht d hder, smul_smul]
  · rintro ⟨⟨p, hp, s, hs, a, ha, b, hb, c, rfl⟩, t, ht, x, hx⟩
    obtain ⟨hθt, d, hd, hder⟩ := hθ t ht
    obtain ⟨rfl, -⟩ := cylinderPoint_inj S.surface (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self hθt) hx
    refine ⟨p, hp, t, ht, a / d, div_pos ha hd, b, hb, c / d, ?_⟩
    refine MarkDiscs.figurePoint_ext rfl ?_ ?_ _
    · rw [key p t ht d hder, smul_smul]
      congr 1
      field_simp
    · rw [key p t ht d hder, smul_smul, div_mul_cancel₀ c hd.ne']

/-- **The vertical ribbons of a cylinder cut in two.**  Let `j₁` and `j₂` be injective maps of
the cylinder over `S` into itself which cover it, which move the points along the vertical
segments with positive speed at the heights strictly between `0` and `1`, with `j₁` fixing the
bottom and `j₂` the top, and such that `j₁` on the top is `j₂` on the bottom.  Then the vertical
ribbons of the cylinder, away from the image of the top under `j₁`, are the union of the images
of the vertical ribbons under `j₁` and `j₂`. -/
theorem verticalFigure_eq_map_union_map (S : DecoratedSurface r)
    {j₁ j₂ : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier}
    (hunion : range j₁ ∪ range j₂ = univ) (hinj₁ : Function.Injective j₁)
    (hinj₂ : Function.Injective j₂)
    (hseam : ∀ y, j₁ (cylinderPoint S.surface 1 y) = j₂ (cylinderPoint S.surface 0 y))
    (hd₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (cylinderPoint S.surface t x))
    (hd₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (cylinderPoint S.surface t x))
    {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ∀ t x, j₁ (cylinderPoint S.surface t x) = cylinderPoint S.surface (θ₁ t) x)
    (h₂ : ∀ t x, j₂ (cylinderPoint S.surface t x) = cylinderPoint S.surface (θ₂ t) x)
    (h10 : θ₁ 0 = 0) (h21 : θ₂ 1 = 1)
    (hθ₁ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₁ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₁ d t)
    (hθ₂ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₂ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₂ d t) :
    {z ∈ (verticalFigure S (cylinderPoint S.surface)).1 |
        z.1 ∉ range (j₁ ∘ (BordismB.cylinder S.surface).outEnd)} =
      ((verticalFigure S (cylinderPoint S.surface)).map j₁).1 ∪
        ((verticalFigure S (cylinderPoint S.surface)).map j₂).1 := by
  have houtE : ∀ x, (BordismB.cylinder S.surface).outEnd x = cylinderPoint S.surface 1 x :=
    cylinder_outEnd_eq S.surface
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmap₁ : (verticalFigure S (cylinderPoint S.surface)).map j₁ =
      verticalFigure S (fun t x => cylinderPoint S.surface (θ₁ t) x) := by
    rw [verticalFigure_map S (cylinderPoint S.surface) j₁ (fun p _ t ht => hd₁ t ht p.pt)
      (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S.surface ht p.pt)
      (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt
        (by simp))]
    exact congrArg (verticalFigure S) (funext fun t => funext fun x => h₁ t x)
  have hmap₂ : (verticalFigure S (cylinderPoint S.surface)).map j₂ =
      verticalFigure S (fun t x => cylinderPoint S.surface (θ₂ t) x) := by
    rw [verticalFigure_map S (cylinderPoint S.surface) j₂ (fun p _ t ht => hd₂ t ht p.pt)
      (fun p _ t ht => mdifferentiableAt_cylinderPoint_left S.surface ht p.pt)
      (fun p _ t ht => (contMDiff_cylinderPoint_right S.surface ht p.pt).mdifferentiableAt
        (by simp))]
    exact congrArg (verticalFigure S) (funext fun t => funext fun x => h₂ t x)
  rw [hmap₁, hmap₂, verticalFigure_cylinderPoint_comp S hθ₁,
    verticalFigure_cylinderPoint_comp S hθ₂]
  ext z
  constructor
  · rintro ⟨hz, hzs⟩
    obtain ⟨p, hp, s, hs, a, ha, b, hb, c, hzeq⟩ := id hz
    have hz1 : z.1 = cylinderPoint S.surface s p.pt := by rw [hzeq]
    have hu : z.1 ∈ range j₁ ∪ range j₂ := hunion ▸ mem_univ z.1
    rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
    · obtain ⟨t, ht, hwt⟩ := exists_eq_cylinderPoint S.surface w
      rw [hwt, h₁] at hw
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, h10, hz1] at hw
        exact absurd (cylinderPoint_inj S.surface h01 (Ioo_subset_Icc_self hs) hw).1 hs.1.ne
      rcases ht.2.eq_or_lt with h1 | h1
      · refine absurd ⟨cylinderProj S.surface w, ?_⟩ hzs
        show j₁ ((BordismB.cylinder S.surface).outEnd (cylinderProj S.surface w)) = z.1
        rw [houtE, h₁, ← h1]
        exact hw
      · exact Or.inl ⟨hz, t, ⟨h0, h1⟩, _, hw.symm⟩
    · obtain ⟨t, ht, hwt⟩ := exists_eq_cylinderPoint S.surface w
      rw [hwt, h₂] at hw
      rcases ht.1.eq_or_lt with h0 | h0
      · refine absurd ⟨cylinderProj S.surface w, ?_⟩ hzs
        show j₁ ((BordismB.cylinder S.surface).outEnd (cylinderProj S.surface w)) = z.1
        rw [houtE, hseam, h₂, h0]
        exact hw
      rcases ht.2.eq_or_lt with h1 | h1
      · rw [h1, h21, hz1] at hw
        exact absurd (cylinderPoint_inj S.surface h11 (Ioo_subset_Icc_self hs) hw).1 hs.2.ne'
      · exact Or.inr ⟨hz, t, ⟨h0, h1⟩, _, hw.symm⟩
  · rintro (⟨hz, t, ht, x, hzx⟩ | ⟨hz, t, ht, x, hzx⟩)
    · refine ⟨hz, ?_⟩
      rintro ⟨y, hy⟩
      have hy' : j₁ (cylinderPoint S.surface 1 y) = j₁ (cylinderPoint S.surface t x) := by
        rw [h₁ t x, ← hzx, ← houtE]
        exact hy
      exact absurd (cylinderPoint_inj S.surface h11 (Ioo_subset_Icc_self ht) (hinj₁ hy')).1
        ht.2.ne'
    · refine ⟨hz, ?_⟩
      rintro ⟨y, hy⟩
      have hy' : j₂ (cylinderPoint S.surface 0 y) = j₂ (cylinderPoint S.surface t x) := by
        rw [h₂ t x, ← hzx, ← hseam, ← houtE]
        exact hy
      exact absurd (cylinderPoint_inj S.surface h01 (Ioo_subset_Icc_self ht) (hinj₂ hy')).1
        ht.1.ne

namespace MarkDiscs

section Class

variable [NeZero r] {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)
  (hmarks : MarkedPoint.map f '' S.marks = S'.marks)

/-- A continuous map of the cylinder into itself which moves the points along the vertical
segments pulls the class of the projection, relative to a set `T` of points over the base
points, back to the class of the mapping cylinder, when it carries the base points of the two
ends into `T`. -/
theorem isPullbackOn_cylinderClass_of_cylinderProj (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    {T : Set ↥((D.cylinderGraph f hf hmarks).support)ᶜ}
    (hT : MapsTo (D.projCompl f hf hmarks) T (Subtype.val ⁻¹' range S'.base))
    {j : (BordismB.cylinder S'.surface).carrier → (BordismB.cylinder S'.surface).carrier}
    (hj : Continuous j) (hproj : ∀ z, cylinderProj S'.surface (j z) = cylinderProj S'.surface z)
    (hjT : ∀ z ∈ (D.cylinderGraph f hf hmarks).basePoints,
      ∀ w : ↥((D.cylinderGraph f hf hmarks).support)ᶜ,
        w.1 = j z.1 → w ∈ T) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j
      (D.cylinderClass f hf hmarks hbase)
      (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (D.projCompl f hf hmarks) hT S'.cohomologyClass) := by
  have hnot : ∀ z : ↥((D.cylinderGraph f hf hmarks).support)ᶜ,
      j z.1 ∉ (D.cylinderGraph f hf hmarks).support := by
    intro z h
    have h1 : cylinderProj S'.surface (j z.1) ∈ MarkedPoint.pt '' S'.marks :=
      (D.mem_support_cylinderGraph f hf hmarks _).1 h
    exact z.2 ((D.mem_support_cylinderGraph f hf hmarks _).2 (hproj z.1 ▸ h1))
  let κ : C(↥((D.cylinderGraph f hf hmarks).support)ᶜ,
      ↥((D.cylinderGraph f hf hmarks).support)ᶜ) :=
    ⟨fun z => ⟨j z.1, hnot z⟩, (hj.comp continuous_subtype_val).subtype_mk _⟩
  have hκ : MapsTo κ (D.cylinderGraph f hf hmarks).basePoints T :=
    fun z hz => hjT z hz (κ z) rfl
  refine ⟨κ, hκ, fun _ => rfl, ?_⟩
  have hcomp : (D.projCompl f hf hmarks).comp κ = D.projCompl f hf hmarks := by
    ext z
    exact hproj z.1
  have hgf : MapsTo ((D.projCompl f hf hmarks).comp κ) (D.cylinderGraph f hf hmarks).basePoints
      (Subtype.val ⁻¹' range S'.base) := fun z hz => hT (hκ hz)
  have e1 := relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (D.projCompl f hf hmarks) κ hT hκ S'.cohomologyClass hgf
  have e2 := LinearMap.congr_fun (relativeCohomology.map_congr ℤ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 hgf (D.mapsTo_projCompl f hf hmarks hbase) hcomp)
    S'.cohomologyClass
  exact e1.trans e2

end Class

section Gluing

variable [NeZero r] {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The model identity cylinder is a gluing of itself with itself along `S`, by any gluing maps
of its bordism which move the points along the vertical segments, over the heights strictly
between `0` and `1` with positive speed. -/
theorem isGluing_identityCylinder_of_height
    {j₁ j₂ : D.identityCylinder.toBordismB.carrier → D.identityCylinder.toBordismB.carrier}
    (hj : BordismB.IsGluing D.identityCylinder.toBordismB D.identityCylinder.toBordismB
      D.identityCylinder.toBordismB j₁ j₂) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ∀ t x, j₁ (cylinderPoint S.surface t x) = cylinderPoint S.surface (θ₁ t) x)
    (h₂ : ∀ t x, j₂ (cylinderPoint S.surface t x) = cylinderPoint S.surface (θ₂ t) x)
    (h10 : θ₁ 0 = 0) (h21 : θ₂ 1 = 1)
    (hθ₁ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₁ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₁ d t)
    (hθ₂ : ∀ t ∈ Ioo (0 : ℝ) 1, θ₂ t ∈ Ioo (0 : ℝ) 1 ∧ ∃ d > 0, HasDerivAt θ₂ d t) :
    D.identityCylinder.IsGluing D.identityCylinder D.identityCylinder := by
  have hinE : ∀ x, D.identityCylinder.toBordismB.inEnd x = cylinderPoint S.surface 0 x :=
    D.identityCylinder_inEnd
  have houtE : ∀ x, D.identityCylinder.toBordismB.outEnd x = cylinderPoint S.surface 1 x :=
    D.identityCylinder_outEnd
  have hproj₁ : ∀ z, cylinderProj S.surface (j₁ z) = cylinderProj S.surface z := by
    intro z
    obtain ⟨t, -, hz⟩ := exists_eq_cylinderPoint S.surface z
    rw [hz, h₁, cylinderProj_cylinderPoint, cylinderProj_cylinderPoint]
  have hproj₂ : ∀ z, cylinderProj S.surface (j₂ z) = cylinderProj S.surface z := by
    intro z
    obtain ⟨t, -, hz⟩ := exists_eq_cylinderPoint S.surface z
    rw [hz, h₂, cylinderProj_cylinderPoint, cylinderProj_cylinderPoint]
  have hsupp : ∀ z, z ∈ D.identityCylinder.graph.support ↔
      cylinderProj S.surface z ∈ MarkedPoint.pt '' S.marks :=
    D.mem_support_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
      (map_refl_image_marks S)
  have hseam' : ∀ y, j₁ (D.identityCylinder.toBordismB.outEnd y) =
      j₂ (D.identityCylinder.toBordismB.inEnd y) := fun y => (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hseam : ∀ y, j₁ (cylinderPoint S.surface 1 y) = j₂ (cylinderPoint S.surface 0 y) := by
    intro y
    rw [← houtE, ← hinE]
    exact hseam' y
  have hin₁ : ∀ x, j₁ (D.identityCylinder.toBordismB.inEnd x) =
      D.identityCylinder.toBordismB.inEnd x := fun x => by rw [hinE, h₁, h10]
  have hout₂ : ∀ x, j₂ (D.identityCylinder.toBordismB.outEnd x) =
      D.identityCylinder.toBordismB.outEnd x := fun x => by rw [houtE, h₂, h21]
  have hfig : D.identityCylinder.graph.figure =
      verticalFigure (X := D.identityCylinder.toBordismB.carrier) S (cylinderPoint S.surface) :=
    D.figure_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl S)
      (map_refl_image_marks S)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the maps are differentiable at the points of the ribbons
  have hd₁ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (cylinderPoint S.surface t x) := by
    intro t ht x
    refine (hj.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)
    rintro ⟨p, hp, hpx⟩
    have hp1 : p = (halfLineMk 0, p.2) := by
      refine Prod.ext ?_ rfl
      rw [← halfLineMk_coord p.1]
      exact congrArg halfLineMk hp
    rw [hp1] at hpx
    have h := (houtE p.2).symm.trans hpx
    exact absurd (cylinderPoint_inj S.surface h11 (Ioo_subset_Icc_self ht) h).1 ht.2.ne'
  have hd₂ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (cylinderPoint S.surface t x) := by
    intro t ht x
    refine (hj.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
    rintro ⟨p, hp, hpx⟩
    have hp1 : p = (halfLineMk 0, p.2) := by
      refine Prod.ext ?_ rfl
      rw [← halfLineMk_coord p.1]
      exact congrArg halfLineMk hp
    rw [hp1] at hpx
    have h := (hinE p.2).symm.trans hpx
    exact absurd (cylinderPoint_inj S.surface h01 (Ioo_subset_Icc_self ht) h).1 ht.1.ne
  refine ⟨j₁, j₂, hj, ?_, ?_, ?_, ?_, ?_⟩
  · -- the points of the graph
    ext z
    constructor
    · intro hz
      have hz' := (hsupp z).1 hz
      have hu : z ∈ range j₁ ∪ range j₂ := hj.range_union ▸ mem_univ z
      rcases hu with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (hsupp w).2 (hproj₁ w ▸ hz'), rfl⟩
      · exact Or.inr ⟨w, (hsupp w).2 (hproj₂ w ▸ hz'), rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (hsupp _).2 ((hproj₁ w).symm ▸ (hsupp w).1 hw)
      · exact (hsupp _).2 ((hproj₂ w).symm ▸ (hsupp w).1 hw)
  · -- the ribbons
    rw [hfig]
    exact verticalFigure_eq_map_union_map S hj.range_union hj.injective_left hj.injective_right
      hseam hd₁ hd₂ h₁ h₂ h10 h21 hθ₁ hθ₂
  · -- no coupons
    rw [hfig]
    show (∅ : Set _) = _ '' (∅ : Set _) ∪ _ '' (∅ : Set _)
    rw [image_empty, image_empty, union_self]
  · -- the class
    have hT : MapsTo (D.projCompl (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (preserves_refl S) (map_refl_image_marks S))
        (D.identityCylinder.graph.basePoints ∪ Subtype.val ⁻¹'
          ((j₁ ∘ D.identityCylinder.toBordismB.outEnd) '' range S.base))
        (Subtype.val ⁻¹' range S.base) := by
      rintro z (hz | ⟨b, hb, hbz⟩)
      · exact D.mapsTo_projCompl _ _ _ (fun i => ⟨i, rfl⟩) hz
      · show cylinderProj S.surface z.1 ∈ range S.base
        rw [← hbz]
        show cylinderProj S.surface (j₁ (D.identityCylinder.toBordismB.outEnd b)) ∈ range S.base
        rw [hproj₁, houtE, cylinderProj_cylinderPoint]
        exact hb
    refine ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hT
      S.cohomologyClass, ?_, ?_, ?_⟩
    · refine D.isPullbackOn_cylinderClass_of_cylinderProj _ _ _ (fun i => ⟨i, rfl⟩) hT
        hj.continuous_left hproj₁ ?_
      rintro z (⟨b, hb, hbz⟩ | ⟨b, hb, hbz⟩) w hw
      · exact Or.inl (Or.inl ⟨b, hb, ((hin₁ b).symm.trans (congrArg j₁ hbz)).trans hw.symm⟩)
      · exact Or.inr ⟨b, hb, (congrArg j₁ hbz).trans hw.symm⟩
    · refine D.isPullbackOn_cylinderClass_of_cylinderProj _ _ _ (fun i => ⟨i, rfl⟩) hT
        hj.continuous_right hproj₂ ?_
      rintro z (⟨b, hb, hbz⟩ | ⟨b, hb, hbz⟩) w hw
      · exact Or.inr ⟨b, hb, ((hseam' b).trans (congrArg j₂ hbz)).trans hw.symm⟩
      · exact Or.inl (Or.inr ⟨b, hb, ((hout₂ b).symm.trans (congrArg j₂ hbz)).trans hw.symm⟩)
    · refine D.isPullbackOn_cylinderClass_of_cylinderProj _ _ _ (fun i => ⟨i, rfl⟩) hT continuous_id
        (fun _ => rfl) ?_
      intro z hz w hw
      exact Or.inl ((Subtype.ext hw : w = z) ▸ hz)
  · -- the weight
    obtain ⟨β, hβ, hL⟩ := S.isLagrangian
    refine ⟨β, hβ, ?_⟩
    have hψ : IsCylinderMap D.identityCylinder.toBordismB
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (cylinderDiffeomorph S.surface) :=
      isCylinderMap_relabelIn_cylinder _ (preserves_refl S)
    have hpush : D.identityCylinder.toBordismB.pushLagrangian S.lagrangian = S.lagrangian := by
      rw [hψ.pushLagrangian_eq_iff S.lagrangian S.lagrangian]
      have hid : (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier := rfl
      rw [hid, singularCohomologyB.map_id, Submodule.map_id]
    rw [hpush, LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic β hL.1, sub_zero]
    rfl

/-- **The model identity cylinder is a gluing of itself with itself.**  For every decorated
surface `S`, with any marked points and any class, the model identity cylinder is a composition
of itself with itself along `S`: the vertical ribbons of the two copies are joined at the marked
points of `S`, the classes of the two copies at its base points, and the weights add with the
Maslov index `0`. -/
theorem isGluing_identityCylinder :
    D.identityCylinder.IsGluing D.identityCylinder D.identityCylinder := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨θ₁, h₁, h10, hθ₁⟩ := exists_height_collarTwist S.surface hσ
  obtain ⟨θ₂, h₂, h21, hθ₂⟩ := exists_height_cylinderToOutCollar S.surface hβ
  have hj : BordismB.IsGluing D.identityCylinder.toBordismB D.identityCylinder.toBordismB
      D.identityCylinder.toBordismB (collarTwist D.identityCylinder.toBordismB.outCollar σ)
      (cylinderToOutCollar D.identityCylinder.toBordismB D.identityCylinder.toBordismB
        (cylinderDiffeomorph S.surface) β) :=
    BordismB.isGluing_collarTwist_cylinderToOutCollar _ _ (cylinderDiffeomorph S.surface) hσ hβ
      (fun _ => rfl) (fun _ => rfl)
  exact D.isGluing_identityCylinder_of_height hj h₁ h₂ h10 h21 hθ₁ hθ₂

end Gluing

end MarkDiscs

/-- **The identity cylinder composed with itself.**  Every decorated surface `S`, with any
marked points and any class, has a mapping cylinder of the identity which is a gluing of itself
with itself along `S`. -/
theorem DecoratedCobordism.exists_isMappingCylinder_refl_isGluing [NeZero r]
    (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧ M.IsGluing M M := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  exact ⟨D.identityCylinder, ⟨cylinderDiffeomorph S.surface,
    isCylinderMap_relabelIn_cylinder _ (MarkDiscs.preserves_refl S),
    D.figure_cylinderGraph _ (MarkDiscs.preserves_refl S) (MarkDiscs.map_refl_image_marks S),
    ⟨D.projCompl _ (MarkDiscs.preserves_refl S) (MarkDiscs.map_refl_image_marks S),
      D.mapsTo_projCompl _ _ _ (fun i => ⟨i, rfl⟩), fun _ => rfl, rfl⟩, rfl⟩,
    D.isGluing_identityCylinder⟩

end CGP
