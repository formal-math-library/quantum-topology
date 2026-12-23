/-
Settled networks get a given collar and one figure near the boundary.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegFraming
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Shallow
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Seam
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.CollarIsotopy

/-!
# The standard form near the boundary

A settled network is moved, without changing its vectors and rigidly over the discs of the
insertions, to one settled in a given collar, with straight legs, boundary coupons deeper than
`1 / 2`, and a figure at the depths below `1 / 2` which is the same for all networks.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.exists_collar_changed`: the change of the collar.
* `DefectTQFT.FRS.exists_boundaryStandard`: the standard form.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : X.Bulk → Net.Disc X.carrier} {depth₀ : X.carrier → ℝ} {proj₀ : X.carrier → X.carrier}

/-- An isotopy in the interior off the discs slides a settled network from the pulled back
collar to the collar. -/
theorem Network.IsSettled.exists_slid {N : Network X}
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier)
    (hN : N.IsSettled D (depth₀ ∘ ψ.toFun 1) (proj₀ ∘ ψ.toFun 1) W)
    (h₀ : IsCollar depth₀ proj₀) (hdeep : ∀ b, ∀ x ∈ (W b).carrier, 1 < depth₀ x)
    (hW : ∀ b, Disjoint ψ.support (W b).carrier) :
    ∃ N' : Network X, N'.IsSettled D depth₀ proj₀ W ∧ HaveEqualVectors Z.map Z.unit D N N' ∧
      Network.AgreeOn D.height N' N (⋃ b, (W b).openPart) ∧
      (∀ r, N.HasSingleExit W r → N'.HasSingleExit W r) ∧
      ∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
        ∃ c', N.IsLineCoupon c' ∧ N'.plaque c q = ψ.toFun 1 (N.plaque c' q) := by
  obtain ⟨b₀, hb₀, hb⟩ : ∃ b₀ > (0 : ℝ), ∀ x ∈ ψ.support, b₀ ^ 2 < D.height x := by
    obtain ⟨m, hm, hle⟩ := ψ.isCompact_support.exists_forall_le'
      (a := (0 : ℝ)) D.isBoundaryDefining.contMDiff.continuous.continuousOn fun x hx =>
        lt_of_le_of_ne (D.isBoundaryDefining.nonneg x) fun e =>
          disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (ψ.support_subset_interior hx)
            ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm)
    refine ⟨min (m / 2) 1, lt_min (half_pos hm) one_pos, fun x hx => lt_of_lt_of_le ?_ (hle x hx)⟩
    nlinarith [min_le_left (m / 2) 1, min_le_right (m / 2) 1, lt_min (half_pos hm) one_pos]
  set F := N.slabMotion ψ (half_pos hb₀) (half_lt_self hb₀)
  have hslice : ∀ x, F.toDiffeomorph (x, 0) = (F.base x, 0) := fun x => by
    show slabLift ψ _ (contDiff_heightCutoff _ _) 1 (x, (0 : ℝ)) = (ψ.toFun 1 x, 0)
    rw [slabLift_apply, _root_.one_mul,
      heightCutoff_of_abs_le (half_pos hb₀).le (half_lt_self hb₀) (by simpa using (half_pos hb₀).le)]
  refine (hN.moved F h₀ hdeep hslice (fun x => ?_)
    (fun x hx => ψ.fixed_of_mem_boundary 1 hx)
    (fun b p hp => slabLift_eq_self ψ _ (contDiff_heightCutoff _ _) 1
      (Or.inl (disjoint_right.1 (hW b) hp))) ?_ ?_).elim fun h ⟨ha, hr⟩ =>
    ⟨_, h, N.haveEqualVectors_slabMotion Z ψ _ _ hb, ha, hr, fun c hc q _ => ⟨c, hc, rfl⟩⟩
  · refine (mfderiv_slabLift_one ψ (contDiff_heightCutoff _ _) (p := (x, (0 : ℝ)))
        (heightCutoff_eventuallyEq (half_pos hb₀).le (half_lt_self hb₀)
          (by simpa using half_pos hb₀)) (0, 1)).trans ?_
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
  · intro p
    show (slabLift ψ _ (contDiff_heightCutoff _ _) 1 p).2 ^ 2 ≤
      D.height (slabLift ψ _ (contDiff_heightCutoff _ _) 1 p).1 ↔ _
    by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b₀
    · have hlt : p.2 ^ 2 < b₀ ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      rw [slabLift_apply]
      exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))).le (hlt.trans (hb _ hp.1)).le
    · rw [slabLift_eq_self]
      exact (not_and_or.1 hp).imp_right fun h =>
        heightCutoff_of_le_abs (half_pos hb₀).le (half_lt_self hb₀) (not_lt.1 h)
  · intro s
    refine slabLift_eq_self ψ _ (contDiff_heightCutoff _ _) 1 (or_iff_not_imp_left.2 fun h =>
      heightCutoff_of_le_abs (half_pos hb₀).le (half_lt_self hb₀) ?_)
    have hs : (D.incl s).2 ^ 2 = D.height (D.incl s).1 := D.range_incl.subset (mem_range_self s)
    nlinarith [hb _ (not_not.1 h), sq_abs (D.incl s).2, abs_nonneg (D.incl s).2]

/-- **The change of the collar**, with the boundary coupons lifted beyond the depth `1 / 2`. -/
theorem Network.IsSettled.exists_collar_changed {N : Network X} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} (hN : N.IsSettled D depth proj W)
    (h₀ : IsCollar depth₀ proj₀) (hdeep : ∀ b, ∀ x ∈ (W b).carrier, 1 < depth₀ x) :
    ∃ N₁ : Network X, N₁.IsSettled D depth₀ proj₀ W ∧ HaveEqualVectors Z.map Z.unit D N N₁ ∧
      Network.AgreeOn D.height N₁ N (⋃ b, (W b).openPart) ∧
      (∀ r, N.HasSingleExit W r → N₁.HasSingleExit W r) ∧
      ∀ c, N₁.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
        1 / 2 < depth₀ (N₁.plaque c q) := by
  obtain ⟨N₁, depth₁, proj₁, h₁, he₁, ha₁, hs₁, hgerm⟩ := hN.exists_seamed Z h₀
  set K : Set X.carrier := ⋃ b, (W b).carrier
  have hK : IsClosed K := isClosed_iUnion_of_finite fun b => (W b).isClosed_carrier
  have hKd : ∀ x ∈ K, 1 < depth₀ x := fun x hx =>
    (mem_iUnion.1 hx).elim fun b hb => hdeep b x hb
  obtain ⟨ψ, hψK, hle, heq, hproj, hline⟩ := h₁.isCollar.exists_isotopy X.orientation h₀ hK
    (fun x hx => (mem_iUnion.1 hx).elim fun b hb => h₁.disc_deep b x hb) hKd
    (Set.finite_range X.bdryPt)
    fun p ⟨b, hb⟩ => hb ▸ hgerm b
  have hlines : ∀ b, collarLine (depth₀ ∘ ψ.toFun 1) (proj₀ ∘ ψ.toFun 1) (X.bdryPt b) =
      collarLine depth₁ proj₁ (X.bdryPt b) := fun b => Set.ext fun x =>
    ⟨fun ⟨hd, hp⟩ => ⟨(hle x).1 hd, (hline _ (mem_range_self b) x ((hle x).1 hd)).1 hp⟩,
      fun ⟨hd, hp⟩ => ⟨(hle x).2 hd, (hline _ (mem_range_self b) x hd).2 hp⟩⟩
  obtain ⟨N₂, h₂, he₂, ha₂, hs₂, -⟩ := (h₁.of_collar
    (h₀.comp_diffeomorph (ψ.diffeo 1) fun x hx => ψ.fixed_of_mem_boundary 1 hx)
    hle heq hproj hlines).exists_slid Z ψ h₀ hdeep
      fun b => hψK.mono_right (subset_iUnion_of_subset b Subset.rfl)
  have hQ : IsCompact (⋃ c ∈ {c | N₂.IsLineCoupon c}, N₂.plaque c '' RibbonGraphB.unitSquare) :=
    (toFinite _).isCompact_biUnion fun c _ =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (N₂.plaque_contMDiffOn c).continuousOn
  obtain ⟨φ, hφK, hle', heq', hproj', hQd⟩ := h₀.exists_lift_isotopy X.orientation hK hKd hQ
    (iUnion₂_subset fun c _ => by
      rintro _ ⟨q, hq, rfl⟩
      exact N₂.plaque_interior c q hq)
  obtain ⟨N₃, h₃, he₃, ha₃, hs₃, hpl⟩ := (h₂.of_collar
    (h₀.comp_diffeomorph (φ.diffeo 1) fun x hx => φ.fixed_of_mem_boundary 1 hx)
    hle' heq' (fun x hx => hproj' x hx.le) fun b => Set.ext fun x =>
      ⟨fun ⟨hd, hp⟩ => ⟨(hle' x).1 hd, (hproj' x ((hle' x).1 hd)).symm.trans hp⟩,
        fun ⟨hd, hp⟩ => ⟨(hle' x).2 hd, (hproj' x hd).trans hp⟩⟩).exists_slid Z φ h₀ hdeep
      fun b => hφK.mono_right (subset_iUnion_of_subset b Subset.rfl)
  refine ⟨N₃, h₃, he₁.trans (he₂.trans he₃), ha₃.trans (ha₂.trans ha₁),
    fun r hr => hs₃ r (hs₂ r (hs₁ r hr)), fun c hc q hq => ?_⟩
  obtain ⟨c', hc', e⟩ := hpl c hc q hq
  rw [e]
  exact hQd _ (mem_iUnion₂.2 ⟨c', hc', mem_image_of_mem _ hq⟩)

/-- **The standard form near the boundary**: the networks get a given collar and one figure near
the boundary. -/
theorem exists_boundaryStandard
    (h₀ : IsCollar depth₀ proj₀) (hdeep : ∀ b, ∀ x ∈ (W b).carrier, 1 < depth₀ x) :
    ∃ T : Network X, ∀ (N : Network X) (M) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier),
      N.IsSettled D depth proj W → IsCarried D N M →
        ∃ N' : Network X, N'.IsSettled D depth₀ proj₀ W ∧ N'.HasStraightLegs depth₀ proj₀ ∧
          HaveEqualVectors Z.map Z.unit D N N' ∧
          (∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
            1 / 2 < depth₀ (N'.plaque c q)) ∧
          Network.AgreeOn D.height N' T {x | depth₀ x < 1 / 2} ∧
          Network.AgreeOn D.height N' N (⋃ b, (W b).openPart) ∧
          ∀ r, N.HasSingleExit W r → N'.HasSingleExit W r := by
  obtain ⟨ν₀, hν₀⟩ := Network.exists_legFraming Z (D := D) (W := W) h₀
  have key : ∀ (N : Network X) (M) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier),
      N.IsSettled D depth proj W → IsCarried D N M →
        ∃ N' : Network X, N'.IsSettled D depth₀ proj₀ W ∧ N'.HasStraightLegs depth₀ proj₀ ∧
          HaveEqualVectors Z.map Z.unit D N N' ∧
          (∀ b r, N'.IsBoundaryLeg b r → ∀ s ∈ Ioc (0 : ℝ) 1,
            depth₀ (N'.strand r s).1 < 1 / 2 → N'.framing r s = ν₀ b (N'.strand r s).1) ∧
          Network.AgreeOn D.height N' N (⋃ b, (W b).openPart) ∧
          (∀ c, N'.IsLineCoupon c → ∀ q ∈ RibbonGraphB.unitSquare,
            1 / 2 < depth₀ (N'.plaque c q)) ∧
          ∀ r, N.HasSingleExit W r → N'.HasSingleExit W r := by
    intro N M depth proj hN hM
    obtain ⟨N₁, h₁, he₁, ha₁, hs₁, hd₁⟩ := hN.exists_collar_changed Z h₀ hdeep
    obtain ⟨M₁, hM₁⟩ := he₁.carried_iff.1 ⟨M, hM⟩
    obtain ⟨N', h', hl', he', ha', hs', hd', hν'⟩ := hν₀ N₁ M₁ h₁ hM₁ hd₁
    exact ⟨N', h', hl', he₁.trans he', hν', ha'.trans ha₁, hd', fun r hr => hs' r (hs₁ r hr)⟩
  by_cases hex : ∃ (N : Network X) (M : _) (depth : X.carrier → ℝ)
      (proj : X.carrier → X.carrier), N.IsSettled D depth proj W ∧ IsCarried D N M
  · obtain ⟨N₀, M₀, depth', proj', h, hM₀⟩ := hex
    obtain ⟨T, hT, hlT, -, hνT, -, hdT, -⟩ := key N₀ M₀ depth' proj' h hM₀
    refine ⟨T, fun N M depth proj hN hM => ?_⟩
    obtain ⟨N', h', hl', he', hν', ha', hd', hs'⟩ := key N M depth proj hN hM
    exact ⟨N', h', hl', he',
      hd', Network.agreeOn_shallow h' hT hl' hlT hd' hdT hν' hνT, ha', hs'⟩
  · exact ⟨
      { graph :=
          { ribbons := 0, coupons := 0, dir := isEmptyElim, annular := isEmptyElim
            legs := isEmptyElim
            legs_nodup := fun c => isEmptyElim c
            legs_disjoint := fun c => isEmptyElim c
            annular_not_leg := fun r => isEmptyElim r }
        colouring := ⟨isEmptyElim, fun c => isEmptyElim c⟩
        kind := isEmptyElim, strand := isEmptyElim, framing := isEmptyElim, plaque := isEmptyElim
        dir_eq := fun r => isEmptyElim r
        annular_eq := fun r => isEmptyElim r
        strand_contMDiffOn := fun r => isEmptyElim r
        framing_continuousOn := fun r => isEmptyElim r
        framing_independent := fun r => isEmptyElim r
        plaque_contMDiffOn := fun c => isEmptyElim c
        plaque_interior := fun c => isEmptyElim c
        plaque_positive := fun c => isEmptyElim c
        plaque_injective := fun c => isEmptyElim c
        strand_injective := fun r => isEmptyElim r
        strand_plaque := fun r => isEmptyElim r
        legs_attached := fun c => isEmptyElim c },
      fun N M depth proj hN hM => absurd ⟨N, M, depth, proj, hN, hM⟩ hex⟩

end DefectTQFT.FRS

end
