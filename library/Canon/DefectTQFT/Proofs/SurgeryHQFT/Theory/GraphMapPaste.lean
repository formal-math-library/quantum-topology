/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Naturality
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.SeamWitness
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The map of a pasted system

If a coloured system in a bordism is pasted from coloured systems in two pieces, the middle
surfaces being identified by a diffeomorphism, its map is the composite of the maps of the pieces
and the transports, with the weight corrected by the Maslov index.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_seam_germ`: a track that regularises one side of a seam does so
  for the germs of the other side.
* `DefectTQFT.SurgeryHQFT.map_paste`: the map of a pasted system.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Set Function Filter Topology AlgebraicTopology
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- The transports of inverse diffeomorphisms are inverse. -/
theorem diffeoTransport_cancel {R S : DecoratedSurface C}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier} (e : ∀ a, g (f a) = a)
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hmf : MarkedPoint.map f '' R.marks = S.marks)
    (hg : S.surface.orientation.Preserves R.surface.orientation g)
    (hmg : MarkedPoint.map g '' S.marks = R.marks)
    (hLf : IgnoresWeights map ∨ KeepsLagrangian R S f)
    (hLg : IgnoresWeights map ∨ KeepsLagrangian S R g) :
    (diffeoTransport hZ f hf hmf hLf).hom ≫ (diffeoTransport hZ g hg hmg hLg).hom = 𝟙 _ :=
  congrArg Iso.hom ((diffeoTransport_trans hZ (e := Diffeomorph.refl (𝓡 2) R.surface.carrier ∞)
    (fun a => (e a).symm) hf hmf hg hmg (SurfaceIso.refl R).preserves
    (SurfaceIso.refl R).image_marks hLf hLg (Or.inr (keepsLagrangian_refl R))).symm.trans
      (diffeoTransport_refl hZ (fun _ => rfl) _ _ _))

/-- The map of a coloured system is natural, read through the ends of its image. -/
theorem transport_comp_map_symm {R R' S S' : DecoratedSurface C}
    {V' : BordismB S.surface S'.surface} {V : BordismB R.surface R'.surface}
    {T' : TetraSystem V'.carrier ((𝓡∂ (2 + 1)).boundary V'.carrier)} {d' : T'.DualData C}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hT : T.IsRegular)
    {d : T.DualData C} (hd : d.MarksMatch) (G : CobordismGraph (S := R) (S' := R') V)
    (hG : G.figure = (d.ribbons hT hd).figure)
    (f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hm : MarkedPoint.map f '' R.marks = S.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian R S f)
    (f' : R'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf' : R'.surface.orientation.Preserves S'.surface.orientation f')
    (hm' : MarkedPoint.map f' '' R'.marks = S'.marks)
    (h' : IgnoresWeights map ∨ KeepsLagrangian R' S' f')
    (Φ : V'.carrier ≃ₜ V.carrier)
    (hΦ : Φ '' (𝓡∂ (2 + 1)).boundary V'.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    {q : ℝ → R.surface.carrier → R.surface.carrier}
    {q' : ℝ → R'.surface.carrier → R'.surface.carrier} (hq : IsSmoothingTrack R q)
    (hq' : IsSmoothingTrack R' q') (hin : ∀ y, Φ (V'.inEnd (f y)) = V.inEnd (q 1 y))
    (hout : ∀ y, Φ (V'.outEnd (f' y)) = V.outEnd (q' 1 y))
    {σ : Fin T'.card ≃ Fin T.card} (hσ : IsReindex (T'.map Φ hΦ) T σ)
    (ho : ∀ a, d.obj (σ a.1, a.2) = d'.obj a)
    (hc : ∀ t, Arrow.mk (d.coupon (σ t)) = Arrow.mk (d'.coupon t)) {n n' : ℤ}
    (hn : IgnoresWeights map ∨ n' = n) {g : obj S ⟶ obj S'}
    (hg : d'.IsGraphMap map n' g) :
    (diffeoTransport hZ f hf hm h).hom ≫ g =
      map ⟨V, G, n⟩ ≫ (diffeoTransport hZ f' hf' hm' h').hom := by
  have h₁ : IgnoresWeights map ∨ KeepsLagrangian S R f.symm :=
    h.imp id fun hk => (⟨f, hf, hm, hk⟩ : SurfaceIso R S).symm.comap_lagrangian
  have h₂ : IgnoresWeights map ∨ KeepsLagrangian S' R' f'.symm :=
    h'.imp id fun hk => (⟨f', hf', hm', hk⟩ : SurfaceIso R' S').symm.comap_lagrangian
  have hf₁ : S.surface.orientation.Preserves R.surface.orientation f.symm :=
    (pushIso f hf hm).symm.preserves
  have hm₁ : MarkedPoint.map f.symm '' S.marks = R.marks := (pushIso f hf hm).symm.image_marks
  have hf₂ : S'.surface.orientation.Preserves R'.surface.orientation f'.symm :=
    (pushIso f' hf' hm').symm.preserves
  have hm₂ : MarkedPoint.map f'.symm '' S'.marks = R'.marks :=
    (pushIso f' hf' hm').symm.image_marks
  have key := transport_comp_map hZ hT hd G hG f.symm hf₁ hm₁ h₁ f'.symm hf₂ hm₂ h₂ Φ hΦ hq hq'
    (fun y => by rw [← hin, f.apply_symm_apply]) (fun y => by rw [← hout, f'.apply_symm_apply])
    hσ ho hc hn hg
  rw [← Category.comp_id g, ← diffeoTransport_cancel hZ f'.apply_symm_apply hf₂ hm₂ hf' hm' h₂ h',
    reassoc_of% key, ← Category.assoc,
    diffeoTransport_cancel hZ f.symm_apply_apply hf hm hf₁ hm₁ h h₁, Category.id_comp]

omit hZ

variable {P Q Q' P' A B : BordismB.ClosedOrientedManifold 2}

omit [RightRigidCategory C] in
/-- **The germs of the two sides of a seam.**  A map of the seam that is, read in the first piece,
the last map of a homeomorphism to a regular system makes the germs of the second piece
smooth. -/
theorem exists_seam_germ {V₁ : BordismB P Q} {V₂ : BordismB Q' P'} {V : BordismB A B}
    {T₁ : TetraSystem V₁.carrier ((𝓡∂ (2 + 1)).boundary V₁.carrier)}
    {T₂ : TetraSystem V₂.carrier ((𝓡∂ (2 + 1)).boundary V₂.carrier)}
    {j₁ : C(V₁.carrier, V.carrier)} {j₂ : C(V₂.carrier, V.carrier)}
    (hP : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary V.carrier))
    {f : Q.carrier → Q'.carrier} (hfi : Injective f)
    (hglue : ∀ x y, j₁ x = j₂ y ↔ ∃ m, x = V₁.outEnd m ∧ y = V₂.inEnd (f m))
    {E : V₁.carrier ≃ₜ V₁.carrier}
    {hE : E '' (𝓡∂ (2 + 1)).boundary V₁.carrier = (𝓡∂ (2 + 1)).boundary V₁.carrier}
    (hR : (T₁.map E hE).IsRegular) {r : Q.carrier → Q.carrier}
    (hout : ∀ m, E (V₁.outEnd m) = V₁.outEnd (r m))
    {a : Fin T₂.card × Fin 4} (ha : T₂.mate a = none) {g₀ : ℝ × ℝ → Q.carrier}
    (hg₀ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = V₂.inEnd (f (g₀ z))) :
    ∃ γ : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ γ 0 ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, r (g₀ z) = γ z := by
  have hinj : Injective V₂.inEnd := fun x y h => congrArg Prod.snd (V₂.injective_inCollar h)
  have hinj' : Injective V₁.outEnd := fun x y h => congrArg Prod.snd (V₁.injective_outCollar h)
  rcases hP.free₂ a ha with hb | ⟨b, hb⟩
  · exfalso
    have e : j₁ (V₁.outEnd (g₀ 0)) = j₂ (T₂.chart a.1 (inward a.2 0 0 0)) :=
      (hglue _ _).2 ⟨_, rfl, hg₀.self_of_nhds⟩
    refine (hP.meet _ _ e).2.2 ?_
    rw [e, chart_inward_zero]
    exact hb triangleCentre
  have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₁.chart b.1 (inward b.2 z.1 z.2 0) = V₁.outEnd (g₀ z) := by
    filter_upwards [hg₀, eventually_abs_lt (show (0 : ℝ) < 1 / 6 by norm_num)] with z hz hs
    have e := hb.2.2.2 ⟨_, faceWeights_mem hs.1 hs.2⟩
    rw [← T₁.chart_inward_face b hs.1 hs.2, ← T₂.chart_inward_face a hs.1 hs.2, hz] at e
    obtain ⟨m, e₁, e₂⟩ := (hglue _ _).1 e
    rw [e₁, hfi (hinj e₂)]
  obtain ⟨δ, hδ, hc⟩ := hR.collar_regular b hb.1
  have h0 : E (T₁.chart b.1 (inward b.2 0 0 0)) = V₁.outEnd (r (g₀ 0)) :=
    (congrArg E hev.self_of_nhds).trans (hout _)
  obtain ⟨γ, hγ, he⟩ := hc.resolve_left fun ⟨γ, _, he⟩ => V₁.inCollar_ne_outCollar _ _
    ((he 0 0 0 (by simpa) (by simpa) le_rfl hδ).symm.trans
      (((chart_map T₁ E hE _ _)).trans h0))
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hev, eventually_abs_lt hδ] with z hz hs
  have e := he z.1 z.2 0 hs.1 hs.2 le_rfl hδ
  rw [chart_map, hz, hout] at e
  exact hinj' e

variable {S₀ S₁ S₁' S₂ S S' : DecoratedSurface C}
  {V₁ : BordismB S₀.surface S₁.surface} {V₂ : BordismB S₁'.surface S₂.surface}
  {V : BordismB S.surface S'.surface}
  {T₁ : TetraSystem V₁.carrier ((𝓡∂ (2 + 1)).boundary V₁.carrier)} {d₁ : T₁.DualData C}
  {T₂ : TetraSystem V₂.carrier ((𝓡∂ (2 + 1)).boundary V₂.carrier)} {d₂ : T₂.DualData C}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

include hZ

/-- **The map of a pasted system** is the composite of the maps of the pieces. -/
theorem map_paste (ho₁ : T₁.IsOriented V₁.orientation)
    (hfree₁ : ∀ a, T₁.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₀.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₁.chart a.1 (inward a.2 z.1 z.2 0) = V₁.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₁.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₁.chart a.1 (inward a.2 z.1 z.2 0) = V₁.outEnd (g₀ z))
    (hd₁ : d₁.MarksMatch) (ho₂ : T₂.IsOriented V₂.orientation)
    (hfree₂ : ∀ a, T₂.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₁'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = V₂.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₂.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = V₂.outEnd (g₀ z))
    (hd₂ : d₂.MarksMatch)
    (f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁'.surface.carrier)
    (hf : S₁.surface.orientation.Preserves S₁'.surface.orientation f)
    (hm : MarkedPoint.map f '' S₁.marks = S₁'.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian S₁ S₁' f)
    (f₀ : S₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf₀ : S₀.surface.orientation.Preserves S.surface.orientation f₀)
    (hm₀ : MarkedPoint.map f₀ '' S₀.marks = S.marks)
    (h₀ : IgnoresWeights map ∨ KeepsLagrangian S₀ S f₀)
    (f₂ : S₂.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf₂ : S₂.surface.orientation.Preserves S'.surface.orientation f₂)
    (hm₂ : MarkedPoint.map f₂ '' S₂.marks = S'.marks)
    (h₂ : IgnoresWeights map ∨ KeepsLagrangian S₂ S' f₂)
    {j₁ : C(V₁.carrier, V.carrier)} {j₂ : C(V₂.carrier, V.carrier)}
    (hP : CanPaste T₁ T₂ j₁ j₂ ((𝓡∂ (2 + 1)).boundary V.carrier))
    (hglue : ∀ x y, j₁ x = j₂ y ↔ ∃ m, x = V₁.outEnd m ∧ y = V₂.inEnd (f m))
    (hin : ∀ m, j₁ (V₁.inEnd m) = V.inEnd (f₀ m))
    (hout : ∀ m, j₂ (V₂.outEnd m) = V.outEnd (f₂ m))
    {σ : Fin hP.paste.card ≃ Fin T.card} (hσ : IsReindex hP.paste T σ)
    (hobj : ∀ a b, IsSeamPair T₁ T₂ j₁ j₂ a b → d₁.obj a = d₂.obj b)
    (ho : ∀ a, d.obj (σ a.1, a.2) = (DualData.paste hP d₁ d₂ hobj).obj a)
    (hc : ∀ t, Arrow.mk (d.coupon (σ t)) = Arrow.mk ((DualData.paste hP d₁ d₂ hobj).coupon t))
    {n₁ n₂ n : ℤ}
    (hn : IgnoresWeights map ∨
      ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₁.surface.carrier ℝ 1),
        S₁.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        n = n₁ + n₂ - β.maslovIndexB (V₁.pushLagrangian S₀.lagrangian) S₁.lagrangian
          ((V₂.pullLagrangian S₂.lagrangian).map
            (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)))
    {g₁ : obj S₀ ⟶ obj S₁} {g₂ : obj S₁' ⟶ obj S₂} {g : obj S ⟶ obj S'}
    (hg₁ : d₁.IsGraphMap map n₁ g₁) (hg₂ : d₂.IsGraphMap map n₂ g₂)
    (hg : d.IsGraphMap map n g) :
    (diffeoTransport hZ f₀ hf₀ hm₀ h₀).hom ≫ g =
      (g₁ ≫ (diffeoTransport hZ f hf hm h).hom ≫ g₂) ≫
        (diffeoTransport hZ f₂ hf₂ hm₂ h₂).hom := by
  classical
  -- the regular systems of the two pieces
  obtain ⟨E₁, hE₁, q, w, hq, hw, hR₁, hM₁, hin₁, hout₁⟩ :=
    DualData.exists_regular_witness ho₁ hfree₁ hd₁
  let U₂ := V₂.relabelIn f hf
  have hdU : DualData.MarksMatch (W := U₂) d₂ :=
    hd₂.relabel (f' := Diffeomorph.refl (𝓡 2) S₂.surface.carrier ∞)
      (hf := hf) (hf' := (SurfaceIso.refl S₂).preserves) hm (SurfaceIso.refl S₂).image_marks
  have hfreeU : ∀ a, T₂.mate a = none →
      (∃ g₀ : ℝ × ℝ → S₁.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.inEnd (g₀ z)) ∨
      ∃ g₀ : ℝ × ℝ → S₂.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T₂.chart a.1 (inward a.2 z.1 z.2 0) = U₂.outEnd (g₀ z) := by
    intro a ha
    refine (hfree₂ a ha).imp_left fun ⟨g₀, hg₀, hb, hz⟩ => ⟨f.symm ∘ g₀,
      ((f.symm.contMDiff.of_le (by simp)).contMDiffAt).comp 0 hg₀, ?_, hz.mono fun z hz => ?_⟩
    · rw [mfderiv_comp 0 (f.symm.mdifferentiable (by simp) _)
        (hg₀.mdifferentiableAt one_ne_zero)]
      exact (f.symm.mfderivToContinuousLinearEquiv (by simp) (g₀ 0)).bijective.comp hb
    · exact hz.trans (congrArg V₂.inEnd (f.apply_symm_apply _)).symm
  obtain ⟨E₂, hE₂, q', hq', hR₂, hM₂, hin₂, hout₂⟩ :=
    DualData.exists_regular_witness_inTrack (V := U₂) (d := d₂) ho₂ hfreeU hdU hw
      fun a ha g₀ hg₀ => exists_seam_germ hP f.injective hglue hR₁ hout₁ ha hg₀
  -- the gluing of the pieces
  obtain ⟨X, k₁, k₂, hX⟩ := BordismB.exists_isGluing V₁ U₂
  let K₁ : C(V₁.carrier, X.carrier) := ⟨k₁, hX.continuous_left⟩
  let K₂ : C(U₂.carrier, X.carrier) := ⟨k₂, hX.continuous_right⟩
  have hK : BordismB.IsGluing V₁ U₂ X K₁ K₂ := hX
  have hXin : ∀ y, k₁ (V₁.inEnd y) = X.inEnd y := fun y => by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    exact he (Manifold.halfLineMk 0, y) (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  have hXout : ∀ y, k₂ (U₂.outEnd y) = X.outEnd y := fun y => by
    obtain ⟨ε, hε, he⟩ := hX.exists_outCollar
    exact he (Manifold.halfLineMk 0, y) (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_homeomorph_of_pieces (a₁ := j₁) (a₂ := j₂)
    (b₁ := K₁.comp ⟨E₁, E₁.continuous⟩) (b₂ := K₂.comp ⟨E₂, E₂.continuous⟩) hP.injective₁
    hP.injective₂ (hX.injective_left.comp E₁.injective) (hX.injective_right.comp E₂.injective)
    hP.cover (by
      show range (k₁ ∘ E₁) ∪ range (k₂ ∘ E₂) = univ
      rw [range_comp, range_comp, E₁.range_coe, E₂.range_coe, image_univ, image_univ]
      exact hX.range_union)
    fun x y => by
      refine (hglue x y).trans ?_
      show _ ↔ k₁ (E₁ x) = k₂ (E₂ y)
      rw [hX.eq_iff]
      constructor
      · rintro ⟨m, rfl, rfl⟩
        exact ⟨w 1 m, hout₁ m, hin₂ m⟩
      · rintro ⟨z, e₁, e₂⟩
        obtain ⟨m, rfl⟩ := (hw.bijective 1).surjective z
        exact ⟨m, E₁.injective (e₁.trans (hout₁ m).symm), E₂.injective (e₂.trans (hin₂ m).symm)⟩
  have hΦ : Φ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary X.carrier :=
    Brouwer.image_boundary_of_homeomorph _ _ Φ
  obtain ⟨hP', hre⟩ := hP.exists_map (k₁ := K₁) (k₂ := K₂) E₁ hE₁ E₂ hE₂ Φ hΦ
    hΦ₁ hΦ₂
  -- the regular system of the whole
  have hobj' := DualData.obj_eq_of_isSeamPair hK (d₁.map E₁ hE₁) (d₂.map E₂ hE₂) hM₁ hM₂
  have hR := hP'.isRegular_of_isGluing hK hR₁ hR₂
  have hM := DualData.marksMatch_paste hP' _ _ hobj' hK hR₁ hR₂ hM₁ hM₂
  obtain ⟨G₁, hG₁⟩ := BordismRibbons.exists_cobordismGraph ((d₁.map E₁ hE₁).ribbons hR₁ hM₁)
  obtain ⟨G₂, hG₂⟩ := BordismRibbons.exists_cobordismGraph
    (DualData.ribbons (W := U₂) (d₂.map E₂ hE₂) hR₂ hM₂)
  obtain ⟨G, hG⟩ := BordismRibbons.exists_cobordismGraph
    ((DualData.paste hP' (d₁.map E₁ hE₁) (d₂.map E₂ hE₂) hobj').ribbons hR hM)
  -- the weight
  obtain ⟨β, hβ, hN⟩ :
      ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₁.surface.carrier ℝ 1),
      S₁.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        (IgnoresWeights map ∨ n = n₁ + n₂ - β.maslovIndexB (V₁.pushLagrangian S₀.lagrangian)
          S₁.lagrangian (U₂.pullLagrangian S₂.lagrangian)) := by
    rcases hn with hi | ⟨β, hβ, e⟩
    · obtain ⟨β, hβ, -⟩ := S₁.isLagrangian
      exact ⟨β, hβ, Or.inl hi⟩
    · refine ⟨β, hβ, Or.inr (e.trans ?_)⟩
      congr 2
      rw [BordismB.pullLagrangian, BordismB.pullLagrangian, ← Submodule.map_comp,
        ← singularCohomologyB.map_comp]
      rfl
  have hcomp := hZ.map_comp _ _ _ (DualData.isGluing_paste hP' _ _ hobj' hK hR₁ hR₂ hM₁ hM₂
    G₁ G₂ G hG₁ hG₂ hG (n₁ := n₁) (n₂ := n₂) hβ rfl)
  -- the maps of the pieces
  have e₁ : g₁ = map ⟨V₁, G₁, n₁⟩ :=
    hg₁.eq hZ ⟨E₁, hE₁, q, w, hR₁, hM₁, G₁, hq, hw, hin₁, hout₁, hG₁.1, rfl⟩
  have e₂ := transport_comp_map_symm hZ (V' := V₂) (d' := d₂) (V := U₂)
    (T := T₂.map E₂ hE₂) hR₂ (d := d₂.map E₂ hE₂) hM₂ G₂ hG₂.1 f hf hm h
    (Diffeomorph.refl (𝓡 2) S₂.surface.carrier ∞) (SurfaceIso.refl S₂).preserves
    (SurfaceIso.refl S₂).image_marks (Or.inr (keepsLagrangian_refl S₂)) E₂ hE₂ hw hq'
    hin₂ hout₂ (σ := Equiv.refl _) (fun t => ⟨rfl, rfl⟩) (fun a => rfl) (fun t => rfl)
    (n := n₂) (Or.inr rfl) hg₂
  replace e₂ := e₂.trans ((congrArg (map (⟨U₂, G₂, n₂⟩ : DecoratedCobordism S₁ S₂) ≫ ·)
    (congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _))).trans (Category.comp_id _))
  have hσ' : IsReindex (T.map Φ hΦ) hP'.paste σ.symm := fun t =>
    ⟨(hre (σ.symm t)).1.trans (ContinuousMap.ext fun y => congrArg Φ
      (DFunLike.congr_fun (hσ.symm t).1 y)), (hre (σ.symm t)).2.trans (hσ.symm t).2⟩
  have ho' : ∀ a : Fin T.card × Fin 4,
      (DualData.paste hP' (d₁.map E₁ hE₁) (d₂.map E₂ hE₂) hobj').obj (σ.symm a.1, a.2) =
        d.obj a := fun a => by
    refine Eq.trans ?_ ((ho (σ.symm a.1, a.2)).symm.trans
      (congrArg d.obj (Prod.ext (σ.apply_symm_apply a.1) rfl)))
    rfl
  have hc' : ∀ t, Arrow.mk
      ((DualData.paste hP' (d₁.map E₁ hE₁) (d₂.map E₂ hE₂) hobj').coupon (σ.symm t)) =
        Arrow.mk (d.coupon t) := by
    intro t
    obtain ⟨t, rfl⟩ := σ.surjective t
    rw [σ.symm_apply_apply, hc]
    induction t using Fin.addCases with
    | left t =>
      exact (DualData.coupon_paste_left hP' _ _ hobj' t).trans
        (DualData.coupon_paste_left hP d₁ d₂ hobj t).symm
    | right t =>
      exact (DualData.coupon_paste_right hP' _ _ hobj' t).trans
        (DualData.coupon_paste_right hP d₁ d₂ hobj t).symm
  have e := transport_comp_map_symm hZ (V := X) (V' := V) hR hM G hG.1 f₀ hf₀ hm₀ h₀ f₂ hf₂ hm₂
    h₂ Φ hΦ hq hq'
    (fun y => by
      rw [← hin, hΦ₁]
      exact (congrArg k₁ (hin₁ y)).trans (hXin _))
    (fun y => by
      rw [← hout, hΦ₂]
      exact (congrArg k₂ (hout₂ y)).trans (hXout _))
    hσ' ho' hc' hN hg
  rw [e, hcomp, e₁, e₂]

end DefectTQFT.SurgeryHQFT

end
