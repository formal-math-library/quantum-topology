/-
The sphere of a presentation inside that of an extended presentation.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Present
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Push
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandFilling
import Canon.Lemmas.Inertia.Gram

/-!
# The band drawing inside an extended one

A refinement of a presented closed filling has a presentation with a link of the same linking
matrix, and a diffeomorphism of the sphere takes the drawing with bands of the given presentation
into that of the new one.  Along it the two maps seen from the viewers are homotopic, and at the
boxes of the old coupons and arcs the homotopy runs back along that of the new presentation and
forth along that of the given one.

## Main definitions

* `ShortProofs.SurgeryHQFT.BandExtension`: such a presentation with the diffeomorphism and the
  homotopy.

## Main results

* `ShortProofs.SurgeryHQFT.nonempty_bandExtension`: it exists.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Classes

variable {W : Type} [TopologicalSpace W] {f g h : C(W, X)} (γ : ∀ z, Path x z)

/-- The class of a path of a composed homotopy. -/
theorem pathClass_evalAt_trans (H : f.Homotopy g) (K : g.Homotopy h) (y : W) :
    pathClass φ γ ((H.trans K).evalAt y) =
      pathClass φ γ (H.evalAt y) * pathClass φ γ (K.evalAt y) := by
  rw [← pathClass_trans]
  refine pathClass_eq_of_apply_eq φ γ _ _ fun t => ?_
  show (H.trans K) (t, y) = _
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- The class of a path of a reversed homotopy. -/
theorem pathClass_evalAt_symm (H : f.Homotopy g) (y : W) :
    pathClass φ γ (H.symm.evalAt y) = (pathClass φ γ (H.evalAt y))⁻¹ :=
  (pathClass_eq_of_apply_eq φ γ _ _ fun _ => rfl).trans (pathClass_symm φ γ (H.evalAt y))

end Classes

variable {P : Filling S φ}

/-- The boxes of a filling as boxes of a refinement. -/
@[reducible] def Refinement.boxInclusion (ρ : Refinement P) : BoxInclusion P ρ.graph where
  index := ρ.image.index
  index_injective := ρ.image.index_injective
  size_eq := ρ.image.size_eq
  perm_eq := ρ.image.perm_eq
  coupon_eq := ρ.image.coupon_eq
  arc_eq := ρ.image.arc_eq

/-- The graph of a filling lies in that of a refinement. -/
theorem Refinement.support_subset (ρ : Refinement P) : P.graph.support ⊆ ρ.graph.support := by
  rintro y (hy | hy) <;> obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, hz⟩, rfl⟩ := mem_iUnion.1 hy
  · obtain rfl : z = 0 := hz
    exact Or.inl (mem_iUnion.2 ⟨ρ.image.index c, (s, t, 0), ⟨hs, ht, rfl⟩,
      ρ.image.coupon_eq c _ ⟨hs, ht, by norm_num⟩⟩)
  · obtain rfl : z = 0 := hz
    obtain rfl : s = 1 / 2 := hs
    exact Or.inr (mem_iUnion.2 ⟨ρ.boxInclusion.arcIndex c, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩,
      ρ.image.arc_eq c _ ⟨by norm_num, ht, by norm_num⟩⟩)

/-- The graph of a filling lies in its boxes. -/
theorem support_subset_graphBoxes (P : Filling S φ) : P.graph.support ⊆ graphBoxes P := by
  rintro y (hy | hy) <;> obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, hz⟩, rfl⟩ := mem_iUnion.1 hy
  · obtain rfl : z = 0 := hz
    exact Or.inl (mem_iUnion.2 ⟨c, _, ⟨hs, ht, by norm_num⟩, rfl⟩)
  · obtain rfl : z = 0 := hz
    obtain rfl : s = 1 / 2 := hs
    exact Or.inr (mem_iUnion.2 ⟨c, _, ⟨by norm_num, ht, by norm_num⟩, rfl⟩)

variable (Q : SurgeryPresentation P) (ρ : Refinement P)

/-- The coupon of the new drawing with bands over a coupon of the given one. -/
def bandIndex (Qu : SurgeryPresentation ρ.toFilling) (e : Fin Q.components → Fin Qu.components) :
    Fin (bandGraph Q).coupons → Fin (bandGraph Qu).coupons :=
  Fin.addCases (fun c => Fin.castAdd Qu.components (ρ.image.index c))
    fun c => Fin.natAdd ρ.graph.coupons (e c)

/-- The arc or band of the new drawing over one of the given one. -/
def bandArcIndex (Qu : SurgeryPresentation ρ.toFilling) (e : Fin Q.components → Fin Qu.components) :
    P.graph.Arc ⊕ Fin Q.components → ρ.graph.Arc ⊕ Fin Qu.components :=
  Sum.map ρ.boxInclusion.arcIndex e

/-- **An extension of a drawing with bands**: a presentation of a refinement, a diffeomorphism
of the sphere that takes the drawing with bands into the new one, and a homotopy from the map of
the new drawing to that of the given one moved. -/
structure BandExtension where
  /-- The presentation of the refinement. -/
  pres : SurgeryPresentation ρ.toFilling
  /-- The components. -/
  component : Fin Q.components ≃ Fin pres.components
  linkSignature_eq : linkSignature pres = linkSignature Q
  /-- The diffeomorphism of the sphere. -/
  move : sphereBare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ sphereBare.W
  move_preserves :
    sphereBare.orientation.toOrientation.Preserves sphereBare.orientation.toOrientation move
  coupon_move : ∀ c, ∀ q ∈ box,
    (bandGraph pres).coupon (bandIndex Q ρ pres component c) q = move ((bandGraph Q).coupon c q)
  arc_move : ∀ b, ∀ q ∈ box,
    (bandGraph pres).arc (bandArc pres (bandArcIndex Q ρ pres component b)) q =
    move ((bandGraph Q).arc (bandArc Q b) q)
  /-- The map of the given drawing moved. -/
  movedMap : C(↥(bandGraph pres).supportᶜ, X)
  movedMap_move : ∀ y h h', movedMap ⟨move y, h'⟩ = bandMap Q ⟨y, h⟩
  /-- The homotopy to it. -/
  homotopy : (bandMap pres).Homotopy movedMap
  homotopy_coupon : ∀ (γ : ∀ z, Path x z) (c : Fin P.graph.coupons),
    pathClass φ γ (homotopy.evalAt
        ((bandGraph pres).couponBase (Fin.castAdd pres.components (ρ.image.index c)))) =
      (pathClass φ γ (pres.homotopy.evalAt (ρ.graph.couponBase (ρ.image.index c))))⁻¹ *
        pathClass φ γ (Q.homotopy.evalAt (P.graph.couponBase c))
  homotopy_arc : ∀ (γ : ∀ z, Path x z) (a : P.graph.Arc),
    pathClass φ γ (homotopy.evalAt
        ((bandGraph pres).arcBase (bandArc pres (.inl (ρ.boxInclusion.arcIndex a))))) =
      (pathClass φ γ (pres.homotopy.evalAt (ρ.graph.arcBase (ρ.boxInclusion.arcIndex a))))⁻¹ *
        pathClass φ γ (Q.homotopy.evalAt (P.graph.arcBase a))

/-- **A presented closed filling extends to its refinements**, the drawings with bands too. -/
theorem nonempty_bandExtension [PathConnectedSpace X] (h : IsEmpty P.surface.M)
    (hpos : 0 < ρ.graph.coupons + Q.components) : Nonempty (BandExtension Q ρ) := by
  obtain ⟨L⟩ := nonempty_pushedLift Q h ρ.boxInclusion
  obtain ⟨Qu, e, Ξ, Φ, hΞo, hΞc, hΞa, hΞbc, hΞba, hΦs, hΦ0, -, hΦR, hΦc, hΦa, -, hσ, hmat⟩ :=
    exists_presentation_bands (L.bands h ρ.map ρ.map_basepoint ρ.colouring) hpos
  obtain ⟨ψ, hψs, -, -, hψ0, hψ1, K₀, -, hK₀, hψK⟩ := L.isPush
  have hψfix : ∀ u, ∀ y ∈ graphBoxes P, ψ u y = y := fun u y hy =>
    hψK u y fun hK => hK₀ hK hy
  -- the diffeomorphism
  let F := Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  let j : sphereBare.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ sphereBare.W := (F.symm.trans Ξ).trans F
  have hj : ∀ y, j y = sphereSurgery (Ξ (sphereBack y)) := fun _ => rfl
  have hjs : ∀ {p p' : EuclideanSpace ℝ (Fin 3)}, Ξ (Knot.stereoInv p) = Knot.stereoInv p' →
      j (spaceSphere p) = spaceSphere p' := fun {p p'} e => by
    refine (hj (spaceSphere p)).trans ?_
    rw [sphereBack_spaceSphere, e]
    rfl
  have hjo : sphereBare.orientation.toOrientation.Preserves
      sphereBare.orientation.toOrientation j := by
    rw [show sphereBare.orientation.toOrientation = SphereCobordism.orientation from
      SphereCobordism.toOrientation_ofOrientation _]
    have hF : (Manifold.sphereOrientation 3).Preserves SphereCobordism.orientation F :=
      Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3)
    have hF' : SphereCobordism.orientation.Preserves (Manifold.sphereOrientation 3) F.symm :=
      hF.diffeomorph_symm
    intro y
    exact (hF _).comp ((hΞo _).comp (hF' y) (Ξ.mdifferentiable (by simp) _)
      (F.symm.mdifferentiable (by simp) _)) (F.mdifferentiable (by simp) _)
      ((Ξ.contMDiff.comp F.symm.contMDiff).mdifferentiableAt (by simp))
  have hcoupon : ∀ c, ∀ q ∈ box,
      (bandGraph Qu).coupon (bandIndex Q ρ Qu e c) q = j ((bandGraph Q).coupon c q) := by
    refine Fin.addCases (fun c q hq => ?_) fun c q hq => ?_
    · unfold bandIndex
      rw [Fin.addCases_left, bandGraph_coupon_old, bandGraph_coupon_old]
      refine (hjs ?_).symm
      rw [← L.spaceLift_coupon c hq]
      exact hΞc (ρ.image.index c) q hq
    · unfold bandIndex
      rw [Fin.addCases_right, bandGraph_coupon_band, bandGraph_coupon_band]
      exact (hjs (hΞbc c q hq)).symm
  have harc : ∀ b, ∀ q ∈ box,
      (bandGraph Qu).arc (bandArc Qu (bandArcIndex Q ρ Qu e b)) q =
        j ((bandGraph Q).arc (bandArc Q b) q) := by
    rintro (a | c) q hq <;> rw [bandGraph_arc, bandGraph_arc]
    · refine (hjs ?_).symm
      show Ξ (Knot.stereoInv (drawnArc Q.word (Q.slot a) (Q.turns a) q)) = _
      rw [← L.spaceLift_arc a hq]
      exact hΞa (ρ.boxInclusion.arcIndex a) q hq
    · exact (hjs (hΞba c q hq)).symm
  -- back into the given drawing
  have hsub : ∀ y ∈ (bandGraph Qu).supportᶜ, j.symm y ∈ (bandGraph Q).supportᶜ := fun y hy hs => by
    refine hy ?_
    rw [← j.apply_symm_apply y]
    rcases hs with hs | hs <;> obtain ⟨c, ⟨s, t, z⟩, ⟨hs', ht, hz⟩, e'⟩ := mem_iUnion.1 hs
    · obtain rfl : z = 0 := hz
      refine Or.inl (mem_iUnion.2 ⟨bandIndex Q ρ Qu e c, (s, t, 0), ⟨hs', ht, rfl⟩, ?_⟩)
      rw [hcoupon c _ ⟨hs', ht, by norm_num⟩, e']
    · obtain rfl : z = 0 := hz
      obtain rfl : s = 1 / 2 := hs'
      obtain ⟨b, rfl⟩ := exists_bandArc Q c
      refine Or.inr (mem_iUnion.2 ⟨bandArc Qu (bandArcIndex Q ρ Qu e b), (1 / 2, t, 0),
        ⟨rfl, ht, rfl⟩, ?_⟩)
      rw [harc b _ ⟨by norm_num, ht, by norm_num⟩, e']
  let jinv : C(↥(bandGraph Qu).supportᶜ, ↥(bandGraph Q).supportᶜ) :=
    ⟨fun y => ⟨j.symm y.1, hsub y y.2⟩,
      (j.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the isotopy keeps off the link and the graph of the refinement
  have hmem : ∀ (u : ℝ) (y : ↥(bandGraph Qu).supportᶜ),
      Φ u (sphereBack y.1) ∈ Qu.link.toSphere.complement ∧
        Qu.surgery (Φ u (sphereBack y.1)) ∈ ρ.graph.supportᶜ := fun u y => by
    obtain ⟨hc, -⟩ := sphereBack_mem Qu y.2
    have hc' : Φ u (sphereBack y.1) ∈ Qu.link.toSphere.complement := by
      rw [Knot.Link.mem_complement] at hc ⊢
      intro i s e'
      obtain ⟨z, ⟨s', rfl⟩, hz⟩ := (hΦR u i).ge (mem_range_self s)
      exact hc i s' ((Φ u).injective (hz.trans e'))
    refine ⟨hc', fun hs => y.2 ?_⟩
    have key : ∀ p, (∀ i s, Qu.link i s ≠ p) → (Φ u (Knot.stereoInv p) = Knot.stereoInv p) →
        Qu.surgery (Φ u (sphereBack y.1)) = Qu.surgery (Knot.stereoInv p) →
        y.1 = spaceSphere p := fun p hp hfix e' => by
      rw [← sphereSurgery_sphereBack y.1,
        (Φ u).injective ((Qu.isSurgeryMap.injOn hc' (stereoInv_mem_complement Qu hp) e').trans
          hfix.symm)]
      rfl
    rcases hs with hs | hs <;> obtain ⟨c, ⟨s, t, z⟩, ⟨hs', ht, hz⟩, e'⟩ := mem_iUnion.1 hs
    · obtain rfl : z = 0 := hz
      have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs', ht, by norm_num⟩
      refine Or.inl (mem_iUnion.2 ⟨Fin.castAdd _ c, (s, t, 0), ⟨hs', ht, rfl⟩, ?_⟩)
      rw [bandGraph_coupon_old]
      refine (key _ (drawnCoupon_ne_link Qu c hq) ?_
        (e'.symm.trans (Qu.coupon_eq c _ hq))).symm
      exact ((congrArg (Φ u) (hΞc c _ hq)).symm.trans (hΦc u c _ hq)).trans (hΞc c _ hq)
    · obtain rfl : z = 0 := hz
      obtain rfl : s = 1 / 2 := hs'
      have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      refine Or.inr (mem_iUnion.2 ⟨bandArc Qu (.inl c), (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, ?_⟩)
      rw [bandGraph_arc]
      refine (key _ (drawnArc_ne_link Qu c hq) ?_ (e'.symm.trans (Qu.arc_eq c _ hq))).symm
      exact ((congrArg (Φ u) (hΞa c _ hq)).symm.trans (hΦa u c _ hq)).trans (hΞa c _ hq)
  have hback : Continuous fun y : ↥(bandGraph Qu).supportᶜ => sphereBack y.1 :=
    sphereBack.continuous.comp continuous_subtype_val
  have hmove : Continuous fun v : I × ↥(bandGraph Qu).supportᶜ =>
      Qu.surgery (Φ v.1 (sphereBack v.2.1)) :=
    Qu.isSurgeryMap.continuousOn.comp_continuous
      (hΦs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hback.comp continuous_snd)))
      fun v => (hmem v.1 v.2).1
  let p₁ : C(↥(bandGraph Qu).supportᶜ, ↥ρ.graph.supportᶜ) :=
    ⟨fun y => ⟨Qu.surgery (Φ (1 : I) (sphereBack y.1)), (hmem _ y).2⟩,
      (hmove.comp (Continuous.prodMk_right (1 : I))).subtype_mk _⟩
  let H₁ : (bandMap Qu).Homotopy (Qu.viewed.comp p₁) :=
    { toFun := fun v => Qu.viewed ⟨Qu.surgery (Φ v.1 (sphereBack v.2.1)), (hmem v.1 v.2).2⟩
      continuous_toFun := Qu.viewed.continuous.comp (hmove.subtype_mk _)
      map_zero_left := fun y => congrArg Qu.viewed (Subtype.ext (by
        show Qu.surgery (Φ ((0 : I) : ℝ) (sphereBack y.1)) = Qu.surgery (sphereBack y.1)
        rw [Icc.coe_zero, hΦ0]))
      map_one_left := fun _ => rfl }
  let p₁' : C(↥(bandGraph Qu).supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun y => ⟨(p₁ y).1, fun hs => (p₁ y).2 (ρ.support_subset hs)⟩,
      (continuous_subtype_val.comp p₁.continuous).subtype_mk _⟩
  have hp : ρ.map.comp p₁ = P.map.comp p₁' := ContinuousMap.ext fun y =>
    ρ.image.map_eq (p₁ y).1 (p₁' y).2 (p₁ y).2
  let H₂ : (Qu.viewed.comp p₁).Homotopy (P.map.comp p₁') :=
    (Qu.homotopy.symm.comp (.refl p₁)).cast rfl hp
  have hpushmem : ∀ (u : ℝ) (y : ↥(bandGraph Qu).supportᶜ),
      ψ u (p₁ y).1 ∈ P.graph.supportᶜ := fun u y hs =>
    (p₁' y).2 ((ψ u).injective (hψfix u _ (support_subset_graphBoxes P hs)).symm ▸ hs)
  let p₂ : C(↥(bandGraph Qu).supportᶜ, ↥P.graph.supportᶜ) :=
    (bandPlace Q).comp jinv
  let H₃ : p₁'.Homotopy p₂ :=
    { toFun := fun v => ⟨ψ v.1 (p₁ v.2).1, hpushmem v.1 v.2⟩
      continuous_toFun := (hψs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (p₁.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by
        show ψ ((0 : I) : ℝ) _ = _
        rw [Icc.coe_zero, hψ0]
        rfl)
      map_one_left := fun y => Subtype.ext (by
        show ψ ((1 : I) : ℝ) (Qu.surgery (Φ ((1 : I) : ℝ) (sphereBack y.1))) =
          Q.surgery (sphereBack (j.symm y.1))
        have hb : sphereBack y.1 = Ξ (sphereBack (j.symm y.1)) := by
          show F.symm y.1 = Ξ (F.symm (F (Ξ.symm (F.symm y.1))))
          rw [F.symm_apply_apply, Ξ.apply_symm_apply]
        rw [Icc.coe_one, hψ1, hb, hσ]
        exact L.push.apply_symm_apply _) }
  let H₄ : (P.map.comp p₁').Homotopy ((bandMap Q).comp jinv) :=
    (((ContinuousMap.Homotopy.refl P.map).comp H₃).trans
      (Q.homotopy.comp (ContinuousMap.Homotopy.refl p₂))).cast rfl rfl
  have hstand : ∀ (γ : ∀ z, Path x z) (y : ↥(bandGraph Qu).supportᶜ) (q : EuclideanSpace ℝ (Fin 3))
      (wu : ↥ρ.graph.supportᶜ) (w : ↥P.graph.supportᶜ),
      y.1 = spaceSphere q → (∀ u, Φ u (Knot.stereoInv q) = Knot.stereoInv q) →
      Qu.surgery (Knot.stereoInv q) = wu.1 → wu.1 = w.1 → w.1 ∈ graphBoxes P →
      pathClass φ γ ((H₁.trans (H₂.trans H₄)).evalAt y) =
        (pathClass φ γ (Qu.homotopy.evalAt wu))⁻¹ * pathClass φ γ (Q.homotopy.evalAt w) := by
    intro γ y q wu w hy hfix hwu hw hwbox
    have hb : sphereBack y.1 = Knot.stereoInv q := by rw [hy, sphereBack_spaceSphere]
    have h₁ : p₁ y = wu := Subtype.ext (by
      show Qu.surgery (Φ ((1 : I) : ℝ) (sphereBack y.1)) = _
      rw [hb, hfix, hwu])
    have h₃ : ∀ u : I, H₃ (u, y) = w := fun u => Subtype.ext (by
      show ψ (u : ℝ) (p₁ y).1 = _
      rw [h₁, hw, hψfix _ _ hwbox])
    have h₂ : p₂ y = w := by rw [← H₃.apply_one y, h₃]
    rw [pathClass_evalAt_trans, pathClass_evalAt_trans,
      pathClass_eq_one_of_const φ γ (H₁.evalAt y) fun u => congrArg Qu.viewed (Subtype.ext (by
        show Qu.surgery (Φ (u : ℝ) (sphereBack y.1)) = Qu.surgery (sphereBack y.1)
        rw [hb, hfix])), one_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← h₁, ← pathClass_evalAt_symm]
      exact pathClass_eq_of_apply_eq φ γ _ _ fun _ => rfl
    · rw [← h₂]
      refine (pathClass_eq_of_apply_eq φ γ _
        ((((ContinuousMap.Homotopy.refl P.map).comp H₃).trans
          (Q.homotopy.comp (ContinuousMap.Homotopy.refl p₂))).evalAt y) fun _ => rfl).trans ?_
      rw [pathClass_evalAt_trans, pathClass_eq_one_of_const φ γ
        (((ContinuousMap.Homotopy.refl P.map).comp H₃).evalAt y) fun u => by
          show P.map (H₃ (u, y)) = P.map (p₁' y)
          rw [h₃, ← H₃.apply_zero y, h₃], one_mul]
      exact pathClass_eq_of_apply_eq φ γ _ _ fun _ => rfl
  have hsig : linkSignature Qu = linkSignature Q := by
    have hm : ∀ a b, ReshetikhinTuraev.linkingMatrix Qu.word
        (ReshetikhinTuraev.Component.mk Qu.word (Qu.componentSlot (e a)))
        (ReshetikhinTuraev.Component.mk Qu.word (Qu.componentSlot (e b))) =
        ReshetikhinTuraev.linkingMatrix Q.word
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot a))
          (ReshetikhinTuraev.Component.mk Q.word (Q.componentSlot b)) := fun a b => by
      rw [hmat]
      split_ifs with hab
      · subst hab
        exact Q.framing_eq a
      · exact linkingNumber_of_drawn (L := Q.link) Q.componentSlot_unique Q.link_eq hab
    unfold linkSignature
    rw [← Matrix.signature_submatrix_equiv e]
    congr 1
    ext a b
    exact congrArg (Int.cast : ℤ → ℝ) (hm a b)
  refine ⟨{
    pres := Qu
    component := e
    linkSignature_eq := hsig
    move := j
    move_preserves := hjo
    coupon_move := hcoupon
    arc_move := harc
    movedMap := (bandMap Q).comp jinv
    movedMap_move := fun y h h' => congrArg (bandMap Q) (Subtype.ext (j.symm_apply_apply y))
    homotopy := H₁.trans (H₂.trans H₄)
    homotopy_coupon := fun γ c => ?_
    homotopy_arc := fun γ a => ?_ }⟩
  · have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box :=
      ⟨by norm_num, by norm_num, by norm_num⟩
    refine hstand γ _ _ _ _ (bandGraph_coupon_old Qu _ _)
      (fun u => ((congrArg (Φ u) (hΞc _ _ hq)).symm.trans (hΦc u _ _ hq)).trans (hΞc _ _ hq))
      (Qu.coupon_eq _ _ hq).symm (ρ.image.coupon_eq c _ hq)
      (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  · have hq : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
    refine hstand γ _ _ _ _ (bandGraph_arc Qu _ _)
      (fun u => ((congrArg (Φ u) (hΞa _ _ hq)).symm.trans (hΦa u _ _ hq)).trans (hΞa _ _ hq))
      (Qu.arc_eq _ _ hq).symm (ρ.image.arc_eq a _ hq)
      (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hq⟩))

end ShortProofs.SurgeryHQFT

end
