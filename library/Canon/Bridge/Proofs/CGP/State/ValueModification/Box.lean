/-
A reading in which the box of a modification holds one straight strand.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.BigonLegs
import Canon.Bridge.Proofs.CGP.State.ValueModification.Reband
import Canon.Bridge.Proofs.CGP.State.ValueModification.Straighten
import Canon.Bridge.Proofs.CGP.State.ValueReading
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox
import Canon.Skein.Module.RibbonCoefficients

/-!
# The box of a projective edge

A compatible triple whose graph is one vertical ribbon of a projective colour in a coordinate
cube is diffeomorphic, by a diffeomorphism that is the identity off the cube, to one that has a
reading with a box of a modification over the cube.

## Main results

* `CGP.exists_boxReading`: the diffeomorphism, the readings and the box.
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart chartOfDrawing frame3)
open RibbonGraphB (det3 unitSquare)

noncomputable section

namespace CGP

namespace ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- The chart of a drawing followed by a diffeomorphism pushes vectors forward by both. -/
theorem push_mapDiffeomorph (P : RibbonGraphB.InManifold.Drawing C o) (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hH : o.Preserves o H) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) (v : ℝ × ℝ × ℝ) :
    (chartOfDrawing (P.mapDiffeomorph H hH)).push p v =
      (mfderiv (𝓡 3) (𝓡 3) H (P.chart p) ((chartOfDrawing P).push p v) : E3) :=
  DFunLike.congr_fun (mfderiv_comp (I'' := 𝓡 3) p (H.mdifferentiable (by simp) _)
    ((chartOfDrawing P).mdifferentiableAt_chart hp)) v

variable {P : RibbonGraphB.InManifold.Drawing C o} {ψ : SpaceChart o} {P₀ : C}

/-- **A drawing with one vertical ribbon in the cube meets the box straight** after the axis is
moved onto the straight strand, in no coupon, at every height and in the colour of the ribbon. -/
theorem exists_meetsStraight (hcube : cube ⊆ ψ.nhd) {ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ p, map ε p ∈ ψ.nhd)
    (hpart : RibbonGraphB.ManifoldFigure.part P.graph.figure (ψ.chart '' cube) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P₀, true))).figure) :
    ∃ (H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hH : o.Preserves o H),
      (∀ x, x ∉ ψ.chart '' cube → H x = x) ∧
      MeetsStraight (P.mapDiffeomorph H hH) (boxChart ψ hε hmem) ∧
      (∀ c, ∀ q ∈ unitSquare, (P.mapDiffeomorph H hH).chart (P.diagram.plaque c q) ∉
        spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox) ∧
      (∀ z ∈ Icc (0 : ℝ) 2, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
        (P.mapDiffeomorph H hH).chart (P.diagram.strand ρ s) =
          spaceMap (boxChart ψ hε hmem) !₂[1, 0, z]) ∧
      ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (P.mapDiffeomorph H hH).chart (P.diagram.strand ρ s) ∈
        spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox →
          P.diagram.colouring.ribbon ρ = P₀ := by
  obtain ⟨H, hH, hid, hstr⟩ := exists_straightening ψ hε hmem
  rw [figure_id_of_true] at hpart
  set Φ := boxChart ψ hε hmem
  set P₁ := P.mapDiffeomorph H hH
  have hB : spaceMap Φ '' Canon.ColouredTriple.modificationBox = ψ.chart '' cube :=
    image_boxMap ψ hε hmem
  have hback : ∀ x, H x ∈ ψ.chart '' cube → x ∈ ψ.chart '' cube := fun x hx => by
    by_contra h
    exact h (hid x h ▸ hx)
  have hnhd : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, P.diagram.strand ρ s ∈ P.nhd := fun ρ s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ hs⟩))
  have hone : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, P.chart (P.diagram.strand ρ s) ∈ ψ.chart '' cube →
      P.diagram.colouring.ribbon ρ = P₀ ∧ ∃ t ∈ Icc (0 : ℝ) 1,
        P.chart (P.diagram.strand ρ s) = ψ.chart (1 / 2, 1 / 2, t) ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          ((chartOfDrawing P).push (P.diagram.strand ρ s) (P.diagram.dirVel ρ s) : E3) =
            ψ.push (1 / 2, 1 / 2, t) (a • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ∧
          ((chartOfDrawing P).push (P.diagram.strand ρ s) (P.diagram.framing ρ s) : E3) =
            ψ.push (1 / 2, 1 / 2, t)
              (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
    intro ρ s hs hx
    obtain ⟨z, ⟨t, ht, a, ha, b, hb, c, rfl⟩, he⟩ := (congrArg Prod.fst hpart).subset
      ⟨P.mem_strands_graph_iff.2 ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hx⟩
    have hq0 : ((1 / 2, 1 / 2 + 0 * bigonWidth t, t) : ℝ × ℝ × ℝ) = (1 / 2, 1 / 2, t) := by simp
    refine ⟨(congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
      z.2.2.2) he).symm, t, ht, ?_, a, ha, b, hb, c, ?_, ?_⟩
    · simpa using (congrArg Sigma.fst he).symm
    · have h := congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (z.2.1 : E3)) he.symm
      simp only [one_mul, zero_mul] at h
      exact h.trans (congrArg (fun q => (ψ.push q (a • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) : E3)) hq0)
    · have h := congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (z.2.2.1 : E3)) he.symm
      simp only [one_smul, zero_smul, zero_mul, add_zero] at h
      exact h.trans (congrArg (fun q => (ψ.push q
        (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) : E3)) hq0)
  refine ⟨H, hH, hid, fun ρ s hs hx => ?_, fun c q hq hx => ?_, fun z hz => ?_,
    fun ρ s hs hx => (hone ρ s hs (hback _ (hB ▸ hx))).1⟩
  · set p := P.diagram.strand ρ s
    have hp : p ∈ P.nhd := hnhd ρ s hs
    obtain ⟨-, t, ht, hpt, a, ha, b, hb, c, hv, hn⟩ := hone ρ s hs (hback _ (hB ▸ hx))
    obtain ⟨h1, h2, B, hBpos, h3⟩ := hstr t ht
    set q : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t) with hq
    have hqm : q ∈ ψ.nhd :=
      hcube (cube_eq ▸ ⟨⟨by norm_num [q], by norm_num [q]⟩, ⟨by norm_num [q], by norm_num [q]⟩, ht⟩)
    have hz : P₁.chart p = spaceMap Φ !₂[1, 0, 2 * t] := by
      show H (P.chart p) = _
      rw [hpt, h1]
    have hΦ : Φ.nhd = univ := rfl
    have hc3 : coords.symm !₂[1, 0, 2 * t] = (1, 0, 2 * t) := by simp [coords_symm_apply]
    have hdH : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) H (P.chart p) v : E3) =
        mfderiv (𝓡 3) (𝓡 3) H (ψ.chart q) v := fun v =>
      congrArg (fun x => (mfderiv (𝓡 3) (𝓡 3) H x v : E3)) hpt
    refine ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hz, ⟨a * 2, by positivity, ?_⟩, ?_⟩
    · refine (push_mapDiffeomorph P H hH hp _).trans ((hdH _).trans ?_)
      refine (congrArg (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart q)) (hv.trans (map_smul _ a _))).trans ?_
      refine (map_smul (mfderiv (𝓡 3) (𝓡 3) H (ψ.chart q)) a _).trans ?_
      refine (congrArg (a • ·) h2).trans ?_
      refine (smul_smul a (2 : ℝ) (_ : E3)).trans (congrArg ((a * 2) • ·) ?_)
      rw [mfderiv_spaceMap hΦ]
      simp [coords_symm_apply]
    · have hu : ((chartOfDrawing P).push p (flatVector P₁ Φ p) : E3) = ψ.push q (0, -B, 0) := by
        have h := push_flatVector (P := P₁) hΦ (p := p) hp hz
        replace h := ((hdH _).symm.trans (push_mapDiffeomorph P H hH hp _).symm).trans h
        refine ((H.isLocalDiffeomorph (ψ.chart q)).bijective_mfderiv (by simp)).1
          (h.trans (Eq.trans ?_ h3.symm))
        rw [mfderiv_spaceMap hΦ, hc3]
        simp [coords_symm_apply, Canon.planeFraming]
        rfl
      have hf : Canon.IsPositiveFrame (o.toFun (ψ.chart q)) (frame3 (x := ψ.chart q)
          ((chartOfDrawing P).push p (P.diagram.dirVel ρ s))
          ((chartOfDrawing P).push p (flatVector P₁ Φ p))
          ((chartOfDrawing P).push p (P.diagram.framing ρ s))) := by
        rw [hv, hu, hn]
        refine (ψ.isPositiveFrame_push_iff hqm _ _ _).2 ?_
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
        ring_nf
        positivity
      rw [← hpt] at hf
      exact ((chartOfDrawing P).isPositiveFrame_push_iff hp _ _ _).1 hf
  · have hm : (⟨(P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c)),
        Arrow.mk (P.diagram.colouring.coupon c)⟩ : (unitSquare → M) × Arrow C) ∈
        P.graph.coupons :=
      ⟨_, ⟨c, rfl⟩, rfl, RibbonGraphB.IsSameCoupon.refl _⟩
    obtain ⟨w₀, hw₀, -⟩ := (congrArg Prod.snd hpart).subset
      ⟨hm, ⟨_, ⟨⟨q, hq⟩, rfl⟩, hback _ (hB ▸ hx)⟩⟩
    exact hw₀
  · have ht : z / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨ρ, s, hs, a, -, b, -, c, he⟩ := P.mem_strands_graph_iff.1
      ((congrArg Prod.fst hpart).superset
        ⟨_, ⟨z / 2, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1
    refine ⟨ρ, s, hs, ?_⟩
    obtain ⟨h1, -⟩ := hstr (z / 2) ht
    show H (P.chart (P.diagram.strand ρ s)) = _
    have hx : ψ.chart (1 / 2, 1 / 2, z / 2) = P.chart (P.diagram.strand ρ s) := by
      simpa using congrArg Sigma.fst he
    rw [← hx, h1]
    ring_nf

end ModelBox

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X₀ : Canon.ClosedOrientedManifold 3}
  {T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X₀.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {ψ : SpaceChart (Manifold.Orientation.ofOther X₀.orientation)} {P₀ : WeightModuleB r}

/-- The triple of a drawing is diffeomorphic to the triple of the drawing followed by a
diffeomorphism of triples. -/
theorem isDiffeomorphic_mapDiffeomorph
    (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation))
    (H : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier)
    (hH : (Manifold.Orientation.ofOther X₀.orientation).Preserves
      (Manifold.Orientation.ofOther X₀.orientation) H) (R : P.diagram.Realisation)
    {w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w₁ : singularCohomologyB ℤ ↥((P.mapDiffeomorph H hH).graph.support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (htriple : IsTripleDiffeomorphism H P.graph w (P.mapDiffeomorph H hH).graph w₁)
    {θ₀ : Canon.singularHomology 1 ↥(R.embedded (weightLabelling P.diagram.colouring)
        P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ →+
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {θ : Canon.singularHomology 1 ↥(R.embedded (weightLabelling P.diagram.colouring)
        (P.mapDiffeomorph H hH).isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ₀ : ∀ (γ : C(Circle, ↥(R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
        P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ))
      (γ' : C(Circle, ↥(P.graph.support)ᶜ)), (∀ z, (γ' z : X₀.carrier) = γ z) →
        θ₀ (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w)
    (hθ : ∀ (γ : C(Circle, ↥(R.embedded (weightLabelling P.diagram.colouring)
        (P.mapDiffeomorph H hH).isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1.imageᶜ))
      (γ' : C(Circle, ↥((P.mapDiffeomorph H hH).graph.support)ᶜ)),
      (∀ z, (γ' z : X₀.carrier) = γ z) →
        θ (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w₁) :
    Canon.ColouredTriple.IsDiffeomorphic
      ⟨X₀, _, (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
        P.support_subset_nhd P.diagram.not_isFree_empty).2, θ₀⟩
      ⟨X₀, _, (R.embedded (weightLabelling P.diagram.colouring)
        (P.mapDiffeomorph H hH).isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).2, θ⟩ := by
  let P₁ := P.mapDiffeomorph H hH
  let G₁ := R.embedded (weightLabelling P.diagram.colouring) P₁.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty
  let G₀ := R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty
  have hi₁ : G₁.1.image = P₁.graph.support :=
    (R.image_embedded _ _ _ _).trans P₁.support_graph.symm
  have hi₀ : G₀.1.image = P.graph.support :=
    (R.image_embedded _ _ _ _).trans P.support_graph.symm
  obtain ⟨hs', -⟩ := htriple.2.2
  have hband : ∀ ρ t, P.diagram.strand ρ (RibbonGraphB.dirParam (P.diagram.graph.dir ρ) t) ∈
      P.nhd → tangentMap (𝓡 3) (𝓡 3) H (R.band (𝓡 3) P.chart ρ t) =
        R.band (𝓡 3) P₁.chart ρ t := fun ρ t hp =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (ModelBox.push_mapDiffeomorph P H hH hp _).symm)
  have hG : Canon.EmbeddedRibbonGraph.IsCarriedBy H G₀.1 G₁.1 := by
    refine .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun i t => hband _ t ?_) (fun i t ht => hband _ t ?_)
      fun c p hp => ?_
    · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
        (Or.inl (RibbonGraphB.Diagram.Realisation.loopIndex P.diagram i).2))
    · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
        (Or.inr (RibbonGraphB.dirParam_mem_Icc ht)))
    · have hp' : p ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
      refine (congrArg H (R.coupon_eq P.isEmbeddingOn P.support_subset_nhd c hp')).trans ?_
      exact (R.coupon_eq P₁.isEmbeddingOn P.support_subset_nhd c hp').symm
  have hHm : ∀ p : ↥G₀.1.imageᶜ, H p ∈ G₁.1.imageᶜ := fun p hp =>
    hs' (fun h => p.2 (hi₀.superset h)) (hi₁.subset hp)
  let f : C(↥G₀.1.imageᶜ, ↥G₁.1.imageᶜ) :=
    ⟨fun p => ⟨H p, hHm p⟩, (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomp : θ.comp (Canon.singularHomologyMap 1 f) = θ₀ := by
    refine Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [Canon.closedCurveClass_eq_loopHomologyClass]
    let γ' : C(Circle, ↥(P.graph.support)ᶜ) :=
      ⟨fun z => ⟨γ z, fun h => (γ z).2 (hi₀.superset h)⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    let γ₁ : C(Circle, ↥(P₁.graph.support)ᶜ) :=
      ⟨fun z => ⟨H (γ z), hs' (γ' z).2⟩,
        ((H.continuous.comp continuous_subtype_val).comp γ.continuous).subtype_mk _⟩
    show θ (Canon.singularHomologyMap 1 f (Canon.loopHomologyClass γ)) = _
    rw [Canon.singularHomologyMap_loopHomologyClass, hθ₀ γ γ' fun _ => rfl,
      hθ _ γ₁ fun _ => rfl]
    exact htriple.evalLoop_eq γ' γ₁ fun _ => rfl
  refine ⟨H, ?_, hG, f, fun _ => rfl, DFunLike.congr_fun hcomp⟩
  simpa [Manifold.Orientation.toOther_ofOther] using
    ((Manifold.Orientation.ofOther X₀.orientation).preserves_toOther_iff _ H).2 hH

open ModelBox in
/-- **The box over a projective edge.**  A compatible triple with one vertical ribbon of a
projective colour in a coordinate cube is moved, by a diffeomorphism `H` that is the identity off
the cube, to a triple with a reading that has a box of a modification over the cube and is
diffeomorphic to a reading of the triple. -/
theorem exists_boxReading (hT : ∃ P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation), P.graph = T)
    (hc : IsCompatible r T w) (hcube : cube ⊆ ψ.nhd) (hP₀ : Projective P₀)
    (hpart : RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P₀, true))).figure) :
    ∃ (H : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier)
      (hH : (Manifold.Orientation.ofOther X₀.orientation).Preserves
        (Manifold.Orientation.ofOther X₀.orientation) H)
      (ε : ℝ) (hε : 0 < ε) (hmem : ∀ p, map ε p ∈ ψ.nhd)
      (P₁ : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
        (Manifold.Orientation.ofOther X₀.orientation)) (R₁ : P₁.diagram.Realisation)
      (θ : Canon.singularHomology 1 ↥(R₁.embedded (weightLabelling P₁.diagram.colouring)
          P₁.isEmbeddingOn P₁.support_subset_nhd P₁.diagram.not_isFree_empty).1.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (∀ x, x ∉ ψ.chart '' cube → H x = x) ∧ P₁.graph = T.mapDiffeomorph H hH ∧
      Canon.ColouredTriple.IsCompatible ⟨X₀, _, (R₁.embedded
        (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn P₁.support_subset_nhd
          P₁.diagram.not_isFree_empty).2, θ⟩ ∧
      Canon.ColouredTriple.IsModificationBox ⟨X₀, _, (R₁.embedded
        (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn P₁.support_subset_nhd
          P₁.diagram.not_isFree_empty).2, θ⟩ (Bridge.toOtherObj P₀)
        (spaceMap (boxChart ψ hε hmem)) ∧
      (∀ (γ : C(Circle, ↥(R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn
          P₁.support_subset_nhd P₁.diagram.not_isFree_empty).1.imageᶜ))
        (γ' : C(Circle, ↥(T.support)ᶜ)), (∀ z, H (γ' z) = (γ z : X₀.carrier)) →
          θ (Canon.loopHomologyClass γ) =
            singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
              (FundamentalGroup.circleLoop γ') w) ∧
      ∃ (G₀ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
          (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier)
        (hG₀ : G₀.numEnds = 0)
        (θ₀ : Canon.singularHomology 1 ↥G₀.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        IsTripleReading ⟨X₀, G₀, hG₀, θ₀⟩ T w ∧
          Canon.ColouredTriple.IsCompatible ⟨X₀, G₀, hG₀, θ₀⟩ ∧
          Canon.ColouredTriple.IsDiffeomorphic ⟨X₀, G₀, hG₀, θ₀⟩ ⟨X₀, _, (R₁.embedded
            (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn P₁.support_subset_nhd
              P₁.diagram.not_isFree_empty).2, θ⟩ := by
  obtain ⟨P, rfl⟩ := hT
  obtain ⟨ε, hε, hmem⟩ := exists_map_mem ψ.isOpen_nhd hcube
  obtain ⟨H, hH, hid, hmeet, hcoupon, hcover, hcol⟩ := exists_meetsStraight hcube hε hmem hpart
  set Φ := boxChart ψ hε hmem
  have hΦ : Φ.nhd = univ := rfl
  obtain ⟨R⟩ := P.diagram.exists_realisation
  let P₁ := P.mapDiffeomorph H hH
  obtain ⟨R₁, hR₁⟩ := exists_isFlatIn (P := P₁) hΦ R hmeet hcoupon
  have hgr : P₁.graph = P.graph.mapDiffeomorph H hH := P.mapDiffeomorph_graph H hH
  have hsupp : P₁.graph.support = H '' P.graph.support := by
    rw [hgr, RibbonGraphB.InManifold.mapDiffeomorph_support]
  have hs : MapsTo H.symm (P₁.graph.support)ᶜ (P.graph.support)ᶜ := fun y hy hy' =>
    hy (hsupp ▸ ⟨_, hy', H.apply_symm_apply y⟩)
  have hs' : MapsTo H (P.graph.support)ᶜ (P₁.graph.support)ᶜ := fun y hy hy' => by
    rw [hsupp] at hy'
    obtain ⟨x, hx, he⟩ := hy'
    exact hy (H.injective he ▸ hx)
  set k : C(↥(P₁.graph.support)ᶜ, ↥(P.graph.support)ᶜ) :=
    ⟨hs.restrict H.symm _ _, (H.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set w₁ := singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 k w
  have htriple : IsTripleDiffeomorphism H P.graph w P₁.graph w₁ := by
    refine ⟨hH, hgr ▸ P.graph.carries_mapDiffeomorph H hH, hs', ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show k.comp _ = ContinuousMap.id _ from ContinuousMap.ext fun x =>
        Subtype.ext (by exact H.symm_apply_apply x.1), singularCohomologyB.map_id,
      LinearMap.id_apply]
  have he : Canon.IsOrientationPreserving X₀.orientation
      (Manifold.Orientation.ofOther X₀.orientation).toOther
      (Diffeomorph.refl (𝓡 3) X₀.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  have hlab : ∀ ρ, (weightLabelling P₁.diagram.colouring).col ρ =
      Bridge.toOtherObj (P₁.diagram.colouring.ribbon ρ) := fun _ => rfl
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple (X₀ := X₀) he P₁ R₁ _ hlab
    (htriple.isCompatible_iff.2 hc)
  obtain ⟨θ₀, hK₀, hθ₀, hY₀⟩ := exists_compatible_colouredTriple (X₀ := X₀) he P R₁
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  let G₁ := R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn
    P₁.support_subset_nhd P₁.diagram.not_isFree_empty
  let G₀ := R₁.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty
  have hi₁ : G₁.1.image = P₁.graph.support :=
    (R₁.image_embedded _ _ _ _).trans P₁.support_graph.symm
  have hdisj : ∀ c, Disjoint (G₁.1.coupon c '' Icc 0 1)
      (spaceMap Φ '' Canon.ColouredTriple.modificationBox) := fun c =>
    disjoint_left.2 fun y hy hyB => by
    obtain ⟨q, hq, rfl⟩ := hy
    have hq' : q ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    refine hcoupon c _ ((RibbonGraphB.bijOn_shear (R₁.isSquareShear.contDiff c)
      (R₁.isSquareShear.side c) (R₁.isSquareShear.pos c)).mapsTo hq') ?_
    exact (R₁.coupon_eq P₁.isEmbeddingOn P₁.support_subset_nhd c hq') ▸ hyB
  have hbox : Canon.ColouredTriple.IsModificationBox ⟨X₀, G₁.1, G₁.2, θ⟩ (Bridge.toOtherObj P₀)
      (spaceMap Φ) :=
    { projective := (Bridge.projective_toOtherObj_iff _).2 hP₀
      isLocalDiffeomorphAt := fun x => isLocalDiffeomorphAt_spaceMap hΦ x
      injective := injective_spaceMap hΦ
      isOrientationPreserving := by
        simpa [Manifold.Orientation.toOther_ofOther] using isOrientationPreserving_spaceMap hΦ
      disjoint_coupon := hdisj
      strandsAlong_eq := strandsAlong_embedded hΦ hmeet hR₁ hcover _
        (fun ρ s hs hB => (hlab ρ).trans (congrArg Bridge.toOtherObj (hcol ρ s hs hB))) _ }
  refine ⟨H, hH, ε, hε, hmem, P₁, R₁, θ, hid, hgr, hY, hbox, fun γ γ' hγ => ?_,
    G₀.1, G₀.2, θ₀, ⟨P, R₁, rfl, Canon.EmbeddedRibbonGraph.isCarriedBy_id _, hθ₀⟩, hY₀, ?_⟩
  · let γ₁ : C(Circle, ↥(P₁.graph.support)ᶜ) :=
      ⟨fun z => ⟨γ z, fun h => (γ z).2 (hi₁.superset h)⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    exact (hθ γ γ₁ fun _ => rfl).trans (htriple.evalLoop_eq γ' γ₁ fun z => (hγ z).symm)
  · exact isDiffeomorphic_mapDiffeomorph P H hH R₁ htriple hθ₀ hθ

end CGP

end
