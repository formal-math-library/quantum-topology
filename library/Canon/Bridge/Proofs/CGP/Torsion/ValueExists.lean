/-
A non-zero class on a closed manifold has a presentation with non-zero colours.
-/
import Canon.Bridge.Proofs.CGP.PresentationTriple
import Canon.Bridge.Proofs.CGP.Torsion.ValueDiagram
import Canon.Bridge.Proofs.CGP.Torsion.ValueGluing
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.VoidComplement
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoExistence
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve

/-!
# Presentations with non-zero colours

A closed connected oriented 3-manifold with a non-zero class modulo two is given by surgery on a
non-empty framed link in the cube, with straight tubes, such that the class is non-zero on every
meridian.  Read as a diagram of annuli it presents the manifold with the empty graph.

## Main results

* `Canon.ColouredTriple.exists_cube_gluing`
* `CGP.exists_loopClass`: the class on a copy, non-zero with the class.
* `CGP.exists_isPresentationColouring_of_ne_zero`
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Canon

open SolidTorus (coverManifoldOrientation)

/-- An end of an ambient isotopy as a diffeomorphism of space. -/
private def AmbientIsotopy.endDiffeomorph (φ : AmbientIsotopy) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := φ.toFun 1
  invFun := φ.invFun 1
  left_inv := φ.left_inv 1
  right_inv := φ.right_inv 1
  contMDiff_toFun := (φ.smooth_at 1).contMDiff
  contMDiff_invFun := (φ.smooth_inv_at 1).contMDiff

namespace ColouredTriple

/-- **A surgery in the cube with non-zero degrees**: a connected closed manifold with a non-zero
class is given by surgery on a non-empty framed link in the cube, along positive straight tubes,
and the class is non-zero on a meridian of each component. -/
theorem exists_cube_gluing (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    {c : singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hc : c ≠ 0) :
    ∃ (F : SpatialFramedLink) (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ε : ℝ) (ψ : SphereThree → N.carrier) (σ : Fin F.numComponents → ℝ × ℂ → N.carrier),
      F.numComponents ≠ 0 ∧ (∀ i t, Knot.coords3 (F.curve i t) ∈ RibbonGraphB.openCube) ∧ 0 < ε ∧
      (∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
        τ i (t, (s : ℂ)) = F.curve i t + (s * ε) • F.framing i t) ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p) ∧
      F.toLink.IsSurgeryGluing N.orientation τ ψ σ ∧
      ∀ i, ∃ (γ : C(Circle, ↥(F.toLink.image)ᶜ)) (γ' : C(Circle, N.carrier)),
        IsMeridianLoop (standardOrientation 3) F.toLink.image (F.curve i) univ γ ∧
        (∀ z, γ' z = ψ (toSphereThree (γ z))) ∧ c (loopHomologyClass γ') ≠ 0 := by
  obtain ⟨D, g, L, ⟨num, G, τ, ψ, σ, hdep, hτ, hg, hcar, hdeg⟩, hn, hg0⟩ :=
    exists_presents_ofClosed (r := 2) N c hc
  -- the graph that reads the empty graph is empty
  have hempty : (ofClosed (r := 2) N c).graph.image = ∅ :=
    eq_empty_iff_forall_notMem.2 fun y hy => by
      simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
      rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
      exacts [e.elim0, e.elim0, k.elim0]
  have hG : G.image = ∅ := by
    have h := hcar.image_eq
    rw [hempty] at h
    exact image_eq_empty.1 h
  -- the link moved into the cube
  obtain ⟨a, ha, v, hiso, hcube⟩ := L.exists_moved_mem_openCube
  set F := L.moved ha v
  obtain ⟨τ', ε, hε, hτ', hline, hder⟩ := F.exists_hasTubeFramings_straight
  obtain ⟨M', ψN, σN, gN⟩ := hτ'.1.exists_isSurgeryGluing
  obtain ⟨f, φ, Φ, e, hf, -, hΦ, hφ, -, hmem, hfψ⟩ :=
    SpatialFramedLink.exists_diffeomorph_eqOn_of_isSurgeryGluing hiso hτ hg hτ' gN
  refine ⟨F, τ', ε, f.symm ∘ ψN, fun i => f.symm ∘ σN i, ?_, hcube, hε, hline,
    SpatialFramedLink.preservesOrientationAt_straightTube hτ'.1 hε hder,
    gN.postcomp_diffeomorph f.symm hf.symm_diffeomorph, fun i => ?_⟩
  · have h1 : L.numComponents = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
    show L.numComponents ≠ 0
    rwa [h1]
  obtain ⟨j, rfl⟩ := e.surjective i
  -- a meridian of the link
  let U := (L.toFramedLink.toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule 2))
      fun _ => UnrolledWeightModule.highestWeightModule 2 0).1
  have hUimg : U.image = L.toLink.image := by
    rw [FramedLink.image_toRibbonGraph, L.toFramedLink_image_eq]
  let s : U.Strand := Sum.inl j
  have hcurve : U.curve s = L.curve j := rfl
  obtain ⟨γ₀, hγ₀⟩ := U.exists_isMeridianLoop (L.toFramedLink.toRibbonGraph _).2 s
  have himgF : ∀ x, φ.toFun 1 x ∈ F.toLink.image ↔ x ∈ U.image := fun x => by
    rw [hUimg]
    simp only [Link.image, mem_iUnion, mem_range]
    refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e k, t, by rw [← hφ k t, hk]⟩⟩
    obtain ⟨k, rfl⟩ := e.surjective k
    exact ⟨k, t, φ.injective_at 1 ((hφ k t).trans hk)⟩
  let γ : C(Circle, ↥(F.toLink.image)ᶜ) :=
    ⟨fun z => ⟨φ.toFun 1 (γ₀ z), fun h => (γ₀ z).2 ((himgF _).1 h)⟩,
      ((φ.smooth_at 1).continuous.comp
        (continuous_subtype_val.comp γ₀.continuous)).subtype_mk _⟩
  have hout : ∀ z, toSphereThree (γ₀ z) ∉ L.toLink.sphereImage := fun z h =>
    (γ₀ z).2 (hUimg.ge (toSphereThree_injective.mem_set_image.1 h))
  have hval : ∀ z, f.symm (ψN (toSphereThree (γ z))) = ψ (toSphereThree (γ₀ z)) := fun z => by
    show f.symm (ψN (toSphereThree (φ.toFun 1 (γ₀ z)))) = _
    rw [← hΦ, ← hfψ _ (hout z), f.symm_apply_apply]
  have hγ : IsMeridianLoop (standardOrientation 3) F.toLink.image (F.curve (e j)) univ γ := by
    refine hγ₀.map_isLocalDiffeomorph (o' := standardOrientation 3)
      φ.endDiffeomorph.isLocalDiffeomorph φ.endDiffeomorph.injective
      (φ.preservesOrientationAt_toFun 1) himgF strictMono_id continuous_id (mapsTo_univ _ _)
      (fun t _ => ?_) fun _ => rfl
    show φ.toFun 1 (U.curve s t) = _
    rw [hcurve, hφ]
    rfl
  -- its value
  let γ₁ : C(Circle, ↥(L.toLink.image ∪ G.image)ᶜ) :=
    ⟨fun z => ⟨γ₀ z, fun h => (γ₀ z).2 (hUimg.ge (h.resolve_right (by simp [hG])))⟩,
      (continuous_subtype_val.comp γ₀.continuous).subtype_mk _⟩
  let γ' : C(Circle, N.carrier) :=
    ⟨fun z => f.symm (ψN (toSphereThree (γ z))), continuous_iff_continuousAt.2 fun z =>
      f.symm.continuous.continuousAt.comp <| ContinuousAt.comp
        (gN.exterior_localDiffeomorph _ fun h => (γ z).2
          (toSphereThree_injective.mem_set_image.1 h)).contMDiffAt.continuousAt
        (continuous_toSphereThree.comp
          (continuous_subtype_val.comp γ.continuous)).continuousAt⟩
  let γ₂ : C(Circle, ↥(ofClosed (r := 2) N c).graph.imageᶜ) :=
    ⟨fun z => ⟨γ' z, fun h => notMem_empty _ (hempty.le h)⟩, γ'.continuous.subtype_mk _⟩
  refine ⟨γ, γ', hγ, fun _ => rfl, ?_⟩
  have hγ₁ : IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ G.image) (L.curve j) univ
      γ₁ := by
    obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hγ₀
    refine ⟨χ, h1, h2, h3, fun x => ?_, hcurve ▸ h5, h6⟩
    rw [hG, union_empty, ← hUimg]
    exact h4 x
  have h := hdeg j γ₁ γ₂ hγ₁ fun z => hval z
  have hval2 : (ofClosed (r := 2) N c).omega (loopHomologyClass γ₂) =
      c (loopHomologyClass γ') :=
    congrArg c (singularHomologyMap_loopHomologyClass _ _)
  rw [← hval2, ← h]
  exact hg0 _

end ColouredTriple

end Canon

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open Canon.SolidTorus (coverManifoldOrientation)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A class on the manifold is a homomorphism on the homology of the copy, non-zero when the
class is. -/
theorem exists_loopClass {X₀ : Canon.ClosedOrientedManifold 3}
    (e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} (hw : w ≠ 0) :
    ∃ c : Canon.singularHomology 1 X₀.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), c ≠ 0 ∧
      ∀ γ : C(Circle, X₀.carrier), c (Canon.loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w := by
  obtain ⟨c, hc⟩ := singularCohomologyB.exists_loopHomologyHom ⟨e, e.continuous⟩ w
  refine ⟨c, fun h0 => hw <| singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M _ w
    fun x p => ?_, hc⟩
  have h := hc (ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ p.circleCurve)
  rw [h0, AddMonoidHom.zero_apply] at h
  refine Eq.trans ?_ h.symm
  refine singularCohomologyB.evalLoop_congr _ _ (fun s => ?_) w
  show p s = e (e.symm (p.circleCurve (Circle.exp (2 * π * s))))
  rw [e.apply_symm_apply, p.circleCurve_exp]

/-- **A closed manifold with a non-zero class has a presentation with non-zero colours**: any
colour `X` is put on its annuli, and it has no other ribbons. -/
theorem exists_isPresentationColouring_of_ne_zero
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} (hw : w ≠ 0)
    (T : RibbonGraphB.InManifold C o) (hT : T.support = ∅) (X : C) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsPresentationColouring Tb φ Λ κ T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) g ∧
        n ≠ 0 ∧ Function.Surjective κ ∧ ∀ j, g (κ j) ≠ 0 := by
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨c, hc0, hc⟩ := exists_loopClass e hw
  obtain ⟨F, τ, ε, ψ, σ, hn, hcube, hε, hline, hpos, hg, hval⟩ :=
    Canon.ColouredTriple.exists_cube_gluing X₀ hc0
  obtain ⟨Λ, κ, ⟨hκ, hsurj⟩, hnc, hann, hcs⟩ := RibbonGraphB.Diagram.exists_annuli F X hcube
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg' : F.toLink.IsSurgeryGluing o₀.toOther τ ψ σ := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves o e := (Manifold.Orientation.preserves_toOther_iff o₀ o e).1
    (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg' hpos).comp_diffeomorph
    e he'
  have hfig : T.figure = RibbonGraphB.Figure.image (𝓡 3) ((fun y => e (ψ y)) ∘ sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) := by
    have h0 : ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2) =
        ((∅, ∅) : RibbonGraphB.Figure C) := by
      refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) (range_eq_empty _)
      rintro z ⟨⟨ρ, s, -, a, -, b, -, k, rfl⟩, hz⟩
      obtain ⟨i, rfl⟩ := hsurj ρ
      exact hz i s rfl
    rw [h0, T.figure_eq_empty_of_support_eq_empty hT]
    simp [RibbonGraphB.Figure.image]
  have hpres : IsSurgeryPresentation (Knot.Tube.ofPeriodOne hg.tubes (Equiv.refl _)).toSphere
      (fun y => e (ψ y)) Λ κ T := by
    refine ⟨hmap, hκ, fun i => ⟨(hann i).1, (hann i).2, ε, hε, fun s k hk => ?_⟩, hfig⟩
    rw [sphereChart_eq_stereoInv, map_add, map_smul, (hcs i s).1, (hcs i s).2, ← hline i s k hk]
    show _ = Knot.stereoInv (τ i ((2 * π)⁻¹ * (2 * π * s), (k : ℂ)))
    rw [inv_mul_cancel_left₀ (by positivity)]
  classical
  choose γ γ' hγ hγ' hne using hval
  choose ρ hρ using hsurj
  refine ⟨_, _, _, _, Λ, κ,
    fun r => c (Canon.loopHomologyClass (γ' (ρ r))), ⟨hpres, fun r p a b hdisc μ hμ => ?_⟩,
    hn, fun r => ⟨ρ r, hρ r⟩, fun j => hne _⟩
  rw [← hρ r] at hdisc
  set i := ρ r
  have hnoG : ∀ x, x ∉ T.support := fun x => by simp [hT]
  let E₀ := (Canon.ClosedEmbeddedRibbonGraph.empty (Canon.UnrolledWeightModule 2)
    (Canon.CouponColour (Canon.UnrolledWeightModule 2)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1
  have hE : E₀.image = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [Canon.EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  have hlink : (Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).toLink.image =
      F.toLink.image :=
    iUnion_congr fun j => congrArg range (funext fun t => (hcs j t).1)
  have hcover : (Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).toLink.image ∪ E₀.image =
      Skein.ofCoords3 '' Λ.support := by
    rw [hE, union_empty]
    ext x
    simp only [Canon.Link.image, RibbonGraphB.Diagram.support, mem_iUnion, mem_range, mem_image,
      mem_union]
    refine ⟨fun ⟨j, t, ht⟩ => ⟨Λ.strand (κ j) (Int.fract t),
      Or.inl ⟨κ j, _, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [← ht]
      show Skein.ofCoords3 (Λ.strand (κ j) (Int.fract t)) = Skein.ofCoords3 (Λ.strand (κ j) t)
      refine congrArg Skein.ofCoords3 ?_
      have h' := (Λ.annular_periodic (κ j) (hann j).1).1.sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h'
    · rintro ⟨q, ⟨r', t, -, rfl⟩ | ⟨k, -⟩, rfl⟩
      · exact ⟨ρ r', t, congrArg (fun q => Skein.ofCoords3 (Λ.strand q t)) (hρ r')⟩
      · exact hnc.false k |>.elim
  let γL : C(Circle, ↥((Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).toLink.image ∪
      E₀.image)ᶜ) :=
    ⟨fun z => ⟨γ i z, fun h => (γ i z).2 (by rwa [hE, union_empty, hlink] at h)⟩,
      (continuous_subtype_val.comp (γ i).continuous).subtype_mk _⟩
  have hγL : Canon.IsMeridianLoop (Canon.standardOrientation 3)
      ((Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).toLink.image ∪ E₀.image)
      ((Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).curve i) univ γL := by
    obtain ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, hsz⟩, h6⟩ := hγ i
    refine ⟨χ, h1, h2, h3, fun x => ?_, ⟨s, hs, hsc, fun z => ⟨mem_univ _, ?_⟩⟩, h6⟩
    · rw [hE, union_empty, hlink]
      exact h4 x
    · exact (hsz z).2.trans (hcs i (s z)).1.symm
  let δ : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨e (γ' i z), hnoG _⟩, (e.continuous.comp (γ' i).continuous).subtype_mk _⟩
  have : Nonempty (Canon.UnrolledWeightModule 2) :=
    ⟨Canon.UnrolledWeightModule.highestWeightModule 2 0⟩
  obtain ⟨μ₀, hμ₀, heq⟩ := hpres.evalLoop_meridian_eq_disc
    (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ⟨Subtype.val, continuous_subtype_val⟩ w) E₀ rfl
    (by rw [hE]; exact disjoint_empty _) hcover (by rw [hE, image_empty, hT]) i hγL
    (γ' := δ) (fun z => congrArg e (hγ' i z)) hdisc
  rw [show μ = μ₀ from ContinuousMap.ext fun z => Subtype.ext ((hμ z).trans (hμ₀ z).symm), ← heq,
    singularCohomologyB.evalLoop_map]
  refine Eq.trans ?_ (hc (γ' i)).symm
  exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w

end CGP
