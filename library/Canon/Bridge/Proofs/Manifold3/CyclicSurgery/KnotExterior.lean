/-
The exterior of a knot that is no torus knot, as a manifold to which the cyclic surgery theorem
applies.
-/
import Canon.Bridge.Proofs.Knot.HalvedTube
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Knot.TorusKnot
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Manifold3.SeifertFibred.Proofs
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible
import Canon.Other.Proofs.Lemmas.Knot.Tube.Narrowed
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radial
import Mathlib.Topology.Instances.Shrink

/-!
# Exteriors of knots for the cyclic surgery theorem

The exterior of a tame tube in the 3-sphere is homeomorphic to the compact side of a regular
level of a smooth function, hence to a compact, connected, orientable, irreducible smooth
3-manifold bounded by one torus.  It has no Seifert fibration when the core is no torus knot,
since the fibration would restrict to the complement of the knot.  Surgery along the tube is then
Dehn filling of this manifold, and filling along the meridian gives back the sphere.

## Main results

* `Canon.IsTube.exists_exterior_model`: the smooth model of the exterior of a tube.
* `Knot.isTorusKnot_of_seifertFibration_exterior`: if the exterior of a tube is Seifert fibred,
  the core is a torus knot.
* `Knot.exists_exterior_and_fillings`: the exterior, with the two fillings.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- The exterior of a tube in the 3-sphere is homeomorphic to a compact, connected, orientable
smooth 3-manifold with boundary. -/
theorem IsTube.exists_exterior_model {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ Nonempty (knotExterior τ ≃ₜ M) := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨Φ, -, r, ⟨hr0, hr1⟩, hsm⟩ := IsTube.exists_isSmoothTube Smoothing.handleStraightens hf
  obtain ⟨H, hHo, -⟩ := exists_homeomorph_narrow hf hr0 hr1.le
  set ρ : SolidTorus → SphereThree :=
    fun p => Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) with hρd
  have himage : H.trans Φ '' (τ '' SolidTorus.openPart) = ρ '' SolidTorus.openPart := by
    rw [show τ = fun p : SolidTorus => f (p.1, p.2) from funext hfτ,
      show ⇑(H.trans Φ) = Φ ∘ H from rfl, image_comp, hHo, ← image_comp]
    rfl
  let eτ : knotExterior τ ≃ₜ knotExterior ρ := (H.trans Φ).subtype fun x => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, ← himage,
      (H.trans Φ).injective.mem_set_image]
  obtain ⟨g, hg, hgs, hgd, hgρ⟩ : IsSmoothTube ρ := hsm
  obtain ⟨L, hL, hLreg, -, hLpos⟩ := exists_tubeLevel hg hgs hgd
  have hset : {x | 0 ≤ L x} = knotExterior ρ := by
    ext x
    rw [mem_ofPred_eq, hLpos]
    simp only [knotExterior, tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, hgρ _⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), hp, (hgρ _).symm⟩
  have hcl : IsClosed (knotExterior ρ) := hset ▸ isClosed_le continuous_const hL.continuous
  have hside : Chartwise.IsCompactSide L := ⟨hL, hLreg, by rw [hset]; exact hcl.isCompact⟩
  obtain ⟨cs, hM, hval, -, hinv⟩ := hside.exists_sideManifold
  obtain ⟨o⟩ := Chartwise.nonempty_orientation_side (ManifoldOrientation.sphere 3) hval hinv
  have hconn : IsConnected {x | 0 ≤ L x} := by
    have h : {x | 0 ≤ L x} = (g '' (univ ×ˢ ball 0 1))ᶜ := by
      ext x
      rw [mem_ofPred_eq, hLpos, mem_compl_iff]
      simp only [univ_prod, ball, dist_zero_right]
      rfl
    have : ConnectedSpace SphereThree := Subtype.connectedSpace
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one)
    rw [h]
    exact isConnected_compl_image_tube hg
  exact ⟨{x // 0 ≤ L x}, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 hside.isCompact, isConnected_iff_connectedSpace.1 hconn, cs, hM,
    ⟨Manifold.Orientation.ofOther o⟩, ⟨eτ.trans (Homeomorph.setCongr hset.symm)⟩⟩

end Canon

namespace Knot

open Canon

/-- If the exterior of a tube of the 3-sphere admits a Seifert fibration, the core of the tube is
a torus knot: the fibration restricts to the interior of the exterior, which is the complement
of the knot. -/
theorem isTorusKnot_of_seifertFibration_exterior
    {τ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hτ : Canon.IsTube τ)
    (S : Manifold3.SeifertFibration ↥(knotExterior τ)) : IsTorusKnot (tubeCore τ) := by
  have hint : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior hint
  have hbd : TopManifold.boundary 3 ↥(knotExterior τ) =
      range (hτ.isTubeFamily.boundaryTorus ()) := by
    rw [TopManifold.boundary_eq_other_of_other hM, hτ.manifoldBoundary_knotExterior hint]
  have hclosed : IsClosed (range (hτ.isTubeFamily.boundaryTorus ())) :=
    (isCompact_range hτ.continuous_boundaryTorus).isClosed
  let S' := S.restrict (range (hτ.isTubeFamily.boundaryTorus ()))ᶜ hclosed.isOpen_compl
    fun a ha b hab hb => ha (hbd ▸ S.mem_boundary_of_rel (hbd.symm ▸ hb) hab)
  have hmem : ∀ x : SphereThree, x ∈ (range τ)ᶜ → x ∈ knotExterior τ := fun x hx => by
    simp only [knotExterior, tubeExterior, iUnion_const, mem_compl_iff]
    exact fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩
  have hiff : ∀ y : knotExterior τ,
      y ∈ range (hτ.isTubeFamily.boundaryTorus ()) ↔ (y : SphereThree) ∈ range τ := by
    refine fun y => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · intro hy
      obtain ⟨-, ⟨t, rfl⟩, e⟩ : (y : SphereThree) ∈ τ '' SolidTorus.boundary :=
        hτ.knotExterior_inter_range ▸ ⟨y.2, hy⟩
      exact ⟨t, Subtype.ext e⟩
  let ε : ↥(range (hτ.isTubeFamily.boundaryTorus ()))ᶜ ≃ₜ ↥(range τ)ᶜ :=
    { toFun := fun y => ⟨y.1.1, fun h => y.2 ((hiff y.1).2 h)⟩
      invFun := fun x => ⟨⟨x.1, hmem x.1 x.2⟩, fun h => x.2 ((hiff _).1 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_compl_range
  exact (Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot_proved.1 _
    (isTame_iff_isTameKnot.2 ⟨τ, hτ, rfl⟩)).1 ⟨S'.map (ε.trans φ.symm)⟩

/-- Surgery along a tube of a knot of the 3-sphere that is no torus knot is Dehn filling of a
compact, connected, orientable, irreducible smooth 3-manifold that is bounded by one torus and
has no Seifert fibration: in a basis of the torus the surgery is the filling along `(p, q)`, and
the filling along `(1, 0)` is the sphere. -/
theorem exists_exterior_and_fillings
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (hK : ¬ IsTorusKnot K) (p q : ℤ) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (T : Manifold3.BoundaryTori M 1) (W₁ : Type)
      (_ : TopologicalSpace W₁),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ Manifold3.IsIrreducible M ∧
        IsEmpty (Manifold3.SeifertFibration M) ∧ Nonempty (W₁ ≃ₜ W) ∧
        Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
          (fun _ => T.curve 0 p q) W₁ ∧
        Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 1 0)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨hνe, hopen, -, c, hc, hfill⟩ := hW
  set τ := ν ∘ Manifold3.solidTorusShrink with hτdef
  have hτ : Canon.IsTube τ := isTubeBridge_comp_solidTorusShrink hνe hopen
  obtain ⟨M, tM, t2M, scM, cM, nM, csM, mM, hor, ⟨e⟩⟩ := hτ.exists_exterior_model
  let bt := hτ.isTubeFamily.boundaryTorus ()
  have hint : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hX := hτ.isTopologicalManifoldWithBoundary_knotExterior hint
  have hbt : IsEmbedding bt :=
    IsEmbedding.of_comp hτ.continuous_boundaryTorus continuous_subtype_val
      (hτ.isEmbedding.comp (SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).isEmbedding)
  have hbd : range (e ∘ bt) = (𝓡∂ 3).boundary M := by
    rw [range_comp, ← hτ.manifoldBoundary_knotExterior hint, Canon.image_manifoldBoundary e,
      Canon.manifoldBoundary_eq_boundary]
  let T : Manifold3.BoundaryTori M 1 :=
    { torus := fun _ => e ∘ bt ∘ Prod.swap
      isEmbedding := fun _ => e.isEmbedding.comp
        (hbt.comp (Homeomorph.prodComm Circle Circle).isEmbedding)
      disjoint := fun i j h => absurd (Subsingleton.elim i j) h
      iUnion_range := by
        rw [iUnion_const, ← hbd, ← Function.comp_assoc, Prod.swap_surjective.range_comp] }
  have hT : range (T.torus 0) = e '' range bt := by
    rw [show T.torus 0 = (e ∘ bt) ∘ Prod.swap from rfl, Prod.swap_surjective.range_comp,
      range_comp]
  have hTB : ∀ _ : Unit, ∃ x ∈ TopManifold.boundary 3 M,
      range (T.torus 0) = connectedComponentIn (TopManifold.boundary 3 M) x := by
    have hB : TopManifold.boundary 3 M = range (T.torus 0) := by
      rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
      exact iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]
    refine fun _ => ⟨T.torus 0 (1, 1), hB.symm ▸ mem_range_self _, ?_⟩
    rw [hB]
    exact ((isPreconnected_range (T.isEmbedding 0).continuous).connectedComponentIn
      (mem_range_self _)).symm
  have hMt : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.ofOther (hX.of_homeomorph e)
  have hA : knotExterior τ = (τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    congrArg compl (iUnion_const _)
  let ε : knotExterior τ ≃ₜ ↥(τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := Homeomorph.setCongr hA
  obtain ⟨j, g, hg⟩ := hfill.exists_gluing
  obtain ⟨g₀, rfl⟩ : ∃ g₀, g = fun _ => g₀ :=
    ⟨g 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨j', hj⟩ := hg.exists_shrink hνe hopen (fun u => Circle.norm_coe (u ^ p)) hc
    (c' := fun u => ε (bt (u ^ q, u ^ p))) fun _ => rfl
  have hbtr : ε '' range bt = Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, Circle.norm_coe t.2, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, hy⟩
      exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext hy⟩
  have hj' := hj.of_homeomorph (ε.symm.trans e)
  obtain ⟨hjc, hgc, -, hcov, hjint, hjbd, hmer⟩ := hj'
  have himg : (ε.symm.trans e) '' (Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1})) =
      range (T.torus 0) := by
    rw [← hbtr, image_image, hT]
    exact image_congr fun x _ => by simp
  have hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 p q) W := by
    refine Manifold3.IsDehnFillingGluing.isDehnFilling
      (j := j' ∘ (ε.symm.trans e).symm) (g := fun _ => g₀ ∘ Manifold3.solidTorusHalf)
      ⟨hjc, fun _ => hgc 0, fun i k h => absurd (Subsingleton.elim i k) h, ?_, fun _ => ?_,
        fun _ => ?_, fun _ u => ?_⟩ hMt hTB
    · simpa only [iUnion_const] using hcov
    · rw [← himg]
      exact hjint 0
    · rw [← himg]
      exact hjbd 0
    · refine (hmer 0 u).trans (congrArg (j' ∘ (ε.symm.trans e).symm) ?_)
      simp [Manifold3.BoundaryTori.curve, T]
  have hsm : Small.{0} W := by
    refine small_of_surjective (α := M ⊕ closedBall (0 : ℂ) 1 × Circle)
      (f := Sum.elim (j' ∘ (ε.symm.trans e).symm) (g₀ ∘ Manifold3.solidTorusHalf)) fun w => ?_
    have hw : w ∈ range (j' ∘ (ε.symm.trans e).symm) ∪
        ⋃ _ : Fin 1, range (g₀ ∘ Manifold3.solidTorusHalf) := hcov.symm ▸ mem_univ w
    rw [iUnion_const, ← Sum.elim_range] at hw
    exact hw
  have hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 1 0) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have hj₀ : Topology.IsClosedEmbedding fun x : M => ((e.symm x : knotExterior τ) :
        SphereThree) :=
      (continuous_subtype_val.comp e.symm.continuous).isClosedEmbedding
        (Subtype.val_injective.comp e.symm.injective)
    have hg₀ : Topology.IsClosedEmbedding fun x : closedBall (0 : ℂ) 1 × Circle =>
        τ (x.2, x.1) :=
      (hτ.isEmbedding.continuous.comp continuous_swap).isClosedEmbedding
        (hτ.isEmbedding.injective.comp Prod.swap_injective)
    have hrange : (range fun x : M => ((e.symm x : knotExterior τ) : SphereThree)) =
        knotExterior τ := by
      rw [show (fun x : M => ((e.symm x : knotExterior τ) : SphereThree)) =
        Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]
    have hswap : (range fun x : closedBall (0 : ℂ) 1 × Circle => τ (x.2, x.1)) = range τ :=
      Prod.swap_surjective.range_comp τ
    have himg₂ : (fun x : M => ((e.symm x : knotExterior τ) : SphereThree)) '' range (T.torus 0) =
        τ '' SolidTorus.boundary := by
      rw [hT, image_image, ← range_comp, SolidTorus.boundary, ← range_comp]
      refine congrArg range (funext fun t => ?_)
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rfl
    refine Manifold3.IsDehnFillingGluing.isDehnFilling
      (g := fun _ x => τ (x.2, x.1))
      ⟨hj₀, fun _ => hg₀, fun i k h => absurd (Subsingleton.elim i k) h, ?_, fun _ => ?_,
        fun _ => ?_, fun _ u => ?_⟩ hMt hTB
    · rw [iUnion_const, hrange, hswap, hτ.knotExterior_union_range]
    · rw [hrange, hswap, himg₂]
      exact hτ.knotExterior_inter_range
    · rw [himg₂]
      ext y
      constructor
      · rintro ⟨⟨w, z⟩, hw, rfl⟩
        exact ⟨_, ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩, rfl⟩
      · rintro ⟨-, ⟨⟨z, w⟩, rfl⟩, rfl⟩
        exact ⟨(⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩, z), Circle.norm_coe w, rfl⟩
    · simp only [Manifold3.BoundaryTori.curve, T, Function.comp_apply, Prod.swap_prod_mk,
        zpow_one, zpow_zero, Homeomorph.symm_apply_apply]
      rfl
  refine ⟨M, tM, t2M, scM, cM, nM, csM, mM, T, Shrink.{0} W, inferInstance, hor,
    ((hτ.isIrreducible_knotExterior hX).of_homeomorph e).toManifold3, ⟨fun S => hK ?_⟩,
    ⟨(Shrink.homeomorph W).symm⟩, hW₁.of_homeomorph_right (Shrink.homeomorph W), hW₂⟩
  rw [← tubeCore_comp_solidTorusShrink hν.2.1]
  exact isTorusKnot_of_seifertFibration_exterior hτ (S.map e.symm)

end Knot
