/-
A dotted sphere about an axis of the 4-ball: a class which is not zero and has a summand.
-/
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Lasagna.Transport.Embedding
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Models.LasagnaBall.Evaluate
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A dotted sphere about an axis

Take the axis `x₀ = x₁ = x₂ = 0` out of the closed 4-ball.  The round 2-sphere of radius `1/2` in
the hyperplane `x₃ = 0` goes once around the axis, so it is not zero in the second homology of
what remains.  With a dot on it, in the whole ball it is the empty filling.  So in every lasagna
algebra with a dot in which the empty surface is not zero, such as `gl₂` Khovanov–Rozansky
homology over a field of characteristic zero, the summand of its class is not zero.

## Main definitions and results

* `Lasagna.axisComplement`: the closed 4-ball without the axis.
* `Lasagna.exists_classPiece_ne_bot`: the class.
* `Lasagna.exists_classPiece_ne_bot_of_isKhRTwo`: the case of `KhR₂`.
* `Lasagna.exists_classPiece_ne_bot_of_isFoamKhRAlgebra`: the case of `KhR_N`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Module AlgebraicTopology Function

noncomputable section

namespace Lasagna

/-- The first three coordinates of a point of `ℝ⁴`. -/
def firstThree : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.castSucc)

/-- The coordinates of `firstThree x` are the first three of `x`. -/
theorem firstThree_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    firstThree x i = x i.castSucc := rfl

/-- The closed 4-ball without the axis of the points whose first three coordinates vanish. -/
def axisComplement : TopologicalSpace.Opens (Manifold.ClosedBall 4) :=
  ⟨{p | firstThree p.val ≠ 0},
    isOpen_ne_fun (firstThree.continuous.comp Manifold.ClosedBall.continuous_val)
      continuous_const⟩

/-- The direction of a point off the axis, seen from the axis. -/
def axisDirection : C(axisComplement, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨‖firstThree p.1.val‖⁻¹ • firstThree p.1.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2)]⟩
  continuous_toFun := by
    have h : Continuous fun p : axisComplement => firstThree p.1.val :=
      firstThree.continuous.comp (Manifold.ClosedBall.continuous_val.comp continuous_subtype_val)
    exact (((h.norm).inv₀ fun p => norm_ne_zero_iff.2 p.2).smul h).subtype_mk _

/-- **The sphere about the axis**, less a ball which meets it in a flat disc, as a filling of the
complement of the axis: its image in `ℝ⁴` is the surface of a cap. -/
theorem exists_filling_axisComplement :
    ∃ (E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink)
      (F : Filling ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
        (OrientedFramedLink.empty (𝓡∂ 4) axisComplement) fun _ : Fin 1 => roundUnknot),
      E.IsCap ∧ EuclideanSpace.single 2 (1 / 2) ∈ E.surface.carrier ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (E.ball ()).toFun p 2 < 0 ∧ ((F.ball 0).toFun p).1.val = (E.ball ()).toFun p) ∧
      (fun p : axisComplement => p.1.val) '' F.surface.carrier = E.surface.carrier := by
  classical
  obtain ⟨E, hball, hsurf⟩ := CapDiagram.exists_diagram CapDiagram.capSurface rfl rfl
    CapDiagram.crosses
  have hcap : E.IsCap := by
    refine ⟨?_, ?_⟩
    · rw [hball]
      exact CapDiagram.ballMap_image_inter
    · rw [hball, hsurf]
      exact CapDiagram.range_capDisc
  have hneg : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (E.ball ()).toFun p 2 < 0 := by
    intro p hp
    rw [hball]
    change CapDiagram.ballMap p 2 < 0
    rw [CapDiagram.ballMap_apply]
    have h1 := mem_closedBall_zero_iff.1 hp
    have h2 := (abs_le.1 ((PiLp.norm_apply_le p 2).trans h1)).2
    have h3 := CapDiagram.two_fifths_le_height h1
    simp
    linarith
  have hj : IsUnitBall (Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) :=
    ⟨inferInstance, Manifold.ClosedBall.contMDiff_val, fun x y h => Manifold.ClosedBall.ext h,
      Subtype.range_coe, Manifold.ClosedBall.preserves_val⟩
  obtain ⟨F₀, hF₀⟩ := hj.exists_filling
    (bd := OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4))
    (K := OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩ E
  have hne : ∀ x : EuclideanSpace ℝ (Fin 4), x 2 ≠ 0 ∨ ‖x‖ = 1 / 2 ∧ x 3 = 0 →
      firstThree x ≠ 0 := by
    intro x hx h
    have hi : ∀ i : Fin 3, x i.castSucc = 0 := fun i => by rw [← firstThree_apply, h]; rfl
    rcases hx with hx | ⟨hx, h3⟩
    · exact hx (hi 2)
    · have : x = 0 := by
        ext i
        fin_cases i
        exacts [hi 0, hi 1, hi 2, h3]
      rw [this, norm_zero] at hx
      norm_num at hx
  have hsupp : F₀.support ⊆ axisComplement := by
    refine union_subset (fun p hp => ?_) (iUnion_subset ?_)
    · refine hne _ (Or.inr ?_)
      have h1 : p.val ∈ E.surface.carrier := hF₀.2.1 ▸ mem_image_of_mem _ hp
      exact (hcap.2.subset h1).1
    · rintro i _ ⟨p, hp, rfl⟩
      refine hne _ (Or.inl ?_)
      rw [← hF₀.1 i p hp]
      exact (hneg p hp).ne
  let w₀ : axisComplement := ⟨Manifold.ClosedBall.mk (EuclideanSpace.single 2 1) (by simp),
    hne _ (Or.inl (by simp))⟩
  let f : Manifold.ClosedBall 4 → axisComplement := fun p => if h : p ∈ axisComplement then ⟨p, h⟩
    else w₀
  have hf : ∀ p : axisComplement, f p = p := fun p => dif_pos p.2
  let V : Set (Manifold.ClosedBall 4) := axisComplement ∩ (𝓡∂ 4).interior (Manifold.ClosedBall 4)
  have hV : IsOpen V := axisComplement.isOpen.inter ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp))
  have hfs : ∀ x ∈ V, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x := fun x hx =>
    Manifold.contMDiffAt_of_eq_on_opens (e := id) contMDiff_id hf ⟨x, hx.1⟩
  obtain ⟨F, hF, -, -⟩ := F₀.exists_image_of_subset
    (o' := (Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
    hV (fun x hx => (hfs x hx).contMDiffWithinAt)
    (fun x hx y hy h => by
      have h1 := hf ⟨x, hx.1⟩
      have h2 := hf ⟨y, hy.1⟩
      exact congrArg Subtype.val (h1.symm.trans (h.trans h2)))
    (fun x hx => Manifold.Orientation.preservesAt_of_eq_on_opens (e := id)
      (Manifold.Orientation.restrictOpens_preserves _ _)
      (Manifold.Orientation.preserves_diffeomorph_refl _) contMDiff_id hf ⟨x, hx.1⟩)
    (fun x hx => by
      rw [hf ⟨x, hx.1⟩]
      exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hx.2)
    (subset_inter hsupp F₀.support_subset_interior)
  have hfv : ∀ x ∈ F₀.support, (f x).1 = x := fun x hx => congrArg Subtype.val (hf ⟨x, hsupp hx⟩)
  refine ⟨E, F.reindex (Equiv.ofUnique _ _), hcap, ?_, fun p hp => ⟨hneg p hp, ?_⟩, ?_⟩
  · rw [hsurf]
    refine ⟨Kirby.UnknotZeroTrace.Disc.mk 0 (by simp), ?_⟩
    rw [CapDiagram.capDisc, Kirby.UnknotZeroTrace.Disc.val_mk, CapDiagram.param_apply]
    ext i
    fin_cases i <;> simp
    norm_num
  · rw [hF₀.1 () p hp, show ((F.reindex (Equiv.ofUnique (Fin 1) Unit)).ball 0).toFun p =
      f ((F₀.ball ()).toFun p) from hF.1 () p hp,
      hfv _ (F₀.image_subset_support () (mem_image_of_mem _ hp))]
  · rw [show (F.reindex (Equiv.ofUnique (Fin 1) Unit)).surface = F.surface from rfl, ← hF.2.1,
      ← hF₀.2.1, image_image]
    exact image_congr fun x hx => congrArg _ (hfv x (F₀.carrier_subset_support hx))

/-- **The class of the sphere.**  A filling of the complement of the axis whose surface lies on
the sphere about the axis and contains the top of it, all balls being below, is not of class
zero. -/
theorem ne_zero_of_hasClass_axisComplement {κ : Type} [Finite κ] {L : κ → SphereLink}
    {F : Filling ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
      (OrientedFramedLink.empty (𝓡∂ 4) axisComplement) L}
    (hF : ∀ p ∈ F.surface.carrier, ‖p.1.val‖ = 1 / 2 ∧ p.1.val 3 = 0)
    (htop : ∃ p ∈ F.surface.carrier, p.1.val = EuclideanSpace.single 2 (1 / 2))
    (hball : ∀ i, ∀ p ∈ (F.ball i).image, p.1.val 2 < 0)
    {x : (singularHomologyB ℤ 2).obj (TopCat.of axisComplement)} (hx : F.HasClass x) : x ≠ 0 := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨S, _, _, _, _, _, oS, j, z, d, hj, hinj, hrange, hfr, hz, hd, hcyc, rfl⟩ := hx
  change singularChainBoundary axisComplement 2 (singularChainPush 2 j z + d) = 0 at hcyc
  obtain ⟨w₀, hw₀, hw₀e⟩ := htop
  obtain ⟨s₀, rfl⟩ : w₀ ∈ range j := hrange.symm ▸ hw₀
  have hjS : ∀ s, ‖(j s).1.val‖ = 1 / 2 ∧ (j s).1.val 3 = 0 := fun s =>
    hF _ (hrange ▸ mem_range_self s)
  have hd' := F.surface.injective_mfderiv_of_frames hfr
  let g : S → EuclideanSpace ℝ (Fin 4) := fun s => (j s).1.val
  have hvals : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun p : axisComplement => p.1.val :=
    Manifold.ClosedBall.contMDiff_val.comp contMDiff_subtype_val
  have hg : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ g := hvals.comp hj
  have hgd : Injective (mfderiv (𝓡∂ 2) (𝓡 4) g s₀) := by
    have h1 : mfderiv (𝓡∂ 4) (𝓡 4) (fun p : axisComplement => p.1.val) (j s₀) =
        (mfderiv (𝓡∂ 4) (𝓡 4) Manifold.ClosedBall.val (j s₀).1).comp
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : axisComplement → _) (j s₀)) :=
      mfderiv_comp _ (Manifold.ClosedBall.contMDiff_val.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡∂ 2) (𝓡 4) g s₀ =
        (mfderiv (𝓡∂ 4) (𝓡 4) (fun p : axisComplement => p.1.val) (j s₀)).comp
          (mfderiv (𝓡∂ 2) (𝓡∂ 4) j s₀) :=
      mfderiv_comp _ (hvals.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    rw [h2, h1, Manifold.mfderiv_opens_subtype_val]
    exact (Manifold.ClosedBall.injective_mfderiv_val _).comp (hd' s₀)
  -- on the sphere the direction is twice the vector of the first three coordinates
  have hnorm : ∀ s, ‖firstThree (g s)‖ = 1 / 2 := fun s => by
    have h1 : ‖firstThree (g s)‖ ^ 2 = ‖g s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := 3),
        show (g s) (Fin.last 3) = 0 from (hjS s).2]
      simp [firstThree_apply]
    rw [← (hjS s).1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  set f := axisDirection.comp j with hf
  have hfv : ∀ s, ((f s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      (2 : ℝ) • firstThree (g s) := fun s => by
    show ‖firstThree (g s)‖⁻¹ • firstThree (g s) = _
    rw [hnorm]
    norm_num
  have hfs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ f := by
    have h1 : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ fun s => (2 : ℝ) • firstThree (g s) :=
      ((firstThree.contDiff.const_smul (2 : ℝ)).contMDiff).comp hg
    have h2 : ∀ s, (2 : ℝ) • firstThree (g s) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun s => hfv s ▸ (f s).2
    exact (h1.codRestrict_sphere h2).congr fun s => Subtype.ext (hfv s)
  have hfd : Injective (mfderiv (𝓡∂ 2) (𝓡 2) f s₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => (injective_iff_map_eq_zero _).1 hgd v ?_
    have hgm : MDifferentiableAt (𝓡∂ 2) (𝓡 4) g s₀ := hg.mdifferentiableAt (by simp)
    let y : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡∂ 2) (𝓡 4) g s₀ v
    have h1 : (2 : ℝ) • firstThree y = 0 := by
      have e1 : mfderiv (𝓡∂ 2) (𝓡 3) (fun s => (2 : ℝ) • firstThree (g s)) s₀ =
          ((2 : ℝ) • firstThree).comp (mfderiv (𝓡∂ 2) (𝓡 4) g s₀) := by
        have := mfderiv_comp s₀ (((2 : ℝ) • firstThree).contDiff.contMDiff.mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hgm
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
        exact this
      have e2 := mfderiv_comp s₀ ((contMDiff_coe_sphere (n := 2) (m := ∞)
        (E := EuclideanSpace ℝ (Fin 3))).mdifferentiableAt (by simp) (x := f s₀))
        (hfs.mdifferentiableAt (by simp))
      rw [show (fun s => (2 : ℝ) • firstThree (g s)) = Subtype.val ∘ f from
        funext fun s => (hfv s).symm] at e1
      have e3 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v)
        (e1.symm.trans e2)
      refine e3.trans ?_
      show mfderiv (𝓡 2) (𝓡 3) _ _ (mfderiv (𝓡∂ 2) (𝓡 2) f s₀ v) = 0
      rw [hv, map_zero]
      rfl
    have h2 : y 3 = 0 := by
      let π : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
      have e1 := mfderiv_comp s₀ (π.contDiff.contMDiff.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hgm
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, show π ∘ g = fun _ => (0 : ℝ) from
        funext fun s => (hjS s).2, mfderiv_const] at e1
      exact (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T v) e1).symm
    have h3 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    show y = 0
    ext i
    refine Fin.lastCases h2 (fun i => ?_) i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h3
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡 2) f s₀
  have hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡 2) f s₀) :=
    ⟨hfd, LinearMap.surjective_of_injective (f := T.toLinearMap) hfd⟩
  -- the top is reached once
  have hoff : ∀ p ∈ ⋃ i, (F.ball i).image, axisDirection p ≠ f s₀ := by
    intro p hp e
    obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 2) e
    have h2 : (f s₀).1 2 = 1 := by
      rw [hfv, show g s₀ = EuclideanSpace.single 2 (1 / 2) from hw₀e]
      simp [firstThree_apply]
    have h3 : ‖firstThree p.1.val‖⁻¹ * p.1.val 2 = 1 := h1.trans h2
    have h4 := hball i p hp
    have h5 : 0 ≤ ‖firstThree p.1.val‖⁻¹ := by positivity
    nlinarith
  have hpre : ∀ s, f s = f s₀ → s = s₀ := fun s hs => by
    have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (z : EuclideanSpace ℝ (Fin 3))) hs
    simp only [hfv] at h1
    have h2 := smul_right_injective _ (two_ne_zero (α := ℝ)) h1
    refine hinj (Subtype.ext (Manifold.ClosedBall.ext ?_))
    ext i
    refine Fin.lastCases ((hjS s).2.trans (hjS s₀).2.symm) (fun i => ?_) i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h2
  have hbd := F.mapsTo_boundary_balls hj hinj hd' hrange
  have hint : (𝓡∂ 2).IsInteriorPoint s₀ :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s₀).resolve_right fun hb => hoff _ (hbd hb) rfl
  obtain ⟨μ, -, -, hμ⟩ := Manifold.exists_isLocalCycleAt_mem (o := Manifold.sphereOrientation 2)
    (n := 2) finrank_euclideanSpace_fin (x := f s₀) BoundarylessManifold.isInteriorPoint
    Filter.univ_mem
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℤ, ε ≠ 0 ∧
      (ε = 1 ∧ oS.PreservesAt (Manifold.sphereOrientation 2) f s₀ ∨
        ε = -1 ∧ oS.PreservesAt (-Manifold.sphereOrientation 2) f s₀) := by
    rcases oS.preservesAt_or_neg (Manifold.sphereOrientation 2) hbij with h | h
    · exact ⟨1, one_ne_zero, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-1, by norm_num, Or.inr ⟨rfl, h⟩⟩
  have hlocal := Manifold.homologousRel_push_sum_signs (ι := Unit) (x := fun _ => s₀) (o := oS)
    (o' := Manifold.sphereOrientation 2) finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (Function.injective_of_subsingleton _) (fun _ => hint)
    (singularChainsIn_mono (by rintro s hs ⟨_, rfl⟩; exact hoff _ (hbd hs) rfl) _ hz.2.1)
    (fun _ => (Manifold.isFundamentalCycle_iff.1 hz).2.2 _ hint) f
    BoundarylessManifold.isInteriorPoint (fun _ => rfl) (fun s hs => ⟨(), (hpre s hs).symm⟩)
    (fun _ => hfs.mdifferentiableAt (by simp)) (ε := fun _ => ε) (fun _ => hε) hμ
  rw [Fintype.sum_unique] at hlocal
  have hrel : HomologousRel {f s₀}ᶜ
      (singularChainPush 2 axisDirection (singularChainPush 2 j z + d)) (ε • μ) := by
    rw [map_add, ← singularChainPush_comp]
    have := hlocal.add (HomologousRel.of_mem (singularChainPush_mem_singularChainsIn 2
      axisDirection (S := ⋃ l, (F.ball l).image) (T := {f s₀}ᶜ) hoff hd))
    rwa [add_zero] at this
  intro h0
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) finrank_euclideanSpace_fin
    BoundarylessManifold.isInteriorPoint hμ hε0 (hrel.symm.trans ?_)
  have hzero : cycleClass ℤ (singularChainComplexB ℤ axisComplement) 2
      ((singularChainLinearEquivFinsupp ℤ axisComplement 2).symm 0) = 0 := by
    rw [map_zero]
    exact cycleClass_zero ℤ 2
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ 0 hcyc (map_zero _)).1
    ((congrArg _ (complexChain_eq _).symm).trans (h0.trans hzero.symm))
  refine ⟨-singularChainPush 3 axisDirection a, 0, zero_mem _, ?_⟩
  rw [map_neg, singularChainBoundary_singularChainPush, ha, sub_zero, sub_zero, zero_sub]

/-- **A class which is not zero and has a summand.**  In the complement of the axis the class of
the sphere about the axis is not zero; and in each lasagna algebra with a dot in which the empty
surface is not zero, the sphere with a dot is not zero in the summand of this class. -/
theorem exists_classPiece_ne_bot :
    ∃ x : (singularHomologyB ℤ 2).obj (TopCat.of axisComplement), x ≠ 0 ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
        (d : A.space roundUnknot (0, (N : ℤ) - 1)), A.IsDot d → A.unitClass ≠ 0 →
        SkeinModule.classPiece ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
          A x ≠ ⊥ := by
  obtain ⟨E, F, hE, htop, hball, hcar⟩ := exists_filling_axisComplement
  obtain ⟨x, hx⟩ := F.exists_hasClass
  refine ⟨x, ne_zero_of_hasClass_axisComplement (fun p hp => ?_) ?_ (fun i p hp => ?_) hx,
    fun {R} _ {N} A d hd hA hbot => ?_⟩
  · have h1 : p.1.val ∈ E.surface.carrier := hcar ▸ ⟨p, hp, rfl⟩
    exact (hE.2.subset h1).1
  · rw [← hcar] at htop
    exact htop
  · obtain rfl := Subsingleton.elim 0 i
    obtain ⟨q, hq, rfl⟩ := hp
    rw [(hball q hq).2]
    exact (hball q hq).1
  have hj : IsUnitBall (Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) :=
    ⟨inferInstance, Manifold.ClosedBall.contMDiff_val, fun x y h => Manifold.ClosedBall.ext h,
      Subtype.range_coe, Manifold.ClosedBall.preserves_val⟩
  let i : C(axisComplement, Manifold.ClosedBall 4) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ i := contMDiff_subtype_val
  have hor : ∀ p ∈ (𝓡∂ 4).interior axisComplement,
      ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement).PreservesAt
        (Manifold.ClosedBall.orientation 4) i p := fun p _ =>
    Manifold.Orientation.restrictOpens_preserves _ _ p
  have hint : ∀ p ∈ (𝓡∂ 4).interior axisComplement, (𝓡∂ 4).IsInteriorPoint (i p) := fun p hp =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 hp
  obtain ⟨Φ, hΦ, -, -⟩ := SkeinModule.exists_linearMap_classPiece_of_embedding (A := A) i
    hi.contMDiffOn Subtype.val_injective.injOn hor hint
  obtain ⟨G, hG, -, -⟩ := F.exists_image_of_subset (o' := Manifold.ClosedBall.orientation 4)
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)) hi.contMDiffOn Subtype.val_injective.injOn hor hint
    F.support_subset_interior
  have hbd : (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)).IsMappedTo
      Manifold.ClosedBall.val (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩
  have hT : emptySphereLink.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p : EuclideanSpace ℝ (Fin 4)))
      (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
    ⟨by simp [OrientedFramedLink.empty], by simp [OrientedFramedLink.empty]⟩
  obtain ⟨D, hD⟩ := hj.exists_diagram hbd hT G
  obtain ⟨Ψ, hΨ⟩ := hj.exists_evaluationMap hbd hT A
  obtain ⟨D', hb, hs, hval⟩ := A.exists_renamed D (Equiv.ofUnique Unit (Fin 1))
    (L' := fun _ => roundUnknot) fun _ => rfl
  have hball' : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D'.ball ()).toFun p = (E.ball ()).toFun p := fun p hp => by
    rw [hb, hD.1 _ p hp, hG.1 _ p hp]
    exact (hball p hp).2
  have hcap : D'.IsCap := by
    have h1 : D'.surface.carrier = E.surface.carrier := by
      rw [hs, ← hD.2.1, ← hG.2.1, image_image, ← hcar]
      rfl
    have h2 : ∀ S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D'.ball ()).toFun '' S = (E.ball ()).toFun '' S := fun S hS =>
      image_congr fun p hp => hball' p (hS hp)
    have h3 := hE
    unfold Diagram.IsCap at h3 ⊢
    simp only [h1, h2 _ subset_rfl, h2 _ ball_subset_closedBall,
      h2 flatDisc fun p hp => mem_closedBall_zero_iff.2 hp.1]
    exact h3
  have hmem : (SkeinModule.mk ⟨1, fun _ => roundUnknot, F, fun _ => (0, (N : ℤ) - 1), fun _ => d⟩ :
      SkeinModule A _ _) ∈ SkeinModule.classPiece
        ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement) A x :=
    Submodule.subset_span ⟨_, hx, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := hΦ ⟨1, fun _ => roundUnknot, F, fun _ => (0, (N : ℤ) - 1), fun _ => d⟩ G hG
  rw [hmem, map_zero] at h1
  have h2 := hΨ G D hD (fun _ => (0, (N : ℤ) - 1)) fun _ => d
  rw [← h1, map_zero] at h2
  have h3 := hval (fun _ => (0, (N : ℤ) - 1)) (fun _ => d) (fun _ => (0, (N : ℤ) - 1)) (fun _ => d)
    (fun _ => rfl) (fun _ => HEq.rfl) fun i j h => (h.ne (Subsingleton.elim i j)).elim
  exact hA ((A.of_evaluate_noBalls Diagram.noBalls Diagram.noBalls_carrier).symm.trans
    ((hd D' hcap Diagram.noBalls Diagram.noBalls_carrier).symm.trans (h3.trans h2.symm)))

/-- **The case of `KhR₂`.**  In the complement of the axis some class is not zero and has, for each
lasagna algebra of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero, a summand
which is not zero. -/
theorem exists_classPiece_ne_bot_of_isKhRTwo :
    ∃ x : (singularHomologyB ℤ 2).obj (TopCat.of axisComplement), x ≠ 0 ∧
      ∀ {k : Type} [Field k] [CharZero k] (A : Theory.{0} k 2), A.IsKhRTwo →
        SkeinModule.classPiece ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
          A x ≠ ⊥ := by
  obtain ⟨x, hx, h⟩ := exists_classPiece_ne_bot
  refine ⟨x, hx, fun A hA => ?_⟩
  obtain ⟨d, hd⟩ := Theory.exists_isDot_of_isKhRTwo hA
  exact h A d hd (Theory.unitClass_ne_zero_of_isKhRTwo hA)

/-- **The case of `KhR_N`.**  In the complement of the axis some class is not zero and has, for
each `N ≥ 1` and each lasagna algebra of `gl_N` foam homology over a field, a summand which is not
zero. -/
theorem exists_classPiece_ne_bot_of_isFoamKhRAlgebra :
    ∃ x : (singularHomologyB ℤ 2).obj (TopCat.of axisComplement), x ≠ 0 ∧
      ∀ {k : Type} [Field k] {N : ℕ}, 0 < N → ∀ A : Theory.{0} k N, FoamCat.IsFoamKhRAlgebra A →
        SkeinModule.classPiece ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
          A x ≠ ⊥ := by
  obtain ⟨x, hx, h⟩ := exists_classPiece_ne_bot
  refine ⟨x, hx, fun {k} _ {N} hN A hA => ?_⟩
  obtain ⟨d, hd⟩ := Theory.exists_isDot_of_isFoamKhRAlgebra hN hA
  have h1 := KhovanovStudies.EmptyLink.finrank_space hA (0, 0)
  rw [if_pos rfl] at h1
  have : Nontrivial (A.space emptySphereLink (0, 0)) :=
    nontrivial_of_finrank_pos (R := k) (h1.symm ▸ one_pos)
  obtain ⟨y, hy⟩ := exists_ne (0 : A.space emptySphereLink (0, 0))
  exact h A d hd (A.unitClass_ne_zero hy)

end Lasagna

end
