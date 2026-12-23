/-
Mapping cylinders are invariant under isotopies of the diffeomorphism.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.GluingClass
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Mapping cylinders and isotopies

A decorated cobordism which is a mapping cylinder of a diffeomorphism `f` of decorated surfaces
is a mapping cylinder of every diffeomorphism `k ∘ f` where `k` is the end of a smooth ambient
isotopy of the target which fixes the marked points with the rays of their tangent vectors, and
either fixes the base points or lives on a surface with the zero class.  The new identification
with the cylinder is the old one followed by the track of the isotopy, slowed down so that it is
constant near the two ends.

## Main results

* `AlgebraicTopology.relativeCohomology.map_eq_of_homotopyRel`: two maps of pairs joined by a
  homotopy which does not move the points of the subspace pull back classes of degree one alike.
* `Manifold.exists_trackDiffeomorph`: the track of a smooth family of diffeomorphisms of a
  manifold without boundary is a diffeomorphism of the product with the real line.
* `CGP.DecoratedCobordism.IsMappingCylinder.exists_isotopy_projection`: the projection of the
  new cylinder, joined to the old one, for an isotopy which may move the base points; with the
  class read through it the cobordism is a mapping cylinder of the new diffeomorphism.
* `CGP.DecoratedCobordism.IsMappingCylinder.trans_isotopy`: the invariance.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace AlgebraicTopology

/-- Two maps of pairs joined by a homotopy which keeps every point of the subspace at its image
pull back the classes of the first relative cohomology alike. -/
theorem relativeCohomology.map_eq_of_homotopyRel {R : Type*} [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Type*} [AddCommGroup A] [Module R A]
    {S : Set X} {T : Set Y} {f g : C(X, Y)} (hf : MapsTo f S T) (hg : MapsTo g S T)
    (K : ContinuousMap.HomotopyRel f g S) (c : relativeCohomology R Y A T 1) :
    relativeCohomology.map R A 1 f hf c = relativeCohomology.map R A 1 g hg c := by
  refine eq_of_evalLoop_of_evalPath S _ _ (fun x γ => ?_) fun x y hx hy γ => ?_
  · rw [evalLoop_map, evalLoop_map]
    refine evalLoop_eq_of_freeHomotopy T
      ⟨fun p : unitInterval × unitInterval => K (p.1, γ p.2), by fun_prop⟩ (fun u => ?_) _ _
      (fun s => ?_) (fun s => ?_) c
    · show K (u, γ 0) = K (u, γ 1)
      rw [γ.source, γ.target]
    · exact (K.apply_zero (γ s)).symm
    · exact (K.apply_one (γ s)).symm
  · rw [evalPath_map, evalPath_map]
    have h0 : g x = f x := ((K.apply_one x).symm.trans (K.eq_fst 1 hx))
    have h1 : g y = f y := ((K.apply_one y).symm.trans (K.eq_fst 1 hy))
    have hhom : (γ.map f.continuous).Homotopic
        ((γ.map g.continuous).cast h0.symm h1.symm) := by
      refine ⟨⟨⟨⟨fun p : unitInterval × unitInterval => K (p.1, γ p.2), by fun_prop⟩,
        fun s => K.apply_zero (γ s), fun s => K.apply_one (γ s)⟩, fun u s hs => ?_⟩⟩
      rcases hs with rfl | rfl
      · show K (u, γ 0) = f (γ 0)
        rw [γ.source]
        exact K.eq_fst u hx
      · show K (u, γ 1) = f (γ 1)
        rw [γ.target]
        exact K.eq_fst u hy
    refine Eq.trans ?_ (evalPath_congr R A T (hf hx) (hf hy) (hg hx) (hg hy)
      ((γ.map g.continuous).cast h0.symm h1.symm) (γ.map g.continuous) (fun _ => rfl) c)
    induction c using Submodule.Quotient.induction_on with
    | H φ =>
      exact SingularCochain.map_ofPath_eq_of_homotopic (relativeCocycles_mem_oneCocycles T φ)
        hhom

end AlgebraicTopology

namespace Manifold

/-- The **track** of a smooth family `H` of diffeomorphisms of a manifold without boundary, the
map `(t, x) ↦ (t, H t x)`, is a diffeomorphism of the product with the real line; in particular
the inverse diffeomorphisms depend smoothly on the parameter. -/
theorem exists_trackDiffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (F : ℝ → N ≃ₘ^∞⟮I, I⟯ N)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × N => F p.1 p.2) :
    ∃ G : (ℝ × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × N),
      (∀ p, G p = (p.1, F p.1 p.2)) ∧ ∀ p, G.symm p = (p.1, (F p.1).symm p.2) := by
  let g : ℝ × N → ℝ × N := fun p => (p.1, F p.1 p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g := contMDiff_fst.prodMk hF
  have hd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ g p := by
    intro p
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hg q) ?_
    refine bijective_mfderiv_of_injective ((injective_mfderiv_iff_of_fst_eq
      (hg.mdifferentiable (by simp) p) fun _ => rfl).2 ?_)
    exact ((F p.1).mfderivToContinuousLinearEquiv (by simp) p.2).injective
  have hbij : Bijective g := by
    refine ⟨fun p q h => ?_, fun q => ⟨(q.1, (F q.1).symm q.2),
      Prod.ext rfl ((F q.1).apply_symm_apply q.2)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ((F p.1).injective (h2.trans ?_))
    change F q.1 q.2 = F p.1 q.2
    rw [h1]
  let G := IsLocalDiffeomorph.diffeomorphOfBijective hd hbij
  refine ⟨G, fun p => rfl, fun p => G.injective ((G.apply_symm_apply p).trans ?_)⟩
  exact (Prod.ext rfl ((F p.1).apply_symm_apply p.2).symm : p = (p.1, F p.1 ((F p.1).symm p.2)))

end Manifold

namespace CGP

open AlgebraicTopology BordismB

/-- The profile of an isotopy along the unit interval: `1` near `0` and `0` near `1`. -/
def isotopyTime (t : ℝ) : ℝ := Real.smoothTransition (2 - 3 * t)

/-- The profile of an isotopy is smooth. -/
theorem contDiff_isotopyTime : ContDiff ℝ ∞ isotopyTime :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The profile of an isotopy is `1` up to the height `1/3`. -/
theorem isotopyTime_of_le {t : ℝ} (h : t ≤ 1 / 3) : isotopyTime t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile of an isotopy is `0` from the height `2/3` on. -/
theorem isotopyTime_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : isotopyTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A diffeomorphism of the cylinder `[0, 1] × N` which is the identity near the end `{1} × N`
preserves the product orientation. -/
theorem preserves_prod_of_eq_self_near_one {m : ℕ} (N : ClosedOrientedManifold m)
    (Ψ : (Icc (0 : ℝ) 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (Icc (0 : ℝ) 1 × N.carrier))
    {a : ℝ} (ha : a < 1) (h : ∀ p : Icc (0 : ℝ) 1 × N.carrier, a < (p.1 : ℝ) → Ψ p = p) :
    ((Manifold.Orientation.icc 0 1).prod N.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod N.orientation) Ψ := by
  intro w
  have h₁ : ((Manifold.Orientation.icc 0 1).prod N.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod N.orientation) Ψ (⟨1, by simp⟩, w.2) := by
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : Icc (0 : ℝ) 1 × N.carrier | a < (p.1 : ℝ)} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    filter_upwards [hopen.mem_nhds (show a < (1 : ℝ) from ha)] with p hp
    exact (h p hp).symm
  have hg : Continuous fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, w.2) : Icc (0 : ℝ) 1 × N.carrier) :=
    Continuous.prodMk continuous_projIcc continuous_const
  have hU : IsPreconnected ((fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, w.2) : Icc (0 : ℝ) 1 × N.carrier)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hg.continuousOn
  refine h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => Ψ.isLocalDiffeomorph y) ?_ ?_
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Prod.ext (Subtype.ext (by simp)) rfl⟩
  · exact ⟨(w.1 : ℝ), w.1.2, Prod.ext (projIcc_val zero_le_one w.1) rfl⟩

/-- A smooth family of diffeomorphisms of a closed surface which starts at the identity gives a
diffeomorphism of the cylinder over it which preserves the levels and the orientation, is the
identity near the top, and acts by the end of the family near the bottom. -/
theorem exists_cylinderTrack {m : ℕ} (N : ClosedOrientedManifold m)
    (H : ℝ → N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × N.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) :
    ∃ Φ : (Icc (0 : ℝ) 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
        (Icc (0 : ℝ) 1 × N.carrier),
      (∀ p, Φ p = (p.1, H (isotopyTime p.1) p.2)) ∧
      (∀ p, Φ.symm p = (p.1, (H (isotopyTime p.1)).symm p.2)) ∧
      ((Manifold.Orientation.icc 0 1).prod N.orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod N.orientation) Φ := by
  obtain ⟨G, hG, hGs⟩ := Manifold.exists_trackDiffeomorph H hH
  have hι : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      fun p : Icc (0 : ℝ) 1 × N.carrier => (isotopyTime p.1, p.2) :=
    ((contDiff_isotopyTime.contMDiff.comp contMDiff_subtypeVal_Icc).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hto : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m) ∞
      fun p : Icc (0 : ℝ) 1 × N.carrier => H (isotopyTime p.1) p.2 := hH.comp hι
  have hinv : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m) ∞
      fun p : Icc (0 : ℝ) 1 × N.carrier => (H (isotopyTime p.1)).symm p.2 :=
    ((contMDiff_snd.comp G.symm.contMDiff).comp hι).congr fun p =>
      (congrArg Prod.snd (hGs (isotopyTime p.1, p.2))).symm
  let Φ : (Icc (0 : ℝ) 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (Icc (0 : ℝ) 1 × N.carrier) :=
    { toFun := fun p => (p.1, H (isotopyTime p.1) p.2)
      invFun := fun p => (p.1, (H (isotopyTime p.1)).symm p.2)
      left_inv := fun p => Prod.ext rfl ((H _).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((H _).apply_symm_apply p.2)
      contMDiff_toFun := contMDiff_fst.prodMk hto
      contMDiff_invFun := contMDiff_fst.prodMk hinv }
  refine ⟨Φ, fun p => rfl, fun p => rfl,
    preserves_prod_of_eq_self_near_one N Φ (a := 2 / 3) (by norm_num) fun p hp => ?_⟩
  exact Prod.ext rfl ((congrArg (fun s => H s p.2) (isotopyTime_of_ge hp.le)).trans (h0 p.2))

/-- The figure of the vertical ribbons does not change when the cylinder is read through the
track of a family of diffeomorphisms which fix the marked points with the rays of their tangent
vectors: the velocities of the ribbons are the same, and the framings are positive multiples. -/
theorem verticalFigure_trans_track {r : ℕ} (S : DecoratedSurface r) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (ψ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × S.surface.carrier))
    (H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hfix : ∀ t, ∀ p ∈ S.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (χ : Icc (0 : ℝ) 1 × S.surface.carrier → X)
    (hχ : ∀ t x, χ (t, x) = ψ.symm (t, (H (isotopyTime t)).symm x)) :
    verticalFigure S (fun t x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
      verticalFigure S (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) := by
  have hfix' : ∀ t, ∀ p ∈ S.marks, (H t).symm p.pt = p.pt := fun t p hp =>
    (congrArg (H t).symm (hfix t p hp).symm).trans ((H t).symm_apply_apply p.pt)
  have key : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧
      χ (projIcc (0 : ℝ) 1 zero_le_one t, p.pt) =
          ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, p.pt) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => χ (projIcc (0 : ℝ) 1 zero_le_one s, p.pt)) t 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, p.pt)) t 1 ∧
      mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt (-p.vec) =
        d • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt (-p.vec) := by
    intro p hp t _
    set s := isotopyTime (projIcc (0 : ℝ) 1 zero_le_one t)
    obtain ⟨c, hc, hcv⟩ := hray s p hp
    refine ⟨c⁻¹, inv_pos.2 hc, by rw [hχ, hfix' _ p hp], ?_, ?_⟩
    · rw [show (fun u => χ (projIcc (0 : ℝ) 1 zero_le_one u, p.pt)) =
        fun u => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one u, p.pt) from
          funext fun u => by rw [hχ, hfix' _ p hp]]
      rfl
    · have hsym : mfderiv (𝓡 2) (𝓡 2) (H s).symm p.pt p.vec = c⁻¹ • p.vec := by
        have h0 : ∀ (y : S.surface.carrier) (v : TangentSpace (𝓡 2) y), y = H s p.pt →
            (v : EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) (H s) p.pt p.vec →
            (mfderiv (𝓡 2) (𝓡 2) (H s).symm y v : EuclideanSpace ℝ (Fin 2)) = p.vec := by
          rintro y v rfl rfl
          exact mfderiv_symm_apply_mfderiv (H s) p.pt p.vec
        have h1 := h0 p.pt (c • p.vec) (hfix s p hp).symm hcv.symm
        rw [map_smul] at h1
        exact (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) h1)
      have e : (fun x => χ (projIcc (0 : ℝ) 1 zero_le_one t, x)) =
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∘ (H s).symm :=
        funext fun x => hχ _ x
      have hj : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
          (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ((H s).symm p.pt) :=
        (ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
          (by simp) _
      rw [e, mfderiv_comp p.pt hj ((H s).symm.mdifferentiable (by simp) _), hfix' s p hp]
      change mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))
        p.pt (mfderiv (𝓡 2) (𝓡 2) (H s).symm p.pt (-p.vec)) = _
      have hneg : (mfderiv (𝓡 2) (𝓡 2) (H s).symm p.pt (-p.vec) : EuclideanSpace ℝ (Fin 2)) =
          c⁻¹ • (-p.vec) :=
        ((ContinuousLinearMap.map_neg _ _).trans (congrArg Neg.neg hsym)).trans
          (smul_neg c⁻¹ p.vec).symm
      exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt) hneg).trans
        (ContinuousLinearMap.map_smul _ _ _)
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd, e₁, e₂, e₃⟩ := key p hp t ht
    refine ⟨p, hp, t, ht, a, ha, b * d, mul_pos hb hd, c,
      MarkDiscs.figurePoint_ext e₁ ?_ ?_ _⟩
    · rw [e₂]
      rfl
    · rw [e₂, e₃]
      exact congrArg₂ (· + ·) (smul_smul b d _) rfl
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨d, hd, e₁, e₂, e₃⟩ := key p hp t ht
    refine ⟨p, hp, t, ht, a, ha, b / d, div_pos hb hd, c,
      MarkDiscs.figurePoint_ext e₁.symm ?_ ?_ _⟩
    · rw [e₂]
      rfl
    · rw [e₂, e₃]
      exact congrArg₂ (· + ·) ((congrArg (fun k : ℝ => k •
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x))
          p.pt (-p.vec)) (div_mul_cancel₀ b hd.ne')).symm.trans (smul_smul _ _ _).symm) rfl

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- **Mapping cylinders and isotopies which move the base points.**  Let `M` be a mapping
cylinder of `f` and let `H` be a smooth family of diffeomorphisms of the target surface with
`H 0 = id`, which fixes every marked point and the ray of its tangent vector and whose end
carries the images of the base points to base points.  The projection `ι` of the cylinder off the
graph is joined by the track of `H` to the projection `ι'` of a cylinder over `H 1 ∘ f`, and `M`
with its class changed to the pull-back of the class of the target along `ι'` is a mapping
cylinder of `H 1 ∘ f`. -/
theorem IsMappingCylinder.exists_isotopy_projection
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hM : M.IsMappingCylinder f)
    (H : ℝ → S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × S'.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (hfix : ∀ t, ∀ p ∈ S'.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S'.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (hbase : ∀ i, H 1 (f (S.base i)) ∈ range S'.base) :
    ∃ (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × S'.surface.carrier))
      (ι ι' : C(↥(M.graph.support)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ))
      (hι : MapsTo ι M.graph.basePoints (Subtype.val ⁻¹' range S'.base))
      (hι' : MapsTo ι' M.graph.basePoints (Subtype.val ⁻¹' range S'.base))
      (K : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ)),
      IsCylinderMap M.toBordismB f ψ ∧
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι S'.cohomologyClass =
        M.cohomologyClass ∧
      (∀ x, (ι x : S'.surface.carrier) = (ψ x.1).2) ∧
      (∀ x, K (0, x) = ι x) ∧ (∀ x, K (1, x) = ι' x) ∧
      (∀ u x, (K (u, x) : S'.surface.carrier) =
        H ((u : ℝ) * isotopyTime (ψ x.1).1) (ψ x.1).2) ∧
      ∀ e h_in h_out h_loop,
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' hι'
            S'.cohomologyClass = M.cohomologyClass + e →
          (M.addClass e h_in h_out h_loop).IsMappingCylinder (f.trans (H 1)) := by
  have hm := hM.image_pt_marks
  obtain ⟨ψ, hψ, hfig, ⟨ι, hι, hιv, hιc⟩, hw⟩ := hM
  have hψ' : IsCylinderMap M.toBordismB f ψ := hψ
  obtain ⟨Φ, hΦ, hΦs, hΦo⟩ := exists_cylinderTrack S'.surface H hH h0
  have hΨ : ∀ x, (ψ.trans Φ) x = ((ψ x).1, H (isotopyTime (ψ x).1) (ψ x).2) := fun x => hΦ _
  obtain ⟨ho, ε, hε, hin, hout⟩ := hψ
  have hcyl : IsCylinderMap M.toBordismB (f.trans (H 1)) (ψ.trans Φ) := by
    refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hΦo, min ε (1 / 3),
      lt_min hε (by norm_num), fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
      have h3 : ((ψ (M.toBordismB.inCollar p)).1 : ℝ) ≤ 1 / 3 := by
        rw [h1]
        have hu : 0 ≤ p.1.1 0 := p.1.2
        exact le_trans (div_le_self hu (by linarith)) (hp.le.trans (min_le_right _ _))
      rw [hΨ]
      refine ⟨h1, ?_⟩
      change H _ _ = H 1 (f p.2)
      rw [h2, isotopyTime_of_le h3]
    · obtain ⟨h1, h2⟩ := hout p (hp.trans_le (min_le_left _ _))
      have h3 : 2 / 3 ≤ ((ψ (M.toBordismB.outCollar p)).1 : ℝ) := by
        rw [h1]
        have hu : 0 ≤ p.1.1 0 := p.1.2
        have := div_le_self hu (show (1 : ℝ) ≤ 1 + 2 * p.1.1 0 by linarith)
        linarith [hp.le.trans (min_le_right ε (1 / 3))]
      rw [hΨ]
      refine ⟨h1, ?_⟩
      change H _ _ = p.2
      rw [h2, isotopyTime_of_ge h3, h0]
  have hsupp : ∀ x : M.toBordismB.carrier,
      x ∈ M.graph.support ↔ (ψ x).2 ∈ MarkedPoint.pt '' S'.marks :=
    mem_support_iff_of_isCylinderMap hψ' hfig hm
  -- the projection of the new cylinder, on the complement of the graph
  have hpt : ∀ s, ∀ y, H s y ∈ MarkedPoint.pt '' S'.marks →
      y ∈ MarkedPoint.pt '' S'.marks := by
    rintro s y ⟨q, hq, hqy⟩
    exact ⟨q, hq, (H s).injective ((hfix s q hq).trans hqy)⟩
  have hcont : Continuous fun p : unitInterval × ↥(M.graph.support)ᶜ =>
      H ((p.1 : ℝ) * isotopyTime (ψ p.2.1).1) (ψ p.2.1).2 := by
    have h1 := contDiff_isotopyTime.continuous
    exact hH.continuous.comp (by fun_prop : Continuous fun p : unitInterval ×
      ↥(M.graph.support)ᶜ => ((p.1 : ℝ) * isotopyTime (ψ p.2.1).1, (ψ p.2.1).2))
  let Kf : C(unitInterval × ↥(M.graph.support)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ) :=
    ⟨fun p => ⟨_, fun hp => p.2.2 ((hsupp _).2 (hpt _ _ hp))⟩, hcont.subtype_mk _⟩
  let ι' : C(↥(M.graph.support)ᶜ, ↥(MarkedPoint.pt '' S'.marks)ᶜ) :=
    Kf.comp ⟨fun x => (1, x), by fun_prop⟩
  have hι'v : ∀ x, (ι' x : S'.surface.carrier) = ((ψ.trans Φ) x.1).2 := fun x =>
    (congrArg (fun s => H s (ψ x.1).2) (one_mul (isotopyTime (ψ x.1).1))).trans
      (congrArg Prod.snd (hΨ x.1)).symm
  have hι' : MapsTo ι' M.graph.basePoints (Subtype.val ⁻¹' range S'.base) := by
    rintro x (⟨y, ⟨i, rfl⟩, hyx⟩ | ⟨y, ⟨i, rfl⟩, hyx⟩)
    · change (ι' x : S'.surface.carrier) ∈ range S'.base
      rw [hι'v, ← hyx, hcyl.apply_inEnd_eq]
      exact hbase i
    · change (ι' x : S'.surface.carrier) ∈ range S'.base
      rw [hι'v, ← hyx, hcyl.apply_outEnd_eq]
      exact mem_range_self i
  refine ⟨ψ, ι, ι', hι, hι', Kf, hψ', hιc, hιv, fun x => ?_, fun x => rfl, fun u x => rfl,
    fun e _ _ _ he => ⟨ψ.trans Φ, hcyl, ?_, ⟨ι', hι', hι'v, he⟩, hw⟩⟩
  · refine Subtype.ext ?_
    change H (((0 : unitInterval) : ℝ) * _) _ = (ι x : S'.surface.carrier)
    rw [Icc.coe_zero, zero_mul, h0, hιv]
  · exact hfig.trans (verticalFigure_trans_track S' ψ H hfix hray (ψ.trans Φ).symm
      fun t x => (congrArg ψ.symm (hΦs (t, x)))).symm

/-- **Mapping cylinders are invariant under isotopy.**  Let `M` be a mapping cylinder of `f` and
let `H` be a smooth family of diffeomorphisms of the target surface with `H 0 = id`, which
fixes every marked point and the ray of its tangent vector.  If `H` also fixes the base points,
or if the class of the target is zero and `H 1 ∘ f` carries base points to base points, then
`M` is a mapping cylinder of `H 1 ∘ f`. -/
theorem IsMappingCylinder.trans_isotopy
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (hM : M.IsMappingCylinder f)
    (H : ℝ → S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × S'.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (hfix : ∀ t, ∀ p ∈ S'.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S'.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (hclass : (∀ t i, H t (S'.base i) = S'.base i) ∨
      (S'.cohomologyClass = 0 ∧ ∀ i, H 1 (f (S.base i)) ∈ range S'.base)) :
    M.IsMappingCylinder (f.trans (H 1)) := by
  have hbase : ∀ i, H 1 (f (S.base i)) ∈ range S'.base := by
    rcases hclass with hb | ⟨-, hb⟩
    · intro i
      obtain ⟨ι, hι, hιf, -⟩ := hM.isPullbackOn
      obtain ⟨j, hj⟩ : (ι ⟨S.base i, S.base_notMem i⟩ : S'.surface.carrier) ∈ range S'.base :=
        hι (mem_range_self i)
      have h1 : f (S.base i) = S'.base j := ((hιf _).symm.trans hj.symm)
      exact ⟨j, ((congrArg (H 1) h1).trans (hb 1 j)).symm⟩
    · exact hb
  obtain ⟨ψ, ι, ι', hι, hι', K, -, hιc, hιv, hK0, hK1, hK, hcyl⟩ :=
    hM.exists_isotopy_projection H hH h0 hfix hray hbase
  have heq : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' hι'
      S'.cohomologyClass = M.cohomologyClass + 0 := by
    rw [add_zero, ← hιc]
    rcases hclass with hb | ⟨hz, -⟩
    · symm
      refine relativeCohomology.map_eq_of_homotopyRel hι hι' ?_ _
      exact { toContinuousMap := K
              map_zero_left := hK0
              map_one_left := hK1
              prop' := fun u x hx => Subtype.ext (by
                obtain ⟨j, hj⟩ : (ι x : S'.surface.carrier) ∈ range S'.base := hι hx
                change (K (u, x) : S'.surface.carrier) = (ι x : S'.surface.carrier)
                rw [hK, show (ψ x.1).2 = (ι x : S'.surface.carrier) from (hιv x).symm, ← hj,
                  hb]) }
    · rw [hz, map_zero, map_zero]
  have h1 := hcyl 0 (fun _ _ _ => map_zero _) (fun _ _ _ => map_zero _)
    (fun _ _ => map_zero _) heq
  simpa [addClass] using h1

end DecoratedCobordism

end CGP
