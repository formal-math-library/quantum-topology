/-
A decorated surface and the surface with the vectors of its negative points reversed.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.FramingEnds
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Reversing the vectors of the negative points

The two rules for the ends of ribbon graphs in `Canon.Lemmas.CGP.FramingEnds` differ by the
decorated surface `S.signed`, in which the vectors of the negative points of `S` are reversed.  The
two decorated surfaces are diffeomorphic, with all their decorations: half turns of small discs
around the negative points carry one to the other.

## Main results

* `CGP.exists_halfTurn_isotopy`: a half turn of a small disc, as the end of an isotopy.
* `CGP.exists_diffeomorph_signed`: the diffeomorphism from `S` to `S.signed`, and its mapping
  cylinder. -/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Function Filter

noncomputable section

namespace CGP

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotation of the plane by the angle `s π`. -/
private def rot (s : ℝ) : E2 →L[ℝ] E2 :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] E2) ∘L
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (s * Real.pi * Complex.I))) ∘L
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)

private theorem rot_apply (s : ℝ) (y : E2) : rot s y = Complex.orthonormalBasisOneI.repr
    (Complex.exp (s * Real.pi * Complex.I) * Complex.orthonormalBasisOneI.repr.symm y) :=
  rfl

private theorem rot_zero (y : E2) : rot 0 y = y := by
  rw [rot_apply, Complex.ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, one_mul,
    LinearIsometryEquiv.apply_symm_apply]

private theorem rot_one (y : E2) : rot 1 y = -y := by
  rw [rot_apply, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I, neg_one_mul, map_neg,
    LinearIsometryEquiv.apply_symm_apply]

private theorem rot_neg (s : ℝ) (y : E2) : rot s (rot (-s) y) = y := by
  have h : (s * Real.pi * Complex.I + (-s : ℝ) * Real.pi * Complex.I : ℂ) = 0 := by
    push_cast
    ring
  rw [rot_apply, rot_apply, LinearIsometryEquiv.symm_apply_apply, ← mul_assoc, ← Complex.exp_add, h,
    Complex.exp_zero, one_mul, LinearIsometryEquiv.apply_symm_apply]

private theorem bijective_rot (s : ℝ) : Bijective (rot s) :=
  ⟨fun u v h => by
    have h1 := congrArg (rot (-s)) h
    have h2 : ∀ y, rot (-s) (rot s y) = y := fun y => by simpa using rot_neg (-s) y
    rwa [h2, h2] at h1, fun v => ⟨rot (-s) v, rot_neg s v⟩⟩

private theorem contDiff_rot : ContDiff ℝ ∞ (uncurry fun (s : ℝ) (y : E2) => rot s y) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E2 => Complex.exp (p.1 * Real.pi * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const |>.mul contDiff_const).cexp
  have h2 : ContDiff ℝ ∞ fun p : ℝ × E2 => Complex.orthonormalBasisOneI.repr.symm p.2 :=
    Complex.orthonormalBasisOneI.repr.symm.contDiff.comp contDiff_snd
  exact Complex.orthonormalBasisOneI.repr.contDiff.comp (h1.mul h2)

/-- **An isotopy that ends with a half turn of the tangent plane at a point.**  It fixes the centre
of a disc, ends with a diffeomorphism that takes every tangent vector there to its opposite, and
does nothing near the points of a given finite set. -/
theorem exists_halfTurn_isotopy {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : Injective e) (hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) e z)) {Q : Set S} (hQ : Q.Finite)
    (h0 : e 0 ∉ Q) :
    ∃ H : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, o.Preserves o (H t)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ t, ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, H t y = y) ∧ (∀ t, H t (e 0) = e 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) (H 1) (e 0) v : EuclideanSpace ℝ (Fin 2)) = -v := by
  have hcont : Continuous e := hsm.continuous
  have hO : IsOpen (e ⁻¹' Qᶜ) := hQ.isClosed.isOpen_compl.preimage hcont
  let f : ℝ → E2 → E2 := fun s y => rot s y
  have hfd : ∀ s y, HasFDerivAt (f s) (rot s) y := fun s y => (rot s).hasFDerivAt
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending (K := {(0 : E2)}) (W := univ) (O := e ⁻¹' Qᶜ)
      (V := ∅) isCompact_singleton isOpen_univ (subset_univ _) (f := f)
      contDiff_rot.contDiffOn (fun y _ => rot_zero y) hO isOpen_empty (by simp) (fun s _ => by simp)
      (fun s _ y _ => by
        rw [(hfd s y).fderiv]
        exact bijective_rot s)
      (fun s _ y hy => Or.inl (by
        obtain rfl : y = 0 := hy
        simpa [f] using h0))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  let Φ : ℝ → E2 ≃ₜ E2 := fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      continuous_toFun := (hΘ.contDiff t).continuous
      continuous_invFun := (hΘ'.contDiff t).continuous }
  have hC' : C ≠ univ := fun h => noncompact_univ E2 (h ▸ hC)
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := Surface.AnnulusExtension.exists_extend_family o (P := ∅) he hsm
    hC hC' (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun z _ => hbij z) (disjoint_empty _)
    (Φ := Φ) (hΘ.1.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun t => (hΘ'.contDiff t).contMDiff) hid
  let H : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := (hF t).1.1.1
      contMDiff_invFun := (hF t).1.1.2.1 }
  have hH : ∀ t z, H t (e z) = e (Θ t z) := hFe
  have hoff : ∀ t x, x ∉ e '' C → H t x = x := fun t x hx => by
    by_cases hr : x ∈ range e
    · obtain ⟨z, rfl⟩ := hr
      rw [hH, hid t z fun hz => hx (mem_image_of_mem e hz)]
    · exact hFo t x hr
  have hΘ0 : ∀ t, Θ t =ᶠ[𝓝 0] fun y => rot (τ t) y := fun t => by
    rw [nhdsSet_singleton] at hev
    exact hev.mono fun y hy => hy t
  have hzero : ∀ t, Θ t 0 = 0 := fun t => (hΘ0 t).self_of_nhds.trans (map_zero _)
  refine ⟨H, fun t => (hF t).1.1.2.2, hFs, fun x => ?_, fun t x hx => ?_,
    fun t => by rw [hH, hzero], fun v => ?_⟩
  · by_cases hr : x ∈ range e
    · obtain ⟨z, rfl⟩ := hr
      rw [hH, hΘ.2.1]
    · exact hFo 0 x hr
  · have hcl : IsClosed (e '' C) := (hC.image hcont).isClosed
    have hxC : x ∉ e '' C := by
      rintro ⟨z, hz, rfl⟩
      exact hCO hz hx
    exact eventually_of_mem (hcl.isOpen_compl.mem_nhds hxC) fun y hy => hoff t y hy
  · obtain ⟨w, rfl⟩ := (hbij 0).2 v
    have hd : HasFDerivAt (Θ 1) (rot 1) 0 := by
      have h := (hfd (τ 1) 0).congr_of_eventuallyEq (hΘ0 1)
      rwa [hτ1] at h
    have key : ∀ z : E2, z = 0 → ∀ u : E2, (mfderiv (𝓡 2) (𝓡 2) e z u : E2) =
        (mfderiv (𝓡 2) (𝓡 2) e 0 u : E2) := by
      rintro _ rfl u
      rfl
    have h1 : (mfderiv (𝓡 2) (𝓡 2) (H 1 ∘ e) 0 w : E2) = mfderiv (𝓡 2) (𝓡 2) (e ∘ Θ 1) 0 w := by
      rw [show H 1 ∘ e = e ∘ Θ 1 from funext (hH 1)]
    have h2 := DFunLike.congr_fun (mfderiv_comp (0 : E2)
      ((H 1).mdifferentiable (by simp) (e 0)) (hsm.mdifferentiable (by simp) 0)) w
    have h3 := DFunLike.congr_fun (mfderiv_comp (0 : E2)
      (hsm.mdifferentiable (by simp) (Θ 1 0)) hd.differentiableAt.mdifferentiableAt) w
    refine h2.symm.trans (h1.trans (h3.trans ((key _ (hzero 1) _).trans ?_)))
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) e 0) (rot_one w)).trans
      (map_neg (mfderiv (𝓡 2) (𝓡 2) e 0) w)

variable {r : ℕ}

/-- Half turns of small discs around the marked points in a finite set `A`, as the end of an isotopy
that fixes the marked points and the base points. -/
private theorem exists_turns (S : DecoratedSurface r) (A : Set (MarkedPoint r S.surface))
    (hA : A.Finite) (hAS : A ⊆ S.marks) :
    ∃ H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      (∀ t, S.surface.orientation.Preserves S.surface.orientation (H t)) ∧
      Continuous (fun p : ℝ × S.surface.carrier => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ t, ∀ p ∈ S.marks, H t p.pt = p.pt) ∧ (∀ t i, H t (S.base i) = S.base i) ∧
      (∀ p ∈ A, ∀ v : E2, (mfderiv (𝓡 2) (𝓡 2) (H 1) p.pt v : E2) = -v) ∧
      ∀ p ∈ S.marks, p ∉ A → ∀ v : E2, (mfderiv (𝓡 2) (𝓡 2) (H 1) p.pt v : E2) = v := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl _ _ _, fun _ x => Manifold.Orientation.preservesAt_id _ x,
      continuous_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun p hp => hp.elim,
      fun p _ _ v => ?_⟩
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := p.pt)) v
  | @insert q A hq _ ih =>
    obtain ⟨H, ho, hc, h0, hm, hb, hneg, hpos⟩ := ih fun p hp => hAS (mem_insert_of_mem _ hp)
    have hqS : q ∈ S.marks := hAS (mem_insert _ _)
    obtain ⟨-, -, ⟨e, he, hes, heo, he0, -, -⟩, -⟩ := S.exists_loop q hqS
    have hbij : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) e z) := fun z => by
      obtain ⟨L, hL, -⟩ := heo z
      have h : ⇑L = mfderiv (𝓡 2) (𝓡 2) e z := funext hL
      exact h ▸ L.bijective
    obtain ⟨K, hKo, hKs, hK0, hKQ, hKe, hKv⟩ :=
      exists_halfTurn_isotopy S.surface.orientation he.injective hes hbij
        (Q := (MarkedPoint.pt '' S.marks \ {q.pt}) ∪ range S.base)
        (((S.finite_marks.image _).subset sdiff_subset).union (finite_range _))
        (by
          rw [he0]
          rintro (h | ⟨i, hi⟩)
          · exact h.2 rfl
          · exact S.base_notMem i ⟨q, hqS, hi.symm⟩)
    rw [he0] at hKe hKv
    have hnear : ∀ t, ∀ p ∈ S.marks, p ≠ q → ∀ᶠ y in 𝓝 p.pt, K t y = y := fun t p hp hne =>
      hKQ t _ (Or.inl ⟨⟨p, hp, rfl⟩, fun h => hne (S.injOn_pt hp hqS h)⟩)
    have hKm : ∀ t, ∀ p ∈ S.marks, K t p.pt = p.pt := fun t p hp => by
      by_cases h : p = q
      · rw [h, hKe]
      · exact (hnear t p hp h).self_of_nhds
    have hKid : ∀ p ∈ S.marks, p ≠ q → ∀ v : E2,
        (mfderiv (𝓡 2) (𝓡 2) (K 1) p.pt v : E2) = v := fun p hp hne v => by
      have h : ⇑(K 1) =ᶠ[𝓝 p.pt] id := hnear 1 p hp hne
      rw [h.mfderiv_eq, mfderiv_id]
      rfl
    have hcomp : ∀ p ∈ S.marks, ∀ v : E2, (mfderiv (𝓡 2) (𝓡 2) ((H 1).trans (K 1)) p.pt v : E2) =
        mfderiv (𝓡 2) (𝓡 2) (K 1) p.pt (mfderiv (𝓡 2) (𝓡 2) (H 1) p.pt v : E2) :=
        fun p hp v => by
      have key : ∀ x : S.surface.carrier, x = p.pt → ∀ u : E2,
          (mfderiv (𝓡 2) (𝓡 2) (K 1) x u : E2) = mfderiv (𝓡 2) (𝓡 2) (K 1) p.pt u := by
        rintro _ rfl u
        rfl
      exact (DFunLike.congr_fun (mfderiv_comp p.pt ((K 1).mdifferentiable (by simp) (H 1 p.pt))
        ((H 1).mdifferentiable (by simp) p.pt)) v).trans (key _ (hm 1 p hp) _)
    have hKHo : ∀ t, S.surface.orientation.Preserves S.surface.orientation (K t ∘ H t) := fun t =>
      Manifold.Orientation.Preserves.comp (hKo t) (ho t) ((K t).mdifferentiable (by simp))
        ((H t).mdifferentiable (by simp))
    refine ⟨fun t => (H t).trans (K t), hKHo,
      hKs.continuous.comp (continuous_fst.prodMk hc), fun x => ?_, fun t p hp => ?_, fun t i => ?_,
      ?_, fun p hp hpA v => ?_⟩
    · exact (hK0 _).trans (h0 x)
    · exact (congrArg (K t) (hm t p hp)).trans (hKm t p hp)
    · exact (congrArg (K t) (hb t i)).trans (hKQ t _ (Or.inr ⟨i, rfl⟩)).self_of_nhds
    · rintro p (rfl | hpA) v
      · rw [hcomp p hqS, hpos p hqS hq, hKv]
      · have hpS := hAS (mem_insert_of_mem _ hpA)
        rw [hcomp p hpS, hneg p hpA, hKid p hpS fun h => hq (h ▸ hpA)]
    · rw [hcomp p hp, hpos p hp fun h => hpA (mem_insert_of_mem _ h),
        hKid p hp fun h => hpA (h ▸ mem_insert _ _)]

/-- The end of an isotopy that fixes the marked points and the base points keeps the class. -/
private theorem isPullbackOn_of_isotopy (S : DecoratedSurface r)
    {H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hc : Continuous (fun p : ℝ × S.surface.carrier => H p.1 p.2)) (h0 : ∀ x, H 0 x = x)
    (hm : ∀ t, ∀ p ∈ S.marks, H t p.pt = p.pt) (hb : ∀ t i, H t (S.base i) = S.base i) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (H 1)
      S.cohomologyClass S.cohomologyClass := by
  have hP : ∀ t, ∀ x ∉ MarkedPoint.pt '' S.marks, H t x ∉ MarkedPoint.pt '' S.marks := by
    rintro t x hx ⟨p, hp, h⟩
    exact hx ⟨p, hp, (H t).injective ((hm t p hp).trans h)⟩
  let ι : C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    ⟨fun x => ⟨H 1 x, hP 1 x x.2⟩, ((H 1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hι : MapsTo ι (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := by
    rintro x ⟨i, hi⟩
    exact ⟨i, (hb 1 i).symm.trans (congrArg (H 1) hi)⟩
  refine ⟨ι, hι, fun _ => rfl, Checks.CGPState.eq_of_forall_evalLoop_eq S _ fun y γ => ?_⟩
  rw [relativeCohomology.evalLoop_map]
  let K : C(unitInterval × unitInterval, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
    ⟨fun q => ⟨H q.1 (γ q.2), hP q.1 _ (γ q.2).2⟩, by
      have h : Continuous fun q : unitInterval × unitInterval =>
          ((q.1 : ℝ), ((γ q.2 : ↥(MarkedPoint.pt '' S.marks)ᶜ) : S.surface.carrier)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
      exact (hc.comp h).subtype_mk _⟩
  refine (relativeCohomology.evalLoop_eq_of_freeHomotopy _ K (fun s => ?_) γ _ (fun s => ?_)
    (fun s => ?_) _).symm
  · exact Subtype.ext (congrArg (fun z : ↥(MarkedPoint.pt '' S.marks)ᶜ => H s z)
      (γ.source.trans γ.target.symm))
  · exact Subtype.ext (h0 _).symm
  · rfl

/-- **Reversing the vectors of the negative points gives a diffeomorphic decorated surface.**
There is a diffeomorphism `f` from `S` to `S.signed`, isotopic to the identity, which keeps the
orientation, the base points, the class and the Lagrangian subspace and carries the marked points
of `S`, with their vectors, to those of `S.signed`.  It has a mapping cylinder. -/
theorem exists_diffeomorph_signed [NeZero r] (S : DecoratedSurface r) :
    ∃ f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.signed.surface.carrier,
      S.surface.orientation.Preserves S.signed.surface.orientation f ∧
      (∀ i, f (S.base i) = S.signed.base i) ∧ MarkedPoint.map f '' S.marks = S.signed.marks ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
        S.cohomologyClass S.signed.cohomologyClass ∧
      S.signed.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian ∧
      ∃ M : DecoratedCobordism S S.signed, M.IsMappingCylinder f := by
  obtain ⟨H, ho, hc, h0, hm, hb, hneg, hpos⟩ := exists_turns S {p ∈ S.marks | p.positive = false}
    (S.finite_marks.subset (sep_subset _ _)) (sep_subset _ _)
  have hmap : ∀ p ∈ S.marks, (MarkedPoint.map (H 1) p : MarkedPoint r S.surface) = p.signed := by
    intro p hp
    refine MarkedPoint.ext_of (hm 1 p hp) rfl (heq_of_eq ?_) rfl rfl
    show (mfderiv (𝓡 2) (𝓡 2) (H 1) p.pt p.vec : E2) = if p.positive then p.vec else -p.vec
    cases h : p.positive
    · exact hneg p ⟨hp, h⟩ p.vec
    · exact hpos p hp (fun h' => by simp [h] at h') p.vec
  have hmarks : MarkedPoint.map (H 1) '' S.marks = S.signed.marks := image_congr hmap
  have hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (H 1)
      S.cohomologyClass S.signed.cohomologyClass := by
    have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (id : S.surface.carrier → S.surface.carrier) S.signed.cohomologyClass S.cohomologyClass :=
      ⟨.inclusion (compl_subset_compl.2 (pt_image_signed S.marks).superset), fun _ h => h,
        fun _ => rfl, rfl⟩
    exact (isPullbackOn_of_isotopy S hc h0 hm hb).trans (h.symm continuous_id (fun _ => rfl)
      (fun _ hy h' => hy ((pt_image_signed S.marks).subset h')) fun _ hy => hy)
  have hhom : (ContinuousMap.id S.surface.carrier).Homotopic ⟨H 1, (H 1).continuous⟩ :=
    ⟨⟨⟨fun q : unitInterval × S.surface.carrier => H q.1 q.2, hc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, fun x => h0 x,
      fun _ => rfl⟩⟩
  refine ⟨H 1, ho 1, hb 1, hmarks, hclass, ?_,
    DecoratedCobordism.exists_isMappingCylinder (S' := S.signed) (H 1) (ho 1)
      (fun i => ⟨i, (hb 1 i).symm⟩) hmarks hclass⟩
  show S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨H 1, (H 1).continuous⟩) = S.lagrangian
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hhom, singularCohomologyB.map_id,
    Submodule.map_id]

end CGP

end
