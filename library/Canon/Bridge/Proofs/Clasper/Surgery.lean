/-
Surgery along framed solid tori in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique

/-!
# Surgery along framed solid tori in the two parts of the library

A tube `T : Knot.Tube L` of a link, read on the circle component by component
(`Knot.Tube.circleTube`), is a framed link `Canon.IsFramedLinkTubes`.  Surgery with coefficient
`0 / 1` along `T` (`Manifold3.IsOrientedDehnSurgery`, which `Clasper.IsTubeSurgery` is made of)
and surgery on that framed link (`Canon.IsFramedSurgery`) have the same results.

## Main results

* `Knot.Tube.isFramedLinkTubes_circleTube`: the circle form of a tube is a framed link.
* `Canon.IsFramedLinkTubes.exists_tube`: every framed link is the circle form of a tube.
* `Manifold3.isOrientedDehnSurgery_of_isFramedSurgeryGluing`: a surgery on the framed link is a
  surgery along the tube.
* `Clasper.IsTubeSurgery.isFramedSurgery`, `Clasper.isTubeSurgery_of_isFramedSurgery`: the
  surgeries of the two parts of the library have the same results.
-/

noncomputable section

open Module Set Topology Metric Filter
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core circle of the circle form of a tube is the component of the link. -/
theorem coreCircle_circleTube (T : Tube L) (i : Fin n) :
    Canon.coreCircle (T.circleTube i) = range (L i) :=
  T.range_circleTube_core i

/-- An orientation preserving tube is a framed link on the circle. -/
theorem isFramedLinkTubes_circleTube (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) : Canon.IsFramedLinkTubes o.toOther T.circleTube where
  tube i := by
    rw [T.coreCircle_circleTube i]
    exact T.isOrientedTube_circleTube hT i
  disjoint _ _ h := T.disjoint_range_circleTube h
  finite := inferInstance

omit [IsManifold (𝓡 3) ∞ M] in
/-- The cores of the circle form make up the link. -/
theorem iUnion_coreCircle_circleTube (T : Tube L) :
    (⋃ i, Canon.coreCircle (T.circleTube i)) = L.carrier := by
  simp only [coreCircle_circleTube, Link.carrier]

end Knot.Tube

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The new solid torus of a surgery on framed tubes, run backwards and read on `ℝ × ℂ`. -/
def reversedCover (σ : Circle × ℂ → N) (p : ℝ × ℂ) : N :=
  σ (Circle.exp (-p.1), p.2)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Reading a new solid torus backwards on `ℝ × ℂ` gives a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_reversedCover {σ : Circle × ℂ → N}
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (reversedCover σ) p := by
  have hn : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) p.1 :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1
  have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (-t)) p.1 :=
    hn.comp (𝓡 1) Circle (Knot.isLocalDiffeomorphAt_circleExp (-p.1))
  have hp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map (fun t : ℝ => Circle.exp (-t)) id) p :=
    hc.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)
  have h := hp.comp (𝓡 3) N (hσ _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- **Surgery on the framed link of a tube is surgery along the tube.** -/
theorem isOrientedDehnSurgery_of_isFramedSurgeryGluing [T2Space N] (T : Knot.Tube L)
    (hT : T.PreservesOrientation oM) {σ : Fin n → Circle × ℂ → N} {ψ : M → N}
    (g : Canon.IsFramedSurgeryGluing oM.toOther oN.toOther T.circleTube σ ψ) :
    IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN := by
  have hU : (⋃ i, Canon.coreCircle (T.circleTube i)) = L.carrier := T.iUnion_coreCircle_circleTube
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ L.carrierᶜ := hU ▸ g.contMDiffOn
  have hor : ∀ p ∈ L.carrierᶜ, oM.PreservesAt oN ψ p := fun p hp =>
    (oM.preservesAt_iff_other oN ψ p).2
      (g.orientation p fun i hi => hp (hU ▸ mem_iUnion.2 ⟨i, hi⟩))
  set S := surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0) with hS
  have hST : ∀ i (t u θ : ℝ), S (T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T i (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
    Clasper.TubeSurgery.surgeryMap_exchange_apply T
  have hSmem : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 → S (T i q) ∈ L.carrierᶜ := by
    intro i q hq
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hq
    have hq' : q = (q.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hw.symm
    rw [hq', hST]
    exact T.mem_complement i _ (Complex.exp_ne_zero _)
  have hkey : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 → reversedCover (σ i) q = ψ (S (T i q)) := by
    intro i q hq
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq hq
    have hq' : q = (q.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hw.symm
    rw [hq', hST, ← T.circleTube_exp, g.gluing i _ _ (Complex.exp_ne_zero _)]
    refine congrArg (σ i) (Prod.ext (Circle.ext ?_) ?_)
    · have hn : ‖Complex.exp ((u : ℂ) + ((-q.1 : ℝ) : ℂ) * Complex.I)‖ = Real.exp u := by
        rw [Complex.norm_exp]
        simp
      have h := Complex.norm_mul_exp_arg_mul_I
        (Complex.exp ((u : ℂ) + ((-q.1 : ℝ) : ℂ) * Complex.I))
      rw [hn, Complex.exp_add, ← Complex.ofReal_exp,
        mul_right_inj' (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero u))] at h
      simp only [Canon.exchangeCircles, Circle.coe_exp]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
      exact h.symm
    · simp only [Canon.exchangeCircles, Circle.coe_exp]
      rw [Complex.norm_exp, Complex.exp_add, ← Complex.ofReal_exp]
      simp
  refine Clasper.TubeSurgery.isOrientedDehnSurgery_of_exchange T hT hsm (hU ▸ g.injOn) hor
    (ν := fun i => reversedCover (σ i))
    (fun i q _ => (isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i)
      q).contMDiffAt.contMDiffWithinAt) (fun i q _ => ?_) ?_ fun i t φ r hr => ?_
  · have h0 : ((0 : ℝ), ((1 / 2 : ℝ) : ℂ)).2 ≠ 0 := by norm_num
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i) x)
      (mem_univ ((0 : ℝ), ((1 / 2 : ℝ) : ℂ))) ?_ (mem_univ q)
    set x : ℝ × ℂ := ((0 : ℝ), ((1 / 2 : ℝ) : ℂ))
    obtain ⟨u, θ, hw⟩ := SurgeryData.exists_exp_eq h0
    have hx : x = expCoord (x.1, (u : ℂ) + (θ : ℂ) * Complex.I) := Prod.ext rfl hw.symm
    have hS1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ S (T i x) := by
      rw [hx]; exact contMDiffAt_surgeryMap T _ _ _ _ i _
    have hS2 : oM.PreservesAt oM S (T i x) := by
      rw [hx]; exact preservesAt_surgeryMap T hT (fun _ => by norm_num) i _
    have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x :=
      (T.contMDiff_self i x).mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) S (T i x) := hS1.mdifferentiableAt (by simp)
    have d3 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (S (T i x)) :=
      (hsm.contMDiffAt (L.isClosed_carrier.isOpen_compl.mem_nhds
        (hSmem i x h0))).mdifferentiableAt (by simp)
    have p1 := Manifold.Orientation.PreservesAt.comp (g := S) (f := T i) hS2 (hT i x) d2 d1
    have p2 := Manifold.Orientation.PreservesAt.comp (g := ψ) (f := S ∘ T i)
      (hor _ (hSmem i x h0)) p1 d3 (d2.comp x d1)
    refine p2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0] with y hy
      using (hkey i y hy).symm
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : ∃ i, y ∈ Canon.coreCircle (σ i)
    · obtain ⟨i, z, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0),
        ⟨mem_univ _, mem_ball_self one_pos⟩, by simp [reversedCover, Circle.exp_arg]⟩)
    · have h : y ∈ ψ '' (⋃ i, Canon.coreCircle (T.circleTube i))ᶜ := by
        rw [g.image_compl]
        simpa using hy
      exact Or.inl (hU ▸ h)
  · rw [← T.circleTube_exp, g.gluing i _ _
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _))]
    refine congrArg (σ i) (Prod.ext (Circle.ext ?_) ?_)
    · have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
        simp [Complex.norm_exp, abs_of_pos hr.1]
      have h := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      rw [hn, mul_right_inj' (Complex.ofReal_ne_zero.2 hr.1.ne')] at h
      simp only [Canon.exchangeCircles, Circle.coe_exp, neg_neg]
      exact h
    · simp [Canon.exchangeCircles, Complex.norm_exp, abs_of_pos hr.1]

end Manifold3

/-- A solid torus on the circle, read on `ℝ × ℂ` with the angle of period `2π`. -/
def Canon.solidTorusCover {M : Type*} (τ : Circle × ℂ → M) (p : ℝ × ℂ) : M :=
  τ (Circle.exp p.1, p.2)

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A framed link on the circle is the circle form of an orientation preserving tube of a link. -/
theorem IsFramedLinkTubes.exists_tube {n : ℕ} {τ : Fin n → Circle × ℂ → M}
    (h : IsFramedLinkTubes o.toOther τ) :
    ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), T.PreservesOrientation o ∧
      (∀ i, T i = solidTorusCover (τ i)) ∧ T.circleTube = τ := by
  have hloc : ∀ i p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (solidTorusCover (τ i)) p := fun i p =>
    ((Knot.isLocalDiffeomorphAt_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp (𝓡 3) M
        (f := Prod.map Circle.exp id) ((h.tube i).isLocalDiffeomorph _)
  have hd : ∀ i p, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (solidTorusCover (τ i)) p) := fun i p =>
    ((hloc i p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hinj : ∀ i j s t w w', solidTorusCover (τ i) (s, w) = solidTorusCover (τ j) (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t w w' e
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) (mem_range_self (Circle.exp s, w))
        ⟨(Circle.exp t, w'), e.symm⟩
    subst hij
    have e' := (h.tube i).isOpenEmbedding.injective e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
    exact ⟨rfl, congrArg Prod.snd e', k, by linarith⟩
  have hinc : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun s : ℝ => (s, (0 : ℂ))) t := fun t =>
    contDiffAt_id.prodMk contDiffAt_const
  have hloc' : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (solidTorusCover (τ i)) p := fun i p => by
    have h' := hloc i p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  let L : Knot.Link (𝓡 3) M n :=
    { toFun := fun i t => solidTorusCover (τ i) (t, 0)
      contMDiff' := fun i t => ((hloc' i (t, 0)).contMDiffAt.comp
        (f := fun s : ℝ => (s, (0 : ℂ))) t (hinc t).contMDiffAt :)
      periodic' := fun i t => congrArg (τ i) (Prod.ext (Circle.periodic_exp t) rfl)
      mfderiv_ne_zero' := fun i t h0 => by
        have hc := mfderiv_comp t ((hloc' i (t, 0)).mdifferentiableAt (by simp))
          ((hinc t).contMDiffAt.mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv (f := fun s : ℝ => (s, (0 : ℂ))),
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℂ))).hasFDerivAt.fderiv] at hc
        have h1 := (DFunLike.congr_fun hc (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ))
        have h2 := ((hloc' i (t, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
          (h1.trans (map_zero ((hloc' i (t, 0)).mfderivToContinuousLinearEquiv (by simp))).symm)
        have h3 : ((1 : ℝ) • ((1 : ℝ), (0 : ℂ))) = 0 := h2
        exact one_ne_zero (α := ℝ) (by simpa using congrArg Prod.fst h3)
      injective' := fun i j s t e => ⟨(hinj i j s t 0 0 e).1, (hinj i j s t 0 0 e).2.2⟩ }
  let T : Knot.Tube L :=
    { toFun := fun i => solidTorusCover (τ i)
      contMDiff' := fun i p => (hloc i p).contMDiffAt
      periodic' := fun i t w => congrArg (τ i) (Prod.ext (Circle.periodic_exp t) rfl)
      mfderiv_injective' := hd
      injective' := hinj
      core' := fun i t => rfl }
  have hT : T.circleTube = τ := funext fun i => funext fun p => by
    show τ i (Circle.exp (Complex.arg (p.1 : ℂ)), p.2) = τ i p
    rw [Circle.exp_arg]
  refine ⟨L, T, fun i => ?_, fun i => rfl, hT⟩
  obtain ho | hneg := T.preserves_or_preserves_neg i o Manifold3.stdOrientationRealComplex
  · exact ho
  exfalso
  -- the frames of the circle form would be positive for both orientations
  obtain ⟨_, hfr⟩ := (h.tube i).orientation 0
  obtain ⟨L₁, T₁, hT₁⟩ := Clasper.exists_tube_comp T
    ⟨fun _ : Fin 1 => i, fun a b _ => Subsingleton.elim a b⟩ (j := id) (V := univ)
    (fun _ _ => mem_univ _) (fun _ _ => contMDiffAt_id) (injOn_id _)
    fun _ _ => by rw [mfderiv_id]; exact fun _ _ e => e
  have hT₁' : T₁.PreservesOrientation (-o) := fun k => by rw [hT₁ k]; exact hneg
  obtain ⟨_, hfr'⟩ := (T₁.isOrientedTube_circleTube hT₁' 0).orientation 0
  have e : T₁.circleTube 0 = τ i := by
    funext p
    show T₁ 0 (_, p.2) = _
    rw [hT₁]
    exact congrFun (congrFun hT i) p
  rw [e] at hfr'
  exact hfr.not_neg hfr'

end Canon

namespace Manifold3

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **Surgery along a tube is surgery on its framed link.**  Some surgery on the framed link
exists; it is a surgery along the tube, and two surgeries along one tube differ by a
diffeomorphism. -/
theorem isFramedSurgery_of_isOrientedDehnSurgery (T : Knot.Tube L)
    (h : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN) :
    Canon.IsFramedSurgery oM.toOther oN.toOther T.circleTube := by
  obtain ⟨N', _, _, _, _, _, o', σ, ψ, g, -⟩ :=
    (T.isFramedLinkTubes_circleTube h.2.1).exists_gluing
  have h' := isOrientedDehnSurgery_of_isFramedSurgeryGluing (oN := Manifold.Orientation.ofOther o')
    T h.2.1 g
  obtain ⟨D, hD⟩ := Clasper.IsTubeSurgery.diffeomorphic
    (κ := fun i => T i) ⟨n, Equiv.refl _, L, T, fun _ => rfl, h'⟩
    ⟨n, Equiv.refl _, L, T, fun _ => rfl, h⟩
  exact ⟨_, _, g.postcomp_diffeomorph D
    (((Manifold.Orientation.ofOther o').preserves_toOther_iff oN D).2 hD)⟩

end Manifold3

namespace Clasper

/-- The circle form of a family of solid tori read on `ℝ × ℂ`. -/
def tubeCircleForm {M : Type*} {ι : Type*} (κ : ι → ℝ × ℂ → M) (i : ι) (p : Circle × ℂ) : M :=
  κ i (Complex.arg (p.1 : ℂ), p.2)

/-- A result of surgery along solid tori is a result of surgery on the framed link of their
circle forms. -/
theorem IsTubeSurgery.isFramedSurgery {M N : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {ι : Type*}
    {κ : ι → ℝ × ℂ → M} (h : IsTubeSurgery oM κ oN) :
    Canon.IsFramedSurgery oM.toOther oN.toOther (tubeCircleForm κ) := by
  obtain ⟨c, e, L, T, hT, hS⟩ := h
  have h' := (Manifold3.isFramedSurgery_of_isOrientedDehnSurgery T hS).reindex e.symm
  have he : T.circleTube ∘ e.symm = tubeCircleForm κ := funext fun i => funext fun p => by
    show T (e.symm i) (_, p.2) = κ i (_, p.2)
    rw [hT, e.apply_symm_apply]
  rwa [he] at h'

/-- A result of surgery on a framed link is a result of surgery along its solid tori read on
`ℝ × ℂ`. -/
theorem isTubeSurgery_of_isFramedSurgery {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {ι : Type*}
    {τ : ι → Circle × ℂ → M} (h : Canon.IsFramedSurgery oM.toOther oN.toOther τ) :
    IsTubeSurgery oM (fun i => Canon.solidTorusCover (τ i)) oN := by
  obtain ⟨σ, ψ, g⟩ := h
  have := g.link.finite
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have g' := g.reindex e.symm
  obtain ⟨L, T, hTo, hTe, hTc⟩ := g'.link.exists_tube
  refine ⟨c, e.symm, L, T, fun j => hTe j, ?_⟩
  rw [← hTc] at g'
  exact Manifold3.isOrientedDehnSurgery_of_isFramedSurgeryGluing T hTo g'

end Clasper
