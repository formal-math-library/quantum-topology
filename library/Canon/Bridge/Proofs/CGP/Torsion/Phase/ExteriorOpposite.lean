/-
The degree on a chain of the opposite of a field of the exterior.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorHomologous
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Profile
import Canon.Lemmas.EulerStructure.TorusProfiles

/-!
# The opposite field on a chain in the exterior

The opposite of a field is its negative turned over on the collars.  On a chain with its rim on
the boundary tori the degrees of the two differ by the turn over on the rim.

## Main results

* `Knot.Tube.continuousOn_profileField`: profile fields continuous on a set.
* `Knot.Tube.isOppositeOn_apply_of_norm`: the fields on the collars in tube coordinates.
* `Knot.Tube.SpaceReading.degreeClass_read_opposite`: the change of the degree.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter Canon Canon.FieldDegree Manifold3.IsChargeStructure
  Manifold3.UnknotCharge

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {r R : ℝ}
  {v : ∀ x : M, TangentSpace (𝓡 3) x} {A : Set M}

/-- A family of profile fields that agree with a field continuous on a set on a shell is
continuous over the set. -/
theorem continuousOn_profileField [T2Space M] (hr : r < R) {Z : Type*} [TopologicalSpace Z]
    {F : Z → Fin n → ℝ → ℝ × ℂ} (hF : ∀ i, Continuous fun a : Z × ℝ => F a.1 i a.2)
    (hv : ContinuousOn (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) A)
    (h : ∀ z i (p : ℝ × ℂ), r < ‖p.2‖ → ‖p.2‖ < R → T i p ∈ A →
      v (T i p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (profileVec (F z i) p)) :
    ContinuousOn (fun a : Z × M =>
      (⟨a.2, profileField T R (F a.1) v a.2⟩ : TangentBundle (𝓡 3) M)) (univ ×ˢ A) := by
  rintro ⟨z, x⟩ ⟨-, hxA⟩
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < R ∧ T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    exact (T.continuousAt_profileField hF z i p hp).continuousWithinAt
  simp only [not_exists, not_and] at hx
  set K : Set M := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r)
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (T.isCompact_image_closedBall i r).isClosed
  have hxK : x ∈ Kᶜ := fun hxK => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hxK
    exact hx i p ((mem_closedBall_zero_iff.1 hp).trans_lt hr) e
  refine ((hv.comp continuousOn_snd fun a (ha : a ∈ (univ : Set Z) ×ˢ A) => ha.2) (z, x)
    ⟨trivial, hxA⟩).congr_of_eventuallyEq
    ?_ (congrArg (fun u => (⟨x, u⟩ : TangentBundle (𝓡 3) M))
      (T.profileField_of_forall_ne hx))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hxK))]
    with a haA ha
  refine congrArg (fun u => (⟨a.2, u⟩ : TangentBundle (𝓡 3) M))
    (T.profileField_eq fun i p hp e => h a.1 i p ?_ hp (e.symm ▸ haA.2))
  by_contra hle
  exact ha (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, e⟩)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A field in normal form and its opposite on the collars of the exterior.** -/
theorem isOppositeOn_apply_of_norm {u ū : ∀ x : M, TangentSpace (𝓡 3) x} {E : Set M}
    (h : IsOppositeOn (range fun j => collar T j 1) E u ū) (j : Fin n) (x : ℝ) {w : ℂ}
    (hw : ‖w‖ ∈ Icc (1 : ℝ) (3 / 2)) :
    (u (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j)
        (x, w) (0, ((-1 / (2 * ‖w‖) : ℝ) : ℂ) * w) ∧
    (ū (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j)
        (x, w) (Real.sin (π * (2 * (‖w‖ - 1))),
          ((Real.cos (π * (2 * (‖w‖ - 1))) * (-1 / (2 * ‖w‖)) : ℝ) : ℂ) * w) := by
  have hs : (2 * (‖w‖ - 1) : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hexp := Complex.norm_mul_exp_arg_mul_I w
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hw.1])
  have hp : collar T j 1 (x, Complex.arg w, 2 * (‖w‖ - 1)) = T j (x, w) := by
    simp only [collar]
    rw [show (1 + 1 * (2 * (‖w‖ - 1)) / 2 : ℝ) = ‖w‖ by ring, hexp]
  obtain ⟨hu, hū⟩ := h.1 _ ⟨j, rfl⟩ (x, Complex.arg w, 2 * (‖w‖ - 1)) hs
  dsimp only at hū
  replace hu := hu
  simp only [] at hu
  rw [hp] at hu hū
  have hpolar : polarMap 1 (1 / 2) (x, Complex.arg w, 2 * (‖w‖ - 1)) = (x, w) := by
    simp only [polarMap]
    rw [show (1 + 1 / 2 * (2 * (‖w‖ - 1)) : ℝ) = ‖w‖ by ring, hexp]
  have hd : ∀ v : ℝ × ℝ × ℝ, v.2.1 = 0 →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T j 1) (x, Complex.arg w, 2 * (‖w‖ - 1)) v :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) (x, w)
        (v.1, ((v.2.2 / (2 * ‖w‖) : ℝ) : ℂ) * w) := fun v hv => by
    rw [SphereTube.collar_eq_polar, T.mfderiv_comp_polarMap, hpolar, fderiv_polarMap]
    congr 1
    refine Prod.ext rfl ?_
    simp only [hv, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    rw [show ((v.2.2 / (2 * ‖w‖) : ℝ) : ℂ) * w = ((v.2.2 / (2 * ‖w‖) : ℝ) : ℂ) *
      ((‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I)) by rw [hexp]]
    push_cast
    field_simp
  have hu' := hu.trans (hd _ rfl)
  refine ⟨hu'.trans (by simp), ?_⟩
  set D := (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) (x, w) :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3))
  refine (hū.trans (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) =>
    Real.cos (π * (2 * (‖w‖ - 1))) • a + Real.sin (π * (2 * (‖w‖ - 1))) • b) hu'
      (hd ((1 : ℝ), 0, 0) rfl))).trans ?_
  refine ((congrArg₂ (· + ·) (D.map_smul _ _).symm (D.map_smul _ _).symm).trans
    (D.map_add _ _).symm).trans (congrArg D ?_)
  refine Prod.ext ?_ ?_
  · show Real.cos _ * (0 : ℝ) + Real.sin _ * (1 : ℝ) = _
    ring
  · show Real.cos _ • (((-1 / (2 * ‖w‖) : ℝ) : ℂ) * w) +
      Real.sin _ • (((0 / (2 * ‖w‖) : ℝ) : ℂ) * w) = _
    simp only [Complex.real_smul]
    push_cast
    ring

namespace SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
  (i : Fin S.link.numComponents) (c : Fin S.link.numComponents → ℤ)
  {u ū : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

/-- **The opposite field on the chain.** -/
theorem degreeClass_read_opposite
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    (h : IsOppositeOn (range fun j => collar T j 1) T.exterior u ū)
    (hu : IsRelativeOn (range fun j => collar T j 1) T.exterior u)
    (hū : IsRelativeOn (range fun j => collar T j 1) T.exterior ū)
    {Sc : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : Sc ∈ chainsWithin S.spaceExterior 2)
    (hSb : singularBoundary _ 1 Sc = tubeBoundary g.tubes i c (1 / 8)) :
    degreeClass (fieldPush (S.read ū) 2 Sc) -
        degreeClass (fieldPush (fun y => -S.read u y) 2 Sc) =
      g.rimArc i c (show (0 : ℝ) < 1 / 8 by norm_num) (rimVec (1 / 2) 0) (rimVec (-1 / 2) 0) := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  let θ : ℝ → ℝ → ℝ := fun l r =>
    π * (1 - unitClamp l * (1 - unitClamp (4 * (r - 1))))
  have hθ : ∀ l r, θ l r ∈ Icc 0 π := fun l r => by
    have h1 := unitClamp_mem l
    have h2 := unitClamp_mem (4 * (r - 1))
    have h3 : unitClamp l * (1 - unitClamp (4 * (r - 1))) ≤ 1 :=
      mul_le_one₀ h1.2 (by linarith [h2.2]) (by linarith [h2.1])
    have h4 : 0 ≤ unitClamp l * (1 - unitClamp (4 * (r - 1))) :=
      mul_nonneg h1.1 (by linarith [h2.2])
    exact ⟨mul_nonneg Real.pi_pos.le (by linarith),
      mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩
  let F : ℝ → Fin n → ℝ → ℝ × ℂ := fun l _ r =>
    (Real.sin (θ l r), ((Real.cos (θ l r) * (-1 / (2 * max r (1 / 2))) : ℝ) : ℂ))
  let U : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x := fun x => -u x
  let Z := fun l => profileField T (3 / 2) (F l) U
  have hrel : ∀ x ∈ T.exterior, ∀ j (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T j p = x → 1 ≤ ‖p.2‖ := by
    intro x hx j p _ e
    by_contra hlt
    exact hx (mem_iUnion.2 ⟨j, p, ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hlt)⟩, e⟩)
  -- the profile at the values one and minus one of the turn
  have hZ : ∀ l (j : Fin n) (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 3 / 2 →
      (Z l (T j p) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) p
        (Real.sin (θ l ‖p.2‖), ((Real.cos (θ l ‖p.2‖) * (-1 / (2 * ‖p.2‖)) : ℝ) : ℂ) * p.2) := by
    intro l j p h1 h2
    rw [show Z l = profileField T (3 / 2) (F l) U from rfl, T.profileField_apply j p h2]
    simp only [profileVec, F]
    rw [max_eq_left (show (1 / 2 : ℝ) ≤ ‖p.2‖ by linarith)]
  have hU : ∀ (j : Fin n) (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 2 →
      (U (T j p) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) p
        (0, ((1 / (2 * ‖p.2‖) : ℝ) : ℂ) * p.2) := by
    intro j ⟨x, w⟩ h1 h2
    show -(u (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) = _
    rw [(isOppositeOn_apply_of_norm T h j x ⟨h1, h2⟩).1]
    refine ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) (x, w) :
      ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_neg _).symm.trans (congrArg _ ?_)
    refine Prod.ext neg_zero ?_
    show -(((-1 / (2 * ‖w‖) : ℝ) : ℂ) * w) = ((1 / (2 * ‖w‖) : ℝ) : ℂ) * w
    push_cast
    ring
  have hUc : ContinuousOn (fun x => (⟨x, U x⟩ : TangentBundle (𝓡 3) _)) T.exterior :=
    Manifold.continuousOn_tangent_neg hu.1
  have hFc : ∀ j, Continuous fun a : ℝ × ℝ => F a.1 j a.2 := fun j => by
    have hθc : Continuous fun a : ℝ × ℝ => θ a.1 a.2 := by
      have := continuous_unitClamp
      fun_prop
    refine (Real.continuous_sin.comp hθc).prodMk (Complex.continuous_ofReal.comp
      ((Real.continuous_cos.comp hθc).mul (continuous_const.div (by fun_prop) fun a => ?_)))
    exact mul_ne_zero two_ne_zero (lt_of_lt_of_le (by norm_num) (le_max_right a.2 _)).ne'
  have hcont : ContinuousOn (fun a : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨a.2, Z a.1 a.2⟩ : TangentBundle (𝓡 3) _)) (univ ×ˢ T.exterior) :=
    T.continuousOn_profileField (show (5 / 4 : ℝ) < 3 / 2 by norm_num) hFc hUc
      fun l j p h1 h2 _ => by
        refine (hU j p (by linarith) h2.le).trans (congrArg _ (Prod.ext ?_ ?_))
        all_goals
          simp only [profileVec, F, θ]
          rw [unitClamp_of_one_le (show (1 : ℝ) ≤ 4 * (‖p.2‖ - 1) by linarith), sub_self,
            mul_zero, sub_zero, mul_one]
        · simp
        · rw [max_eq_left (show (1 / 2 : ℝ) ≤ ‖p.2‖ by linarith), Real.cos_pi]
          congr 2
          ring
  have hne : ∀ l, ∀ x ∈ T.exterior, Z l x ≠ 0 := by
    intro l x hx
    by_cases hx' : ∃ j, ∃ p : ℝ × ℂ, ‖p.2‖ < 3 / 2 ∧ T j p = x
    · obtain ⟨j, p, hp, rfl⟩ := hx'
      have h1 := hrel _ hx j p hp rfl
      intro e
      have h0 := T.mfderiv_injective j p (((hZ l j p h1 hp).symm.trans e).trans (map_zero _).symm)
      have hw : p.2 ≠ 0 := fun hw => by rw [hw, norm_zero] at h1; linarith
      have hsin := congrArg Prod.fst h0
      have hcos := (mul_eq_zero.1 (congrArg Prod.snd h0)).resolve_right hw
      replace hsin : Real.sin (θ l ‖p.2‖) = 0 := hsin
      rw [Complex.ofReal_eq_zero, mul_eq_zero, or_iff_left (div_ne_zero (by norm_num)
        (mul_ne_zero two_ne_zero (by linarith)))] at hcos
      have := Real.sin_sq_add_cos_sq (θ l ‖p.2‖)
      rw [hsin, hcos] at this
      norm_num at this
    · simp only [not_exists, not_and] at hx'
      rw [show Z l = profileField T (3 / 2) (F l) U from rfl, T.profileField_of_forall_ne hx']
      exact neg_ne_zero.2 (hu.2.1 x hx)
  obtain ⟨G, hG, hGe⟩ := S.exists_readFamily (hcont.mono (prod_mono (subset_univ _) subset_rfl))
    (fun l _ => hne l) (R := S.spaceExterior) fun y hy => hy
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let l : Option (Fin S.link.numComponents) → C(Circle, ↥S.spaceExterior) := fun a =>
    ⟨fun x => ⟨g.rimLoop i (1 / 8) a x, S.rimLoop_mem g i a x⟩,
      (g.rimLoop i (1 / 8) a).continuous.subtype_mk _⟩
  have e0 : ∀ y : S.spaceExterior, G (y, 0) = -S.read u y := fun y => by
    rw [hGe y 0 h0, ← S.read_neg]
    refine S.read_congr ?_
    show Z 0 (S.spaceMap y) = U (S.spaceMap y)
    refine T.profileField_eq fun j p hp e => ?_
    refine (hU j p (hrel _ y.2 j p hp e) hp.le).trans (congrArg _ (Prod.ext ?_ ?_))
    all_goals
      simp only [profileVec, F, θ]
      rw [unitClamp_of_nonpos le_rfl, zero_mul, sub_zero, mul_one]
    · simp
    · rw [max_eq_left (show (1 / 2 : ℝ) ≤ ‖p.2‖ by linarith [hrel _ y.2 j p hp e]), Real.cos_pi]
      congr 2
      ring
  have e1 : ∀ y : S.spaceExterior, G (y, 1) = S.read (Z 1) y := fun y => hGe y 1 h1
  have hA := g.degreeClass_sub_eq_rimSum i c (f := fun y => -S.read u y) G hG e0 e1 hS hSb l (fun _ _ => rfl)
  -- the turn on the rim
  have hrimZ : ∀ t (a : Option (Fin S.link.numComponents)) (x : Circle),
      S.read (Z t) (g.rimLoop i (1 / 8) a x) = g.rimFrame i hr a
        (x, rimVec (Real.cos (θ t 1) * (-1 / 2)) (-Real.sin (θ t 1))) := fun t a x => by
    refine S.read_rimLoop_of_torus g i hs (fun j y w hw => ?_) a x
    rw [hZ t j (y, w) hw.ge (by rw [hw]; norm_num), mfderiv_prod_eq_self]
    simp only [hw, mul_one, neg_neg, mul_comm w]
  let γ : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun t => rimVec (Real.cos (θ t 1) * (-1 / 2)) (-Real.sin (θ t 1)), by
      have hθc : Continuous fun t => θ t 1 := by
        have := continuous_unitClamp
        fun_prop
      have e : ∀ b c : ℝ, (⟨b, c⟩ : ℂ) = (b : ℂ) + (c : ℂ) * Complex.I := fun b c =>
        Complex.ext (by simp) (by simp)
      simp only [rimVec, vec, e]
      fun_prop⟩
  have hγ : ∀ t, γ t ≠ 0 := fun t hz => by
    have h' := (vec_eq_zero.1 hz).2
    rw [mul_eq_zero, or_iff_right (by norm_num)] at h'
    have hc := congrArg Complex.re h'
    have hs' := congrArg Complex.im h'
    simp at hc hs'
    have := Real.sin_sq_add_cos_sq (θ t 1)
    rw [hs', hc] at this
    norm_num at this
  have hγ0 : γ 0 = rimVec (1 / 2) 0 := by
    simp [γ, θ, unitClamp_of_nonpos]
    norm_num
  have hγ1 : γ 1 = rimVec (-1 / 2) 0 := by
    simp [γ, θ, unitClamp_of_one_le, unitClamp_of_nonpos]
  have hA' : degreeClass (fieldPush (S.read (Z 1)) 2 Sc) -
      degreeClass (fieldPush (fun y => -S.read u y) 2 Sc) =
        g.rimArc i c hr (rimVec (1 / 2) 0) (rimVec (-1 / 2) 0) := by
    rw [hA, g.rimArc_eq_rimSum]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    exact cylinderClass_eq_arcClass (g.isFrame_rimFrame i hr a) γ
      (fun x t ht => (hGe (l a x) t ht).trans (hrimZ t a x)) (fun t _ => hγ t) hγ0 hγ1
      singularBoundary_circleCycle
  -- the segment to the opposite
  have hrū : ContinuousOn (S.read ū) S.spaceExterior := S.continuousOn_read hū.1
  have hrZ : ContinuousOn (S.read (Z 1)) S.spaceExterior := S.continuousOn_read
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨trivial, hx⟩)
  let cl : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  let H : C(↥S.spaceExterior × ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun q => (1 - cl q.2) • S.read ū q.1 + cl q.2 • S.read (Z 1) q.1,
      ((continuous_const.sub (hclc.comp continuous_snd)).smul
        (hrū.domRestrict.comp continuous_fst)).add
        ((hclc.comp continuous_snd).smul (hrZ.domRestrict.comp continuous_fst))⟩
  have hH : ∀ q, H q ≠ 0 := by
    rintro ⟨⟨y, hy⟩, t⟩ e
    have hd : (1 - cl t) • (ū (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) +
        cl t • (Z 1 (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [← S.differential_read ū y, ← S.differential_read (Z 1) y]
      refine ((congrArg₂ (· + ·) (map_smul (differential (𝓡 3) (𝓡 3) S.spaceMap y) _ _).symm
        (map_smul (differential (𝓡 3) (𝓡 3) S.spaceMap y) _ _).symm).trans
          (map_add (differential (𝓡 3) (𝓡 3) S.spaceMap y) _ _).symm).trans ?_
      exact (congrArg (differential (𝓡 3) (𝓡 3) S.spaceMap y)
        (show (1 - cl t) • S.read ū y + cl t • S.read (Z 1) y = 0 from e)).trans (map_zero _)
    have hq : cl t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
    set q := cl t
    by_cases hx' : ∃ j, ∃ p : ℝ × ℂ, ‖p.2‖ < 3 / 2 ∧ T j p = S.spaceMap y
    · obtain ⟨j, ⟨x, w⟩, hp, e'⟩ := hx'
      have h1 := hrel _ hy j (x, w) hp e'
      rw [← e', (isOppositeOn_apply_of_norm T h j x ⟨h1, hp.le⟩).2, hZ 1 j (x, w) h1 hp] at hd
      have h0 := T.mfderiv_injective j (x, w) ((((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j)
        (x, w) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _).trans
          (congrArg₂ (· + ·) (ContinuousLinearMap.map_smul _ _ _)
            (ContinuousLinearMap.map_smul _ _ _))).trans (hd.trans (map_zero _).symm))
      have hθ1 : θ 1 ‖w‖ = π * unitClamp (4 * (‖w‖ - 1)) := by
        simp [θ, unitClamp_of_one_le]
      have hw : w ≠ 0 := fun hw => by rw [hw, norm_zero] at h1; linarith
      have hsin := congrArg Prod.fst h0
      have hcos := congrArg Prod.snd h0
      replace hsin : (1 - q) * Real.sin (π * (2 * (‖w‖ - 1))) + q * Real.sin (θ 1 ‖w‖) = 0 := hsin
      replace hcos : (1 - q) • (((Real.cos (π * (2 * (‖w‖ - 1))) * (-1 / (2 * ‖w‖)) : ℝ) : ℂ) * w) +
          q • (((Real.cos (θ 1 ‖w‖) * (-1 / (2 * ‖w‖)) : ℝ) : ℂ) * w) = 0 := hcos
      have hc'' : ((((1 - q) * Real.cos (π * (2 * (‖w‖ - 1))) + q * Real.cos (θ 1 ‖w‖)) *
          (-1 / (2 * ‖w‖)) : ℝ) : ℂ) * w = 0 := by
        rw [← hcos]
        simp only [Complex.real_smul]
        push_cast
        ring
      have hc' : (1 - q) * Real.cos (π * (2 * (‖w‖ - 1))) + q * Real.cos (θ 1 ‖w‖) = 0 :=
        (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hc'').resolve_right hw))).resolve_right
          (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (show ‖w‖ ≠ 0 by linarith)))
      have hv : (2 * (‖w‖ - 1) : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hp]⟩
      have hnn1 : 0 ≤ Real.sin (π * (2 * (‖w‖ - 1))) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hv.1) (mul_le_of_le_one_right Real.pi_pos.le hv.2)
      have hnn2 : 0 ≤ Real.sin (θ 1 ‖w‖) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hθ 1 _).1 (hθ 1 _).2
      rcases hq.2.lt_or_eq with hq1 | hq1
      · have hs0 : Real.sin (π * (2 * (‖w‖ - 1))) = 0 := by
          nlinarith [mul_nonneg hq.1 hnn2, mul_nonneg (sub_nonneg.2 hq1.le) hnn1]
        rcases Real.sin_eq_zero_iff.1 hs0 with ⟨k, hk⟩
        have hk' : (k : ℝ) = 2 * (‖w‖ - 1) :=
          mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have hk0 : k = 0 ∨ k = 1 := by
          have a1 : (0 : ℝ) ≤ k := hk' ▸ hv.1
          have a2 : (k : ℝ) ≤ 1 := hk' ▸ hv.2
          have : 0 ≤ k := by exact_mod_cast a1
          have : k ≤ 1 := by exact_mod_cast a2
          omega
        rcases hk0 with rfl | rfl
        · rw [hθ1, unitClamp_of_nonpos (show 4 * (‖w‖ - 1) ≤ 0 by push_cast at hk'; linarith),
            ← hk'] at hc'
          simp at hc'
        · rw [hθ1, unitClamp_of_one_le (show (1 : ℝ) ≤ 4 * (‖w‖ - 1) by
            push_cast at hk'; linarith), ← hk'] at hc'
          simp at hc'
          linarith
      · rw [hq1] at hsin hc'
        simp at hsin hc'
        have := Real.sin_sq_add_cos_sq (θ 1 ‖w‖)
        rw [hsin, hc'] at this
        norm_num at this
    · simp only [not_exists, not_and] at hx'
      have hoff : (ū (S.spaceMap y) : EuclideanSpace ℝ (Fin 3)) = -u (S.spaceMap y) := by
        by_cases hc : ∀ cc ∈ range (fun j => collar T j 1), ∀ p : ℝ × ℝ × ℝ,
            p.2.2 ∈ Icc (0 : ℝ) 1 → S.spaceMap y ≠ cc p
        · exact h.2 _ hy hc
        push Not at hc
        obtain ⟨cc, hcc, p, hp, ep⟩ := hc
        obtain ⟨j, rfl⟩ := hcc
        have hp1 : p.2.2 = 1 := by
          refine hp.2.antisymm (le_of_not_gt fun hlt => ?_)
          refine hx' j (p.1, _) ?_ ep.symm
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hp.1])]
          linarith
        rw [ep, (h.1 _ ⟨j, rfl⟩ p hp).2, hp1]
        simp
      rw [show Z 1 (S.spaceMap y) = U (S.spaceMap y) from T.profileField_of_forall_ne hx',
        hoff] at hd
      refine hu.2.1 _ hy (neg_eq_zero.1 ?_)
      rw [← hd, ← add_smul, sub_add_cancel, one_smul]
  have hHrim : degreeClass (fieldPush (S.read (Z 1)) 2 Sc) -
      degreeClass (fieldPush (S.read ū) 2 Sc) = 0 := by
    have hcl0 : cl 0 = 0 := by simp [cl]
    have hcl1 : cl 1 = 1 := by simp [cl]
    rw [g.degreeClass_sub_eq_rimSum i c H hH (f := S.read ū) (f' := S.read (Z 1))
        (fun y => show (1 - cl 0) • S.read ū y.1 + cl 0 • S.read (Z 1) y.1 = S.read ū y.1 by
          rw [hcl0]; simp)
        (fun y => show (1 - cl 1) • S.read ū y.1 + cl 1 • S.read (Z 1) y.1 = S.read (Z 1) y.1 by
          rw [hcl1]; simp)
      hS hSb l (fun _ _ => rfl)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [cylinderClass_const (g.isFrame_rimFrame i hr a) (v := rimVec (-1 / 2) 0)
      (fun hz => hγ 1 (hγ1.trans hz)) (fun x t => ?_) singularBoundary_circleCycle, smul_zero]
    have hū1 : S.read ū (g.rimLoop i (1 / 8) a x) = g.rimFrame i hr a (x, rimVec (-1 / 2) 0) := by
      refine S.read_rimLoop_of_torus g i hs (fun j y w hw => ?_) a x
      rw [(isOppositeOn_apply_of_norm T h j y ⟨hw.ge, by rw [hw]; norm_num⟩).2,
        mfderiv_prod_eq_self]
      simp [hw, mul_comm w]
    have hZ1 : S.read (Z 1) (g.rimLoop i (1 / 8) a x) = g.rimFrame i hr a (x, rimVec (-1 / 2) 0) :=
      (hrimZ 1 a x).trans (congrArg (fun v => g.rimFrame i hr a (x, v)) hγ1)
    show (1 - cl t) • S.read ū (g.rimLoop i (1 / 8) a x) +
      cl t • S.read (Z 1) (g.rimLoop i (1 / 8) a x) = _
    rw [hū1, hZ1, ← add_smul, sub_add_cancel, one_smul]
  rw [sub_eq_zero.1 hHrim] at hA'
  exact hA'

end SpaceReading

end Knot.Tube
