/-
The disc theorem for balls with coordinates in topological three-manifolds.
-/
import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Topology.MovePoint

/-!
# The disc theorem in dimension three

Two closed balls with coordinates in a connected open set of a topological three-manifold are
carried onto one another, up to the antipodal map, by a homeomorphism which is a composite of
homeomorphisms each supported in a coordinate space of that set.

By the straightening of points an open embedding of space becomes, after a homeomorphism of compact
support, a local diffeomorphism at the origin, and the smooth disc theorem makes it linear on a
small ball.

* `KneserMilnor.IsMove U g`: the homeomorphism `g` is a composite of coordinate moves inside `U`.
* `KneserMilnor.exists_straighten_origin`, `KneserMilnor.exists_isMove_apply_eq`,
  `KneserMilnor.exists_isMove_ball`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- A move inside `U`: a composite of homeomorphisms, each of which fixes the points outside the
image of a compact set under an open embedding of space into `U`. -/
inductive IsMove (U : Set X) : (X ≃ₜ X) → Prop
  /-- The identity is a move. -/
  | refl : IsMove U (Homeomorph.refl X)
  /-- A move followed by a homeomorphism supported in a coordinate space is a move. -/
  | step {g r : X ≃ₜ X} {e : E3 → X} {K : Set E3} (hg : IsMove U g) (he : IsOpenEmbedding e)
      (heU : range e ⊆ U) (hK : IsCompact K) (hr : ∀ y ∉ e '' K, r y = y) : IsMove U (g.trans r)

namespace IsMove

/-- A homeomorphism supported in a coordinate space is a move. -/
theorem single {r : X ≃ₜ X} {e : E3 → X} {K : Set E3} (he : IsOpenEmbedding e)
    (heU : range e ⊆ U) (hK : IsCompact K) (hr : ∀ y ∉ e '' K, r y = y) : IsMove U r := by
  rw [show r = (Homeomorph.refl X).trans r from Homeomorph.ext fun _ => rfl]
  exact IsMove.refl.step he heU hK hr

/-- Moves compose. -/
theorem trans {g h : X ≃ₜ X} (hg : IsMove U g) (hh : IsMove U h) : IsMove U (g.trans h) := by
  induction hh with
  | refl => rwa [show g.trans (Homeomorph.refl X) = g from Homeomorph.ext fun _ => rfl]
  | @step h r e K _ he heU hK hr ih =>
    rw [show g.trans (h.trans r) = (g.trans h).trans r from Homeomorph.ext fun _ => rfl]
    exact ih.step he heU hK hr

/-- The inverse of a move is a move. -/
theorem symm {g : X ≃ₜ X} (hg : IsMove U g) : IsMove U g.symm := by
  induction hg with
  | refl => exact .refl
  | @step g r e K _ he heU hK hr ih =>
    have hr' : ∀ y ∉ e '' K, r.symm y = y := fun y hy => r.symm_apply_eq.2 (hr y hy).symm
    exact (single he heU hK hr').trans ih

/-- A move inside a set is a move inside every larger set. -/
theorem mono {g : X ≃ₜ X} (hg : IsMove U g) (hUV : U ⊆ V) : IsMove V g := by
  induction hg with
  | refl => exact .refl
  | step _ he heU hK hr ih => exact ih.step he (heU.trans hUV) hK hr

/-- A move inside a set fixes the points outside it. -/
theorem apply_of_notMem {g : X ≃ₜ X} (hg : IsMove U g) {x : X} (hx : x ∉ U) : g x = x := by
  induction hg with
  | refl => rfl
  | @step g r e K _ he heU hK hr ih =>
    rw [Homeomorph.trans_apply, ih]
    exact hr x fun h => hx (heU (image_subset_range e K h))

/-- A move inside a set carries it into itself. -/
theorem apply_mem {g : X ≃ₜ X} (hg : IsMove U g) {x : X} (hx : x ∈ U) : g x ∈ U := by
  by_contra h
  exact h (by rwa [g.injective (hg.apply_of_notMem h)])

end IsMove

/-- A homothety of ratio at most one agrees on the unit ball with a homeomorphism of compact
support. -/
theorem exists_homeomorph_contraction {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ ρ : E3 ≃ₜ E3, (∀ x ∈ closedBall (0 : E3) 1, ρ x = a • x) ∧
      ∀ x ∉ closedBall (0 : E3) 2, ρ x = x := by
  obtain ⟨g, hin, hout⟩ := Canon.exists_radialContraction (n := 3) (a := 1) (b := 2) zero_le_one
    one_lt_two ha ha1
  exact ⟨g.toHomeomorph, hin, hout⟩

open Canon Canon.Smoothing in
/-- An open embedding of space is, after a homeomorphism of compact support, plus or minus a
homothety on the unit ball. -/
theorem exists_straighten_origin {h : E3 → E3} (hh : IsOpenEmbedding h) :
    ∃ Φ : E3 ≃ₜ E3, (∃ K, IsCompact K ∧ ∀ x ∉ K, Φ x = x) ∧ ∃ δ ∈ Ioc (0 : ℝ) 1,
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ closedBall (0 : E3) 1, Φ (h (δ • z)) = σ • z := by
  have hend : handleEnd 0 ⊆ regularSet h := by rintro x ⟨i, hi, -⟩; omega
  obtain ⟨h', hh', hr, ⟨K, hK, hKe⟩, hreg⟩ := handleStraightens 0 (by norm_num) h hh hend
  have h0 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' 0 := hreg fun _ _ => rfl
  -- the change of the embedding as a homeomorphism of the target
  let a : E3 ≃ₜ E3 := hh'.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans hh.isEmbedding.toHomeomorph.symm)
  have ha : ∀ x, h (a x) = h' x := fun x => congrArg Subtype.val
    (hh.isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (hh'.isEmbedding.toHomeomorph x)))
  obtain ⟨Φ₁, hΦ₁, hΦ₁f⟩ := Canon.exists_homeomorph_extend hh a hK
    fun x hx => hh.injective ((ha x).trans (hKe hx))
  -- the value at the origin brought to the origin
  obtain ⟨S, hS0, ⟨KS, hKS, hSf⟩, hSd⟩ := exists_homeomorph_apply_zero (h' 0)
  have hSi : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S.symm (h' 0) := by
    rw [← hS0]
    refine hSd.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
    filter_upwards [hSd.localInverse_eventuallyEq_right] with y hy
    exact S.symm_apply_eq.2 hy.symm
  set f : E3 → E3 := S.symm ∘ h' with hf
  have hfd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 := h0.comp (K := 𝓡 3) (P := E3) hSi
  have hf0 : f 0 = 0 := by simp [hf, ← hS0]
  obtain ⟨P, h0P, hPf⟩ := hfd
  have hfs : ContDiffOn ℝ ∞ f P.source :=
    contMDiffOn_iff_contDiffOn.1 (P.contMDiffOn_toFun.congr hPf)
  have hne : LinearMap.det (fderiv ℝ f 0).toLinearMap ≠ 0 := by
    have hb : Bijective (fderiv ℝ f 0) := by
      rw [← mfderiv_eq_fderiv]
      exact Canon.bijective_differential (I := 𝓡 3) (J := 𝓡 3) ⟨P, h0P, hPf⟩ (n := ∞) (by simp)
    exact (LinearMap.isUnit_iff_isUnit_det _).1
      ((Module.End.isUnit_iff _).2 hb) |>.ne_zero
  obtain ⟨σ, hσ, hdet⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ ^ 3 * LinearMap.det (fderiv ℝ f 0).toLinearMap := by
    rcases lt_or_gt_of_ne hne with hn | hn
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let U : Set E3 := (fun z => σ • z) ⁻¹' P.source
  have hU : IsOpen U := P.open_source.preimage (continuous_const_smul σ)
  have h0U : (0 : E3) ∈ U := by simpa [U] using h0P
  have hfU : ContDiffOn ℝ ∞ (fun z => f (σ • z)) U :=
    hfs.comp (contDiff_id.const_smul σ).contDiffOn fun z hz => hz
  have hdU : fderiv ℝ (fun z => f (σ • z)) 0 = σ • fderiv ℝ f 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f 0) (σ • (0 : E3)) := by
      rw [smul_zero]
      exact ((hfs.contDiffAt (P.open_source.mem_nhds h0P)).differentiableAt (by simp)).hasFDerivAt
    rw [show (fun z => f (σ • z)) = f ∘ fun z => σ • z from rfl,
      (hd.comp (0 : E3) (f := fun z : E3 => σ • z) ((hasFDerivAt_id (0 : E3)).const_smul σ)).fderiv]
    ext v : 1
    simp
  have hdet' : 0 < LinearMap.det (fderiv ℝ (fun z => f (σ • z)) 0).toLinearMap := by
    rw [hdU, show (σ • fderiv ℝ f 0).toLinearMap = σ • (fderiv ℝ f 0).toLinearMap from rfl,
      LinearMap.det_smul, finrank_euclideanSpace_fin]
    exact hdet
  obtain ⟨δ, ⟨G, hG, hGe⟩, hδ⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U hfU
    (by simp [hf0]) hdet' (R := 1) one_pos).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨β, hβ, ⟨C, hC, hβf⟩, -⟩ := exists_homeomorph_of_isSupportedDiffeotopic hG
  refine ⟨Φ₁.trans (S.symm.trans β.symm), ⟨h '' K ∪ (KS ∪ C),
    (hK.image hh.continuous).union (hKS.union hC), fun x hx => ?_⟩, δ, hδ, σ, hσ, fun z hz => ?_⟩
  · simp only [mem_union, not_or] at hx
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΦ₁f x hx.1,
      S.symm_apply_eq.2 (hSf x hx.2.1).symm, β.symm_apply_eq.2 (hβf x hx.2.2).symm]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hΦ₁, ha, β.symm_apply_eq, hβ,
      hGe _ (by rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
        ← mem_closedBall_zero_iff])]
    show f (δ • z) = f (σ • δ • σ • z)
    rw [smul_comm σ δ, smul_smul σ σ, hσ2, one_smul]

/-- A point of an open set which has coordinates has coordinates inside the set, centred at it. -/
theorem exists_isOpenEmbedding_centred (hU : IsOpen U)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {x : X} (hx : x ∈ U) :
    ∃ e : E3 → X, IsOpenEmbedding e ∧ range e ⊆ U ∧ e 0 = x := by
  obtain ⟨e, he, p, rfl⟩ := hchart x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage he.continuous) p hx
  let u := OpenPartialHomeomorph.univBall p r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source ..
  refine ⟨e ∘ u, he.comp (u.isOpenEmbedding hus), ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine hrU ?_
    rw [← OpenPartialHomeomorph.univBall_target p hr]
    exact u.map_source (by simp [hus])
  · simp [u]

variable [T2Space X]

/-- A point of a connected open set with coordinates is moved to any other inside that set. -/
theorem exists_isMove_apply_eq (hU : IsOpen U) (hUc : IsPreconnected U)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) : ∃ g : X ≃ₜ X, IsMove U g ∧ g x = y := by
  refine hUc.induction₂ (fun a b => ∃ g : X ≃ₜ X, IsMove U g ∧ g a = b) (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hab⟩ ⟨g', hg', hbc⟩ => ⟨g.trans g', hg.trans hg', by simp [hab, hbc]⟩)
    (fun a b _ _ ⟨g, hg, hab⟩ => ⟨g.symm, hg.symm, g.symm_apply_eq.2 hab.symm⟩) hx hy
  obtain ⟨e, he, heU, rfl⟩ := exists_isOpenEmbedding_centred hU hchart ha
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [(he.isOpenMap _ isOpen_ball).mem_nhds
    (mem_image_of_mem e (mem_ball_self one_pos))] with z hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨r, hr0, hr⟩ := Canon.exists_homeomorph_move_zero (mem_ball_zero_iff.1 hw)
  obtain ⟨g, hg, hfix⟩ := Canon.exists_homeomorph_extend he r (isCompact_closedBall 0 1) hr
  exact ⟨g, .single he heU (isCompact_closedBall 0 1) hfix, by rw [hg, hr0]⟩

/-- **The disc theorem.**  Of two closed balls with coordinates in a connected open set the first
is carried to the second by a move inside the set, keeping the coordinates up to the antipodal
map. -/
theorem exists_isMove_ball (hU : IsOpen U) (hUc : IsPreconnected U)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {i k : E3 → X}
    (hi : IsOpenEmbedding i) (hiU : i '' closedBall 0 1 ⊆ U) (hk : IsOpenEmbedding k)
    (hkU : range k ⊆ U) :
    ∃ g : X ≃ₜ X, IsMove U g ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ closedBall (0 : E3) 1, g (i z) = k (σ • z) := by
  -- coordinates of the first ball inside the set
  obtain ⟨c, hc, hcU⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
    (hU.preimage hi.continuous) (image_subset_iff.1 hiU)
  rw [cthickening_closedBall hc.le zero_le_one] at hcU
  obtain ⟨ρ, hρ, hρ1, hρlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) hc
  set i' := i ∘ ρ
  have hi' : IsOpenEmbedding i' := hi.comp hρ
  have hi'U : range i' ⊆ U := range_subset_iff.2 fun v =>
    hcU (mem_closedBall_zero_iff.2 (by linarith [hρlt v]))
  have hi'1 : ∀ z ∈ closedBall (0 : E3) 1, i' z = i z := fun z hz => by
    simp [i', hρ1 z (mem_closedBall_zero_iff.1 hz)]
  obtain ⟨g₀, hg₀, hg₀0⟩ := exists_isMove_apply_eq hU hUc hchart
    (hi'U (mem_range_self 0)) (hkU (mem_range_self 0))
  set j := g₀ ∘ i'
  have hj : IsOpenEmbedding j := g₀.isOpenEmbedding.comp hi'
  have hj0 : (0 : E3) ∈ j ⁻¹' range k := ⟨0, hg₀0.symm⟩
  obtain ⟨η, hη, hηk⟩ := nhds_basis_closedBall.mem_iff.1
    ((hk.isOpen_range.preimage hj.continuous).mem_nhds hj0)
  set η' := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  obtain ⟨τ, hτ, hτ1, hτlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) one_pos
  have hsm : ∀ z, j ((η' / 2) • τ z) ∈ range k := fun z => hηk (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [hτlt z, norm_nonneg (τ z), min_le_left η 1])
  let h : E3 → E3 := fun z => hk.isEmbedding.toHomeomorph.symm ⟨_, hsm z⟩
  have hkh : ∀ z, k (h z) = j ((η' / 2) • τ z) := fun z =>
    congrArg Subtype.val (hk.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hsm z⟩)
  have hh : IsOpenEmbedding h := by
    refine IsOpenEmbedding.of_comp h hk ?_
    rw [show k ∘ h = j ∘ (fun z => (η' / 2) • τ z) from funext hkh]
    exact hj.comp ((Homeomorph.smulOfNeZero (η' / 2) (by positivity)).isOpenEmbedding.comp hτ)
  obtain ⟨Φ, ⟨K, hK, hΦK⟩, δ, hδ, σ, hσ, hΦ⟩ := exists_straighten_origin hh
  obtain ⟨r, hr, hrf⟩ := Canon.exists_homeomorph_extend hk Φ hK hΦK
  have ha : 0 < η' / 2 * δ := mul_pos (by positivity) hδ.1
  have ha1 : η' / 2 * δ ≤ 1 :=
    mul_le_one₀ (by linarith [min_le_right η 1]) hδ.1.le hδ.2
  obtain ⟨q, hq, hqf⟩ := exists_homeomorph_contraction ha ha1
  obtain ⟨s, hs, hsf⟩ := Canon.exists_homeomorph_extend hi' q (isCompact_closedBall 0 2) hqf
  refine ⟨(s.trans g₀).trans r,
    ((IsMove.single hi' hi'U (isCompact_closedBall 0 2) hsf).trans hg₀).step hk hkU hK hrf,
    σ, hσ, fun z hz => ?_⟩
  have hz1 := mem_closedBall_zero_iff.1 hz
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← hi'1 z hz, hs, hq z hz,
    show g₀ (i' ((η' / 2 * δ) • z)) = j ((η' / 2) • τ (δ • z)) by
      rw [hτ1 _ (by rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
                    exact mul_le_one₀ hδ.2 (norm_nonneg _) hz1), smul_smul]
      rfl,
    ← hkh, hr, hΦ z hz]

end KneserMilnor
