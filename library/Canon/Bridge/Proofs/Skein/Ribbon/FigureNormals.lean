import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.NearFace
import Canon.Lemmas.RibbonGraph.TangleBridge.Figure
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique

/-!
# The normals in the figure of a diagram

At a point of a ribbon the figure of a diagram has one normal up to positive multiples and
multiples of the direction. Along a smooth curve in the ribbons this normal has a smooth
representative, and near a face of the cube it is the framing of the point of the face.

## Main results

* `RibbonGraphB.Diagram.exists_normal_eq`: one normal at a point.
* `RibbonGraphB.Diagram.exists_smooth_normal`: a smooth representative along a curve.
* `RibbonGraphB.Diagram.exists_nhds_normal_face`: the normal near a face.
* `RibbonDiagramB.boundary_framing`: the framing of the points of a row.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- **One normal at a point** of the figure, up to positive multiples and multiples of the
direction, and one direction up to positive multiples. -/
theorem exists_normal_eq {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.strandFigure) (hz' : z' ∈ D.strandFigure) (h : z.1 = z'.1) :
    z'.2.2.2 = z.2.2.2 ∧ ∃ t > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z'.2.1 = t • z.2.1 ∧ z'.2.2.1 = b • z.2.2.1 + c • z.2.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨r', s', hs', a', ha', b', hb', c', rfl⟩ := hz'
  obtain ⟨rfl, hd, hf⟩ := D.eq_of_strand_eq hs hs' h
  have ho : a * outward (D.graph.dir r) ≠ 0 :=
    mul_ne_zero ha.ne' (by cases D.graph.dir r <;> simp [outward])
  refine ⟨rfl, a' / a, div_pos ha' ha, b' / b, div_pos hb' hb,
    (c' - b' / b * c) / (a * outward (D.graph.dir r)), ?_, ?_⟩
  · show (a' * outward (D.graph.dir r)) • deriv (D.strand r) s' =
      (a' / a) • (a * outward (D.graph.dir r)) • deriv (D.strand r) s
    rw [← hd, smul_smul, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  · show b' • D.framing r s' + c' • deriv (D.strand r) s' =
      (b' / b) • (b • D.framing r s + c • deriv (D.strand r) s) +
        ((c' - b' / b * c) / (a * outward (D.graph.dir r))) •
          (a * outward (D.graph.dir r)) • deriv (D.strand r) s
    rw [← hd, ← hf, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne',
      div_mul_cancel₀ _ ho]
    module

/-- The figure contains with a point all its other normals. -/
theorem add_normal_mem {p τ n : ℝ × ℝ × ℝ} {X : C} (h : (p, τ, n, X) ∈ D.strandFigure)
    {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (c : ℝ) :
    (p, t • τ, b • n + c • τ, X) ∈ D.strandFigure := by
  obtain ⟨r, s, hs, a, ha, b₀, hb₀, c₀, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  refine ⟨r, s, hs, t * a, mul_pos ht ha, b * b₀, mul_pos hb hb₀,
    b * c₀ + c * (a * outward (D.graph.dir r)), ?_⟩
  simp only [Prod.mk.injEq, true_and, and_true]
  exact ⟨by rw [smul_smul, mul_assoc], by module⟩

/-- The points of the ribbons whose parameters avoid an open set on one ribbon are closed. -/
theorem isClosed_image_compl (r : Fin D.graph.ribbons) {G : Set ℝ} (hG : IsOpen G) :
    IsClosed (⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 ∩ if r' = r then Gᶜ else univ)) := by
  refine isClosed_iUnion_of_finite fun r' => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (D.strand_contDiff r').continuous
  split_ifs
  exacts [isCompact_Icc.inter_right hG.isClosed_compl, isCompact_Icc.inter_right isClosed_univ]

/-- **A smooth normal along a curve** through a point of a ribbon. -/
theorem exists_smooth_normal {γ : ℝ → ℝ × ℝ × ℝ} {S : Set ℝ} {t₀ : ℝ}
    (hγ : ContDiffWithinAt ℝ ∞ γ S t₀) {r : Fin D.graph.ribbons} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (h₀ : γ t₀ = D.strand r s₀) :
    ∃ W : ℝ → ℝ × ℝ × ℝ, ContDiffWithinAt ℝ ∞ W S t₀ ∧ ∀ᶠ u in 𝓝[S] t₀,
      ∀ z ∈ D.strandFigure, z.1 = γ u →
        ∃ b > (0 : ℝ), ∃ c : ℝ, z.2.2.1 = b • W u + c • z.2.1 := by
  have hd₀ : deriv (D.strand r) s₀ ≠ 0 := (D.framing_independent r s₀ hs₀).ne_zero 0
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (D.strand r) s₀) (norm_ne_zero_iff.2 hd₀)
  set f : ℝ → ℝ := fun s => ℓ (D.strand r s) with hf
  have hfc : ContDiff ℝ ∞ f := ℓ.contDiff.comp (D.strand_contDiff r)
  have hfd : HasDerivAt f (ℓ (deriv (D.strand r) s₀)) s₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt s₀
      ((D.strand_contDiff r).differentiable (by simp) s₀).hasDerivAt
  have hne : ℓ (deriv (D.strand r) s₀) ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hd₀
  let ρ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne)
  have hfd' : HasFDerivAt f (ρ : ℝ →L[ℝ] ℝ) s₀ := by
    refine hfd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    simp [ρ]
  set g := hfc.contDiffAt.localInverse hfd' (by simp) with hg
  have hgd : ContDiffAt ℝ ∞ g (f s₀) := hfc.contDiffAt.to_localInverse hfd' (by simp)
  obtain ⟨O, hO, hOopen, hs₀O⟩ : ∃ O, (∀ s ∈ O, g (f s) = s) ∧ IsOpen O ∧ s₀ ∈ O :=
    eventually_nhds_iff.1
      (hfc.contDiffAt.hasStrictFDerivAt' hfd' (by simp)).eventually_left_inverse
  let G : Set ℝ := O ∪ {s | D.graph.annular r = true ∧ (s + 1 ∈ O ∨ s - 1 ∈ O)}
  have hG : IsOpen G := by
    refine hOopen.union ?_
    by_cases hr : D.graph.annular r = true
    · simp only [hr, true_and, ofPred_or]
      exact (hOopen.preimage (by fun_prop)).union (hOopen.preimage (by fun_prop))
    · simp [hr]
  let K : Set (ℝ × ℝ × ℝ) :=
    ⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 ∩ if r' = r then Gᶜ else univ)
  have hK : IsClosed K := D.isClosed_image_compl r hG
  have hK₀ : γ t₀ ∉ K := by
    intro hmem
    obtain ⟨r', s, ⟨hs, hsG⟩, heq⟩ := mem_iUnion.1 hmem
    obtain ⟨rfl, hss⟩ := D.strand_injective r' r s s₀ hs hs₀ (heq.trans h₀)
    rw [if_pos rfl] at hsG
    refine hsG ?_
    rcases hss with rfl | ⟨han, habs⟩
    · exact Or.inl hs₀O
    · refine Or.inr ⟨han, ?_⟩
      rcases (abs_eq zero_le_one).1 habs with h | h
      · exact Or.inr (by rwa [show s - 1 = s₀ by linarith])
      · exact Or.inl (by rwa [show s + 1 = s₀ by linarith])
  refine ⟨fun u => D.framing r (g (ℓ (γ u))), ?_, ?_⟩
  · refine (D.framing_contDiff r).contDiffAt.comp_contDiffWithinAt t₀ ?_
    refine ContDiffAt.comp_contDiffWithinAt t₀ ?_ 
      (ℓ.contDiff.contDiffAt.comp_contDiffWithinAt t₀ hγ)
    show ContDiffAt ℝ ∞ g (ℓ (γ t₀))
    rw [h₀]
    exact hgd
  · filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (hK.isOpen_compl.mem_nhds hK₀)] with u hu
    rintro _ ⟨r', s, hs, a, ha, b, hb, c, rfl⟩ hz
    obtain ⟨rfl, hsG⟩ : r' = r ∧ s ∈ G := by
      by_contra hcon
      refine hu (mem_iUnion.2 ⟨r', s, ⟨hs, ?_⟩, hz⟩)
      by_cases hr : r' = r
      · rw [if_pos hr]
        exact fun hsG => hcon ⟨hr, hsG⟩
      · rw [if_neg hr]
        exact mem_univ s
    obtain ⟨s', hs'O, e1, e3⟩ : ∃ s' ∈ O, D.strand r' s' = D.strand r' s ∧
        D.framing r' s' = D.framing r' s := by
      rcases hsG with hsO | ⟨han, hsO | hsO⟩
      · exact ⟨s, hsO, rfl, rfl⟩
      · exact ⟨s + 1, hsO, (D.annular_periodic r' han).1 s, (D.annular_periodic r' han).2 s⟩
      · refine ⟨s - 1, hsO, ?_, ?_⟩
        exacts [(D.annular_periodic r' han).1.sub_eq s, (D.annular_periodic r' han).2.sub_eq s]
    have hσ : g (ℓ (γ u)) = s' := by
      rw [← hz]
      show g (ℓ (D.strand r' s)) = s'
      rw [← e1]
      exact hO s' hs'O
    have ho : a * outward (D.graph.dir r') ≠ 0 :=
      mul_ne_zero ha.ne' (by cases D.graph.dir r' <;> simp [outward])
    refine ⟨b, hb, c / (a * outward (D.graph.dir r')), ?_⟩
    show b • D.framing r' s + c • deriv (D.strand r') s = b • D.framing r' (g (ℓ (γ u))) +
      (c / (a * outward (D.graph.dir r'))) • (a * outward (D.graph.dir r')) • deriv (D.strand r') s
    rw [hσ, e3, smul_smul, div_mul_cancel₀ _ ho]

/-- A ribbon point in a face of the cube is a free end. -/
theorem exists_free_of_face {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s ∉ openCube) :
    ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
  by_contra hne
  push Not at hne
  exact h (D.strand_mem_openCube r s hs hne)

/-- **The normal near a face** is the framing of the points of the face, here pointing in the
first coordinate direction. -/
theorem exists_nhds_normal_face
    (hframe : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∉ openCube) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ D.strandFigure, z.1 = q →
      ∃ b > (0 : ℝ), ∃ c : ℝ, z.2.2.1 = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • z.2.1 := by
  by_cases hex : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = p
  swap
  · have hclosed : IsClosed (⋃ r, D.strand r '' Icc (0 : ℝ) 1) :=
      isClosed_iUnion_of_finite fun r =>
        (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds fun hm => hex (by
      obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 hm
      exact ⟨r, s, hs, h⟩)] with q hq
    rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ hz
    have hmem : q ∈ ⋃ r, D.strand r '' Icc (0 : ℝ) 1 :=
      mem_iUnion.2 ⟨r, s, hs, hz⟩
    exact absurd hmem hq
  obtain ⟨r, s₀, hs₀, rfl⟩ := hex
  obtain ⟨e, hfree, rfl⟩ := D.exists_free_of_face hs₀ hp
  obtain ⟨top, a, ha, -, -, -, hν, hev⟩ := D.free_end (r, e) hfree
  obtain ⟨hv, hv0⟩ := hframe top a ha
  obtain ⟨O, hOopen, he, hO⟩ : ∃ O, IsOpen O ∧ level e ∈ O ∧
      ∀ s ∈ O, s ∈ Icc (0 : ℝ) 1 → D.framing r s = D.framing r (level e) := by
    obtain ⟨O, hO, hOopen, he⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    exact ⟨O, hOopen, he, fun s hs hsI => (hO s hs hsI).2.2⟩
  have hK₀ : D.strand r (level e) ∉
      ⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 ∩ if r' = r then Oᶜ else univ) := by
    intro hmem
    obtain ⟨r', s, ⟨hs, hsO⟩, heq⟩ := mem_iUnion.1 hmem
    obtain ⟨rfl, hss⟩ := D.strand_injective r' r s (level e) hs hs₀ heq
    rw [if_pos rfl] at hsO
    rcases hss with rfl | ⟨han, -⟩
    · exact hsO he
    · simp [hfree.1] at han
  filter_upwards [(D.isClosed_image_compl r hOopen).isOpen_compl.mem_nhds hK₀] with q hq
  rintro _ ⟨r', s, hs, a', ha', b, hb, c, rfl⟩ hz
  obtain ⟨rfl, hsO⟩ : r' = r ∧ s ∈ O := by
    by_contra hcon
    refine hq (mem_iUnion.2 ⟨r', s, ⟨hs, ?_⟩, hz⟩)
    by_cases hr : r' = r
    · rw [if_pos hr]
      exact fun hsO => hcon ⟨hr, hsO⟩
    · rw [if_neg hr]
      exact mem_univ s
  have ho : a' * outward (D.graph.dir r') ≠ 0 :=
    mul_ne_zero ha'.ne' (by cases D.graph.dir r' <;> simp [outward])
  refine ⟨b * a.2.1.1, mul_pos hb hv, c / (a' * outward (D.graph.dir r')), ?_⟩
  show b • D.framing r' s + c • deriv (D.strand r') s =
    (b * a.2.1.1) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    (c / (a' * outward (D.graph.dir r'))) • (a' * outward (D.graph.dir r')) • deriv (D.strand r') s
  rw [hO s hsO hs, hν, hv0, smul_smul (c / _), div_mul_cancel₀ _ ho]
  simp

end RibbonGraphB.Diagram

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a row are framed in the first coordinate direction. -/
theorem boundary_framing : ∀ (X : FreeMonoidalCategory (C × Bool)),
    ∀ a ∈ (boundary X).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0
  | FreeMonoidalCategory.of _, a, ha => by
    obtain rfl := mem_singleton_iff.1 ha
    simp
  | FreeMonoidalCategory.unit, a, ha => ha.elim
  | FreeMonoidalCategory.tensor X Y, a, ha => by
    rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨h1, h2⟩ := boundary_framing X b hb
      simp [RibbonGraphB.Boundary.movePt, RibbonGraphB.Block.lHalf, RibbonGraphB.Block.lin_rect, h1,
          h2]
    · obtain ⟨h1, h2⟩ := boundary_framing Y b hb
      simp [RibbonGraphB.Boundary.movePt, RibbonGraphB.Block.rHalf, RibbonGraphB.Block.lin_rect, h1,
          h2]

end RibbonDiagramB
