/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarHomotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.Gluing

/-!
# Smooth maps out of a glued X-cobordism

Two embeddings of the pieces of a gluing of X-cobordisms into one manifold, meeting along the
seam in a smooth hypersurface, make a smooth embedding of the composite once the pieces have been
adjusted by diffeomorphisms that are homotopic to the identity relative to their boundaries.

## Main results

* `ShortProofs.SurgeryHQFT.exists_collar_lift`: a collar pulled back through an embedding.
* `ShortProofs.SurgeryHQFT.exists_adjusted`: one collar moved to another up to homotopy.
* `ShortProofs.SurgeryHQFT.exists_seamMap`: the smooth embedding of the composite.
* `ShortProofs.SurgeryHQFT.homotopicRel_of_gluing`: homotopies of the pieces glue.
-/

open Set Topology Filter Function Manifold HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

universe v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Collars

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 2) ∞ N] [T2Space N] in
/-- **A collar pulled back through an injective map** which is a local diffeomorphism on an open
set containing the face: the pulled back collar lies in that set and goes to the given one near
the face. -/
theorem exists_collar_lift {A : HQFT.Cobordism.{0} 2} {B : Type} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] {i : A.W → B} (hi : Injective i)
    {O : Set A.W} (hO : IsOpen O)
    (hloc : ∀ a ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i a)
    {c : EuclideanHalfSpace 1 × N → B}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    {ι : N → A.W} (hι : ∀ y, ι y ∈ O) (h0 : ∀ y, c (halfLineMk 0, y) = i (ι y)) :
    ∃ c' : EuclideanHalfSpace 1 × N → A.W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' ∧ Injective c' ∧
      (∀ y, c' (halfLineMk 0, y) = ι y) ∧ range c' ⊆ O ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p, halfLineCoord p.1 < δ → i (c' p) = c p := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨y₀⟩⟩
  · exact ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun y => isEmptyElim y, by rintro _ ⟨p, -⟩; exact isEmptyElim p.2, 1, one_pos,
      fun p => isEmptyElim p.2⟩
  have : Nonempty A.W := ⟨ι y₀⟩
  have hopen : IsOpen (i '' O) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨Φ, haΦ, hΦ⟩ := hloc a ha
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hO) inter_subset_left).mem_nhds ⟨a, ⟨haΦ, ha⟩, (hΦ haΦ).symm⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, hΦ hz.1⟩)
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
    (hopen.preimage hc.contMDiff.continuous) fun y => ⟨ι y, hι y, (h0 y).symm⟩
  let c₀ := shrunkCollar c δ
  have hmem : ∀ p, c₀ p ∈ i '' O := fun p => by
    obtain ⟨q, hq, e⟩ := shrunkCollar_mem_image c hδ p
    exact (congrArg (· ∈ i '' O) e).mp (hδO q hq)
  let c' := fun p => invFun i (c₀ p)
  have hspec : ∀ p, i (c' p) = c₀ p := fun p => invFun_eq
    (let ⟨a, _, e⟩ := hmem p; ⟨a, e⟩)
  have hcO : ∀ p, c' p ∈ O := fun p => by
    obtain ⟨a, ha, e⟩ := hmem p
    rwa [show c' p = a from hi ((hspec p).trans e.symm)]
  refine ⟨c', fun p => ?_, fun p q e => ?_, fun y => hi ?_, ?_, δ / 4, by positivity, fun p hp => ?_⟩
  · exact isLocalDiffeomorphAt_of_comp_left hi (hloc _ (hcO p))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorph_shrunkCollar hc hδ p)
        (Eventually.of_forall fun q => (hspec q).symm))
  · exact injective_shrunkCollar hci hδ
      ((hspec p).symm.trans ((congrArg i e).trans (hspec q)))
  · rw [hspec, show c₀ (halfLineMk 0, y) = c (halfLineMk 0, y) from
      shrunkCollar_of_lt hδ (by
        show halfLineCoord (halfLineMk 0) < δ / 4
        rw [halfLineCoord_mk_of_nonneg le_rfl]; positivity), h0]
  · rintro _ ⟨p, rfl⟩
    exact hcO p
  · exact (hspec p).trans (shrunkCollar_of_lt hδ hp)

/-- **One collar is carried to another up to homotopy**: the diffeomorphism is homotopic to the
identity relative to the boundary and to the complement of a given open set containing the
face. -/
theorem exists_adjusted {A : HQFT.Cobordism.{0} 2} {c c' : EuclideanHalfSpace 1 × N → A.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') (hci' : Injective c')
    (h0 : ∀ y, c (halfLineMk 0, y) = c' (halfLineMk 0, y)) {O : Set A.W} (hO : IsOpen O)
    (h0O : ∀ y, c' (halfLineMk 0, y) ∈ O) :
    ∃ (Φ : A.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ A.W) (ε : ℝ), 0 < ε ∧
      (∀ p, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      A.orientation.IsPreserving A.orientation Φ ∧
      (ContinuousMap.id A.W).HomotopicRel ⟨Φ, Φ.continuous⟩
        (Oᶜ ∪ (𝓡∂ (2 + 1)).boundary A.W) := by
  obtain ⟨d, hd, hdi, hd0, hdO, δ, hδ, hdc⟩ := exists_collar_lift (A := A) (B := A.W)
    (i := id) injective_id hO
    (fun a _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) A.W ∞).isLocalDiffeomorph a) hc' hci'
    (ι := fun y => c' (halfLineMk 0, y)) h0O fun _ => rfl
  obtain ⟨Φ, ε, hε, hΦ, hΦo, hΦh⟩ :=
    exists_homotopicRel_comp_collar_eq hc hci hd hdi fun y => (h0 y).trans (hd0 y).symm
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) d p) := fun p =>
    ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oP, hoP, -⟩ := Orientation.existsUnique_preserves A.orientation.toOrientation
    (hd.contMDiff.of_le (by simp)) hbij
  refine ⟨Φ, min ε δ, lt_min hε hδ, fun p hp => ?_,
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 (hΦo _ oP hoP), ?_⟩
  · exact (hΦ p (hp.trans_le (min_le_left _ _))).trans (hdc p (hp.trans_le (min_le_right _ _)))
  · obtain ⟨F⟩ := hΦh
    refine ⟨⟨F.toHomotopy, fun t a ha => F.eq_fst t ?_⟩⟩
    by_cases hr : a ∈ range d
    · rcases ha with ha | ha
      · exact absurd (hdO hr) ha
      · obtain ⟨p, rfl⟩ := hr
        refine Or.inr ⟨p.2, ?_⟩
        rcases (halfLineCoord_nonneg p.1).eq_or_lt with hp | hp
        · exact congrArg d (Prod.ext ((congrArg halfLineMk hp).trans (halfLineMk_coord p.1)) rfl)
        · exfalso
          have hi := ((hd p).isInteriorPoint_iff (by simp)).1
            (isInteriorPoint_of_halfLineCoord_pos (J := 𝓡 2) hp)
          exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := A.W)) hi ha
    · exact Or.inl hr

end Collars

variable {X : Type v} [TopologicalSpace X] {x : X}

section SeamMap

variable {A B W : XCobordism.{0} X x 2} {f : A.xBase₁.XHomeomorph B.xBase₀}

/-- A map defined through the inclusion of a piece is smooth where the inclusion is a local
diffeomorphism. -/
theorem contMDiffAt_of_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    {j : M → M'} {ψ : M' → P} {q : M → P} {w : M}
    (hj : IsLocalDiffeomorphAt I I' ∞ j w) (hq : ContMDiffAt I I' ∞ q w)
    (h : ∀ᶠ u in 𝓝 w, ψ (j u) = q u) : ContMDiffAt I' I' ∞ ψ (j w) := by
  have hw : hj.localInverse (j w) = w := hj.localInverse_left_inv hj.localInverse_mem_target
  have hcomp : ContMDiffAt I' I' ∞ (q ∘ hj.localInverse) (j w) :=
    ContMDiffAt.comp (j w) (by rwa [hw]) hj.localInverse_contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have ht : Tendsto hj.localInverse (𝓝 (j w)) (𝓝 w) := by
    simpa [hw] using hj.localInverse_contMDiffAt.continuousAt.tendsto
  filter_upwards [ht.eventually h, hj.localInverse_eventuallyEq_right] with z hz hz'
  simp only [comp_apply, id] at hz' ⊢
  rwa [hz'] at hz

/-- Homotopies of the maps on the two pieces of a gluing relative to their boundaries glue to a
homotopy relative to the boundary. -/
theorem homotopicRel_of_gluing (g : XCobordism.Gluing A B W f) {Y : Type w} [TopologicalSpace Y]
    {u u' : C(W.W, Y)} {a a' : C(A.W, Y)} {b b' : C(B.W, Y)}
    (ha : ∀ p, u (g.j₀ p) = a p) (ha' : ∀ p, u' (g.j₀ p) = a' p)
    (hb : ∀ p, u (g.j₁ p) = b p) (hb' : ∀ p, u' (g.j₁ p) = b' p)
    (Ha : a.HomotopicRel a' ((𝓡∂ (2 + 1)).boundary A.W))
    (Hb : b.HomotopicRel b' ((𝓡∂ (2 + 1)).boundary B.W)) :
    u.HomotopicRel u' ((𝓡∂ (2 + 1)).boundary W.W) := by
  obtain ⟨F₀⟩ := Ha
  obtain ⟨F₁⟩ := Hb
  obtain ⟨H, hH₀, hH₁⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_of_cover
    (i := fun p : unitInterval × A.W => (p.1, g.j₀ p.2))
    (j := fun p : unitInterval × B.W => (p.1, g.j₁ p.2))
    (continuous_fst.prodMk (g.isClosedEmbedding₀.continuous.comp continuous_snd))
    (continuous_fst.prodMk (g.isClosedEmbedding₁.continuous.comp continuous_snd))
    (fun p q e => Prod.ext (Prod.mk.inj e).1 (g.isClosedEmbedding₀.injective (Prod.mk.inj e).2))
    (fun p q e => Prod.ext (Prod.mk.inj e).1 (g.isClosedEmbedding₁.injective (Prod.mk.inj e).2))
    (eq_univ_of_forall fun z => by
      rcases (g.range_union.symm ▸ mem_univ z.2 : z.2 ∈ range g.j₀ ∪ range g.j₁) with
        ⟨p, hp⟩ | ⟨p, hp⟩
      · exact Or.inl ⟨(z.1, p), Prod.ext rfl hp⟩
      · exact Or.inr ⟨(z.1, p), Prod.ext rfl hp⟩)
    F₀.toHomotopy.toContinuousMap F₁.toHomotopy.toContinuousMap (by
      rintro ⟨t, p⟩ ⟨t', q⟩ e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨m, hm⟩ : g.j₀ p ∈ range (g.j₀ ∘ A.incl₁) :=
        g.range_inter ▸ ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
      obtain rfl : A.incl₁ m = p := g.isClosedEmbedding₀.injective hm
      obtain rfl : B.incl₀ (f.toDiffeomorph m) = q :=
        g.isClosedEmbedding₁.injective ((g.glue m).symm.trans e)
      show F₀ (t, _) = F₁ (t, _)
      rw [F₀.eq_fst t (A.range_union ▸ Or.inr ⟨m, rfl⟩),
        F₁.eq_fst t (B.range_union ▸ Or.inl ⟨_, rfl⟩), ← ha, ← hb, g.glue])
  refine ⟨⟨⟨H, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · rcases (g.range_union.symm ▸ mem_univ z : z ∈ range g.j₀ ∪ range g.j₁) with
      ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (hH₀ (0, p)).trans ((F₀.apply_zero p).trans (ha p).symm)
    · exact (hH₁ (0, p)).trans ((F₁.apply_zero p).trans (hb p).symm)
  · rcases (g.range_union.symm ▸ mem_univ z : z ∈ range g.j₀ ∪ range g.j₁) with
      ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (hH₀ (1, p)).trans ((F₀.apply_one p).trans (ha' p).symm)
    · exact (hH₁ (1, p)).trans ((F₁.apply_one p).trans (hb' p).symm)
  · rw [← W.range_union] at hz
    rcases hz with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨m, rfl⟩ := g.base₀.toDiffeomorph.surjective m
      refine ((congrArg (fun z => H (t, z)) (g.incl₀_comp m).symm).trans ?_).trans
        (congrArg u (g.incl₀_comp m))
      rw [ha]
      exact (hH₀ (t, _)).trans (F₀.eq_fst t (A.range_union ▸ Or.inl ⟨_, rfl⟩))
    · obtain ⟨m, rfl⟩ := g.base₁.toDiffeomorph.surjective m
      refine ((congrArg (fun z => H (t, z)) (g.incl₁_comp m).symm).trans ?_).trans
        (congrArg u (g.incl₁_comp m))
      rw [hb]
      exact (hH₁ (t, _)).trans (F₁.eq_fst t (B.range_union ▸ Or.inr ⟨_, rfl⟩))

variable (g : XCobordism.Gluing A B W f) (V : HQFT.Cobordism.{0} 2)

/-- **The smooth embedding of a composite**: two embeddings of the pieces of a gluing which meet
along the seam, smoothly in some collars, extend to the composite after adjusting the pieces by
diffeomorphisms homotopic to the identity relative to their boundaries. -/
theorem exists_seamMap {i₀ : A.W → V.W} {i₁ : B.W → V.W}
    (hs₀ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i₀) (hi₀ : Injective i₀)
    (hp₀ : A.orientation.IsPreserving V.orientation i₀)
    (hs₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i₁) (hi₁ : Injective i₁)
    (hp₁ : B.orientation.IsPreserving V.orientation i₁)
    (hmeet : ∀ a b, i₀ a = i₁ b ↔ ∃ m, a = A.incl₁ m ∧ b = B.incl₀ (f.toDiffeomorph m))
    {d₀ : EuclideanHalfSpace 1 × A.xBase₁.M → A.W} {d₁ : EuclideanHalfSpace 1 × A.xBase₁.M → B.W}
    (hd₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ d₀) (hdi₀ : Injective d₀)
    (hd₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ d₁) (hdi₁ : Injective d₁)
    (he₀ : ∀ m, d₀ (halfLineMk 0, m) = A.incl₁ m)
    (he₁ : ∀ m, d₁ (halfLineMk 0, m) = B.incl₀ (f.toDiffeomorph m))
    (hseam : ∀ m, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × A.xBase₁.M => if p.1 ≤ 0 then i₀ (d₀ (halfLineMk (-p.1), p.2))
        else i₁ (d₁ (halfLineMk p.1, p.2))) (0, m)) :
    ∃ (Φ₀ : A.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ A.W)
      (Φ₁ : B.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.W) (k : W.W → V.W),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k ∧ IsClosedEmbedding k ∧
      W.orientation.IsPreserving V.orientation k ∧
      range k = range i₀ ∪ range i₁ ∧
      (∀ a, k (g.j₀ a) = i₀ (Φ₀ a)) ∧ (∀ b, k (g.j₁ b) = i₁ (Φ₁ b)) ∧
      (ContinuousMap.id A.W).HomotopicRel ⟨Φ₀, Φ₀.continuous⟩
        ((𝓡∂ (2 + 1)).boundary A.W) ∧
      (ContinuousMap.id B.W).HomotopicRel ⟨Φ₁, Φ₁.continuous⟩
        ((𝓡∂ (2 + 1)).boundary B.W) := by
  obtain ⟨c₀, c₁, ⟨hc₀, hci₀, hce₀⟩, ⟨hc₁, hci₁, hce₁⟩, hgseam⟩ := exists_fitting_collars g
  obtain ⟨Φ₀, ε₀, hε₀, hn₀, ho₀, hh₀⟩ := exists_adjusted hc₀ hci₀ hd₀ hdi₀
    (fun m => (hce₀ m).trans (he₀ m).symm) isOpen_univ fun m => mem_univ _
  obtain ⟨Φ₁, ε₁, hε₁, hn₁, ho₁, hh₁⟩ := exists_adjusted hc₁ hci₁ hd₁ hdi₁
    (fun m => (hce₁ m).trans (he₁ m).symm) isOpen_univ fun m => mem_univ _
  simp only [compl_univ, empty_union] at hh₀ hh₁
  have hb₀ : ∀ m, Φ₀ (A.incl₁ m) = A.incl₁ m := fun m =>
    (hh₀.fst_eq_snd (A.range_union ▸ Or.inr ⟨m, rfl⟩)).symm
  have hb₁ : ∀ m, Φ₁ (B.incl₀ m) = B.incl₀ m := fun m =>
    (hh₁.fst_eq_snd (B.range_union ▸ Or.inl ⟨m, rfl⟩)).symm
  have hsurj : ∀ z, z ∈ range g.j₀ ∪ range g.j₁ := fun z => g.range_union.symm ▸ mem_univ z
  obtain ⟨k, hk₀, hk₁⟩ := exists_map_of_cover (j₁' := i₀ ∘ Φ₀) (j₂' := i₁ ∘ Φ₁)
    g.isClosedEmbedding₀.injective g.isClosedEmbedding₁.injective g.range_union fun a b e => by
      obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, e.symm⟩⟩
      obtain rfl : A.incl₁ m = a := g.isClosedEmbedding₀.injective hm
      obtain rfl : B.incl₀ (f.toDiffeomorph m) = b :=
        g.isClosedEmbedding₁.injective ((g.glue m).symm.trans e)
      exact (hmeet _ _).2 ⟨m, hb₀ m, hb₁ _⟩
  -- the bicollars correspond near the seam
  let β := fun p : ℝ × A.xBase₁.M => if p.1 ≤ 0 then g.j₀ (c₀ (halfLineMk (-p.1), p.2))
    else g.j₁ (c₁ (halfLineMk p.1, p.2))
  let β' := fun p : ℝ × A.xBase₁.M => if p.1 ≤ 0 then i₀ (d₀ (halfLineMk (-p.1), p.2))
    else i₁ (d₁ (halfLineMk p.1, p.2))
  have hβ : ∀ m, ∀ᶠ p in 𝓝 ((0 : ℝ), m), k (β p) = β' p := fun m => by
    have hs : ∀ᶠ p : ℝ × A.xBase₁.M in 𝓝 (0, m), |p.1| < min ε₀ ε₁ :=
      (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using ⟨hε₀, hε₁⟩))
    filter_upwards [hs] with p hp
    simp only [β, β']
    split_ifs with h
    · refine (hk₀ _).trans (congrArg i₀ (hn₀ _ ?_))
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h)]
      exact (neg_le_abs _).trans_lt (hp.trans_le (min_le_left _ _))
    · refine (hk₁ _).trans (congrArg i₁ (hn₁ _ ?_))
      rw [halfLineCoord_mk_of_nonneg (not_le.1 h).le]
      exact (le_abs_self _).trans_lt (hp.trans_le (min_le_right _ _))
  have hβ0 : ∀ m, β (0, m) = g.j₀ (A.incl₁ m) := fun m => by
    simp only [β, le_refl, if_true, neg_zero, hce₀]
  have hsm : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k := fun z => by
    have hseam' : ∀ m, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ k (g.j₀ (A.incl₁ m)) :=
      fun m => hβ0 m ▸ contMDiffAt_of_comp (hgseam m) (hseam m).contMDiffAt (hβ m)
    rcases hsurj z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ range A.incl₁
      · obtain ⟨m, rfl⟩ := ha
        exact hseam' m
      · exact contMDiffAt_of_comp (isLocalDiffeomorphAt_gluing₀ g ha).1
          (hs₀.comp Φ₀.contMDiff a) (Eventually.of_forall hk₀)
    · by_cases hb : b ∈ range B.incl₀
      · obtain ⟨m, rfl⟩ := hb
        obtain ⟨m, rfl⟩ := f.toDiffeomorph.surjective m
        exact g.glue m ▸ hseam' m
      · exact contMDiffAt_of_comp (isLocalDiffeomorphAt_gluing₁ g hb).1
          (hs₁.comp Φ₁.contMDiff b) (Eventually.of_forall hk₁)
  have hki : Injective k := by
    have key : ∀ a b, k (g.j₀ a) = k (g.j₁ b) → g.j₀ a = g.j₁ b := fun a b e => by
      rw [hk₀, hk₁] at e
      obtain ⟨m, hm, hm'⟩ := (hmeet _ _).1 e
      rw [show a = A.incl₁ m from Φ₀.injective (hm.trans (hb₀ m).symm),
        show b = B.incl₀ (f.toDiffeomorph m) from Φ₁.injective (hm'.trans (hb₁ _).symm)]
      exact g.glue m
    intro z z' e
    rcases hsurj z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hsurj z' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [hk₀, hk₀] at e
      rw [Φ₀.injective (hi₀ e)]
    · exact key _ _ e
    · exact (key _ _ e.symm).symm
    · rw [hk₁, hk₁] at e
      rw [Φ₁.injective (hi₁ e)]
  refine ⟨Φ₀, Φ₁, k, hsm, hsm.continuous.isClosedEmbedding hki, ?_, ?_, hk₀, hk₁, hh₀, hh₁⟩
  · rw [ManifoldOrientation.isPreserving_iff_preservesAt] at ho₀ ho₁ hp₀ hp₁ ⊢
    have hd : ∀ z, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z := fun z =>
      (hsm z).mdifferentiableAt (by simp)
    have hpiece₀ : ∀ a, W.orientation.toOrientation.PreservesAt V.orientation.toOrientation k
        (g.j₀ a) := fun a => by
      refine Orientation.PreservesAt.of_comp_right
        ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₀ a) ?_ (hd _)
        ((g.contMDiff₀ a).mdifferentiableAt (by simp))
      exact ((hp₀ _).comp (ho₀ a) ((hs₀ _).mdifferentiableAt (by simp))
        (Φ₀.mdifferentiable (by simp) a)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hk₀ u).symm)
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hpiece₀ a
    · refine Orientation.PreservesAt.of_comp_right
        ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₁ b) ?_ (hd _)
        ((g.contMDiff₁ b).mdifferentiableAt (by simp))
      exact ((hp₁ _).comp (ho₁ b) ((hs₁ _).mdifferentiableAt (by simp))
        (Φ₁.mdifferentiable (by simp) b)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hk₁ u).symm)
  · refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      rcases hsurj z with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨_, (hk₀ a).symm⟩
      · exact Or.inr ⟨_, (hk₁ b).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨g.j₀ (Φ₀.symm a), (hk₀ _).trans (congrArg i₀ (Φ₀.apply_symm_apply a))⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨g.j₁ (Φ₁.symm b), (hk₁ _).trans (congrArg i₁ (Φ₁.apply_symm_apply b))⟩

end SeamMap

end ShortProofs.SurgeryHQFT

end
