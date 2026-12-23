/-
Systems of discs cut from a target.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarDisc
import Canon.Manifold3.EssentialDisc
import Mathlib.Topology.Separation.Hausdorff

/-!
# Systems of discs

Discs cut from a target are recorded by a list whose space is carried, with boundedly many affine
pieces, onto what the open bands about the discs leave, the ends of the bands being marked as
scars.  A disc of the list off the scars gives a system with one more disc.

## Main definitions

* `LowDimensionalTopology.Tower.IsDiscSystem`: such a system, with bounds on the list and on the pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_isDiscSystem_empty`: the system without discs.
* `LowDimensionalTopology.Tower.IsDiscSystem.exists_cut`: **one more disc**.
-/

open Set Function Topology NormalSurfaces Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A system of discs cut from a target.**  The space of the list `d` of at most `T` tetrahedra
is carried by `E`, one to one and with at most `K` pieces, onto what the open bands about the
finitely many discs `S` leave in the space of `dY`; the scars `G` are the ends of the bands, and
discs retreat into what is left. -/
structure IsDiscSystem (T K : ℕ) (dY d : ℕ × List (List ℕ))
    (G : Finset (Finset (Fin (d.1 + 1)))) (E : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ)
    (S : Set (tetrahedraSpace dY)) (c : S × ℝ → tetrahedraSpace dY) : Prop where
  isList : IsTetrahedronList d
  card_tetraList_le : (tetraList d).length ≤ T
  card_label_le : d.1 ≤ T
  isManifold : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)
  isIrreducible : Manifold3.IsIrreducible (tetrahedraSpace d)
  isScarring : IsScarring d G
  isBandFamily : IsBandFamily K S c
  exists_discs : ∃ (k : ℕ) (D : Fin k → Set (tetrahedraSpace dY)), (∀ i, IsClosed (D i)) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧ S = ⋃ i, D i ∧
    ∀ i, Nonempty (D i ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      (D i ∩ TopManifold.boundary 3 (tetrahedraSpace dY)).Nonempty
  continuousOn : ContinuousOn E (tetrahedraSpace d)
  injOn : InjOn E (tetrahedraSpace d)
  pieces : HasPiecesOn K E (tetrahedraSpace d)
  image_eq : E '' tetrahedraSpace d = Subtype.val '' (c '' {p | |p.2| < 1})ᶜ
  scar_iff : ∀ u : tetrahedraSpace d,
    u ∈ scarSet d G ↔ E u ∈ Subtype.val '' (c '' {p | |p.2| = 1})
  discsRetreat : DiscsRetreat univ (c '' {p | |p.2| < 1})ᶜ

variable {T K : ℕ} {dY : ℕ × List (List ℕ)}

/-- **The system without discs.** -/
theorem exists_isDiscSystem_empty (hY : IsTetrahedronList dY) (hT : (tetraList dY).length ≤ T)
    (hl : dY.1 ≤ T) (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY)) (hK : 1 ≤ K) :
    ∃ c, IsDiscSystem T K dY dY ∅ id ∅ c := by
  classical
  have := NormalSurfaces.compactSpace_tetrahedraSpace (d := dY)
  let c : (∅ : Set (tetrahedraSpace dY)) × ℝ → tetrahedraSpace dY := fun p => p.1.1
  have hemp : IsEmpty ((∅ : Set (tetrahedraSpace dY)) × ℝ) := ⟨fun p => p.1.2⟩
  have himage : ∀ A : Set ((∅ : Set (tetrahedraSpace dY)) × ℝ), c '' A = ∅ := fun A => by
    rw [eq_empty_of_isEmpty A, image_empty]
  have hscar : scarSet dY ∅ = ∅ := by simp [scarSet]
  refine ⟨c, hY, hT, hl, hman, hirr, ⟨by simp, by simp, hscar.symm ▸ empty_subset _, ?_⟩,
    ⟨?_, fun x => x.2.elim, isCompact_empty, ⟨∅, by simp, by simp, by simp [himage], by simp⟩⟩,
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩,
    continuousOn_id, injOn_id _, (hasPiecesOn_affine (AffineMap.id ℝ _) _).mono hK, ?_, ?_, ?_⟩
  · exact ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      by simp [hscar]⟩
  · exact .of_continuous_injective_isOpenMap (continuous_of_discreteTopology)
      (injective_of_subsingleton _) fun A _ => by simp [himage]
  · simp [himage]
  · simp [himage, hscar]
  · exact fun f hf _ _ => ⟨f, hf, fun z _ => by simp [himage], fun _ _ => rfl⟩

/-- An embedding into the target turns open sets off the preimage of a closed set into open sets
when its range holds the complement of the closed set. -/
theorem isOpen_image_of_compl_subset_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) {B : Set Y} (hB : IsClosed B) (hBe : Bᶜ ⊆ range e)
    {O : Set X} (hO : IsOpen O) (hOB : O ⊆ e ⁻¹' Bᶜ) : IsOpen (e '' O) := by
  obtain ⟨O', hO', rfl⟩ := he.isInducing.isOpen_iff.1 hO
  have : e '' (e ⁻¹' O') = O' ∩ Bᶜ := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hx, hOB hx⟩) fun y hy => ?_
    obtain ⟨x, rfl⟩ := hBe hy.2
    exact ⟨x, hy.1, rfl⟩
  exact this ▸ hO'.inter hB.isOpen_compl

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}
  {E : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ} {S : Set (tetrahedraSpace dY)}
  {c : S × ℝ → tetrahedraSpace dY}

/-- The space of the list of a system sits in that of the target. -/
theorem IsDiscSystem.exists_embedding (h : IsDiscSystem T K dY d G E S c) :
    ∃ e : tetrahedraSpace d → tetrahedraSpace dY, IsEmbedding e ∧
      (∀ u, (e u : Fin (dY.1 + 1) → ℝ) = E u) ∧ range e = (c '' {p | |p.2| < 1})ᶜ := by
  have := NormalSurfaces.compactSpace_tetrahedraSpace (d := d)
  have hmaps : ∀ u : tetrahedraSpace d, E u ∈ tetrahedraSpace dY := fun u => by
    obtain ⟨z, -, hz⟩ := h.image_eq.subset ⟨u, u.2, rfl⟩
    exact hz ▸ z.2
  let e : tetrahedraSpace d → tetrahedraSpace dY := fun u => ⟨E u, hmaps u⟩
  have hec : Continuous e :=
    (h.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).subtype_mk _
  refine ⟨e, (hec.isClosedEmbedding fun u v huv =>
    Subtype.ext (h.injOn u.2 v.2 (congrArg Subtype.val huv))).isEmbedding, fun u => rfl, ?_⟩
  refine Subtype.val_injective.image_injective ?_
  rw [← h.image_eq, ← range_comp]
  exact (image_eq_range E _).symm

variable {T' K' L M : ℕ} {d' : ℕ × List (List ℕ)} {G' : Finset (Finset (Fin (d'.1 + 1)))}
  {E' : (Fin (d'.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ} {D : Set (tetrahedraSpace d)}
  {b : D × ℝ → tetrahedraSpace d}

/-- **One more disc.**  A band about an essential disc off the scars, whose image under the
embedding is few hulls with affine heights, and a list of what it leaves give a system. -/
theorem IsDiscSystem.exists_cut (h : IsDiscSystem T K dY d G E S c)
    (hY : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hb : IsBandFamily M D b) (hD : IsEssentialDisc D)
    (hoff : Disjoint (b '' {p | |p.2| ≤ 1}) (scarSet d G))
    (hhulls : ∃ F : Finset (Finset (Fin (dY.1 + 1) → ℝ)), F.card ≤ M ∧ (∀ C ∈ F, C.card ≤ 4) ∧
      E '' (Subtype.val '' (b '' {p | |p.2| ≤ 1})) = ⋃ C ∈ F, convexHull ℝ (C : Set _) ∧
      ∀ C ∈ F, ∃ A : (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ, ∀ p : D × ℝ, |p.2| ≤ 1 →
        E (b p) ∈ convexHull ℝ (C : Set (Fin (dY.1 + 1) → ℝ)) → A (E (b p)) = p.2)
    (hd' : IsTetrahedronList d') (hT' : (tetraList d').length ≤ T') (hl' : d'.1 ≤ T')
    (hman' : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d'))
    (hirr' : Manifold3.IsIrreducible (tetrahedraSpace d')) (hG' : IsScarring d' G')
    (hc' : ContinuousOn E' (tetrahedraSpace d')) (hi' : InjOn E' (tetrahedraSpace d'))
    (hp' : HasPiecesOn L E' (tetrahedraSpace d'))
    (himage : E' '' tetrahedraSpace d' = Subtype.val '' (b '' {p | |p.2| < 1})ᶜ)
    (hscar : ∀ u : tetrahedraSpace d', u ∈ scarSet d' G' ↔
      E' u ∈ Subtype.val '' (b '' {p | |p.2| = 1}) ∪ Subtype.val '' scarSet d G)
    (hr : DiscsRetreat univ (b '' {p | |p.2| < 1})ᶜ) (hKL : K * L ≤ K') (hKM : K + M ≤ K') :
    ∃ S' c', IsDiscSystem T' K' dY d' G' (E ∘ E') S' c' ∧ S'.Nonempty := by
  classical
  have := NormalSurfaces.compactSpace_tetrahedraSpace (d := d)
  have := NormalSurfaces.compactSpace_tetrahedraSpace (d := dY)
  obtain ⟨e, he, heE, hrange⟩ := h.exists_embedding
  have hinj := he.injective
  set B := c '' {p | |p.2| ≤ 1} with hBdef
  have hBcl : IsClosed B := h.isBandFamily.isClosed_band
  have hcinj := h.isBandFamily.isOpenEmbedding.injective
  have hsplit : ∀ z, z ∈ B ↔ z ∈ c '' {p | |p.2| < 1} ∨ z ∈ c '' {p | |p.2| = 1} := fun z => by
    simp only [hBdef, mem_image, mem_ofPred_eq, ← exists_or, ← or_and_right, ← le_iff_lt_or_eq]
  have hlevel : ∀ u, u ∈ scarSet d G ↔ e u ∈ c '' {p | |p.2| = 1} := fun u => by
    rw [h.scar_iff, ← heE, Subtype.val_injective.mem_set_image]
  have hnot : ∀ u, e u ∉ c '' {p | |p.2| < 1} := fun u => hrange.subset (mem_range_self u)
  have hU : ∀ u, e u ∈ Bᶜ ↔ u ∉ scarSet d G := fun u => by
    rw [mem_compl_iff, hsplit, hlevel]
    simp [hnot u]
  have hBe : Bᶜ ⊆ range e := fun z hz => hrange.symm ▸ fun hz' => hz ((hsplit z).2 (.inl hz'))
  -- the images of the new band and the old bands are apart
  set Q := e '' (b '' {p | |p.2| ≤ 1})
  have hQ : IsCompact Q := (hb.isClosed_band.isCompact).image he.continuous
  have hBQ : Disjoint B Q := disjoint_right.2 fun z ⟨u, hu, hz⟩ =>
    hz ▸ (hU u).2 (disjoint_left.1 hoff hu)
  obtain ⟨W, W', hW, hW', hBW, hQW', hWW'⟩ :=
    SeparatedNhds.of_isCompact_isCompact hBcl.isCompact hQ hBQ
  obtain ⟨c₁, hc₁, hc₁e, hc₁W⟩ := h.isBandFamily.exists_shrink hW hBW
  obtain ⟨b₁, hb₁, hb₁e, hb₁W⟩ := hb.exists_shrink
    ((hW'.preimage he.continuous).inter (hBcl.isOpen_compl.preimage he.continuous))
    fun u hu => ⟨hQW' ⟨u, hu, rfl⟩, (hU u).2 (disjoint_left.1 hoff hu)⟩
  -- the new band in the target
  let hσ : D ≃ₜ e '' D := he.homeomorphImage D
  let b₂ : ↥(e '' D) × ℝ → tetrahedraSpace dY := fun p => e (b₁ (hσ.symm p.1, p.2))
  have hb₂ : IsOpenEmbedding b₂ := by
    have hemb : IsEmbedding b₂ := he.comp (hb₁.isOpenEmbedding.comp
      (hσ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)).isEmbedding
    refine ⟨hemb, ?_⟩
    have : range b₂ = e '' range b₁ := by
      rw [← range_comp]
      exact Surjective.range_comp (hσ.symm.surjective.prodMap surjective_id) (e ∘ b₁)
    exact this ▸ isOpen_image_of_compl_subset_range he hBcl hBe hb₁.isOpenEmbedding.isOpen_range
      fun u hu => (hb₁W hu).2
  have himb : ∀ P : ℝ → Prop, (∀ r, P r → |r| ≤ 1) →
      b₂ '' {p | P p.2} = e '' (b '' {p | P p.2}) := fun P hP => by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨(hσ.symm p.1, p.2), hp, rfl⟩,
        congrArg e (hb₁e (hσ.symm p.1, p.2) (hP p.2 hp)).symm⟩
    · rintro ⟨_, ⟨⟨x, r⟩, hp, rfl⟩, rfl⟩
      exact ⟨(hσ x, r), hp, by simp [b₂, hb₁e (x, r) (hP r hp)]⟩
  have hfam : IsBandFamily M (e '' D) b₂ := by
    obtain ⟨F, hF, hF4, hcover, hh⟩ := hhulls
    refine ⟨hb₂, fun x => ?_, hb.isCompact.image he.continuous, F, hF, hF4, ?_, fun C hC => ?_⟩
    · show e (b₁ (hσ.symm x, 0)) = x
      rw [hb₁.apply_zero]
      exact congrArg Subtype.val (hσ.apply_symm_apply x)
    · rw [himb (fun r => |r| ≤ 1) fun _ => id, ← hcover, image_image, image_image, image_image,
        image_image]
      exact image_congr fun p _ => heE _
    · refine (hh C hC).imp fun A hA p hp hpC => ?_
      simp only [b₂, heE, hb₁e (hσ.symm p.1, p.2) hp] at hpC ⊢
      exact hA (hσ.symm p.1, p.2) hp hpC
  have hfar : Disjoint (range c₁) (range b₂) := (hWW'.mono hc₁W) (by
    rintro _ ⟨p, rfl⟩
    exact (hb₁W (mem_range_self _)).1)
  obtain ⟨c₂, hc₂, hc₂e⟩ := hc₁.exists_union hfam hfar
  have hnew : ∀ P : ℝ → Prop, (∀ r, P r → |r| ≤ 1) →
      c₂ '' {p | P p.2} = c '' {p | P p.2} ∪ e '' (b '' {p | P p.2}) := fun P hP => by
    rw [hc₂e, himb P hP, show c₁ '' {p | P p.2} = c '' {p | P p.2} from
      image_congr fun p hp => hc₁e p (hP p.2 hp)]
  have hrest : (c₂ '' {p | |p.2| < 1})ᶜ = e '' (b '' {p | |p.2| < 1})ᶜ := by
    rw [hnew (fun r => |r| < 1) fun r hr => le_of_lt hr, compl_union, ← hrange]
    ext z
    constructor
    · rintro ⟨⟨u, rfl⟩, hz⟩
      exact ⟨u, fun hu => hz ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem_range_self u, fun hz => hu (hinj.mem_set_image.1 hz)⟩
  refine ⟨_, c₂, ⟨hd', hT', hl', hman', hirr', hG', hc₂.mono hKM, ?_,
    h.continuousOn.comp hc' ?_, h.injOn.comp hi' ?_, ?_, ?_, fun u => ?_, ?_⟩, ?_⟩
  · obtain ⟨k, P, hPc, hPd, hPS, hPball⟩ := h.exists_discs
    obtain ⟨⟨f, hf, hfD, hfb⟩, -⟩ := hD
    have hSD : ∀ i, Disjoint (P i) (e '' D) := fun i => disjoint_left.2 fun z hz hz' => by
      have hzS : z ∈ S := hPS.symm.subset (mem_iUnion.2 ⟨i, hz⟩)
      obtain ⟨x, hx, rfl⟩ := hz'
      exact disjoint_left.1 hBQ ⟨(⟨_, hzS⟩, 0), by simp, h.isBandFamily.apply_zero _⟩
        ⟨x, ⟨(⟨x, hx⟩, 0), by simp, hb.apply_zero _⟩, rfl⟩
    refine ⟨k + 1, Fin.snoc (α := fun _ => Set (tetrahedraSpace dY)) P (e '' D), fun i => ?_,
      fun i j hij => ?_, ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using (hb.isCompact.image he.continuous).isClosed
      | cast i => simpa using hPc i
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (hSD j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using hSD i
        | cast j => simpa using hPd fun e => hij (congrArg _ e)
    · refine Subset.antisymm (union_subset ?_ ?_) (iUnion_subset fun i => ?_)
      · rw [hPS]
        exact iUnion_subset fun i => subset_iUnion_of_subset i.castSucc (by simp)
      · exact subset_iUnion_of_subset (Fin.last k) (by simp)
      · induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          rw [Fin.snoc_castSucc, hPS]
          exact (subset_iUnion P i).trans subset_union_left
    · induction i using Fin.lastCases with
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hPball i
      | last =>
        rw [Fin.snoc_last]
        refine ⟨⟨(hσ.symm.trans ((Homeomorph.setCongr hfD.symm).trans
          hf.toHomeomorph.symm) : _)⟩, ?_⟩
        -- the rim lies in the boundary
        set z : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
        have hz : f z ∈ TopManifold.boundary 3 (tetrahedraSpace d) :=
          hfb.superset (show ‖(z : ℂ)‖ = 1 by simp [z])
        have hzD : f z ∈ D := hfD.subset (mem_range_self z)
        have hzU : e (f z) ∈ Bᶜ := (hU _).2
          (disjoint_left.1 hoff ⟨(⟨_, hzD⟩, 0), by simp, hb.apply_zero _⟩)
        have hopen : IsOpen (e ⁻¹' Bᶜ) := hBcl.isOpen_compl.preimage he.continuous
        have hoe : IsOpenEmbedding fun u : ↥(e ⁻¹' Bᶜ) => e u := by
          refine ⟨he.comp IsEmbedding.subtypeVal, ?_⟩
          rw [range_comp' e Subtype.val, Subtype.range_coe]
          exact isOpen_image_of_compl_subset_range he hBcl hBe hopen subset_rfl
        refine ⟨e (f z), ⟨f z, hzD, rfl⟩, ?_⟩
        rw [hY.boundary_eq_other]
        rw [h.isManifold.boundary_eq_other] at hz
        exact (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hoe ⟨f z, hzU⟩).2
          ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal
            ⟨f z, hzU⟩).1 hz)
  · intro u hu
    obtain ⟨z, -, hz⟩ := himage.subset ⟨u, hu, rfl⟩
    exact hz ▸ z.2
  · intro u hu
    obtain ⟨z, -, hz⟩ := himage.subset ⟨u, hu, rfl⟩
    exact hz ▸ z.2
  · refine (h.pieces.comp hp' fun u hu => ?_).mono hKL
    obtain ⟨z, -, hz⟩ := himage.subset ⟨u, hu, rfl⟩
    exact hz ▸ z.2
  · rw [hrest, image_comp, himage, image_image, image_image]
    exact image_congr fun u _ => (heE u).symm
  · obtain ⟨v, -, hv⟩ := himage.subset ⟨u, u.2, rfl⟩
    rw [hscar, hnew (fun r => |r| = 1) fun r hr => le_of_eq hr, comp_apply, ← hv, ← heE]
    simp only [mem_union, Subtype.val_injective.mem_set_image, hinj.mem_set_image, hlevel]
    exact or_comm
  · rw [hrest]
    refine (h.discsRetreat.trans ?_ (hrange ▸ image_subset_range _ _))
    rw [← hrange, ← image_univ]
    exact discsRetreat_image (he.comp IsEmbedding.subtypeVal) (subset_univ _) hr
  · obtain ⟨⟨f, -, hfD, -⟩, -⟩ := hD
    exact .inr ((hfD ▸ range_nonempty f).image e)

end LowDimensionalTopology.Tower
