import Canon.BlobComplex.Configuration
import Canon.BlobComplex.Fields.Sanity
import Canon.BlobComplex.Manifold.Sanity
import Canon.Lemmas.BlobComplex.Stages

/-!
# Tests for configurations of blobs

* The whole of a ball is a configuration of one blob and a twig; no blobs form a configuration.
* Half of an interval cut at its middle is a blob: blobs need not be components.
* A repeated blob is no configuration, nor is the whole circle.
* Two blobs of a configuration, embedded or glued, are nested or have disjoint interiors.
* The first and the last manifold of a decomposition are stages, and each stage splits its map;
  the target is a stage only through the composite of the gluings, before the last homeomorphism.
* The stages of the box cut into four cells are the four cells, the two halves and the box.
* The interval glued up to the circle is a glued blob though no embedded one; cutting elsewhere
  gives another blob with the same points; half the circle lies inside it as a second blob.
* An embedded blob is a glued blob, the set of its embedded parametrisations.
-/

noncomputable section

open Set Topology

namespace BlobComplex.ConfigurationSanity

open ManifoldSanity

/-- The empty manifold. -/
def empty (n : ℕ) : Manifold n where
  carrier := Empty
  isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩

/-- A manifold with nothing added. -/
def sumEmpty {n : ℕ} (P : Manifold n) : P.sum (empty n) ≃ₜ P :=
  Homeomorph.sumEmpty P Empty

variable {n : ℕ} {M : Manifold (n + 1)}

/-- A ball is itself a configuration of one blob. -/
theorem isBlobConfiguration_univ (hM : M.IsBall) :
    IsBlobConfiguration ![(univ : Set M)] ∧ IsTwigBlob ![(univ : Set M)] 0 := by
  refine ⟨⟨Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), fun i => ?_⟩,
    fun j h => h.2 (Subsingleton.elim j 0 ▸ subset_rfl)⟩
  refine ⟨M, M, empty (n + 1), _, _, sumEmpty M, .here _, hM,
    fun _ _ h => h, ?_⟩
  fin_cases i
  exact range_eq_univ.2 fun x => ⟨x, rfl⟩

/-- No blobs form a configuration. -/
theorem isBlobConfiguration_empty : IsBlobConfiguration (![] : Fin 0 → Set M) :=
  ⟨Function.injective_of_subsingleton _, M, .homeo (Homeomorph.refl M), fun i => i.elim0⟩

/-- A repeated blob is not allowed. -/
theorem not_isBlobConfiguration_repeated (B : Set M) : ¬IsBlobConfiguration ![B, B] := fun h => by
  have := h.1 (a₁ := 0) (a₂ := 1) rfl
  simp at this

/-- The whole circle is no blob. -/
theorem not_isBlobConfiguration_circle : ¬IsBlobConfiguration ![(univ : Set circle)] := fun h => by
  obtain ⟨-, M₀, h, hh⟩ := h
  obtain ⟨Z, P, R, d₁, d₂, e, -, hP, hinj, hrange⟩ := hh 0
  have hc : Continuous fun p => d₂.proj (e (Sum.inl p)) :=
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  let f : P ≃ₜ circle := hc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, range_eq_univ.1 hrange⟩)
  exact (isBall_ball_and_not_circle 0).2 (hP.map f.symm.trans)

/-- A stage splits the map of the decomposition; the first and the last manifold are stages. -/
theorem isStage_first_last {X W : Manifold (n + 1)} (g : Gluing X W) :
    (GluingSequence.glue g (.homeo (Homeomorph.refl W))).IsStage (.homeo (Homeomorph.refl X))
        (.glue g (.homeo (Homeomorph.refl W))) ∧
      (GluingSequence.glue g (.homeo (Homeomorph.refl W))).IsStage
        (.glue g (.homeo (Homeomorph.refl W))) (.homeo (Homeomorph.refl W)) :=
  ⟨.here _, .later g (.here _)⟩

/-- A stage splits the map of the decomposition. -/
theorem isStage_proj {X W Z : Manifold (n + 1)} {h : GluingSequence X W} {d₁ : GluingSequence X Z}
    {d₂ : GluingSequence Z W} (H : h.IsStage d₁ d₂) (x : X) : d₂.proj (d₁.proj x) = h.proj x :=
  H.proj_proj x

/-- If an interior point of one ball of a decomposition goes to a point of another, their images
are nested. -/
theorem range_subset_or_subset {M₀ Z P R Z' Q R' : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {d₁' : GluingSequence M₀ Z'}
    {d₂' : GluingSequence Z' M} {e : P.sum R ≃ₜ Z} {e' : Q.sum R' ≃ₜ Z'}
    (hs : h.IsStage d₁ d₂) (hs' : h.IsStage d₁' d₂') (hP : P.IsBall) (hQ : Q.IsBall) {p₀ : P}
    (hp₀ : p₀ ∉ TopManifold.boundary (n + 1) P)
    (hmem : d₂.proj (e (Sum.inl p₀)) ∈ range fun q => d₂'.proj (e' (Sum.inl q))) :
    range (fun p => d₂.proj (e (Sum.inl p))) ⊆ range (fun q => d₂'.proj (e' (Sum.inl q))) ∨
      range (fun q => d₂'.proj (e' (Sum.inl q))) ⊆ range fun p => d₂.proj (e (Sum.inl p)) := by
  obtain ⟨q₀, hq₀⟩ := hmem
  have hint : e (Sum.inl p₀) ∉ TopManifold.boundary (n + 1) Z := fun h => hp₀
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p₀).1 h)
  rcases hs.comparable (MapModel.maps (n + 1) Unit) hs' with ⟨d, hd, -⟩ | ⟨d, hd, -⟩
  · left
    have := hP.preconnectedSpace
    have hclopen : IsClopen (range fun q => e' (Sum.inl q)) :=
      ⟨(isCompact_range (e'.continuous.comp continuous_inl)).isClosed,
        (e'.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range⟩
    have hall : (fun p => d.proj (e (Sum.inl p))) ⁻¹' range (fun q => e' (Sum.inl q)) = univ :=
      (hclopen.preimage (d.proj.continuous.comp (e.continuous.comp continuous_inl))).eq_univ
        ⟨p₀, q₀, (d₂'.eq_of_proj_eq (d.proj_notMem_boundary hint)
          ((hd _).symm.trans hq₀.symm)).symm⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hall.symm.subset (mem_univ p)
    exact ⟨q, (congrArg _ hq).trans (hd _).symm⟩
  · right
    have := hQ.preconnectedSpace
    have hclopen : IsClopen (range fun p => e (Sum.inl p)) :=
      ⟨(isCompact_range (e.continuous.comp continuous_inl)).isClosed,
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpen_range⟩
    have hall : (fun q => d.proj (e' (Sum.inl q))) ⁻¹' range (fun p => e (Sum.inl p)) = univ :=
      (hclopen.preimage (d.proj.continuous.comp (e'.continuous.comp continuous_inl))).eq_univ
        ⟨q₀, p₀, d₂.eq_of_proj_eq hint (hq₀.symm.trans (hd _))⟩
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hall.symm.subset (mem_univ q)
    exact ⟨p, (congrArg _ hp).trans (hd _).symm⟩

/-- If an interior point of one blob lies in another, they are nested. -/
theorem subset_or_subset {M₀ Z P R Z' Q R' : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {B B' : Set M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M}
    {d₁' : GluingSequence M₀ Z'} {d₂' : GluingSequence Z' M} {e : P.sum R ≃ₜ Z}
    {e' : Q.sum R' ≃ₜ Z'} (hB : IsBlobAt h B d₁ d₂ e) (hB' : IsBlobAt h B' d₁' d₂' e')
    {p₀ : P} (hp₀ : p₀ ∉ TopManifold.boundary (n + 1) P) (hmem : d₂.proj (e (Sum.inl p₀)) ∈ B') :
    B ⊆ B' ∨ B' ⊆ B := by
  obtain ⟨hs, hP, -, rfl⟩ := hB
  obtain ⟨hs', hQ, -, rfl⟩ := hB'
  exact range_subset_or_subset hs hs' hP hQ hp₀ hmem

/-- A nonempty open part of a ball has a point off the boundary. -/
theorem exists_mem_notMem_boundary {P : Manifold (n + 1)} (hP : P.IsBall) {U : Set P}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ p ∈ U, p ∉ TopManifold.boundary (n + 1) P := by
  obtain ⟨ψ⟩ := hP
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage ψ.symm.continuous)
  have hpV : (ψ p).1 ∈ V := hVU.symm.subset (show ψ.symm (ψ p) ∈ U by simpa using hp)
  have hcl : (ψ p).1 ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact (ψ p).2
  obtain ⟨w, hwV, hw⟩ := mem_closure_iff.1 hcl V hV hpV
  let w' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨w, Metric.ball_subset_closedBall hw⟩
  refine ⟨ψ.symm w', hVU.subset (show w' ∈ Subtype.val ⁻¹' V from hwV), fun hb => ?_⟩
  have hsphere :=
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding ψ.isOpenEmbedding (ψ.symm w')).2 hb
  rw [ψ.apply_symm_apply, TopManifold.boundary_closedBall] at hsphere
  exact (mem_ball_zero_iff.1 hw).ne hsphere

/-- Two balls of one decomposition are nested in `M` or their interiors in `M` are disjoint. -/
theorem range_nested_or_disjoint {M₀ Z P R Z' Q R' : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {d₁' : GluingSequence M₀ Z'}
    {d₂' : GluingSequence Z' M} {e : P.sum R ≃ₜ Z} {e' : Q.sum R' ≃ₜ Z'}
    (hs : h.IsStage d₁ d₂) (hs' : h.IsStage d₁' d₂') (hP : P.IsBall) (hQ : Q.IsBall) :
    range (fun p => d₂.proj (e (Sum.inl p))) ⊆ range (fun q => d₂'.proj (e' (Sum.inl q))) ∨
      range (fun q => d₂'.proj (e' (Sum.inl q))) ⊆ range (fun p => d₂.proj (e (Sum.inl p))) ∨
      Disjoint (interior (range fun p => d₂.proj (e (Sum.inl p))))
        (interior (range fun q => d₂'.proj (e' (Sum.inl q)))) := by
  refine or_assoc.1 (or_iff_not_imp_right.2 fun hd => ?_)
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 hd
  obtain ⟨p, hp⟩ := interior_subset hx
  have hc : Continuous fun p => d₂.proj (e (Sum.inl p)) :=
    d₂.proj.continuous.comp (e.continuous.comp continuous_inl)
  obtain ⟨p₀, hp₀, hint⟩ := exists_mem_notMem_boundary hP
    ((isOpen_interior.inter isOpen_interior).preimage hc) ⟨p, hp ▸ hx, hp ▸ hx'⟩
  exact range_subset_or_subset hs hs' hP hQ hint (interior_subset hp₀.2)

/-- The blobs of a configuration are pairwise nested or have disjoint interiors. -/
theorem nested_or_disjoint {m : ℕ} {B : Fin m → Set M} (hB : IsBlobConfiguration B)
    (i j : Fin m) :
    B i ⊆ B j ∨ B j ⊆ B i ∨ Disjoint (interior (B i)) (interior (B j)) := by
  obtain ⟨-, M₀, h, hh⟩ := hB
  obtain ⟨Z, P, R, d₁, d₂, e, hs, hP, -, hr⟩ := hh i
  obtain ⟨Z', Q, R', d₁', d₂', e', hs', hQ, -, hr'⟩ := hh j
  rw [← hr, ← hr']
  exact range_nested_or_disjoint hs hs' hP hQ

/-- The same for blobs that may be glued to themselves. -/
theorem glued_nested_or_disjoint {m : ℕ} {B : Fin m → GluedBlob M}
    (hB : IsGluedBlobConfiguration B) (i j : Fin m) :
    blobSupport (B i) ⊆ blobSupport (B j) ∨ blobSupport (B j) ⊆ blobSupport (B i) ∨
      Disjoint (interior (blobSupport (B i))) (interior (blobSupport (B j))) := by
  obtain ⟨-, M₀, h, hh⟩ := hB
  obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
  obtain ⟨Z', Q, R', d₁', d₂', e', hat'⟩ := hh j
  rw [hat.blobSupport_eq, hat'.blobSupport_eq]
  exact range_nested_or_disjoint hat.1 hat'.1 hat.2.1 hat'.2.1

/-- The interval `[0, 1]` is a blob of `[0, 2]` cut at `1`. -/
theorem isBlobConfiguration_half : IsBlobConfiguration (M := doubled)
    ![{x : doubled | (x : Icc (0 : ℝ) 2).1 ≤ 1}] := by
  refine ⟨Function.injective_of_subsingleton _, _, .glue attachEnd (.homeo (Homeomorph.refl _)),
    fun i => ⟨_, interval, point.prodInterval, _, _, Homeomorph.refl _, .here _, ?_, ?_, ?_⟩⟩
  · let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
    exact ⟨(iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans (φ.subtype fun v => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]
      exact abs_le).symm⟩
  · intro p q h
    exact Subtype.ext (congrArg (fun x : Icc (0 : ℝ) 2 => x.1) h)
  · fin_cases i
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact (p : unitInterval).2.2
    · intro hx; exact ⟨(⟨x.1, x.2.1, hx⟩ : unitInterval), rfl⟩

/-- A blob may be a proper part of a connected manifold. -/
theorem exists_isBlobConfiguration_ne_univ :
    ∃ (M : Manifold 1) (B : Set M), IsBlobConfiguration ![B] ∧ PreconnectedSpace M ∧
      B.Nonempty ∧ B ≠ univ := by
  refine ⟨doubled, _, isBlobConfiguration_half,
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 2)),
    ⟨(⟨0, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 2), show (0 : ℝ) ≤ 1 by norm_num⟩, fun h => ?_⟩
  exact absurd (show (2 : ℝ) ≤ 1 from
    h.symm.subset (mem_univ (⟨2, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 2))) (by norm_num)

/-- A decomposition without gluings has only its first manifold as a stage: the target is not
one, unless the homeomorphism is the identity. -/
theorem not_isStage_target : ∀ {k : ℕ} {X : Manifold k} (e : X ≃ₜ X), e ≠ Homeomorph.refl X →
    ¬(GluingSequence.homeo e).IsStage (.homeo e) (.homeo (Homeomorph.refl X)) := by
  intro k X e he h
  cases h
  exact he rfl

open ChainFactorization.BlobGluing in
/-- The stages of the decomposition of the box into four cells are the four cells, the two
halves and the box, each with the map of the steps before it. -/
theorem isStage_decomposition_iff {Z : Manifold 3} (d₁ : GluingSequence fourCells Z)
    (d₂ : GluingSequence Z box.manifold) :
    decomposition.IsStage d₁ d₂ ↔
      (fourCells = Z ∧ HEq d₁ (GluingSequence.homeo (Homeomorph.refl fourCells)) ∧
        HEq d₂ decomposition) ∨
      (twoHalves = Z ∧
        HEq d₁ (GluingSequence.glue firstStep (.homeo (Homeomorph.refl twoHalves))) ∧
        HEq d₂ (GluingSequence.glue secondStep (.homeo (Homeomorph.refl box.manifold)))) ∨
      (box.manifold = Z ∧
        HEq d₁ decomposition ∧
        HEq d₂ (GluingSequence.homeo (Homeomorph.refl box.manifold))) := by
  constructor
  · intro H
    cases H with
    | here => exact Or.inl ⟨rfl, HEq.rfl, HEq.rfl⟩
    | later _ H =>
      cases H with
      | here => exact Or.inr (Or.inl ⟨rfl, HEq.rfl, HEq.rfl⟩)
      | later _ H =>
        cases H
        exact Or.inr (Or.inr ⟨rfl, HEq.rfl, HEq.rfl⟩)
  · rintro (⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩) <;>
      obtain rfl := eq_of_heq h₁ <;> obtain rfl := eq_of_heq h₂
    · exact .here _
    · exact .later _ (.here _)
    · exact .later _ (.later _ (.here _))

open ChainFactorization.BlobGluing in
/-- The first and the fourth cell are components of the first stage, and their images in the box
are the quarter `x, y ≥ 0` and the part of `x ≤ 0` below the wave. -/
theorem image_cells_box :
    decomposition.IsStage (.homeo (Homeomorph.refl fourCells)) decomposition ∧
      (range (fun x => decomposition.proj (Sum.inl (Sum.inl x))) =
        {p : box.manifold | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2.1}) ∧
      range (fun x => decomposition.proj (Sum.inr (Sum.inr x))) =
        {p : box.manifold | p.1.1 ≤ 0 ∧ p.1.2.1 ≤ wave p.1.2.2} := by
  refine ⟨.here _, Set.ext fun p => ⟨?_, fun h => ?_⟩, Set.ext fun p => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.2.1.1, x.2.2.1.1⟩
  · exact ⟨⟨p.1, ⟨h.1, p.2.1.2⟩, ⟨h.2, p.2.2.1.2⟩, p.2.2.2⟩, Subtype.ext rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.2.1.2, x.2.2.1.2⟩
  · exact ⟨⟨p.1, ⟨p.2.1.1, h.1⟩, ⟨p.2.2.1.1, h.2⟩, p.2.2.2⟩, Subtype.ext rfl⟩

/-! ### Blobs glued to themselves -/

/-- The interval is a ball. -/
theorem isBall_interval : interval.IsBall := by
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph
  exact ⟨(iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm.trans (φ.subtype fun v => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)]
    exact abs_le).symm⟩

/-- The interval glued up at its ends, as a blob of the circle. -/
def circleBlob : GluedBlob circle :=
  parametrisations (P := interval) closeUp.proj

/-- It covers the circle. -/
theorem blobSupport_circleBlob : blobSupport circleBlob = univ :=
  (blobSupport_parametrisations isBall_interval closeUp.proj.continuous).trans
    (range_eq_univ.2 closeUp.proj_surjective)

/-- The whole circle, as the glued interval, is a blob. -/
theorem isGluedBlobConfiguration_circle :
    IsGluedBlobConfiguration ![parametrisations (P := interval) (M := circle) closeUp.proj] := by
  refine ⟨Function.injective_of_subsingleton _, interval,
    .glue closeUp (.homeo (Homeomorph.refl circle)), fun i => ?_⟩
  refine ⟨interval, interval, empty 1, _, _, sumEmpty interval, .here _, isBall_interval, ?_⟩
  fin_cases i
  rfl

/-- A blob does not depend on the parametrisation of its ball. -/
theorem parametrisations_comp {P P' : Manifold (n + 1)} (e : P' ≃ₜ P) (f : P → M) :
    parametrisations (f ∘ e) = parametrisations f := by
  ext c
  exact ⟨fun ⟨φ, h⟩ => ⟨φ.trans e, h⟩, fun ⟨φ, h⟩ =>
    ⟨φ.trans e.symm, h.trans (funext fun x => congrArg f (e.apply_symm_apply (φ x)).symm)⟩⟩

/-- The circle cut at another point is another blob with the same points as the configuration of
the circle cut at `0`. -/
theorem parametrisations_windFrom_ne {r : UnitAddCircle} (hr : r ≠ 0) :
    IsGluedBlobConfiguration ![parametrisations (P := interval) (M := circle) closeUp.proj] ∧
    parametrisations (M := circle) (P := interval)
        (⟨fun t : unitInterval => r + ((t : ℝ) : UnitAddCircle),
          continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)⟩ :
            C(unitInterval, UnitAddCircle)) ≠
      parametrisations (P := interval) closeUp.proj := by
  refine ⟨isGluedBlobConfiguration_circle, ?_⟩
  let wind : C(interval, circle) :=
    (⟨fun t : unitInterval => r + ((t : ℝ) : UnitAddCircle),
      continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)⟩ :
        C(unitInterval, UnitAddCircle))
  intro h
  obtain ⟨φ⟩ := isBall_interval
  obtain ⟨φ', hφ'⟩ := h.subset
    (show (⟨_, wind.continuous.comp φ.symm.continuous⟩ : C(_, circle)) ∈ _
      from ⟨φ.symm, rfl⟩)
  have key : ∀ t : interval, closeUp.proj (φ' (φ t)) = wind t :=
    fun t => (congrFun hφ' (φ t)).symm.trans (congrArg wind (φ.symm_apply_apply t))
  have h0 : closeUp.proj (0 : unitInterval) = ((0 : ℝ) : UnitAddCircle) := rfl
  have h01 := (closeUp_proj 0).1
  have e0 : closeUp.proj (φ' (φ (0 : unitInterval))) = r :=
    (key _).trans (show r + ((0 : ℝ) : UnitAddCircle) = r by simp)
  have e1 : closeUp.proj (φ' (φ (1 : unitInterval))) = r :=
    (key _).trans (show r + ((1 : ℝ) : UnitAddCircle) = r by simp [AddCircle.coe_period])
  rcases (closeUp.proj_eq_iff _ _).1 (e0.trans e1.symm) with e | ⟨_, ⟨e, -⟩ | ⟨e, -⟩⟩
  · exact zero_ne_one (α := ℝ)
      (congrArg (Subtype.val : unitInterval → ℝ) (φ.injective (φ'.injective e)))
  · rw [e] at e0
    exact hr (e0.symm.trans h0)
  · rw [e] at e0
    exact hr (e0.symm.trans (h01.symm.trans h0))

/-- A repeated blob is not allowed. -/
theorem not_isGluedBlobConfiguration_repeated (B : GluedBlob M) :
    ¬IsGluedBlobConfiguration ![B, B] := fun h => by
  have := h.1 (a₁ := 0) (a₂ := 1) rfl
  simp at this

/-- The closing of the interval `[0, 2]` to the circle. -/
def closeDoubled : Gluing doubled circle :=
  closeUp.precomp (iccHomeoI (0 : ℝ) 2 two_pos)

/-- The lower half of the circle, from the stage before the last gluing. -/
def halfBlob : GluedBlob circle :=
  parametrisations (P := interval) fun t => closeDoubled.proj (attachEnd.proj (Sum.inl t))

/-- The point `0.75` is not in the lower half. -/
theorem notMem_blobSupport_halfBlob :
    (((3 / 4 : ℝ) : UnitAddCircle) : circle) ∉ blobSupport halfBlob := by
  intro h
  obtain ⟨(t : unitInterval), ht⟩ := (blobSupport_parametrisations isBall_interval
    (f := fun t : interval => closeDoubled.proj (attachEnd.proj (Sum.inl t)))
    (closeDoubled.proj.continuous.comp (attachEnd.proj.continuous.comp continuous_inl))).subset h
  change ((((t : ℝ) - 0) / (2 - 0) : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) at ht
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩ (by norm_num)] at ht
  linarith [t.2.2]

/-- Half the circle inside the whole glued one is a configuration of two nested blobs. -/
theorem isGluedBlobConfiguration_nested :
    IsGluedBlobConfiguration ![halfBlob, parametrisations (P := doubled) closeDoubled.proj] := by
  have hball : doubled.IsBall :=
    isBall_interval.map fun e => (iccHomeoI (0 : ℝ) 2 two_pos).trans e
  have hne : halfBlob ≠ parametrisations (P := doubled) closeDoubled.proj := fun h => by
    refine notMem_blobSupport_halfBlob ?_
    rw [h, blobSupport_parametrisations hball closeDoubled.proj.continuous]
    exact closeDoubled.proj_surjective _
  refine ⟨?_, interval.sum point.prodInterval,
    .glue attachEnd (.glue closeDoubled (.homeo (Homeomorph.refl circle))), fun i => ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  fin_cases i
  · exact ⟨_, interval, point.prodInterval, _, _, Homeomorph.refl _, .here _, isBall_interval, rfl⟩
  · exact ⟨doubled, doubled, empty 1, _, _, sumEmpty doubled, .later _ (.here _), hball, rfl⟩

/-- The embedded parametrisations of a part of `M`. -/
def embeddedBlob (B : Set M) : GluedBlob M :=
  {c | Function.Injective c ∧ range c = B}

/-- The blob of an embedded ball consists of its embedded parametrisations. -/
theorem parametrisations_eq_embeddedBlob {P : Manifold (n + 1)} {f : P → M} (hf : Continuous f)
    (hinj : Function.Injective f) :
    parametrisations f = embeddedBlob (range f) := by
  ext c
  constructor
  · rintro ⟨φ, hc⟩
    exact ⟨hc ▸ hinj.comp φ.injective, hc ▸ φ.surjective.range_comp f⟩
  · rintro ⟨hc, hr⟩
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let e : P ≃ₜ range f := (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph
    let c' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → range f :=
      fun x => ⟨c x, hr ▸ mem_range_self x⟩
    have hbij : Function.Bijective c' :=
      ⟨fun a b h => hc (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := hr.symm.subset hy
        exact ⟨x, rfl⟩⟩
    let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ range f :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c' hbij)
        (c.continuous.subtype_mk _)
    exact ⟨g.trans e.symm,
      funext fun x => (congrArg Subtype.val (e.apply_symm_apply (g x))).symm⟩

/-- An embedded ball component gives a glued blob. -/
theorem isGluedBlobAt_embeddedBlob {M₀ Z P R : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {B : Set M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}
    (hat : IsBlobAt h B d₁ d₂ e) : IsGluedBlobAt h (embeddedBlob B) d₁ d₂ e :=
  ⟨hat.1, hat.2.1, ((parametrisations_eq_embeddedBlob
    (d₂.proj.continuous.comp (e.continuous.comp continuous_inl)) hat.2.2.1).trans
      (congrArg embeddedBlob hat.2.2.2)).symm⟩

/-- The points of an embedded blob are the ball. -/
theorem blobSupport_embeddedBlob {M₀ Z P R : Manifold (n + 1)} {h : GluingSequence M₀ M}
    {B : Set M} {d₁ : GluingSequence M₀ Z} {d₂ : GluingSequence Z M} {e : P.sum R ≃ₜ Z}
    (hat : IsBlobAt h B d₁ d₂ e) : blobSupport (embeddedBlob B) = B :=
  (isGluedBlobAt_embeddedBlob hat).blobSupport_eq.trans hat.2.2.2

/-- Configurations of embedded blobs are configurations of glued blobs. -/
theorem isGluedBlobConfiguration_embeddedBlob {m : ℕ} {B : Fin m → Set M}
    (hB : IsBlobConfiguration B) : IsGluedBlobConfiguration (embeddedBlob ∘ B) := by
  obtain ⟨hinj, M₀, h, hh⟩ := hB
  refine ⟨fun i j hij => hinj ?_, M₀, h, fun i => ?_⟩
  · obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
    obtain ⟨Z', P', R', d₁', d₂', e', hat'⟩ := hh j
    rw [← blobSupport_embeddedBlob hat, ← blobSupport_embeddedBlob hat']
    exact congrArg blobSupport hij
  · obtain ⟨Z, P, R, d₁, d₂, e, hat⟩ := hh i
    exact ⟨Z, P, R, d₁, d₂, e, isGluedBlobAt_embeddedBlob hat⟩

end BlobComplex.ConfigurationSanity

end
