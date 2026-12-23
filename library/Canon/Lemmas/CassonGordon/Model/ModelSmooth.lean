/-
The smooth part of the closed model.
-/
import Canon.Lemmas.CassonGordon.Model.ClosedModel

/-!
# The smooth part of the closed model

If `Γ` acts smoothly on `P`, the induced free part and the copies of the smooth part of the
filling glue to a smooth manifold with a smooth action of `G`, openly and equivariantly embedded
in the closed model.  Its complement is covered by the translates of an open set which are
disjoint.  These are the data from which all characters see one signature.

## Main results

* `CassonGordon.CornerData.exists_smoothPart_model`.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace Filling

variable {Γ G Z N : Type} [CommGroup Γ] [CommGroup G] {φ : Γ →* G}
  {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
  [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N] (F : Filling φ R Z N) (ι : Type)

/-- The smooth parts of the copies. -/
theorem isOpenEmbedding_sheetsIncl :
    IsOpenEmbedding (Sheets.map id F.incl : Sheets ι N → Sheets ι Z) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Sheets.continuous_map _ F.isOpenEmbedding_incl.continuous) (fun b b' e => ?_) fun S hS => ?_
  · have h1 : Sheets.index b = Sheets.index b' := (congrArg Sheets.index e :)
    have h2 : Sheets.proj b = Sheets.proj b' :=
      F.isOpenEmbedding_incl.injective (congrArg Sheets.proj e :)
    rw [← Sheets.mk_index_proj b, ← Sheets.mk_index_proj b', h1, h2]
  · have himg : Sheets.map id F.incl '' S =
        ⋃ q : ι, Sheets.mk q '' (F.incl '' (Sheets.mk q ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact mem_iUnion.2 ⟨Sheets.index b, _, ⟨Sheets.proj b, hb, rfl⟩, rfl⟩
      · intro hy
        obtain ⟨q, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.1 hy
        exact ⟨_, hz, rfl⟩
    rw [himg]
    exact isOpen_iUnion fun q => (Sheets.isOpenEmbedding_mk q).isOpenMap _
      (F.isOpenEmbedding_incl.isOpenMap _ (hS.preimage (Sheets.isOpenEmbedding_mk q).continuous))

/-- The end in the smooth parts of the copies. -/
def smoothEnd (p : Sheets ι (InducedQuotient φ (RotSphere R)) × ℝ) : Sheets ι N :=
  Sheets.mk (Sheets.index p.1) (F.cylinder_mem_range (Sheets.proj p.1, p.2)).choose

variable {ι}

/-- It is the end. -/
theorem map_smoothEnd (p : Sheets ι (InducedQuotient φ (RotSphere R)) × ℝ) :
    Sheets.map id F.incl (F.smoothEnd ι p) = F.sheetsEnd ι p :=
  congrArg (Sheets.mk _) (F.cylinder_mem_range (Sheets.proj p.1, p.2)).choose_spec

/-- It is openly embedded. -/
theorem isOpenEmbedding_smoothEnd : IsOpenEmbedding (F.smoothEnd ι) := by
  refine IsOpenEmbedding.of_comp _ (F.isOpenEmbedding_sheetsIncl ι) ?_
  rw [show Sheets.map id F.incl ∘ F.smoothEnd ι = F.sheetsEnd ι from funext F.map_smoothEnd]
  exact F.isOpenEmbedding_sheetsEnd

/-- It on a class. -/
theorem smoothEnd_class (q : ι) (g : G) (u : RotSphere R) (t : ℝ) :
    F.smoothEnd ι (Sheets.mk q (inducedClass φ g u), t) =
      Sheets.mk q (g • F.endPoint (polarPoint (u, t))) :=
  (F.isOpenEmbedding_sheetsIncl ι).injective
    ((F.map_smoothEnd _).trans (congrArg (Sheets.mk q) (F.cylinder_class g u t)))

/-- Its tails are closed. -/
theorem isClosed_tail_smoothEnd [Finite ι] (t : ℝ) :
    IsClosed (F.smoothEnd ι '' (univ ×ˢ Ici t)) := by
  have e : F.smoothEnd ι '' (univ ×ˢ Ici t) =
      Sheets.map id F.incl ⁻¹' (F.sheetsEnd ι '' (univ ×ˢ Ici t)) := by
    refine ext fun b => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (F.map_smoothEnd p).symm⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, (F.isOpenEmbedding_sheetsIncl ι).injective ((F.map_smoothEnd p).trans e)⟩
  rw [e]
  exact (F.isCylinderEnd_sheetsEnd.isClosed_tail t).preimage
    (F.isOpenEmbedding_sheetsIncl ι).continuous

end Filling

namespace CornerData

variable {Γ G P ι Z N : Type} [CommGroup Γ] [CommGroup G] [TopologicalSpace P] [T2Space P]
  [MulAction Γ P] [ContinuousConstSMul Γ P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [IsManifold (𝓡 4) ∞ P]
  [Finite ι] [Nonempty ι] [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [MulAction G N]
  [Finite Γ]
  (C : CornerData Γ P ι) (φ : Γ →* G) (F : Filling φ C.rot Z N)

/-- The gluing of the free part and the smooth parts of the copies. -/
def smoothGluing : OpenGluing (InducedQuotient φ C.Punctured) (Sheets ι N) :=
  glueEnds (C.isOpenEmbedding_cornerEnd φ) F.isOpenEmbedding_smoothEnd

variable {φ}

omit [IsManifold (𝓡 4) ∞ P] [IsManifold (𝓡 4) ∞ N] [Finite Γ] in
/-- The point with coordinate `v` near a corner, pushed into the free part. -/
theorem exists_coord_shrink (q : ι) (g : G) (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    ∃ w : puncturedBall C.radius, (w : EuclideanSpace ℝ (Fin 4)) = shrink C.radius v ∧
      (C.smoothGluing φ F).τ (Sheets.mk q (g • F.endPoint v)) =
        inducedClass φ g (C.coord q w) := by
  obtain ⟨⟨u, t⟩, rfl⟩ := exists_polarPoint_eq (R := C.rot) hv
  refine ⟨polarBall C.radius_pos (u, t), (shrink_polarPoint C.radius_pos (u, t)).symm, ?_⟩
  have hmem : (Sheets.mk q (g • F.endPoint (polarPoint (u, t)))) =
      (C.smoothGluing φ F).σ (C.cornerEnd φ (Sheets.mk q (inducedClass φ g u), -t)) := by
    rw [smoothGluing, glueEnds_σ, flipLine, neg_neg, F.smoothEnd_class]
  rw [hmem, (C.smoothGluing φ F).τ_σ _ (mem_range_self _), cornerEnd_class, neg_neg]

/-- **The gluing of the smooth parts is smooth.** -/
theorem isSmooth_smoothGluing (hsm : ∀ h : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : P → P)) :
    (C.smoothGluing φ F).IsSmooth (𝓡 4) ∞ := by
  have hY := C.contMDiff_smul_punctured hsm
  have := isManifold_inducedQuotient (φ := φ) hY
  constructor
  · intro x hx
    obtain ⟨⟨l, t⟩, rfl⟩ := hx
    obtain ⟨q, g, u, rfl⟩ := C.exists_eq_class φ l
    rw [cornerEnd_class]
    refine contMDiffAt_of_comp_inducedClass hY ?_
    set w := polarBall C.radius_pos (u, -t)
    let f : C.Punctured → Sheets ι N := fun y =>
      Sheets.mk q (g • F.endPoint (stretch C.radius (C.chart q (y : P))))
    have hev : ∀ᶠ y in 𝓝 (C.coord q w), ((C.smoothGluing φ F).σ ∘ inducedClass φ g) y = f y := by
      filter_upwards [(C.isOpenEmbedding_coord q).isOpen_range.mem_nhds (mem_range_self w)]
        with y hy
      obtain ⟨w', rfl⟩ := hy
      obtain ⟨⟨u', s⟩, rfl⟩ := (polarBall (R := C.rot) C.radius_pos).surjective w'
      show (C.smoothGluing φ F).σ (inducedClass φ g _) = f _
      have e : inducedClass φ g (C.coord q (polarBall C.radius_pos (u', s))) =
          C.cornerEnd φ (Sheets.mk q (inducedClass φ g u'), -s) := by
        rw [cornerEnd_class, neg_neg]
      rw [e, smoothGluing, glueEnds_σ, flipLine, neg_neg, F.smoothEnd_class]
      simp only [f, C.chart_coord, stretch_polarBall]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y : C.Punctured => C.chart q (y : P)) (C.coord q w) :=
      ((C.contMDiffOn_chart q).contMDiffAt ((C.chart q).open_source.mem_nhds
        (C.coord_mem q w))).comp _ contMDiff_subtype_val.contMDiffAt
    have hw : C.chart q ((C.coord q w : C.Punctured) : P) = w := C.chart_coord q w
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (stretch C.radius)
        (C.chart q ((C.coord q w : C.Punctured) : P)) := by
      rw [hw]
      exact (contDiffAt_stretch w).contMDiffAt
    have hne : stretch C.radius (C.chart q ((C.coord q w : C.Punctured) : P)) ≠ 0 := by
      rw [hw, stretch_polarBall, ← norm_pos_iff, norm_polarPoint]
      exact Real.exp_pos _
    have h3 : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (fun y : C.Punctured => F.endPoint (stretch C.radius (C.chart q (y : P)))) (C.coord q w) :=
      ContMDiffAt.comp (x := C.coord q w) (f := fun y : C.Punctured => C.chart q (y : P))
        (g := F.endPoint ∘ stretch C.radius)
        ((F.isLocalDiffeomorphAt_endPoint _ hne).contMDiffAt.comp _ h2) h1
    exact (Sheets.contMDiff_mk q).contMDiffAt.comp _
      ((F.contMDiff_smul g).contMDiffAt.comp _ h3)
  · intro y hy
    obtain ⟨⟨l, t⟩, rfl⟩ := hy
    obtain ⟨q, g, u, rfl⟩ := C.exists_eq_class φ l
    rw [F.smoothEnd_class]
    set v := polarPoint (u, t)
    have hv : v ≠ 0 := norm_pos_iff.1 ((norm_polarPoint (u, t)).symm ▸ Real.exp_pos t)
    set τ := (C.smoothGluing φ F).τ
    -- along `endPoint`
    have h0 : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (fun v' => τ (Sheets.mk q (g • F.endPoint v'))) v := by
      let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
      refine (contMDiffAt_subtype_iff (x := (⟨v, hv⟩ : U))).1 ?_
      choose wf hwf hτ using fun v' : U => C.exists_coord_shrink F q g v' v'.2
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall fun v' => hτ v')
      refine ((contMDiff_inducedClass hY g).comp (C.contMDiff_coord q)).contMDiffAt.comp _ ?_
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
      exact ((contDiffAt_shrink C.radius hv).contMDiffAt.comp_of_eq
        (contMDiff_subtype_val (U := U) (I := 𝓡 4) (n := ∞) ⟨v, hv⟩) rfl).congr_of_eventuallyEq
          (Eventually.of_forall hwf)
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun z => τ (Sheets.mk q (g • z))) (F.endPoint v) :=
      (F.isLocalDiffeomorphAt_endPoint v hv).contMDiffAt_comp_iff.1 h0
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun z => τ (Sheets.mk q z)) (g • F.endPoint v) := by
      have h := h1.comp_of_eq (x := g • F.endPoint v) ((F.contMDiff_smul g⁻¹).contMDiffAt)
        (inv_smul_smul g _)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      show τ (Sheets.mk q z) = τ (Sheets.mk q (g • g⁻¹ • z))
      rw [smul_inv_smul]
    refine (h2.comp_of_eq ((Sheets.isLocalDiffeomorph_proj (ι := ι) (N := N)).contMDiff
      (Sheets.mk q (g • F.endPoint v))) rfl).congr_of_eventuallyEq ?_
    filter_upwards [(Sheets.isOpen_index (N := N) q).mem_nhds
      (show Sheets.index (Sheets.mk q (g • F.endPoint v)) = q from rfl)] with b hb
    show τ b = τ (Sheets.mk q (Sheets.proj b))
    rw [← (show Sheets.index b = q from hb), Sheets.mk_index_proj]

variable (φ)

omit [IsManifold (𝓡 4) ∞ P] [Nonempty ι] [Finite Γ] in
/-- The free part is σ-compact. -/
theorem sigmaCompactSpace_inducedPunctured [CompactSpace P] [Finite G] :
    SigmaCompactSpace (InducedQuotient φ C.Punctured) := by
  refine ⟨⟨fun n : ℕ => (C.cornerEnd φ '' (univ ×ˢ Ioi (n : ℝ)))ᶜ,
    fun n => C.isCompact_core_cornerEnd φ _, eq_univ_of_forall fun x => ?_⟩⟩
  by_cases hx : x ∈ range (C.cornerEnd φ)
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_ge p.2
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [mem_compl_iff, mem_tail_iff (C.isOpenEmbedding_cornerEnd φ)]
    exact not_lt.2 hn
  · exact mem_iUnion.2 ⟨0, fun h => hx (image_subset_range _ _ h)⟩

/-- **The smooth part of the closed model**: the inputs of
`AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_free`. -/
theorem exists_smoothPart_model [CompactSpace P] [Finite G] [T2Space N] [SigmaCompactSpace N]
    [ContinuousConstSMul G Z]
    (hsm : ∀ h : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : P → P)) :
    ∃ K UK : Set (C.Model φ F), IsClosed K ∧ (∀ g : G, ∀ x ∈ K, g • x ∈ K) ∧ IsOpen UK ∧
      (∀ g : G, ∀ x ∈ UK, g • x ∈ UK → g = 1) ∧ (∀ x ∈ K, ∃ g : G, g • x ∈ UK) ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M) (_ : IsManifold (𝓡 4) ∞ M)
        (_ : MulAction G M),
        (∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : M → M)) ∧
        ∃ e : M → C.Model φ F, IsOpenEmbedding e ∧ (∀ (g : G) (y : M), e (g • y) = g • e y) ∧
          range e = Kᶜ := by
  have hY := C.contMDiff_smul_punctured hsm
  have := isManifold_inducedQuotient (φ := φ) hY
  have hD := C.isSmooth_smoothGluing (φ := φ) F hsm
  set D := C.smoothGluing φ F
  have hmfd : IsManifold (𝓡 4) ∞ D.Space := OpenGluing.isManifold hD
  have : T2Space D.Space := t2Space_glueEnds (C.isOpenEmbedding_cornerEnd φ)
    F.isOpenEmbedding_smoothEnd (C.isClosed_tail_cornerEnd φ 0) (F.isClosed_tail_smoothEnd 0)
  have : SigmaCompactSpace (InducedQuotient φ C.Punctured) :=
    C.sigmaCompactSpace_inducedPunctured φ
  have : SigmaCompactSpace D.Space := by
    refine isSigmaCompact_univ_iff.1 ?_
    rw [← D.surjective_proj.range_eq]
    exact isSigmaCompact_range D.continuous_proj
  have heq : IsEquivariantGluing G D := by
    refine ⟨fun g x hx => (C.isEquivariantGluing_modelGluing φ F).smul_mem g x hx, fun g x hx => ?_⟩
    refine (F.isOpenEmbedding_sheetsIncl ι).injective ?_
    obtain ⟨p, rfl⟩ := hx
    have h := (C.isEquivariantGluing_modelGluing φ F).σ_smul g _ (mem_range_self p)
    have e1 : ∀ x ∈ (C.modelGluing φ F).U, Sheets.map id F.incl (D.σ x) =
        (C.modelGluing φ F).σ x := by
      rintro _ ⟨p', rfl⟩
      show Sheets.map id F.incl ((glueEnds _ _).σ _) = (glueEnds _ _).σ _
      rw [glueEnds_σ, glueEnds_σ]
      exact F.map_smoothEnd _
    rw [e1 _ ((C.isEquivariantGluing_modelGluing φ F).smul_mem g _ (mem_range_self p)), h,
      ← e1 _ (mem_range_self p)]
    exact congrArg (Sheets.mk _) (F.incl_smul g _).symm
  let act : MulAction G D.Space := gluedAction heq
  let fB : C(Sheets ι N, C.Model φ F) :=
    (C.modelInr φ F).comp ⟨_, (F.isOpenEmbedding_sheetsIncl ι).continuous⟩
  have hfB : IsOpenEmbedding fB :=
    (C.isOpenEmbedding_modelInr φ F).comp (F.isOpenEmbedding_sheetsIncl ι)
  have hagree : ∀ x ∈ D.U, C.modelInl φ F x = fB (D.σ x) := by
    rintro _ ⟨p, rfl⟩
    show (C.modelGluing φ F).inl _ =
      (C.modelGluing φ F).inr (Sheets.map id F.incl ((glueEnds _ _).σ _))
    rw [glueEnds_σ, F.map_smoothEnd]
    exact inl_end p
  let e := D.desc (C.modelInl φ F) fB
  have hinr : ∀ y, e (D.inr y) = fB y := D.desc_inr hagree
  have hcont : Continuous e := continuous_def.2 fun V hV => by
    rw [D.isOpen_iff]
    refine ⟨hV.preimage (C.modelInl φ F).continuous, ?_⟩
    rw [show D.inr ⁻¹' (e ⁻¹' V) = fB ⁻¹' V from ext fun y => by
      show e (D.inr y) ∈ V ↔ fB y ∈ V
      rw [hinr]]
    exact hV.preimage fB.continuous
  have hinj : Injective e := D.injective_desc hagree (C.isOpenEmbedding_modelInl φ F).injective
    hfB.injective fun x y h => by
      obtain ⟨p, rfl, hp⟩ := exists_of_inl_eq_inr
        (ha := C.isOpenEmbedding_cornerEnd φ) (hb := F.isOpenEmbedding_sheetsEnd) h
      refine ⟨mem_range_self p, (F.isOpenEmbedding_sheetsIncl ι).injective ?_⟩
      show Sheets.map id F.incl ((glueEnds _ _).σ _) = _
      rw [glueEnds_σ, F.map_smoothEnd]
      exact hp
  have hopen : IsOpenMap e := fun S hS => by
    have himg : e '' S = C.modelInl φ F '' (D.inl ⁻¹' S) ∪ fB '' (D.inr ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨a | b, rfl⟩ := D.surjective_proj s
        · exact Or.inl ⟨a, hs, rfl⟩
        · exact Or.inr ⟨b, hs, (hinr b).symm⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨_, ha, rfl⟩
        · exact ⟨_, hb, hinr b⟩
    rw [himg]
    exact ((C.isOpenEmbedding_modelInl φ F).isOpenMap _ (hS.preimage D.continuous_inl)).union
      (hfB.isOpenMap _ (hS.preimage D.continuous_inr))
  have he : IsOpenEmbedding e := .of_continuous_injective_isOpenMap hcont hinj hopen
  have hee : ∀ (g : G) (y : D.Space), e (g • y) = g • e y := fun g y => by
    obtain ⟨a | b, rfl⟩ := D.surjective_proj y
    · show e (gluedSMul D g (D.inl a)) = g • C.modelInl φ F a
      rw [gluedSMul_inl, smul_modelInl]
      rfl
    · show e (gluedSMul D g (D.inr b)) = g • e (D.inr b)
      rw [gluedSMul_inr heq, hinr, hinr]
      show C.modelInr φ F (Sheets.map id F.incl (g • b)) = g • C.modelInr φ F _
      rw [smul_modelInr]
      exact congrArg (fun z => C.modelInr φ F (Sheets.mk (Sheets.index b) z))
        (F.incl_smul g (Sheets.proj b))
  refine ⟨(range e)ᶜ, C.modelInr φ F '' (Sheets.proj ⁻¹' F.singularNhd),
    he.isOpen_range.isClosed_compl, fun g x hx ⟨y, hy⟩ => hx ⟨g⁻¹ • y, by
      rw [hee, hy, inv_smul_smul]⟩,
    (C.isOpenEmbedding_modelInr φ F).isOpenMap _
      (F.isOpen_singularNhd.preimage Sheets.continuous_proj), ?_, ?_, D.Space, inferInstance,
    inferInstance, inferInstance, inferInstance, hmfd, act, fun g => ?_, e, he, hee,
    (compl_compl _).symm⟩
  · rintro g _ ⟨b, hb, rfl⟩ ⟨b', hb', e'⟩
    rw [smul_modelInr] at e'
    obtain rfl := (C.isOpenEmbedding_modelInr φ F).injective e'
    exact F.eq_one_of_mem g _ hb hb'
  · intro x hx
    rcases C.exists_modelInl_or_modelInr φ F x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd ⟨D.inl a, rfl⟩ hx
    obtain ⟨g, hg⟩ := F.exists_smul_mem (Sheets.proj b) fun ⟨z, hz⟩ =>
      hx ⟨D.inr (Sheets.mk (Sheets.index b) z),
        (hinr _).trans (congrArg (fun w => C.modelInr φ F (Sheets.mk (Sheets.index b) w)) hz)⟩
    exact ⟨g, g • b, hg, (C.smul_modelInr φ F g b).symm⟩
  · exact OpenGluing.contMDiff_desc hD (f := fun x => D.inl (g • x))
      (g := fun y => D.inr (g • y))
      (fun x hx => D.inl_eq_inr_iff.2 ⟨heq.smul_mem g x hx, heq.σ_smul g x hx⟩)
      ((OpenGluing.contMDiff_inl hD).comp (contMDiff_smul_inducedQuotient hY g))
      ((OpenGluing.contMDiff_inr hD).comp (Sheets.contMDiff_map id (F.contMDiff_smul g)))

end CornerData

end CassonGordon
