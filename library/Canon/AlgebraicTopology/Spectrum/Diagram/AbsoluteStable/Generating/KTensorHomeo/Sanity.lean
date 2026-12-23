import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KTensorHomeo
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace WSpace.KTensorHomeoSanity

open CategoryTheory PointedTop KTop KTopStar Topology OnePoint
open ComplementaryLemmas.WSpaceRepresented WSpace.KWSpace

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

/-- A term of the standing `Tensor`: `X ∧ K₊` levelwise the smash product itself (the bifunctor
and unit of `Models.WSpaceRepresented`; its level homeomorphisms are identities).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), on the tensor of W-spaces with spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def tensorW : Tensor where
  obj := ComplementaryLemmas.WSpaceRepresented.smashBifunctor
  levelHomeo _ _ _ := Homeomorph.refl _
  levelHomeo_mapLeft := by intros; rfl
  levelHomeo_mapRight := by intros; rfl
  levelHomeo_mapW := by intros; rfl
  unit := unitIso
  levelHomeo_unit := by intros; rfl

/-- The level `W(S¹, S¹)` of the represented W-space `W(S¹, -)` is a k-space.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem circle_level_kSpace :
    UCompactlyGeneratedSpace.{0} ((representedW (sphereW 1)).obj (sphereW 1)) :=
  uCompactlyGeneratedSpace_sphere_hom 1 1

/-- The basepoint (the constant map) of the level `W(S¹, S¹)` is closed: the level is a subspace
of `C(S¹, S¹)`, which is Hausdorff.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem circle_level_base_closed :
    IsClosed {((representedW (sphereW 1)).obj (sphereW 1)).base} := by
  have : T2Space C(OnePoint (Fin 1 → ℝ), OnePoint (Fin 1 → ℝ)) := inferInstance
  have : T2Space ((sphereW 1).obj ⟶ (sphereW 1).obj) :=
    inferInstanceAs (T2Space {f : C(OnePoint (Fin 1 → ℝ), OnePoint (Fin 1 → ℝ)) //
      f ((sphereW 1).obj.base) = (sphereW 1).obj.base})
  exact isClosed_singleton (X := (sphereW 1).obj ⟶ (sphereW 1).obj)

/-- The identity of `S¹` is not the basepoint (the constant map) of `W(S¹, S¹)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem id_ne_base : (𝟙 (sphereW 1).obj : (sphereW 1).obj ⟶ (sphereW 1).obj) ≠
    ((representedW (sphereW 1)).obj (sphereW 1)).base := fun h =>
  coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun v : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      v.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)

/-- A k-space times a compact Hausdorff space, at a closed instance: `W(S¹, S¹) × I` is a k-space
(the level of the represented W-space times the interval of the cylinders).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem circle_level_times_interval :
    UCompactlyGeneratedSpace.{0}
      ((representedW (sphereW 1)).obj (sphereW 1) × unitInterval) :=
  have := circle_level_kSpace
  KTop.uCompactlyGeneratedSpace_prod_compact _ _

/-- Off the wedge, representatives are determined: `[id, 0] ≠ [id, 1]` in the smash
`W(S¹, S¹) ∧ I₊` of `Top`, because `(id, 0)` is off the wedge and `(id, 0) ≠ (id, 1)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_ends_ne :
    (SmashProduct.mk ((representedW (sphereW 1)).obj (sphereW 1)).base
        (Sum.inr PUnit.unit : unitInterval ⊕ PUnit.{1}) (𝟙 (sphereW 1).obj) (Sum.inl 0)) ≠
      SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl 1) := fun h =>
  zero_ne_one (Sum.inl_injective (congrArg Prod.snd (smash_eq_of_not_wedge (by
    rintro (h' | h')
    · exact id_ne_base h'
    · exact Sum.inl_ne_inr h') h)))

/-- `k(I₊)` is based at the added point `+`, not at a point of `I`: its basepoint differs from
`0 ∈ I`. Catches a reading of `K₊` that bases `K` at a point of its own.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem kPlus_base_ne_zero :
    base (kPlus (CompHaus.of unitInterval)) ≠
      toK (Sum.inl (0 : unitInterval) : CompHaus.of unitInterval ⊕ PUnit.{1}) := fun h =>
  Sum.inr_ne_inl (congrArg (fromK (T := CompHaus.of unitInterval ⊕ PUnit.{1})) h)

/-- The comparison `tensorSmashFun` at the closed instance is continuous and keeps the two ends
`[id, 0]`, `[id, 1]` of the cylinder apart. Catches a comparison that collapses the `K` factor.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem tensorSmashFun_ends_ne :
    Continuous (tensorSmashFun tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
        (sphereW 1)) ∧
    tensorSmashFun tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval) (sphereW 1)
        (smk (toK (𝟙 (sphereW 1).obj))
          (toK (Sum.inl (0 : unitInterval) : CompHaus.of unitInterval ⊕ PUnit.{1}))) ≠
      tensorSmashFun tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval) (sphereW 1)
        (smk (toK (𝟙 (sphereW 1).obj))
          (toK (Sum.inl (1 : unitInterval) : CompHaus.of unitInterval ⊕ PUnit.{1}))) :=
  ⟨continuous_tensorSmashFun _ _ _ _, fun h => smash_ends_ne (congrArg fromK h)⟩

/-- The inverse `tensorSmashInv` at the closed instance is continuous, by the closed-basepoint
branch (the basepoint of `W(S¹, S¹)` is closed), and keeps the two ends apart: the k-ified ends
`[id, 0]`, `[id, 1]` of `W(S¹, S¹) ∧ I₊` go to different points of the k-smash.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem tensorSmashInv_closed_branch :
    Continuous (tensorSmashInv tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
        (sphereW 1)) ∧
    tensorSmashInv tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval) (sphereW 1)
        (toK (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl 0))) ≠
      tensorSmashInv tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval) (sphereW 1)
        (toK (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl 1))) := by
  refine ⟨continuous_tensorSmashInv _ _ _ _ (Or.inr circle_level_base_closed), fun h => ?_⟩
  have h' := congrArg (tensorSmashFun tensorW (representedW (sphereW 1))
    (CompHaus.of unitInterval) (sphereW 1)) h
  exact smash_ends_ne (congrArg fromK h')

/-- The probe lemma at a closed instance: the path `t ↦ [id, t]` of `W(S¹, S¹) ∧ I₊` (a compact
Hausdorff probe of the smash of `Top`) stays continuous into `k(W(S¹, S¹)) ∧ I₊`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem path_stays_continuous :
    Continuous fun t : CompHaus.of unitInterval =>
      (Quot.map (fun z : ((representedW (sphereW 1)).obj (sphereW 1)) ×
          (unitInterval ⊕ PUnit.{1}) => (toK z.1, z.2)) (fun _ _ h => h)
        (SmashProduct.mk ((representedW (sphereW 1)).obj (sphereW 1)).base
          (Sum.inr PUnit.unit : unitInterval ⊕ PUnit.{1}) (𝟙 (sphereW 1).obj) (Sum.inl t)) :
        SmashProduct (toK ((representedW (sphereW 1)).obj (sphereW 1)).base :
            WithGeneratedByTopology KTest.{0} ((representedW (sphereW 1)).obj (sphereW 1)))
          (Sum.inr PUnit.unit : unitInterval ⊕ PUnit.{1})) :=
  continuous_smash_kify_of_isClosed circle_level_base_closed (CompHaus.of unitInterval)
    ⟨fun t => SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl t),
      continuous_quot_mk.comp (continuous_const.prodMk continuous_inl)⟩

/-- The main theorem at a closed instance, applied twice: for `tensorW`, `X = W(S¹, -)`,
`K = I` and the level `S¹`, the comparison `c` of `smash_toTensor` is a homeomorphism
`k(W(S¹, S¹)) ∧ k(I₊) ≅ k(W(S¹, S¹) ∧ I₊)`. The two conjuncts `IsHomeomorph c` are alike in the
statement; the proof term gives the first from the k-space level (`Or.inl`) and the second from
the closed basepoint (`Or.inr`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_toTensor_isHomeomorph_circle_interval :
    ∃ c : (((KWSpace.ofW (representedW (sphereW 1))).smash
        (kPlus (CompHaus.of unitInterval))).toFunctor.obj (sphereW 1)).right →
        ((KWSpace.ofW ((tensorW.obj.obj (representedW (sphereW 1))).obj
          (CompHaus.of unitInterval))).toFunctor.obj (sphereW 1)).right,
      Continuous c ∧ IsHomeomorph c ∧ IsHomeomorph c := by
  obtain ⟨c, hc, hmk, -⟩ := smash_toTensor tensorW (representedW (sphereW 1))
    (CompHaus.of unitInterval) (𝟙 (sphereW 1))
  exact ⟨c (sphereW 1), hc _,
    isHomeomorph_smash_toTensor tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
      (sphereW 1) (Or.inl circle_level_kSpace) (c (sphereW 1)) (hmk _),
    isHomeomorph_smash_toTensor tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
      (sphereW 1) (Or.inr circle_level_base_closed) (c (sphereW 1)) (hmk _)⟩

/-- The homeomorphism `tensorSmashHomeo`, computed: its inverse sends the k-ified point `[id, t]`
of `W(S¹, S¹) ∧ I₊` to the point `[id, t]` of the k-smash, for every `t ∈ I`; and this path is
continuous in `t`, through the continuity of the inverse.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(p. 49), checked here at a closed instance.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem tensorSmashHomeo_symm_path :
    (∀ t : unitInterval,
      (tensorSmashHomeo tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
          (sphereW 1) (Or.inl circle_level_kSpace)).symm
        (toK ((tensorW.levelHomeo (representedW (sphereW 1)) (CompHaus.of unitInterval)
          (sphereW 1)).symm (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl t)))) =
        smk (toK (𝟙 (sphereW 1).obj))
          (toK (Sum.inl t : CompHaus.of unitInterval ⊕ PUnit.{1}))) ∧
    Continuous fun t : unitInterval =>
      (tensorSmashHomeo tensorW (representedW (sphereW 1)) (CompHaus.of unitInterval)
          (sphereW 1) (Or.inl circle_level_kSpace)).symm
        (toK ((tensorW.levelHomeo (representedW (sphereW 1)) (CompHaus.of unitInterval)
          (sphereW 1)).symm (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (Sum.inl t)))) := by
  refine ⟨fun t => ?_, ?_⟩
  · exact (Homeomorph.symm_apply_eq _).2 (tensorSmashHomeo_smk tensorW (representedW (sphereW 1))
      (CompHaus.of unitInterval) (sphereW 1) (Or.inl circle_level_kSpace) (𝟙 (sphereW 1).obj)
      (Sum.inl t)).symm
  · have : IsGeneratedBy KTest.{0} unitInterval := (KTop.isGeneratedBy_iff _).2 inferInstance
    have hq : Continuous fun t : unitInterval =>
        (tensorW.levelHomeo (representedW (sphereW 1)) (CompHaus.of unitInterval)
          (sphereW 1)).symm (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj)
            (Sum.inl t : CompHaus.of unitInterval ⊕ PUnit.{1})) :=
      (Homeomorph.continuous _).comp
        (continuous_quot_mk.comp (continuous_const.prodMk continuous_inl))
    exact (Homeomorph.continuous _).comp
      ((IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} _).2 hq)

/-- Second countability of a Hausdorff continuous image, at `I × I → I`, `(a, b) ↦ a`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6
(p. 13). Here it is checked for the first projection of the unit square onto the unit interval.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem interval_image_secondCountable : SecondCountableTopology unitInterval :=
  secondCountable_of_surjective (fun p : unitInterval × unitInterval => p.1) continuous_fst
    fun a => ⟨(a, 0), rfl⟩

/-- The finite CW complex `S²` is compact, second countable and metrizable, and `W(S¹, S²)` is a
k-space, by the general lemmas on `W` (not the sphere lemmas).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6
(p. 13). Here it is checked at the spheres `S¹` and `S²`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphere_two_finiteCW :
    (CompactSpace (sphereW 2).obj ∧ SecondCountableTopology (sphereW 2).obj) ∧
      TopologicalSpace.MetrizableSpace (sphereW 2).obj ∧
      UCompactlyGeneratedSpace.{0} ((sphereW 1).obj ⟶ (sphereW 2).obj) :=
  ⟨compact_secondCountable_finiteCW _, metrizableSpace_finiteCW _, uCompactlyGeneratedSpace_hom _ _⟩

/-- The levels of `W(S⁰, -)` in based k-spaces are compact Hausdorff: `W(S⁰, A)` is a closed
subspace of `C(S⁰, A) ≅ A × A` (`S⁰` is discrete), and k-ifying a compact Hausdorff space keeps it
compact Hausdorff.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13, pdf p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem s0_levels_compact (A : FiniteCW.{0}) :
    CompactSpace ((KWSpace.ofW (representedW (sphereW 0))).toFunctor.obj A).right ∧
      T2Space ((KWSpace.ofW (representedW (sphereW 0))).toFunctor.obj A).right := by
  have := (compact_secondCountable_finiteCW A).1
  have : T2Space A.obj := A.property.1
  have : DiscreteTopology (sphereW 0).obj := sphereZero_discrete
  have : CompactSpace C((sphereW 0).obj, A.obj) :=
    ContinuousMap.homeoFnOfDiscrete.symm.compactSpace
  have hcl : IsClosed {f : C((sphereW 0).obj, A.obj) | f (sphereW 0).obj.base = A.obj.base} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have : CompactSpace ((sphereW 0).obj ⟶ A.obj) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : T2Space ((sphereW 0).obj ⟶ A.obj) :=
    inferInstanceAs (T2Space {f : C((sphereW 0).obj, A.obj) //
      f (sphereW 0).obj.base = A.obj.base})
  have : IsGeneratedBy KTest.{0} ((sphereW 0).obj ⟶ A.obj) :=
    (KTop.isGeneratedBy_iff _).2 inferInstance
  have ht : Continuous (toK : ((sphereW 0).obj ⟶ A.obj) →
      WithGeneratedByTopology KTest.{0} ((sphereW 0).obj ⟶ A.obj)) :=
    (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} id).2 continuous_id
  have hr := isCompact_range ht
  rw [Equiv.range_eq_univ] at hr
  exact ⟨⟨hr⟩, T2Space.of_injective_continuous
    (WithGeneratedByTopology.equiv (X := KTest.{0})
      (Y := ((sphereW 0).obj ⟶ A.obj))).injective WithGeneratedByTopology.continuous_equiv⟩

/-- The reflection `r : S¹ → S¹`, `u ↦ -u`, `∞ ↦ ∞`, a point of `W(S¹, S¹)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def reflect : (sphereW 1).obj ⟶ (sphereW 1).obj :=
  ⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
    (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩

/-- The W-space `W(S⁰, -)` in based k-spaces, brought back to a standing W-space by `toWT`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7), which defines W-spaces. This is the represented W-space at `S⁰`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def s0W : WT := toWT (KWSpace.ofW (representedW (sphereW 0)))

/-- `toWT` at `W(S⁰, -)`: its evaluation `W(S¹, S¹) × W(S⁰, S¹) → W(S⁰, S¹)` is continuous on the
ordinary product, and the reflection acts on its level `S¹` without fixing everything: a based
map `S⁰ → S¹` onto a point `≠ 0, ∞` is moved (its value at the non-base point is negated).
Catches a `toWT` whose maps are not those of the W-space.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7), which defines W-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem s0W_eval :
    (Continuous fun p : ((sphereW 1).obj ⟶ (sphereW 1).obj) × s0W.obj (sphereW 1) =>
      (s0W.map (ObjectProperty.homMk p.1)).1 p.2) ∧
    ∃ x : s0W.obj (sphereW 1), (s0W.map (ObjectProperty.homMk reflect)).1 x ≠ x := by
  have : CompactSpace (s0W.obj (sphereW 1)) := (s0_levels_compact (sphereW 1)).1
  have : T2Space (s0W.obj (sphereW 1)) := (s0_levels_compact (sphereW 1)).2
  have hc : Continuous fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      s0W.map (ObjectProperty.homMk f) :=
    s0W.toCompactOpenFunctorOn.continuous_map _ _
  refine ⟨continuous_eval.comp
    ((continuous_subtype_val.comp (hc.comp continuous_fst)).prodMk continuous_snd), ?_⟩
  classical
  have : DiscreteTopology (sphereW 0).obj := sphereZero_discrete
  let v : (sphereW 1).obj := (((fun _ => (1 : ℝ)) : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
  let e : (sphereW 0).obj ⟶ (sphereW 1).obj :=
    ⟨⟨fun p => if p = (sphereW 0).obj.base then (sphereW 1).obj.base else v,
      continuous_of_discreteTopology⟩, if_pos rfl⟩
  refine ⟨toK e, fun h => ?_⟩
  have h1 := congrArg (fun w => (fromK w : (sphereW 0).obj ⟶ (sphereW 1).obj).1 one) h
  have hne : one ≠ (sphereW 0).obj.base := fun h' => coe_ne_infty (0 : Fin 0 → ℝ) h'
  have h1' : reflect.1 (e.1 one) = e.1 one := h1
  have he : e.1 one = v := if_neg hne
  rw [he] at h1'
  have h4 : ((-(fun _ => (1 : ℝ)) : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) =
      ((fun _ => (1 : ℝ) : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := h1'
  have h5 := congrFun (OnePoint.coe_injective h4) 0
  norm_num at h5

/-- The round trip at `W(S⁰, -)`: the level isomorphism `k(k(W(S⁰, S¹))) ≅ k(W(S⁰, S¹))` is
injective (its inverse undoes it), and the isomorphism `ofW s0W ≅ ofW W(S⁰, -)` commutes with the
reflection of `S¹`. Catches a round trip that is constant, or not natural.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7), which defines W-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem s0W_roundTrip :
    Function.Injective (ap (toWTLevelIso (KWSpace.ofW (representedW (sphereW 0)))
      (sphereW 1)).hom.right) ∧
    (toWTIso (KWSpace.ofW (representedW (sphereW 0)))).hom ≫
      (toWTIso (KWSpace.ofW (representedW (sphereW 0)))).inv = 𝟙 _ ∧
    ∀ w, ap ((toWTIso (KWSpace.ofW (representedW (sphereW 0)))).hom.hom.app
        (sphereW 1)).right (ap ((KWSpace.ofW (toWT (KWSpace.ofW
          (representedW (sphereW 0))))).toFunctor.map (ObjectProperty.homMk reflect)).right w) =
      ap ((KWSpace.ofW (representedW (sphereW 0))).toFunctor.map
          (ObjectProperty.homMk reflect)).right
        (ap ((toWTIso (KWSpace.ofW (representedW (sphereW 0)))).hom.hom.app
          (sphereW 1)).right w) := by
  have hinj : ∀ {P Q : KTopStar.Obj.{0}} (e : P ≅ Q), Function.Injective (ap e.hom.right) :=
    fun e a b h => by
      have key : ∀ a, ap e.inv.right (ap e.hom.right a) = a := fun a =>
        congrArg (fun f => ap (Under.Hom.right f) a) e.hom_inv_id
      exact (key a).symm.trans ((congrArg _ h).trans (key b))
  have hnat : ∀ {X Y : KWSpace} (e : X ≅ Y) {A A' : FiniteCW.{0}} (g : A ⟶ A') w,
      ap (e.hom.hom.app A').right (ap (X.toFunctor.map g).right w) =
        ap (Y.toFunctor.map g).right (ap (e.hom.hom.app A).right w) :=
    fun e _ _ g w => congrArg (fun f => ap (Under.Hom.right f) w) (e.hom.hom.naturality g)
  exact ⟨hinj _, Iso.hom_inv_id _, hnat _ (ObjectProperty.homMk reflect)⟩

/-- The spheres are metrizable, at `S²`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7). Here it is checked at level 2 of the sphere spectrum.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem sphere_two_metrizable :
    TopologicalSpace.MetrizableSpace ((MatrixGroupSpectrum.sphere ℝ).level 2) :=
  metrizableSpace_sphere_level 2

end WSpace.KTensorHomeoSanity
