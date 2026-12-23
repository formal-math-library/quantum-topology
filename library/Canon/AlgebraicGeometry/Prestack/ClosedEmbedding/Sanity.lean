import Canon.AlgebraicGeometry.Prestack.ClosedEmbedding
import Mathlib.Algebra.DualNumber

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

/-- The diagonal ring map `ℤ → ℤ × ℤ`; its `Spec` is the fold map. -/
def diagInt : CommRingCat.of ℤ ⟶ CommRingCat.of (ℤ × ℤ) :=
  CommRingCat.ofHom ((RingHom.id ℤ).prod (RingHom.id ℤ))

/-- The diagonal `ℤ → ℤ × ℤ` misses `(1, 0)`. -/
lemma diagInt_not_surjective : ¬ Function.Surjective diagInt := by
  intro h
  obtain ⟨a, ha⟩ := h ((1, 0) : ℤ × ℤ)
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp [diagInt] at h1 h2
  omega

/-- `Spec.map φ` is a closed immersion iff the ring map `φ` is surjective. -/
lemma isClosedImmersion_Spec_map_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsClosedImmersion (Spec.map φ) ↔ Function.Surjective φ := by
  refine ⟨fun _ => ?_, fun h => IsClosedImmersion.spec_of_surjective φ h⟩
  have h2 := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
  have e : φ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom := by
    simp
  rw [e, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).2.comp
    (h2.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)

/-- An isomorphism is a closed embedding, for every truncation functor. -/
theorem closedEmbeddingAlong_of_isIso {𝒟 : Type*} [Category 𝒟] (cl : 𝒟 ⥤ Scheme.{u})
    {X Y : 𝒟} (f : X ⟶ Y) [IsIso f] : closedEmbeddingAlong cl f := by
  show IsClosedImmersion (cl.map f)
  infer_instance

/-- Characterisation, affine instance: with truncation `Spec : CommRingCatᵒᵖ ⥤ Scheme`, the map
`Spec S → Spec R` of a ring map `φ : R → S` is a closed embedding iff `φ` is surjective. -/
theorem closedEmbeddingAlong_Spec_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    closedEmbeddingAlong Scheme.Spec φ.op ↔ Function.Surjective φ := by
  show IsClosedImmersion (Scheme.Spec.map φ.op) ↔ _
  rw [Scheme.Spec_map, Quiver.Hom.unop_op]
  exact isClosedImmersion_Spec_map_iff φ

/-- Non-instance: the fold map `Spec ℤ ⊔ Spec ℤ → Spec ℤ` is not a closed embedding. -/
theorem not_closedEmbeddingAlong_Spec_diagInt :
    ¬ closedEmbeddingAlong Scheme.Spec diagInt.op :=
  fun h => diagInt_not_surjective ((closedEmbeddingAlong_Spec_iff diagInt).1 h)

/-- Agreement with GR's Definition 1.2.6 on classical schemes: `f` is a locally closed embedding
iff it is a closed embedding into some open subscheme `U ⊆ Y`. -/
theorem locallyClosedEmbeddingAlong_id_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    locallyClosedEmbeddingAlong (𝟭 Scheme.{u}) f ↔
      ∃ (U : Y.Opens) (g : X ⟶ U), IsClosedImmersion g ∧ g ≫ U.ι = f := by
  show IsImmersion f ↔ _
  refine ⟨fun _ => ⟨f.coborderRange, f.liftCoborder, inferInstance, f.liftCoborder_ι⟩, ?_⟩
  rintro ⟨U, g, hg, rfl⟩
  infer_instance

/-- A closed embedding is a locally closed embedding, for every truncation functor. -/
theorem locallyClosedEmbeddingAlong_of_closedEmbeddingAlong {𝒟 : Type*} [Category 𝒟]
    (cl : 𝒟 ⥤ Scheme.{u}) {X Y : 𝒟} (f : X ⟶ Y) (h : closedEmbeddingAlong cl f) :
    locallyClosedEmbeddingAlong cl f := by
  have h' : IsClosedImmersion (cl.map f) := h
  show IsImmersion (cl.map f)
  infer_instance

/-- An open embedding of classical schemes is a locally closed embedding. -/
theorem locallyClosedEmbeddingAlong_id_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : locallyClosedEmbeddingAlong (𝟭 Scheme.{u}) f := by
  show IsImmersion f
  infer_instance

/-- Non-instance: the fold map `Spec ℤ ⊔ Spec ℤ → Spec ℤ` is not a locally closed embedding (it
identifies the two points `Spec ℤ → Spec (ℤ × ℤ)`, so it is not a monomorphism). -/
theorem not_locallyClosedEmbeddingAlong_Spec_diagInt :
    ¬ locallyClosedEmbeddingAlong Scheme.Spec diagInt.op := by
  show ¬ IsImmersion (Scheme.Spec.map diagInt.op)
  rw [Scheme.Spec_map, Quiver.Hom.unop_op]
  intro _
  have e : Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ)) =
      Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ)) := by
    rw [← cancel_mono (Spec.map diagInt), ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have := congrArg (fun φ : CommRingCat.of (ℤ × ℤ) ⟶ CommRingCat.of ℤ => φ ((1, 0) : ℤ × ℤ))
    (Spec.map_injective e)
  simp at this

/-- Characterisation (GR Definition 1.2.6, for a classical truncation): `f` is a locally closed
embedding iff it factors as a closed embedding `g` followed by an open embedding `j`. -/
theorem locallyClosedEmbedding_iff {𝒟 : Type*} [Category 𝒟] {k : Type u} [Field k]
    (cl' : 𝒟 ⥤ Over (Spec (CommRingCat.of k))) [H : IsClassicalTruncation cl'] {X Y : 𝒟}
    (f : X ⟶ Y) :
    locallyClosedEmbedding cl' f ↔ ∃ (V : 𝒟) (j : V ⟶ Y) (g : X ⟶ V),
      H.IsOpen j ∧ closedEmbeddingAlong (cl' ⋙ Over.forget _) g ∧ g ≫ j = f := by
  constructor
  · intro hf
    have : IsImmersion ((cl' ⋙ Over.forget _).map f) := hf
    obtain ⟨V, j, hj, hr⟩ := H.lift ((cl' ⋙ Over.forget _).map f).coborderRange
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have hsub : Set.range ((cl' ⋙ Over.forget _).map f) ⊆
        Set.range ((cl' ⋙ Over.forget _).map j) := by
      rw [hr]
      exact subset_coborder
    obtain ⟨g, hg, -⟩ := H.factor j f hj hsub
    refine ⟨V, j, g, hj, ?_, hg⟩
    let e := IsOpenImmersion.isoOfRangeEq ((cl' ⋙ Over.forget _).map j)
      ((cl' ⋙ Over.forget _).map f).coborderRange.ι (by rw [hr, Scheme.Opens.range_ι])
    have he : e.hom ≫ ((cl' ⋙ Over.forget _).map f).coborderRange.ι =
        (cl' ⋙ Over.forget _).map j :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h1 : (cl' ⋙ Over.forget _).map g ≫ e.hom =
        ((cl' ⋙ Over.forget _).map f).liftCoborder := by
      rw [← cancel_mono ((cl' ⋙ Over.forget _).map f).coborderRange.ι, Category.assoc, he,
        ← Functor.map_comp, hg, Scheme.Hom.liftCoborder_ι]
    have h2 : (cl' ⋙ Over.forget _).map g = ((cl' ⋙ Over.forget _).map f).liftCoborder ≫ e.inv := by
      rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    show IsClosedImmersion ((cl' ⋙ Over.forget _).map g)
    rw [h2]
    infer_instance
  · rintro ⟨V, j, g, hj, hg, rfl⟩
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have : IsClosedImmersion ((cl' ⋙ Over.forget _).map g) := hg
    show IsImmersion ((cl' ⋙ Over.forget _).map (g ≫ j))
    rw [Functor.map_comp]
    infer_instance

/-- Characterisation: an open of `cl Y` lifts to an open embedding into `Y` uniquely up to unique
isomorphism: two open embeddings with the same image under `cl` are isomorphic over `Y`. -/
theorem IsClassicalTruncation.exists_iso_of_range_eq {𝒟 : Type*} [Category 𝒟] {k : Type u}
    [Field k] (cl' : 𝒟 ⥤ Over (Spec (CommRingCat.of k))) [H : IsClassicalTruncation cl']
    {V V' Y : 𝒟} (j : V ⟶ Y) (j' : V' ⟶ Y) (hj : H.IsOpen j) (hj' : H.IsOpen j')
    (h : Set.range ((cl' ⋙ Over.forget _).map j) = Set.range ((cl' ⋙ Over.forget _).map j')) :
    ∃! e : V ⟶ V', IsIso e ∧ e ≫ j' = j := by
  obtain ⟨u, hu, huu⟩ := H.factor j' j hj' h.le
  obtain ⟨v, hv, -⟩ := H.factor j j' hj h.ge
  obtain ⟨w₁, -, h1⟩ := H.factor j j hj le_rfl
  obtain ⟨w₂, -, h2⟩ := H.factor j' j' hj' le_rfl
  have e1 : u ≫ v = 𝟙 V := (h1 _ (by show (u ≫ v) ≫ j = j; rw [Category.assoc, hv, hu])).trans
    (h1 _ (Category.id_comp j)).symm
  have e2 : v ≫ u = 𝟙 V' := (h2 _ (by show (v ≫ u) ≫ j' = j'; rw [Category.assoc, hu, hv])).trans
    (h2 _ (Category.id_comp j')).symm
  exact ⟨u, ⟨⟨v, e1, e2⟩, hu⟩, fun w hw => huu w hw.2⟩

/-- Agreement with GR's Definition 1.2.6 on classical schemes over `k`, through the degenerate
classical truncation `𝟭 Sch_k`: `f` is a closed embedding into some open subscheme `U ⊆ Y`. -/
theorem locallyClosedEmbedding_id_iff {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) :
    locallyClosedEmbedding (𝟭 (Over (Spec (CommRingCat.of k)))) f ↔
      ∃ (U : Y.left.Opens) (g : X.left ⟶ U), IsClosedImmersion g ∧ g ≫ U.ι = f.left :=
  locallyClosedEmbeddingAlong_id_iff f.left

/-- Token: on classical schemes over `k` this is Mathlib's `IsImmersion` of the underlying map
(`Over.forget`). -/
theorem locallyClosedEmbedding_id_iff_isImmersion {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    locallyClosedEmbedding (𝟭 (Over (Spec (CommRingCat.of k)))) f ↔
      IsImmersion ((Over.forget _).map f) :=
  Iff.rfl

/-- Token: on classical schemes over `k` the open embeddings are the maps whose underlying map is
one of Mathlib's open immersions. -/
theorem isOpenImmersion_of_isClassicalTruncation_id_isOpen {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    (IsClassicalTruncation.id k).IsOpen f ↔ IsOpenImmersion f.left :=
  Iff.rfl

/-- An open immersion over `k` is a locally closed embedding of classical schemes over `k`.
Catches a locally closed embedding read as a closed one. -/
theorem locallyClosedEmbedding_id_of_isOpenImmersion {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsOpenImmersion f.left] :
    locallyClosedEmbedding (𝟭 (Over (Spec (CommRingCat.of k)))) f := by
  show IsImmersion f.left
  infer_instance

/-- A closed immersion over `k` is a locally closed embedding of classical schemes over `k`.
Catches a locally closed embedding read as an open one. -/
theorem locallyClosedEmbedding_id_of_isClosedImmersion {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsClosedImmersion f.left] :
    locallyClosedEmbedding (𝟭 (Over (Spec (CommRingCat.of k)))) f := by
  show IsImmersion f.left
  infer_instance

/-- Under every classical truncation structure on `𝟭 Sch_ℚ`, every locally closed embedding
factors as a closed embedding followed by one of the structure's open embeddings, and conversely.
Catches a class without the lifting of opens. -/
theorem locallyClosedEmbedding_id_iff_exists_isOpen :
    ∀ (H : IsClassicalTruncation (𝟭 (Over (Spec (CommRingCat.of ℚ)))))
      {X Y : Over (Spec (CommRingCat.of ℚ))} (f : X ⟶ Y),
      (locallyClosedEmbedding (𝟭 (Over (Spec (CommRingCat.of ℚ)))) f ↔
        ∃ (V : Over (Spec (CommRingCat.of ℚ))) (j : V ⟶ Y) (g : X ⟶ V),
          H.IsOpen j ∧ IsClosedImmersion g.left ∧ g ≫ j = f) := by
  intro H X Y f
  suffices key : ∀ (cl' : Over (Spec (CommRingCat.of ℚ)) ⥤ Over (Spec (CommRingCat.of ℚ)))
      (H : IsClassicalTruncation cl') {X Y : Over (Spec (CommRingCat.of ℚ))} (f : X ⟶ Y),
      @locallyClosedEmbedding _ _ ℚ _ cl' H _ _ f ↔
        ∃ (V : Over (Spec (CommRingCat.of ℚ))) (j : V ⟶ Y) (g : X ⟶ V),
        H.IsOpen j ∧ closedEmbeddingAlong (cl' ⋙ Over.forget _) g ∧ g ≫ j = f from
    key _ H f
  intro cl' H X Y f
  constructor
  · intro hf
    have : IsImmersion ((cl' ⋙ Over.forget _).map f) := hf
    obtain ⟨V, j, hj, hr⟩ := H.lift ((cl' ⋙ Over.forget _).map f).coborderRange
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have hsub : Set.range ((cl' ⋙ Over.forget _).map f) ⊆
        Set.range ((cl' ⋙ Over.forget _).map j) := by
      rw [hr]
      exact subset_coborder
    obtain ⟨g, hg, -⟩ := H.factor j f hj hsub
    refine ⟨V, j, g, hj, ?_, hg⟩
    let e := IsOpenImmersion.isoOfRangeEq ((cl' ⋙ Over.forget _).map j)
      ((cl' ⋙ Over.forget _).map f).coborderRange.ι (by rw [hr, Scheme.Opens.range_ι])
    have he : e.hom ≫ ((cl' ⋙ Over.forget _).map f).coborderRange.ι =
        (cl' ⋙ Over.forget _).map j :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h1 : (cl' ⋙ Over.forget _).map g ≫ e.hom =
        ((cl' ⋙ Over.forget _).map f).liftCoborder := by
      rw [← cancel_mono ((cl' ⋙ Over.forget _).map f).coborderRange.ι, Category.assoc, he,
        ← Functor.map_comp, hg, Scheme.Hom.liftCoborder_ι]
    have h2 : (cl' ⋙ Over.forget _).map g = ((cl' ⋙ Over.forget _).map f).liftCoborder ≫ e.inv := by
      rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    show IsClosedImmersion ((cl' ⋙ Over.forget _).map g)
    rw [h2]
    infer_instance
  · rintro ⟨V, j, g, hj, hg, rfl⟩
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have : IsClosedImmersion ((cl' ⋙ Over.forget _).map g) := hg
    show IsImmersion ((cl' ⋙ Over.forget _).map (g ≫ j))
    rw [Functor.map_comp]
    infer_instance

/-- Under every classical truncation structure on the first projection `Sch_ℚ × Sch_ℚ ⥤ Sch_ℚ`,
the identity of `(Spec ℚ, Spec ℚ)` factors as a closed embedding followed by one of the
structure's open embeddings. Catches a class without the detection of factorisations. -/
theorem locallyClosedEmbedding_fst_id_iff :
    ∀ H : IsClassicalTruncation (CategoryTheory.Prod.fst (Over (Spec (CommRingCat.of ℚ)))
        (Over (Spec (CommRingCat.of ℚ)))),
      (locallyClosedEmbedding (CategoryTheory.Prod.fst (Over (Spec (CommRingCat.of ℚ)))
          (Over (Spec (CommRingCat.of ℚ))))
          (𝟙 ((Over.mk (𝟙 (Spec (CommRingCat.of ℚ))), Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) :
            Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ)))) ↔
        ∃ (V : Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ)))
          (j : V ⟶ ((Over.mk (𝟙 (Spec (CommRingCat.of ℚ))), Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) :
            Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ))))
          (g : ((Over.mk (𝟙 (Spec (CommRingCat.of ℚ))), Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) :
            Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ))) ⟶ V),
          H.IsOpen j ∧ IsClosedImmersion g.1.left ∧ g ≫ j = 𝟙 _) := by
  intro H
  suffices key : ∀ (cl' : Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ)) ⥤
        Over (Spec (CommRingCat.of ℚ))) (H : IsClassicalTruncation cl')
      {X Y : Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ))} (f : X ⟶ Y),
      @locallyClosedEmbedding _ _ ℚ _ cl' H _ _ f ↔
        ∃ (V : Over (Spec (CommRingCat.of ℚ)) × Over (Spec (CommRingCat.of ℚ))) (j : V ⟶ Y)
          (g : X ⟶ V),
        H.IsOpen j ∧ closedEmbeddingAlong (cl' ⋙ Over.forget _) g ∧ g ≫ j = f from
    key _ H _
  intro cl' H X Y f
  constructor
  · intro hf
    have : IsImmersion ((cl' ⋙ Over.forget _).map f) := hf
    obtain ⟨V, j, hj, hr⟩ := H.lift ((cl' ⋙ Over.forget _).map f).coborderRange
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have hsub : Set.range ((cl' ⋙ Over.forget _).map f) ⊆
        Set.range ((cl' ⋙ Over.forget _).map j) := by
      rw [hr]
      exact subset_coborder
    obtain ⟨g, hg, -⟩ := H.factor j f hj hsub
    refine ⟨V, j, g, hj, ?_, hg⟩
    let e := IsOpenImmersion.isoOfRangeEq ((cl' ⋙ Over.forget _).map j)
      ((cl' ⋙ Over.forget _).map f).coborderRange.ι (by rw [hr, Scheme.Opens.range_ι])
    have he : e.hom ≫ ((cl' ⋙ Over.forget _).map f).coborderRange.ι =
        (cl' ⋙ Over.forget _).map j :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h1 : (cl' ⋙ Over.forget _).map g ≫ e.hom =
        ((cl' ⋙ Over.forget _).map f).liftCoborder := by
      rw [← cancel_mono ((cl' ⋙ Over.forget _).map f).coborderRange.ι, Category.assoc, he,
        ← Functor.map_comp, hg, Scheme.Hom.liftCoborder_ι]
    have h2 : (cl' ⋙ Over.forget _).map g = ((cl' ⋙ Over.forget _).map f).liftCoborder ≫ e.inv := by
      rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    show IsClosedImmersion ((cl' ⋙ Over.forget _).map g)
    rw [h2]
    infer_instance
  · rintro ⟨V, j, g, hj, hg, rfl⟩
    have : IsOpenImmersion ((cl' ⋙ Over.forget _).map j) := H.isOpenImmersion_map j hj
    have : IsClosedImmersion ((cl' ⋙ Over.forget _).map g) := hg
    show IsImmersion ((cl' ⋙ Over.forget _).map (g ≫ j))
    rw [Functor.map_comp]
    infer_instance

/-- Non-instance (over `ℚ`): the constant functor at the point `Spec ℚ` of
`Sch_ℚ` is not a classical truncation. The empty open of `Spec ℚ` would be the image of
`cl j = 𝟙 (Spec ℚ)`, which is all of the nonempty `Spec ℚ`. -/
theorem not_isClassicalTruncation_const :
    IsEmpty (IsClassicalTruncation ((Functor.const (Over (Spec (CommRingCat.of ℚ)))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))))) := by
  constructor
  intro H
  obtain ⟨V, j, -, hj⟩ := H.lift (Y := Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) ⊥
  have e : Set.range (((Functor.const (Over (Spec (CommRingCat.of ℚ)))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) ⋙ Over.forget _).map j) = Set.univ := by
    change Set.range (𝟙 (Spec (CommRingCat.of ℚ))) = Set.univ
    exact Set.range_eq_univ.2 (fun x => ⟨x, rfl⟩)
  rw [e, TopologicalSpace.Opens.coe_bot] at hj
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of ℚ)) := inferInstance
  exact (Set.ext_iff.1 hj x).1 (Set.mem_univ x)

/-- Non-instance (the reduction functor and every functor like it): a functor `Sch_ℚ ⥤ Sch_ℚ`
all of whose values are reduced is not a classical truncation. The inclusion being fully faithful,
the unit of `ι ⊣ cl'` is an isomorphism, so `Spec ℚ[ε]` would be isomorphic to a value of `cl'`;
it is not reduced. -/
theorem not_isClassicalTruncation_of_isReduced :
    ∀ cl' : Over (Spec (CommRingCat.of ℚ)) ⥤ Over (Spec (CommRingCat.of ℚ)),
      (∀ Y, IsReduced (cl'.obj Y).left) → IsEmpty (IsClassicalTruncation cl') := by
  intro cl' hcl
  constructor
  intro H
  have := H.fullyFaithful.full
  have := H.fullyFaithful.faithful
  let T : Over (Spec (CommRingCat.of ℚ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))
  have : IsIso (H.adj.unit.app T) := inferInstance
  have : IsIso (H.adj.unit.app T).left :=
    Functor.map_isIso (Over.forget _) (H.adj.unit.app T)
  have : IsReduced ((H.ι ⋙ cl').obj T).left := hcl (H.ι.obj T)
  have hT : IsReduced (Spec (CommRingCat.of (DualNumber ℚ))) :=
    isReduced_of_isOpenImmersion (H.adj.unit.app T).left
  have : _root_.IsReduced (CommRingCat.of (DualNumber ℚ)) :=
    (affine_isReduced_iff (CommRingCat.of (DualNumber ℚ))).1 hT
  have h0 : (DualNumber.eps : DualNumber ℚ) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h1 := congrArg TrivSqZeroExt.snd h0
  rw [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h1
  exact one_ne_zero h1

/-- Non-instance: the constant functor at the empty scheme over `ℚ`, on the one-object category,
is not a classical truncation: a fully faithful inclusion would give a map `Spec ℚ → ∅` over `ℚ`.
Its opens and factorisations are all trivial, so this catches a class without the inclusion and
adjunction. -/
theorem not_isClassicalTruncation_const_empty :
    IsEmpty (IsClassicalTruncation ((Functor.const (Discrete PUnit.{1})).obj
      (Over.mk (emptyIsInitial.to (Spec (CommRingCat.of ℚ)))))) := by
  constructor
  intro H
  let a : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶
      Over.mk (emptyIsInitial.to (Spec (CommRingCat.of ℚ))) :=
    H.fullyFaithful.preimage (Discrete.eqToHom (Subsingleton.elim _ _))
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of ℚ)) := inferInstance
  exact (inferInstance : IsEmpty (∅ : Scheme.{0})).false (a.left x)

/-- Over `ℚ`: there is no classical truncation structure on the
constant functor at the point `Spec ℚ` of `Sch_ℚ` under which the structure map `𝔸¹_ℚ → Spec ℚ` is
a locally closed embedding. Along that functor the map truncates to `𝟙 (Spec ℚ)`, an immersion. -/
theorem not_exists_locallyClosedEmbedding_const_affineLine :
    ¬ ∃ _ : IsClassicalTruncation ((Functor.const (Over (Spec (CommRingCat.of ℚ)))).obj
        (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))),
      locallyClosedEmbedding ((Functor.const (Over (Spec (CommRingCat.of ℚ)))).obj
          (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))))
        (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))))
          (V := Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))
          (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) (Category.comp_id _)) := by
  rintro ⟨H, -⟩
  obtain ⟨V, j, -, hj⟩ := H.lift (Y := Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) ⊥
  have e : Set.range (((Functor.const (Over (Spec (CommRingCat.of ℚ)))).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) ⋙ Over.forget _).map j) = Set.univ := by
    change Set.range (𝟙 (Spec (CommRingCat.of ℚ))) = Set.univ
    exact Set.range_eq_univ.2 (fun x => ⟨x, rfl⟩)
  rw [e, TopologicalSpace.Opens.coe_bot] at hj
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of ℚ)) := inferInstance
  exact (Set.ext_iff.1 hj x).1 (Set.mem_univ x)

/-- The tied class has a term over a field: the degenerate classical truncation `𝟭 Sch_ℚ`
(`𝒟 = Sch_ℚ`). Catches a class whose inclusion starts from all of `Scheme`: a right adjoint keeps
the terminal object, and `Spec ℚ` is not terminal in `Scheme`. -/
theorem nonempty_isClassicalTruncation_id_rat :
    Nonempty (IsClassicalTruncation (𝟭 (Over (Spec (CommRingCat.of ℚ))))) :=
  ⟨IsClassicalTruncation.id ℚ⟩

/-- Test (GR Cor. 1.2.2, classical instance): if `f` is a closed embedding, `f(X) = X`, i.e.
`X --𝟙--> X --f--> Y` is the closure of the image of `f`. -/
theorem isClosureOfImageAlong_id_self {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] :
    IsClosureOfImageAlong (𝟭 Scheme.{u}) (𝟙 X) f := by
  refine ⟨(‹IsClosedImmersion f› : IsClosedImmersion f), ?_⟩
  intro Z' ι' j' _ h
  exact ⟨ι', ⟨Category.id_comp _, by simpa using h⟩, fun v hv => by simpa using hv.1⟩

/-- Non-instance: for a closed embedding `f : X → Y` that is not an isomorphism, `Y` itself
(`X --f--> Y --𝟙--> Y`) is not the closure of the image of `f`. -/
theorem not_isClosureOfImageAlong_id_of_not_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (hf : ¬ IsIso f) :
    ¬ IsClosureOfImageAlong (𝟭 Scheme.{u}) f (𝟙 Y) := by
  rintro ⟨-, h⟩
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := h (𝟙 X) f
    (‹IsClosedImmersion f› : IsClosedImmersion f) (by simp)
  exact hf ⟨⟨v, hv₁, hv₂⟩⟩

/-- Helper (Yoneda): a map of prestacks between schemes with affine source is induced by a map of
schemes. -/
lemma AffineScheme.exists_eq_whiskerLeft_yoneda_map {S T : Scheme.{u}} [IsAffine S]
    (s : AffineScheme.forgetToScheme.op ⋙ yoneda.obj S ⟶
      AffineScheme.forgetToScheme.op ⋙ yoneda.obj T) :
    ∃ φ : S ⟶ T, s = Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map φ) := by
  refine ⟨s.app (op (AffineScheme.of S)) (𝟙 S), ?_⟩
  ext S' a
  let a' := AffineScheme.forgetToScheme.preimage (X := S'.unop) (Y := AffineScheme.of S) a
  have h2 : AffineScheme.forgetToScheme.map a' = a := Functor.map_preimage _ _
  have h1 : s.app S' ((AffineScheme.forgetToScheme.map a' ≫
      𝟙 (AffineScheme.forgetToScheme.obj (AffineScheme.of S)) :
        AffineScheme.forgetToScheme.obj S'.unop ⟶
          AffineScheme.forgetToScheme.obj (AffineScheme.of S))) =
      AffineScheme.forgetToScheme.map a' ≫ s.app (op (AffineScheme.of S))
        (𝟙 (AffineScheme.forgetToScheme.obj (AffineScheme.of S))) :=
    NatTrans.naturality_apply s a'.op _
  rw [Category.comp_id, h2] at h1
  exact h1

/-- Helper (Yoneda): maps of schemes with affine source inducing the same map of prestacks agree. -/
lemma AffineScheme.eq_of_whiskerLeft_yoneda_map_eq {S T : Scheme.{u}} [IsAffine S] {a b : S ⟶ T}
    (h : Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map a) =
      Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map b)) : a = b :=
  (Category.id_comp a).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op (AffineScheme.of S))) (𝟙 S)).trans
      (Category.id_comp b))

/-- For an affine scheme `A`, the Yoneda presheaf of `A` is the functor of points of `A`
restricted to affine schemes. -/
noncomputable def AffineScheme.yonedaIsoForgetToScheme (A : AffineScheme.{u}) :
    yoneda.obj A ≅
      AffineScheme.forgetToScheme.op ⋙ yoneda.obj (AffineScheme.forgetToScheme.obj A) :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      (Functor.FullyFaithful.ofFullyFaithful AffineScheme.forgetToScheme).homEquiv)
    (fun _ => by ext; simp [Functor.FullyFaithful.homEquiv])

/-- Naturality of `AffineScheme.yonedaIsoForgetToScheme`. -/
lemma AffineScheme.yonedaIsoForgetToScheme_hom_naturality {A B : AffineScheme.{u}}
    (f : A ⟶ B) :
    yoneda.map f ≫ (AffineScheme.yonedaIsoForgetToScheme B).hom =
      (AffineScheme.yonedaIsoForgetToScheme A).hom ≫
        Functor.whiskerLeft AffineScheme.forgetToScheme.op
          (yoneda.map (AffineScheme.forgetToScheme.map f)) := by
  ext; simp [AffineScheme.yonedaIsoForgetToScheme, Functor.FullyFaithful.homEquiv]

/-- Naturality of `AffineScheme.yonedaIsoForgetToScheme`, inverse form. -/
lemma AffineScheme.yonedaIsoForgetToScheme_inv_naturality {A B : AffineScheme.{u}}
    (f : A ⟶ B) :
    Functor.whiskerLeft AffineScheme.forgetToScheme.op
        (yoneda.map (AffineScheme.forgetToScheme.map f)) ≫
      (AffineScheme.yonedaIsoForgetToScheme B).inv =
      (AffineScheme.yonedaIsoForgetToScheme A).inv ≫ yoneda.map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    AffineScheme.yonedaIsoForgetToScheme_hom_naturality]

/-- Characterisation (agreement with the literal reading of the source): `f` is a closed
embedding iff for every affine `S` and `s : S → Y₂` some scheme `Z` with a closed immersion
`i : Z → S` and `g : Z → Y₁` completes a pullback square of prestacks. -/
theorem AffineScheme.isClosedEmbedding_iff_exists_isPullback
    {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂) :
    AffineScheme.IsClosedEmbedding f ↔
      ∀ (S : Scheme.{u}) [IsAffine S] (s : AffineScheme.forgetToScheme.op ⋙ yoneda.obj S ⟶ Y₂),
        ∃ (Z : Scheme.{u}) (i : Z ⟶ S) (g : AffineScheme.forgetToScheme.op ⋙ yoneda.obj Z ⟶ Y₁),
          IsClosedImmersion i ∧
            IsPullback g (Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map i))
              f s := by
  constructor
  · intro h S _ s
    obtain ⟨b, snd, fst, hpb⟩ :=
      h.rep ((AffineScheme.yonedaIsoForgetToScheme (AffineScheme.of S)).hom ≫ s)
    have hi : IsClosedImmersion (AffineScheme.forgetToScheme.map snd) := h.property _ _ _ hpb
    refine ⟨AffineScheme.forgetToScheme.obj b, AffineScheme.forgetToScheme.map snd,
      (AffineScheme.yonedaIsoForgetToScheme b).inv ≫ fst, hi, ?_⟩
    refine IsPullback.of_iso hpb (AffineScheme.yonedaIsoForgetToScheme b) (Iso.refl _)
      (AffineScheme.yonedaIsoForgetToScheme (AffineScheme.of S)) (Iso.refl _) (by simp) ?_
      (by simp) (by rfl)
    exact AffineScheme.yonedaIsoForgetToScheme_hom_naturality snd
  · intro h
    have : (MorphismProperty.inverseImage @IsClosedImmersion
        AffineScheme.forgetToScheme).RespectsIso :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (fun a g => ?_)
    have : IsAffine (AffineScheme.forgetToScheme.obj a) := essImage_Spec.mp a.property
    obtain ⟨Z, i, gZ, hi, hpb⟩ :=
      h (AffineScheme.forgetToScheme.obj a) ((AffineScheme.yonedaIsoForgetToScheme a).inv ≫ g)
    have : IsAffine Z := isAffine_of_isAffineHom i
    let snd : AffineScheme.of Z ⟶ a := AffineScheme.forgetToScheme.preimage i
    have hsnd : AffineScheme.forgetToScheme.map snd = i := Functor.map_preimage _ _
    refine ⟨AffineScheme.of Z,
      (AffineScheme.yonedaIsoForgetToScheme (AffineScheme.of Z)).hom ≫ gZ, snd, ?_, ?_⟩
    · refine IsPullback.of_iso hpb (AffineScheme.yonedaIsoForgetToScheme (AffineScheme.of Z)).symm
        (Iso.refl _) (AffineScheme.yonedaIsoForgetToScheme a).symm (Iso.refl _)
        ((Iso.inv_hom_id_assoc _ _).symm) ?_ (by simp) (by simp)
      have e := AffineScheme.yonedaIsoForgetToScheme_inv_naturality snd
      rw [hsnd] at e
      exact e
    · show IsClosedImmersion (AffineScheme.forgetToScheme.map snd)
      rw [hsnd]
      exact hi

/-- A closed embedding of schemes `j : X ↪ T`, viewed as a map of prestacks, is a closed
embedding of prestacks. -/
theorem AffineScheme.isClosedEmbedding_of_isClosedImmersion {X T : Scheme.{u}} (j : X ⟶ T)
    [IsClosedImmersion j] :
    AffineScheme.IsClosedEmbedding (Functor.whiskerLeft AffineScheme.forgetToScheme.op
      (yoneda.map j)) := by
  rw [AffineScheme.isClosedEmbedding_iff_exists_isPullback]
  intro S _ s
  obtain ⟨φ, rfl⟩ := AffineScheme.exists_eq_whiskerLeft_yoneda_map s
  exact ⟨pullback j φ, pullback.snd j φ, Functor.whiskerLeft _ (yoneda.map (pullback.fst j φ)),
    inferInstance, (yoneda ⋙ (Functor.whiskeringLeft AffineScheme.{u}ᵒᵖ Scheme.{u}ᵒᵖ (Type u)).obj
      AffineScheme.forgetToScheme.op).map_isPullback (IsPullback.of_hasPullback j φ)⟩

/-- Non-instance: the fold map `Spec ℤ ⊔ Spec ℤ → Spec ℤ`, viewed as a map of prestacks, is not a
closed embedding (test against `S = Spec ℤ` with the identity). -/
theorem AffineScheme.not_isClosedEmbedding_Spec_diagInt :
    ¬ AffineScheme.IsClosedEmbedding (Functor.whiskerLeft AffineScheme.forgetToScheme.op
      (yoneda.map (AlgebraicGeometry.Spec.map diagInt))) := by
  intro h
  obtain ⟨Z, i, g, hi, hpb⟩ := (AffineScheme.isClosedEmbedding_iff_exists_isPullback _).1 h
    (AlgebraicGeometry.Spec (CommRingCat.of ℤ)) (𝟙 _)
  have := hi
  have : IsAffine Z := isAffine_of_isAffineHom i
  have : IsIso g := hpb.isIso_fst_of_isIso
  obtain ⟨w, rfl⟩ := AffineScheme.exists_eq_whiskerLeft_yoneda_map g
  obtain ⟨z, hz⟩ := AffineScheme.exists_eq_whiskerLeft_yoneda_map
    (inv (Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map w)))
  have hw' : Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map w) ≫
      Functor.whiskerLeft AffineScheme.forgetToScheme.op
        (yoneda.map (AlgebraicGeometry.Spec.map diagInt)) =
      Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map i) := by
    simpa using hpb.w
  have hw : w ≫ AlgebraicGeometry.Spec.map diagInt = i :=
    AffineScheme.eq_of_whiskerLeft_yoneda_map_eq (by simpa using hw')
  have hzw : z ≫ w = 𝟙 _ := AffineScheme.eq_of_whiskerLeft_yoneda_map_eq (by simp [← hz])
  have hzi : z ≫ i = AlgebraicGeometry.Spec.map diagInt := by
    refine AffineScheme.eq_of_whiskerLeft_yoneda_map_eq ?_
    simp only [Functor.map_comp, Functor.whiskerLeft_comp]
    rw [← hw', ← Category.assoc, ← hz, IsIso.inv_hom_id, Category.id_comp]
  have hwz : w ≫ z = 𝟙 Z := by
    rw [← cancel_mono i, Category.assoc, hzi, hw, Category.id_comp]
  have : IsIso z := ⟨⟨w, hzw, hwz⟩⟩
  have hp : IsClosedImmersion (AlgebraicGeometry.Spec.map diagInt) := by
    rw [← hzi]
    infer_instance
  exact diagInt_not_surjective ((isClosedImmersion_Spec_map_iff diagInt).1 hp)

/-- Degenerate case: every map into the empty prestack is a closed embedding (vacuously: no
affine `S` maps to it, since `𝟙 S` is a point of `S` over `S`). -/
theorem AffineScheme.isClosedEmbedding_to_empty {Y₁ : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (f : Y₁ ⟶ (Functor.const AffineScheme.{u}ᵒᵖ).obj PEmpty.{u + 1}) :
    AffineScheme.IsClosedEmbedding f := by
  rw [AffineScheme.isClosedEmbedding_iff_exists_isPullback]
  intro S _ s
  exact (s.app (op (AffineScheme.of S)) (𝟙 S)).elim

/-- Degenerate non-instance: the map from the empty prestack to `Spec ℤ` is not a closed
embedding. The empty scheme is an affine test scheme, and every scheme `Z` has a point over it,
so no scheme represents the (empty) base change along `𝟙 (Spec ℤ)`. -/
theorem AffineScheme.not_isClosedEmbedding_from_empty_Spec_int
    (f : (Functor.const AffineScheme.{0}ᵒᵖ).obj PEmpty.{1} ⟶
      AffineScheme.forgetToScheme.op ⋙ yoneda.obj (AlgebraicGeometry.Spec (CommRingCat.of ℤ))) :
    ¬ AffineScheme.IsClosedEmbedding f := by
  intro h
  obtain ⟨Z, i, g, -, -⟩ := (AffineScheme.isClosedEmbedding_iff_exists_isPullback f).1 h
    (AlgebraicGeometry.Spec (CommRingCat.of ℤ)) (𝟙 _)
  let E : Scheme.{0} := ∅
  have : IsAffine E := inferInstance
  exact (g.app (op (AffineScheme.of E)) (emptyIsInitial.to Z)).elim

/-- Non-instance: `Spec ℚ → Spec ℤ` (the generic point) is an affine morphism but not a closed
embedding, since `ℤ → ℚ` is not surjective. Catches a closed embedding read as an affine map.
Catalogue: rt-def-closed-embedding-2. -/
theorem not_closedEmbeddingAlong_Spec_int_rat :
    ¬ closedEmbeddingAlong Scheme.Spec (CommRingCat.ofHom (Int.castRingHom ℚ)).op := by
  rw [closedEmbeddingAlong_Spec_iff]
  intro h
  obtain ⟨n, hn⟩ := h (1 / 2 : ℚ)
  change ℤ at n
  have hn' : ((2 * n : ℤ) : ℚ) = 1 := by
    have : (n : ℚ) = 1 / 2 := hn
    push_cast [this]; norm_num
  have : 2 * n = 1 := by exact_mod_cast hn'
  omega

/-- Non-instance: the open embedding `Spec ℤ[1/2] → Spec ℤ` is not a closed embedding (`1/2` is not
in the image of `ℤ`). Catches a closed embedding read as a locally closed one (an immersion).
Catalogue: rt-def-closed-embedding-2. -/
theorem not_closedEmbeddingAlong_Spec_localizationAway_two :
    ¬ closedEmbeddingAlong Scheme.Spec
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))).op := by
  rw [closedEmbeddingAlong_Spec_iff]
  intro h
  obtain ⟨n, hn⟩ := h (IsLocalization.mk' (Localization.Away (2 : ℤ)) (1 : ℤ)
    (⟨2, Submonoid.mem_powers 2⟩ : Submonoid.powers (2 : ℤ)))
  change ℤ at n
  have hn' : algebraMap ℤ (Localization.Away (2 : ℤ)) (n * 2) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) 1 := by
    have e : algebraMap ℤ (Localization.Away (2 : ℤ)) n = _ := hn
    rw [map_mul, e, IsLocalization.mk'_spec]
  have h2 : n * 2 = 1 := IsLocalization.injective (Localization.Away (2 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero : (2 : ℤ) ≠ 0)) hn'
  omega

/-- The open embedding `Spec ℤ[1/2] → Spec ℤ` is a locally closed embedding. Catches a locally
closed embedding read as a closed one. Catalogue: rt-def-locally-closed-embedding. -/
theorem locallyClosedEmbeddingAlong_Spec_localizationAway_two :
    locallyClosedEmbeddingAlong Scheme.Spec
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))).op := by
  show IsImmersion (Scheme.Spec.map _)
  rw [Scheme.Spec_map, Quiver.Hom.unop_op]
  infer_instance

/-- The closed point `Spec 𝔽₂ → Spec ℤ` is a locally closed embedding. Catches a locally closed
embedding read as an open one. Catalogue: rt-def-locally-closed-embedding. -/
theorem locallyClosedEmbeddingAlong_Spec_int_zmod_two :
    locallyClosedEmbeddingAlong Scheme.Spec (CommRingCat.ofHom (Int.castRingHom (ZMod 2))).op := by
  refine locallyClosedEmbeddingAlong_of_closedEmbeddingAlong _ _ ?_
  rw [closedEmbeddingAlong_Spec_iff]
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := 2) x
  exact ⟨a, by simp⟩

/-- Non-instance: the fold map `Spec ℤ ⊔ Spec ℤ → Spec ℤ`, as a map of representable prestacks on
affine schemes, is not a closed embedding. Catches dropping the closed-immersion condition or
weakening the pullback square to a commuting one. Catalogue: rt-def-closed-embedding. -/
theorem AffineScheme.not_isClosedEmbedding_yoneda_Spec_diag :
    ¬ AffineScheme.IsClosedEmbedding (yoneda.map (AffineScheme.Spec.map
      (CommRingCat.ofHom ((RingHom.id ℤ).prod (RingHom.id ℤ))).op)) := by
  intro h
  exact not_closedEmbeddingAlong_Spec_diagInt (MorphismProperty.of_relative_map (F := yoneda)
    (P := MorphismProperty.inverseImage @IsClosedImmersion AffineScheme.forgetToScheme) h)

/-- The closed point `Spec 𝔽₂ → Spec ℤ`, as a map of representable prestacks on affine
schemes, is a closed embedding. Catches closed read as open. Catalogue: rt-def-closed-embedding. -/
theorem AffineScheme.isClosedEmbedding_yoneda_Spec_int_zmod_two :
    AffineScheme.IsClosedEmbedding (yoneda.map (AffineScheme.Spec.map
      (CommRingCat.ofHom (Int.castRingHom (ZMod 2))).op)) := by
  have : (MorphismProperty.inverseImage @IsClosedImmersion
      AffineScheme.forgetToScheme).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have hg : IsClosedImmersion (Scheme.Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))).op) :=
    (closedEmbeddingAlong_Spec_iff _).2 (fun x => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective (n := 2) x
      exact ⟨a, by simp⟩)
  refine MorphismProperty.relative.of_exists (fun a s => ?_)
  obtain ⟨s, rfl⟩ := yoneda.map_surjective s
  refine ⟨pullback _ s, yoneda.map (pullback.fst _ s), pullback.snd _ s,
    (IsPullback.of_hasPullback _ s).map yoneda, ?_⟩
  show IsClosedImmersion (AffineScheme.forgetToScheme.map (pullback.snd _ s))
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback _ s).map AffineScheme.forgetToScheme) hg

end AlgebraicGeometry
