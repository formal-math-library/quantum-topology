import Canon.FactorizationHomology.IntervalOperad
import Canon.Lemmas.KhovanovRozansky.FlatStrip

/-!
# Disks embedded in an interval

Lurie, *Higher Algebra*, Remarks 5.4.5.7 and 5.4.5.8, describes the ordinary operad of disks over a
manifold in two ways: by open embeddings of disks, with embeddings over the manifold as operations,
and by the images of these embeddings, with one operation for pairwise disjoint subsets of a disk.
`FactorizationHomology.IntervalOp` and `FactorizationHomology.IntervalOp.Disc` have the second form,
for an interval. This file proves that it agrees with the first.

## Main results

* `Checks.IntervalDisks.isEquivalence_imageFunctor`: the category of embedded disks is equivalent to
  `FactorizationHomology.IntervalOp.Disc`.
* `Checks.IntervalDisks.exists_isOpenEmbedding_iff`: embeddings of disjoint unions of disks are the
  operations of `FactorizationHomology.IntervalOp`.
-/

open FactorizationHomology Set Topology CategoryTheory

universe u

namespace Checks.IntervalDisks

/-- A set of real numbers that is an interval, not empty and not compact is homeomorphic to the
line or to the closed half-line. -/
theorem nonempty_homeomorph_of_ordConnected {U : Set ℝ} (hU : U.OrdConnected) (hne : U.Nonempty)
    (hc : ¬ IsCompact U) : Nonempty (U ≃ₜ ℝ) ∨ Nonempty (U ≃ₜ Ici (0 : ℝ)) := by
  let φ : ℝ ≃ₜ Metric.ball (0 : ℝ) 1 := Homeomorph.unitBall
  let ψ : ℝ → ℝ := fun x => (φ x : ℝ)
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp φ.isEmbedding
  obtain ⟨V, hV⟩ : ∃ V : Set ℝ, V = ψ '' U := ⟨_, rfl⟩
  have e : U ≃ₜ V := (hψ.homeomorphImage U).trans (Homeomorph.setCongr hV.symm)
  have hVc : ¬ IsCompact V := fun h => hc (hψ.isCompact_iff.2 (hV ▸ h))
  have hVp : _root_.IsPreconnected V := hV ▸ hU.isPreconnected.image _ hψ.continuous.continuousOn
  have hVn : V.Nonempty := hV ▸ hne.image _
  have hVs : ∀ x ∈ V, -1 < x ∧ x < 1 := by
    subst hV
    rintro _ ⟨x, -, rfl⟩
    have : ψ x ∈ Metric.ball (0 : ℝ) 1 := (φ x).2
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at this
  suffices Nonempty (V ≃ₜ ℝ) ∨ Nonempty (V ≃ₜ Ici (0 : ℝ)) from
    this.imp (fun ⟨f⟩ => ⟨e.trans f⟩) fun ⟨f⟩ => ⟨e.trans f⟩
  have hmem := hVp.mem_intervals
  generalize sInf V = a at hmem
  generalize sSup V = b at hmem
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd isCompact_Icc hVc
  · have hab : 0 < b - a := sub_pos.2 (nonempty_Ico.1 hVn)
    refine .inr ⟨(Homeomorph.setCongr ?_).trans
      (KhovanovRozansky.FlatStrip.halfOpenHomeomorph (1 / (b - a)) a (one_div_pos.2 hab).ne')⟩
    ext x
    simp [one_div, ← div_eq_inv_mul, div_lt_one hab, le_div_iff₀ hab]
  · have hab : 0 < b - a := sub_pos.2 (nonempty_Ioc.1 hVn)
    refine .inr ⟨(Homeomorph.setCongr ?_).trans (KhovanovRozansky.FlatStrip.halfOpenHomeomorph
      (-(1 / (b - a))) b (neg_neg_of_pos (one_div_pos.2 hab)).ne)⟩
    ext x
    rw [mem_ofPred, neg_mul, ← mul_neg, neg_sub]
    simp [one_div, ← div_eq_inv_mul, div_lt_one hab, le_div_iff₀ hab, and_comm]
  · exact .inl (KhovanovRozansky.FlatStrip.nonempty_homeomorph_Ioo (nonempty_Ioo.1 hVn))
  · exact absurd (hVs (max a 1) (le_max_left a 1)).2 (le_max_right a 1).not_gt
  · have := (hVs (max a 1 + 1) ((le_max_left a 1).trans_lt (lt_add_one _))).2
    linarith [le_max_right a 1]
  · exact absurd (hVs (min b (-1)) (min_le_left b _)).1 (min_le_right b _).not_gt
  · have := (hVs (min b (-1) - 1) ((sub_one_lt _).trans_le (min_le_left b _))).1
    linarith [min_le_right b (-1)]
  · exact absurd (hVs 1 (mem_univ _)).2 (lt_irrefl _)
  · exact absurd rfl hVn.ne_empty

/-- The closed half-line if `h` is `true`, and the line if `h` is `false`. -/
def piece (h : Bool) : Set ℝ :=
  if h then Ici 0 else univ

/-- A disk embedded in `J`: an open embedding in `J` of a finite disjoint union of lines and closed
half-lines. -/
structure EmbeddedDisk (J : Set ℝ) where
  /-- The number of components. -/
  card : ℕ
  /-- Whether a component is a half-line. -/
  half : Fin card → Bool
  /-- The embedding. -/
  emb : (Σ i, piece (half i)) → J
  isOpenEmbedding : IsOpenEmbedding emb

variable {J : Set ℝ}

/-- The disjoint union of lines and half-lines that is embedded. -/
abbrev EmbeddedDisk.carrier (X : EmbeddedDisk J) : Type :=
  Σ i, piece (X.half i)

/-- The image of an embedded disk, as a set of real numbers. -/
def EmbeddedDisk.image (X : EmbeddedDisk J) : Set ℝ :=
  Subtype.val '' range X.emb

/-- A morphism of disks embedded in `J` is an open embedding of one in the other over `J`. -/
instance : Category (EmbeddedDisk J) where
  Hom X Y := {f : X.carrier → Y.carrier // IsOpenEmbedding f ∧ Y.emb ∘ f = X.emb}
  id X := ⟨id, .id, rfl⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, by rw [← Function.comp_assoc, g.2.2, f.2.2]⟩

/-- A line and a half-line are connected and not compact. -/
theorem piece_props (h : Bool) : (piece h).OrdConnected ∧ (piece h).Nonempty ∧
    ¬ IsCompact (piece h) := by
  cases h
  · exact ⟨ordConnected_univ, univ_nonempty, noncompact_univ ℝ⟩
  · exact ⟨ordConnected_Ici, nonempty_Ici, fun h => not_bddAbove_Ici 0 h.bddAbove⟩

/-- The image of a disk embedded in `J` is a disc-like open subset of `J`. -/
theorem isDiscLike_image (X : EmbeddedDisk J) : IntervalOp.IsDiscLike J X.image := by
  refine ⟨X.card, fun i => range fun x => (X.emb ⟨i, x⟩ : ℝ), fun i => ?_, fun i j hij => ?_, ?_⟩
  · have he : IsOpenEmbedding fun x => X.emb ⟨i, x⟩ := X.isOpenEmbedding.comp .sigmaMk
    have he' : IsEmbedding fun x => (X.emb ⟨i, x⟩ : ℝ) := .comp .subtypeVal he.isEmbedding
    obtain ⟨h₁, h₂, h₃⟩ := piece_props (X.half i)
    refine ⟨?_, ?_, ?_, ?_, fun hc => h₃ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (X.emb ⟨i, x⟩).2
    · have := h₂.to_subtype
      exact range_nonempty _
    · have := Subtype.preconnectedSpace h₁.isPreconnected
      exact (isPreconnected_range he'.continuous).ordConnected
    · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 he.isOpen_range
      refine ⟨O, hO, ?_⟩
      rw [inter_comm, ← Subtype.image_preimage_coe, hOe, ← range_comp]
      rfl
    · rw [isCompact_iff_isCompact_univ, he'.isCompact_iff, image_univ]
      exact hc
  · rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (congrArg Sigma.fst (X.isOpenEmbedding.injective (Subtype.ext hy))).symm
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨i, y⟩, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, y, rfl⟩
    · intro hx
      obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, ⟨⟨i, y⟩, rfl⟩, rfl⟩

/-- Open embeddings with disjoint images are together an open embedding of the disjoint union. -/
theorem isOpenEmbedding_sigma {ι Y : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] {g : ∀ i, X i → Y} (hg : ∀ i, IsOpenEmbedding (g i))
    (hdis : Pairwise fun i j => Disjoint (range (g i)) (range (g j))) :
    IsOpenEmbedding fun p : Σ i, X i => g p.1 p.2 := by
  refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (hg i).continuous) ?_
    (isOpenMap_sigma.2 fun i => (hg i).isOpenMap)
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hdis hij) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  exact congrArg _ ((hg i).injective hxy)

/-- Every disc-like open subset of `J` is the image of a disk embedded in `J`. -/
theorem exists_image_eq {U : Set ℝ} (hU : IntervalOp.IsDiscLike J U) :
    ∃ X : EmbeddedDisk J, X.image = U := by
  obtain ⟨k, I, hI, hdis, rfl⟩ := hU
  have key (i) : ∃ h : Bool, Nonempty (piece h ≃ₜ I i) := by
    obtain ⟨-, h₁, h₂, -, h₃⟩ := hI i
    rcases nonempty_homeomorph_of_ordConnected h₂ h₁ h₃ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨false, ⟨(Homeomorph.Set.univ ℝ).trans e.symm⟩⟩
    · exact ⟨true, ⟨e.symm⟩⟩
  choose h e using key
  let e (i) : piece (h i) ≃ₜ I i := (e i).some
  let g (i) (x : piece (h i)) : J := ⟨e i x, (hI i).1 (e i x).2⟩
  have hr (i) : range (g i) = Subtype.val ⁻¹' I i := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e i y).2
    · intro hx
      exact ⟨(e i).symm ⟨x, hx⟩, Subtype.ext (by simp [g])⟩
  have hg (i) : IsOpenEmbedding (g i) := by
    have hc : Continuous (g i) := (continuous_subtype_val.comp (e i).continuous).subtype_mk _
    have he : IsEmbedding fun x => (e i x : ℝ) := .comp .subtypeVal (e i).isEmbedding
    refine ⟨.of_comp hc continuous_subtype_val he, ?_⟩
    obtain ⟨-, -, -, ⟨O, hO, hOI⟩, -⟩ := hI i
    rw [hr, hOI, preimage_inter, Subtype.coe_preimage_self, inter_univ]
    exact hO.preimage continuous_subtype_val
  refine ⟨⟨k, h, fun p => g p.1 p.2, isOpenEmbedding_sigma hg fun i j hij => ?_⟩, ?_⟩
  · simp only [hr]
    exact (hdis hij).preimage _
  · rw [EmbeddedDisk.image, range_sigma_eq_iUnion_range]
    simp only [hr, image_iUnion, Subtype.image_preimage_coe]
    exact iUnion_congr fun i => inter_eq_right.2 (hI i).1

/-- The functor that sends an embedded disk to its image. -/
def imageFunctor (J : Set ℝ) : EmbeddedDisk J ⥤ IntervalOp.Disc.{u} J where
  obj X := ULift.up ⟨X.image, isDiscLike_image X⟩
  map {X Y} f := ⟨⟨by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨f.1 x, rfl⟩, congrArg Subtype.val (congrFun f.2.2 x)⟩⟩⟩

/-- The operations of `FactorizationHomology.IntervalOp`: a finite disjoint union of disks embedded
in `J` has an embedding over `J` in another such disk exactly when there is an operation from the
images of its members to the image of that disk. -/
theorem exists_isOpenEmbedding_iff {k : ℕ} (X : Fin k → EmbeddedDisk J) (Y : EmbeddedDisk J) :
    (∃ f : (Σ i, (X i).carrier) → Y.carrier, IsOpenEmbedding f ∧
        ∀ p, Y.emb (f p) = (X p.1).emb p.2) ↔
      IntervalOp.Fam.IsAdmissible.{u} (.of fun i => ⟨(X i).image, isDiscLike_image (X i)⟩)
        (.single (isDiscLike_image Y)) fun _ => some 0 := by
  constructor
  · rintro ⟨f, hf, h⟩
    constructor
    · intro i i' _ _ _ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hy⟩
      have := (h ⟨i', y⟩).trans ((Subtype.ext hy).trans (h ⟨i, x⟩).symm)
      exact hne (congrArg Sigma.fst (hf.injective (Y.isOpenEmbedding.injective this))).symm
    · rintro i _ _ _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, ⟨f ⟨i, x⟩, rfl⟩, congrArg Subtype.val (h ⟨i, x⟩)⟩
  · rintro ⟨hdis, hsub⟩
    have key (p : Σ i, (X i).carrier) : ∃ y, Y.emb y = (X p.1).emb p.2 := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hsub p.1 0 rfl ⟨_, ⟨p.2, rfl⟩, rfl⟩
      exact ⟨y, Subtype.ext hy⟩
    choose f hf using key
    refine ⟨f, .of_comp f Y.isOpenEmbedding ?_, hf⟩
    rw [show Y.emb ∘ f = fun p => (X p.1).emb p.2 from funext hf]
    refine isOpenEmbedding_sigma (fun i => (X i).isOpenEmbedding) fun i j hij => ?_
    exact (hdis i j 0 rfl rfl hij).of_image

/-- A map to an embedded disk is determined by its composite with the embedding in `J`. So the
embedding in `Checks.IntervalDisks.exists_isOpenEmbedding_iff` is unique. -/
theorem eq_of_comp_eq {Z : Type*} {Y : EmbeddedDisk J} {f g : Z → Y.carrier}
    (h : ∀ p, Y.emb (f p) = Y.emb (g p)) : f = g :=
  funext fun p => Y.isOpenEmbedding.injective (h p)

/-- Taking the image is an equivalence from the category of disks embedded in `J` and embeddings
over `J` to the category of disc-like open subsets of `J` and inclusions. -/
theorem isEquivalence_imageFunctor : (imageFunctor.{u} J).IsEquivalence where
  faithful := ⟨fun {X Y f g} _ => Subtype.ext (eq_of_comp_eq (congrFun (f.2.2.trans g.2.2.symm)))⟩
  full := ⟨fun {X Y} a => by
    have key (x : X.carrier) : ∃ y, Y.emb y = X.emb x := by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := a.down.down ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨y, Subtype.ext hy⟩
    choose f hf using key
    have h : Y.emb ∘ f = X.emb := funext hf
    exact ⟨⟨f, .of_comp f Y.isOpenEmbedding (h ▸ X.isOpenEmbedding), h⟩, rfl⟩⟩
  essSurj := ⟨fun U => by
    obtain ⟨X, hX⟩ := exists_image_eq U.down.2
    exact ⟨X, ⟨eqToIso (ULift.ext _ _ (Subtype.ext hX))⟩⟩⟩

end Checks.IntervalDisks
