import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Rigid
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange

/-!
# Trivialised torsors glue along open covers

Classes on the pieces of a finite open cover trivialised on the inverse images of a flatly dense
open come from a class on the whole when they agree on the overlaps.

## Main results

* `BeilinsonDrinfeldGrassmannian.exists_pullbackOpen_openPair`: gluing along two pieces.
* `BeilinsonDrinfeldGrassmannian.exists_pullbackOpen_openFamily`: gluing along finitely many.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

/-- Inverse images of an open along equal composites. -/
theorem preimage_le_of_comp_eq {Y V V' D : Over B} {f : D ⟶ V} {g : V ⟶ Y} {f' : D ⟶ V'}
    {g' : V' ⟶ Y} (w : f ≫ g = f' ≫ g') (U : Y.left.Opens) :
    f.left ⁻¹ᵁ (g.left ⁻¹ᵁ U) ≤ f'.left ⁻¹ᵁ (g'.left ⁻¹ᵁ U) := fun z hz => by
  show g'.left (f'.left z) ∈ U
  rw [show g'.left (f'.left z) = g.left (f.left z) from
    (congrArg (fun t => t.left z) w).symm]
  exact hz

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom] {W : Over B} {U : W.left.Opens}

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **Classes on the two pieces of an open pair which agree on the overlap glue.** -/
theorem exists_pullbackOpen_openPair {V₁ V₂ D : Over B} {i₁ : V₁ ⟶ W} {i₂ : V₂ ⟶ W}
    {k₁ : D ⟶ V₁} {k₂ : D ⟶ V₂} (hD : IsPullback k₁ k₂ i₁ i₂) (hi : IsOpenPair i₁ i₂)
    (c₁ : TrivialisedTorsor.Class G (openInclusion (i₁.left ⁻¹ᵁ U)))
    (c₂ : TrivialisedTorsor.Class G (openInclusion (i₂.left ⁻¹ᵁ U)))
    (h : c₁.pullbackOpen k₁ (le_rfl : k₁.left ⁻¹ᵁ (i₁.left ⁻¹ᵁ U) ≤ k₁.left ⁻¹ᵁ (i₁.left ⁻¹ᵁ U)) =
      c₂.pullbackOpen k₂ (preimage_le_of_comp_eq hD.w U)) :
    ∃ c : TrivialisedTorsor.Class G (openInclusion U),
      c.pullbackOpen i₁ (le_rfl : i₁.left ⁻¹ᵁ U ≤ i₁.left ⁻¹ᵁ U) = c₁ ∧
      c.pullbackOpen i₂ (le_rfl : i₂.left ⁻¹ᵁ U ≤ i₂.left ⁻¹ᵁ U) = c₂ := by
  obtain ⟨a₁, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c₁
  obtain ⟨a₂, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c₂
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h
  have ha := isBaseChange_pullbackFst a₁.torsor k₁
  have hb := (isBaseChange_hom e.hom).comp (isBaseChange_pullbackFst a₂.torsor k₂)
  rw [Category.id_comp] at hb
  obtain ⟨P, q₁, q₂, h₁, h₂, w⟩ := IsBaseChange.exists_glue ha hb hD hi
  have sq₁ := (isPullback_openRestriction i₁ U).flip
  have sq₂ := (isPullback_openRestriction i₂ U).flip
  have hp : IsOpenPair (openRestriction i₁ (le_rfl : i₁.left ⁻¹ᵁ U ≤ i₁.left ⁻¹ᵁ U))
      (openRestriction i₂ (le_rfl : i₂.left ⁻¹ᵁ U ≤ i₂.left ⁻¹ᵁ U)) := hi.of_isPullback sq₁ sq₂
  have hI : IsPullback (openRestriction k₁
        (le_rfl : k₁.left ⁻¹ᵁ (i₁.left ⁻¹ᵁ U) ≤ k₁.left ⁻¹ᵁ (i₁.left ⁻¹ᵁ U)))
      (openRestriction k₂ (preimage_le_of_comp_eq hD.w U))
      (openRestriction i₁ (le_rfl : i₁.left ⁻¹ᵁ U ≤ i₁.left ⁻¹ᵁ U))
      (openRestriction i₂ (le_rfl : i₂.left ⁻¹ᵁ U ≤ i₂.left ⁻¹ᵁ U)) := by
    refine IsPullback.of_bot ?_ (hom_ext_openInclusion ?_) sq₂
    · rw [openRestriction_comp_inclusion, openRestriction_comp_inclusion]
      exact ((isPullback_openRestriction k₁ (i₁.left ⁻¹ᵁ U)).flip).paste_vert hD
    · simp [hD.w]
  obtain ⟨t, ht₁, ht₂⟩ := hp.exists_desc hI (a₁.triv ≫ q₁) (a₂.triv ≫ q₂) (by
    rw [← Category.assoc, ← a₁.pullback_triv_fst k₁ (openRestriction k₁ le_rfl)
      (openRestriction_comp_inclusion k₁ le_rfl), Category.assoc, w, ← Category.assoc,
      ← Category.assoc _ e.hom.hom, he, a₂.pullback_triv_fst, Category.assoc])
  refine ⟨TrivialisedTorsor.toClass ⟨P, t, hp.hom_ext ?_ ?_⟩,
    (TrivialisedTorsor.toClass_eq_pullback (openRestriction_comp_inclusion i₁ le_rfl) q₁
      h₁.isPullback h₁.act ht₁.symm).symm,
    (TrivialisedTorsor.toClass_eq_pullback (openRestriction_comp_inclusion i₂ le_rfl) q₂
      h₂.isPullback h₂.act ht₂.symm).symm⟩
  · rw [← Category.assoc, ht₁, Category.assoc, h₁.isPullback.w, a₁.triv_proj_assoc]
    exact (openRestriction_comp_inclusion i₁ le_rfl).symm
  · rw [← Category.assoc, ht₂, Category.assoc, h₂.isPullback.w, a₂.triv_proj_assoc]
    exact (openRestriction_comp_inclusion i₂ le_rfl).symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Successive inverse images are the inverse image along the composite. -/
theorem pullbackOpen_comp {Y Y' Y'' : Over B} {U : Y.left.Opens} {U' : Y'.left.Opens}
    {U'' : Y''.left.Opens} (c : TrivialisedTorsor.Class G (openInclusion U)) {f : Y' ⟶ Y}
    {g : Y'' ⟶ Y'} {r : Y'' ⟶ Y} (w : g ≫ f = r) (hf : U' ≤ f.left ⁻¹ᵁ U)
    (hg : U'' ≤ g.left ⁻¹ᵁ U') (hr : U'' ≤ r.left ⁻¹ᵁ U) :
    (c.pullbackOpen f hf).pullbackOpen g hg = c.pullbackOpen r hr :=
  (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen c _ _ _ _).trans
    (TrivialisedTorsor.Class.pullbackOpen_congr c w _)

variable [IsAffine G.left]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Classes agree on an overlap when they agree on its parts over the members of a family. -/
theorem eq_on_overlap {Y W₀ W₁ E : Over B} {U : Y.left.Opens} (hU : IsFlatlyDense U)
    {w₀ : W₀ ⟶ Y} {w₁ : W₁ ⟶ Y} [Flat w₀.left] {k₀ : E ⟶ W₀} {k₁ : E ⟶ W₁}
    (hk : k₀ ≫ w₀ = k₁ ≫ w₁) [Flat k₀.left] {M : Type v} {V : M → Over B} {u : ∀ m, V m ⟶ W₀}
    (hu : IsOpenFamily u) {d₀ : TrivialisedTorsor.Class G (openInclusion (w₀.left ⁻¹ᵁ U))}
    {c₁ : TrivialisedTorsor.Class G (openInclusion (w₁.left ⁻¹ᵁ U))}
    (hloc : ∀ (m : M) {T : Over B} (a : T ⟶ V m) (b : T ⟶ W₁) (e : (a ≫ u m) ≫ w₀ = b ≫ w₁),
      d₀.pullbackOpen (a ≫ u m)
          (le_rfl : (a ≫ u m).left ⁻¹ᵁ (w₀.left ⁻¹ᵁ U) ≤ (a ≫ u m).left ⁻¹ᵁ (w₀.left ⁻¹ᵁ U)) =
        c₁.pullbackOpen b (preimage_le_of_comp_eq e U))
    {U' : E.left.Opens} (hU' : U' = k₀.left ⁻¹ᵁ (w₀.left ⁻¹ᵁ U))
    (h₁ : U' ≤ k₁.left ⁻¹ᵁ (w₁.left ⁻¹ᵁ U)) :
    d₀.pullbackOpen k₀ hU'.le = c₁.pullbackOpen k₁ h₁ := by
  subst hU'
  refine eq_of_pullbackOpen_openFamily ((hU.preimage w₀.left).preimage k₀.left)
    (hu.of_isPullback fun m => IsPullback.of_hasPullback k₀ (u m)) fun m => ?_
  have e : (pullback.snd k₀ (u m) ≫ u m) ≫ w₀ = (pullback.fst k₀ (u m) ≫ k₁) ≫ w₁ := by
    rw [← pullback.condition, Category.assoc, hk, Category.assoc]
  have hle : (pullback.fst k₀ (u m)).left ⁻¹ᵁ (k₀.left ⁻¹ᵁ (w₀.left ⁻¹ᵁ U)) ≤
      (pullback.snd k₀ (u m) ≫ u m).left ⁻¹ᵁ (w₀.left ⁻¹ᵁ U) := by
    rw [← pullback.condition]
    exact le_rfl
  have key := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a (𝟙 _) hle)
    (hloc m _ _ e)
  exact (pullbackOpen_comp d₀ pullback.condition _ _ hle).trans
    (((pullbackOpen_comp d₀ (Category.id_comp _) _ _ _).symm.trans key).trans
      ((pullbackOpen_comp c₁ (Category.id_comp _) _ _
          ((pullback.fst k₀ (u m)).left.preimage_mono h₁)).trans
        (pullbackOpen_comp c₁ rfl _ _ _).symm))

/-- **Classes on a finite open cover which agree on the overlaps glue.** -/
theorem exists_pullbackOpen_openFamily {Y : Over B} {U : Y.left.Opens} (hU : IsFlatlyDense U)
    {L : Type v} [Finite L] {V : L → Over B} {j : ∀ l, V l ⟶ Y} (h : IsOpenFamily j)
    {D : L → L → Over B} {p : ∀ l m, D l m ⟶ V l} {q : ∀ l m, D l m ⟶ V m}
    (hD : ∀ l m, IsPullback (p l m) (q l m) (j l) (j m))
    (c : ∀ l, TrivialisedTorsor.Class G (openInclusion ((j l).left ⁻¹ᵁ U)))
    (hc : ∀ l m, (c l).pullbackOpen (p l m)
        (le_rfl : (p l m).left ⁻¹ᵁ ((j l).left ⁻¹ᵁ U) ≤ (p l m).left ⁻¹ᵁ ((j l).left ⁻¹ᵁ U)) =
      (c m).pullbackOpen (q l m) (preimage_le_of_comp_eq (hD l m).w U)) :
    ∃ d : TrivialisedTorsor.Class G (openInclusion U), ∀ l,
      d.pullbackOpen (j l) (le_rfl : (j l).left ⁻¹ᵁ U ≤ (j l).left ⁻¹ᵁ U) = c l := by
  classical
  have := h.isOpenImmersion
  let O : Finset L → Y.left.Opens := fun s => s.sup fun l => (j l).left.opensRange
  have hmem : ∀ s y, y ∈ O s ↔ ∃ l ∈ s, y ∈ Set.range (j l).left := fun s y => by
    induction s using Finset.induction with
    | empty => simp [O]
    | @insert l s _ ih => simp [O, Finset.sup_insert, Scheme.Hom.coe_opensRange,
        ← SetLike.mem_coe, Set.mem_range]
  have hex : ∀ s : Finset L, ∀ {W : Over B} (w : W ⟶ Y) [IsOpenImmersion w.left]
      (_ : ∀ y, y ∈ Set.range w.left ↔ y ∈ O s),
      ∃ d : TrivialisedTorsor.Class G (openInclusion (w.left ⁻¹ᵁ U)), ∀ l ∈ s,
        ∀ (v : V l ⟶ W) (e : v ≫ w = j l), d.pullbackOpen v
          (U' := (j l).left ⁻¹ᵁ U) (by rw [← e]; exact le_rfl) = c l := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun w _ _ => ⟨TrivialisedTorsor.Class.unit G _, by simp⟩
    | @insert l s _ ih =>
      intro W w _ hw
      have hl : Set.range (j l).left ⊆ Set.range w.left := fun y hy =>
        (hw y).2 ((hmem _ y).2 ⟨l, Finset.mem_insert_self l s, hy⟩)
      have hs : Set.range (O s).ι ⊆ Set.range w.left := fun y hy => by
        rw [Scheme.Opens.range_ι] at hy
        obtain ⟨m, hm, hy'⟩ := (hmem _ y).1 hy
        exact (hw y).2 ((hmem _ y).2 ⟨m, Finset.mem_insert_of_mem hm, hy'⟩)
      let v₁ : Over.mk ((O s).ι ≫ Y.hom) ⟶ W :=
        Over.homMk (IsOpenImmersion.lift w.left (O s).ι hs)
          (by
            rw [← Over.w w, IsOpenImmersion.lift_fac_assoc]
            rfl)
      let v₂ : V l ⟶ W := Over.homMk (IsOpenImmersion.lift w.left (j l).left hl)
        (by rw [← Over.w w, IsOpenImmersion.lift_fac_assoc, Over.w])
      have e₁ : v₁ ≫ w = openInclusion (O s) :=
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hs)
      have e₂ : v₂ ≫ w = j l := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hl)
      have : IsOpenImmersion v₁.left := by
        have : IsOpenImmersion (v₁.left ≫ w.left) := by
          rw [← Over.comp_left, e₁]
          exact inferInstanceAs (IsOpenImmersion (O s).ι)
        exact IsOpenImmersion.of_comp _ w.left
      have : IsOpenImmersion v₂.left := by
        have : IsOpenImmersion (v₂.left ≫ w.left) := by
          rw [← Over.comp_left, e₂]
          exact h.isOpenImmersion l
        exact IsOpenImmersion.of_comp _ w.left
      have : IsOpenImmersion (openInclusion (O s)).left :=
        inferInstanceAs (IsOpenImmersion (O s).ι)
      obtain ⟨d₀, hd₀⟩ := ih (openInclusion (O s)) fun y => by
        show y ∈ Set.range (O s).ι ↔ _
        rw [Scheme.Opens.range_ι]
        rfl
      have hP := IsPullback.of_hasPullback v₁ v₂
      have hi : IsOpenPair v₁ v₂ := by
        refine ⟨inferInstance, inferInstance, fun x => ?_⟩
        obtain ⟨m, hm, y, hy⟩ := (hmem _ _).1 ((hw (w.left x)).1 ⟨x, rfl⟩)
        obtain rfl | hm := Finset.mem_insert.1 hm
        · exact Or.inr ⟨y, w.left.isOpenEmbedding.injective
            ((congrArg (fun t => t.left y) e₂).trans hy)⟩
        · exact Or.inl ⟨⟨w.left x, (hmem _ _).2 ⟨m, hm, y, hy⟩⟩, w.left.isOpenEmbedding.injective
            (congrArg (fun t => t.left ⟨w.left x, (hmem _ _).2 ⟨m, hm, y, hy⟩⟩) e₁)⟩
      have eU₁ : v₁.left ⁻¹ᵁ (w.left ⁻¹ᵁ U) ≤ (openInclusion (O s)).left ⁻¹ᵁ U := by
        rw [← e₁]; exact le_rfl
      have eU₂ : v₂.left ⁻¹ᵁ (w.left ⁻¹ᵁ U) ≤ (j l).left ⁻¹ᵁ U := by
        rw [← e₂]; exact le_rfl
      obtain ⟨d, hd₁, hd₂⟩ := exists_pullbackOpen_openPair (U := w.left ⁻¹ᵁ U) hP hi
        (d₀.pullbackOpen (𝟙 _) eU₁) ((c l).pullbackOpen (𝟙 _) eU₂) (by
        let V' : {m // m ∈ s} → Over B := fun m => V m.1
        have hm : ∀ m : {m // m ∈ s}, Set.range (j m.1).left ⊆ Set.range (O s).ι := fun m y hy => by
          rw [Scheme.Opens.range_ι]
          exact (hmem _ _).2 ⟨m, m.2, hy⟩
        let u : ∀ m, V' m ⟶ Over.mk ((O s).ι ≫ Y.hom) := fun m => Over.homMk
          (IsOpenImmersion.lift (O s).ι (j m.1).left (hm m)) (by
            show IsOpenImmersion.lift _ _ _ ≫ (O s).ι ≫ Y.hom = _
            rw [IsOpenImmersion.lift_fac_assoc]
            exact Over.w (j m.1))
        have hu : ∀ m, u m ≫ openInclusion (O s) = j m.1 := fun m =>
          Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ (hm m))
        have hfam : IsOpenFamily u := by
          refine ⟨fun m => ?_, fun y => ?_⟩
          · have : IsOpenImmersion ((u m).left ≫ (O s).ι) := by
              rw [show (u m).left ≫ (O s).ι = (j m.1).left from congrArg CommaMorphism.left (hu m)]
              exact h.isOpenImmersion m.1
            exact IsOpenImmersion.of_comp _ (O s).ι
          · obtain ⟨m, hms, z, hz⟩ := (hmem _ _).1 y.2
            exact ⟨⟨m, hms⟩, z, Subtype.ext
              ((congrArg (fun t => t.left z) (hu ⟨m, hms⟩)).trans hz)⟩
        have : Flat (pullback.fst v₁ v₂).left := by
          have : IsOpenImmersion (pullback.fst v₁ v₂).left :=
            MorphismProperty.of_isPullback (hP.map (Over.forget B)).flip
              (inferInstanceAs (IsOpenImmersion v₂.left))
          infer_instance
        refine (pullbackOpen_comp d₀ (Category.comp_id _) _ _ ?_).trans
          ((eq_on_overlap hU (w₀ := openInclusion (O s)) (w₁ := j l)
            (k₀ := pullback.fst v₁ v₂) (k₁ := pullback.snd v₁ v₂) ?_ hfam (d₀ := d₀) (c₁ := c l)
            (fun m T a b e => ?_) ?_ ?_).trans
            (pullbackOpen_comp (c l) (Category.comp_id _) _ _ _).symm)
        · exact (pullback.fst v₁ v₂).left.preimage_mono eU₁
        · rw [← e₁, ← e₂, pullback.condition_assoc]
        · have ht : a ≫ j m.1 = b ≫ j l := by rw [← hu m, ← Category.assoc, e]
          obtain ⟨t, ht₁, ht₂⟩ : ∃ t, t ≫ p m.1 l = a ∧ t ≫ q m.1 l = b :=
            ⟨_, (hD m.1 l).lift_fst _ _ ht, (hD m.1 l).lift_snd _ _ ht⟩
          have hle : (a ≫ u m).left ⁻¹ᵁ ((openInclusion (O s)).left ⁻¹ᵁ U) ≤
              t.left ⁻¹ᵁ ((p m.1 l).left ⁻¹ᵁ ((j m.1).left ⁻¹ᵁ U)) :=
            preimage_le_of_comp_eq (g := openInclusion (O s)) (g' := p m.1 l ≫ j m.1)
              (by rw [reassoc_of% ht₁, Category.assoc, hu m]) U
          have key := congrArg
            (fun e => TrivialisedTorsor.Class.pullbackOpen e t hle) (hc m.1 l)
          refine Eq.trans ?_ (key.trans (pullbackOpen_comp (c l) ht₂ _ _ _))
          refine Eq.trans ?_ (pullbackOpen_comp (c m.1) ht₁ _ _ (preimage_le_of_comp_eq
            (g := openInclusion (O s)) (g' := j m.1) (by rw [Category.assoc, hu m]) U)).symm
          rw [← hd₀ m.1 m.2 (u m) (hu m)]
          exact (pullbackOpen_comp d₀ rfl _ _ _).symm
        · rw [← e₁]
          rfl
        · exact preimage_le_of_comp_eq (g := v₁ ≫ w) (g' := j l)
            (by rw [← e₂, pullback.condition_assoc]) U)
      refine ⟨d, fun m hm v e => ?_⟩
      obtain rfl | hms := Finset.mem_insert.1 hm
      · obtain rfl : v = v₂ :=
          Over.OverMorphism.ext ((cancel_mono w.left).1 (congrArg CommaMorphism.left (e.trans e₂.symm)))
        have key := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a (𝟙 _)
          (U' := (j m).left ⁻¹ᵁ U) (by rw [← e₂]; exact le_rfl)) hd₂
        exact ((pullbackOpen_comp d (Category.id_comp _) _ _ _).symm.trans key).trans
          ((pullbackOpen_comp (c m) (Category.id_comp _) _ _ le_rfl).trans
            (TrivialisedTorsor.Class.pullbackOpen_id _ _))
      · have hm' : Set.range (j m).left ⊆ Set.range (O s).ι := fun y hy => by
          rw [Scheme.Opens.range_ι]
          exact (hmem _ _).2 ⟨m, hms, hy⟩
        let u : V m ⟶ Over.mk ((O s).ι ≫ Y.hom) := Over.homMk
          (IsOpenImmersion.lift (O s).ι (j m).left hm') (by
            show IsOpenImmersion.lift _ _ _ ≫ (O s).ι ≫ Y.hom = _
            rw [IsOpenImmersion.lift_fac_assoc]
            exact Over.w (j m))
        have hu : u ≫ openInclusion (O s) = j m :=
          Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hm')
        have ev : u ≫ v₁ = v := Over.OverMorphism.ext ((cancel_mono w.left).1
          (congrArg CommaMorphism.left ((Category.assoc u v₁ w).trans
            ((congrArg (u ≫ ·) e₁).trans (hu.trans e.symm)))))
        have key := congrArg (fun a => TrivialisedTorsor.Class.pullbackOpen a u
          (U' := (j m).left ⁻¹ᵁ U) (by rw [← e, ← ev]; exact le_rfl)) hd₁
        exact ((pullbackOpen_comp d ev _ _ _).symm.trans key).trans
          ((pullbackOpen_comp d₀ (Category.comp_id u) _ _ _).trans (hd₀ m hms u hu))
  cases nonempty_fintype L
  have : IsOpenImmersion (𝟙 Y : Y ⟶ Y).left := inferInstanceAs (IsOpenImmersion (𝟙 Y.left))
  obtain ⟨d, hd⟩ := hex Finset.univ (𝟙 Y) fun y => by
    refine iff_of_true ⟨y, rfl⟩ ((hmem _ y).2 ?_)
    obtain ⟨l, z, hz⟩ := h.covers y
    exact ⟨l, Finset.mem_univ l, z, hz⟩
  exact ⟨d, fun l => hd l (Finset.mem_univ l) (j l) (Category.comp_id _)⟩

end BeilinsonDrinfeldGrassmannian
