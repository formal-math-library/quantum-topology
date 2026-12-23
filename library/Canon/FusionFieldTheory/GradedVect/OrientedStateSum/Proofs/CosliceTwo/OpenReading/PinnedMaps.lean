/-
Maps over a base compared with their images pinned, and moves of images along paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedEdges
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Pinned maps

A map to a diagram over a base gives, when its image is pinned to a family of points, a map of
the pinned diagrams.  Two maps with one image agree over the base when these maps are homotopic;
this descends along levelwise weak equivalences.  When maps with prescribed image extend along
trivial cofibrations, images move along paths, by a retraction of the resolved diagram.

## Main definitions and results

* `FusionFieldTheory.SameOver`: agreement over a base with pins.
* `FusionFieldTheory.SameOver.of_precomp`: it descends along weak equivalences.
* `FusionFieldTheory.exists_imageTransport`: **images move along paths.**
* `FusionFieldTheory.sameOver_movedImage_comp`, `SameOver.movedImage`: moves respect maps and
  agreement.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {A A' B R R' H H' K : J ⥤ SSet.{0}}

/-- The start of the paths of a homotopy fibre product. -/
theorem hoPullbackPaths_start {F G : J ⥤ SSet.{0}} (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackPaths f g ≫ Canon.pathDiagram.eval H 0 = hoPullbackFunctor.fst f g ≫ f :=
  NatTrans.ext (funext fun _ ↦ (hoPullback.condition₀ _ _).symm)

/-- The end of the paths of a homotopy fibre product. -/
theorem hoPullbackPaths_end {F G : J ⥤ SSet.{0}} (f : F ⟶ H) (g : G ⟶ H) :
    hoPullbackPaths f g ≫ Canon.pathDiagram.eval H 1 = hoPullbackFunctor.snd f g ≫ g :=
  NatTrans.ext (funext fun _ ↦ (hoPullback.condition₁ _ _).symm)

/-- The second part of a map of homotopy fibre products. -/
theorem hoPullbackMap_snd {F G F' G' : J ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'}
    {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h h' ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ b :=
  NatTrans.ext (funext fun j ↦ hoPullback.map_snd (a.app j) (b.app j) (c.app j)
    (NatTrans.congr_app h j) (NatTrans.congr_app h' j))

/-- The paths of a map of homotopy fibre products. -/
theorem hoPullbackMap_paths {F G F' G' : J ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'}
    {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h h' ≫ hoPullbackPaths f' g' =
      hoPullbackPaths f g ≫ Functor.whiskerRight c (ihom Δ[1]) :=
  NatTrans.ext (funext fun j ↦ hoPullback.map_path (a.app j) (b.app j) (c.app j)
    (NatTrans.congr_app h j) (NatTrans.congr_app h' j))

/-- Maps over a base with any prescribed image extend along trivial cofibrations. -/
def IsImageExtensible (p : R ⟶ H) : Prop :=
  ∀ ⦃A B : J ⥤ SSet.{0}⦄ (i : A ⟶ B), Mono i → Canon.IsLevelwiseWeakEquivalence i →
    ∀ (u : A ⟶ R) (v : B ⟶ H), i ≫ v = u ≫ p → ∃ r : B ⟶ R, i ≫ r = u ∧ r ≫ p = v

/-- The second factor of a homotopy fibre product of fibrant diagrams can be prescribed. -/
theorem isImageExtensible_snd {Y G : J ⥤ SSet.{0}} {f : Y ⟶ H} {g : G ⟶ H}
    (hY : Canon.IsInjectivelyFibrant Y) (hH : Canon.IsInjectivelyFibrant H) :
    IsImageExtensible (hoPullbackFunctor.snd f g) := by
  intro A B i hm hi u v hv
  have := hm
  obtain ⟨a, ha⟩ := hY i hm hi (u ≫ hoPullbackFunctor.fst f g)
  obtain ⟨q, hq, he⟩ := exists_paths_extension hH i hi (u ≫ hoPullbackPaths f g) ![a ≫ f, v ≫ g]
    (fun e ↦ by
      fin_cases e
      · refine (Category.assoc _ _ _).trans
          ((congrArg (u ≫ ·) (hoPullbackPaths_start f g)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ha.symm).trans
          (Category.assoc _ _ _))
      · refine (Category.assoc _ _ _).trans
          ((congrArg (u ≫ ·) (hoPullbackPaths_end f g)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hv.symm).trans
          (Category.assoc _ _ _)))
  refine ⟨hoPullbackMk a v q (he 0) (he 1), hoPullback_ext ?_ ?_ ?_, hoPullbackMk_snd ..⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_fst ..)).trans ha)
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_snd ..)).trans hv)
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_path ..)).trans hq)

/-- The second part of a prescribable product can be prescribed alone. -/
theorem IsImageExtensible.comp_snd {W : J ⥤ SSet.{0}} {p : R ⟶ W ⊗ H}
    (hp : IsImageExtensible p) (hW : Canon.IsInjectivelyFibrant W) :
    IsImageExtensible (p ≫ snd W H) := by
  intro A B i hm hi u v hv
  obtain ⟨w, hw⟩ := hW i hm hi (u ≫ p ≫ fst W H)
  obtain ⟨r, hr, hr'⟩ := hp i hm hi u (lift w v) (CartesianMonoidalCategory.hom_ext _ _
    (by simp [hw]) (by simp [hv]))
  exact ⟨r, hr, by rw [← Category.assoc, hr', CartesianMonoidalCategory.lift_snd]⟩

section Over

variable (p : R ⟶ H) (k : K ⟶ H)

/-- A map over the base, with the images pinned. -/
def overPins {ι : A ⟶ H} (a : A ⟶ R) (h : a ≫ p = ι) :
    hoPullbackFunctor ι k ⟶ hoPullbackFunctor p k :=
  hoPullbackFunctor.map a (𝟙 K) (𝟙 H) ((Category.comp_id ι).trans h.symm)
    ((Category.comp_id k).trans (Category.id_comp k).symm)

/-- **Two maps agree over the base** when, with their images pinned, they are homotopic. -/
def SameOver (ι : A ⟶ H) (a a' : A ⟶ R) : Prop :=
  ∃ (h : a ≫ p = ι) (h' : a' ≫ p = ι), SameClass (overPins p k a h) (overPins p k a' h')

variable {p k}

/-- Equal maps agree. -/
theorem SameOver.of_eq {ι : A ⟶ H} {a a' : A ⟶ R} (h : a ≫ p = ι) (e : a = a') :
    SameOver p k ι a a' := by
  subst e
  exact ⟨h, h, rfl⟩

/-- Agreement is symmetric. -/
theorem SameOver.symm {ι : A ⟶ H} {a a' : A ⟶ R} (h : SameOver p k ι a a') :
    SameOver p k ι a' a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Agreement is transitive. -/
theorem SameOver.trans {ι : A ⟶ H} {a a' a'' : A ⟶ R} (h : SameOver p k ι a a')
    (h' : SameOver p k ι a' a'') : SameOver p k ι a a'' :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- The pins of a composite. -/
theorem overPins_precomp (g : A' ⟶ A) {ι : A ⟶ H} {ι' : A' ⟶ H} (hι : g ≫ ι = ι') (a : A ⟶ R)
    (h : a ≫ p = ι) :
    overPins p k (g ≫ a) (by rw [Category.assoc, h, hι]) =
      hoPullbackFunctor.map g (𝟙 K) (𝟙 H) ((Category.comp_id ι').trans hι.symm)
        ((Category.comp_id k).trans (Category.id_comp k).symm) ≫ overPins p k a h :=
  ((hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ rfl (Category.id_comp _) (Category.id_comp _))).symm

/-- Agreement passes to composites. -/
theorem SameOver.precomp (g : A' ⟶ A) {ι : A ⟶ H} {ι' : A' ⟶ H} (hι : g ≫ ι = ι')
    {a a' : A ⟶ R} (h : SameOver p k ι a a') : SameOver p k ι' (g ≫ a) (g ≫ a') := by
  obtain ⟨h₀, h₁, hs⟩ := h
  refine ⟨by rw [Category.assoc, h₀, hι], by rw [Category.assoc, h₁, hι], ?_⟩
  rw [overPins_precomp g hι a h₀, overPins_precomp g hι a' h₁]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left _ hs

/-- Maps which agree over the base lie in one class. -/
theorem SameOver.sameClass_pinned {ι : A ⟶ H} {a a' : A ⟶ R} (hs : SameOver p k ι a a')
    (h : a ≫ p = ι) (h' : a' ≫ p = ι) : SameClass (overPins p k a h) (overPins p k a' h') :=
  hs.2.2

/-- **Agreement descends along levelwise weak equivalences.** -/
theorem SameOver.of_precomp (hR : Canon.IsInjectivelyFibrant R) (hH : Canon.IsInjectivelyFibrant H)
    (hK : Canon.IsInjectivelyFibrant K) (hA : ∀ j, SSet.KanComplex (A.obj j))
    (hB : ∀ j, SSet.KanComplex (B.obj j)) (i : A ⟶ B) (hi : ∀ j, IsWeakEquivalence (i.app j))
    {ι : B ⟶ H} {a a' : B ⟶ R} (h : a ≫ p = ι) (h' : a' ≫ p = ι)
    (hs : SameOver p k (i ≫ ι) (i ≫ a) (i ≫ a')) : SameOver p k ι a a' := by
  refine ⟨h, h', sameClass_of_precomp (isInjectivelyFibrant_hoPullbackFunctor hR hK hH)
    (i := hoPullbackFunctor.map i (𝟙 K) (𝟙 H) (Category.comp_id (i ≫ ι))
      ((Category.comp_id k).trans (Category.id_comp k).symm))
    (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_⟩
  · have := hA j; have := hB j; have := hK.kanComplex_obj j; have := hH.kanComplex_obj j
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hi j) (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (NatTrans.congr_app (Category.comp_id (i ≫ ι)) j)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rw [← overPins_precomp i rfl a h, ← overPins_precomp i rfl a' h']
    exact hs.2.2

end Over

section Move

variable {p : R ⟶ H}

/-- Cells are equivalent to resolved cells, for a diagram of Kan complexes. -/
theorem isWeakEquivalence_resolve_app (hA : ∀ j, SSet.KanComplex (A.obj j))
    (hH : Canon.IsInjectivelyFibrant H) (ι : A ⟶ H) (j : J) :
    IsWeakEquivalence ((resolve ι).app j) := by
  have := hA j
  have := hH.kanComplex_obj j
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (ι.app j) (isWeakEquivalence_id _)) ?_
  refine (congrArg IsWeakEquivalence (NatTrans.congr_app (resolve_cell ι) j)).mpr ?_
  exact isWeakEquivalence_id _

/-- The resolved cells of Kan complexes are Kan complexes. -/
theorem kanComplex_resolved (hA : ∀ j, SSet.KanComplex (A.obj j))
    (hH : Canon.IsInjectivelyFibrant H) (ι : A ⟶ H) (j : J) :
    SSet.KanComplex ((resolved ι).obj j) := by
  have := hA j
  have := hH.kanComplex_obj j
  exact kanComplex_hoPullback (ι.app j) ((𝟙 H : H ⟶ H).app j)

/-- **Images move along paths.** -/
theorem exists_imageTransport (hR : Canon.IsInjectivelyFibrant R) (hH : Canon.IsInjectivelyFibrant H)
    (hp : IsImageExtensible p) :
    ∃ τ : resolved p ⟶ R, resolve p ≫ τ = 𝟙 R ∧ τ ≫ p = resolvedImage p :=
  have : Mono (resolve p) := mono_of_mono_fac (resolve_cell p)
  hp (resolve p) this (fun j ↦ (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_resolve p hR hH j)) (𝟙 R) _
    (by rw [resolve_image, Category.id_comp])

variable (τ : resolved p ⟶ R)

/-- A map with its image moved along paths from it. -/
def movedImage (a : A ⟶ R) (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) : A ⟶ R :=
  hoPullbackMk a (π ≫ Canon.pathDiagram.eval H 1) π h (Category.comp_id _).symm ≫ τ

/-- The image of a movedImage map. -/
theorem movedImage_image (hτ : τ ≫ p = resolvedImage p) (a : A ⟶ R) (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) :
    movedImage τ a π h ≫ p = π ≫ Canon.pathDiagram.eval H 1 := by
  rw [movedImage, Category.assoc, hτ, hoPullbackMk_snd]

/-- Along constant paths nothing moves. -/
theorem movedImage_constPaths (hτ : resolve p ≫ τ = 𝟙 R) (a : A ⟶ R) (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) (hπ : π = (a ≫ p) ≫ constPaths H) :
    movedImage τ a π h = a := by
  refine Eq.trans ?_ ((congrArg (a ≫ ·) hτ).trans (Category.comp_id a))
  rw [movedImage, ← Category.assoc a]
  refine congrArg (· ≫ τ) (hoPullback_ext ?_ ?_ ?_)
  · rw [hoPullbackMk_fst, Category.assoc, resolve_cell, Category.comp_id]
  · rw [hoPullbackMk_snd, Category.assoc, resolve_image, hπ, Category.assoc, constPaths_eval,
      Category.comp_id]
  · rw [hoPullbackMk_path, hπ, Category.assoc, Category.assoc a (resolve p), resolve,
      hoPullbackMk_path]

/-- Moves commute with composites on the left. -/
theorem comp_movedImage (g : A' ⟶ A) (a : A ⟶ R) (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) :
    g ≫ movedImage τ a π h =
      movedImage τ (g ≫ a) (g ≫ π) (by rw [Category.assoc, h, Category.assoc]) := by
  rw [movedImage, movedImage, ← Category.assoc]
  refine congrArg (· ≫ τ) (hoPullback_ext ?_ ?_ ?_)
  · rw [Category.assoc, hoPullbackMk_fst, hoPullbackMk_fst]
  · rw [Category.assoc, hoPullbackMk_snd, hoPullbackMk_snd, Category.assoc]
  · rw [Category.assoc, hoPullbackMk_path, hoPullbackMk_path]

variable {p' : R' ⟶ H'} {k : K ⟶ H'}

/-- **Moves commute with maps of the targets**, up to agreement over the base. -/
theorem sameOver_movedImage_comp (hR : ∀ j, SSet.KanComplex (R.obj j))
    (hR' : Canon.IsInjectivelyFibrant R') (hH : Canon.IsInjectivelyFibrant H)
    (hH' : Canon.IsInjectivelyFibrant H') (hK : Canon.IsInjectivelyFibrant K)
    (hτ : resolve p ≫ τ = 𝟙 R) (hτ' : τ ≫ p = resolvedImage p) (r : R ⟶ R') (φ : H ⟶ H')
    (hr : p ≫ φ = r ≫ p') (τ₁ : resolved p' ⟶ R') (hτ₁ : resolve p' ≫ τ₁ = 𝟙 R')
    (hτ₁' : τ₁ ≫ p' = resolvedImage p') (a : A ⟶ R) (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p)
    (h' : (π ≫ Functor.whiskerRight φ (ihom Δ[1])) ≫ Canon.pathDiagram.eval H' 0 =
      (a ≫ r) ≫ p') :
    SameOver p' k (π ≫ Canon.pathDiagram.eval H 1 ≫ φ) (movedImage τ a π h ≫ r)
      (movedImage τ₁ (a ≫ r) (π ≫ Functor.whiskerRight φ (ihom Δ[1])) h') := by
  have key : SameOver p' k (resolvedImage p ≫ φ) (τ ≫ r) (resolvedMap r φ hr ≫ τ₁) := by
    refine SameOver.of_precomp hR' hH' hK hR (kanComplex_resolved hR hH p) (resolve p)
      (isWeakEquivalence_resolve_app hR hH p) ?_ ?_ (SameOver.of_eq ?_ ?_)
    · rw [Category.assoc, ← hr, ← Category.assoc, hτ']
    · rw [Category.assoc, hτ₁', resolvedMap_image]
    · rw [Category.assoc, Category.assoc, ← hr, ← Category.assoc τ, hτ']
    · rw [← Category.assoc, hτ, Category.id_comp, ← Category.assoc, resolve_resolvedMap,
        Category.assoc, hτ₁, Category.comp_id]
  have hmk : hoPullbackMk (g := 𝟙 H) a (π ≫ Canon.pathDiagram.eval H 1) π h
      (Category.comp_id _).symm ≫ resolvedMap r φ hr =
      hoPullbackMk (g := 𝟙 H') (a ≫ r) ((π ≫ Functor.whiskerRight φ (ihom Δ[1])) ≫
        Canon.pathDiagram.eval H' 1) _ h' (Category.comp_id _).symm := by
    refine hoPullback_ext ?_ ?_ ?_
    · rw [Category.assoc, resolvedMap, hoPullbackFunctor.map_fst, hoPullbackMk_fst,
        ← Category.assoc, hoPullbackMk_fst]
    · rw [Category.assoc, resolvedMap_image, hoPullbackMk_snd, ← Category.assoc, hoPullbackMk_snd,
        Category.assoc, Category.assoc, CosliceTwo.whiskerRight_eval]
    · rw [Category.assoc, resolvedMap_paths, hoPullbackMk_path, ← Category.assoc,
        hoPullbackMk_path]
  have h2 := key.precomp (hoPullbackMk (g := 𝟙 H) a (π ≫ Canon.pathDiagram.eval H 1) π h
      (Category.comp_id _).symm)
    (ι' := π ≫ Canon.pathDiagram.eval H 1 ≫ φ)
    (by rw [← Category.assoc, hoPullbackMk_snd, Category.assoc])
  rw [← Category.assoc (hoPullbackMk a _ π h _) (resolvedMap r φ hr), hmk] at h2
  simp only [Category.assoc, FusionFieldTheory.movedImage] at h2 ⊢
  exact h2

/-- **Moved maps agree** when the maps agree over the base. -/
theorem SameOver.movedImage {k : K ⟶ H} (hA : ∀ j, SSet.KanComplex (A.obj j))
    (hR : Canon.IsInjectivelyFibrant R) (hH : Canon.IsInjectivelyFibrant H)
    (hK : Canon.IsInjectivelyFibrant K) (hτ : resolve p ≫ τ = 𝟙 R)
    (hτ' : τ ≫ p = resolvedImage p) {ι : A ⟶ H} {a a' : A ⟶ R}
    (hs : SameOver p k ι a a') (π : A ⟶ Canon.pathDiagram H)
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) (h' : π ≫ Canon.pathDiagram.eval H 0 = a' ≫ p) :
    SameOver p k (π ≫ Canon.pathDiagram.eval H 1) (FusionFieldTheory.movedImage τ a π h)
      (FusionFieldTheory.movedImage τ a' π h') := by
  let u : ∀ (b : A ⟶ R) (hb : b ≫ p = ι), resolved ι ⟶ resolved p := fun b hb ↦
    resolvedMap b (𝟙 H) ((Category.comp_id ι).trans hb.symm)
  have e : ∀ (b : A ⟶ R) (hb : b ≫ p = ι),
      resolve ι ≫ u b hb ≫ τ = b := fun b hb ↦ by
    rw [← Category.assoc, resolve_resolvedMap, Category.assoc, hτ, Category.comp_id]
  have key : SameOver p k (resolvedImage ι) (u a hs.1 ≫ τ) (u a' hs.2.1 ≫ τ) := by
    refine SameOver.of_precomp hR hH hK hA (kanComplex_resolved hA hH ι) (resolve ι)
      (isWeakEquivalence_resolve_app hA hH ι) ?_ ?_ ?_
    · rw [Category.assoc, hτ', resolvedMap_image, Category.comp_id]
    · rw [Category.assoc, hτ', resolvedMap_image, Category.comp_id]
    · rw [resolve_image, e a hs.1, e a' hs.2.1]
      exact hs
  let g : A ⟶ resolved ι := hoPullbackMk (𝟙 A) (π ≫ Canon.pathDiagram.eval H 1) π
    (by rw [h, hs.1, Category.id_comp]) (Category.comp_id _).symm
  have hg : ∀ (b : A ⟶ R) (hb : b ≫ p = ι) (hπ : π ≫ Canon.pathDiagram.eval H 0 = b ≫ p),
      g ≫ u b hb ≫ τ = FusionFieldTheory.movedImage τ b π hπ := fun b hb hπ ↦ by
    rw [FusionFieldTheory.movedImage, ← Category.assoc]
    refine congrArg (· ≫ τ) (hoPullback_ext ?_ ?_ ?_) <;> dsimp only [u, g]
    · rw [Category.assoc, resolvedMap, hoPullbackFunctor.map_fst, ← Category.assoc,
        hoPullbackMk_fst, Category.id_comp, hoPullbackMk_fst]
    · rw [Category.assoc, resolvedMap_image, ← Category.assoc, hoPullbackMk_snd, hoPullbackMk_snd]
      exact Category.comp_id _
    · rw [Category.assoc, resolvedMap_paths, ← Category.assoc, hoPullbackMk_path,
        hoPullbackMk_path]
      exact (congrArg (π ≫ ·) (Functor.whiskerRight_id' (ihom Δ[1]))).trans
        (Category.comp_id π)
  have h2 := key.precomp g (ι' := π ≫ Canon.pathDiagram.eval H 1) (hoPullbackMk_snd ..)
  rw [hg a hs.1 h, hg a' hs.2.1 h'] at h2
  exact h2

end Move

section Pins

variable {W X : J ⥤ SSet.{0}} (u : W ⟶ X)

/-- The points with a path to the units. -/
abbrev unitPins : J ⥤ SSet.{0} :=
  hoPullbackFunctor (𝟙 X) u

/-- The point of such a pin. -/
abbrev unitPinPoint : unitPins u ⟶ X :=
  hoPullbackFunctor.fst (𝟙 X) u

/-- The units with constant paths. -/
def unitPinsLift : W ⟶ unitPins u :=
  hoPullbackMk u (𝟙 W) (u ≫ constPaths X)
    (by rw [Category.assoc, constPaths_eval])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp])

/-- The point of a unit. -/
theorem unitPinsLift_point : unitPinsLift u ≫ unitPinPoint u = u :=
  hoPullbackMk_fst ..

/-- The pins are equivalent to the units. -/
theorem isWeakEquivalence_unitPins_snd (j : J) :
    IsWeakEquivalence ((hoPullbackFunctor.snd (𝟙 X) u).app j) :=
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

end Pins

end FusionFieldTheory
