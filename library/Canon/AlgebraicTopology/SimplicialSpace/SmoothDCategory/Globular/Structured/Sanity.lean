import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular.Structured
import Canon.Models.RepresentableRetract

noncomputable section

namespace CategoryTheory.StructuredGlobularChecks

open Limits MonoidalCategory Opposite Simplicial Topology StructuredMultisimplicialPresheaf
open scoped Manifold ContDiff

variable (S : StructuredManifoldSite)

/-- The single identity `{𝟙 V}` is a good open cover of every `V ∈ StCart`: the identity is an
open embedding of `StMan`, its image is all of `ℜ(V)`, and `ℜ(V)` is diffeomorphic to some
`ℝ^n` because `V` lies in `StCart`. -/
theorem singleton_id_mem_goodOpenCover (V : S.StCart) :
    Presieve.singleton (𝟙 V) ∈ (StructuredManifoldSite.goodOpenCover S).coverings V := by
  have key : ∀ (W : S.StCart) (g : W ⟶ V), Presieve.singleton (𝟙 V) g →
      Set.range (S.reduction.map g.hom) = Set.univ := by
    rintro _ _ ⟨⟩
    rw [show (𝟙 V : V ⟶ V).hom = 𝟙 V.obj from rfl, Functor.map_id]
    exact Set.range_eq_univ.2 fun x => ⟨x, rfl⟩
  obtain ⟨n, ⟨e⟩⟩ := V.property
  refine ⟨?_, fun x => ⟨V, 𝟙 V, Presieve.singleton_self _, ?_⟩, fun k U f hf => Or.inr ?_⟩
  · rintro _ _ ⟨⟩
    rw [show (𝟙 V : V ⟶ V).hom = 𝟙 V.obj from rfl]
    refine ⟨inferInstance, ?_⟩
    rw [Functor.map_id]
    exact ⟨IsOpenEmbedding.id, (Diffeomorph.refl (𝓡 (S.reduction.obj V.obj).dim)
      (S.reduction.obj V.obj) ∞).isLocalDiffeomorph⟩
  · rw [key V (𝟙 V) (Presieve.singleton_self _)]
    exact Set.mem_univ x
  · refine ⟨n, e.symm, e.symm.toHomeomorph.isOpenEmbedding, e.symm.isLocalDiffeomorph, ?_⟩
    simp only [fun i => key _ _ (hf i), Set.iInter_univ]
    exact e.symm.toEquiv.surjective.range_eq

/-- The empty family is no good open cover: every `V ∈ StCart` has a point, since `ℜ(V)` is
diffeomorphic to some `ℝ^n`, and the `ℜ`-images must cover it. -/
theorem bot_not_mem_goodOpenCover (V : S.StCart) :
    (⊥ : Presieve V) ∉ (StructuredManifoldSite.goodOpenCover S).coverings V := by
  rintro ⟨-, h, -⟩
  obtain ⟨n, ⟨e⟩⟩ := V.property
  obtain ⟨_, _, hf, -⟩ := h (e.symm 0)
  exact hf

/-- The printed `x : E → Y[0]` is split by the vertex `x₀ : Y[0] → E`. -/
theorem section_comp_completenessMap :
    SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫
      SimplicialPresheaf.completenessMap = 𝟙 _ := by
  rw [SimplicialPresheaf.completenessMap, ← Functor.map_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
        SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _),
    Functor.map_id]

/-- Both printed kinds of Rezk map lie in `SimplicialPresheaf.completeSegalMaps`: `φ_{a,b}`
(2.2.4) and `x : E → Y[0]` (2.2.5). -/
theorem completeSegalMaps_mem (a b : ℕ) :
    SimplicialPresheaf.completeSegalMaps (SimplicialPresheaf.deltaSegalLocalizer a b) ∧
      SimplicialPresheaf.completeSegalMaps SimplicialPresheaf.completenessMap :=
  ⟨(le_sup_left : _ ≤ SimplicialPresheaf.completeSegalMaps) _
      (MorphismProperty.ofHoms.mk ((a, b) : ℕ × ℕ)),
    (le_sup_right : _ ≤ SimplicialPresheaf.completeSegalMaps) _ (MorphismProperty.ofHoms.mk ())⟩

variable {d : ℕ}

/-- `S_Δ` in the globular set: `Y_c ⊠ x`, in direction `k`, for `c ∈ StCart × Γ × Δ^{ι ∖ k}`,
lies in `globularLocalizingSet S d`. -/
theorem globularLocalizingSet_completeness (k : Fin d)
    (c : (S.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ) :
    globularLocalizingSet S d
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap))) := by
  refine (show MultisimplicialPresheaf.deltaGenerators S.StCart (Fin d) ≤
      globularLocalizingSet S d from
    le_sup_right.trans le_sup_left) _ ?_
  exact (MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk SimplicialPresheaf.completenessMap, (completeSegalMaps_mem 0 0).2⟩⟩ :
      ((S.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
          SimplicialPresheaf.completeSegalMaps f.hom})⟩

/-- The printed `x` and its section `s : Y[0] → E` at the vertex `x₀` impose the same locality:
for every `Z`, `Map(Y_c ⊠ x, Z)` is a weak equivalence exactly when `Map(Y_c ⊠ s, Z)` is, because
`Map(Y_c ⊠ x, Z) ≫ Map(Y_c ⊠ s, Z) = Map(Y_c ⊠ (s ≫ x), Z) = 𝟙`. -/
theorem completeness_iff_section (k : Fin d)
    (c : (S.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)
    (Z : StructuredMultisimplicialPresheaf S (Fin d)) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap))) Z) ↔
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (SimplicialPresheaf.discrete.map
              (SSet.yonedaEquiv.symm SSet.coherentIso.x₀))))) Z) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0}
    (StructuredMultisimplicialIndex S (Fin d))
  have e : ∀ {A B : StructuredMultisimplicialPresheaf S (Fin d)} (i : A ⟶ B),
      SimplicialPresheaf.mappingSpacePrecomp i Z = eHomWhiskerRight SSet.{0} i Z := fun _ => rfl
  have h2 : Prod.mkHom (𝟙 (discreteCorepr c))
      (SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) ≫
        Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap = 𝟙 _ :=
    Prod.hom_ext (by exact Category.comp_id _) (by exact section_comp_completenessMap)
  have hab : SimplicialPresheaf.mappingSpacePrecomp
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) SimplicialPresheaf.completenessMap))) Z ≫
      SimplicialPresheaf.mappingSpacePrecomp
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (SimplicialPresheaf.discrete.map
              (SSet.yonedaEquiv.symm SSet.coherentIso.x₀))))) Z = 𝟙 _ := by
    rw [e, e, ← eHomWhiskerRight_comp, ← Functor.whiskerLeft_comp, ← Functor.map_comp, h2,
      Functor.map_id]
    exact eHomWhiskerRight_id _ _ _
  exact ⟨SimplicialPresheafRetract.weakEquivalences_of_section _ _ hab,
    SimplicialPresheafRetract.weakEquivalences_of_retraction _ _ hab⟩

/-- Localizing at the printed `x` forces locality for its section `s : Y[0] → E` at the vertex
`x₀`: a `Z` local for `globularLocalizingSet S d` sees `Y_c ⊠ s` as a weak equivalence. -/
theorem local_section_weq (k : Fin d)
    (c : (S.StCartᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)
    (Z : StructuredMultisimplicialPresheaf S (Fin d))
    (hZ : SimplicialPresheaf.IsLocal (globularLocalizingSet S d) Z) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (SimplicialPresheaf.discrete.map
              (SSet.yonedaEquiv.symm SSet.coherentIso.x₀))))) Z) :=
  (completeness_iff_section S k c Z).1 (hZ.2 _ (globularLocalizingSet_completeness S k c))

/-- `S_Γ` in the globular set: `Y_c ⊠ t_{κ,ℓ}`, for `c ∈ StCart × Δ^{×d}`, lies in
`globularLocalizingSet S d`. -/
theorem globularLocalizingSet_segalGamma (c : S.StCartᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ)
    (κ ℓ : ℕ) :
    globularLocalizingSet S d
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (GammaObject.segalLocalizer κ ℓ)))) := by
  refine (show MultisimplicialPresheaf.gammaGenerators S.StCart (Fin d) ≤
      globularLocalizingSet S d from
    (le_sup_right.trans le_sup_left).trans le_sup_left) _ ?_
  exact MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (GammaObject.segalLocalizer κ ℓ),
      (le_sup_left : _ ≤ GammaObject.localizingMaps) _
        (MorphismProperty.ofHoms.mk ((κ, ℓ) : ℕ × ℕ))⟩⟩ :
      (S.StCartᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom})

/-- `S_StCart` in the globular set: `Y_c ⊠ i_{U,V}` for the good open cover `U = {𝟙 V}` of
`V ∈ StCart`, for `c ∈ Γ × Δ^{×d}`, lies in `globularLocalizingSet S d`. -/
theorem globularLocalizingSet_cech (c : FinPointed × (Fin d → SimplexCategory)ᵒᵖ)
    (V : S.StCart) :
    globularLocalizingSet S d
      ((((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.fst _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (Presheaf.cechNerveAugmentation
              fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2)))) := by
  refine (show cartLocalizers S (Fin d) ≤ globularLocalizingSet S d from
    (le_sup_left.trans le_sup_left).trans le_sup_left) _ ?_
  let p : Σ W : S.StCart, {R // R ∈ (StructuredManifoldSite.goodOpenCover S).coverings W} :=
    ⟨V, ⟨Presieve.singleton (𝟙 V), singleton_id_mem_goodOpenCover S V⟩⟩
  exact MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2),
      MorphismProperty.ofHoms.mk p⟩⟩ :
      (FinPointed × (Fin d → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (S.StCartᵒᵖ ⥤ SSet.{0}) // (MorphismProperty.ofHoms
          fun p : Σ W : S.StCart,
              {R // R ∈ (StructuredManifoldSite.goodOpenCover S).coverings W} =>
            Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2) f.hom})

/-- `S_glob` in the globular set: `Y_c ⊠ ψ_m`, for `c ∈ StCart × Γ` and `m ∈ Δ^{×d}`, lies in
`globularLocalizingSet S d`. -/
theorem globularLocalizingSet_globular (c : S.StCartᵒᵖ × FinPointed) (m : Multisimplex d) :
    globularLocalizingSet S d
      (((Prod.fst _ _).prod' (Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (Multisimplex.globularMap m)))) :=
  (le_sup_right : _ ≤ globularLocalizingSet S d) _ (MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk (Multisimplex.globularMap m), MorphismProperty.ofHoms.mk m⟩⟩ :
      (S.StCartᵒᵖ × FinPointed) ×
        {f : Arrow ((Multisimplex d)ᵒᵖ ⥤ SSet.{0}) //
          (MorphismProperty.ofHoms fun m : Multisimplex d => Multisimplex.globularMap m) f.hom}))

/-- Proposition 2.2.2 (p. 9): every map of the localizing set, `Y_c ⊠ ψ_m` among them, is a
globular weak equivalence. -/
theorem globularLocalizingSet_le_globularWeakEquivalences :
    globularLocalizingSet S d ≤ globularWeakEquivalences S d :=
  fun _ _ _ hs _ hZ => hZ.2 _ hs

/-- The globular map `Y_c ⊠ ψ_m` is a globular weak equivalence. -/
theorem globularMap_globularWeakEquivalence (c : S.StCartᵒᵖ × FinPointed)
    (m : Multisimplex d) :
    globularWeakEquivalences S d
      (((Prod.fst _ _).prod' (Prod.snd _ _)).whiskerLeft
        ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (Multisimplex.globularMap m)))) :=
  globularLocalizingSet_le_globularWeakEquivalences S _
    (globularLocalizingSet_globular S c m)

/-- Definition 2.3.7, at the level of local objects: `Z` is local for
`S_StCart ∪ S_Γ ∪ S_Δ ∪ S_glob` exactly when it is local for `S_StCart ∪ S_Γ ∪ S_Δ` and
moreover `S_glob`-local. -/
theorem isLocal_globularLocalizingSet_iff (Z : StructuredMultisimplicialPresheaf S (Fin d)) :
    SimplicialPresheaf.IsLocal (globularLocalizingSet S d) Z ↔
      SimplicialPresheaf.IsLocal (upleLocalizingSet S (Fin d)) Z ∧
        ∀ ⦃A B : StructuredMultisimplicialPresheaf S (Fin d)⦄ (s : A ⟶ B),
          Multisimplex.globularGenerators (S.StCartᵒᵖ × FinPointed) d s →
            SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s Z) :=
  ⟨fun h => ⟨⟨h.1, fun _ _ s hs => h.2 s (Or.inl hs)⟩, fun _ _ s hs => h.2 s (Or.inr hs)⟩,
    fun h => ⟨h.1.1, fun _ _ s hs => hs.elim (fun hs => h.1.2 s hs) (fun hs => h.2 s hs)⟩⟩

/-- Every local equivalence for `S_StCart ∪ S_Γ ∪ S_Δ` (a weak equivalence of the multiple
structure) is a globular one. -/
theorem uple_le_globularWeakEquivalences :
    SimplicialPresheaf.localWeakEquivalences (upleLocalizingSet S (Fin d)) ≤
      globularWeakEquivalences S d :=
  fun _ _ _ hf Z hZ => hf Z ((isLocal_globularLocalizingSet_iff S Z).1 hZ).1

/-- Every globular fibration is a fibration of the multiple structure. -/
theorem globularFibrations_le_uple :
    globularFibrations S d ≤
      SimplicialPresheaf.localFibrations (upleLocalizingSet S (Fin d)) :=
  fun _ _ _ hp _ _ i hi => hp i ⟨hi.1, uple_le_globularWeakEquivalences S _ hi.2⟩

/-- For `Z` local for `globularLocalizingSet S d`, every map `Z(c, m̂) → Z(c, m)` induced by the
canonical `m → m̂` is a weak equivalence: `Z(c, m)` is a retract of `Map(Y_{(c,m)}, Z)`, and
`Y_c ⊠ ψ_m` is the representable map `Y_{(c, m → m̂)}`. -/
theorem local_toGlobularize_weq (Z : StructuredMultisimplicialPresheaf S (Fin d))
    (hZ : SimplicialPresheaf.IsLocal (globularLocalizingSet S d) Z)
    (c : S.StCartᵒᵖ × FinPointed) (m : Multisimplex d) :
    SSet.weakEquivalences (Z.map (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
      ((c, op (Multisimplex.globularize m)) : (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) ⟶
        (c, op m))) := by
  have heq : ((Prod.fst _ _).prod' (Prod.snd _ _)).whiskerLeft
      ((externalProductBifunctor _ _ SSet.{0}).map
        (Prod.mkHom (𝟙 (discreteCorepr c)) (Multisimplex.globularMap m))) =
      SimplicialPresheafRetract.reprMap (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize m).op :
        ((c, op (Multisimplex.globularize m)) :
          (S.StCartᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) ⟶ (c, op m)) := by
    ext j n ⟨e1, e2⟩
    simp [Multisimplex.globularMap]; rfl
  refine SimplicialPresheafRetract.weakEquivalences_map_of_precomp _ Z (hZ.2 _ ?_)
  rw [← heq]
  exact globularLocalizingSet_globular S c m

/-- The rule `m̂` computed at `m = ([0], [b])`: the second slot collapses to `[0]` because an
earlier slot is `[0]`, so `m → m̂` is the vertical degeneracy `([0], [b]) → ([0], [0])`. -/
theorem globularize_zero_b (b : ℕ) :
    Multisimplex.globularize (![⦋0⦌, ⦋b⦌] : Multisimplex 2) = fun _ => ⦋0⦌ := by
  funext j
  fin_cases j
  · simp [Multisimplex.globularize]
  · simp [Multisimplex.globularize]

/-- Only EARLIER slots collapse: at `m = ([b], [0])` nothing collapses, `m̂ = m`. -/
theorem globularize_b_zero (b : ℕ) :
    Multisimplex.globularize (![⦋b⦌, ⦋0⦌] : Multisimplex 2) = ![⦋b⦌, ⦋0⦌] := by
  funext j
  fin_cases j
  · simp [Multisimplex.globularize]
  · simp [Multisimplex.globularize]

/-- Definition 2.3.4 (p. 11), over `StCart`: for `Z` local for
`S_StCart ∪ S_Γ ∪ S_Δ ∪ S_glob` with `d = 2`, the degeneracy
`Z(c, ([0], [0])) → Z(c, ([0], [b]))` is a weak equivalence. -/
theorem globular_local_degeneracy_weq (Z : StructuredMultisimplicialPresheaf S (Fin 2))
    (hZ : SimplicialPresheaf.IsLocal (globularLocalizingSet S 2) Z)
    (c : S.StCartᵒᵖ × FinPointed) (b : ℕ) :
    SSet.weakEquivalences (Z.map
      (Prod.mkHom (𝟙 c) (Multisimplex.toGlobularize (![⦋0⦌, ⦋b⦌] : Multisimplex 2)).op :
        ((c, op (Multisimplex.globularize (![⦋0⦌, ⦋b⦌] : Multisimplex 2))) :
          (S.StCartᵒᵖ × FinPointed) × (Multisimplex 2)ᵒᵖ) ⟶
          (c, op (![⦋0⦌, ⦋b⦌] : Multisimplex 2)))) ∧
      Multisimplex.globularize (![⦋0⦌, ⦋b⦌] : Multisimplex 2) = fun _ => ⦋0⦌ :=
  ⟨local_toGlobularize_weq S Z hZ c _, globularize_zero_b b⟩

end CategoryTheory.StructuredGlobularChecks
