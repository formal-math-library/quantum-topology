import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular

namespace CategoryTheory

namespace GlobularLocalizerCheck

open Limits Opposite Simplicial

/-- (2.2.4): the first leg of `φ_{a,b} : Y[a] ⊔_{Y[0]} Y[b] → Y[a+b]` is the inclusion of `[a]`
as the initial segment of `[a+b]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem deltaSegalLocalizer_inl (a b : ℕ) :
    pushout.inl _ _ ≫ SimplicialPresheaf.deltaSegalLocalizer a b =
      SimplicialPresheaf.discrete.map
        (SSet.stdSimplex.map (SimplexCategory.subinterval (n := a + b) 0 a (by omega))) :=
  pushout.inl_desc _ _ _

/-- (2.2.4): the second leg of `φ_{a,b}` is the inclusion of `[b]` as the final segment of
`[a+b]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem deltaSegalLocalizer_inr (a b : ℕ) :
    pushout.inr _ _ ≫ SimplicialPresheaf.deltaSegalLocalizer a b =
      SimplicialPresheaf.discrete.map
        (SSet.stdSimplex.map (SimplexCategory.subinterval (n := a + b) a b le_rfl)) :=
  pushout.inr_desc _ _ _

/-- (2.2.5): the completeness generator `x : E → Y[0]` of `rezkLocalizingMaps` (the map to the
terminal object `Y[0]`, where `E` is the discrete Δ-space on the nerve of the walking
isomorphism) is split by the vertex `x₀ : Y[0] → E`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem completeness_section :
    SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) ≫
      SimplicialPresheaf.discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) =
      𝟙 _ := by
  rw [← Functor.map_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
        SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _),
    Functor.map_id]

/-- Dictionary for (2.2.4)–(2.2.5): a map lies in `rezkLocalizingMaps` exactly when it is, as an
arrow, some `φ_{a,b}` or the map `x : E → Y[0]`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i)–(ii), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem rezkLocalizingMaps_iff {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (f : A ⟶ B) :
    SimplicialPresheaf.rezkLocalizingMaps f ↔
      (∃ a b : ℕ, Arrow.mk f = Arrow.mk (SimplicialPresheaf.deltaSegalLocalizer a b)) ∨
        Arrow.mk f = Arrow.mk (SimplicialPresheaf.discrete.map
          (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)) := by
  simp only [SimplicialPresheaf.rezkLocalizingMaps, MorphismProperty.sup_iff,
    MorphismProperty.ofHoms_iff, Prod.exists, exists_const]

/-- (2.2.6): the first leg of `t_{κ,ℓ} : Y⟨κ⟩ ⊔_{Y⟨0⟩} Y⟨ℓ⟩ → Y⟨κ+ℓ⟩` is induced by the map
`⟨κ+ℓ⟩ → ⟨κ⟩` that collapses the last `ℓ` points.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem segalLocalizer_inl (k l : ℕ) :
    pushout.inl _ _ ≫ GammaObject.segalLocalizer k l =
      GammaObject.representable.map (FinPointed.collapseLeft k l).op :=
  pushout.inl_desc _ _ _

/-- (2.2.6): the second leg of `t_{κ,ℓ}` is induced by the map `⟨κ+ℓ⟩ → ⟨ℓ⟩` that collapses
the first `κ` points.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem segalLocalizer_inr (k l : ℕ) :
    pushout.inr _ _ ≫ GammaObject.segalLocalizer k l =
      GammaObject.representable.map (FinPointed.collapseRight k l).op :=
  pushout.inr_desc _ _ _

/-- Dictionary for (2.2.6)–(2.2.7): a map lies in `GammaObject.localizingMaps` exactly when it
is, as an arrow, some `t_{κ,ℓ}` or `τ : ∅ → Y⟨0⟩`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem gammaLocalizingMaps_iff {A B : GammaObject SSet.{0}} (f : A ⟶ B) :
    GammaObject.localizingMaps f ↔
      (∃ k l : ℕ, Arrow.mk f = Arrow.mk (GammaObject.segalLocalizer k l)) ∨
        Arrow.mk f =
          Arrow.mk (initial.to (GammaObject.representable.obj (op (FinPointed.of 0)))) := by
  simp only [GammaObject.localizingMaps, MorphismProperty.sup_iff,
    MorphismProperty.ofHoms_iff, Prod.exists, exists_const]

variable {d : ℕ}

/-- `S_Δ ⊆ S_glob-set`: for every direction `k`, every `c` in the complementary factor and every
`w ∈ rezkLocalizingMaps` (the maps (2.2.4) and (2.2.5)), `Y_c ⊠ w` lies in
`globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.1, p. 11.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_delta (k : Fin d)
    (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)
    {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (w : A ⟶ B)
    (hw : SimplicialPresheaf.rezkLocalizingMaps w) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) w))) := by
  refine (show SmoothMultisimplicialPresheaf.deltaLocalizers (Fin d) ≤
      SmoothMultisimplicialPresheaf.globularLocalizingSet d from
    le_sup_left.trans (le_sup_left.trans le_sup_left)) _ ?_
  exact (MorphismProperty.iSup_iff _ _).2 ⟨k, MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk w, hw⟩⟩ : ((CartesianSpaceᵒᵖ × FinPointed) ×
        (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ) ×
      {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) // SimplicialPresheaf.rezkLocalizingMaps f.hom})⟩

/-- `S_Γ ⊆ S_glob-set`: for every `c ∈ Cartᵒᵖ × Δ^{×d}` and every `w ∈ GammaObject.localizingMaps`
(the maps (2.2.6) and (2.2.7)), `Y_c ⊠ w` lies in `globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Notation 2.3.1, p. 11.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_gamma (c : CartesianSpaceᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ)
    {A B : GammaObject SSet.{0}} (w : A ⟶ B) (hw : GammaObject.localizingMaps w) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) w))) := by
  refine (show SmoothMultisimplicialPresheaf.gammaLocalizers (Fin d) ≤
      SmoothMultisimplicialPresheaf.globularLocalizingSet d from
    le_sup_right.trans (le_sup_left.trans le_sup_left)) _ ?_
  exact MorphismProperty.ofHoms.mk
    (⟨c, ⟨Arrow.mk w, hw⟩⟩ : (CartesianSpaceᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ) ×
      {f : Arrow (GammaObject SSet.{0}) // GammaObject.localizingMaps f.hom})

/-- (2.2.4) in the smooth set: `Y_c ⊠ φ_{a,b}`, in direction `k`, lies in
`globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_segalDelta (k : Fin d)
    (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ)
    (a b : ℕ) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (SimplicialPresheaf.deltaSegalLocalizer a b)))) :=
  globularLocalizingSet_delta k c _ ((rezkLocalizingMaps_iff _).2 (Or.inl ⟨a, b, rfl⟩))

/-- (2.2.5) in the smooth set: `Y_c ⊠ x`, for `x : E → Y[0]`, in direction `k`, lies in
`globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_completeness (k : Fin d)
    (c : (CartesianSpaceᵒᵖ × FinPointed) × (↥({k}ᶜ : Set (Fin d)) → SimplexCategory)ᵒᵖ) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set (Fin d))).op).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (SimplicialPresheaf.discrete.map
            (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso))))) :=
  globularLocalizingSet_delta k c _ ((rezkLocalizingMaps_iff _).2 (Or.inr rfl))

/-- (2.2.6) in the smooth set: `Y_c ⊠ t_{κ,ℓ}` lies in `globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_segalGamma (c : CartesianSpaceᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ)
    (k l : ℕ) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c)) (GammaObject.segalLocalizer k l)))) :=
  globularLocalizingSet_gamma c _ ((gammaLocalizingMaps_iff _).2 (Or.inl ⟨k, l, rfl⟩))

/-- (2.2.7) in the smooth set: `Y_c ⊠ τ`, `τ : ∅ → Y⟨0⟩`, lies in `globularLocalizingSet d`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii), p. 10.
Catalogue: qt-def-globular-model-structure-on-smooth-symmetric-monoidal-d-cate. -/
theorem globularLocalizingSet_basepoint (c : CartesianSpaceᵒᵖ × (Fin d → SimplexCategory)ᵒᵖ) :
    SmoothMultisimplicialPresheaf.globularLocalizingSet d
      ((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)).prod'
          (Prod.fst _ _ ⋙ Prod.snd _ _)).whiskerLeft
        ((MonoidalCategory.externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr c))
            (initial.to (GammaObject.representable.obj (op (FinPointed.of 0))))))) :=
  globularLocalizingSet_gamma c _ ((gammaLocalizingMaps_iff _).2 (Or.inr rfl))

end GlobularLocalizerCheck

end CategoryTheory
