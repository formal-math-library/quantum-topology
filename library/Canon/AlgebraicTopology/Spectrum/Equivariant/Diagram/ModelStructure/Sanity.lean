import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups.Sanity
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

open CategoryTheory Limits HomotopicalAlgebra ContAction ContAction.Based CoordinateFree OnePoint
open scoped Matrix

noncomputable section

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

namespace OrthogonalGSpectrum.ModelStructureSanity

/-- The trivial representation `1 : G →* O(n)`. -/
def trivRep (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) : OrthRep G n :=
  ⟨1, continuous_of_const fun _ _ => rfl⟩

/-- `-1 ∈ O(1)`. -/
def negOne : O(1) := ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩

/-- The defining representation of `O(1)` on `ℝ`. -/
def defRep : OrthRep O(1) 1 := ⟨MonoidHom.id _, continuous_id⟩

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The orbit `G/G` as a level of `GO`. -/
def topOrbit : OrbitCat G := (⟨⊤, isClosed_univ⟩ : ClosedSubgroup G)

/-- If every map of spaces is a weak equivalence, then every map `f : D ⟶ E` of
`GO^op`-diagrams of based spaces satisfies `orbitDiagramLevelEquivalences`. -/
theorem orbitDiagramLevelEquivalences_of_top [CategoryWithWeakEquivalences TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊤) {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    (f : D ⟶ E) : orbitDiagramLevelEquivalences G f := fun _ => by rw [hW]; trivial

/-- If no map of spaces is a weak equivalence, then no map `f : D ⟶ E` of `GO^op`-diagrams of
based spaces satisfies `orbitDiagramLevelEquivalences` (the level `G/G` is tested). -/
theorem not_orbitDiagramLevelEquivalences_of_bot [CategoryWithWeakEquivalences TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊥) {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    (f : D ⟶ E) : ¬ orbitDiagramLevelEquivalences G f := fun h => by
  have := h topOrbit; rw [hW] at this; exact this

/-- If every map of spaces is a fibration, every map of `GO^op`-spaces is a level fibration. -/
theorem orbitDiagramLevelFibrations_of_top [CategoryWithFibrations TopCat.{0}]
    (hF : fibrations TopCat.{0} = ⊤) {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    (f : D ⟶ E) : orbitDiagramLevelFibrations G f := fun _ => by rw [hF]; trivial

/-- If no map of spaces is a fibration, no map of `GO^op`-spaces is a level fibration. -/
theorem not_orbitDiagramLevelFibrations_of_bot [CategoryWithFibrations TopCat.{0}]
    (hF : fibrations TopCat.{0} = ⊥) {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    (f : D ⟶ E) : ¬ orbitDiagramLevelFibrations G f := fun h => by
  have := h topOrbit; rw [hF] at this; exact this

/-- Agreement: `GOK` is Mathlib's `strictMap` of `K` along `Φ`. -/
theorem orbitDiagramGenerating_eq_strictMap (K : MorphismProperty (Based G)) :
    orbitDiagramGenerating G K = MorphismProperty.strictMap K (fixedPointDiagram G ⋙ ObjectProperty.ι _) :=
  rfl

/-- `GO∅ = ∅`: no map comes from the empty class. -/
theorem not_orbitDiagramGenerating_bot {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    (f : D ⟶ E) : ¬ orbitDiagramGenerating G ⊥ f := fun ⟨hk⟩ => hk

/-- The cell `Φ((G/G × S⁻¹)₊ → (G/G × D⁰)₊)` lies in `GOI`. -/
theorem orbitDiagramGenerating_cell :
    orbitDiagramGenerating G (generatingCofibrations G) ((fixedPointDiagram G ⋙ ObjectProperty.ι _).map
      (addBasepoint.map ((orbitProd (⊤ : Subgroup G)).map (TopCat.diskBoundaryInclusion.{0} 0)))) :=
  MorphismProperty.map_mem_strictMap _ _ _
    (MorphismProperty.ofHoms.mk (0, (⟨⊤, isClosed_univ⟩ : ClosedSubgroup G)))

/-- A relative `GO`-cell complex has the left lifting property against every map that has the
right lifting property against the cells `Φ((G/H × S^{n-1})₊ → (G/H × D^n)₊)`. -/
theorem llp_rlp_of_orbitDiagramCellComplexes {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})}
    {f : D ⟶ E} (h : orbitDiagramCellComplexes G f) :
    (MorphismProperty.ofHoms fun p : ℕ × ClosedSubgroup G => (fixedPointDiagram G ⋙ ObjectProperty.ι _).map
      (addBasepoint.map ((orbitProd p.2.toSubgroup).map
        (TopCat.diskBoundaryInclusion.{0} p.1)))).rlp.llp f := by
  obtain ⟨J, _, _, _, _, ⟨c⟩⟩ := h
  exact (MorphismProperty.ofHoms _).transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp
    J _ (RelativeCellComplex.transfiniteCompositionOfShape _ c).mem

/-- Relative `GO`-cell complexes are `GOI`-cofibrations: they lift against `GOI`-injectives. -/
theorem llp_rlp_generating_of_orbitDiagramCellComplexes
    {D E : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})} {f : D ⟶ E}
    (h : orbitDiagramCellComplexes G f) :
    (orbitDiagramGenerating G (generatingCofibrations G)).rlp.llp f := by
  intro _ _ g hg
  apply llp_rlp_of_orbitDiagramCellComplexes h
  rintro _ _ _ ⟨p⟩
  exact hg _ (MorphismProperty.map_mem_strictMap _ _ _ (MorphismProperty.ofHoms.mk p))

/-- Degenerate inhabitant: the identity of a `GO^op`-space is a relative `GO`-cell complex (one
stage, no cell attached). -/
theorem orbitDiagramCellComplexes_id (D : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{1})) :
    orbitDiagramCellComplexes G (𝟙 D) :=
  ⟨Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ toTransfiniteCompositionOfShape := (MorphismProperty.TransfiniteCompositionOfShape.id
          (W := ⊤) D).toTransfiniteCompositionOfShape
       attachCells := fun j hj => (hj (fun b _ => le_of_eq (Subsingleton.elim b j))).elim }⟩⟩

end OrthogonalGSpectrum.ModelStructureSanity

namespace OrthogonalGSpectrum.ModelStructureSanity

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The trivial line `ℝ` is a positive level (`ℝ^G = ℝ ≠ 0`). -/
theorem trivialLine_mem_positiveLevels : (⟨1, trivRep G 1⟩ : Σ n, OrthRep G n) ∈ positiveLevels :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun _ => by simp [trivRep]⟩

/-- Degenerate: the zero representation is not a positive level. -/
theorem zero_not_mem_positiveLevels : (⟨0, trivRep G 0⟩ : Σ n, OrthRep G n) ∉ positiveLevels :=
  fun ⟨_, hv, _⟩ => hv (Subsingleton.elim _ _)

/-- Non-instance: the sign line of `O(1)` is nonzero but has no nonzero fixed vector. -/
theorem defRep_not_mem_positiveLevels : (⟨1, defRep⟩ : Σ n, OrthRep O(1) n) ∉ positiveLevels := by
  rintro ⟨v, hv, hfix⟩
  refine hv (funext fun i => ?_)
  have h := congrFun (hfix negOne) i
  simp only [defRep, negOne, MonoidHom.id_apply, Matrix.neg_mulVec, Matrix.one_mulVec,
    Pi.neg_apply] at h
  simp only [Pi.zero_apply]; linarith

/-- Every member of `𝒱` is a `𝒱`-level. -/
theorem subset_indexingLevels (𝒱 : Set (Σ n, OrthRep G n)) : 𝒱 ⊆ indexingLevels 𝒱 :=
  fun ⟨n, ρ⟩ h => ⟨n, ρ, ρ, rfl, h, ⟨Iso.refl _⟩⟩

/-- A representation isomorphic to a member of `𝒱` is a `𝒱`-level. -/
theorem mem_indexingLevels_of_iso (𝒱 : Set (Σ n, OrthRep G n)) {n : ℕ} (ρ ρ' : OrthRep G n)
    (e : ρ ≅ ρ') (h : (⟨n, ρ'⟩ : Σ n, OrthRep G n) ∈ 𝒱) : ⟨n, ρ⟩ ∈ indexingLevels 𝒱 :=
  ⟨n, ρ, ρ', rfl, h, ⟨e⟩⟩

/-- Degenerate: there are no `∅`-levels. -/
theorem not_mem_indexingLevels_empty (V : Σ n, OrthRep G n) : V ∉ indexingLevels ∅ :=
  fun ⟨_, _, _, _, h, _⟩ => h

section Level
variable {X Y : OrthogonalGSpectrum.{0} G}

/-- Degenerate: with no level tested, every map is a level equivalence. -/
theorem levelEquivalencesOn_empty [CategoryWithWeakEquivalences TopCat.{0}]
    (f : X ⟶ Y) : levelEquivalencesOn ∅ f := fun _ h => h.elim

/-- If every map of spaces is a weak equivalence, every map is a level equivalence. -/
theorem levelEquivalencesOn_of_top [CategoryWithWeakEquivalences TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊤)
    (P : Set (Σ n, OrthRep G n)) (f : X ⟶ Y) : levelEquivalencesOn P f :=
  fun _ _ _ _ => by rw [hW]; trivial

/-- If no map of spaces is a weak equivalence, no map is a level equivalence at a level `V`. -/
theorem not_levelEquivalencesOn_of_bot [CategoryWithWeakEquivalences TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    ¬ levelEquivalencesOn P f := fun h => by
  have := h V hV ⟨⊤, isClosed_univ⟩ (Set.mem_univ _); rw [hW] at this; exact this

/-- Degenerate: with no level tested, every map is a level fibration. -/
theorem levelFibrationsOn_empty [CategoryWithFibrations TopCat.{0}]
    (f : X ⟶ Y) : levelFibrationsOn ∅ f := fun _ h => h.elim

/-- If no map of spaces is a fibration, no map is a level fibration at a level `V`. -/
theorem not_levelFibrationsOn_of_bot [CategoryWithFibrations TopCat.{0}]
    (hF : fibrations TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    ¬ levelFibrationsOn P f := fun h => by
  have := h V hV ⟨⊤, isClosed_univ⟩ (Set.mem_univ _); rw [hF] at this; exact this

/-- A level acyclic fibration is a level equivalence: none exist if no map of spaces is a weak
equivalence. -/
theorem not_levelAcyclicFibrationsOn_of_bot [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    ¬ levelAcyclicFibrationsOn P f := fun h => not_levelEquivalencesOn_of_bot hW V hV f h.2

/-- A level acyclic fibration is a level fibration: none exist if no map of spaces is a fibration.
-/
theorem not_levelAcyclicFibrationsOn_of_bot_fib [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (hF : fibrations TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    ¬ levelAcyclicFibrationsOn P f := fun h => not_levelFibrationsOn_of_bot hF V hV f h.1

/-- Degenerate: with no level tested, the q-cofibrations are isomorphisms. -/
theorem isIso_of_qCofibrationsOn_empty [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (f : X ⟶ Y) (hf : qCofibrationsOn ∅ f) : IsIso f := by
  have : HasLiftingProperty f f :=
    hf f (show levelAcyclicFibrationsOn ∅ f from ⟨fun _ h => h.elim, fun _ h => h.elim⟩)
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- If no map of spaces is a weak equivalence (and a level is tested), every map is a
q-cofibration: there is nothing to lift against. -/
theorem qCofibrationsOn_of_bot [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    qCofibrationsOn P f := fun _ _ g hg => (not_levelAcyclicFibrationsOn_of_bot hW V hV g hg).elim

/-- If no map of spaces is a weak equivalence, no map is a level acyclic q-cofibration. -/
theorem not_levelAcyclicQCofibrationsOn_of_bot [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (hW : weakEquivalences TopCat.{0} = ⊥)
    {P : Set (Σ n, OrthRep G n)} (V : Σ n, OrthRep G n) (hV : V ∈ P) (f : X ⟶ Y) :
    ¬ levelAcyclicQCofibrationsOn P f := fun h => not_levelEquivalencesOn_of_bot hW V hV f h.2

/-- Degenerate: with no level tested, every isomorphism is a level acyclic q-cofibration. -/
theorem levelAcyclicQCofibrationsOn_empty_of_isIso [CategoryWithWeakEquivalences TopCat.{0}]
    [CategoryWithFibrations TopCat.{0}]
    (f : X ⟶ Y) [IsIso f] :
    levelAcyclicQCofibrationsOn ∅ f :=
  ⟨fun _ _ _ _ => inferInstance, fun _ h => h.elim⟩

end Level

section Generating
variable [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]

/-- `F_V k ∈ F_P K` for `V ∈ P`, `k ∈ K`. -/
theorem generatingOn_mem {P : Set (Σ n, OrthRep G n)} {K : MorphismProperty (Based G)}
    (V : Σ n, OrthRep G n) (hV : V ∈ P) {A B : Based G} {k : A ⟶ B} (hk : K k) :
    generatingOn P K ((shiftDesuspension V.2.ρ V.2.continuous).map k) :=
  ⟨V, hV, MorphismProperty.map_mem_strictMap _ _ _ hk⟩

/-- Degenerate: no generator on the empty set of levels. -/
theorem not_generatingOn_empty (K : MorphismProperty (Based G)) {X Y : OrthogonalGSpectrum.{0} G}
    (f : X ⟶ Y) : ¬ generatingOn ∅ K f := fun ⟨_, hc, _⟩ => hc

/-- Degenerate: no generator from the empty class of maps. -/
theorem not_generatingOn_bot (P : Set (Σ n, OrthRep G n)) {X Y : OrthogonalGSpectrum.{0} G}
    (f : X ⟶ Y) : ¬ generatingOn P ⊥ f := by rintro ⟨_, _, ⟨hk⟩⟩; exact hk

/-- `F⁺K ⊆ FK`: every positive-level generator is a generator. -/
theorem generatingOn_positiveLevels_le (K : MorphismProperty (Based G)) :
    generatingOn positiveLevels K ≤ generatingOn Set.univ K := by
  rintro X Y f ⟨V, -, h⟩
  exact ⟨V, Set.mem_univ V, h⟩

/-- `F_ℝ k ∈ F⁺K` for the trivial line `ℝ` (`ℝ^G = ℝ ≠ 0`) and `k ∈ K`. -/
theorem trivialLine_mem_generatingOn_positiveLevels {K : MorphismProperty (Based G)}
    {A B : Based G} {k : A ⟶ B} (hk : K k) :
    generatingOn positiveLevels K
      ((shiftDesuspension (trivRep G 1).ρ (trivRep G 1).continuous).map k) :=
  generatingOn_mem ⟨1, trivRep G 1⟩ trivialLine_mem_positiveLevels hk

end Generating

section Lambda
variable [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]
  {n m : ℕ} {ρ : OrthRep G n} {σ : OrthRep G m} {τ : OrthRep G (n + m)} {S : Based G}
  {e : S.right.obj.V ≃ₜ OnePoint (Fin m → ℝ)}

/-- `λ_{V,W}` is unique: the adjoint law determines the map. -/
theorem LambdaMap.hom_eq (L L' : LambdaMap ρ σ τ S e) : L.hom = L'.hom := by
  apply ((Adjunction.ofIsRightAdjoint (evaluation τ.ρ τ.continuous)).homEquiv _ _).injective
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact TopCat.ext fun x => (L.hom_adjoint x).trans (L'.hom_adjoint x).symm

end Lambda

section Cylinder
variable {T : SmashTensor G}
  {ε : T.functor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 _} {A B : OrthogonalGSpectrum.{0} G}
  {l : A ⟶ B}

/-- The cylinder glues its `0`-end to `B` along `l`. -/
theorem MappingCylinder.w (M : MappingCylinder T ε l) :
    ε.inv.app A ≫ (T.functor.obj A).map (addBasepoint.map (cylinderEnd G 0)) ≫ M.inl = l ≫ M.j := by
  rw [← Category.assoc]; exact M.isPushout.w

/-- `r ∘ j = 1`: `r` retracts the cylinder onto `B`. -/
theorem MappingCylinder.j_r (M : MappingCylinder T ε l) : M.j ≫ M.r = 𝟙 B :=
  M.isPushout.inr_desc _ _ _

/-- `r ∘ k = l`: the factorization of `l` through the cylinder. -/
theorem MappingCylinder.k_r (M : MappingCylinder T ε l) : M.k ≫ M.r = l := by
  have h : ∀ q : trivial G (TopCat.of (ULift unitInterval)) ⟶ point G,
      cylinderEnd G 1 ≫ q = 𝟙 _ := fun _ => rfl
  simp only [MappingCylinder.k, MappingCylinder.r, Category.assoc, IsPushout.inl_desc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]

variable (T ε) [ContinuousMul G]
  [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]
  {n m : ℕ} {ρ : OrthRep G n} {σ : OrthRep G m} {τ : OrthRep G (n + m)} {S : Based G}
  {e : S.right.obj.V ≃ₜ OnePoint (Fin m → ℝ)}

/-- `FJ ⊆ K`. -/
theorem generatingSetK_of_generatingOn {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)
    (hf : generatingOn Set.univ (generatingAcyclicCofibrations G) f) : generatingSetK T ε f :=
  Or.inl hf

/-- `i □ k_{V,W} ∈ K` for every `i ∈ I` and every cylinder of every `λ_{V,W}`. -/
theorem generatingSetK_pushoutProduct (L : LambdaMap ρ σ τ S e)
    (M : MappingCylinder T ε L.hom) {A' B' : Based G} (i : A' ⟶ B')
    (hi : generatingCofibrations G i) (sq : T.functor.flip.PushoutObjObj i M.k) :
    generatingSetK T ε sq.ι :=
  Or.inr ⟨n, m, ρ, σ, τ, S, e, L, M, A', B', i, hi, sq, rfl⟩

end Cylinder

section SmashModel
open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Maps of orthogonal `G`-spectra agree if they agree at every level. -/
theorem gHom_ext {X Y : OrthogonalGSpectrum.{0} G} {φ ψ : X ⟶ Y}
    (h : ∀ n x, φ.hom.hom.f n x = ψ.hom.hom.f n x) : φ = ψ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact spectrumHom_ext (funext fun n => funext (h n))

/-- The underlying continuous map of a based `G`-map. -/
def bmap {K K' : Based G} (k : K ⟶ K') : C(K.right.obj.V, K'.right.obj.V) :=
  TopCat.Hom.hom k.right.hom.hom

/-- A based map preserves the basepoint. -/
theorem bmap_pt {K K' : Based G} (k : K ⟶ K') : bmap k (pt K) = pt K' :=
  ConcreteCategory.congr_hom (congrArg (fun u => u.hom.hom) (Under.w k)) PUnit.unit

/-- A based `G`-map is equivariant. -/
theorem bmap_act {K K' : Based G} (k : K ⟶ K') (g : G) (a : K.right.obj.V) :
    bmap k (act K g a) = act K' g (bmap k a) :=
  ConcreteCategory.congr_hom (k.right.hom.comm g) a

/-- A map of orthogonal `G`-spectra commutes with the `G`-action. -/
theorem rho_comm {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) (g : G) (n : ℕ)
    (x : X.obj.V.X n) :
    f.hom.hom.f n ((X.obj.ρ g).f n x) = (Y.obj.ρ g).f n (f.hom.hom.f n x) :=
  congrArg (fun u : X.obj.V ⟶ Y.obj.V => u.f n x) (f.hom.comm g)

instance : DiscreteTopology (addBasepoint.obj (point G)).right.obj.V :=
  inferInstanceAs (DiscreteTopology (PUnit ⊕ PUnit))

/-- `x ∧ s ↦ x` (`s` the non-base point of `S⁰`), `↦ ∗` at the basepoint. -/
def unitVal (X : OrthogonalGSpectrum.{0} G) (n : ℕ)
    (p : X.obj.V.X n × (addBasepoint.obj (point G)).right.obj.V) : X.obj.V.X n :=
  Sum.elim (fun _ => p.1) (fun _ => X.obj.V.base n) (p.2 : PUnit ⊕ PUnit)

/-- `unitVal` is `∗` on the collapsed points. -/
theorem unitVal_base (X : OrthogonalGSpectrum.{0} G) (n : ℕ)
    (p : X.obj.V.X n × (addBasepoint.obj (point G)).right.obj.V)
    (hp : p.1 = X.obj.V.base n ∨ p.2 = pt (addBasepoint.obj (point G))) :
    unitVal X n p = X.obj.V.base n := by
  rcases p with ⟨x, _ | _⟩
  · rcases hp with h | h
    · exact h
    · cases h
  · rfl

/-- The levelwise unit `X n ∧ S⁰ → X n`. -/
def unitFun (X : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    SmashProduct (X.obj.V.base n) (pt (addBasepoint.obj (point G))) → X.obj.V.X n :=
  Quot.lift (unitVal X n) fun p q ⟨hp, hq⟩ =>
    (unitVal_base X n p hp).trans (unitVal_base X n q hq).symm

/-- The levelwise unit is continuous. -/
theorem continuous_unitFun (X : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    Continuous (unitFun X n) := by
  refine continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun s => ?_)
  rcases s with _ | _
  · exact continuous_id
  · exact continuous_const

variable [DiscreteTopology G]

/-- `f ∧ k : X ∧ K → Y ∧ K'` on the witness tensors. -/
def tensorHom {X Y : OrthogonalGSpectrum.{0} G} {K K' : Based G} (f : X ⟶ Y) (k : K ⟶ K') :
    tensorObj X K ⟶ tensorObj Y K' :=
  ObjectProperty.homMk
    { hom :=
        { f n := smashMap (f.hom.hom.f n) (bmap k) (f.hom.hom.f_base n) (bmap_pt k)
          continuous_f n :=
            continuous_smashMap _ _ (f.hom.hom.continuous_f n) (bmap k).continuous
          f_base n := by
            change SmashProduct.mk _ (pt K') _ _ = SmashProduct.mk _ (pt K') _ _
            rw [f.hom.hom.f_base, bmap_pt]
          f_act n B z := by
            rcases z with ⟨x, a⟩
            exact congrArg (fun y => SmashProduct.mk _ (pt K') y (bmap k a))
              (f.hom.hom.f_act n B x)
          f_σ n m p h z v := by
            rcases z with ⟨x, a⟩
            exact congrArg (fun y => SmashProduct.mk _ (pt K') y (bmap k a))
              (f.hom.hom.f_σ n m p h x v) }
      comm g := spectrumHom_ext (funext fun n => funext fun z => by
        rcases z with ⟨x, a⟩
        exact congrArg₂ (SmashProduct.mk _ (pt K')) (rho_comm f g n x) (bmap_act k g a)) }

variable (G) in
/-- The smash tensor of the witness: `(X ∧ K)(n) = X n ∧ K`, the library's `Tensor` (`tensor`)
on objects with identity isomorphisms (`G` discrete). -/
def smashT : SmashTensor G where
  functor :=
    { obj X :=
        { obj K := tensorObj X K
          map k := tensorHom (𝟙 X) k
          map_id _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl
          map_comp _ _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl }
      map f :=
        { app K := tensorHom f (𝟙 K)
          naturality _ _ _ := gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl }
      map_id _ := NatTrans.ext (funext fun _ => gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl)
      map_comp _ _ :=
        NatTrans.ext (funext fun _ => gHom_ext fun _ z => by rcases z with ⟨x, a⟩; rfl) }
  t X K := HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic.tensor X K
  iso X K := Iso.refl (tensorObj X K)
  map_e _ _ _ _ _ := rfl

/-- The unit `X ∧ S⁰ ≅ X`, `x ∧ s ↦ x`. -/
def unitIso (X : OrthogonalGSpectrum.{0} G) : tensorObj X (addBasepoint.obj (point G)) ≅ X where
  hom := ObjectProperty.homMk
    { hom :=
        { f := unitFun X
          continuous_f := continuous_unitFun X
          f_base _ := rfl
          f_act n B z := by
            rcases z with ⟨x, _ | _⟩
            · rfl
            · exact (X.obj.V.act_base n B).symm
          f_σ n m k h z v := by
            rcases z with ⟨x, _ | _⟩
            · rfl
            · exact (X.obj.V.σ_base n m k h v).symm }
      comm g := spectrumHom_ext (funext fun n => funext fun z => by
        rcases z with ⟨x, _ | _⟩
        · rfl
        · exact ((X.obj.ρ g).f_base n).symm) }
  inv := ObjectProperty.homMk
    { hom :=
        { f n x := SmashProduct.mk _ (pt (addBasepoint.obj (point G))) x (Sum.inl PUnit.unit)
          continuous_f _ := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
          f_base _ := smash_mk_left _ _ _
          f_act _ _ _ := rfl
          f_σ _ _ _ _ _ _ := rfl }
      comm _ := rfl }
  hom_inv_id := gHom_ext fun _ z => by
    rcases z with ⟨x, _ | _⟩
    · rfl
    · exact (smash_mk_left _ _ _).trans (smash_mk_right _ _ _).symm
  inv_hom_id := rfl

variable (G) in
/-- The unit `ε : X ∧ S⁰ ≅ X` of `smashT`, natural in `X`. -/
def smashUnit : (smashT G).functor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => unitIso X) fun f => gHom_ext fun n z => by
    rcases z with ⟨x, _ | _⟩
    · rfl
    · exact (f.hom.hom.f_base n).symm

/-- The smash tensor `smashT` at `G = C₂ = ℤˣ`. -/
abbrev smashTC₂ : SmashTensor ℤˣ := smashT ℤˣ

/-- The unique map `X ∧ ∗ → Y` (`X ∧ ∗` has one point in every level). -/
def fromTensorPoint (X Y : OrthogonalGSpectrum.{0} G) :
    tensorObj X (Under.mk (𝟙 (point G))) ⟶ Y :=
  ObjectProperty.homMk
    { hom :=
        { f n _ := Y.obj.V.base n
          continuous_f _ := continuous_const
          f_base _ := rfl
          f_act n B _ := (Y.obj.V.act_base n B).symm
          f_σ n m k h _ v := (Y.obj.V.σ_base n m k h v).symm }
      comm g := spectrumHom_ext (funext fun n => funext fun _ => ((Y.obj.ρ g).f_base n).symm) }

/-- `X ∧ ∗ = ∗` is initial: the smash tensor preserves the initial object. -/
def tensorPointIsInitial (X : OrthogonalGSpectrum.{0} G) :
    IsInitial (tensorObj X (Under.mk (𝟙 (point G)))) :=
  IsInitial.ofUniqueHom (fun Y => fromTensorPoint X Y) fun Y φ => gHom_ext fun n z => by
    rcases z with ⟨x, ⟨⟩⟩
    exact (congrArg (φ.hom.hom.f n) (smash_mk_right _ _ x)).trans (φ.hom.hom.f_base n)

/-- `smashT` is a tensoring in the sense of `generatingQCofibrationsOf`: each `X ∧ -` preserves
the initial object. -/
instance (X : OrthogonalGSpectrum.{0} G) :
    PreservesColimit (Functor.empty.{0} (Based G)) ((smashT G).functor.obj X) :=
  preservesColimit_of_preserves_colimit_cocone Under.mkIdInitial
    ((isColimitMapCoconeEmptyCoconeEquiv _ _).symm (tensorPointIsInitial X))

end SmashModel

section LambdaModel
variable {G : Type} [Group G] [TopologicalSpace G]
  [∀ (n : ℕ) (ρ : OrthRep G n), (evaluation ρ.ρ ρ.continuous).IsRightAdjoint]
  {n m : ℕ} {ρ : OrthRep G n} {σ : OrthRep G m} {τ : OrthRep G (n + m)} {S : Based G}
  {e : S.right.obj.V ≃ₜ OnePoint (Fin m → ℝ)}

/-- The adjoint `S^W → (F_V S⁰)(V ⊕ W)`, `w ↦ σ(η(1), e w)`, a based `G`-map (as the witness's
`lambdaAdjoint`). -/
def lambdaAdjoint (e_pt : e (pt S) = ∞)
    (e_act : ∀ g x, e (act S g x) =
      OnePoint.map ((σ.ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) (e x))
    (block : ∀ g, (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) = Matrix.reindex
      finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))) :
    S ⟶ (evaluation τ.ρ τ.continuous).obj (represented ρ.ρ ρ.continuous) :=
  let Y := represented ρ.ρ ρ.continuous
  let η := (Adjunction.ofIsRightAdjoint (evaluation ρ.ρ ρ.continuous)).unit.app
    (addBasepoint.obj (point G))
  let u : Y.obj.V.X n := η.right.hom.hom.hom (Sum.inl PUnit.unit)
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => Y.obj.V.σ n m (n + m) rfl u (e x),
      (Y.obj.V.continuous_σ n m (n + m) rfl).comp (continuous_const.prodMk e.continuous)⟩,
    fun g => TopCat.ext fun x => by
      change Y.obj.V.σ n m (n + m) rfl u (e (act S g x)) = Y.obj.V.act (n + m) (τ.ρ g)
        ((Y.obj.ρ g).f (n + m) (Y.obj.V.σ n m (n + m) rfl u (e x)))
      have hu : Y.obj.V.act n (ρ.ρ g) ((Y.obj.ρ g).f n u) = u :=
        (bmap_act η g (Sum.inl PUnit.unit)).symm
      rw [e_act, (Y.obj.ρ g).f_σ, ← Y.obj.V.σ_equivariant n m (n + m) rfl (ρ.ρ g) (σ.ρ g)
        (τ.ρ g) (by rw [block g]; rfl), hu]⟩)
    (by
      ext
      change Y.obj.V.σ n m (n + m) rfl u (e (pt S)) = Y.obj.V.base (n + m)
      rw [e_pt]
      exact Y.obj.V.σ_infty _ _ _ _ _)

/-- `λ_{V,W}` exists for every `V`, `W`, `τ = ρ ⊕ σ` and `e : S ≅ S^W` with `e(∗) = ∞`: the map
adjoint to `w ↦ σ(η(1), e w)`. -/
theorem LambdaMap.nonempty (e_pt : e (pt S) = ∞)
    (e_act : ∀ g x, e (act S g x) =
      OnePoint.map ((σ.ρ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) (e x))
    (block : ∀ g, (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) = Matrix.reindex
      finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))) :
    Nonempty (LambdaMap ρ σ τ S e) :=
  ⟨{ e_pt := e_pt
     e_act := e_act
     block := block
     hom := ((Adjunction.ofIsRightAdjoint _).homEquiv _ _).symm (lambdaAdjoint e_pt e_act block)
     hom_adjoint := fun x => by
       rw [Equiv.apply_symm_apply]
       rfl }⟩

/-- Non-instance: no `λ_{V,W}` when `e` does not send the basepoint of `S` to `∞`. -/
theorem LambdaMap.isEmpty_of_pt (h : e (pt S) ≠ ∞) : IsEmpty (LambdaMap ρ σ τ S e) :=
  ⟨fun L => h L.e_pt⟩

/-- Non-instance: no `λ_{V,W}` when `τ` is not the block sum `ρ ⊕ σ`. -/
theorem LambdaMap.isEmpty_of_not_block (g : G)
    (h : (τ.ρ g : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) ≠ Matrix.reindex finSumFinEquiv
      finSumFinEquiv (Matrix.fromBlocks (ρ.ρ g : Matrix (Fin n) (Fin n) ℝ) 0 0 (σ.ρ g))) :
    IsEmpty (LambdaMap ρ σ τ S e) :=
  ⟨fun L => h (L.block g)⟩

end LambdaModel

section Wedge
open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

/-- The one-point orthogonal spectrum. -/
def pointSpectrum : OrthogonalSpectrum.{0} where
  X _ := PUnit
  base _ := PUnit.unit
  act _ _ := id
  σ _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

/-- The point `C₂`-spectrum `∗`. -/
def pointGSpectrum : OrthogonalGSpectrum.{0} ℤˣ :=
  ⟨Action.trivial ℤˣ pointSpectrum, fun n => continuous_prod_of_discrete_left.2 fun g =>
    ((Action.trivial ℤˣ pointSpectrum).ρ g).continuous_f n⟩

/-- The collapse `l : S → ∗` of the sphere `C₂`-spectrum, not an isomorphism. -/
def toPoint : sphereGSpectrum ⟶ pointGSpectrum :=
  ObjectProperty.homMk
    { hom :=
        { f n _ := pointGSpectrum.obj.V.base n
          continuous_f _ := continuous_const
          f_base _ := rfl
          f_act _ _ _ := rfl
          f_σ _ _ _ _ _ _ := rfl }
      comm _ := rfl }

/-- The inclusion of the basepoint `∗ → Y`. -/
def fromPoint (Y : OrthogonalGSpectrum.{0} ℤˣ) : pointGSpectrum ⟶ Y :=
  ObjectProperty.homMk
    { hom :=
        { f n _ := Y.obj.V.base n
          continuous_f _ := continuous_const
          f_base _ := rfl
          f_act n B _ := (Y.obj.V.act_base n B).symm
          f_σ n m k h _ v := (Y.obj.V.σ_base n m k h v).symm }
      comm g := spectrumHom_ext (funext fun n => funext fun _ => ((Y.obj.ρ g).f_base n).symm) }

/-- `l : S → ∗` is not an isomorphism (`S⁰` has two points). -/
theorem not_isIso_toPoint : ¬ IsIso toPoint := by
  intro _
  have h₁ := congrArg (fun φ : sphereGSpectrum ⟶ sphereGSpectrum =>
    φ.hom.hom.f 0 (∞ : OnePoint (Fin 0 → ℝ))) (IsIso.hom_inv_id toPoint)
  have h₂ := congrArg (fun φ : sphereGSpectrum ⟶ sphereGSpectrum =>
    φ.hom.hom.f 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) (IsIso.hom_inv_id toPoint)
  exact OnePoint.coe_ne_infty _ (h₂.symm.trans h₁)

/-- The zero map `0 : S → ∗ → S` of the sphere `C₂`-spectrum; its target `S` is not a point. -/
def zeroMap : sphereGSpectrum ⟶ sphereGSpectrum := toPoint ≫ fromPoint _

/-- The basepoint `0` of `I ∨ S⁰ = I ⊔ {s}` (trivial action). -/
def wedgeBase : point ℤˣ ⟶ trivial ℤˣ (TopCat.of (ULift unitInterval ⊕ PUnit.{1})) :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun _ => Sum.inl (ULift.up 0), continuous_const⟩,
    fun _ => rfl⟩

/-- `I ∨ S⁰ = I ⊔ {s}`, based at `0 ∈ I`. -/
abbrev wedgeK : Based ℤˣ := Under.mk wedgeBase

/-- `I₊ → I ∨ S⁰`: `t ↦ t`, the disjoint basepoint to `0`. -/
def toWedge : addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval))) ⟶ wedgeK :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨Sum.elim Sum.inl fun _ => Sum.inl (ULift.up 0),
    continuous_inl.sumElim continuous_const⟩,
      fun _ => TopCat.ext fun x => by rcases x with _ | _ <;> rfl⟩) rfl

/-- `S⁰ → I ∨ S⁰`: the non-base point to `s`, the basepoint to `0`. -/
def sToWedge : addBasepoint.obj (point ℤˣ) ⟶ wedgeK :=
  Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨Sum.elim (fun _ => Sum.inr PUnit.unit)
    fun _ => Sum.inl (ULift.up 0), continuous_const.sumElim continuous_const⟩,
      fun _ => TopCat.ext fun x => by rcases x with _ | _ <;> rfl⟩) rfl

/-- `S ∧ I₊`, the domain of the cylinder's `inl`. -/
abbrev sphereCyl : OrthogonalGSpectrum.{0} ℤˣ :=
  ((smashT ℤˣ).functor.obj sphereGSpectrum).obj
    (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval))))

/-- `i₀ : S ≅ S ∧ S⁰ → S ∧ I₊`, the end along which the cylinder is glued. -/
abbrev sphereI0 : sphereGSpectrum ⟶ sphereCyl :=
  (smashUnit ℤˣ).inv.app sphereGSpectrum ≫
    ((smashT ℤˣ).functor.obj sphereGSpectrum).map (addBasepoint.map (cylinderEnd ℤˣ 0))

/-- The value of a cocone's maps on `x ∧ t` (`t ∈ I`, through `inl`) and on `x ∧ s` (`inr`). -/
def wedgeDescFun (s : PushoutCocone sphereI0 zeroMap) (n : ℕ)
    (p : sphereGSpectrum.obj.V.X n × wedgeK.right.obj.V) : s.pt.obj.V.X n :=
  Sum.elim (fun t => s.inl.hom.hom.f n (SmashProduct.mk _ _ p.1 (Sum.inl t)))
    (fun _ => s.inr.hom.hom.f n p.1) (p.2 : ULift unitInterval ⊕ PUnit)

/-- A cocone's maps send `S ∧ {0}` and `∗ ∧ (I ∨ S⁰)` to the basepoint. -/
theorem wedgeDescFun_base (s : PushoutCocone sphereI0 zeroMap) (n : ℕ)
    (p : sphereGSpectrum.obj.V.X n × wedgeK.right.obj.V)
    (hp : p.1 = sphereGSpectrum.obj.V.base n ∨ p.2 = pt wedgeK) :
    wedgeDescFun s n p = s.pt.obj.V.base n := by
  rcases p with ⟨x, t⟩
  rcases hp with h | h
  · simp only at h; subst h
    rcases t with t | _
    · exact (congrArg (s.inl.hom.hom.f n) (smash_mk_left _ _ _)).trans (s.inl.hom.hom.f_base n)
    · exact s.inr.hom.hom.f_base n
  · simp only at h; subst h
    exact (congrArg (fun φ => φ.hom.hom.f n x) s.condition).trans (s.inr.hom.hom.f_base n)

/-- `wedgeDescFun` is continuous (`X × (I ⊔ {s}) ≅ X × I ⊔ X × {s}`). -/
theorem continuous_wedgeDescFun (s : PushoutCocone sphereI0 zeroMap) (n : ℕ) :
    Continuous (wedgeDescFun s n) := by
  have h : wedgeDescFun s n = Sum.elim
      (fun q : sphereGSpectrum.obj.V.X n × ULift unitInterval =>
        s.inl.hom.hom.f n (SmashProduct.mk _ _ q.1 (Sum.inl q.2)))
      (fun q : sphereGSpectrum.obj.V.X n × PUnit.{1} => s.inr.hom.hom.f n q.1) ∘
        (Homeomorph.prodSumDistrib : _ × (ULift unitInterval ⊕ PUnit.{1}) ≃ₜ _) :=
    funext fun ⟨x, t⟩ => by rcases t with _ | _ <;> rfl
  rw [h]
  exact (Continuous.sumElim ((s.inl.hom.hom.continuous_f n).comp (continuous_quot_mk.comp
    (continuous_fst.prodMk (continuous_inl.comp continuous_snd))))
    ((s.inr.hom.hom.continuous_f n).comp continuous_fst)).comp (Homeomorph.continuous _)

/-- The map out of `S ∧ (I ∨ S⁰)` induced by a cocone. -/
def wedgeDesc (s : PushoutCocone sphereI0 zeroMap) :
    tensorObj sphereGSpectrum wedgeK ⟶ s.pt :=
  ObjectProperty.homMk
    { hom :=
        { f n := Quot.lift (wedgeDescFun s n) fun p q ⟨hp, hq⟩ =>
            (wedgeDescFun_base s n p hp).trans (wedgeDescFun_base s n q hq).symm
          continuous_f n := continuous_quot_lift _ (continuous_wedgeDescFun s n)
          f_base n := wedgeDescFun_base s n _ (Or.inl rfl)
          f_act n B z := by
            rcases z with ⟨x, t | _⟩
            · exact s.inl.hom.hom.f_act n B (SmashProduct.mk _ _ x (Sum.inl t))
            · exact s.inr.hom.hom.f_act n B x
          f_σ n m k h z v := by
            rcases z with ⟨x, t | _⟩
            · exact s.inl.hom.hom.f_σ n m k h (SmashProduct.mk _ _ x (Sum.inl t)) v
            · exact s.inr.hom.hom.f_σ n m k h x v }
      comm g := spectrumHom_ext (funext fun n => funext fun z => by
        rcases z with ⟨x, t | _⟩
        · exact congrArg (fun u => u.f n (SmashProduct.mk _ _ x (Sum.inl t))) (s.inl.hom.comm g)
        · exact congrArg (fun u => u.f n x) (s.inr.hom.comm g)) }

/-- The square of the cylinder commutes: `S ∧ {0}` and `0(S)` both go to the basepoint. -/
theorem wedge_w : sphereI0 ≫ tensorHom (𝟙 _) toWedge =
    zeroMap ≫ ((smashUnit ℤˣ).inv.app _ ≫ tensorHom (𝟙 _) sToWedge) :=
  gHom_ext fun _ _ => (smash_mk_right _ _ _).trans (smash_mk_left _ _ _).symm

/-- Model: the mapping cylinder of the zero map `0 : S → S` (target `S`, not a point) of the
sphere `C₂`-spectrum for the smash tensor `smashT`: the pushout `(S ∧ I₊) ∪_S S = S ∧ (I ∨ S⁰)`,
computed (`PushoutCocone.IsColimit.mk`); `inl` is `S ∧ (I₊ → I ∨ S⁰)`, `j` is `x ↦ x ∧ s`. -/
def wedgeCylinder : MappingCylinder (smashT ℤˣ) (smashUnit ℤˣ) zeroMap where
  pt := tensorObj sphereGSpectrum wedgeK
  inl := tensorHom (𝟙 _) toWedge
  j := (smashUnit ℤˣ).inv.app _ ≫ tensorHom (𝟙 _) sToWedge
  isPushout := IsPushout.of_isColimit (PushoutCocone.IsColimit.mk wedge_w wedgeDesc
    (fun s => gHom_ext fun n z => by
      rcases z with ⟨x, t | ⟨⟩⟩
      · rfl
      · exact (wedgeDescFun_base s n (x, _) (Or.inr rfl)).trans ((congrArg (s.inl.hom.hom.f n)
          (smash_mk_right _ _ x)).trans (s.inl.hom.hom.f_base n)).symm)
    (fun s => gHom_ext fun _ _ => rfl)
    (fun s m h₁ h₂ => gHom_ext fun n z => by
      rcases z with ⟨x, t | ⟨⟩⟩
      · exact congrArg (fun φ => φ.hom.hom.f n (SmashProduct.mk _ _ x (Sum.inl t))) h₁
      · exact congrArg (fun φ => φ.hom.hom.f n x) h₂))

/-- The end coordinate on `S⁰ ∧ (I ∨ S⁰)`: `x ∧ t ↦ t`, `x ∧ s ↦ 0` (`0` at the basepoint). -/
def wedgeVal : (tensorObj sphereGSpectrum wedgeK).obj.V.X 0 → ℝ :=
  Quot.lift (fun p => p.1.elim 0 fun _ => Sum.elim (fun t : ULift unitInterval =>
      ((ULift.down t : unitInterval) : ℝ)) (fun _ => 0) (p.2 : ULift unitInterval ⊕ PUnit))
    fun p q ⟨hp, hq⟩ => by
    have h : ∀ r : OnePoint (Fin 0 → ℝ) × wedgeK.right.obj.V, (r.1 = ∞ ∨ r.2 = pt wedgeK) →
        r.1.elim 0 (fun _ => Sum.elim (fun t : ULift unitInterval =>
          ((ULift.down t : unitInterval) : ℝ)) (fun _ => 0) (r.2 : ULift unitInterval ⊕ PUnit))
          = 0 := by
      rintro ⟨x, t⟩ (h | h)
      · simp only at h; subst h; rfl
      · simp only at h; subst h; induction x using OnePoint.rec <;> rfl
    exact (h p hp).trans (h q hq).symm

/-- The cylinder ends differ: `k ≠ l ≫ j` (`k` is the free end `a ↦ a ∧ 1`, `l ≫ j = 0`), already
at level `0`. -/
theorem wedgeCylinder_k_ne : wedgeCylinder.k ≠ zeroMap ≫ wedgeCylinder.j := by
  intro h
  have := congrArg (fun φ : sphereGSpectrum ⟶ wedgeCylinder.pt =>
    wedgeVal (φ.hom.hom.f 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) h
  change ((1 : unitInterval) : ℝ) = 0 at this
  norm_num at this

end Wedge

section SphereCone
open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

/-- `E → CE = E ∧ (I, 1)` for `E = S`, `x ↦ x ∧ 0`. -/
abbrev sphereCone : sphereGSpectrum ⟶ tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)) :=
  (smashUnit ℤˣ).inv.app sphereGSpectrum ≫
    ((smashT ℤˣ).functor.obj sphereGSpectrum).map (zeroToInterval ℤˣ)

/-- `i₀ : CE → CE ∧ I₊` for `E = S`, `c ↦ c ∧ 0`. -/
abbrev coneI0 : tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)) ⟶
    tensorObj (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)))
      (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval)))) :=
  (smashUnit ℤˣ).inv.app _ ≫ ((smashT ℤˣ).functor.obj _).map (addBasepoint.map (cylinderEnd ℤˣ 0))

/-- The cone coordinate on `S⁰ ∧ (I, 1)`: `x ∧ t ↦ 1 - t` (`0` at the basepoint). -/
def coneVal : (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1))).obj.V.X 0 → ℝ :=
  Quot.lift (fun p => p.1.elim 0 fun _ => 1 - ((ULift.down p.2 : unitInterval) : ℝ))
    fun p q ⟨hp, hq⟩ => by
    have h : ∀ r : OnePoint (Fin 0 → ℝ) × (Under.mk (cylinderEnd ℤˣ 1)).right.obj.V,
        (r.1 = ∞ ∨ r.2 = pt (Under.mk (cylinderEnd ℤˣ 1))) →
          r.1.elim 0 (fun _ => 1 - ((ULift.down r.2 : unitInterval) : ℝ)) = 0 := by
      rintro ⟨x, t⟩ (h | h)
      · simp only at h; subst h; rfl
      · simp only at h; subst h
        induction x using OnePoint.rec
        · rfl
        · show (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0
          simp
    exact (h p hp).trans (h q hq).symm

/-- The cylinder coordinate on `(S⁰ ∧ (I, 1)) ∧ I₊`: `c ∧ t ↦ coneVal c · t`. -/
def cylVal : (tensorObj (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)))
    (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval))))).obj.V.X 0 → ℝ :=
  Quot.lift (fun p => coneVal p.1 * Sum.elim (fun t : ULift unitInterval =>
      ((ULift.down t : unitInterval) : ℝ)) (fun _ => 0) (p.2 : ULift unitInterval ⊕ PUnit))
    fun p q ⟨hp, hq⟩ => by
    have h : ∀ r : (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1))).obj.V.X 0 ×
        (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval)))).right.obj.V,
        (r.1 = (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1))).obj.V.base 0 ∨
          r.2 = pt (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval))))) →
        coneVal r.1 * Sum.elim (fun t : ULift unitInterval => ((ULift.down t : unitInterval) : ℝ))
          (fun _ => 0) (r.2 : ULift unitInterval ⊕ PUnit) = 0 := by
      rintro ⟨c, t⟩ (h | h)
      · simp only at h; subst h; exact zero_mul _
      · simp only at h; subst h; exact mul_zero _
    exact (h p hp).trans (h q hq).symm

/-- `½ ∈ I`. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `0 ∧ ½` of `S⁰ ∧ (I, 1)`. -/
def halfPt : (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1))).obj.V.X 0 :=
  SmashProduct.mk _ _ ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) (ULift.up half)

/-- `E → CE` is not an isomorphism for `E = S` at `smashT`: the point `0 ∧ ½` of `S⁰ ∧ (I, 1)` is
not in the image of level `0`. -/
theorem not_isIso_sphereCone : ¬ IsIso sphereCone := by
  intro _
  have key : ∀ z : OnePoint (Fin 0 → ℝ),
      coneVal (sphereCone.hom.hom.f 0 z) = 0 ∨ coneVal (sphereCone.hom.hom.f 0 z) = 1 := by
    intro z
    induction z using OnePoint.rec
    · exact Or.inl rfl
    · right
      show (1 : ℝ) - ((0 : unitInterval) : ℝ) = 1
      simp
  have h := congrArg (fun φ : tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)) ⟶
    tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)) => coneVal (φ.hom.hom.f 0 halfPt))
    (IsIso.inv_hom_id sphereCone)
  change coneVal (sphereCone.hom.hom.f 0 ((inv sphereCone).hom.hom.f 0 halfPt)) = 1 - 1 / 2 at h
  rcases key ((inv sphereCone).hom.hom.f 0 halfPt) with h' | h' <;> rw [h'] at h <;> norm_num at h

/-- `i₀ : CE → CE ∧ I₊` is not an isomorphism for `E = S` at `smashT`: `(0 ∧ ½) ∧ ½` is not in
the image of level `0`. -/
theorem not_isIso_coneI0 : ¬ IsIso coneI0 := by
  intro _
  have key : ∀ c, cylVal (coneI0.hom.hom.f 0 c) = 0 := fun c => by
    show coneVal c * ((0 : unitInterval) : ℝ) = 0
    simp
  let y : (tensorObj (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)))
      (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval))))).obj.V.X 0 :=
    SmashProduct.mk _ _ halfPt (Sum.inl (ULift.up half))
  have h := congrArg (fun φ : tensorObj (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)))
      (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval)))) ⟶
    tensorObj (tensorObj sphereGSpectrum (Under.mk (cylinderEnd ℤˣ 1)))
      (addBasepoint.obj (trivial ℤˣ (TopCat.of (ULift unitInterval)))) =>
    cylVal (φ.hom.hom.f 0 y)) (IsIso.inv_hom_id coneI0)
  change cylVal (coneI0.hom.hom.f 0 ((inv coneI0).hom.hom.f 0 y)) = (1 - 1 / 2) * (1 / 2) at h
  rw [key] at h
  norm_num at h

/-- Value on the model: at `smashT`, `smashUnit` and the sphere class `{S}`, no generating
q-cofibration `E → CE` is an isomorphism. -/
theorem not_isIso_of_generatingQCofibrationsOf_sphere {X Y : OrthogonalGSpectrum.{0} ℤˣ}
    (f : X ⟶ Y) (hf : generatingQCofibrationsOf (smashT ℤˣ).functor (smashUnit ℤˣ)
      (· = sphereGSpectrum) f) : ¬ IsIso f := by
  rcases hf with ⟨⟨E, hE⟩⟩
  subst hE
  exact not_isIso_sphereCone

/-- Value on the model: at `smashT`, `smashUnit` and the sphere class `{S}`, no generating acyclic
q-cofibration `i₀ : CE → CE ∧ I₊` is an isomorphism. -/
theorem not_isIso_of_generatingAcyclicQCofibrationsOf_sphere {X Y : OrthogonalGSpectrum.{0} ℤˣ}
    (f : X ⟶ Y) (hf : generatingAcyclicQCofibrationsOf (smashT ℤˣ).functor (smashUnit ℤˣ)
      (· = sphereGSpectrum) f) : ¬ IsIso f := by
  rcases hf with ⟨⟨E, hE⟩⟩
  subst hE
  exact not_isIso_coneI0

end SphereCone

end OrthogonalGSpectrum.ModelStructureSanity

namespace ContAction.Based.ModelStructureSanity

variable {G : Type} [Group G] [TopologicalSpace G] {C : Type*} [Category C]
  (tensor : C ⥤ Based G ⥤ C) (ε : tensor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 C)
  [∀ X, PreservesColimit (Functor.empty.{0} (Based G)) (tensor.obj X)]

/-- `S⁰ → I` sends the non-base point to `0` (and is Mathlib's `Under.homMk` of it). -/
theorem zeroToInterval_inl :
    zeroToInterval G = Under.homMk (zeroToInterval G).right (Under.w _) ∧
      (zeroToInterval G).right.hom.hom.hom (Sum.inl PUnit.unit) = ULift.up 0 :=
  ⟨Under.UnderMorphism.ext rfl, rfl⟩

/-- `S⁰ → I` sends the basepoint to the basepoint `1`. -/
theorem zeroToInterval_inr :
    (zeroToInterval G).right.hom.hom.hom (Sum.inr PUnit.unit) = ULift.up 1 := rfl

/-- Agreement: the generating q-cofibrations are Mathlib's `ofHoms` of the cone inclusions. -/
theorem generatingQCofibrationsOf_eq (S : ObjectProperty C) :
    generatingQCofibrationsOf tensor ε S = MorphismProperty.ofHoms fun E : S.FullSubcategory =>
      ε.inv.app E.obj ≫ (tensor.obj E.obj).map (zeroToInterval G) := rfl

/-- `E → CE` is a generating q-cofibration for a sphere `E`. -/
theorem generatingQCofibrationsOf_mem (S : ObjectProperty C) (E : C) (hE : S E) :
    generatingQCofibrationsOf tensor ε S (ε.inv.app E ≫ (tensor.obj E).map (zeroToInterval G)) :=
  MorphismProperty.ofHoms.mk (⟨E, hE⟩ : S.FullSubcategory)

/-- Degenerate: no sphere objects, no generating q-cofibrations. -/
theorem not_generatingQCofibrationsOf_bot {X Y : C} (f : X ⟶ Y) :
    ¬ generatingQCofibrationsOf tensor ε ⊥ f := fun ⟨E⟩ => E.property

/-- Agreement: the generating acyclic q-cofibrations are Mathlib's `ofHoms` of `i₀ : CE → CE ∧ I₊`.
-/
theorem generatingAcyclicQCofibrationsOf_eq (S : ObjectProperty C) :
    generatingAcyclicQCofibrationsOf tensor ε S =
      MorphismProperty.ofHoms fun E : S.FullSubcategory =>
        ε.inv.app ((tensor.obj E.obj).obj (Under.mk (cylinderEnd G 1))) ≫
          (tensor.obj _).map (addBasepoint.map (cylinderEnd G 0)) := rfl

/-- `i₀ : CE → CE ∧ I₊` is a generating acyclic q-cofibration for a sphere `E`. -/
theorem generatingAcyclicQCofibrationsOf_mem (S : ObjectProperty C) (E : C) (hE : S E) :
    generatingAcyclicQCofibrationsOf tensor ε S
      (ε.inv.app ((tensor.obj E).obj (Under.mk (cylinderEnd G 1))) ≫
        (tensor.obj _).map (addBasepoint.map (cylinderEnd G 0))) :=
  MorphismProperty.ofHoms.mk (⟨E, hE⟩ : S.FullSubcategory)

/-- Degenerate: no sphere objects, no generating acyclic q-cofibrations. -/
theorem not_generatingAcyclicQCofibrationsOf_bot {X Y : C} (f : X ⟶ Y) :
    ¬ generatingAcyclicQCofibrationsOf tensor ε ⊥ f := fun ⟨E⟩ => E.property

end ContAction.Based.ModelStructureSanity

namespace CoordinateFree.GPrespectrum.ModelStructureSanity

universe w u v
variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G)
  (T : 𝒰.indexingSet)

/-- Agreement: in degree `k ≥ 0`, `π^H_k(X)` is the class group on the frame `(T, k)`. -/
theorem stableHomotopyGroup_natCast (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (k : ℕ)
    (hq : Module.finrank ℝ T.1 = (-(k : ℤ)).toNat) :
    X.stableHomotopyGroup H k T hT hq = X.homotopyGroup H T k := rfl

/-- Agreement: in degree `-(k + 1) < 0`, `π^H_{-(k+1)}(X) = colim π^H_0(Ω^{W - T} X_W)`, the
frame `(T, 0)` with `dim T = k + 1`. -/
theorem stableHomotopyGroup_negSucc (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (k : ℕ)
    (hq : Module.finrank ℝ T.1 = (-Int.negSucc k).toNat) :
    X.stableHomotopyGroup H (Int.negSucc k) T hT hq = X.homotopyGroup H T 0 := rfl

/-- The sum on `π^H_{n+1}(X)` is the sum of `homotopyGroup` on the frame `(T, n + 1)`. -/
theorem stableHomotopyGroup_add (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (n : ℕ)
    (hq : Module.finrank ℝ T.1 = (-((n + 1 : ℕ) : ℤ)).toNat)
    (a b : X.stableHomotopyGroup H ((n + 1 : ℕ) : ℤ) T hT hq) :
    a + b = ((a : X.homotopyGroup H T (n + 1)) + b : X.homotopyGroup H T (n + 1)) := rfl

/-- Degenerate: for a levelwise-point `G`-prespectrum, `π^H_q` has at most one element, every
`q ∈ ℤ`. -/
theorem stableHomotopyGroup_subsingleton (hX : ∀ W, Subsingleton (X.space W)) (q : ℤ)
    (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (hq : Module.finrank ℝ T.1 = (-q).toNat) :
    Subsingleton (X.stableHomotopyGroup H q T hT hq) :=
  StableClasses.subsingleton hX

/-- The group structure is found at a literal degree: `π^H_2` is abelian, its sum that of
`homotopyGroup` on the frame `(T, 2)`. -/
theorem stableHomotopyGroup_two_add_comm (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (hq : Module.finrank ℝ T.1 = (-(2 : ℤ)).toNat) (a b : X.stableHomotopyGroup H 2 T hT hq) :
    a + b = ((b : X.homotopyGroup H T 2) + a : X.homotopyGroup H T 2) :=
  add_comm a b

/-- The group structure reaches the negative degrees: `π^H_{-1}` is abelian, its sum that of
`homotopyGroup` on the frame `(T, 0)` (`dim T = 1`), found at the literal degree `-1`. -/
theorem stableHomotopyGroup_neg_one_add_comm (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (hq : Module.finrank ℝ T.1 = (-(-1 : ℤ)).toNat) (a b : X.stableHomotopyGroup H (-1) T hT hq) :
    a + b = ((b : X.homotopyGroup H T 0) + a : X.homotopyGroup H T 0) :=
  add_comm a b

variable {X} {Y Z : GPrespectrum.{w, u, v} 𝒰}

/-- Degenerate: every map between levelwise-point `G`-prespectra is a `π∗`-isomorphism. -/
theorem piStarIsomorphisms_of_subsingleton (f : X ⟶ Y) (hX : ∀ W, Subsingleton (X.space W))
    (hY : ∀ W, Subsingleton (Y.space W)) : piStarIsomorphisms f := fun H _ q T hT hq => by
  exact ⟨fun a b _ => (stableHomotopyGroup_subsingleton X H T hX q hT hq).elim a b,
    fun b => ⟨(StableRep.const X H T _ _ T le_rfl).cls,
      (stableHomotopyGroup_subsingleton Y H T hY q hT hq).elim _ b⟩⟩

/-- A map of `G`-prespectra is additive on `π^H_{n+1}`. -/
theorem stableHomotopyGroup_map_add (f : X ⟶ Y) (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (n : ℕ)
    (hq : Module.finrank ℝ T.1 = (-((n + 1 : ℕ) : ℤ)).toNat)
    (a b : X.stableHomotopyGroup H ((n + 1 : ℕ) : ℤ) T hT hq) :
    (show Y.stableHomotopyGroup H ((n + 1 : ℕ) : ℤ) T hT hq from StableClasses.map f (a + b)) =
      (show Y.stableHomotopyGroup H ((n + 1 : ℕ) : ℤ) T hT hq from StableClasses.map f a) +
        (show Y.stableHomotopyGroup H ((n + 1 : ℕ) : ℤ) T hT hq from StableClasses.map f b) :=
  StableClasses.map_add f a b

/-- `f_*` on `π^H_q` of a composite is the composite. -/
theorem stableClasses_map_comp_fun (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℤ)
    (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (hq : Module.finrank ℝ T.1 = (-q).toNat) :
    (StableClasses.map (f ≫ g) :
      X.stableHomotopyGroup H q T hT hq → Z.stableHomotopyGroup H q T hT hq) =
      StableClasses.map g ∘ StableClasses.map f :=
  funext fun c => StableClasses.map_comp f g c

variable (X) in
/-- Identities are `π∗`-isomorphisms. -/
theorem piStarIsomorphisms_id : piStarIsomorphisms (𝟙 X) := fun H _ q T hT hq => by
  convert Function.bijective_id
  funext c
  exact StableClasses.map_id c

/-- Isomorphisms are `π∗`-isomorphisms. -/
theorem piStarIsomorphisms_of_isIso (f : X ⟶ Y) [IsIso f] : piStarIsomorphisms f :=
  fun H _ q T hT hq => Function.bijective_iff_has_inverse.2
    ⟨(StableClasses.map (inv f) :
        Y.stableHomotopyGroup H q T hT hq → X.stableHomotopyGroup H q T hT hq),
      fun c => by rw [← StableClasses.map_comp, IsIso.hom_inv_id, StableClasses.map_id],
      fun c => by rw [← StableClasses.map_comp, IsIso.inv_hom_id, StableClasses.map_id]⟩

/-- `π∗`-isomorphisms compose. -/
theorem piStarIsomorphisms_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : piStarIsomorphisms f)
    (hg : piStarIsomorphisms g) : piStarIsomorphisms (f ≫ g) := fun H hH q T hT hq => by
  rw [stableClasses_map_comp_fun H T f g q hT hq]
  exact (hg H hH q T hT hq).comp (hf H hH q T hT hq)

/-- Two out of three: if `f` and `f ≫ g` are `π∗`-isomorphisms, so is `g`. -/
theorem piStarIsomorphisms_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : piStarIsomorphisms f)
    (hfg : piStarIsomorphisms (f ≫ g)) : piStarIsomorphisms g := fun H hH q T hT hq => by
  have h := hfg H hH q T hT hq
  rw [stableClasses_map_comp_fun H T f g q hT hq] at h
  exact (Function.Bijective.of_comp_iff _ (hf H hH q T hT hq)).1 h

end CoordinateFree.GPrespectrum.ModelStructureSanity

namespace OrthogonalGSpectrum.ModelStructureSanity

variable {G U : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (F : PrespectrumForget 𝒰)
  {X Y Z : OrthogonalGSpectrum.{0} G}

/-- Agreement: `f` is a `π∗`-isomorphism iff its underlying map of `G`-prespectra is (Mathlib's
`inverseImage`). -/
theorem piStarIsomorphisms_iff (f : X ⟶ Y) :
    OrthogonalGSpectrum.piStarIsomorphisms F f ↔
      MorphismProperty.inverseImage GPrespectrum.piStarIsomorphisms F.functor f := Iff.rfl

variable (X) in
/-- Identities of orthogonal `G`-spectra are `π∗`-isomorphisms. -/
theorem orth_piStarIsomorphisms_id : OrthogonalGSpectrum.piStarIsomorphisms F (𝟙 X) := by
  change GPrespectrum.piStarIsomorphisms (F.functor.map (𝟙 X))
  rw [F.functor.map_id]
  exact GPrespectrum.ModelStructureSanity.piStarIsomorphisms_id _

/-- Isomorphisms of orthogonal `G`-spectra are `π∗`-isomorphisms. -/
theorem orth_piStarIsomorphisms_of_isIso (f : X ⟶ Y) [IsIso f] :
    OrthogonalGSpectrum.piStarIsomorphisms F f := by
  change GPrespectrum.piStarIsomorphisms (F.functor.map f)
  exact GPrespectrum.ModelStructureSanity.piStarIsomorphisms_of_isIso _

/-- Degenerate: a map of orthogonal `G`-spectra whose underlying `G`-prespectra are levelwise
points is a `π∗`-isomorphism. -/
theorem orth_piStarIsomorphisms_of_subsingleton (f : X ⟶ Y)
    (hX : ∀ W, Subsingleton ((F.functor.obj X).space W))
    (hY : ∀ W, Subsingleton ((F.functor.obj Y).space W)) :
    OrthogonalGSpectrum.piStarIsomorphisms F f :=
  GPrespectrum.ModelStructureSanity.piStarIsomorphisms_of_subsingleton _ hX hY

/-- `π∗`-isomorphisms of orthogonal `G`-spectra compose. -/
theorem orth_piStarIsomorphisms_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : OrthogonalGSpectrum.piStarIsomorphisms F f)
    (hg : OrthogonalGSpectrum.piStarIsomorphisms F g) :
    OrthogonalGSpectrum.piStarIsomorphisms F (f ≫ g) := by
  change GPrespectrum.piStarIsomorphisms (F.functor.map (f ≫ g))
  rw [F.functor.map_comp]
  exact GPrespectrum.ModelStructureSanity.piStarIsomorphisms_comp hf hg

end OrthogonalGSpectrum.ModelStructureSanity

