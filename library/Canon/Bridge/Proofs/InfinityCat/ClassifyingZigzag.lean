import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.RelativeCategoryLocalization
import Canon.InfinityCat.GammaClassifyingDiagram

/-!
# Diagrams of quasicategories with weakly equivalent classifying diagrams

Let `P` and `P'` be diagrams of quasicategories whose classifying diagrams are joined by natural
levelwise weak equivalences `P ⟶ B ⟵ S ⟶ B' ⟵ P'` of simplicial spaces.  Then the quasicategories
`P m` and `P' m` are equivalent, by equivalences that commute with the maps of the diagrams up to
natural equivalence.

## Main results

* `InfinityCat.exists_equivalences_of_classifyingDiagram`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open Canon (mapSpace IsInjectivelyFibrant IsLevelwiseWeakEquivalence)

noncomputable section

namespace InfinityCat

variable {J : Type} [SmallCategory J] {𝒥 : Type v} [Category 𝒥] {X Y Z : J ⥤ SSet.{u}}

/-- The homotopy class of a map of diagrams of spaces. -/
private abbrev homClass (f : X ⟶ Z) : SSet.π₀ (mapSpace X Z) :=
  SSet.π₀.mk (mapSpace.ofHom f)

/-- Homotopic maps have homotopic composites with a map before them. -/
private theorem homClass_comp_left (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : homClass g = homClass g') :
    homClass (f ≫ g) = homClass (f ≫ g') := by
  simpa only [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] using
    congrArg (SSet.mapπ₀ (mapSpace.precomp f Z)) h

/-- Homotopic maps have homotopic composites with a map after them. -/
private theorem homClass_comp_right {f f' : X ⟶ Y} (h : homClass f = homClass f') (g : Y ⟶ Z) :
    homClass (f ≫ g) = homClass (f' ≫ g) := by
  have key : ∀ f : X ⟶ Y, (mapSpace.postcomp X g).app _ (mapSpace.ofHom f) =
      mapSpace.ofHom (f ≫ g) := fun f =>
    NatTrans.ext (funext fun j => Category.assoc _ (f.app j) (g.app j))
  simpa only [SSet.mapπ₀_mk, key] using congrArg (SSet.mapπ₀ (mapSpace.postcomp X g)) h

/-- Maps into an injectively fibrant diagram extend along levelwise weak equivalences, up to
homotopy. -/
private theorem exists_homClass_comp_eq {w : X ⟶ Y} (hw : IsLevelwiseWeakEquivalence w)
    (hZ : IsInjectivelyFibrant Z) (f : X ⟶ Z) : ∃ g : Y ⟶ Z, homClass (w ≫ g) = homClass f := by
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise hw hZ).bijective_mapπ₀.2
    (homClass f)
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective v
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  exact ⟨g, hc⟩

/-- The extensions are unique up to homotopy. -/
private theorem homClass_eq_of_comp {w : X ⟶ Y} (hw : IsLevelwiseWeakEquivalence w)
    (hZ : IsInjectivelyFibrant Z) {g g' : Y ⟶ Z} (h : homClass (w ≫ g) = homClass (w ≫ g')) :
    homClass g = homClass g' := by
  refine (mapSpace.isWeakEquivalence_precomp_of_levelwise hw hZ).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  exact h

/-- Let natural levelwise weak equivalences `S ⟶ B ⟵ Y` of families of diagrams of spaces be given,
the diagrams `Y m` being injectively fibrant.  Then there are levelwise weak equivalences
`S m ⟶ Y m` that are natural up to homotopy. -/
private theorem exists_levelwise_homClass_natural {S B Y : 𝒥 ⥤ J ⥤ SSet.{u}} (i : S ⟶ B)
    (j : Y ⟶ B) (hi : ∀ m, IsLevelwiseWeakEquivalence (i.app m))
    (hj : ∀ m, IsLevelwiseWeakEquivalence (j.app m)) (hY : ∀ m, IsInjectivelyFibrant (Y.obj m)) :
    ∃ s : ∀ m, S.obj m ⟶ Y.obj m, (∀ m, IsLevelwiseWeakEquivalence (s m)) ∧
      ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), homClass (S.map f ≫ s m') = homClass (s m ≫ Y.map f) := by
  choose r hr using fun m => exists_homClass_comp_eq (hj m) (hY m) (𝟙 (Y.obj m))
  have hrw : ∀ m, IsLevelwiseWeakEquivalence (r m) := fun m k =>
    (Canon.IsWeakEquivalence.comp_iff_right (hj m k)).1
      ((Canon.IsWeakEquivalence.id _).congr_isHomotopic
        (mapSpace.isHomotopic_app_of_π₀_eq (hY m) (hr m) k).symm)
  refine ⟨fun m => i.app m ≫ r m, fun m k => (hi m k).comp (hrw m k), fun m m' f => ?_⟩
  have h : homClass (B.map f ≫ r m') = homClass (r m ≫ Y.map f) := by
    refine homClass_eq_of_comp (hj m) (hY m') ?_
    rw [← Category.assoc, ← Category.assoc, ← j.naturality, Category.assoc]
    refine (homClass_comp_left (Y.map f) (hr m')).trans ?_
    rw [Category.comp_id]
    exact ((homClass_comp_right (hr m) (Y.map f)).trans
      (congrArg homClass (Category.id_comp _))).symm
  rw [← Category.assoc, i.naturality, Category.assoc, Category.assoc]
  exact homClass_comp_left (i.app m) h

/-- Families of levelwise weak equivalences `S m ⟶ Y m` and `S m ⟶ Y' m` to injectively fibrant
diagrams that are natural up to homotopy give homotopy equivalences `Y m ⟶ Y' m` that are natural
up to homotopy. -/
private theorem exists_homClass_inverse_natural {S Y Y' : 𝒥 ⥤ J ⥤ SSet.{u}}
    (hY : ∀ m, IsInjectivelyFibrant (Y.obj m)) (hY' : ∀ m, IsInjectivelyFibrant (Y'.obj m))
    {s : ∀ m, S.obj m ⟶ Y.obj m} (hs : ∀ m, IsLevelwiseWeakEquivalence (s m))
    (nat : ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), homClass (S.map f ≫ s m') = homClass (s m ≫ Y.map f))
    {s' : ∀ m, S.obj m ⟶ Y'.obj m} (hs' : ∀ m, IsLevelwiseWeakEquivalence (s' m))
    (nat' : ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), homClass (S.map f ≫ s' m') = homClass (s' m ≫ Y'.map f)) :
    ∃ (φ : ∀ m, Y.obj m ⟶ Y'.obj m) (ψ : ∀ m, Y'.obj m ⟶ Y.obj m),
      (∀ m, homClass (φ m ≫ ψ m) = homClass (𝟙 _) ∧ homClass (ψ m ≫ φ m) = homClass (𝟙 _)) ∧
      ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), homClass (Y.map f ≫ φ m') = homClass (φ m ≫ Y'.map f) := by
  choose φ hφ using fun m => exists_homClass_comp_eq (hs m) (hY' m) (s' m)
  choose ψ hψ using fun m => exists_homClass_comp_eq (hs' m) (hY m) (s m)
  refine ⟨φ, ψ, fun m => ⟨homClass_eq_of_comp (hs m) (hY m) ?_,
    homClass_eq_of_comp (hs' m) (hY' m) ?_⟩, fun m m' f => homClass_eq_of_comp (hs m) (hY' m') ?_⟩
  · rw [← Category.assoc, Category.comp_id]
    exact (homClass_comp_right (hφ m) (ψ m)).trans (hψ m)
  · rw [← Category.assoc, Category.comp_id]
    exact (homClass_comp_right (hψ m) (φ m)).trans (hφ m)
  · rw [← Category.assoc, ← Category.assoc]
    refine (homClass_comp_right (nat f).symm (φ m')).trans ?_
    rw [Category.assoc]
    exact ((homClass_comp_left (S.map f) (hφ m')).trans (nat' f)).trans
      (homClass_comp_right (hφ m) (Y'.map f)).symm

/-- A map from the simplices, as vertices, into a classifying diagram consists of the simplices of
the map under it. -/
theorem rowZeroMap_diagonalMap_classifyingRow {A V : SSet.{u}}
    (h : rowZero A ⟶ classifyingDiagram V) :
    rowZeroMap (diagonalMap h) ≫ classifyingRow V = h := by
  refine NatTrans.ext (funext fun m => ?_)
  refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι).1 ?_
  let U := uncurry (h.app m ≫ (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι)
  have hU : SSet.stdSimplex.{u}.obj m.unop ◁
      (h.app m ≫ (core ((ihom (SSet.stdSimplex.{u}.obj m.unop)).obj V)).ι) ≫
        evalSimplex m.unop V = U := by
    rw [evalSimplex, ← uncurry_natural_left, Category.comp_id]
  refine uncurry_injective ?_
  show uncurry ((rowZeroMap (diagonalMap h)).app m ≫ curry (rowEval V m)) = U
  rw [uncurry_natural_left, uncurry_curry]
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
  let θ : m ⟶ l := (stdSimplex.objEquiv p.1).op
  let a : (SSet.stdSimplex.{u}.obj m.unop ⊗ (rowZero A).obj m).obj m := idSimplex m p.2
  have hp : (SSet.stdSimplex.{u}.obj m.unop ⊗ (rowZero A).obj m).map θ a = p :=
    Prod.ext (stdSimplex.objEquiv.injective (by ext j : 3; rfl)) rfl
  show V.map θ (diagonalValue m ((h.app m).app m p.2)) = U.app l p
  rw [← hp, NatTrans.naturality_apply]
  exact congrArg (V.map θ) (ConcreteCategory.congr_hom (NatTrans.congr_app hU m) a)

/-- The map of simplicial sets under a map of classifying diagrams. -/
private def mapUnder {E V : SSet.{u}} (h : classifyingDiagram E ⟶ classifyingDiagram V) : E ⟶ V :=
  diagonalMap (classifyingRow E ≫ h)

/-- The map under a map given by a map of simplicial sets. -/
private theorem mapUnder_classifyingDiagramMap {E V : SSet.{u}} (φ : E ⟶ V) :
    mapUnder (classifyingDiagramMap φ) = φ := by
  rw [mapUnder, classifyingRow_naturality, diagonalMap_rowZeroMap_classifyingRow]

/-- The map under the identity. -/
private theorem mapUnder_id (E : SSet.{u}) : mapUnder (𝟙 (classifyingDiagram E)) = 𝟙 E := by
  rw [mapUnder, Category.comp_id]
  exact diagonalMap_rowZeroMap_classifyingRow (𝟙 E)

/-- The map under a composite. -/
private theorem mapUnder_comp {E V W : SSet.{u}} (h : classifyingDiagram E ⟶ classifyingDiagram V)
    (k : classifyingDiagram V ⟶ classifyingDiagram W) :
    mapUnder (h ≫ k) = mapUnder h ≫ mapUnder k := by
  rw [mapUnder, ← Category.assoc, ← rowZeroMap_diagonalMap_classifyingRow (classifyingRow E ≫ h),
    Category.assoc, diagonalMap_rowZeroMap]
  rfl

/-- Homotopic maps of classifying diagrams have naturally equivalent maps under them. -/
private theorem areNaturallyEquivalent_mapUnder {E V : SSet.{u}} [Quasicategory V]
    {h h' : classifyingDiagram E ⟶ classifyingDiagram V} (hh : homClass h = homClass h') :
    AreNaturallyEquivalent (mapUnder h) (mapUnder h') := by
  obtain ⟨H, H₀, H₁⟩ := mapSpace.exists_homotopy_of_π₀_eq isInjectivelyFibrant_classifyingDiagram hh
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (classifyingRow E) (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j => ?_) fun j => ?_
  · show ι₀ ≫ (classifyingRow E).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    rfl
  · show ι₁ ≫ (classifyingRow E).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    rfl

/-- **Diagrams of quasicategories with weakly equivalent classifying diagrams are equivalent.**
Let `P` and `P'` be diagrams of quasicategories whose classifying diagrams are joined by natural
levelwise weak equivalences `P ⟶ B ⟵ S ⟶ B' ⟵ P'`.  Then there are equivalences `P m ⟶ P' m` that
commute with the maps of the diagrams up to natural equivalence. -/
theorem exists_equivalences_of_classifyingDiagram {P P' : 𝒥 ⥤ SSet.{u}}
    (hP : ∀ m, Quasicategory (P.obj m)) (hP' : ∀ m, Quasicategory (P'.obj m))
    {S B B' : 𝒥 ⥤ HigherCat.NUpleSimplicialSpace.{u} 1} (i : S ⟶ B)
    (j : P ⋙ classifyingSegalSpace ⟶ B) (i' : S ⟶ B') (j' : P' ⋙ classifyingSegalSpace ⟶ B')
    (hi : ∀ m K, HigherCat.IsWeakEquivalence ((i.app m).app K))
    (hj : ∀ m K, HigherCat.IsWeakEquivalence ((j.app m).app K))
    (hi' : ∀ m K, HigherCat.IsWeakEquivalence ((i'.app m).app K))
    (hj' : ∀ m K, HigherCat.IsWeakEquivalence ((j'.app m).app K)) :
    ∃ φ : ∀ m, P.obj m ⟶ P'.obj m, (∀ m, IsEquivalence (φ m)) ∧
      ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), AreNaturallyEquivalent (P.map f ≫ φ m') (φ m ≫ P'.map f) := by
  let R : HigherCat.NUpleSimplicialSpace.{u} 1 ⥤ SimplicialObject SSet.{u} :=
    (Functor.whiskeringLeft _ _ SSet.{u}).obj
      (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op
  have fib : ∀ {E : SSet.{u}}, Quasicategory E →
      IsInjectivelyFibrant (R.obj (classifyingSegalSpace.obj E)) := fun {E} _ =>
    isInjectivelyFibrant_classifyingDiagram (S := E)
  obtain ⟨s, hs, nat⟩ := exists_levelwise_homClass_natural (Functor.whiskerRight i R)
    (Functor.whiskerRight j R) (fun m K => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hi m _))
    (fun m K => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hj m _)) fun m => fib (hP m)
  obtain ⟨s', hs', nat'⟩ := exists_levelwise_homClass_natural (Functor.whiskerRight i' R)
    (Functor.whiskerRight j' R) (fun m K => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hi' m _))
    (fun m K => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hj' m _)) fun m => fib (hP' m)
  obtain ⟨φ, ψ, hφψ, hφ⟩ := exists_homClass_inverse_natural (fun m => fib (hP m))
    (fun m => fib (hP' m)) hs nat hs' nat'
  let φ' : ∀ m, classifyingDiagram (P.obj m) ⟶ classifyingDiagram (P'.obj m) := φ
  let ψ' : ∀ m, classifyingDiagram (P'.obj m) ⟶ classifyingDiagram (P.obj m) := ψ
  have h₁ : ∀ m, homClass (𝟙 (classifyingDiagram (P.obj m))) = homClass (φ' m ≫ ψ' m) :=
    fun m => (hφψ m).1.symm
  have h₂ : ∀ m, homClass (ψ' m ≫ φ' m) = homClass (𝟙 (classifyingDiagram (P'.obj m))) :=
    fun m => (hφψ m).2
  have h₃ : ∀ ⦃m m' : 𝒥⦄ (f : m ⟶ m'), homClass (classifyingDiagramMap (P.map f) ≫ φ' m') =
      homClass (φ' m ≫ classifyingDiagramMap (P'.map f)) := fun _ _ f => hφ f
  refine ⟨fun m => mapUnder (φ' m), fun m => ⟨hP m, hP' m, mapUnder (ψ' m), ?_, ?_⟩,
    fun m m' f => ?_⟩
  · have := areNaturallyEquivalent_mapUnder (h₁ m)
    rwa [mapUnder_comp, mapUnder_id] at this
  · have := areNaturallyEquivalent_mapUnder (h₂ m)
    rwa [mapUnder_comp, mapUnder_id] at this
  · have := areNaturallyEquivalent_mapUnder (h₃ f)
    rwa [mapUnder_comp, mapUnder_comp, mapUnder_classifyingDiagramMap,
      mapUnder_classifyingDiagramMap] at this

end InfinityCat
