import Canon.AlgebraicTopology.HomotopyLimit.Basic
import Canon.AlgebraicTopology.Theta.FactorizationHomology
import Canon.AlgebraicTopology.Theta.SegalSheaf

universe u

open CategoryTheory Limits Opposite

namespace TopCat

variable {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- The map of homotopy limits along the identity functor is the identity.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimMap_id_eq (D : I ⥤ TopCat.{u}) : holimMap (𝟭 I) D = 𝟙 (holim D) := by
  have h : Functor.cosimplicialReplacementPrecomp (𝟭 I) D = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ (Pi.lift_π _ _).trans
      (Category.id_comp _).symm)
  unfold holimMap
  rw [h]
  exact end_.map_id

/-- The map of homotopy limits along a composite `α ⋙ β` is the composite of the maps along `β`
and along `α`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimMap_comp_eq (α : I ⥤ J) (β : J ⥤ K) (D : K ⥤ TopCat.{u}) :
    holimMap (α ⋙ β) D = holimMap β D ≫ holimMap α (β ⋙ D) := by
  have h : Functor.cosimplicialReplacementPrecomp (α ⋙ β) D =
      Functor.cosimplicialReplacementPrecomp β D ≫
        Functor.cosimplicialReplacementPrecomp α (β ⋙ D) :=
    NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
      change Pi.lift _ ≫ _ =
        (Pi.lift (fun e ↦ Pi.π _ (e ⋙ β)) ≫ Pi.lift (fun e ↦ Pi.π _ (e ⋙ α))) ≫ _
      rw [Category.assoc, Pi.lift_π]
      erw [Pi.lift_π, Pi.lift_π]
      rfl)
  unfold holimMap
  rw [h]
  erw [CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp]
  exact (end_.map_comp _ _).symm

/-- The map of homotopy limits along equal functors agrees up to the identification of targets.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimMap_congr {α α' : I ⥤ J} (h : α = α') (D : J ⥤ TopCat.{u}) :
    holimMap α D = holimMap α' D ≫ eqToHom (by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]

/-- The map of cosimplicial replacements `crep(D) ⟶ crep(D')` induced by `τ : D ⟶ D'`: on the
factor of a chain `i₀ → ⋯ → iₙ` it is `τ` at `iₙ`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def cosimplicialReplacementNatTrans {D D' : I ⥤ TopCat.{u}} (τ : D ⟶ D') :
    D.cosimplicialReplacementCobar ⟶ D'.cosimplicialReplacementCobar where
  app n := Limits.Pi.map fun d : ComposableArrows I n.len => τ.app (d.obj (Fin.last _))
  naturality m n θ := Pi.hom_ext _ _ fun d => by
    simp [Functor.cosimplicialReplacementCobar, CosimplicialObject.cobar]
    erw [Limits.Pi.map_π_assoc]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (τ.naturality _))

/-- The map of homotopy limits `holim D ⟶ holim D'` induced by `τ : D ⟶ D'`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def holimNatMap {D D' : I ⥤ TopCat.{u}} (τ : D ⟶ D') : holim D ⟶ holim D' :=
  end_.map (Functor.whiskerLeft (SSet.stdSimplex.op ⋙ sSetCotensor)
    ((Functor.whiskeringLeft _ _ _).map (cosimplicialReplacementNatTrans τ)))

/-- The map of homotopy limits induced by the identity of `D` is the identity.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimNatMap_id (D : I ⥤ TopCat.{u}) : holimNatMap (𝟙 D) = 𝟙 (holim D) := by
  have h : cosimplicialReplacementNatTrans (𝟙 D) = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
      simp [cosimplicialReplacementNatTrans]
      rfl)
  unfold holimNatMap
  rw [h]
  exact end_.map_id

/-- The map of homotopy limits induced by `τ ≫ σ` is the composite.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimNatMap_comp {D D' D'' : I ⥤ TopCat.{u}} (τ : D ⟶ D') (σ : D' ⟶ D'') :
    holimNatMap (τ ≫ σ) = holimNatMap τ ≫ holimNatMap σ := by
  have h : cosimplicialReplacementNatTrans (τ ≫ σ) =
      cosimplicialReplacementNatTrans τ ≫ cosimplicialReplacementNatTrans σ :=
    NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
      erw [NatTrans.comp_app]
      simp only [cosimplicialReplacementNatTrans, NatTrans.comp_app]
      erw [Limits.Pi.map_comp_map])
  unfold holimNatMap
  rw [h]
  erw [CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp]
  exact (end_.map_comp _ _).symm

/-- The maps of homotopy limits along a functor `α` and along a map `τ` of diagrams commute.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem holimMap_holimNatMap (α : I ⥤ J) {D D' : J ⥤ TopCat.{u}} (τ : D ⟶ D') :
    holimMap α D ≫ holimNatMap (Functor.whiskerLeft α τ) = holimNatMap τ ≫ holimMap α D' := by
  have h : Functor.cosimplicialReplacementPrecomp α D ≫
      cosimplicialReplacementNatTrans (Functor.whiskerLeft α τ) =
      cosimplicialReplacementNatTrans τ ≫ Functor.cosimplicialReplacementPrecomp α D' :=
    NatTrans.ext (funext fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by
      erw [NatTrans.comp_app, NatTrans.comp_app]
      simp only [cosimplicialReplacementNatTrans, Functor.cosimplicialReplacementPrecomp,
        Functor.whiskerLeft_app]
      erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc,
        Limits.Pi.lift_π, Limits.Pi.map_π]
      rfl)
  unfold holimMap holimNatMap
  refine (end_.map_comp _ _).trans (Eq.trans ?_ (end_.map_comp _ _).symm)
  congr 1
  erw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]
  rfl

end TopCat

namespace CategoryTheory.Functor

variable {I : Type} [SmallCategory I] {M : Type u} [Category.{u} M]

/-- The index category of the homotopy right Kan extension at `X`: the slice `X/j` of arrows
`X ⟶ j T`, made small in universe `u`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
abbrev homotopyRanIndex (j : I ⥤ M) (X : M) : Type u :=
  AsSmall.{u} (StructuredArrow X j)

/-- The diagram `(X ⟶ j T) ↦ G T` on the slice `X/j`, whose homotopy limit is the value at `X` of
the homotopy right Kan extension of `G` along `j`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
abbrev homotopyRanDiagram (j : I ⥤ M) (G : I ⥤ TopCat.{u}) (X : M) :
    homotopyRanIndex j X ⥤ TopCat.{u} :=
  AsSmall.down ⋙ StructuredArrow.proj X j ⋙ G

/-- Precomposition with `f : X ⟶ Y`, the functor `Y/j → X/j`, `(Y ⟶ j T) ↦ (X ⟶ Y ⟶ j T)`.

See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
abbrev homotopyRanIndexMap (j : I ⥤ M) {X Y : M} (f : X ⟶ Y) :
    homotopyRanIndex j Y ⥤ homotopyRanIndex j X :=
  AsSmall.down ⋙ StructuredArrow.map f ⋙ AsSmall.up

/-- The homotopy right Kan extension `Ran_j G : M → Spaces` of `G : I → Spaces` along
`j : I → M`, in pointwise form: `X ↦ holim_{(X ⟶ j T) ∈ X/j} G T` (Bousfield–Kan, `TopCat.holim`),
and `f : X ⟶ Y` acts by the map of homotopy limits along `Y/j → X/j` (`TopCat.holimMap`). For
`j : Θₙᵒᵖ → cDiskᵛᶠʳₙ` this is the right Kan extension of Definition 2.31. Read as an
∞-categorical Kan extension only for `M` seen as an ∞-category through its nerve, as for the
left Kan extension leg. It is a functor `M → Spaces`, not the total derived functor on homotopy
categories (`Functor.homotopyRightKanExtension`), so that the left Kan extension leg can take it.
Its universal property is not stated here.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def pointwiseHomotopyRightKanExtension (j : I ⥤ M) (G : I ⥤ TopCat.{u}) :
    M ⥤ TopCat.{u} where
  obj X := TopCat.holim (homotopyRanDiagram j G X)
  map {X Y} f := (TopCat.holimMap (homotopyRanIndexMap j f) (homotopyRanDiagram j G X) :
    TopCat.holim (homotopyRanDiagram j G X) ⟶ TopCat.holim (homotopyRanDiagram j G Y))
  map_id X := by
    have hmap : StructuredArrow.map (T := j) (𝟙 X) = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ ↦ StructuredArrow.map_id) (fun _ _ g ↦ by
        ext
        simp)
    have h : homotopyRanIndexMap j (𝟙 X) = 𝟭 _ := by
      change AsSmall.down ⋙ StructuredArrow.map (𝟙 X) ⋙ AsSmall.up = _
      rw [hmap]
      rfl
    refine (TopCat.holimMap_congr h _).trans ?_
    rw [TopCat.holimMap_id_eq, Category.id_comp]
    exact eqToHom_refl _ _
  map_comp {X Y Z} f g := by
    have hmap : StructuredArrow.map (T := j) (f ≫ g) =
        StructuredArrow.map g ⋙ StructuredArrow.map f :=
      CategoryTheory.Functor.ext (fun _ ↦ StructuredArrow.map_comp) (fun _ _ k ↦ by
        ext
        simp)
    have h : homotopyRanIndexMap j (f ≫ g) =
        homotopyRanIndexMap j g ⋙ homotopyRanIndexMap j f := by
      change AsSmall.down ⋙ StructuredArrow.map (f ≫ g) ⋙ AsSmall.up = _
      rw [hmap]
      rfl
    have e : ∀ {A B : TopCat.{u}} (k : A ⟶ B) (p : B = B), k ≫ eqToHom p = k :=
      fun k _ ↦ by rw [eqToHom_refl, Category.comp_id]
    refine (TopCat.holimMap_congr h _).trans ?_
    rw [TopCat.holimMap_comp_eq]
    exact e _ _

/-- The action of the homotopy right Kan extension on a map `τ : G ⟶ G'` of coefficients: at
`X`, the map of homotopy limits over `X/j` induced by `τ`; natural in `X`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def pointwiseHomotopyRightKanExtensionMap (j : I ⥤ M) {G G' : I ⥤ TopCat.{u}}
    (τ : G ⟶ G') :
    j.pointwiseHomotopyRightKanExtension G ⟶ j.pointwiseHomotopyRightKanExtension G' where
  app X := TopCat.holimNatMap (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) τ)
  naturality X _ f := TopCat.holimMap_holimNatMap (homotopyRanIndexMap j f)
    (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) τ)

/-- The homotopy right Kan extension along `j` as a functor of the coefficients,
`Fun(I, Spaces) → Fun(M, Spaces)`: `G ↦ Ran_j G` on objects and
`pointwiseHomotopyRightKanExtensionMap` on maps. For `j : Θₙᵒᵖ → cDiskᵛᶠʳₙ` it is the right Kan
extension functor of Definition 2.31; the adjunctions (4) of AF are not stated here.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def pointwiseHomotopyRightKanExtensionFunctor (j : I ⥤ M) :
    (I ⥤ TopCat.{u}) ⥤ (M ⥤ TopCat.{u}) where
  obj G := j.pointwiseHomotopyRightKanExtension G
  map τ := j.pointwiseHomotopyRightKanExtensionMap τ
  map_id G := NatTrans.ext (funext fun X => by
    change TopCat.holimNatMap
      (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) (𝟙 G)) = 𝟙 _
    rw [Functor.whiskerLeft_id']
    exact TopCat.holimNatMap_id _)
  map_comp τ σ := NatTrans.ext (funext fun X => by
    change TopCat.holimNatMap
      (Functor.whiskerLeft (AsSmall.down ⋙ StructuredArrow.proj X j) (τ ≫ σ)) = _
    rw [Functor.whiskerLeft_comp]
    exact TopCat.holimNatMap_comp _ _)

end CategoryTheory.Functor

namespace CategoryTheory.Theta

variable {n : ℕ} {M : Type u} [Category.{u} M]

/-- The first leg of Definition 2.31: a flagged `(∞, n)`-category `C`, read as a Segal sheaf on
`Θₙ` (AF Theorem 2.21, Remark 2.22), goes to its right Kan extension along
`Θₙᵒᵖ → cDiskᵛᶠʳₙ`, a functor `cDiskᵛᶠʳₙ → Spaces`. Its value at a disk `X` is
`holim_{(X ⟶ j T)} C(T)`; the slice over `X` is taken in `M`, which is the slice in the full
subcategory `cDiskᵛᶠʳₙ`. That this functor is a closed sheaf, and that the leg is an equivalence
onto `cShv(cDiskᵛᶠʳₙ)`, is AF Theorem 2.30, not stated here.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def compactDiskRightKan (J : ObjectProperty (Square M)) (j : (Theta n)ᵒᵖ ⥤ M)
    (C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))) : CompactDiskCategory n J j ⥤ TopCat.{u} :=
  ObjectProperty.ι _ ⋙ j.pointwiseHomotopyRightKanExtension C.obj

/-- The first leg of the pointed case of Definition 2.31: a presheaf of spaces `G` on `Θₙ,∅`
goes to its right Kan extension along `Θₙ,∅ᵒᵖ → Diskᵛᶠʳₙ`, a functor `Diskᵛᶠʳₙ → Spaces`. The
printed source is `fCatₙ^{∗/}`, the pointed Segal sheaves on `Θₙ,∅` (AF Theorem 2.21), which the
library does not have; here `G` is any presheaf of spaces on `Θₙ,∅`, a wider input. That this
functor is a closed sheaf is AF Theorem 2.30, not stated here.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def diskRightKan (J : ObjectProperty (Square M)) (j : (ZeroPointed n)ᵒᵖ ⥤ M)
    (G : (ZeroPointed n)ᵒᵖ ⥤ TopCat.{u}) : DiskCategory n J j ⥤ TopCat.{u} :=
  ObjectProperty.ι _ ⋙ j.pointwiseHomotopyRightKanExtension G

/-- Factorization homology of a flagged `(∞, n)`-category `C` (read as a Segal sheaf on `Θₙ`,
AF Remark 2.22): right Kan extension along `Θₙᵒᵖ → cDiskᵛᶠʳₙ` followed by left Kan extension
along `cDiskᵛᶠʳₙ ⊂ cMfdᵛᶠʳₙ`, a functor `cMfdᵛᶠʳₙ → Spaces`; its value at `X` is
`hocolim_{D ∈ cDisk/X} holim_{(D ⟶ j T)} C(T)`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def factorizationHomology (J : ObjectProperty (Square M)) (j : (Theta n)ᵒᵖ ⥤ M)
    (C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))) : M ⥤ TopCat.{u} :=
  ObjectProperty.factorizationHomologyFunctor (ObjectProperty.closedCoverClosure J j.essImage)
    (compactDiskRightKan J j C)

/-- Factorization homology for pointed `(∞, n)`-categories: right Kan extension along
`Θₙ,∅ᵒᵖ → Diskᵛᶠʳₙ` followed by left Kan extension along `Diskᵛᶠʳₙ ⊂ Mfdᵛᶠʳₙ`, a functor
`Mfdᵛᶠʳₙ → Spaces`. The input `G` is any presheaf of spaces on `Θₙ,∅`, wider than the printed
`fCatₙ^{∗/}` (pointed Segal sheaves), which the library does not have.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def pointedFactorizationHomology (J : ObjectProperty (Square M))
    (j : (ZeroPointed n)ᵒᵖ ⥤ M) (G : (ZeroPointed n)ᵒᵖ ⥤ TopCat.{u}) : M ⥤ TopCat.{u} :=
  ObjectProperty.factorizationHomologyFunctor (ObjectProperty.closedCoverClosure J j.essImage)
    (diskRightKan J j G)

/-- Factorization homology as a functor `∫ : fCatₙ → Fun(cMfdᵛᶠʳₙ, Spaces)`, `fCatₙ` read as
Segal sheaves on `Θₙ` (AF Remark 2.22): the right Kan extension functor along
`Θₙᵒᵖ → cDiskᵛᶠʳₙ` (restricted to the disks), followed by the left Kan extension functor along
`cDiskᵛᶠʳₙ ⊂ cMfdᵛᶠʳₙ` (`ObjectProperty.factorizationHomologyBifunctor`). Its value at `C` is
`Theta.factorizationHomology J j C`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def factorizationHomologyFunctor (J : ObjectProperty (Square M))
    (j : (Theta n)ᵒᵖ ⥤ M) : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n)) ⥤ (M ⥤ TopCat.{u}) :=
  ObjectProperty.ι _ ⋙ j.pointwiseHomotopyRightKanExtensionFunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (ObjectProperty.ι (ObjectProperty.closedCoverClosure J j.essImage)) ⋙
    ObjectProperty.factorizationHomologyBifunctor (ObjectProperty.closedCoverClosure J j.essImage)

/-- Pointed factorization homology as a functor `Fun(Θₙ,∅ᵒᵖ, Spaces) → Fun(Mfdᵛᶠʳₙ, Spaces)`:
the right Kan extension functor along `Θₙ,∅ᵒᵖ → Diskᵛᶠʳₙ` followed by the left Kan extension
functor along `Diskᵛᶠʳₙ ⊂ Mfdᵛᶠʳₙ`. The printed source `fCatₙ^{∗/}` (pointed Segal sheaves on
`Θₙ,∅`) is a full subcategory of the domain, not in the library; its value at `G` is
`Theta.pointedFactorizationHomology J j G`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, pdf p. 15.
Catalogue: qt-def-factorization-homology. -/
noncomputable def pointedFactorizationHomologyFunctor (J : ObjectProperty (Square M))
    (j : (ZeroPointed n)ᵒᵖ ⥤ M) : ((ZeroPointed n)ᵒᵖ ⥤ TopCat.{u}) ⥤ (M ⥤ TopCat.{u}) :=
  j.pointwiseHomotopyRightKanExtensionFunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (ObjectProperty.ι (ObjectProperty.closedCoverClosure J j.essImage)) ⋙
    ObjectProperty.factorizationHomologyBifunctor (ObjectProperty.closedCoverClosure J j.essImage)

end CategoryTheory.Theta
