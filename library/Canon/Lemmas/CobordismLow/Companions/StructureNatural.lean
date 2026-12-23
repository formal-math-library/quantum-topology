import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings
import Canon.Lemmas.CobordismLow.Companions.TensorTransfer
import Mathlib.CategoryTheory.Bicategory.Product
import Canon.Lemmas.CobordismLow.Companions.Relabel

/-!
# Transfer along the structural relabellings is natural

Rebracketing, exchange and removal of an empty summand carry the comparisons of the bracketed,
exchanged and unital tensor products to one another. Both comparisons are identifications once the
first bordisms have one length, and lengthening is an isomorphism that transfer respects.

## Main results

* `CobordismLow.FramedTwoCell.transfer_mapComp_of_iso`: the comparison of composites may be
  computed after lengthening.
* `transfer_braid_mapComp`, `transfer_assoc_mapComp`, `transfer_leftUnit_mapComp`,
  `transfer_rightUnit_mapComp`, and the same with `mapId`, for the four structural relabellings.
-/

open CategoryTheory Bicategory Set
open scoped CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open FramedPoints FramedSurface
open FramedBordism (Relabelling)

universe u' v' w'

namespace FramedTwoCell

section Identification

variable {X X' Y Y' : FramedPoints} {f g h : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- An identity is an identification. -/
theorem exists_id_eq_eqToHom (f : X ⟶ Y) : ∃ h : f = f, 𝟙 f = eqToHom h :=
  ⟨rfl, rfl⟩

/-- Identifications compose. -/
theorem exists_comp_eq_eqToHom {x : f ⟶ g} {y : g ⟶ h} (hx : ∃ e : f = g, x = eqToHom e)
    (hy : ∃ e : g = h, y = eqToHom e) : ∃ e : f = h, x ≫ y = eqToHom e := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', rfl⟩ := hy
  exact ⟨e.trans e', eqToHom_trans e e'⟩

/-- Identifications have identifications as disjoint unions. -/
theorem exists_sumHom₂_eq_eqToHom {x : f ⟶ g} {y : f' ⟶ g'} (hx : ∃ e : f = g, x = eqToHom e)
    (hy : ∃ e : f' = g', y = eqToHom e) :
    ∃ e : sumHom f f' = sumHom g g', sumHom₂ x y = eqToHom e := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', rfl⟩ := hy
  exact ⟨congr_arg₂ sumHom e e', sumHom₂_eqToHom e e'⟩

/-- The disjoint union of two isomorphisms of one surface is one. -/
theorem disjUnion_shapeIso {M N : X ⟶ Y} {M' N' : X' ⟶ Y'}
    (h : FramedBordism.toSurface M = FramedBordism.toSurface N)
    (h' : FramedBordism.toSurface M' = FramedBordism.toSurface N') :
    sumHom₂ (shapeIso M N h).hom (shapeIso M' N' h').hom =
      (shapeIso (sumHom M M') (sumHom N N') (congr_arg₂ FramedSurface.disjUnion h h')).hom :=
  congrArg mk (FramedTwoBordism.ext rfl)

/-- An isomorphism of equal bordisms with one surface is an identification. -/
theorem exists_shapeIso_eq_eqToHom {M N : X ⟶ Y}
    (h : FramedBordism.toSurface M = FramedBordism.toSurface N)
    (hl : FramedBordism.length M = FramedBordism.length N) :
    ∃ e : M = N, (shapeIso M N h).hom = eqToHom e :=
  ⟨FramedBordism.ext hl h, (congrArg Iso.hom (eqToIso_eq_shapeIso (FramedBordism.ext hl h))).symm⟩

/-- An identification whiskered on the right is one. -/
theorem eqToHom_whiskerRight_eq {Z : FramedPoints} (e : f = g) (k : Y ⟶ Z) :
    eqToHom e ▷ k = eqToHom (congrArg (· ≫ k) e) := by
  subst e
  exact id_whiskerRight f k

/-- Transfer carries identifications to identifications. -/
theorem transfer_of_eqToHom {U V : FramedPoints} {a : X.Bijection U} {b : Y.Bijection V}
    {M N : X ⟶ Y} {M' N' : U ⟶ V} {r : Relabelling a b M M'} {r' : Relabelling a b N N'}
    {x : M ⟶ N} {y : M' ⟶ N'} (hx : ∃ e : M = N, x = eqToHom e)
    (hy : ∃ e : M' = N', y = eqToHom e)
    (he : EqOn r.toFun r'.toFun (FramedBordism.toSurface M).carrier) : transfer r r' x = y := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨e', rfl⟩ := hy
  exact transfer_eqToHom r r' e e' he

/-- The comparison of identities under disjoint union is an identification. -/
theorem exists_mapId_eq_eqToHom (A : FramedPoints × FramedPoints) :
    ∃ e : tensorFunctor.map (𝟙 A) = 𝟙 (tensorFunctor.obj A),
      (tensorFunctor.mapId A).hom = eqToHom e :=
  ⟨FramedBordism.id_disjUnion_id A.1 A.2, rfl⟩

/-- The comparison of composites under disjoint union is an identification where the first
bordisms have one length. -/
theorem exists_compDisjUnionIso_eq_eqToHom {Z Z' : FramedPoints}
    (h : FramedBordism.length f = FramedBordism.length f') (k : Y ⟶ Z) (k' : Y' ⟶ Z') :
    ∃ e : sumHom (f ≫ k) (f' ≫ k') = sumHom f f' ≫ sumHom k k',
      (compDisjUnionIso f f' k k').hom = eqToHom e :=
  ⟨_, compDisjUnionIso_hom_of_length_eq h⟩

end Identification

section Generic

variable {C : Type u'} [Bicategory.{w', v'} C] {F G : C ⥤ᵖ FramedPoints}
  {app : ∀ A, (F.obj A).Bijection (G.obj A)}
  {rel : ∀ {A B : C} (f : A ⟶ B), Relabelling (app A) (app B) (F.map f) (G.map f)}

/-- If transfer along a family of relabellings carries the images of 2-cells and the comparison
at `f' ≫ g` rightly, it does so at `f ≫ g` for every `f` isomorphic to `f'`. -/
theorem transfer_mapComp_of_iso
    (h₂ : ∀ {A B : C} {f g : A ⟶ B} (η : f ⟶ g),
      transfer (rel f) (rel g) (F.map₂ η) = G.map₂ η)
    {A B D : C} {f f' : A ⟶ B} (p : f ≅ f') (g : B ⟶ D)
    (H : transfer (rel (f' ≫ g)) ((rel f').glue (rel g)) (F.mapComp f' g).hom =
      (G.mapComp f' g).hom) :
    transfer (rel (f ≫ g)) ((rel f).glue (rel g)) (F.mapComp f g).hom =
      (G.mapComp f g).hom := by
  have e : ∀ K : C ⥤ᵖ FramedPoints, (K.mapComp f g).hom =
      K.map₂ (p.hom ▷ g) ≫ (K.mapComp f' g).hom ≫ K.map₂ p.inv ▷ K.map g := fun K ↦ by
    rw [K.map₂_whisker_right]
    simp [← comp_whiskerRight, ← K.map₂_comp]
  rw [e F, e G, transfer_comp _ (rel (f' ≫ g)), transfer_comp _ ((rel f').glue (rel g)), h₂, H,
    transfer_whiskerRight, h₂]

end Generic

end FramedTwoCell

namespace FramedBordism.Relabelling

variable {X X' Y Y' Z Z' : FramedPoints} {p : Ambient → Ambient}

/-- A relabelling by one map of positions agrees with two glued ones by that map. -/
theorem eqOn_glue {e₀ : X.Bijection X'} {e₁ : Z.Bijection Z'} {e : X.Bijection X'}
    {e' : Y.Bijection Y'} {e'' : Z.Bijection Z'} {M : FramedBordism X Y}
    {M' : FramedBordism X' Y'} {A : FramedBordism Y Z} {A' : FramedBordism Y' Z'}
    {N : FramedBordism X Z} {N' : FramedBordism X' Z'} {t : Relabelling e₀ e₁ N N'}
    (r : Relabelling e e' M M') (s : Relabelling e' e'' A A') (ht : t.toFun = movePoint p)
    (hr : r.toFun = movePoint p) (hs : s.toFun = movePoint p) :
    EqOn t.toFun (r.glue s).toFun N.toSurface.carrier :=
  fun q _ ↦ by rw [glue_ofPosition r s hr hs, ht]

/-- A relabelling by one map of positions of a bordism equal to an identity agrees with that of
the bijection. -/
theorem eqOn_idPoints {e : X.Bijection X'} {M : FramedBordism X X} {M' : FramedBordism X' X'}
    {t : Relabelling e e M M'} (ht : t.toFun = movePoint p) (hM : M = FramedBordism.id X)
    (he : EqOn e.toFun p X.carrier) :
    EqOn t.toFun (idPoints e).toFun M.toSurface.carrier := fun q hq ↦ by
  subst hM
  rw [ht, toFun_idPoints, he (show q.2.2 ∈ X.carrier from hq)]
  rfl

end FramedBordism.Relabelling

namespace FramedTwoCell

/-- Exchange carries the comparison of composites to the exchanged one. -/
theorem transfer_braid_mapComp {A B D : FramedPoints × FramedPoints} (f : A ⟶ B) (g : B ⟶ D) :
    transfer (Relabelling.braid (f ≫ g).1 (f ≫ g).2)
        ((Relabelling.braid f.1 f.2).glue (Relabelling.braid g.1 g.2))
        (tensorFunctor.mapComp f g).hom =
      (((Bicategory.Prod.swap FramedPoints FramedPoints).toPseudofunctor.comp
        tensorFunctor).mapComp f g).hom := by
  refine transfer_mapComp_of_iso (F := tensorFunctor)
    (G := (Bicategory.Prod.swap FramedPoints FramedPoints).toPseudofunctor.comp tensorFunctor)
    (app := fun X ↦ Bijection.braid X.1 X.2) (rel := fun f ↦ Relabelling.braid f.1 f.2)
    (fun η ↦ transfer_braid η.1 η.2)
    (f' := padFst f.1 f.2 ×ₘ padSnd f.1 f.2)
    (Iso.prod (padFstIso f.1 f.2) (padSndIso f.1 f.2)) g ?_
  refine transfer_of_eqToHom (exists_compDisjUnionIso_eq_eqToHom (length_pad f.1 f.2) _ _) ?_
    (Relabelling.eqOn_glue (p := braidPoint) _ _ rfl rfl rfl)
  exact exists_comp_eq_eqToHom
    (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _))
    (exists_compDisjUnionIso_eq_eqToHom (length_pad f.1 f.2).symm _ _)

/-- Exchange carries the comparison of identities to the exchanged one. -/
theorem transfer_braid_mapId (A : FramedPoints × FramedPoints) :
    transfer (Relabelling.braid (𝟙 A : A ⟶ A).1 (𝟙 A : A ⟶ A).2)
        (Relabelling.idPoints (Bijection.braid A.1 A.2)) (tensorFunctor.mapId A).hom =
      (((Bicategory.Prod.swap FramedPoints FramedPoints).toPseudofunctor.comp
        tensorFunctor).mapId A).hom :=
  transfer_of_eqToHom (exists_mapId_eq_eqToHom A)
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _))
      (exists_mapId_eq_eqToHom _))
    (Relabelling.eqOn_idPoints rfl (FramedBordism.id_disjUnion_id _ _)
      fun _ hu ↦ Bijection.toFun_braid hu)

/-- Rebracketing carries the comparison of composites to the rebracketed one. -/
theorem transfer_assoc_mapComp {A B D : (FramedPoints × FramedPoints) × FramedPoints} (f : A ⟶ B)
    (g : B ⟶ D) :
    transfer (Relabelling.assoc (f ≫ g).1.1 (f ≫ g).1.2 (f ≫ g).2)
        ((Relabelling.assoc f.1.1 f.1.2 f.2).glue (Relabelling.assoc g.1.1 g.1.2 g.2))
        ((tensorLeftAssoc tensorFunctor).mapComp f g).hom =
      ((tensorRightAssoc tensorFunctor).mapComp f g).hom := by
  obtain ⟨L, h₁, h₂, h₃⟩ : ∃ L, FramedBordism.length f.1.1 ≤ L ∧
      FramedBordism.length f.1.2 ≤ L ∧ FramedBordism.length f.2 ≤ L :=
    ⟨max (max (FramedBordism.length f.1.1) (FramedBordism.length f.1.2)) (FramedBordism.length f.2),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  refine transfer_mapComp_of_iso (F := tensorLeftAssoc tensorFunctor)
    (G := tensorRightAssoc tensorFunctor) (app := fun X ↦ Bijection.assoc X.1.1 X.1.2 X.2)
    (rel := fun f ↦ Relabelling.assoc f.1.1 f.1.2 f.2)
    (fun η ↦ transfer_assoc η.1.1 η.1.2 η.2)
    (f' := (FramedBordism.withLength f.1.1 L h₁ ×ₘ FramedBordism.withLength f.1.2 L h₂) ×ₘ
      FramedBordism.withLength f.2 L h₃)
    (Iso.prod (Iso.prod (shapeIso f.1.1 _ rfl) (shapeIso f.1.2 _ rfl)) (shapeIso f.2 _ rfl)) g ?_
  refine transfer_of_eqToHom ?_ ?_ (Relabelling.eqOn_glue (p := assocPoint) _ _ rfl rfl rfl)
  · exact exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom
        (exists_compDisjUnionIso_eq_eqToHom (f := FramedBordism.withLength f.1.1 L h₁)
          (f' := FramedBordism.withLength f.1.2 L h₂) rfl _ _)
        (exists_id_eq_eqToHom _))
      (exists_compDisjUnionIso_eq_eqToHom (max_self L) _ _)
  · exact exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _)
        (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _)))
      (exists_comp_eq_eqToHom
        (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _)
          (exists_compDisjUnionIso_eq_eqToHom (f := FramedBordism.withLength f.1.2 L h₂)
            (f' := FramedBordism.withLength f.2 L h₃) rfl _ _))
        (exists_compDisjUnionIso_eq_eqToHom (max_self L).symm _ _))

/-- Rebracketing carries the comparison of identities to the rebracketed one. -/
theorem transfer_assoc_mapId (A : (FramedPoints × FramedPoints) × FramedPoints) :
    transfer (Relabelling.assoc (𝟙 A : A ⟶ A).1.1 (𝟙 A : A ⟶ A).1.2 (𝟙 A : A ⟶ A).2)
        (Relabelling.idPoints (Bijection.assoc A.1.1 A.1.2 A.2))
        ((tensorLeftAssoc tensorFunctor).mapId A).hom =
      ((tensorRightAssoc tensorFunctor).mapId A).hom := by
  refine transfer_of_eqToHom
    (exists_comp_eq_eqToHom (exists_sumHom₂_eq_eqToHom (exists_mapId_eq_eqToHom _)
      (exists_id_eq_eqToHom _)) (exists_mapId_eq_eqToHom _))
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _)
        (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _)))
      (exists_comp_eq_eqToHom
        (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_mapId_eq_eqToHom _))
        (exists_mapId_eq_eqToHom _)))
    (Relabelling.eqOn_idPoints rfl ?_ fun _ hu ↦ Bijection.toFun_assoc hu)
  exact (congrArg (FramedBordism.disjUnion · _) (FramedBordism.id_disjUnion_id _ _)).trans
    (FramedBordism.id_disjUnion_id _ _)

/-- The comparison of composites beside identities of the empty manifold is an identification,
whatever the length. -/
theorem exists_compDisjUnionIso_id_left_eq_eqToHom {X Y Z : FramedPoints} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    ∃ e : sumHom (𝟙 FramedPoints.empty ≫ 𝟙 FramedPoints.empty) (f ≫ g) =
        sumHom (𝟙 FramedPoints.empty) f ≫ sumHom (𝟙 FramedPoints.empty) g,
      (compDisjUnionIso (𝟙 FramedPoints.empty) f (𝟙 FramedPoints.empty) g).hom = eqToHom e := by
  set u : FramedPoints.empty ⟶ FramedPoints.empty :=
    FramedBordism.withLength (𝟙 FramedPoints.empty) (FramedBordism.length f)
      (FramedBordism.length_nonneg f)
  let p : 𝟙 FramedPoints.empty ≅ u := shapeIso _ _ rfl
  have hf := FramedBordism.length_nonneg f
  have hg := FramedBordism.length_nonneg g
  have e₁ : ∃ e : sumHom (𝟙 FramedPoints.empty ≫ 𝟙 FramedPoints.empty) (f ≫ g) =
      sumHom (u ≫ 𝟙 FramedPoints.empty) (f ≫ g),
      sumHom₂ (p.hom ▷ 𝟙 FramedPoints.empty) (𝟙 f ▷ g) = eqToHom e := by
    have w : p.hom ▷ 𝟙 FramedPoints.empty = _ :=
      congrArg Iso.hom (shapeIso_whiskerRight (M := 𝟙 FramedPoints.empty) (N := u)
        (C := 𝟙 FramedPoints.empty) rfl rfl)
    rw [w, show 𝟙 f ▷ g = (shapeIso (f ≫ g) (f ≫ g) rfl).hom from
      (id_whiskerRight f g).trans (congrArg Iso.hom (shapeIso_refl (f ≫ g))).symm]
    erw [disjUnion_shapeIso]
    exact exists_shapeIso_eq_eqToHom _ (((max_eq_right (by
      change (0 : ℝ) + 0 ≤ FramedBordism.length f + FramedBordism.length g; linarith))).trans
        (max_eq_right (by
          change FramedBordism.length f + 0 ≤ FramedBordism.length f + FramedBordism.length g
          linarith)).symm)
  have e₂ : ∃ e : sumHom (𝟙 FramedPoints.empty) f = sumHom u f,
      sumHom₂ p.hom (𝟙 f) = eqToHom e := by
    rw [show 𝟙 f = (shapeIso f f rfl).hom by rw [shapeIso_refl]; rfl]
    erw [disjUnion_shapeIso]
    exact exists_shapeIso_eq_eqToHom _ ((max_eq_right hf).trans (max_self _).symm)
  obtain ⟨e₁', he₁⟩ := e₁
  obtain ⟨e₂', he₂⟩ := e₂
  obtain ⟨e₃, he₃⟩ := exists_compDisjUnionIso_eq_eqToHom (f := u) (f' := f) rfl (𝟙 _) g
  have h := compDisjUnionIso_naturality_left p.hom (𝟙 f) (𝟙 FramedPoints.empty) g
  rw [he₁, he₂, he₃, eqToHom_trans] at h
  replace h := h.trans (congrArg ((compDisjUnionIso _ _ _ _).hom ≫ ·)
    (eqToHom_whiskerRight_eq e₂' (sumHom (𝟙 FramedPoints.empty) g)))
  refine ⟨(e₁'.trans e₃).trans (congrArg (· ≫ _) e₂').symm, ?_⟩
  rw [← cancel_mono (eqToHom (congrArg
    (· ≫ sumHom (𝟙 FramedPoints.empty) g) e₂')), eqToHom_trans]
  exact h.symm

/-- The comparison of composites followed by identities of the empty manifold is an identification,
whatever the length. -/
theorem exists_compDisjUnionIso_id_right_eq_eqToHom {X Y Z : FramedPoints} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    ∃ e : sumHom (f ≫ g) (𝟙 FramedPoints.empty ≫ 𝟙 FramedPoints.empty) =
        sumHom f (𝟙 FramedPoints.empty) ≫ sumHom g (𝟙 FramedPoints.empty),
      (compDisjUnionIso f (𝟙 FramedPoints.empty) g (𝟙 FramedPoints.empty)).hom = eqToHom e := by
  set u : FramedPoints.empty ⟶ FramedPoints.empty :=
    FramedBordism.withLength (𝟙 FramedPoints.empty) (FramedBordism.length f)
      (FramedBordism.length_nonneg f)
  let p : 𝟙 FramedPoints.empty ≅ u := shapeIso _ _ rfl
  have hf := FramedBordism.length_nonneg f
  have hg := FramedBordism.length_nonneg g
  have e₁ : ∃ e : sumHom (f ≫ g) (𝟙 FramedPoints.empty ≫ 𝟙 FramedPoints.empty) =
      sumHom (f ≫ g) (u ≫ 𝟙 FramedPoints.empty),
      sumHom₂ (𝟙 f ▷ g) (p.hom ▷ 𝟙 FramedPoints.empty) = eqToHom e := by
    have w : p.hom ▷ 𝟙 FramedPoints.empty = _ :=
      congrArg Iso.hom (shapeIso_whiskerRight (M := 𝟙 FramedPoints.empty) (N := u)
        (C := 𝟙 FramedPoints.empty) rfl rfl)
    rw [w, show 𝟙 f ▷ g = (shapeIso (f ≫ g) (f ≫ g) rfl).hom from
      (id_whiskerRight f g).trans (congrArg Iso.hom (shapeIso_refl (f ≫ g))).symm]
    erw [disjUnion_shapeIso]
    exact exists_shapeIso_eq_eqToHom _ (((max_eq_left (by
      change (0 : ℝ) + 0 ≤ FramedBordism.length f + FramedBordism.length g; linarith))).trans
        (max_eq_left (by
          change FramedBordism.length f + 0 ≤ FramedBordism.length f + FramedBordism.length g
          linarith)).symm)
  have e₂ : ∃ e : sumHom f (𝟙 FramedPoints.empty) = sumHom f u,
      sumHom₂ (𝟙 f) p.hom = eqToHom e := by
    rw [show 𝟙 f = (shapeIso f f rfl).hom by rw [shapeIso_refl]; rfl]
    erw [disjUnion_shapeIso]
    exact exists_shapeIso_eq_eqToHom _ ((max_eq_left hf).trans (max_self _).symm)
  obtain ⟨e₁', he₁⟩ := e₁
  obtain ⟨e₂', he₂⟩ := e₂
  obtain ⟨e₃, he₃⟩ := exists_compDisjUnionIso_eq_eqToHom (f := f) (f' := u) rfl g (𝟙 _)
  have h := compDisjUnionIso_naturality_left (𝟙 f) p.hom g (𝟙 FramedPoints.empty)
  rw [he₁, he₂, he₃, eqToHom_trans] at h
  replace h := h.trans (congrArg ((compDisjUnionIso _ _ _ _).hom ≫ ·)
    (eqToHom_whiskerRight_eq e₂' (sumHom g (𝟙 FramedPoints.empty))))
  refine ⟨(e₁'.trans e₃).trans (congrArg (· ≫ _) e₂').symm, ?_⟩
  rw [← cancel_mono (eqToHom (congrArg
    (· ≫ sumHom g (𝟙 FramedPoints.empty)) e₂')), eqToHom_trans]
  exact h.symm

/-- The removal of an empty first summand carries the comparison of composites to an identity. -/
theorem transfer_leftUnit_mapComp {A B D : FramedPoints} (f : A ⟶ B) (g : B ⟶ D) :
    transfer (Relabelling.leftUnit (f ≫ g))
        ((Relabelling.leftUnit f).glue (Relabelling.leftUnit g))
        (((Bicategory.Prod.sectR FramedPoints.empty FramedPoints).toPseudofunctor.comp
          tensorFunctor).mapComp f g).hom =
      ((Pseudofunctor.id FramedPoints).mapComp f g).hom :=
  transfer_of_eqToHom
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom ⟨(FramedBordism.comp_id _).symm, rfl⟩ (exists_id_eq_eqToHom _))
      (exists_compDisjUnionIso_id_left_eq_eqToHom f g))
    (exists_id_eq_eqToHom _) (Relabelling.eqOn_glue (p := unshiftCoords) _ _ rfl rfl rfl)

/-- The removal of an empty first summand carries the comparison of identities to an identity. -/
theorem transfer_leftUnit_mapId (A : FramedPoints) :
    transfer (Relabelling.leftUnit (𝟙 A)) (Relabelling.idPoints (Bijection.leftUnit A))
        (((Bicategory.Prod.sectR FramedPoints.empty FramedPoints).toPseudofunctor.comp
          tensorFunctor).mapId A).hom =
      ((Pseudofunctor.id FramedPoints).mapId A).hom :=
  transfer_of_eqToHom
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _))
      (exists_mapId_eq_eqToHom _))
    (exists_id_eq_eqToHom _)
    (Relabelling.eqOn_idPoints rfl (FramedBordism.id_disjUnion_id _ _)
      fun _ hu ↦ Bijection.toFun_leftUnit hu)

/-- The removal of an empty second summand carries the comparison of composites to an identity. -/
theorem transfer_rightUnit_mapComp {A B D : FramedPoints} (f : A ⟶ B) (g : B ⟶ D) :
    transfer (Relabelling.rightUnit (f ≫ g))
        ((Relabelling.rightUnit f).glue (Relabelling.rightUnit g))
        (((Bicategory.Prod.sectL FramedPoints FramedPoints.empty).toPseudofunctor.comp
          tensorFunctor).mapComp f g).hom =
      ((Pseudofunctor.id FramedPoints).mapComp f g).hom :=
  transfer_of_eqToHom
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) ⟨(FramedBordism.id_comp _).symm, rfl⟩)
      (exists_compDisjUnionIso_id_right_eq_eqToHom f g))
    (exists_id_eq_eqToHom _) (Relabelling.eqOn_glue (p := unshiftCoords) _ _ rfl rfl rfl)

/-- The removal of an empty second summand carries the comparison of identities to an identity. -/
theorem transfer_rightUnit_mapId (A : FramedPoints) :
    transfer (Relabelling.rightUnit (𝟙 A)) (Relabelling.idPoints (Bijection.rightUnit A))
        (((Bicategory.Prod.sectL FramedPoints FramedPoints.empty).toPseudofunctor.comp
          tensorFunctor).mapId A).hom =
      ((Pseudofunctor.id FramedPoints).mapId A).hom :=
  transfer_of_eqToHom
    (exists_comp_eq_eqToHom
      (exists_sumHom₂_eq_eqToHom (exists_id_eq_eqToHom _) (exists_id_eq_eqToHom _))
      (exists_mapId_eq_eqToHom _))
    (exists_id_eq_eqToHom _)
    (Relabelling.eqOn_idPoints rfl (FramedBordism.id_disjUnion_id _ _)
      fun _ hu ↦ Bijection.toFun_rightUnit hu)

end FramedTwoCell

end CobordismLow
