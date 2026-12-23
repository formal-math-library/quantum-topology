import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Transport
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.StandardSystem

/-!
# Systems of functors on a basis of unions of discs

A basis of unions of discs contains, for every finite set of points and every open set around it,
a union of discs between the two.  Its boxes are then a directed cover of every finite power of
the space, so a system of functors given on the basis alone has a local system on the fundamental
groupoid of every finite power, compatible with the maps of index types.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe v w u

open Canon Canon.AlgebraicRep

variable {k : Type u} [CommRing k] {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- A family of unions of discs has a member between every finite set of points and every open set
around it. -/
def IsFiniteSubsetBasis (Q : DiscOpens n M → Prop) : Prop :=
  ∀ S : Set M, S.Finite → ∀ O : Opens M, S ⊆ (O : Set M) →
    ∃ W : DiscOpens n M, Q W ∧ S ⊆ (W.toOpens : Set M) ∧ W.toOpens ≤ O

/-- A functor out of the value of the disc algebra at each member of a family of unions of discs,
with compatible isomorphisms for the inclusions. -/
structure BasisSystem (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Q : DiscOpens n M → Prop)
    (E : Type w) [Category.{v} E] where
  /-- The functor at a member of the family. -/
  app (U : {U : DiscOpens n M // Q U}) : AlgebraicRep (groupFunctorPi k G U.1.components) ⥤ E
  /-- The isomorphism of an inclusion. -/
  iso {U V : {U : DiscOpens n M // Q U}} (h : U.1 ≤ V.1) :
    discRestrict G n M h ⋙ app V ≅ app U
  /-- The inclusion of a union in itself gives the identity. -/
  iso_refl (U : {U : DiscOpens n M // Q U})
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)) :
    (iso (le_refl U.1)).hom.app W =
      eqToHom (congrArg (fun L => (app U).obj (Functor.obj L W)) (discRestrict_refl G n M U.1))
  /-- A composite inclusion gives the composite isomorphism. -/
  iso_trans {U V V' : {U : DiscOpens n M // Q U}} (h : U.1 ≤ V.1) (h' : V.1 ≤ V'.1)
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)) :
    (iso (h.trans h')).hom.app W =
      eqToHom (congrArg (fun L => (app V').obj (Functor.obj L W))
        (discRestrict_trans G n M h h')) ≫
      (iso h').hom.app ((discRestrict G n M h).obj W) ≫ (iso h).hom.app W

/-- The boxes whose union of discs belongs to a given family. -/
abbrev BasisBox (Q : DiscOpens n M → Prop) (I : Type u) : Type u :=
  {b : DiscBox n M I // Q b.disc}

namespace BasisBox

variable {Q : DiscOpens n M → Prop} {I J : Type u}

/-- The open set of a box of the family. -/
abbrev box [Finite I] (b : BasisBox Q I) : Opens (I → M) :=
  b.1.box

/-- The boxes of the family with a reindexed domain. -/
def reindex (f : I → J) : BasisBox Q J →o BasisBox Q I where
  toFun b := ⟨DiscBox.reindex f b.1, b.2⟩
  monotone' _ _ h := (DiscBox.reindex f).monotone h

variable (hQ : IsFiniteSubsetBasis Q) [Finite I]
include hQ

/-- Below every box around a point of a finite power there is a box of the basis around it. -/
theorem exists_le {a : DiscBox n M I} {y : I → M} (hy : y ∈ a.box) :
    ∃ b : BasisBox Q I, b.1 ≤ a ∧ y ∈ b.box := by
  obtain ⟨W, hW, hyW, hWle⟩ := hQ _ (Set.finite_range y) a.disc.toOpens
    (Set.range_subset_iff.mpr fun i => DiscOpens.component_le (DiscBox.mem_box.mp hy i))
  have hy' := DiscBox.mem_box_ofMem W y fun i => hyW ⟨i, rfl⟩
  exact ⟨⟨_, hW⟩, DiscBox.le_of_mem hy' hy hWle, hy'⟩

/-- The boxes of a basis cover a finite power and are directed downwards at every point. -/
theorem isDownDirectedCover :
    IsDownDirectedCover (box : BasisBox Q I → Opens (I → M)) where
  covers y := by
    obtain ⟨W, hW, hyW, -⟩ := hQ _ (Set.finite_range y) ⊤ (fun _ _ => trivial)
    exact ⟨⟨DiscBox.ofMem W y fun i => hyW ⟨i, rfl⟩, hW⟩, DiscBox.mem_box_ofMem _ _ _⟩
  directed a b y ha hb := by
    obtain ⟨W, hW, hyW, hWle⟩ := hQ _ (Set.finite_range y)
      (a.1.disc.toOpens ⊓ b.1.disc.toOpens) (Set.range_subset_iff.mpr fun i =>
        ⟨DiscOpens.component_le (DiscBox.mem_box.mp ha i),
          DiscOpens.component_le (DiscBox.mem_box.mp hb i)⟩)
    have hy := DiscBox.mem_box_ofMem W y fun i => hyW ⟨i, rfl⟩
    exact ⟨⟨_, hW⟩, DiscBox.le_of_mem hy ha (hWle.trans inf_le_left),
      DiscBox.le_of_mem hy hb (hWle.trans inf_le_right), hy⟩

end BasisBox

namespace BasisSystem

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Q : DiscOpens n M → Prop} {E : Type w}
  [Category.{v} E] (S : BasisSystem G Q E) {I J : Type u}

/-- The value at a box of the family: pull back to its components and apply its functor. -/
abbrev pulled (b : BasisBox Q I) : AlgebraicRep (groupFunctorPi k G I) ⥤ E :=
  restrict (groupFunctorPiMap G b.1.index) ⋙ S.app ⟨b.1.disc, b.2⟩

/-- The transition between the values at two boxes of the family. -/
def boxMap {a b : BasisBox Q I} (h : a ≤ b) : S.pulled a ⟶ S.pulled b :=
  Functor.whiskerLeft (restrict (groupFunctorPiMap G a.1.index))
      (S.iso (U := ⟨a.1.disc, a.2⟩) (V := ⟨b.1.disc, b.2⟩) (DiscBox.disc_le_of_le h)).inv ≫
    eqToHom (congrArg (fun q => restrict (groupFunctorPiMap G q) ⋙ S.app ⟨b.1.disc, b.2⟩)
      (DiscBox.componentsMap_index h))

/-- The transition between two boxes, at one representation. -/
theorem boxMap_app {a b : BasisBox Q I} (h : a ≤ b)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.boxMap h).app W =
      (S.iso (U := ⟨a.1.disc, a.2⟩) (V := ⟨b.1.disc, b.2⟩)
          (DiscBox.disc_le_of_le h)).inv.app ((restrict (groupFunctorPiMap G a.1.index)).obj W) ≫
      eqToHom (congrArg (fun q => (S.app ⟨b.1.disc, b.2⟩).obj
        ((restrict (groupFunctorPiMap G q)).obj W)) (DiscBox.componentsMap_index h)) := by
  simp only [boxMap, NatTrans.comp_app, Functor.whiskerLeft_app]
  exact congrArg _ (eqToHom_app _ W)

/-- The inverse isomorphism at an identical inclusion is the identity. -/
theorem iso_inv_refl (U : {U : DiscOpens n M // Q U})
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)) :
    (S.iso (le_refl U.1)).inv.app W =
      eqToHom (congrArg (fun L => (S.app U).obj (Functor.obj L W))
        (discRestrict_refl G n M U.1)).symm := by
  rw [← cancel_epi ((S.iso (le_refl U.1)).hom.app W), Iso.hom_inv_id_app, S.iso_refl]
  simp

/-- The inverse isomorphisms at two inclusions compose to that at their composite. -/
theorem iso_inv_trans {U V V' : {U : DiscOpens n M // Q U}} (h : U.1 ≤ V.1) (h' : V.1 ≤ V'.1)
    (W : AlgebraicRep (groupFunctorPi k G U.1.components)) :
    (S.iso (h.trans h')).inv.app W =
      (S.iso h).inv.app W ≫ (S.iso h').inv.app ((discRestrict G n M h).obj W) ≫
        eqToHom (congrArg (fun L => (S.app V').obj (Functor.obj L W))
          (discRestrict_trans G n M h h')).symm := by
  refine ((cancel_epi ((S.iso (h.trans h')).hom.app W)).1 ?_).symm
  rw [Iso.hom_inv_id_app, S.iso_trans h h']
  simp only [Category.assoc]
  erw [(S.iso h).hom_inv_id_app_assoc W,
      (S.iso h').hom_inv_id_app_assoc ((discRestrict G n M h).obj W)]
  exact eqToHom_trans _ _

/-- The diagram of the values of a system at the boxes of the family. -/
@[simps obj]
def boxFunctor (I : Type u) : BasisBox Q I ⥤ (AlgebraicRep (groupFunctorPi k G I) ⥤ E) where
  obj := S.pulled
  map h := S.boxMap (leOfHom h)
  map_id a := by
    ext W
    rw [boxMap_app, iso_inv_refl]
    exact eqToHom_trans _ _
  map_comp {a b c} h h' := by
    ext W
    obtain ⟨⟨U, p⟩, hU⟩ := a
    obtain ⟨⟨V, q⟩, hV⟩ := b
    obtain ⟨⟨V', r⟩, hV'⟩ := c
    obtain ⟨hab', eb⟩ := leOfHom h
    obtain ⟨hbc', ec⟩ := leOfHom h'
    have hab : U ≤ V := hab'
    have hbc : V ≤ V' := hbc'
    change DiscOpens.componentsMap hab ∘ p = q at eb
    subst eb
    change DiscOpens.componentsMap hbc ∘ (DiscOpens.componentsMap hab ∘ p) = r at ec
    subst ec
    rw [NatTrans.comp_app, boxMap_app, boxMap_app, boxMap_app]
    refine (congrArg (· ≫ _) (S.iso_inv_trans (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) (V' := ⟨V', hV'⟩)
      hab hbc _)).trans ?_
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.id_comp _).symm

instance {a b : BasisBox Q I} (h : a ⟶ b) : IsIso ((S.boxFunctor I).map h) :=
  show IsIso (S.boxMap (leOfHom h)) from
    have := (Functor.isoWhiskerLeft (restrict (groupFunctorPiMap G a.1.index))
      (S.iso (U := ⟨a.1.disc, a.2⟩) (V := ⟨b.1.disc, b.2⟩)
        (DiscBox.disc_le_of_le (leOfHom h))).symm).isIso_hom
    IsIso.comp_isIso' this (eqToIso (congrArg
      (fun q => restrict (groupFunctorPiMap G q) ⋙ S.app ⟨b.1.disc, b.2⟩)
      (DiscBox.componentsMap_index (leOfHom h)))).isIso_hom

variable (hQ : IsFiniteSubsetBasis Q) [Finite I] [Finite J]

/-- The local system of a system on a basis, on families of points. -/
def localSystem (I : Type u) [Finite I] :
    LocalSystemExtension (BasisBox.box (Q := Q) (I := I)) (S.boxFunctor I) :=
  LocalSystemExtension.extend _ (BasisBox.isDownDirectedCover hQ)

/-- The value of a system on a basis at a finite family of points. -/
abbrev stalkAt (x : I → M) : AlgebraicRep (groupFunctorPi k G I) ⥤ E :=
  (S.localSystem hQ I).functor.obj ⟨x⟩

/-- Pulling back along a map of index types commutes with the transitions between boxes. -/
def pullDiagramIso (f : I → J) :
    (BasisBox.reindex (Q := Q) f).monotone.functor ⋙ S.boxFunctor I ≅
      S.boxFunctor J ⋙ (Functor.whiskeringLeft _ _ E).obj (restrict (groupFunctorPiMap G f)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} h => by
    ext W
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (S.boxMap ((BasisBox.reindex f).monotone (leOfHom h))).app W =
      (S.boxMap (leOfHom h)).app ((restrict (groupFunctorPiMap G f)).obj W)
    rw [boxMap_app, boxMap_app]
    rfl

/-- Values at pulled back families of points are pulled back values, naturally in paths. -/
def pullIso (f : I → J) :
    FundamentalGroupoid.map (DiscBox.reindexMap M f) ⋙ (S.localSystem hQ I).functor ≅
      (S.localSystem hQ J).functor ⋙
        (Functor.whiskeringLeft _ _ E).obj (restrict (groupFunctorPiMap G f)) :=
  LocalSystemExtension.mapIso (BasisBox.isDownDirectedCover hQ) (S.pullDiagramIso f)
    ((S.localSystem hQ I).comap (DiscBox.reindexMap M f) (BasisBox.reindex f)
      (fun _ _ hx => DiscBox.mem_box_reindex f hx))
    ((S.localSystem hQ J).postcomp _)

/-- The comparison at one family of points. -/
def pullAt (f : I → J) (x : J → M) :
    S.stalkAt hQ (x ∘ f) ≅ restrict (groupFunctorPiMap G f) ⋙ S.stalkAt hQ x :=
  (S.pullIso hQ f).app ⟨x⟩

/-- On germs the comparison with a pulled back family is the identity. -/
theorem germ_pullAt (f : I → J) (b : BasisBox Q J) (x : J → M) (hx : x ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((S.localSystem hQ I).germ (BasisBox.reindex f b) (x ∘ f)
        (DiscBox.mem_box_reindex f hx)).hom.app W ≫ (S.pullAt hQ f x).hom.app W =
      ((S.localSystem hQ J).germ b x hx).hom.app ((restrict (groupFunctorPiMap G f)).obj W) := by
  have e := NatTrans.congr_app (LocalSystemExtension.germ_mapHom
    (BasisBox.isDownDirectedCover hQ) (S.pullDiagramIso f).hom
    ((S.localSystem hQ I).comap (DiscBox.reindexMap M f) (BasisBox.reindex f)
      (fun _ _ hx => DiscBox.mem_box_reindex f hx))
    ((S.localSystem hQ J).postcomp _) b x hx) W
  exact e.trans (Category.id_comp _)

/-- Pulling back twice is pulling back along the composite. -/
theorem pullAt_comp {P : Type u} [Finite P] (f : I → J) (g : J → P) (x : P → M)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (S.pullAt hQ (g ∘ f) x).hom.app W = (S.pullAt hQ f (x ∘ g)).hom.app W ≫
      (S.pullAt hQ g x).hom.app ((restrict (groupFunctorPiMap G f)).obj W) := by
  obtain ⟨b, hb⟩ := (BasisBox.isDownDirectedCover hQ).covers x
  refine (cancel_epi (((S.localSystem hQ I).germ (BasisBox.reindex (g ∘ f) b) (x ∘ g ∘ f)
    (DiscBox.mem_box_reindex (g ∘ f) hb)).hom.app W)).1 ?_
  refine (S.germ_pullAt hQ (g ∘ f) b x hb W).trans ?_
  refine ((congrArg (· ≫ _) (S.germ_pullAt hQ f (BasisBox.reindex g b) (x ∘ g)
    (DiscBox.mem_box_reindex g hb) W)).trans
      (S.germ_pullAt hQ g b x hb _)).symm.trans ?_
  exact Category.assoc _ _ _

end BasisSystem

end FactorizationHomology.Bridge

end
