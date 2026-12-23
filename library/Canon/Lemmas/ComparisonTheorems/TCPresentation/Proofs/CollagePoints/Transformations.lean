import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.ChainTrans
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.HomOfPoints
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.IconOfPoints
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Members

/-!
# Transformations between diagrams that are written by collages

Let `X` and `Y` be diagrams of finite families of finitely cocomplete categories that are written by
the collages `B` and `B'`.  The transformations from `X` to `Y` that keep the indices and are
equivalences at the chains with one value are the morphisms of collages from `B` to `B'`, and their
modifications are the icons.

## Main results

* `ComparisonTheorems.TCPresentation.exists_writeFunctor_obj_iso`: every transformation of diagrams that
  keeps the indices and is an equivalence at the chains with one value is written by a morphism of
  collages.
* `ComparisonTheorems.TCPresentation.exists_equivalence_of_readings`: diagrams that are written by the
  same collage are equivalent.
* `ComparisonTheorems.TCPresentation.full_of_written`, `ComparisonTheorems.TCPresentation.faithful_of_written`,
  `ComparisonTheorems.TCPresentation.exists_iso_of_written`: the transformations that a functor gives are
  those that keep the indices if it reads as all morphisms of collages.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {N : ℕ} {B B' : Collage k (Fin (N + 1))}
  {X Y : Diagrams (chainShape.{w + 2} N) (RexOp.{w} k)}
  (ρ : PointReading B X.as) (ρ' : PointReading B' Y.as)

/-- The transformations between diagrams of families, applied to the spines of points. -/
abbrev readFunctor : (X ⟶ Y) ⥤ CatTrans (pointDiagram.{w + 2} B) (totalDiagram Y.as) :=
  totalFunctor ⋙ CatTrans.precomp ρ.trans

instance : (readFunctor (Y := Y) ρ).Faithful :=
  have := CatTrans.faithful_precomp (T := totalDiagram Y.as) ρ.trans ρ.isEquivalence_spine
  inferInstance

/-- A modification between the readings of two transformations is one of the transformations, if
these have the same maps of indices. -/
theorem exists_readFunctor_map_eq {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : (readFunctor ρ).obj σ ⟶ (readFunctor ρ).obj τ) :
    ∃ α : σ ⟶ τ, (readFunctor ρ).map α = m := by
  have := CatTrans.full_precomp (T := totalDiagram Y.as) ρ.trans ρ.isEquivalence_spine
  obtain ⟨m, rfl⟩ := (CatTrans.precomp ρ.trans).map_surjective m
  obtain ⟨α, rfl⟩ := exists_totalFunctor_map_eq h m
  exact ⟨α, rfl⟩

/-- Transformations with the same maps of indices and isomorphic readings are isomorphic. -/
theorem nonempty_iso_of_readFunctor {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : (readFunctor ρ).obj σ ≅ (readFunctor ρ).obj τ) : Nonempty (σ ≅ τ) := by
  obtain ⟨α, hα⟩ := exists_readFunctor_map_eq ρ h m.hom
  obtain ⟨β, hβ⟩ := exists_readFunctor_map_eq ρ (fun s => (h s).symm) m.inv
  exact ⟨⟨α, β,
    (readFunctor ρ).map_injective (by
      rw [Functor.map_comp, hα, hβ, m.hom_inv_id, CategoryTheory.Functor.map_id]),
    (readFunctor ρ).map_injective (by
      rw [Functor.map_comp, hα, hβ, m.inv_hom_id, CategoryTheory.Functor.map_id])⟩⟩

section Lift

variable (F : ∀ (i j : Fin (N + 1)) (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h)
  (hF : ∀ i j h, IsRightExactLinear k (F i j h)) (s : (chainShape.{w + 2} N) _⦋0⦌)

/-- The functor between the members at a chain that a functor on cells gives. -/
noncomputable def memberMap (j : Fin (Y.as.obj s).size) :
    (X.as.obj s).cat (Fin.cast ((ρ'.size_eq s).trans (ρ.size_eq s).symm) j) ⥤ (Y.as.obj s).cat j :=
  have := ρ.isEquivalence_cell s
  (ρ.cell s (Fin.cast ((ρ'.size_eq s).trans (ρ.size_eq s).symm) j)).inv ⋙
    F (chain s (Fin.cast (ρ'.size_eq s) j).castSucc) (chain s (Fin.cast (ρ'.size_eq s) j).succ)
      ((chain s).monotone Fin.castSucc_lt_succ.le) ⋙ ρ'.cell s j

/-- The 1-cell at a chain that functors on cells give. -/
noncomputable def cellMap : X.as.obj s ⟶ Y.as.obj s :=
  ofMembers ((ρ'.size_eq s).trans (ρ.size_eq s).symm) (memberMap ρ ρ' F s) fun j =>
    have := ρ.isEquivalence_cell s
    isRightExactLinear_comp (isRightExactLinear_inv (ρ.isRightExactLinear_cell s _))
      (isRightExactLinear_comp (hF _ _ _) (ρ'.isRightExactLinear_cell s j))

/-- The functor that takes a point over a chain to the members that the images of its cells are. -/
abbrev cellImage : (pointDiagram.{w + 2} B).obj s ⥤ (totalDiagram Y.as).obj s :=
  Functor.pi' fun j => cellFunctor (B.restrict (chain s)) _ _ Fin.castSucc_lt_succ.le ⋙
    F (chain s (Fin.cast (ρ'.size_eq s) j).castSucc) (chain s (Fin.cast (ρ'.size_eq s) j).succ)
      ((chain s).monotone Fin.castSucc_lt_succ.le) ⋙ ρ'.cell s j

/-- The 1-cell of functors on cells takes the spine of a point to the images of its cells. -/
noncomputable def cellMapIso :
    ρ.trans.app s ⋙ (cellMap ρ ρ' F hF s).functor ≅ cellImage ρ' F s :=
  have := ρ.isEquivalence_cell s
  NatIso.ofComponents (fun p => Pi.isoMk fun j => (F _ _ _ ⋙ ρ'.cell s j).mapIso
    ((ρ.cell s (Fin.cast ((ρ'.size_eq s).trans
      (ρ.size_eq s).symm) j)).asEquivalence.unitIso.symm.app
        (p.cell _ _ Fin.castSucc_lt_succ.le))) fun {p q} f => funext fun j => by
    let H := F (chain s (Fin.cast (ρ'.size_eq s) j).castSucc)
      (chain s (Fin.cast (ρ'.size_eq s) j).succ) ((chain s).monotone Fin.castSucc_lt_succ.le) ⋙
        ρ'.cell s j
    exact (H.map_comp _ _).symm.trans ((congrArg H.map
      ((ρ.cell s (Fin.cast ((ρ'.size_eq s).trans
        (ρ.size_eq s).symm) j)).asEquivalence.unitIso.inv.naturality
          (PointHom.app f _ _ Fin.castSucc_lt_succ.le))).trans (H.map_comp _ _))

include hF in
/-- A transformation from the points of a collage that is given by functors on cells is the reading
of a transformation of diagrams. -/
theorem exists_readFunctor_obj_iso (h : SameIndices X Y)
    (ψ : CatTrans (pointDiagram.{w + 2} B) (totalDiagram Y.as))
    (κ : ∀ s, ψ.app s ≅ cellImage ρ' F s) :
    ∃ σ : X ⟶ Y, KeepsIndices σ ∧ Nonempty ((readFunctor ρ).obj σ ≅ ψ) := by
  have : ∀ s, (ρ.trans.app s).IsEquivalence := ρ.isEquivalence_spine
  obtain ⟨σ, hσ, e⟩ := exists_totalFunctor_obj_eq (cellMap ρ ρ' F hF)
    (ρ.trans.descend ψ (fun s => (cellMap ρ ρ' F hF s).functor)
      fun s => cellMapIso ρ ρ' F hF s ≪≫ (κ s).symm) (fun _ => rfl)
    fun {s s'} e => funext fun i => Option.map_injective Fin.val_injective
      (Option.map_bind.trans (Option.map_eq_bind.symm.trans
        (h e i (Fin.cast ((ρ.size_eq s).trans (ρ'.size_eq s).symm) i) rfl)))
  refine ⟨σ, fun s i => ?_, ⟨(CatTrans.precomp ρ.trans).mapIso (eqToIso e) ≪≫
    ρ.trans.compDescendIso ψ (fun s => (cellMap ρ ρ' F hF s).functor)
      fun s => cellMapIso ρ ρ' F hF s ≪≫ (κ s).symm⟩⟩
  rw [hσ]
  rfl

end Lift

/-- The transformation of the diagrams of points of a morphism of collages. -/
abbrev collageTrans : CollageHom B B' ⥤ CatTrans (pointDiagram.{w + 2} B) (pointDiagram B') :=
  PointTrans.ofHom B B' ⋙ pointTransFunctor

/-- The morphisms of collages, followed by the spines of points. -/
abbrev writeFunctor : CollageHom B B' ⥤ CatTrans (pointDiagram.{w + 2} B) (totalDiagram Y.as) :=
  collageTrans ⋙ CatTrans.postcomp ρ'.trans

/-- Two diagrams that are written by the same collage are related by a transformation that carries
the spines of points in one to those in the other. -/
theorem exists_transfer (ρ : PointReading B X.as) (ρ' : PointReading B Y.as)
    (h : SameIndices X Y) :
    ∃ σ : X ⟶ Y, KeepsIndices σ ∧ Nonempty ((readFunctor ρ).obj σ ≅ ρ'.trans) :=
  exists_readFunctor_obj_iso ρ ρ' (fun _ _ _ => 𝟭 _) (fun _ _ _ => ⟨inferInstance, inferInstance,
    inferInstance⟩) h _ fun _ => Iso.refl _

section Transfer

variable {Z : Diagrams (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : PointReading B X.as)
  (ρ' : PointReading B Y.as) (ρ'' : PointReading B Z.as)

/-- An equation with more identities. -/
theorem ids_comp {C : Type*} [Category C] {x y : C} (a : x ⟶ y) : (𝟙 x ≫ 𝟙 x) ≫ a = a := by
  simp

/-- The identity carries spines of points to themselves. -/
def transferId : (readFunctor ρ).obj (𝟙 X) ≅ ρ.trans :=
  CatTrans.isoMk (fun _ => Functor.rightUnitor _) fun e p =>
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ((Category.id_comp _).trans
      (((CatTrans.compNaturality_hom_app ρ.trans (totalFunctor.obj (𝟙 X)) e p).trans
        (ids_comp ((ρ.trans.naturality e).hom.app p))).symm.trans (Category.comp_id _).symm))

/-- Transformations that carry spines of points to spines of points are composed. -/
def transferComp {σ : X ⟶ Y} {τ : Y ⟶ Z} (e : (readFunctor ρ).obj σ ≅ ρ'.trans)
    (e' : (readFunctor ρ').obj τ ≅ ρ''.trans) : (readFunctor ρ).obj (σ ≫ τ) ≅ ρ''.trans :=
  (CatTrans.precomp ρ.trans).mapIso (totalFunctorComp σ τ) ≪≫
    (CatTrans.compAssoc ρ.trans (totalFunctor.obj σ) (totalFunctor.obj τ)).symm ≪≫
      (CatTrans.postcomp (totalFunctor.obj τ)).mapIso e ≪≫ e'

/-- Two diagrams that are written by the same collage are equivalent, by transformations that keep
the indices. -/
theorem exists_equivalence_of_readings (ρ : PointReading B X.as) (ρ' : PointReading B Y.as)
    (h : SameIndices X Y) : ∃ (σ : X ⟶ Y) (τ : Y ⟶ X),
    KeepsIndices σ ∧ KeepsIndices τ ∧ Nonempty (σ ≫ τ ≅ 𝟙 X) ∧ Nonempty (τ ≫ σ ≅ 𝟙 Y) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ := exists_transfer ρ ρ' h
  obtain ⟨τ, hτ, ⟨e'⟩⟩ := exists_transfer ρ' ρ fun _ _ a i j hij => (h a j i hij.symm).symm
  exact ⟨σ, τ, hσ, hτ,
    nonempty_iso_of_readFunctor ρ ((hσ.comp hτ).index_eq (keepsIndices_id X))
      (transferComp ρ ρ' ρ e e' ≪≫ (transferId ρ).symm),
    nonempty_iso_of_readFunctor ρ' ((hτ.comp hσ).index_eq (keepsIndices_id Y))
      (transferComp ρ' ρ ρ' e' e ≪≫ (transferId ρ').symm)⟩

end Transfer

section Morphisms

/-- An equivalence is moved to the other side of an isomorphism. -/
noncomputable def isoCompInv {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {a : C ⥤ D} {b : D ⥤ E} [b.IsEquivalence] {c : C ⥤ F} {d : F ⥤ E} (e : a ⋙ b ≅ c ⋙ d) :
    a ≅ c ⋙ d ⋙ b.inv :=
  Functor.isoWhiskerLeft a b.asEquivalence.unitIso ≪≫ Functor.isoWhiskerRight e b.inv

section

variable (σ : X ⟶ Y) (φ : CatTrans (pointDiagram.{w + 2} B) (pointDiagram B'))
  (e : φ.comp ρ'.trans ≅ (readFunctor ρ).obj σ)

include e

/-- Over a chain of two elements, the map of points that a transformation reads as is given on cells
by a right exact linear functor. -/
theorem exists_onCells (hσ : KeepsIndices σ) {i j : Fin (N + 1)} (h : i ≤ j) :
    ∃ F : B.Cell i j h ⥤ B'.Cell i j h, IsRightExactLinear k F ∧
      Nonempty (φ.app (chainVertex (chainPair h)) ⋙
          cellFunctor (B'.restrict (chainPair h)) 0 1 zero_le_one ≅
        cellFunctor (B.restrict (chainPair h)) 0 1 zero_le_one ⋙ F) := by
  let s : (chainShape.{w + 2} N) _⦋0⦌ := chainVertex (chainPair h)
  let i₀ : Fin (X.as.obj s).size := Fin.cast (ρ.size_eq s).symm (0 : Fin 1)
  let j₀ : Fin (Y.as.obj s).size := Fin.cast (ρ'.size_eq s).symm (0 : Fin 1)
  have hi : (σ.app s).index i₀ = some j₀ := Option.map_injective Fin.val_injective (hσ s i₀)
  obtain ⟨M, hM, e₁⟩ := exists_functor_comp_eval_eq (σ.app s) hi fun i' _ =>
    Fin.cast_injective (ρ.size_eq s) (Subsingleton.elim (α := Fin 1) _ _)
  let c : B.Cell i j h ⥤ (X.as.obj s).cat i₀ := ρ.cell s i₀
  let b : B'.Cell i j h ⥤ (Y.as.obj s).cat j₀ := ρ'.cell s j₀
  have hb : b.IsEquivalence := ρ'.isEquivalence_cell s j₀
  refine ⟨(c ⋙ M) ⋙ b.inv, ?_, ⟨isoCompInv (b := b) (d := c ⋙ M) ?_⟩⟩
  · exact isRightExactLinear_comp (isRightExactLinear_comp (ρ.isRightExactLinear_cell s i₀) hM)
      (isRightExactLinear_inv (ρ'.isRightExactLinear_cell s j₀))
  · exact Functor.isoWhiskerRight (CatTrans.appIso e s) (Pi.eval _ j₀) ≪≫
      Functor.isoWhiskerLeft (ρ.spine s) (eqToIso e₁)

/-- Over an element, the map of points that a transformation reads as is an equivalence if the
transformation is one. -/
theorem isEquivalence_app (i : Fin (N + 1))
    (h : (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    (φ.app (chainVertex (chainPair (le_refl i)))).IsEquivalence := by
  let s : (chainShape.{w + 2} N) _⦋0⦌ := chainVertex (chainPair (le_refl i))
  have h₁ : (ρ.trans.app s).IsEquivalence := ρ.isEquivalence_spine s
  have h₂ : (ρ'.trans.app s).IsEquivalence := ρ'.isEquivalence_spine s
  have h₃ : ((totalFunctor.obj σ).app s).IsEquivalence := h
  have h₄ : (((readFunctor ρ).obj σ).app s).IsEquivalence :=
    Functor.isEquivalence_trans (ρ.trans.app s) ((totalFunctor.obj σ).app s)
  have h₅ := Functor.isEquivalence_of_iso (CatTrans.appIso e s).symm
  exact Functor.isEquivalence_of_comp_right _ (ρ'.trans.app s)

end

/-- Every transformation that keeps the indices and is an equivalence at the chains with one value
is written by a morphism of collages. -/
theorem exists_writeFunctor_obj_iso (σ : X ⟶ Y) (hσ : KeepsIndices σ)
    (h : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ G : CollageHom B B', Nonempty ((readFunctor ρ).obj σ ≅ (writeFunctor ρ').obj G) := by
  obtain ⟨φ, ⟨e⟩⟩ := CatTrans.exists_comp_iso ρ'.trans ρ'.isEquivalence_spine
    ((readFunctor ρ).obj σ)
  obtain ⟨G, ⟨e'⟩⟩ := (ofCatTrans φ).exists_iso_ofHom
    (fun i j hij => exists_onCells ρ ρ' σ φ e hσ hij) fun i => isEquivalence_app ρ ρ' σ φ e i (h i)
  exact ⟨G, ⟨e.symm ≪≫ (CatTrans.postcomp ρ'.trans).mapIso
    ((ofCatTransIso φ).symm ≪≫ pointTransFunctor.mapIso e')⟩⟩

instance : (writeFunctor (B := B) ρ').Faithful :=
  have := CatTrans.faithful_postcomp (A := pointDiagram B) ρ'.trans ρ'.isEquivalence_spine
  have := (PointTrans.fullyFaithfulOfHom B B').faithful
  inferInstance

instance : (writeFunctor (B := B) ρ').Full :=
  have := CatTrans.full_postcomp (A := pointDiagram B) ρ'.trans ρ'.isEquivalence_spine
  have := (PointTrans.fullyFaithfulOfHom B B').full
  inferInstance

variable {C : Type u₁} [Category.{v₁} C] (E : C ⥤ CollageHom B B') (F : C ⥤ (X ⟶ Y))
  (e : F ⋙ readFunctor ρ ≅ E ⋙ writeFunctor ρ')

include e

/-- A family of transformations that is written by morphisms of collages has all modifications if
these have all icons. -/
theorem full_of_written [E.Full] : F.Full :=
  have : (F ⋙ readFunctor ρ).Full := Functor.Full.of_iso e.symm
  Functor.Full.of_comp_faithful F (readFunctor ρ)

/-- A family of transformations that is written by morphisms of collages is faithful if these are
so. -/
theorem faithful_of_written [E.Faithful] : F.Faithful :=
  have : (F ⋙ readFunctor ρ).Faithful := Functor.Faithful.of_iso e.symm
  Functor.Faithful.of_comp F (readFunctor ρ)

/-- A family of transformations that is written by all morphisms of collages contains, up to
isomorphism, all transformations that keep the indices and are equivalences at the chains with one
value. -/
theorem exists_iso_of_written [E.EssSurj] (hF : ∀ c, KeepsIndices (F.obj c)) (σ : X ⟶ Y)
    (hσ : KeepsIndices σ)
    (h : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ c, Nonempty (F.obj c ≅ σ) := by
  obtain ⟨G, ⟨e'⟩⟩ := exists_writeFunctor_obj_iso ρ ρ' σ hσ h
  exact ⟨E.objPreimage G, nonempty_iso_of_readFunctor ρ ((hF _).index_eq hσ)
    (e.app _ ≪≫ (writeFunctor ρ').mapIso (E.objObjPreimageIso G) ≪≫ e'.symm)⟩

end Morphisms

end ComparisonTheorems.TCPresentation
