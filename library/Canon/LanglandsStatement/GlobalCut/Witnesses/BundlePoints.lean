import Canon.Lemmas.LanglandsStatement.GlobalChain.HeckeChains
import Canon.Lemmas.FurtherNotions.GlobalCut.Morphisms

/-!
# The bundle at a cut of the chains over an operation

The chains over the identity of the module without labels are the points of the stack of bundles,
by their bundle on the curve.  Those by which one Hecke colour acts are the points of the Hecke
stack: the bundle at the cut before it is the first of such a point, and that at the cut after it
is the modified one.

## Main results

* `FurtherNotions.GlobalCut.atCut`: the functor to the stack of bundles.
* `FurtherNotions.GlobalCut.isEquivalence_atCut`, `FurtherNotions.GlobalCut.exists_equivalence`.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.GlobalCutFixtures
open LanglandsTheory.ColourChains (constantChain constantFst nodeι)
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains

namespace FurtherNotions.GlobalCut

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G] {ρ ρ' ρ'' : ModuleOperation.{w}}

/-- A cut of an operation as one of an equal operation. -/
abbrev castCut (h : ρ' = ρ) (c : GlobalCut ρ) : GlobalCut ρ' :=
  h ▸ c

/-- A cut lies below its lift along the identity. -/
theorem castCut_le (h : ρ' = ρ) (h' : ρ'' = ρ) (c : GlobalCut ρ) {f : ρ' ⟶ ρ''}
    (hf : f = eqToHom h ≫ 𝟙 ρ ≫ eqToHom h'.symm) :
    (castCut h c).1 ≤ (castCut h' c).1.lift f := by
  subst h h' hf
  simp only [eqToHom_refl, Category.comp_id]
  exact c.1.lift_id.ge

variable {X G} in
/-- A cut lies below its lift along a morphism of the chains over the operation. -/
theorem le_lift (c : GlobalCut ρ) {A B : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ}
    (f : A ⟶ B) :
    (castCut A.2 c).1 ≤ (castCut B.2 c).1.lift (GlobalChain.Hom.operation f.1) :=
  have := f.2
  castCut_le A.2 B.2 c (IsHomLift.fac' GlobalChain.toOperation (𝟙 ρ) f.1)

/-- The bundle at a cut of the chains over an operation. -/
def atCut (c : GlobalCut ρ) :
    (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ ⥤ BunPoint X G where
  obj A := A.1.cutBundle (castCut A.2 c).1 (castCut A.2 c).2
  map f := GlobalChain.cutMap f.1 (le_lift c f)
  map_id _ := GlobalChain.cutMap_id _ _
  map_comp f g := GlobalChain.cutMap_comp f.1 g.1 _ _ _

variable {X G} in
/-- A bundle that restricts to those of a chain is its bundle at each cut. -/
theorem nonempty_obj_iso (c : GlobalCut ρ)
    (A : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ)
    {P : SchemeTorsor G (X ⊗ testScheme A.1.algebra)}
    (e : ∀ n, SchemeTorsor.MapOver (nodeι A.1.points n) (A.1.torsor n) P) :
    Nonempty ((atCut X G c).obj A ≅ ⟨A.1.algebra, P⟩) :=
  ⟨(cutIso (D := castCut A.2 c) (e _)).symm⟩

/-- The functor takes the maps of bundles at the cut. -/
theorem atCut_map (c : GlobalCut ρ) {A B : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ}
    (f : A ⟶ B) : (atCut X G c).map f = GlobalChain.cutMap f.1 (le_lift c f) := by
  simp only [atCut]

theorem existsUnique_map_eq {A B : (GlobalChain.toOperation (X := X) (G := G)).Fiber still.{w}}
    (c : GlobalCut still.{w}) (m : (atCut X G c).obj A ⟶ (atCut X G c).obj B) :
    ∃! f : A ⟶ B, (atCut X G c).map f = m := by
  obtain ⟨f, ⟨_, hf⟩, hu⟩ := existsUnique_cutMap_eq A.2 B.2 (D := castCut A.2 c)
    (c := castCut B.2 c) m
  exact ⟨⟨f, IsHomLift.of_fac' _ _ _ A.2 B.2 (hom_still A.2 B.2 _ _)⟩, (atCut_map X G c _).trans hf,
    fun g hg => Subtype.ext (hu _ ⟨le_lift c g, (atCut_map X G c g).symm.trans hg⟩)⟩

/-- **Chains over the identity of the module** without labels are the points of the stack of
bundles. -/
theorem isEquivalence_atCut (c : GlobalCut still.{w}) : (atCut X G c).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => (existsUnique_map_eq X G c _).unique h rfl⟩
  full := ⟨fun m => (existsUnique_map_eq X G c m).exists⟩
  essSurj := ⟨fun P => ⟨⟨constantChain still (fun i => Fin.elim0 i) P.torsor, rfl⟩,
    nonempty_obj_iso c _ (constantFst P.torsor)⟩⟩

section Towers

variable {m : ℕ} {a : Fin m → Fin ρ.src.points.index.card} {ι : Fin m → Type u}
  [∀ i, Fintype (ι i)] {l : ∀ i, ι i → Fin ρ.tgt.size}

/-- The bundle at the cut before a modification is the first one of its point of the Hecke
stack. -/
theorem nonempty_source_iso (ha : IsSteps a) (hl : HasLabels l a) (i : Fin m) :
    Nonempty (BundleTower.stepFunctor X G l i ⋙ (heckeSource X G (ι i)).toFunctor ≅
      toFibre X G ha hl ⋙ atCut X G ⟨ha.cut i.castSucc, rfl⟩) :=
  ⟨NatIso.ofComponents
    (fun T => cutIso (A := chain (frame ha hl T)) (D := ⟨ha.cut i.castSucc, rfl⟩)
      (P := T.bundle i.castSucc) ((frame ha hl T (ha.cut i.castSucc)).bundle _ le_rfl))
    fun {T T'} f => comp_cutIso (A := chain (frame ha hl T)) (B := chain (frame ha hl T'))
      (D := ⟨ha.cut i.castSucc, rfl⟩) (c := ⟨ha.cut i.castSucc, rfl⟩) _ _ (chainMap _ _ f)
      (ha.cut i.castSucc).lift_id.ge
      ((heckeSource X G (ι i)).map (BundleTower.stepMap f i)) (BundleTower.stepMap_map f i)
      ((congrArg ((torsorMap _ _ f _).hom ≫ ·) (restrict_bundle _ _ _ le_rfl)).trans
        ((torsorMap_bundle _ _ f _ _ (ha.cut i.castSucc).lift_id.ge).trans
          (congrArg (_ ≫ ·) (BundleTower.stepMap_source f i).symm)))⟩

/-- The bundle at the cut after a modification is the modified one. -/
theorem nonempty_modified_iso (ha : IsSteps a) (hl : HasLabels l a) (i : Fin m) :
    Nonempty (BundleTower.stepFunctor X G l i ⋙ (heckeModified X G (ι i)).toFunctor ≅
      toFibre X G ha hl ⋙ atCut X G ⟨ha.cut i.succ, rfl⟩) :=
  ⟨NatIso.ofComponents
    (fun T => cutIso (A := chain (frame ha hl T)) (D := ⟨ha.cut i.succ, rfl⟩)
      (P := T.bundle i.succ) ((frame ha hl T (ha.cut i.succ)).bundle _ le_rfl))
    fun {T T'} f => comp_cutIso (A := chain (frame ha hl T)) (B := chain (frame ha hl T'))
      (D := ⟨ha.cut i.succ, rfl⟩) (c := ⟨ha.cut i.succ, rfl⟩) _ _ (chainMap _ _ f)
      (ha.cut i.succ).lift_id.ge
      ((heckeModified X G (ι i)).map (BundleTower.stepMap f i)) (BundleTower.stepMap_map f i)
      ((congrArg ((torsorMap _ _ f _).hom ≫ ·) (restrict_bundle _ _ _ le_rfl)).trans
        ((torsorMap_bundle _ _ f _ _ (ha.cut i.succ).lift_id.ge).trans
          (congrArg (_ ≫ ·) (BundleTower.stepMap_target f i).symm)))⟩

end Towers

/-- Functors that agree on a category agree along its equivalences. -/
theorem nonempty_iso_trans {C D E B : Type*} [Category C] [Category D] [Category E] [Category B]
    (F : C ⥤ D) [F.IsEquivalence] (K : C ⥤ E) [K.IsEquivalence] {S : D ⥤ B} {T : E ⥤ B}
    (e : Nonempty (F ⋙ S ≅ K ⋙ T)) :
    Nonempty (S ≅ (F.asEquivalence.symm.trans K.asEquivalence).functor ⋙ T) :=
  e.map fun e => S.leftUnitor.symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso.symm S ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F.inv e ≪≫ (Functor.associator _ _ _).symm

/-- **The chains by which one colour acts are the points of the Hecke stack**, with the two bundles
of a point at the cuts before and after the colour. -/
theorem exists_equivalence {a : Fin ρ.src.points.index.card}
    (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ e : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)) ≌
        (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ, ∀ c : GlobalCut ρ,
      (c.1.inputs = ∅ →
        Nonempty ((heckeSource X G _).toFunctor ≅ e.functor ⋙ atCut X G c)) ∧
      (c.1.inputs = {a} →
        Nonempty ((heckeModified X G _).toFunctor ≅ e.functor ⋙ atCut X G c)) := by
  have h := HeckeChains.isSteps ha
  have hl := HeckeChains.hasLabels hr
  refine ⟨(HeckeChains.toHecke X G _).asEquivalence.symm.trans (toFibre X G h hl).asEquivalence,
    fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · obtain rfl : c = ⟨h.cut 0, rfl⟩ :=
      Subtype.ext (GlobalNode.ext (h.inputs_eq_cut (i := 0) (by simp [hc])) c.2)
    exact nonempty_iso_trans (HeckeChains.toHecke X G _) (toFibre X G h hl)
      (nonempty_source_iso X G h hl 0)
  · obtain rfl : c = ⟨h.cut 1, rfl⟩ :=
      Subtype.ext (GlobalNode.ext (h.inputs_eq_cut (i := 1) (by simp [hc])) c.2)
    exact nonempty_iso_trans (HeckeChains.toHecke X G _) (toFibre X G h hl)
      (nonempty_modified_iso X G h hl 0)

end FurtherNotions.GlobalCut

end
