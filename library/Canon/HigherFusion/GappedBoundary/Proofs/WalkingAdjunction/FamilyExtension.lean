import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.Condensation.Proofs.Fibration.Underlying
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.NerveDwyerKan
import Canon.HigherFusion.Condensation.Proofs.Restriction.Part
import Canon.HigherFusion.Condensation.Proofs.Restriction.PrecompForget

/-!
# The nerve of a family equivalent to slices maps to the base

Let each member of a family over a complete base evaluate to a slice by an injective fibration
which is a levelwise weak equivalence. The pairs of compatible maps between members and between
slices are then equivalent to either, so the nerve of slices gives a map from the nerve of the
family to the base. It takes a map between two members to the arrow at the evaluation of its value
at a point over the point of the slice.

## Main definitions

* `HigherFusion.evalAtPoint p`: the value of the maps out of a diagram at one of its points.

## Main results

* `HigherFusion.exists_familyNerveMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion

open Canon HigherCat HigherCat.NUpleSimplicialSpace Condensation

attribute [local implicit_reducible] FamilyOver Pairs

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}

section Invariance

variable {x x' z z' : Over B}

/-- At an index, composition after is a base change of composition of maps of diagrams. -/
theorem isPullback_mapsAlongLevels_postcomp (x : Over B) (g : z ⟶ z') (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback (mapsAlongForget x z k) ((mapsAlongLevels.postcomp x g).app k)
      (mapSpace.postcomp _ g.left) (mapsAlongForget x z' k) := by
  refine IsPullback.of_bot ?_ ?_ (isPullback_mapsAlongForget x z' k)
  · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _),
      ← mapSpace.postcomp_comp, Over.w]
    exact isPullback_mapsAlongForget x z k
  · refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
    refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
    ext a
    rfl

/-- Composition after with an injective fibration is a levelwise fibration of spaces of
morphisms. -/
theorem fibration_mapsAlongLevels_postcomp (x : Over B) (g : z ⟶ z')
    (hg : IsInjectiveFibration g.left) (k : (MultiSimplex n)ᵒᵖ) :
    Fibration ((mapsAlongLevels.postcomp x g).app k) := by
  have := hg.fibration_postcomp
    (x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback
    (isPullback_mapsAlongLevels_postcomp x g k)
    ((SSet.modelCategoryQuillen.fibration_iff (mapSpace.postcomp _ g.left)).1 this))

variable (hB : IsInjectivelyFibrant B) (hz : IsInjectiveFibration z.hom)

include hB hz

/-- Composition after with a levelwise weak equivalence of fibrant diagrams over the base is a
weak equivalence of spaces of morphisms. -/
theorem isWeakEquivalence_mapsAlongLevels_postcomp_of_levelwise (x : Over B) (g : z ⟶ z')
    (hz' : IsInjectiveFibration z'.hom) (hg : IsLevelwiseWeakEquivalence g.left)
    (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((mapsAlongLevels.postcomp x g).app k) := by
  have := hz.fibration_postcomp (x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have := hz'.fibration_postcomp (x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have := mapSpace.kanComplex
    (X := x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) hB
  have := kanComplex_stdSimplex_zero.{u}
  exact (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_of_squares
    (isPullback_mapsAlongForget x z k) (isPullback_mapsAlongForget x z' k)
    (a := mapSpace.postcomp _ g.left) (b := 𝟙 _) (c := 𝟙 _)
    (isPullback_mapsAlongLevels_postcomp x g k).w.symm
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [Category.comp_id, ← mapSpace.postcomp_comp, Over.w])
    (by rw [Category.comp_id, Category.id_comp])
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg (hz.isInjectivelyFibrant hB)
      (hz'.isInjectivelyFibrant hB) _) (.id _) (.id _))

/-- Composition before with a levelwise weak equivalence is a weak equivalence of spaces of
morphisms. -/
theorem isWeakEquivalence_mapsAlongLevels_precomp_of_levelwise (f : x ⟶ x')
    (hf : IsLevelwiseWeakEquivalence f.left) (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((mapsAlongLevels.precomp f z).app k) := by
  have := hz.fibration_postcomp (x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have := hz.fibration_postcomp (x'.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop)))
  have := mapSpace.kanComplex
    (X := x.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) hB
  have := mapSpace.kanComplex
    (X := x'.left ⊗ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) hB
  have := kanComplex_stdSimplex_zero.{u}
  have hR : IsLevelwiseWeakEquivalence
      (f.left ▷ mapSpace.uliftCorep (op ((zeroFirst n).obj k.unop))) := fun j =>
    (hf j).whiskerRight _
  exact (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_of_squares
    (isPullback_mapsAlongForget x' z k) (isPullback_mapsAlongForget x z k)
    (a := mapSpace.precomp _ z.left) (b := 𝟙 _) (c := mapSpace.precomp _ B)
    (mapsAlongLevels.precomp_forget f z k) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (postcomp_precomp _ _)
    (by rw [Category.id_comp, mapPoint_precomp, alongBase, alongBase,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w])
    (mapSpace.isWeakEquivalence_precomp_of_levelwise hR (hz.isInjectivelyFibrant hB)) (.id _)
    (mapSpace.isWeakEquivalence_precomp_of_levelwise hR hB))

end Invariance

/-- The value at a point of a diagram over the base of the maps out of it, over the point of
their shape. -/
def evalAtPoint {x : Over B} {k : (MultiSimplex n)ᵒᵖ}
    (p : (x.left.obj (op (consIndex 0 k))) _⦋0⦌) (z : Over B) :
    (mapsAlongLevels x z).obj k ⟶ z.left.obj (op (consIndex 0 k)) where
  app l := ↾fun f => (f.1.app (op (consIndex 0 k))).app l
    (((x.left.obj (op (consIndex 0 k))).map (SimplexCategory.const l.unop ⦋0⦌ 0).op p,
      shapePoint 0 k l) : (x.left.obj (op (consIndex 0 k))).obj l ×
        (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex 0 k))).obj l)
  naturality l l' ψ := ConcreteCategory.hom_ext _ _ fun f => by
    refine Eq.trans ?_ (NatTrans.naturality_apply (f.1.app (op (consIndex 0 k))) ψ _)
    refine congrArg ((f.1.app (op (consIndex 0 k))).app l') (Prod.ext ?_ (Prod.ext
      (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_)))
      (SSet.stdSimplex.objEquiv.injective ?_)))
    · refine Eq.trans (congrArg (fun g => (x.left.obj (op (consIndex 0 k))).map g p)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _) :
          (SimplexCategory.const l'.unop ⦋0⦌ 0).op =
            (SimplexCategory.const l.unop ⦋0⦌ 0).op ≫ ψ)) ?_
      exact ConcreteCategory.congr_hom
        ((x.left.obj (op (consIndex 0 k))).map_comp _ ψ) p
    · induction j using Fin.cases with
      | zero => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
      | succ j => exact Category.comp_id (𝟙 (k.unop j))
    · change 𝟙 l'.unop ≫ ψ.unop = ψ.unop ≫ 𝟙 l.unop
      simp

variable {ι : Type u} {y : ι → NUpleSimplicialSpace.Obj (n := n + 1) B} {P : ι → Over B}
  (ev : ∀ i, P i ⟶ slices (B := B) y i) (hB : IsInjectivelyFibrant B)
  (hBc : IsCompleteNFoldSegal (n := n + 1) B)
  (hev : ∀ i, IsInjectiveFibration (ev i).left)
  (hevw : ∀ i, IsLevelwiseWeakEquivalence (ev i).left)

include hB hBc hev hevw

/-- **The nerve of a family equivalent to slices maps to the base.** It takes a map between two
members to the arrow at the evaluation of its value at any point over the point of the slice. -/
theorem exists_familyNerveMap :
    ∃ ψ : enrichedNerve (n := n) (FamilyOver P) ⟶ B,
      ∀ (i j : ι) (k : (MultiSimplex n)ᵒᵖ) (f : ((mapsAlongLevels (P i) (P j)).obj k) _⦋0⦌)
        (p : ((P i).left.obj (op (consIndex 0 k))) _⦋0⦌),
        (((ev i).left.app _).app (op ⦋0⦌) p).1 = degenerateAt B (y i) _ (op ⦋0⦌) →
        SSet.π₀.mk ((ψ.app (op (consIndex 1 k))).app (op ⦋0⦌)
            (((homToArrows (C := FamilyOver P) i j).app k).app (op ⦋0⦌) f)) =
          SSet.π₀.mk (((sliceInclusion B (y j)).app k).app (op ⦋0⦌)
            (((ev j).left.app _).app (op ⦋0⦌)
              ((evalAtPoint p (P j)).app (op ⦋0⦌) f))) := by
  let φ := FamilyAction.self (n := n) P
  have hS : ∀ i, IsInjectiveFibration (slices (B := B) y i).hom := fun i =>
    isInjectiveFibration_sliceProj B (y i) hB
  have hP : ∀ i, IsInjectiveFibration (P i).hom := fun i =>
    Over.w (ev i) ▸ (hev i).comp (hS i)
  have kP : ∀ (i j : FamilyOver P) k,
      SSet.KanComplex ((enrichedHom (n := n) i j).obj k) := fun i j k =>
    kanComplex_mapsAlongLevels_obj (x := P i) (hP j) hB k
  have kS : ∀ (i j : FamilyOver (slices (B := B) y)) k,
      SSet.KanComplex ((enrichedHom (n := n) i j).obj k) := fun i j k =>
    kanComplex_mapsAlongLevels_obj (x := slices (B := B) y i) (hS j) hB k
  have hpost : ∀ i j k, HigherCat.IsWeakEquivalence
      ((mapsAlongLevels.postcomp (P i) (ev j)).app k) := fun i j k =>
    isWeakEquivalence_mapsAlongLevels_postcomp_of_levelwise hB (hP j) (P i) (ev j) (hS j)
      (hevw j) k
  have hpre : ∀ i j k, HigherCat.IsWeakEquivalence
      ((mapsAlongLevels.precomp (ev i) (slices (B := B) y j)).app k) := fun i j k =>
    isWeakEquivalence_mapsAlongLevels_precomp_of_levelwise hB (hS j) (ev i) (hevw i) k
  have hsq : ∀ i j k, IsPullback ((pullback.fst _ _ : pairsHom φ ev i j ⟶ _).app k)
      ((pullback.snd _ _ : pairsHom φ ev i j ⟶ _).app k)
      ((mapsAlongLevels.postcomp (P i) (ev j)).app k)
      ((mapsAlongLevels.precomp (ev i) (slices (B := B) y j)).app k) := fun i j k => by
    have h := Pairs.isPullback_app φ ev i j k
    exact h
  have kPairs : ∀ (i j : Pairs φ ev) k,
      SSet.KanComplex ((enrichedHom (n := n) i j).obj k) := fun i j k => by
    have := fibration_mapsAlongLevels_postcomp (P i) (ev j) (hev j) k
    have : Fibration ((pullback.snd _ _ : pairsHom φ ev i j ⟶ _).app k) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback (hsq i j k)
        ((SSet.modelCategoryQuillen.fibration_iff _).1 this))
    have := kS i j k
    exact isFibrant_of_fibration ((pullback.snd _ _ : pairsHom φ ev i j ⟶ _).app k)
  have hsnd : ∀ (i j : Pairs φ ev) k,
      HigherCat.IsWeakEquivalence (((Pairs.sndFunctor φ ev).map i j).app k) := fun i j k => by
    have : SSet.KanComplex ((mapsAlongLevels (P i) (slices (B := B) y j)).obj k) :=
      kanComplex_mapsAlongLevels_obj (x := P i) (hS j) hB k
    have := fibration_mapsAlongLevels_postcomp (P i) (ev j) (hev j) k
    exact isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback (hsq i j k)
      ((Bridge.isWeakEquivalence_iff _).2 (hpost i j k)).rlp_of_fibration)
  have hfst : ∀ (i j : Pairs φ ev) k,
      HigherCat.IsWeakEquivalence (((Pairs.fstFunctor φ ev).map i j).app k) := fun i j k => by
    refine IsWeakEquivalence.of_comp_right (hpost i j k) ?_
    exact ((hsq i j k).w.symm ▸ (hsnd i j k).comp (hpre i j k))
  have sS : ∀ (i j : FamilyOver (slices (B := B) y)),
      IsNFoldSegal (enrichedHom (n := n) i j) := fun i j =>
    isNFoldSegal_mapsAlongLevels_slice (y i) (y j) hB hBc.1.1 hBc.1
  have sPairs : ∀ i j : Pairs φ ev, IsNFoldSegal (enrichedHom (n := n) i j) := fun i j =>
    (isNFoldSegal_iff_of_levelwise ((Pairs.sndFunctor φ ev).map i j) (kPairs i j)
      (kS i j) (hsnd i j)).2 (sS i j)
  have sP : ∀ i j : FamilyOver P, IsNFoldSegal (enrichedHom (n := n) i j) := fun i j =>
    (isNFoldSegal_iff_of_levelwise ((Pairs.fstFunctor φ ev).map i j) (kPairs i j)
      (kP i j) (hfst i j)).1 (sPairs i j)
  let Φ : enrichedNerve (n := n) (Pairs φ ev) ⟶ B :=
    enrichedNerveMap (Pairs.sndFunctor φ ev) ≫ sliceNerveMap B y
  have hDK := isDwyerKanEquivalence_enrichedNerveMap (Pairs.fstFunctor φ ev)
    (fun i => ⟨i, rfl⟩) kPairs kP hfst
  obtain ⟨c, hc⟩ := (isWeakEquivalence_precomp_of_isDwyerKanEquivalence hDK
    (isNFoldSegal_enrichedNerve kPairs sPairs) (isNFoldSegal_enrichedNerve kP sP)
    hBc).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans Φ))
  obtain ⟨ψ, rfl⟩ := exists_ofNatTrans_eq hB c
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc
  refine ⟨ψ, fun i j k f p hp => ?_⟩
  obtain ⟨c', hc'⟩ := (hfst i j k).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨g, rfl⟩ := c'.mk_surjective
  rw [SSet.mapπ₀_mk] at hc'
  let K : (MultiSimplex (n + 1))ᵒᵖ := op (consIndex 1 k)
  let g' : ((enrichedNerve (n := n) (Pairs φ ev)).obj K) _⦋0⦌ :=
    ((homToArrows (C := Pairs φ ev) i j).app k).app (op ⦋0⦌) g
  have hψ : SSet.π₀.mk (((enrichedNerveMap (Pairs.fstFunctor φ ev) ≫ ψ).app K).app _ g') =
      SSet.π₀.mk ((Φ.app K).app _ g') := by
    have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt K g')) hc
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans,
      coherentNat.evalAt_ofNatTrans] at h
  have hL : SSet.π₀.mk ((ψ.app K).app (op ⦋0⦌)
        (((homToArrows (C := FamilyOver P) i j).app k).app (op ⦋0⦌) f)) =
      SSet.π₀.mk (((enrichedNerveMap (Pairs.fstFunctor φ ev) ≫ ψ).app K).app _ g') := by
    refine Eq.trans (congrArg (SSet.mapπ₀ ((homToArrows (C := FamilyOver P) i j).app k ≫
      ψ.app K)) hc').symm ?_
    refine congrArg SSet.π₀.mk (congrArg ((ψ.app K).app (op ⦋0⦌)) ?_)
    exact (mk₁_comp (levelFunctor (Pairs.fstFunctor φ ev) k (op ⦋0⦌))
      (x := (i : LevelCat (Pairs φ ev) k (op ⦋0⦌))) (y := j) g).symm
  let G : ((mapsAlongLevels (slices (B := B) y i) (slices (B := B) y j)).obj k) _⦋0⦌ :=
    ((pullback.snd _ _ : pairsHom φ ev i j ⟶ _).app k).app (op ⦋0⦌) g
  let s : ((slice B (y i)).obj (op (consIndex 0 k))) _⦋0⦌ :=
    ⟨degenerateAt B (y i) _ _, fun _ h _ => degenerateAt_map B (y i) h.op _⟩
  have hG : (Φ.app K).app _ g' = ((sliceInclusion B (y j)).app k).app (op ⦋0⦌)
      (applyHom (i := (i : LevelCat (FamilyOver (slices y)) k (op ⦋0⦌))) (j := j) G s) := by
    refine (congrArg ((sliceNerveMap B y).app K |>.app (op ⦋0⦌))
      (mk₁_comp (levelFunctor (Pairs.sndFunctor φ ev) k (op ⦋0⦌))
        (x := (i : LevelCat (Pairs φ ev) k (op ⦋0⦌))) (y := j) g)).trans ?_
    refine (congrArg (act B (relabelIndex K)) (chainSimplex_one y (k := k) (l := op ⦋0⦌)
      (i := (i : LevelCat (FamilyOver (slices y)) k (op ⦋0⦌))) (j := j) G)).trans ?_
    refine (act_comp B _ _ _).trans (congrArg (fun t => act B t _) (funext fun m => ?_))
    induction m using Fin.cases with
    | zero => exact Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))
    | succ m => exact Category.id_comp (𝟙 (k.unop m))
  have hpt : ((ev j).left.app _).app (op ⦋0⦌) ((evalAtPoint p (P j)).app (op ⦋0⦌)
        (((pullback.fst _ _ : pairsHom φ ev i j ⟶ _).app k).app (op ⦋0⦌) g)) =
      applyHom (i := (i : LevelCat (FamilyOver (slices y)) k (op ⦋0⦌))) (j := j) G s := by
    refine Eq.trans (congrArg (fun t => ((evalAtPoint p (slices (B := B) y j)).app (op ⦋0⦌)) t)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hsq i j k).w (op ⦋0⦌)) g)) ?_
    refine congrArg (fun t => (G.1.app (op (consIndex 0 k))).app (op ⦋0⦌)
      ((t, shapePoint 0 k (op ⦋0⦌)) : ((slice B (y i)).obj (op (consIndex 0 k))) _⦋0⦌ ×
        (((levelShape.{u} n).obj (k.unop, ⦋0⦌)).obj (op (consIndex 0 k))) _⦋0⦌)) ?_
    refine Eq.trans (congrArg (((ev i).left.app _).app (op ⦋0⦌)) ?_) (Subtype.ext hp)
    exact (congrArg (fun h => ((P i).left.obj (op (consIndex 0 k))).map h p)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))))).trans
        (ConcreteCategory.congr_hom (((P i).left.obj (op (consIndex 0 k))).map_id (op ⦋0⦌)) p)
  refine hL.trans (hψ.trans ((congrArg SSet.π₀.mk (hG.trans (congrArg _ hpt.symm))).trans ?_))
  exact congrArg (SSet.mapπ₀ (evalAtPoint p (P j) ≫ (ev j).left.app _ ≫
    (sliceInclusion B (y j)).app k)) hc'

end HigherFusion
