import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Completion.FullyFaithful
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.Condensation.Proofs.HoHom
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ArrowCell
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Restriction
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentDiscreteValues
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Split cocones are colimit cocones

If a functor `v` out of the cocone shape of `J` keeps the tip terminal and its restriction to `J`
has a left adjoint, then in a complete 2-fold Segal space every cocone which extends along `v` is
a colimit cocone. The arrows from a cocone into a constant diagram are the maps over it into the
arrows into the constant, a right fibration; there restriction to the diagram is a weak
equivalence.

## Main results

* `HigherFusion.SplitColimits.isColimitCocone_of_adjunction`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.NUpleSimplicialSpace (homSpaceMap objMap)

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- A levelwise weak equivalence of diagrams of Kan complexes is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_levels {n : ℕ} {X Y : NUpleSimplicialSpace.{0} n} (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : ∀ K, HigherCat.IsWeakEquivalence (f.app K)) : IsDwyerKanEquivalence f := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    refine ⟨fun y => ?_, fun x x' =>
      ih (homSpaceMap f x x')
        (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _)
        (fun K => isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h K)⟩
    obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.surjective (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have := kY (op (zeroIndex (n + 1)))
    exact ⟨x, isEquivalentObj_of_nonempty_edge Y (HigherCat.nonempty_edge_of_π₀_mk_eq _ hc)⟩

/-- The cobar construction of a complete fold Segal space is a Segal space. -/
theorem isNUpleSegalSpace_replacement {n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    (hX : IsCompleteNFoldSegal X) :
    MultiSimplicialSpace.IsNUpleSegalSpace (Canon.InjectiveReplacement.obj X) :=
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  (show MultiSimplicialSpace.IsNUpleSegalSpace X from
    ⟨hK, fun i k => HigherCat.Bridge.canon_isSegalSpace (hX.1.1 i k)⟩).of_levelwise
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit X)
    (Canon.InjectiveReplacement.isInjectivelyFibrant hK).kanComplex_obj

/-- Restriction of maps to the two ends of a cylinder is a fibration. -/
theorem fibration_cylinderEnds {G : MultiSimplicialSpace.{0} 2} (hG : IsInjectivelyFibrant G)
    (P : MultiSimplicialSpace.{0} 2) :
    Fibration (lift (mapSpace.precomp (cylinderEnd P 0) G)
      (mapSpace.precomp (cylinderEnd P 1) G)) := by
  let j : Canon.mapSpace (rowEnds ⊗ P) G ⟶ Canon.mapSpace P G ⊗ Canon.mapSpace P G :=
    lift (mapSpace.precomp (splitEnd P 0) G) (mapSpace.precomp (splitEnd P 1) G)
  have : ∀ l, IsIso (j.app l) := fun l => (isIso_iff_bijective _).2 ⟨fun φ φ' h =>
      NatTrans.ext (funext fun b => SSet.hom_ext fun m =>
        ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => by
          obtain ⟨v, hv⟩ := exists_eq_splitEnd P z
          have key : ∀ u : Fin 2, (φ.app b).app m (((splitEnd P u).app b).app m z.2, t) =
              (φ'.app b).app m (((splitEnd P u).app b).app m z.2, t) :=
            Fin.forall_fin_two.2 ⟨congrArg (fun ψ => (ψ.1.app b).app m (z.2, t)) h,
              congrArg (fun ψ => (ψ.2.app b).app m (z.2, t)) h⟩
          exact hv ▸ key v), fun φ => ?_⟩
  · have : IsIso j := NatIso.isIso_of_isIso_app j
    have : Fibration (mapSpace.precomp (rowEndsIncl ▷ P) G) :=
      haveI := mono_rowShape_map.{0} (fun _ : Fin 2 => ⦋0⦌) (∂Δ[1] : SSet.Subcomplex Δ[1]).ι
      haveI : Mono (rowEndsIncl.{0} (n := 1) ▷ P) := ⟨fun g g' h => by
        have h₁ := congrArg (· ≫ fst _ _) h
        have h₂ := congrArg (· ≫ snd _ _) h
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.whiskerRight_snd] at h₁ h₂
        rw [← Category.assoc, ← Category.assoc, cancel_mono] at h₁
        exact CartesianMonoidalCategory.hom_ext _ _ h₁ h₂⟩
      mapSpace.fibration_precomp _ hG
    have h : lift (mapSpace.precomp (cylinderEnd P 0) G) (mapSpace.precomp (cylinderEnd P 1) G) =
        mapSpace.precomp (rowEndsIncl ▷ P) G ≫ j := by
      rw [CartesianMonoidalCategory.comp_lift, ← mapSpace.precomp_comp, ← mapSpace.precomp_comp,
        splitEnd_incl, splitEnd_incl]
    rw [h]
    infer_instance
  let rest : ∀ b m, (((rowEnds ⊗ P) ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).obj b).obj m →
      ((P ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).obj b).obj m := fun _ _ z =>
    ((snd rowEnds P).app _ ▷ _).app _ z
  refine ⟨{ app := fun b => { app := fun m => ↾fun z =>
              if SSet.stdSimplex.asOrderHom z.1.1.2.1 0 = 0 then (φ.1.app b).app m (rest b m z)
              else (φ.2.app b).app m (rest b m z)
                              naturality := fun m m' f => ?_ }
            naturality := fun b b' f => ?_ }, rfl⟩
  · ext z
    change (if SSet.stdSimplex.asOrderHom z.1.1.2.1 0 = 0 then _ else _) =
      (G.obj b).map f (if SSet.stdSimplex.asOrderHom z.1.1.2.1 0 = 0 then _ else _)
    split_ifs
    exacts [NatTrans.naturality_apply (φ.1.app b) f (rest b m z),
      NatTrans.naturality_apply (φ.2.app b) f (rest b m z)]
  · refine SSet.hom_ext fun m => ?_
    ext z
    change (if SSet.stdSimplex.asOrderHom z.1.1.2.1 ((f.unop 0).toOrderHom 0) = 0 then _ else _) =
      (G.map f).app m (if SSet.stdSimplex.asOrderHom z.1.1.2.1 0 = 0 then _ else _)
    rw [boundary_asOrderHom z.1.1.2 ((f.unop 0).toOrderHom 0) 0]
    split_ifs
    exacts [ConcreteCategory.congr_hom (NatTrans.congr_app (φ.1.naturality f) m) (rest b m z),
      ConcreteCategory.congr_hom (NatTrans.congr_app (φ.2.naturality f) m) (rest b m z)]

/-- Restriction of maps to the ends of the product with the walking cell is a fibration. -/
theorem fibration_cellEnds {G : MultiSimplicialSpace.{0} 2} (hG : IsInjectivelyFibrant G)
    (k : Fin 1 → SimplexCategory) (S : MultiSimplicialSpace.{0} 2) :
    Fibration (cellEnds k S G) :=
  haveI := fibration_cylinderEnds hG (S ⊗ slab k)
  fibration_of_isPullback (isPullback_toArrowShape k S G)

variable {X : NUpleSimplicialSpace.{0} 2}

/-- A coherent map, as a vertex of maps into the cobar construction. -/
abbrev vertexImage {S : NUpleSimplicialSpace.{0} 2} (c : CoherentMap S X) :
    Canon.mapSpace S (Canon.InjectiveReplacement.obj X) _⦋0⦌ :=
  (Bridge.coherentNatIso S X).hom.app (op ⦋0⦌) c

/-- Restriction of coherent transformations along a map of shapes, at a level. -/
theorem coherentHom_map_app {S' S : NUpleSimplicialSpace.{0} 2} (i : S' ⟶ S)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (coherentHom.map (𝟭 _) rfl i (𝟙 X) : coherentHom (𝟭 _) S X ⟶ coherentHom (𝟭 _) S' X).app K =
      coherentNat.precomp (i ▷ (NUpleSimplicialSpace.cell.{0} 2).obj K.unop) X := by
  have h : i ⊗ₘ Functor.whiskerRight
      (eqToHom (rfl : 𝟭 (Fin 2 → SimplexCategory)ᵒᵖ = 𝟭 _))
      ((NUpleSimplicialSpace.cell.{0} 2).obj K.unop) =
        i ▷ (NUpleSimplicialSpace.cell.{0} 2).obj K.unop := by
    rw [eqToHom_refl, Functor.whiskerRight_id', tensorHom_id]
    rfl
  exact congrArg (fun α => coherentNat.precomp α X) h

/-- The degenerate images of an object of the transformations, as maps into the cobar
construction: restrictions of its image along the projection. -/
theorem vertexImage_objPoint {S : NUpleSimplicialSpace.{0} 2} (c : CoherentMap S X)
    (k : Fin 1 → SimplexCategory) :
    (((coherentHom (𝟭 _) S X).objPoint (functorObj c)).app (op k)) ≫
        (Bridge.coherentNatIso (S ⊗ cellAt k 0) X).hom =
      SSet.const ((Canon.mapSpace.precomp (fst S (cellAt k 0)) _).app (op ⦋0⦌)
        (vertexImage c)) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  have h : ∀ {F F' : NUpleSimplicialSpace.{0} 2} (α : F' ⟶ F) (φ : CoherentMap F X),
      vertexImage ((coherentNat.precomp α X).app (op ⦋0⦌) φ) =
        (Canon.mapSpace.precomp α _).app (op ⦋0⦌) (vertexImage φ) := fun α φ =>
    congrArg (fun t => t.app (op ⦋0⦌) φ) (Bridge.precomp_coherentNatIso α X)
  refine (h _ _).trans ((congrArg _ (h _ _)).trans ?_)
  rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
  congr 2

/-- The ends of the product with the walking cell are natural in the shape. -/
theorem cellEnds_naturality {G : MultiSimplicialSpace.{0} 2} (k : Fin 1 → SimplexCategory)
    {S' S : MultiSimplicialSpace.{0} 2} (i : S' ⟶ S) :
    mapSpace.precomp (i ▷ cellAt k 1) G ≫ cellEnds k S' G =
      cellEnds k S G ≫
        (mapSpace.precomp (i ▷ cellAt k 0) G ⊗ₘ mapSpace.precomp (i ▷ cellAt k 0) G) := by
  have h : ∀ v, S' ◁ endCell k v ≫ i ▷ cellAt k 1 = i ▷ cellAt k 0 ≫ S ◁ endCell k v := fun v =>
    whisker_exchange i (endCell k v)
  simp only [cellEnds, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map,
    ← mapSpace.precomp_comp, h]

/-- The ends of arrows into a constant map are natural in the shape. -/
theorem endsPoint_naturality {G : MultiSimplicialSpace.{0} 2} (k : Fin 1 → SimplexCategory)
    {S' S : MultiSimplicialSpace.{0} 2} (i : S' ⟶ S) (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
    (e : S ⟶ G) :
    endsPoint k S G q e ≫
        (mapSpace.precomp (i ▷ cellAt k 0) G ⊗ₘ mapSpace.precomp (i ▷ cellAt k 0) G) =
      endsPoint k S' G q (i ≫ e) := by
  simp only [endsPoint, CartesianMonoidalCategory.lift_map, mapPoint_precomp, comp_constMap,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

/-- If restriction of maps over a base along a map of shapes is a weak equivalence, so is
restriction of the arrows from the base to a constant map. -/
theorem isWeakEquivalence_pullback_map_cellEnds {G : MultiSimplicialSpace.{0} 2}
    (k : Fin 1 → SimplexCategory) {S' S : MultiSimplicialSpace.{0} 2} (i : S' ⟶ S)
    (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (e : S ⟶ G)
    (h : Canon.IsWeakEquivalence (restrictOver (arrowSource G q) (i ▷ slab k)
      (show i ▷ slab k ≫ fst S (slab k) ≫ e = fst S' (slab k) ≫ i ≫ e by
        rw [CartesianMonoidalCategory.whiskerRight_fst_assoc])))
    (z : (mapSpace (S ⊗ cellAt k 0) G ⊗ mapSpace (S ⊗ cellAt k 0) G) _⦋0⦌)
    (hz : SSet.const (X := Δ[0]) z = endsPoint k S G q e) :
    Canon.IsWeakEquivalence (pullback.map (cellEnds k S G) (SSet.const (X := Δ[0]) z)
      (cellEnds k S' G) (SSet.const (X := Δ[0]) z ≫
        (mapSpace.precomp (i ▷ cellAt k 0) G ⊗ₘ mapSpace.precomp (i ▷ cellAt k 0) G))
      (mapSpace.precomp (i ▷ cellAt k 1) G) (𝟙 _) _ (cellEnds_naturality k i).symm
      (Category.id_comp _).symm) := by
  have p := isPullback_arrowCellMap k S G q e
  rw [← hz] at p
  have p' := isPullback_arrowCellMap k S' G q (i ≫ e)
  rw [← endsPoint_naturality k i q e, ← hz] at p'
  rw [← Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso p.isoPullback.hom)]
  convert (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso p'.isoPullback.hom)).2 h using 1
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [pullback.map, Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst,
    IsPullback.isoPullback_hom_fst_assoc]
  exact (restrictOver_arrowCellMap q e i).symm

/-- A map of Kan fibrations that is a weak equivalence on the fibres over a point is one on the
homotopy fibres. -/
theorem isWeakEquivalence_hoPullback_map {E E' Z Z' P : SSet.{0}} {p : E ⟶ Z} {p' : E' ⟶ Z'}
    [Fibration p] [Fibration p'] {f : E ⟶ E'} {φ : Z ⟶ Z'} (w : f ≫ p' = p ≫ φ) (b : P ⟶ Z)
    (h : HigherCat.IsWeakEquivalence (pullback.map p b p' (b ≫ φ) f (𝟙 _) φ w.symm
      (Category.id_comp _).symm)) :
    HigherCat.IsWeakEquivalence (hoPullback.map (f := p) (g := b) (f' := p') (g' := b ≫ φ) f
      (𝟙 _) φ w.symm (Category.id_comp _).symm) := by
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback p b)) ?_
  convert h.comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback p' (b ≫ φ))) using 1
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ (pullback.lift_fst _ _ _).symm ?_
  exact (Category.comp_id _).trans (pullback.lift_snd _ _ _).symm

/-- A map of homotopy fibres that is isomorphic to one of Kan fibrations is a weak equivalence if
the map of fibres of these is one. -/
theorem isWeakEquivalence_hoPullback_map_of_iso {P A A' C C' E E' Z Z' : SSet.{0}} {f : A ⟶ C}
    {g : P ⟶ C} {f' : A' ⟶ C'} {g' : P ⟶ C'} {a : A ⟶ A'} {c : C ⟶ C'}
    {p : E ⟶ Z} {p' : E' ⟶ Z'} [Fibration p] [Fibration p'] {φ : E ⟶ E'} {ψ : Z ⟶ Z'}
    (w : φ ≫ p' = p ≫ ψ) (hf : f ≫ c = a ≫ f') (hg : g ≫ c = 𝟙 P ≫ g')
    (eA : A ≅ E) (eC : C ≅ Z) (eA' : A' ≅ E') (eC' : C' ≅ Z')
    (hp : f ≫ eC.hom = eA.hom ≫ p) (hp' : f' ≫ eC'.hom = eA'.hom ≫ p')
    (ha : a ≫ eA'.hom = eA.hom ≫ φ) (hc : c ≫ eC'.hom = eC.hom ≫ ψ) {z : P ⟶ Z}
    (hz : g ≫ eC.hom = z)
    (h : HigherCat.IsWeakEquivalence (pullback.map p z p' (z ≫ ψ) φ (𝟙 _) ψ w.symm
      (Category.id_comp _).symm)) :
    HigherCat.IsWeakEquivalence (hoPullback.map a (𝟙 P) c hf hg) := by
  have hz' : g' ≫ eC'.hom = z ≫ ψ := by
    rw [← Category.id_comp g', ← hg, Category.assoc, hc, reassoc_of% hz]
  let M := hoPullback.map (f := f) (g := g) (f' := p) (g' := z) eA.hom (𝟙 _) eC.hom hp
    (hz.trans (Category.id_comp _).symm)
  let M' := hoPullback.map (f := f') (g := g') (f' := p') (g' := z ≫ ψ) eA'.hom (𝟙 _) eC'.hom hp'
    (hz'.trans (Category.id_comp _).symm)
  have : IsIso M := hoPullback.isIso_map _ _ _ _ _
  have : IsIso M' := hoPullback.isIso_map _ _ _ _ _
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso M') ?_
  convert (isWeakEquivalence_of_isIso M).comp (isWeakEquivalence_hoPullback_map w z h) using 1
  simp only [M, M', hoPullback.map_comp]
  congr 1

/-- The ends of the levels of coherent transformations, read among the maps into the cobar
construction. -/
theorem lift_ends_coherentNatIso (k : Fin 1 → SimplexCategory) (S : NUpleSimplicialSpace.{0} 2) :
    (lift ((coherentHom (𝟭 _) S X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((coherentHom (𝟭 _) S X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k) ≫
        ((Bridge.coherentNatIso (S ⊗ cellAt k 0) X).hom ⊗ₘ
          (Bridge.coherentNatIso (S ⊗ cellAt k 0) X).hom) =
      (Bridge.coherentNatIso (S ⊗ cellAt k 1) X).hom ≫
        cellEnds k S (Canon.InjectiveReplacement.obj X) := by
  refine (CartesianMonoidalCategory.lift_map _ _ _ _).trans
    (Eq.trans ?_ (CartesianMonoidalCategory.comp_lift _ _ _).symm)
  exact congrArg₂ lift (Bridge.precomp_coherentNatIso (S ◁ endCell k 0) X)
    (Bridge.precomp_coherentNatIso (S ◁ endCell k 1) X)

/-- Two constant maps pair to a constant map. -/
theorem lift_const {W A B : SSet.{0}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    lift (SSet.const a) (SSet.const b) = (SSet.const (X := W) (a, b) : W ⟶ A ⊗ B) := by
  refine SSet.hom_ext fun l => ?_
  ext w
  rfl

/-- The images of the two objects in the ends of the arrows between diagrams. -/
abbrev endsImage (k : Fin 1 → SimplexCategory) {S : NUpleSimplicialSpace.{0} 2}
    (c d : CoherentMap S X) :
    (mapSpace (S ⊗ cellAt k 0) (Canon.InjectiveReplacement.obj X) ⊗
      mapSpace (S ⊗ cellAt k 0) (Canon.InjectiveReplacement.obj X)) _⦋0⦌ :=
  ((mapSpace.precomp (fst S (cellAt k 0)) _).app (op ⦋0⦌) (vertexImage c),
    (mapSpace.precomp (fst S (cellAt k 0)) _).app (op ⦋0⦌) (vertexImage d))

/-- Restriction of arrows between diagrams is a weak equivalence at a level if it is one on the
strict fibres of their ends. -/
theorem isWeakEquivalence_homSpaceMap (hX : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj X)) (k : Fin 1 → SimplexCategory)
    {S' S : NUpleSimplicialSpace.{0} 2} (i : S' ⟶ S) (c d : CoherentMap S X)
    (h : Canon.IsWeakEquivalence (pullback.map (cellEnds k S (Canon.InjectiveReplacement.obj X))
      (SSet.const (X := Δ[0]) (endsImage k c d))
      (cellEnds k S' (Canon.InjectiveReplacement.obj X))
      (SSet.const (X := Δ[0]) (endsImage k c d) ≫ (mapSpace.precomp (i ▷ cellAt k 0) _ ⊗ₘ
        mapSpace.precomp (i ▷ cellAt k 0) _))
      (mapSpace.precomp (i ▷ cellAt k 1) _) (𝟙 _) _ (cellEnds_naturality k i).symm
      (Category.id_comp _).symm)) :
    HigherCat.IsWeakEquivalence ((homSpaceMap
      (coherentHom.map (𝟭 _) rfl i (𝟙 X) : coherentHom (𝟭 _) S X ⟶ coherentHom (𝟭 _) S' X)
      (functorObj c) (functorObj d)).app (op k)) := by
  have := fibration_cellEnds hX k S
  have := fibration_cellEnds hX k S'
  let G : MultiSimplicialSpace.{0} 2 := Canon.InjectiveReplacement.obj X
  let Y := coherentHom (𝟭 _) S X
  let Y' := coherentHom (𝟭 _) S' X
  let F : Y ⟶ Y' := coherentHom.map (𝟭 _) rfl i (𝟙 X)
  let e := Bridge.coherentNatIso (S ⊗ cellAt k 0) X
  let e' := Bridge.coherentNatIso (S' ⊗ cellAt k 0) X
  have hF : ((NUpleSimplicialSpace.curryMap F).app (op ⦋0⦌)).app (op k) ≫ e'.hom =
      e.hom ≫ mapSpace.precomp (i ▷ cellAt k 0) G :=
    (congrArg (· ≫ e'.hom) (coherentHom_map_app i _)).trans (Bridge.precomp_coherentNatIso _ _)
  have hg : (lift (Y.objPoint (functorObj c)) (Y.objPoint (functorObj d))).app (op k) ≫
      (e.hom ⊗ₘ e.hom) = SSet.const (X := Δ[0]) (endsImage k c d) := by
    refine (CartesianMonoidalCategory.lift_map _ _ _ _).trans ?_
    refine (congrArg₂ lift (vertexImage_objPoint c k) (vertexImage_objPoint d k)).trans ?_
    exact lift_const _ _
  refine isWeakEquivalence_hoPullback_map_of_iso (cellEnds_naturality k i) ?_ ?_
    (Bridge.coherentNatIso (S ⊗ cellAt k 1) X) (e ⊗ᵢ e)
    (Bridge.coherentNatIso (S' ⊗ cellAt k 1) X) (e' ⊗ᵢ e')
    (lift_ends_coherentNatIso k S) (lift_ends_coherentNatIso k S')
    ((congrArg (· ≫ _) (coherentHom_map_app i _)).trans (Bridge.precomp_coherentNatIso _ _))
    ((tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (· ⊗ₘ ·) hF hF).trans (tensorHom_comp_tensorHom _ _ _ _).symm))
    hg ((Bridge.isWeakEquivalence_iff _).1 h)
  · refine congrArg (fun t => NatTrans.app t (op k)) (?_ :
      lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((NUpleSimplicialSpace.curryMap F).app (op ⦋0⦌) ⊗ₘ
          (NUpleSimplicialSpace.curryMap F).app (op ⦋0⦌)) =
      (NUpleSimplicialSpace.curryMap F).app (op ⦋1⦌) ≫
        lift (Y'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    ext : 1 <;> simp
  · refine (congrArg (fun t => NatTrans.app t (op k)) (?_ :
      lift (Y.objPoint (functorObj c)) (Y.objPoint (functorObj d)) ≫
        ((NUpleSimplicialSpace.curryMap F).app (op ⦋0⦌) ⊗ₘ
          (NUpleSimplicialSpace.curryMap F).app (op ⦋0⦌)) =
      lift (Y'.objPoint (objMap F (functorObj c)))
        (Y'.objPoint (objMap F (functorObj d))))).trans (Category.id_comp _).symm
    rw [CartesianMonoidalCategory.lift_map]
    exact congrArg₂ lift (NUpleSimplicialSpace.objPoint_comp_curryMap F _)
      (NUpleSimplicialSpace.objPoint_comp_curryMap F _)

/-- **Restriction of arrows to a constant diagram.** Let `c₀` be a map into the replacement in
the class of the diagram `c`. Restriction along a map of shapes of the transformations from `c`
to a constant diagram is an equivalence if restriction over `c₀` of maps into the arrows ending
at any object is a weak equivalence. -/
theorem isDwyerKanEquivalence_restriction (hX : IsCompleteNFoldSegal X)
    {S₀ S : NUpleSimplicialSpace.{0} 2} (i : S₀ ⟶ S) (c : CoherentMap S X)
    (c₀ : S ⟶ Canon.InjectiveReplacement.obj X)
    (hc₀ : SSet.π₀.mk (mapSpace.ofHom c₀) = SSet.π₀.mk (vertexImage c))
    (h : ∀ (q : ((Canon.InjectiveReplacement.obj X).obj (op fun _ => ⦋0⦌)) _⦋0⦌)
      (k : Fin 1 → SimplexCategory), Canon.IsWeakEquivalence
        (restrictOver (arrowSource (Canon.InjectiveReplacement.obj X) q) (i ▷ slab k)
          (show i ▷ slab k ≫ fst S (slab k) ≫ c₀ = fst S₀ (slab k) ≫ i ≫ c₀ by
            rw [CartesianMonoidalCategory.whiskerRight_fst_assoc])))
    (x : X.Obj) :
    IsDwyerKanEquivalence (homSpaceMap
      (coherentHom.map (𝟭 _) rfl i (𝟙 X) : coherentHom (𝟭 _) S X ⟶ coherentHom (𝟭 _) S₀ X)
      (functorObj c) (functorObj (constDiagram S X x))) := by
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  let G : MultiSimplicialSpace.{0} 2 := Canon.InjectiveReplacement.obj X
  have hG : IsInjectivelyFibrant G := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have hKan : ∀ S : MultiSimplicialSpace.{0} 2, SSet.KanComplex (Canon.mapSpace S G) := fun S =>
    mapSpace.kanComplex (X := S) hG
  have hKanY : ∀ (S : NUpleSimplicialSpace.{0} 2) (K : (Fin 2 → SimplexCategory)ᵒᵖ),
      SSet.KanComplex ((coherentHom (𝟭 _) S X).obj K) := fun S K => by
    have := hKan (S ⊗ (NUpleSimplicialSpace.cell.{0} 2).obj K.unop)
    exact kanComplex_of_iso (Bridge.coherentNatIso _ X).symm
  let q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌ :=
    ((Canon.InjectiveReplacement.unit X).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) x
  have hq : ∀ S, vertexImage (constDiagram S X x) = mapSpace.ofHom (constMap G q S) := fun S => by
    refine (coherentNatIso_ofNatTrans _).trans (congrArg mapSpace.ofHom ?_)
    refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
    ext z
    let ψ := X.map (toZero b.unop).op
    let y := (ψ.app (op ⦋0⦌)) x
    refine (NatTrans.naturality_apply ((Canon.InjectiveReplacement.unit X).app b)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op y).trans (congrArg _ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Canon.InjectiveReplacement.unit X).naturality (toZero b.unop).op) (op ⦋0⦌)) x
  refine isDwyerKanEquivalence_of_levels _ (kanComplex_homSpace_obj (hKanY _) _ _)
    (kanComplex_homSpace_obj (hKanY _) _ _) fun K => ?_
  obtain ⟨k⟩ := K
  refine isWeakEquivalence_homSpaceMap hG k i c (constDiagram _ X x) ?_
  have := hKan (S ⊗ cellAt k 0)
  have := hKan (S₀ ⊗ cellAt k 0)
  have : SSet.KanComplex (mapSpace (S ⊗ cellAt k 0) G ⊗ mapSpace (S ⊗ cellAt k 0) G) :=
    kanComplex_tensor _ _
  have : SSet.KanComplex
      (mapSpace (S₀ ⊗ cellAt k 0) G ⊗ mapSpace (S₀ ⊗ cellAt k 0) G) :=
    kanComplex_tensor _ _
  have := fibration_cellEnds hG k S
  have := fibration_cellEnds hG k S₀
  let pt₀ : (mapSpace (S ⊗ cellAt k 0) G ⊗ mapSpace (S ⊗ cellAt k 0) G) _⦋0⦌ :=
    (mapSpace.ofHom (fst S (cellAt k 0) ≫ c₀), mapSpace.ofHom (constMap G q _))
  refine Canon.IsWeakEquivalence.fibre_of_π₀_eq (cellEnds_naturality k i) (b := pt₀) ?_ ?_
  · have h₂ := congrArg (SSet.mapπ₀ (mapSpace.precomp (fst S (cellAt k 0)) G ≫
      lift (𝟙 _) (SSet.const (mapSpace.ofHom (constMap G q (S ⊗ cellAt k 0)))))) hc₀
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
    let P := mapSpace (S ⊗ cellAt k 0) G
    have hc : ∀ (y : P _⦋0⦌) (z : (mapSpace S G) _⦋0⦌),
        (mapSpace.precomp (fst S (cellAt k 0)) G ≫ lift (𝟙 P) (SSet.const y)).app (op ⦋0⦌) z =
          ((mapSpace.precomp (fst S (cellAt k 0)) G).app (op ⦋0⦌) z, y) := fun y z =>
      Prod.ext rfl (const_app_zero_eq (X := P) y
        ((mapSpace.precomp (fst S (cellAt k 0)) G).app (op ⦋0⦌) z))
    rw [hc, hc, mapSpace.precomp_ofHom] at h₂
    exact h₂.trans (congrArg SSet.π₀.mk (Prod.ext rfl ((congrArg
      ((mapSpace.precomp (fst S (cellAt k 0)) G).app (op ⦋0⦌)) (hq S)).trans
        (mapSpace.precomp_ofHom _ _)).symm))
  · exact isWeakEquivalence_pullback_map_cellEnds k i q c₀ (h q k) pt₀
      (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const pt₀).trans rfl))

variable {J B : Type} [SmallCategory J] [SmallCategory B]

/-- **A cocone that extends along a split cocone shape is a colimit cocone.** -/
theorem isColimitCocone_of_adjunction (hX : IsCompleteNFoldSegal X) (v : WithTerminal J ⥤ B)
    {L : B ⥤ J} (adj : L ⊣ WithTerminal.incl ⋙ v) (ht : IsTerminal (v.obj WithTerminal.star))
    (c : CoherentMap (chainShape (WithTerminal J)) X) (e : CoherentMap (chainShape B) X)
    (he : SSet.π₀.mk ((coherentNat.precomp (chainShapeMap v) X).app (op ⦋0⦌) e) =
      SSet.π₀.mk c) :
    IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c := by
  let G : MultiSimplicialSpace.{0} 2 := Canon.InjectiveReplacement.obj X
  have hG : IsInjectivelyFibrant G :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun K => hX.2.1 K.unop
  obtain ⟨ê, hê⟩ := mapSpace.ofHom_surjective (vertexImage e)
  intro x
  refine isDwyerKanEquivalence_restriction hX _ c (chainShapeMap v ≫ ê) ?_ (fun q k => ?_) x
  · have h := congrArg (SSet.mapπ₀ (Bridge.coherentNatIso (chainShape (WithTerminal J)) X).hom) he
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine Eq.trans (congrArg SSet.π₀.mk ?_) h
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) e)
      (Bridge.precomp_coherentNatIso (chainShapeMap v) X)).symm
    exact (mapSpace.precomp_ofHom _ _).symm.trans
      (congrArg ((mapSpace.precomp (chainShapeMap v) G).app (op ⦋0⦌)) hê)
  · let i := chainShapeMap (WithTerminal.incl (C := J))
    have key : ∀ {b : chainShape J ⊗ slab k ⟶ G} {b' : chainShape (WithTerminal J) ⊗ slab k ⟶ G}
        (w : i ▷ slab k ≫ b' = b),
        b' = chainShapeMap v ▷ slab k ≫ fst (chainShape B) (slab k) ≫ ê →
          Canon.IsWeakEquivalence (restrictOver (arrowSource G q) (i ▷ slab k) w) := by
      rintro b b' w rfl
      subst w
      exact isWeakEquivalence_restrictOver_cocone
        (isRightFibration_arrowSource q hG (isNUpleSegalSpace_replacement hX)) hG v adj ht
        (fst (chainShape B) (slab k) ≫ ê)
    exact key _ (CartesianMonoidalCategory.whiskerRight_fst_assoc (chainShapeMap v)
      (slab k) ê).symm

end HigherFusion.SplitColimits
