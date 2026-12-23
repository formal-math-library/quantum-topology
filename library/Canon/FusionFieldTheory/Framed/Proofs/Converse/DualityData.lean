/-
The evaluation and the coevaluation of an object of a symmetric monoidal space with duals.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Cells
import Canon.HigherCat.DualizableObject
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.FusionFieldTheory.Converse.PairingFromCell
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Duality data of a fully dualizable object

The image of an object of a symmetric monoidal space with duals in a symmetric monoidal complete
3-fold Segal space takes part in an exact pairing in the homotopy category whose evaluation and
coevaluation are, up to isomorphisms, images of arrows of that space.

* `FusionFieldTheory.IsImageClass`: a morphism is the image of an arrow up to isomorphisms.
* `FusionFieldTheory.exists_exactPairing_of_hasDuals`: the pairing.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  CobordismLow

namespace FusionFieldTheory

/-- A morphism of the homotopy category of `Y` is the image under `f` of an arrow of `X`, up to
composition with isomorphisms on both sides. -/
def IsImageClass {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {p q : hoCat Y}
    (φ : p ⟶ q) : Prop :=
  ∃ (x y : X.Obj) (a : (X.homSpace x y).Obj) (i : p ⟶ hoCat.mk (objMap f x))
    (j : hoCat.mk (objMap f y) ⟶ q), IsIso i ∧ IsIso j ∧
      φ = i ≫ (hoCat.map f).map (hoCat.homMk a) ≫ j

/-- Composing with isomorphisms keeps images of arrows. -/
theorem IsImageClass.comp_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    {p q p' q' : hoCat Y} {φ : p ⟶ q} (h : IsImageClass f φ) (i : p' ⟶ p) (j : q ⟶ q')
    (hi : IsIso i) (hj : IsIso j) : IsImageClass f (i ≫ φ ≫ j) := by
  obtain ⟨x, y, a, i', j', hi', hj', rfl⟩ := h
  exact ⟨x, y, a, i ≫ i', j' ≫ j, inferInstance, inferInstance,
    (congrArg (i ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (i' ≫ ·) (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm⟩

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- A Segal space, regarded as a simplicial space in one direction, is a 1-fold Segal space. -/
theorem isNFoldSegal_ofSimplicial {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X) :
    IsNFoldSegal (ofSimplicial.obj X) := by
  refine ⟨fun i k => (ofSimplicial_slice X i k).symm ▸ hX, fun i k l => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (ofSimplicial_freeze_map X k l).symm ▸ isWeakEquivalence_id _

/-- The lines of a symmetric monoidal 3-fold Segal space form a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_line (hD : IsSymmetricMonoidal D) :
    IsSymmetricMonoidal (D ⋙ lineFunctor 2) :=
  ⟨fun m => isNFoldSegal_ofSimplicial
      (slice_first_eq_zeroSlice (D.obj m) ▸ (hD.1 m).1 0 (zeroIndex 3)),
    fun m _ => hD.2 m _⟩

/-- The functors from the homotopy categories of the lines of `D` to those of `A`. -/
noncomputable abbrev lineImage (F : D ⟶ A) (m : ℕ) :
    gammaLevel (hoDiagram (D ⋙ lineFunctor 2)) m ⥤ gammaLevel (hoDiagram A) m :=
  fromLine (D.obj m) ⋙ hoCat.map (F.app m)

/-- These functors form a natural family. -/
theorem lineImage_gammaPr (F : D ⟶ A) {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k) :
    gammaPr (hoDiagram (D ⋙ lineFunctor 2)) g ⋙ lineImage F k =
      lineImage F m ⋙ gammaPr (hoDiagram A) g := by
  refine (congrArg (· ⋙ hoCat.map (F.app k)) (fromLine_gammaPr (A := D) g)).trans ?_
  change (fromLine (D.obj m) ⋙ hoCat.map (D.map g)) ⋙ hoCat.map (F.app k) =
    (fromLine (D.obj m) ⋙ hoCat.map (F.app m)) ⋙ hoCat.map (A.map g)
  rw [Functor.assoc, Functor.assoc, ← hoCat.map_comp, ← hoCat.map_comp, F.naturality g]

/-- An image of a morphism of the lines of `D` is the image of an arrow. -/
theorem isImageClass_lineImage (hD : IsSymmetricMonoidal D) (F : D ⟶ A)
    {p q : gammaLevel (hoDiagram (D ⋙ lineFunctor 2)) 1} (φ : p ⟶ q)
    {p' q' : hoCat (A.obj (1 : ℕ))} (i : p' ⟶ (lineImage F 1).obj p)
    (j : (lineImage F 1).obj q ⟶ q') (hi : IsIso i) (hj : IsIso j) :
    IsImageClass (F.app (1 : ℕ)) (i ≫ (lineImage F 1).map φ ≫ j) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq
    (DualLink.isSegalSpace_zeroSlice (isSymmetricMonoidal_line hD) (1 : ℕ)) φ
  have key : ∀ {p q : ((D.obj (1 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌} {x y : (D.obj (1 : ℕ)).Obj}
      (hp : p = (D.obj (1 : ℕ)).objZero x) (hq : q = (D.obj (1 : ℕ)).objZero y)
      (c : (mapSpace (D.obj (1 : ℕ)).zeroSlice p q) _⦋0⦌),
      ∃ b, classOf hp hq c = hoCat.homMk b := by
    rintro _ _ x y rfl rfl c
    exact ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := key (line_objZero x) (line_objZero y) a
  refine ⟨_, _, b, i, j, hi, hj, ?_⟩
  change i ≫ (hoCat.map (F.app (1 : ℕ))).map ((fromLine (D.obj (1 : ℕ))).map (hoCat.homMk a)) ≫ j
    = _
  rw [fromLine_map_homMk]
  exact congrArg (fun t => i ≫ (hoCat.map (F.app (1 : ℕ))).map t ≫ j) hb

/-- An object equivalent to the image of an object of a symmetric monoidal space with duals is a
right member of an exact pairing whose evaluation and coevaluation are images of arrows of that
space. -/
theorem exists_exactPairing_of_hasDuals (hA : IsSymmetricMonoidalComplete A)
    (hD : IsSymmetricMonoidal D) (hd : HasDuals D) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
    {x : (A.obj (1 : ℕ)).Obj}
    (he : IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) d) x) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram hA).monoidalCategory
    ∃ (y : hoCat (A.obj (1 : ℕ))) (p : ExactPairing y (hoCat.mk x)),
        IsImageClass (F.app (1 : ℕ)) p.evaluation' ∧
        IsImageClass (F.app (1 : ℕ)) p.coevaluation' := by
  let m₀ : MonoidalCategory (gammaLevel (hoDiagram A) 1) :=
    (segalDiagram_hoDiagram hA).monoidalCategory
  let m₁ : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := m₀
  obtain ⟨l, hl⟩ := (hd.1 (deloopingArrow D d)).1
  have hT := isSymmetricMonoidal_line hD
  have h₁ := DualLink.isAdjointPair_map (barLineMap D) hl
  rw [barLineMap_deloopingArrow] at h₁
  let X : ((D ⋙ lineFunctor 2).obj (1 : ℕ)).Obj := (D.obj (1 : ℕ)).objZero d
  obtain ⟨Y, hY⟩ := (DualLink.bijective_objZero ((D ⋙ lineFunctor 2).obj (1 : ℕ))).2
    ((((barLineMap D).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
  rw [← hY, show (D.obj (1 : ℕ)).objZero d =
    ((D ⋙ lineFunctor 2).obj (1 : ℕ)).objZero X from
      (ofSimplicial_objZero (D.obj (1 : ℕ)).zeroSlice X).symm,
    ← DualLink.barSpaceIso_deloopingArrow, ← DualLink.barSpaceIso_deloopingArrow] at h₁
  have h₂ := DualLink.isAdjointPair_map (DualLink.barSpaceIso (D ⋙ lineFunctor 2)).inv h₁
  rw [DualLink.barSpaceIso_inv_hom, DualLink.barSpaceIso_inv_hom] at h₂
  obtain ⟨W, ⟨c⟩, -, ⟨i⟩⟩ := (DualLink.isAdjointPair_deloopingSpace_iff hT Y X).1 h₂
  let Φ := lineImage F
  have hΦ : ∀ {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k),
      gammaPr (hoDiagram (D ⋙ lineFunctor 2)) g ⋙ Φ k = Φ m ⋙ gammaPr (hoDiagram A) g :=
    fun g => lineImage_gammaPr F g
  obtain ⟨c', hC, hD'⟩ := exists_adjunctionData_map Φ hΦ c
  obtain ⟨p, ⟨a₁, b₁, ha₁, hb₁, hev⟩, ⟨a₂, b₂, ha₂, hb₂, hco⟩⟩ :=
    exists_exactPairing_whiskered (segalDiagram_hoDiagram hA) c'
  obtain ⟨e⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
  let r : (hoCat.mk x : hoCat (A.obj (1 : ℕ))) ≅
      (gammaPr (hoDiagram A) (DualLink.edge 2 3)).obj ((Φ 4).obj W) :=
    e.symm ≪≫ eqToIso (congrArg (fun z => hoCat.mk (objMap (F.app (1 : ℕ)) z))
      (objectOf_objZero d).symm) ≪≫ (Φ 1).mapIso i.symm ≪≫
        eqToIso (Functor.congr_obj (hΦ (DualLink.edge 2 3)) W)
  have base : ∀ {g g' : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)}
      (f : (gammaPr (hoDiagram (D ⋙ lineFunctor 2)) g).obj W ⟶
        (gammaPr (hoDiagram (D ⋙ lineFunctor 2)) g').obj W) {p' q' : hoCat (A.obj (1 : ℕ))}
      (i : p' ⟶ (gammaPr (hoDiagram A) g).obj ((Φ 4).obj W))
      (j : (gammaPr (hoDiagram A) g').obj ((Φ 4).obj W) ⟶ q'),
      IsIso i → IsIso j → IsImageClass (F.app (1 : ℕ)) (i ≫ pushHom Φ hΦ f ≫ j) :=
    fun f _ _ i j hi hj =>
      IsImageClass.comp_iso (isImageClass_lineImage hD F f
          (eqToIso (Functor.congr_obj (hΦ _) W).symm).hom
          (eqToIso (Functor.congr_obj (hΦ _) W)).hom (Iso.isIso_hom _) (Iso.isIso_hom _))
        i j hi hj
  refine ⟨_, @exactPairingCongrRight _ _ _ _ _ _ p r, ?_, ?_⟩
  · have h := IsImageClass.comp_iso (base (DualLink.face 2 c.D) a₁ b₁ ha₁ hb₁)
      (r.hom ▷ _) (𝟙 _) (whiskerRightIso r _).isIso_hom (IsIso.id _)
    exact Eq.mpr (congrArg (fun t => IsImageClass (F.app (1 : ℕ)) (r.hom ▷ _ ≫ t))
      ((hev.trans (congrArg (fun t => a₁ ≫ t ≫ b₁) hD')).trans (Category.comp_id _).symm)) h
  · have h := IsImageClass.comp_iso (base (DualLink.face 0 c.C) a₂ b₂ ha₂ hb₂) (𝟙 _)
      (@MonoidalCategoryStruct.whiskerLeft (gammaLevel (hoDiagram A) 1) _
        m₀.toMonoidalCategoryStruct
        ((gammaPr (hoDiagram A) (DualLink.edge 1 2)).obj ((Φ 4).obj W)) _ _ r.inv) (IsIso.id _)
      (@whiskerLeftIso (gammaLevel (hoDiagram A) 1) _ m₀
        ((gammaPr (hoDiagram A) (DualLink.edge 1 2)).obj ((Φ 4).obj W)) _ _ r).isIso_inv
    exact Eq.mpr (congrArg (fun t => IsImageClass (F.app (1 : ℕ)) t)
      ((congrArg (· ≫ _) (hco.trans (congrArg (fun t => a₂ ≫ t ≫ b₂) hC))).trans
        (Category.id_comp _).symm)) h

end FusionFieldTheory
