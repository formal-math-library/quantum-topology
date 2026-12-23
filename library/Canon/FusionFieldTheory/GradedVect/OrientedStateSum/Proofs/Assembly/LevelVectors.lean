/-
The vectors of the levels at the colours of their cuts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutPoints

/-!
# The vectors of the levels at the cut colours

The vector of a class of bundles at a level is the given vector of any coloured surface of that
class, moved by the shift of the level to the chain of the height, and, after the isomorphism
between the shifts, by that to the chain of minus the height.  For the colours with two loops at a
slab the coloured surface is the one that the lines of the cut level have as their long side.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.vec_eq_colouredCell`: a colour of the class.
* `FusionFieldTheory.Handles.Tower.LevelChains.vec_pairHandleColour`: **the two loops of a slab.**
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open Surface.StandardModel (radius)

noncomputable section

namespace FusionFieldTheory.Handles.Tower.LevelChains

open Stabilise

/-- A morphism into the image of a renamed object followed by the image of a further renaming and
an isomorphism. -/
theorem comp_map_shift {A C₁ : Type*} [Category A] [Category C₁] (Λ : A ⥤ C₁) {x y z w : A}
    (h₁ : x = y) (h₂ : y = z) (s : z ≅ w) {u : C₁} (a : u ⟶ Λ.obj x) {b : u ⟶ Λ.obj y}
    (hb : a ≫ Λ.map (eqToHom h₁) = b) :
    b ≫ Λ.map (eqToIso h₂ ≪≫ s).hom =
      a ≫ Λ.map (eqToHom (h₁.trans h₂)) ≫ Λ.map s.hom := by
  subst h₁ h₂ hb
  simp

/-- A morphism shifted by one isomorphism, moved to the shift by another. -/
theorem comp_map_shift_inv {A C₁ : Type*} [Category A] [Category C₁] (F : A ⥤ C₁) {x y z : A}
    (s : x ≅ y) (s' : x ≅ z) {u P : C₁} (a : u ⟶ P) (b : P ⟶ F.obj x) {w : u ⟶ F.obj y}
    (hw : w = a ≫ b ≫ F.map s.hom) :
    w ≫ F.map (s'.symm ≪≫ s).inv = a ≫ b ≫ F.map s'.hom := by
  subst hw
  simp only [Category.assoc, ← F.map_comp, Iso.trans_inv, Iso.symm_inv, Iso.hom_inv_id_assoc]

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] {B : Type} [TopologicalSpace B]
  {C₁ : Type*} [Category C₁] {one : C₁} (T : LevelChains φ φ' hΦ M)
  (Z : closedCells 2 (n := 1) (oriented E') ⟶ D) (Λ : hoCat D ⥤ C₁)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
  (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
  (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The object of a coloured level in the category of the objects is that of the stabilisation. -/
theorem colourlessObj_level (l : Fin (g + 1)) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 β))) :
    (colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) (colouredCell (T.p_faces l) C hC) =
      objMap Z (surfaceObj (T.q l) (T.surface l).hasUnitFaces) :=
  (colourlessObj_app_colouredCell (stabilisedObj hΦ Z) (T.p_faces l) C hC).trans
    (stabilisedObj_app_ofCell hΦ Z (T.p_faces l) (T.stabilise l) (T.surface l).hasUnitFaces)

include hv in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The vector of a class is that of any coloured surface of the class**, shifted. -/
theorem vec_eq_colouredCell (l : Fin (g + 1)) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 β)))
    (f : C((T.S l).carrier, B)) (hf : ∀ z, C (surfacePoints (T.coords l) z) = f z) :
    T.vec Z Λ v W₀ hW₀ l (classPullback f ⟦W₀⟧) =
      v (colouredCell (T.p_faces l) C hC) ≫
        Λ.map (eqToHom (congrArg hoCat.mk (T.colourlessObj_level Z l C hC))) ≫
        (hoCat.map Z ⋙ Λ).map (T.sh l).hom := by
  have key := colouredVector_eq_bundleVector (stabilisedObj hΦ Z) Λ v hv W₀ hW₀
    (fun y => exists_chart_fin (S := (T.S l).carrier) y) (T.p_faces l) (surfacePoints (T.coords l))
    (isEmbedding_surfacePoints (T.injective_coords l)) (T.support_eq l) C hC f hf
  exact comp_map_shift Λ (congrArg hoCat.mk (colourlessObj_app_colouredCell (stabilisedObj hΦ Z)
    (T.p_faces l) C hC)) (congrArg hoCat.mk (stabilisedObj_app_ofCell hΦ Z (T.p_faces l)
    (T.stabilise l) (T.surface l).hasUnitFaces)) ((hoCat.map Z).mapIso (T.sh l))
    (v (colouredCell (T.p_faces l) C hC)) key

include hv in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The vector of a class in the chain of minus the height. -/
theorem vec_comp_shift_eq_colouredCell (l : Fin (g + 1)) (C : TotalInf 2 0 → B)
    (hC : ∀ β, ContinuousOn C (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 β)))
    (f : C((T.S l).carrier, B)) (hf : ∀ z, C (surfacePoints (T.coords l) z) = f z) :
    T.vec Z Λ v W₀ hW₀ l (classPullback f ⟦W₀⟧) ≫
        (hoCat.map Z ⋙ Λ).map ((T.sh' l).symm ≪≫ T.sh l).inv =
      v (colouredCell (T.p_faces l) C hC) ≫
        Λ.map (eqToHom (congrArg hoCat.mk (T.colourlessObj_level Z l C hC))) ≫
        (hoCat.map Z ⋙ Λ).map (T.sh' l).hom := by
  exact comp_map_shift_inv (hoCat.map Z ⋙ Λ) (T.sh l) (T.sh' l) _ _
    (T.vec_eq_colouredCell Z Λ v hv W₀ hW₀ l C hC f hf)

variable {b₀ : B} {a : ℝ}

include hv in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The vectors of two loops at a slab.** See the module's doc. -/
theorem vec_pairHandleColour (ha : 0 < a) (har : a < radius g) (l : Fin (g + 1))
    (L : Fin g → Path b₀ b₀) (i : Fin g) (p m : Path b₀ b₀) :
    T.vec Z Λ v W₀ hW₀ l
        (classPullback ((pairHandleColour ha har L i p m).comp (T.inHandlebody l)) ⟦W₀⟧) =
      v (colouredCell (T.p_faces l) (cutColour a L i p m)
          ((T.exists_slabCut l i).choose_spec.continuousOn_cutColour ha har L p m)) ≫
        Λ.map (eqToHom (congrArg hoCat.mk (T.colourlessObj_level Z l _
          ((T.exists_slabCut l i).choose_spec.continuousOn_cutColour ha har L p m)))) ≫
        (hoCat.map Z ⋙ Λ).map (T.sh l).hom :=
  T.vec_eq_colouredCell Z Λ v hv W₀ hW₀ l _ _ _ (T.cutColour_surfacePoints ha har L i p m l)

include hv in
omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The vectors of two loops at a slab in the chain of minus the height.** -/
theorem vec_pairHandleColour_comp_shift (ha : 0 < a) (har : a < radius g) (l : Fin (g + 1))
    (L : Fin g → Path b₀ b₀) (i : Fin g) (p m : Path b₀ b₀) :
    T.vec Z Λ v W₀ hW₀ l
          (classPullback ((pairHandleColour ha har L i p m).comp (T.inHandlebody l)) ⟦W₀⟧) ≫
        (hoCat.map Z ⋙ Λ).map ((T.sh' l).symm ≪≫ T.sh l).inv =
      v (colouredCell (T.p_faces l) (cutColour a L i p m)
          ((T.exists_slabCut l i).choose_spec.continuousOn_cutColour ha har L p m)) ≫
        Λ.map (eqToHom (congrArg hoCat.mk (T.colourlessObj_level Z l _
          ((T.exists_slabCut l i).choose_spec.continuousOn_cutColour ha har L p m)))) ≫
        (hoCat.map Z ⋙ Λ).map (T.sh' l).hom :=
  T.vec_comp_shift_eq_colouredCell Z Λ v hv W₀ hW₀ l _ _ _
    (T.cutColour_surfacePoints ha har L i p m l)

end FusionFieldTheory.Handles.Tower.LevelChains
