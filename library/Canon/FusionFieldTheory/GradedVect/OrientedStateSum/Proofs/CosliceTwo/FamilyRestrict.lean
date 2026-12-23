/-
Closed cells of the total spaces of a family, restricted to their two steps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilySteps
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows
import Canon.Lemmas.HigherCat.ClosedCells

/-!
# Closed cells of the total spaces of a family, cut into two steps

A closed cell of dimension two of the total spaces of a family is an edge of closed edges with both
ends at the unit.  Restricted to the bottom row and to the last column of the triangle on an edge
it gives a horizontal step starting at a unit and a vertical step ending at a unit, which meet at
the corner.

## Main definitions

* `FusionFieldTheory.CosliceTwo.familyObjMap`: a map of families on the total spaces.
* `FusionFieldTheory.CosliceTwo.familyRestrict`: a closed cell as two steps.
* `FusionFieldTheory.CosliceTwo.modelFamilyUnit`: a family in its replacements.

## Main results

* `FusionFieldTheory.CosliceTwo.familyRestrict_map`: naturality.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_familyStepsMap_modelFamilyUnit`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CobordismLow.Local (Index IsTarget model)
open FusionFieldTheory.Codiagonal (pairIndex pairHom lineIndex restrict IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- A map of families on the total spaces. -/
abbrev familyObjMap (φ : T ⟶ T') : familyObj T ⟶ familyObj T' :=
  Functor.curry.map (Functor.whiskerLeft entries
    (Functor.uncurry.map (Functor.whiskerRight φ diagramFunctor)))

/-! ### Closed lines in closed points -/

/-- Pairs of ends move along maps of edges and objects. -/
theorem lift_comp_tensorHom {A M A' M' : SSet.{0}} {a₀ a₁ : A ⟶ M} {b₀ b₁ : A' ⟶ M'}
    {m : M ⟶ M'} {t : A ⟶ A'} (h₀ : a₀ ≫ m = t ≫ b₀) (h₁ : a₁ ≫ m = t ≫ b₁) :
    lift a₀ a₁ ≫ (m ⊗ₘ m) = t ≫ lift b₀ b₁ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [h₀]) (by simp [h₁])

/-- Pairs of units move along maps of units and objects. -/
theorem tensorHom_comp_congr {W M W' M' : SSet.{0}} {u : W ⟶ M} {u' : W' ⟶ M'} {m : M ⟶ M'}
    {w : W ⟶ W'} (h : u ≫ m = w ≫ u') : (u ⊗ₘ u) ≫ (m ⊗ₘ m) = (w ⊗ₘ w) ≫ (u' ⊗ₘ u') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h]

section Generic

variable {U X U' X' : NUpleSimplicialSpace.{0} 2} {J : Type*} [Category J]
  {A M W A' M' W' : J ⥤ SSet.{0}} {e₀ e₁ : A ⟶ M} {v : W ⟶ M} {e₀' e₁' : A' ⟶ M'} {v' : W' ⟶ M'}

/-- The comparisons of arrows, objects and units under which closed lines of a map are closed
points. -/
structure IsLineComparison (u : U ⟶ X) (e₀ e₁ : A ⟶ M) (v : W ⟶ M)
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} {q : J} (t : (X.curry _⦋1⦌).obj K ⟶ A.obj q)
    (m : (X.curry _⦋0⦌).obj K ⟶ M.obj q) (w : (U.curry _⦋0⦌).obj K ⟶ W.obj q) : Prop where
  start : (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K ≫ m = t ≫ e₀.app q
  finish : (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K ≫ m = t ≫ e₁.app q
  unit : ((curryMap u).app (op ⦋0⦌)).app K ≫ m = w ≫ v.app q

/-- The ends of lines at one index. -/
theorem ends_app {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    X.ends.app K = lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K)
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K) :=
  rfl

variable {u : U ⟶ X} {u' : U' ⟶ X'} {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} {q q' : J}
  {t : (X.curry _⦋1⦌).obj K ⟶ A.obj q} {m : (X.curry _⦋0⦌).obj K ⟶ M.obj q}
  {w : (U.curry _⦋0⦌).obj K ⟶ W.obj q}

/-- Closed lines as closed points. -/
def linesToPoints (h : IsLineComparison u e₀ e₁ v t m w) :
    (relHom u).obj K ⟶ (closedPoints e₀ e₁ v).obj q :=
  hoPullback.map t (w ⊗ₘ w) (m ⊗ₘ m)
    ((congrArg (· ≫ (m ⊗ₘ m)) (ends_app X K)).trans (lift_comp_tensorHom h.start h.finish))
    (tensorHom_comp_congr h.unit)

/-- Closed lines as closed points are determined by the comparisons. -/
theorem linesToPoints_congr (h : IsLineComparison u e₀ e₁ v t m w)
    {t' : (X.curry _⦋1⦌).obj K ⟶ A.obj q} {m' : (X.curry _⦋0⦌).obj K ⟶ M.obj q}
    {w' : (U.curry _⦋0⦌).obj K ⟶ W.obj q} (h' : IsLineComparison u e₀ e₁ v t' m' w')
    (ht : t = t') (hm : m = m') (hw : w = w') : linesToPoints h = linesToPoints h' := by
  subst ht hm hw
  rfl

/-- A map of closed points after the comparison. -/
theorem linesToPoints_step (h : IsLineComparison u e₀ e₁ v t m w) (φ : q ⟶ q')
    {t' : (X.curry _⦋1⦌).obj K ⟶ A.obj q'} {m' : (X.curry _⦋0⦌).obj K ⟶ M.obj q'}
    {w' : (U.curry _⦋0⦌).obj K ⟶ W.obj q'} (h' : IsLineComparison u e₀ e₁ v t' m' w')
    (ht : t ≫ A.map φ = t') (hm : m ≫ M.map φ = m') (hw : w ≫ W.map φ = w') :
    linesToPoints h ≫ (closedPoints e₀ e₁ v).map φ = linesToPoints h' :=
  (hoPullback.map_comp _ _ _ _ _ _ _ _ ((lift e₀ e₁).naturality φ).symm
    ((v ⊗ₘ v).naturality φ).symm).trans (hoPullback.map_congr _ _ ht
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (fun z ↦ z ⊗ₘ z) hw))
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (fun z ↦ z ⊗ₘ z) hm)))

/-- A map of lines before the comparison. -/
theorem map_linesToPoints (h : IsLineComparison u e₀ e₁ v t m w) (φ : K' ⟶ K)
    {t' : (X.curry _⦋1⦌).obj K' ⟶ A.obj q} {m' : (X.curry _⦋0⦌).obj K' ⟶ M.obj q}
    {w' : (U.curry _⦋0⦌).obj K' ⟶ W.obj q} (h' : IsLineComparison u e₀ e₁ v t' m' w')
    (ht : (X.curry _⦋1⦌).map φ ≫ t = t') (hm : (X.curry _⦋0⦌).map φ ≫ m = m')
    (hw : (U.curry _⦋0⦌).map φ ≫ w = w') :
    (relHom u).map φ ≫ linesToPoints h = linesToPoints h' :=
  (hoPullback.map_comp _ _ _ (X.ends.naturality φ).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ).symm _ _ _ _ _).trans
  (hoPullback.map_congr _ _ ht
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (fun z ↦ z ⊗ₘ z) hw))
    ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (fun z ↦ z ⊗ₘ z) hm)))

/-- The lines of the units compare with the units. -/
theorem relUnit_linesToPoints (h : IsLineComparison u e₀ e₁ v t m w) {S : J ⥤ SSet.{0}}
    {s : S ⟶ A} {v₀ v₁ : S ⟶ W} {k₀ : s ≫ e₀ = v₀ ≫ v} {k₁ : s ≫ e₁ = v₁ ≫ v}
    (r : (U.curry _⦋1⦌).obj K ⟶ S.obj q)
    (hs : ((curryMap u).app (op ⦋1⦌)).app K ≫ t = r ≫ s.app q)
    (h₀ : (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K ≫ w = r ≫ v₀.app q)
    (h₁ : (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K ≫ w = r ≫ v₁.app q) :
    (relUnit u).app K ≫ linesToPoints h = r ≫ (closedPointsLift s v₀ v₁ k₀ k₁).app q :=
  have hw : s ≫ lift e₀ e₁ = lift v₀ v₁ ≫ (v ⊗ₘ v) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [k₀]) (by simp [k₁])
  (hoPullback.lift_map (NatTrans.congr_app (ends_comp_tensorHom u).symm K) _ _ _ _ _).trans
    ((hoPullback.lift_congr _ hs
      ((congrArg (· ≫ (w ⊗ₘ w)) (ends_app U K)).trans (lift_comp_tensorHom h₀ h₁))).trans
      (hoPullback.comp_lift (NatTrans.congr_app hw q) r).symm)

/-- The comparisons are natural. -/
theorem linesToPoints_map (h : IsLineComparison u e₀ e₁ v t m w)
    {t' : (X'.curry _⦋1⦌).obj K ⟶ A'.obj q} {m' : (X'.curry _⦋0⦌).obj K ⟶ M'.obj q}
    {w' : (U'.curry _⦋0⦌).obj K ⟶ W'.obj q} (h' : IsLineComparison u' e₀' e₁' v' t' m' w')
    {a : U ⟶ U'} {b : X ⟶ X'} {hab : u ≫ b = a ≫ u'} {α : A ⟶ A'} {μ : M ⟶ M'} {ω : W ⟶ W'}
    {k₀ : e₀ ≫ μ = α ≫ e₀'} {k₁ : e₁ ≫ μ = α ≫ e₁'} {k : v ≫ μ = ω ≫ v'}
    (ht : ((curryMap b).app (op ⦋1⦌)).app K ≫ t' = t ≫ α.app q)
    (hm : ((curryMap b).app (op ⦋0⦌)).app K ≫ m' = m ≫ μ.app q)
    (hw : ((curryMap a).app (op ⦋0⦌)).app K ≫ w' = w ≫ ω.app q) :
    (relHomMap a b hab).app K ≫ linesToPoints h' =
      linesToPoints h ≫ (closedPointsMap α μ ω k₀ k₁ k).app q :=
  have huab : (curryMap u).app (op ⦋0⦌) ≫ (curryMap b).app (op ⦋0⦌) =
      (curryMap a).app (op ⦋0⦌) ≫ (curryMap u').app (op ⦋0⦌) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, hab]
  have hu : ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) ≫
      ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)) =
      ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)) ≫
        ((curryMap u').app (op ⦋0⦌) ⊗ₘ (curryMap u').app (op ⦋0⦌)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, huab]
  have he : lift e₀ e₁ ≫ (μ ⊗ₘ μ) = α ≫ lift e₀' e₁' :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [k₀]) (by simp [k₁])
  have hv : (v ⊗ₘ v) ≫ (μ ⊗ₘ μ) = (ω ⊗ₘ ω) ≫ (v' ⊗ₘ v') := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, k]
  (hoPullback.map_comp _ _ _ (NatTrans.congr_app (ends_comp_tensorHom b) K)
    (NatTrans.congr_app hu K) _ _ _ _ _).trans ((hoPullback.map_congr _ _ ht
    ((tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg (fun z ↦ z ⊗ₘ z) hw).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm))
    ((tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg (fun z ↦ z ⊗ₘ z) hm).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm))).trans
    (hoPullback.map_comp _ _ _ _ _ _ _ _ (NatTrans.congr_app he q)
      (NatTrans.congr_app hv q)).symm)

end Generic

/-! ### Halves of a point with both ends among units -/

section Halves

variable {A O W P E F : SSet.{0}} {a₀ a₁ : A ⟶ O} {v : W ⟶ O} {p : P ⟶ E} {i : F ⟶ E}
  {x : A ⟶ P} {r : O ⟶ E} {s : W ⟶ F}

/-- The start of a point with both ends among units. -/
def pairsStart (h : a₀ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) :
    hoPullback (lift a₀ a₁) (v ⊗ₘ v) ⟶ hoPullback p i :=
  hoPullback.map x (fst _ _ ≫ s) (fst _ _ ≫ r) ((lift_fst_assoc _ _ _).trans h)
    (by rw [tensorHom_fst_assoc, Category.assoc, k])

/-- The end of a point with both ends among units. -/
def pairsFinish (h : a₁ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) :
    hoPullback (lift a₀ a₁) (v ⊗ₘ v) ⟶ hoPullback p i :=
  hoPullback.map x (snd _ _ ≫ s) (snd _ _ ≫ r) ((lift_snd_assoc _ _ _).trans h)
    (by rw [tensorHom_snd_assoc, Category.assoc, k])

/-- The edge of the start. -/
theorem pairsStart_fst (h : a₀ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) :
    pairsStart (a₁ := a₁) h k ≫ hoPullback.fst p i = hoPullback.fst _ _ ≫ x := by
  rw [pairsStart, hoPullback.map_fst]

/-- The edge of the end. -/
theorem pairsFinish_fst (h : a₁ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) :
    pairsFinish (a₀ := a₀) h k ≫ hoPullback.fst p i = hoPullback.fst _ _ ≫ x := by
  rw [pairsFinish, hoPullback.map_fst]

variable {A' O' W' P' E' F' : SSet.{0}} {a₀' a₁' : A' ⟶ O'} {v' : W' ⟶ O'} {p' : P' ⟶ E'}
  {i' : F' ⟶ E'} {x' : A' ⟶ P'} {r' : O' ⟶ E'} {s' : W' ⟶ F'}
  {α : A ⟶ A'} {ω : W ⟶ W'} {μ : O ⟶ O'} {ξ : P ⟶ P'} {σ : F ⟶ F'} {ρ : E ⟶ E'}
  {hf : lift a₀ a₁ ≫ (μ ⊗ₘ μ) = α ≫ lift a₀' a₁'}
  {hg : (v ⊗ₘ v) ≫ (μ ⊗ₘ μ) = (ω ⊗ₘ ω) ≫ (v' ⊗ₘ v')} {hp : p ≫ ρ = ξ ≫ p'}
  {hi : i ≫ ρ = σ ≫ i'}

/-- The starts move along. -/
theorem pairsStart_map (h : a₀ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) (h' : a₀' ≫ r' = x' ≫ p')
    (k' : v' ≫ r' = s' ≫ i') (hx : α ≫ x' = x ≫ ξ) (hr : μ ≫ r' = r ≫ ρ)
    (hs : ω ≫ s' = s ≫ σ) :
    hoPullback.map α (ω ⊗ₘ ω) (μ ⊗ₘ μ) hf hg ≫ pairsStart (a₁ := a₁') h' k' =
      pairsStart (a₁ := a₁) h k ≫ hoPullback.map ξ σ ρ hp hi :=
  (hoPullback.map_comp _ _ _ hf hg _ _ _ _ _).trans ((hoPullback.map_congr _ _ hx
    (by rw [tensorHom_fst_assoc, hs, Category.assoc])
    (by rw [tensorHom_fst_assoc, hr, Category.assoc])).trans
    (hoPullback.map_comp _ _ _ _ _ _ _ _ hp hi).symm)

/-- The ends move along. -/
theorem pairsFinish_map (h : a₁ ≫ r = x ≫ p) (k : v ≫ r = s ≫ i) (h' : a₁' ≫ r' = x' ≫ p')
    (k' : v' ≫ r' = s' ≫ i') (hx : α ≫ x' = x ≫ ξ) (hr : μ ≫ r' = r ≫ ρ)
    (hs : ω ≫ s' = s ≫ σ) :
    hoPullback.map α (ω ⊗ₘ ω) (μ ⊗ₘ μ) hf hg ≫ pairsFinish (a₀ := a₀') h' k' =
      pairsFinish (a₀ := a₀) h k ≫ hoPullback.map ξ σ ρ hp hi :=
  (hoPullback.map_comp _ _ _ hf hg _ _ _ _ _).trans ((hoPullback.map_congr _ _ hx
    (by rw [tensorHom_snd_assoc, hs, Category.assoc])
    (by rw [tensorHom_snd_assoc, hr, Category.assoc])).trans
    (hoPullback.map_comp _ _ _ _ _ _ _ _ hp hi).symm)

end Halves

/-! ### The maps of the total spaces of a family -/

/-- A map of the total spaces of a family at one label. -/
theorem familyObj_map (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) {k k' : Fin 2 → SimplexCategory} (φ : k ⟶ k') :
    ((familyObj T).obj (m : SegalGamma)).map φ.op =
      (Codiagonal.diagramMap (T.map (φ 0).op)).app (lineIndex m (k' 1)) ≫
        (Codiagonal.diagram (T.obj (op (k 0)))).map (Codiagonal.lineMap m (φ 1)) :=
  rfl

/-- A line of one length in the line direction. -/
abbrev lineLevel (a : SimplexCategory) : Fin 1 → SimplexCategory :=
  (consFunctor 0).obj (a, zeroIndex 0)

/-- An index of the total spaces: a length in the family and one in the line. -/
abbrev familyLevel (a : SimplexCategory) (K : Fin 1 → SimplexCategory) :
    Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (a, K)

/-- The steps in the family on the total spaces. -/
theorem familyObj_map_family (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) {a b : SimplexCategory} (c : a ⟶ b) (K : Fin 1 → SimplexCategory) :
    (((familyObj T).obj (m : SegalGamma)).curry.map c.op).app (op K) =
      (Codiagonal.diagramMap (T.map c.op)).app (lineIndex m (K 0)) := by
  refine (familyObj_map T m (k := familyLevel a K) (k' := familyLevel b K)
    ((consFunctor 1).map ((c, 𝟙 K) : (a, K) ⟶ (b, K)))).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  refine (congrArg (Codiagonal.diagram (T.obj (op a))).map ?_).trans
    ((Codiagonal.diagram (T.obj (op a))).map_id (lineIndex m (K 0)))
  exact Prod.ext rfl (congrArg Quiver.Hom.op (Codiagonal.lineFunctor.map_id (K 0)))

/-- The steps in the line on the total spaces. -/
theorem familyObj_map_lineLevel
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) (a : SimplexCategory) {K K' : Fin 1 → SimplexCategory} (φ : K ⟶ K') :
    (((familyObj T).obj (m : SegalGamma)).curry.obj (op a)).map φ.op =
      (Codiagonal.diagram (T.obj (op a))).map (Codiagonal.lineMap m (φ 0)) := by
  refine (familyObj_map T m (k := familyLevel a K) (k' := familyLevel a K')
    ((consFunctor 1).map ((𝟙 a, φ) : (a, K) ⟶ (a, K')))).trans ?_
  exact (congrArg (fun t ↦ (Codiagonal.diagramMap t).app (lineIndex m (K' 0)) ≫ _)
    (T.map_id (op a))).trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (diagramFunctor.map_id (T.obj (op a))) _)).trans (Category.id_comp _))

variable (T) in
/-- The unit label in the total spaces. -/
abbrev familyObjUnit :
    (familyObj T).obj ((0 : ℕ) : SegalGamma) ⟶ (familyObj T).obj ((1 : ℕ) : SegalGamma) :=
  (familyObj T).map (SegalGamma.unitHom (1 : ℕ))

/-- The unit label at one index. -/
theorem familyObjUnit_app (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (a : SimplexCategory) (K : Fin 1 → SimplexCategory) :
    ((curryMap (familyObjUnit T)).app (op a)).app (op K) =
      (Codiagonal.diagram (T.obj (op a))).map (X := lineIndex 0 (K 0)) (Y := lineIndex 1 (K 0))
        (SegalGamma.unitHom (1 : ℕ), 𝟙 _) :=
  (congrArg (fun t ↦ (Codiagonal.diagramMap t).app (lineIndex 0 (K 0)) ≫ _)
    (T.map_id (op a))).trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (diagramFunctor.map_id (T.obj (op a))) _)).trans (Category.id_comp _))

/-- An end of a line restricts to the end in the family. -/
theorem familyEnd_restrict (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) {a' b' : SimplexCategory} (c : a' ⟶ b') {K : Fin 1 → SimplexCategory}
    {a b : SimplexCategory} (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (((familyObj T).obj (m : SegalGamma)).curry.map c.op).app (op K) ≫
        restrict (T.obj (op a')) m f g h =
      restrict (T.obj (op b')) m f g h ≫
        (((modelFamily T).map c.op).app (m : SegalGamma)).app (op (pairIndex a b)) :=
  (congrArg (· ≫ restrict (T.obj (op a')) m f g h) (familyObj_map_family T m c K)).trans
    ((restrictNat m f g h).naturality (T.map c.op))

/-- Restriction carries units to units. -/
theorem familyObjUnit_restrict
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (a' : SimplexCategory) {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    ((curryMap (familyObjUnit T)).app (op a')).app (op K) ≫ restrict (T.obj (op a')) 1 f g h =
      restrict (T.obj (op a')) 0 f g h ≫
        (familyLabel (modelFamily T) a').app (op (pairIndex a b)) := by
  refine (congrArg (· ≫ restrict (T.obj (op a')) 1 f g h) (familyObjUnit_app T a' K)).trans ?_
  exact restrict_label (T.obj (op a')) (r := 0) (r' := 1) (SegalGamma.unitHom (1 : ℕ)) f g h

/-! ### Restriction of closed lines -/

/-- Restriction to a rectangle compares the closed lines with the closed edges of the family. -/
theorem isLineComparison_restrict {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    IsLineComparison (K := op K) (familyObjUnit T) (familyEnd (modelFamily T) 1 0)
      (familyEnd (modelFamily T) 1 1) (familyLabel (modelFamily T) ⦋0⦌)
      (q := op (pairIndex a b)) (restrict (T.obj (op ⦋1⦌)) 1 f g h)
      (restrict (T.obj (op ⦋0⦌)) 1 f g h) (restrict (T.obj (op ⦋0⦌)) 0 f g h) :=
  ⟨familyEnd_restrict T 1 _ f g h, familyEnd_restrict T 1 _ f g h,
    familyObjUnit_restrict T ⦋0⦌ f g h⟩

variable (T) in
/-- **A line with ends at the units, restricted to a rectangle.** -/
def edgesRestrict {K : Fin 1 → SimplexCategory} {a b : SimplexCategory} (f : a ⟶ K 0)
    (g : b ⟶ K 0) (h : IsBelow f g) :
    (relHom (familyObjUnit T)).obj (op K) ⟶
      (familyEdges (modelFamily T)).obj (op (pairIndex a b)) :=
  linesToPoints (isLineComparison_restrict (T := T) f g h)

/-- Restriction does not depend on how the rectangle is written. -/
theorem edgesRestrict_congr {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    {f f' : a ⟶ K 0} {g g' : b ⟶ K 0} (hf : f = f') (hg : g = g') (h : IsBelow f g) :
    edgesRestrict T f g h = edgesRestrict T f' g' (hf ▸ hg ▸ h) := by
  subst hf hg
  rfl

/-- A smaller rectangle. -/
theorem edgesRestrict_step {K : Fin 1 → SimplexCategory} {a b a' b' : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) (f' : a' ⟶ a) (g' : b' ⟶ b) :
    edgesRestrict T f g h ≫ (familyEdges (modelFamily T)).map (pairHom f' g').op =
      edgesRestrict T (f' ≫ f) (g' ≫ g) (h.precomp f' g') :=
  linesToPoints_step (isLineComparison_restrict (T := T) f g h) (pairHom f' g').op
    (isLineComparison_restrict (f' ≫ f) (g' ≫ g) (h.precomp f' g'))
    (Codiagonal.restrict_levMap f g h f' g') (Codiagonal.restrict_levMap f g h f' g')
    (Codiagonal.restrict_levMap f g h f' g')

/-- A step of the line followed by restriction. -/
theorem restrict_lineLevel (a' : SimplexCategory) (m : ℕ) {K K' : Fin 1 → SimplexCategory}
    (φ : K ⟶ K') {a b : SimplexCategory} (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (((familyObj T).obj (m : SegalGamma)).curry.obj (op a')).map φ.op ≫
        restrict (T.obj (op a')) m f g h =
      restrict (T.obj (op a')) m (f ≫ φ 0) (g ≫ φ 0) (h.postcomp (φ 0)) :=
  (congrArg (· ≫ restrict (T.obj (op a')) m f g h) (familyObj_map_lineLevel T m a' φ)).trans
    (Codiagonal.map_restrict (φ 0) f g h)

/-- A rectangle in a shorter line. -/
theorem map_edgesRestrict {K K' : Fin 1 → SimplexCategory} (φ : K ⟶ K') {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (relHom (familyObjUnit T)).map φ.op ≫ edgesRestrict T f g h =
      edgesRestrict T (f ≫ φ 0) (g ≫ φ 0) (h.postcomp (φ 0)) :=
  map_linesToPoints (isLineComparison_restrict (T := T) f g h) φ.op
    (isLineComparison_restrict (f ≫ φ 0) (g ≫ φ 0) (h.postcomp (φ 0)))
    (restrict_lineLevel ⦋1⦌ 1 φ f g h) (restrict_lineLevel ⦋0⦌ 1 φ f g h)
    (restrict_lineLevel ⦋0⦌ 0 φ f g h)

/-- A line at the unit label restricts to a unit. -/
theorem relUnit_edgesRestrict {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (relUnit (familyObjUnit T)).app (op K) ≫ edgesRestrict T f g h =
      restrict (T.obj (op ⦋1⦌)) 0 f g h ≫
        (familyUnit (modelFamily T)).app (op (pairIndex a b)) :=
  relUnit_linesToPoints (isLineComparison_restrict (T := T) f g h)
    (restrict (T.obj (op ⦋1⦌)) 0 f g h) (familyObjUnit_restrict T ⦋1⦌ f g h)
    (familyEnd_restrict T 0 _ f g h) (familyEnd_restrict T 0 _ f g h)

/-- Restriction of closed lines is natural in the family. -/
theorem edgesRestrict_map (φ : T ⟶ T') {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (relHomMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
        ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
        ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ)))).app (op K) ≫
        edgesRestrict T' f g h =
      edgesRestrict T f g h ≫
        (familyEdgesMap (modelFamilyMap φ)).app (op (pairIndex a b)) :=
  linesToPoints_map (isLineComparison_restrict (T := T) f g h)
    (isLineComparison_restrict (T := T') f g h)
    ((restrictNat 1 f g h).naturality (φ.app (op ⦋1⦌)))
    ((restrictNat 1 f g h).naturality (φ.app (op ⦋0⦌)))
    ((restrictNat 0 f g h).naturality (φ.app (op ⦋0⦌)))

/-! ### Closed cells as two steps -/

/-- A step of the line of closed edges at an index. -/
abbrev lineHom {a b : SimplexCategory} (c : a ⟶ b) : lineLevel a ⟶ lineLevel b :=
  (consFunctor 0).map ((c, 𝟙 (zeroIndex 0)) : (a, zeroIndex 0) ⟶ (b, zeroIndex 0))

/-- The closed cells of one more dimension are closed cells of lines. -/
def loopingSucc (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + (k + 1))} (u : U ⟶ X) :
    relLooping (k + 1) (n := n) u ⟶ relLooping k (relUnit (n := n + k) u) :=
  𝟙 (relLooping (k + 1) (n := n) u)
/-- The closed cells of dimension zero are the cells. -/
def loopingZero {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X) :
    relLooping 0 (n := n) u ⟶ X := 𝟙 (relLooping 0 (n := n) u)
/-- Maps of closed cells are maps of closed cells of lines. -/
theorem loopingSucc_map (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{0} (n + (k + 1))}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relLoopingMap (k + 1) a b h ≫ loopingSucc k u' = loopingSucc k u ≫
      relLoopingMap k ((curryMap a).app (op ⦋1⦌)) (relHomMap (n := n + k) a b h)
        (relUnit_comp_relHomMap (n := n + k) a b h) :=
  (Category.comp_id _).trans (Category.id_comp _).symm
/-- Maps of closed cells of dimension zero are the maps. -/
theorem loopingZero_map {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{0} (n + 0)} {u : U ⟶ X}
    {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relLoopingMap 0 a b h ≫ loopingZero u' = loopingZero u ≫ b :=
  (Category.comp_id _).trans (Category.id_comp _).symm

section TwoPoints

variable {U X U' X' : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)

/-- The lines between the ends of lines. -/
abbrev lineEnds : (relHom u).obj (op (lineLevel ⦋1⦌)) ⟶
    (relHom u).obj (op (lineLevel ⦋0⦌)) ⊗ (relHom u).obj (op (lineLevel ⦋0⦌)) :=
  lift ((relHom u).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    ((relHom u).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)

/-- Lines of lines with ends among the units. -/
abbrev relTwo : SSet.{0} :=
  hoPullback (lineEnds u)
    ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌)))

variable {V W V' W' : NUpleSimplicialSpace.{0} 1}

/-- A line of a map with ends among the units, as a homotopy fibre product. -/
def toLineEnds (v : W ⟶ V) :
    (relHom v).obj (op (zeroIndex 0)) ⟶
      hoPullback (lift (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
        (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op))
        (v.app (op (lineLevel ⦋0⦌)) ⊗ₘ v.app (op (lineLevel ⦋0⦌))) :=
  𝟙 ((relHom v).obj (op (zeroIndex 0)))

/-- Closed cells of dimension two are lines of lines. -/
def loopingTwo (u : U ⟶ X) : relLooping 2 (n := 0) u ⟶ relHom (relUnit u) :=
  loopingSucc 1 (n := 0) u ≫ loopingSucc 0 (n := 0) (relUnit u) ≫
    loopingZero (n := 0) (relUnit (relUnit u))
/-- Maps of closed cells of dimension two are maps of lines of lines. -/
theorem loopingTwo_map {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relLoopingMap 2 (n := 0) a b h ≫ loopingTwo u' = loopingTwo u ≫
      relHomMap ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h) (relUnit_comp_relHomMap a b h) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (loopingSucc_map 1 a b h)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (loopingSucc_map 0 _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (loopingZero_map _ _ _)).trans
    (Category.assoc _ _ _).symm)

/-- A closed cell of dimension two as a line of lines. -/
def toRelTwo (u : U ⟶ X) : (relLooping 2 (n := 0) u).obj (op (zeroIndex 0)) ⟶ relTwo u :=
  (loopingTwo u).app (op (zeroIndex 0)) ≫ toLineEnds (relUnit u)

/-- Maps of lines on their ends. -/
theorem toLineEnds_map {v : W ⟶ V} {v' : W' ⟶ V'} (a : W ⟶ W') (b : V ⟶ V')
    (h : v ≫ b = a ≫ v')
    (hf : lift (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
        (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op) ≫
          (b.app (op (lineLevel ⦋0⦌)) ⊗ₘ b.app (op (lineLevel ⦋0⦌))) =
      b.app (op (lineLevel ⦋1⦌)) ≫ lift (V'.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
        (V'.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op))
    (hg : (v.app (op (lineLevel ⦋0⦌)) ⊗ₘ v.app (op (lineLevel ⦋0⦌))) ≫
        (b.app (op (lineLevel ⦋0⦌)) ⊗ₘ b.app (op (lineLevel ⦋0⦌))) =
      (a.app (op (lineLevel ⦋0⦌)) ⊗ₘ a.app (op (lineLevel ⦋0⦌))) ≫
        (v'.app (op (lineLevel ⦋0⦌)) ⊗ₘ v'.app (op (lineLevel ⦋0⦌)))) :
    (relHomMap a b h).app (op (zeroIndex 0)) ≫ toLineEnds v' =
      toLineEnds v ≫ hoPullback.map (b.app (op (lineLevel ⦋1⦌)))
        (a.app (op (lineLevel ⦋0⦌)) ⊗ₘ a.app (op (lineLevel ⦋0⦌)))
        (b.app (op (lineLevel ⦋0⦌)) ⊗ₘ b.app (op (lineLevel ⦋0⦌))) hf hg :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The maps of closed cells of dimension two on lines of lines. -/
theorem toRelTwo_map {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    (hf : lineEnds u ≫ ((relHomMap a b h).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relHomMap a b h).app (op (lineLevel ⦋0⦌))) =
      (relHomMap a b h).app (op (lineLevel ⦋1⦌)) ≫ lineEnds u')
    (hg : ((relUnit u).app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u).app (op (lineLevel ⦋0⦌))) ≫
        ((relHomMap a b h).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relHomMap a b h).app (op (lineLevel ⦋0⦌))) =
      (((curryMap a).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          ((curryMap a).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌))) ≫
        ((relUnit u').app (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit u').app (op (lineLevel ⦋0⦌)))) :
    (relLoopingMap 2 (n := 0) a b h).app (op (zeroIndex 0)) ≫ toRelTwo u' =
      toRelTwo u ≫ hoPullback.map ((relHomMap a b h).app (op (lineLevel ⦋1⦌)))
        (((curryMap a).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          ((curryMap a).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌)))
        ((relHomMap a b h).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relHomMap a b h).app (op (lineLevel ⦋0⦌))) hf hg :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toLineEnds (relUnit u'))
    (NatTrans.congr_app (loopingTwo_map a b h) (op (zeroIndex 0)))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (toLineEnds_map _ _ (relUnit_comp_relHomMap a b h) hf hg)).trans
          (Category.assoc _ _ _).symm)))

/-- The units of lines move along. -/
theorem relUnit_app_map {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (relUnit u).app K ≫ (relHomMap a b h).app K =
      ((curryMap a).app (op ⦋1⦌)).app K ≫ (relUnit u').app K :=
  NatTrans.congr_app (relUnit_comp_relHomMap a b h) K

end TwoPoints

variable (T) in
/-- The horizontal edge of a closed line. -/
abbrev horRestrict :
    (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)) ⟶
      (familyEdges (modelFamily T)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  edgesRestrict T (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _)

variable (T) in
/-- The vertical edge of a closed line. -/
abbrev verRestrict :
    (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)) ⟶
      (familyEdges (modelFamily T)).obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  edgesRestrict T (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
    (Codiagonal.isBelow_const_last _ _)

variable (T) in
/-- The point of a closed line of length zero. -/
abbrev pointRestrict :
    (relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌)) ⟶
      (familyEdges (modelFamily T)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  edgesRestrict T (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)

/-- The start of a horizontal edge is the start of the line. -/
theorem horRestrict_start :
    (relHom (familyObjUnit T)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op ≫
        pointRestrict T =
      horRestrict T ≫ (familyEdges (modelFamily T)).map (rowStep 0) :=
  (map_edgesRestrict (T := T) (K := lineLevel ⦋0⦌) (K' := lineLevel ⦋1⦌) _ _ _ _).trans
    ((edgesRestrict_congr ((Category.id_comp _).trans (Category.comp_id _).symm) rfl _).trans
      (edgesRestrict_step (T := T) (K := lineLevel ⦋1⦌) _ _ _ _ _).symm)

/-- The end of a vertical edge is the end of the line. -/
theorem verRestrict_end :
    (relHom (familyObjUnit T)).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op ≫
        pointRestrict T =
      verRestrict T ≫ (familyEdges (modelFamily T)).map (gridStep ⦋0⦌ 1) :=
  (map_edgesRestrict (T := T) (K := lineLevel ⦋0⦌) (K' := lineLevel ⦋1⦌) _ _ _ _).trans
    ((edgesRestrict_congr rfl ((Category.id_comp _).trans (Category.comp_id _).symm) _).trans
      (edgesRestrict_step (T := T) (K := lineLevel ⦋1⦌) _ _ _ _ _).symm)

/-- The edges of a line meet at the corner. -/
theorem verRestrict_horRestrict :
    verRestrict T ≫ (familyEdges (modelFamily T)).map (gridStep ⦋0⦌ 0) =
      horRestrict T ≫ (familyEdges (modelFamily T)).map (rowStep 1) :=
  (edgesRestrict_step (T := T) (K := lineLevel ⦋1⦌) _ _ _ _ _).trans
    ((edgesRestrict_congr ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) _).trans
      (edgesRestrict_step (T := T) (K := lineLevel ⦋1⦌) _ _ _ _ _).symm)

/-- A point at the unit label restricts to a unit. -/
theorem relUnit_pointRestrict :
    (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ≫ pointRestrict T =
      (restrictPoint 0).app (T.obj (op ⦋1⦌)) ≫
        (familyUnit (modelFamily T)).app (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
  relUnit_edgesRestrict (T := T) (K := lineLevel ⦋0⦌) _ _ _

variable (T) in
/-- The horizontal step of a closed cell. -/
def restrictStart :
    relTwo (familyObjUnit T) ⟶ familyStart (modelFamily T) :=
  pairsStart (horRestrict_start (T := T)) (relUnit_pointRestrict (T := T))

variable (T) in
/-- The vertical step of a closed cell. -/
def restrictFinish :
    relTwo (familyObjUnit T) ⟶ familyFinish (modelFamily T) :=
  pairsFinish (verRestrict_end (T := T)) (relUnit_pointRestrict (T := T))

/-- The two steps of a closed cell meet. -/
theorem restrictFinish_restrictStart :
    restrictFinish T ≫ familyFinishEdge (modelFamily T) =
      restrictStart T ≫ familyStartEdge (modelFamily T) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pairsFinish_fst (verRestrict_end (T := T)) (relUnit_pointRestrict (T := T)))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) verRestrict_horRestrict).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pairsStart_fst (horRestrict_start (T := T)) (relUnit_pointRestrict (T := T))).symm).trans
          (Category.assoc _ _ _))))))

variable (T) in
/-- **A closed cell of the total spaces of a family as two steps.** -/
def familyRestrict :
    (closedCells 2 (n := 0) (familyObj T)).obj (op (zeroIndex 0)) ⟶
      familySteps (modelFamily T) :=
  toRelTwo (familyObjUnit T) ≫ hoPullback.lift (restrictFinish_restrictStart (T := T))

/-- **Restriction to the two steps is natural in the family.** -/
theorem familyRestrict_map (φ : T ⟶ T') :
    (closedCellsMap 2 (n := 0) (familyObjMap φ)).app (op (zeroIndex 0)) ≫ familyRestrict T' =
      familyRestrict T ≫ familyStepsMap (modelFamilyMap φ) := by
  have hA := (relHomMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
    ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
    ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ)))).naturality
  have hf := lift_comp_tensorHom
    (hA (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (hA (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)
  have hg := tensorHom_comp_congr (relUnit_app_map ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
    ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
    ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ))) (op (lineLevel ⦋0⦌)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (toRelTwo_map _ _ _ hf hg)).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm)))
  refine congrArg (toRelTwo (familyObjUnit T) ≫ ·) ?_
  refine (hoPullback.comp_lift _ _).trans (Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm)
  exact hoPullback.lift_congr _
    (pairsFinish_map (verRestrict_end (T := T)) (relUnit_pointRestrict (T := T))
      (verRestrict_end (T := T')) (relUnit_pointRestrict (T := T'))
      (edgesRestrict_map φ _ _ _) (edgesRestrict_map φ _ _ _)
      ((restrictPoint 0).naturality (φ.app (op ⦋1⦌))))
    (pairsStart_map (horRestrict_start (T := T)) (relUnit_pointRestrict (T := T))
      (horRestrict_start (T := T')) (relUnit_pointRestrict (T := T'))
      (edgesRestrict_map φ _ _ _) (edgesRestrict_map φ _ _ _)
      ((restrictPoint 0).naturality (φ.app (op ⦋1⦌))))

/-! ### Families in their replacements -/

variable (T) in
/-- **A family in its replacements.** -/
def modelFamilyUnit : T ⟶ modelFamily T where
  app j := Extension.modelUnit (T.obj j)
  naturality _ _ u := (Extension.modelUnit_naturality (T.map u)).symm

/-- Replacement is natural in the family. -/
theorem modelFamilyUnit_naturality (φ : T ⟶ T') :
    modelFamilyUnit T ≫ modelFamilyMap φ = φ ≫ modelFamilyUnit T' :=
  NatTrans.ext (funext fun j ↦ Extension.modelUnit_naturality (φ.app j))

/-- Maps of families with Kan values which are weak equivalences are such on the steps. -/
theorem isWeakEquivalence_familyStepsMap (φ : T ⟶ T')
    (k : ∀ n (m : ℕ) q, SSet.KanComplex (((T.obj n).obj (m : SegalGamma)).obj q))
    (k' : ∀ n (m : ℕ) q, SSet.KanComplex (((T'.obj n).obj (m : SegalGamma)).obj q))
    (hφ : ∀ n (m : ℕ) q, IsWeakEquivalence (((φ.app n).app (m : SegalGamma)).app q)) :
    IsWeakEquivalence (familyStepsMap φ) := by
  have kE : ∀ q, SSet.KanComplex ((familyEdges T).obj q) := fun q ↦
    have := k (op ⦋1⦌) 1 q; have := k (op ⦋0⦌) 1 q; have := k (op ⦋0⦌) 0 q
    kanComplex_closedPoints q
  have kE' : ∀ q, SSet.KanComplex ((familyEdges T').obj q) := fun q ↦
    have := k' (op ⦋1⦌) 1 q; have := k' (op ⦋0⦌) 1 q; have := k' (op ⦋0⦌) 0 q
    kanComplex_closedPoints q
  have hE : ∀ q, IsWeakEquivalence ((familyEdgesMap φ).app q) := fun q ↦
    have := k (op ⦋1⦌) 1 q; have := k (op ⦋0⦌) 1 q; have := k (op ⦋0⦌) 0 q
    have := k' (op ⦋1⦌) 1 q; have := k' (op ⦋0⦌) 1 q; have := k' (op ⦋0⦌) 0 q
    isWeakEquivalence_closedPointsMap _ _ _ _ _ _ q (hφ _ _ q) (hφ _ _ q) (hφ _ _ q)
  have := kE (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := kE' (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := kE (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := kE' (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := kE (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := kE' (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := k (op ⦋1⦌) 0 (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := k' (op ⦋1⦌) 0 (op (pairIndex ⦋0⦌ ⦋0⦌))
  have : SSet.KanComplex (familyStart T) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (familyFinish T) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (familyStart T') := kanComplex_hoPullback _ _
  have : SSet.KanComplex (familyFinish T') := kanComplex_hoPullback _ _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hE _) (hφ _ _ _) (hE _) _ _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hE _) (hφ _ _ _) (hE _) _ _)
    (hE _) _ _

/-- **The replacement of a family of targets does not change the steps.** -/
theorem isWeakEquivalence_familyStepsMap_modelFamilyUnit (hT : ∀ n, IsTarget (T.obj n)) :
    IsWeakEquivalence (familyStepsMap (modelFamilyUnit T)) :=
  isWeakEquivalence_familyStepsMap (modelFamilyUnit T)
    (fun n m q ↦ (hT n).kan ((m : SegalGamma), q))
    (fun n m q ↦ kanComplex_modelCells hT (Index.mk m q.unop) n)
    fun n m q ↦ Extension.isWeakEquivalence_modelUnit (T.obj n) (m : SegalGamma) q

end FusionFieldTheory.CosliceTwo
