import Canon.Lemmas.CobordismProgram.HalfDualizable.OneObject
import Canon.Lemmas.CobordismProgram.HalfDualizable.Relabel
import Canon.Lemmas.CobordismProgram.LineTarget
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels

/-!
# Adjoint endomorphisms between two copies of one object

In any 2-uple simplicial space the identity arrow of an object is right adjoint to itself, read
between two labelled copies of the object.  In the 2-category of lines graded by a monoid, which
has one object, the line of degree `y` is right adjoint to the line of degree `x` exactly when
`x` and `y` are inverse to each other.

## Main results

* `CobordismProgram.isRightAdjointArrow_idHom`
* `CobordismProgram.isRightAdjointArrow_lineHom_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

/-- An arrow with constant paths, with labelled ends, is the point on the arrow with the labels
and constant paths. -/
theorem labelledArrow_of_vertex (X : NUpleSimplicialSpace.{0} 2)
    (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) {c} {y} {h}
    (hf : f = hoPullback.vertex c y h) (h') :
    labelledArrow X x i j f = hoPullback.vertex ((X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) c)
      (fun v => ![i, j] v) h' := by
  subst hf
  unfold labelledArrow
  exact hoPullback.map_app_vertex _ _ _ _ _ c y h rfl rfl h'

/-- The comparison map of a commuting square takes a vertex to the vertex of its two images. -/
theorem hoPullback_lift_app {W X Y Z : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X}
    {b : W ⟶ Y} (w : a ≫ f = b ≫ g) (v : W _⦋0⦌) :
    (hoPullback.lift w).app (op ⦋0⦌) v = hoPullback.vertex (a.app (op ⦋0⦌) v) (b.app (op ⦋0⦌) v)
      (congrArg (fun φ : W ⟶ Z => φ.app (op ⦋0⦌) v) w) :=
  hoPullback.lift_app_eq_vertex w v rfl rfl _

section Identity

variable (X : NUpleSimplicialSpace.{0} 2) (a : ((truncation 1 1).obj X).Obj)

/-- The level `(k, 0)` point degenerate on the object. -/
abbrev degenerateLevelPoint (k : SimplexCategory) :
    ((((splitFirst 1).obj X).obj (op k)).obj (op fun _ : Fin 1 => ⦋0⦌)) _⦋0⦌ :=
  (X.map (toZero ((consFunctor 1).obj (k, zeroIndex 1))).op).app (op ⦋0⦌) (ofTruncObj X a)

/-- A point degenerate on the objects restricts to one. -/
theorem map_toZero_point {K K' : Fin 2 → SimplexCategory} (φ : K' ⟶ K) (o : X.Obj) :
    (X.map φ.op).app (op ⦋0⦌) ((X.map (toZero K).op).app (op ⦋0⦌) o) =
      (X.map (toZero K').op).app (op ⦋0⦌) o := by
  rw [← hom_zeroIndex_ext (φ ≫ toZero K) (toZero K'), mapOp_comp]
  rfl

/-- The degenerate points satisfy the condition of a point with constant paths, for every
labelling. -/
theorem degenerateLevelPoint_condition (x : Fin 2 → X.Obj) (hx : ∀ p, x p = ofTruncObj X a)
    (k : SimplexCategory) (t : Fin (k.len + 1) → Fin 2) :
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op k)).app
        (op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) (degenerateLevelPoint X a k) =
      ((((vertexPowers 1).map (labelPoints X x)).app (op k)).app
        (op fun _ : Fin 1 => ⦋0⦌)).app (op ⦋0⦌) t := by
  refine funext fun v => ?_
  have hx' := hx (t v)
  change (X.map ((consFunctor 1).map _).op).app (op ⦋0⦌) _ =
    (X.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((X.map _).app (op ⦋0⦌) (x (t v)))
  rw [hx', show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X _ _).symm (op ⦋0⦌))
    (ofTruncObj X a)).trans ?_
  exact congrArg (fun f => (X.map (Quiver.Hom.op f)).app (op ⦋0⦌) (ofTruncObj X a))
    (hom_zeroIndex_ext _ _)

/-- An object of the two labelled copies: the point with constant path on the first label. -/
def firstLabelPoint (x : Fin 2 → X.Obj) (hx : ∀ p, x p = ofTruncObj X a) :
    (((twoObjects X x) _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  hoPullback.vertex (degenerateLevelPoint X a ⦋0⦌) ((fun _ => 0 : Fin 1 → Fin 2) :)
    (degenerateLevelPoint_condition X a x hx ⦋0⦌ (fun _ => 0))

/-- The relabelled degenerate arrow on the first copy. -/
theorem relabelObjects_degenerateSimplex (x : Fin 2 → X.Obj) (hx : ∀ p, x p = ofTruncObj X a)
    (t : Fin 2 → Fin 2) :
    ((relabelObjects X x (fun p => (hx p).trans (hx 0).symm) ⦋1⦌ t).app (op ⦋0⦌)).app (op ⦋0⦌)
        (degenerateSimplex (twoObjects X x) 1 (firstLabelPoint X a x hx)) =
      hoPullback.vertex (degenerateLevelPoint X a ⦋1⦌) t
        (degenerateLevelPoint_condition X a x hx ⦋1⦌ t) := by
  have e : degenerateSimplex (twoObjects X x) 1 (firstLabelPoint X a x hx) =
      hoPullback.vertex (degenerateLevelPoint X a ⦋1⦌) ((fun _ => 0 : Fin 2 → Fin 2) :)
        (degenerateLevelPoint_condition X a x hx ⦋1⦌ (fun _ => 0)) := by
    refine hoPullbackFunctor.map_app_vertex _ _ _ _ ?_ rfl _
    show (((((splitFirst 1).obj X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app
      (op fun _ : Fin 1 => ⦋0⦌)) ≫ (((splitFirst 1).obj X).obj (op ⦋1⦌)).map
        (𝟙 (op fun _ : Fin 1 => ⦋0⦌))).app (op ⦋0⦌) (degenerateLevelPoint X a ⦋0⦌) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact map_toZero_point X ((consFunctor 1).map
      ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 _) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 1)))
      (ofTruncObj X a)
  rw [e]
  refine hoPullback.map_app_vertex (𝟙 _) (constLabels t) (𝟙 _) (by simp)
    (constLabels_condition X x (fun p => (hx p).trans (hx 0).symm) t _) _ _ _ rfl rfl _

/-- The identity arrow with labelled ends is the degenerate point with the two labels. -/
theorem labelledArrow_idHom (i j : Fin 2)
    (hz : ∀ p, ofTruncObj X (![a, a] p) = ofTruncObj X a)
    (f : (((truncation 1 1).obj X).homSpace (![a, a] i) (![a, a] j)).Obj)
    (hf : HEq f (((truncation 1 1).obj X).idHom a)) :
    labelledArrow X ![a, a] i j f =
      hoPullback.vertex (degenerateLevelPoint X a ⦋1⦌) ((![i, j] : Fin 2 → Fin 2) :)
        (degenerateLevelPoint_condition X a _ hz ⦋1⦌ ![i, j]) := by
  -- the arrow under the identity is the degenerate one on the object
  have hc : (X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌)
      ((((truncation 1 1).obj X).curry.σ 0).app (op (zeroIndex 0)) |>.app (op ⦋0⦌)
        ((((truncation 1 1).obj X).objPoint a).app (op (zeroIndex 0)) |>.app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 Δ[0])))) = degenerateLevelPoint X a ⦋1⦌ := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    erw [SSet.yonedaEquiv_const]
    show ((X.map ((appendZeroFunctor 1 1).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op ≫
        X.map ((appendZeroFunctor 1 1).map ((consFunctor 0).map ((SimplexCategory.σ 0, 𝟙 _) :
          ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋0⦌, zeroIndex 0)))).op) ≫ X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) a = _
    rw [← mapOp_comp, ← mapOp_comp]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (mapOp_comp X _ _)
      (op ⦋0⦌)) a)
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) a) (hom_truncIndex_ext _ _)
  fin_cases i <;> fin_cases j <;> cases eq_of_heq hf <;>
    refine (labelledArrow_of_vertex X _ _ _ _
      (hoPullback_lift_app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) ?_).trans
      (hoPullback.vertex_congr _ hc rfl) <;>
    exact hc.symm ▸ degenerateLevelPoint_condition X a _ hz ⦋1⦌ ![_, _]

/-- **The identity arrow of an object is right adjoint to itself**, between two copies of the
object. -/
theorem isRightAdjointArrow_idHom :
    IsRightAdjointArrow X (((truncation 1 1).obj X).idHom a)
      (((truncation 1 1).obj X).idHom a) := by
  have hz : ∀ p, ofTruncObj X (![a, a] p) = ofTruncObj X a := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  unfold IsRightAdjointArrow
  rw [labelledArrow_idHom X a 0 1 hz _ HEq.rfl, labelledArrow_idHom X a 1 0 hz _ HEq.rfl,
    ← relabelObjects_degenerateSimplex X a _ hz ![0, 1],
    ← relabelObjects_degenerateSimplex X a _ hz ![1, 0]]
  exact isAdjointPair_of_labelFamily _
    (fun θ t => relabelObjects_comp_map X _ (fun p => (hz p).trans (hz 0).symm) θ t)
    (exists_simplex_edges_degenerateSimplex _ _ (unitCounitCell_degenerateSimplex _) 1 2 2 3)

end Identity

section Lines

variable {A : Type} [Monoid A]

/-- The levels with first index `0` of the lines have one point in every degree. -/
theorem lineTarget_subsingleton (b : (Fin 1 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Subsingleton (((((splitFirst 1).obj (lineTarget A)).obj (op ⦋0⦌)).obj b).obj d) :=
  lineNerveSet_subsingleton A _ rfl

/-- The levels of the lines are their double nerve. -/
def linePairLevelsIso (A : Type) [Monoid A] : pairLevels (lineTarget A) ≅ lineNerve A :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
    (fun _ => rfl)

/-- The level point of the arrow of degree `x` is that arrow. -/
theorem levelPoint_lineHom (x : A) :
    (((linePairLevelsIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (levelPoint (lineTarget A) (lineHom x)) = lineNerve.arrow x := by
  refine lineNerve.ext_one ?_
  change (show LineCell A 1 0 from (hoPullback.fst _ _).app (op ⦋0⦌) (lineHom x)).obj 0 1 0 = _
  exact congrArg (fun c : LineCell A 1 0 => c.obj 0 1 0) (hoPullback.fst_app_vertex ..)

/-- **In the lines with one object the right adjoint of a degree is its inverse.** -/
theorem isRightAdjointArrow_lineHom_iff (x y : A) :
    IsRightAdjointArrow (lineTarget A) (lineHom x) (lineHom y) ↔ x * y = 1 ∧ y * x = 1 := by
  rw [isRightAdjointArrow_iff_of_subsingleton _ lineTarget_subsingleton]
  have hiff := lineNerve.exists_simplex_edges_iff
    (fun ω => (unitCounitCell_iff_adjunctionArrows ω).trans (lineNerve.cell_iff ω))
    (lineNerve.arrow x) (lineNerve.arrow y)
  rw [lineNerve.entry_arrow, lineNerve.entry_arrow] at hiff
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hiff
  · have h' := CobordismLow.DualLink.isAdjointPair_map (linePairLevelsIso A).hom h
    rwa [levelPoint_lineHom, levelPoint_lineHom] at h'
  · have h' := CobordismLow.DualLink.isAdjointPair_map (linePairLevelsIso A).inv h
    rw [← levelPoint_lineHom x, ← levelPoint_lineHom y] at h'
    simp only [← NatTrans.comp_app_apply, ← NatTrans.comp_app, Iso.hom_inv_id] at h'
    exact h'

end Lines

end CobordismProgram
