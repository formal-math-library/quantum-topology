import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PointSections
import Canon.Lemmas.InfinityCat.MarkedDescent.Arrows
import Canon.Lemmas.InfinityCat.MarkedDescent.HomotopyInverse
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# Descent for families indexed by the maps to an object

Let `p` be an object of a category `C` and `φ : J ⥤ C` a functor.  The coCartesian sections over `J`
of the families indexed by the maps to `p` are the functors out of the category of the maps from
values of `φ` to `p` that invert all maps.  So they extend from a full subcategory into which this
category deforms.

## Main results

* `ComplementaryLemmas.PointFamilies.pointFamily.extends_of_deformation`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.Monadicity MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat.RelativeNerve (overObj OverSimplex)

noncomputable section

namespace ComplementaryLemmas.PointFamilies.pointFamily

variable {C : Type (u + 1)} [Category.{u} C] {D : SSet.{u + 1}} {p : C}
  {J : Type (u + 1)} [Category.{u} J] (φ : J ⥤ C)

/-- The chain of values of a functor. -/
abbrev chain : nerve J ⟶ nerve (AsSmall.{u + 1} C) :=
  nerveMap φ ≫ nerveToAsSmall C

/-- The chain of objects of a simplex of the nerve with a map from its last value to `p`. -/
abbrev objects {k : SimplexCategory} (a : OverSimplex (chain φ) (AsSmall.up.obj p) k) :
    ComposableArrows J k.len :=
  a.simplex

/-- The map from the last value to `p`. -/
abbrev point {k : SimplexCategory} (a : OverSimplex (chain φ) (AsSmall.up.obj p) k) :
    φ.obj ((objects φ a).obj (Fin.last k.len)) ⟶ p :=
  (AsSmall.down : AsSmall.{u + 1} C ⥤ C).map a.hom

/-- The map from an earlier object of the last face to `p`. -/
theorem point_restrict {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : OverSimplex (chain φ) (AsSmall.up.obj p) k) : point φ (a.restrict ψ) =
      φ.map ((objects φ a).map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))) ≫
        point φ a :=
  congrArg (fun f => (AsSmall.down : AsSmall.{u + 1} C ⥤ C).map (f ≫ a.hom)) (Category.id_comp _)

/-- Maps to the last object of a chain are compatible. -/
theorem map_le_last {n : ℕ} (c : ComposableArrows J n) (x : φ.obj (c.obj (Fin.last n)) ⟶ p)
    {i j : Fin (n + 1)} (g : i ⟶ j) :
    φ.map (c.map g) ≫ φ.map (c.map (homOfLE (Fin.le_last j))) ≫ x =
      φ.map (c.map (homOfLE (Fin.le_last i))) ≫ x := by
  rw [← Category.assoc, ← φ.map_comp, ← c.map_comp]
  rfl

variable (p) in
/-- A chain with a map from its last value to `p`, as a chain of maps to `p`. -/
def toPointed : overObj (chain φ) (AsSmall.up.obj p) ⟶
    (nerve (CostructuredArrow φ p) : SSet.{u + 1}) where
  app k := ↾fun a => (objects φ a).toCostructuredArrow φ p _ (map_le_last φ _ (point φ a))
  naturality k l ψ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have key {k : SimplexCategory} (c : ComposableArrows J k.len) {f f' : ∀ i, φ.obj (c.obj i) ⟶ p}
        (h : ∀ i, f i = f' i) (w w') :
        c.toCostructuredArrow φ p f w = c.toCostructuredArrow φ p f' w' := by
      obtain rfl : f = f' := funext h
      rfl
    refine key (objects φ (a.restrict ψ.unop)) (fun i => ?_) _ fun g =>
      map_le_last φ (objects φ a) (point φ a) (ψ.unop.toOrderHom.monotone.functor.map g)
    exact (congrArg (φ.map ((objects φ (a.restrict ψ.unop)).map (homOfLE (Fin.le_last i))) ≫ ·)
      (point_restrict φ ψ.unop a)).trans (map_le_last φ (objects φ a) (point φ a)
        (ψ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.le_last i))))

variable (p) in
/-- A chain of maps to `p`, as a chain with a map from its last value to `p`. -/
def ofPointed : (nerve (CostructuredArrow φ p) : SSet.{u + 1}) ⟶
    overObj (chain φ) (AsSmall.up.obj p) where
  app k := ↾fun c => ⟨(nerveMap (CostructuredArrow.proj φ p)).app k c, AsSmall.up.map
    ((show ComposableArrows (CostructuredArrow φ p) k.unop.len from c).obj (Fin.last _)).hom⟩
  naturality k l ψ := by
    refine ConcreteCategory.hom_ext _ _ fun c => OverSimplex.ext (by rfl) ?_
    let c' : ComposableArrows (CostructuredArrow φ p) k.unop.len := c
    refine (congrArg (AsSmall.up : C ⥤ AsSmall.{u + 1} C).map (CostructuredArrow.w (c'.map
      (homOfLE (Fin.le_last (ψ.unop.toOrderHom (Fin.last _)))))).symm).trans ?_
    exact ((Category.id_comp _).trans (congrArg (fun f =>
      f ≫ (AsSmall.up : C ⥤ AsSmall.{u + 1} C).map (c'.obj (Fin.last _)).hom)
        (Category.id_comp _))).symm

variable (p) in
/-- Every chain with a map to `p` comes from a chain of maps to `p`. -/
theorem toPointed_ofPointed : toPointed p φ ≫ ofPointed p φ = 𝟙 _ := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => OverSimplex.ext (by rfl) ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine congrArg (AsSmall.up : C ⥤ AsSmall.{u + 1} C).map
    ((congrArg (· ≫ point φ a) ?_).trans (Category.id_comp _))
  exact (congrArg φ.map ((objects φ a).map_id _)).trans (φ.map_id _)

variable [Quasicategory D]

/-- Functors that invert all maps extend from a full subcategory into which the category deforms. -/
theorem extends_nerve {E : Type (u + 1)} [Category.{u} E] (Q : ObjectProperty E) {ρ : E ⥤ E}
    (η : 𝟭 E ⟶ ρ) (hρ : ∀ e, Q (ρ.obj e)) :
    MarkedPair.Extends (toPoint D) (toPoint (nerve E : SSet.{u + 1}))
      (InfinityCat.fullSubcomplex (nerve E) (nerveVertices Q)) ⊤ := by
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  have hD := Straightening.isCoCartesianFibration_toPoint D
  let A := InfinityCat.fullSubcomplex (nerve E : SSet.{u + 1}) (nerveVertices Q)
  let s : (nerve E : SSet.{u + 1}) ⟶ A := Subcomplex.lift (nerveMap ρ)
    (range_le_fullSubcomplex _ fun e => hρ (nerveEquiv e))
  let H := nerveHomotopy η
  have hA : Subcomplex.range (A.ι ▷ Δ[1] ≫ H) ≤ A := by
    refine range_le_fullSubcomplex _ ?_
    rintro ⟨e, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact (congrArg (· ∈ nerveVertices Q) (app_vertex_zero (ι₀_nerveHomotopy η) e.1)).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 e.2)
    · exact (congrArg (· ∈ nerveVertices Q)
        (app_vertex_one (ι₁_nerveHomotopy η) e.1)).mpr (hρ (nerveEquiv e.1))
  have h := (MarkedPair.descends_iff_extends (v := toPoint (nerve E)) hD).1
    (MarkedPair.descends_of_homotopyInverse hD.1 A.ι s (stdSimplex.isTerminalObj₀.hom_ext _ _) H
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (ι₀_nerveHomotopy η) (ι₁_nerveHomotopy η)
    (Subcomplex.lift _ hA) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((cancel_mono A.ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, ι₀_nerveHomotopy]
      rfl))
    ((cancel_mono A.ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, ι₁_nerveHomotopy]
      rfl)))
  rwa [show Subcomplex.range A.ι = A from Subfunctor.range_ι A] at h

/-- The sections of the families indexed by the maps to `p` extend from a full subcategory into
which the category of the maps from values of `φ` to `p` deforms. -/
theorem extends_of_deformation (Q : ObjectProperty J)
    {ρ : CostructuredArrow φ p ⥤ CostructuredArrow φ p} (η : 𝟭 (CostructuredArrow φ p) ⟶ ρ)
    (hρ : ∀ x, Q (ρ.obj x).left) : MarkedPair.Extends (proj D p) (nerveMap φ)
      (InfinityCat.fullSubcomplex (nerve J) (nerveVertices Q)) ⊤ :=
  extends_of_pointed (MarkedPair.Extends.of_retract (toPointed p φ) (ofPointed p φ)
    (toPointed_ofPointed p φ) (extends_nerve (Q.inverseImage (CostructuredArrow.proj φ p)) η hρ))

end ComplementaryLemmas.PointFamilies.pointFamily
