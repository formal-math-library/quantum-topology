import Canon.HigherCat.ClosedCellsGamma
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedCellsConst
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopToRelNatural

/-!
# Tests of the looping at the unit as a functor out of Segal's category

* At `⟨1⟩` the functor and its maps are the closed cells and their maps; without looped
  directions it is the functor itself.
* Pointed maps and maps of functors act on the cells under the closed cells as they act on cells.
* The loopings at the images of an object of the unit part map to it naturally in `Γ` and in the
  functor. For a symmetric monoidal functor this is a levelwise weak equivalence, the looping is
  again symmetric monoidal, and the looping of the delooping is the functor itself.
* In the bar constructions the looping has one object for each element of the monoid although
  there is one cell of each lower dimension, and doubling acts on it by doubling.
* The looping of a commutative monoid with only identity morphisms has one object.
-/

namespace HigherCat

namespace ClosedCellsGammaSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

variable {n i : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)}

/-- At `⟨1⟩` the looping is the space of closed cells. -/
theorem obj_one (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)) :
    (closedCellsGamma i A).obj (1 : ℕ) = closedCells i A :=
  rfl

/-- At `⟨1⟩` the induced map is that of closed cells. -/
theorem map_one (α : A ⟶ A') :
    (closedCellsGammaMap i α).app (1 : ℕ) = closedCellsMap i α :=
  rfl

/-- Without looped directions the looping is the functor itself. -/
theorem zero (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 0)) {m m' : SegalGamma}
    (f : m ⟶ m') :
    (closedCellsGamma 0 B).obj m = B.obj m ∧ HEq ((closedCellsGamma 0 B).map f) (B.map f) :=
  ⟨rfl, HEq.rfl⟩

/-- The cell under the image of a closed cell under a pointed map is the image of the cell under
it. -/
theorem map_toCell {m m' : SegalGamma} (f : m ⟶ m') (K : Fin n → SimplexCategory) :
    ((closedCellsGamma i A).map f).app (op K) ≫
        relLooping.toCell i (A.map (SegalGamma.unitHom m')) K =
      relLooping.toCell i (A.map (SegalGamma.unitHom m)) K ≫
        (A.map f).app (op (loopIndex i K)) :=
  relLoopingMap_app_toCell i (𝟙 _) (A.map f)
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _)) K

/-- The cell under the image of a closed cell under a map of functors is the image of the cell
under it. -/
theorem mapMap_toCell (α : A ⟶ A') (m : SegalGamma) (K : Fin n → SimplexCategory) :
    ((closedCellsGammaMap i α).app m).app (op K) ≫
        relLooping.toCell i (A'.map (SegalGamma.unitHom m)) K =
      relLooping.toCell i (A.map (SegalGamma.unitHom m)) K ≫
        (α.app m).app (op (loopIndex i K)) :=
  relLoopingMap_app_toCell i _ _ (α.naturality _) K

/-- The loopings at the images of one object of the unit part map to the looping at the unit,
naturally in `Γ`. -/
theorem loopToRel_natural (e : (A.obj (0 : ℕ)).Obj) {m m' : SegalGamma} (f : m ⟶ m') :
    loopToRel i (A.map (SegalGamma.unitHom m)) e ≫ (closedCellsGamma i A).map f =
      (loopGamma i A e).map f ≫ loopToRel i (A.map (SegalGamma.unitHom m')) e :=
  loopToRel_comp_relLoopingMap i _ _ (𝟙 _) (A.map f)
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _))
    rfl (objMap_map_gammaBase A e f)

/-- The comparison with the loopings is natural in the functor. -/
theorem loopToRel_naturalMap (α : A ⟶ A') (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    loopToRel i (A.map (SegalGamma.unitHom m)) e ≫ (closedCellsGammaMap i α).app m =
      (loopGammaMap i α rfl).app m ≫
        loopToRel i (A'.map (SegalGamma.unitHom m)) (objMap (α.app (0 : ℕ)) e) :=
  loopToRel_comp_relLoopingMap i _ _ (α.app (0 : ℕ)) (α.app m)
    (α.naturality _) rfl
    (objMap_app_gammaBase_of_eq α rfl m)

/-- The looping of the source. For a symmetric monoidal `A` and any object `e` of `A⟨0⟩` there is a
map of functors out of `Γ` from the loopings of the values `A⟨m⟩` at the image of `e` to the looping
at the unit that is a weak equivalence in every level of every value. So the loopings at two objects
`e` are equivalent. -/
theorem exists_loopGamma_hom (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj) :
    ∃ φ : loopGamma i A e ⟶ closedCellsGamma i A,
      ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((φ.app m).app K) := by
  refine ⟨{ app := fun m => loopToRel i (A.map (SegalGamma.unitHom m)) e
            naturality := fun m m' f => (loopToRel_natural e f).symm }, fun m K => ?_⟩
  cases i with
  | zero => exact isWeakEquivalence_id _
  | succ i =>
    have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M =>
      (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop
    exact isWeakEquivalence_loopToRel_app _ _ e (kA _) (kA _)
      (fun M => hA.isWeakEquivalence_toUnit_obj_zero M) K

/-- The value at `⟨0⟩` of a symmetric monoidal functor has an object. -/
private theorem nonempty_obj_zero {N : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} N}
    (hB : IsSymmetricMonoidal B) : Nonempty (B.obj (0 : ℕ)).Obj := by
  obtain ⟨e, -⟩ := (hB.isWeakEquivalence_toUnit_obj_zero
    (op (zeroIndex _))).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective e
  exact ⟨e⟩

/-- The looping of a symmetric monoidal fold Segal space at its unit is a symmetric monoidal fold
Segal space. -/
theorem isSymmetricMonoidal_closedCellsGamma (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (closedCellsGamma i A) := by
  cases i with
  | zero => exact hA
  | succ i =>
    have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M =>
      (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop
    obtain ⟨e⟩ := nonempty_obj_zero hA
    obtain ⟨F, hF⟩ := exists_loopGamma_hom hA e
    exact (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise F
      (fun m => kanComplex_iteratedLooping_obj (i + 1) (kA m) _)
      (fun m => kanComplex_relLooping_obj (i + 1) _ (kA _) (kA m)) hF).1 (hA.loopGamma e)

/-- The looping of the delooping of a symmetric monoidal `B` with Kan levels is `B`: the two are
joined by maps of functors out of `Γ` that are weak equivalences in every level of every value. -/
theorem exists_delooping_span {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : IsSymmetricMonoidal B) (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K)) :
    ∃ (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (φ : L ⟶ closedCellsGamma 1 (delooping B))
      (ψ : L ⟶ B), (∀ m K, IsWeakEquivalence ((φ.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((ψ.app m).app K) := by
  obtain ⟨e⟩ := nonempty_obj_zero (hB.delooping kB)
  obtain ⟨φ, hφ⟩ := exists_loopGamma_hom (i := 1) (hB.delooping kB) e
  exact ⟨_, φ, loopDeloopingHom B e, hφ, hB.isWeakEquivalence_loopDeloopingHom_app_app kB e⟩

/-- The looping at the unit of a commutative monoid, as a symmetric monoidal category whose only
morphisms are identities, has one object: the other elements of the monoid are not loops at the
unit. -/
theorem subsingleton_obj_gammaConst (M : Type u) [AddCommMonoid M] :
    Subsingleton ((closedCellsGamma 1 (n := 0)
      ((gammaConst (0 + 1)).obj (AddCommMonCat.of M))).obj (1 : ℕ)).Obj :=
  ⟨fun p q => relLooping.toCell_app_injective 1 (n := 0)
    (((gammaConst (0 + 1)).obj (AddCommMonCat.of M)).map (SegalGamma.unitHom (1 : ℕ)))
    (fun _ => hasConstantPaths_discrete _) (fun _ => inferInstanceAs (Subsingleton (Fin 0 → M)))
    (fun _ => hasConstantPaths_discrete _) (zeroIndex 0)
    ((gammaConst.toCell_app_eq_zero p).trans (gammaConst.toCell_app_eq_zero q).symm)⟩

/-- The `k`-fold looping of the `k`-fold bar construction of a commutative monoid `M` has `M` as
its set of path components, and as its set of objects. -/
theorem exists_scalar (k : ℕ) (M : Type) [AddCommMonoid M] :
    ∃ v : ((closedCellsGamma k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj (1 : ℕ)).Obj → M,
      Function.Bijective v ∧ ∀ c c', SSet.π₀.mk c = SSet.π₀.mk c' ↔ v c = v c' :=
  ⟨_, barGamma.closedScalar_bijective k M, barGamma.π₀_mk_closedCells_eq_iff k M⟩

/-- The looping of the bar construction of the natural numbers has different objects in
different path components. -/
theorem exists_π₀_ne (k : ℕ) :
    ∃ c c' : ((closedCellsGamma k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).obj (1 : ℕ)).Obj,
      SSet.π₀.mk c ≠ SSet.π₀.mk c' := by
  obtain ⟨c, hc⟩ := (barGamma.closedScalar_bijective k ℕ).2 0
  obtain ⟨c', hc'⟩ := (barGamma.closedScalar_bijective k ℕ).2 1
  refine ⟨c, c', fun h => ?_⟩
  have h' := (barGamma.π₀_mk_closedCells_eq_iff k ℕ c c').1 h
  rw [hc, hc'] at h'
  exact Nat.zero_ne_one h'

/-- Doubling of the natural numbers sends the closed cell of `1` to that of `2`. -/
theorem exists_double (k : ℕ) :
    ∃ c : ((closedCellsGamma k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).obj (1 : ℕ)).Obj,
      barGamma.closedScalar k ℕ c = 1 ∧
      barGamma.closedScalar k ℕ (objMap ((closedCellsGammaMap k ((barGamma (0 + k)).map
        (AddCommMonCat.ofHom (AddMonoidHom.id ℕ + AddMonoidHom.id ℕ)))).app (1 : ℕ)) c) = 2 := by
  obtain ⟨c, hc⟩ := (barGamma.closedScalar_bijective k ℕ).2 1
  exact ⟨c, hc, (barGamma.closedScalar_closedCellsMap k
    (AddMonoidHom.id ℕ + AddMonoidHom.id ℕ) c).trans
      (congrArg (AddMonoidHom.id ℕ + AddMonoidHom.id ℕ : ℕ →+ ℕ) hc)⟩

end ClosedCellsGammaSanity

end HigherCat
