import Canon.ClassicalLanglands.GrassmannianOrbit.Sanity
import Canon.LanglandsStatement.CompactSupportDeRham.Sanity
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.LanglandsSatake.GLTwoLevelOne
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso
import Canon.Lemmas.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.LanglandsSatake.Weight.ClosedPieceSequence
import Canon.Lemmas.LanglandsSatake.Weight.TopWeight
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.CohomologyNotions.WeightFiltration
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelWeight
import Canon.Lemmas.SatakeTheory.CompactDeRham.SixOperations
import Canon.Lemmas.LanglandsStatement.TrivialGroupPoint

/-!
# Tests of semi-infinite cells and weight functors

For a connected reductive group the cells are the semi-infinite orbits: a loop of level `N` gives a
point of the cell of `l` exactly when its class is in `S_l`, in every realisation. This determines
the cell, the cells of all levels together give the whole orbit, and the cell of a level is the
preimage of that of the next. The cells decompose the closures, and the cell of `l` meets that of a
dominant `m` for the arc group only if `l ≤ m`. The weight functors of all levels are the values of
one functor on the Satake category, and where the cell is smooth they are the cohomology of
`p_! i^*` for its inclusion `i` and its map `p` to the point.

Cohomology of a Satake module on a cell is in degree `⟨2ρ, l⟩` alone and maps bijectively to that
of the closure, which gives the filtration of de Rham cohomology and its splitting: the classes that
vanish on the boundary `S_{<l}`, modulo those that vanish on the closure of `S_l`, are `F_l`.
`F_m(IC_m)` is a line, `F_l(IC_m)` is zero unless `l ≤ m`, and its dimension counts irreducible
components where `S_l` meets no smaller orbit. For any group the classes of the closure that vanish
on the boundary are those extended from `S_l`, and where the cell is closed the map to the closure
is the identity and restriction of `H^{⟨2ρ, l⟩}` factors through `F_l`.

For `GL₂` at level one the closure of `S_(1,0)` is a projective line, made of its cell and of the
cell of `(0, 1)`, which is a point, so that `F_(0,1)` is the fibre at this point in degree `-1`. On
the module of that line `F_(1,0)` is a line in degree `1`, `F_(0,1)` is non-zero and `F_0` vanishes.
The point of the identity is in the closure of `S_(1,-1)` but not in its cell. For the trivial group
the cell is the whole point and `F_0` is non-zero.
-/

noncomputable section

namespace LanglandsStatement.Satake.WeightFunctorTests

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MatrixRealisation

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

section General

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A loop of level `N` in the orbit gives a point of the closure. -/
theorem mem_closure_of_mem {N : ℕ} {l : X →+ ℤ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (h : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l) :
    ρ.loopClosedPoint N g ∈ ρ.semiInfiniteClosure P N l :=
  letI := zariskiTopologyPoints (F := loopQuotient k H)
  subset_closure ⟨g, ⟨hg, subset_closure h⟩, rfl⟩

/-- Such a point is in the cell unless it is in the boundary. -/
theorem mem_cell_of_mem {N : ℕ} {l : X →+ ℤ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (h : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l)
    (hb : ρ.loopClosedPoint N g ∉ ρ.semiInfiniteBoundary P N l) :
    ρ.loopClosedPoint N g ∈ ρ.semiInfiniteCell P N l :=
  ⟨mem_closure_of_mem ρ P hg h, hb⟩

/-- A point of the boundary is not in the cell. -/
theorem notMem_cell {N : ℕ} {l : X →+ ℤ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hc : loopQuotientPoint k H (CommAlgCat.of k k) g ∈
      @closure _ (zariskiTopologyPoints (F := loopQuotient k H)) (P.semiInfiniteOrbit l))
    (hn : loopQuotientPoint k H (CommAlgCat.of k k) g ∉ P.semiInfiniteOrbit l) :
    ρ.loopClosedPoint N g ∉ ρ.semiInfiniteCell P N l :=
  fun h => h.2 (subset_closure ⟨g, ⟨hg, hc, hn⟩, rfl⟩)

/-- The cell and the boundary decompose the closure. -/
theorem cell_union_boundary (N : ℕ) (l : X →+ ℤ) :
    ρ.semiInfiniteCell P N l ∪ ρ.semiInfiniteBoundary P N l = ρ.semiInfiniteClosure P N l :=
  Set.sdiff_union_of_subset <| closure_mono <| Set.image_mono fun _ hg => ⟨hg.1, hg.2.1⟩

/-- An orbit whose closure has no loop of level `N` has no cell there. -/
theorem cell_eq_empty {N : ℕ} {l : X →+ ℤ}
    (h : ∀ g : LoopGroup k H k, ρ.IsBounded N g →
      loopQuotientPoint k H (CommAlgCat.of k k) g ∉
        @closure _ (zariskiTopologyPoints (F := loopQuotient k H)) (P.semiInfiniteOrbit l)) :
    ρ.semiInfiniteCell P N l = ∅ := by
  have h0 : ρ.semiInfiniteClosure P N l = ∅ := by
    rw [semiInfiniteClosure, closure_empty_iff]
    exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun g hg => h g hg.1 hg.2)
  rw [semiInfiniteCell, h0, Set.empty_sdiff]

/-- At a level without a cell the weight functor vanishes. -/
theorem weightFunctor_subsingleton [CharZero k] {N : ℕ} {l : X →+ ℤ}
    (h : ρ.semiInfiniteCell P N l = ∅)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    Subsingleton ((ρ.weightFunctor P N l).obj M) :=
  LanglandsStatement.compactDeRham_subsingleton_empty _ h _ M

omit [IsAlgClosed k] in
/-- Compactly supported cohomology depends on the subset alone. -/
theorem compactDeRham_congr [CharZero k] {N : ℕ} {Z Z' : Set (ρ.latticeAmbient N k).left}
    (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z') (h : Z = Z') (j : ℤ) :
    compactDeRham (ρ.latticeAmbient N k) hZ j = compactDeRham (ρ.latticeAmbient N k) hZ' j := by
  subst h
  rfl

/-- Where the cell is the whole closure, extension by zero to the closure is the identity. -/
theorem weightFunctorToClosure_eq_eqToHom [CharZero k] {N : ℕ} {l : X →+ ℤ}
    (h : ρ.semiInfiniteCell P N l = ρ.semiInfiniteClosure P N l) :
    ρ.weightFunctorToClosure P N l = eqToHom (compactDeRham_congr ρ _ _ h (l P.twoRho)) := by
  have key : ∀ {Z Z' : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
      (hd : IsClosed (Z' \ Z)) (e : Z = Z'),
        compactDeRhamMap (ρ.latticeAmbient N k) hZ hZ' hd (l P.twoRho) =
          eqToHom (compactDeRham_congr ρ hZ hZ'.isLocallyClosed e _) := by
    rintro Z _ hZ hZ' hd rfl
    exact compactDeRhamMap_self _ hZ hZ' hd _
  exact key _ _ (ρ.isClosed_semiInfiniteClosure_diff_cell P N l) h

/-- **The exact sequence of `S_l`, its closure and its boundary `S_{<l}`**: extension by zero to
the closure followed by restriction to the boundary is zero, and every class of the closure that
vanishes on the boundary comes from `F_l`. -/
theorem exact_toClosure_toBoundary [CharZero k] {N : ℕ} {l : X →+ ℤ}
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    Function.Exact ((ρ.weightFunctorToClosure P N l).app M).hom
      ((moduleProductMap fun n => SupportDual.equivariantMap (k := k)
        (structureModuleOfDim (ρ.latticeAmbient N k) n)
        (extendByZeroTrans (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
          (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed
          (ρ.isClosed_semiInfiniteClosure_diff_cell P N l).isLocallyClosed
          (LanglandsSatake.coborder_subset_of_isClosed _ (ρ.isClosed_semiInfiniteClosure P N l)
            (ρ.isClosed_semiInfiniteClosure_diff_cell P N l))
          (closure_mono Set.sdiff_subset)) n (l P.twoRho)).app M).hom := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  exact LanglandsSatake.exact_compactDeRhamMap_restriction (ρ.latticeAmbient N k) _
    (ρ.isClosed_semiInfiniteClosure P N l) _ _ (ClassicalLanglands.holonomicComplexes _)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim _)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim _) Set.sdiff_subset M

/-- Where the cell is the whole closure, restriction of de Rham cohomology in degree `⟨2ρ, l⟩`
factors through the weight functor: this is the degree in which it is taken. -/
theorem exists_deRhamRestriction_factor [CharZero k] {N : ℕ} {l : X →+ ℤ}
    (h : ρ.semiInfiniteCell P N l = ρ.semiInfiniteClosure P N l) :
    ∃ ψ : pointPushforward (ρ.latticeAmbient N k) (l P.twoRho) ⟶ ρ.weightFunctor P N l,
      ψ ≫ ρ.weightFunctorToClosure P N l = deRhamRestriction (ρ.latticeAmbient N k)
        (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho) := by
  have key : ∀ {Z Z' : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
      (hd : IsClosed (Z' \ Z)), Z = Z' →
        IsIso (compactDeRhamMap (ρ.latticeAmbient N k) hZ hZ' hd (l P.twoRho)) := by
    rintro Z _ hZ hZ' hd rfl
    rw [compactDeRhamMap_self _ hZ hZ' hd]
    infer_instance
  have : IsIso (ρ.weightFunctorToClosure P N l) :=
    key _ _ (ρ.isClosed_semiInfiniteClosure_diff_cell P N l) h
  exact ⟨deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l) _ ≫
    inv (ρ.weightFunctorToClosure P N l),
      by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end General

section Point

open Opposite TopologicalSpace ClassicalLanglands

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- On a non-empty variety of dimension zero the map from the whole space to itself is not zero
in degree zero. -/
theorem compactDeRhamMap_univ_ne_zero (Y : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 0 Y.hom] [Smooth Y.hom] [IsProper Y.hom] [Nonempty Y.left]
    {Z Z' : Set Y.left} (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (h : IsClosed (Z' \ Z))
    (e : Z = Set.univ) (e' : Z' = Set.univ) {j : ℤ} (hj : j = 0) :
    compactDeRhamMap Y hZ hZ' h j ≠ 0 := by
  subst e e' hj
  rw [compactDeRhamMap_self Y hZ hZ' h 0]
  intro h0
  have := isIso_sectionsSupportedInι (structureModule Y) (dimensionLocus_eq_top Y 0)
  let ι := sectionsSupportedInι (structureModule Y) (dimensionLocus Y 0)
  have hY : 𝟙 (structureModule Y) ≠ 0 := by
    intro h2
    have h3 := ConcreteCategory.congr_hom
      (congrArg (fun f : structureModule Y ⟶ structureModule Y => f.val.app (op ⊤)) h2)
      (1 : Γ(Y.left, ⊤))
    have : Nonempty ((⊤ : Y.left.Opens) : Set Y.left) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    exact one_ne_zero (α := Γ(Y.left, ⊤)) h3
  have hO : 𝟙 (structureModuleOfDim Y 0) ≠ 0 := fun h1 => hY (calc
      𝟙 (structureModule Y) = inv ι ≫ 𝟙 _ ≫ ι :=
        (((inv ι) ≫= Category.id_comp ι).trans (IsIso.inv_hom_id ι)).symm
      _ = 0 := by rw [h1, Limits.zero_comp, Limits.comp_zero])
  obtain ⟨a, ha⟩ := supportDual_univ_ofExt_ne_zero.{u, u, u} (k := k)
    (R := differentialOperatorSheaf Y) hO
  let c : ∀ n : ℕ, IntExt (structureModuleOfDim Y n) (structureModuleOfDim Y 0) ((n : ℤ) + 0) :=
    Pi.single 0 a
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (structureModuleOfDim Y 0))
    ((deRhamRestriction Y (isClosed_univ (X := Y.left)) 0).app (structureModuleOfDim Y 0) c)
  refine ha ((congrArg (SupportDual.ofExt (k := k) (structureModuleOfDim Y 0)
    (structureModuleOfDim Y 0) isClosed_univ 0 0)
      (Pi.single_eq_same (M := fun n : ℕ => IntExt (structureModuleOfDim Y n)
        (structureModuleOfDim Y 0) ((n : ℤ) + 0)) 0 a).symm).trans ?_)
  exact congrArg Subtype.val (congrFun hc 0)

end Point

section Trivial

open TrivialGroup

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The cell of the trivial group is the whole point. -/
theorem trivial_cell (N : ℕ) :
    (emptyRealisation k).semiInfiniteCell (TrivialGroup.borelTorus k) N 0 = Set.univ := by
  have := subsingleton_emptyAmbient k N
  have h1 : ∀ g : LoopGroup k k k, loopQuotientPoint k k (CommAlgCat.of k k) g ∈
      (TrivialGroup.borelTorus k).semiInfiniteOrbit 0 :=
    fun g => ⟨g, fun a ha => by rw [(Submodule.mem_bot k).1 ha, map_zero],
      congrArg _ (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((emptyRealisation k).loopClosedPoint N 1)]
  refine mem_cell_of_mem _ _ (fun j => j.elim0) (h1 1) ?_
  rw [semiInfiniteBoundary, Set.eq_empty_of_forall_notMem (s := (emptyRealisation k).levelPoints N
    _) (by rintro _ ⟨g, hg, -⟩; exact hg.2.2 (h1 g)), closure_empty]
  exact Set.notMem_empty _

variable [CharZero k]

/-- For the trivial group `F_0` is non-zero, and so is its map to the closure. -/
theorem trivial_weightFunctorToClosure_ne_zero (N : ℕ) :
    (emptyRealisation k).weightFunctorToClosure (TrivialGroup.borelTorus k) N 0 ≠ 0 := by
  have ht : IsTerminal ((emptyRealisation k).latticeAmbient N k) :=
    IsTerminal.ofUniqueHom (fun Y => Pi.lift fun j => j.elim0)
      fun Y m => Pi.hom_ext _ _ fun j => j.elim0
  let e := ht.uniqueUpToIso (Over.mkIdTerminal (X := Spec (CommRingCat.of k)))
  have : IsIso ((emptyRealisation k).latticeAmbient N k).hom := by
    rw [← Over.w e.hom]
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    exact inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))
  have : Nonempty ((emptyRealisation k).latticeAmbient N k).left :=
    ⟨(emptyRealisation k).loopClosedPoint N 1⟩
  have hc : (emptyRealisation k).semiInfiniteClosure (TrivialGroup.borelTorus k) N 0 = Set.univ :=
    Set.eq_univ_of_univ_subset ((trivial_cell k N).symm.subset.trans Set.sdiff_subset)
  exact compactDeRhamMap_univ_ne_zero _ _ _ _ (trivial_cell k N) hc (by simp)

/-- So the weight functor `F_0` of the trivial group is no zero object. -/
theorem trivial_weightFunctor_not_isZero (N : ℕ) :
    ¬ IsZero ((emptyRealisation k).weightFunctor (TrivialGroup.borelTorus k) N 0) :=
  fun h => trivial_weightFunctorToClosure_ne_zero k N (h.eq_of_src _ _)

end Trivial

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

/-- For a connected reductive group the closed points of the cell are those of the loops of level
`N` in the orbit. -/
theorem cell_inter_closedPoints (hG : HopfAlgebra.IsReductive k H) (l : X →+ ℤ) :
    ρ.semiInfiniteCell P N l ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.loopClosedPoint N '' {g | ρ.IsBounded N g ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l} :=
  ρ.semiInfiniteCell_inter_closedPoints hG P l

variable {N} in
/-- A loop of level `N` gives a point of the cell exactly when its class is in the orbit. -/
theorem loopClosedPoint_mem_cell_iff (hG : HopfAlgebra.IsReductive k H) {l : X →+ ℤ}
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ρ.loopClosedPoint N g ∈ ρ.semiInfiniteCell P N l ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l := by
  rw [← ρ.loopClosedPoint_mem_levelPoints hG P hg, ← ρ.semiInfiniteCell_inter_closedPoints hG P l]
  exact ⟨fun h => ⟨h, ρ.isClosed_loopClosedPoint g⟩, fun h => h.1⟩

/-- **The realisation does not matter**: in two of them a loop gives a point of the cell of `l` at
the same time. -/
theorem loopClosedPoint_mem_cell_iff_of_realisation (hG : HopfAlgebra.IsReductive k H)
    (ρ' : MatrixRealisation k H) {N N' : ℕ} {l : X →+ ℤ} {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) (hg' : ρ'.IsBounded N' g) :
    ρ.loopClosedPoint N g ∈ ρ.semiInfiniteCell P N l ↔
      ρ'.loopClosedPoint N' g ∈ ρ'.semiInfiniteCell P N' l :=
  (loopClosedPoint_mem_cell_iff ρ P hG hg).trans (loopClosedPoint_mem_cell_iff ρ' P hG hg').symm

/-- **The cell is determined by the orbit**: it is the only locally closed subset whose closed
points are those of the loops of level `N` in the orbit. -/
theorem eq_cell_of_inter_closedPoints (hG : HopfAlgebra.IsReductive k H) {l : X →+ ℤ}
    {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsLocallyClosed Z)
    (h : Z ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N (P.semiInfiniteOrbit l)) : Z = ρ.semiInfiniteCell P N l := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have h' := h.trans (ρ.semiInfiniteCell_inter_closedPoints hG P l).symm
  have hS := ρ.isLocallyClosed_semiInfiniteCell P N l
  exact (hZ.subset_of_closedPoints hS fun x hx => (h'.subset hx).1).antisymm
    (hS.subset_of_closedPoints hZ fun x hx => (h'.superset hx).1)

/-- **The whole orbit** `S_l` in the affine Grassmannian is the union over the levels of the
classes of the loops with their point in the cell. -/
theorem semiInfiniteOrbit_eq_iUnion (hG : HopfAlgebra.IsReductive k H) (l : X →+ ℤ) :
    P.semiInfiniteOrbit l = ⋃ N, loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | ρ.IsBounded N g ∧ ρ.loopClosedPoint N g ∈ ρ.semiInfiniteCell P N l} := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨N, hN⟩ := ρ.exists_isBounded (n * P.loopPoint l)
    exact ⟨N, _, ⟨hN, (loopClosedPoint_mem_cell_iff ρ P hG hN).2 ⟨n, hn, rfl⟩⟩, rfl⟩
  · rintro ⟨N, g, ⟨hN, hg⟩, rfl⟩
    exact (loopClosedPoint_mem_cell_iff ρ P hG hN).1 hg

/-- **The levels fit together**: the cell and the closure of level `N` are the preimages of those
of level `N + 1`. -/
theorem cell_eq_preimage (hG : HopfAlgebra.IsReductive k H) (l : X →+ ℤ) :
    ρ.semiInfiniteCell P N l =
        (ρ.ambientInclusion N k).left ⁻¹' ρ.semiInfiniteCell P (N + 1) l ∧
      ρ.semiInfiniteClosure P N l =
        (ρ.ambientInclusion N k).left ⁻¹' ρ.semiInfiniteClosure P (N + 1) l :=
  ⟨Set.ext fun _ => SatakeTheory.LevelTransfer.mem_semiInfiniteCell_iff ρ hG P,
    Set.ext fun _ => SatakeTheory.LevelTransfer.mem_semiInfiniteClosure_iff ρ hG P⟩

/-- The orbit has points of level `N` exactly when `t^l` has this level. -/
theorem cell_nonempty_iff (hG : HopfAlgebra.IsReductive k H) {l : X →+ ℤ} :
    (ρ.semiInfiniteCell P N l).Nonempty ↔ ρ.IsBounded N (P.loopPoint l) := by
  refine ⟨fun h => ?_, fun h => ⟨_, (loopClosedPoint_mem_cell_iff ρ P hG h).2
    (HopfAlgebra.GrassmannianOrbitSanity.point_mem_semiInfiniteOrbit P l)⟩⟩
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, hx⟩ := nonempty_inter_closedPoints h (ρ.isLocallyClosed_semiInfiniteCell P N l)
  obtain ⟨g, ⟨hg, hgl⟩, -⟩ := (ρ.semiInfiniteCell_inter_closedPoints hG P l).subset hx
  exact ρ.isBounded_loopPoint_of_mem_semiInfiniteOrbit hG P hg hgl

/-- The cells are disjoint and the closure of a cell's orbit is made of the cells below it. -/
theorem cells_disjoint_and_closure_eq (hG : HopfAlgebra.IsReductive k H) (l : X →+ ℤ) :
    Pairwise (Function.onFun Disjoint (ρ.semiInfiniteCell P N)) ∧
      ρ.semiInfiniteClosure P N l =
        ⋃ m ∈ {m | P.DominanceLE m l}, ρ.semiInfiniteCell P N m :=
  ⟨ρ.disjoint_semiInfiniteCell hG P, ρ.semiInfiniteClosure_eq_iUnion_cells hG P l⟩

/-- **Where orbits meet**: the cell of `l` meets that of a dominant `m` for the arc group only if
`l` is below `m`. -/
theorem dominanceLE_of_inter_nonempty (hG : HopfAlgebra.IsReductive k H) {l m : X →+ ℤ}
    (hm : P.IsDominant m) (h : (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N m).Nonempty) :
    P.DominanceLE l m :=
  P.dominanceLE_of_grassmannianPoint_mem hG hm
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hm h)

/-- **The degree**: the cohomology of a Satake module on the cell of `l` vanishes outside the
degree `⟨2ρ, l⟩`. -/
theorem cell_cohomology_subsingleton (hG : HopfAlgebra.IsReductive k H)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) (l : X →+ ℤ) {j : ℤ} (hj : j ≠ l P.twoRho) :
    Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
      (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A) :=
  (LanglandsSatake.weightClauses hG ρ P N hA).1 l j hj

open DirectSum in
/-- **The filtration of cohomology**: on a Satake module the map to the closure is bijective, and
de Rham cohomology of degree `e` is the sum of the `F_l` of that degree, the component at `l`
being restriction to the closure of `S_l`. -/
theorem toClosure_bijective_and_split (hG : HopfAlgebra.IsReductive k H)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) :
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a :=
  (LanglandsSatake.weightClauses hG ρ P N hA).2

/-- **`dim H_c^{⟨2ρ, m⟩}(S_m, IC_m) = 1`**, and such a module exists once `t^m` has level `N`. -/
theorem finrank_weightFunctor_self (hG : HopfAlgebra.IsReductive k H) {m : X →+ ℤ}
    (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint m)) :
    (∃ A, ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A, ρ.IsIntersectionCohomology P N m A →
        Module.finrank k ((ρ.weightFunctor P N m).obj A) = 1 :=
  ⟨exists_isIntersectionCohomology_isSatakeModule hG P ρ hm hb,
    fun _ hA => (LanglandsSatake.finrank_weightFunctor_self hG P ρ hm hA).2⟩

/-- **The weight spaces count components**: where `S_l` meets no smaller orbit, the dimension of
`F_l(IC_m)` is the number of irreducible components of the part of `S_l` in the closure of the orbit
of `m`. -/
theorem finrank_weightFunctor_eq_card (hG : HopfAlgebra.IsReductive k H) {m l : X →+ ℤ}
    (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) :
    letI := zariskiTopologyPoints (F := loopQuotient k H)
    (∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m →
        P.grassmannianPoint l ∉ closure (P.arcOrbit ν)) →
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  fun h => (LanglandsSatake.finrank_weightFunctor_eq_card_of_avoids_smaller hG P ρ hm hA l h).2.2

/-- **The support**: `F_l(IC_m)` is zero unless `l` is below `m`. -/
theorem weightFunctor_subsingleton_of_not_le (hG : HopfAlgebra.IsReductive k H) {m l : X →+ ℤ}
    (hm : P.IsDominant m) (hl : ¬ P.DominanceLE l m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) :
    Subsingleton ((ρ.weightFunctor P N l).obj A) := by
  let := zariskiTopologyPoints (F := loopQuotient k H)
  have hmem : P.grassmannianPoint l ∉ closure (P.arcOrbit m) := fun h =>
    hl (P.dominanceLE_of_grassmannianPoint_mem hG hm h)
  obtain ⟨-, hfin, hcard⟩ := LanglandsSatake.finrank_weightFunctor_eq_card_of_avoids_smaller hG P ρ
    hm hA l fun ν hν hle _ h => hl (@le_trans _ (P.dominanceOrder hG).toPreorder _ _ _
      (P.dominanceLE_of_grassmannianPoint_mem hG hν h) hle)
  have : IsEmpty ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)) :=
    ⟨fun y => hmem ((P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1.1 ⟨y.1, y.2⟩)⟩
  have : IsEmpty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
    ⟨fun D => IsEmpty.false D.2.1.nonempty.some⟩
  rw [Nat.card_of_isEmpty] at hcard
  exact Module.finrank_zero_iff.1 hcard

end Reductive

section Filtration

open SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)
  (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))

/-- The classes of `H^*(A)` that vanish on a closed subset, in every degree. -/
def vanishingClasses {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z) :
    Submodule k ((totalPointPushforward (ρ.latticeAmbient N k)).obj A) :=
  ⨅ e : ℤ, LinearMap.ker (((deRhamRestriction (ρ.latticeAmbient N k) hZ e).app A).hom ∘ₗ
    cohomologyComponent _ A e)

/-- The step `Fil_{≥l} H^*(A)` of the filtration by semi-infinite orbits: the classes that vanish
on the boundary `S_{<l}`. -/
def filtrationStep (l : X →+ ℤ) :
    Submodule k ((totalPointPushforward (ρ.latticeAmbient N k)).obj A) :=
  vanishingClasses ρ N A (ρ.isClosed_semiInfiniteBoundary P N l)

/-- The classes of this step that vanish on the closure of `S_l`. -/
def vanishingOnClosure (l : X →+ ℤ) : Submodule k (filtrationStep ρ P N A l) :=
  (vanishingClasses ρ N A (ρ.isClosed_semiInfiniteClosure P N l)).comap (Submodule.subtype _)

omit [IsAlgClosed k] in
/-- That is, the kernel of restriction. -/
theorem vanishingClasses_eq_ker {Z : Set (ρ.latticeAmbient N k).left} (hZ : IsClosed Z) :
    vanishingClasses ρ N A hZ = LinearMap.ker (totalRestriction _ A hZ) := by
  ext x
  rw [vanishingClasses, Submodule.mem_iInf, LinearMap.mem_ker, totalRestriction_eq_zero_iff]
  exact Iff.rfl

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The steps decrease along the order of cocharacters. -/
theorem filtrationStep_anti (hG : HopfAlgebra.IsReductive k H) {l m : X →+ ℤ}
    (h : P.DominanceLE l m) : filtrationStep ρ P N A m ≤ filtrationStep ρ P N A l := by
  rcases eq_or_ne l m with rfl | hne
  · exact le_rfl
  · have hs : ρ.semiInfiniteBoundary P N l ⊆ ρ.semiInfiniteBoundary P N m :=
      subset_trans (Set.subset_union_right.trans (cell_union_boundary ρ P N l).subset)
        (ρ.semiInfiniteClosure_subset_boundary hG N h hne)
    rw [filtrationStep, filtrationStep, vanishingClasses_eq_ker, vanishingClasses_eq_ker]
    exact fun x hx => LinearMap.mem_ker.2 (totalRestriction_eq_zero_of_subset
      (ρ.isClosed_semiInfiniteBoundary P N m) (ρ.isClosed_semiInfiniteBoundary P N l) hs
      (LinearMap.mem_ker.1 hx))

variable {A}

/-- **The associated graded is `F_l`**: on a Satake module the classes that vanish on `S_{<l}`,
modulo those that vanish on the closure of `S_l`, are `F_l(A)`, a class being sent to the element of
`F_l(A)` with the same restriction to the closure. -/
theorem exists_gradedEquiv (hG : HopfAlgebra.IsReductive k H) (hA : ρ.IsSatakeModule P N A)
    (l : X →+ ℤ) :
    ∃ e : (filtrationStep ρ P N A l ⧸ vanishingOnClosure ρ P N A l) ≃ₗ[k]
        (ρ.weightFunctor P N l).obj A,
      ∀ a, ((ρ.weightFunctorToClosure P N l).app A).hom (e (Submodule.Quotient.mk a)) =
        ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
          (l P.twoRho)).app A).hom (cohomologyComponent _ A (l P.twoRho) a) := by
  obtain ⟨hbij, -, -, hsurj⟩ :=
    LanglandsSatake.weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l
  have hstep := (vanishingClasses_eq_ker ρ N A (ρ.isClosed_semiInfiniteBoundary P N l)).trans
    (ker_totalRestriction_boundary hG hA l)
  let e := LinearEquiv.ofBijective _ hbij
  let g := e.symm.toLinearMap ∘ₗ closureRestriction ρ P N A l ∘ₗ
    (filtrationStep ρ P N A l).subtype
  have hg : Function.Surjective g := fun v => by
    obtain ⟨w, hw, hwv⟩ := hsurj (Set.mem_univ (e v))
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ ρ.closureWeightsTotal P N l A,
        cohomologyComponent (ρ.latticeAmbient N k) A (l P.twoRho) x = w :=
      ⟨_, Submodule.mem_map_of_mem hw, cohomologyComponent_lof_self _ _ _ _⟩
    exact ⟨⟨x, hstep.ge (Submodule.mem_iSup_of_mem l
      (Submodule.mem_iSup_of_mem (fun _ => rfl) hx))⟩, (LinearEquiv.symm_apply_eq e).2 hwv⟩
  have hk : vanishingOnClosure ρ P N A l = LinearMap.ker g := by
    ext a
    have hb := (mem_biSup_closureWeightsTotal_iff ρ hG hA _).1 (hstep.le a.2)
    have hc := SetLike.ext_iff.1 ((vanishingClasses_eq_ker ρ N A
      (ρ.isClosed_semiInfiniteClosure P N l)).trans (ker_totalRestriction_closure hG hA l)) a.1
    rw [mem_biSup_closureWeightsTotal_iff ρ hG hA] at hc
    refine hc.trans (Iff.trans ?_ (LinearEquiv.map_eq_zero_iff e.symm).symm)
    refine ⟨fun h => h l (not_not.2 ((P.dominanceOrder hG).le_refl l)), fun h m hm => ?_⟩
    by_cases hml : m = l
    · rw [hml]
      exact h
    · exact hb m fun h' => hml (h' (not_not.1 hm))
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg),
    fun a => e.apply_symm_apply _⟩

end Filtration

section SatakeCategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- Functors on the D-modules of the levels which agree along the direct images are the values of
one functor on the Satake category, at every level from which a system is stable on. -/
theorem exists_functor_of_levels
    (W : ∀ n, SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)) ⥤
      ModuleCat.{u} k)
    (hW : ∀ n, Nonempty
      (ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion n k) ⋙ W (n + 1) ≅ W n)) :
    ∃ (F : ρ.SatakeCategory P ⥤ ModuleCat.{u} k)
      (e : ∀ (A : ρ.SatakeCategory P) (n : ℕ), StableSystem.start A.system ≤ n →
        ((W n).obj (StableSystem.obj A.system n) ≅ F.obj A)),
      ∀ (A B : ρ.SatakeCategory P) (n : ℕ) (hA : StableSystem.start A.system ≤ n)
        (hB : StableSystem.start B.system ≤ n)
        (g : StableSystem.obj A.system n ⟶ StableSystem.obj B.system n),
        (W n).map g ≫ (e B n hB).hom =
          (e A n hA).hom ≫ F.map (ObjectProperty.homMk (StableSystemCat.extendHom hA hB g)) := by
  let τ := fun n => (hW n).some.inv
  refine ⟨(ρ.IsSatakeSystem P).ι ⋙ StableSystemCat.descend (R := k) W τ, fun A n hA =>
    (LinearEquiv.ofBijective _
      (LanglandsSatake.bijective_spreadGerm_of_isIso W τ A.system hA)).toModuleIso, ?_⟩
  intro A B n hA hB g
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (LanglandsSatake.descend_map_extendHom_spreadGerm W τ hA hB g x).symm

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **`F_l` on the Satake category**: the weight functors of the levels are the values of one
functor on `Sat_G`, at every level from which a system is stable on and naturally in the system. -/
theorem exists_functor_satakeCategory (hG : HopfAlgebra.IsReductive k H) (l : X →+ ℤ) :
    ∃ (F : ρ.SatakeCategory P ⥤ ModuleCat.{u} k)
      (e : ∀ (A : ρ.SatakeCategory P) (n : ℕ), StableSystem.start A.system ≤ n →
        ((ρ.weightFunctor P n l).obj (StableSystem.obj A.system n) ≅ F.obj A)),
      ∀ (A B : ρ.SatakeCategory P) (n : ℕ) (hA : StableSystem.start A.system ≤ n)
        (hB : StableSystem.start B.system ≤ n)
        (g : StableSystem.obj A.system n ⟶ StableSystem.obj B.system n),
        (ρ.weightFunctor P n l).map g ≫ (e B n hB).hom =
          (e A n hA).hom ≫ F.map (ObjectProperty.homMk (StableSystemCat.extendHom hA hB g)) :=
  exists_functor_of_levels ρ P (fun n => ρ.weightFunctor P n l)
    fun n => SatakeTheory.LevelTransfer.nonempty_weightFunctorIso hG P ρ n l

/-- The maps to the cohomology of the closure agree on a level and the next. -/
theorem exists_levelIso_toClosure (hG : HopfAlgebra.IsReductive k H) (N : ℕ) (l : X →+ ℤ) :
    ∃ (Ψ : ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion N k) ⋙
          ρ.weightFunctor P (N + 1) l ≅ ρ.weightFunctor P N l)
      (Ψ' : ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion N k) ⋙
          compactDeRham (ρ.latticeAmbient (N + 1) k)
            (ρ.isClosed_semiInfiniteClosure P (N + 1) l).isLocallyClosed (l P.twoRho) ≅
        compactDeRham (ρ.latticeAmbient N k)
          (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed (l P.twoRho)),
      Functor.whiskerLeft (ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion N k))
          (ρ.weightFunctorToClosure P (N + 1) l) ≫ Ψ'.hom =
        Ψ.hom ≫ ρ.weightFunctorToClosure P N l := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := ClassicalLanglands.preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (ρ.ambientInclusion N k)
  have := ClassicalLanglands.preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (ρ.ambientInclusion N k)
  have hd := ρ.dimensionLocus_le_preimage_ambientInclusion N
  obtain ⟨γ, hγ⟩ := LanglandsSatake.exists_isFundamentalClass (ρ.ambientInclusion N k) hd
  obtain ⟨Ψ, Ψ', h, -⟩ := SatakeTheory.LevelTransfer.exists_weightFunctorIso hG P ρ N hd hγ l
  exact ⟨Ψ, Ψ', h⟩

end SatakeCategory

section SixOperations

open ClassicalLanglands DerivedCategory Opposite

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ}

/-- **`H_c(S_l, -)` by the operations**: where the cell is smooth, with inclusion `i` and map `p` to
the point, `F_l` is the cohomology of `p_! i^*` in degree `⟨2ρ, l⟩` on holonomic modules. -/
theorem nonempty_iso_exceptionalDirectImage [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {l : X →+ ℤ} {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [QuasiCompact S.hom]
    (i : S ⟶ ρ.latticeAmbient N k) [IsImmersion i.left]
    (hi : Set.range i.left = ρ.semiInfiniteCell P N l) (p : S ⟶ Point.point k) :
    Nonempty (IsHolonomicDModule.ι ⋙ ρ.weightFunctor P N l ≅
      IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i ⋙ exceptionalDirectImage p ⋙
        homologyFunctor _ (l P.twoRho) ⋙
          (linearCoyoneda k _).obj (op (structureModule (Point.point k)))) :=
  SatakeTheory.nonempty_compactDeRham_iso i _ hi p _

omit [IsAlgClosed k] in
/-- **`H_c^j(S, -)`**, cohomology with compact supports by the operations: the cohomology of
`p_! i^*` in degree `j` on holonomic modules, for a subvariety `i : S ⟶ Y` with map `p` to the
point. -/
def starCompactCohomology [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Y S : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth S.hom] [QuasiCompact S.hom]
    (i : S ⟶ Y) (p : S ⟶ Point.point k) (j : ℤ) :
    (IsHolonomicDModule (X := Y)).FullSubcategory ⥤ ModuleCat.{u} k :=
  IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i ⋙ exceptionalDirectImage p ⋙
    homologyFunctor _ j ⋙ (linearCoyoneda k _).obj (op (structureModule (Point.point k)))

/-- **`F_l = H_c^{⟨2ρ, l⟩}(S_l, -)`** on holonomic modules, where the cell is smooth. -/
theorem nonempty_iso_starCompactCohomology [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {l : X →+ ℤ} {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [QuasiCompact S.hom]
    (i : S ⟶ ρ.latticeAmbient N k) [IsImmersion i.left]
    (hi : Set.range i.left = ρ.semiInfiniteCell P N l) (p : S ⟶ Point.point k) :
    Nonempty (IsHolonomicDModule.ι ⋙ ρ.weightFunctor P N l ≅
      starCompactCohomology i p (l P.twoRho)) :=
  nonempty_iso_exceptionalDirectImage ρ P i hi p

omit [IsAlgClosed k] in
/-- A section of a separated scheme over the rational point, as an immersion of that point. -/
theorem exists_isImmersion_of_section {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom]
    (j : Spec (CommRingCat.of k) ⟶ Y.left) (hj : j ≫ Y.hom = 𝟙 _) :
    ∃ i : Point.point k ⟶ Y, IsImmersion i.left ∧
      Set.range i.left = {j (IsLocalRing.closedPoint k)} := by
  have : IsClosedImmersion (j ≫ Y.hom) :=
    hj ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
  have := IsClosedImmersion.of_comp j Y.hom
  refine ⟨Over.homMk j hj, inferInstanceAs (IsImmersion j),
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨IsLocalRing.closedPoint k, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) x (IsLocalRing.closedPoint k))

end SixOperations

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k]

/-- For `GL₂` the point of the identity is in the closure of `S_(1,-1)` at every level, even where
the orbit has no point, and not in its cell. -/
theorem glTwo_basePoint (N : ℕ) :
    (standard k).loopClosedPoint N 1 ∈ (standard k).semiInfiniteClosure (glTwo k) N cochar ∧
      (standard k).loopClosedPoint N 1 ∉ (standard k).semiInfiniteCell (glTwo k) N cochar := by
  let := zariskiTopologyPoints (F := loopQuotient k (G k))
  have hb := LanglandsSatake.isBounded_glTwo_loopPoint k N (l := 0) (by simp)
  rw [LanglandsSatake.glTwo_loopPoint_zero] at hb
  exact ⟨subset_closure ⟨1, ⟨hb, base_mem_closure_semiInfiniteOrbit k⟩, rfl⟩,
    notMem_cell _ _ hb (base_mem_closure_semiInfiniteOrbit k) (base_notMem_semiInfiniteOrbit k)⟩

variable [CharZero k]

/-- `2ρ = (1, -1)` for `GL₂`. -/
theorem twoRho_glTwo : (glTwo k).twoRho = (1, -1) := by
  rw [HopfAlgebra.BorelTorus.twoRho, positiveRoots_eq]
  exact finsum_mem_singleton

/-- For `GL₂` the degrees of `(1, -1)` and `(0, 1)` are `2` and `-1`. -/
theorem glTwo_weightFunctor (N : ℕ) :
    (standard k).weightFunctor (glTwo k) N cochar = compactDeRham ((standard k).latticeAmbient N k)
        ((standard k).isLocallyClosed_semiInfiniteCell (glTwo k) N cochar) 2 ∧
      (standard k).weightFunctor (glTwo k) N (AddMonoidHom.snd ℤ ℤ) =
        compactDeRham ((standard k).latticeAmbient N k)
          ((standard k).isLocallyClosed_semiInfiniteCell (glTwo k) N (AddMonoidHom.snd ℤ ℤ))
          (-1) := by
  constructor <;> simp [weightFunctor, twoRho_glTwo, cochar]

/-- **The minuscule orbit of `GL₂`**, a projective line: at level one `IC_(1,0)` exists, its
weight space at `(1, 0)`, in degree `1`, is a line, that at `(0, 1)`, in degree `-1`, is not zero,
and that at `0`, in degree `0`, is zero. -/
theorem glTwo_minuscule :
    (glTwo k).twoRho = (1, -1) ∧
    (∃ A, (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) A) ∧
    ∀ A, (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) A →
      Module.finrank k
          (((standard k).weightFunctor (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ)).obj A) = 1 ∧
        0 < Module.finrank k
          (((standard k).weightFunctor (glTwo k) 1 (AddMonoidHom.snd ℤ ℤ)).obj A) ∧
        Module.finrank k (((standard k).weightFunctor (glTwo k) 1 0).obj A) = 0 := by
  let := zariskiTopologyPoints (F := loopQuotient k (G k))
  have hG := LanglandsSatake.isReductive_glTwo k
  have hm : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
    (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)
  have hb := LanglandsSatake.isBounded_glTwo_loopPoint k 1 (l := AddMonoidHom.fst ℤ ℤ) fun i => by
    fin_cases i <;> simp [e]
  obtain ⟨⟨A, hA, -⟩, hone⟩ := finrank_weightFunctor_self _ _ 1 hG hm hb
  refine ⟨twoRho_glTwo k, ⟨A, hA⟩, fun A hA => ⟨hone A hA, ?_, ?_⟩⟩
  · obtain ⟨hfin, -, hcard⟩ := LanglandsSatake.finrank_weightFunctor_eq_card_of_avoids_smaller hG
      (glTwo k) (standard k) hm hA (AddMonoidHom.snd ℤ ℤ) fun ν hν hle hne =>
        absurd (LanglandsSatake.eq_fst_of_dominanceLE k hν hle) hne
    rw [hcard]
    have hmem : (glTwo k).grassmannianPoint (AddMonoidHom.snd ℤ ℤ) ∈
        (glTwo k).semiInfiniteOrbit (AddMonoidHom.snd ℤ ℤ) ∩
          closure ((glTwo k).arcOrbit (AddMonoidHom.fst ℤ ℤ)) :=
      ⟨HopfAlgebra.GrassmannianOrbitSanity.point_mem_semiInfiniteOrbit _ _,
        subset_closure (HopfAlgebra.GrassmannianOrbitSanity.point_snd_mem_arcOrbit_fst k)⟩
    have : Nonempty (irreducibleComponents ↥((glTwo k).semiInfiniteOrbit (AddMonoidHom.snd ℤ ℤ) ∩
        closure ((glTwo k).arcOrbit (AddMonoidHom.fst ℤ ℤ)))) :=
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents ⟨_, hmem⟩⟩⟩
    exact Nat.card_pos
  · have : Subsingleton (((standard k).weightFunctor (glTwo k) 1 0).obj A) :=
      weightFunctor_subsingleton_of_not_le _ _ 1 hG hm (fun h => by
        obtain ⟨n, hn, -⟩ := (glTwo k).exists_twoRho_eq_two_mul hG h
        simp [twoRho_glTwo] at hn
        omega) hA
    exact Module.finrank_zero_of_subsingleton

/-- **The sign of the degree**: on holonomic modules of level one `F_(0,1)`, which is in degree
`-1`, is not zero. -/
theorem glTwo_weightFunctor_not_isZero :
    ¬ IsZero (ClassicalLanglands.IsHolonomicDModule.ι ⋙
      (standard k).weightFunctor (glTwo k) 1 (AddMonoidHom.snd ℤ ℤ)) := by
  obtain ⟨-, ⟨A, hA⟩, h⟩ := glTwo_minuscule k
  intro h0
  have h1 := (Functor.isZero_iff _).1 h0 ⟨A, hA.2.1⟩
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj] at h1
  have := ModuleCat.subsingleton_of_isZero h1
  have h2 := (h A hA).2.1
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact h2.false

end GLTwo

section LevelOne

open HopfAlgebra.GLTwoBorelTorus
open GLTwoSchubert (standard)

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The cell of `(0, 1)` for `GL₂` at level one is a point**, that of `t^(0,1)`. -/
theorem glTwo_cell_snd :
    (standard k).semiInfiniteCell (glTwo k) 1 (AddMonoidHom.snd ℤ ℤ) =
      {(standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))} := by
  have hG := LanglandsSatake.isReductive_glTwo k
  have hb := LanglandsSatake.isBounded_glTwo_loopPoint k 1 (l := AddMonoidHom.snd ℤ ℤ) fun i => by
    fin_cases i <;> simp [e]
  have hc := (standard k).isClosed_loopClosedPoint (N := 1)
    ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))
  refine (eq_cell_of_inter_closedPoints _ _ 1 hG hc.isLocallyClosed
    (Set.Subset.antisymm ?_ ?_)).symm
  · rintro _ ⟨rfl, -⟩
    exact ⟨_, ⟨hb, HopfAlgebra.GrassmannianOrbitSanity.point_mem_semiInfiniteOrbit _ _⟩, rfl⟩
  · rintro _ ⟨g, ⟨hg, h⟩, rfl⟩
    exact ⟨LanglandsSatake.glTwo_loopClosedPoint_eq k hg
      (@subset_closure _ (zariskiTopologyPoints (F := loopQuotient k (G k))) _ _ h),
      (standard k).isClosed_loopClosedPoint g⟩

/-- **A projective line**: at level one the closure of `S_(1,0)` is the cell and one more point. -/
theorem glTwo_closure_fst :
    (standard k).semiInfiniteClosure (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) =
      (standard k).semiInfiniteCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) ∪
        {(standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))} := by
  have hG := LanglandsSatake.isReductive_glTwo k
  have hle : (glTwo k).DominanceLE (AddMonoidHom.snd ℤ ℤ) (AddMonoidHom.fst ℤ ℤ) :=
    AddSubmonoid.subset_closure ⟨(1, -1), by rw [positiveRoots_eq]; rfl, isCoroot_upper⟩
  rw [(standard k).semiInfiniteClosure_eq_iUnion_cells hG (glTwo k), ← glTwo_cell_snd]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun m hm x hx => ?_)
    (Set.union_subset
      (Set.subset_biUnion_of_mem (u := (standard k).semiInfiniteCell (glTwo k) 1)
        (@le_refl _ ((glTwo k).dominanceOrder hG).toPreorder _))
      (Set.subset_biUnion_of_mem (u := (standard k).semiInfiniteCell (glTwo k) 1) hle))
  have hb := (cell_nonempty_iff _ _ 1 hG).1 ⟨x, hx⟩
  have h1 := LanglandsSatake.glTwo_sum_positiveCoroots k hm
  have h2 : ∀ i : Fin 2, -1 ≤ m (e i) ∧ m (e i) ≤ 1 := fun i => by
    refine ⟨by_contra fun hlt => ?_, by_contra fun hlt => ?_⟩
    · have := (hb 0 i i (m (e i)) (by simpa using hlt)).1
      rw [GLTwoSchubert.loopPoint_matrix] at this
      simp at this
    · have := (hb 0 i i (-m (e i)) (by push_cast; omega)).2
      rw [← LanglandsSatake.point_inv_apply, LanglandsSatake.glTwo_loopPoint_neg,
        GLTwoSchubert.loopPoint_matrix] at this
      simp at this
  have h3 : ∀ l : ℤ × ℤ →+ ℤ, m (1, 0) = l (1, 0) → m (0, 1) = l (0, 1) → m = l :=
    fun l h h' => AddMonoidHom.ext fun p => by
      have hp : p = p.1 • ((1, 0) : ℤ × ℤ) + p.2 • (0, 1) := by ext <;> simp
      rw [hp, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h, h']
  have h4 : m (1, 0) ≤ 1 := (h2 0).2
  have h5 : m (0, 1) ≤ 1 := (h2 1).2
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_fst] at h1
  obtain h | h : m (1, 0) = 1 ∨ m (1, 0) = 0 := by omega
  · exact Or.inl (h3 (AddMonoidHom.fst ℤ ℤ) h (by simp; omega) ▸ hx)
  · exact Or.inr (h3 (AddMonoidHom.snd ℤ ℤ) h (by simp; omega) ▸ hx)

open ClassicalLanglands DerivedCategory Opposite in
/-- **`F_(0,1)` at level one is the fibre** of a module at the point of `t^(0,1)`, in degree
`-1`. -/
theorem glTwo_weightFunctor_snd
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{0} (differentialOperatorSheaf Y))] :
    ∃ i : Point.point k ⟶ (standard k).latticeAmbient 1 k, Set.range i.left =
        {(standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))} ∧
      Nonempty (IsHolonomicDModule.ι ⋙
          (standard k).weightFunctor (glTwo k) 1 (AddMonoidHom.snd ℤ ℤ) ≅
        IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i ⋙
          exceptionalDirectImage (𝟙 (Point.point k)) ⋙ homologyFunctor _ (-1) ⋙
            (linearCoyoneda k _).obj (op (structureModule (Point.point k)))) := by
  obtain ⟨i, _, hi⟩ := exists_isImmersion_of_section
    ((standard k).loopPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))).left
    ((Over.w _).trans (Spec.map_id (CommRingCat.of k)))
  refine ⟨i, hi, ?_⟩
  have h := nonempty_iso_exceptionalDirectImage (standard k) (glTwo k) i
    (hi.trans (glTwo_cell_snd k).symm) (𝟙 _)
  rwa [show (AddMonoidHom.snd ℤ ℤ) (glTwo k).twoRho = -1 by rw [twoRho_glTwo]; rfl] at h

end LevelOne

end LanglandsStatement.Satake.WeightFunctorTests

end
