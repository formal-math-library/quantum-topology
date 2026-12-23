import Canon.CategoryTheory.Omega.Basic.InfinityCatModel.Sanity
import Canon.CategoryTheory.Omega.Cell
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Topology.Category.TopCat.Sphere

noncomputable section

universe w v u t

open CategoryTheory Limits Simplicial Opposite

namespace CategoryTheory.CellSanity

variable {C : Type u} [Category.{v} C]

/-- A coproduct of initial objects is initial. -/
def isInitialCofan {β : Type w} {F : β → C} {c : Cofan F} (hc : IsColimit c)
    (h : ∀ i, IsInitial (F i)) : IsInitial c.pt :=
  IsInitial.ofUniqueHom (fun Y => Cofan.IsColimit.desc hc fun i => (h i).to Y)
    fun _ _ => Cofan.IsColimit.hom_ext hc _ _ fun i => (h i).hom_ext _ _

/-- A colimit of initial objects is initial. -/
def isInitialColimit {J : Type w} [Category.{w} J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) (h : ∀ j, IsInitial (F.obj j)) : IsInitial c.pt :=
  IsInitial.ofUniqueHom
    (fun Y => hc.desc
      ⟨Y, { app := fun j => (h j).to Y, naturality := fun i _ _ => (h i).hom_ext _ _ }⟩)
    fun _ _ => hc.hom_ext fun j => (h j).hom_ext _ _

/-- An empty space is initial in `TopCat`. -/
def isInitialTopCat (X : TopCat.{t}) [IsEmpty X] : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun _ => TopCat.ofHom ⟨fun x => isEmptyElim x, ⟨fun s _ => by
      rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩⟩)
    fun _ _ => by ext x; exact isEmptyElim x

/-- The unit sphere of `ℝ⁰` is empty. -/
instance isEmpty_sphere_zero : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun x => by
    have h := mem_sphere_zero_iff_norm.mp x.2
    rw [EuclideanSpace.norm_eq] at h
    simp at h⟩

/-- The boundary `∂𝔻 0` of the topological `0`-disk is empty. -/
instance isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{t} 0) :=
  ⟨fun x => isEmptyElim (ULift.down x)⟩

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (SSet.Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : SSet.Subcomplex.ofSimplex x ≤ SSet.Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj x)

end CategoryTheory.CellSanity

open CategoryTheory.CellSanity

namespace SSet.InfinityCatModel

variable (M : SSet.InfinityCatModel.{u})

/-- `S⁰(A) = A`. -/
theorem iterSusp_zero (A : M.cat _⦋0⦌) : M.iterSusp 0 A = A := rfl

/-- `S(∗)` is the walking arrow `D¹`. -/
theorem iterSusp_one_point : M.iterSusp 1 M.point = M.arrow := rfl

/-- `D⁰ = ∗`. -/
theorem disk_zero : M.disk 0 = M.point := rfl

/-- `D¹` is the walking arrow. -/
theorem disk_one : M.disk 1 = M.arrow := rfl

/-- `∂D⁰ = ∅`. -/
theorem diskBoundary_zero (e : {e : M.cat _⦋0⦌ // SSet.IsHomInitial M.cat e}) :
    M.diskBoundary e 0 = e.1 := rfl

/-- The objects of a gaunt ∞-category form a set. -/
theorem IsGaunt.discrete {C : M.cat _⦋0⦌} (h : M.IsGaunt C) :
    HigherCat.IsHomotopicallyDiscrete (M.obj C) := h.1 0

/-- Morphism ∞-categories of a gaunt ∞-category are gaunt. -/
theorem IsGaunt.mor {C : M.cat _⦋0⦌} (h : M.IsGaunt C) (x y : (M.obj C) _⦋0⦌) :
    M.IsGaunt (M.mor C x y) := by
  refine ⟨fun n => (h.1 (n + 1)).2 x y, fun n hn => ?_⟩
  rw [SSet.InfinityCatModel.mor, ComplementaryLemmas.InfinityCatModel.tower_ofTower]
  exact (h.2 (n + 1) (by omega)).2 _ _

/-- A gaunt ∞-category is `n`-gaunt′ for every `n`. -/
theorem IsGaunt.isNGauntPrime {C : M.cat _⦋0⦌} (h : M.IsGaunt C) (n : ℕ) :
    M.IsNGauntPrime n C := by
  induction n generalizing C with
  | zero => exact h.1 0
  | succ n ih => exact ⟨⟨h.1 0, h.2 1 le_rfl⟩, fun x y => ih (IsGaunt.mor M h x y)⟩

/-- Every object of `∞Cat^gaunt` is gaunt. -/
theorem isGaunt_of_mem {C : M.cat _⦋0⦌} (hC : C ∈ M.gaunt.obj (op ⦋0⦌)) :
    M.IsGaunt C := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hCA⟩ := hC
  exact hA C hCA

/-- Every gaunt ∞-category is an object of `∞Cat^gaunt`. -/
theorem mem_gaunt {C : M.cat _⦋0⦌} (hC : M.IsGaunt C) : C ∈ M.gaunt.obj (op ⦋0⦌) :=
  mem_largestWith_zero hC

open ComplementaryLemmas ComplementaryLemmas.InfinityCatModel HigherCat in
/-- The disks `D⁰`, `D¹`, `D²`, … are gaunt. -/
theorem isGaunt_disk (n : ℕ) : M.IsGaunt (M.disk n) := by
  have := kanComplex_stdSimplex_zero.{u}
  suffices h : (M.tower (M.disk n)).HasDiscreteLevels ∧ (M.tower (M.disk n)).IsUnivalent from
    ⟨isStrict M _ h.1, h.2⟩
  induction n with
  | zero =>
    rw [disk_zero, point, tower_ofTower]
    exact ⟨InftyCat.hasDiscreteLevels_ofSpace hasConstantPaths_point,
      InftyCat.isUnivalent_ofSpace _⟩
  | succ n ih =>
    rw [show M.disk (n + 1) = M.susp (M.disk n) from rfl, susp, tower_ofTower]
    exact ⟨ih.1.susp, InftyCat.isUnivalent_susp ih.2⟩

open ComplementaryLemmas ComplementaryLemmas.InfinityCatModel HigherCat in
/-- The delooping of a group, an ∞-category with one object, is not gaunt: it has invertible
morphisms that are not identities. -/
theorem not_isGaunt_bar (G : Type u) [AddCommGroup G] [Nontrivial G] :
    ¬ M.IsGaunt (M.ofTower (InftyCatTower.ofOne (bar 1 G) (bar_isNFoldSegal G))) :=
  fun h => (isStrict_and_not_isUnivalent_bar M G).2 h.2

open ComplementaryLemmas ComplementaryLemmas.InfinityCatModel in
/-- The classifying space of a group is not gaunt: its objects do not form a set. -/
theorem not_isGaunt_nerve (G : Type u) [Group G] [Nontrivial G] :
    ¬ M.IsGaunt (M.ofTower (InftyCat.ofSpace (nerve (SingleObj G)))) :=
  fun h => (isUnivalent_and_not_isStrict_nerve M G).2 h.1

/-- An `n`-gaunt′ ∞-category is `n`-strict. -/
theorem isNStrict_of_isNGauntPrime (n : ℕ) (C : M.cat _⦋0⦌) (h : M.IsNGauntPrime n C) :
    M.IsNStrict n C := by
  induction n generalizing C
  · exact h
  next n ih => exact ⟨h.1.1, fun x y => ih _ (h.2 x y)⟩

end SSet.InfinityCatModel

namespace CategoryTheory.Polygraph

open HomotopicalAlgebra

variable {𝒮 : Type u} [Category.{v} 𝒮] [HasInitial 𝒮] {disk boundary : ℕ → 𝒮}
  {incl : ∀ n, boundary n ⟶ disk n} {O : 𝒮}

/-- With no `n`-atoms, `ι_{n-1} O → ι_n O` is an isomorphism. Catalogue: ht-def-polygraph. -/
theorem step_isIso_of_isEmpty (P : Polygraph.{w} incl O) (n : ℕ) (h : IsEmpty (P.atom n)) :
    IsIso (P.F.map (homOfLE (Order.le_succ n))) :=
  (P.attachCells n (not_isMax n)).isPushout.isIso_inl_of_isIso
    (isIso_of_isInitial (isInitialCofan (P.attachCells n (not_isMax n)).isColimit₁ isEmptyElim)
      (isInitialCofan (P.attachCells n (not_isMax n)).isColimit₂ isEmptyElim) _)

/-- The skeleta of a polygraph without atoms are initial. -/
def skelIsInitial (P : Polygraph.{w} incl O) (h : ∀ n, IsEmpty (P.atom n)) (n : ℕ) :
    IsInitial (P.F.obj n) := by
  induction n
  · exact initialIsInitial.ofIso P.isoBot.symm
  next n ih =>
    haveI := P.step_isIso_of_isEmpty n (h n)
    have e : P.F.obj n ≅ P.F.obj (Order.succ n) := asIso (P.F.map (homOfLE (Order.le_succ n)))
    exact ih.ofIso e

/-- A polygraph without atoms is the initial strict ∞-category. Catalogue: ht-def-polygraph. -/
theorem isInitial_of_isEmpty (P : Polygraph.{w} incl O) (h : ∀ n, IsEmpty (P.atom n)) :
    Nonempty (IsInitial O) :=
  ⟨isInitialColimit P.isColimit (P.skelIsInitial h)⟩

/-- A topological space with a polygraph without atoms is empty. -/
theorem isEmpty_of_isEmpty_atom :
    ∀ (O : TopCat.{0}) (P : Polygraph.{0} TopCat.diskBoundaryInclusion.{0} O),
      (∀ n, IsEmpty (P.atom n)) → IsEmpty O := fun O P h => by
  obtain ⟨hO⟩ := P.isInitial_of_isEmpty h
  exact ⟨fun x => (hO.to (TopCat.of PEmpty.{1}) x).elim⟩

/-- If `∂D⁰ = ∅`, then `ι_0 O` is the set `∐_{E_0} D⁰` of atomic objects.
Catalogue: ht-def-polygraph. -/
theorem isIso_cell_zero (P : Polygraph.{w} incl O) (hb : IsInitial (boundary 0)) :
    IsIso (P.attachCells 0 (not_isMax 0)).g₂ :=
  (P.attachCells 0 (not_isMax 0)).isPushout.isIso_inr_of_isIso
    (isIso_of_isInitial (isInitialCofan (P.attachCells 0 (not_isMax 0)).isColimit₁ fun _ => hb)
      (initialIsInitial.ofIso P.isoBot.symm) _)

variable {P : Polygraph.{w} incl O}

/-- The atom `X` of dimension `0`. -/
abbrev atomZero (X : P.atom 0) : P.Atom := ⟨0, not_isMax 0, X⟩

/-- The atom `Y` of dimension `1`. -/
abbrev atomOne (Y : P.atom 1) : P.Atom := ⟨1, not_isMax 1, Y⟩

end CategoryTheory.Polygraph

namespace CategoryTheory.CellSanity

open HomotopicalAlgebra

/-- Attaching no cells to `∅` in `TopCat`. -/
def topEmptyAttachCells (n : ℕ) :
    AttachCells.{0} (fun (_ : Unit) => TopCat.diskBoundaryInclusion.{0} n)
      (𝟙 (⊥_ TopCat.{0})) where
  ι := PEmpty
  π i := i.elim
  cofan₁ := Cofan.mk (⊥_ TopCat.{0}) fun i => i.elim
  cofan₂ := Cofan.mk (⊥_ TopCat.{0}) fun i => i.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => initial.to s.pt) (fun _ i => i.elim)
    fun _ _ _ => initial.hom_ext _ _
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => initial.to s.pt) (fun _ i => i.elim)
    fun _ _ _ => initial.hom_ext _ _
  m := 𝟙 _
  hm i := i.elim
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.of_horiz_isIso ⟨initial.hom_ext _ _⟩

/-- The empty polygraph `∅` in `𝒮 = TopCat` with Mathlib's topological globes. -/
def topEmptyPolygraph : Polygraph.{0} TopCat.diskBoundaryInclusion.{0} (⊥_ TopCat.{0}) where
  F := (Functor.const ℕ).obj (⊥_ TopCat.{0})
  isoBot := Iso.refl _
  incl := 𝟙 _
  isColimit :=
    { desc := fun s => initial.to s.pt
      fac := fun _ _ => initial.hom_ext _ _
      uniq := fun _ _ _ => initial.hom_ext _ _ }
  fac := initial.hom_ext _ _
  attachCells n _ := topEmptyAttachCells n

end CategoryTheory.CellSanity

namespace CategoryTheory.CellSanity

open HomotopicalAlgebra TopCat

/-- Transport cells attached along `f` to cells attached along an equal `f'`. -/
def attachCellsOfEq {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C}
    {g : ∀ a, A a ⟶ B a} {X₁ X₂ : C} {f f' : X₁ ⟶ X₂} (c : AttachCells.{w} g f) (h : f' = f) :
    AttachCells.{w} g f' where
  ι := c.ι
  π := c.π
  cofan₁ := c.cofan₁
  cofan₂ := c.cofan₂
  isColimit₁ := c.isColimit₁
  isColimit₂ := c.isColimit₂
  m := c.m
  hm := c.hm
  g₁ := c.g₁
  g₂ := c.g₂
  isPushout := h ▸ c.isPushout

/-- A cofan with initial point over initial objects is a coproduct. -/
def cofanIsColimitOfIsInitial {C : Type u} [Category.{v} C] {β : Type w} {F : β → C}
    (c : Cofan F) (hpt : IsInitial c.pt) (h : ∀ i, IsInitial (F i)) : IsColimit c :=
  Cofan.IsColimit.mk _ (fun s => hpt.to s.pt) (fun _ i => (h i).hom_ext _ _)
    fun _ _ _ => hpt.hom_ext _ _

/-- `∂𝔻 0 = ∅` is initial. -/
def diskBoundaryZeroIsInitial : IsInitial (diskBoundary.{0} 0) := isInitialTopCat _

/-- The point of `𝔻 0`. -/
def diskZeroPt : disk.{0} 0 := ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- `𝔻 0` is a point. -/
theorem eq_diskZeroPt (b : disk.{0} 0) : b = diskZeroPt :=
  ULift.ext _ _ (Subtype.ext (PiLp.ext fun i => i.elim0))

/-- The endpoints `-1` (`i = 0`) and `1` (`i = 1`) of `[-1, 1]`, the points of `∂𝔻 1`. -/
def endpoint (i : Fin 2) : diskBoundary.{0} 1 :=
  ULift.up ⟨EuclideanSpace.single 0 (if i = 0 then -1 else 1), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    split_ifs <;> simp⟩

/-- A point of `∂𝔻 1` has coordinate `1` or `-1`. -/
theorem coord_cases (x : diskBoundary.{0} 1) : x.down.1 0 = 1 ∨ x.down.1 0 = -1 := by
  have h := mem_sphere_zero_iff_norm.mp x.down.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at h
  exact (abs_eq zero_le_one).mp h

/-- A point of `∂𝔻 1` is an endpoint. -/
theorem eq_endpoint (x : diskBoundary.{0} 1) : x = endpoint (if 0 < x.down.1 0 then 1 else 0) := by
  refine ULift.ext _ _ (Subtype.ext (PiLp.ext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rcases coord_cases x with h | h <;> simp [endpoint, h]

/-- The map `∂𝔻 1 → X` sending `-1 ↦ a` and `1 ↦ b`. -/
def sphereSplit {X : Type} [TopologicalSpace X] (a b : X) : C(diskBoundary.{0} 1, X) :=
  ⟨fun x => if 0 < x.down.1 0 then b else a, by
    have hc : Continuous fun y : diskBoundary.{0} 1 => y.down.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_uliftDown)
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases coord_cases x with h | h
    · refine (continuousAt_const : ContinuousAt (fun _ => b) x).congr (Filter.mem_of_superset
        ((hc.isOpen_preimage _ (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds (by simp [h]))
        fun y hy => ?_)
      exact (if_pos (show 0 < y.down.1 0 from hy)).symm
    · refine (continuousAt_const : ContinuousAt (fun _ => a) x).congr (Filter.mem_of_superset
        ((hc.isOpen_preimage _ (isOpen_Iio (a := (0 : ℝ)))).mem_nhds (by simp [h]))
        fun y hy => ?_)
      exact (if_neg (not_lt.2 (show y.down.1 0 < 0 from hy).le)).symm⟩

/-- The two endpoints `∂𝔻 1 = {-1, 1} = 𝔻 0 ⊔ 𝔻 0`. -/
def endpointsCofan : Cofan fun _ : Fin 2 => disk.{0} 0 :=
  Cofan.mk (diskBoundary.{0} 1) fun i => TopCat.ofHom ⟨fun _ => endpoint i, continuous_const⟩

/-- `∂𝔻 1 = {-1, 1}` is the coproduct of two points in `TopCat`. -/
def endpointsCofanIsColimit : IsColimit endpointsCofan :=
  Cofan.IsColimit.mk _
    (fun s => TopCat.ofHom (sphereSplit (s.inj 0 diskZeroPt) (s.inj 1 diskZeroPt)))
    (fun s i => by
      ext b
      rw [eq_diskZeroPt b]
      change (if 0 < (endpoint i).down.1 0 then _ else _) = _
      fin_cases i <;> simp [endpoint])
    fun s m hm => by
      ext x
      obtain ⟨i, rfl⟩ : ∃ i, x = endpoint i := ⟨_, eq_endpoint x⟩
      have := congrArg (fun f => f diskZeroPt) (hm i)
      refine this.trans ?_
      change _ = (if 0 < (endpoint i).down.1 0 then _ else _)
      fin_cases i <;> simp [endpoint]

/-- The skeleta of `D¹`: `∅`, the endpoints `∂𝔻 1`, then `𝔻 1`. -/
def intervalSkel (n : ℕ) : TopCat.{0} :=
  Nat.casesOn (motive := fun _ => TopCat.{0}) n (⊥_ TopCat.{0})
    fun m => Nat.casesOn (motive := fun _ => TopCat.{0}) m (diskBoundary 1) fun _ => disk 1

/-- The skeletal inclusions: `∅ → ∂𝔻 1 → 𝔻 1 = 𝔻 1 = …`. -/
def intervalStep (n : ℕ) : intervalSkel n ⟶ intervalSkel (n + 1) :=
  Nat.casesOn (motive := fun n => intervalSkel n ⟶ intervalSkel (n + 1)) n (initial.to _)
    fun m => Nat.casesOn (motive := fun m => intervalSkel (m + 1) ⟶ intervalSkel (m + 2)) m
      (diskBoundaryInclusion 1) fun _ => 𝟙 (disk 1)

/-- The two `0`-cells `±1` attached to `∅`. -/
def intervalAttachZero :
    AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} 0) (intervalStep 0) where
  ι := Fin 2
  π _ := ()
  cofan₁ := Cofan.mk (diskBoundary.{0} 0) fun _ => 𝟙 _
  cofan₂ := endpointsCofan
  isColimit₁ := cofanIsColimitOfIsInitial _ diskBoundaryZeroIsInitial
    fun _ => diskBoundaryZeroIsInitial
  isColimit₂ := endpointsCofanIsColimit
  m := diskBoundaryZeroIsInitial.to _
  hm _ := diskBoundaryZeroIsInitial.hom_ext _ _
  g₁ := diskBoundaryZeroIsInitial.to _
  g₂ := 𝟙 _
  isPushout := by
    change IsPushout (diskBoundaryZeroIsInitial.to (⊥_ TopCat.{0}))
      (diskBoundaryZeroIsInitial.to (diskBoundary.{0} 1)) (initial.to (diskBoundary.{0} 1))
      (𝟙 (diskBoundary.{0} 1))
    have : IsIso (diskBoundaryZeroIsInitial.to (⊥_ TopCat.{0})) :=
      isIso_of_isInitial diskBoundaryZeroIsInitial initialIsInitial _
    exact IsPushout.of_horiz_isIso ⟨diskBoundaryZeroIsInitial.hom_ext _ _⟩

/-- The `1`-cell `𝔻 1` attached along `∂𝔻 1`. -/
def intervalAttachOne :
    AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} 1) (intervalStep 1) where
  ι := Unit
  π _ := ()
  cofan₁ := Cofan.mk (diskBoundary.{0} 1) fun _ => 𝟙 _
  cofan₂ := Cofan.mk (disk.{0} 1) fun _ => 𝟙 _
  isColimit₁ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
  isColimit₂ := Cofan.isColimitMkOfUnique (Iso.refl _) Unit
  m := diskBoundaryInclusion 1
  hm _ := by simp
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := by
    change IsPushout (𝟙 (diskBoundary.{0} 1)) (diskBoundaryInclusion 1)
      (diskBoundaryInclusion 1) (𝟙 (disk.{0} 1))
    exact IsPushout.of_horiz_isIso ⟨by simp⟩

/-- No cells attached at step `n + 2`. -/
def intervalAttachNone (n : ℕ) :
    AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} (n + 2))
      (intervalStep (n + 2)) where
  ι := PEmpty
  π i := i.elim
  cofan₁ := Cofan.mk (⊥_ TopCat.{0}) fun i => i.elim
  cofan₂ := Cofan.mk (⊥_ TopCat.{0}) fun i => i.elim
  isColimit₁ := cofanIsColimitOfIsInitial _ initialIsInitial fun i => i.elim
  isColimit₂ := cofanIsColimitOfIsInitial _ initialIsInitial fun i => i.elim
  m := 𝟙 _
  hm i := i.elim
  g₁ := initial.to _
  g₂ := initial.to _
  isPushout := by
    have : IsIso (intervalStep (n + 2)) := inferInstanceAs (IsIso (𝟙 (disk.{0} 1)))
    exact IsPushout.of_vert_isIso ⟨initial.hom_ext _ _⟩

/-- The attachment of the cells of `D¹` at step `n`: the two `0`-cells `±1`, then the `1`-cell
`𝔻 1` along `∂𝔻 1`, then nothing. -/
def intervalAttach (n : ℕ) :
    AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} n) (intervalStep n) :=
  Nat.casesOn (motive := fun n =>
      AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} n) (intervalStep n)) n
    intervalAttachZero fun m => Nat.casesOn (motive := fun m =>
      AttachCells.{0} (fun (_ : Unit) => diskBoundaryInclusion.{0} (m + 1))
        (intervalStep (m + 1))) m intervalAttachOne intervalAttachNone

/-- The skeletal sequence of `D¹` is constant from `ι₁ = 𝔻 1` on. -/
theorem intervalSeq_isEventuallyConstantFrom :
    (Functor.ofSequence intervalStep).IsEventuallyConstantFrom 2 := by
  have key : ∀ d (f : (2 : ℕ) ⟶ d + 2), IsIso ((Functor.ofSequence intervalStep).map f) := by
    intro d
    induction d
    · intro f
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    next d ih =>
      intro f
      obtain rfl : f = homOfLE (by omega : 2 ≤ d + 2) ≫ homOfLE (by omega : d + 2 ≤ d + 2 + 1) :=
        Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
      have := ih (homOfLE (by omega))
      exact IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (𝟙 (disk.{0} 1))))
  intro j f
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by have := leOfHom f; omega⟩
  exact key d f

/-- `D¹ = [-1, 1] = 𝔻 1` as a polygraph in `𝒮 = TopCat` on Mathlib's globes
`diskBoundaryInclusion n : ∂𝔻 n → 𝔻 n` (Gepner–Heine, Def. 2.6.1: `Dⁿ` is a polygraph; the CW
structure of the interval): atoms the two `0`-cells `-1`, `1` and the `1`-cell; skeleta `∅`,
`{-1, 1}`, `[-1, 1]`, `[-1, 1]`, …. -/
def intervalPolygraph : Polygraph.{0} diskBoundaryInclusion.{0} (disk.{0} 1) where
  F := Functor.ofSequence intervalStep
  isoBot := Iso.refl _
  incl := intervalSeq_isEventuallyConstantFrom.cocone.ι
  isColimit := intervalSeq_isEventuallyConstantFrom.isColimitCocone
  fac := initial.hom_ext _ _
  attachCells n _ := attachCellsOfEq (intervalAttach n) (Functor.ofSequence_map_homOfLE_succ _ n)

/-- The `0`-cell `-1` (`i = 0`) or `1` (`i = 1`) of `D¹`. -/
abbrev intervalPt (i : Fin 2) : intervalPolygraph.Atom := ⟨0, not_isMax 0, i⟩

/-- The `1`-cell `[-1, 1]` of `D¹`. -/
abbrev intervalArrow : intervalPolygraph.Atom := ⟨1, not_isMax 1, ()⟩

/-- The `0`-cell `i` of `D¹` is the point `endpoint i` of `ι₀ = ∂𝔻 1`: `-1` for `i = 0`, the
source of the `1`-cell, and `1` for `i = 1`, its target. -/
theorem intervalPolygraph_cell_zero (i : Fin 2) (b : disk.{0} 0) :
    (intervalPolygraph.attachCells 0 (not_isMax 0)).cell i b = endpoint i := rfl

/-- The `1`-cell of `D¹` is attached along the identity of `∂𝔻 1 = {-1, 1} = ι₀`. -/
theorem intervalPolygraph_attach_one :
    (intervalPolygraph.attachCells 1 (not_isMax 1)).g₁ = 𝟙 (diskBoundary.{0} 1) := rfl

end CategoryTheory.CellSanity

namespace CategoryTheory.CellSanity

open HomotopicalAlgebra Simplicial

/-- The source of Mathlib's cell complex `⊥ ⟶ X` is initial, so the arrow is isomorphic to
`∅ ⟶ X`. -/
def botArrowIso (X : SSet.{u}) :
    Arrow.mk (SSet.Subcomplex.ι (⊥ : X.Subcomplex)) ≅ Arrow.mk (initial.to X) :=
  Arrow.isoMk (SSet.Subcomplex.isInitialBot.uniqueUpToIso initialIsInitial) (Iso.refl X)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

/-- A simplicial set `X` as a polygraph in `𝒮 = SSet` on the globes `∂Δ[n] ⟶ Δ[n]`: Mathlib's
relative cell complex `SSet.relativeCellComplex X` (skeleta of `X`, one `n`-cell per
nondegenerate `n`-simplex), with its bottom transported to the initial object. -/
def simplexPolygraph (X : SSet.{u}) :
    Polygraph.{u} (disk := fun n => Δ[n]) (boundary := fun n => (∂Δ[n] : SSet.{u}))
      (fun n => ∂Δ[n].ι) X :=
  { (SSet.relativeCellComplex X).toTransfiniteCompositionOfShape.ofArrowIso (botArrowIso X) with
    attachCells := (SSet.relativeCellComplex X).attachCells }

/-- The nondegenerate simplex of an atom of `simplexPolygraph X`. -/
def atomS {X : SSet.{u}} (A : (simplexPolygraph X).Atom) : X.S := SSet.S.mk A.k.simplex

/-- The atom of `simplexPolygraph X` of a nondegenerate simplex. -/
def mkAtom {X : SSet.{u}} {d : ℕ} (x : X _⦋d⦌) (hx : x ∈ X.nonDegenerate d) :
    (simplexPolygraph X).Atom :=
  ⟨d, not_isMax d, ⟨x, hx, by rintro ⟨a, -⟩; exact a.2⟩⟩

/-- The top simplex `[0 1 2]` of `Δ[2]`. -/
abbrev topTwo : (Δ[2] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- The faces `δᵢ [0 1 2]` of `Δ[2]` are nondegenerate. -/
theorem face_topTwo_mem (i : Fin 3) :
    (Δ[2] : SSet.{u}).δ i topTwo ∈ (Δ[2] : SSet.{u}).nonDegenerate 1 := by
  rw [SSet.stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  intro j
  fin_cases i <;> fin_cases j <;> decide

/-- The atom `[0 1 2]` of `O₂`. -/
abbrev topTwoAtom : (simplexPolygraph.{0} Δ[2]).Atom :=
  mkAtom topTwo (SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 2)

/-- The atom `δᵢ [0 1 2]` of `O₂`: `[1 2]`, `[0 2]`, `[0 1]` for `i = 0, 1, 2`. -/
abbrev faceTwoAtom (i : Fin 3) : (simplexPolygraph.{0} Δ[2]).Atom := mkAtom _ (face_topTwo_mem i)

/-- In `O₂`, the faces `[1 2]` and `[0 1]` of `[0 1 2]` are distinct atoms. -/
theorem faceTwoAtom_zero_ne_two : faceTwoAtom 0 ≠ faceTwoAtom 2 := by
  intro h
  have hS : atomS (faceTwoAtom 0) = atomS (faceTwoAtom 2) := congrArg atomS h
  have h' := congrArg (fun x => x 0) ((SSet.S.ext_iff _ _).1 hS)
  exact absurd h' (by decide)

/-- A simplex equal in `X.S` to a nondegenerate simplex is nondegenerate. -/
theorem mem_nonDegenerate_of_S_eq {X : SSet.{0}} {d n : ℕ} {x : X _⦋d⦌} {y : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate d) (h : SSet.S.mk x = SSet.S.mk y) : y ∈ X.nonDegenerate n := by
  obtain rfl : d = n := SSet.S.dim_eq_of_mk_eq h
  rwa [← (SSet.S.ext_iff x y).1 h]

/-- The vertex `[0]` of `Δ[2]`. -/
abbrev vertexTwo : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)

/-- The vertex `[0]` of `Δ[2]` is nondegenerate. -/
theorem vertexTwo_mem : vertexTwo.{u} ∈ (Δ[2] : SSet.{u}).nonDegenerate 0 := by
  rw [SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.lt_def] at h
  omega

open SSet

/-- The `1`-cell of `O₂` at the edge `δᵢ [0 1 2]`. -/
abbrev orientalTwoEdgeCell (i : Fin 3) :
    ((simplexPolygraph.{0} Δ[2]).attachCells 1 (not_isMax 1)).ι :=
  (faceTwoAtom i).k

/-- The edges `[0 2]` and `[0 1]` of `Δ[2]` have the same first vertex `[0]`. -/
theorem orientalTwo_edge_vertex_eq :
    stdSimplex.δ 1 ≫ (orientalTwoEdgeCell 1).map =
      stdSimplex.δ 1 ≫ (orientalTwoEdgeCell 2).map := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  simp only [Nat.reduceAdd, Fin.isValue]
  decide

open SSet.relativeCellComplexOfMono in
/-- In the step-`1` attachment of `O₂`, the attaching map glues the first endpoint of the edge
`[0 2]` and the first endpoint of the edge `[0 1]` to the same vertex `[0]`. -/
theorem orientalTwo_attach_one_eq :
    boundary.ι (n := 0) 1 ≫ ((simplexPolygraph.{0} Δ[2]).attachCells 1 (not_isMax 1)).cofan₁.inj
        (orientalTwoEdgeCell 1) ≫ ((simplexPolygraph.{0} Δ[2]).attachCells 1 (not_isMax 1)).g₁ =
      boundary.ι (n := 0) 1 ≫ ((simplexPolygraph.{0} Δ[2]).attachCells 1 (not_isMax 1)).cofan₁.inj
        (orientalTwoEdgeCell 2) ≫ ((simplexPolygraph.{0} Δ[2]).attachCells 1 (not_isMax 1)).g₁ := by
  change boundary.ι (n := 0) 1 ≫ (orientalTwoEdgeCell 1).ιSigmaBoundary ≫ t _ 1 =
    boundary.ι (n := 0) 1 ≫ (orientalTwoEdgeCell 2).ιSigmaBoundary ≫ t _ 1
  rw [← cancel_mono (Subcomplex.ι _)]
  simp only [Category.assoc]
  have e1 := (Cell.ι_t_ι_eq_ι_l_b_ι (orientalTwoEdgeCell 1)).trans
    (congrArg (∂Δ[1].ι ≫ ·) (Cell.ι_b_ι (orientalTwoEdgeCell 1)))
  have e2 := (Cell.ι_t_ι_eq_ι_l_b_ι (orientalTwoEdgeCell 2)).trans
    (congrArg (∂Δ[1].ι ≫ ·) (Cell.ι_b_ι (orientalTwoEdgeCell 2)))
  have e3 := (congrArg (boundary.ι (n := 0) 1 ≫ ·) e1).trans (Category.assoc _ _ _).symm
  have e4 := (congrArg (boundary.ι (n := 0) 1 ≫ ·) e2).trans (Category.assoc _ _ _).symm
  exact e3.trans (orientalTwo_edge_vertex_eq.trans e4.symm)

end CategoryTheory.CellSanity

namespace CategoryTheory.CellSanity

/-- The only `1`-atom of `D¹` is its arrow. -/
theorem intervalAtom_eq_arrow (Y : intervalPolygraph.Atom) (hY : Y.j = 1) :
    Y = intervalArrow := by
  obtain ⟨j, hj, k⟩ := Y
  subst hY
  rfl

/-- A `0`-atom of `D¹` is `-1` or `1`. -/
theorem intervalAtom_eq_pt (X : intervalPolygraph.Atom) (hX : X.j = 0) :
    X = intervalPt 0 ∨ X = intervalPt 1 := by
  obtain ⟨j, hj, k⟩ := X
  subst hX
  obtain h | h : (show Fin 2 from k) = 0 ∨ (show Fin 2 from k) = 1 := by omega
  · exact Or.inl (by subst h; rfl)
  · exact Or.inr (by subst h; rfl)

end CategoryTheory.CellSanity

end
