import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.SimplicialModuleFamily
import Canon.InfinityCat.RelativeLocalization.Sanity
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreHomology
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.DerivedGeometry.SimplicialModules.UnitLifts
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceTransport
import Canon.Lemmas.InfinityCat.RelativeLocalization.UnitEdges

/-!
# Tests of the family of modules over simplicial algebras

The family is an inner fibration over simplicial algebras and pointed finite sets, and total
quasi-isomorphisms over identities become invertible in it.  Tuples of semifree complexes over an
algebra give constant tuples; the identity is a total quasi-isomorphism, while for a nonzero
algebra the zero endomorphism of the unit and the maps between the unit and the zero module are
not.  Every simplicial algebra, and every map of them, carries its units strictly over it, the maps
of units being coCartesian lifts, and the unit and the zero module stay inequivalent in their fibre
of the family.  The units twisted by killing their maps into characteristic two give a family
lying over all rings that is not stable under base change.  The family is a coCartesian family of
symmetric monoidal infinity-categories over simplicial algebras, and over every algebra the
product of two units is coCartesian: their tensor product is the unit.

Over every simplicial algebra the total complex of the unit is the complex of the algebra with the
alternating sum of the faces, boundaries of boundaries vanish, maps between tuples with exact
levels are inverted, and units in negative degrees are not zero.  The quotient of the integers by
two is no member of a tuple; its resolution is, with no homology in degree one, while its derived
tensor square has some.  The modules over a simplicial algebra are the unbounded complexes of its
modules localised at total quasi-isomorphisms, and base change along a weak equivalence of
simplicial algebras is an equivalence.
-/

namespace DerivedGeometry.SimplicialModuleFamilySanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The family is an inner fibration over the base. -/
theorem innerFibration_proj :
    SSet.innerHornInclusions.{u + 1}.rlp (simplicialModuleFamilyProj k) :=
  InfinityCat.RelativeLocalizationSanity.innerFibration_toBase _ _

/-- The category of tuples maps to the family over the base. -/
theorem unit_proj :
    InfinityCat.relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫
      simplicialModuleFamilyProj k = proj k :=
  InfinityCat.RelativeLocalizationSanity.unit_toBase _ _

/-- A total quasi-isomorphism over a degenerate edge of the base becomes invertible. -/
theorem isInvertibleEdge_quasiIso
    {e : (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) _⦋1⦌}
    (he : IsTotalQuasiIso (ComposableArrows.hom e))
    (hv : (proj k).app _ e =
      (_ : SSet.{u + 1}).σ 0 ((proj k).app _ ((nerve (SimplicialModuleTuple k)).δ 1 e))) :
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk'
      ((InfinityCat.relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _ e)) :=
  InfinityCat.RelativeLocalizationSanity.isInvertibleEdge_unit _ _ he hv

/-- Modules over simplicial algebras form a coCartesian family of symmetric monoidal
infinity-categories: base change exists, is symmetric monoidal, and tensor products exist over
every algebra. -/
theorem isCoCartesianFamily_proj :
    InfinityCat.IsCoCartesianFamily (simplicialModuleFamilyProj k) :=
  isCoCartesianFamily_simplicialModuleFamilyProj k

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The constant tuple of semifree complexes over an algebra in degree zero. -/
noncomputable def constTuple (n : ℕ)
    (M : Fin n → SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) : SimplicialModuleTuple k :=
  ⟨(Functor.const SimplexCategoryᵒᵖ).obj
      ⟨CommDGAlgCat.ofAlgebra k A, InfinityCat.FinPtd.of n, fun a => (M a).toDGModule⟩,
    fun _ _ hi => if_neg hi, fun _ => ⟨rfl, rfl⟩, fun _ a => ⟨M a, rfl⟩⟩

/-- The unit tuple over an algebra. -/
noncomputable abbrev unitConst : SimplicialModuleTuple k :=
  constTuple A 1 fun _ => SemifreeModule.unit _

/-- The tuple of the zero module over an algebra. -/
noncomputable abbrev zeroConst : SimplicialModuleTuple k :=
  constTuple A 1 fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)

/-- The zero map of modules over an algebra. -/
def zeroMultilinear {R : DGAlgCat.{u} k} {p : ℕ} (M : Fin p → DGModule R) (S : Finset (Fin p))
    (N : DGModule R) : MultilinearMap (𝟙 R) M S N where
  toFun _ := 0
  mem' _ := zero_mem _
  congr' _ := rfl
  map_add' _ _ _ _ _ _ _ := (add_zero _).symm
  map_smul' _ _ _ _ _ := by rw [smul_zero, smul_zero]
  d_apply' _ := by simp

/-- The zero map between constant tuples of one module. -/
noncomputable def zeroMap (M N : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) :
    constTuple A 1 (fun _ => M) ⟶ constTuple A 1 (fun _ => N) :=
  ObjectProperty.homMk ((Functor.const SimplexCategoryᵒᵖ).map
    { algHom := 𝟙 (CommDGAlgCat.ofAlgebra k A)
      indexHom := 𝟙 _
      maps := fun _ => zeroMultilinear _ _ _ })

/-- A face map takes each position to the same position. -/
theorem position_mem_fibre (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) {p q : ℕ}
    (f : op (⦋p⦌ : SimplexCategory) ⟶ op ⦋q⦌) :
    X.position a p ∈ Koszul.fibre (X.obj.map f).indexHom (X.position a q) := by
  obtain ⟨h, hf⟩ := X.property.2.1 f
  have key : ∀ {m m' : InfinityCat.FinPtd.{u}} (h : m = m') (i : Fin m.card),
      (eqToHom h) i = some (Fin.cast (congrArg InfinityCat.FinPtd.card h) i) := by
    rintro m _ rfl i
    rfl
  rw [Koszul.mem_fibre, hf, key h]
  rfl

/-- A multilinear map with one input takes zero to zero. -/
theorem single_zero {R S : DGAlgCat.{u} k} {φ : R ⟶ S} {p : ℕ} {M : Fin p → DGModule R}
    {T : Finset (Fin p)} {N : DGModule S} (g : MultilinearMap φ M T N) {a : Fin p} (ha : a ∈ T)
    (n : ℤ) (h : (0 : (M a).carrier) ∈ (M a).deg n) : g.single a n 0 h = 0 :=
  (g.inSlot ha (fun b => (M b).zeroHomog) n).map_zero

/-- The zero chain has boundary zero. -/
theorem boundary_zero (X : SimplicialModuleTuple k) {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
    {n : ℤ} (O : X.TotalChain a n) (hO : ∀ p, O.1 p = 0) (p : ℕ) : O.boundary p = 0 := by
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_) (by simp [hO])).trans (add_zero _)
  have h : ∀ (u : (X.levelModule a (p + 1)).carrier) (hu : u ∈ _), u = 0 →
      ((X.obj.map (SimplexCategory.δ i).op).maps (X.position a p)).single (X.position a (p + 1))
        (n - (p + 1 : ℕ)) u hu = 0 := fun u hu e => by
    subst e
    exact single_zero _ (position_mem_fibre X a _) _ _
  rw [h _ _ (hO _), smul_zero]

/-- The projection to one input takes an element at that input to itself. -/
theorem single_proj {R : DGAlgCat.{u} k} {p : ℕ} (M : Fin p → DGModule R) (a : Fin p)
    (T : Finset (Fin p)) (hT : T = {a}) (n : ℤ) (v : (M a).carrier) (hv : v ∈ (M a).deg n) :
    (DerivedGeometry.MultilinearMap.proj M a T hT).single a n v hv = v := by
  simp [DerivedGeometry.MultilinearMap.single, DerivedGeometry.MultilinearMap.proj]

/-- The identity is a total quasi-isomorphism. -/
theorem isTotalQuasiIso_id (X : SimplicialModuleTuple k) : IsTotalQuasiIso (𝟙 X) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 (X.obj.obj (op ⦋0⦌)).index)), fun a b h n => ?_⟩
  obtain rfl : a = b := Option.some_injective _ h
  have key : ∀ {m : ℤ} (x : X.TotalChain a m) (p : ℕ), x.image (𝟙 X) a p = x.1 p := fun x p => by
    exact single_proj (R := (X.obj.obj (op ⦋p⦌)).alg.obj) (X.obj.obj (op ⦋p⦌)).obj
      (X.position a p) _ (ModuleTuple.fibre_id _) _ _ _
  let O : X.TotalChain a (n + 1) := ⟨fun _ => 0, fun _ => zero_mem _, 0, fun _ _ => rfl⟩
  have hO : ∀ p, O.boundary p = 0 := boundary_zero X O fun _ => rfl
  exact ⟨fun y hy => ⟨y, hy, O, fun p => by rw [hO, key, sub_self]⟩,
    fun x _ ⟨z, hz⟩ => ⟨z, fun p => (hz p).trans (key x p)⟩⟩

/-- Over a dg algebra with zero differential, a free module on cycles has no differential. -/
theorem extendD_zero {R : DGAlgCat.{u} k} (hR : ∀ r, R.d r = 0) {ι : Type u}
    (x : ι →₀ R.carrier) : SemifreeModule.extendD R (fun _ : ι => (0 : ι →₀ R.carrier)) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero, hR, Finsupp.single_zero]

/-- A free module on cycles over an algebra in degree zero has no differential. -/
theorem free_d {ι : Type u} (deg : ι → ℤ)
    (x : (SemifreeModule.free (CommDGAlgCat.ofAlgebra k A).obj deg).toDGModule.carrier) :
    (SemifreeModule.free (CommDGAlgCat.ofAlgebra k A).obj deg).toDGModule.d x = 0 :=
  extendD_zero (R := (CommDGAlgCat.ofAlgebra k A).obj) (fun _ => rfl) (ι := ι) x

/-- The one position of a constant tuple of one module. -/
abbrev only (M : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) :
    Fin ((constTuple A 1 fun _ => M).obj.obj (op ⦋0⦌)).index.card :=
  (0 : Fin 1)

/-- An alternating sum of two equal terms cancels. -/
theorem alternating_two {G : Type u} [AddCommGroup G] (f : Fin 2 → G) (d v : G)
    (h₀ : f 0 = v) (h₁ : f 1 = v) :
    (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • f i) + ((-1 : ℤ) ^ 0) • d = d := by
  simp [Fin.sum_univ_two, h₀, h₁]

/-- A signed sum of zeros is zero. -/
theorem alternating_zero {G : Type u} [AddCommGroup G] {m : ℕ} (f : Fin m → G) (d : G) (c : ℤ)
    (h : ∀ i, f i = 0) (hd : d = 0) :
    (∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • f i) + c • d = 0 := by
  simp [h, hd]

/-- On a constant tuple the component at level zero of a boundary is the differential alone: the
two faces cancel. -/
theorem boundary_const_zero (M : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) {n : ℤ}
    (z : (constTuple A 1 fun _ => M).TotalChain (only A M) n) :
    z.boundary 0 = M.toDGModule.d (z.1 0) :=
  alternating_two
    (G := ((constTuple A 1 fun _ => M).levelModule (only A M) 0).carrier) _ _ (z.1 1 :)
    (single_proj (fun _ : Fin 1 => M.toDGModule) _ _ (ModuleTuple.fibre_id.{u} _) _ _ _)
    (single_proj (fun _ : Fin 1 => M.toDGModule) _ _ (ModuleTuple.fibre_id.{u} _) _ _ _)

/-- The unit over an algebra. -/
noncomputable abbrev unit : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj :=
  SemifreeModule.unit _

/-- The generator of the unit at level zero and nothing elsewhere. -/
noncomputable def generatorAt (p : ℕ) : (unit (k := k) A).toDGModule.carrier :=
  Nat.casesOn p ((unit (k := k) A).gen PUnit.unit).val fun _ => 0

/-- The generator has degree zero. -/
theorem generatorAt_mem (p : ℕ) :
    generatorAt (k := k) A p ∈ (unit (k := k) A).toDGModule.deg (0 - (p : ℤ)) := by
  cases p with
  | zero => exact ((unit (k := k) A).gen PUnit.unit).mem
  | succ q => exact zero_mem _

/-- The generator of the unit at level zero, as a chain of degree zero. -/
noncomputable def unitChain : (unitConst (k := k) A).TotalChain (only A (unit A)) 0 :=
  ⟨generatorAt A, generatorAt_mem A, 1, fun p hp => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rfl⟩

/-- The generator is a cycle. -/
theorem unitChain_boundary (p : ℕ) : (unitChain (k := k) A).boundary p = 0 :=
  alternating_zero (G := ((unitConst (k := k) A).levelModule (only A (unit A)) p).carrier) _ _ _
    (fun _ => single_zero _ (position_mem_fibre _ _ _) _ _)
    (free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) _)

/-- For a nonzero algebra the generator of the unit is not a boundary. -/
theorem unitChain_ne_boundary [Nontrivial A]
    (z : (unitConst (k := k) A).TotalChain (only A (unit A)) 1) :
    z.boundary 0 ≠ (unitChain (k := k) A).1 0 := by
  intro h
  have h' : (0 : PUnit.{u + 1} →₀ A) = Finsupp.single PUnit.unit 1 :=
    ((free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) (z.1 0)).symm.trans
      (boundary_const_zero A _ z).symm).trans h
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := A)) h'.symm

/-- For a nonzero algebra the zero endomorphism of the unit is not a total quasi-isomorphism. -/
theorem not_isTotalQuasiIso_zeroMap [Nontrivial A] :
    ¬ IsTotalQuasiIso (zeroMap (k := k) A (unit A) (unit A)) := by
  intro h
  obtain ⟨x, -, z, hz⟩ :=
    (h.2 (only A (unit A)) (only A (unit A)) rfl 0).1 (unitChain A) (unitChain_boundary A)
  have h' : (0 : PUnit.{u + 1} →₀ A) = 0 - Finsupp.single PUnit.unit 1 :=
    ((free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) (z.1 0)).symm.trans
      (boundary_const_zero A _ z).symm).trans (hz 0)
  rw [zero_sub, eq_comm, neg_eq_zero] at h'
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := A)) h'

/-- For a nonzero algebra the map of the unit to the zero module is not a total
quasi-isomorphism, although every cycle of the target is zero. -/
theorem not_isTotalQuasiIso_toZero [Nontrivial A] :
    ¬ IsTotalQuasiIso (zeroMap (k := k) A (unit A)
      (SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim))) := by
  intro h
  obtain ⟨w, hw⟩ := (h.2 (only A (unit A)) (only A _) rfl 0).2 (unitChain A)
    (unitChain_boundary A) ⟨⟨fun _ => 0, fun _ => zero_mem _, 0, fun _ _ => rfl⟩,
      fun p => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ A))) _ _⟩
  exact unitChain_ne_boundary A w (hw 0)

/-- Over a nonzero ring some chain of degree zero has a nonzero image at level zero under the
identity. -/
theorem exists_chain_ne_zero [Nontrivial k] :
    ∃ (X : SimplicialModuleTuple k) (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)
      (x : X.TotalChain a 0), x.image (𝟙 X) a 0 ≠ 0 :=
  ⟨unitConst k, only k (unit k), unitChain k, fun h => Finsupp.single_ne_zero.2 (one_ne_zero (α := k))
    ((single_proj ((unitConst (k := k) k).obj.obj (op ⦋0⦌)).obj _ _
      (ModuleTuple.fibre_id.{u} _) _ _ _).symm.trans h :
      (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ k) = 0)⟩

/-- The differential of the cone on the generator. -/
noncomputable def coneDifferential :
    ULift.{u} Bool → (ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :=
  fun i => if i.down then Finsupp.single ⟨false⟩ 1 else 0

/-- The cone of the identity of the unit: generators `e₀` and `e₁` with `d e₁ = e₀`. -/
noncomputable def cone : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj where
  basis := ULift.{u} Bool
  degree i := if i.down then 1 else 0
  rank i := if i.down then 1 else 0
  differential := coneDifferential A
  differential_mem i j := by
    classical
    rcases i with ⟨_ | _⟩
    · simp [coneDifferential]
    · rcases j with ⟨_ | _⟩ <;> simp [coneDifferential, CommDGAlgCat.degreeZeroDeg]
  rank_lt i j h := by
    classical
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> simp_all [coneDifferential]
  differential_sq i := by
    rcases i with ⟨_ | _⟩
    · simp [coneDifferential]
    · refine (congrArg _ (show coneDifferential (k := k) A ⟨true⟩ = Finsupp.single ⟨false⟩ 1 from
        if_pos rfl)).trans ((SemifreeModule.extendD_single _ _ _).trans ?_)
      simp [coneDifferential]

/-- The contracting homotopy of the cone. -/
noncomputable def contraction :
    (ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) →+
      (ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :=
  (Finsupp.singleAddHom ⟨true⟩).comp (Finsupp.applyAddHom ⟨false⟩)

/-- The homotopy contracts the cone, on combinations of its generators. -/
theorem contraction_extendD (x : ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :
    SemifreeModule.extendD _ (coneDifferential A) (contraction A x) +
      contraction A (SemifreeModule.extendD _ (coneDifferential A) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  | single i c =>
    have hs : ∀ (j : ULift.{u} Bool) (b : (CommDGAlgCat.ofAlgebra k A).obj.carrier),
        SemifreeModule.extendD _ (coneDifferential A) (Finsupp.single j b) =
          b • coneDifferential A j := fun j b => by
      refine (SemifreeModule.extendD_single _ j b).trans ?_
      rw [Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) b)]
      simp
    show SemifreeModule.extendD _ (coneDifferential A) (Finsupp.single ⟨true⟩
        (Finsupp.single i c ⟨false⟩)) + Finsupp.single ⟨true⟩
          (SemifreeModule.extendD _ (coneDifferential A) (Finsupp.single i c) ⟨false⟩) = _
    rw [hs, hs]
    rcases i with ⟨_ | _⟩ <;> simp [coneDifferential]

/-- The contracting homotopy of the cone, on its dg module. -/
noncomputable abbrev coneHomotopy :
    (cone (k := k) A).toDGModule.carrier →+ (cone (k := k) A).toDGModule.carrier :=
  contraction A

/-- The homotopy contracts the cone. -/
theorem contraction_spec (x : (cone (k := k) A).toDGModule.carrier) :
    (cone (k := k) A).toDGModule.d (coneHomotopy A x) +
      coneHomotopy A ((cone (k := k) A).toDGModule.d x) = x :=
  contraction_extendD A x

/-- The alternating sum of a constant family is a multiple of its value. -/
theorem alternating_const {G : Type u} [AddCommGroup G] {m : ℕ} (f : Fin m → G) (v d : G) (c : ℤ)
    (h : ∀ i, f i = v) :
    (∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • f i) + c • d =
      (∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ))) • v + c • d := by
  simp [h, Finset.sum_smul]

/-- The boundary on a constant tuple: a multiple of the next level, plus the signed
differential. -/
theorem boundary_const (M : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) {n : ℤ}
    (z : (constTuple A 1 fun _ => M).TotalChain (only A M) n) (p : ℕ) :
    z.boundary p = (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ))) •
      (show M.toDGModule.carrier from z.1 (p + 1)) +
      ((-1 : ℤ) ^ p) • M.toDGModule.d (z.1 p) :=
  alternating_const
    (G := ((constTuple A 1 fun _ => M).levelModule (only A M) p).carrier) _ (z.1 (p + 1) :) _ _
    fun _ => single_proj (fun _ : Fin 1 => M.toDGModule) _ _ (ModuleTuple.fibre_id.{u} _) _ _ _

/-- The map of the zero module to the contractible cone is a total quasi-isomorphism. -/
theorem isTotalQuasiIso_toCone :
    IsTotalQuasiIso (zeroMap (k := k) A
      (SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)) (cone A)) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 (InfinityCat.FinPtd.of.{u} 1))), fun a b _ n => ?_⟩
  obtain rfl : a = only A _ := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : b = only A _ := Subsingleton.elim (α := Fin 1) _ _
  let O : ∀ m : ℤ, (constTuple (k := k) A 1
      fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)).TotalChain (only A _) m :=
    fun m => ⟨fun _ => 0, fun _ => zero_mem _, 0, fun _ _ => rfl⟩
  refine ⟨fun y hy => ⟨O n, boundary_zero _ _ fun _ => rfl, ?_⟩,
    fun x _ _ => ⟨O (n + 1), fun p =>
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ A))) _ _⟩⟩
  let v : ℕ → (cone (k := k) A).toDGModule.carrier := fun p => y.1 p
  let w : ℕ → (cone (k := k) A).toDGModule.carrier := fun p =>
    -(((-1 : ℤ) ^ p) • coneHomotopy A (v p))
  have hw : ∀ p : ℕ, w p ∈ (cone (k := k) A).toDGModule.deg (n + 1 - (p : ℤ)) := fun p => by
    refine neg_mem (zsmul_mem (SemifreeModule.single_mem (cone (k := k) A) (i := ⟨true⟩)
      ((show v p ∈ (cone (k := k) A).toDGModule.deg (n - (p : ℤ)) from y.2.1 p) ⟨false⟩) ?_) _)
    simp [cone]
    ring
  obtain ⟨N, hN⟩ := y.2.2
  refine ⟨⟨w, hw, N, fun p hp => ?_⟩, fun p => ?_⟩
  · have e : v p = 0 := hN p hp
    show w p = 0
    simp only [w, e, map_zero, smul_zero, neg_zero]
  · have hc := (boundary_const A (cone A) y p).symm.trans (hy p)
    refine (boundary_const A (cone A) _ p).trans ?_
    show _ = (0 : (cone (k := k) A).toDGModule.carrier) - v p
    have key : ∀ {G : Type u} [AddCommGroup G] (d s : G →+ G) (c : ℤ) (a b : G) (q : ℕ),
        c • b + ((-1 : ℤ) ^ q) • d a = 0 → d (s a) + s (d a) = a →
        c • -(((-1 : ℤ) ^ (q + 1)) • s b) + ((-1 : ℤ) ^ q) • d (-(((-1 : ℤ) ^ q) • s a)) = 0 - a := by
      intro G _ d s c a b q h₁ h₂
      have h₁' : c • s b = -(((-1 : ℤ) ^ q) • s (d a)) := by
        rw [← map_zsmul, ← map_zsmul, ← map_neg, eq_neg_of_add_eq_zero_left h₁]
      have hsq : ((-1 : ℤ) ^ q) * ((-1 : ℤ) ^ q) = 1 := by rw [← mul_pow]; simp
      rw [pow_succ, mul_neg_one, neg_smul, neg_neg, map_neg, map_zsmul, smul_comm c, h₁', smul_neg,
        smul_neg, smul_smul, smul_smul, hsq, one_smul, one_smul, zero_sub]
      conv_rhs => rw [← h₂]
      abel
    exact key (cone (k := k) A).toDGModule.d (coneHomotopy A) _ (v p) (v (p + 1)) p hc
      (contraction_spec A (v p))

/-- A map of algebras as a map of the algebras in degree zero. -/
noncomputable def degreeZeroMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    CommDGAlgCat.ofAlgebra k A ⟶ CommDGAlgCat.ofAlgebra k B :=
  ObjectProperty.homMk
    { toAlgHom := φ.hom
      map_mem := fun {n x} hx => by
        rcases eq_or_ne n 0 with rfl | hn
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun _ => map_zero _ }

/-- The coefficient map between units along a map of algebras. -/
noncomputable def unitMap {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (unit (k := k) A).toDGModule.carrier →+ (unit (k := k) B).toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom φ.hom.toRingHom.toAddMonoidHom

/-- An algebra with `n` copies of itself, as a functor to the operator category. -/
noncomputable def unitTuples (n : ℕ) : CommAlgCat.{u} k ⥤ ModuleTuple.{u} k where
  obj A := ⟨CommDGAlgCat.ofAlgebra k A, InfinityCat.FinPtd.of n, fun _ => (unit A).toDGModule⟩
  map {A B} φ :=
    { algHom := degreeZeroMap φ
      indexHom := 𝟙 _
      maps := fun a => MultilinearMap.ofSemilinear (degreeZeroMap φ).hom
        (fun _ : Fin n => (unit (k := k) A).toDGModule) a (ModuleTuple.fibre_id a)
        ((unit (k := k) B).toDGModule) (unitMap φ)
        (fun hx i => (degreeZeroMap φ).hom.map_mem (hx i))
        (fun r x => Finsupp.ext fun i => map_mul φ.hom r (DFunLike.coe (F := PUnit.{u + 1} →₀ A) x i))
        (fun x => (congrArg (unitMap φ) (free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) x)).trans
          ((map_zero _).trans (free_d B (fun _ : PUnit.{u + 1} => (0 : ℤ)) _).symm)) }
  map_id A := by
    refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
    exact Finsupp.ext fun _ => rfl
  map_comp {A B C} f g := by
    refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
    change unitMap (f ≫ g) (x a).val =
      (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • unitMap g (unitMap f (x a).val)
    rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · exact Finsupp.ext fun _ => rfl
    · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
      obtain rfl : b = i := Option.some_injective _ hi
      obtain rfl : c = i' := Option.some_injective _ hi'
      exact lt_asymm hbc h

/-- Every simplicial algebra with `n` copies of itself is a simplicial module tuple. -/
noncomputable def unitSimplicialTuples (n : ℕ) :
    SimplicialObject (CommAlgCat.{u} k) ⥤ SimplicialModuleTuple k :=
  ObjectProperty.lift _ ((SimplicialObject.whiskering _ _).obj (unitTuples n)) fun _ =>
    ⟨fun _ _ hi => if_neg hi, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨unit _, rfl⟩⟩

/-- The units form a section: they lie over the simplicial algebra itself, and so does the map of
units over a map of algebras. -/
theorem unitSimplicialTuples_toSimplicialAlgebra (n : ℕ) :
    unitSimplicialTuples n ⋙ toSimplicialAlgebra k = 𝟭 (SimplicialObject (CommAlgCat.{u} k)) :=
  rfl

/-- Every simplicial algebra carries tuples of every length lying exactly over it. -/
theorem exists_tuple_over (B : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ) :
    ∃ X : SimplicialModuleTuple k, (toSimplicialAlgebra k).obj X = B ∧
      ((toPositions k).obj X).card = n :=
  ⟨(unitSimplicialTuples n).obj B, rfl, rfl⟩

/-- The units as a section of the family over simplicial algebras, at every length. -/
noncomputable def unitSection (n : ℕ) :
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
  nerveMap (unitSimplicialTuples n) ≫ InfinityCat.relativeLocalization.unit _ _

/-- The section of units lies over every simplicial algebra and every map of them, with constant
length. -/
theorem unitSection_proj (n : ℕ) :
    unitSection (k := k) n ≫ simplicialModuleFamilyProj k =
      lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{u + 1} n)) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (unitSimplicialTuples n) ≫ ·) unit_proj).trans ?_)
  rw [proj, comp_lift]
  congr 1

/-- The map of the zero module to the unit of a nonzero algebra is not a total
quasi-isomorphism. -/
theorem not_isTotalQuasiIso_fromZero [Nontrivial A] :
    ¬ IsTotalQuasiIso (zeroMap (k := k) A
      (SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)) (unit A)) := by
  intro h
  obtain ⟨x, -, z, hz⟩ :=
    (h.2 (only A _) (only A (unit A)) rfl 0).1 (unitChain A) (unitChain_boundary A)
  have h' : (0 : PUnit.{u + 1} →₀ A) = 0 - Finsupp.single PUnit.unit 1 :=
    ((free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) (z.1 0)).symm.trans
      (boundary_const_zero A _ z).symm).trans (hz 0)
  rw [zero_sub, eq_comm, neg_eq_zero] at h'
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := A)) h'

/-- For a nonzero algebra the zero endomorphism of the unit is not among the edges that the family
inverts. -/
theorem zeroEdge_not_mem [Nontrivial A] :
    (ComposableArrows.mk₁ (zeroMap (k := k) A (unit A) (unit A)) :
      (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) _⦋1⦌) ∉ quasiIsoEdges k :=
  fun h => not_isTotalQuasiIso_zeroMap A h

section Lifts

open DerivedGeometry.Koszul InfinityCat

/-- A map of units along a map of algebras is a coCartesian lift. -/
theorem isLevelLift_unitTuples (n : ℕ) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    ModuleTuple.IsLevelLift ((unitTuples (k := k) n).map φ) := by
  refine ModuleTuple.isLevelLift_of_generators
    (fun _ : Fin n => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
    (fun _ : Fin n => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k B).obj) _
    (fun j => ⟨fun _ _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩)
    fun j b => ?_
  refine DGModule.Homog.ext ?_ ?_
  · change ∑ a ∈ fibre ((unitTuples (k := k) n).map φ).indexHom j, DGModule.Homog.degree
      (genTuple (M := fun _ : Fin n => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
        (fun _ => PUnit.unit) a) = (0 : ℤ)
    refine Finset.sum_eq_zero fun a ha => ?_
    exact congrArg DGModule.Homog.degree (genTuple_of_mem (k := k)
      (M := fun _ : Fin n => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj) _ ha)
  · refine (congrArg (fun g => unitMap (k := k) φ g.val) (genTuple_of_mem
      (M := fun _ : Fin n => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj) _
      (a := j) (mem_fibre.2 rfl))).trans ?_
    exact (Finsupp.mapRange_single (hf := map_zero _)).trans (congrArg _ (map_one φ.hom))

/-- A map of units over a map of simplicial algebras is strongly coCartesian. -/
theorem isStronglyCocartesian_unitSimplicialTuples (n : ℕ)
    {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B) :
    (base k).IsStronglyCocartesian ((base k).map ((unitSimplicialTuples n).map φ))
      ((unitSimplicialTuples n).map φ) :=
  isStronglyCocartesian_of_levelwise _ fun m => isLevelLift_unitTuples n (φ.app m)

/-- The section of units sends every map of simplicial algebras to a coCartesian edge: base change
carries the units to the units. -/
theorem isCoCartesianEdge_unitSection (n : ℕ)
    (e : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k) ((unitSection (k := k) n).app _ e) := by
  obtain ⟨A, B, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have h : (unitSection (k := k) n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((unitSimplicialTuples n).map φ)) :=
    congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := unitSimplicialTuples n) φ)
  rw [h]
  refine RelativeLocalization.isCoCartesianEdge_unit
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k)
    (nerveMap_base_comp k) (quasiIsoEdges k) (nerveEdges_verticalQuasiIso_iff k) _
    (isStronglyCocartesian_unitSimplicialTuples n φ)

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The coefficient of an element of the unit over an algebra. -/
noncomputable def unitCoeff (x : (unit (k := k) A).toDGModule.Homog) : A :=
  (show PUnit.{u + 1} →₀ A from x.val) PUnit.unit

/-- Multiplication, as a map with two inputs from the unit over an algebra to itself. -/
noncomputable def unitProduct :
    MultilinearMap (InducedCategory.Hom.hom
        (𝟙 (CommDGAlgCat.ofAlgebra k A) : CommDGAlgCat.ofAlgebra k A ⟶ CommDGAlgCat.ofAlgebra k A))
      (fun _ : Fin 2 => (unit (k := k) A).toDGModule) Finset.univ
      (unit (k := k) A).toDGModule where
  toFun x := Finsupp.single PUnit.unit (unitCoeff A (x 0) * unitCoeff A (x 1))
  mem' x := (unit (k := k) A).single_mem (m := ∑ a, (x a).degree)
    (SetLike.GradedMul.mul_mem (show unitCoeff A (x 0) ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg (x 0).degree from
      (sub_zero (x 0).degree) ▸ (x 0).mem PUnit.unit)
      (show unitCoeff A (x 1) ∈ (CommDGAlgCat.ofAlgebra k A).obj.deg (x 1).degree from
      (sub_zero (x 1).degree) ▸ (x 1).mem PUnit.unit) |>
        fun h => (Fin.sum_univ_two fun a => (x a).degree) ▸ h) (add_zero _)
  congr' h := by rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  map_add' {a} _ x n u v hu hv := by
    refine Eq.trans (congrArg (Finsupp.single PUnit.unit) ?_) (Finsupp.single_add _ _ _)
    fin_cases a
    · simp [unitCoeff, DGModule.slot]; exact add_mul (R := A) _ _ _
    · simp [unitCoeff, DGModule.slot]; exact mul_add (R := A) _ _ _
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      refine Eq.trans ?_ ((Finsupp.smul_single (R := A) (M := A) r PUnit.unit _).symm)
      refine congrArg (Finsupp.single PUnit.unit) ?_
      fin_cases a
      · simp [unitCoeff, DGModule.slot]; exact mul_assoc (r : A) _ _
      · simp [unitCoeff, DGModule.slot]; exact mul_left_comm (unitCoeff A (x 0)) (r : A) _
    · have h0 : (r : A) = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he hr
      have hz : unitCoeff A ((x a).smul r hr) = 0 := by
        show (r : A) * _ = 0
        rw [h0, zero_mul]
      refine Eq.trans (Eq.trans (congrArg (Finsupp.single PUnit.unit) (show _ = (0 : A) from ?_))
        (Finsupp.single_zero _)) (Finsupp.ext fun i => ?_).symm
      · fin_cases a <;> simp_all [DGModule.slot]
      · refine Eq.trans (congrArg (((e * Koszul.before Finset.univ a fun b => (x b).degree).negOnePow : ℤ) • ·)
          (show (r : A) * _ = (0 : A) by rw [h0, zero_mul])) ?_
        exact smul_zero _
  d_apply' x := by
    refine (free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) _).trans (Finset.sum_eq_zero fun a _ => ?_).symm
    have hz : unitCoeff A (x a).boundary = 0 := by
      show (show PUnit.{u + 1} →₀ A from (unit (k := k) A).toDGModule.d (x a).val) PUnit.unit = 0
      exact congrArg (fun y : PUnit.{u + 1} →₀ A => y PUnit.unit)
        (free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) (x a).val)
    have h0 : unitCoeff A (DGModule.slot x a (x a).boundary 0) *
        unitCoeff A (DGModule.slot x a (x a).boundary 1) = 0 := by
      fin_cases a <;> simp_all [DGModule.slot]
    refine (congrArg (fun t => ((Koszul.before Finset.univ a fun b => (x b).degree).negOnePow : ℤ) •
      (Finsupp.single PUnit.unit t : PUnit.{u + 1} →₀ A)) h0).trans ?_
    rw [Finsupp.single_zero, smul_zero]
    rfl

/-- The multiplication of two copies of the unit, over the fold of two positions. -/
noncomputable def unitProductMap :
    (⟨CommDGAlgCat.ofAlgebra k A, InfinityCat.FinPtd.of.{u} 2, fun _ => (unit A).toDGModule⟩ :
        ModuleTuple.{u} k) ⟶
      ⟨CommDGAlgCat.ofAlgebra k A, InfinityCat.FinPtd.of.{u} 1, fun _ => (unit A).toDGModule⟩ :=
  { algHom := 𝟙 _
    indexHom := fun _ : Fin 2 => some (0 : Fin 1)
    maps := fun j => cast (congrArg (fun S => MultilinearMap _ _ S _) (Finset.ext fun _ =>
      iff_of_true (Finset.mem_univ _)
        (Koszul.mem_fibre.2 (congrArg some (Subsingleton.elim (α := Fin 1) _ j)))))
      (unitProduct (k := k) A) }

/-- The multiplication of the constant unit tuples. -/
noncomputable def unitProductConst :
    constTuple (k := k) A 2 (fun _ => unit A) ⟶ constTuple A 1 (fun _ => unit A) :=
  ObjectProperty.homMk ((Functor.const SimplexCategoryᵒᵖ).map (unitProductMap A))

/-- A map with inputs moved along an equality of sets has the same values. -/
theorem cast_toFun {R S : DGAlgCat.{u} k} {φ : R ⟶ S} {p : ℕ}
    {M : Fin p → DGModule R} {T T' : Finset (Fin p)} {N : DGModule S} (h : T = T')
    (g : MultilinearMap φ M T N) (x : ∀ a, (M a).Homog) :
    (cast (congrArg (fun U => MultilinearMap φ M U N) h) g).toFun x = g.toFun x := by
  subst h
  rfl

/-- The tensor product over an algebra of two units is the unit. -/
theorem isCoCartesianEdge_unitProduct :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (unitProductConst (k := k) A))) := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  refine RelativeLocalization.isCoCartesianEdge_unit
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k) _ (isStronglyCocartesian_of_levelwise _ fun m => ?_)
  change ModuleTuple.IsLevelLift (unitProductMap A)
  refine ModuleTuple.isLevelLift_of_generators
    (fun _ : Fin 2 => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
    (fun _ : Fin 1 => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj) _
    (fun j => ⟨fun _ _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩)
    fun j b => ?_
  have hg : ∀ a : Fin 2, genTuple (M := fun _ : Fin 2 =>
      SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
      (S := Koszul.fibre (unitProductMap (k := k) A).indexHom j) (fun _ => PUnit.unit) a =
      (unit (k := k) A).gen PUnit.unit := fun a => genTuple_of_mem
        (M := fun _ : Fin 2 => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
        (fun _ => PUnit.unit) (a := a) (Koszul.mem_fibre.2
        (congrArg some (Subsingleton.elim (α := Fin 1) _ j)))
  refine DGModule.Homog.ext ?_ ?_
  · change ∑ a ∈ Koszul.fibre (unitProductMap (k := k) A).indexHom j, DGModule.Homog.degree
      (genTuple (M := fun _ : Fin 2 => SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj)
        (fun _ => PUnit.unit) a) = (0 : ℤ)
    exact Finset.sum_eq_zero fun a _ => congrArg DGModule.Homog.degree (hg a)
  · refine (cast_toFun (T := Finset.univ) (T' := Koszul.fibre (unitProductMap (k := k) A).indexHom j)
      (Finset.ext fun a => iff_of_true (Finset.mem_univ _)
        (Koszul.mem_fibre.2 (congrArg some (Subsingleton.elim (α := Fin 1) _ j))))
      (unitProduct A) _).trans ?_
    refine (congrArg₂ (fun p q => Finsupp.single PUnit.unit (unitCoeff A p * unitCoeff A q))
      (hg 0) (hg 1)).trans ?_
    have h1 : unitCoeff A ((unit (k := k) A).gen PUnit.unit) = 1 := Finsupp.single_eq_same
    rw [h1, one_mul]
    rfl

end Lifts

section Fibres

open InfinityCat

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The unit and the zero module of a nonzero algebra are two inequivalent objects of the fibre of
the family over the algebra and one position. -/
theorem exists_unit_not_equivalent_zero [Nontrivial A] :
    ∃ (x y : (InfinityCat.fibre (simplicialModuleFamilyProj k) ((proj k).app (op ⦋0⦌)
        (nerveEquiv.symm (unitConst (k := k) A))) : SSet.{u + 1}) _⦋0⦌),
      x.1 = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)
        (nerveEquiv.symm (unitConst (k := k) A)) ∧
      y.1 = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)
        (nerveEquiv.symm (zeroConst (k := k) A)) ∧
      ∀ g : SSet.Edge x y, ¬ InfinityCat.IsInvertibleEdge g := by
  let i := (base k).obj (unitConst (k := k) A)
  let X : (base k).Fiber i := ⟨unitConst A, rfl⟩
  let Y : (base k).Fiber i := ⟨zeroConst A, rfl⟩
  let j : Fin i.2.card := (0 : Fin 1)
  have hmem : ∀ Z : SimplicialModuleTuple k, (base k).obj Z = i →
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌) (nerveEquiv.symm Z) ∈
        (InfinityCat.fibre (simplicialModuleFamilyProj k) ((proj k).app (op ⦋0⦌)
          (nerveEquiv.symm (unitConst (k := k) A)))).obj (op ⦋0⦌) := fun Z hZ => by
    refine (InfinityCat.vertex_mem_fibre_iff _ _ _).2
      ((congrArg (fun t => t.app (op ⦋0⦌) (nerveEquiv.symm Z)) unit_proj).trans ?_)
    rw [← nerveMap_base_comp]
    refine congrArg ((nerveBase k).app (op ⦋0⦌)) (ComposableArrows.ext₀ hZ)
  refine ⟨⟨_, hmem (unitConst A) rfl⟩, ⟨_, hmem (zeroConst A) rfl⟩, rfl, rfl, ?_⟩
  have hbase : (proj k).app (op ⦋0⦌) (nerveEquiv.symm (unitConst (k := k) A)) =
      (nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ i) := by
    rw [← nerveMap_base_comp]
    exact congrArg ((nerveBase k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  generalize hmem = hmem'
  revert hmem'
  rw [hbase]
  intro hmem' g hg
  obtain ⟨e⟩ :=
    nonempty_iso_fibreHomology i j (isStableVertical_verticalQuasiIso k) X Y rfl rfl g hg
  let a := fibrePosition i j X
  have hD : (unitConst (k := k) A).totalDifferential a (toTotal (unitChain A)) = 0 :=
    DFinsupp.ext fun p => (boundary_eq_totalMap (unitChain A) p).symm.trans (unitChain_boundary A p)
  have h0 : ∀ v : (fibreHomology i j).obj Y, v = 0 := fun v => by
    induction v using QuotientAddGroup.induction_on with
    | H y =>
      exact congrArg QuotientAddGroup.mk (Subtype.ext (DFinsupp.ext fun p =>
        @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ A))) _ _))
  have hv : (QuotientAddGroup.mk ⟨toTotal (unitChain A), hD⟩ : (fibreHomology i j).obj X) = 0 :=
    (ConcreteCategory.congr_hom e.hom_inv_id _).symm.trans
      ((congrArg e.inv (h0 (e.hom _))).trans (map_zero e.inv.hom))
  obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.1
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hv))
  let w' : (unitConst (k := k) A).Totalization (only A (unit A)) := w
  have hw' : (unitConst (k := k) A).totalDifferential (only A (unit A)) w' =
      toTotal (unitChain A) := hw
  refine unitChain_ne_boundary A (ofTotal 1 w') ?_
  have h1 := (totalPart_totalMap (0 : ℤ) w').symm.trans ((congrArg _ hw').trans
    (totalPart_toTotal (unitChain A)))
  rw [zero_add] at h1
  exact (boundary_eq_totalMap _ 0).trans
    (((congrArg (fun z : (unitConst (k := k) A).Totalization (only A (unit A)) =>
      SimplicialDifferential.totalMap _ _ z 0) (toTotal_ofTotal 1 w')).trans
      (congrArg (fun z : (unitConst (k := k) A).Totalization (only A (unit A)) => z 0) h1)).trans
      (toTotal_apply (unitChain A) 0))

end Fibres

section Twist

open InfinityCat DerivedGeometry.Koszul

/-- The map of units along a map of algebras, times a natural number. -/
noncomputable def scaledUnit {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (c : ℕ) :
    (unitTuples (k := k) 1).obj A ⟶ (unitTuples (k := k) 1).obj B :=
  { algHom := degreeZeroMap φ
    indexHom := 𝟙 _
    maps := fun a => MultilinearMap.ofSemilinear (degreeZeroMap φ).hom
      (fun _ : Fin 1 => (unit (k := k) A).toDGModule) a (ModuleTuple.fibre_id a)
      ((unit (k := k) B).toDGModule) (c • unitMap φ)
      (fun {n x} hx => (((unit (k := k) B).toDGModule.deg n).toAddSubmonoid.nsmul_mem
        (show unitMap φ x ∈ (unit (k := k) B).toDGModule.deg n from
          fun i => (degreeZeroMap φ).hom.map_mem (hx i)) c :))
      (fun r x => Finsupp.ext fun i => by
        change c • φ.hom (r * DFunLike.coe (F := PUnit.{u + 1} →₀ A) x i) =
          φ.hom r * (c • φ.hom (DFunLike.coe (F := PUnit.{u + 1} →₀ A) x i))
        rw [map_mul, mul_smul_comm])
      (fun x => (congrArg (c • unitMap φ) (free_d A (fun _ : PUnit.{u + 1} => (0 : ℤ)) x)).trans
        ((map_zero _).trans (free_d B (fun _ : PUnit.{u + 1} => (0 : ℤ)) _).symm)) }

/-- Multiples of maps of units compose by multiplying. -/
theorem scaledUnit_comp {A B C : CommAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ C) (c d : ℕ) :
    scaledUnit φ c ≫ scaledUnit ψ d = scaledUnit (φ ≫ ψ) (c * d) := by
  refine ModuleTuple.Hom.ext rfl (Category.comp_id _) fun a x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • d • unitMap ψ (c • unitMap φ (x a).val) =
    (c * d) • unitMap (φ ≫ ψ) (x a).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, map_nsmul, smul_smul,
    mul_comm d c]
  · exact congrArg ((c * d) • ·) (Finsupp.ext fun _ => rfl)
  · rintro b - e - ⟨hbe, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : e = i' := Option.some_injective _ hi'
    exact lt_asymm hbe h

/-- The map of units is its first multiple. -/
theorem unitTuples_map_eq_scaledUnit {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (unitTuples (k := k) 1).map φ = scaledUnit φ 1 :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => (one_nsmul _).symm

open Classical in
/-- Whether a ring has characteristic two, as a weight of maps: one when source and target
agree on it, zero otherwise. -/
noncomputable def weight {A B : CommAlgCat.{0} ℤ} (_φ : A ⟶ B) : ℕ :=
  if ((2 : A) = 0 ↔ (2 : B) = 0) then 1 else 0

/-- Weights multiply, as characteristic two passes along maps. -/
theorem weight_comp {A B C : CommAlgCat.{0} ℤ} (φ : A ⟶ B) (ψ : B ⟶ C) :
    weight (φ ≫ ψ) = weight φ * weight ψ := by
  classical
  have h₁ : (2 : A) = 0 → (2 : B) = 0 := fun h => by rw [← map_ofNat φ.hom 2, h, map_zero]
  have h₂ : (2 : B) = 0 → (2 : C) = 0 := fun h => by rw [← map_ofNat ψ.hom 2, h, map_zero]
  unfold weight
  by_cases hA : (2 : A) = 0 <;> by_cases hB : (2 : B) = 0 <;> by_cases hC : (2 : C) = 0 <;>
    simp_all

/-- The units, with the map of units killed where characteristic two appears. -/
noncomputable def twistedTuples : CommAlgCat.{0} ℤ ⥤ ModuleTuple.{0} ℤ where
  obj A := (unitTuples 1).obj A
  map φ := scaledUnit φ (weight φ)
  map_id A := by
    rw [show weight (𝟙 A) = 1 from if_pos Iff.rfl, ← unitTuples_map_eq_scaledUnit]
    exact (unitTuples 1).map_id A
  map_comp φ ψ := by rw [scaledUnit_comp, ← weight_comp]

/-- The twisted units of simplicial rings. -/
noncomputable def twistedSimplicialTuples :
    SimplicialObject (CommAlgCat.{0} ℤ) ⥤ SimplicialModuleTuple ℤ :=
  ObjectProperty.lift _ ((SimplicialObject.whiskering _ _).obj twistedTuples) fun _ =>
    ⟨fun _ _ hi => if_neg hi, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨unit _, rfl⟩⟩

/-- The twisted units as a family of single modules over simplicial rings. -/
noncomputable def twistedSection :
    (nerve (SimplicialObject (CommAlgCat.{0} ℤ)) : SSet.{1}) ⟶ simplicialModuleFamily ℤ :=
  nerveMap twistedSimplicialTuples ≫ relativeLocalization.unit _ _

/-- The twisted units lie over their rings, one over each. -/
theorem twistedSection_proj :
    twistedSection ≫ simplicialModuleFamilyProj ℤ =
      lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{1} 1)) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (nerveMap twistedSimplicialTuples ≫ ·) unit_proj).trans ?_)
  rw [proj, comp_lift]
  congr 1

/-- The map of constant simplicial rings from `ℤ` to `ZMod 2`. -/
noncomputable def modTwo :
    (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of ℤ ℤ) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of ℤ (ZMod 2)) :=
  (Functor.const SimplexCategoryᵒᵖ).map (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2)))

/-- A family of modules over simplicial rings need not be stable under base change: the twisted
units send the reduction of the integers modulo two to an edge that is not coCartesian. -/
theorem not_isCoCartesianEdge_twistedSection :
    ¬ InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj ℤ)
      (twistedSection.app (op ⦋1⦌) (ComposableArrows.mk₁ modTwo)) := by
  intro hz
  let B : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 2)
  let A' := twistedSimplicialTuples.obj
    ((Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of ℤ ℤ))
  let B' := twistedSimplicialTuples.obj ((Functor.const SimplexCategoryᵒᵖ).obj B)
  let U := relativeLocalization.unit (proj ℤ) (quasiIsoEdges ℤ)
  have hid : ∀ {R : CommAlgCat.{0} ℤ}, weight (𝟙 R) = 1 := if_pos Iff.rfl
  let u : A' ⟶ B' := ObjectProperty.homMk
    { app := fun _ => scaledUnit (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2))) 1
      naturality := fun _ _ _ => by
        change scaledUnit (𝟙 _) (weight (𝟙 _)) ≫ scaledUnit _ 1 =
          scaledUnit _ 1 ≫ scaledUnit (𝟙 _) (weight (𝟙 _))
        rw [hid, hid, scaledUnit_comp, scaledUnit_comp, Category.id_comp, Category.comp_id] }
  let h : B' ⟶ B' := ObjectProperty.homMk
    { app := fun _ => scaledUnit (𝟙 B) 0
      naturality := fun _ _ _ => by
        change scaledUnit (𝟙 B) (weight (𝟙 B)) ≫ scaledUnit _ 0 =
          scaledUnit _ 0 ≫ scaledUnit (𝟙 B) (weight (𝟙 B))
        rw [hid, scaledUnit_comp, scaledUnit_comp] }
  have huh : u ≫ h = twistedSimplicialTuples.map modTwo := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
    change scaledUnit _ 1 ≫ scaledUnit _ 0 = scaledUnit _ (weight _)
    rw [scaledUnit_comp]
    refine congrArg₂ scaledUnit (Category.comp_id _) ((mul_zero 1).trans ?_)
    exact (if_neg fun e => (by decide : ¬ (2 : ℤ) = 0) (e.2 (by decide : (2 : ZMod 2) = 0))).symm
  -- the map of units is coCartesian
  have hu : (base ℤ).IsStronglyCocartesian ((base ℤ).map u) u :=
    isStronglyCocartesian_of_levelwise _ fun m => by
      change ModuleTuple.IsLevelLift (scaledUnit _ 1)
      rw [← unitTuples_map_eq_scaledUnit]
      exact isLevelLift_unitTuples 1 _
  have : IsIso (nerveBase ℤ) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have hu' := RelativeLocalization.isCoCartesianEdge_unit
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso ℤ)
    (nerveBase ℤ) (proj ℤ) (nerveMap_base_comp ℤ) (quasiIsoEdges ℤ)
    (nerveEdges_verticalQuasiIso_iff ℤ) u hu
  -- so the zero endomorphism of the units modulo two would be coCartesian
  have : SSet.Quasicategory ((nerve (SimplicialObject (CommAlgCat.{0} ℤ)) : SSet.{1}) ⊗
      InfinityCat.NFin.{1}) := InfinityCat.quasicategory_of_iso (asIso (nerveBase ℤ))
  let t := U.app (op ⦋2⦌) (ComposableArrows.mk₂ u h)
  have hδ₂ : (simplicialModuleFamily ℤ).δ 2 t = U.app (op ⦋1⦌) (ComposableArrows.mk₁ u) :=
    (SSet.δ_naturality_apply U 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq u h))
  have hδ₁ : (simplicialModuleFamily ℤ).δ 1 t =
      twistedSection.app (op ⦋1⦌) (ComposableArrows.mk₁ modTwo) := by
    refine (SSet.δ_naturality_apply U 1 _).symm.trans ?_
    rw [nerve.δ₁_mk₂_eq, huh]
    exact congrArg (U.app (op ⦋1⦌)) (nerveMap_app_mk₁ twistedSimplicialTuples modTwo).symm
  have hδ₀ : (simplicialModuleFamily ℤ).δ 0 t = U.app (op ⦋1⦌) (ComposableArrows.mk₁ h) :=
    (SSet.δ_naturality_apply U 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq u h))
  have : SSet.InnerFibration (simplicialModuleFamilyProj ℤ) := ⟨innerFibration_proj⟩
  have hh : InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj ℤ)
      (U.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) := Eq.mp (congrArg _ hδ₀)
    (IsCoCartesianEdge.second_of_triangle this t (Eq.mpr (congrArg _ hδ₂) hu')
      (Eq.mpr (congrArg _ hδ₁) hz))
  -- hence an isomorphism on homology, although it kills a class that is not a boundary
  let i := (base ℤ).obj B'
  have hh₁ : (base ℤ).map h = 𝟙 i := rfl
  let X : (base ℤ).Fiber i := ⟨B', rfl⟩
  let f : X ⟶ X := ⟨h, IsHomLift.of_fac' (base ℤ) (𝟙 i) h rfl rfl
    (hh₁.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
  have hmem : U.app (op ⦋1⦌) (ComposableArrows.mk₁ h) ∈
      (InfinityCat.fibre (simplicialModuleFamilyProj ℤ)
        ((nerveBase ℤ).app (op ⦋0⦌) (ComposableArrows.mk₀ i))).obj (op ⦋1⦌) := by
    refine ⟨(SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op, ?_⟩
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) unit_proj).symm
    rw [← nerveMap_base_comp]
    refine ((NatTrans.naturality_apply (nerveBase ℤ) _ _).symm.trans
      (congrArg ((nerveBase ℤ).app (op ⦋1⦌)) ?_))
    refine Eq.trans ?_ (nerveMap_app_mk₁ (F := base ℤ) h).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let g : (InfinityCat.fibre (simplicialModuleFamilyProj ℤ)
      ((nerveBase ℤ).app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{1}) _⦋1⦌ := ⟨_, hmem⟩
  obtain ⟨J⟩ := IsCoCartesianEdge.invStruct_fibre (SSet.Edge.mk' g) hh
  have hiso := isIso_map_fibreHomology i (0 : Fin 1) (isStableVertical_verticalQuasiIso ℤ) f
    (g := g) rfl ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  let a := fibrePosition i (0 : Fin 1) X
  let c : B'.TotalChain a 0 := ⟨generatorAt (ZMod 2), generatorAt_mem (ZMod 2), 1, fun p hp => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rfl⟩
  have hc : B'.totalDifferential a (toTotal c) = 0 := DFinsupp.ext fun p =>
    (boundary_eq_totalMap c p).symm.trans (alternating_zero (G := (B'.levelModule a p).carrier)
      _ _ _ (fun _ => single_zero _ (position_mem_fibre _ _ _) _ _)
      (free_d (ZMod 2) (fun _ : PUnit.{1} => (0 : ℤ)) _))
  let v : (fibreHomology i (0 : Fin 1)).obj X := QuotientAddGroup.mk ⟨toTotal c, hc⟩
  have hzero : (fibreHomology i (0 : Fin 1)).map f v = 0 := by
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      (AddMonoidHom.mem_range.2 ⟨0, (map_zero _).trans (DFinsupp.ext fun p => Eq.symm ?_)⟩))
    exact (image_eq_totalHom h (fibre_fibrePosition i (0 : Fin 1) f) c p).symm.trans (zero_nsmul _)
  have hv : v = 0 := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
    (hzero.trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.1
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hv))
  have h1 := (totalPart_totalMap (0 : ℤ) w).symm.trans ((congrArg _ hw).trans (totalPart_toTotal c))
  rw [zero_add] at h1
  let z : B'.TotalChain a 1 := ofTotal 1 w
  have hb : z.boundary 0 = c.1 0 := (boundary_eq_totalMap _ 0).trans
    (((congrArg (fun z : B'.Totalization a => SimplicialDifferential.totalMap _ _ z 0)
      (toTotal_ofTotal 1 w)).trans (congrArg (fun z : B'.Totalization a => z 0) h1)).trans
      (toTotal_apply c 0))
  have hsum : z.boundary 0 = (B'.levelModule a 0).d (z.1 0) :=
    alternating_two (G := (B'.levelModule a 0).carrier) _ _
      ((weight (𝟙 B) • unitMap (𝟙 B)) (z.1 1)) rfl rfl
  have h' : (0 : PUnit.{1} →₀ ZMod 2) = Finsupp.single PUnit.unit 1 :=
    ((free_d (ZMod 2) (fun _ : PUnit.{1} => (0 : ℤ)) (z.1 0)).symm.trans hsum.symm).trans hb
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ZMod 2)) h'.symm

end Twist

section Totalisation

variable (B : SimplicialObject (CommAlgCat.{u} k))

/-- The position of the unit over a simplicial algebra. -/
abbrev unitPosition :
    Fin (((unitSimplicialTuples (k := k) 1).obj B).obj.obj (op ⦋0⦌)).index.card :=
  (0 : Fin 1)

/-- The coefficient at a level of a chain of the unit over a simplicial algebra. -/
noncomputable def chainCoeff {n : ℤ}
    (x : ((unitSimplicialTuples (k := k) 1).obj B).TotalChain (unitPosition B) n) (p : ℕ) :
    B.obj (op ⦋p⦌) :=
  (show PUnit.{u + 1} →₀ B.obj (op ⦋p⦌) from x.1 p) PUnit.unit

/-- A chain of degree `n` of the unit lives at the level `n` alone. -/
theorem chainCoeff_eq_zero {n : ℤ}
    (x : ((unitSimplicialTuples (k := k) 1).obj B).TotalChain (unitPosition B) n) {p : ℕ}
    (hp : (p : ℤ) ≠ n) : chainCoeff B x p = 0 := by
  refine CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (n := n - p - 0) (by omega) ?_
  exact x.2.1 p PUnit.unit

/-- The total complex of the unit over a simplicial algebra is the complex of the algebra with
the alternating sum of the faces. -/
theorem chainCoeff_boundary {n : ℤ}
    (x : ((unitSimplicialTuples (k := k) 1).obj B).TotalChain (unitPosition B) n) (p : ℕ) :
    (show PUnit.{u + 1} →₀ B.obj (op ⦋p⦌) from x.boundary p) PUnit.unit =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • (B.δ i).hom (chainCoeff B x (p + 1)) := by
  let X := (unitSimplicialTuples (k := k) 1).obj B
  let ev : (X.levelModule (unitPosition B) p).carrier →+ B.obj (op ⦋p⦌) :=
    Finsupp.applyAddHom PUnit.unit
  have hd : (X.levelModule (unitPosition B) p).d (x.1 p) = 0 :=
    free_d (B.obj (op ⦋p⦌)) (fun _ : PUnit.{u + 1} => (0 : ℤ)) (x.1 p)
  change ev (x.boundary p) = _
  rw [TotalChain.boundary, map_add, map_zsmul, hd, map_zero, smul_zero, add_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ => (map_zsmul ev _ _).trans (congrArg _ ?_)
  rfl

end Totalisation

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) {n : ℤ} (x : X.TotalChain a n)
    (y : X.TotalChain a (n - 1)) (h : ∀ p, y.1 p = x.boundary p) (p : ℕ) :
    y.boundary p = 0 := by
  have hy : toTotal y =
      SimplicialDifferential.totalMap (X.moduleAt a) (X.differentialAt a) (toTotal x) :=
    DFinsupp.ext fun q => (toTotal_apply y q).trans ((h q).trans (boundary_eq_totalMap x q))
  refine (boundary_eq_totalMap y p).trans ?_
  rw [hy, SimplicialDifferential.totalMap_totalMap _ _ (X.differentialAt_comp_self a)]
  rfl

/-- A map of tuples that is bijective on the positions is a total quasi-isomorphism when the
modules of both are exact at every level. -/
theorem isTotalQuasiIso_of_exact {X Y : SimplicialModuleTuple k} (f : X ⟶ Y)
    (hf : IsIso (f.hom.app (op ⦋0⦌)).indexHom)
    (hX : ∀ a p, Function.Exact (X.levelModule a p).d (X.levelModule a p).d)
    (hY : ∀ b p, Function.Exact (Y.levelModule b p).d (Y.levelModule b p).d) :
    IsTotalQuasiIso f := by
  have key : ∀ (Z : SimplicialModuleTuple k) (c : Fin (Z.obj.obj (op ⦋0⦌)).index.card),
      (∀ p, Function.Exact (Z.levelModule c p).d (Z.levelModule c p).d) →
        Function.Exact (Z.totalDifferential c) (Z.totalDifferential c) := fun Z c h =>
    SimplicialDifferential.exact_totalMap_of_exact (Z.differentialAt c) fun p => h p.unop.len
  refine (isTotalQuasiIso_iff_isHomologyEquiv f).2 ⟨hf, fun a b _ =>
    ⟨fun y hy => ⟨0, map_zero _, ?_⟩, fun x hx _ => (key X a (hX a) x).1 hx⟩⟩
  rw [map_zero, zero_sub]
  exact (key Y b (hY b) (-y)).1 (by rw [map_neg, hy, neg_zero])

/-- Isomorphic pointed finite sets have the same length. -/
theorem card_eq_of_iso {m n : InfinityCat.FinPtd.{u}} (e : m ≅ n) : m.card = n.card := by
  have hle : ∀ {m n : InfinityCat.FinPtd.{u}} (e : m ≅ n), m.card ≤ n.card := fun {m n} e => by
    have hinv : ∀ a, (e.hom a).bind e.inv = some a := fun a => congrFun e.hom_inv_id a
    have hsome : ∀ a, ∃ b, e.hom a = some b := fun a => by
      cases hb : e.hom a with
      | none => simpa [hb] using hinv a
      | some b => exact ⟨b, rfl⟩
    choose g hg using hsome
    have hg' : ∀ a, e.inv (g a) = some a := fun a => by simpa [hg a] using hinv a
    simpa using Fintype.card_le_of_injective g fun a b h =>
      Option.some_injective _ (((hg' a).symm.trans (congrArg e.inv h)).trans (hg' b))
  exact le_antisymm (hle e) (hle e.symm)

/-- Total quasi-isomorphisms join tuples of the same length. -/
theorem card_eq_of_isTotalQuasiIso {X Y : SimplicialModuleTuple k} {f : X ⟶ Y}
    (h : IsTotalQuasiIso f) :
    (X.obj.obj (op ⦋0⦌)).index.card = (Y.obj.obj (op ⦋0⦌)).index.card := by
  have := h.1
  exact card_eq_of_iso (asIso (f.hom.app (op ⦋0⦌)).indexHom)

section Negative

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The unit in degree `-1`. -/
noncomputable abbrev desuspendedUnit : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj :=
  SemifreeModule.free _ fun _ : PUnit.{u + 1} => (-1 : ℤ)

/-- For a nonzero algebra the unit in degree `-1` is not zero, although it has no homology in
degrees at least zero. -/
theorem not_isTotalQuasiIso_desuspendedUnit [Nontrivial A] :
    ¬ IsTotalQuasiIso (zeroMap (k := k) A (desuspendedUnit A) (desuspendedUnit A)) := by
  classical
  intro h
  let M := desuspendedUnit (k := k) A
  let g : ℕ → M.toDGModule.carrier := fun p => Nat.casesOn p (M.gen PUnit.unit).val fun _ => 0
  have hg : ∀ p : ℕ, g p ∈ M.toDGModule.deg (-1 - (p : ℤ)) := fun p => by
    cases p with
    | zero => exact (M.gen PUnit.unit).mem
    | succ q => exact zero_mem _
  let y : (constTuple A 1 fun _ => M).TotalChain (only A M) (-1) :=
    ⟨g, hg, 1, fun p hp => by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rfl⟩
  have hy : ∀ p, y.boundary p = 0 := fun p =>
    alternating_zero (G := ((constTuple A 1 fun _ => M).levelModule (only A M) p).carrier) _ _ _
      (fun _ => single_zero _ (position_mem_fibre _ _ _) _ _)
      (free_d A (fun _ : PUnit.{u + 1} => (-1 : ℤ)) _)
  obtain ⟨x, -, z, hz⟩ := (h.2 (only A M) (only A M) rfl (-1)).1 y hy
  have h' : (0 : PUnit.{u + 1} →₀ A) = 0 - Finsupp.single PUnit.unit 1 :=
    ((free_d A (fun _ : PUnit.{u + 1} => (-1 : ℤ)) (z.1 0)).symm.trans
      (boundary_const_zero A _ z).symm).trans (hz 0)
  rw [zero_sub, eq_comm, neg_eq_zero] at h'
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := A)) h'

end Negative

section Derived

open InfinityCat DerivedGeometry.Koszul

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A dg module over an algebra in degree zero is a module over that algebra. -/
@[implicit_reducible]
def moduleOverAlgebra (M : DGModule (CommDGAlgCat.ofAlgebra k A).obj) : Module A M.carrier :=
  M.module

attribute [local instance] moduleOverAlgebra

variable (k) in
/-- The differential of the complex of multiplication by `c`. -/
noncomputable def twoTermDifferential (c : A) :
    ULift.{u} Bool → (ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :=
  fun i => if i.down then Finsupp.single ⟨false⟩ c else 0

variable (k) in
/-- The complex `A → A` of multiplication by `c`, in degrees one and zero: for a non-zero-divisor
the semifree resolution of `A / c`. -/
noncomputable def twoTerm (c : A) : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj where
  basis := ULift.{u} Bool
  degree i := if i.down then 1 else 0
  rank i := if i.down then 1 else 0
  differential := twoTermDifferential k c
  differential_mem i j := by
    classical
    rcases i with ⟨_ | _⟩
    · simp [twoTermDifferential]
    · rcases j with ⟨_ | _⟩ <;> simp [twoTermDifferential, CommDGAlgCat.degreeZeroDeg]
  rank_lt i j h := by
    classical
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> simp_all [twoTermDifferential]
  differential_sq i := by
    rcases i with ⟨_ | _⟩
    · simp [twoTermDifferential]
    · refine (congrArg _ (show twoTermDifferential k c ⟨true⟩ = Finsupp.single ⟨false⟩ c from
        if_pos rfl)).trans ((SemifreeModule.extendD_single _ _ _).trans ?_)
      simp [twoTermDifferential]

/-- Membership in a degree moves along an equality of degrees. -/
theorem mem_deg_of_eq {R : DGAlgCat.{u} k} {M : DGModule R} {m n : ℤ} (h : m = n) {x : M.carrier}
    (hx : x ∈ M.deg m) : x ∈ M.deg n :=
  h ▸ hx

/-- The differential of the resolution on combinations of its generators. -/
theorem twoTerm_extendD (c : A)
    (w : ULift.{u} Bool →₀ (CommDGAlgCat.ofAlgebra k A).obj.carrier) :
    SemifreeModule.extendD _ (twoTermDifferential k c) w =
      Finsupp.single ⟨false⟩ (w ⟨true⟩ * c) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, hu, hw, Finsupp.add_apply, add_mul, Finsupp.single_add]
  | single i a =>
    refine (SemifreeModule.extendD_single _ _ _).trans ?_
    rw [Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) a)]
    rcases i with ⟨_ | _⟩ <;> simp [twoTermDifferential]

/-- The differential of the resolution. -/
theorem twoTerm_d (c : A) (w : (twoTerm k c).toDGModule.carrier) :
    (twoTerm k c).toDGModule.d w = (show (twoTerm k c).toDGModule.carrier from
      Finsupp.single (⟨false⟩ : ULift.{u} Bool)
        ((show ULift.{u} Bool →₀ A from w) ⟨true⟩ * c)) :=
  twoTerm_extendD c w

/-- For a non-zero-divisor `c` the resolution of `A / c` has no total homology in degree one. -/
theorem twoTerm_homology_one (c : A) (hc : IsRegular c)
    (x : (constTuple A 1 fun _ => twoTerm k c).TotalChain (only A (twoTerm k c)) 1)
    (hx : ∀ p, x.boundary p = 0) :
    ∃ z : (constTuple A 1 fun _ => twoTerm k c).TotalChain (only A (twoTerm k c)) 2,
      ∀ p, z.boundary p = x.1 p := by
  classical
  let v : ℕ → (twoTerm k c).toDGModule.carrier := fun p => x.1 p
  have hdeg : ∀ (p : ℕ) (i : ULift.{u} Bool),
      (1 - (p : ℤ) - (twoTerm k c).degree i) ≠ 0 →
        (show ULift.{u} Bool →₀ A from v p) i = 0 :=
    fun p i hi => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) hi (x.2.1 p i)
  have hfar : ∀ p, 2 ≤ p → v p = 0 := fun p hp => Finsupp.ext fun i =>
    hdeg p i (by rcases i with ⟨_ | _⟩ <;> simp [twoTerm] <;> omega)
  have h0 : v 0 = 0 := Finsupp.ext fun i => by
    rcases i with ⟨_ | _⟩
    · exact hdeg 0 _ (by simp [twoTerm])
    · have h := (twoTerm_d c (v 0)).symm.trans
        ((boundary_const_zero A (twoTerm k c) x).symm.trans (hx 0))
      exact hc.2.mul_right_eq_zero_iff.1 (Finsupp.single_eq_zero.1
        (show Finsupp.single (⟨false⟩ : ULift.{u} Bool)
          ((show ULift.{u} Bool →₀ A from v 0) ⟨true⟩ * c) = 0 from h))
  have hd1 : (twoTerm k c).toDGModule.d (v 1) = 0 := by
    refine (twoTerm_d c (v 1)).trans ?_
    show Finsupp.single (⟨false⟩ : ULift.{u} Bool)
      ((show ULift.{u} Bool →₀ A from v 1) ⟨true⟩ * c) = 0
    rw [hdeg 1 ⟨true⟩ (by simp [twoTerm]), zero_mul, Finsupp.single_zero]
  let w : ℕ → (twoTerm k c).toDGModule.carrier := fun p => if p = 2 then v 1 else 0
  have hw : ∀ p : ℕ, w p ∈ (twoTerm k c).toDGModule.deg (2 - (p : ℤ)) := fun p => by
    by_cases hp : p = 2
    · subst hp
      rw [show w 2 = v 1 from if_pos rfl]
      exact mem_deg_of_eq (by norm_num) (x.2.1 1)
    · simp only [w, if_neg hp]
      exact zero_mem _
  refine ⟨⟨w, hw, 3, fun p hp => if_neg (by omega)⟩, fun p => ?_⟩
  refine (boundary_const A (twoTerm k c) _ p).trans ?_
  have key : ∀ {G : Type u} [AddCommGroup G] (d : G →+ G) (v w : ℕ → G),
      v 0 = 0 → (∀ p, 2 ≤ p → v p = 0) → d (v 1) = 0 →
      w = (fun p => if p = 2 then v 1 else 0) → ∀ p : ℕ,
      (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ))) • w (p + 1) + ((-1 : ℤ) ^ p) • d (w p) = v p := by
    rintro G _ d v w h0 hfar hd1 rfl p
    rcases p with _ | _ | _ | p
    · simp [h0]
    · simp [Fin.sum_univ_three]
    · simp [hfar 2 le_rfl, hd1]
    · simp [hfar (p + 3) (by omega)]
  exact key (twoTerm k c).toDGModule.d v w h0 hfar hd1 rfl p

/-- The fold of two positions onto one. -/
def foldTwo : InfinityCat.FinPtd.of.{u} 2 ⟶ InfinityCat.FinPtd.of.{u} 1 :=
  fun _ : Fin 2 => some (0 : Fin 1)

/-- The basis vector of the resolution in degree one or zero. -/
noncomputable abbrev twoTermGen (c : A) (b : Bool) : (twoTerm k c).toDGModule.carrier :=
  ((twoTerm k c).gen ⟨b⟩).val

/-- The differential of the basis vector in degree zero. -/
theorem twoTerm_d_false (c : A) :
    (twoTerm k c).toDGModule.d (twoTermGen c false) = 0 := by
  refine (twoTerm_d c _).trans ?_
  show Finsupp.single (⟨false⟩ : ULift.{u} Bool)
    ((Finsupp.single (⟨false⟩ : ULift.{u} Bool) (1 : A)) ⟨true⟩ * c) = 0
  simp

/-- The differential of the basis vector in degree one. -/
theorem twoTerm_d_true (c : A) :
    (twoTerm k c).toDGModule.d (twoTermGen c true) =
      c • twoTermGen (k := k) c false := by
  refine (twoTerm_d c _).trans ?_
  show Finsupp.single (⟨false⟩ : ULift.{u} Bool)
    ((Finsupp.single (⟨true⟩ : ULift.{u} Bool) (1 : A)) ⟨true⟩ * c) =
      c • Finsupp.single (⟨false⟩ : ULift.{u} Bool) (1 : A)
  simp

/-- The derived tensor product: for a nonunit `c`, the product of two resolutions of `A / c` is a
coCartesian edge over the fold whose target has homology in degree one, the torsion product of
`A / c` with itself, which an underived tensor product misses. -/
theorem exists_tensor_homology_one (c : A) (hc : ¬ IsUnit c) :
    ∃ (Q : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj)
      (h : constTuple A 2 (fun _ => twoTerm k c) ⟶ constTuple A 1 (fun _ => Q)),
      (toSimplicialAlgebra k).map h = 𝟙 _ ∧
      (∀ a : Fin 2, ((toPositions k).map h) a = some (0 : Fin 1)) ∧
      IsCoCartesianEdge (simplicialModuleFamilyProj k)
        ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ h)) ∧
      ∃ x : (constTuple A 1 fun _ => Q).TotalChain (only A Q) 1, (∀ p, x.boundary p = 0) ∧
        ¬ ∃ z : (constTuple A 1 fun _ => Q).TotalChain (only A Q) 2,
          ∀ p, z.boundary p = x.1 p := by
  classical
  let R := CommDGAlgCat.ofAlgebra k A
  let c' : A := c
  have hc0 : c' ∈ R.obj.deg 0 := CommDGAlgCat.mem_degreeZeroDeg_zero c
  obtain ⟨N, ε, hA, hI, hε⟩ := ModuleTuple.exists_levelLift
    (⟨R, InfinityCat.FinPtd.of.{u} 2, fun _ => (twoTerm k c).toDGModule⟩ : ModuleTuple.{u} k)
    (fun _ => ⟨_, rfl⟩) (𝟙 R) foldTwo
  obtain ⟨Q, rfl⟩ : ∃ Q, N = fun _ => Q :=
    ⟨N (0 : Fin 1), funext fun j => congrArg N (Subsingleton.elim (α := Fin 1) j 0)⟩
  let h : constTuple A 2 (fun _ => twoTerm k c) ⟶ constTuple A 1 (fun _ => Q) :=
    ObjectProperty.homMk ((Functor.const SimplexCategoryᵒᵖ).map ε)
  refine ⟨Q, h, ?_, fun a => congrFun hI a, ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => ?_)
    change CommAlgCat.ofHom ε.algHom.hom.toAlgHom = _
    rw [hA]
    rfl
  · have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
    exact RelativeLocalization.isCoCartesianEdge_unit
      (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
      (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
      (nerveEdges_verticalQuasiIso_iff k) h (isStronglyCocartesian_of_levelwise _ fun m => hε)
  · let j : Fin 1 := 0
    have hS : fibre ε.indexHom j = {(0 : Fin 2), (1 : Fin 2)} := by
      ext a
      rw [mem_fibre, hI]
      exact iff_of_true rfl (by fin_cases a <;> simp)
    have h₀ : (0 : Fin 2) ∈ fibre ε.indexHom j := hS ▸ Finset.mem_insert_self _ _
    have h₁ : (1 : Fin 2) ∈ fibre ε.indexHom j :=
      hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hlt : (0 : Fin 2) < 1 := by decide
    obtain ⟨b, hb⟩ := ModuleTuple.exists_basis_of_isLevelLift
      (P := fun _ : Fin 2 => twoTerm k c) ε hε j
    let G := (ε.maps j).extend₂ h₀ h₁ hlt.ne
    let e : Bool → (twoTerm k c).toDGModule.carrier := twoTermGen c
    have he : ∀ s : Bool, e s ∈ (twoTerm k c).toDGModule.deg (if s then 1 else 0) :=
      fun s => ((twoTerm k c).gen ⟨s⟩).mem
    have hid : ε.algHom.hom.toAlgHom c' = c' := by rw [hA]; rfl
    have hl : ∀ u v, G (c' • u) v = c' • G u v := fun u v =>
      (MultilinearMap.extend₂_smul_left h₀ h₁ hlt.ne hS hc0 u v).trans
        (congrArg (fun r : A => r • G u v) hid)
    have hr : ∀ u v, G u (c' • v) = c' • G u v := fun u v =>
      (MultilinearMap.extend₂_smul_right h₀ h₁ hlt.ne hS hc0 u v).trans
        (congrArg (fun r : A => r • G u v) hid)
    have hd : ∀ u v, Q.toDGModule.d (G u v) = G ((twoTerm k c).toDGModule.d u) v +
        G ((twoTerm k c).toDGModule.signMap u) ((twoTerm k c).toDGModule.d v) := fun u v =>
      MultilinearMap.extend₂_d h₀ h₁ hlt.ne hS hlt u v
    have hs₀ : (twoTerm k c).toDGModule.signMap (e false) = e false := by
      rw [(twoTerm k c).toDGModule.signMap_of_mem (he false)]
      simp
    have he₀ : (twoTerm k c).toDGModule.d (e false) = 0 := twoTerm_d_false c
    have he₁ : (twoTerm k c).toDGModule.d (e true) = c' • e false := twoTerm_d_true c
    let w : Q.toDGModule.carrier := G (e true) (e false) - G (e false) (e true)
    have hdw : Q.toDGModule.d w = 0 := by
      refine (map_sub Q.toDGModule.d _ _).trans ?_
      rw [hd, hd, he₀, he₁, hs₀, map_zero, map_zero, AddMonoidHom.zero_apply, add_zero, zero_add,
        hl, hr, sub_self]
    have hw : w ∈ Q.toDGModule.deg 1 := sub_mem
      (mem_deg_of_eq (by norm_num) (MultilinearMap.extend₂_mem h₀ h₁ hlt.ne hS (he true) (he false)))
      (mem_deg_of_eq (by norm_num) (MultilinearMap.extend₂_mem h₀ h₁ hlt.ne hS (he false) (he true)))
    have hbG : ∀ i, b i = G (e (i ⟨0, h₀⟩).down) (e (i ⟨1, h₁⟩).down) := fun i =>
      (hb i).trans ((MultilinearMap.toFun_eq_extend₂ h₀ h₁ hlt.ne hS _).trans
        (congrArg₂ (fun u v => G u v) (congrArg DGModule.Homog.val (genTuple_of_mem i h₀))
          (congrArg DGModule.Homog.val (genTuple_of_mem i h₁))))
    have hde : ∀ s, ∃ v, (twoTerm k c).toDGModule.d (e s) = c' • v := by
      rintro (_ | _)
      · exact ⟨0, he₀.trans (smul_zero c').symm⟩
      · exact ⟨_, he₁⟩
    have hrange : ∀ y, ∃ y', Q.toDGModule.d y = c' • y' := by
      intro y
      have hy : y ∈ Submodule.span A (Set.range b) := b.span_eq ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨v₀, hv₀⟩ := hde (i ⟨0, h₀⟩).down
        obtain ⟨v₁, hv₁⟩ := hde (i ⟨1, h₁⟩).down
        rw [hbG, hd, hv₀, hv₁, hl, hr, ← smul_add]
        exact ⟨_, rfl⟩
      | zero => exact ⟨0, (map_zero _).trans (smul_zero c').symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', hx'⟩ := hx
        obtain ⟨y', hy'⟩ := hy
        exact ⟨x' + y', (map_add _ _ _).trans
          ((congrArg₂ (· + ·) hx' hy').trans (smul_add c' x' y').symm)⟩
      | smul r x _ hx =>
        obtain ⟨x', hx'⟩ := hx
        refine ⟨r • x', ?_⟩
        refine (Q.toDGModule.d_smul x (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) r)).trans ?_
        rw [show R.obj.d r = 0 from rfl, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
          one_smul, hx', smul_smul, smul_smul, mul_comm (r : A) c]
    have hnot : ∀ y, Q.toDGModule.d y ≠ w := by
      intro y hy
      obtain ⟨y', hy'⟩ := hrange y
      let i₁ : Gens (fun _ : Fin 2 => twoTerm k c) (fibre ε.indexHom j) :=
        fun a => ⟨decide (a.1 = (0 : Fin 2))⟩
      let i₂ : Gens (fun _ : Fin 2 => twoTerm k c) (fibre ε.indexHom j) :=
        fun a => ⟨decide (a.1 = (1 : Fin 2))⟩
      have hne : i₂ ≠ i₁ := fun he => by
        have := congrArg (fun f : Gens (fun _ : Fin 2 => twoTerm k c) (fibre ε.indexHom j) =>
          (f ⟨0, h₀⟩).down) he
        simp [i₁, i₂] at this
      have hw' : b i₁ - b i₂ = c' • y' := by
        rw [hbG, hbG]
        exact hy.symm.trans hy'
      have h' := congrArg (fun v => b.repr v i₁) hw'
      simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, b.repr_self,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero, smul_eq_mul] at h'
      exact hc (IsUnit.of_mul_eq_one (b.repr y' i₁) h'.symm)
    let v : ℕ → Q.toDGModule.carrier := fun p => Nat.casesOn p w fun _ => 0
    have hv : ∀ p : ℕ, v p ∈ Q.toDGModule.deg (1 - (p : ℤ)) := fun p => by
      cases p with
      | zero => exact mem_deg_of_eq (by norm_num) hw
      | succ q => exact zero_mem _
    let x : (constTuple A 1 fun _ => Q).TotalChain (only A Q) 1 :=
      ⟨v, hv, 1, fun p hp => by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        rfl⟩
    refine ⟨x, fun p => ?_, fun ⟨z, hz⟩ => hnot (z.1 0)
      ((boundary_const_zero A Q z).symm.trans (hz 0))⟩
    refine alternating_zero (G := ((constTuple A 1 fun _ => Q).levelModule (only A Q) p).carrier)
      _ _ _ (fun _ => single_zero _ (position_mem_fibre _ _ _) _ _) ?_
    cases p with
    | zero => exact hdw
    | succ q => exact map_zero _

end Derived

section Semifree

/-- The integers modulo two, as a dg module in degree zero over the integers. -/
noncomputable def residueModule : DGModule (CommDGAlgCat.ofAlgebra ℤ ℤ).obj where
  carrier := ZMod 2
  addCommGroup := inferInstance
  module := (inferInstance : Module ℤ (ZMod 2))
  deg n := (CommDGAlgCat.degreeZeroDeg ℤ (ZMod 2) n).toAddSubgroup
  isInternal := CommDGAlgCat.isInternal_degreeZeroDeg ℤ (ZMod 2)
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      rw [zero_add]
      exact Submodule.smul_mem _ (a : ℤ) hx
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha, zero_smul]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul _ _ := by simp

/-- The quotient of the integers by two is not semifree, so it is no member of a tuple: it enters
through a resolution. -/
theorem not_isSimplicialModuleTuple_residueModule :
    ¬ IsSimplicialModuleTuple (k := ℤ) ((Functor.const SimplexCategoryᵒᵖ).obj
      ⟨CommDGAlgCat.ofAlgebra ℤ ℤ, InfinityCat.FinPtd.of 1, fun _ => residueModule⟩) := by
  intro h
  obtain ⟨P, hP⟩ := h.2.2 (op ⦋0⦌) (0 : Fin 1)
  have key : (∀ x : residueModule.carrier, (2 : ℤ) • x = 0) ∧ ∃ x : residueModule.carrier, x ≠ 0 :=
    ⟨(by decide : ∀ x : ZMod 2, (2 : ℤ) • x = 0),
      ⟨(1 : ZMod 2), (by decide : (1 : ZMod 2) ≠ 0)⟩⟩
  have hP' : residueModule = P.toDGModule := hP
  rw [hP'] at key
  obtain ⟨htwo, x, hx⟩ := key
  refine hx (Finsupp.ext fun i => ?_)
  let v : P.basis →₀ ℤ := x
  have h' : (2 : ℤ) * v i = 0 := congrArg (fun v : P.basis →₀ ℤ => v i) (htwo x)
  show v i = 0
  omega

end Semifree

section Localisation

open InfinityCat SimplicialDifferential SSet

/-- Over a simplicial algebra and one position the family is the localisation of all complexes of
modules over the algebra at the maps that are quasi-isomorphisms of total complexes. -/
theorem exists_isLocalizationAt_complexes (A : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ l : nerve (ModuleComplex (algebraRing A)) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k)
          ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase A))) : SSet.{u + 1}),
      SSet.IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing A))) l := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨hr, _, -, -, hfib⟩ := RelativeLocalization.exists_toBase_fibre_localizations
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k)
  obtain ⟨l, -, hl⟩ := hfib (singleBase A)
  have : SSet.Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase A))) : SSet.{u + 1}) :=
    @quasicategory_fibre _ _ _ hr.1 _
  exact ⟨_, isLocalizationAt_nerveMap_fibreResolution_comp A hl⟩

/-- Base change along a map of simplicial algebras that is bijective on homotopy is an equivalence
of modules, so the family descends to derived algebras. -/
theorem exists_isEquivalence_baseChange {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}
    (hφ : IsHomologyEquivAlgebraHom φ) :
    ∃ F, IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1))
        (nerve.edgeMk φ) F ∧ IsEquivalence F :=
  exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj k hφ

end Localisation


end DerivedGeometry.SimplicialModuleFamilySanity
