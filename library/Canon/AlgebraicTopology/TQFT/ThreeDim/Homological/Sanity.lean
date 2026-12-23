import Canon.AlgebraicTopology.TQFT.ThreeDim.Homological
import Canon.Lemmas.ComplementaryLemmas.Homological.ClosedCut
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open CategoryTheory MonoidalCategory Polynomial ClosedOrientedManifold TQFT AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

section HomologicalTests

universe u v w

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝓗₁" => (singularHomologyFunctor AddCommGrpCat.{u} 1).obj
  (AddCommGrpCat.of (ULift.{u} ℤ))

variable {C : OrientedBordismCategory.{u} 2} {S : DisjointUnionBraiding C}
  {R : Type w} [CommRing R] {k : Type w} [CommRing k]

/-- Degenerate case: the identity is Torelli.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem ClosedOrientedManifold.isTorelli_refl {n : ℕ} (Y : ClosedOrientedManifold.{u} n) :
    IsTorelli (Diffeomorph.refl (𝓡 n) Y ∞) := by
  refine ⟨fun x b b' hb => ?_, ?_⟩
  · have : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i, Diffeomorph.coe_refl, mfderiv_id]; rfl
    subst this
    exact Iff.rfl
  · exact ⟨map_one _, map_one _⟩

/-- Characterisation: Torelli diffeomorphisms are closed under composition (`𝓘_g` is a group).
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem ClosedOrientedManifold.IsTorelli.trans {n : ℕ} {Y : ClosedOrientedManifold.{u} n}
    {f g : Diffeomorph (𝓡 n) (𝓡 n) Y Y ∞} (hf : IsTorelli f) (hg : IsTorelli g) :
    IsTorelli (f.trans g) := by
  refine ⟨fun x b b' hb => ?_, ?_⟩
  · have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    let b'' := b.map (f.mfderivToContinuousLinearEquiv hn x).toLinearEquiv
    have h1 := hf.1 x b b'' fun i => rfl
    exact h1.trans (hg.1 (f x) b'' b' fun i => (hb i).trans
      (mfderiv_comp_apply x (g.mdifferentiable hn _) (f.mdifferentiable hn _) (b i)))
  · have e : (f.trans g).toHomeomorph = g.toHomeomorph * f.toHomeomorph := rfl
    constructor
    · rw [e, map_mul, hg.2.1, hf.2.1, one_mul]
    · rw [e, map_mul, hg.2.2, hf.2.2, one_mul]

/-- A Torelli diffeomorphism acts as `1` on `H₁(Σ; ℤ)`.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem ClosedOrientedManifold.IsTorelli.homologyMap_eq_id {n : ℕ}
    {Y : ClosedOrientedManifold.{u} n} {f : Diffeomorph (𝓡 n) (𝓡 n) Y Y ∞} (hf : IsTorelli f) :
    (𝓗₁).map (TopCat.ofHom ⟨f, f.continuous⟩) = 𝟙 _ := by
  exact congrArg Iso.hom hf.2.1

/-- Characterisation: being a mapping cylinder of `f` depends only on the class `[W]` (it
transports along `W ≈ W'`), so `IsHomological` and `HasLengthLE` constrain `V` on classes only.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem ClosedOrientedManifold.Cobordism.IsMappingCylinderFun.of_diffeomorphic {n : ℕ}
    {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {W W' : Cobordism Y₀ Y₁} {f : Y₀ → Y₁}
    (hW : W.IsMappingCylinderFun f) (h : W.Diffeomorphic W') : W'.IsMappingCylinderFun f := by
  obtain ⟨F, h0, h1⟩ := hW
  obtain ⟨φ, -, hin, hout⟩ := h
  refine ⟨F.trans φ, fun y => ?_, fun y => ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, h0]
    exact congrFun hin y
  · rw [Diffeomorph.coe_trans, Function.comp_apply, h1]
    exact congrFun hout (f y)

namespace TQFT

/-- The trivial theory, `V(Σ) = R` and every cobordism acting as `1`.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
def trivialTheory (R : Type w) [CommRing R] : S.Cob ⥤q ModuleCat.{w} R where
  obj _ := ModuleCat.of R R
  map _ := 𝟙 _

/-- The zero theory, `V(Σ) = 0`.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
def zeroTheory (R : Type w) [CommRing R] : S.Cob ⥤q ModuleCat.{w} R where
  obj _ := ModuleCat.of R PUnit
  map _ := 0

/-- The scalar theory, `V(Σ) = R²` and every cobordism acting as `c`.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
def scalarTheory (c : R) : S.Cob ⥤q ModuleCat.{w} R where
  obj _ := ModuleCat.of R (Fin 2 → R)
  map _ := ModuleCat.ofHom (c • LinearMap.id)

/-- Degenerate case: the trivial theory is homological.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem isHomological_trivialTheory (R : Type w) [CommRing R] :
    IsHomological (trivialTheory (S := S) R) :=
  fun _ _ _ _ _ _ => rfl

/-- Characterisation (`[C_id]` acts as `1`): a homological theory sends every mapping cylinder of
the identity of a connected surface to `1`.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem IsHomological.map_eq_id_of_isMappingCylinderFun_id {V : S.Cob ⥤q ModuleCat.{v} R}
    (hV : IsHomological V) (Y : ClosedOrientedManifold.{u} 2) [ConnectedSpace Y]
    {W : Cobordism Y Y} (hW : W.IsMappingCylinderFun id) :
    V.map (X := Y) (Y := Y) W.toClass = 𝟙 _ :=
  hV Y (Diffeomorph.refl (𝓡 2) Y ∞) W (isTorelli_refl Y) hW

/-- Degenerate case: the zero theory (every representation zero) is strictly homological, with
the empty basis.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem isStrictlyHomological_zeroTheory (R : Type w) [CommRing R] :
    IsStrictlyHomological (zeroTheory (S := S) R) := by
  refine ⟨fun _ _ _ _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _), fun Y _ n _ => ?_⟩
  have : Subsingleton ((zeroTheory (S := S) R).obj Y) := inferInstanceAs (Subsingleton PUnit)
  exact ⟨0, Module.Basis.empty _, 0, fun _ _ _ _ => Matrix.ext fun i => i.elim0⟩

/-- Degenerate case: the trivial theory is strictly homological, with the constant polynomial
matrix `1` (the trivial representation of `Sp(2g)` is algebraic, though not faithful).
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem isStrictlyHomological_trivialTheory (R : Type w) [CommRing R] :
    IsStrictlyHomological (trivialTheory (S := S) R) := by
  refine ⟨isHomological_trivialTheory R, fun _ _ _ _ =>
    ⟨1, Module.Basis.singleton (Fin 1) R, 1, fun _ _ _ _ => ?_⟩⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact LinearMap.toMatrix_id _

/-- Non-instance (non-vacuity): over `R ≠ 0`, once a connected surface has a mapping cylinder of
the identity, the scalar theory `0` (every cobordism acting as `0`) is not homological (that
cylinder would act as `0 ≠ 1`).
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
theorem not_isHomological_scalarTheory_zero [Nontrivial R] (Y : ClosedOrientedManifold.{u} 2)
    [ConnectedSpace Y] {W : Cobordism Y Y} (hW : W.IsMappingCylinderFun id) :
    ¬ IsHomological (scalarTheory (S := S) (0 : R)) := by
  intro h
  have h1 := h Y (Diffeomorph.refl (𝓡 2) Y ∞) W (isTorelli_refl Y) hW
  have h2 : ((0 : R) • LinearMap.id : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (Pi.single 0 1) 0 =
      (LinearMap.id : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (Pi.single 0 1) 0 :=
    congrArg (fun g => g (Pi.single 0 1) 0) (congrArg ModuleCat.Hom.hom h1)
  simp only [zero_smul, LinearMap.zero_apply, Pi.zero_apply, LinearMap.id_coe, id_eq,
    Pi.single_eq_same, zero_ne_one] at h2

/-- Characterisation: the theories of length `≤ 0` are exactly the homological ones.
Catalogue: qt-def-length-of-a-tqft. -/
theorem hasLengthLE_zero_iff (V : S.Cob ⥤q ModuleCat.{v} R) :
    HasLengthLE V 0 ↔ IsHomological V := by
  constructor
  · intro h Y _ f W hf hW
    have := h Y (fun _ => f) (fun _ => W) (fun _ => ⟨hf, hW⟩)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      sub_eq_zero] at this
    exact ModuleCat.hom_ext (this.trans (by rw [ModuleCat.hom_id]; rfl))
  · intro h Y _ f W hfW
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      sub_eq_zero]
    rw [h Y (f 0) (W 0) (hfW 0).1 (hfW 0).2, ModuleCat.hom_id]
    rfl

/-- Characterisation: length `≤ L` implies length `≤ L + 1` (`II_g^{L+2} ⊆ II_g^{L+1}`).
Catalogue: qt-def-length-of-a-tqft. -/
theorem HasLengthLE.succ {V : S.Cob ⥤q ModuleCat.{v} R} {L : ℕ} (h : HasLengthLE V L) :
    HasLengthLE V (L + 1) := by
  intro Y _ f W hfW
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
  convert zero_mul _
  exact h Y (fun i => f i.castSucc) (fun i => W i.castSucc) fun i => hfW i.castSucc

/-- A homological theory has length `0`.
Catalogue: qt-def-length-of-a-tqft. -/
theorem length_eq_zero_of_isHomological {V : S.Cob ⥤q ModuleCat.{v} R} (h : IsHomological V) :
    length V = 0 := by
  unfold length
  exact le_antisymm ((iInf₂_le 0 ((hasLengthLE_zero_iff V).2 h)).trans (le_of_eq Nat.cast_zero))
    zero_le

/-- Degenerate case: the trivial theory has length `0` (the least `L`, not the supremum `⊤`).
Catalogue: qt-def-length-of-a-tqft. -/
theorem length_trivialTheory : length (trivialTheory (S := S) R) = 0 :=
  length_eq_zero_of_isHomological (isHomological_trivialTheory R)

/-- Degenerate case (`⊤` if there is no `L`): over `R ≠ 0`, once a connected surface has a
mapping cylinder of the identity, the scalar theory `0` has length `⊤`; on that cylinder each
product is `(-1)^(L+1) ≠ 0`.
Catalogue: qt-def-length-of-a-tqft. -/
theorem length_scalarTheory_zero [Nontrivial R] (Y : ClosedOrientedManifold.{u} 2)
    [ConnectedSpace Y] {W : Cobordism Y Y} (hW : W.IsMappingCylinderFun id) :
    length (scalarTheory (S := S) (0 : R)) = ⊤ := by
  refine iInf₂_eq_top.2 fun L hL => absurd (hL Y (fun _ => Diffeomorph.refl (𝓡 2) Y ∞)
    (fun _ => W) fun _ => ⟨isTorelli_refl Y, hW⟩) ?_
  have e : ((scalarTheory (S := S) (0 : R)).map (X := Y) (Y := Y) W.toClass).hom - 1 = -1 := by
    show ((0 : R) • LinearMap.id : Module.End R (Fin 2 → R)) - 1 = -1
    rw [zero_smul, zero_sub]
  rw [e, List.ofFn_const, List.prod_replicate]
  exact ((isUnit_one.neg).pow (M := Module.End R (Fin 2 → R)) (L + 1)).ne_zero

/-- The trivial theory stays homological after extension of scalars.
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem isHomological_extendScalars_trivialTheory {R' : Type w} [CommRing R'] (φ : R →+* R') :
    IsHomological (trivialTheory (S := S) R ⋙q (ModuleCat.extendScalars φ).toPrefunctor) :=
  fun _ _ _ _ _ _ => (ModuleCat.extendScalars φ).map_id _

/-- Degenerate case: the trivial theory over `k[y]/y^{l+1}` is `0/l`-solvable.
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem isSolvable_zero_trivialTheory (l : ℕ) :
    IsSolvable (S := S) 0 l (trivialTheory (AdjoinRoot (X ^ (l + 1) : k[X]))) := by
  unfold IsSolvable
  rw [length_eq_zero_of_isHomological (isHomological_extendScalars_trivialTheory _)]
  exact Nat.cast_zero.symm

/-- Non-instance: the trivial theory is not `(q+1)/l`-solvable (its constant-order theory has
length exactly `0`, not at most `q + 1`).
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem not_isSolvable_succ_trivialTheory (q l : ℕ) :
    ¬ IsSolvable (S := S) (q + 1) l (trivialTheory (AdjoinRoot (X ^ (l + 1) : k[X]))) := by
  unfold IsSolvable
  rw [length_eq_zero_of_isHomological (isHomological_extendScalars_trivialTheory _)]
  exact_mod_cast (Nat.succ_ne_zero q).symm

/-- The scalar theory `c` becomes homological after extension of scalars along any `φ`
with `φ c = 1` (every cobordism then acts as `φ c = 1` on `R' ⊗ V(Σ)`).
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem isHomological_extendScalars_scalarTheory {R' : Type w} [CommRing R'] (φ : R →+* R')
    {c : R} (hc : φ c = 1) :
    IsHomological (scalarTheory (S := S) c ⋙q (ModuleCat.extendScalars φ).toPrefunctor) := by
  intro Y _ f W _ _
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul s m =>
    change s ⊗ₜ[R] (c • m) = s ⊗ₜ[R] m
    rw [← TensorProduct.smul_tmul (R := R) (R' := R), ModuleCat.restrictScalars.smul_def, hc,
      one_smul]
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ _ hx hy).trans (map_add _ x y).symm)

/-- Characterisation (the reduction `y ↦ 0` is taken): the scalar theory `1 + y` over
`k[y]/y^{l+1}` is `0/l`-solvable, since its constant-order theory is the identity theory; over
`k[y]/y^{l+1}` itself `V(C_f) - 1 = y · 1` need not vanish (see the next proposition), and under
`y ↦ 1` it acts as `2`.
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem isSolvable_zero_scalarTheory_one_add_root (l : ℕ) :
    IsSolvable (S := S) 0 l (scalarTheory (1 + AdjoinRoot.root (X ^ (l + 1) : k[X]))) := by
  unfold IsSolvable
  rw [length_eq_zero_of_isHomological (isHomological_extendScalars_scalarTheory _ (by
    rw [map_add, map_one, AdjoinRoot.lift_root, add_zero]))]
  exact Nat.cast_zero.symm

/-- Non-instance (the reduction changes the theory): over `k ≠ 0` and `l ≥ 1`, once a connected
surface has a mapping cylinder of the identity, the scalar theory `1 + y` is not homological over
`k[y]/y^{l+1}` (that cylinder acts as `1 + y ≠ 1`), though it is `0/l`-solvable.
Catalogue: qt-def-q-l-solvable-tqft. -/
theorem not_isHomological_scalarTheory_one_add_root [Nontrivial k] {l : ℕ} (hl : 1 ≤ l)
    (Y : ClosedOrientedManifold.{u} 2) [ConnectedSpace Y] {W : Cobordism Y Y}
    (hW : W.IsMappingCylinderFun id) :
    ¬ IsHomological (scalarTheory (S := S) (1 + AdjoinRoot.root (X ^ (l + 1) : k[X]))) := by
  intro h
  have h1 := h Y (Diffeomorph.refl (𝓡 2) Y ∞) W (isTorelli_refl Y) hW
  have h2 : ((1 + AdjoinRoot.root (X ^ (l + 1) : k[X])) •
      (Pi.single 0 1 : Fin 2 → AdjoinRoot (X ^ (l + 1) : k[X]))) 0 =
      (Pi.single 0 1 : Fin 2 → AdjoinRoot (X ^ (l + 1) : k[X])) 0 :=
    congrArg (fun g => g (Pi.single 0 1) 0) (congrArg ModuleCat.Hom.hom h1)
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, add_eq_left] at h2
  have h3 : (X ^ (l + 1) : k[X]) ∣ X := AdjoinRoot.mk_eq_zero.1 h2
  rw [X_pow_dvd_iff] at h3
  exact one_ne_zero ((coeff_X_one (R := k)).symm.trans (h3 1 (by omega)))

/-- Characterisation: a cut dual to `φ = f_*` is dual to `φ = f'_*` for any `f'` homotopic to
`f` (the cut depends only on `φ ∈ [M, S¹] = H¹(M; ℤ)`).
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
theorem _root_.ClosedOrientedManifold.Cobordism.IsCutOf.of_homotopic
    {Y : ClosedOrientedManifold.{u} 2} {M : ClosedOrientedManifold.{u} 3}
    {f f' : C(M, UnitAddCircle)} {W : Cobordism Y Y} (hW : W.IsCutOf M f) (hf : f.Homotopic f') :
    W.IsCutOf M f' := by
  obtain ⟨g, q, h, hg, rest⟩ := hW
  exact ⟨g, q, h, hg.trans hf, rest⟩

/-- The empty closed oriented `n`-manifold.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
def emptyClosedManifold (n : ℕ) : ClosedOrientedManifold.{u} n :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty.{u + 1} := ChartedSpace.empty _ _
  { carrier := PEmpty
    isManifold := IsManifold.empty _
    orientation := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩ }

instance (n : ℕ) : IsEmpty (emptyClosedManifold.{u} n) := inferInstanceAs (IsEmpty PEmpty)

/-- The empty cobordism `∅ → ∅` between empty closed oriented `n`-manifolds.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
def emptyCobordism (n : ℕ) : Cobordism (emptyClosedManifold.{u} n) (emptyClosedManifold.{u} n) :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
    PEmpty.{u + 1} := ChartedSpace.empty _ _
  { W := PEmpty
    isManifold := IsManifold.empty _
    orientation := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    inclIn := fun y => isEmptyElim y
    inclOut := fun y => isEmptyElim y
    isSmoothEmbedding_inclIn :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    isSmoothEmbedding_inclOut :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    disjoint_range := by simp
    range_union := Set.ext fun x => isEmptyElim x
    isBoundaryOrientation_in := fun y => isEmptyElim y
    isBoundaryOrientation_out := fun y => isEmptyElim y }

instance (n : ℕ) : IsEmpty (emptyCobordism.{u} n).W := inferInstanceAs (IsEmpty PEmpty)

/-- Non-instance (a cut covers `M`): an empty cobordism is a cut of no nonempty `M` (the
immersion `q : W → M` cannot be onto).
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
theorem _root_.ClosedOrientedManifold.Cobordism.not_isCutOf_of_isEmpty
    {Y : ClosedOrientedManifold.{u} 2} {M : ClosedOrientedManifold.{u} 3} [Nonempty M]
    (f : C(M, UnitAddCircle)) (W : Cobordism Y Y) [IsEmpty W.W] : ¬ W.IsCutOf M f := by
  rintro ⟨-, q, -, -, -, hq, -⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨w, -⟩ := hq x
  exact isEmptyElim w

/-- Degenerate case (an instance exists): the empty cobordism `∅ → ∅` is a cut of the empty
`3`-manifold, for every `f`.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
theorem isCutOf_emptyCobordism (f : C(emptyClosedManifold.{u} 3, UnitAddCircle)) :
    (emptyCobordism.{u} 2).IsCutOf (emptyClosedManifold.{u} 3) f := by
  refine ⟨f, fun w => isEmptyElim w, .const _ 0, ContinuousMap.Homotopic.refl f, ?_,
    fun x => isEmptyElim x,
    funext fun y => isEmptyElim y, ?_, ?_, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, funext fun y => isEmptyElim y, funext fun y => isEmptyElim y,
    fun x => isEmptyElim x⟩
  · intro x
    exact isEmptyElim x
  · intro x
    exact isEmptyElim x
  · intro x
    exact isEmptyElim x

/-- Computation: when a dual cut exists, the scalar theory `c` on `R²` has
`V(M, φ) = trace(c · 1_{R²}) = 2c` (a determinant would give `c²`).
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
theorem cyclicCoverTrace_scalarTheory [Nontrivial R] (c : R) (M : ClosedOrientedManifold.{u} 3)
    (f : C(M, UnitAddCircle))
    (h : ∃ (Y : ClosedOrientedManifold.{u} 2) (W : Cobordism Y Y), W.IsCutOf M f) :
    cyclicCoverTrace (scalarTheory (S := S) c) M f = 2 * c := by
  unfold cyclicCoverTrace
  rw [dif_pos h]
  show LinearMap.trace R (Fin 2 → R) (c • LinearMap.id) = 2 * c
  rw [map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul]
  push_cast
  ring

/-- Degenerate case (decided by the definition): with no dual cut the value is `0`.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
theorem cyclicCoverTrace_of_not_exists (V : S.Cob ⥤q ModuleCat.{v} R)
    (M : ClosedOrientedManifold.{u} 3) (f : C(M, UnitAddCircle))
    (h : ¬ ∃ (Y : ClosedOrientedManifold.{u} 2) (W : Cobordism Y Y), W.IsCutOf M f) :
    cyclicCoverTrace V M f = 0 := by
  unfold cyclicCoverTrace
  exact dif_neg h

/-- Characterisation: `V(M, φ) = λ^V_φ(M) + y Ξ^V_φ(M)` in `k[y]/y²`.
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
theorem of_solvableLambda_add_root_mul_of_solvableXi
    (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ 2 : k[X]))) (M : ClosedOrientedManifold.{u} 3)
    (f : C(M, UnitAddCircle)) :
    AdjoinRoot.of _ (solvableLambda V M f) +
      AdjoinRoot.root _ * AdjoinRoot.of _ (solvableXi V M f) = cyclicCoverTrace V M f := by
  unfold solvableLambda solvableXi
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (cyclicCoverTrace V M f)
  rw [← hr, AdjoinRoot.modByMonicHom_mk]
  have e := AdjoinRoot.mk_leftInverse (monic_X_pow (R := k) 2) (AdjoinRoot.mk _ r)
  rw [AdjoinRoot.modByMonicHom_mk,
    ← sum_modByMonic_coeff (monic_X_pow (R := k) 2) (n := 2) (degree_X_pow_le 2)] at e
  rw [← e]
  simp only [Fin.sum_univ_two, ← C_mul_X_pow_eq_monomial, map_add, map_mul,
    AdjoinRoot.mk_C, AdjoinRoot.mk_X, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  ring

/-- Characterisation: the constant-order reduction `y ↦ 0` of `V(M, φ)` is `λ^V_φ(M)`.
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
theorem lift_cyclicCoverTrace_eq_solvableLambda
    (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ 2 : k[X]))) (M : ClosedOrientedManifold.{u} 3)
    (f : C(M, UnitAddCircle)) :
    AdjoinRoot.lift (RingHom.id k) 0 ((eval₂_X_pow _ _).trans (zero_pow two_ne_zero))
      (cyclicCoverTrace V M f) = solvableLambda V M f := by
  rw [← of_solvableLambda_add_root_mul_of_solvableXi V M f, map_add, map_mul,
    AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root, zero_mul, add_zero]
  rfl

/-- `trace(c · 1_{R²}) = 2c` over any commutative ring (no rank condition needed).
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
theorem trace_smul_id_fin_two (c : R) :
    LinearMap.trace R (Fin 2 → R) (c • LinearMap.id) = 2 * c := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 2)), map_smul, LinearMap.toMatrix_id,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- When a dual cut exists, the scalar theory with constant `c ∈ k` over
`k[y]/y²` has `λ^V_φ(M) = 2c` and `Ξ^V_φ(M) = 0` (`V(M, φ) = 2c` has no `y`-term).
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
theorem solvableLambda_and_solvableXi_scalarTheory [Nontrivial k] (c : k)
    (M : ClosedOrientedManifold.{u} 3) (f : C(M, UnitAddCircle))
    (h : ∃ (Y : ClosedOrientedManifold.{u} 2) (W : Cobordism Y Y), W.IsCutOf M f) :
    solvableLambda (scalarTheory (S := S) (AdjoinRoot.of (X ^ 2 : k[X]) c)) M f = 2 * c ∧
      solvableXi (scalarTheory (S := S) (AdjoinRoot.of (X ^ 2 : k[X]) c)) M f = 0 := by
  have ht : cyclicCoverTrace (scalarTheory (S := S) (AdjoinRoot.of (X ^ 2 : k[X]) c)) M f =
      AdjoinRoot.mk _ (Polynomial.C (2 * c)) := by
    unfold cyclicCoverTrace
    rw [dif_pos h]
    refine (trace_smul_id_fin_two (AdjoinRoot.of _ c)).trans ?_
    rw [AdjoinRoot.mk_C, map_mul, map_ofNat]
  have hd : (Polynomial.C (2 * c)).degree < (X ^ 2 : k[X]).degree := by
    rw [degree_X_pow]
    exact degree_C_le.trans_lt (WithBot.coe_lt_coe.2 Nat.two_pos)
  unfold solvableLambda solvableXi
  rw [ht, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_X_pow 2)).2 hd]
  exact ⟨coeff_C_zero, coeff_C_succ⟩

/-- Characterisation (formula (47) cleared of `1/6`): for `V` of Casson type and a homology
sphere `M`, `6 (V(M) - 1) = y λ(M)`.
Catalogue: qt-def-tqft-of-casson-type. -/
theorem IsCassonType.six_mul_closedValue_sub_one [Invertible (6 : k)]
    {casson : ClosedOrientedManifold.{u} 3 → ℤ}
    {V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ (1 + 1) : k[X]))} (hV : IsCassonType casson V)
    (M : ClosedOrientedManifold.{u} 3) (hc : ConnectedSpace M)
    (hM : Subsingleton ((𝓗₁).obj (TopCat.of M))) :
    6 * (closedValue V M - 1) = AdjoinRoot.root _ * AdjoinRoot.of _ (casson M : k) := by
  rw [hV.2.2 M hc hM, add_sub_cancel_left, map_mul]
  have h6 : (6 : AdjoinRoot (X ^ (1 + 1) : k[X])) * AdjoinRoot.of _ (⅟6 : k) = 1 := by
    rw [← map_ofNat (AdjoinRoot.of _) 6, ← map_mul, mul_invOf_self, map_one]
  linear_combination (AdjoinRoot.root _ * AdjoinRoot.of _ (casson M : k)) * h6

/-- Non-instance: the trivial theory is of Casson type for no `λ` (it is not `1/1`-solvable).
Catalogue: qt-def-tqft-of-casson-type. -/
theorem not_isCassonType_trivialTheory [Invertible (6 : k)]
    (casson : ClosedOrientedManifold.{u} 3 → ℤ) :
    ¬ IsCassonType casson (trivialTheory (S := S) (AdjoinRoot (X ^ (1 + 1) : k[X]))) :=
  fun h => not_isSolvable_succ_trivialTheory 0 1 h.2.1

/-- Computation: when `M` has a cut along the empty surface, the scalar theory `c` on
`R²` has `V(M) = trace(c · 1_{R²}) = 2c` (a determinant would give `c²`).
Catalogue: qt-def-tqft-of-casson-type. -/
theorem closedValue_scalarTheory [Nontrivial R] (c : R) (M : ClosedOrientedManifold.{u} 3)
    (h : ∃ W : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob),
      W.IsCutOf M (.const _ 0)) :
    closedValue (scalarTheory (S := S) c) M = 2 * c := by
  unfold closedValue
  rw [dif_pos h]
  show LinearMap.trace R (Fin 2 → R) (c • LinearMap.id) = 2 * c
  rw [map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul]
  push_cast
  ring

/-- Degenerate case (decided by the definition): with no cut of `M` along the empty surface,
`V(M) = 0`.
Catalogue: qt-def-tqft-of-casson-type. -/
theorem closedValue_of_not_exists (V : S.Cob ⥤q ModuleCat.{v} R)
    (M : ClosedOrientedManifold.{u} 3)
    (h : ¬ ∃ W : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob),
      W.IsCutOf M (.const _ 0)) :
    closedValue V M = 0 := by
  unfold closedValue
  exact dif_neg h

/-- Degenerate case: the zero theory is not irreducible (irreducible theories are nonzero).
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem not_isIrreducible_zeroTheory : ¬ IsIrreducible (zeroTheory (S := S) R) :=
  fun ⟨⟨_, hY⟩, _⟩ => not_nontrivial PUnit hY

/-- Characterisation (unit law): `V ⊗ 1 ≅ V` through `V(Σ) ⊗_R R ≅ V(Σ)`, for the trivial theory
`1` (false for the pointwise product `V(Σ) × R`, e.g. for the zero theory over `R ≠ 0`).
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem isomorphic_tensor_trivialTheory (V : S.Cob ⥤q ModuleCat.{w} R) :
    Isomorphic (tensorTheory V (trivialTheory R)) V := by
  refine ⟨fun Y => (TensorProduct.rid R (V.obj Y)).toModuleIso, fun {Y Y'} w => ?_⟩
  refine ModuleCat.hom_ext (TensorProduct.ext' fun (x : V.obj Y) (r : R) => ?_)
  show TensorProduct.rid R (V.obj Y') (TensorProduct.map (V.map w).hom LinearMap.id (x ⊗ₜ r)) =
    (V.map w).hom (TensorProduct.rid R (V.obj Y) (x ⊗ₜ r))
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul, map_smul]

/-- Characterisation (unit law): `V ⊕ 0 ≅ V` through the projection onto the first summand.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem isomorphic_directSum_zeroTheory (V : S.Cob ⥤q ModuleCat.{w} R) :
    Isomorphic (directSum ![V, zeroTheory R]) V := by
  refine ⟨fun Y => LinearEquiv.toModuleIso
    { toLinearMap := LinearMap.proj (R := R) (φ := fun i => (![V, zeroTheory R] i).obj Y) 0
      invFun := LinearMap.single R (fun i => (![V, zeroTheory R] i).obj Y) 0
      left_inv := fun x => funext fun i => ?_
      right_inv := fun v => Pi.single_eq_same (M := fun i => (![V, zeroTheory R] i).obj Y) 0 v },
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩
  fin_cases i
  · exact Pi.single_eq_same (M := fun i => (![V, zeroTheory R] i).obj Y) 0 (x 0)
  · exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _

/-- Non-instance (the splitting clause): for `V` nonzero on some surface, `V ⊕ V` is not
irreducible (the identity splitting has two nonzero summands), though it is nonzero.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem not_isIrreducible_directSum_self (V : S.Cob ⥤q ModuleCat.{v} R)
    (hV : ∃ Y, Nontrivial (V.obj Y)) : ¬ IsIrreducible (directSum ![V, V]) := by
  rintro ⟨-, h⟩
  obtain ⟨Y, hY⟩ := hV
  have hrefl : Isomorphic (directSum ![V, V]) (directSum ![V, V]) :=
    ⟨fun _ => Iso.refl _, fun _ => by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id,
      Category.id_comp]⟩
  rcases h V V hrefl with h' | h' <;> exact @not_nontrivial _ (h' Y) hY

/-- Degenerate case (the empty sum): the zero theory lies in `sumFamily G` for every family `G`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem zeroTheory_mem_sumFamily {ι : Type*} (G : ι → S.Cob ⥤q ModuleCat.{w} R) :
    zeroTheory R ∈ sumFamily G := by
  refine ⟨0, Fin.elim0, fun Y => ?_, fun _ => ?_⟩
  · have : Subsingleton ((zeroTheory (S := S) R).obj Y) := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton ((directSum fun i : Fin 0 => G (Fin.elim0 i)).obj Y) :=
      inferInstanceAs (Subsingleton (∀ i : Fin 0, (G (Fin.elim0 i)).obj Y))
    exact (LinearEquiv.ofSubsingleton _ _).toModuleIso
  · exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (h :=
      inferInstanceAs (Subsingleton (∀ i : Fin 0, _))) _ _)

/-- Characterisation (one-term sums): every member `G j` of the family lies in `sumFamily G`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem mem_sumFamily_self {ι : Type*} (G : ι → S.Cob ⥤q ModuleCat.{v} R) (j : ι) :
    G j ∈ sumFamily G :=
  ⟨1, fun _ => j,
    fun Y => (LinearEquiv.funUnique (Fin 1) R ((G j).obj Y)).symm.toModuleIso,
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)⟩

/-- Non-instance (only sums of members): over `R ≠ 0` the trivial theory is not a sum of
members of an empty family (such a sum is `0` on every surface, the trivial theory is `R`).
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem trivialTheory_notMem_sumFamily_of_isEmpty [Nontrivial R] {ι : Type*} [IsEmpty ι]
    (G : ι → S.Cob ⥤q ModuleCat.{w} R) : trivialTheory R ∉ sumFamily G := by
  rintro ⟨m, j, e, -⟩
  have : IsEmpty (Fin m) := ⟨fun i => isEmptyElim (j i)⟩
  have : Subsingleton ((directSum fun i => G (j i)).obj (𝟙_ S.Cob)) :=
    inferInstanceAs (Subsingleton (∀ i : Fin m, (G (j i)).obj (𝟙_ S.Cob)))
  exact zero_ne_one (α := R) ((e (𝟙_ S.Cob)).toLinearEquiv.injective (Subsingleton.elim _ _))

/-- Degenerate case (leastness): the closure of the empty family is empty.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem starClosure_empty : starClosure (∅ : Set (S.Cob ⥤q ModuleCat.{v} R)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hV =>
    Set.notMem_empty _ (hV ∅ subset_rfl (fun _ h => (Set.notMem_empty _ h).elim)
      (fun _ h => (Set.notMem_empty _ h).elim) (fun _ h => (Set.notMem_empty _ h).elim)
      fun _ h => (Set.notMem_empty _ h).elim)

/-- Characterisation: `Q₀ ⊆ starClosure Q₀`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem subset_starClosure (Q₀ : Set (S.Cob ⥤q ModuleCat.{v} R)) : Q₀ ⊆ starClosure Q₀ :=
  fun _ hV _ h₀ _ _ _ _ => h₀ hV

/-- Characterisation (closure under `⊗`): `V ⊗ V` lies in the closure of `{V}`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem tensorTheory_mem_starClosure_singleton (V : S.Cob ⥤q ModuleCat.{v} R) :
    tensorTheory V V ∈ starClosure {V} :=
  fun _ h₀ _ ht _ _ => ht _ (h₀ rfl) _ (h₀ rfl)

/-- Characterisation (closure under isomorphism): `V ∈ starClosure Q₀` and `V' ≅ V` give
`V' ∈ starClosure Q₀`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem mem_starClosure_of_isomorphic {Q₀ : Set (S.Cob ⥤q ModuleCat.{v} R)}
    {V V' : S.Cob ⥤q ModuleCat.{v} R} (hV : V ∈ starClosure Q₀) (h : Isomorphic V' V) :
    V' ∈ starClosure Q₀ :=
  fun Q h₀ hd ht hs hi => hi V (hV Q h₀ hd ht hs hi) V' h

/-- Characterisation (closure under isomorphism, a concrete instance): `1 ⊕ 0` lies in the
closure of `{1}`, for the trivial theory `1`, though it is not literally `1`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem directSum_trivialTheory_zeroTheory_mem_starClosure :
    directSum ![trivialTheory (S := S) R, zeroTheory R] ∈ starClosure {trivialTheory R} :=
  mem_starClosure_of_isomorphic (subset_starClosure _ rfl)
    (isomorphic_directSum_zeroTheory (trivialTheory R))

end TQFT

namespace FrohmanNicasTQFT

/-- Characterisation: a Torelli mapping class acts as `1` on `V_FN(Σ) = Λ^* H₁(Σ; ℤ)`.
Catalogue: qt-con-frohman-nicas-tqft. -/
theorem map_eq_id_of_isTorelli (F : FrohmanNicasTQFT S) {Y : ClosedOrientedManifold.{u} 2}
    {f : Diffeomorph (𝓡 2) (𝓡 2) Y Y ∞} {W : Cobordism Y Y} (hf : IsTorelli f)
    (hW : W.IsMappingCylinderFun f) : F.toTQFT.map (X := Y) (Y := Y) W.toClass = 𝟙 _ := by
  rw [F.map_mappingCylinder Y f W hf.1 hW, hf.homologyMap_eq_id]
  have h1 : ∀ A : AddCommGrpCat.{u},
      ModuleCat.ofHom
          (ExteriorAlgebra.map (AddCommGrpCat.Hom.hom (𝟙 A)).toIntLinearMap).toLinearMap =
        𝟙 (ModuleCat.of ℤ (ExteriorAlgebra ℤ A)) := by
    intro A
    have h : (AddCommGrpCat.Hom.hom (𝟙 A)).toIntLinearMap = LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [h, ExteriorAlgebra.map_id]
    rfl
  rw [h1, Category.id_comp, Iso.hom_inv_id]

/-- Characterisation: the Frohman–Nicas theory itself is homological.
Catalogue: qt-con-frohman-nicas-tqft. -/
theorem isHomological_toTQFT (F : FrohmanNicasTQFT S) : IsHomological F.toTQFT :=
  fun _ _ _ _ hf hW => F.map_eq_id_of_isTorelli hf hW

/-- Characterisation: each Lefschetz component `V^(j)` is homological, read off `V_FN` through the
natural splitting `decomp`.
Catalogue: qt-con-frohman-nicas-tqft. -/
theorem component_isHomological (F : FrohmanNicasTQFT S) (j : ℤ) :
    IsHomological (F.component j) := by
  intro Y _ f W hf hW
  have h := F.decomp_map (Y := Y) (Y' := Y) W.toClass
  rw [F.map_eq_id_of_isTorelli hf hW, Category.id_comp] at h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have key := DFunLike.congr_fun
    (ConcreteCategory.congr_hom h ((F.decomp Y).inv (DFinsupp.single j x))) j
  simp only [Iso.inv_hom_id_apply, DFinsupp.single_apply, ↓reduceDIte, ModuleCat.hom_comp,
    ConcreteCategory.hom_ofHom, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single] at key
  exact key.symm

/-- Characterisation (the pinned grading): on a surface with `rank H₁ = 2g` the `Λ⁰` component
`V^(-g)` is free of rank `1` (additively isomorphic to `ℤ`).
Catalogue: qt-con-frohman-nicas-tqft. -/
theorem nonempty_component_neg_addEquiv (F : FrohmanNicasTQFT S)
    (Y : ClosedOrientedManifold.{u} 2) (g : ℕ)
    (hg : Module.finrank ℤ ((𝓗₁).obj (TopCat.of Y)) = 2 * g) :
    Nonempty ((F.component (-g)).obj Y ≃+ ℤ) := by
  obtain ⟨hinj, hrange⟩ := F.component_grading Y g (-g) hg
  simp only [add_neg_cancel, le_refl, ↓reduceIte, Int.toNat_zero] at hrange
  set φ := fun x : (F.component (-g)).obj Y =>
    (F.exteriorIso Y).hom ((F.decomp Y).inv (DFinsupp.single (-g) x)) with hφ
  have hmem : ∀ y, y ∈ Set.range φ ↔ ∃ r : ℤ, algebraMap ℤ _ r = y := fun y => by
    rw [hrange, SetLike.mem_coe, ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one]
  let ψ : (F.component (-g)).obj Y →+ ℤ :=
    { toFun := fun x => ExteriorAlgebra.algebraMapInv (φ x)
      map_zero' := by simp only [hφ, DFinsupp.single_zero, map_zero]
      map_add' := fun x y => by simp only [hφ, DFinsupp.single_add, map_add] }
  refine ⟨AddEquiv.ofBijective ψ ⟨fun x y hxy => hinj ?_, fun r => ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hmem (φ x)).1 ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := (hmem (φ y)).1 ⟨y, rfl⟩
    change ExteriorAlgebra.algebraMapInv (φ x) = ExteriorAlgebra.algebraMapInv (φ y) at hxy
    rw [← ha, ← hb, ExteriorAlgebra.algebraMap_leftInverse _ a,
      ExteriorAlgebra.algebraMap_leftInverse _ b] at hxy
    rw [← ha, ← hb, hxy]
  · obtain ⟨x, hx⟩ := (hmem (algebraMap ℤ _ r)).2 ⟨r, rfl⟩
    exact ⟨x, show ExteriorAlgebra.algebraMapInv (φ x) = r by
      rw [hx]; exact ExteriorAlgebra.algebraMap_leftInverse _ r⟩

/-- Characterisation (easiest instance): each Lefschetz component `V^(j)` lies in `Q₀`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem component_mem_familyQ₀ (F : FrohmanNicasTQFT S) (j : ℤ) :
    F.component j ∈ F.familyQ₀ :=
  ⟨1, fun _ => j,
    fun Y => (LinearEquiv.funUnique (Fin 1) ℤ ((F.component j).obj Y)).symm.toModuleIso,
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => rfl)⟩

/-- Characterisation: `Q₀ ⊆ Q*`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem familyQ₀_subset_familyQStar (F : FrohmanNicasTQFT S) : F.familyQ₀ ⊆ F.familyQStar :=
  fun _ hV _ h₀ _ _ _ _ => h₀ hV

/-- Characterisation: the tensor product of two members of `Q₀` lies in `Q*`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem tensor_mem_familyQStar (F : FrohmanNicasTQFT S) {V₁ V₂ : S.Cob ⥤q ModuleCat.{u} ℤ}
    (h₁ : V₁ ∈ F.familyQ₀) (h₂ : V₂ ∈ F.familyQ₀) : tensorTheory V₁ V₂ ∈ F.familyQStar :=
  fun _ h₀ _ ht _ _ => ht _ (h₀ h₁) _ (h₀ h₂)

/-- Characterisation: `Q*` is a family of theories up to isomorphism (`V ∈ Q*`, `V' ≅ V` give
`V' ∈ Q*`), so membership does not depend on the carrier chosen.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem mem_familyQStar_of_isomorphic (F : FrohmanNicasTQFT S)
    {V V' : S.Cob ⥤q ModuleCat.{u} ℤ} (hV : V ∈ F.familyQStar) (h : Isomorphic V' V) :
    V' ∈ F.familyQStar :=
  fun Q h₀ hd ht hs hi => hi V (hV Q h₀ hd ht hs hi) V' h

end FrohmanNicasTQFT

namespace TQFT

/-- Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem directSum_mem_starClosure {Q₀ : Set (S.Cob ⥤q ModuleCat.{v} R)}
    {V₁ V₂ : S.Cob ⥤q ModuleCat.{v} R} (h₁ : V₁ ∈ starClosure Q₀) (h₂ : V₂ ∈ starClosure Q₀) :
    directSum ![V₁, V₂] ∈ starClosure Q₀ :=
  fun Q h₀ hd ht hs hi => hd _ (h₁ Q h₀ hd ht hs hi) _ (h₂ Q h₀ hd ht hs hi)

/-- Characterisation (closure under `⊕` and `⊗`; no ring laws shown w.r.t. `⊕` and `⊗`): when
the zero theory lies in `Q₀`, `starClosure Q₀` contains it and is closed under `⊕` and `⊗` of its
members.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem starClosure_isSemiringFamily {Q₀ : Set (S.Cob ⥤q ModuleCat.{w} R)}
    (h0 : zeroTheory R ∈ Q₀) :
    zeroTheory R ∈ starClosure Q₀ ∧
      (∀ V₁ ∈ starClosure Q₀, ∀ V₂ ∈ starClosure Q₀, directSum ![V₁, V₂] ∈ starClosure Q₀) ∧
      ∀ V₁ ∈ starClosure Q₀, ∀ V₂ ∈ starClosure Q₀, tensorTheory V₁ V₂ ∈ starClosure Q₀ :=
  ⟨subset_starClosure Q₀ h0, fun _ h₁ _ h₂ => directSum_mem_starClosure h₁ h₂,
    fun _ h₁ _ h₂ Q h₀ hd ht hs hi => ht _ (h₁ Q h₀ hd ht hs hi) _ (h₂ Q h₀ hd ht hs hi)⟩

/-- Non-degenerate instance (a sum of two nonzero members): over a field `K`, `T ⊕ T` lies in the
closure of `{T}`, for the trivial theory `T`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem directSum_trivialTheory_trivialTheory_mem_starClosure {K : Type w} [Field K] :
    directSum ![trivialTheory (S := S) K, trivialTheory K] ∈ starClosure {trivialTheory K} :=
  directSum_mem_starClosure (subset_starClosure _ rfl) (subset_starClosure _ rfl)

end TQFT

namespace FrohmanNicasTQFT

/-- Record (conditional; no `FrohmanNicasTQFT` is built): for `A, B, C ∈ Q₀`, the sum
`(A ⊗ B) ⊕ C` lies in `Q*`.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
theorem directSum_tensor_mem_familyQStar (F : FrohmanNicasTQFT S)
    {V₁ V₂ V₃ : S.Cob ⥤q ModuleCat.{u} ℤ} (h₁ : V₁ ∈ F.familyQ₀) (h₂ : V₂ ∈ F.familyQ₀)
    (h₃ : V₃ ∈ F.familyQ₀) : directSum ![tensorTheory V₁ V₂, V₃] ∈ F.familyQStar :=
  directSum_mem_starClosure (F.tensor_mem_familyQStar h₁ h₂) (F.familyQ₀_subset_familyQStar h₃)

end FrohmanNicasTQFT

namespace ComplementaryLemmas.Homological

/-- The functors are half-projective with parameter `1`. -/
theorem isHalfProjective_one (F : S.Cob ⥤ ModuleCat.{v} R) :
    IsHalfProjective 1 F.toPrefunctor := by
  refine ⟨F.map_id, fun _ _ _ _ _ => 1, fun {Y₀ Y₁ Y₂} W₁ W₂ W h => ?_⟩
  rw [one_pow, Units.val_one, one_mul, one_smul]
  exact (congrArg (F.map (X := Y₀) (Y := Y₂)) h.symm).trans
    (F.map_comp (X := Y₀) (Y := Y₁) (Z := Y₂) W₁.toClass W₂.toClass)

/-- A theory in which every cobordism acts as `c` is half-projective for `c = 1` only. -/
theorem eq_one_of_isHalfProjective {x c : R} (h : IsHalfProjective x (scalarTheory (S := S) c)) :
    c = 1 := by
  have h1 : (c • (Pi.single 0 1 : Fin 2 → R)) 0 = (Pi.single 0 1 : Fin 2 → R) 0 :=
    congrArg (fun g => g.hom (Pi.single 0 1) 0) (h.1 (𝟙_ S.Cob))
  simpa using h1

/-- A half-projective theory sends a composite to zero if it sends the first factor to zero. -/
theorem map_comp_eq_zero {x : R} {V : S.Cob ⥤q ModuleCat.{v} R} (h : IsHalfProjective x V)
    {X Y Z : S.Cob} {f : X ⟶ Y} (hf : V.map f = 0) (g : Y ⟶ Z) : V.map (f ≫ g) = 0 := by
  obtain ⟨-, u, hu⟩ := h
  obtain ⟨W₁, rfl⟩ := Quot.exists_rep f
  obtain ⟨W₂, rfl⟩ := Quot.exists_rep g
  obtain ⟨W, hW⟩ := Quot.exists_rep (Quot.mk _ W₁ ≫ Quot.mk _ W₂ : X ⟶ Z)
  refine (congrArg V.map hW.symm).trans ((hu W₁ W₂ W hW.symm).trans ?_)
  rw [show V.map (X := X) (Y := Y) W₁.toClass = 0 from hf, Limits.zero_comp]
  exact smul_zero _

/-- If the parameter is zero, a composite has value zero unless the pieces are glued along a forest:
for instance if two connected pieces are glued along a surface with two components. -/
theorem map_eq_zero_of_gluingDefect_ne_zero {V : S.Cob ⥤q ModuleCat.{v} R}
    (hV : IsHalfProjective 0 V) {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} 2} {W₁ : Cobordism Y₀ Y₁}
    {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂} (h : C.comp W₁.toClass W₂.toClass = W.toClass)
    (hμ : W₁.gluingDefect W₂ W ≠ 0) : V.map (X := Y₀) (Y := Y₂) W.toClass = 0 := by
  obtain ⟨-, u, hu⟩ := hV
  refine (hu W₁ W₂ W h).trans ?_
  rw [zero_pow hμ, mul_zero]
  exact zero_smul R (V.map (X := Y₀) (Y := Y₁) W₁.toClass ≫ V.map (X := Y₁) (Y := Y₂) W₂.toClass)

/-- A summand of a half-projective theory, natural in cobordisms, is half-projective. -/
theorem isHalfProjective_of_retract {x : R} {V V' : S.Cob ⥤q ModuleCat.{v} R}
    (h : IsHalfProjective x V) (i : ∀ Y, V'.obj Y ⟶ V.obj Y) (p : ∀ Y, V.obj Y ⟶ V'.obj Y)
    (hip : ∀ Y, i Y ≫ p Y = 𝟙 _)
    (hi : ∀ {Y Z : S.Cob} (f : Y ⟶ Z), V'.map f ≫ i Z = i Y ≫ V.map f) :
    IsHalfProjective x V' := by
  have key {Y Z : S.Cob} (f : Y ⟶ Z) : V'.map f = i Y ≫ V.map f ≫ p Z := by
    rw [← Category.assoc, ← hi, Category.assoc, hip, Category.comp_id]
  have hc {X Y Z : S.Cob} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (c : R)
      (h : V.map k = c • (V.map f ≫ V.map g)) : V'.map k = c • (V'.map f ≫ V'.map g) := by
    rw [key k, h, key g, Linear.smul_comp, Linear.comp_smul, ← Category.assoc (V'.map f), hi]
    simp only [Category.assoc]
  obtain ⟨hid, u, hu⟩ := h
  exact ⟨fun Y => by rw [key, hid, Category.id_comp, hip], u, fun {Y₀ Y₁ Y₂} W₁ W₂ W h =>
    hc (X := Y₀) (Y := Y₁) (Z := Y₂) W₁.toClass W₂.toClass W.toClass _ (hu W₁ W₂ W h)⟩

/-- The Lefschetz components of a Frohman–Nicas theory are half-projective, too. -/
theorem isHalfProjective_component (F : FrohmanNicasTQFT S) (j : ℤ) :
    IsHalfProjective 0 (F.component j) := by
  have hom {A B : ModuleCat.{u} ℤ} (f : A →+ B) : ∃ g : A ⟶ B, ∀ a, g.hom a = f a :=
    ⟨ModuleCat.ofHom ⟨f.toAddHom, fun n a => by simpa using map_intCast_smul f ℤ ℤ n a⟩,
      fun _ => rfl⟩
  choose i hi using fun Y => hom (A := (F.component j).obj Y)
    (B := ModuleCat.of ℤ (Π₀ j, (F.component j).obj Y))
    (DFinsupp.singleAddHom (fun j => (F.component j).obj Y) j)
  choose p hp using fun Y => hom (A := ModuleCat.of ℤ (Π₀ j, (F.component j).obj Y))
    (B := (F.component j).obj Y) (DFinsupp.evalAddMonoidHom j)
  refine isHalfProjective_of_retract F.isHalfProjective (fun Y => i Y ≫ (F.decomp Y).inv)
    (fun Y => (F.decomp Y).hom ≫ p Y) (fun Y => ?_) fun {Y Z} f => ?_
  · rw [Category.assoc, Iso.inv_hom_id_assoc]
    ext x
    exact (hp Y _).trans ((congrArg (DFinsupp.evalAddMonoidHom j) (hi Y x)).trans
      DFinsupp.single_eq_same)
  · rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc, F.decomp_map,
      Iso.inv_hom_id_assoc]
    ext x : 2
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hi, hi]
    exact (DFinsupp.mapRange_single (f := fun j => ((F.component j).map f).hom)
      (hf := fun j => map_zero _)).symm

/-- The value of a cobordism with a left inverse is not zero. So the values away from the mapping
cylinders of a Frohman–Nicas theory cannot be replaced by zero. -/
theorem map_ne_zero_of_comp_eq_id (F : FrohmanNicasTQFT S) {Y Z : S.Cob} (f : Y ⟶ Z) (g : Z ⟶ Y)
    (h : f ≫ g = 𝟙 Y) : F.toTQFT.map f ≠ 0 := by
  intro hf
  have hc := map_comp_eq_zero F.isHalfProjective hf g
  rw [h, F.isHalfProjective.1] at hc
  have h2 : (F.exteriorIso Y).hom ((F.exteriorIso Y).inv 1) = 0 := by
    rw [show (F.exteriorIso Y).inv 1 = 0 from
      congrArg (fun e => e.hom ((F.exteriorIso Y).inv 1)) hc, map_zero]
  rw [Iso.inv_hom_id_apply] at h2
  exact one_ne_zero h2

/-- The closed value may be taken on any cut along the empty surface. -/
theorem closedValue_eq_of_isCutOf (V : S.Cob ⥤q ModuleCat.{v} R) {M : ClosedOrientedManifold.{u} 3}
    {W : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob)}
    (hW : W.IsCutOf M (.const _ 0)) :
    closedValue V M = LinearMap.trace R (V.obj (𝟙_ S.Cob)) (V.map W.toClass).hom := by
  have h : ∃ W : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob),
      W.IsCutOf M (.const _ 0) := ⟨W, hW⟩
  have : IsEmpty (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) :=
    S.toDisjointUnionMonoidal.isEmpty_tensorUnit
  unfold closedValue
  rw [dif_pos h]
  exact congrArg (fun e => LinearMap.trace R (V.obj (𝟙_ S.Cob)) (V.map e).hom)
    (toClass_eq_of_isCutOf h.choose_spec hW)

section Splittings

variable {Y : S.Cob} {M M' : ClosedOrientedManifold.{u} 3}
  {W W' : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob)}
  {W₁ W₁' : Cobordism (𝟙_ S.Cob) Y} {W₂ W₂' : Cobordism Y (𝟙_ S.Cob)}

/-- The values of a half-projective theory on closed manifolds are tied to its values on the pieces
of a splitting along a surface `Y`. Let `M` be split into `W₁`, `W₂` and `M'` into `W₁'`, `W₂'` with
the same homology relations, and let a second half-projective theory have the same values on the
cobordisms `∅ → Y` and `Y → ∅`. Then the values of both theories on `M` and `M'` have the same
quotient. -/
theorem closedValue_mul_closedValue {x x' : R} {V : S.Cob ⥤q ModuleCat.{v} R}
    (hV : IsHalfProjective x V) {m : ∀ {Y Z : S.Cob}, (Y ⟶ Z) → (V.obj Y ⟶ V.obj Z)}
    (hm : IsHalfProjective x' ⟨V.obj, m⟩) (hi : ∀ f : 𝟙_ S.Cob ⟶ Y, m f = V.map f)
    (ho : ∀ f : Y ⟶ 𝟙_ S.Cob, m f = V.map f) (hW : W.IsCutOf M (.const _ 0))
    (hW' : W'.IsCutOf M' (.const _ 0)) (hc : C.comp W₁.toClass W₂.toClass = W.toClass)
    (hc' : C.comp W₁'.toClass W₂'.toClass = W'.toClass)
    (h₁ : homologyRelation W₁ = homologyRelation W₁')
    (h₂ : homologyRelation W₂ = homologyRelation W₂')
    (hd : W₁.gluingDefect W₂ W = W₁'.gluingDefect W₂' W') :
    closedValue V M * closedValue ⟨V.obj, m⟩ M' = closedValue V M' * closedValue ⟨V.obj, m⟩ M := by
  obtain ⟨-, u, hu⟩ := hV
  obtain ⟨-, u', hu'⟩ := hm
  have key (c : R) (e : 𝟙_ S.Cob ⟶ 𝟙_ S.Cob) (f : 𝟙_ S.Cob ⟶ Y) (g : Y ⟶ 𝟙_ S.Cob)
      (n : ∀ {Y Z : S.Cob}, (Y ⟶ Z) → (V.obj Y ⟶ V.obj Z)) (hf : n f = V.map f)
      (hg : n g = V.map g) (h : n e = c • (n f ≫ n g)) :
      LinearMap.trace R (V.obj (𝟙_ S.Cob)) (n e).hom =
        c * LinearMap.trace R (V.obj (𝟙_ S.Cob)) (V.map f ≫ V.map g).hom := by
    rw [h, hf, hg, ModuleCat.hom_smul, map_smul, smul_eq_mul]
  rw [closedValue_eq_of_isCutOf V hW, closedValue_eq_of_isCutOf V hW',
    closedValue_eq_of_isCutOf _ hW, closedValue_eq_of_isCutOf _ hW',
    key _ W.toClass W₁.toClass W₂.toClass V.map rfl rfl (hu W₁ W₂ W hc),
    key _ W'.toClass W₁'.toClass W₂'.toClass V.map rfl rfl (hu W₁' W₂' W' hc'),
    key _ W.toClass W₁.toClass W₂.toClass m (hi _) (ho _) (hu' W₁ W₂ W hc),
    key _ W'.toClass W₁'.toClass W₂'.toClass m (hi _) (ho _) (hu' W₁' W₂' W' hc'), h₁, h₂, hd]
  ring

/-- In `k[y]/y²` a multiple `y a` with `a ∈ k` vanishes for `a = 0` only. -/
theorem eq_zero_of_root_mul_of_eq_zero {a : k}
    (h : AdjoinRoot.root (X ^ (1 + 1) : k[X]) * AdjoinRoot.of _ a = 0) : a = 0 := by
  rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_mul, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff] at h
  simpa using h 1 (by simp)

/-- The function `λ` of a theory of Casson type is fixed by the values on the pieces of splittings,
up to an additive constant: for homology spheres `M` and `M'` as in `closedValue_mul_closedValue`,
the second theory has the same difference `λ(M) - λ(M')`. So the same values on pieces cannot serve
the Casson invariant and the function `0`. -/
theorem casson_sub_casson_eq [Invertible (6 : k)]
    {casson casson' : ClosedOrientedManifold.{u} 3 → ℤ}
    {V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ (1 + 1) : k[X]))} (hV : IsCassonType casson V)
    {m : ∀ {Y Z : S.Cob}, (Y ⟶ Z) → (V.obj Y ⟶ V.obj Z)}
    (hm : IsCassonType casson' ⟨V.obj, m⟩) (hi : ∀ f : 𝟙_ S.Cob ⟶ Y, m f = V.map f)
    (ho : ∀ f : Y ⟶ 𝟙_ S.Cob, m f = V.map f)
    (hM : ConnectedSpace M ∧ Subsingleton ((𝓗₁).obj (TopCat.of M)))
    (hM' : ConnectedSpace M' ∧ Subsingleton ((𝓗₁).obj (TopCat.of M')))
    (hW : W.IsCutOf M (.const _ 0)) (hW' : W'.IsCutOf M' (.const _ 0))
    (hc : C.comp W₁.toClass W₂.toClass = W.toClass)
    (hc' : C.comp W₁'.toClass W₂'.toClass = W'.toClass)
    (h₁ : homologyRelation W₁ = homologyRelation W₁')
    (h₂ : homologyRelation W₂ = homologyRelation W₂')
    (hd : W₁.gluingDefect W₂ W = W₁'.gluingDefect W₂' W') :
    (casson M - casson M' : k) = casson' M - casson' M' := by
  obtain ⟨⟨x, hx⟩, -, hV⟩ := hV
  obtain ⟨⟨x', hx'⟩, -, hV'⟩ := hm
  have h := closedValue_mul_closedValue hx hx' hi ho hW hW' hc hc' h₁ h₂ hd
  rw [hV M hM.1 hM.2, hV M' hM'.1 hM'.2, hV' M hM.1 hM.2, hV' M' hM'.1 hM'.2] at h
  have h0 : AdjoinRoot.root (X ^ (1 + 1) : k[X]) ^ (1 + 1) = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have h1 : ⅟6 * ((casson M : k) - casson M' - (casson' M - casson' M')) = 0 := by
    refine eq_zero_of_root_mul_of_eq_zero ?_
    simp only [map_mul, map_sub] at h ⊢
    linear_combination h - (AdjoinRoot.of _ (⅟6 : k)) ^ 2 * (AdjoinRoot.of _ (casson M : k) *
      AdjoinRoot.of _ (casson' M' : k) - AdjoinRoot.of _ (casson M' : k) *
      AdjoinRoot.of _ (casson' M : k)) * h0
  have h2 := congrArg (fun a => 6 * a) h1
  simp only [mul_invOf_cancel_left', mul_zero] at h2
  exact sub_eq_zero.1 h2

end Splittings

end ComplementaryLemmas.Homological

end HomologicalTests
