/-
The complex of continuous cochains of a topological Lie algebra with values in a discrete module.
-/
import Canon.Algebra.Lie.ChevalleyEilenberg
import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley
import Canon.ClassicalLanglands.RelativeDeRham
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Continuous cohomology of Lie algebras

Let `L` be a topological Lie algebra over `k`.  A module over the enveloping algebra of `L` is
discrete if each of its vectors is killed by an open subspace of `L`.  For a subalgebra `𝔞` of `L`
the continuous alternating maps from `𝔞` to a discrete module `M` form the Chevalley–Eilenberg
complex `C^•(𝔞, M)`, and the cohomology of this complex is the continuous cohomology of `𝔞`.

## Main definitions

All names are in `ComplementaryLemmas.ContinuousCochains`.

* `differential k 𝔤 M n`: the differential of the Chevalley–Eilenberg complex.
* `complex k 𝔤 M hM`: the complex of continuous cochains, with terms in all integer degrees.
* `discreteModules k L`: the discrete modules.
* `cochains 𝔞`: the functor `C^•(𝔞, -)` on the discrete modules over `L`.
-/

universe u v w

noncomputable section

open CategoryTheory

namespace ComplementaryLemmas.ContinuousCochains

open ClassicalLanglands.DeRhamForm LieModule.Cohomology AlternatingMap

section Differential

variable {k : Type u} [CommRing k] {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- A Lie algebra over `k` acts on `k` by zero. -/
@[reducible] def zeroAction : LieRingModule 𝔤 k where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] zeroAction

omit [LieAlgebra k 𝔤] in
/-- The action on `k` is zero. -/
theorem zeroAction_lie (x : 𝔤) (a : k) : ⁅x, a⁆ = 0 := rfl

/-- With the zero action on `k`, a Lie algebra over `k` is a Lie–Rinehart ring over `k`. -/
theorem lieRinehartRing : LieRinehartRing k 𝔤 where
  lie_smul_eq_mul' _ _ _ := (mul_zero _).symm
  leibniz_mul_right' a b x := by simp [zeroAction_lie]
  leibniz_smul_right' x y a := by simp [zeroAction_lie]

attribute [local instance] lieRinehartRing

variable {M : Type w} [AddCommGroup M] [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M]

/-- A representation of a Lie algebra over `k` is a flat connection. -/
theorem isFlatConnection : ClassicalLanglands.IsFlatConnection k 𝔤 M where
  smul_lie := smul_lie
  lie_smul x a m := by simp [zeroAction_lie]

attribute [local instance] isFlatConnection

omit [LieRingModule 𝔤 M] [LieModule k 𝔤 M] in
/-- Constants have the differential zero. -/
theorem wedgeD_eq_zero (a : k) : ∀ (n : ℕ) (θ : 𝔤 [⋀^Fin n]→ₗ[k] M), wedgeD a n θ = 0
  | 0, θ => ext_curryLeft fun x => by
    rw [curryLeft_wedgeD_zero, zeroAction_lie, zero_smul, curryLeft_zero, LinearMap.zero_apply]
  | n + 1, θ => ext_curryLeft fun x => by
    rw [curryLeft_wedgeD, wedgeD_eq_zero a n, zeroAction_lie, zero_smul, sub_zero, curryLeft_zero,
      LinearMap.zero_apply]

variable (k 𝔤 M) in
/-- The differential of the Chevalley–Eilenberg complex: `d c (x) = x · c` in degree zero and
`(d c) (x, -) = x · c - d (c (x, -))` in higher degrees, where `x · c` is the Lie derivative. -/
def differential (n : ℕ) : (𝔤 [⋀^Fin n]→ₗ[k] M) →ₗ[k] (𝔤 [⋀^Fin (n + 1)]→ₗ[k] M) where
  __ := diff n
  map_smul' a θ := by
    have h := (diffData (A := k) (L := 𝔤) (N := M) n).2.1 a θ
    rw [wedgeD_eq_zero, zero_add] at h
    exact h

/-- The Chevalley–Eilenberg complex is a complex. -/
theorem differential_differential (n : ℕ) (θ : 𝔤 [⋀^Fin n]→ₗ[k] M) :
    differential k 𝔤 M (n + 1) (differential k 𝔤 M n θ) = 0 :=
  diff_diff n θ

variable [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤]

omit [LieRingModule 𝔤 M] [LieModule k 𝔤 M] [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤] in
/-- A family of forms is locally constant when it is so as a family with one more parameter. -/
theorem isLocallyConstant_curryLeft {X : Type v} [TopologicalSpace X] {n : ℕ}
    {f : X → 𝔤 [⋀^Fin (n + 1)]→ₗ[k] M} :
    IsLocallyConstant (fun p : (X × 𝔤) × (Fin n → 𝔤) => (f p.1.1).curryLeft p.1.2 p.2) ↔
      IsLocallyConstant fun p : X × (Fin (n + 1) → 𝔤) => f p.1 p.2 := by
  constructor
  · intro h
    have := h.comp_continuous (f := fun p : X × (Fin (n + 1) → 𝔤) =>
      ((p.1, p.2 0), fun i => p.2 i.succ)) (by fun_prop)
    refine (congrArg IsLocallyConstant (funext fun p => ?_)).mp this
    exact congrArg (f p.1) (Fin.cons_self_tail p.2)
  · intro h
    refine h.comp_continuous (f := fun p : (X × 𝔤) × (Fin n → 𝔤) =>
      (p.1.1, Matrix.vecCons p.1.2 p.2)) (continuous_fst.fst.prodMk (continuous_pi fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_fst.snd
    · exact (continuous_apply i).comp continuous_snd

omit [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤] in
/-- The Lie derivative in degree zero. -/
theorem lieDeriv_zero (x : 𝔤) (θ : 𝔤 [⋀^Fin 0]→ₗ[k] M) (v : Fin 0 → 𝔤) :
    lieDeriv 0 x θ v = ⁅x, θ v⁆ := by
  rw [Subsingleton.elim v ![], lieDeriv_zero_apply]

/-- On a discrete module the Lie derivative keeps locally constant families of forms. -/
theorem isLocallyConstant_lieDeriv (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) :
    ∀ (n : ℕ) {X : Type v} [TopologicalSpace X] {f : X → 𝔤 [⋀^Fin n]→ₗ[k] M},
      IsLocallyConstant (fun p : X × (Fin n → 𝔤) => f p.1 p.2) →
      IsLocallyConstant fun p : (X × 𝔤) × (Fin n → 𝔤) => lieDeriv n p.1.2 (f p.1.1) p.2
  | 0, X, _, f, h => by
    simp only [lieDeriv_zero]
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun p => ?_
    have h1 : ∀ᶠ q : (X × 𝔤) × (Fin 0 → 𝔤) in nhds p, f q.1.1 q.2 = f p.1.1 p.2 :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto p |>.eventually
        (h.eventually_eq (p.1.1, p.2))
    have h2 : ∀ᶠ q : (X × 𝔤) × (Fin 0 → 𝔤) in nhds p, ⁅q.1.2 - p.1.2, f p.1.1 p.2⁆ = 0 :=
      ((hM (f p.1.1 p.2)).preimage (continuous_fst.snd.sub continuous_const)).mem_nhds (by simp)
    filter_upwards [h1, h2] with q hq hq'
    rw [hq, ← sub_eq_zero, ← sub_lie, hq']
  | n + 1, X, _, f, h => by
    refine (isLocallyConstant_curryLeft (f := fun q : X × 𝔤 => lieDeriv (n + 1) q.2 (f q.1))).1 ?_
    have h' := isLocallyConstant_curryLeft.2 h
    have h1 := (isLocallyConstant_lieDeriv hM n (f := fun q : X × 𝔤 => (f q.1).curryLeft q.2)
      h').comp_continuous (f := fun p : ((X × 𝔤) × 𝔤) × (Fin n → 𝔤) =>
        (((p.1.1.1, p.1.2), p.1.1.2), p.2)) (by fun_prop)
    have h2 := h'.comp_continuous (f := fun p : ((X × 𝔤) × 𝔤) × (Fin n → 𝔤) =>
      ((p.1.1.1, ⁅p.1.1.2, p.1.2⁆), p.2)) (by
        have := (ContinuousLieBracket.continuous_lie (L := 𝔤)).comp
          (continuous_fst.fst.snd.prodMk continuous_fst.snd :
            Continuous fun p : ((X × 𝔤) × 𝔤) × (Fin n → 𝔤) => (p.1.1.2, p.1.2))
        exact (continuous_fst.fst.fst.prodMk this).prodMk continuous_snd)
    simp only [curryLeft_lieDeriv]
    exact h1.sub h2

/-- On a discrete module the differential keeps locally constant families of forms. -/
theorem isLocallyConstant_diff (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) :
    ∀ (n : ℕ) {X : Type v} [TopologicalSpace X] {f : X → 𝔤 [⋀^Fin n]→ₗ[k] M},
      IsLocallyConstant (fun p : X × (Fin n → 𝔤) => f p.1 p.2) →
      IsLocallyConstant fun p : X × (Fin (n + 1) → 𝔤) => diff n (f p.1) p.2
  | 0, X, _, f, h => by
    refine (isLocallyConstant_curryLeft (f := fun t : X => diff 0 (f t))).1 ?_
    simp only [curryLeft_diff_zero]
    exact isLocallyConstant_lieDeriv hM 0 h
  | n + 1, X, _, f, h => by
    refine (isLocallyConstant_curryLeft (f := fun t : X => diff (n + 1) (f t))).1 ?_
    simp only [curryLeft_diff]
    exact (isLocallyConstant_lieDeriv hM (n + 1) h).sub (isLocallyConstant_diff hM n
      (f := fun q : X × 𝔤 => (f q.1).curryLeft q.2) (isLocallyConstant_curryLeft.2 h))

/-- On a discrete module the differential of a continuous cochain is continuous. -/
theorem differential_mem (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) {n : ℕ}
    {c : 𝔤 [⋀^Fin n]→ₗ[k] M} (hc : c ∈ continuousCochains k 𝔤 M n) :
    differential k 𝔤 M n c ∈ continuousCochains k 𝔤 M (n + 1) :=
  (isLocallyConstant_diff (X := PUnit) hM n (f := fun _ => c)
    (IsLocallyConstant.comp_continuous hc continuous_snd)).comp_continuous
      (f := fun v => (PUnit.unit, v)) (by fun_prop)

end Differential

section Naturality

attribute [local instance] zeroAction lieRinehartRing isFlatConnection

variable {k : Type u} [CommRing k] {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
  {M : Type w} [AddCommGroup M] [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M]
  {N : Type w} [AddCommGroup N] [Module k N] [LieRingModule 𝔤 N] [LieModule k 𝔤 N]

/-- The differential commutes with maps of representations. -/
theorem differential_comp (f : M →ₗ⁅k,𝔤⁆ N) (n : ℕ) (θ : 𝔤 [⋀^Fin n]→ₗ[k] M) :
    differential k 𝔤 N n (f.toLinearMap.compAlternatingMap θ) =
      f.toLinearMap.compAlternatingMap (differential k 𝔤 M n θ) :=
  AlternatingMap.ext fun v => (diff_map (f : M →+ N) id (fun _ _ => rfl) f.map_lie n θ _
    (fun _ => rfl) v).symm

end Naturality

section Complex

variable (k : Type u) [CommRing k] (𝔤 : Type v) [LieRing 𝔤] [LieAlgebra k 𝔤] [TopologicalSpace 𝔤]
  (M : Type w) [AddCommGroup M] [Module k M]

/-- The continuous cochains of degree `i`, for an integer `i`: the sequences of continuous cochains
of all degrees whose terms of degrees other than `i` are zero. -/
def ofDegree (i : ℤ) : Submodule k (∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M) where
  carrier := {c | ∀ n, c n ∈ continuousCochains k 𝔤 M n ∧ ((n : ℤ) ≠ i → c n = 0)}
  add_mem' hc hc' n := ⟨add_mem (hc n).1 (hc' n).1, fun h => by
    rw [Pi.add_apply, (hc n).2 h, (hc' n).2 h, add_zero]⟩
  zero_mem' n := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' r c hc n := ⟨Submodule.smul_mem _ r (hc n).1, fun h => by
    rw [Pi.smul_apply, (hc n).2 h, smul_zero]⟩

variable [LieRingModule 𝔤 M] [LieModule k 𝔤 M]

/-- The differential on the sequences of cochains. -/
def totalDifferential :
    (∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M) →ₗ[k] ∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M :=
  LinearMap.pi fun
    | 0 => 0
    | n + 1 => differential k 𝔤 M n ∘ₗ LinearMap.proj n

variable {k 𝔤 M}

omit [TopologicalSpace 𝔤] in
/-- The differential has the square zero. -/
theorem totalDifferential_totalDifferential (c : ∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M) :
    totalDifferential k 𝔤 M (totalDifferential k 𝔤 M c) = 0 := by
  funext n
  match n with
  | 0 => rfl
  | 1 => exact _root_.map_zero (differential k 𝔤 M 0)
  | n + 2 => exact differential_differential n (c n)

variable [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤]

/-- The differential raises the degree by one. -/
theorem totalDifferential_mem (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) {i : ℤ}
    {c : ∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M} (hc : c ∈ ofDegree k 𝔤 M i) :
    totalDifferential k 𝔤 M c ∈ ofDegree k 𝔤 M (i + 1) := by
  intro n
  match n with
  | 0 => exact ⟨zero_mem _, fun _ => rfl⟩
  | n + 1 =>
    refine ⟨differential_mem hM (hc n).1, fun h => ?_⟩
    change differential k 𝔤 M n (c n) = 0
    rw [(hc n).2 (by push_cast at h; omega), _root_.map_zero]

variable (k 𝔤 M) in
/-- The complex of continuous cochains of a topological Lie algebra `𝔤` with values in a discrete
module `M`, with zeros in negative degrees. -/
def complex (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) :
    CochainComplex (ModuleCat.{max v w} k) ℤ where
  X i := ModuleCat.of k (ofDegree k 𝔤 M i)
  d i j := if h : i + 1 = j then ModuleCat.ofHom ((totalDifferential k 𝔤 M).restrict
    fun _ hc => h ▸ totalDifferential_mem hM hc) else 0
  shape i j h := dif_neg h
  d_comp_d' i j l hij hjl := by
    rw [dif_pos (show i + 1 = j from hij), dif_pos (show j + 1 = l from hjl)]
    exact ModuleCat.hom_ext (LinearMap.ext fun c =>
      Subtype.ext (totalDifferential_totalDifferential c.1))

variable {N : Type w} [AddCommGroup N] [Module k N] [LieRingModule 𝔤 N] [LieModule k 𝔤 N]

/-- A map of representations acts on the sequences of cochains. -/
def mapCochains (f : M →ₗ⁅k,𝔤⁆ N) :
    (∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M) →ₗ[k] ∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] N :=
  LinearMap.pi fun n => f.toLinearMap.compAlternatingMapₗ k ∘ₗ LinearMap.proj n

omit [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤] [LieModule k 𝔤 M] [LieModule k 𝔤 N] in
/-- A map of representations keeps degrees. -/
theorem mapCochains_mem (f : M →ₗ⁅k,𝔤⁆ N) {i : ℤ} {c : ∀ n : ℕ, 𝔤 [⋀^Fin n]→ₗ[k] M}
    (hc : c ∈ ofDegree k 𝔤 M i) : mapCochains f c ∈ ofDegree k 𝔤 N i := fun n =>
  ⟨IsLocallyConstant.comp (hc n).1 f, fun h => by
    show f.toLinearMap.compAlternatingMapₗ k (c n) = 0
    rw [(hc n).2 h, _root_.map_zero]⟩

/-- A map of discrete modules gives a map of the complexes of continuous cochains. -/
def complexMap {hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}}
    {hN : ∀ m : N, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}} (f : M →ₗ⁅k,𝔤⁆ N) :
    complex k 𝔤 M hM ⟶ complex k 𝔤 N hN where
  f i := ModuleCat.ofHom ((mapCochains f).restrict fun _ hc => mapCochains_mem f hc)
  comm' i j hij := by
    simp only [complex, dif_pos (show i + 1 = j from hij)]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (funext fun n => ?_))
    match n with
    | 0 => exact (_root_.map_zero (f.toLinearMap.compAlternatingMapₗ k)).symm
    | n + 1 => exact differential_comp f n (c.1 n)

end Complex

section Functor

open UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (L : Type v) [LieRing L] [LieAlgebra k L]

section
variable {k L} (M : ModuleCat.{w} (UniversalEnvelopingAlgebra k L))

/-- A module over the enveloping algebra is a module over `k`. -/
@[reducible] def scalarModule : Module k M :=
  Module.compHom M (algebraMap k (UniversalEnvelopingAlgebra k L))

attribute [local instance] scalarModule

/-- A module over the enveloping algebra is a representation. -/
@[reducible] def lieRingModule : LieRingModule L M where
  bracket x m := ι k x • m
  add_lie x y m := by
    show ι k (x + y) • m = ι k x • m + ι k y • m
    rw [_root_.map_add, add_smul]
  lie_add x m n := smul_add _ m n
  leibniz_lie x y m := by
    show ι k x • ι k y • m = ι k ⁅x, y⁆ • m + ι k y • ι k x • m
    let := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra k L)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul,
      sub_add_cancel]

attribute [local instance] lieRingModule

/-- The representation of `scalarModule` and `lieRingModule` is linear over `k`. -/
theorem lieModule : LieModule k L M where
  smul_lie a x m := by
    show ι k (a • x) • m = algebraMap k (UniversalEnvelopingAlgebra k L) a • ι k x • m
    rw [_root_.map_smul, Algebra.smul_def, mul_smul]
  lie_smul a x m := by
    show ι k x • algebraMap k (UniversalEnvelopingAlgebra k L) a • m =
      algebraMap k (UniversalEnvelopingAlgebra k L) a • ι k x • m
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

end

attribute [local instance] scalarModule lieRingModule lieModule

variable [TopologicalSpace L]

/-- The discrete modules over a topological Lie algebra `L`: the modules over the enveloping algebra
in which each vector is killed by an open subspace of `L`. -/
def discreteModules : ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra k L)) :=
  fun M => ∀ m : M, IsOpen {x : L | ι k x • m = 0}

variable [IsTopologicalAddGroup L] [ContinuousLieBracket L] {k L} (𝔞 : LieSubalgebra k L)

/-- The bracket of a subalgebra is continuous. -/
instance : ContinuousLieBracket 𝔞 where
  continuous_lie := Continuous.subtype_mk ((ContinuousLieBracket.continuous_lie (L := L)).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)) _

/-- A subalgebra is a topological group under addition. -/
instance : IsTopologicalAddGroup 𝔞 :=
  inferInstanceAs (IsTopologicalAddGroup 𝔞.toSubmodule.toAddSubgroup)

/-- A homomorphism of modules over the enveloping algebra, as a map of representations of a
subalgebra. -/
def toLieModuleHom {M N : ModuleCat.{w} (UniversalEnvelopingAlgebra k L)} (f : M ⟶ N) :
    M →ₗ⁅k,𝔞⁆ N where
  toFun := f.hom
  map_add' := f.hom.map_add
  map_smul' a := f.hom.map_smul (algebraMap k (UniversalEnvelopingAlgebra k L) a)
  map_lie' {x m} := f.hom.map_smul (ι k (x : L)) m

/-- The functor `C^•(𝔞, -)` from the discrete modules over `L` to complexes, for a subalgebra `𝔞`:
the continuous cochains of `𝔞`, in the topology of `L`, with values in the module. -/
def cochains : (discreteModules.{u, v, w} k L).FullSubcategory ⥤
    CochainComplex (ModuleCat.{max v w} k) ℤ where
  obj M := complex k 𝔞 M.obj fun m => (M.property m).preimage continuous_subtype_val
  map f := complexMap (toLieModuleHom 𝔞 f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

end Functor

end ComplementaryLemmas.ContinuousCochains
