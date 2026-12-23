import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Mathlib.Topology.Homotopy.Equiv

/-!
# The pair `ℝ^d ⊂ ℝ^n` and the marked cube

In `ChainFactorization.MarkedCubes` the open cube with its slice stands for the pair
`ℝ^d ⊂ ℝ^n`, and a homotopy of framings has to preserve `ℝ^d ⊕ 0` along the submanifold.

* The framed diffeomorphism of `ℝ^n` onto the cube carries `ℝ^d` onto the slice and the rest into
  the rest, and its homotopy of framings preserves `ℝ^d ⊕ 0` (`squashHomeomorph_mem_axis_iff`,
  `mapsTo_path_squash`).
* A splitting of the framing along the submanifold can be asked for in addition: the space of
  morphisms with a path of splittings is homotopy equivalent to that of morphisms
  (`splitHomEquiv`).
* For `n ≤ d` a marked piece consists of the submanifold alone (`submanifold_of_le`).
-/

noncomputable section

namespace Checks.MarkedPairs

open CategoryTheory ChainFactorization FactorizationHomology
open scoped ContinuousMap unitInterval

variable {d n : ℕ}

/-! ### The cube and its slice -/

/-- The diffeomorphism of `ℝ^n` onto the cube carries `ℝ^d` onto the slice. -/
theorem squashHomeomorph_mem_axis_iff (x : Fin n → ℝ) :
    (squashHomeomorph n x : Fin n → ℝ) ∈ axis d n ↔ x ∈ axis d n :=
  forall₂_congr fun i _ => mul_eq_zero.trans (or_iff_left (invSqrt_pos (x i)).ne')

/-- The homotopy of framings of this diffeomorphism preserves `ℝ^d ⊕ 0`. -/
theorem mapsTo_path_squash (p : (FramedManifold.lin (1 : GLn n)).support) (t : I) :
    Set.MapsTo (((Emb1.squash n).path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      (axis d n) (axis d n) := fun v hv i hi => by
  change RectMap.diagCLM _ v i = 0
  rw [RectMap.diagCLM_apply, hv i hi, mul_zero]

/-- For `n ≤ d` the subspace `ℝ^d ⊕ 0` is all of `ℝ^n`. -/
theorem axis_eq_univ (h : n ≤ d) : axis d n = Set.univ :=
  Set.eq_univ_of_forall fun _ i hi => absurd (i.2.trans_le h) (not_lt.2 hi)

/-- For `n ≤ d` a marked piece consists of the submanifold alone. -/
theorem submanifold_of_le (h : n ≤ d) (a : MarkedCubes d n) :
    a.submanifold = {p | a.marked p.1 = true} :=
  Set.ext fun p => and_iff_left (by rw [axis_eq_univ h]; trivial)

/-! ### Splittings -/

variable (d n) in
/-- The splittings of `ℝ^d ⊕ 0 ⊂ ℝ^n`, as the linear retractions of `ℝ^n` onto the subspace. -/
def splittings : Set ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  {p | (∀ v, p v ∈ axis d n) ∧ ∀ v ∈ axis d n, p v = v}

variable (d n) in
/-- The standard splitting, with the complement `0 ⊕ ℝ^{n-d}`. -/
def truncate : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => if (i : ℕ) < d then ContinuousLinearMap.proj i else 0

/-- The standard splitting is a splitting. -/
theorem truncate_mem : truncate d n ∈ splittings d n := by
  refine ⟨fun v i hi => by simp [truncate, not_lt.2 hi], fun v hv => funext fun i => ?_⟩
  by_cases hi : (i : ℕ) < d
  · simp [truncate, hi]
  · simp [truncate, hi, hv i (not_lt.1 hi)]

/-- The inverse of an invertible matrix that preserves `ℝ^d ⊕ 0` preserves it as well. -/
theorem inv_mapsTo_axis {g : GLn n}
    (h : Set.MapsTo (g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n)) :
    Set.MapsTo ((g⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n) := by
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := axis d n
      add_mem' := fun hv hw i hi => by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv i hi => by rw [Pi.smul_apply, hv i hi, smul_zero] }
  have hinv : ∀ v, ((g⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      ((g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) = v := fun v =>
    congrArg (fun u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => u v) g.inv_mul
  let f : W →ₗ[ℝ] W :=
    ((g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).restrict h
  have hf : Function.Injective f := fun v w hvw => Subtype.ext <|
    (hinv v).symm.trans ((congrArg _ (congrArg Subtype.val hvw)).trans (hinv w))
  intro v hv
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hf ⟨v, hv⟩
  have hv' : (g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w = v := congrArg Subtype.val hw
  rw [← hv', hinv]
  exact w.2

variable (d) in
/-- The splitting carried to the standard one by a matrix. -/
def pullback (g : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ((g⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) * truncate d n * g

/-- The map that a matrix preserving `ℝ^d ⊕ 0` carries to the standard splitting is a splitting. -/
theorem pullback_mem {g : GLn n}
    (h : Set.MapsTo (g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n)) :
    pullback d g ∈ splittings d n :=
  ⟨fun _ => inv_mapsTo_axis h (truncate_mem.1 _), fun v hv =>
    (congrArg _ (truncate_mem.2 _ (h hv))).trans
      (congrArg (fun u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => u v) g.inv_mul)⟩

variable (d n) in
/-- The splitting that a matrix carries to the standard one depends continuously on the matrix. -/
theorem continuous_pullback : Continuous (pullback d : GLn n → _) :=
  ((Units.continuous_val.comp continuous_inv).mul continuous_const).mul Units.continuous_val

/-- A morphism with a splitting of each stage of its homotopy of framings along the submanifold,
from the standard splitting to the one that the differential carries to the standard one. -/
def SplitHom (a b : MarkedCubes d n) : Type :=
  {q : (a ⟶ b) × C(a.submanifold × I, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) //
    (∀ p t, q.2 (p, t) ∈ splittings d n) ∧ (∀ p, q.2 (p, 0) = truncate d n) ∧
      ∀ p, q.2 (p, 1) = pullback d (q.1.1.path (p.1, 1))}

instance (a b : MarkedCubes d n) : TopologicalSpace (SplitHom a b) :=
  instTopologicalSpaceSubtype

/-- The splittings that the stages of the homotopy of framings carry to the standard one. -/
def pullbacks {a b : MarkedCubes d n} (e : a ⟶ b) :
    C(a.submanifold × I, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  (⟨pullback d, continuous_pullback d n⟩ : C(GLn n, _)).comp
    (e.1.path.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(a.submanifold, a.pts)).prodMap
      (ContinuousMap.id I)))

/-- The splittings along the submanifold depend continuously on the morphism. -/
theorem continuous_pullbacks (a b : MarkedCubes d n) :
    Continuous (pullbacks : (a ⟶ b) → _) :=
  (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_precomp _).comp
    ((Emb1.continuous_path _ _).comp continuous_subtype_val))

/-- At every point of the submanifold and every stage of the homotopy of framings this map is a
splitting. -/
theorem pullbacks_mem {a b : MarkedCubes d n} (e : a ⟶ b) (p : a.submanifold) (t : I) :
    pullbacks e (p, t) ∈ splittings d n :=
  pullback_mem (e.2.2 p.1 p.2 t)

/-- At the first stage of the homotopy of framings the splitting is the standard one. -/
theorem pullbacks_zero {a b : MarkedCubes d n} (e : a ⟶ b) (p : a.submanifold) :
    pullbacks e (p, 0) = truncate d n := by
  change pullback d (e.1.path (p.1, 0)) = _
  rw [Emb1.path_zero, pullback, inv_one, Units.val_one, one_mul, mul_one]

/-- The splittings form a convex set. -/
theorem convex_splittings : Convex ℝ (splittings d n) := by
  intro p hp q hq s t _ _ hst
  refine ⟨fun v i hi => ?_, fun v hv => ?_⟩
  · change s * p v i + t * q v i = 0
    rw [hp.1 v i hi, hq.1 v i hi, mul_zero, mul_zero, add_zero]
  · change s • p v + t • q v = v
    rw [hp.2 v hv, hq.2 v hv, ← add_smul, hst, one_smul]

/-- The space of morphisms with a path of splittings along the submanifold is homotopy equivalent
to the space of morphisms. -/
def splitHomEquiv (a b : MarkedCubes d n) : SplitHom a b ≃ₕ (a ⟶ b) where
  toFun := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  invFun := ⟨fun e => ⟨(e, pullbacks e), pullbacks_mem e, pullbacks_zero e, fun _ => rfl⟩,
    (continuous_id.prodMk (continuous_pullbacks a b)).subtype_mk _⟩
  left_inv := ⟨
    { toFun := fun x => ⟨(x.2.1.1, (1 - (x.1 : ℝ)) • pullbacks x.2.1.1 + (x.1 : ℝ) • x.2.1.2),
        fun p t => convex_splittings (pullbacks_mem _ p t) (x.2.2.1 p t)
          (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel _ _),
        fun p => by
          change (1 - (x.1 : ℝ)) • pullbacks x.2.1.1 (p, 0) + (x.1 : ℝ) • x.2.1.2 (p, 0) = _
          rw [pullbacks_zero, x.2.2.2.1, ← add_smul, sub_add_cancel, one_smul],
        fun p => by
          change (1 - (x.1 : ℝ)) • pullback d (x.2.1.1.1.path (p.1, 1)) +
            (x.1 : ℝ) • x.2.1.2 (p, 1) = _
          rw [x.2.2.2.2, ← add_smul, sub_add_cancel, one_smul]⟩
      continuous_toFun := by
        have h₁ : Continuous fun x : I × SplitHom a b => x.2.1.1 :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
        have h₂ : Continuous fun x : I × SplitHom a b => x.2.1.2 :=
          continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
        have h₃ : Continuous fun x : I × SplitHom a b => (x.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact (h₁.prodMk (((continuous_const.sub h₃).smul ((continuous_pullbacks a b).comp h₁)).add
          (h₃.smul h₂))).subtype_mk _
      map_zero_left := fun q => Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun p => by
        change (1 - (0 : ℝ)) • pullbacks q.1.1 p + (0 : ℝ) • q.1.2 p = pullbacks q.1.1 p
        rw [sub_zero, one_smul, zero_smul, add_zero]
      map_one_left := fun q => Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun p => by
        change (1 - (1 : ℝ)) • pullbacks q.1.1 p + (1 : ℝ) • q.1.2 p = q.1.2 p
        rw [sub_self, one_smul, zero_smul, zero_add] }⟩
  right_inv := ContinuousMap.Homotopic.refl _

end Checks.MarkedPairs
