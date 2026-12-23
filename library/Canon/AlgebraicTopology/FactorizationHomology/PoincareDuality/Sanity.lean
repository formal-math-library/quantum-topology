import Canon.AlgebraicTopology.FactorizationHomology.PoincareDuality
import Mathlib.Algebra.Lie.Classical
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactification.OnePoint.Sphere

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Topology unitInterval
open scoped OnePoint

noncomputable section

universe w

namespace LieAlgebra

variable (k : Type) [CommRing k] (L : Type) [LieRing L] [LieAlgebra k L]

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{0} := (Functor.const _).obj PEmpty.{1}

/-- The simplicial point. -/
abbrev pointSSet : SSet.{0} := (Functor.const _).obj PUnit.{1}

/-- `g^∅ = 0`: the cotensor by the empty space vanishes in every degree.
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
theorem cotensor_empty (p : SimplexCategory) :
    Subsingleton ((cotensor k L emptySSet).obj p).carrier :=
  inferInstanceAs (Subsingleton (PEmpty → L))

/-- `g^{pt} ≅ g` in every degree.
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
theorem cotensor_point (p : SimplexCategory) :
    Nonempty (((cotensor k L pointSSet).obj p).carrier ≃ₗ⁅k⁆ L) :=
  ⟨LieEquiv.ofBijective ({ toLinearMap := LinearMap.proj PUnit.unit, map_lie' := rfl } :
      (PUnit.{1} → L) →ₗ⁅k⁆ L)
    (Function.bijective_iff_has_inverse.2 ⟨fun l _ ↦ l, fun _ ↦ rfl, fun _ ↦ rfl⟩)⟩

/-- The degree-`p` part of `g^Y` is the singular cochains `C^p(Y; g) = Map(C(Δᵖ, Y), g)`.
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
theorem cotensor_toSSet (Y : TopCat.{0}) (p : SimplexCategory) :
    Nonempty (((cotensor k L (TopCat.toSSet.obj Y)).obj p).carrier ≃ₗ⁅k⁆
      (C(stdSimplex ℝ (Fin (p.len + 1)), Y) → L)) := by
  let e := TopCat.toSSetObjEquiv Y (op p)
  let φ : ((TopCat.toSSet.obj Y).obj (op p) → L) →ₗ⁅k⁆ (C(stdSimplex ℝ (Fin (p.len + 1)), Y) → L) :=
    { toFun := fun f ↦ f ∘ e.symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  exact ⟨LieEquiv.ofBijective φ
    (Function.bijective_iff_has_inverse.2 ⟨fun g ↦ g ∘ e,
      fun f ↦ funext fun s ↦ congrArg f (e.symm_apply_apply s),
      fun g ↦ funext fun c ↦ congrArg g (e.apply_symm_apply c)⟩)⟩

/-- `𝔰𝔩₂(ℚ)`, trace-zero `2 × 2` rational matrices: the standard simple Lie algebra over a field
of characteristic zero, bundled as an object of `Alg_Lie(Mod_ℚ)`. -/
def sl2 : LieAlgCat.{0} ℚ := ⟨SpecialLinear.sl (Fin 2) ℚ⟩

/-- `𝔰𝔩₂(ℚ)` is not abelian: `⁅E, F⁆ ≠ 0` for the elementary matrices `E = e₀₁`, `F = e₁₀`
(a check on the helper `sl2`). -/
theorem sl2_not_abelian : ∃ x y : sl2, ⁅x, y⁆ ≠ 0 := by
  refine ⟨(SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℚ) : SpecialLinear.sl (Fin 2) ℚ),
    (SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : ℚ) : SpecialLinear.sl (Fin 2) ℚ),
    fun h ↦ ?_⟩
  have := congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ ↦ A.val 0 0) h
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let F : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  change (E * F - F * E) 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 at this
  simp [E, F] at this

/-- `Map_c(∅, g) = 0`: `∅⁺` is a point, the basepoint.
Catalogue: qt-def-compactly-supported-mapping-space-map-c-m-g. -/
theorem compactlySupportedMaps_empty (M : Type) [TopologicalSpace M] [IsEmpty M]
    (p : SimplexCategory) : Subsingleton ((compactlySupportedMaps k L M).obj p).carrier := by
  let e := TopCat.toSSetObjEquiv (TopCat.of (OnePoint M)) (op p)
  have hM (x : OnePoint M) : x = ∞ := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe m => exact isEmptyElim m
  refine ⟨fun f g ↦ Subtype.ext <| funext fun s ↦ ?_⟩
  have hs : s = e.symm (ContinuousMap.const _ ∞) :=
    e.eq_symm_apply.2 (ContinuousMap.ext fun z ↦ hM (e s z))
  subst hs
  exact (LieHom.mem_ker.1 f.2).trans (LieHom.mem_ker.1 g.2).symm

/-- `Map_c(pt, g) ≅ g` in every degree: `pt⁺` is two points, one the basepoint.
Catalogue: qt-def-compactly-supported-mapping-space-map-c-m-g. -/
theorem compactlySupportedMaps_point (M : Type) [TopologicalSpace M] [Unique M] [T1Space M]
    (p : SimplexCategory) : Nonempty (((compactlySupportedMaps k L M).obj p).carrier ≃ₗ⁅k⁆ L) := by
  classical
  let e := TopCat.toSSetObjEquiv (TopCat.of (OnePoint M)) (op p)
  let s₁ := e.symm (ContinuousMap.const _ ((default : M) : OnePoint M))
  let s₀ := e.symm (ContinuousMap.const _ (∞ : OnePoint M))
  have : DiscreteTopology (TopCat.of (OnePoint M)) :=
    inferInstanceAs (DiscreteTopology (OnePoint M))
  obtain ⟨z⟩ : Nonempty (stdSimplex ℝ (Fin (p.len + 1))) := inferInstance
  have hs (s) : s = s₁ ∨ s = s₀ := by
    have hc (z' : stdSimplex ℝ (Fin (p.len + 1))) : e s z' = e s z :=
      PreconnectedSpace.constant inferInstance (e s).continuous
    by_cases hv : e s z = ∞
    · exact .inr (e.eq_symm_apply.2 (ContinuousMap.ext fun z' ↦ (hc z').trans hv))
    · obtain ⟨m, hm⟩ := OnePoint.ne_infty_iff_exists.1 hv
      exact .inl (e.eq_symm_apply.2 (ContinuousMap.ext fun z' ↦
        (hc z').trans (hm.symm.trans (congrArg _ (Subsingleton.elim m default)))))
  have hne : s₀ ≠ s₁ := fun h ↦ by simpa [s₀, s₁] using congrArg (fun s ↦ e s z) h
  let φ : ((compactlySupportedMaps k L M).obj p).carrier →ₗ⁅k⁆ L :=
    { toFun := fun f ↦ f.1 s₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  refine ⟨LieEquiv.ofBijective φ ⟨fun f g h ↦ Subtype.ext <| funext fun s ↦ ?_, fun l ↦ ?_⟩⟩
  · rcases hs s with rfl | rfl
    exacts [h, (LieHom.mem_ker.1 f.2).trans (LieHom.mem_ker.1 g.2).symm]
  · exact ⟨⟨fun s ↦ if s = s₁ then l else 0, LieHom.mem_ker.2 (if_neg hne)⟩, if_pos rfl⟩

/-- The point-evaluation `Map_c(pt, g)_p ≃ g` at the constant simplex on the point. -/
def pointEquiv (M : Type) [TopologicalSpace M] [Unique M] [T1Space M] (p : SimplexCategory) :
    ((compactlySupportedMaps k L M).obj p).carrier ≃ₗ⁅k⁆ L :=
  (compactlySupportedMaps_point k L M p).some

/-- As a cosimplicial isomorphism: for `M` a point, `Map_c(M, g)` is the constant
cosimplicial Lie algebra `g` (evaluation at the constant simplex on the point).
Catalogue: qt-def-compactly-supported-mapping-space-map-c-m-g. -/
theorem compactlySupportedMaps_point_iso (M : Type) [TopologicalSpace M] [Unique M] [T1Space M] :
    Nonempty (compactlySupportedMaps k L M ≅ (Functor.const _).obj (LieAlgCat.of k L)) := by
  classical
  let e (p : SimplexCategory) := TopCat.toSSetObjEquiv (TopCat.of (OnePoint M)) (op p)
  let s₁ (p : SimplexCategory) := (e p).symm (ContinuousMap.const _ ((default : M) : OnePoint M))
  let φ (p : SimplexCategory) : ((compactlySupportedMaps k L M).obj p).carrier →ₗ⁅k⁆ L :=
    { toFun := fun f ↦ f.1 (s₁ p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hφ (p : SimplexCategory) : Function.Bijective (φ p) := by
    have : DiscreteTopology (TopCat.of (OnePoint M)) :=
      inferInstanceAs (DiscreteTopology (OnePoint M))
    obtain ⟨z⟩ : Nonempty (stdSimplex ℝ (Fin (p.len + 1))) := inferInstance
    let s₀ := (e p).symm (ContinuousMap.const _ (∞ : OnePoint M))
    have hs (s) : s = s₁ p ∨ s = s₀ := by
      have hc (z' : stdSimplex ℝ (Fin (p.len + 1))) : e p s z' = e p s z :=
        PreconnectedSpace.constant inferInstance (e p s).continuous
      by_cases hv : e p s z = ∞
      · exact .inr ((e p).eq_symm_apply.2 (ContinuousMap.ext fun z' ↦ (hc z').trans hv))
      · obtain ⟨m, hm⟩ := OnePoint.ne_infty_iff_exists.1 hv
        exact .inl ((e p).eq_symm_apply.2 (ContinuousMap.ext fun z' ↦
          (hc z').trans (hm.symm.trans (congrArg _ (Subsingleton.elim m default)))))
    have hne : s₀ ≠ s₁ p := fun h ↦ by simpa [s₀, s₁] using congrArg (fun s ↦ e p s z) h
    refine ⟨fun f g h ↦ Subtype.ext <| funext fun s ↦ ?_, fun l ↦ ?_⟩
    · rcases hs s with rfl | rfl
      exacts [h, (LieHom.mem_ker.1 f.2).trans (LieHom.mem_ker.1 g.2).symm]
    · exact ⟨⟨fun s ↦ if s = s₁ p then l else 0, LieHom.mem_ker.2 (if_neg hne)⟩, if_pos rfl⟩
  let E (p : SimplexCategory) := LieEquiv.ofBijective (φ p) (hφ p)
  exact ⟨NatIso.ofComponents (fun p ↦
    { hom := ⟨(E p).toLieHom⟩
      inv := ⟨(E p).symm.toLieHom⟩
      hom_inv_id := LieAlgCat.hom_ext <| LieHom.ext (E p).symm_apply_apply
      inv_hom_id := LieAlgCat.hom_ext <| LieHom.ext (E p).apply_symm_apply })
    fun _ ↦ LieAlgCat.hom_ext <| LieHom.ext fun _ ↦ rfl⟩

/-- `Map_c(ℝ, g)` has no nonzero degree-`0` cocycles (`d⁰ f = d¹ f`): `ℝ⁺ ≅ S¹` is path connected
and a compactly supported cochain vanishes at `∞`. For ordinary cochains `g^{Sing ℝ}` this fails:
the constants are cocycles.
Catalogue: qt-def-compactly-supported-mapping-space-map-c-m-g. -/
theorem compactlySupportedMaps_real_cocycle_eq_zero (f : (compactlySupportedMaps k L ℝ).obj ⦋0⦌)
    (hf : (compactlySupportedMaps k L ℝ).δ 0 f = (compactlySupportedMaps k L ℝ).δ 1 f) :
    f = 0 := by
  let Y := TopCat.of (OnePoint ℝ)
  let e₀ := TopCat.toSSetObjEquiv Y (op ⦋0⦌)
  let e₁ := TopCat.toSSetObjEquiv Y (op ⦋1⦌)
  have hpc : PathConnectedSpace (OnePoint ℝ) := by
    let h := onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := ℝ) (by simp)
    have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact h.symm.surjective.pathConnectedSpace h.symm.continuous
  have key (x : OnePoint ℝ) : f.1 (e₀.symm (ContinuousMap.const _ x)) = 0 := by
    let γ := (PathConnectedSpace.joined (∞ : OnePoint ℝ) x).somePath
    let c := e₁.symm (γ.toContinuousMap.comp
      (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), I)))
    have h0 : (TopCat.toSSet.obj Y).δ 0 c = e₀.symm (ContinuousMap.const _ x) :=
      e₀.eq_symm_apply.2 <| ContinuousMap.ext fun z ↦ by
        rw [Subsingleton.elim z (stdSimplex.vertex 0)]
        show γ (stdSimplexHomeomorphUnitInterval
          (stdSimplex.map (Fin.succAbove 0) (stdSimplex.vertex (0 : Fin 1)))) = x
        rw [stdSimplex.map_vertex]; exact γ.target
    have h1 : (TopCat.toSSet.obj Y).δ 1 c = e₀.symm (ContinuousMap.const _ ∞) :=
      e₀.eq_symm_apply.2 <| ContinuousMap.ext fun z ↦ by
        rw [Subsingleton.elim z (stdSimplex.vertex 0)]
        show γ (stdSimplexHomeomorphUnitInterval
          (stdSimplex.map (Fin.succAbove 1) (stdSimplex.vertex (0 : Fin 1)))) = ∞
        rw [stdSimplex.map_vertex]; exact γ.source
    have hσ := congrArg (fun g : (compactlySupportedMaps k L ℝ).obj ⦋1⦌ ↦ g.1 c) hf
    change f.1 ((TopCat.toSSet.obj Y).δ 0 c) = f.1 ((TopCat.toSSet.obj Y).δ 1 c) at hσ
    rw [h0, h1] at hσ
    exact hσ.trans (LieHom.mem_ker.1 f.2)
  refine Subtype.ext <| funext fun s ↦ ?_
  obtain ⟨z⟩ : Nonempty (stdSimplex ℝ (Fin 1)) := inferInstance
  have hs : s = e₀.symm (ContinuousMap.const _ (e₀ s z)) :=
    e₀.eq_symm_apply.2 (ContinuousMap.ext fun z' ↦ congrArg (e₀ s) (Subsingleton.elim z' z))
  rw [hs]; exact key _

end LieAlgebra

