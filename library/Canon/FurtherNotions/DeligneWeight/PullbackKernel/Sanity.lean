/-
Tests for the kernels of the pull-backs to semi-simplicial varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne.Sanity
import Canon.Lemmas.ConfigurationSpace.CircleClass
import Canon.Lemmas.SingularCohomology.Zero
import Canon.FurtherNotions.DeligneWeight.PullbackKernel

/-!
# Tests for the kernels of the pull-backs to semi-simplicial varieties

* Without levels every class vanishes.
* On a smooth projective variety over itself, as the only level, only zero vanishes.
* A class that vanishes on a semi-simplicial variety vanishes on each of its levels.  If there is
  only one level, the converse holds.
* The class of the loop of the triangle of lines vanishes on all smooth projective varieties over
  the triangle, but not on the semi-simplicial variety of its sides and corners.
* A class of degree zero, a function that is constant on the path components, vanishes exactly when
  it is zero at the points under the level `0`.
* **Cohomological descent**: only zero vanishes on a hypercovering with more than `i + 1` levels.
* All classes of degree two of the projective line vanish on a point of it.
* The kernel is functorial in the variety, and grows when levels are left out.
* The classes of a projective variety of weight at most `k` are those in the kernels for at most
  `i - k` levels.  The first levels of one hypercovering are enough.
-/

namespace ComparisonTheorems.DeligneWeight.PullbackKernelSanity

open AlgebraicTopology Module Module.Grassmannian FurtherNotions FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b i k r : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- On a semi-simplicial variety without levels every class vanishes. -/
theorem pullbackKernel_zero (D : SmoothTruncation Z 0) : pullbackKernel D i = ⊤ :=
  eq_top_iff.2 fun _ _ => DeligneWeightSanity.eq_zero_of_isEmpty _

/-- On a smooth projective variety over itself, as the only level, no class vanishes but zero. -/
theorem pullbackKernel_constant_one (S : SmoothProjectiveVariety) :
    pullbackKernel (WeightFiltrationSanity.constant S 1) i = ⊥ := by
  obtain ⟨e, he⟩ := WeightFiltrationSanity.realisation_single S
  let s : C(S.points, (WeightFiltrationSanity.constant S 1).Realisation) := e.symm
  have hs : (WeightFiltrationSanity.constant S 1).realisationMap.comp s = .id _ :=
    ContinuousMap.ext fun x => (congrFun he (e.symm x)).symm.trans (e.apply_symm_apply x)
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot ℚ).2 ?_
  have h := congrArg (singularCohomologyB.map ℚ ℚ i s) (LinearMap.mem_ker.1 hc)
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hs,
    singularCohomologyB.map_id, LinearMap.id_apply] at h

/-- A class that vanishes on a semi-simplicial variety vanishes on each of its levels. -/
theorem map_toBase_eq_zero {D : SmoothTruncation Z r} {c : singularCohomologyB ℚ Z ℚ i}
    (hc : c ∈ pullbackKernel D i) (p : Fin r) :
    singularCohomologyB.map ℚ ℚ i ⟨D.toBase p, D.continuous_toBase p⟩ c = 0 := by
  let s : C((D.obj p).points, D.Realisation) :=
    ⟨fun x => Quot.mk _ ⟨p, x, stdSimplex.vertex 0⟩, by
      refine continuous_quot_mk.comp (continuous_sigmaMk.comp ?_)
      fun_prop⟩
  have h := congrArg (singularCohomologyB.map ℚ ℚ i s) (LinearMap.mem_ker.1 hc)
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h

/-- The class of the loop of the triangle vanishes on every smooth projective variety over the
triangle, as the only level, but not on the semi-simplicial variety of its sides and corners. -/
theorem exists_notMem_pullbackKernel : ∃ c : singularCohomologyB ℚ triangle ℚ 1,
    (∀ D : SmoothTruncation triangle 1, c ∈ pullbackKernel D 1) ∧
      ∃ D : SmoothTruncation triangle 2, c ∉ pullbackKernel D 1 :=
  ⟨WeightFiltrationSanity.loopClass,
    (DeligneWeightSanity.mem_weightFiltration_ofPair_iff _).1 DeligneWeightSanity.loopClass_mem 1
      le_rfl,
    WeightFiltrationSanity.exists_resolution_triangle.imp fun _ h => h.2.2.2⟩

/-- If there is only one level, the kernel is that of the pull-back to it. -/
theorem pullbackKernel_one_level (D : SmoothTruncation Z 1) : pullbackKernel D i =
    LinearMap.ker (singularCohomologyB.map ℚ ℚ i ⟨D.toBase 0, D.continuous_toBase 0⟩) := by
  refine le_antisymm (fun c hc => map_toBase_eq_zero hc 0) fun c hc => ?_
  have key (p : Fin 1) : p = 0 := Subsingleton.elim p 0
  let q : C(D.Realisation, (D.obj 0).points) :=
    ⟨Quot.lift (fun u => (key u.1) ▸ u.2.1) fun u v h => by
      obtain ⟨p, hp, -⟩ := h
      exact absurd hp (by omega), continuous_quot_lift _ (continuous_sigma fun p => by
        obtain rfl := key p
        exact continuous_fst)⟩
  have hq : (⟨D.toBase 0, D.continuous_toBase 0⟩ : C(_, Z)).comp q = D.realisationMap := by
    ext u : 1
    refine Quot.inductionOn u fun ⟨p, x, t⟩ => ?_
    obtain rfl := key p
    rfl
  refine LinearMap.mem_ker.2 ?_
  rw [← hq, singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.mem_ker.1 hc, map_zero]

/-- A class of degree zero vanishes on a semi-simplicial variety exactly when it is zero at the
points under the level `0`. -/
theorem mem_pullbackKernel_degree_zero_iff (D : SmoothTruncation Z (r + 1))
    {c : singularCohomologyB ℚ Z ℚ 0} : c ∈ pullbackKernel D 0 ↔
      ∀ x, singularCohomologyZeroEquiv ℚ Z ℚ c (ZerothHomotopy.mk (D.toBase 0 x)) = 0 := by
  have key {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X)
      (c : singularCohomologyB ℚ Y ℚ 0) :
      singularCohomologyZeroEquiv ℚ X ℚ (singularCohomologyB.map ℚ ℚ 0 f c) (ZerothHomotopy.mk x) =
        singularCohomologyZeroEquiv ℚ Y ℚ c (ZerothHomotopy.mk (f x)) := by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    rfl
  refine ⟨fun hc x => ?_, fun h => LinearMap.mem_ker.2 ?_⟩
  · exact (key ⟨D.toBase 0, D.continuous_toBase 0⟩ x c).symm.trans
      (by rw [map_toBase_eq_zero hc 0, map_zero]; rfl)
  · refine (singularCohomologyZeroEquiv ℚ _ ℚ).injective (funext fun u => ?_)
    obtain ⟨u, rfl⟩ := ZerothHomotopy.mk_surjective u
    have hz (p : ℕ) (hp : p < r + 1) (x) : ∃ y, D.toBase 0 y = D.toBase ⟨p, hp⟩ x := by
      induction p with
      | zero => exact ⟨x, rfl⟩
      | succ p ih =>
        exact (ih (Nat.lt_of_succ_lt hp) (D.face p hp 0 x)).imp fun y hy =>
          hy.trans (D.toBase_face p hp 0 x)
    rw [key, map_zero]
    refine Quot.inductionOn u fun ⟨p, x, t⟩ => ?_
    obtain ⟨y, hy⟩ := hz p.1 p.2 x
    exact (congrArg (singularCohomologyZeroEquiv ℚ Z ℚ c <| ZerothHomotopy.mk ·) hy.symm).trans
      (h y)

/-- **Cohomological descent.**  Only zero vanishes on a hypercovering with more than `i + 1`
levels. -/
theorem pullbackKernel_isHypercovering [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)
    {D : SmoothTruncation Z r} (hD : IsHypercovering D) (hi : i + 1 < r) : pullbackKernel D i = ⊥ :=
  LinearMap.ker_eq_bot.2 (hD.map_realisationMap_bijective hZ hi).1

/-- A point `P` of `Z`, in every level. -/
noncomputable def atPoint (P : Z) (r : ℕ) : SmoothTruncation Z r where
  obj _ := pointVariety
  face _ _ _ := id
  isRegular_face _ _ _ := PairVarietySanity.isRegularPairMap_id _
  continuous_face _ _ _ := continuous_id
  face_face _ _ _ _ _ _ := rfl
  toBase _ _ := P
  isRegular_toBase _ := PairVarietySanity.isRegularPairMap_const _ _ _
  continuous_toBase _ := continuous_const
  toBase_face _ _ _ _ := rfl

/-- On a point all classes of positive degree vanish. -/
theorem pullbackKernel_atPoint (P : Z) (hi : i ≠ 0) : pullbackKernel (atPoint P r) i = ⊤ := by
  have h : (atPoint P r).realisationMap = .const _ P := by
    ext u : 1
    exact Quot.inductionOn u fun _ => rfl
  exact eq_top_iff.2 fun c _ =>
    (congrArg (fun f => singularCohomologyB.map ℚ ℚ i f c) h).trans
      (singularCohomologyB.map_const_eq_zero ℚ hi P c)

/-- On a point of the projective line there vanishes a class of degree two that is not zero. -/
theorem exists_mem_pullbackKernel_atPoint
    (P : (WeightFiltrationSanity.projectiveSpace 1).points) :
    ∃ c ∈ pullbackKernel (atPoint P r) 2, c ≠ 0 := by
  have := nontrivial_singularCohomology_two_projectiveLine
  exact (exists_ne (0 : singularCohomologyB ℚ
    (Set.univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)) ℚ 2)).imp
      fun c hc => ⟨pullbackKernel_atPoint P two_ne_zero ▸ Submodule.mem_top, hc⟩

/-- A map of semi-simplicial varieties over `Z` enlarges the kernel.  For example, levels may be
left out. -/
theorem pullbackKernel_le_of_hom {r' : ℕ} {h : r ≤ r'} {D : SmoothTruncation Z r}
    {E : SmoothTruncation Z r'} (f : TruncationHom h D E) :
    pullbackKernel E i ≤ pullbackKernel D i := fun c hc =>
  (f.map_realisation_map c).symm.trans ((congrArg _ (LinearMap.mem_ker.1 hc)).trans (map_zero _))

/-- A class of `Z'` vanishes on a semi-simplicial variety over `Z` exactly when its pull-back to `Z`
does. -/
theorem pullbackKernel_pushTruncation {V' : Type} [AddCommGroup V'] [Module ℂ V'] {a' b' : ℕ}
    {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : C(Z, Z')}
    (hg : IsRegularPairMap Z Z' g) (D : SmoothTruncation Z r) :
    pullbackKernel (pushTruncation hg D) i =
      (pullbackKernel D i).comap (singularCohomologyB.map ℚ ℚ i g) :=
  Submodule.ext fun c => by
    rw [Submodule.mem_comap, pullbackKernel, LinearMap.mem_ker, map_realisationMap_pushTruncation]
    rfl

/-- **Deligne's weight filtration.**  The classes of a projective variety of weight at most `k` are
those that vanish on all semi-simplicial smooth projective varieties with at most `i - k` levels. -/
theorem weightFiltration_eq_iInf [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z) :
    weightFiltration Z hZ i k = ⨅ r ≤ i - k, ⨅ D : SmoothTruncation Z r, pullbackKernel D i := by
  rw [weightFiltration_ofPair]
  rfl

/-- The first `i - k` levels of one hypercovering are enough. -/
theorem weightFiltration_eq_pullbackKernel [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)
    {D : SmoothTruncation Z r} (hD : IsHypercovering D) (hi : i + 1 < r) :
    weightFiltration Z hZ i k = pullbackKernel (firstLevels D (by omega : i - k ≤ r)) i := by
  rw [weightFiltration_ofPair]
  exact vanishingFiltration_eq_ker hZ hi hD k _

end ComparisonTheorems.DeligneWeight.PullbackKernelSanity
