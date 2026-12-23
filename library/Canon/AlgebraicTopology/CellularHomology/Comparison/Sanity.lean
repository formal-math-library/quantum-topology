import Canon.AlgebraicTopology.CellularHomology.Comparison
import Canon.Lemmas.CWComplex.SkeletonPairComparison
import Canon.Lemmas.CWComplex.SkeletonPairEdge
import Canon.Lemmas.SingularHomology.TopPairSequence
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Order.IntermediateValue

open CategoryTheory Limits Set Metric Topology

universe u

noncomputable section

namespace Topology.RelCWComplex

/-- Without `n`-cells, `Xⁿ = Xⁿ⁻¹`. -/
theorem skeletonLT_succ_eq_of_isEmpty {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
    {D : Set X} [RelCWComplex C D] (n : ℕ) [IsEmpty (cell C n)] :
    (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) = skeletonLT C (n : ℕ∞) := by
  rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ, Set.iUnion_of_empty,
    Set.union_empty]

/-- If `Xⁿ = Xⁿ⁻¹` then `C_n(X; R) = H_n(Xⁿ, Xⁿ⁻¹; R) = 0`. -/
theorem cellularChainComplex_X_isZero_of_eq (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ)
    (h : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) = skeletonLT C (n : ℕ∞)) :
    IsZero ((cellularChainComplex R C).X n) := by
  have : IsIso (skeletonPair C n).map :=
    ⟨⟨TopCat.ofHom ⟨Set.inclusion h.subset, continuous_inclusion h.subset⟩,
      rfl, rfl⟩⟩
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).map_isZero
    (isZero_cokernel_of_epi ((TopCat.singularChainComplex R).map (skeletonPair C n).map))

/-- A CW complex with no `n`-cells has zero `n`-th cellular chain module,
`C_n(X; R) = H_n(Xⁿ, Xⁿ⁻¹; R) = 0`.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_X_isZero_of_isEmpty (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ)
    [IsEmpty (cell C n)] : IsZero ((cellularChainComplex R C).X n) :=
  cellularChainComplex_X_isZero_of_eq R C n (skeletonLT_succ_eq_of_isEmpty C n)

/-- A CW complex with no `n`-cells has `H_n(X; R) = 0` in cellular homology.
Catalogue: ht-def-cellular-homology. -/
theorem cellularHomology_isZero_of_isEmpty (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ)
    [IsEmpty (cell C n)] : IsZero (cellularHomology R C n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (cellularChainComplex_X_isZero_of_isEmpty R C n)

/-- Degenerate case: the empty CW complex has zero cellular homology in every degree.
Catalogue: ht-def-cellular-homology. -/
theorem cellularHomology_empty (R : Type u) [CommRing R] (n : ℕ) :
    IsZero (cellularHomology R (Set.univ : Set PEmpty.{u + 1}) n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (cellularChainComplex_X_isZero_of_eq R _ n
    ((Set.eq_empty_of_isEmpty _).trans (Set.eq_empty_of_isEmpty _).symm))

/-- Characterisation of the differential: `d_{n+1} = j_n ∘ ∂_{n+1}`, the connecting map
`H_{n+1}(Xⁿ⁺¹, Xⁿ) → H_n(Xⁿ)` of the pair followed by `H_n(Xⁿ) → H_n(Xⁿ, Xⁿ⁻¹)`.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_d (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X]
    [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :
    (cellularChainComplex R C).d (n + 1) n =
      TopPair.singularHomologyδ R (skeletonPair C (n + 1)) n ≫
        HomologicalComplex.homologyMap (cokernel.π
          ((TopCat.singularChainComplex R).map (skeletonPair C n).map)) n := by
  unfold cellularChainComplex
  simp only [ChainComplex.of, ChainComplex.of.d, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- The singular chain complex of an empty space is zero. -/
theorem isZero_singularChainComplex_of_isEmpty (R : Type u) [CommRing R] (A : TopCat.{u})
    [IsEmpty A] : IsZero ((TopCat.singularChainComplex R).obj A) := by
  have hZ : IsZero (∐ fun _ : A => ModuleCat.of R R) :=
    (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun a => isEmptyElim a)
  have e := AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
    (ModuleCat.{u} R) (ModuleCat.of R R) A
  refine IsZero.of_iso ?_ e
  rw [IsZero.iff_id_eq_zero]
  ext n : 1
  exact hZ.eq_of_src _ _

/-- If the inclusion `A → X` of a pair is an isomorphism, `H_n(X, A; R) = 0`. -/
theorem isZero_singularHomology_of_isIso (R : Type u) [CommRing R] (P : TopPair.{u})
    [IsIso P.map] (n : ℕ) : IsZero (TopPair.singularHomology R P n) := by
  have h : IsZero (cokernel ((TopCat.singularChainComplex R).map P.map)) :=
    isZero_cokernel_of_epi _
  unfold TopPair.singularHomology TopPair.singularChainComplex
  exact (HomologicalComplex.homologyFunctor (ModuleCat R) _ n).map_isZero h

/-- For an absolute CW complex `X⁻¹ = ∅`. -/
theorem isEmpty_skeletonPair_zero_snd {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] : IsEmpty (skeletonPair C 0).snd := by
  change IsEmpty ((skeletonLT C ((0 : ℕ) : ℕ∞) : Set X))
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty]
  infer_instance

/-- For an absolute CW complex, `S_*(X⁰) → S_*(X⁰, X⁻¹)` is an isomorphism. -/
theorem isIso_cokernel_π_skeletonPair_zero (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] :
    IsIso (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C 0).map)) := by
  have := isEmpty_skeletonPair_zero_snd C
  have hZ := isZero_singularChainComplex_of_isEmpty R (skeletonPair C 0).snd
  have : Mono (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C 0).map)) :=
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _ (cokernel.condition
      ((TopCat.singularChainComplex R).map (skeletonPair C 0).map)))
      (cokernelIsCokernel _)).mono_g (hZ.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- For an absolute CW complex, `j_0 : H_n(X⁰) → H_n(X⁰, X⁻¹)` is an isomorphism. -/
theorem isIso_homologyMap_skeletonPair_zero (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C 0).map)) n) := by
  have := isIso_cokernel_π_skeletonPair_zero R C
  exact Functor.map_isIso (HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.down ℕ) n)
    (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C 0).map))

/-- The point lies in every skeleton `Xᵏ = skeletonLT (k + 1)` of the one-point complex. -/
theorem punit_mem_skeletonLT (k : ℕ) :
    (PUnit.unit : PUnit.{u + 1}) ∈
      (skeletonLT (Set.univ : Set PUnit.{u + 1}) (k + 1) : Set PUnit.{u + 1}) := by
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff]
  refine ⟨0, by exact_mod_cast Nat.succ_pos k, ⟨PUnit.unit, trivial⟩, ?_⟩
  exact ⟨0, Metric.mem_ball_self one_pos, Subsingleton.elim _ _⟩

instance subsingleton_skeletonPair_punit_fst (k : ℕ) :
    Subsingleton (skeletonPair (Set.univ : Set PUnit.{u + 1}) k).fst :=
  inferInstanceAs
    (Subsingleton (skeletonLT (Set.univ : Set PUnit.{u + 1}) (k + 1) : Set PUnit.{u + 1}))

instance subsingleton_skeletonPair_punit_snd (k : ℕ) :
    Subsingleton (skeletonPair (Set.univ : Set PUnit.{u + 1}) k).snd :=
  inferInstanceAs (Subsingleton (skeletonLT (Set.univ : Set PUnit.{u + 1}) k : Set PUnit.{u + 1}))

instance isIso_skeletonPair_punit_succ_map (k : ℕ) :
    IsIso (skeletonPair (Set.univ : Set PUnit.{u + 1}) (k + 1)).map := by
  refine ⟨⟨TopCat.ofHom ⟨fun _ => ⟨PUnit.unit, punit_mem_skeletonLT k⟩, continuous_const⟩,
    ?_, ?_⟩⟩ <;> ext x <;> exact Subsingleton.elim _ _

/-- Test (point): `H_q(pt; R) = 0` for `q = k + 1 ≠ 0`.
Catalogue: ht-def-cellular-homology. -/
theorem cellularHomology_point_succ (R : Type u) [CommRing R] (k : ℕ) :
    IsZero (cellularHomology R (Set.univ : Set PUnit.{u + 1}) (k + 1)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_singularHomology_of_isIso R _ (k + 1))

/-- Test (point): `H_0(pt; R) ≅ R`.
Catalogue: ht-def-cellular-homology. -/
theorem cellularHomology_point_zero (R : Type u) [CommRing R] :
    Nonempty (cellularHomology R (Set.univ : Set PUnit.{u + 1}) 0 ≅ ModuleCat.of R R) := by
  let K := cellularChainComplex R (Set.univ : Set PUnit.{u + 1})
  let P := skeletonPair (Set.univ : Set PUnit.{u + 1}) 0
  have h1 : IsZero (K.X 1) := isZero_singularHomology_of_isIso R _ 1
  have hd : K.d 1 0 = 0 := h1.eq_of_src _ _
  have : IsIso (K.pOpcycles 0) := K.isIso_pOpcycles 1 0 (by simp) hd
  have : IsEmpty P.snd := isEmpty_skeletonPair_zero_snd _
  have hf : (TopCat.singularChainComplex R).map P.map = 0 :=
    (isZero_singularChainComplex_of_isEmpty R P.snd).eq_of_src _ _
  let _ : Unique P.fst :=
    ⟨⟨⟨PUnit.unit, punit_mem_skeletonLT 0⟩⟩, fun _ => Subsingleton.elim _ _⟩
  have : TotallyDisconnectedSpace P.fst :=
    inferInstanceAs (TotallyDisconnectedSpace
      (skeletonLT (Set.univ : Set PUnit.{u + 1}) (0 + 1) : Set PUnit.{u + 1}))
  have e1 : cellularHomology R (Set.univ : Set PUnit.{u + 1}) 0 ≅ K.X 0 :=
    K.isoHomologyι₀ ≪≫ (asIso (K.pOpcycles 0)).symm
  have e2 : K.X 0 ≅ ((TopCat.singularChainComplex R).obj P.fst).homology 0 :=
    (HomologicalComplex.homologyFunctor (ModuleCat R) _ 0).mapIso
      (cokernelIsoOfEq hf ≪≫ cokernelZeroIsoTarget)
  have e3 : ((TopCat.singularChainComplex R).obj P.fst).homology 0 ≅ ModuleCat.of R R :=
    AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{u} R) (ModuleCat.of R R) P.fst ≪≫ coproductUniqueIso _
  exact ⟨e1 ≪≫ e2 ≪≫ e3⟩

/-- Non-vanishing (point): over a nontrivial ring `H_0(pt; R) ≠ 0`, so cellular homology is not
the zero functor.
Catalogue: ht-def-cellular-homology. -/
theorem not_isZero_cellularHomology_point_zero (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero (cellularHomology R (Set.univ : Set PUnit.{u + 1}) 0) := by
  intro h
  obtain ⟨e⟩ := cellularHomology_point_zero R
  have h' := (IsZero.iff_id_eq_zero _).1 (h.of_iso e.symm)
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') (1 : R)
  exact one_ne_zero this

end Topology.RelCWComplex

namespace CellularComparisonExample

/-- No `ℤ`-linear map `ℤ^{(J)} → ℤ` is injective when `J` has two distinct elements. -/
theorem not_mono_of_two_summands {J : Type} {a b : J} (hab : a ≠ b)
    (g : (∐ fun _ : J => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ) : ¬ Mono g := by
  classical
  intro hg
  have hlin : ∀ (u : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (x : ℤ), u.hom x = x * u.hom 1 :=
    fun u x => by rw [← smul_eq_mul x (u.hom 1), ← map_smul, smul_eq_mul, mul_one]
  have comm : ∀ u v : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ, u ≫ v = v ≫ u := fun u v =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [hlin v (u.hom x), hlin u (v.hom x), hlin u x, hlin v x]
      ring)
  have key : (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ g) ≫
      Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a =
      (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g) ≫
        Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b := by
    rw [← cancel_mono g]
    simpa only [Category.assoc] using
      comm (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ g)
        (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g)
  let p : J → ((∐ fun _ : J => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ) := fun c =>
    Sigma.desc fun j => if j = c then 𝟙 _ else 0
  have hιa : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ p a = 𝟙 _ := by simp [p]
  have hιab : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ p b = 0 := by simp [p, hab]
  have hιb : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ p b = 𝟙 _ := by simp [p]
  have h1 : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g = 0 := by
    have := congrArg (· ≫ p b) key
    simp only [Category.assoc, hιab, hιb, comp_zero, Category.comp_id] at this
    exact this.symm
  have h2 : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a = 0 :=
    (cancel_mono g).1 (by rw [h1, zero_comp])
  have h3 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by rw [← hιa, h2, zero_comp]
  have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h3
  simp at this

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j <;> first | rfl | norm_num [intervalVertex] at h
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalVertex _ = x 0
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> rw [h] <;>
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

attribute [local instance] intervalCWComplex

/-- The `0`-skeleton `X⁰ = skeletonLT 1` of the interval is `{-1, 1}`. -/
theorem mem_skeletonLT_one {y : ℝ} :
    y ∈ (RelCWComplex.skeletonLT (Icc (-1 : ℝ) 1) ((1 : ℕ) : ℕ∞) : Set ℝ) ↔ y = -1 ∨ y = 1 := by
  simp only [RelCWComplex.coe_skeletonLT, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (h | ⟨m, hm, j, hy⟩)
    · simp at h
    · have hm0 : m = 0 := by norm_cast at hm; omega
      subst hm0
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hy
      have hv : y = intervalVertex j := hy
      unfold intervalVertex at hv
      split_ifs at hv <;> simp [hv]
  · rintro (rfl | rfl)
    · refine Or.inr ⟨0, by norm_num,
        (show RelCWComplex.cell (Icc (-1 : ℝ) 1) 0 from false), ?_⟩
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
      show (-1 : ℝ) = intervalVertex false
      simp [intervalVertex]
    · refine Or.inr ⟨0, by norm_num,
        (show RelCWComplex.cell (Icc (-1 : ℝ) 1) 0 from true), ?_⟩
      rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff]
      show (1 : ℝ) = intervalVertex true
      simp [intervalVertex]

/-- The `1`-skeleton `X¹ = skeletonLT 2` of the interval is the whole interval. -/
theorem skeletonLT_two_eq :
    (RelCWComplex.skeletonLT (Icc (-1 : ℝ) 1) ((1 + 1 : ℕ) : ℕ∞) : Set ℝ) = Icc (-1) 1 := by
  refine subset_antisymm ((RelCWComplex.skeletonLT_mono le_top).trans
    (RelCWComplex.skeletonLT_top (C := Icc (-1 : ℝ) 1)).subset) fun y hy => ?_
  simp only [RelCWComplex.coe_skeletonLT, RelCWComplex.closedCell, mem_union, mem_iUnion,
    mem_image, exists_prop]
  exact Or.inr ⟨1, by exact_mod_cast (show (1 : ℕ) < 2 by norm_num), (() : intervalCell 1),
    fun _ => y, mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩

/-- In `X⁰ = {-1, 1}` the two vertices are not joined by a path. -/
theorem not_joined_vertices :
    ¬ Joined (⟨-1, mem_skeletonLT_one.2 (Or.inl rfl)⟩ :
        (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).snd)
      ⟨1, mem_skeletonLT_one.2 (Or.inr rfl)⟩ := by
  rintro ⟨γ⟩
  have hc : Continuous fun t => (γ t).1 := continuous_subtype_val.comp γ.continuous
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc (show (0 : ℝ) ∈ Icc _ _ by norm_num)
  have ht' : (γ t).1 = 0 := ht
  have := mem_skeletonLT_one.1 (γ t).2
  rw [ht'] at this
  norm_num at this

/-- Non-degeneracy of the cellular differential: on the interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹` the
differential `d_1 : C_1(X; ℤ) → C_0(X; ℤ)` is not zero (it is `[e¹] ↦ ±([1] - [-1])`).
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_d_one_zero_ne_zero :
    (RelCWComplex.cellularChainComplex ℤ (Icc (-1 : ℝ) 1)).d 1 0 ≠ 0 := by
  intro h0
  have h0' : TopPair.singularHomologyδ ℤ (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1) 0 ≫
      HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 0).map)) 0 = 0 := by
    exact (RelCWComplex.cellularChainComplex_d ℤ (Icc (-1 : ℝ) 1) 0).symm.trans h0
  have := RelCWComplex.isIso_homologyMap_skeletonPair_zero ℤ (Icc (-1 : ℝ) 1) 0
  have hδ : TopPair.singularHomologyδ ℤ (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1) 0 = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 0).map)) 0)).1 (h0'.trans zero_comp.symm)
  have : Mono (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).map :=
    (TopCat.mono_iff_injective _).2
      (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).isEmbedding_map.injective
  have hS : (ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex ℤ).map
      (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).map))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
  have hmono : Mono (HomologicalComplex.homologyMap ((TopCat.singularChainComplex ℤ).map
      (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).map) 0) :=
    (hS.homology_exact₁ (0 + 1) 0 rfl).mono_g hδ
  have hpc : IsPathConnected
      (RelCWComplex.skeletonLT (Icc (-1 : ℝ) 1) ((1 + 1 : ℕ) : ℕ∞) : Set ℝ) := by
    rw [skeletonLT_two_eq]
    exact (convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.2 (by norm_num))
  have hpcs := isPathConnected_iff_pathConnectedSpace.1 hpc
  have : PathConnectedSpace (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).fst := hpcs
  have hab : ZerothHomotopy.mk (⟨-1, mem_skeletonLT_one.2 (Or.inl rfl)⟩ :
        (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).snd) ≠
      ZerothHomotopy.mk ⟨1, mem_skeletonLT_one.2 (Or.inr rfl)⟩ :=
    fun h => not_joined_vertices (Quotient.exact h)
  have hε : IsIso (TopCat.singularHomology₀ε (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).fst
      (ModuleCat.of ℤ ℤ)) := inferInstance
  exact not_mono_of_two_summands hab
    ((TopCat.singularHomology₀Iso (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).snd
        (ModuleCat.of ℤ ℤ)).inv ≫
      HomologicalComplex.homologyMap ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).map) 0 ≫
      TopCat.singularHomology₀ε (RelCWComplex.skeletonPair (Icc (-1 : ℝ) 1) 1).fst
        (ModuleCat.of ℤ ℤ))
      (@mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_inv _)) _
        (@mono_comp _ _ _ _ _ _ hmono _ (@IsIso.mono_of_iso _ _ _ _ _ hε)))

end CellularComparisonExample

namespace CellularComparisonExample

/-- Non-degeneracy of the cellular differential, with no fixture in the statement: for a CW
complex whose `0`-skeleton has two points `a`, `b` not joined by a path in it and whose
`1`-skeleton is path-connected (the interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹` is one), the differential
`d_1 : C_1(X; ℤ) → C_0(X; ℤ)` is not zero. By exactness `d_1 = 0` would make
`H_0(X⁰; ℤ) → H_0(X¹; ℤ) ≅ ℤ` injective, which no `ℤ`-linear map out of `ℤ²` is.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_d_one_zero_ne_zero_of_not_joined {X : Type} [TopologicalSpace X]
    [T2Space X] (C : Set X) [CWComplex C]
    (a b : (RelCWComplex.skeletonLT C ((1 : ℕ) : ℕ∞) : Set X)) (hab : ¬ Joined a b)
    (hpc : IsPathConnected (RelCWComplex.skeletonLT C ((1 + 1 : ℕ) : ℕ∞) : Set X)) :
    (RelCWComplex.cellularChainComplex ℤ C).d 1 0 ≠ 0 := by
  intro h0
  have h0' : TopPair.singularHomologyδ ℤ (RelCWComplex.skeletonPair C 1) 0 ≫
      HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair C 0).map)) 0 = 0 :=
    (RelCWComplex.cellularChainComplex_d ℤ C 0).symm.trans h0
  have := RelCWComplex.isIso_homologyMap_skeletonPair_zero ℤ C 0
  have hδ : TopPair.singularHomologyδ ℤ (RelCWComplex.skeletonPair C 1) 0 = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair C 0).map)) 0)).1 (h0'.trans zero_comp.symm)
  have : Mono (RelCWComplex.skeletonPair C 1).map :=
    (TopCat.mono_iff_injective _).2 (RelCWComplex.skeletonPair C 1).isEmbedding_map.injective
  have hS : (ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex ℤ).map
      (RelCWComplex.skeletonPair C 1).map))).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
  have hmono : Mono (HomologicalComplex.homologyMap ((TopCat.singularChainComplex ℤ).map
      (RelCWComplex.skeletonPair C 1).map) 0) :=
    (hS.homology_exact₁ (0 + 1) 0 rfl).mono_g hδ
  have : PathConnectedSpace (RelCWComplex.skeletonPair C 1).fst :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  have hab' : ZerothHomotopy.mk (a : (RelCWComplex.skeletonPair C 1).snd) ≠
      ZerothHomotopy.mk (b : (RelCWComplex.skeletonPair C 1).snd) :=
    fun h => hab (Quotient.exact h)
  have hε : IsIso (TopCat.singularHomology₀ε (RelCWComplex.skeletonPair C 1).fst
      (ModuleCat.of ℤ ℤ)) := inferInstance
  exact not_mono_of_two_summands hab'
    ((TopCat.singularHomology₀Iso (RelCWComplex.skeletonPair C 1).snd (ModuleCat.of ℤ ℤ)).inv ≫
      HomologicalComplex.homologyMap ((TopCat.singularChainComplex ℤ).map
        (RelCWComplex.skeletonPair C 1).map) 0 ≫
      TopCat.singularHomology₀ε (RelCWComplex.skeletonPair C 1).fst (ModuleCat.of ℤ ℤ))
      (@mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_inv _)) _
        (@mono_comp _ _ _ _ _ _ hmono _ (@IsIso.mono_of_iso _ _ _ _ _ hε)))

end CellularComparisonExample

/-! ### The connecting homomorphism of a pair -/

namespace TopPair

variable (R : Type u) [CommRing R]

/-- The formula `∂[α] = [∂α]`, with its sign: if `α` is a chain of `X` in degree `n + 1` whose
boundary is (the image of) a chain `β` of `A`, then the image of `α` in `C(X, A)` is a relative
cycle `a`, the chain `β` is a cycle `b` of `A`, and `∂[a] = [b]`. The cycles `a` and `b` are
determined by `α` and `β`, since `iCycles` is injective. -/
theorem singularHomologyδ_class (P : TopPair.{u}) (n : ℕ)
    (α : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
    (β : ((TopCat.singularChainComplex R).obj P.snd).X n)
    (h : (((TopCat.singularChainComplex R).map P.map).f n).hom β =
      (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α) :
    ∃ (a : (P.singularChainComplex R).cycles (n + 1))
      (b : ((TopCat.singularChainComplex R).obj P.snd).cycles n),
      ((P.singularChainComplex R).iCycles (n + 1)).hom a =
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α ∧
      (((TopCat.singularChainComplex R).obj P.snd).iCycles n).hom b = β ∧
      (singularHomologyδ R P n).hom (((P.singularChainComplex R).homologyπ (n + 1)).hom a) =
        (((TopCat.singularChainComplex R).obj P.snd).homologyπ n).hom b :=
  chainSequence_δ_class R P n α β h

/-- Every relative class is covered by the formula `∂[α] = [∂α]`: each class of `H_{n+1}(X, A)`
is the class of the image of a chain `α` of `X` whose boundary is a chain `β` of `A`, and the
connecting homomorphism sends it to the class of `β`. So the formula determines `∂`. -/
theorem singularHomologyδ_eq_class (P : TopPair.{u}) (n : ℕ) (c : P.singularHomology R (n + 1)) :
    ∃ (α : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
      (a : (P.singularChainComplex R).cycles (n + 1))
      (b : ((TopCat.singularChainComplex R).obj P.snd).cycles n),
      ((P.singularChainComplex R).iCycles (n + 1)).hom a =
        ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom α ∧
      (((TopCat.singularChainComplex R).map P.map).f n).hom
          ((((TopCat.singularChainComplex R).obj P.snd).iCycles n).hom b) =
        (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom α ∧
      ((P.singularChainComplex R).homologyπ (n + 1)).hom a = c ∧
      (singularHomologyδ R P n).hom c =
        (((TopCat.singularChainComplex R).obj P.snd).homologyπ n).hom b := by
  obtain ⟨α, β, a, h, hα, hc⟩ := exists_chain_of_relativeClass R P n c
  obtain ⟨a', b, ha', hb, e⟩ := singularHomologyδ_class R P n α β h
  have ha : a' = a := (ModuleCat.mono_iff_injective
    ((P.singularChainComplex R).iCycles (n + 1))).1 inferInstance (ha'.trans hα.symm)
  exact ⟨α, a, b, hα, by rw [hb, h], hc, by rw [← hc, ← ha, e]⟩

/-- Exactness of the long sequence at `H_{n+1}(X, A)`: a relative class has `∂ = 0` exactly when
it comes from `H_{n+1}(X)` under the map induced by the quotient `j : C(X) → C(X, A)`. -/
theorem singularHomologyδ_eq_zero_iff (P : TopPair.{u}) (n : ℕ)
    (x : P.singularHomology R (n + 1)) :
    (singularHomologyδ R P n).hom x = 0 ↔
      ∃ y : ((TopCat.singularChainComplex R).obj P.fst).homology (n + 1),
        (HomologicalComplex.homologyMap
          (cokernel.π ((TopCat.singularChainComplex R).map P.map)) (n + 1)).hom y = x :=
  chainSequence_δ_eq_zero_iff R P n x

/-- Exactness of the long sequence at `H_n(A)`: a class of `A` dies in `H_n(X)` under the map
induced by the inclusion exactly when it is `∂` of a relative class. -/
theorem homologyMap_eq_zero_iff_exists_singularHomologyδ (P : TopPair.{u}) (n : ℕ)
    (y : ((TopCat.singularChainComplex R).obj P.snd).homology n) :
    (HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map P.map) n).hom y = 0 ↔
      ∃ x : P.singularHomology R (n + 1), (singularHomologyδ R P n).hom x = y :=
  chainSequence_homologyMap_eq_zero_iff R P n y

/-- Naturality: for a map of pairs `f : (X, A) → (Y, B)`, the connecting homomorphisms commute
with the maps induced by `f` on `H_{n+1}(X, A)` and by its restriction on `H_n(A)`. -/
theorem singularHomologyδ_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    singularHomologyδ R P n ≫
        HomologicalComplex.homologyMap ((TopCat.singularChainComplex R).map (Hom.snd f)) n =
      HomologicalComplex.homologyMap
        (cokernel.map _ _ ((TopCat.singularChainComplex R).map (Hom.snd f))
          ((TopCat.singularChainComplex R).map (Hom.fst f))
          (by rw [← Functor.map_comp, ← Functor.map_comp, Hom.w])) (n + 1) ≫
        singularHomologyδ R Q n :=
  chainSequence_δ_naturality R f n

/-- If `A` is a retract of `X`, every connecting homomorphism of the pair `(X, A)` is zero. -/
theorem singularHomologyδ_eq_zero_of_retraction (P : TopPair.{u}) (r : P.fst ⟶ P.snd)
    (hr : P.map ≫ r = 𝟙 P.snd) (n : ℕ) : singularHomologyδ R P n = 0 :=
  chainSequence_δ_eq_zero_of_retraction R P r hr n

/-- A value: for a pair `(X, {x})` of a space and one of its points, `∂ = 0` in every degree. -/
theorem singularHomologyδ_point_eq_zero (X : TopCat.{u}) (x : X) (n : ℕ) :
    singularHomologyδ R (ofSubset ({x} : Set X)) n = 0 :=
  singularHomologyδ_eq_zero_of_retraction R (ofSubset ({x} : Set X))
    (TopCat.ofHom (X := X) (Y := TopCat.of ({x} : Set X))
      ⟨fun _ => ⟨x, rfl⟩, continuous_const⟩)
    (by ext y; exact Subtype.ext y.2.symm) n

/-- An example where `∂ ≠ 0`: if `X` is path-connected and two points of `A` are not joined by a
path inside `A`, then `∂ : H_1(X, A) → H_0(A)` is not zero (over a nontrivial ring). -/
theorem singularHomologyδ_ne_zero_of_not_joined [Nontrivial R] (P : TopPair.{u})
    [PathConnectedSpace P.fst] (a b : P.snd) (hab : ¬ Joined a b) :
    singularHomologyδ R P 0 ≠ 0 :=
  chainSequence_δ_ne_zero_of_not_joined R P a b hab

/-- The interval with its two end points: for the pair `([-1, 1], {-1, 1})` the connecting
homomorphism `∂ : H_1(X, A) → H_0(A)` is not zero (it sends the class of the interval to
`[1] - [-1]`). Catches a doubled map, which is zero over `ℤ/2`. -/
theorem singularHomologyδ_interval_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    singularHomologyδ R
      (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}) 0 ≠ 0 :=
  chainSequence_δ_interval_ne_zero R

/-- The formula `∂[α] = [∂α]` for the pair `([-1, 1], {-1, 1})` over `ℚ` in degree `1`, where
`∂ ≠ 0`: this instance fixes the sign and the normalisation of `∂`. This rules out a doubled map
and the opposite sign. -/
theorem singularHomologyδ_class_interval
    (α : ((TopCat.singularChainComplex ℚ).obj
      (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}).fst).X (0 + 1))
    (β : ((TopCat.singularChainComplex ℚ).obj
      (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}).snd).X 0)
    (h : (((TopCat.singularChainComplex ℚ).map
        (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}).map).f 0).hom β =
      (((TopCat.singularChainComplex ℚ).obj
        (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}).fst).d
          (0 + 1) 0).hom α) :
    ∃ (a : ((ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
        {x | x.1 = -1 ∨ x.1 = 1}).singularChainComplex ℚ).cycles (0 + 1))
      (b : ((TopCat.singularChainComplex ℚ).obj
        (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1)) {x | x.1 = -1 ∨ x.1 = 1}).snd).cycles 0),
      (((ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
          {x | x.1 = -1 ∨ x.1 = 1}).singularChainComplex ℚ).iCycles (0 + 1)).hom a =
        ((cokernel.π ((TopCat.singularChainComplex ℚ).map
          (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
            {x | x.1 = -1 ∨ x.1 = 1}).map)).f (0 + 1)).hom α ∧
      (((TopCat.singularChainComplex ℚ).obj
        (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
          {x | x.1 = -1 ∨ x.1 = 1}).snd).iCycles 0).hom b = β ∧
      (singularHomologyδ ℚ (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
          {x | x.1 = -1 ∨ x.1 = 1}) 0).hom
          ((((ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
            {x | x.1 = -1 ∨ x.1 = 1}).singularChainComplex ℚ).homologyπ (0 + 1)).hom a) =
        (((TopCat.singularChainComplex ℚ).obj
          (ofSubset (X := TopCat.of (Icc (-1 : ℝ) 1))
            {x | x.1 = -1 ∨ x.1 = 1}).snd).homologyπ 0).hom b :=
  singularHomologyδ_class ℚ _ 0 α β h

end TopPair

namespace Topology.RelCWComplex

/-- Link with the other form of the cellular chain complex in this library: for the identity map
the complex `cellularChainComplexB R id C`, built from the skeleta as subsets of the space, is
isomorphic to `cellularChainComplex R C` as a chain complex of `R`-modules.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_iso_cellularChainComplexB (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] :
    Nonempty (cellularChainComplexB R (id : X → X) C ≅ cellularChainComplex R C) :=
  nonempty_cellularChainComplexB_iso_cellularChainComplex R C

/-- Freeness: the module `C_n(X; R) = H_n(Xⁿ, Xⁿ⁻¹; R)` of cellular `n`-chains is free, with a
basis indexed by the `n`-cells.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_X_nonempty_basis (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :
    Nonempty (Module.Basis (cell C n) R ((cellularChainComplex R C).X n)) :=
  nonempty_basis_cellularChainComplex_X R C n

end Topology.RelCWComplex

namespace Topology.RelCWComplex

/-- The value of `d_1`: the modules `C_1` and `C_0` of cellular chains have bases indexed by the
`1`-cells and the `0`-cells in which the differential sends an edge to its end point minus its
starting point. If the characteristic map of the `1`-cell `e` sends the end points `1` and `-1`
of `D¹ = [-1, 1]` to the `0`-cells `v` and `w`, then `d_1 e = v - w`. Catches a doubled
differential.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_d_one_basis (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] :
    ∃ (b₁ : Module.Basis (cell C 1) R ((cellularChainComplex R C).X 1))
      (b₀ : Module.Basis (cell C 0) R ((cellularChainComplex R C).X 0)),
      ∀ (e : cell C 1) (v w : cell C 0),
        map 1 e (fun _ => 1) = map 0 v ![] → map 1 e (fun _ => -1) = map 0 w ![] →
          ((cellularChainComplex R C).d 1 0).hom (b₁ e) = b₀ v - b₀ w :=
  exists_bases_cellularChainComplex_d_one R C

end Topology.RelCWComplex

namespace CellularComparisonExample

attribute [local instance] intervalCWComplex

/-- The cellular chain complex of the interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹` over `ℤ`: `C_1` is free
on the edge, `C_0` is free on the two vertices `1` (`true`) and `-1` (`false`), and
`d_1 [e¹] = [1] - [-1]`, that is, `d_1` is the column `(1, -1)`.
Catalogue: ht-def-cellular-chain-complex. -/
theorem cellularChainComplex_d_one_interval :
    ∃ (b₁ : Module.Basis Unit ℤ
        ((RelCWComplex.cellularChainComplex ℤ (Icc (-1 : ℝ) 1)).X 1))
      (b₀ : Module.Basis Bool ℤ
        ((RelCWComplex.cellularChainComplex ℤ (Icc (-1 : ℝ) 1)).X 0)),
      ((RelCWComplex.cellularChainComplex ℤ (Icc (-1 : ℝ) 1)).d 1 0).hom (b₁ ()) =
        b₀ true - b₀ false := by
  obtain ⟨b₁, b₀, h⟩ := RelCWComplex.cellularChainComplex_d_one_basis ℤ (Icc (-1 : ℝ) 1)
  exact ⟨b₁, b₀, h (() : intervalCell 1) (true : intervalCell 0) (false : intervalCell 0)
    rfl rfl⟩

end CellularComparisonExample
