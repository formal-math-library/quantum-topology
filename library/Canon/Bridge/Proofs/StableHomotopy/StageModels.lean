/-
The comparisons of the Thom spectra of the stages of a stabilization with those of the stable
symmetry type.
-/
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Bridge.Proofs.StableHomotopy.MilnorJoin
import Canon.Bridge.Proofs.StableHomotopy.ThomModel
import Canon.Bridge.Proofs.SymmetryType.StageGroups
import Canon.Lemmas.SymmetryType.Tower
import Canon.Other.Proofs.StableHomotopy.SymmetrySpectra

/-!
# The models of the stages

An isomorphism of compact groups over a matching of coordinates compares a Thom spectrum over
Milnor's join with a Thom spectrum over the space of sequences of cone points, with a section of
the comparison.  The groups of the stages of a stabilization are those of its stable symmetry
type, so the four families of Thom spectra of the comparison theorem are compared in this way.

## Main definitions

* `StiefelThom.Comparison.ofEquiv`, `StiefelThom.Comparison.ofSignedEquiv`: the comparisons of an
  isomorphism, without and with signs, and their sections.
* `SymmetryType.Stabilization.positiveComparison T k`,
  `SymmetryType.Stabilization.stableModelComparison T j`,
  `SymmetryType.Stabilization.ReflectionLift.bulkComparison L k`,
  `SymmetryType.Stabilization.ReflectionLift.boundaryComparison L k`: the comparisons of the
  stages.

## Main statements

* `extendedGroupEquiv_splitting`, `lowerGroupEquiv_lowerIncl`, `splitGroupEquiv_splitIncl`,
  `stableGroupEquiv_incl`, `stableGroupEquiv_lowerToGroup`: the isomorphisms of groups commute
  with the maps between the stages.
-/

noncomputable section

open Matrix StiefelThom
open Canon.StableHomotopy (ThomDatum UniversalSpace StableSymmetryType signToTwo)
open Canon.StableHomotopy.StableSymmetryType (bound bound_mono lt_bound stageCoords auxiliary)

namespace StiefelThom.Comparison

variable {Γ Γ' K K' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
  [Group K] [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [Group K'] [TopologicalSpace K'] [CompactSpace K'] [T2Space K']

/-- An isomorphism of topological groups identifies the join with the space of sequences of cone
points. -/
def universalHomeomorph (f : Γ ≃ₜ* K) : MilnorJoin.Point Γ ≃ₜ UniversalSpace K :=
  ({ toFun := MilnorJoin.mapFun f.toMulEquiv.toMonoidHom
     invFun := MilnorJoin.mapFun f.symm.toMulEquiv.toMonoidHom
     left_inv := fun _ => MilnorJoin.Point.ext rfl (funext fun _ => f.symm_apply_apply _)
     right_inv := fun _ => MilnorJoin.Point.ext rfl (funext fun _ => f.apply_symm_apply _)
     continuous_toFun := MilnorJoin.continuous_mapFun f.continuous
     continuous_invFun := MilnorJoin.continuous_mapFun f.symm.continuous } :
    MilnorJoin.Point Γ ≃ₜ MilnorJoin.Point K).trans MilnorJoin.homeomorphUniversalSpace

theorem universalHomeomorph_smul (f : Γ ≃ₜ* K) (g : Γ) (x : MilnorJoin.Point Γ) :
    universalHomeomorph f (g • x) = f g • universalHomeomorph f x := by
  refine (congrArg MilnorJoin.homeomorphUniversalSpace (MilnorJoin.mapFun_smul _ g x)).trans ?_
  exact MilnorJoin.homeomorphUniversalSpace_smul _ _

theorem universalHomeomorph_symm_smul (f : Γ ≃ₜ* K) (k : K) (y : UniversalSpace K) :
    (universalHomeomorph f).symm (k • y) = f.symm k • (universalHomeomorph f).symm y :=
  (universalHomeomorph f).injective (by
    rw [universalHomeomorph_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply])

/-- The identification is natural in the groups. -/
theorem universalHomeomorph_mapFun (f : Γ ≃ₜ* K) (f' : Γ' ≃ₜ* K') (φ : Γ →* Γ') (ψ : K →* K')
    (h : ∀ g, f' (φ g) = ψ (f g)) (x : MilnorJoin.Point Γ) :
    universalHomeomorph f' (MilnorJoin.mapFun φ x) =
      UniversalSpace.map ψ (universalHomeomorph f x) := by
  refine Subtype.ext (funext fun i => ?_)
  exact congrArg (Canon.StableHomotopy.Cone.mk _) (h _)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {D : ThomDatum ι}

/-- The comparison of an isomorphism over a matching of coordinates, for a datum whose subgroup
is the whole group. -/
def ofEquiv (ρ : Γ →* orthogonalGroup (Fin N) ℝ) (e : ι ≃ Fin N) (f : Γ ≃ₜ* D.K)
    (hρ : ∀ γ i j, (D.ρ (f γ)).1 i j = (ρ γ).1 (e i) (e j)) (hN : ∀ k, k ∈ D.N) :
    Comparison ρ (MilnorJoin Γ) D where
  e := e
  hom := f.toMulEquiv.toMonoidHom
  ρ_hom := hρ
  toSpace := ⟨universalHomeomorph f, (universalHomeomorph f).continuous⟩
  toSpace_smul := universalHomeomorph_smul f
  sgn := ContinuousMap.const _ 1
  shift _ := 1
  shift_mem _ _ := hN _

/-- The section of the comparison of an isomorphism. -/
def ofEquivSection (ρ : Γ →* orthogonalGroup (Fin N) ℝ) (e : ι ≃ Fin N) (f : Γ ≃ₜ* D.K)
    (hρ : ∀ γ i j, (D.ρ (f γ)).1 i j = (ρ γ).1 (e i) (e j)) (hN : ∀ k, k ∈ D.N) :
    Section (ofEquiv ρ e f hρ hN) where
  inv := ⟨(universalHomeomorph f).symm, (universalHomeomorph f).symm.continuous⟩
  toSpace_inv := (universalHomeomorph f).apply_symm_apply
  shift_inv _ := rfl
  exists_of_mem n _ y := ⟨f.symm n, f.apply_symm_apply n, universalHomeomorph_symm_smul f n y⟩
  exists_shift p := ⟨1, map_one f, by
    refine (one_smul Γ p).trans ?_
    show p = (universalHomeomorph f).symm ((1 : D.K) • universalHomeomorph f p)
    rw [one_smul, Homeomorph.symm_apply_apply]⟩

/-- The comparison of an isomorphism over a matching of coordinates that respects signs, with a
lift of each sign. -/
def ofSignedEquiv (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin N) ℝ) (e : ι ≃ Fin N) (f : Γ ≃ₜ* D.K)
    (hρ : ∀ γ i j, (D.ρ (f γ)).1 i j = (rotation ρ γ).1 (e i) (e j)) (χ : D.K →* ℤˣ)
    (hχ : ∀ γ, χ (f γ) = sign ρ γ) (σ : ℤˣ →* D.K) (hσ : ∀ s, χ (σ s) = s)
    (hN : ∀ k, χ k = 1 → k ∈ D.N) :
    Comparison (rotation ρ) (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) D where
  e := e
  hom := f.toMulEquiv.toMonoidHom
  ρ_hom := hρ
  toSpace := ⟨fun p => universalHomeomorph f p.1,
    (universalHomeomorph f).continuous.comp continuous_fst⟩
  toSpace_smul γ p := universalHomeomorph_smul f γ p.1
  sgn := ⟨fun p => p.2, continuous_snd⟩
  shift := σ
  shift_mem γ p := hN _ (by
    show χ (σ (sign ρ γ * p.2) * f γ * (σ p.2)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hσ, hσ, hχ, mul_right_comm (sign ρ γ) p.2 (sign ρ γ),
      Int.units_mul_self, one_mul, mul_inv_cancel])

/-- The section of the comparison of an isomorphism that respects signs. -/
def ofSignedEquivSection (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin N) ℝ) (e : ι ≃ Fin N)
    (f : Γ ≃ₜ* D.K) (hρ : ∀ γ i j, (D.ρ (f γ)).1 i j = (rotation ρ γ).1 (e i) (e j))
    (χ : D.K →* ℤˣ) (hχ : ∀ γ, χ (f γ) = sign ρ γ) (σ : ℤˣ →* D.K) (hσ : ∀ s, χ (σ s) = s)
    (hN : ∀ k, χ k = 1 → k ∈ D.N) (hN' : ∀ k ∈ D.N, χ k = 1) :
    Section (ofSignedEquiv ρ e f hρ χ hχ σ hσ hN) where
  inv := ⟨fun y => ((universalHomeomorph f).symm y, 1),
    (universalHomeomorph f).symm.continuous.prodMk continuous_const⟩
  toSpace_inv y := (universalHomeomorph f).apply_symm_apply y
  shift_inv _ := map_one σ
  exists_of_mem n hn y := by
    refine ⟨f.symm n, f.apply_symm_apply n, Prod.ext (universalHomeomorph_symm_smul f n y) ?_⟩
    show (1 : ℤˣ) = sign ρ (f.symm n) * 1
    rw [← hχ, f.apply_symm_apply, hN' n hn, one_mul]
  exists_shift p := by
    refine ⟨f.symm (σ p.2), f.apply_symm_apply _, Prod.ext ?_ ?_⟩
    · show f.symm (σ p.2) • p.1 =
        (universalHomeomorph f).symm (σ p.2 • universalHomeomorph f p.1)
      rw [universalHomeomorph_symm_smul, Homeomorph.symm_apply_apply]
    · show sign ρ (f.symm (σ p.2)) * p.2 = 1
      rw [← hχ, f.apply_symm_apply, hσ, Int.units_mul_self]

end StiefelThom.Comparison

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- A continuous isomorphism from a compact group onto a Hausdorff one is one of topological
groups. -/
private def ofCompact {G K : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group K]
    [TopologicalSpace K] [T2Space K] (e : G ≃* K) (h : Continuous e) : G ≃ₜ* K :=
  { e with
    continuous_toFun := h
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) h }

/-- `Ĥ_{n+k}` is the extended group of the stage, as topological groups. -/
def extendedGroupEquiv (k : ℕ) :
    T.extendedGroup k ≃ₜ* T.toStableSymmetryType.extended (stageCoords (m + 1) k) (m + 1) :=
  ofCompact (T.extendedStageEquiv k) (T.continuous_extendedToStage k)

/-- `H_{n+k-1}` is the group of the stage without the last original coordinate, as topological
groups. -/
def lowerGroupEquiv (k : ℕ) :
    T.lowerGroup k ≃ₜ* T.toStableSymmetryType.pullback ((stageCoords (m + 1) k).erase m) :=
  (ofCompact (T.lowerStageEquiv k) (T.continuous_lowerStageEquiv k)).symm

/-- The group of the splitting is that of the boundary of the stage. -/
def splitGroupEquiv (k : ℕ) : T.lowerGroup k × ℤˣ ≃ₜ*
    T.toStableSymmetryType.pullback ((stageCoords (m + 1) k).erase m) × ℤˣ :=
  { MulEquiv.prodCongr (T.lowerGroupEquiv k).toMulEquiv (MulEquiv.refl ℤˣ) with
    continuous_toFun := (T.lowerGroupEquiv k).continuous.prodMap continuous_id
    continuous_invFun := (T.lowerGroupEquiv k).symm.continuous.prodMap continuous_id }

theorem extendedStageEquiv_coe_lower (k : ℕ) (g : T.lowerGroup k) :
    T.extendedStageEquiv k g.1 =
      T.toStableSymmetryType.toExtended _ _ (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (T.toStableSymmetryType.pullbackMap (Finset.erase_subset m _)
          (T.lowerGroupEquiv k g)) := by
  refine Eq.trans ?_ (T.extendedStageEquiv_stageLowerHom k (T.lowerGroupEquiv k g))
  exact congrArg (T.extendedStageEquiv k)
    (congrArg Subtype.val ((T.lowerStageEquiv k).apply_symm_apply g).symm)

/-- The isomorphisms commute with the stabilization of `H_{n+k-1}`. -/
theorem lowerGroupEquiv_lowerIncl (k : ℕ) (g : T.lowerGroup k) :
    T.lowerGroupEquiv (k + 1) (T.lowerIncl k g) =
      T.toStableSymmetryType.pullbackMap
        (Finset.erase_subset_erase m
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k)))
        (T.lowerGroupEquiv k g) := by
  have h := T.extendedStageEquiv_coe_lower (k + 1) (T.lowerIncl k g)
  rw [show ((T.lowerIncl k g : T.lowerGroup (k + 1)) : T.extendedGroup (k + 1)) =
    T.extendedIncl k g.1 from rfl, T.extendedStageEquiv_extendedIncl,
    T.extendedStageEquiv_coe_lower] at h
  rw [T.toStableSymmetryType.extendedMap_toExtended (m + 1) _ _
    (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1)),
    T.toStableSymmetryType.pullbackMap_comp,
    ← T.toStableSymmetryType.pullbackMap_comp (Finset.erase_subset_erase m
      (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k)))
      (Finset.erase_subset m _)] at h
  have h2 : T.toStableSymmetryType.incl _ (T.toStableSymmetryType.incl _ _) =
      T.toStableSymmetryType.incl _ (T.toStableSymmetryType.incl _ _) :=
    congrArg (fun x : T.toStableSymmetryType.extended (stageCoords (m + 1) (k + 1))
      (m + 1) => x.1.2) h
  exact Subtype.ext (T.toStableSymmetryType.incl_injective _
    (T.toStableSymmetryType.incl_injective _ h2.symm))

/-- The isomorphisms commute with the maps between successive splittings. -/
theorem splitGroupEquiv_splitIncl (k : ℕ) (p : T.lowerGroup k × ℤˣ) :
    T.splitGroupEquiv (k + 1) (T.splitIncl k p) =
      (T.toStableSymmetryType.pullbackMap
        (Finset.erase_subset_erase m
          (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k)))
        (T.splitGroupEquiv k p).1, (T.splitGroupEquiv k p).2) :=
  Prod.ext (T.lowerGroupEquiv_lowerIncl k p.1) rfl

theorem bound_range_eq (l : ℕ) : bound (Finset.range l) = l := by
  rcases l with - | l
  · rfl
  · refine le_antisymm (Finset.sup_le fun i hi => ?_) (lt_bound (Finset.self_mem_range_succ l))
    exact Finset.mem_range.1 hi

/-- The homomorphism from `H_{n+j+3}` to the group of the coordinates below `n + 3 + j`. -/
def rangeHom (j : ℕ) : T.group (j + 3) →*
    T.toStableSymmetryType.pullback (Finset.range (m + 1 + 3 + j)) :=
  (T.stageHom j (bound_range_eq _).symm).codRestrict _ fun _ a b hab =>
    (hab.elim (fun h => h (Finset.mem_coe.2 (Finset.mem_range.2 (a.2.trans_eq (bound_range_eq _)))))
      fun h => h (Finset.mem_coe.2 (Finset.mem_range.2 (b.2.trans_eq (bound_range_eq _))))).elim

theorem bijective_rangeHom (j : ℕ) : Function.Bijective (T.rangeHom j) :=
  ⟨fun _ _ h => (T.bijective_stageHom j _).1 (congrArg Subtype.val h), fun y =>
    ⟨_, Subtype.ext ((T.bijective_stageHom j (bound_range_eq _).symm).2 y.1).choose_spec⟩⟩

/-- `H_{n+j+3}` is the group of the coordinates below `n + 3 + j`, as topological groups. -/
def stableGroupEquiv (j : ℕ) : T.group (j + 3) ≃ₜ*
    T.toStableSymmetryType.pullback (Finset.range (m + 1 + 3 + j)) :=
  ofCompact (MulEquiv.ofBijective (T.rangeHom j) (T.bijective_rangeHom j))
    ((T.continuous_stageHom j _).subtype_mk _)

/-- The isomorphisms commute with stabilization. -/
theorem stableGroupEquiv_incl (j : ℕ) (x : T.group (j + 3)) :
    T.stableGroupEquiv (j + 1) (T.incl (j + 3) x) =
      T.toStableSymmetryType.pullbackMap
        (Finset.range_mono (by omega : m + 1 + 3 + j ≤ m + 1 + 3 + (j + 1)))
        (T.stableGroupEquiv j x) := by
  refine Subtype.ext (Eq.trans ?_ (T.incl_stageHom (Nat.le_succ j) _
    (bound_range_eq _).symm _ x).symm)
  refine congrArg (T.stageHom (j + 1) _) ?_
  rw [T.inclLE_succ le_rfl, inclLE_self]
  rfl

theorem erase_stageCoords_subset_range (k : ℕ) :
    (stageCoords (m + 1) k).erase m ⊆ Finset.range (m + 1 + 3 + k) := fun c hc => by
  simp only [Finset.mem_erase, stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    at hc ⊢
  omega

/-- The isomorphisms commute with the inclusion of `H_{n+k-1}` in `H_{n+k+3}`. -/
theorem stableGroupEquiv_lowerToGroup (k : ℕ) (g : T.lowerGroup k) :
    T.stableGroupEquiv k (T.lowerToGroup k g) =
      T.toStableSymmetryType.pullbackMap (erase_stageCoords_subset_range k)
        (T.lowerGroupEquiv k g) := by
  let P := T.toStableSymmetryType
  refine Subtype.ext ?_
  have h2 : T.stageHom k (bound_stageCoords (m + 1) k).symm (T.extendedFst k g.1) = _ :=
    congrArg (fun x : P.extended (stageCoords (m + 1) k) (m + 1) => x.1.2)
      (T.extendedStageEquiv_coe_lower k g)
  have hle : bound (stageCoords (m + 1) k ∪ auxiliary (m + 1)) ≤
      bound (Finset.range (m + 1 + 3 + k)) :=
    ((bound_stageCoords (m + 1) k).trans (bound_range_eq _).symm).le
  have h3 := T.incl_stageHom le_rfl (bound_stageCoords (m + 1) k).symm
    (bound_range_eq (m + 1 + 3 + k)).symm hle (T.extendedFst k g.1)
  rw [h2, inclLE_self] at h3
  refine h3.symm.trans ?_
  exact (T.toStableSymmetryType.incl_trans _ _ _).trans (T.toStableSymmetryType.incl_trans _ _ _)

theorem pullbackRho_stableGroupEquiv (j : ℕ) (x : T.group (j + 3))
    (a b : Finset.range (m + 1 + 3 + j)) :
    (T.toStableSymmetryType.pullbackRho _ (T.stableGroupEquiv j x) : Matrix _ _ ℝ) a b =
      (T.ρ (j + 3) x : Matrix (Fin (m + 1 + (j + 3))) (Fin (m + 1 + (j + 3))) ℝ)
        ⟨stageCoordinate (m + 1) j a, stageCoordinate_lt (Finset.mem_range.1 a.2)⟩
        ⟨stageCoordinate (m + 1) j b, stageCoordinate_lt (Finset.mem_range.1 b.2)⟩ :=
  T.matrix_stageHom j (bound_range_eq _).symm x _ _

/-- The matching of the coordinates below `n + 3 + j` with those of `ℝ^{n+j+3}`. -/
def rangeIndexEquiv (n j : ℕ) : Finset.range (n + 3 + j) ≃ Fin (n + (j + 3)) :=
  Equiv.ofBijective
    (fun c => ⟨stageCoordinate n j c, stageCoordinate_lt (Finset.mem_range.1 c.2)⟩)
    ⟨fun c d h => Subtype.ext (stageCoordinate_inj (Finset.mem_range.1 c.2)
      (Finset.mem_range.1 d.2) (congrArg Fin.val h)), fun p =>
      have ⟨c, hc, he⟩ := exists_stageCoordinate_eq (n := n) p.2
      ⟨⟨c, Finset.mem_range.2 hc⟩, Fin.ext he⟩⟩

/-- The comparison of `Σ^{n+k-1} MTH_{n+k-1}` with the spectrum of the stage without the last
original coordinate. -/
def positiveComparison (k : ℕ) :
    Comparison (T.lowerRep k).toMonoidHom (MilnorJoin (T.lowerGroup k))
      (T.toStableSymmetryType.plainDatum ((stageCoords (m + 1) k).erase m)) :=
  Comparison.ofEquiv _ (lowerIndexEquiv m k) (T.lowerGroupEquiv k) (fun γ i j => by
    refine (T.lowerRep_lowerStageEquiv k (T.lowerGroupEquiv k γ) i j).trans ?_
    rw [show T.lowerStageEquiv k (T.lowerGroupEquiv k γ) = γ from
      (T.lowerStageEquiv k).apply_symm_apply γ]
    rfl) fun _ => trivial

/-- The section of `SymmetryType.Stabilization.positiveComparison`. -/
def positiveSection (k : ℕ) : Comparison.Section (T.positiveComparison k) :=
  Comparison.ofEquivSection ..

/-- The comparison of `Σ^{n+j+3} MTH_{n+j+3}` with the spectrum of the coordinates below
`n + 3 + j`. -/
def stableModelComparison (j : ℕ) :
    Comparison (T.ρ (j + 3)) (MilnorJoin (T.group (j + 3)))
      (T.toStableSymmetryType.plainDatum (Finset.range (m + 1 + 3 + j))) :=
  Comparison.ofEquiv _ (rangeIndexEquiv (m + 1) j) (T.stableGroupEquiv j)
    (fun γ a b => T.pullbackRho_stableGroupEquiv j γ a b) fun _ => trivial

/-- The section of `SymmetryType.Stabilization.stableModelComparison`. -/
def stableSection (j : ℕ) : Comparison.Section (T.stableModelComparison j) :=
  Comparison.ofEquivSection ..

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The isomorphisms take the splitting to the splitting of the stage. -/
theorem extendedGroupEquiv_splitting (k : ℕ) (p : T.lowerGroup k × ℤˣ) :
    T.extendedGroupEquiv k (L.splitting k p) =
      L.toSplitting.prodHom (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) (T.splitGroupEquiv k p) := by
  obtain ⟨g, s⟩ := p
  refine (map_mul (T.extendedStageEquiv k) g.1 (L.signHom k s)).trans ?_
  refine congrArg₂ (· * ·) (T.extendedStageEquiv_coe_lower k g) ?_
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one]
    exact (map_one _).symm
  · rw [L.signHom_neg_one]
    exact (T.extendedStageEquiv_element L k).trans
      (StableSymmetryType.Splitting.signHom_neg_one _ _).symm

theorem sign_signHom_toSplitting (k : ℕ) (s : ℤˣ) :
    T.toStableSymmetryType.sign (stageCoords (m + 1) k) (m + 1)
      (L.toSplitting.signHom (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) s) =
        s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one]
  · rw [StableSymmetryType.Splitting.signHom_neg_one, StableSymmetryType.sign_extendedMap]
    exact L.toSplitting.sign_element

/-- The comparison of `Σ^{n+k} MTH_{n+k}^β` with the extended spectrum of the stage. -/
def bulkComparison (k : ℕ) :
    Comparison (rotation (T.extendedRep k))
      (ReflectionJoin (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)))
      (T.toStableSymmetryType.extendedDatum (stageCoords (m + 1) k) (m + 1)
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)) :=
  Comparison.ofSignedEquiv _ (stageIndexEquiv (m + 1) k) (T.extendedGroupEquiv k)
    (fun γ i j => T.extendedRho_extendedStageEquiv k γ i j)
    (T.toStableSymmetryType.sign _ _) (fun _ => rfl)
    (L.toSplitting.signHom (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k))
    (L.sign_signHom_toSplitting k) fun x hx => by
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, hx, map_one]

/-- The section of `SymmetryType.Stabilization.ReflectionLift.bulkComparison`. -/
def bulkSection (k : ℕ) : Comparison.Section (L.bulkComparison k) :=
  Comparison.ofSignedEquivSection _ _ _ _ _ _ _ _ _ fun _ hx =>
    Canon.StableHomotopy.signToTwo_injective (hx.trans (map_one signToTwo).symm)

/-- The comparison of the spectrum of the splitting with the boundary spectrum of the stage. -/
def boundaryComparison (k : ℕ) :
    Comparison (rotation (L.splittingRep k))
      (ReflectionJoin (sign (L.splittingRep k)) (MonoidHom.id (T.lowerGroup k × ℤˣ)))
      (L.toSplitting.boundaryDatum (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) :=
  Comparison.ofSignedEquiv _ (stageIndexEquiv (m + 1) k) (T.splitGroupEquiv k)
    (fun γ i j => by
      refine Eq.trans ?_ (T.extendedRho_extendedStageEquiv k (L.splitting k γ) i j)
      exact congrArg (fun x => (T.toStableSymmetryType.extendedRho (stageCoords (m + 1) k) (m + 1)
        (StableSymmetryType.disjoint_stageCoords (m + 1) k) x).1 i j)
        (L.extendedGroupEquiv_splitting k γ).symm)
    (MonoidHom.snd _ _) (fun γ => (L.extendedHom_splitting k γ).1.symm)
    (MonoidHom.inr _ _) (fun _ => rfl) fun x (hx : x.2 = 1) => by
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_snd, hx, map_one]

/-- The section of `SymmetryType.Stabilization.ReflectionLift.boundaryComparison`. -/
def boundarySection (k : ℕ) : Comparison.Section (L.boundaryComparison k) :=
  Comparison.ofSignedEquivSection _ _ _ _ _ _ _ _ _ fun _ hx =>
    Canon.StableHomotopy.signToTwo_injective (hx.trans (map_one signToTwo).symm)

end ReflectionLift

end SymmetryType.Stabilization

end
