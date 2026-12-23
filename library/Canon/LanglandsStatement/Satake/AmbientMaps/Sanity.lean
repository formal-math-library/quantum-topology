import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.LanglandsStatement.Satake.LoopPoint.Sanity
import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendChart
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts

/-!
# Tests of the maps of ambient varieties

The inclusion of slots keeps degrees and its image and the new top slots are the slots of
non-negative number above the lowest.

The inclusion of ambients is a closed immersion. It sends a family of subspaces to the same
lattices one level up, keeping those stable under `t` stable, and the point of every loop of a
level to its point in the next; the images of the loop `t` and of distinct unipotent loops of
`GL₂` are computed or told apart.

The identity jet acts by the identity matrix, and the jet matrix is lower triangular in the
degree, and it is the matrix of the jet, not its transpose.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement.Satake.AmbientMapsTests

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

/-- An old slot keeps its degree. -/
theorem degree_slotInclusion_inl (p : ρ.Slots j N) :
    (((ρ.slotInclusion j N (Sum.inl p)).down.2.1 : ℤ) - (N + 1 : ℕ)) =
      (p.down.2.1 : ℤ) - N := by
  simp [MatrixRealisation.slotInclusion]

/-- A new slot has degree `N`. -/
theorem degree_slotInclusion_inr (a : Fin (ρ.size j)) :
    (((ρ.slotInclusion j N (Sum.inr a)).down.2.1 : ℤ) - (N + 1 : ℕ)) = N := by
  simp [MatrixRealisation.slotInclusion]
  ring

/-- The slots not in the image are those of the lowest degree. -/
theorem mem_range_slotInclusion_iff (q : ρ.Slots j (N + 1)) :
    q ∈ Set.range (ρ.slotInclusion j N) ↔ q.down.2.1 ≠ 0 := by
  constructor
  · rintro ⟨p | a, rfl⟩ <;> simp [MatrixRealisation.slotInclusion]
  · intro h
    rcases q with ⟨a, s⟩
    by_cases hs : s.1 = 2 * N + 1
    · exact ⟨Sum.inr a, ULift.ext _ _ (Prod.ext rfl (Fin.ext hs.symm))⟩
    · refine ⟨Sum.inl ⟨a, ⟨s.1 - 1, ?_⟩⟩, ULift.ext _ _ (Prod.ext rfl (Fin.ext ?_))⟩
      · have := s.2
        simp only at h
        omega
      · simp only at h
        simp only [MatrixRealisation.slotInclusion, Sum.elim_inl]
        omega

/-- A row of the matrix of the inclusion of slots is the coordinate vector of its slot. -/
theorem row_slotMatrix (x : ρ.Slots j N ⊕ Fin (ρ.size j)) :
    (ρ.slotMatrix j N k).row x = Pi.single (ρ.slotInclusion j N x) 1 := by
  classical
  funext y
  simp [Matrix.row, MatrixRealisation.slotMatrix, Pi.single_apply, eq_comm]

/-- The span of the rows of a frame of the standard lattice of level `N` with the new slots is
the standard lattice of level `N + 1`. -/
theorem span_rows_window_one {d : ℕ} (M : Matrix (Fin d) (ρ.Slots j N) k)
    (hM : Submodule.span k (Set.range M.row) = ρ.window N (1 : LoopGroup k H k) j) :
    Submodule.span k (Set.range (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k).row) =
      ρ.window (N + 1) (1 : LoopGroup k H k) j := by
  classical
  let L := (ρ.slotMatrix j N k).vecMulLinear
  let I : (ρ.Slots j N → k) →ₗ[k] (ρ.Slots j N ⊕ Fin (ρ.size j) → k) :=
    { toFun := fun v => Sum.elim v 0
      map_add' := fun v w => by funext x; rcases x with x | x <;> simp
      map_smul' := fun c v => by funext x; rcases x with x | x <;> simp }
  have hrow : Set.range (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k).row =
      L '' (I '' Set.range M.row ∪ Set.range fun c => Pi.single (Sum.inr c) (1 : k)) := by
    have hb : Set.range (Grassmannian.blockMatrix M (ρ.size j)).row =
        I '' Set.range M.row ∪ Set.range fun c => Pi.single (Sum.inr c) (1 : k) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        rcases hx : finSumFinEquiv.symm x with a | c
        · refine Or.inl ⟨_, ⟨a, rfl⟩, funext fun y => ?_⟩
          rcases y with y | y <;> simp [I, Grassmannian.blockMatrix, Matrix.row, hx]
        · refine Or.inr ⟨c, funext fun y => ?_⟩
          rcases y with y | y <;>
            simp [Grassmannian.blockMatrix, Matrix.row, hx, Matrix.one_apply, Pi.single_apply, eq_comm]
      · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨c, rfl⟩)
        · refine ⟨finSumFinEquiv (Sum.inl a), funext fun y => ?_⟩
          rcases y with y | y <;> simp [I, Grassmannian.blockMatrix, Matrix.row]
        · refine ⟨finSumFinEquiv (Sum.inr c), funext fun y => ?_⟩
          rcases y with y | y <;>
            simp [Grassmannian.blockMatrix, Matrix.row, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [← hb, ← Set.range_comp]
    rfl
  rw [hrow, ← Submodule.map_span, Submodule.span_union, ← Submodule.map_span, hM,
    LoopPointTests.window_one, LoopPointTests.window_one, Submodule.map_span, ← Submodule.span_union,
    Submodule.map_span]
  congr 1
  have hI : ∀ p, I (Pi.single p 1) = Pi.single (Sum.inl p) 1 := fun p => by
    funext x
    rcases x with x | x <;> simp [I, Pi.single_apply]
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨c, rfl⟩, rfl⟩
    · refine ⟨ρ.slotInclusion j N (Sum.inl p), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at hp ⊢
        simp [MatrixRealisation.slotInclusion]
        omega
      · simp [L, hI, row_slotMatrix]
    · refine ⟨ρ.slotInclusion j N (Sum.inr c), ?_, ?_⟩
      · simp [MatrixRealisation.slotInclusion]
        omega
      · simp [L, row_slotMatrix]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_range_slotInclusion_iff ρ j N q).2 (by
      simp only [Set.mem_ofPred_eq] at hq
      omega)
    refine ⟨Pi.single x 1, ?_, by simp [L, row_slotMatrix]⟩
    rcases x with p | c
    · refine Or.inl ⟨_, ⟨p, ?_, rfl⟩, hI p⟩
      simp only [Set.mem_ofPred_eq, MatrixRealisation.slotInclusion, Sum.elim_inl] at hq ⊢
      omega
    · exact Or.inr ⟨c, rfl⟩

/-- The inclusion sends the base point of level `N` to that of level `N + 1`. -/
theorem loopPoint_one_ambientInclusion :
    ρ.loopPoint N (1 : LoopGroup k H k) ≫ ρ.ambientInclusion N k =
      ρ.loopPoint (N + 1) (1 : LoopGroup k H k) := by
  classical
  refine Pi.hom_ext _ _ fun j => Over.OverMorphism.ext ?_
  let W := ρ.window N (1 : LoopGroup k H k) j
  obtain ⟨M, J, hJ, hM⟩ := Grassmannian.exists_frame W
  let C := ρ.slotMatrix j N k
  let J' : Fin (Module.finrank k W + ρ.size j) → ρ.Slots j N ⊕ Fin (ρ.size j) :=
    Sum.map J id ∘ finSumFinEquiv.symm
  have h' : IsUnit ((Grassmannian.blockMatrix M (ρ.size j)).submatrix id J').det := by
    rw [Grassmannian.det_blockMatrix_submatrix]; exact hJ
  have hC : C.map (algebraMap k k) = C := Matrix.ext fun _ _ => rfl
  have h'' : IsUnit ((Grassmannian.blockMatrix M (ρ.size j) * C.map (algebraMap k k)).submatrix id
      (ρ.slotInclusion j N ∘ J')).det := by
    convert h' using 2
    ext a x
    simp [C, Matrix.mul_apply, MatrixRealisation.slotMatrix,
      (ρ.slotInclusion_injective j N).eq_iff]
  have hspan := span_rows_window_one ρ j N M hM
  have hd : Module.finrank k W < Fintype.card (ρ.Slots j N) + 1 :=
    ρ.finrank_window_lt N (1 : LoopGroup k H k) j
  let d' : Fin (Fintype.card (ρ.Slots j (N + 1)) + 1) :=
    ⟨Module.finrank k W + ρ.size j, by
      simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin] at hd ⊢
      have : ρ.size j * (2 * (N + 1)) = ρ.size j * (2 * N) + 2 * ρ.size j := by ring
      omega⟩
  have hl := MatrixRealisation.subspacePoint_left_eq
    (d := ⟨Module.finrank k W, hd⟩) hJ W hd hM.symm
  have hr := MatrixRealisation.subspacePoint_left_eq (d := d') h''
    (ρ.window (N + 1) (1 : LoopGroup k H k) j) (ρ.finrank_window_lt (N + 1) _ j)
    (by rw [hC]; exact hspan.symm)
  refine (congrArg CommaMorphism.left ((Category.assoc _ _ _).trans
    ((congrArg (ρ.loopPoint N (1 : LoopGroup k H k) ≫ ·)
      (Limits.Pi.map_π (fun j => ρ.factorInclusion j N k) j)).trans
        (((Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ ρ.factorInclusion j N k) (Pi.lift_π _ j)))))).trans ?_
  refine Eq.trans ?_ (congrArg CommaMorphism.left (Pi.lift_π _ j)).symm
  refine Eq.trans ?_ hr.symm
  refine (Over.comp_left _ _ _ _ _).trans ((congrArg (· ≫ _) hl).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  have hf : latticeFactorι k (ρ.Slots j N) ⟨Module.finrank k W, hd⟩ ≫
      (ρ.factorInclusion j N k).left =
      Grassmannian.extend k (ρ.Slots j N) (Module.finrank k W) (ρ.size j) ≫
        Grassmannian.substitution (Module.finrank k W + ρ.size j) (RingHom.id k) C
          (ρ.slotMatrix_rightInverse j N k) ≫ latticeFactorι k (ρ.Slots j (N + 1)) d' := by
    unfold latticeFactorι MatrixRealisation.factorInclusion
    exact Sigma.ι_desc _ _
  rw [hf]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Grassmannian.chartPoint_extend M J hJ J' h')).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact Grassmannian.chartPoint_substitution (φ := RingHom.id k) rfl C
    (ρ.slotMatrix_rightInverse j N k) _ J' h' _ h''

/-- The inclusion is a closed immersion. -/
theorem isClosedImmersion_ambientInclusion (K : Type u) [CommRing K] :
    IsClosedImmersion (ρ.ambientInclusion N K).left :=
  ρ.isClosedImmersion_ambientInclusion N K

/-- The inclusion sends the point of every loop of level `N` to its point of level `N + 1`. -/
theorem loopPoint_ambientInclusion (g : LoopGroup k H k) (hg : ρ.IsBounded N g) :
    ρ.loopPoint N g ≫ ρ.ambientInclusion N k = ρ.loopPoint (N + 1) g :=
  ρ.loopPoint_ambientInclusion N hg

/-- A subspace of `t⁻ᴺ Λ₀ / tᴺ Λ₀` as one of the next window: the vectors without term of degree
`-N - 1` whose part of degrees `-N` to `N - 1` lies in the subspace. -/
def nextWindow (W : Submodule k (ρ.Slots j N → k)) : Submodule k (ρ.Slots j (N + 1) → k) where
  carrier := {v | (∀ a : Fin (ρ.size j), v ⟨(a, ⟨0, by omega⟩)⟩ = 0) ∧
    (fun p : ρ.Slots j N => v ⟨(p.down.1, ⟨p.down.2.1 + 1, by omega⟩)⟩) ∈ W}
  add_mem' hv hw := ⟨fun a => (congrArg₂ (· + ·) (hv.1 a) (hw.1 a)).trans (add_zero 0),
    W.add_mem hv.2 hw.2⟩
  zero_mem' := ⟨fun _ => rfl, W.zero_mem⟩
  smul_mem' c v hv := ⟨fun a => (congrArg (c * ·) (hv.1 a)).trans (mul_zero c), W.smul_mem c hv.2⟩

/-- The window of the next level has a dimension of the next factor. -/
theorem finrank_nextWindow_lt (W : Submodule k (ρ.Slots j N → k)) :
    Module.finrank k (nextWindow ρ j N W) < Fintype.card (ρ.Slots j (N + 1)) + 1 :=
  Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simp))

/-- A frame with the new top slots added spans the window of the next level. -/
theorem nextWindow_eq_span {d : ℕ} (M : Matrix (Fin d) (ρ.Slots j N) k)
    (W : Submodule k (ρ.Slots j N → k)) (hM : W = Submodule.span k (Set.range M.row)) :
    nextWindow ρ j N W = Submodule.span k (Set.range
      (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k).row) := by
  refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨h0, hy⟩ := hy
    rw [hM, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, hc⟩ := hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨Fin.append c fun a => y (ρ.slotInclusion j N (Sum.inr a)), funext fun q => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, smul_eq_mul]
    by_cases hq : q.down.2.1 = 0
    · obtain ⟨⟨a, s⟩⟩ := q
      obtain ⟨sv, hs⟩ := s
      obtain rfl : sv = 0 := hq
      refine (Finset.sum_eq_zero fun x _ => ?_).trans (h0 _).symm
      rw [ρ.mul_slotMatrix_bottom, mul_zero]
    · obtain ⟨x, rfl⟩ := (mem_range_slotInclusion_iff ρ j N q).2 hq
      simp only [ρ.mul_slotMatrix_slotInclusion, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
      rcases x with p | a
      · simpa [Grassmannian.blockMatrix, Matrix.row, MatrixRealisation.slotInclusion] using
          congrFun hc p
      · simp [Grassmannian.blockMatrix, Matrix.one_apply]
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun a => ρ.mul_slotMatrix_bottom N k j _ i a, ?_⟩
    show (fun p => (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k) i
      (ρ.slotInclusion j N (Sum.inl p))) ∈ W
    simp only [ρ.mul_slotMatrix_slotInclusion]
    rw [hM]
    induction i using Fin.addCases with
    | left a =>
      exact Submodule.subset_span ⟨a, funext fun p => by
        simp [Grassmannian.blockMatrix, Matrix.row]⟩
    | right a =>
      convert Submodule.zero_mem _ using 1
      exact funext fun p => by simp [Grassmannian.blockMatrix]

/-- The point of a family of subspaces, one in each representation. -/
def familyPoint (W : ∀ j, Submodule k (ρ.Slots j N → k))
    (h : ∀ j, Module.finrank k (W j) < Fintype.card (ρ.Slots j N) + 1) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ ρ.latticeAmbient N k :=
  Pi.lift fun j => MatrixRealisation.subspacePoint (W j) (h j)

/-- A component of the point of a family. -/
theorem familyPoint_left_factor (W : ∀ j, Submodule k (ρ.Slots j N → k))
    (h : ∀ j, Module.finrank k (W j) < Fintype.card (ρ.Slots j N) + 1) :
    (familyPoint ρ N W h).left ≫ ρ.ambientFactor N k j =
      (MatrixRealisation.subspacePoint (k := k) (W j) (h j)).left :=
  over_pi_lift_left _ j

/-- The inclusion sends a family of subspaces to the family of the windows of the next level. -/
theorem subspacePoint_ambientInclusion (W : ∀ j, Submodule k (ρ.Slots j N → k))
    (h : ∀ j, Module.finrank k (W j) < Fintype.card (ρ.Slots j N) + 1) :
    familyPoint ρ N W h ≫ ρ.ambientInclusion N k =
      familyPoint ρ (N + 1) (fun j => nextWindow ρ j N (W j))
        (fun j => finrank_nextWindow_lt ρ j N (W j)) := by
  apply Over.OverMorphism.ext
  refine ρ.ambient_hom_ext (N + 1) (by rw [Over.w, Over.w]) fun j => ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ρ.ambientInclusion_factor N k j)).trans ?_)
  rw [← Category.assoc, familyPoint_left_factor, familyPoint_left_factor]
  obtain ⟨M, J, hMJ, hspan⟩ := Grassmannian.exists_frame (W j)
  have hblock : IsUnit ((Grassmannian.blockMatrix M (ρ.size j)).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [Grassmannian.det_blockMatrix_submatrix]
  have hJ' : IsUnit (((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k)).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [show ((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k)).submatrix id
        (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) =
        (Grassmannian.blockMatrix M (ρ.size j)).submatrix id
          (Sum.map J id ∘ finSumFinEquiv.symm) from
      Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N k j _ i _]
  rw [MatrixRealisation.subspacePoint_left_eq (d := ⟨_, h j⟩) hMJ (W j) (h j) hspan.symm,
    MatrixRealisation.subspacePoint_left_eq (d := ⟨_, ρ.add_size_lt N j ⟨_, h j⟩⟩) hJ'
      (nextWindow ρ j N (W j)) (finrank_nextWindow_lt ρ j N (W j))
      (nextWindow_eq_span ρ j N M (W j) hspan.symm),
    Category.assoc, ρ.latticeFactorι_factorInclusion, ← Category.assoc, ← Category.assoc,
    Grassmannian.chartPoint_extend M J hMJ _ hblock]
  have hid : (algebraMap k k).comp (RingHom.id k) = algebraMap k k := RingHom.comp_id _
  have hmap : (ρ.slotMatrix j N k).map (algebraMap k k) = ρ.slotMatrix j N k := by simp
  rw [Grassmannian.chartPoint_substitution hid (ρ.slotMatrix j N k)
    (ρ.slotMatrix_rightInverse j N k) _ _ hblock
    (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) (by rwa [hmap])]
  simp only [hmap]

/-- The inclusion sends subspaces stable under `t` to subspaces stable under `t`. -/
theorem ambientInclusion_stable (W : ∀ j, Submodule k (ρ.Slots j N → k))
    (h : ∀ j, Module.finrank k (W j) < Fintype.card (ρ.Slots j N) + 1)
    (hW : ∀ j, W j ≤ (W j).comap (LoopPointTests.slotShift ρ N j)) :
    ∃ (W' : ∀ j, Submodule k (ρ.Slots j (N + 1) → k))
      (h' : ∀ j, Module.finrank k (W' j) < Fintype.card (ρ.Slots j (N + 1)) + 1),
      familyPoint ρ N W h ≫ ρ.ambientInclusion N k = familyPoint ρ (N + 1) W' h' ∧
      ∀ j, W' j ≤ (W' j).comap (LoopPointTests.slotShift ρ (N + 1) j) := by
  refine ⟨_, _, subspacePoint_ambientInclusion ρ N W h, fun j v hv => ⟨fun a => ?_, ?_⟩⟩
  · simp [LoopPointTests.slotShift]
  · have hmem := Submodule.mem_comap.1 (hW j hv.2)
    show (fun p : ρ.Slots j N =>
      LoopPointTests.slotShift ρ (N + 1) j v ⟨(p.down.1, ⟨p.down.2.1 + 1, by omega⟩)⟩) ∈ W j
    convert hmem using 1
    funext p
    simp only [LoopPointTests.slotShift, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_one_ne_zero,
      if_false]
    by_cases hs : p.down.2.1 = 0
    · rw [if_pos hs]
      refine (congrArg v ?_).trans (hv.1 p.down.1)
      exact ULift.ext _ _ (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · rw [if_neg hs]
      refine congrArg v (ULift.ext _ _ (Prod.ext rfl (Fin.ext ?_)))
      simp only
      omega

open LoopPointTests in
/-- The point `t Λ₀ / t Λ₀ = 0` of the loop `t` at level one goes to `t Λ₀ / t² Λ₀`, the line of
degree one. -/
theorem loopPoint_ambientInclusion_loopPow (k : Type) [Field k] :
    ((LoopPointTests.standard k).loopPoint 1 (loopPow k 1) ≫
        (LoopPointTests.standard k).ambientInclusion 1 k ≫ Pi.π _ (0 : Fin 1)).left =
      coordinatePoint k (fun _ : Fin 1 =>
        (⟨((0 : Fin 1), (3 : Fin 4))⟩ : (LoopPointTests.standard k).Slots (0 : Fin 1) 2))
        (Function.injective_of_subsingleton _) := by
  have e := (LoopPointTests.standard k).loopPoint_ambientInclusion 1
    ((isBounded_loopPow_iff k 1 1).2 (by norm_num))
  refine (congrArg Over.Hom.left (Category.assoc _ _ _).symm).trans
    ((congrArg Over.Hom.left (congrArg (· ≫ Pi.π _ (0 : Fin 1)) e)).trans
      ((loopPoint_loopPow k 2 1 (by norm_num) (by norm_num)).trans ?_))
  congr 1
  funext a
  refine ULift.ext _ _ (Prod.ext rfl (Fin.ext ?_))
  have := a.2
  change ((1 : ℤ) + (2 : ℕ)).toNat + a.1 = 3
  omega

open GLTwoSchubert in
/-- The inclusion keeps apart the points of the loops `[[1, c t⁻¹], [0, 1]]` of `GL₂`. -/
theorem ambientInclusion_line_injective (k : Type) [Field k] :
    Function.Injective fun c : k => (GLTwoSchubert.standard k).loopPoint 1 (line k k c) ≫
      (GLTwoSchubert.standard k).ambientInclusion 1 k := by
  intro c c' h
  refine LoopPointTests.loopPoint_line_injective k (Over.OverMorphism.ext ?_)
  have := (GLTwoSchubert.standard k).isClosedImmersion_ambientInclusion 1 k
  exact (cancel_mono ((GLTwoSchubert.standard k).ambientInclusion 1 k).left).1
    (congrArg (fun f => f.left) h)

/-- At a jet whose coordinates are those of the identity the matrix is the identity. -/
theorem jetMatrix_map_one (φ : JetAlgebra k H (2 * N) →ₐ[k] k)
    (hφ : ∀ h n, n < 2 * N → φ (JetAlgebra.coordinate h n) =
      if n = 0 then Coalgebra.counit (R := k) h else 0) :
    (ρ.jetMatrix j N).map φ = 1 := by
  ext p q
  rcases p with ⟨b, s'⟩
  rcases q with ⟨a, s⟩
  simp only [Matrix.map_apply, MatrixRealisation.jetMatrix, Matrix.of_apply, Matrix.one_apply]
  have := s.2
  split_ifs with hle heq heq
  · obtain ⟨rfl, rfl⟩ : b = a ∧ s' = s := by simpa using heq
    rw [hφ _ _ (by omega), if_pos (Nat.sub_self _), (ρ.isComatrix j).2, if_pos rfl]
  · rw [hφ _ _ (by omega)]
    split_ifs with h0
    · rw [(ρ.isComatrix j).2, if_neg]
      rintro rfl
      have : s' = s := Fin.ext (by rw [Fin.le_def] at hle; omega)
      exact heq (by rw [this])
    · rfl
  · obtain ⟨rfl, rfl⟩ : b = a ∧ s' = s := by simpa using heq
    exact absurd le_rfl hle
  · exact map_zero φ

/-- The jet matrix does not lower degrees. -/
theorem jetMatrix_eq_zero_of_lt (p q : ρ.Slots j N) (h : q.down.2 < p.down.2) :
    ρ.jetMatrix j N p q = 0 := by
  simp [MatrixRealisation.jetMatrix, not_le.2 h]

/-- If the coefficient `(a, b)` of the representation vanishes, the jets carry the vectors
`tⁱ e_b` to vectors without component in `e_a`: they act by the matrix, not by its transpose. -/
theorem jetMatrix_eq_zero_of_coeff_eq_zero (a b : Fin (ρ.size j)) (h : ρ.coeff j a b = 0)
    (s s' : Fin (2 * N)) : ρ.jetMatrix j N ⟨(b, s')⟩ ⟨(a, s)⟩ = 0 := by
  simp only [MatrixRealisation.jetMatrix, Matrix.of_apply, h]
  split_ifs
  · have h0 := JetAlgebra.coordinate_smul (k := k) (m := 2 * N) 0 (0 : H) (s.1 - s'.1)
    simpa using h0
  · rfl

end LanglandsStatement.Satake.AmbientMapsTests

end
