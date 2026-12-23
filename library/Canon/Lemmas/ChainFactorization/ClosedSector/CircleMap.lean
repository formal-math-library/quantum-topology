/-
From values at cyclic words to the value of the hom functor at one circle.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleMorphisms
import Canon.Lemmas.ChainFactorization.ClosedSector.WordCyclicBar
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Functor

/-!
# The cyclic bar differential is the differential at one circle

When the values of an extended Calabi–Yau category are those of a module over the category of open
surfaces, a value at a based cyclic word gives the class of the generator of that word with it.
This carries the cyclic bar differential to the differential of the tensor product.

* `ChainFactorization.ClosedSector.Realisation`: values that are those of a module.
* `ChainFactorization.ClosedSector.circleMap_boundary`: the chain map.
-/

universe u

noncomputable section

namespace ChainFactorization

/-- The corners of a rotated word. -/
theorem ClosedWord.corners_rots {L : Type u} (W : ClosedWord L) {j : ℕ} (hj : j ≤ W.size) :
    (W.rots j).corners = W.corners.rotate (W.size - j) := by
  induction j with
  | zero => rw [ClosedWord.rots, Nat.sub_zero, ← W.length_corners, List.rotate_length]
  | succ j ih =>
    rw [ClosedWord.rots, ClosedWord.corners_rot, ih (by omega), W.size_rots, List.rotate_rotate,
      show W.size - j + (W.size - 1) = W.size - (j + 1) + W.size by omega, ← List.rotate_mod,
      W.length_corners, Nat.add_mod_right, ← W.length_corners, List.rotate_mod]

namespace ClosedSector

open CategoryTheory CellList ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
  TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The values of an extended Calabi–Yau category are those of a module, with permutations acting
through relabellings and each disc through its cell times its weight. -/
structure Realisation (Φ : UnitalExtendedCalabiYau.{u, u, u} K L d)
    (M : LeftModule.{u, u, u, u} K (Open K d L)) where
  /-- The values. -/
  value : ∀ α, Φ.obj α ≃ₗ[K] M.obj (openObject α)
  value_d : ∀ α x, value α (Φ.d α x) = M.d _ (value α x)
  value_perm : ∀ {α β} (σ : IntervalPerm α β) x,
    value β (Φ.perm σ x) = M.act (permHom σ) (value α x)
  value_act : ∀ (g : Disc L) (α) x,
    value _ (Φ.act g α x) = (g.weight : K) • M.act (discHom g α) (value _ x)

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- The class of the generator of a word with a value. -/
def wordClass (W : ClosedWord L) :
    M.obj (openObject (arcs W.1)) →ₗ[K]
      coendModule (homFunctor (openInclusion K d L) (oneCircle K d L)) M :=
  coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
      (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
      (chainClass K d (genCell (ClosedWord.cornersEquiv L W).1)) ∘ₗ
    M.act (wordHom W)

/-- A generator after a morphism between open parts is the generator with the value moved. -/
theorem coendClass_act_wordHom (W V : ClosedWord L)
    (φ : (openObject (arcs W.1) : Open K d L) ⟶ openObject (arcs V.1))
    (y : M.obj (openObject (arcs W.1))) :
    coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
        (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
        ((homFunctor (openInclusion K d L) (oneCircle K d L)).act
          ((wordHomInv W : genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶ _) ≫
            φ ≫ wordHom V) (chainClass K d (genCell (ClosedWord.cornersEquiv L V).1)))
        (M.act (wordHom W) y) = wordClass M V (M.act φ y) := by
  rw [coendClass_act, wordClass, LinearMap.comp_apply, ← M.act_comp, ← M.act_comp,
    ← Category.assoc, wordHom_inv, Category.id_comp]

theorem wordDegree_corners (W : ClosedWord L) :
    wordDegree (ClosedWord.cornersEquiv L W).1 = (W.size : ℤ) - 1 := by
  show ∑ _c : Fin 1, ((W.corners.length : ℤ) - 1) = _
  rw [Finset.sum_const, W.length_corners]
  simp

/-- The generator of a word has one less than its number of letters as degree. -/
theorem chainClass_genCell_mem (W : ClosedWord L) :
    chainClass K d (genCell (ClosedWord.cornersEquiv L W).1) ∈
      (homFunctor (openInclusion K d L) (oneCircle K d L)).deg
        (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) ((W.size : ℤ) - 1) := by
  rw [← wordDegree_corners, ← degree_genCell _ d]
  exact chainClass_mem _

/-- The differential of the class of a generator. -/
theorem coendD_wordClass (W : ClosedWord L) (x : M.obj (openObject (arcs W.1))) :
    coendD (homFunctor (openInclusion K d L) (oneCircle K d L)) M (wordClass M W x) =
      coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
          (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
          (boundarySum K d (genCell (circleWord W.corners))) (M.act (wordHom W) x) +
        ((W.size : ℤ) - 1).negOnePow • wordClass M W (M.d _ x) := by
  simp only [wordClass, LinearMap.comp_apply]
  refine (coendD_coendClass _ _ (chainClass_genCell_mem W) _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (fun z => coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
      (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) z (M.act (wordHom W) x))
      (boundaryChain_chainClass (isNodal_genCell _ (ClosedWord.cornersEquiv L W).2))
  · rw [M.d_act x (closedDegZero_wordHom W).1, (closedDegZero_wordHom W).2, map_zero,
      LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]
    rfl

/-- The boundary of a generator in the tensor product, block by block. -/
theorem coendClass_boundarySum_genCell (W : ClosedWord L)
    (y : M.obj (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))) :
    coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
        (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
        (boundarySum K d (genCell (circleWord W.corners))) y =
      ∑ s ∈ Finset.Icc 2 W.size,
        ∑ p ∈ (Finset.range (W.size + 1) ×ˢ Finset.range W.size).filter
          (fun p => p.1 + s ≤ W.size ∧ CyclicBar.collapse p.1 s p.2 = 0),
          (((blockExponent W.size s p.1 p.2).negOnePow : ℤ) : K) •
            coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
              (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
              (CellList.blockTerm K d W.corners s p.1 p.2) y := by
  let F := (coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
    (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))).flip y
  refine (congrArg F (boundarySum_genCell_circle K d W.corners)).trans ?_
  rw [W.length_corners]
  refine (map_sum F _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  exact (map_sum F _ _).trans (Finset.sum_congr rfl fun p _ => map_smul F _ _)

variable {M} {Φ : UnitalExtendedCalabiYau.{u, u, u} K L d} (R : Realisation Φ M)

/-- **The map to the tensor product.** -/
def circleMap : Φ.WordValues →ₗ[K]
    coendModule (homFunctor (openInclusion K d L) (oneCircle K d L)) M :=
  Φ.onWords fun W => wordClass M W ∘ₗ (R.value (arcs W.1)).toLinearMap

theorem circleMap_incl (W : ClosedWord L) (x : Φ.obj (arcs W.1)) :
    circleMap R (Φ.wordIncl W x) = wordClass M W (R.value _ x) := by
  rw [circleMap, UnitalExtendedCalabiYau.onWords_incl]
  rfl

theorem value_place (g : Disc L) (A C : List (L × L)) {X Y : List (L × L)}
    (σ : IntervalPerm X ((A ++ g.source) ++ C)) (ρ : IntervalPerm ((A ++ g.target) ++ C) Y)
    (x : Φ.obj X) :
    R.value Y (Φ.perm ρ (Φ.place g A C (Φ.perm σ x))) =
      (g.weight : K) • M.act (permHom (σ.trans (IntervalPerm.swapLast A g.source C)) ≫
        discHom g (A ++ C) ≫ permHom ((IntervalPerm.swapLast A C g.target).trans ρ))
          (R.value X x) := by
  rw [UnitalExtendedCalabiYau.place_apply, ← Φ.perm_trans, ← Φ.perm_trans, R.value_perm,
    R.value_act, R.value_perm, map_smul, M.act_comp, M.act_comp]

/-- One block of the cyclic bar differential. -/
theorem circleMap_op (W : ClosedWord L) {s i j : ℕ} (hs : 2 ≤ s) (hi : i + s ≤ W.size)
    (hj : j < W.size) (hc : CyclicBar.collapse i s j = 0) (x : Φ.obj (arcs W.1)) :
    circleMap R (Φ.wordOp i s ((Φ.wordRot ^ j) (Φ.wordIncl W x))) =
      (((blockExponent W.size s i j).negOnePow : ℤ) : K) •
        coendClass (homFunctor (openInclusion K d L) (oneCircle K d L)) M
          (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
          (CellList.blockTerm K d W.corners s i j) (M.act (wordHom W) (R.value _ x)) := by
  set n := W.size with hn
  let U := W.rots j
  have hU : U.size = n := W.size_rots j
  have hiU : i + s ≤ U.size := hU.symm ▸ hi
  let σ : IntervalPerm (arcs W.1) (arcs U.1) :=
    (IntervalPerm.ofEq (List.take_append_drop (n - j) (arcs W.1)).symm).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq (W.arcs_rots (j := j) hj.le).symm))
  have hW := W.length_arcs_val
  have hσ : ∀ p, p < n → σ.dest p = if p + j < n then p + j else p + j - n := fun p hp => by
    simp only [σ, IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap,
      List.length_take, List.length_drop, hW, ← hn]
    split_ifs <;> omega
  have hinv : ∀ p, p < n → σ.dest ((p + (n - j)) % n) = p := fun p hp => by
    rw [hσ _ (Nat.mod_lt _ (by omega))]
    rcases Nat.lt_or_ge (p + (n - j)) n with h | h
    · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
      omega
  have hl := U.length_eq
  set A := arcs (U.1.take (i + 1)) with hAdef
  set C := arcs (U.1.drop (i + s)) with hCdef
  set g : Disc L := .mult (block U.1 i s) (length_block U.1 i s (by omega) hs) with hg
  have hA : A.length = i := by
    rw [hAdef, length_arcs, List.length_take]; omega
  have hC : C.length = n - i - s := by
    rw [hCdef, length_arcs, List.length_drop]; omega
  have hgs : g.source.length = s := by
    simp only [hg, Disc.source, length_arcs, block, List.length_take, List.length_drop]
    omega
  have hgw : (g.weight : K) = (((s : ℤ).negOnePow : ℤ) : K) := by
    have : (block U.1 i s).length - 1 = s := by
      simp only [block, List.length_take, List.length_drop]; omega
    simp only [hg, Disc.weight, this]
  set V := U.merge i s hiU with hVdef
  have hV : V.corners = blockWord (W.corners.rotate (n - j)) i s := by
    rw [hVdef, ClosedWord.corners_merge _ _ _ hiU (by omega), W.corners_rots hj.le]
  have eU : arcs U.1 = (A ++ g.source) ++ C := arcs_eq_block U.1 i s (by omega)
  have eV : (A ++ g.target) ++ C = arcs V.1 := U.arcs_merge i s hiU
  rw [Φ.wordRot_pow_incl hj.le rfl hσ, map_zsmul,
    Φ.wordOp_incl hs hiU (length_block U.1 i s (by omega) hs) rfl
      (show outer U.1 i s = V.1 from rfl) hA eU eV,
    smul_smul, map_zsmul, circleMap_incl, ← Φ.perm_trans]
  erw [value_place R g A C]
  rw [map_smul, hgw, ← Int.cast_smul_eq_zsmul K, smul_smul,
    ← coendClass_act_wordHom M W V, blockTerm_eq_act hs hi hj hc hV (P := A ++ C) hgs rfl
      (τ := (σ.trans (IntervalPerm.ofEq eU)).trans (IntervalPerm.swapLast A g.source C))
      (ρ := (IntervalPerm.swapLast A C g.target).trans (IntervalPerm.ofEq eV))
      ?_ ?_ ?_ ?_]
  · simp only [Category.assoc]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add, blockExponent, hU, hn]
    ring_nf
  all_goals simp only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
    IntervalPerm.dest_swapLast, List.length_append, hA, hC, hgs]
  · intro k hk
    rw [hinv _ (by omega)]
    split_ifs <;> omega
  · intro m hm
    rw [hinv _ (by split_ifs <;> omega)]
    split_ifs <;> omega
  · intro m hm
    have ht : g.target.length = 1 := rfl
    simp only [ht]
    split_ifs <;> omega
  · have ht : g.target.length = 1 := rfl
    simp only [ht]
    split_ifs <;> omega

/-- **The chain map.** -/
theorem circleMap_boundary (x : Φ.WordValues) :
    circleMap R (Φ.wordCyclicBar.boundary x) =
      coendD (homFunctor (openInclusion K d L) (oneCircle K d L)) M (circleMap R x) := by
  refine LinearMap.congr_fun (f := circleMap R ∘ₗ Φ.wordCyclicBar.boundary)
    (g := coendD (homFunctor (openInclusion K d L) (oneCircle K d L)) M ∘ₗ circleMap R)
    (Φ.words_ext fun W y => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    CyclicBar.boundary_apply _ (n := W.size) (Φ.wordIncl_mem W y), CyclicBar.boundaryTerm,
    LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, circleMap_incl, coendD_wordClass,
    coendClass_boundarySum_genCell, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [CyclicBar.slotSum_apply, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hs hp
    rw [show Φ.wordCyclicBar.op = Φ.wordOp from rfl,
      show Φ.wordCyclicBar.rot = Φ.wordRot from rfl,
      circleMap_op R W hs.1 hp.2.1 hp.1.2 hp.2.2]
  · rw [show Φ.wordCyclicBar.d = Φ.wordD from rfl, UnitalExtendedCalabiYau.wordD_incl, map_zsmul,
      circleMap_incl, R.value_d]
    rfl

end ClosedSector

end ChainFactorization
