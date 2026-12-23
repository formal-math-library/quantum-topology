import Canon.BorderedFloer.AInfinityModule.Sanity
import Canon.BorderedFloer.AInfinityModule.Witnesses.Examples
import Canon.BorderedFloer.AInfinityModule.Witnesses.SolidTorus
import Canon.BorderedFloer.BoxTensor
import Canon.BorderedFloer.TypeDStructure.Sanity
import Canon.Lemmas.BorderedFloer.BoxTensor.Dimension
import Canon.Lemmas.BorderedFloer.BoxTensor.TypeD
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Module.Prod

/-!
# Tests for the box tensor product
-/

namespace BorderedFloer.BoxTensorTest

open BorderedFloer CategoryTheory GroundedAlgebraTest AInfinityModuleTest FurtherNotions

/-- The entries of a path of two arrows, the second chord and then the first. -/
def chainEntry (x y : Fin 3) : TorusAlgebra :=
  if x = 0 ∧ y = 1 then TorusAlgebra.ρ {2} else if x = 1 ∧ y = 2 then TorusAlgebra.ρ {1} else 0

/-- The second chord followed by the first. -/
def chain : TypeDStructure torusDGA where
  Gen := Fin 3
  idem := ![1, 0, 1]
  δ x y := chainEntry x y
  idem_mul_δ_mul_idem := by
    change ∀ x y : Fin 3, TorusAlgebra.ι (![1, 0, 1] x) * chainEntry x y *
      TorusAlgebra.ι (![1, 0, 1] y) = chainEntry x y
    decide
  relation := by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 3, (∑ z : Fin 3, chainEntry x z * chainEntry z y) + 0 = 0
    decide +kernel

/-- Without inputs the differential is the differential of the module. -/
theorem boxTerm_zero {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D)
    (p q : M.Gen × N.Gen) :
    boxTerm M N 0 p q = if p.2 = q.2 then M.op [] p.1 q.1 else 0 := by
  rw [boxTerm]
  by_cases h : p.2 = q.2
  · rw [if_pos h, Finset.sum_eq_single fun _ => p.2]
    · rw [if_pos ⟨rfl, h⟩, List.ofFn_zero]
    · intro w _ hw
      refine if_neg fun e => hw (funext fun j => ?_)
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact e.1
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun w _ => if_neg fun e => h (e.1.symm.trans e.2)

/-- The terms as sums over paths, step by step. -/
theorem boxTerm_eq {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D) (k : ℕ)
    (p q : M.Gen × N.Gen) : boxTerm M N k p q = pathSum N.δ k M.op p.2 q.2 p.1 q.1 := by
  rw [boxTerm, pathSum_eq_sum, Finset.sum_apply, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl

/-- Where the module or the structure is bounded, only finitely many iterates and values contribute
to the differential of a generator, so the default value of an infinite sum never enters. -/
theorem boxTerm_finite {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D)
    (hb : M.IsBounded ∨ N.IsBounded) (p : M.Gen × N.Gen) :
    {r : ℕ × M.Gen × N.Gen | boxTerm M N r.1 p r.2 ≠ 0}.Finite := by
  obtain ⟨n, hn⟩ := (isPathFinite_op hb).1
  refine ((Set.finite_Iio n).biUnion fun k _ => Set.finite_iUnion fun y =>
    (Set.finite_singleton k).prod ((pathSum N.δ k M.op p.2 y p.1).hasFiniteSupport.prod
      (Set.finite_singleton y))).subset fun r hr => ?_
  rw [Set.mem_ofPred_eq, boxTerm_eq] at hr
  refine Set.mem_biUnion (Set.mem_Iio.2 (not_le.1 fun h => hr ?_))
    (Set.mem_iUnion.2 ⟨r.2.2, rfl, hr, rfl⟩)
  rw [hn _ h]
  rfl

/-- The coefficients of the differential of the product. -/
theorem coefficient {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D)
    (hb : M.IsBounded ∨ N.IsBounded) (p q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2}) :
    boxDifferential M N (Finsupp.single p 1) q = ∑ᶠ k : ℕ, boxTerm M N k p.1 q.1 := by
  have h : (Function.support fun q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2} =>
      ∑ᶠ k : ℕ, boxTerm M N k p.1 q.1).Finite := by
    refine (((boxTerm_finite M N hb p.1).image Prod.snd).preimage
      Subtype.val_injective.injOn).subset fun q hq => ?_
    obtain ⟨k, hk⟩ : ∃ k, boxTerm M N k p.1 q.1 ≠ 0 := by
      by_contra! h
      exact hq (finsum_eq_zero_of_forall_eq_zero h)
    exact ⟨(k, q.1), hk, rfl⟩
  rw [boxDifferential, Finsupp.linearCombination_single, one_smul]
  exact DFunLike.congr_fun (finsum_single (Finsupp.ofSupportFinite _ h)) q

/-- The path is bounded: it has no part of length three. -/
theorem chain_bounded : chain.IsBounded := by
  intro x
  refine ⟨3, fun k hk y => Finset.sum_eq_zero fun w _ => ?_⟩
  split_ifs
  · have h : ∀ a b c d : Fin 3, chainEntry a b = 0 ∨ chainEntry b c = 0 ∨ chainEntry c d = 0 := by
      decide
    rcases h (w (Fin.castSucc ⟨0, by omega⟩)) (w (Fin.succ ⟨0, by omega⟩))
      (w (Fin.succ ⟨1, by omega⟩)) (w (Fin.succ ⟨2, by omega⟩)) with e | e | e
    · exact MultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin k) e
    · exact MultilinearMap.map_coord_zero _ (⟨1, by omega⟩ : Fin k) e
    · exact MultilinearMap.map_coord_zero _ (⟨2, by omega⟩ : Fin k) e
  · rfl

/-- The terms with three steps or more vanish. -/
theorem chain_long (k : ℕ) (p q : solidTorus.Gen × chain.Gen) :
    boxTerm solidTorus chain (k + 3) p q = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs
  · refine (solidTorus_op ..).trans (word_zero _ (List.mem_ofFn.2 ?_)).2
    have h : ∀ a b c d : Fin 3, chainEntry a b = 0 ∨ chainEntry b c = 0 ∨ chainEntry c d = 0 := by
      decide
    rcases h (w (Fin.castSucc ⟨0, by omega⟩)) (w (Fin.succ ⟨0, by omega⟩))
      (w (Fin.succ ⟨1, by omega⟩)) (w (Fin.succ ⟨2, by omega⟩)) with e | e | e
    · exact ⟨⟨0, by omega⟩, e⟩
    · exact ⟨⟨1, by omega⟩, e⟩
    · exact ⟨⟨2, by omega⟩, e⟩
  · rfl

/-- The generators of the product: the middle of the path is in the wrong idempotent. -/
theorem chain_generators (x : solidTorus.Gen) (j : Fin 3) :
    solidTorus.idem x = chain.idem j ↔ j ≠ 1 := by
  revert j
  change ∀ j : Fin 3, (1 : ZMod 2) = ![1, 0, 1] j ↔ j ≠ 1
  decide

/-- The terms with at most two steps: two steps from the start of the path lead to its end. -/
theorem chain_short : ∀ (k : Fin 3) (x x' : solidTorus.Gen) (j j' : Fin 3),
    boxTerm solidTorus chain k (x, j) (x', j') = if k = 2 ∧ j = 0 ∧ j' = 2 then 1 else 0 := by
  intro k x x' j j'
  simp only [boxTerm, solidTorus_op]
  revert k j j'
  change ∀ k j j' : Fin 3, (∑ w : Fin (k + 1) → Fin 3, if w 0 = j ∧ w (Fin.last k) = j' then
    solidWord (List.ofFn fun i => chainEntry (w i.castSucc) (w i.succ)) else 0) =
      if k = 2 ∧ j = 0 ∧ j' = 2 then 1 else 0
  decide +kernel

/-- The coefficients of the product of the solid torus and the path. -/
theorem chain_coefficient (x x' : solidTorus.Gen) (j j' : Fin 3)
    (h : solidTorus.idem x = chain.idem j) (h' : solidTorus.idem x' = chain.idem j') :
    boxDifferential solidTorus chain (Finsupp.single ⟨(x, j), h⟩ 1) ⟨(x', j'), h'⟩ =
      if j = 0 ∧ j' = 2 then 1 else 0 := by
  rw [coefficient _ _ (.inr chain_bounded), finsum_eq_single _ 2]
  · exact (chain_short 2 x x' j j').trans (by simp)
  · intro k hk
    rcases k with _ | _ | _ | k
    · exact (chain_short 0 x x' j j').trans (by simp)
    · exact (chain_short 1 x x' j j').trans (by simp)
    · exact absurd rfl hk
    · exact chain_long k _ _

/-- The iterate of length two feeds the third operation: the start of the path goes to its end, and
the end goes to nothing. -/
theorem chain_differential (x : solidTorus.Gen) :
    boxDifferential solidTorus chain (Finsupp.single ⟨(x, (0 : Fin 3)), rfl⟩ 1) =
        Finsupp.single ⟨(x, (2 : Fin 3)), rfl⟩ 1 ∧
      boxDifferential solidTorus chain (Finsupp.single ⟨(x, (2 : Fin 3)), rfl⟩ 1) = 0 := by
  constructor <;>
    refine Finsupp.ext fun ⟨⟨x', j'⟩, h'⟩ => (chain_coefficient x x' _ j' _ h').trans ?_
  · by_cases hj : j' = (2 : Fin 3)
    · subst hj
      exact Finsupp.single_eq_same.symm
    · refine (if_neg fun h => hj h.2).trans (Finsupp.single_eq_of_ne fun h => hj ?_).symm
      exact congrArg (fun q => q.1.2) h
  · simp

/-- It is enough that the structure is bounded: the module of the solid torus is not, and its
product with the path has a differential other than zero. -/
theorem differential_ne_zero_of_not_isBounded :
    ¬ solidTorus.IsBounded ∧ chain.IsBounded ∧ boxDifferential solidTorus chain ≠ 0 :=
  ⟨solidTorus_not_bounded, chain_bounded, fun h => by
    have e := (chain_differential ()).1
    rw [h, LinearMap.zero_apply] at e
    exact one_ne_zero (Finsupp.single_eq_zero.1 e.symm)⟩

/-- The differential of the module passes to the product with one isolated generator. -/
theorem acyclic_differential :
    boxTerm acyclic TypeDStructureTest.oneArrow 0 ((0 : Fin 2), (0 : Fin 2))
        ((1 : Fin 2), (0 : Fin 2)) = 1 ∧
      boxTerm acyclic TypeDStructureTest.oneArrow 0 ((1 : Fin 2), (0 : Fin 2))
        ((0 : Fin 2), (0 : Fin 2)) = 0 := by
  rw [boxTerm_zero, boxTerm_zero]
  decide +kernel

/-- Along a path of two arrows the module is fed the coefficients on the way, in this order. -/
theorem path_order : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A] (D : GroundedDGA A Unit)
    (M : AInfinityModule D) (N : TypeDStructure D) (e : Fin 3 ≃ N.Gen) (a b : A),
    (∀ i j, N.δ (e i) (e j) = if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 2 then b else 0) →
      ∀ x x' i, boxDifferential M N (Finsupp.single ⟨(x, e 0), rfl⟩ 1) ⟨(x', e i), rfl⟩ =
        M.op ([a, b].take i) x x' := by
  intro A _ _ D M N e a b hδ x x' i
  have hstep (y z) (h : N.δ y z ≠ 0) : (e.symm z : ℕ) = e.symm y + 1 := by
    rw [← e.apply_symm_apply y, ← e.apply_symm_apply z, hδ] at h
    generalize e.symm y = s at h ⊢
    generalize e.symm z = t at h ⊢
    fin_cases s <;> fin_cases t <;> simp_all
  have hN : N.IsBounded := fun x => ⟨3, fun k hk y => Finset.sum_eq_zero fun w _ => by
    split_ifs
    · by_cases h₀ : N.δ (w (Fin.castSucc ⟨0, by omega⟩)) (w (Fin.succ ⟨0, by omega⟩)) = 0
      · exact MultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin k) h₀
      by_cases h₁ : N.δ (w (Fin.castSucc ⟨1, by omega⟩)) (w (Fin.succ ⟨1, by omega⟩)) = 0
      · exact MultilinearMap.map_coord_zero _ (⟨1, by omega⟩ : Fin k) h₁
      by_cases h₂ : N.δ (w (Fin.castSucc ⟨2, by omega⟩)) (w (Fin.succ ⟨2, by omega⟩)) = 0
      · exact MultilinearMap.map_coord_zero _ (⟨2, by omega⟩ : Fin k) h₂
      have e₀ := hstep _ _ h₀
      have e₁ := hstep _ _ h₁
      have e₂ := hstep _ _ h₂
      simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.reduceAdd] at e₀ e₁ e₂
      omega
    · rfl⟩
  have hop : IsEntryAdditive M.op := M.balanced.add
  have hsucc {f : List A → M.Gen → M.Gen →₀ ZMod 2} (hf : IsEntryAdditive f) (k : ℕ)
      (j : Fin 3) (y : N.Gen) : pathSum N.δ (k + 1) f (e j) y =
        if j = 0 then pathSum N.δ k (fun l => f (a :: l)) (e 1) y else
          if j = 1 then pathSum N.δ k (fun l => f (b :: l)) (e 2) y else 0 := by
    have hz : pathSum N.δ k (fun l => f (0 :: l)) = 0 :=
      pathSum_eq_zero _ _ fun l _ => hf.map_zero [] l
    rw [pathSum_succ, ← e.sum_comp, Fin.sum_univ_three]
    simp only [hδ]
    fin_cases j <;> simp [hz]
  have hpath (k : ℕ) : pathSum N.δ k M.op (e 0) (e i) =
      if k = i then M.op ([a, b].take i) else 0 := by
    rcases k with _ | _ | _ | k
    · rw [pathSum_zero]
      fin_cases i <;> simp
    · rw [hsucc hop, if_pos rfl, pathSum_zero]
      fin_cases i <;> simp
    · rw [hsucc hop, if_pos rfl, hsucc (hop.cons a), if_neg one_ne_zero, if_pos rfl, pathSum_zero]
      fin_cases i <;> simp
    · rw [hsucc hop, if_pos rfl, hsucc (hop.cons a), if_neg one_ne_zero, if_pos rfl,
        hsucc ((hop.cons a).cons b), if_neg (by decide), if_neg (by decide), if_neg (by omega)]
  rw [coefficient _ _ (.inr hN), finsum_eq_single _ (i : ℕ)]
  · rw [boxTerm_eq, hpath, if_pos rfl]
  · intro k hk
    rw [boxTerm_eq, hpath, if_neg hk]
    rfl

/-- Beside generators without arrows the differential is that of the module. -/
theorem isolated_differential : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A]
    (D : GroundedDGA A Unit) (M : AInfinityModule D) (N : TypeDStructure D), N.δ = 0 →
      ∀ p q, boxDifferential M N (Finsupp.single p 1) q =
        if p.1.2 = q.1.2 then M.op [] p.1.1 q.1.1 else 0 := by
  intro A _ _ D M N hδ p q
  have hN : N.IsBounded := fun x => ⟨1, fun k hk y => Finset.sum_eq_zero fun w _ => by
    split_ifs
    · exact MultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin k) (by rw [hδ]; rfl)
    · rfl⟩
  rw [coefficient _ _ (.inr hN), finsum_eq_single _ 0 fun k hk => ?_, boxTerm_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs
  · rw [List.ofFn_succ, hδ]
    exact DFunLike.congr_fun (congrFun (map_zero_input M.balanced.add [] _) _) _
  · rfl

/-- Sums over the paths with arrows in a basis: the arrows of each kind form a matrix. -/
theorem pathSum_basis {A H J : Type*} [Ring A] [Algebra (ZMod 2) A] [Fintype H] [DecidableEq H]
    [Fintype J] {δ : Matrix H H A} {a : J → A} {T : J → Matrix H H (ZMod 2)}
    (hδ : ∀ y z, δ y z = ∑ j, T j y z • a j) (k : ℕ) {f : List A → ZMod 2}
    (hf : IsEntryAdditive f) (y z : H) : pathSum δ k f y z =
      ∑ s : Fin k → J, f (List.ofFn fun i => a (s i)) * (List.ofFn fun i => T (s i)).prod y z := by
  induction k generalizing f y with
  | zero => simp [pathSum_zero, Matrix.one_apply]
  | succ k ih =>
    have hsmul (c : ZMod 2) (j : J) (l : List A) : f (c • a j :: l) = f (a j :: l) * c := by
      obtain rfl | rfl := zmodTwo c
      · simpa using hf.map_zero [] l
      · simp
    have hterm (w : H) : pathSum δ k (fun l => f (δ y w :: l)) w z =
        ∑ j, ∑ s : Fin k → J, f (a j :: List.ofFn fun i => a (s i)) *
          (T j y w * (List.ofFn fun i => T (s i)).prod w z) := by
      simp only [hδ, hf.map_sum, hsmul]
      rw [pathSum_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih fun pre b c post =>
        (congrArg (· * T j y w) (hf.cons (a j) pre b c post)).trans (add_mul ..)]
      simp only [mul_assoc]
    rw [pathSum_succ, Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_comm,
      ← (Fin.consEquiv fun _ : Fin (k + 1) => J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_)
    simp [Fin.consEquiv, List.ofFn_succ, Matrix.mul_apply, Finset.mul_sum]

/-- The formula with a basis: where the arrows are `δ = ∑ aⱼ ⊗ Tⱼ`, the module is fed the `aⱼ` and
the structure takes the steps `Tⱼ`, in the same order. -/
theorem explicit_formula {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} (M : AInfinityModule D) (N : TypeDStructure D)
    (hb : M.IsBounded ∨ N.IsBounded) {J : Type*} [Fintype J] {a : J → A}
    {T : J → Matrix N.Gen N.Gen (ZMod 2)} (hδ : ∀ y z, N.δ y z = ∑ j, T j y z • a j)
    (p q : {p : M.Gen × N.Gen // M.idem p.1 = N.idem p.2}) :
    boxDifferential M N (Finsupp.single p 1) q = ∑ᶠ k : ℕ, ∑ s : Fin k → J,
      M.op (List.ofFn fun i => a (s i)) p.1.1 q.1.1 *
        (List.ofFn fun i => T (s i)).prod p.1.2 q.1.2 := by
  rw [coefficient M N hb]
  refine finsum_congr fun k => ?_
  let φ : (M.Gen → M.Gen →₀ ZMod 2) →+ ZMod 2 :=
    (Finsupp.applyAddHom q.1.1).comp (Pi.evalAddMonoidHom _ p.1.1)
  rw [boxTerm_eq]
  refine (pathSum_map φ N.δ k M.op p.1.2 q.1.2).symm.trans ?_
  exact pathSum_basis hδ k (fun pre b c post =>
    (congrArg φ (M.balanced.add pre b c post)).trans (map_add φ _ _)) _ _

/-- A complex is homotopy equivalent to itself. -/
theorem equivalent_refl {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (d : V →ₗ[ZMod 2] V) : IsChainHomotopyEquivalent d d :=
  ⟨LinearMap.id, LinearMap.id, 0, 0, rfl, rfl, by simp, by simp⟩

/-- Two generators joined by the differential. -/
def interval : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun v := (0, v.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- An acyclic complex is homotopy equivalent to zero, without being isomorphic to it. -/
theorem interval_trivial :
    IsChainHomotopyEquivalent interval (0 : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin 0 → ZMod 2)) := by
  let back : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v => (v.2, 0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  refine ⟨0, 0, back, 0, by simp, by simp, ?_, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  apply LinearMap.ext
  change ∀ v : ZMod 2 × ZMod 2, (0, 0) = v + (0, v.2) + (v.1, 0)
  decide

/-- A complex with homology is not homotopy equivalent to zero. -/
theorem point_not_trivial :
    ¬ IsChainHomotopyEquivalent (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (0 : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin 0 → ZMod 2)) := by
  rintro ⟨f, g, h, k, -, -, e, -⟩
  have e' := LinearMap.congr_fun e 1
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
    LinearMap.zero_apply, map_zero, add_zero] at e'
  rw [Subsingleton.elim (f 1) 0, map_zero] at e'
  exact zero_ne_one e'

/-- Zero is not homotopy equivalent to a complex with homology either: both composites count. -/
theorem zero_not_point :
    ¬ IsChainHomotopyEquivalent (0 : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin 0 → ZMod 2))
      (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) := by
  rintro ⟨f, g, h, k, -, -, -, e⟩
  have e' := LinearMap.congr_fun e 1
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
    LinearMap.zero_apply, map_zero, add_zero] at e'
  rw [Subsingleton.elim (g 1) 0, map_zero] at e'
  exact zero_ne_one e'

/-- An acyclic complex is not equivalent to the same space without differential: the maps have
to be chain maps. -/
theorem acyclic_not_homology :
    ¬ IsChainHomotopyEquivalent
      (LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      (0 : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2) := by
  rintro ⟨f, g, h, k, hf, hg, -, e⟩
  have hfx : ∀ x, f (0, x) = 0 := fun x => by
    simpa using (LinearMap.congr_fun hf (x, 0)).symm
  have hgw : ∀ w, (g w).1 = 0 := fun w => by
    simpa using congrArg Prod.snd (LinearMap.congr_fun hg w)
  have e' := LinearMap.congr_fun e (1, 0)
  rw [LinearMap.comp_apply, show g (1, 0) = (0, (g (1, 0)).2) from Prod.ext (hgw _) rfl, hfx] at e'
  simp at e'
  exact zero_ne_one (congrArg Prod.fst e')

/-- Over a field two complexes are homotopy equivalent exactly when their homologies are
isomorphic. -/
theorem equivalent_iff_homology {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W}
    (hV : dV ∘ₗ dV = 0) (hW : dW ∘ₗ dW = 0) :
    IsChainHomotopyEquivalent dV dW ↔ Nonempty
      ((dV.ker ⧸ dV.range.comap dV.ker.subtype) ≃ₗ[ZMod 2]
        dW.ker ⧸ dW.range.comap dW.ker.subtype) := by
  have h₁ := isChainHomotopyEquivalent_homology dV hV
  have h₂ := isChainHomotopyEquivalent_homology dW hW
  constructor
  · intro h
    obtain ⟨f, g, _, _, -, -, e₁, e₂⟩ := h₁.symm.trans (h.trans h₂)
    exact ⟨.ofLinearMap f g (by simpa using e₂) (by simpa using e₁)⟩
  · rintro ⟨e⟩
    exact h₁.trans (.trans ⟨e.toLinearMap, e.symm.toLinearMap, 0, 0, by simp, by simp,
      by ext; simp, by ext; simp⟩ h₂.symm)

/-- The shape of an ungraded complex: one place, with an arrow to itself. -/
def loopShape : ComplexShape Unit where
  Rel _ _ := True
  next_eq _ _ := rfl
  prev_eq _ _ := rfl

/-- A vector space with a differential, as a complex in the sense of Mathlib with one place. -/
def ungraded {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (d : V →ₗ[ZMod 2] V)
    (h : d ∘ₗ d = 0) : HomologicalComplex (ModuleCat (ZMod 2)) loopShape where
  X _ := ModuleCat.of (ZMod 2) V
  d _ _ := ModuleCat.ofHom d
  shape _ _ hr := (hr trivial).elim
  d_comp_d' _ _ _ _ _ := by rw [← ModuleCat.ofHom_comp, h, ModuleCat.ofHom_zero]

/-- For complexes the notion is Mathlib's homotopy equivalence. -/
theorem equivalent_iff_homotopyEquiv {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W}
    (hV : dV ∘ₗ dV = 0) (hW : dW ∘ₗ dW = 0) :
    IsChainHomotopyEquivalent dV dW ↔
      Nonempty (HomotopyEquiv (ungraded dV hV) (ungraded dW hW)) := by
  constructor
  · rintro ⟨f, g, h, k, hf, hg, e₁, e₂⟩
    exact ⟨{
      hom :=
        { f := fun _ => ModuleCat.ofHom f
          comm' := fun _ _ _ => ModuleCat.hom_ext hf }
      inv :=
        { f := fun _ => ModuleCat.ofHom g
          comm' := fun _ _ _ => ModuleCat.hom_ext hg }
      homotopyHomInvId :=
        { hom := fun _ _ => ModuleCat.ofHom h
          zero := fun _ _ hr => (hr trivial).elim
          comm := fun _ => ModuleCat.hom_ext (e₁.trans (by
            change _ = h ∘ₗ dV + dV ∘ₗ h + LinearMap.id
            abel)) }
      homotopyInvHomId :=
        { hom := fun _ _ => ModuleCat.ofHom k
          zero := fun _ _ hr => (hr trivial).elim
          comm := fun _ => ModuleCat.hom_ext (e₂.trans (by
            change _ = k ∘ₗ dW + dW ∘ₗ k + LinearMap.id
            abel)) } }⟩
  · rintro ⟨e⟩
    let f : V →ₗ[ZMod 2] W := (e.hom.f ()).hom
    let g : W →ₗ[ZMod 2] V := (e.inv.f ()).hom
    let h : V →ₗ[ZMod 2] V := (e.homotopyHomInvId.hom () ()).hom
    let k : W →ₗ[ZMod 2] W := (e.homotopyInvHomId.hom () ()).hom
    have e₁ : g ∘ₗ f = h ∘ₗ dV + dV ∘ₗ h + LinearMap.id :=
      congrArg ModuleCat.Hom.hom (e.homotopyHomInvId.comm ())
    have e₂ : f ∘ₗ g = k ∘ₗ dW + dW ∘ₗ k + LinearMap.id :=
      congrArg ModuleCat.Hom.hom (e.homotopyInvHomId.comm ())
    exact ⟨f, g, h, k, congrArg ModuleCat.Hom.hom (e.hom.comm () ()),
      congrArg ModuleCat.Hom.hom (e.inv.comm () ()), e₁.trans (by abel), e₂.trans (by abel)⟩

section Complex

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- The box tensor product is a chain complex when either factor is bounded. -/
theorem differential_squares_zero (M : AInfinityModule D) (N : TypeDStructure D)
    (hb : M.IsBounded ∨ N.IsBounded) : boxDifferential M N ∘ₗ boxDifferential M N = 0 :=
  boxDifferential_comp_self hb

/-- Over a bounded type D structure a morphism of modules induces a chain map. -/
theorem morphism_left_chainMap {M M' : AInfinityModule D} {N : TypeDStructure D}
    (hN : N.IsBounded) {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : AInfinityModule.IsMorphism M M' f) :
    boxDifferential M' N ∘ₗ Finsupp.linearCombination (ZMod 2) (boxMapLeft N M M' f) =
      Finsupp.linearCombination (ZMod 2) (boxMapLeft N M M' f) ∘ₗ boxDifferential M N := by
  rw [boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1,
    boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1, ← linearCombination_rowMul,
    ← linearCombination_rowMul, boxMapLeft_isMorphism hN hf]

/-- These maps respect composites and identities. -/
theorem morphism_left_functor {M M' M'' : AInfinityModule D} {N : TypeDStructure D}
    (hN : N.IsBounded) {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    {g : List A → M'.Gen → M''.Gen →₀ ZMod 2} (hf : AInfinityModule.IsMorphism M M' f)
    (hg : AInfinityModule.IsMorphism M' M'' g) :
    boxMapLeft N M M'' (AInfinityModule.composite f g) =
        rowMul (boxMapLeft N M M' f) (boxMapLeft N M' M'' g) ∧
      boxMapLeft N M M M.identity = rowOne :=
  ⟨(boxMapLeft_composite hN hf.balanced hg.balanced).2, (boxMapLeft_identity M N).2⟩

/-- Over a bounded type D structure homotopic morphisms of modules induce homotopic maps. -/
theorem morphism_left_homotopic {M M' : AInfinityModule D} {N : TypeDStructure D}
    (hN : N.IsBounded) {f g : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hg : AInfinityModule.IsMorphism M M' g) (h : AInfinityModule.IsHomotopic M M' f g) :
    ∃ K, Finsupp.linearCombination (ZMod 2) (boxMapLeft N M M' f) =
      Finsupp.linearCombination (ZMod 2) (boxMapLeft N M M' g) +
        (boxDifferential M' N ∘ₗ K + K ∘ₗ boxDifferential M N) := by
  obtain ⟨k, hk, -, heq⟩ := h
  obtain ⟨hfin, hbd⟩ := boxMapLeft_boundary hN hk
  have e : boxMapLeft N M M' f =
      boxMapLeft N M M' g + boxMapLeft N M M' (AInfinityModule.boundary M M' k) := by
    rw [show f = fun l => g l + AInfinityModule.boundary M M' k l from
      funext fun l => (sub_eq_iff_eq_add.1 (heq l)).trans (add_comm ..)]
    simp only [boxMapLeft, pathTotal_add (isPathFinite_of_isBounded hN hg.balanced.add).1 hfin]
    ext a b
    rfl
  refine ⟨Finsupp.linearCombination (ZMod 2) (boxMapLeft N M M' k), ?_⟩
  rw [boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1,
    boxDifferential_eq_linearCombination (isPathFinite_op (.inr hN)).1, ← linearCombination_rowMul,
    ← linearCombination_rowMul, ← linearCombination_add_family, ← linearCombination_add_family,
    e, hbd]

/-- Out of a bounded module a morphism of type D structures induces a chain map. -/
theorem morphism_right_chainMap {M : AInfinityModule D} (hM : M.IsBounded)
    {N N' : TypeDStructure D} {f : Matrix N.Gen N'.Gen A}
    (hf : TypeDStructure.IsMorphism N N' f) :
    boxDifferential M N' ∘ₗ Finsupp.linearCombination (ZMod 2) (boxMapRight M hf) =
      Finsupp.linearCombination (ZMod 2) (boxMapRight M hf) ∘ₗ boxDifferential M N := by
  rw [boxDifferential_eq_linearCombination (isPathFinite_op (.inl hM)).1,
    boxDifferential_eq_linearCombination (isPathFinite_op (.inl hM)).1, ← linearCombination_rowMul,
    ← linearCombination_rowMul, boxMapRight_isMorphism hM hf]

/-- The product depends on each factor up to homotopy equivalence only. -/
theorem product_invariant {M M' : AInfinityModule D} {N N' : TypeDStructure D}
    (hN : N.IsBounded) (hM : M'.IsBounded) (h : M.IsHomotopyEquivalent M')
    (h' : N.IsHomotopyEquivalent N') :
    IsChainHomotopyEquivalent (boxDifferential M N) (boxDifferential M' N') :=
  (isChainHomotopyEquivalent_boxDifferential_left hN h).trans
    (isChainHomotopyEquivalent_boxDifferential_right hM h')

end Complex

end BorderedFloer.BoxTensorTest
