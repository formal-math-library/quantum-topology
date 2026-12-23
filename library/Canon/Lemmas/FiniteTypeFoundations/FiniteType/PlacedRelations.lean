/-
Relations among brackets of small cobordisms, placed in a larger one.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairLinking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YEquivalenceStep

/-!
# Placed relations

Modulo the next step of the filtration a composite with juxtaposed differences depends only on
the linking matrix.  So a relation among such composites of cobordisms onto a few leaves gives,
placed between other pairs in a larger cobordism, the relation among all composites which have
the linking matrices so obtained.

## Main definitions

* `FiniteTypeFoundations.blockDiag`: a block matrix on concatenated indices.
* `FiniteTypeFoundations.placedMatrix`, `placedForm`: the matrices of a placed cobordism.

## Main results

* `FiniteTypeFoundations.LinkingCalculus.compL_sub_mem`: only the linking matrix counts.
* `FiniteTypeFoundations.LinkingCalculus.mem_pairFiltration_of_toYClass`.
* `FiniteTypeFoundations.LinkingCalculus.placed_mem`: the placed relation.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

/-- The block matrix with two blocks on the diagonal, on concatenated indices. -/
def blockDiag {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (A' : Matrix (Fin m') (Fin n') ℤ) :
    Matrix (Fin (m + m')) (Fin (n + n')) ℤ :=
  (fromBlocks A 0 0 A').submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The arcs-to-arcs matrix of a small cobordism placed between vertical strands. -/
abbrev placedMatrix {n m : ℕ} (N P : ℕ) (A : Matrix (Fin n) (Fin m) ℤ) :
    Matrix (Fin (N + n + P)) (Fin (N + m + P)) ℤ :=
  blockDiag (blockDiag (1 : Matrix (Fin N) (Fin N) ℤ) A) (1 : Matrix (Fin P) (Fin P) ℤ)

/-- The bottom matrix of a small cobordism placed between vertical strands. -/
abbrev placedForm {m : ℕ} (N P : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (N + m + P)) (Fin (N + m + P)) ℤ :=
  blockDiag (blockDiag (0 : Matrix (Fin N) (Fin N) ℤ) B) (0 : Matrix (Fin P) (Fin P) ℤ)

variable {g h f k : ℕ} {E Y : LagrangianClass 3 0}

/-- A factor from the top meets a composite on renamed leaves. -/
theorem compL_castL {h' : ℕ} (e : h = h') (x : ClassSpan g h') (y : ClassSpan h f) :
    compL x (castL e rfl y) = compL (castL rfl e.symm x) y := by
  subst e
  simp

/-- Renaming the genera of a combination keeps its step of the filtration. -/
theorem castL_mem_pairFiltration {g' : ℕ} (e : g = g') {x : ClassSpan g f}
    (hx : x ∈ pairFiltration E Y g f k) : castL e rfl x ∈ pairFiltration E Y g' f k := by
  subst e
  simpa using hx

variable (hL : LinkingCalculus)
  (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)

include hL in
/-- Linking matrices juxtapose blockwise. -/
theorem LinkingCalculus.tensorBlocks {g' f' : ℕ} {c : LagrangianClass g f}
    {d : LagrangianClass g' f'} {A : Matrix (Fin g) (Fin f) ℤ} {B : Matrix (Fin f) (Fin f) ℤ}
    {A' : Matrix (Fin g') (Fin f') ℤ} {B' : Matrix (Fin f') (Fin f') ℤ}
    (hc : c.HasLinking (fromBlocks 0 A Aᵀ B)) (hd : d.HasLinking (fromBlocks 0 A' A'ᵀ B')) :
    (LagrangianClass.tensor c d).HasLinking
      (fromBlocks 0 (blockDiag A A') (blockDiag A A')ᵀ (blockDiag B B')) := by
  refine (congrArg (LagrangianClass.HasLinking _) ?_).mp (hL.tensor hc hd)
  ext i j
  obtain ⟨i, rfl⟩ := (juxIndex g f g' f').surjective i
  obtain ⟨j, rfl⟩ := (juxIndex g f g' f').surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [juxIndex, blockDiag]

include hL in
/-- A small cobordism between vertical strands. -/
theorem LinkingCalculus.placed {n m : ℕ} (N P : ℕ) {μ : LagrangianClass n m}
    {A : Matrix (Fin n) (Fin m) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hμ : μ.HasLinking (fromBlocks 0 A Aᵀ B)) :
    (((idClass N).tensor μ).tensor (idClass P)).HasLinking
      (fromBlocks 0 (placedMatrix N P A) (placedMatrix N P A)ᵀ (placedForm N P B)) := by
  have hid : ∀ M, (idClass M).HasLinking (fromBlocks 0 (1 : Matrix (Fin M) (Fin M) ℤ) 1ᵀ 0) :=
    fun M => by rw [Matrix.transpose_one]; exact hL.identity M
  exact hL.tensorBlocks (hL.tensorBlocks (hid N) hμ) (hid P)

include hL hunit

/-- **Modulo the next step only the linking matrix of the upper factor counts.** -/
theorem LinkingCalculus.compL_sub_mem (hfac : FiltrationFactors E Y)
    {R R' : LagrangianClass g (f + 3 * k)}
    {L : Matrix (ArcIndex g (f + 3 * k)) (ArcIndex g (f + 3 * k)) ℤ}
    (hR : R.HasLinking L) (hR' : R'.HasLinking L) :
    compL (classVec R) (pairPower E Y f k) - compL (classVec R') (pairPower E Y f k) ∈
      pairFiltration E Y g f (k + 1) := by
  have h := hfac (single_sub_single_mem_yFiltration_one (M₀ := R)
    ⟨R, Relation.EqvGen.refl _⟩ ⟨R', (hL.classify hR).mpr hR'⟩ (hL.reach hR hR'))
  rw [map_sub] at h
  simp only [ofYClass, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
  obtain ⟨u, hu⟩ := h
  have hpp : compL (pairPower E Y (f + 3 * k) 1) (pairPower E Y f k) =
      pairPower E Y f (k + 1) := by
    have h := tensorL_compL (classVec (idClass (f + 3 * k))) (pairVec E Y)
      (pairPower E Y f k) (classVec (idClass 0))
    rw [idClass_compL, compL_idClass, tensorL_idClass_zero hunit] at h
    exact h
  rw [← LinearMap.sub_apply, ← map_sub, ← hu, LinearMap.flip_apply, compL_assoc, hpp]
  exact compL_pairPower_mem (k := k + 1) E Y u

omit hunit in
/-- Combinations of brackets in the Y-filtration are in the filtration by differences, all
classes with no bottom genus being Y-equivalent. -/
theorem LinkingCalculus.mem_pairFiltration_of_toYClass (hfac : FiltrationFactors E Y) {n : ℕ}
    {M₀ : LagrangianClass n 0} {x : ClassSpan n 0}
    (hx : toYClass M₀ x ∈ yFiltration M₀ k) : x ∈ pairFiltration E Y n 0 k := by
  have hall : ∀ c : LagrangianClass n 0, c ∈ yGraphClass M₀ := fun c => by
    obtain ⟨A, B, -, hM⟩ := hL.shape M₀
    obtain ⟨A', B', -, hc⟩ := hL.shape c
    obtain rfl : A = A' := Matrix.ext fun _ j => j.elim0
    obtain rfl : B = B' := Matrix.ext fun _ j => j.elim0
    exact (hL.classify hM).mpr hc
  have e : ofYClass M₀ (toYClass M₀ x) = x :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective x fun c _ => ⟨⟨c, hall c⟩, rfl⟩
  exact e ▸ hfac hx

/-- **The placed relation**: a relation among composites onto `j` pairs, placed between `a` and
`b` further pairs in a cobordism, holds among all composites with the resulting matrices. -/
theorem LinkingCalculus.placed_mem (hfac : FiltrationFactors E Y) {n j a b : ℕ} {ι : Type}
    [Fintype ι] (r : ι → ℚ) (μ : ι → LagrangianClass n (0 + 3 * j))
    (Aμ : ι → Matrix (Fin n) (Fin (0 + 3 * j)) ℤ)
    (Bμ : ι → Matrix (Fin (0 + 3 * j)) (Fin (0 + 3 * j)) ℤ)
    (hμ : ∀ i, (μ i).HasLinking (fromBlocks 0 (Aμ i) (Aμ i)ᵀ (Bμ i)))
    (hrel : ∑ i, r i • compL (classVec (μ i)) (pairPower E Y 0 j) ∈
      pairFiltration E Y n 0 (j + 1))
    {A : Matrix (Fin g) (Fin (f + 3 * a + n + (0 + 3 * b))) ℤ}
    {B : Matrix (Fin (f + 3 * a + n + (0 + 3 * b))) (Fin (f + 3 * a + n + (0 + 3 * b))) ℤ}
    (hB : B.IsSymm) (hk : f + 3 * a + (0 + 3 * j) + (0 + 3 * b) = f + 3 * k) (hj : a + j + b = k)
    (T : ι → LagrangianClass g (f + 3 * k))
    (hT : ∀ i, (T i).HasLinking
      (fromBlocks 0 ((A * placedMatrix (f + 3 * a) (0 + 3 * b) (Aμ i)).submatrix id
          (Fin.cast hk.symm))
        ((A * placedMatrix (f + 3 * a) (0 + 3 * b) (Aμ i)).submatrix id (Fin.cast hk.symm))ᵀ
        ((placedForm (f + 3 * a) (0 + 3 * b) (Bμ i) +
            Matrix.transpose (placedMatrix (f + 3 * a) (0 + 3 * b) (Aμ i)) * B *
              placedMatrix (f + 3 * a) (0 + 3 * b) (Aμ i)).submatrix
          (Fin.cast hk.symm) (Fin.cast hk.symm)))) :
    ∑ i, r i • compL (classVec (T i)) (pairPower E Y f k) ∈
      pairFiltration E Y g f (k + 1) := by
  obtain ⟨R, hR⟩ := hL.realise A B hB
  subst hj
  have hplace : ∀ (l : ℕ) (u : ClassSpan n (0 + 3 * l)),
      tensorL (tensorL (pairPower E Y f a) (compL u (pairPower E Y 0 l))) (pairPower E Y 0 b) =
        compL (castL rfl (by omega)
          (tensorL (tensorL (classVec (idClass (f + 3 * a))) u) (classVec (idClass (0 + 3 * b)))))
          (pairPower E Y f (a + l + b)) := by
    intro l u
    have h1 := tensorL_compL (classVec (idClass (f + 3 * a))) u (pairPower E Y f a)
      (pairPower E Y 0 l)
    rw [idClass_compL] at h1
    have h := tensorL_compL (tensorL (classVec (idClass (f + 3 * a))) u)
      (classVec (idClass (0 + 3 * b))) (tensorL (pairPower E Y f a) (pairPower E Y 0 l))
      (pairPower E Y 0 b)
    rw [idClass_compL, h1] at h
    rw [pairPower_add E Y hunit f (a + l) b, compL_castL, castL_castL,
      pairPower_add E Y hunit f a l]
    have h2 := castL_tensorL (g := f + 3 * a + (0 + 3 * l)) (f := f + 0)
      (g₁ := f + 3 * (a + l)) (f₁ := f) (by omega) rfl (rfl : 0 + 3 * b = 0 + 3 * b)
      (rfl : (0 : ℕ) = 0) (tensorL (pairPower E Y f a) (pairPower E Y 0 l)) (pairPower E Y 0 b)
    rw [castL_rfl] at h2
    rw [h2, compL_castL, castL_castL]
    exact h.symm.trans (by rw [castL_rfl])
  -- the relation in the larger cobordism
  have hmem : compL (classVec R) (tensorL (tensorL (pairPower E Y f a)
      (∑ i, r i • compL (classVec (μ i)) (pairPower E Y 0 j))) (pairPower E Y 0 b)) ∈
      pairFiltration E Y g f (a + j + b + 1) := by
    obtain ⟨u, hu⟩ := hrel
    rw [← hu, LinearMap.flip_apply, hplace]
    refine compL_mem_pairFiltration E Y _ ?_
    have hm := compL_pairPower_mem E Y (f := f) (k := a + (j + 1) + b)
      (castL rfl (by omega) (tensorL (tensorL (classVec (idClass (f + 3 * a))) u)
        (classVec (idClass (0 + 3 * b)))))
    rwa [show a + j + b + 1 = a + (j + 1) + b by omega]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hplace, ← compL_assoc,
    tensorL_single, castL_single, compL_single] at hmem
  -- each term against a composite with the same matrix
  have hterm : ∀ i, compL (classVec (T i)) (pairPower E Y f (a + j + b)) -
      compL (classVec (LagrangianClass.comp R (cast (congrArg₂ LagrangianClass rfl (by omega))
        (((idClass (f + 3 * a)).tensor (μ i)).tensor (idClass (0 + 3 * b))))))
        (pairPower E Y f (a + j + b)) ∈ pairFiltration E Y g f (a + j + b + 1) := by
    intro i
    refine hL.compL_sub_mem hunit hfac (hT i) ?_
    have hcast : ∀ {p q q' : ℕ} (e : q = q') (c : LagrangianClass p q)
        {A : Matrix (Fin p) (Fin q) ℤ} {B : Matrix (Fin q) (Fin q) ℤ},
        c.HasLinking (fromBlocks 0 A Aᵀ B) →
        (cast (congrArg₂ LagrangianClass rfl e) c).HasLinking
          (fromBlocks 0 (A.submatrix id (Fin.cast e.symm)) (A.submatrix id (Fin.cast e.symm))ᵀ
            (B.submatrix (Fin.cast e.symm) (Fin.cast e.symm))) := by
      rintro p q _ rfl c A B hc
      simpa using hc
    refine (congrArg (LagrangianClass.HasLinking _) ?_).mp
      (hL.comp hR (hcast hk _ (hL.placed _ _ (hμ i))))
    rfl
  have := Submodule.sum_smul_mem (pairFiltration E Y g f (a + j + b + 1)) r
    fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [smul_sub, Finset.sum_sub_distrib] at this
  simpa using add_mem this hmem

end FiniteTypeFoundations

end
