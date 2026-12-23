/-
Linking matrices of composites with juxtaposed pairs, and brackets as composites.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery

/-!
# Linking matrices of composites with juxtaposed pairs

Let Lagrangian classes have linking matrices which compose and juxtapose by the usual formulas,
and let surgeries along Y-graphs join classes with equal matrices. Then all composites of a
cobordism with juxtaposed pairs lie in one Y-equivalence class, the leaves being forgotten, and
brackets pass between combinations of classes and the span of that class.

## Main definitions

* `FiniteTypeFoundations.LinkingCalculus`: the hypotheses on linking matrices.
* `FiniteTypeFoundations.toYClass`, `ofYClass`: between combinations and the span of a class.
* `FiniteTypeFoundations.FiltrationFactors`: the Y-filtrations lie in that of the pair.

## Main results

* `FiniteTypeFoundations.LinkingCalculus.mem_iff`: membership by the forgotten blocks.
* `FiniteTypeFoundations.LinkingCalculus.toYClass_compL_pairPower`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

/-- The index of two juxtaposed families of arcs. -/
abbrev juxIndex (g f g' f' : ℕ) : ArcIndex g f ⊕ ArcIndex g' f' ≃ ArcIndex (g + g') (f + f') :=
  (Equiv.sumSumSumComm (Fin g) (Fin f) (Fin g') (Fin f')).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The linking matrices of Lagrangian classes: they exist with vanishing top block, every such
matrix occurs, they compose and juxtapose, and surgeries along Y-graphs join classes with one
matrix. -/
structure LinkingCalculus : Prop where
  shape : ∀ {g f : ℕ} (c : LagrangianClass g f),
    ∃ (A : Matrix (Fin g) (Fin f) ℤ) (B : Matrix (Fin f) (Fin f) ℤ),
      B.IsSymm ∧ c.HasLinking (fromBlocks 0 A Aᵀ B)
  realise : ∀ {g f : ℕ} (A : Matrix (Fin g) (Fin f) ℤ) (B : Matrix (Fin f) (Fin f) ℤ),
    B.IsSymm → ∃ c : LagrangianClass g f, c.HasLinking (fromBlocks 0 A Aᵀ B)
  comp : ∀ {g h f : ℕ} {c : LagrangianClass g h} {d : LagrangianClass h f}
    {A : Matrix (Fin g) (Fin h) ℤ} {B : Matrix (Fin h) (Fin h) ℤ}
    {A' : Matrix (Fin h) (Fin f) ℤ} {B' : Matrix (Fin f) (Fin f) ℤ},
    c.HasLinking (fromBlocks 0 A Aᵀ B) → d.HasLinking (fromBlocks 0 A' A'ᵀ B') →
    (LagrangianClass.comp c d).HasLinking
      (fromBlocks 0 (A * A') (A * A')ᵀ (B' + A'ᵀ * B * A'))
  tensor : ∀ {g f g' f' : ℕ} {c : LagrangianClass g f} {d : LagrangianClass g' f'}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} {L' : Matrix (ArcIndex g' f') (ArcIndex g' f') ℤ},
    c.HasLinking L → d.HasLinking L' → (LagrangianClass.tensor c d).HasLinking
      ((fromBlocks L 0 0 L').reindex (juxIndex g f g' f') (juxIndex g f g' f'))
  identity : ∀ g : ℕ, (idClass g).HasLinking (fromBlocks 0 1 1 0)
  reach : ∀ {g f : ℕ} {a b : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ},
    a.HasLinking L → b.HasLinking L →
      Relation.ReflTransGen (fun a b : CobordismClass g f => ∃ M N : Cobordism g f,
        Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) a.1 b.1

/-- Linking matrices classify up to Y-equivalence. -/
theorem LinkingCalculus.classify (hL : LinkingCalculus) {g f : ℕ} {a b : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (ha : a.HasLinking L) :
    b ∈ yGraphClass a ↔ b.HasLinking L :=
  ⟨hasLinking_of_mem_yGraphClass ha, fun hb =>
    eqvGen_of_reflTransGen (hL.reach ha hb)⟩

/-- The matrix which forgets the last `m` indices. -/
def headMatrix (n m : ℕ) : Matrix (Fin (n + m)) (Fin n) ℤ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Forgetting on the right keeps the first columns. -/
theorem mul_headMatrix {ι : Type*} (n m : ℕ) (A : Matrix ι (Fin (n + m)) ℤ) :
    A * headMatrix n m = A.submatrix id (Fin.castAdd m) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd m j)]
  · simp [headMatrix]
  · intro b _ hb
    have hne : (b : ℕ) ≠ (j : ℕ) := fun h => hb (Fin.ext h)
    simp [headMatrix, hne]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Forgetting on both sides keeps the first block. -/
theorem headMatrix_transpose_mul_mul (n m : ℕ) (B : Matrix (Fin (n + m)) (Fin (n + m)) ℤ) :
    (headMatrix n m)ᵀ * B * headMatrix n m =
      B.submatrix (Fin.castAdd m) (Fin.castAdd m) := by
  rw [Matrix.mul_assoc, mul_headMatrix, ← Matrix.transpose_transpose (_ * _),
    Matrix.transpose_mul, Matrix.transpose_transpose, mul_headMatrix]
  rfl

variable {g f k : ℕ} (hL : LinkingCalculus) {E Y : LagrangianClass 3 0}

include hL

/-- Juxtaposed pairs forget the leaves. -/
theorem LinkingCalculus.idTensorPair (f : ℕ) : ∀ k (p : Finset (Fin k)),
    (idTensorPair E Y f k p).HasLinking
      (fromBlocks 0 (headMatrix f (3 * k)) (headMatrix f (3 * k))ᵀ 0) := by
  intro k
  induction k with
  | zero =>
    intro p
    have e : headMatrix f (3 * 0) = (1 : Matrix (Fin f) (Fin f) ℤ) := by
      ext i j
      simp only [headMatrix, Matrix.of_apply, Matrix.one_apply]
      exact if_congr Fin.ext_iff.symm rfl rfl
    rw [e, Matrix.transpose_one]
    exact hL.identity f
  | succ k ih =>
    intro p
    obtain ⟨A, B, -, hX⟩ := hL.shape (if Fin.last k ∈ p then Y else E)
    have h := hL.tensor (ih (Finset.univ.filter fun i => i.castSucc ∈ p)) hX
    refine (congrArg (LagrangianClass.HasLinking _) ?_).mp h
    ext i j
    obtain ⟨i, rfl⟩ := (juxIndex (f + 3 * k) f 3 0).surjective i
    obtain ⟨j, rfl⟩ := (juxIndex (f + 3 * k) f 3 0).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have hv : ∀ a : Fin f, (finSumFinEquiv (Sum.inl a : Fin f ⊕ Fin 0) : ℕ) = a := fun a => rfl
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      first
        | exact i.elim0
        | exact j.elim0
        | (simp [juxIndex, headMatrix, hv]; done)
        | (simp [juxIndex, headMatrix, hv]; omega)

/-- All composites with juxtaposed pairs have the blocks left by forgetting the leaves. -/
theorem LinkingCalculus.comp_idTensorPair {R : LagrangianClass g (f + 3 * k)}
    {A : Matrix (Fin g) (Fin (f + 3 * k)) ℤ} {B : Matrix (Fin (f + 3 * k)) (Fin (f + 3 * k)) ℤ}
    (hR : R.HasLinking (fromBlocks 0 A Aᵀ B)) (p : Finset (Fin k)) :
    (LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p)).HasLinking
      (fromBlocks 0 (A.submatrix id (Fin.castAdd (3 * k)))
        (A.submatrix id (Fin.castAdd (3 * k)))ᵀ
        (B.submatrix (Fin.castAdd (3 * k)) (Fin.castAdd (3 * k)))) := by
  have h := hL.comp hR (hL.idTensorPair (E := E) (Y := Y) f k p)
  rwa [mul_headMatrix, zero_add, headMatrix_transpose_mul_mul] at h

/-- The composites with juxtaposed pairs lie in one class or none in it. -/
theorem LinkingCalculus.mem_iff {M₀ : LagrangianClass g f} (R : LagrangianClass g (f + 3 * k))
    (p q : Finset (Fin k)) :
    LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p) ∈ yGraphClass M₀ ↔
      LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k q) ∈ yGraphClass M₀ := by
  obtain ⟨A₀, B₀, -, h₀⟩ := hL.shape M₀
  obtain ⟨A, B, -, hR⟩ := hL.shape R
  have hp := hL.comp_idTensorPair (E := E) (Y := Y) hR p
  have hq := hL.comp_idTensorPair (E := E) (Y := Y) hR q
  rw [hL.classify h₀, hL.classify h₀]
  exact ⟨fun h => (hp.unique h) ▸ hq, fun h => (hq.unique h) ▸ hp⟩

omit hL

/-- A combination of classes read in the span of a Y-equivalence class. -/
def toYClass (M₀ : LagrangianClass g f) : ClassSpan g f →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

/-- An element of the span of a Y-equivalence class as a combination of classes. -/
def ofYClass (M₀ : LagrangianClass g f) : (yGraphClass M₀ →₀ ℚ) →ₗ[ℚ] ClassSpan g f :=
  Finsupp.lmapDomain ℚ ℚ Subtype.val

theorem toYClass_ofYClass {M₀ : LagrangianClass g f} (x : yGraphClass M₀ →₀ ℚ) :
    toYClass M₀ (ofYClass M₀ x) = x :=
  Finsupp.comapDomain_mapDomain _ Subtype.val_injective x

/-- The steps of the Y-filtrations of all classes lie in the filtrations by differences of the
pair. -/
def FiltrationFactors (E Y : LagrangianClass 3 0) : Prop :=
  ∀ {g f k : ℕ} {M₀ : LagrangianClass g f} {x : yGraphClass M₀ →₀ ℚ},
    x ∈ yFiltration M₀ k → ofYClass M₀ x ∈ pairFiltration E Y g f k

/-- The bracket of composites in the class, as a combination, is the composite. -/
theorem ofYClass_pairBracket {M₀ : LagrangianClass g f}
    {R : LagrangianClass g (f + 3 * k)}
    (h : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀) :
    ofYClass M₀ (pairBracket E Y M₀ R) = compL (classVec R) (pairPower E Y f k) := by
  rw [pairBracket_eq E Y M₀ R (fun p => ⟨_, h p⟩) fun p => rfl, pairPower_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, compL_single]
  simp [ofYClass]

/-- Surgeries that factor through the pair carry the Y-filtration to the filtration by its
differences. -/
theorem SurgeriesFactor.filtrationFactors (hfac : SurgeriesFactor E Y) : FiltrationFactors E Y := by
  intro g f k M₀ x hx
  rcases k with _ | n
  · exact ⟨ofYClass M₀ x, compL_idClass _⟩
  refine Submodule.mem_comap.mp (Submodule.span_le.mpr (fun y hy => ?_) hx)
  obtain ⟨R, hR, rfl⟩ := hfac.exists_pairBracket_eq hy
  rw [SetLike.mem_coe, Submodule.mem_comap, ofYClass_pairBracket hR]
  exact compL_pairPower_mem E Y _

include hL

/-- A composite with juxtaposed differences reads as the bracket. -/
theorem LinkingCalculus.toYClass_compL_pairPower {M₀ : LagrangianClass g f}
    (R : LagrangianClass g (f + 3 * k)) :
    toYClass M₀ (compL (classVec R) (pairPower E Y f k)) = pairBracket E Y M₀ R := by
  rw [pairPower_eq_sum, map_sum, map_sum]
  by_cases h : ∀ p, LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p) ∈
      yGraphClass M₀
  · rw [pairBracket_eq E Y M₀ R (fun p => ⟨_, h p⟩) fun p => rfl]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, compL_single]
    refine congrArg _ (Finsupp.ext fun c => ?_)
    rcases eq_or_ne c ⟨_, h p⟩ with rfl | hc
    · simp [toYClass, classVec]
    · have hc' : (c : LagrangianClass g f) ≠
          LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p) :=
        fun e => hc (Subtype.ext e)
      simp [toYClass, classVec, Finsupp.single_eq_of_ne hc, Finsupp.single_eq_of_ne hc']
  · rw [pairBracket, dif_neg h]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_smul, map_smul, compL_single]
    refine smul_eq_zero_of_right _ (Finsupp.ext fun c => ?_)
    have hne : ¬ LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p) =
        (c : LagrangianClass g f) := fun e => h fun q => (hL.mem_iff R q p).mpr (e ▸ c.2)
    simp [toYClass, classVec, Finsupp.single_eq_of_ne (Ne.symm hne)]

/-- Composites with juxtaposed differences read into the Y-filtration, brackets being there. -/
theorem LinkingCalculus.toYClass_mem_yFiltration {M₀ : LagrangianClass g f}
    (hbr : ∀ R : LagrangianClass g (f + 3 * k), pairBracket E Y M₀ R ∈ yFiltration M₀ k)
    {x : ClassSpan g f} (hx : x ∈ pairFiltration E Y g f k) :
    toYClass M₀ x ∈ yFiltration M₀ k := by
  obtain ⟨x, rfl⟩ := hx
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | single a r =>
    rw [← Finsupp.smul_single_one a r, map_smul, map_smul, LinearMap.flip_apply,
      hL.toYClass_compL_pairPower]
    exact Submodule.smul_mem _ r (hbr a)

end FiniteTypeFoundations

end
