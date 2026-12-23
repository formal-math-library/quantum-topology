import Canon.AlgebraicTopology.SpectralSequence.FilteredSpectrum
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Tactic.Ring

noncomputable section

open CategoryTheory Opposite

namespace HT.Witnesses.AlgebraicTopology.SpectralSequence.FilteredSpectrum

/-- Multiplication by `c : ℤ` from a subgroup `A` of `ℤ` to a subgroup `B` it lands in. -/
def mulHom (c : ℤ) (A B : AddSubgroup ℤ) (h : ∀ x ∈ A, c * x ∈ B) :
    AddCommGrpCat.of A ⟶ AddCommGrpCat.of B :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨c * x, h x x.2⟩
      map_zero' := Subtype.ext (mul_zero c)
      map_add' := fun x y => Subtype.ext (mul_add c x y) }

theorem mulHom_apply (c : ℤ) (A B : AddSubgroup ℤ) (h : ∀ x ∈ A, c * x ∈ B) (x : A) :
    ((mulHom c A B h).hom x : ℤ) = c * x := rfl

/-- Degree `i` of the stage `X(n) = σ^{≥ n} K`: all of `ℤ` when `n ≤ i` and `i ∈ {0, 1}`,
else `0`. -/
def stage (n i : ℤ) : AddSubgroup ℤ := if n ≤ i ∧ 0 ≤ i ∧ i ≤ 1 then ⊤ else ⊥

/-- The coefficient of the differential `K^i → K^j`: `2` from degree `0` to `1`, else `0`. -/
def dCoeff (i j : ℤ) : ℤ := if i = 0 ∧ j = 1 then 2 else 0

theorem mem_stage {n i x : ℤ} : x ∈ stage n i ↔ (n ≤ i ∧ 0 ≤ i ∧ i ≤ 1) ∨ x = 0 := by
  unfold stage
  split_ifs with h <;> simp [h]

theorem dCoeff_mem (n i j : ℤ) : ∀ x ∈ stage n i, dCoeff i j * x ∈ stage n j := by
  intro x hx
  rw [mem_stage] at hx ⊢
  unfold dCoeff
  split_ifs with h
  · rcases hx with hx | rfl
    · omega
    · right; rw [mul_zero]
  · right; rw [zero_mul]

/-- The stage `X(n) = σ^{≥ n} K` of the brutal filtration of `K = (ℤ --2--> ℤ)`. -/
def brutal (n : ℤ) : CochainComplex AddCommGrpCat.{0} ℤ where
  X i := AddCommGrpCat.of (stage n i)
  d i j := mulHom (dCoeff i j) (stage n i) (stage n j) (dCoeff_mem n i j)
  shape i j hij := AddCommGrpCat.ext fun (x : stage n i) => Subtype.ext (by
    have : dCoeff i j = 0 := by
      unfold dCoeff
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
    change dCoeff i j * (x : ℤ) = 0
    rw [this, zero_mul])
  d_comp_d' i j k _ _ := AddCommGrpCat.ext fun (x : stage n i) => Subtype.ext (by
    have : dCoeff j k * dCoeff i j = 0 := by
      unfold dCoeff
      split_ifs with h1 h2 <;> omega
    change dCoeff j k * (dCoeff i j * (x : ℤ)) = 0
    rw [← mul_assoc, this, zero_mul])

theorem stage_le {n m : ℤ} (h : m ≤ n) (i : ℤ) : ∀ x ∈ stage n i, 1 * x ∈ stage m i := by
  intro x hx
  rw [one_mul, mem_stage] at *
  rcases hx with hx | rfl
  · left; omega
  · right; rfl

/-- The inclusion `X(n) ⊆ X(m)`, `m ≤ n`, of sub-complexes of `K`. -/
def brutalMap {n m : ℤ} (h : m ≤ n) : brutal n ⟶ brutal m where
  f i := mulHom 1 (stage n i) (stage m i) (stage_le h i)
  comm' i j _ := AddCommGrpCat.ext fun (x : stage n i) => Subtype.ext (by
    change dCoeff i j * (1 * (x : ℤ)) = 1 * (dCoeff i j * x)
    ring)

/-- The brutal filtration `n ↦ σ^{≥ n} K` of `K = (ℤ --2--> ℤ)` as a tower `ℤᵒᵖ ⥤ C`. -/
def brutalTower : ℤᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℤ where
  obj n := brutal (unop n)
  map f := brutalMap (leOfHom f.unop)
  map_id a := HomologicalComplex.hom_ext _ _ fun i =>
    AddCommGrpCat.ext fun (x : stage (unop a) i) => Subtype.ext (one_mul (x : ℤ))
  map_comp {a _ _} _ _ := HomologicalComplex.hom_ext _ _ fun i =>
    AddCommGrpCat.ext fun (x : stage (unop a) i) => Subtype.ext (by
      change 1 * (x : ℤ) = 1 * (1 * x)
      ring)

/-- The filtered spectrum `X(n) = σ^{≥ n}(ℤ --2--> ℤ)`: the cellular filtration of the mod-`2`
Moore object in `D(ℤ)`, with `X(n) = 0` for `n ≥ 2`, `X(1) = ℤ[-1]` and `X(n) = K` for `n ≤ 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1. -/
def mooreBrutal : _root_.FilteredSpectrum (CochainComplex AddCommGrpCat.{0} ℤ) where
  tower := brutalTower

theorem stage_mul_mem (c n i : ℤ) : ∀ x ∈ stage n i, c * x ∈ stage n i := fun x hx => by
  rw [mem_stage] at *
  rcases hx with hx | rfl
  · left; exact hx
  · right; rw [mul_zero]

/-- Multiplication by `c` on the stage `X(n)`. -/
def brutalMul (c n : ℤ) : brutal n ⟶ brutal n where
  f i := mulHom c (stage n i) (stage n i) (stage_mul_mem c n i)
  comm' i j _ := AddCommGrpCat.ext fun (x : stage n i) => Subtype.ext (by
    change dCoeff i j * (c * (x : ℤ)) = c * (dCoeff i j * x)
    ring)

/-- Multiplication by `2` on every stage, natural in `n`. -/
def brutalTimesTwo : brutalTower ⟶ brutalTower where
  app n := brutalMul 2 (unop n)
  naturality a _ _ := HomologicalComplex.hom_ext _ _ fun i =>
    AddCommGrpCat.ext fun (x : stage (unop a) i) => Subtype.ext (by
      change 2 * (1 * (x : ℤ)) = 1 * (2 * x)
      ring)

/-- Multiplication by `2` as an endomorphism of the filtered spectrum `mooreBrutal`: the maps
`2 : X(n) → X(n)` commute with the inclusions `X(n) ⊆ X(m)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1;
Construction 2.3.3. -/
def mooreBrutalTimesTwo : _root_.FilteredSpectrum.Hom mooreBrutal mooreBrutal where
  hom := brutalTimesTwo

/-- Non-degeneracy of `mooreBrutal`: `X(1)` is nonzero in degree `1` and zero in degree `0`,
`X(0)` is nonzero in degree `0`, and `X(2)` is zero in degree `1`. -/
theorem mooreBrutal_stages :
    ((1 : ℤ) ∈ stage 1 1 ∧ stage 1 0 = ⊥) ∧ (1 : ℤ) ∈ stage 0 0 ∧ stage 2 1 = ⊥ := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [stage]

/-- `mooreBrutalTimesTwo` is not the identity: on `X(0)` in degree `0` it sends `1 ↦ 2`. -/
theorem mooreBrutalTimesTwo_ne_id : mooreBrutalTimesTwo ≠ ⟨𝟙 mooreBrutal.tower⟩ := by
  intro h
  let one : ((mooreBrutal.tower.obj (op 0)).X 0 : Type) :=
    (⟨1, mem_stage.2 (Or.inl (by omega))⟩ : stage 0 0)
  have := congrArg (fun f : _root_.FilteredSpectrum.Hom mooreBrutal mooreBrutal =>
    (show stage 0 0 from ((f.hom.app (op 0)).f 0).hom one).1) h
  change (2 : ℤ) * 1 = 1 at this
  omega

end HT.Witnesses.AlgebraicTopology.SpectralSequence.FilteredSpectrum

