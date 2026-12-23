/-
Tests for the mapping cones of the surgery formulas.
-/
import Canon.KnotFloer.MappingCone
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotComplexColumn
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Towers
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Tactic

/-!
# Tests for the mapping cones of the surgery formulas

* The knot complex.  The complexes of the unknot and the trefoil and a staircase of every genus are
  knot complexes, and that of the trefoil comes from a doubly pointed diagram; a differential that
  raises the Alexander grading gives none.  Knot complexes are the same as the free complexes over
  `F₂[U]` whose differential lowers the Maslov grading by one and respects the Alexander filtration,
  and as the `ℤ ⊕ ℤ`-filtered complexes over `F₂[U, U⁻¹]` with a finite homogeneous basis.
* The quotient complexes.  `A⁺ₛ` has the basis elements outside the quadrant `i < 0, j < s`; on
  the trefoil its differential drops the arrows that leave the region; for `s` at least the
  largest Alexander grading it is `B⁺`, so `vₛ` is the identity, and for `s` at most the least
  one it is `C{j ≥ s}`, so `hₛ` is an isomorphism on homology, bijective as soon as the flip is.
* The flip.  The identity is a flip equivalence for the unknots of all homology spheres and the
  exchange of the two outer generators is one for the trefoil; the zero map is none for the unknot.
* The canonical flip.  The column `i = 0` has the homology of the three-sphere for the unknot, the
  trefoil, the staircases and every diagram of a knot in the three-sphere; a complex with one
  generator has it up to a shift of the degree, as over the Poincaré sphere.  Then every flip
  equivalence is canonical, and every equivariant homotopy equivalence that has a degree, so also
  the one that Heegaard moves induce, is a flip equivalence.  It is one map only up to homotopy:
  several maps represent that of the trefoil.  They give homotopic maps `h` and isomorphic cones.
  An acyclic complex and two generators of the unknot's kind have homotopy equivalences and no flip
  equivalence.
* The quotient.  For a region closed upwards the complex is the quotient of the full one; the
  column `i = 0` is a filtered complex over the field with two elements.
* The maps.  On the trefoil `v₀` is multiplication by `U` on homology and `h₀` mirrors it; on
  the unknot `hₛ` is the projection followed by `U ^ s` for every `s`.
* The cone.  Its differential squares to zero, commutes with `U` and has degree `-1` for every
  knot complex, flip equivalence and step other than zero; the grading is the only one with
  these properties, up to a constant on each class of labels modulo the step, and has the source's
  values on the cones of integer surgeries.  The cone is Mathlib's mapping cone of
  `D : ⊕ₙ (n, A⁺_{s n}) → ⊕ₙ (n, B⁺)`.
-/

noncomputable section

namespace KnotFloer.MappingConeTests

open Finsupp KnotFloer FurtherNotions.KnotFloer

abbrev Poly : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {G : Type*}

/-- The complex of the unknot: one generator in gradings zero and no differential. -/
def unknot : KnotComplex Unit where
  differential := 0
  maslov := 0
  alexander := 0
  finite_generator := inferInstance
  differential_sq := by simp
  maslov_differential := by simp
  alexander_differential := by simp

/-- The staircase `1 → U · 0 + 2` of the right-handed trefoil. -/
def δT : (Fin 3 →₀ Poly) →ₗ[Poly] (Fin 3 →₀ Poly) :=
  linearCombination Poly fun x =>
    if x = 1 then single 0 (MvPolynomial.X 0) + single 2 1 else 0

/-- The Alexander gradings of the trefoil. -/
def AT : Fin 3 → ℤ := ![1, 0, -1]

/-- The Maslov gradings of the trefoil. -/
def MT : Fin 3 → ℤ := ![0, -1, -2]

theorem mem_support_δT {x y : Fin 3} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (δT (single x 1) y).support) :
    x = 1 ∧ (y = 0 ∧ m 0 = 1 ∨ y = 2 ∧ m 0 = 0) := by
  classical
  fin_cases x <;> fin_cases y <;> simp [δT, MvPolynomial.X, MvPolynomial.support_monomial] at h ⊢
  all_goals subst h; simp

/-- The complex of the right-handed trefoil. -/
def trefoil : KnotComplex (Fin 3) where
  differential := δT
  maslov := MT
  alexander := AT
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp [δT]
  maslov_differential x y m h := by
    obtain ⟨rfl, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩ := mem_support_δT h <;> simp [MT, hm]
  alexander_differential x y m h := by
    obtain ⟨rfl, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩ := mem_support_δT h <;> simp [AT, hm]

/-- With the Alexander gradings negated the staircase is no knot complex. -/
theorem not_knotComplex_reversed :
    ¬ ∃ C : KnotComplex (Fin 3), C.differential = δT ∧ C.alexander = ![-1, 0, 3] := by
  rintro ⟨C, hd, hA⟩
  have h := C.alexander_differential 1 2 0
  simp [hd, hA, δT] at h

/-- With constant Maslov grading the staircase is no knot complex: its differential must lower
that grading by one, and `U` lowers it by two. -/
theorem not_knotComplex_constant_maslov :
    ¬ ∃ C : KnotComplex (Fin 3), C.differential = δT ∧ C.maslov = 0 := by
  rintro ⟨C, hd, hM⟩
  have h := C.maslov_differential 1 2 0
  simp [hd, hM, δT] at h

/-- The elements of the free module over `F₂[U]` whose terms `U ^ k · y` have `w y - c k` in `S`.
For the Maslov grading `w`, `c = 2` and one number `d` it is the part of degree `d`; for the
Alexander grading `w`, `c = 1` and the numbers up to `t` it is the filtration level `t`. -/
def part (w : G → ℤ) (c : ℤ) (S : Set ℤ) : Set (G →₀ Poly) :=
  {v | ∀ y, ∀ m ∈ (v y).support, w y - c * (m 0 : ℤ) ∈ S}

theorem mapsTo_part {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {w : G → ℤ} {c : ℤ} {S T : Set ℤ}
    (h : ∀ x y, ∀ m ∈ (δ (single x 1) y).support, ∀ k : ℤ, w x - c * k ∈ S →
      w y - c * (m 0 : ℤ) - c * k ∈ T) :
    Set.MapsTo δ (part w c S) (part w c T) := by
  classical
  intro v hv y m hm
  have e : δ v y = v.support.sum fun x => v x * δ (single x 1) y := by
    conv_lhs => rw [← v.sum_single]
    rw [map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_one (v x), ← smul_eq_mul, ← smul_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_one]
  rw [e] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
  obtain ⟨k, hk, l, hl, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hx)
  have := h x y l hl (k 0) (hv x k hk)
  simp only [Finsupp.add_apply, Nat.cast_add, mul_add]
  rwa [add_comm, ← sub_sub]

/-- Multiplication by `U` lowers the Maslov grading by two and the Alexander filtration by one. -/
theorem smul_mem_part {w : G → ℤ} {c : ℤ} {S : Set ℤ} {v : G →₀ Poly} (hv : v ∈ part w c S) :
    (MvPolynomial.X 0 : Poly) • v ∈ part w c ((· - c) '' S) := by
  classical
  intro y m hm
  rw [Finsupp.smul_apply, smul_eq_mul] at hm
  obtain ⟨k, hk, l, hl, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hm)
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hk
  refine ⟨_, hv y l hl, ?_⟩
  simp [hk]
  ring

/-- The knot complexes on `G` are the differentials of square zero on the free module on `G` over
`F₂[U]` that lower the Maslov grading by one and respect the Alexander filtration. -/
theorem exists_knotComplex_iff [Finite G] (δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)) (M A : G → ℤ) :
    (∃ C : KnotComplex G, C.differential = δ ∧ C.maslov = M ∧ C.alexander = A) ↔
      δ ∘ₗ δ = 0 ∧ (∀ d, Set.MapsTo δ (part M 2 {d}) (part M 2 {d - 1})) ∧
        ∀ t, Set.MapsTo δ (part A 1 (Set.Iic t)) (part A 1 (Set.Iic t)) := by
  have h₁ (w : G → ℤ) (c : ℤ) (x : G) {S : Set ℤ} (h : w x ∈ S) : single x 1 ∈ part w c S := by
    classical
    intro y m hm
    rcases eq_or_ne y x with rfl | hy
    · rw [single_eq_same, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
      obtain rfl : 0 = m := by_contra fun h => hm (if_neg h)
      simpa using h
    · simp [single_eq_of_ne hy] at hm
  constructor
  · rintro ⟨C, rfl, rfl, rfl⟩
    refine ⟨C.differential_sq, fun d => mapsTo_part fun x y m hm k hk => ?_,
      fun t => mapsTo_part fun x y m hm k hk => ?_⟩
    · have := C.maslov_differential x y m hm
      simp only [Set.mem_singleton_iff] at hk ⊢
      omega
    · have := C.alexander_differential x y m hm
      simp only [Set.mem_Iic] at hk ⊢
      omega
  · rintro ⟨h, hM, hA⟩
    exact ⟨⟨δ, M, A, inferInstance, h, fun x => hM (M x) (h₁ M 2 x rfl), fun x y m hm => by
      simpa using hA (A x) (h₁ A 1 x Set.self_mem_Iic) y m hm⟩, rfl, rfl, rfl⟩

theorem projection_single (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q : Set (G × ℤ)) (p : P) (c : ZMod 2) (q : Q) :
    projection f P Q (single p c) q = f (single p.1 c) q.1 := by
  rw [← mapDomain_single (f := Subtype.val) (a := p)]
  rfl

theorem mem_region_iff (C : KnotComplex G) (S : Set (ℤ × ℤ)) (hS : S.OrdConnected) (x : G) (a : ℤ) :
    (x, a) ∈ (region C S hS).basis ↔ (a, a + C.alexander x) ∈ S := Iff.rfl

theorem mem_regionBasis_iff (A : G → ℤ) (S : Set (ℤ × ℤ)) (x : G) (a : ℤ) :
    (x, a) ∈ regionBasis A S ↔ (a, a + A x) ∈ S := Iff.rfl

theorem mem_aRegion_iff (s i j : ℤ) : (i, j) ∈ aRegion s ↔ ¬ (i < 0 ∧ j < s) := by
  show 0 ≤ max i (j - s) ↔ _
  rw [le_max_iff]
  omega

theorem mem_bRegion_iff (i j : ℤ) : (i, j) ∈ bRegion ↔ ¬ i < 0 := by
  simp [bRegion]

theorem mem_bRegion'_iff (i j : ℤ) : (i, j) ∈ bRegion' ↔ ¬ j < 0 := by
  simp [bRegion']

theorem aRegion_of_le (C : KnotComplex G) (s : ℤ) (h : ∀ x, C.alexander x ≤ s) :
    (aComplex C s).basis = (bComplex C).basis := by
  ext ⟨x, a⟩
  rw [mem_region_iff, mem_region_iff, mem_aRegion_iff, mem_bRegion_iff]
  have := h x
  omega

theorem aRegion_of_ge (C : KnotComplex G) (s : ℤ) (h : ∀ x, s ≤ C.alexander x) (x : G) (a : ℤ) :
    (x, a) ∈ (aComplex C s).basis ↔ s ≤ a + C.alexander x := by
  rw [mem_region_iff, mem_aRegion_iff]
  have := h x
  omega

theorem aRegion_trefoil : ((0 : Fin 3), (-1 : ℤ)) ∈ (aComplex trefoil 0).basis ∧
    ((0 : Fin 3), (-1 : ℤ)) ∉ (bComplex trefoil).basis ∧
    ((2 : Fin 3), (0 : ℤ)) ∈ (aComplex trefoil 0).basis ∧
    ((1 : Fin 3), (-1 : ℤ)) ∉ (aComplex trefoil 0).basis := by
  simp [mem_regionBasis_iff, mem_aRegion_iff, mem_bRegion_iff, trefoil, AT]

theorem bRegion_one : ((1, -1) : ℤ × ℤ) ∈ bRegion := by norm_num [bRegion]

theorem bRegion'_one : ((-1, 1) : ℤ × ℤ) ∈ bRegion' := by norm_num [bRegion']

theorem aRegion_one : ((-1, 1) : ℤ × ℤ) ∈ aRegion 0 := by norm_num [aRegion]

/-- The point `(0, -1)` lies in `i ≥ 0` and outside `j ≥ 0`. -/
theorem not_mem_bRegion'_below : ((0, -1) : ℤ × ℤ) ∉ bRegion' := by norm_num [bRegion']

theorem infinityGrading_one : infinityGrading (fun _ : Unit => (0 : ℤ)) ((), 1) = 2 := by
  norm_num [infinityGrading]

theorem coneShift_one : coneShift (fun _ => (1 : ℤ)) 1 1 = 2 := by decide

/-- A generator of Alexander grading one at the level `-1` lies over `(-1, 0)`. -/
theorem region_level (C : KnotComplex Unit) (h : C.alexander = 1) :
    (((), -1) : Unit × ℤ) ∈ (region C bRegion' isUpperSet_bRegion'.ordConnected).basis := by
  simp [mem_regionBasis_iff, bRegion', h]

theorem infinityShift_single (s : ℤ) (x : G) (a : ℤ) (c : ZMod 2) :
    infinityShift G s (single (x, a) c) = single (x, a - s) c := by
  simp [infinityShift]

theorem infinityShift_add (s t : ℤ) :
    infinityShift G s ∘ₗ infinityShift G t = infinityShift G (s + t) := by
  refine Finsupp.lhom_ext fun p c => ?_
  obtain ⟨x, a⟩ := p
  simp only [LinearMap.comp_apply, infinityShift_single]
  rw [show a - t - s = a - (s + t) by ring]

theorem infinityGrading_shift (M : G → ℤ) (x : G) (a s : ℤ) :
    infinityGrading M (x, a - s) = infinityGrading M (x, a) - 2 * s := by
  simp only [infinityGrading]; ring

theorem infinityDifferential_trefoil (a : ℤ) :
    infinityDifferential δT (single ((1 : Fin 3), a) 1) = single (0, a - 1) 1 + single (2, a) 1 ∧
      infinityDifferential δT (single ((0 : Fin 3), a) 1) = 0 := by
  have hX : (MvPolynomial.X 0 : Poly) ≠ 0 := MvPolynomial.X_ne_zero 0
  constructor
  · simp only [infinityDifferential, linearCombination_single, one_smul, δT, if_pos]
    rw [sum_add_index']
    · rw [sum_single_index, sum_single_index]
      · rw [MvPolynomial.support_X, Finset.sum_singleton]; simp [MvPolynomial.X]
      · simp
      · simp
    · intro; simp
    · intro y f g
      have key : ∀ h : Poly,
          (h.support.sum fun m => single (y, a - (m 0 : ℤ)) (h.coeff m)) =
            (AddMonoidAlgebra.coeff h).sum fun m c => single (y, a - (m 0 : ℤ)) c := fun h => rfl
      rw [key, key, key, AddMonoidAlgebra.coeff_add]
      exact sum_add_index' (fun _ => single_zero _) fun _ _ _ => single_add _ _ _
  · simp [infinityDifferential, δT]

theorem projection_single_eq (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q : Set (G × ℤ)) (p : P) (r : G × ℤ) (h : r ∈ Q) (hf : f (single p.1 1) = single r 1) :
    projection f P Q (single p 1) = single ⟨r, h⟩ 1 := by
  refine Finsupp.ext fun q => ?_
  rw [projection_single, hf]
  exact single_apply_left Subtype.val_injective ⟨r, h⟩ q 1

theorem projection_single_eq_zero (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q : Set (G × ℤ)) (p : P) (r : G × ℤ) (h : r ∉ Q) (hf : f (single p.1 1) = single r 1) :
    projection f P Q (single p 1) = 0 := by
  refine Finsupp.ext fun q => ?_
  rw [projection_single, hf, Finsupp.coe_zero, Pi.zero_apply]
  exact single_eq_of_ne fun e => h (e ▸ q.2)

/-- On the trefoil the differential of `A⁺₀` sends `[x₁, 0]` to `[x₀, -1] + [x₂, 0]`, while that
of `B⁺` keeps only the arrow inside `i ≥ 0`. -/
theorem region_differential_trefoil (h1 : ((1 : Fin 3), (0 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (h0 : ((0 : Fin 3), (-1 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (h2 : ((2 : Fin 3), (0 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (g1 : ((1 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis)
    (g2 : ((2 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis) :
    (aComplex trefoil 0).differential (single ⟨_, h1⟩ 1) = single ⟨_, h0⟩ 1 + single ⟨_, h2⟩ 1 ∧
      (bComplex trefoil).differential (single ⟨_, g1⟩ 1) = single ⟨_, g2⟩ 1 := by
  constructor <;> refine Finsupp.ext fun q => ?_ <;>
    show projection (infinityDifferential δT) _ _ _ q = _ <;>
    rw [projection_single, (infinityDifferential_trefoil 0).1]
  · simp [Finsupp.single_apply, Subtype.ext_iff]
  · have hq := q.2
    rcases eq_or_ne q.1 ((0 : Fin 3), (-1 : ℤ)) with e | e
    · simp [e, mem_regionBasis_iff, mem_bRegion_iff] at hq
    · simp [Finsupp.single_apply, Subtype.ext_iff, e.symm]

theorem verticalMap_single (C : KnotComplex G) (s : ℤ) (p : (aComplex C s).basis) :
    (∀ h : p.1 ∈ (bComplex C).basis, (verticalMap C s).1 (single p 1) = single ⟨p.1, h⟩ 1) ∧
      (p.1 ∉ (bComplex C).basis → (verticalMap C s).1 (single p 1) = 0) :=
  ⟨fun h => projection_single_eq _ _ _ p p.1 h rfl,
    fun h => projection_single_eq_zero _ _ _ p p.1 h rfl⟩

/-- The map `hₛ` sends `[x, a]` to the image of `[x, a - s]` by the flip equivalence `e`, or to zero
when `[x, a]` lies below the line `j = s`. -/
theorem horizontalMap_single (C : KnotComplex G) (s : ℤ) (e : FlipEquivalence C) (x : G) (a : ℤ)
    (hp : (x, a) ∈ (aComplex C s).basis) :
    (∀ h : (x, a - s) ∈ (bComplex' C).basis,
        (horizontalMap C s e).1 (single ⟨(x, a), hp⟩ 1) = e.1 (single ⟨(x, a - s), h⟩ 1)) ∧
      (a + C.alexander x < s → (horizontalMap C s e).1 (single ⟨(x, a), hp⟩ 1) = 0) := by
  refine ⟨fun h => congrArg e.1 (projection_single_eq _ _ _ _ _ h (infinityShift_single _ _ _ _)),
    fun h => ?_⟩
  have h0 : (x, a - s) ∉ (bComplex' C).basis := by
    simp only [mem_regionBasis_iff, mem_bRegion'_iff]
    omega
  exact (congrArg e.1 (projection_single_eq_zero _ _ _ _ _ h0 (infinityShift_single _ _ _ _))).trans
    (map_zero _)

/-- Two maps are homotopic when they are equal. -/
theorem isHomotopic_self (P Q : GradedUComplex (G × ℤ)) (c : ℤ) (f : P.Chain →ₗ[ZMod 2] Q.Chain) :
    IsHomotopic P Q c f f :=
  ⟨0, by simp, by simp [IsHomogeneous], LinearMap.ext fun x => by
    simp [← two_smul (ZMod 2) (f x), show (2 : ZMod 2) = 0 from rfl]⟩

theorem unknot_basis : (bComplex' unknot).basis = (bComplex unknot).basis := by
  ext ⟨x, a⟩; simp [mem_regionBasis_iff, mem_bRegion_iff, mem_bRegion'_iff, unknot]

/-- The identification of the two models for the unknot. -/
def flipU : (bComplex' unknot).Chain →ₗ[ZMod 2] (bComplex unknot).Chain :=
  projection LinearMap.id _ _

theorem projection_id_comp {P Q : Set (G × ℤ)} (h : P = Q) :
    (projection LinearMap.id Q P) ∘ₗ (projection LinearMap.id P Q) = LinearMap.id := by
  subst h
  have : projection LinearMap.id P P = LinearMap.id := by
    refine Finsupp.lhom_ext fun p c => Finsupp.ext fun q => ?_
    rw [projection_single, LinearMap.id_apply, LinearMap.id_apply]
    exact single_apply_left Subtype.val_injective p q c
  simp [this]

/-- An involution of the basis elements of the full complex that commutes with the differential and
with `U`, keeps the grading and exchanges `C{j ≥ 0}` and `C{i ≥ 0}` gives a flip equivalence. -/
theorem isFlipEquivalence_of_involutive (C : KnotComplex G) {σ : G × ℤ → G × ℤ}
    (hσ : Function.Involutive σ)
    (hd : lmapDomain (ZMod 2) (ZMod 2) σ ∘ₗ infinityDifferential C.differential =
      infinityDifferential C.differential ∘ₗ lmapDomain (ZMod 2) (ZMod 2) σ)
    (hU : lmapDomain (ZMod 2) (ZMod 2) σ ∘ₗ infinityShift G 1 =
      infinityShift G 1 ∘ₗ lmapDomain (ZMod 2) (ZMod 2) σ)
    (hM : ∀ p, infinityGrading C.maslov (σ p) = infinityGrading C.maslov p)
    (h : ∀ p, σ p ∈ (bComplex C).basis ↔ p ∈ (bComplex' C).basis) :
    IsFlipEquivalence C (projection (lmapDomain (ZMod 2) (ZMod 2) σ) _ _) := by
  have comm {P Q : Set (G × ℤ)} (h : ∀ p, σ p ∈ Q ↔ p ∈ P)
      {f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
      (hf : lmapDomain (ZMod 2) (ZMod 2) σ ∘ₗ f = f ∘ₗ lmapDomain (ZMod 2) (ZMod 2) σ) :
      projection (lmapDomain (ZMod 2) (ZMod 2) σ) P Q ∘ₗ projection f P P =
        projection f Q Q ∘ₗ projection (lmapDomain (ZMod 2) (ZMod 2) σ) P Q := by
    rw [projection_comp _ _ _ _ _ fun _ _ q hq r hr => Or.inr ?_, hf,
      projection_comp _ _ _ _ _ fun p hp q hq _ _ => Or.inl ?_] <;>
      rw [lmapDomain_apply, mapDomain_single]
    · exact single_eq_of_ne fun e => hq (e ▸ (h p).2 hp)
    · exact single_eq_of_ne fun e => hq ((h q).1 (e ▸ hr))
  have grad {P Q : Set (G × ℤ)} : IsHomogeneous (fun p : P => infinityGrading C.maslov p.1)
      (fun q : Q => infinityGrading C.maslov q.1) 0
      (projection (lmapDomain (ZMod 2) (ZMod 2) σ) P Q) := fun p q hq => by
    rw [mem_support_iff, projection_apply_single, lmapDomain_apply, mapDomain_single] at hq
    simp only [(single_apply_ne_zero.1 hq).1, hM, add_zero]
  have inv {P Q : Set (G × ℤ)} (h : ∀ p, σ p ∈ Q ↔ p ∈ P) :
      projection (lmapDomain (ZMod 2) (ZMod 2) σ) Q P ∘ₗ
        projection (lmapDomain (ZMod 2) (ZMod 2) σ) P Q = LinearMap.id :=
    Finsupp.lhom_ext fun p c => by
      rw [← smul_single_one p c, map_smul, map_smul, LinearMap.comp_apply, LinearMap.id_apply,
        projection_single_eq _ _ _ _ _ ((h p).2 p.2) (mapDomain_single ..),
        projection_single_eq _ _ _ _ p p.2 ((mapDomain_single ..).trans (by rw [hσ]))]
  have h' (p) : σ p ∈ (bComplex' C).basis ↔ p ∈ (bComplex C).basis := by rw [← h, hσ]
  refine ⟨⟨comm h hd, comm h hU, grad⟩, projection (lmapDomain (ZMod 2) (ZMod 2) σ) _ _,
    ⟨comm h' hd, comm h' hU, grad⟩, ?_, ?_⟩
  · exact (inv h').symm ▸ isHomotopic_self (bComplex C) (bComplex C) 0 LinearMap.id
  · exact (inv h).symm ▸ isHomotopic_self (bComplex' C) (bComplex' C) 0 LinearMap.id

/-- For unknots, in any homology sphere, the two complexes agree: the Alexander grading vanishes.
Their identity is a flip equivalence. -/
theorem isFlipEquivalence_of_alexander_eq_zero (C : KnotComplex G) (hA : C.alexander = 0) :
    IsFlipEquivalence C (projection LinearMap.id _ _) := by
  simpa only [lmapDomain_id] using isFlipEquivalence_of_involutive C (σ := id) (fun _ => rfl)
    (by simp) (by simp) (fun _ => rfl) fun ⟨x, a⟩ => by
      simp [mem_regionBasis_iff, mem_bRegion_iff, mem_bRegion'_iff, hA]

/-- The identification of the two models is a homotopy equivalence for the unknot. -/
theorem isHomotopyEquiv_unknot : IsHomotopyEquiv (bComplex' unknot) (bComplex unknot) flipU :=
  (isFlipEquivalence_of_alexander_eq_zero unknot rfl).1

/-- The exchange of the outer generators of the trefoil, on basis elements of `CFK^∞`. -/
def swapT (p : Fin 3 × ℤ) : Fin 3 × ℤ :=
  (![2, 1, 0] p.1, p.2 + AT p.1)

/-- The exchange as an endomorphism of `CFK^∞`. -/
def swapMap : (Fin 3 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 × ℤ →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) swapT

theorem swapT_swapT (p : Fin 3 × ℤ) : swapT (swapT p) = p := by
  obtain ⟨x, a⟩ := p
  fin_cases x <;> simp [swapT, AT]

theorem swapT_region (p : Fin 3 × ℤ) :
    (swapT p ∈ regionBasis AT bRegion ↔ p ∈ regionBasis AT bRegion') ∧
      (swapT p ∈ regionBasis AT bRegion' ↔ p ∈ regionBasis AT bRegion) := by
  obtain ⟨x, a⟩ := p
  fin_cases x <;> simp [swapT, AT, mem_regionBasis_iff, bRegion, bRegion']

theorem swapT_grading (p : Fin 3 × ℤ) :
    infinityGrading MT (swapT p) = infinityGrading MT p := by
  obtain ⟨x, a⟩ := p
  fin_cases x <;> simp [swapT, AT, MT, infinityGrading] <;> ring

theorem swapMap_shift :
    swapMap ∘ₗ infinityShift (Fin 3) 1 = infinityShift (Fin 3) 1 ∘ₗ swapMap := by
  refine Finsupp.lhom_ext fun p c => ?_
  obtain ⟨x, a⟩ := p
  simp only [LinearMap.comp_apply, infinityShift_single, swapMap, lmapDomain_apply,
    mapDomain_single]
  simp only [swapT, infinityShift_single]
  rw [show a - 1 + AT x = a + AT x - 1 by ring]

theorem swapMap_differential :
    swapMap ∘ₗ infinityDifferential δT = infinityDifferential δT ∘ₗ swapMap := by
  refine Finsupp.lhom_ext fun p c => ?_
  obtain ⟨x, a⟩ := p
  rw [show single (x, a) c = c • single (x, a) (1 : ZMod 2) by simp, map_smul, map_smul]
  congr 1
  have h0 : ∀ b, infinityDifferential δT (single ((2 : Fin 3), b) 1) = 0 := fun b => by
    simp [infinityDifferential, δT]
  fin_cases x <;>
    simp [(infinityDifferential_trefoil _).1, (infinityDifferential_trefoil _).2, h0, swapMap,
      swapT, AT, mapDomain_add, add_comm, ← sub_eq_add_neg]

/-- The exchange of the outer generators is a homotopy equivalence for the trefoil. -/
theorem isHomotopyEquiv_trefoil :
    IsHomotopyEquiv (bComplex' trefoil) (bComplex trefoil) (projection swapMap _ _) :=
  (isFlipEquivalence_of_involutive trefoil swapT_swapT swapMap_differential swapMap_shift
    swapT_grading fun p => (swapT_region p).1).1

theorem coneDifferential_inl (C : KnotComplex G) (e : FlipEquivalence C)
    (s : ℤ → ℤ) (step n : ℤ) (p : (aComplex C (s n)).basis) :
    coneDifferential C e s step (single (Sum.inl ⟨n, p⟩) 1) =
      ((aComplex C (s n)).differential (single p 1)).mapDomain (fun q => Sum.inl ⟨n, q⟩) +
        ((verticalMap C (s n)).1 (single p 1)).mapDomain (fun q => Sum.inr (n, q)) +
        ((horizontalMap C (s n) e).1 (single p 1)).mapDomain (fun q => Sum.inr (n + step, q)) := by
  simp [coneDifferential, coneInclA, coneInclB]

theorem coneDifferential_inr (C : KnotComplex G) (e : FlipEquivalence C)
    (s : ℤ → ℤ) (step n : ℤ) (p : (bComplex C).basis) :
    coneDifferential C e s step (single (Sum.inr (n, p)) 1) =
      ((bComplex C).differential (single p 1)).mapDomain (fun q => Sum.inr (n, q)) := by
  simp [coneDifferential, coneInclB]

theorem coneU_inl (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) (p : (aComplex C (s n)).basis) :
    coneU C s (single (Sum.inl ⟨n, p⟩) 1) =
      ((aComplex C (s n)).U (single p 1)).mapDomain (fun q => Sum.inl ⟨n, q⟩) := by
  simp [coneU, coneInclA]

theorem coneU_inr (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) (p : (bComplex C).basis) :
    coneU C s (single (Sum.inr (n, p)) 1) =
      ((bComplex C).U (single p 1)).mapDomain (fun q => Sum.inr (n, q)) := by
  simp [coneU, coneInclB]

theorem coneDifferential_inclA (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step n : ℤ) (v : (aComplex C (s n)).Chain) :
    coneDifferential C e s step (coneInclA C s n v) =
      coneInclA C s n ((aComplex C (s n)).differential v) +
        coneInclB C s n ((verticalMap C (s n)).1 v) +
        coneInclB C s (n + step) ((horizontalMap C (s n) e).1 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add u w hu hw => simp only [map_add, hu, hw]; abel
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul, ← smul_add]
    congr 1
    rw [coneInclA, lmapDomain_apply, mapDomain_single, coneDifferential_inl]
    rfl

theorem coneDifferential_inclB (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step n : ℤ) (v : (bComplex C).Chain) :
    coneDifferential C e s step (coneInclB C s n v) =
      coneInclB C s n ((bComplex C).differential v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    congr 1
    rw [coneInclB, lmapDomain_apply, mapDomain_single, coneDifferential_inr]
    rfl

theorem coneU_inclA (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) (v : (aComplex C (s n)).Chain) :
    coneU C s (coneInclA C s n v) = coneInclA C s n ((aComplex C (s n)).U v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    congr 1
    rw [coneInclA, lmapDomain_apply, mapDomain_single, coneU_inl]
    rfl

theorem coneU_inclB (C : KnotComplex G) (s : ℤ → ℤ) (n : ℤ) (v : (bComplex C).Chain) :
    coneU C s (coneInclB C s n v) = coneInclB C s n ((bComplex C).U v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    congr 1
    rw [coneInclB, lmapDomain_apply, mapDomain_single, coneU_inr]
    rfl

theorem differential_differential (P : GradedUComplex (G × ℤ)) (v : P.Chain) :
    P.differential (P.differential v) = 0 :=
  LinearMap.congr_fun P.differential_sq v

theorem U_differential (P : GradedUComplex (G × ℤ)) (v : P.Chain) :
    P.U (P.differential v) = P.differential (P.U v) :=
  LinearMap.congr_fun P.U_comp_differential v

theorem chainMap_differential {P Q : GradedUComplex
    (G × ℤ)} {c : ℤ} {f : P.Chain →ₗ[ZMod 2] Q.Chain}
    (hf : IsGradedChainMap P Q c f) (v : P.Chain) :
    Q.differential (f v) = f (P.differential v) :=
  (LinearMap.congr_fun hf.1 v).symm

theorem chainMap_U {P Q : GradedUComplex (G × ℤ)} {c : ℤ} {f : P.Chain →ₗ[ZMod 2] Q.Chain}
    (hf : IsGradedChainMap P Q c f) (v : P.Chain) : Q.U (f v) = f (P.U v) :=
  (LinearMap.congr_fun hf.2.1 v).symm

/-- The differential of the cone squares to zero, for every knot complex, flip equivalence,
labels and step. -/
theorem coneDifferential_sq (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ) (step : ℤ) :
    coneDifferential C e s step ∘ₗ coneDifferential C e s step = 0 := by
  have two : ∀ x : ConeBasis C s →₀ ZMod 2, x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  refine Finsupp.lhom_ext fun b c => ?_
  rw [← smul_single_one b c, map_smul, map_smul, LinearMap.zero_apply]
  simp only [LinearMap.comp_apply]
  rcases b with ⟨n, p⟩ | ⟨n, p⟩
  · have h : coneDifferential C e s step (single (Sum.inl ⟨n, p⟩) 1) =
        coneInclA C s n ((aComplex C (s n)).differential (single p 1)) +
          coneInclB C s n ((verticalMap C (s n)).1 (single p 1)) +
          coneInclB C s (n + step) ((horizontalMap C (s n) e).1 (single p 1)) :=
      coneDifferential_inl C e s step n p
    have hA : (aComplex C (s n)).differential ((aComplex C (s n)).differential (single p 1)) = 0 :=
      differential_differential (aComplex C (s n)) _
    have hv : (bComplex C).differential ((verticalMap C (s n)).1 (single p 1)) =
        (verticalMap C (s n)).1 ((aComplex C (s n)).differential (single p 1)) :=
      chainMap_differential (verticalMap C (s n)).2 _
    have hh : (bComplex C).differential ((horizontalMap C (s n) e).1 (single p 1)) =
        (horizontalMap C (s n) e).1 ((aComplex C (s n)).differential (single p 1)) :=
      chainMap_differential (horizontalMap C (s n) e).2 _
    simp only [h, map_add, coneDifferential_inclA, coneDifferential_inclB, hA, hv, hh, map_zero,
      zero_add]
    rw [add_assoc, two, smul_zero]
  · have h : coneDifferential C e s step (single (Sum.inr (n, p)) 1) =
        coneInclB C s n ((bComplex C).differential (single p 1)) :=
      coneDifferential_inr C e s step n p
    have hB : (bComplex C).differential ((bComplex C).differential (single p 1)) = 0 :=
      differential_differential (bComplex C) _
    rw [h, coneDifferential_inclB, hB, map_zero, smul_zero]

/-- `U` commutes with the differential of the cone, for every knot complex. -/
theorem coneU_comp_coneDifferential (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    (step : ℤ) :
    coneU C s ∘ₗ coneDifferential C e s step = coneDifferential C e s step ∘ₗ coneU C s := by
  refine Finsupp.lhom_ext fun b c => ?_
  rw [← smul_single_one b c, map_smul, map_smul]
  refine congrArg (c • ·) ?_
  simp only [LinearMap.comp_apply]
  rcases b with ⟨n, p⟩ | ⟨n, p⟩
  · have h : coneDifferential C e s step (single (Sum.inl ⟨n, p⟩) 1) =
        coneInclA C s n ((aComplex C (s n)).differential (single p 1)) +
          coneInclB C s n ((verticalMap C (s n)).1 (single p 1)) +
          coneInclB C s (n + step) ((horizontalMap C (s n) e).1 (single p 1)) :=
      coneDifferential_inl C e s step n p
    have h' : coneU C s (single (Sum.inl ⟨n, p⟩) 1) =
        coneInclA C s n ((aComplex C (s n)).U (single p 1)) := coneU_inl C s n p
    have hA : (aComplex C (s n)).U ((aComplex C (s n)).differential (single p 1)) =
        (aComplex C (s n)).differential ((aComplex C (s n)).U (single p 1)) :=
      U_differential (aComplex C (s n)) _
    have hv : (bComplex C).U ((verticalMap C (s n)).1 (single p 1)) =
        (verticalMap C (s n)).1 ((aComplex C (s n)).U (single p 1)) :=
      chainMap_U (verticalMap C (s n)).2 _
    have hh : (bComplex C).U ((horizontalMap C (s n) e).1 (single p 1)) =
        (horizontalMap C (s n) e).1 ((aComplex C (s n)).U (single p 1)) :=
      chainMap_U (horizontalMap C (s n) e).2 _
    simp only [h, h', map_add, coneU_inclA, coneU_inclB, coneDifferential_inclA, hA, hv, hh]
  · have h : coneDifferential C e s step (single (Sum.inr (n, p)) 1) =
        coneInclB C s n ((bComplex C).differential (single p 1)) :=
      coneDifferential_inr C e s step n p
    have h' : coneU C s (single (Sum.inr (n, p)) 1) =
        coneInclB C s n ((bComplex C).U (single p 1)) := coneU_inr C s n p
    have hB : (bComplex C).U ((bComplex C).differential (single p 1)) =
        (bComplex C).differential ((bComplex C).U (single p 1)) :=
      U_differential (bComplex C) _
    simp only [h, h', coneU_inclB, coneDifferential_inclB, hB]

theorem coneShift_add_step (s : ℤ → ℤ) {step : ℤ} (hstep : step ≠ 0) (n : ℤ) :
    coneShift s step (n + step) = coneShift s step n + 2 * s n := by
  have hd : (n + step).fdiv step = n.fdiv step + 1 := by
    rw [Int.add_fdiv_of_dvd_right (dvd_refl step), Int.fdiv_self hstep]
  have hm : (n + step).fmod step = n.fmod step := Int.add_fmod_right ..
  have hn : s (n.fmod step + step * n.fdiv step) = s n := by rw [Int.fmod_add_mul_fdiv]
  rw [coneShift, coneShift, hd, hm, ← hn]
  generalize n.fdiv step = k
  rcases le_or_gt 0 k with h | h
  · rw [Finset.Ico_eq_empty (show ¬ k + 1 < 0 by omega),
      Finset.Ico_eq_empty (show ¬ k < 0 by omega),
      show Finset.Ico (0 : ℤ) (k + 1) = insert k (Finset.Ico 0 k) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp; ring
  · rw [Finset.Ico_eq_empty (show ¬ (0 : ℤ) < k by omega),
      Finset.Ico_eq_empty (show ¬ (0 : ℤ) < k + 1 by omega),
      show Finset.Ico k (0 : ℤ) = insert k (Finset.Ico (k + 1) 0) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp; ring

/-- The cone differential lowers the grading by one and `U` by two, for every knot complex, flip
equivalence and step other than zero. -/
theorem coneDifferential_homogeneous (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ)
    {step : ℤ} (hstep : step ≠ 0) :
    IsHomogeneous (coneGrading C s step) (coneGrading C s step) (-1)
        (coneDifferential C e s step) ∧
      IsHomogeneous (coneGrading C s step) (coneGrading C s step) (-2) (coneU C s) := by
  classical
  refine ⟨fun b r hr => ?_, fun b r hr => ?_⟩ <;> rcases b with ⟨n, p⟩ | ⟨n, p⟩
  · rw [coneDifferential_inl] at hr
    rcases Finset.mem_union.1 (Finsupp.support_add hr) with hr | hr
    · rcases Finset.mem_union.1 (Finsupp.support_add hr) with hr | hr
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
        have := (aComplex C (s n)).differential_homogeneous p q hq
        simp only [coneGrading, Sum.elim_inl] at this ⊢
        omega
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
        have := (verticalMap C (s n)).2.2.2 p q hq
        simp only [coneGrading, Sum.elim_inl, Sum.elim_inr] at this ⊢
        omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
      have := (horizontalMap C (s n) e).2.2.2 p q hq
      simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_add_step s hstep] at this ⊢
      omega
  · rw [coneDifferential_inr] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    have := (bComplex C).differential_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inr] at this ⊢
    omega
  · rw [coneU_inl] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    have := (aComplex C (s n)).U_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inl] at this ⊢
    omega
  · rw [coneU_inr] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    have := (bComplex C).U_homogeneous p q hq
    simp only [coneGrading, Sum.elim_inr] at this ⊢
    omega

theorem coneShift_zero (s : ℤ → ℤ) (step n : ℤ) (h : n.fdiv step = 0) : coneShift s step n = 0 := by
  simp [coneShift, h]

theorem coneShift_linear (i m k : ℤ) :
    coneShift (fun j => i + m * j) 1 k = 2 * k * i + m * k * (k - 1) := by
  induction k using Int.induction_on with
  | zero => rw [coneShift_zero _ _ _ (by norm_num)]; ring
  | succ k ih => rw [coneShift_add_step _ one_ne_zero, ih]; ring
  | pred k ih =>
    have := coneShift_add_step (fun j => i + m * j) one_ne_zero (-(k : ℤ) - 1)
    rw [sub_add_cancel] at this
    linarith

/-- On the cone `X⁺(m)` of all structures, with the labels themselves for `s`, the copy with the
label `i + m l` is shifted by `2 l i + m l (l - 1)`, for `i` between `0`, included, and `m`. -/
theorem coneShift_integer (i m l : ℤ) (hm : m ≠ 0) (hi : i.fdiv m = 0) :
    coneShift id m (i + m * l) = 2 * l * i + m * l * (l - 1) := by
  induction l using Int.induction_on with
  | zero => rw [coneShift_zero _ _ _ (by simpa using hi)]; ring
  | succ k ih =>
    rw [show i + m * ((k : ℤ) + 1) = i + m * k + m by ring, coneShift_add_step _ hm, ih, id_eq]
    ring
  | pred k ih =>
    have := coneShift_add_step id hm (i + m * (-(k : ℤ) - 1))
    rw [show i + m * (-(k : ℤ) - 1) + m = i + m * -(k : ℤ) by ring, id_eq] at this
    linarith

/-- A grading that is the Maslov grading shifted by a constant on every copy and makes `v` and `h`
of degree `-1` differs from `coneGrading` by a constant on each class of labels modulo `step`. -/
theorem coneGrading_unique (C : KnotComplex G) (s : ℤ → ℤ) {step : ℤ} (hstep : step ≠ 0)
    (a b : ℤ → ℤ) (hv : ∀ n, b n = a n - 1) (hh : ∀ n, b (n + step) = a n + 2 * s n - 1) (n : ℤ) :
    a (n + step) - coneShift s step (n + step) = a n - coneShift s step n ∧
      ∀ p : (aComplex C (s n)).basis, ∀ q : (bComplex C).basis,
        coneGrading C s step (Sum.inl ⟨n, p⟩) - ((aComplex C (s n)).grading p + a n) =
          coneGrading C s step (Sum.inr (n, q)) - ((bComplex C).grading q + b n) := by
  refine ⟨?_, fun p q => ?_⟩
  · have := hv (n + step)
    rw [hh n] at this
    rw [coneShift_add_step s hstep]
    omega
  · simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, hv]
    ring

/-- For the unknot there is only one homotopy equivalence. -/
theorem isHomotopyEquiv_unknot_unique
    {e : (bComplex' unknot).Chain →ₗ[ZMod 2] (bComplex unknot).Chain}
    (he : IsHomotopyEquiv (bComplex' unknot) (bComplex unknot) e) : e = flipU := by
  obtain ⟨he, e', -, -, hH⟩ := he
  have hmem : ∀ p : (bComplex' unknot).basis, p.1 ∈ (bComplex unknot).basis := fun p =>
    Set.ext_iff.1 unknot_basis p.1 |>.1 p.2
  have coef : ∀ p, e (single p 1) = e (single p 1) ⟨p.1, hmem p⟩ • single ⟨p.1, hmem p⟩ 1 := by
    intro p
    refine Finsupp.ext fun q => ?_
    by_cases hq : q = ⟨p.1, hmem p⟩
    · subst hq; simp
    · have : e (single p 1) q = 0 := by
        by_contra h
        have := he.2.2 p q (Finsupp.mem_support_iff.2 h)
        simp [infinityGrading, unknot] at this
        exact hq (Subtype.ext (Prod.ext (Subsingleton.elim _ _) this))
      simp [this, Ne.symm hq]
  have h0m : (((), 0) : Unit × ℤ) ∈ (bComplex' unknot).basis := by
    simp [mem_regionBasis_iff, bRegion', unknot]
  have step : ∀ (k : ℕ) (p : (bComplex' unknot).basis), p.1.2 = k →
      e (single p 1) ⟨p.1, hmem p⟩ = e (single ⟨((), 0), h0m⟩ 1) ⟨((), 0), hmem ⟨_, h0m⟩⟩ := by
    intro k
    induction k with
    | zero =>
      rintro ⟨⟨x, a⟩, h⟩ rfl
      rfl
    | succ k ih =>
      rintro ⟨⟨x, a⟩, h⟩ ha
      simp only at ha
      have hm : ((x, a - 1) : Unit × ℤ) ∈ (bComplex' unknot).basis := by
        simp only [mem_regionBasis_iff, bRegion', unknot, Pi.zero_apply, add_zero]
        show (0 : ℤ) ≤ a - 1
        omega
      rw [← ih ⟨(x, a - 1), hm⟩ (by simp only; omega)]
      have hU := congrArg
        (fun f => f (single ⟨(x, a), h⟩ 1) ⟨(x, a - 1), hmem ⟨_, hm⟩⟩) he.2.1
      simp only [LinearMap.comp_apply] at hU
      rw [projection_single_eq _ _ _ _ (x, a - 1) hm (infinityShift_single _ _ _ _),
        coef ⟨(x, a), h⟩, map_smul,
        projection_single_eq _ _ _ _ (x, a - 1) (hmem ⟨_, hm⟩) (infinityShift_single _ _ _ _),
        Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one] at hU
      exact hU.symm
  have hc : e (single ⟨((), 0), h0m⟩ 1) ⟨((), 0), hmem ⟨_, h0m⟩⟩ = 1 := by
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide)
      (e (single ⟨((), 0), h0m⟩ 1) ⟨((), 0), hmem ⟨_, h0m⟩⟩) with h0 | h0
    · exfalso
      obtain ⟨H, -, -, hH⟩ := hH
      have := congrArg (fun f => f (single ⟨((), 0), h0m⟩ 1) ⟨((), 0), h0m⟩) hH
      have hd : (bComplex' unknot).differential = 0 := by
        simp [unknot, infinityDifferential, projection, ← Pi.zero_def]; rfl
      rw [hd] at this
      simp only [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.id_apply, Finsupp.add_apply] at this
      rw [coef ⟨((), 0), h0m⟩, h0, zero_smul, map_zero] at this
      simp at this
    · exact h0
  refine Finsupp.lhom_ext fun p c => ?_
  rw [← smul_single_one p c, map_smul, map_smul]
  refine congrArg (c • ·) ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p.1.2 = k := by
    have h := p.2
    obtain ⟨⟨x, a⟩, hp⟩ := p
    simp only [mem_regionBasis_iff, bRegion', unknot, Pi.zero_apply, add_zero] at hp
    exact ⟨a.toNat, (Int.toNat_of_nonneg hp).symm⟩
  rw [coef p, step k p hk, hc, one_smul]
  exact (projection_single_eq _ _ _ p p.1 (hmem p) rfl).symm

/-- The zero map is no flip equivalence for a complex of the unknot. -/
theorem not_isFlipEquivalence_zero_unknot (C : KnotComplex Unit) (hA : C.alexander = 0)
    (hd : C.differential = 0) : ¬ IsFlipEquivalence C 0 := by
  rintro ⟨-, e', -, ⟨H, -, -, h⟩, -⟩
  have hz : (bComplex C).differential = 0 := by
    simp [hd, infinityDifferential, projection, ← Pi.zero_def]
  rw [hz, LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.zero_comp, add_zero] at h
  have := congrArg (fun f => f (single ⟨((), 0), by simp [mem_regionBasis_iff, bRegion, hA]⟩ 1)) h
  simp at this

section SphereHomology

/-! ### The column `i = 0` and the flip equivalence -/

theorem mem_hatComplex_iff (C : KnotComplex G) (p : G × ℤ) :
    p ∈ (hatComplex C).basis ↔ p.2 = 0 := Iff.rfl

/-- The column `i = 0` of a knot complex is a filtered complex over the field with two elements,
with the Maslov grading and with the Alexander grading as level. -/
def hatFiltered {G : Type} (C : KnotComplex G) : GridConcordance.FilteredComplex where
  Generator := (hatComplex C).basis
  finite_generator := by
    have := C.finite_generator
    exact Finite.of_injective (fun p => p.1.1) fun p q h =>
      Subtype.ext (Prod.ext h (p.2.trans q.2.symm))
  maslov := (hatComplex C).grading
  level p := C.alexander p.1.1
  d := (hatComplex C).differential
  d_comp_d := (hatComplex C).differential_sq
  maslov_of_mem_support p q hq := (hatComplex C).differential_homogeneous p q hq
  level_le_of_mem_support p q hq := by
    have h := mem_support_iff.1 hq
    rw [projection_single] at h
    have := (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1.2
    simp only [(mem_hatComplex_iff C _).1 p.2, (mem_hatComplex_iff C _).1 q.2, zero_add] at this
    exact this

theorem hatFiltered_trefoil :
    (∀ p : (hatFiltered trefoil).Generator,
      (hatFiltered trefoil).maslov p = MT p.1.1 ∧ (hatFiltered trefoil).level p = AT p.1.1) ∧
    ∀ (h1 : ((1 : Fin 3), (0 : ℤ)) ∈ (hatComplex trefoil).basis)
      (h2 : ((2 : Fin 3), (0 : ℤ)) ∈ (hatComplex trefoil).basis),
      (hatFiltered trefoil).d (single ⟨_, h1⟩ 1) = single ⟨_, h2⟩ 1 := by
  refine ⟨fun p => ⟨?_, rfl⟩, fun h1 h2 => Finsupp.ext fun q => ?_⟩
  · show infinityGrading MT p.1 = _
    simp [infinityGrading, (mem_hatComplex_iff trefoil _).1 p.2]
  · show projection (infinityDifferential δT) _ _ _ q = _
    erw [projection_single]
    rw [(infinityDifferential_trefoil 0).1]
    have hq := (mem_hatComplex_iff trefoil _).1 q.2
    rcases eq_or_ne q.1 ((0 : Fin 3), (-1 : ℤ)) with e | e
    · simp [e] at hq
    · show single ((0 : Fin 3), (0 : ℤ) - 1) 1 q.1 +
        single ((2 : Fin 3), (0 : ℤ)) (1 : ZMod 2) q.1 = _
      rw [show (0 : ℤ) - 1 = -1 from rfl, single_eq_of_ne e, zero_add]
      exact single_apply_left Subtype.val_injective (⟨_, h2⟩ : (hatComplex trefoil).basis) q 1

/-- This is the homology that the knot-filtered complex of a diagram is normalised to have, with the
degrees lowered by `d`. -/
theorem hasSphereHomology_iff_isSphereHomology (C : KnotComplex G) (d : ℤ) :
    C.HasSphereHomology d ↔ HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology
      (hatComplex C).differential fun p => (hatComplex C).grading p - d := by
  simp only [HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology, sub_eq_zero]
  rfl

/-- A single generator is the class, in its own degree. -/
theorem hasSphereHomology_one_generator (C : KnotComplex Unit) (hd : C.differential = 0) :
    C.HasSphereHomology (C.maslov ()) := by
  have hd : (hatComplex C).differential = 0 := by
    simp [hd, infinityDifferential, projection, ← Pi.zero_def]
  have h0 : (((), 0) : Unit × ℤ) ∈ (hatComplex C).basis := rfl
  have hz (z : (hatComplex C).Chain) : z = single ⟨_, h0⟩ (z ⟨_, h0⟩) :=
    Finsupp.ext fun ⟨⟨x, a⟩, hp⟩ => by
      obtain rfl : a = 0 := hp
      simp
  refine ⟨single ⟨_, h0⟩ 1, Finsupp.single_mem_supported _ _ ?_, by rw [hd]; rfl, ?_, fun z _ => ?_⟩
  · show infinityGrading C.maslov ((), 0) = C.maslov ()
    simp [infinityGrading]
  · rw [hd]
    rintro ⟨w, hw⟩
    simpa using Finsupp.ext_iff.1 hw ⟨_, h0⟩
  · rw [hz z]
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) (z ⟨_, h0⟩) with h | h <;> simp [h]

/-- The generator of Alexander grading one of the trefoil is the class in degree zero. -/
theorem hasSphereHomology_trefoil : trefoil.HasSphereHomology 0 := by
  classical
  let Z := hatComplex trefoil
  have h0 : ((0 : Fin 3), (0 : ℤ)) ∈ Z.basis := rfl
  have h1 : ((1 : Fin 3), (0 : ℤ)) ∈ Z.basis := rfl
  have h2 : ((2 : Fin 3), (0 : ℤ)) ∈ Z.basis := rfl
  have hd0 : Z.differential (single ⟨_, h0⟩ 1) = 0 := Finsupp.ext fun q => by
    show projection (infinityDifferential δT) _ _ _ q = _
    rw [projection_single, (infinityDifferential_trefoil 0).2]
    rfl
  have hd1 : Z.differential (single ⟨_, h1⟩ 1) = single ⟨_, h2⟩ 1 :=
    hatFiltered_trefoil.2 h1 h2
  have hd2 : Z.differential (single ⟨_, h2⟩ 1) = 0 := Finsupp.ext fun q => by
    show projection (infinityDifferential δT) _ _ _ q = _
    rw [projection_single]
    simp [infinityDifferential, δT]
  have hall : ∀ v : Z.Chain, v = single ⟨_, h0⟩ (v ⟨_, h0⟩) + single ⟨_, h1⟩ (v ⟨_, h1⟩) +
      single ⟨_, h2⟩ (v ⟨_, h2⟩) := fun v => Finsupp.ext fun ⟨⟨x, a⟩, hp⟩ => by
    have ha : a = 0 := hp
    subst ha
    fin_cases x <;> simp
  have hd : ∀ v : Z.Chain, Z.differential v = v ⟨_, h1⟩ • single ⟨_, h2⟩ 1 := fun v => by
    conv_lhs => rw [hall v]
    have e : ∀ (q : Z.basis) (c : ZMod 2),
        Z.differential (single q c) = c • Z.differential (single q 1) := fun q c => by
      rw [← map_smul, smul_single_one]
    rw [map_add, map_add, e ⟨_, h0⟩ (v ⟨_, h0⟩), e ⟨_, h1⟩ (v ⟨_, h1⟩), e ⟨_, h2⟩ (v ⟨_, h2⟩), hd0,
      hd1, hd2]
    simp
  refine ⟨single ⟨_, h0⟩ 1, Finsupp.single_mem_supported _ _ ?_, hd0, ?_, fun z hz => ?_⟩
  · show infinityGrading trefoil.maslov ((0 : Fin 3), (0 : ℤ)) = 0
    simp [infinityGrading, trefoil, MT]
  · rintro ⟨w, hw⟩
    rw [hd] at hw
    have := Finsupp.ext_iff.1 hw ⟨_, h0⟩
    simp at this
  · have hz1 : z ⟨_, h1⟩ = 0 := by
      have := Finsupp.ext_iff.1 ((hd z).symm.trans hz) ⟨_, h2⟩
      simpa using this
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) (z ⟨_, h0⟩) with h | h
    · refine Or.inl ⟨single ⟨_, h1⟩ (z ⟨_, h2⟩), ?_⟩
      conv_rhs => rw [hall z, h, hz1]
      rw [hd]
      simp
    · refine Or.inr ⟨single ⟨_, h1⟩ (z ⟨_, h2⟩), ?_⟩
      conv_rhs => rw [hall z, h, hz1]
      rw [hd]
      simp

/-- The same complex with the Maslov grading lowered by `d`. -/
def lower (C : KnotComplex G) (d : ℤ) : KnotComplex G where
  __ := C
  maslov x := C.maslov x - d
  maslov_differential x y m hm := by
    have := C.maslov_differential x y m hm
    omega

theorem isHomogeneous_lower (C : KnotComplex G) (d c : ℤ) {P Q : Set (G × ℤ)}
    {f : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)} :
    IsHomogeneous (fun p => infinityGrading (lower C d).maslov p.1)
        (fun q => infinityGrading (lower C d).maslov q.1) c f ↔
      IsHomogeneous (fun p => infinityGrading C.maslov p.1)
        (fun q => infinityGrading C.maslov q.1) c f :=
  forall₃_congr fun p q _ => by
    simp only [infinityGrading, lower]
    omega

theorem isHomotopyEquiv_lower (C : KnotComplex G) (d : ℤ)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    IsHomotopyEquiv (bComplex' (lower C d)) (bComplex (lower C d)) e ↔
      IsHomotopyEquiv (bComplex' C) (bComplex C) e :=
  and_congr (and_congr_right' (and_congr_right' (isHomogeneous_lower C d _))) <|
    exists_congr fun _ =>
      and_congr (and_congr_right' (and_congr_right' (isHomogeneous_lower C d _))) <| and_congr
        (exists_congr fun _ => and_congr_right' (and_congr_left' (isHomogeneous_lower C d _)))
        (exists_congr fun _ => and_congr_right' (and_congr_left' (isHomogeneous_lower C d _)))

theorem hasSphereHomology_lower (C : KnotComplex G) (d k : ℤ) :
    (lower C d).HasSphereHomology k ↔ C.HasSphereHomology (d + k) := by
  have h : {p | (hatComplex (lower C d)).grading p = k} =
      {p | (hatComplex C).grading p = d + k} := Set.ext fun p => by
    show C.maslov p.1.1 - d + 2 * p.1.2 = k ↔ C.maslov p.1.1 + 2 * p.1.2 = d + k
    omega
  rw [KnotComplex.HasSphereHomology, h]
  rfl

/-- A shift of the degree does not change which maps are flip equivalences. -/
theorem isFlipEquivalence_lower (C : KnotComplex G) (d : ℤ)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    IsFlipEquivalence (lower C d) e ↔ IsFlipEquivalence C e :=
  ⟨fun h => ⟨(isHomotopyEquiv_lower C d e).1 h.1⟩, fun h => ⟨(isHomotopyEquiv_lower C d e).2 h.1⟩⟩

/-- A shift of the degree does not change which map is the canonical one. -/
theorem isCanonicalFlip_lower (C : KnotComplex G) (d : ℤ)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    IsCanonicalFlip (lower C d) e ↔ IsCanonicalFlip C e :=
  and_congr (isHomotopyEquiv_lower C d e) <| and_congr
    (forall_congr' fun e' => imp_congr (isHomotopyEquiv_lower C d e') <| exists_congr fun _ =>
      and_congr_right' (and_congr_left' (isHomogeneous_lower C d _)))
    ⟨fun ⟨k, h⟩ => ⟨d + k, (hasSphereHomology_lower C d k).1 h⟩,
      fun ⟨k, h⟩ => ⟨k - d, (hasSphereHomology_lower C d _).2 (by rwa [add_sub_cancel])⟩⟩

/-- For a complex with the homology of the three-sphere, in any degree, every flip equivalence, and
so the one that Heegaard moves induce, is canonical: the uniqueness asked of it always holds. -/
theorem isCanonicalFlip_iff (C : KnotComplex G)
    (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    IsCanonicalFlip C e ↔ (∃ d, C.HasSphereHomology d) ∧ IsFlipEquivalence C e :=
  ⟨fun h => ⟨h.2.2, ⟨h.1⟩⟩, fun ⟨⟨d, hd⟩, he⟩ => (isCanonicalFlip_lower C d e).1 <|
    SurgeryFormula.isCanonicalFlip ((SurgeryFormula.hasSphereHomology_iff _).1 <|
      (hasSphereHomology_lower C d 0).2 (by rwa [add_zero]))
        ((isFlipEquivalence_lower C d e).2 he).1⟩

/-- Over the three-sphere the flip equivalence is determined up to homotopy. -/
theorem isHomotopic_flip {C : KnotComplex G} {d : ℤ} (h : C.HasSphereHomology d)
    (e₁ e₂ : FlipEquivalence C) : IsHomotopic (bComplex' C) (bComplex C) 0 e₁.1 e₂.1 :=
  ((isCanonicalFlip_iff C _).2 ⟨⟨d, h⟩, e₁.2⟩).2.1 _ e₂.2.1

open scoped Manifold in
/-- The complex of a diagram of a knot in the three-sphere has the homology of the sphere, so every
flip equivalence is canonical. -/
theorem hasSphereHomology_of_isKnotComplex
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
    {J : D.StructurePath} {C : KnotComplex D.Generator} (hC : IsKnotComplex K D z J C) :
    C.HasSphereHomology 0 ∧ ∀ e, IsFlipEquivalence C e → IsCanonicalFlip C e :=
  have h := (SurgeryFormula.hasSphereHomology_iff C).2
    (SurgeryFormula.hasSphereColumn_of_isKnotComplex hC)
  ⟨h, fun e he => (isCanonicalFlip_iff C e).2 ⟨⟨0, h⟩, he⟩⟩

/-- The complex `C{j = 0}`. -/
abbrev rowComplex (C : KnotComplex G) : GradedUComplex (G × ℤ) :=
  region C (Prod.snd ⁻¹' {0}) (Set.ordConnected_singleton.preimage_mono monotone_snd)

/-- When also `C{j = 0}` has the homology of the three-sphere, as for the complexes of its knots,
there is exactly one flip equivalence up to homotopy. -/
theorem exists_isFlipEquivalence (C : KnotComplex G) (h : C.HasSphereHomology 0)
    (h' : HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology (rowComplex C).differential
      (rowComplex C).grading) : HasFlipEquivalence C := by
  have hp (p : (rowComplex C).basis) : p.1 = (p.1.1, -C.alexander p.1.1) :=
    Prod.ext rfl (eq_neg_of_add_eq_zero_left p.2)
  refine SurgeryFormula.hasFlipEquivalence ((SurgeryFormula.hasSphereHomology_iff C).1 h)
    ((SurgeryFormula.exists_isSphereClass_iff_of_line C isUpperSet_bRegion' _
      (fun x => -C.alexander x) (fun x a => ?_)
      ⟨fun p => p.1.1, fun x => ⟨(x, -C.alexander x), neg_add_cancel _⟩,
        fun p => Subtype.ext (hp p).symm, fun _ => rfl⟩
      (fun p q => ?_) fun p => congrArg (infinityGrading C.maslov) (hp p).symm).2 h')
  · rw [mem_regionBasis_iff, mem_bRegion'_iff]
    omega
  · rw [projection_apply_single, hp p, hp q]
    rfl

/-! ### A complex of every genus -/

/-- The staircase with steps of length one, from `a₀` down to `aₙ`: each `bₖ` goes to
`U · aₖ + aₖ₊₁`. -/
def stairδ (n : ℕ) : (Fin (n + 1) ⊕ Fin n →₀ Poly) →ₗ[Poly] (Fin (n + 1) ⊕ Fin n →₀ Poly) :=
  linearCombination Poly <| Sum.elim (fun _ => 0) fun k =>
    single (.inl k.castSucc) (MvPolynomial.X 0) + single (.inl k.succ) 1

/-- The terms of its differential. -/
theorem mem_support_stairδ {n : ℕ} {x y : Fin (n + 1) ⊕ Fin n} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (stairδ n (single x 1) y).support) :
    ∃ k, x = .inr k ∧ (y = .inl k.castSucc ∧ m 0 = 1 ∨ y = .inl k.succ ∧ m 0 = 0) := by
  classical
  rcases x with x | k
  · simp [stairδ] at h
  · refine ⟨k, rfl, ?_⟩
    rw [stairδ, linearCombination_single, one_smul, Sum.elim_inr, Finsupp.add_apply] at h
    rcases Finset.mem_union.1 (MvPolynomial.support_add h) with h | h
    · by_cases hy : Sum.inl k.castSucc = y
      · subst hy
        rw [single_eq_same, MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero,
          Finset.mem_singleton] at h
        exact Or.inl ⟨rfl, by simp [h]⟩
      · rw [single_eq_of_ne (Ne.symm hy)] at h
        simp at h
    · by_cases hy : Sum.inl k.succ = y
      · subst hy
        rw [single_eq_same, MvPolynomial.support_one, Finset.mem_singleton] at h
        exact Or.inr ⟨rfl, by simp [h]⟩
      · rw [single_eq_of_ne (Ne.symm hy)] at h
        simp at h

/-- The complex of the staircase, with Alexander gradings from `n` down to `-n`: the one that the
literature gives for the torus knot `T(2, 2 n + 1)`, of genus `n`. -/
def staircase (n : ℕ) : KnotComplex (Fin (n + 1) ⊕ Fin n) where
  differential := stairδ n
  maslov := Sum.elim (fun k => -2 * (k : ℤ)) fun k => -2 * (k : ℤ) - 1
  alexander := Sum.elim (fun k => n - 2 * (k : ℤ)) fun k => n - 2 * (k : ℤ) - 1
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    rcases x with x | k <;> simp [stairδ]
  maslov_differential x y m h := by
    obtain ⟨k, rfl, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩ := mem_support_stairδ h <;> simp [hm] <;> ring
  alexander_differential x y m h := by
    obtain ⟨k, rfl, ⟨rfl, hm⟩ | ⟨rfl, hm⟩⟩ := mem_support_stairδ h <;> simp [hm]

/-- Its full differential. -/
theorem infinityDifferential_staircase (n : ℕ) (x : Fin (n + 1) ⊕ Fin n) (a : ℤ) :
    infinityDifferential (stairδ n) (single (x, a) 1) = x.elim (fun _ => 0) fun k =>
      single (.inl k.castSucc, a - 1) 1 + single (.inl k.succ, a) 1 := by
  rw [infinityDifferential_single]
  rcases x with x | k
  · simp [stairδ]
  · rw [stairδ, linearCombination_single, one_smul, Sum.elim_inr, map_add, MvPolynomial.X,
      ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', toInfinity_single_monomial,
      toInfinity_single_monomial]
    simp

/-- A complex whose basis elements are cancelled in pairs by the differential, with the exception of
one cycle in degree zero, has the homology of the three-sphere. -/
theorem isSphereHomology_of_pairs {S X Y : Type*} [Fintype Y] (e : X ⊕ Y ≃ S)
    {d : (S →₀ ZMod 2) →ₗ[ZMod 2] (S →₀ ZMod 2)} {gr : S → ℤ} {f : Y → X} (hf : f.Injective) {p : X}
    (hp : ∀ x, x = p ∨ ∃ y, f y = x) (hp' : ∀ y, f y ≠ p) (hX : ∀ x, d (single (e (.inl x)) 1) = 0)
    (hY : ∀ y, d (single (e (.inr y)) 1) = single (e (.inl (f y))) 1) (hgr : gr (e (.inl p)) = 0) :
    HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology d gr := by
  classical
  have hd (z : S →₀ ZMod 2) : d z (e (.inl p)) = 0 ∧
      ∀ y, d z (e (.inl (f y))) = z (e (.inr y)) ∧ d z (e (.inr y)) = 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => exact ⟨by simp [hv.1, hw.1], fun k => by simp [hv.2, hw.2]⟩
    | single q c =>
      obtain ⟨x | y, rfl⟩ := e.surjective q <;> rw [← smul_single_one, map_smul]
      · simp [hX]
      · simp [hY, hp', hf.eq_iff, Finsupp.single_apply]
  have hw (z : S →₀ ZMod 2) (hz : d z = 0) : ∃ w, d w =
      z - z (e (.inl p)) • single (e (.inl p)) 1 := by
    refine ⟨∑ y, single (e (.inr y)) (z (e (.inl (f y)))), Finsupp.ext fun q => ?_⟩
    obtain ⟨x | y, rfl⟩ := e.surjective q
    · obtain rfl | ⟨y, rfl⟩ := hp x
      · simp [(hd _).1]
      · simp [((hd _).2 y).1, Finsupp.finsetSum_apply, Finsupp.single_apply, (hp' y).symm]
    · have h := ((hd z).2 y).1
      rw [hz] at h
      simp [((hd _).2 y).2, ← h]
  refine ⟨single (e (.inl p)) 1, Finsupp.single_mem_supported _ _ hgr, hX p, ?_, fun z hz => ?_⟩
  · rintro ⟨w, hw⟩
    have h := (hd w).1
    rw [hw] at h
    simp at h
  · obtain ⟨w, hw⟩ := hw z hz
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) (z (e (.inl p))) with h | h
    · exact Or.inl ⟨w, by rw [hw, h, zero_smul, sub_zero]⟩
    · exact Or.inr ⟨w, by rw [hw, h, one_smul]⟩

/-- A line of the plane that meets the places of the generator `x` in one point, at `a x`, gives a
complex with the homology of the three-sphere if it contains, of the two arrows from each `bₖ`, the
one to the generator `f k`. -/
theorem isSphereHomology_line (n : ℕ) {S : Set (ℤ × ℤ)} (hS : S.OrdConnected)
    {a : Fin (n + 1) ⊕ Fin n → ℤ}
    (ha : ∀ x b, (x, b) ∈ (region (staircase n) S hS).basis ↔ b = a x) {f : Fin n → Fin (n + 1)}
    (hf : f.Injective) {p : Fin (n + 1)} (hp : ∀ x, x = p ∨ ∃ k, f k = x) (hp' : ∀ k, f k ≠ p)
    (hd : ∀ k y, (single (.inl k.castSucc, a (.inr k) - 1) 1 + single (.inl k.succ, a (.inr k)) 1 :
      (Fin (n + 1) ⊕ Fin n) × ℤ →₀ ZMod 2) (y, a y) = if y = .inl (f k) then 1 else 0)
    (hM : (staircase n).maslov (.inl p) + 2 * a (.inl p) = 0) :
    HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology (region (staircase n) S hS).differential
      (region (staircase n) S hS).grading := by
  have hs (x) (h : (x, a x) ∈ (region (staircase n) S hS).basis) (q) :
      (region (staircase n) S hS).differential (single ⟨(x, a x), h⟩ 1) q =
        infinityDifferential (stairδ n) (single (x, a x) 1) q.1 := projection_single _ _ _ _ _ _
  have hq (q : (region (staircase n) S hS).basis) : q.1 = (q.1.1, a q.1.1) :=
    Prod.ext rfl ((ha _ _).1 q.2)
  refine isSphereHomology_of_pairs (S := (region (staircase n) S hS).basis)
    ⟨fun x => ⟨(x, a x), (ha _ _).2 rfl⟩, fun q => q.1.1, fun _ => rfl,
      fun q => Subtype.ext (hq q).symm⟩ hf hp hp' (fun x => Finsupp.ext fun q => ?_)
    (fun k => Finsupp.ext fun q => ?_) hM
  · refine (hs _ _ q).trans ?_
    rw [infinityDifferential_staircase]
    rfl
  · refine (hs _ _ q).trans ?_
    rw [infinityDifferential_staircase, hq q]
    refine (hd k q.1.1).trans ?_
    classical
    rw [Finsupp.single_apply]
    refine if_congr ⟨fun h => Subtype.ext ?_, fun h => ?_⟩ rfl rfl
    · rw [hq q, h]
      rfl
    · exact (congrArg (fun q => q.1.1) h).symm

/-- The staircase has the homology of the three-sphere: the vertical arrows leave the generator of
the largest Alexander grading `n`. -/
theorem hasSphereHomology_staircase (n : ℕ) : (staircase n).HasSphereHomology 0 := by
  rw [hasSphereHomology_iff_isSphereHomology, funext fun _ => sub_zero _]
  refine isSphereHomology_line n _ (a := 0) (fun x b => Iff.rfl) (Fin.succ_injective n) (p := 0)
    (fun x => (Fin.eq_zero_or_eq_succ x).imp_right fun ⟨k, h⟩ => ⟨k, h.symm⟩) Fin.succ_ne_zero
    (fun k y => ?_) (by simp [staircase])
  simp [Finsupp.single_apply, eq_comm]

/-- The staircase has a flip equivalence: the horizontal arrows leave the generator of Alexander
grading `-n`. -/
theorem hasFlipEquivalence_staircase (n : ℕ) : HasFlipEquivalence (staircase n) := by
  refine exists_isFlipEquivalence _ (hasSphereHomology_staircase n) <|
    isSphereHomology_line n _ (a := fun x => -(staircase n).alexander x)
      (fun x b => eq_neg_iff_add_eq_zero.symm) (Fin.castSucc_injective n) (p := Fin.last n)
      (fun x => ?_) (fun k => (Fin.castSucc_lt_last k).ne) (fun k y => ?_) ?_
  · exact Fin.lastCases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) x
  · rw [Finsupp.add_apply, single_eq_of_ne (a := (Sum.inl k.succ, _)), add_zero, single_apply]
    · refine if_congr ⟨fun h => (congrArg Prod.fst h).symm, ?_⟩ rfl rfl
      rintro rfl
      simp [staircase]
    · intro h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      simp [staircase] at h
      omega
  · simp [staircase]
    ring

/-- One generator without differential has one flip equivalence up to homotopy, in whichever degree it
lies: such are the complexes of the unknots of the three-sphere and the Poincaré sphere. -/
theorem hasFlipEquivalence_one_generator (C : KnotComplex Unit) (hd : C.differential = 0)
    (hA : C.alexander = 0) : HasFlipEquivalence C :=
  ⟨_, (isCanonicalFlip_iff C _).2
    ⟨⟨_, hasSphereHomology_one_generator C hd⟩, isFlipEquivalence_of_alexander_eq_zero C hA⟩⟩

/-- The unknot has one flip equivalence, so one up to homotopy. -/
theorem hasFlipEquivalence_unknot : HasFlipEquivalence unknot :=
  hasFlipEquivalence_one_generator unknot rfl rfl

/-- No generators: there is one map, but it is not that of a knot in the three-sphere. -/
theorem not_hasFlipEquivalence_empty (C : KnotComplex Empty) : ¬ HasFlipEquivalence C :=
  fun ⟨_, _, _, _, _, _, _, hn, _⟩ => hn ⟨0, Subsingleton.elim _ _⟩

/-- The trefoil has one flip equivalence up to homotopy. -/
theorem hasFlipEquivalence_trefoil : HasFlipEquivalence trefoil :=
  ⟨_, (isCanonicalFlip_iff trefoil _).2 ⟨⟨0, hasSphereHomology_trefoil⟩, ⟨isHomotopyEquiv_trefoil⟩⟩⟩

/-- The chosen flip of the unknot is the identification of the two models. -/
theorem flipEquivalence_unknot (hC : HasFlipEquivalence unknot) :
    (flipEquivalence unknot hC).1 = flipU :=
  isHomotopyEquiv_unknot_unique (flipEquivalence unknot hC).2.1

end SphereHomology

/-- For the unknot `hₛ` is, for every `s`, the projection followed by `U ^ s`. -/
theorem horizontalMap_unknot (s : ℤ) (e : FlipEquivalence unknot) (a : ℤ)
    (hp : (((), a) : Unit × ℤ) ∈ (aComplex unknot s).basis) :
    (∀ h : (((), a - s) : Unit × ℤ) ∈ (bComplex unknot).basis,
        (horizontalMap unknot s e).1 (single ⟨((), a), hp⟩ 1) = single ⟨((), a - s), h⟩ 1) ∧
      (a < s → (horizontalMap unknot s e).1 (single ⟨((), a), hp⟩ 1) = 0) := by
  have he := isHomotopyEquiv_unknot_unique e.2.1
  have hs := horizontalMap_single unknot s e _ _ hp
  refine ⟨fun h => ?_, fun h => hs.2 (by simpa [unknot] using h)⟩
  rw [hs.1 ((Set.ext_iff.1 unknot_basis _).2 h), he]
  exact projection_single_eq _ _ _ _ _ h rfl

/-- For the unknot `h₁` sends `[x, 1]` to `[x, 0]`: multiplication by `U` lowers the level. -/
theorem horizontalMap_one (C : KnotComplex Unit) (hA : C.alexander = 0)
    (hM : C.maslov = 0) (hd : C.differential = 0) (e : FlipEquivalence C)
    (h : (((), 1) : Unit × ℤ) ∈ (aComplex C 1).basis)
    (h' : (((), 0) : Unit × ℤ) ∈ (bComplex C).basis) :
    (horizontalMap C 1 e).1 (single ⟨((), 1), h⟩ 1) ⟨((), 0), h'⟩ = 1 := by
  obtain rfl : C = unknot := by cases C; simp_all [unknot]
  exact (congrArg (· ⟨((), 0), h'⟩) ((horizontalMap_unknot 1 e 1 h).1 h')).trans single_eq_same

/-- For the unknot `v₁` sends `[x, 1]` to itself. -/
theorem verticalMap_one (C : KnotComplex Unit) (h : (((), 1) : Unit × ℤ) ∈ (aComplex C 1).basis)
    (h' : (((), 1) : Unit × ℤ) ∈ (bComplex C).basis) :
    (verticalMap C 1).1 (single ⟨((), 1), h⟩ 1) ⟨((), 1), h'⟩ = 1 := by
  rw [(verticalMap_single _ _ _).1 h', single_eq_same]

/-- For the unknot the map `h` out of the source copy `0` lands in the target copy `1`. -/
theorem coneDifferential_one (C : KnotComplex Unit) (hA : C.alexander = 0)
    (hM : C.maslov = 0) (hd : C.differential = 0) (e : FlipEquivalence C)
    (h : (((), 0) : Unit × ℤ) ∈ (aComplex C 0).basis)
    (h' : (((), 0) : Unit × ℤ) ∈ (bComplex C).basis) :
    coneDifferential C e id 1 (single (Sum.inl ⟨(0 : ℤ), ⟨((), 0), h⟩⟩) 1)
      (Sum.inr (1, ⟨((), 0), h'⟩)) = 1 := by
  obtain rfl : C = unknot := by cases C; simp_all [unknot]
  have hb : (((), (0 : ℤ) - 0) : Unit × ℤ) ∈ (bComplex unknot).basis := h'
  have hH := (horizontalMap_unknot 0 e 0 h).1 hb
  rw [coneDifferential_inl, Finsupp.add_apply, Finsupp.add_apply,
    mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; cases hq), zero_add]
  simp only [id_eq] at hH ⊢
  rw [hH, (verticalMap_single unknot 0 ⟨_, h⟩).1 h', mapDomain_single, mapDomain_single,
    single_eq_of_ne (fun e => Int.one_ne_zero (congrArg Prod.fst (Sum.inr.inj e))), zero_add]
  simp

/-- The bottom of the target copy `0` has degree `-1`. -/
theorem coneGrading_bottom_target (C : KnotComplex Unit) (hM : C.maslov = 0)
    (h : (((), 0) : Unit × ℤ) ∈ (bComplex C).basis) :
    coneGrading C id 1 (Sum.inr (0, ⟨((), 0), h⟩)) = -1 := by
  simp [coneGrading, infinityGrading, hM, coneShift_zero]

/-- For the step `2` the target copy `3` lies `2` above the copy `1`. -/
theorem coneGrading_step_two (C : KnotComplex Unit) (hM : C.maslov = 0)
    (h : (((), 0) : Unit × ℤ) ∈ (bComplex C).basis) :
    coneGrading C id 2 (Sum.inr (3, ⟨((), 0), h⟩)) = 1 := by
  simp [coneGrading, infinityGrading, hM]
  decide

/-- `U` sends `[x, 1]` to `[x, 0]` in every copy of `B⁺`. -/
theorem coneU_one (C : KnotComplex Unit) (h : (((), 1) : Unit × ℤ) ∈ (bComplex C).basis)
    (h' : (((), 0) : Unit × ℤ) ∈ (bComplex C).basis) :
    coneU C id (single (Sum.inr (0, ⟨((), 1), h⟩)) 1) (Sum.inr (0, ⟨((), 0), h'⟩)) = 1 := by
  rw [coneU_inr, show (bComplex C).U (single ⟨((), 1), h⟩ 1) = single ⟨((), 0), h'⟩ 1 from
    projection_single_eq _ _ _ _ _ h' (infinityShift_single _ _ _ _)]
  simp [mapDomain_single]

/-- The cone with the labels `i + m k` maps onto the part of the cone `X⁺(m)` with the labels
congruent to `i` modulo `m`. -/
theorem coneDifferential_congruent (C : KnotComplex G) (e : FlipEquivalence C) (i m : ℤ)
    (v : ConeBasis C (fun k => i + m * k) →₀ ZMod 2) :
    (coneDifferential C e (fun k => i + m * k) 1 v).mapDomain
        (Sum.map (fun b => ⟨i + m * b.1, b.2⟩) fun b => (i + m * b.1, b.2) :
          ConeBasis C (fun k => i + m * k) → ConeBasis C id) =
      coneDifferential C e id m (v.mapDomain
        (Sum.map (fun b => ⟨i + m * b.1, b.2⟩) fun b => (i + m * b.1, b.2) :
          ConeBasis C (fun k => i + m * k) → ConeBasis C id)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, mapDomain_add, hu, hw]
  | single b c =>
    rw [mapDomain_single]
    rcases b with ⟨k, p⟩ | ⟨k, p⟩
    · simp only [coneDifferential, linearCombination_single, Sum.map_inl, Sum.elim_inl,
        mapDomain_smul, mapDomain_add, coneInclA, coneInclB, lmapDomain_apply]
      simp only [← mapDomain_comp, Function.comp_def, Sum.map_inl, Sum.map_inr, id_eq]
      rw [show i + m * (k + 1) = i + m * k + m by ring]
    · simp only [coneDifferential, linearCombination_single, Sum.map_inr, Sum.elim_inr,
        mapDomain_smul, coneInclB, lmapDomain_apply]
      simp only [← mapDomain_comp, Function.comp_def, Sum.map_inr]

/-- For `s` at least every Alexander grading `vₛ` is bijective. -/
theorem verticalMap_bijective (C : KnotComplex G) (s : ℤ) (h : ∀ x, C.alexander x ≤ s) :
    Function.Bijective (verticalMap C s).1 := by
  have he := aRegion_of_le C s h
  exact Function.bijective_iff_has_inverse.2 ⟨projection LinearMap.id _ _,
    LinearMap.congr_fun (projection_id_comp he), LinearMap.congr_fun (projection_id_comp he.symm)⟩

/-- For `s` at most every Alexander grading the first two steps of `hₛ`, the projection onto
`C{j ≥ s}` and `U ^ s`, form an isomorphism of complexes onto `C{j ≥ 0}`. -/
theorem projection_shift_bijective (C : KnotComplex G) (s : ℤ) (h : ∀ x, s ≤ C.alexander x) :
    Function.Bijective (projection (infinityShift G s) (aComplex C s).basis
      (bComplex' C).basis) := by
  have hmem : ∀ (x : G) (a : ℤ),
      (x, a - s) ∈ (bComplex' C).basis ↔ (x, a) ∈ (aComplex C s).basis := fun x a => by
    rw [aRegion_of_ge C s h, mem_regionBasis_iff, mem_bRegion'_iff]
    omega
  have hback : ∀ (x : G) (a : ℤ), (x, a) ∈ (bComplex' C).basis →
      (x, a + s) ∈ (aComplex C s).basis := fun x a ha => by
    rw [← hmem, add_sub_cancel_right]; exact ha
  have hl : projection (infinityShift G (-s)) (bComplex' C).basis (aComplex C s).basis ∘ₗ
      projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis = LinearMap.id :=
    Finsupp.lhom_ext fun ⟨⟨x, a⟩, hp⟩ c => by
      rw [← smul_single_one _ c, map_smul, map_smul]
      refine congrArg (c • ·) ?_
      rw [LinearMap.comp_apply,
        projection_single_eq _ _ _ _ (x, a - s) ((hmem x a).2 hp) (infinityShift_single _ _ _ _),
        projection_single_eq _ _ _ _ (x, a) hp (by simp [infinityShift_single]), LinearMap.id_apply]
  have hr : projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis ∘ₗ
      projection (infinityShift G (-s)) (bComplex' C).basis (aComplex C s).basis = LinearMap.id :=
    Finsupp.lhom_ext fun ⟨⟨x, a⟩, hp⟩ c => by
      rw [← smul_single_one _ c, map_smul, map_smul]
      refine congrArg (c • ·) ?_
      rw [LinearMap.comp_apply,
        projection_single_eq _ _ _ _ (x, a + s) (hback x a hp) (by simp [infinityShift_single]),
        projection_single_eq _ _ _ _ (x, a) hp (by simp [infinityShift_single]), LinearMap.id_apply]
  exact Function.bijective_iff_has_inverse.2 ⟨projection (infinityShift G (-s)) _ _,
    LinearMap.congr_fun hl, LinearMap.congr_fun hr⟩

/-- So then `hₛ` is bijective whenever the flip equivalence is, as for the unknot. -/
theorem horizontalMap_bijective (C : KnotComplex G) (s : ℤ) (h : ∀ x, s ≤ C.alexander x)
    {e : FlipEquivalence C} (hb : Function.Bijective e.1) :
    Function.Bijective (horizontalMap C s e).1 :=
  hb.comp (projection_shift_bijective C s h)

/-- The exchange of the outer generators of the trefoil is bijective. -/
theorem trefoilFlip_bijective : Function.Bijective
    (projection swapMap (bComplex' trefoil).basis (bComplex trefoil).basis) := by
  have key : ∀ {P Q : Set (Fin 3 × ℤ)}, (∀ p, swapT p ∈ Q ↔ p ∈ P) →
      projection swapMap Q P ∘ₗ projection swapMap P Q = LinearMap.id := fun {P Q} h =>
    Finsupp.lhom_ext fun p c => by
      rw [← smul_single_one p c, map_smul, map_smul]
      refine congrArg (c • ·) ?_
      rw [LinearMap.comp_apply,
        projection_single_eq swapMap P Q p (swapT p.1) ((h _).2 p.2) (by simp [swapMap]),
        projection_single_eq swapMap Q P _ p.1 p.2 (by simp [swapMap, swapT_swapT]),
        LinearMap.id_apply]
  exact Function.bijective_iff_has_inverse.2 ⟨projection swapMap _ _,
    LinearMap.congr_fun (key fun p => (swapT_region p).1),
    LinearMap.congr_fun (key fun p => (swapT_region p).2)⟩

/-- With `s l = σ + l N` the target copy `l` is shifted by `2 l σ + N l (l - 1)`. -/
theorem coneGrading_congruent (C : KnotComplex G) (σ N l : ℤ) (x : G) (a : ℤ)
    (h : (x, a) ∈ (bComplex C).basis) :
    coneGrading C (fun j => σ + N * j) 1 (Sum.inr (l, ⟨(x, a), h⟩)) =
      C.maslov x + 2 * a + (2 * l * σ + N * l * (l - 1)) - 1 := by
  simp [coneGrading, infinityGrading, coneShift_linear]

/-- The two explicit gradings of the source: on `X⁺(n)` for `n > 0` the elements of degree `d` of
the copy of `B⁺` labelled `σ + l n`, for `0 ≤ σ < n`, get `d + 2 l σ + n l (l - 1) - 1`; on
`X⁺(-n)` those of the copy labelled `-(σ + l n)` get `d - 2 l σ - n l (l - 1)`. -/
theorem coneGrading_source_integer (C : KnotComplex G) (σ n l : ℤ) (h0 : 0 ≤ σ) (h1 : σ < n)
    (x : G) (a : ℤ) (h : (x, a) ∈ (bComplex C).basis) :
    coneGrading C id n (Sum.inr (σ + n * l, ⟨(x, a), h⟩)) =
        C.maslov x + 2 * a + (2 * l * σ + n * l * (l - 1) - 1) ∧
      coneGrading C id (-n) (Sum.inr (-(σ + l * n), ⟨(x, a), h⟩)) =
        C.maslov x + 2 * a + (-2 * l * σ - n * l * (l - 1)) := by
  have hp : σ.fdiv n = 0 := Int.fdiv_eq_zero_of_lt h0 h1
  have hm : (-σ).fdiv (-n) = 0 := by rw [Int.neg_fdiv_neg, hp]
  have hn : (n : ℤ) ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · simp only [coneGrading, Sum.elim_inr, infinityGrading, coneShift_integer σ n l hn hp,
      if_neg (show ¬ n < 0 by omega)]
    ring
  · rw [show -(σ + l * n) = -σ + -n * l by ring]
    simp only [coneGrading, Sum.elim_inr, infinityGrading,
      coneShift_integer (-σ) (-n) l (neg_ne_zero.2 hn) hm, if_pos (show -n < 0 by omega)]
    ring

/-- Values on the trefoil with coefficient one. -/
theorem coneGrading_trefoil (h : ((0 : Fin 3), (-1 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (hB : ((0 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis) :
    coneGrading trefoil id 1 (Sum.inl ⟨0, ⟨_, h⟩⟩) = -2 ∧
      coneGrading trefoil id 1 (Sum.inr (0, ⟨_, hB⟩)) = -1 ∧
      coneGrading trefoil id 1 (Sum.inr (2, ⟨_, hB⟩)) = 1 := by
  simp [coneGrading, infinityGrading, coneShift_zero, trefoil, MT]
  decide

/-- A functional that vanishes on the image of the differential of the trefoil. -/
theorem trefoil_boundary {S : Set (Fin 3 × ℤ)} (b : ℤ) (h0 : ((0 : Fin 3), b - 1) ∈ S)
    (h2 : ((2 : Fin 3), b) ∈ S) (w : S →₀ ZMod 2) :
    projection (infinityDifferential δT) S S w ⟨_, h0⟩ +
      projection (infinityDifferential δT) S S w ⟨_, h2⟩ = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply]; linear_combination hu + hv
  | single p c =>
    rw [projection_single, projection_single,
      show single p.1 c = c • single p.1 (1 : ZMod 2) by simp, map_smul]
    obtain ⟨⟨x, a⟩, hp⟩ := p
    simp only [Finsupp.smul_apply, smul_eq_mul, ← mul_add]
    have hzero : ∀ y : Fin 3, y ≠ 1 → infinityDifferential δT (single (y, a) 1) = 0 := fun y hy =>
        by
      simp [infinityDifferential, δT, hy]
    rcases eq_or_ne x 1 with rfl | hx
    · simp only [(infinityDifferential_trefoil a).1, Finsupp.add_apply]
      rcases eq_or_ne a b with rfl | hab
      · simp [show (1 : ZMod 2) + 1 = 0 from rfl]
      · simp [hab]
    · simp [hzero x hx]

/-- On the trefoil `v₀` is multiplication by `U` on homology: the bottom class of `A⁺₀`, that of
`[x₀, -1]`, goes to zero, and the class one step above it, that of `[x₀, 0]`, goes to the bottom
class of `B⁺`. -/
theorem verticalMap_trefoil (h : ((0 : Fin 3), (-1 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (h0 : ((0 : Fin 3), (0 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (hB : ((0 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis) :
    (∀ w, (aComplex trefoil 0).differential w ≠ single ⟨_, h⟩ 1) ∧
      (verticalMap trefoil 0).1 (single ⟨_, h⟩ 1) = 0 ∧
      (verticalMap trefoil 0).1 (single ⟨_, h0⟩ 1) = single ⟨_, hB⟩ 1 ∧
      ∀ w, (bComplex trefoil).differential w ≠ single ⟨_, hB⟩ 1 := by
  refine ⟨fun w hw => ?_,
    (verticalMap_single _ _ _).2 (by simp [mem_regionBasis_iff, mem_bRegion_iff]),
    (verticalMap_single _ _ _).1 hB, fun w hw => ?_⟩
  · have := trefoil_boundary (S := regionBasis AT (aRegion 0)) 0 h (aRegion_trefoil.2.2.1) w
    have hw' : projection (infinityDifferential δT) (regionBasis AT (aRegion 0))
        (regionBasis AT (aRegion 0)) w = single (⟨_, h⟩ : regionBasis AT (aRegion 0)) 1 := hw
    rw [hw'] at this
    simp only [zero_sub, single_eq_same] at this
    rw [single_eq_of_ne (fun e => by simpa using congrArg Subtype.val e)] at this
    simp at this
  · have := trefoil_boundary (S := regionBasis AT bRegion) 1 hB
      (by simp [mem_regionBasis_iff, mem_bRegion_iff, AT]) w
    have hw' : projection (infinityDifferential δT) (regionBasis AT bRegion)
        (regionBasis AT bRegion) w = single (⟨_, hB⟩ : regionBasis AT bRegion) 1 := hw
    rw [hw'] at this
    simp only [sub_self, single_eq_same] at this
    rw [single_eq_of_ne (fun e => by simpa using congrArg Subtype.val e)] at this
    simp at this

/-- On the trefoil `h₀` does on homology what `v₀` does with the two classes exchanged: whichever
flip is chosen, `[x₂, 1]` goes to the bottom class `[x₀, 0]` of `B⁺`, which is no boundary, and
`[x₀, -1]` to a boundary. -/
theorem horizontalMap_trefoil (e : FlipEquivalence trefoil)
    (h : ((0 : Fin 3), (-1 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (h2 : ((2 : Fin 3), (1 : ℤ)) ∈ (aComplex trefoil 0).basis)
    (hB : ((0 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis) :
    (horizontalMap trefoil 0 e).1 (single ⟨_, h2⟩ 1) + single ⟨_, hB⟩ 1 ∈
        LinearMap.range (bComplex trefoil).differential ∧
      (horizontalMap trefoil 0 e).1 (single ⟨_, h⟩ 1) ∈
        LinearMap.range (bComplex trefoil).differential := by
  obtain ⟨H, -, -, hH⟩ := isHomotopic_flip hasSphereHomology_trefoil e ⟨_, ⟨isHomotopyEquiv_trefoil⟩⟩
  have cyc : ∀ (x : Fin 3) (a : ℤ) (hx : (x, a) ∈ (bComplex' trefoil).basis), x ≠ 1 →
      (bComplex' trefoil).differential (single ⟨(x, a), hx⟩ 1) = 0 := fun x a hx hne => by
    refine Finsupp.ext fun q => ?_
    show projection (infinityDifferential δT) _ _ (single _ 1) q = 0
    rw [projection_apply_single, infinityDifferential_single]
    have hd : δT (single x 1) = 0 := by fin_cases x <;> simp_all [δT]
    simp [hd]
  have key : ∀ z, (bComplex' trefoil).differential z = 0 →
      e.1 z + projection swapMap _ _ z ∈
        LinearMap.range (bComplex trefoil).differential := fun z hz => by
    refine ⟨H z, ?_⟩
    have := LinearMap.congr_fun hH z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, zero_add] at this
    exact this.symm
  constructor
  · have hz : ((2 : Fin 3), (1 : ℤ) - 0) ∈ (bComplex' trefoil).basis := by
      simp [mem_regionBasis_iff, mem_bRegion'_iff, trefoil, AT]
    have hs : projection swapMap _ _ (single ⟨_, hz⟩ 1) = single ⟨_, hB⟩ 1 :=
      projection_single_eq _ _ _ _ _ hB (by simp [swapMap, swapT, AT])
    rw [(horizontalMap_single _ _ e _ _ h2).1 hz, ← hs]
    exact key _ (cyc _ _ hz (by decide))
  · have hz : ((0 : Fin 3), (-1 : ℤ) - 0) ∈ (bComplex' trefoil).basis := by
      simp [mem_regionBasis_iff, mem_bRegion'_iff, trefoil, AT]
    have h1 : ((1 : Fin 3), (0 : ℤ)) ∈ (bComplex' trefoil).basis := by
      simp [mem_regionBasis_iff, mem_bRegion'_iff, trefoil, AT]
    rw [(horizontalMap_single _ _ e _ _ h).1 hz]
    refine ⟨e.1 (single ⟨_, h1⟩ 1), ?_⟩
    rw [chainMap_differential e.2.1.1]
    congr 1
    refine Finsupp.ext fun q => ?_
    show projection (infinityDifferential δT) _ _ (single _ 1) q = _
    rw [projection_apply_single, (infinityDifferential_trefoil 0).1, Finsupp.add_apply]
    have h2' : ((2 : Fin 3), (0 : ℤ)) ∉ (bComplex' trefoil).basis := by
      simp [mem_regionBasis_iff, mem_bRegion'_iff, trefoil, AT]
    rw [single_eq_of_ne (show q.1 ≠ ((2 : Fin 3), (0 : ℤ)) from fun e => h2' (e ▸ q.2)), add_zero]
    exact single_apply_left Subtype.val_injective (⟨_, hz⟩ : (bComplex' trefoil).basis) q 1

/-- The quotient is given back: dropping the basis elements outside a region closed upwards is a
surjection of the full complex onto `C{S}` that commutes with the differential and with `U`, and its
kernel is the span of the basis elements outside the region, a subcomplex. -/
theorem region_isQuotient (C : KnotComplex G) (S : Set (ℤ × ℤ)) (hS : IsUpperSet S) :
    let P := region C S hS.ordConnected
    Function.Surjective (lsubtypeDomain (R := ZMod 2) (M := ZMod 2) P.basis) ∧
      P.differential ∘ₗ lsubtypeDomain P.basis =
        lsubtypeDomain P.basis ∘ₗ infinityDifferential C.differential ∧
      P.U ∘ₗ lsubtypeDomain P.basis = lsubtypeDomain P.basis ∘ₗ infinityShift G 1 ∧
      LinearMap.ker (lsubtypeDomain (R := ZMod 2) (M := ZMod 2) P.basis) =
        Finsupp.supported (ZMod 2) (ZMod 2) P.basisᶜ := by
  intro P
  classical
  have hval : ∀ v : P.basis →₀ ZMod 2,
      lsubtypeDomain (R := ZMod 2) P.basis (v.mapDomain Subtype.val) = v :=
    fun v => Finsupp.ext fun q => mapDomain_apply Subtype.val_injective v q
  have hout : ∀ (f : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)),
      (∀ p ∉ P.basis, ∀ r ∈ P.basis, f (single p 1) r = 0) →
      projection f P.basis P.basis ∘ₗ lsubtypeDomain P.basis = lsubtypeDomain P.basis ∘ₗ f := by
    intro f hf
    refine Finsupp.lhom_ext fun p c => ?_
    rw [← smul_single_one p c, map_smul, map_smul]
    refine congrArg (c • ·) (Finsupp.ext fun r => ?_)
    by_cases hp : p ∈ P.basis
    · have : lsubtypeDomain (R := ZMod 2) P.basis (single p (1 : ZMod 2)) = single ⟨p, hp⟩ 1 :=
        Finsupp.ext fun q => single_apply_left Subtype.val_injective ⟨p, hp⟩ q 1
      rw [LinearMap.comp_apply, this, projection_single]
      rfl
    · have : lsubtypeDomain (R := ZMod 2) P.basis (single p (1 : ZMod 2)) = 0 :=
        Finsupp.ext fun q => single_eq_of_ne fun h : q.1 = p => hp (h ▸ q.2)
      rw [LinearMap.comp_apply, this, map_zero, LinearMap.comp_apply]
      exact (hf p hp r.1 r.2).symm
  refine ⟨fun v => ⟨_, hval v⟩, hout _ fun p hp r hr => ?_, hout _ fun p hp r hr => ?_, ?_⟩
  · by_contra h
    exact hp (hS (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1 hr)
  · by_contra h
    exact hp (hS (level_le_of_infinityShift_ne_zero C.alexander h) hr)
  · ext v
    rw [LinearMap.mem_ker, Finsupp.mem_supported']
    exact ⟨fun h p hp => Finsupp.ext_iff.1 h ⟨p, not_not.1 hp⟩,
      fun h => Finsupp.ext fun q => h q.1 (not_not.2 q.2)⟩

section Flip

variable {P Q R : GradedUComplex (G × ℤ)}

theorem add_self_eq_zero {α : Type*} (x : α →₀ ZMod 2) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem isHomogeneous_comp {α β γ : Type*} {a : α → ℤ} {b : β → ℤ} {c : γ → ℤ} {m n k : ℤ}
    {f : (β →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2)} {g : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    (hf : IsHomogeneous b c n f) (hg : IsHomogeneous a b m g) (h : m + n = k) :
    IsHomogeneous a c k (f ∘ₗ g) := by
  classical
  intro p r hr
  rw [LinearMap.comp_apply, ← Finsupp.sum_single (g (single p 1)), map_finsuppSum] at hr
  obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hr)
  rw [← smul_single_one q, map_smul] at hr
  have := hf q r (Finsupp.support_smul hr)
  have := hg p q hq
  omega

theorem isHomogeneous_add {α β : Type*} {a : α → ℤ} {b : β → ℤ} {m : ℤ}
    {f g : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)}
    (hf : IsHomogeneous a b m f) (hg : IsHomogeneous a b m g) : IsHomogeneous a b m (f + g) := by
  classical
  intro p q hq
  rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
  exacts [hf p q h, hg p q h]

theorem IsHomotopic.symm {c : ℤ} {f g : P.Chain →ₗ[ZMod 2] Q.Chain}
    (h : IsHomotopic P Q c f g) : IsHomotopic P Q c g f := by
  obtain ⟨H, hU, hd, he⟩ := h
  exact ⟨H, hU, hd, by rw [add_comm, he]⟩

theorem IsHomotopic.trans {c : ℤ} {f g k : P.Chain →ₗ[ZMod 2] Q.Chain}
    (h : IsHomotopic P Q c f g) (h' : IsHomotopic P Q c g k) : IsHomotopic P Q c f k := by
  obtain ⟨H, hU, hd, he⟩ := h
  obtain ⟨H', hU', hd', he'⟩ := h'
  refine ⟨H + H', by rw [LinearMap.add_comp, hU, hU', LinearMap.comp_add],
    isHomogeneous_add hd hd', LinearMap.ext fun x => ?_⟩
  have e := LinearMap.congr_fun he x
  have e' := LinearMap.congr_fun he' x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add] at e e' ⊢
  calc f x + k x = (f x + g x) + (g x + k x) := by
        rw [add_assoc, ← add_assoc (g x), add_self_eq_zero, zero_add]
    _ = _ := by rw [e, e']; abel

theorem IsHomotopic.comp_left {f g : P.Chain →ₗ[ZMod 2] Q.Chain} {k : Q.Chain →ₗ[ZMod 2] R.Chain}
    (h : IsHomotopic P Q 0 f g) (hk : IsGradedChainMap Q R 0 k) :
    IsHomotopic P R 0 (k ∘ₗ f) (k ∘ₗ g) := by
  obtain ⟨H, hU, hd, he⟩ := h
  refine ⟨k ∘ₗ H, ?_, isHomogeneous_comp hk.2.2 hd (by ring), ?_⟩
  · rw [LinearMap.comp_assoc, hU, ← LinearMap.comp_assoc, hk.2.1, LinearMap.comp_assoc]
  · rw [← LinearMap.comp_add, he, LinearMap.comp_add, ← LinearMap.comp_assoc _ Q.differential,
      hk.1, LinearMap.comp_assoc, LinearMap.comp_assoc]

theorem IsHomotopic.comp_right {f g : Q.Chain →ₗ[ZMod 2] R.Chain} {k : P.Chain →ₗ[ZMod 2] Q.Chain}
    (h : IsHomotopic Q R 0 f g) (hk : IsGradedChainMap P Q 0 k) :
    IsHomotopic P R 0 (f ∘ₗ k) (g ∘ₗ k) := by
  obtain ⟨H, hU, hd, he⟩ := h
  refine ⟨H ∘ₗ k, ?_, isHomogeneous_comp hd hk.2.2 (by ring), ?_⟩
  · rw [LinearMap.comp_assoc, hk.2.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc]
  · rw [← LinearMap.add_comp, he, LinearMap.add_comp, LinearMap.comp_assoc, ← hk.1,
      LinearMap.comp_assoc, LinearMap.comp_assoc]

variable (C : KnotComplex G)

theorem bComplex_U_apply (v : (bComplex C).Chain) (x : G) (a : ℤ)
    (h : (x, a) ∈ (bComplex C).basis) (h' : (x, a + 1) ∈ (bComplex C).basis) :
    (bComplex C).U v ⟨(x, a), h⟩ = v ⟨(x, a + 1), h'⟩ := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, Finsupp.add_apply, hu, hw]
  | single p c =>
    obtain ⟨⟨y, b⟩, hp⟩ := p
    show projection (infinityShift G 1) _ _ (single ⟨(y, b), hp⟩ c) ⟨(x, a), h⟩ = _
    rw [projection_single, infinityShift_single]
    simp only [Finsupp.single_apply, Subtype.mk.injEq, Prod.mk.injEq, sub_eq_iff_eq_add]

theorem bComplex_U_surjective (v : (bComplex C).Chain) : ∃ w, (bComplex C).U w = v := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u w hu hw =>
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨w', rfl⟩ := hw
    exact ⟨u' + w', map_add _ _ _⟩
  | single p c =>
    obtain ⟨⟨x, a⟩, hp⟩ := p
    have h : (x, a + 1) ∈ (bComplex C).basis :=
      le_trans (show (0 : ℤ) ≤ a from hp) (Int.le_add_one le_rfl)
    refine ⟨single ⟨(x, a + 1), h⟩ c, ?_⟩
    rw [← smul_single_one _ c, map_smul, ← smul_single_one (⟨(x, a), hp⟩ : (bComplex C).basis) c]
    exact congrArg (c • ·) (projection_single_eq _ _ _ _ _ hp (by simp [infinityShift_single]))

theorem char_two_swap {α : Type*} {a b u w : α →₀ ZMod 2} (h : a + b = u + w) :
    u + a = b + w := by
  have hw : w = u + (a + b) := by rw [h, ← add_assoc, add_self_eq_zero, zero_add]
  rw [hw, add_comm a b, add_left_comm u, ← add_assoc b b, add_self_eq_zero, zero_add]

theorem rearrange {α : Type*} [AddCommMonoid α] {A V u a b w : α} (h : u + a = b + w) :
    A + u + V + a = A + V + b + w := by
  rw [add_right_comm A u V, add_assoc (A + V), h, add_assoc (A + V)]

variable {C} {e₁ e₂ : FlipEquivalence C} (he : IsHomotopic (bComplex' C) (bComplex C) 0 e₁.1 e₂.1)

include he

/-- Homotopic flip equivalences give homotopic maps `hₛ`. -/
theorem horizontalMap_isHomotopic (s : ℤ) :
    IsHomotopic (aComplex C s) (bComplex C) (-(2 * s))
      (horizontalMap C s e₁).1 (horizontalMap C s e₂).1 := by
  obtain ⟨H, hU, hd, hH⟩ := he
  have hP := isGradedChainMap_projection_shift C s
  refine ⟨H ∘ₗ projection (infinityShift G s) _ _, ?_,
    isHomogeneous_comp hd hP.2.2 (by ring), ?_⟩
  · rw [LinearMap.comp_assoc, hP.2.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc]
  · rw [horizontalMap, horizontalMap, ← LinearMap.add_comp, hH, LinearMap.add_comp,
      LinearMap.comp_assoc, ← hP.1, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- Homotopic flip equivalences give isomorphic cones: an automorphism of the span of the basis
carries the differential of the cone with one to that of the cone with the other, commutes with `U`
and keeps the grading. -/
theorem coneDifferential_flip_harmless (s : ℤ → ℤ) (step : ℤ) :
    ∃ Φ : (ConeBasis C s →₀ ZMod 2) ≃ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2),
      Φ.toLinearMap ∘ₗ coneDifferential C e₁ s step =
          coneDifferential C e₂ s step ∘ₗ Φ.toLinearMap ∧
      Φ.toLinearMap ∘ₗ coneU C s = coneU C s ∘ₗ Φ.toLinearMap ∧
      (step ≠ 0 →
        IsHomogeneous (coneGrading C s step) (coneGrading C s step) 0 Φ.toLinearMap) := by
  classical
  choose K hKU hKd hK using fun n => horizontalMap_isHomotopic he (s n)
  let Φ : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
    linearCombination (ZMod 2) <| Sum.elim
      (fun p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n)) =>
        coneInclA C s p.1 (single p.2 1) + coneInclB C s (p.1 + step) (K p.1 (single p.2 1)))
      fun p : ℤ × regionBasis C.alexander bRegion => coneInclB C s p.1 (single p.2 1)
  have hA : ∀ n v, Φ (coneInclA C s n v) =
      coneInclA C s n v + coneInclB C s (n + step) (K n v) := fun n v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add u w hu hw => simp only [map_add, hu, hw]; abel
    | single p c =>
      rw [← smul_single_one p c]
      simp only [map_smul, ← smul_add]
      refine congrArg (c • ·) ?_
      simp [Φ, coneInclA]
  have hB : ∀ n v, Φ (coneInclB C s n v) = coneInclB C s n v := fun n v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p c =>
      rw [← smul_single_one p c]
      simp only [map_smul]
      refine congrArg (c • ·) ?_
      simp [Φ, coneInclB]
  have ext_cone : ∀ f g : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2),
      (∀ n v, f (coneInclA C s n v) = g (coneInclA C s n v)) →
      (∀ n v, f (coneInclB C s n v) = g (coneInclB C s n v)) → f = g := fun f g h h' => by
    refine Finsupp.lhom_ext fun b c => ?_
    rcases b with ⟨n, p⟩ | ⟨n, p⟩
    · simpa [coneInclA] using h n (single p c)
    · simpa [coneInclB] using h' n (single p c)
  have hinv : Φ ∘ₗ Φ = LinearMap.id := ext_cone _ _
    (fun n v => by
      rw [LinearMap.comp_apply, hA, map_add, hA, hB, add_assoc, add_self_eq_zero, add_zero,
        LinearMap.id_apply])
    fun n v => by rw [LinearMap.comp_apply, hB, hB, LinearMap.id_apply]
  refine ⟨LinearEquiv.ofLinearMap Φ Φ hinv hinv, ext_cone _ _ (fun n v => ?_) (fun n v => ?_),
    ext_cone _ _ (fun n v => ?_) (fun n v => ?_), fun hstep b r hr => ?_⟩
  · simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.comp_apply, coneDifferential_inclA,
      map_add, hA, hB, coneDifferential_inclB]
    refine rearrange ?_
    rw [← map_add, ← map_add]
    exact congrArg _ (char_two_swap (LinearMap.congr_fun (hK n) v))
  · simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.comp_apply, coneDifferential_inclB,
      hB]
  · simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.comp_apply, coneU_inclA, map_add,
      hA, coneU_inclB]
    exact congrArg (_ + coneInclB C s _ ·) (LinearMap.congr_fun (hKU n) v)
  · simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.comp_apply, coneU_inclB, hB]
  · simp only [LinearEquiv.toLinearMap_ofLinearMap] at hr
    rcases b with ⟨n, p⟩ | ⟨n, p⟩
    · rw [show single (Sum.inl ⟨n, p⟩ : ConeBasis C s) (1 : ZMod 2) =
        coneInclA C s n (single p 1) by simp [coneInclA], hA] at hr
      rcases Finset.mem_union.1 (Finsupp.support_add hr) with hr | hr
      · simp only [coneInclA, lmapDomain_apply, mapDomain_single] at hr
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hr), add_zero]
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
        have := hKd n p q hq
        simp only [coneGrading, Sum.elim_inl, Sum.elim_inr, coneShift_add_step s hstep] at this ⊢
        omega
    · rw [show single (Sum.inr (n, p) : ConeBasis C s) (1 : ZMod 2) =
        coneInclB C s n (single p 1) by simp [coneInclB], hB] at hr
      simp only [coneInclB, lmapDomain_apply, mapDomain_single] at hr
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hr), add_zero]

omit he

open scoped Manifold in
/-- The cone of the sources is given back: for the complex of a diagram of a knot in the
three-sphere the cone with the equivalence that Heegaard moves induce, or with any other, is
isomorphic to the cone with a given one. -/
theorem coneDifferential_of_isKnotComplex
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
    {J : D.StructurePath} {C : KnotComplex D.Generator} (hC : IsKnotComplex K D z J C)
    (e₁ e₂ : FlipEquivalence C) (s : ℤ → ℤ) {step : ℤ} (hstep : step ≠ 0) :
    ∃ Φ : (ConeBasis C s →₀ ZMod 2) ≃ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2),
      Φ.toLinearMap ∘ₗ coneDifferential C e₁ s step =
          coneDifferential C e₂ s step ∘ₗ Φ.toLinearMap ∧
      Φ.toLinearMap ∘ₗ coneU C s = coneU C s ∘ₗ Φ.toLinearMap ∧
      IsHomogeneous (coneGrading C s step) (coneGrading C s step) 0 Φ.toLinearMap :=
  (coneDifferential_flip_harmless
    (isHomotopic_flip (hasSphereHomology_of_isKnotComplex hC).1 e₁ e₂) s step).imp
      fun _ h => ⟨h.1, h.2.1, h.2.2 hstep⟩

/-- The terms of the image of a chain come from terms of the chain. -/
private theorem exists_grading_eq {α β : Type*} {a : α → ℤ} {b : β → ℤ} {k : ℤ}
    {f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} (hf : IsHomogeneous a b k f) {z : α →₀ ZMod 2}
    {q : β} (hq : q ∈ (f z).support) : ∃ p ∈ z.support, b q = a p + k := by
  classical
  rw [← Finsupp.sum_single z, map_finsuppSum] at hq
  obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hq)
  rw [← smul_single_one p, map_smul] at hq
  have := hf p q (Finsupp.support_smul hq)
  exact ⟨p, hp, by omega⟩

/-- A map with a left inverse up to homotopy is injective on homology. -/
private theorem exists_of_isHomotopic {c : ℤ} {f : P.Chain →ₗ[ZMod 2] Q.Chain}
    {g : Q.Chain →ₗ[ZMod 2] P.Chain} (hg : IsGradedChainMap Q P c g)
    (h : IsHomotopic P P 0 (g ∘ₗ f) LinearMap.id) {z : P.Chain} (hz : P.differential z = 0)
    (hw : ∃ w, Q.differential w = f z) : ∃ w, P.differential w = z := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨H, -, -, hH⟩ := h
  refine ⟨g w + H z, ?_⟩
  have := LinearMap.congr_fun hH z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero,
    zero_add] at this
  rw [map_add, chainMap_differential hg, hw, ← this, ← add_assoc, add_self_eq_zero, zero_add]

/-- A complex that is bounded below is acyclic when a map that lowers the degree is injective on its
homology. -/
private theorem exists_differential_eq {m k : ℤ} (hm : ∀ p, m ≤ P.grading p) (hk : k < 0)
    {f : P.Chain →ₗ[ZMod 2] P.Chain} (hf : IsHomogeneous P.grading P.grading k f)
    (hc : ∀ z, P.differential z = 0 → P.differential (f z) = 0)
    (h : ∀ z, P.differential z = 0 → (∃ w, P.differential w = f z) → ∃ w, P.differential w = z)
    (z : P.Chain) (hz : P.differential z = 0) : ∃ w, P.differential w = z := by
  have key : ∀ (n : ℕ) (z : P.Chain), P.differential z = 0 →
      (∀ p ∈ z.support, P.grading p < m + n) → ∃ w, P.differential w = z := by
    intro n
    induction n with
    | zero =>
      intro z _ h0
      refine ⟨0, (map_zero _).trans (Finsupp.ext fun p => ?_)⟩
      by_contra hp
      have h1 := h0 p (Finsupp.mem_support_iff.2 fun h => hp h.symm)
      have h2 := hm p
      omega
    | succ n ih =>
      intro z hz hd
      refine h z hz (ih (f z) (hc z hz) fun q hq => ?_)
      obtain ⟨p, hp, hpq⟩ := exists_grading_eq hf hq
      have := hd p hp
      omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p ∈ z.support, (P.grading p - m).toNat ≤ n :=
    ⟨_, fun p hp => Finset.le_sup (f := fun p => (P.grading p - m).toNat) hp⟩
  refine key (n + 1) z hz fun p hp => ?_
  have := hn p hp
  omega

/-- When the column has the homology of the three-sphere, `B⁺` is not acyclic. -/
private theorem not_acyclic {d : ℤ} (h : C.HasSphereHomology d) :
    ¬ ∀ z, (bComplex C).differential z = 0 → ∃ w, (bComplex C).differential w = z := by
  classical
  intro hac
  obtain ⟨c, -, hc, hn, -⟩ := h
  have hsub (p : (hatComplex C).basis) : p.1 ∈ (bComplex C).basis :=
    show (0 : ℤ) ≤ p.1.2 from ((mem_hatComplex_iff C p.1).1 p.2).ge
  obtain ⟨ι, hι⟩ : ∃ ι : (hatComplex C).basis → (bComplex C).basis, ∀ p, (ι p).1 = p.1 :=
    ⟨fun p => ⟨p.1, hsub p⟩, fun _ => rfl⟩
  have hinj : Function.Injective ι := fun p q h => Subtype.ext (by rw [← hι p, h, hι q])
  have hB (p : (bComplex C).basis) (r : ZMod 2) (q : (bComplex C).basis) :
      (bComplex C).differential (single p r) q =
        infinityDifferential C.differential (single p.1 r) q.1 := projection_single _ _ _ _ _ _
  have hH (p : (hatComplex C).basis) (r : ZMod 2) (q : (hatComplex C).basis) :
      (hatComplex C).differential (single p r) q =
        infinityDifferential C.differential (single p.1 r) q.1 := projection_single _ _ _ _ _ _
  have hd (v : (hatComplex C).Chain) : (bComplex C).differential (v.mapDomain ι) =
      ((hatComplex C).differential v).mapDomain ι := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [mapDomain_zero, map_zero]
    | add u w hu hw => simp only [map_add, mapDomain_add, hu, hw]
    | single p r =>
      refine Finsupp.ext fun q => ?_
      have h1 : (bComplex C).differential (mapDomain ι (single p r)) q =
          infinityDifferential C.differential (single p.1 r) q.1 := by
        rw [mapDomain_single]
        exact (hB (ι p) r q).trans (by rw [hι])
      refine h1.trans ?_
      by_cases hq : q.1 ∈ (hatComplex C).basis
      · have e : ι ⟨q.1, hq⟩ = q := Subtype.ext (hι _)
        have h2 := mapDomain_apply hinj ((hatComplex C).differential (single p r)) ⟨q.1, hq⟩
        rw [e] at h2
        exact (hH p r ⟨q.1, hq⟩).symm.trans h2.symm
      · have h2 : infinityDifferential C.differential (single p.1 1) q.1 = 0 := by
          by_contra h
          have h3 : q.1.2 ≤ p.1.2 :=
            (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1.1
          have h4 : p.1.2 = 0 := p.2
          have h5 : 0 ≤ q.1.2 := q.2
          exact hq ((mem_hatComplex_iff C q.1).2 (by omega))
        have h6 : infinityDifferential C.differential (single p.1 r) q.1 = 0 := by
          rw [show single p.1 r = r • single p.1 (1 : ZMod 2) by simp, map_smul,
            Finsupp.smul_apply, h2, smul_zero]
        refine h6.trans (mapDomain_of_notMem_range _ _ ?_).symm
        rintro ⟨p', hp'⟩
        refine hq ?_
        rw [← hp', hι]
        exact p'.2
  have hU (v : (hatComplex C).Chain) : (bComplex C).U (v.mapDomain ι) = 0 := by
    refine Finsupp.ext fun ⟨⟨x, a⟩, h⟩ => ?_
    have h0 : (0 : ℤ) ≤ a := h
    have h' : (x, a + 1) ∈ (bComplex C).basis := by
      show (0 : ℤ) ≤ a + 1
      omega
    refine (bComplex_U_apply C _ x a h h').trans (mapDomain_of_notMem_range _ _ ?_)
    rintro ⟨p, hp⟩
    have h1 : p.1.2 = 0 := p.2
    have h2 := congrArg (fun q : (bComplex C).basis => q.1.2) hp
    have h3 : (ι p).1.2 = a + 1 := h2
    rw [hι] at h3
    omega
  have hker (w : (bComplex C).Chain) (hw : (bComplex C).U w = 0) :
      ∃ u : (hatComplex C).Chain, u.mapDomain ι = w := by
    refine ⟨_, mapDomain_comapDomain ι hinj w ?_⟩
    rintro ⟨⟨x, a⟩, h⟩ hq
    have h0 : (0 : ℤ) ≤ a := h
    by_cases ha : a = 0
    · exact ⟨⟨(x, a), (mem_hatComplex_iff C (x, a)).2 ha⟩, Subtype.ext (hι _)⟩
    · exfalso
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by ring⟩
      have h' : (x, b) ∈ (bComplex C).basis := by
        show (0 : ℤ) ≤ b
        omega
      exact Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hq)
        ((bComplex_U_apply C w x b h' h).symm.trans (DFunLike.congr_fun hw ⟨(x, b), h'⟩))
  obtain ⟨w, hw⟩ := hac (c.mapDomain ι)
    ((hd c).trans ((congrArg (mapDomain ι) hc).trans mapDomain_zero))
  obtain ⟨v, hv⟩ := hac ((bComplex C).U w)
    ((U_differential (bComplex C) w).symm.trans ((congrArg (bComplex C).U hw).trans (hU c)))
  obtain ⟨v', rfl⟩ := bComplex_U_surjective C v
  obtain ⟨u, hu⟩ := hker (w + (bComplex C).differential v')
    ((map_add (bComplex C).U w _).trans ((congrArg ((bComplex C).U w + ·)
      ((U_differential (bComplex C) v').trans hv)).trans (add_self_eq_zero _)))
  have h3 : (hatComplex C).differential u = c := mapDomain_injective hinj
    ((hd u).symm.trans ((congrArg (bComplex C).differential hu).trans
      ((map_add (bComplex C).differential w _).trans
        ((congrArg₂ (· + ·) hw (differential_differential (bComplex C) v')).trans (add_zero _)))))
  exact hn ⟨u, h3⟩

/-- A map of `B⁺` that is injective on homology does not lower the degree. -/
private theorem degree_nonneg {d : ℤ} (hC : C.HasSphereHomology d) {k : ℤ}
    {f : (bComplex C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (hf : IsHomogeneous (bComplex C).grading (bComplex C).grading k f)
    (hc : ∀ z, (bComplex C).differential z = 0 → (bComplex C).differential (f z) = 0)
    (h : ∀ z, (bComplex C).differential z = 0 → (∃ w, (bComplex C).differential w = f z) →
      ∃ w, (bComplex C).differential w = z) : 0 ≤ k := by
  by_contra hk
  have := C.finite_generator
  obtain ⟨m, hm⟩ := (Set.finite_range C.maslov).bddBelow
  have hb (p : (bComplex C).basis) : m ≤ (bComplex C).grading p := by
    have h1 : m ≤ C.maslov p.1.1 := hm ⟨_, rfl⟩
    have h2 : 0 ≤ p.1.2 := p.2
    show m ≤ C.maslov p.1.1 + 2 * p.1.2
    omega
  exact not_acyclic hC (exists_differential_eq (P := bComplex C) hb (not_le.1 hk) hf hc h)

open scoped Manifold in
/-- The equivalence of the sources is one of ours: for the complex of a diagram of a knot in the
three-sphere an `F[U]`-equivariant chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` that has
some degree has degree zero, so it is a flip equivalence, and it is homotopic to every other.  That
Heegaard moves induce these maps and no others is
`FurtherNotions.KnotFloer.HeegaardFlip.isHeegaardFlip_iff`. -/
theorem isFlipEquivalence_of_isKnotComplex
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
    {J : D.StructurePath} {C : KnotComplex D.Generator} (hC : IsKnotComplex K D z J C)
    (e : FlipEquivalence C) {k : ℤ} {f : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    {g : (bComplex C).Chain →ₗ[ZMod 2] (bComplex' C).Chain}
    (hf : IsGradedChainMap (bComplex' C) (bComplex C) k f)
    (hg : IsGradedChainMap (bComplex C) (bComplex' C) (-k) g)
    (hfg : IsHomotopic (bComplex C) (bComplex C) 0 (f ∘ₗ g) LinearMap.id)
    (hgf : IsHomotopic (bComplex' C) (bComplex' C) 0 (g ∘ₗ f) LinearMap.id) :
    k = 0 ∧ IsFlipEquivalence C f ∧ IsHomotopic (bComplex' C) (bComplex C) 0 e.1 f := by
  obtain ⟨he, f', hf', hef, hfe⟩ := id e.2.1
  have hk : k = 0 := by
    have hs := (hasSphereHomology_of_isKnotComplex hC).1
    have h1 : 0 ≤ k := degree_nonneg hs (f := f ∘ₗ f')
      (isHomogeneous_comp hf.2.2 hf'.2.2 (zero_add k))
      (fun z hz => by
        rw [LinearMap.comp_apply, chainMap_differential hf, chainMap_differential hf', hz,
          map_zero, map_zero])
      fun z hz hw => exists_of_isHomotopic he hef hz (exists_of_isHomotopic hg hgf
        (by rw [chainMap_differential hf', hz, map_zero]) hw)
    have h2 : 0 ≤ -k := degree_nonneg hs (f := e.1 ∘ₗ g)
      (isHomogeneous_comp he.2.2 hg.2.2 (add_zero (-k)))
      (fun z hz => by
        rw [LinearMap.comp_apply, chainMap_differential he, chainMap_differential hg, hz,
          map_zero, map_zero])
      fun z hz hw => exists_of_isHomotopic hf hfg hz (exists_of_isHomotopic hf' hfe
        (by rw [chainMap_differential hg, hz, map_zero]) hw)
    omega
  subst hk
  have h : IsHomotopyEquiv (bComplex' C) (bComplex C) f := ⟨hf, g, by simpa using hg, hfg, hgf⟩
  exact ⟨rfl, ⟨h⟩, isHomotopic_flip (hasSphereHomology_of_isKnotComplex hC).1 e ⟨f, ⟨h⟩⟩⟩

variable (C)

/-- Adding `H ∂ + ∂ H` to a graded chain map gives one that is homotopic to it. -/
theorem isGradedChainMap_add {f H : P.Chain →ₗ[ZMod 2] Q.Chain} (hf : IsGradedChainMap P Q 0 f)
    (hU : H ∘ₗ P.U = Q.U ∘ₗ H) (hH : IsHomogeneous P.grading Q.grading 1 H) :
    IsGradedChainMap P Q 0 (f + (H ∘ₗ P.differential + Q.differential ∘ₗ H)) ∧
      IsHomotopic P Q 0 (f + (H ∘ₗ P.differential + Q.differential ∘ₗ H)) f := by
  refine ⟨⟨?_, ?_, isHomogeneous_add hf.2.2 (isHomogeneous_add
    (isHomogeneous_comp hH P.differential_homogeneous (by ring))
    (isHomogeneous_comp Q.differential_homogeneous hH (by ring)))⟩, H, hU, by rwa [zero_add],
    LinearMap.ext fun v => ?_⟩
  · simp only [LinearMap.add_comp, LinearMap.comp_add, hf.1, LinearMap.comp_assoc,
      P.differential_sq, LinearMap.comp_zero, zero_add]
    rw [← LinearMap.comp_assoc H, Q.differential_sq, LinearMap.zero_comp, add_zero]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.comp_assoc, ← P.U_comp_differential, ← LinearMap.comp_assoc, hU,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hU, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc H, ← Q.U_comp_differential]
    rfl
  · rw [LinearMap.add_apply, LinearMap.add_apply, add_right_comm, add_self_eq_zero, zero_add]

/-- Adding `H ∂ + ∂ H` to a flip equivalence gives another one. -/
theorem isFlipEquivalence_add {e H : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsFlipEquivalence C e) (hU : H ∘ₗ (bComplex' C).U = (bComplex C).U ∘ₗ H)
    (hH : IsHomogeneous (bComplex' C).grading (bComplex C).grading 1 H) :
    IsFlipEquivalence C
      (e + (H ∘ₗ (bComplex' C).differential + (bComplex C).differential ∘ₗ H)) := by
  obtain ⟨hg, e', he', h₁, h₂⟩ := he
  obtain ⟨hf, h⟩ := isGradedChainMap_add hg hU hH
  exact ⟨hf, e', he', IsHomotopic.trans (IsHomotopic.comp_right h he') h₁,
    IsHomotopic.trans (IsHomotopic.comp_left h he') h₂⟩

/-- A flip equivalence is an isomorphism on homology. -/
theorem flipEquivalence_quasiIso {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsFlipEquivalence C e) :
    (∀ z, (bComplex' C).differential z = 0 →
      e z ∈ LinearMap.range (bComplex C).differential →
      z ∈ LinearMap.range (bComplex' C).differential) ∧
    ∀ w, (bComplex C).differential w = 0 →
      ∃ z, (bComplex' C).differential z = 0 ∧
        e z + w ∈ LinearMap.range (bComplex C).differential := by
  obtain ⟨he, e', he', ⟨H, -, -, hH⟩, ⟨H', -, -, hH'⟩⟩ := he
  refine ⟨fun z hz ⟨w, hw⟩ => ⟨e' w + H' z, ?_⟩, fun w hw => ⟨e' w, ?_, H w, ?_⟩⟩
  · have := LinearMap.congr_fun hH' z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero,
      zero_add] at this
    rw [map_add, chainMap_differential he', hw, ← this, ← add_assoc, add_self_eq_zero, zero_add]
  · rw [chainMap_differential he', hw, map_zero]
  · have := LinearMap.congr_fun hH w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hw, map_zero,
      zero_add] at this
    exact this.symm

/-- For `s` at most every Alexander grading `hₛ` is an isomorphism on homology. -/
theorem horizontalMap_quasiIso (s : ℤ) (h : ∀ x, s ≤ C.alexander x)
    (e : FlipEquivalence C) :
    (∀ z, (aComplex C s).differential z = 0 →
      (horizontalMap C s e).1 z ∈ LinearMap.range (bComplex C).differential →
      z ∈ LinearMap.range (aComplex C s).differential) ∧
    ∀ w, (bComplex C).differential w = 0 →
      ∃ z, (aComplex C s).differential z = 0 ∧
        (horizontalMap C s e).1 z + w ∈ LinearMap.range (bComplex C).differential := by
  have hb := projection_shift_bijective C s h
  have hd := chainMap_differential (isGradedChainMap_projection_shift C s)
  refine ⟨fun z hz hr => ?_, fun w hw => ?_⟩
  · obtain ⟨u, hu⟩ := (flipEquivalence_quasiIso C e.2).1 _ (by rw [hd, hz, map_zero]) hr
    obtain ⟨v, rfl⟩ := hb.2 u
    exact ⟨v, hb.1 ((hd v).symm.trans hu)⟩
  · obtain ⟨u, hu, hr⟩ := (flipEquivalence_quasiIso C e.2).2 w hw
    obtain ⟨v, rfl⟩ := hb.2 u
    exact ⟨v, hb.1 ((hd v).symm.trans (hu.trans (map_zero _).symm)), hr⟩

end Flip

/-- The trefoil has one flip equivalence only up to homotopy: several maps represent it. -/
theorem exists_hasFlipEquivalence_ne :
    ∃ (C : KnotComplex (Fin 3)) (e e' : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain),
      HasFlipEquivalence C ∧ IsFlipEquivalence C e ∧ IsFlipEquivalence C e' ∧ e ≠ e' := by
  let h : (Fin 3 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 × ℤ →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun p => if p.1 = 0 then single (1, p.2 + 1) 1 else 0
  have hh : ∀ x a, h (single (x, a) 1) = if x = 0 then single (1, a + 1) 1 else 0 := fun x a => by
    simp [h]
  have hne : ∀ x a (r : Fin 3 × ℤ), h (single (x, a) 1) r ≠ 0 → x = 0 ∧ r = (1, a + 1) :=
    fun x a r hr => by
      rw [hh] at hr
      split_ifs at hr with hx
      · exact ⟨hx, (single_apply_ne_zero.1 hr).1⟩
      · exact absurd rfl hr
  have hU : h ∘ₗ infinityShift (Fin 3) 1 = infinityShift (Fin 3) 1 ∘ₗ h :=
    Finsupp.lhom_ext fun p c => by
      obtain ⟨x, a⟩ := p
      rw [← smul_single_one _ c, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
        infinityShift_single, hh, hh]
      split_ifs
      · rw [infinityShift_single, sub_add_eq_add_sub]
      · rw [map_zero]
  refine ⟨trefoil, _, _, hasFlipEquivalence_trefoil, ⟨isHomotopyEquiv_trefoil⟩,
    isFlipEquivalence_add trefoil ⟨isHomotopyEquiv_trefoil⟩ (H := projection h _ _) ?_ ?_,
    fun he => ?_⟩
  · refine (projection_comp _ _ _ _ _ fun p hp q hq r hr => ?_).trans
      ((congrArg (projection · _ _) hU).trans
        (projection_comp _ _ _ _ _ fun p hp q hq r hr => ?_).symm)
    · refine Or.inr (by_contra fun h0 => hq ?_)
      obtain ⟨hx, rfl⟩ := hne _ _ r h0
      obtain ⟨x, a⟩ := q
      obtain rfl : x = 0 := hx
      exact hr
    · refine Or.inl (by_contra fun h0 => hq ?_)
      obtain ⟨x, a⟩ := p
      obtain ⟨rfl, rfl⟩ := hne x a q h0
      exact hp
  · rintro ⟨⟨x, a⟩, hp⟩ q hq
    rw [mem_support_iff, projection_apply_single] at hq
    obtain ⟨rfl, h'⟩ := hne x a _ hq
    show infinityGrading MT q.1 = infinityGrading MT (0, a) + 1
    rw [h']
    simp [infinityGrading, MT]
    ring
  · have h0 : ((0 : Fin 3), (-1 : ℤ)) ∈ (bComplex' trefoil).basis := le_refl (0 : ℤ)
    have h1 : ((1 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis := le_refl (0 : ℤ)
    have h2 : ((2 : Fin 3), (0 : ℤ)) ∈ (bComplex trefoil).basis := le_refl (0 : ℤ)
    have key := left_eq_add.1 (LinearMap.congr_fun he (single ⟨_, h0⟩ 1))
    have hd : (bComplex' trefoil).differential (single ⟨_, h0⟩ 1) = 0 := Finsupp.ext fun q =>
      (projection_apply_single _ _ _ _ q).trans
        (DFunLike.congr_fun (infinityDifferential_trefoil (-1)).2 q.1)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hd, map_zero, zero_add,
      projection_single_eq h _ _ ⟨_, h0⟩ _ h1 (hh _ _)] at key
    have h' := (projection_apply_single _ _ _ ⟨_, h1⟩ ⟨_, h2⟩).symm.trans
      (DFunLike.congr_fun key ⟨_, h2⟩)
    rw [show infinityDifferential trefoil.differential _ = _ from
      (infinityDifferential_trefoil 0).1] at h'
    simp at h'

section Brieskorn

/-! ### Several classes of flip equivalences -/

/-- The complex of the unknot in the Brieskorn sphere `Σ(2, 3, 7)`: the generator of degree `-1` goes
to `U` times the sum of the two of degree zero. -/
def brieskorn : KnotComplex (Fin 3) where
  differential := linearCombination Poly fun x =>
    if x = 2 then single 0 (MvPolynomial.X 0) + single 1 (MvPolynomial.X 0) else 0
  maslov := ![0, 0, -1]
  alexander := 0
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    fin_cases x <;> simp
  maslov_differential x y m h := by
    classical
    fin_cases x <;> fin_cases y <;>
      simp [MvPolynomial.X, MvPolynomial.support_monomial] at h ⊢
    all_goals simp [h]
  alexander_differential x y m h := by simp

theorem infinityDifferential_brieskorn (x : Fin 3) (a : ℤ) :
    infinityDifferential brieskorn.differential (single (x, a) 1) =
      if x = 2 then single (0, a - 1) 1 + single (1, a - 1) 1 else 0 := by
  have e (y : Fin 3) : toInfinity a (single y (MvPolynomial.X 0 : Poly)) = single (y, a - 1) 1 := by
    rw [MvPolynomial.X, toInfinity_single_monomial]
    simp
  rw [infinityDifferential_single]
  fin_cases x <;> simp [brieskorn, e]

/-- Over `Σ(2, 3, 7)` there are flip equivalences, but the identity and the exchange of the two
generators of degree zero are not chain homotopic. -/
theorem exists_not_isHomotopic_brieskorn : ∃ e, IsFlipEquivalence brieskorn e ∧
    ¬ IsHomotopic (bComplex' brieskorn) (bComplex brieskorn) 0 (projection LinearMap.id _ _) e := by
  let σ : Fin 3 × ℤ → Fin 3 × ℤ := fun p => (Equiv.swap 0 1 p.1, p.2)
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  refine ⟨_, isFlipEquivalence_of_involutive brieskorn (σ := σ) (fun p => ?_) ?_ ?_ (fun p => ?_)
    fun p => ?_, ?_⟩
  · simp [σ]
  · refine Finsupp.lhom_ext fun ⟨x, a⟩ c => ?_
    rw [← smul_single_one _ c, map_smul, map_smul]
    refine congrArg (c • ·) ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single,
      infinityDifferential_brieskorn, σ]
    fin_cases x <;> simp [mapDomain_add, add_comm, h2]
  · refine Finsupp.lhom_ext fun ⟨x, a⟩ c => ?_
    simp [σ, infinityShift_single]
  · obtain ⟨x, a⟩ := p
    fin_cases x <;> simp [σ, infinityGrading, brieskorn, h2]
  · obtain ⟨x, a⟩ := p
    simp [σ, mem_regionBasis_iff, mem_bRegion_iff, mem_bRegion'_iff, brieskorn]
  · rintro ⟨H, hU, -, hH⟩
    have m' : ((0 : Fin 3), (0 : ℤ)) ∈ (bComplex' brieskorn).basis := le_refl (0 : ℤ)
    have m0 (x : Fin 3) : (x, (0 : ℤ)) ∈ (bComplex brieskorn).basis := le_refl (0 : ℤ)
    have m1 : ((2 : Fin 3), (0 : ℤ) + 1) ∈ (bComplex brieskorn).basis := zero_le_one (α := ℤ)
    have hd (v : (bComplex brieskorn).Chain) :
        (bComplex brieskorn).differential v ⟨_, m0 0⟩ = v ⟨_, m1⟩ := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw => simp only [map_add, Finsupp.add_apply, hu, hw]
      | single p c =>
        obtain ⟨⟨x, a⟩, hp⟩ := p
        rw [← smul_single_one _ c, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
          projection_apply_single, infinityDifferential_brieskorn]
        fin_cases x <;> simp [single_apply, sub_eq_zero]
    have key := DFunLike.congr_fun (LinearMap.congr_fun hH (single ⟨_, m'⟩ 1)) ⟨_, m0 0⟩
    have hz : H (single ⟨_, m'⟩ 1) ⟨_, m1⟩ = 0 := by
      rw [← bComplex_U_apply brieskorn _ 2 0 (m0 2) m1]
      have := DFunLike.congr_fun (LinearMap.congr_fun hU (single ⟨_, m'⟩ 1)) ⟨_, m0 2⟩
      refine this.symm.trans (DFunLike.congr_fun (g := 0) ((congrArg H ?_).trans (map_zero H)) _)
      exact projection_single_eq_zero _ _ _ _ (0, -1) 
        (by simp [regionBasis, bRegion', brieskorn]) (infinityShift_single ..)
    have hd' : (bComplex' brieskorn).differential (single ⟨_, m'⟩ 1) = 0 := Finsupp.ext fun q => by
      rw [projection_apply_single, infinityDifferential_brieskorn]
      rfl
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hd',
      map_zero, zero_add, hd, hz, Finsupp.add_apply, projection_apply_single,
      projection_apply_single] at key
    simp [σ] at key

/-- So over `Σ(2, 3, 7)` no flip equivalence is canonical. -/
theorem not_hasFlipEquivalence_brieskorn : ¬ HasFlipEquivalence brieskorn := by
  rintro ⟨f, -, hf, -⟩
  obtain ⟨e, he, h⟩ := exists_not_isHomotopic_brieskorn
  exact h (IsHomotopic.trans (IsHomotopic.symm (hf _
    (isFlipEquivalence_of_alexander_eq_zero brieskorn rfl).1)) (hf e he.1))

end Brieskorn

section Smallest

/-! ### Values on complexes with one or two generators -/

/-- For zero differential on one generator a homotopy equivalence sends `[x, b]` to `[x, b]`. -/
theorem isHomotopyEquiv_apply_zero (C : KnotComplex Unit) (hd : C.differential = 0)
    {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsHomotopyEquiv (bComplex' C) (bComplex C) e) (b : ℤ)
    (h : (((), b) : Unit × ℤ) ∈ regionBasis C.alexander bRegion')
    (h' : (((), b) : Unit × ℤ) ∈ regionBasis C.alexander bRegion) :
    e (single ⟨((), b), h⟩ 1) ⟨((), b), h'⟩ = 1 := by
  obtain ⟨hg, e', -, -, H, -, -, hH⟩ := he
  have hD : ∀ P : Set (Unit × ℤ),
      projection (infinityDifferential C.differential) P P = 0 := fun P => by
    have : infinityDifferential C.differential = 0 := by
      refine Finsupp.lhom_ext fun p c => ?_
      simp [hd, infinityDifferential]
    simp [this, projection]
  have hd' : (bComplex' C).differential = 0 := hD _
  rw [hd'] at hH
  simp only [LinearMap.comp_zero, LinearMap.zero_comp, add_zero] at hH
  by_contra hne
  have hz : e (single ⟨((), b), h⟩ 1) = 0 := by
    refine Finsupp.ext fun q => ?_
    by_contra hq
    have hdeg := hg.2.2 ⟨((), b), h⟩ q (Finsupp.mem_support_iff.2 hq)
    have hq' : q = ⟨((), b), h'⟩ := by
      refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)
      have := hdeg
      simp only [infinityGrading, add_zero] at this
      rw [Subsingleton.elim q.1.1 ()] at this
      show q.1.2 = b
      omega
    subst hq'
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) (e (single ⟨((), b), h⟩ 1) ⟨((), b), h'⟩)
      with h0 | h0
    · exact hq h0
    · exact hne h0
  have := congrArg (fun f => f (single ⟨((), b), h⟩ (1 : ZMod 2)) ⟨((), b), h⟩) hH
  simp [hz] at this

/-- For the unknot `hₛ` sends `[x, a]` to `[x, a - s]` whenever this lies in `C{i ≥ 0}`. -/
theorem horizontalMap_unknot_apply : ∀ C : KnotComplex Unit, C.differential = 0 → C.alexander = 0 →
    ∀ (e : FlipEquivalence C) (s a : ℤ)
      (h : (((), a) : Unit × ℤ) ∈ regionBasis C.alexander (aRegion s))
      (h' : (((), a - s) : Unit × ℤ) ∈ regionBasis C.alexander bRegion),
      (horizontalMap C s e).1 (single ⟨((), a), h⟩ 1) ⟨((), a - s), h'⟩ = 1 := by
  intro C hd ha e s a h h'
  have hb : (((), a - s) : Unit × ℤ) ∈ regionBasis C.alexander bRegion' := by
    simpa [regionBasis, bRegion, bRegion', ha] using h'
  have hp : projection (infinityShift Unit s) (regionBasis C.alexander (aRegion s))
      (regionBasis C.alexander bRegion') (single ⟨((), a), h⟩ 1) = single ⟨_, hb⟩ 1 := by
    refine Finsupp.ext fun q => ?_
    rw [projection_apply_single]
    simp [infinityShift, single_apply, Subtype.ext_iff]
  exact (congrArg (fun v => e.1 v _) hp).trans (isHomotopyEquiv_apply_zero C hd e.2.1 _ hb h')

/-- For the unknot `vₛ` sends `[x, a]` to itself whenever this lies in `C{i ≥ 0}`. -/
theorem verticalMap_unknot_apply : ∀ C : KnotComplex Unit, C.alexander = 0 →
    ∀ (s a : ℤ) (h : (((), a) : Unit × ℤ) ∈ regionBasis C.alexander (aRegion s))
      (h' : (((), a) : Unit × ℤ) ∈ regionBasis C.alexander bRegion),
      (verticalMap C s).1 (single ⟨((), a), h⟩ 1) ⟨((), a), h'⟩ = 1 := by
  intro C _ s a h h'
  show projection LinearMap.id _ _ (single ⟨((), a), h⟩ 1) _ = 1
  rw [projection_apply_single, LinearMap.id_apply, single_eq_same]

/-- The zero map is no homotopy equivalence for the unknot. -/
theorem isHomotopyEquiv_planted : ∀ C : KnotComplex Unit, C.differential = 0 →
    C.alexander = 0 → ¬ IsHomotopyEquiv (bComplex' C) (bComplex C) 0 := by
  intro C hd ha he
  have hb : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander bRegion' := by
    simp [regionBasis, bRegion', ha]
  have := isHomotopyEquiv_apply_zero C hd he 0 hb (by simp [regionBasis, bRegion, ha])
  simp at this

/-- In the cone of the unknot with step one `h` goes from the source copy `0` to the target copy
`1`, and `v` to the target copy `0`. -/
theorem coneDifferential_unknot_apply : ∀ C : KnotComplex Unit, C.differential = 0 →
    C.alexander = 0 → ∀ (e : FlipEquivalence C)
      (h : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander (aRegion 0))
      (h' : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander bRegion),
      coneDifferential C e id 1 (single (Sum.inl ⟨(0 : ℤ), ⟨((), 0), h⟩⟩) 1)
          (Sum.inr (1, ⟨((), 0), h'⟩)) = 1 ∧
        coneDifferential C e id 1 (single (Sum.inl ⟨(0 : ℤ), ⟨((), 0), h⟩⟩) 1)
          (Sum.inr (0, ⟨((), 0), h'⟩)) = 1 := by
  intro C hd ha e h h'
  have hh := horizontalMap_unknot_apply C hd ha e 0 0 h h'
  have hv := verticalMap_unknot_apply C ha 0 0 h h'
  have hinj : ∀ n : ℤ, Function.Injective
      (fun p : regionBasis C.alexander bRegion => (Sum.inr (n, p) : ConeBasis C id)) :=
    fun n p q hpq => by simpa using hpq
  have hne : ∀ (n m : ℤ) (v : (bComplex C).Chain) (q : regionBasis C.alexander bRegion), n ≠ m →
      coneInclB C id n v (Sum.inr (m, q)) = 0 := fun n m v q hnm =>
    mapDomain_of_notMem_range _ _ (by
      rintro ⟨p, hp⟩
      exact hnm (congrArg Prod.fst (Sum.inr.inj hp)))
  have hA : ∀ (v : (aComplex C (id (0 : ℤ))).Chain) (m : ℤ) (q : regionBasis C.alexander bRegion),
      coneInclA C id 0 v (Sum.inr (m, q)) = 0 := fun v m q =>
    mapDomain_of_notMem_range _ _ (by rintro ⟨p, hp⟩; exact Sum.inl_ne_inr hp)
  simp only [coneDifferential, linearCombination_single, one_smul, Sum.elim_inl, Finsupp.add_apply,
    hA, zero_add]
  constructor
  · rw [hne 0 1 _ _ (by norm_num), zero_add]
    exact (mapDomain_apply (hinj 1) _ _).trans hh
  · rw [hne 1 0 _ _ (by norm_num), add_zero]
    exact (mapDomain_apply (hinj 0) _ _).trans hv

/-- The bottom of the target copy `0` has degree `-1`. -/
theorem coneGrading_target : ∀ C : KnotComplex Unit, C.maslov = 0 →
    ∀ h : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander bRegion,
      coneGrading C id 1 (Sum.inr (0, ⟨((), 0), h⟩)) = -1 ∧
        coneGrading C id 2 (Sum.inr (3, ⟨((), 0), h⟩)) = 1 := by
  intro C hM h
  simp [coneGrading, infinityGrading, hM, coneShift, show Finset.Ico (0 : ℤ) 1 = {0} by decide]

/-- For the step `-2` the copies with the label `0` are raised by one. -/
theorem coneGrading_target_negative : ∀ C : KnotComplex Unit, C.maslov = 0 →
    ∀ (h : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander bRegion)
      (h' : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander (aRegion (id 0))),
      coneGrading C id (-2) (Sum.inr (0, ⟨((), 0), h⟩)) = 0 ∧
        coneGrading C id (-2) (Sum.inl ⟨0, ⟨((), 0), h'⟩⟩) = 1 := by
  intro C hM h h'
  simp [coneGrading, infinityGrading, hM, coneShift]

/-- A generator with a term of the same Alexander grading in its differential is allowed. -/
theorem exists_arrow_of_equal_alexander : ∃ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 1 ∧ C.alexander = 0 := by
  refine ⟨⟨linearCombination _ fun x => if x = 1 then single 0 1 else 0, ![0, 1], 0,
    inferInstance, ?_, ?_, ?_⟩, by simp, rfl⟩
  · refine Finsupp.lhom_ext fun x c => ?_
    fin_cases x <;> simp
  all_goals
    intro x y m hm
    fin_cases x <;> fin_cases y <;> simp [MvPolynomial.support_one] at hm ⊢ <;> simp [hm]

/-- A generator with a term of smaller Alexander grading in its differential is allowed. -/
theorem knotComplex_filtered_planted : ∃ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 1 ∧ C.alexander = ![0, 1] := by
  refine ⟨⟨linearCombination _ fun x => if x = 1 then single 0 1 else 0, ![0, 1], ![0, 1],
    inferInstance, ?_, ?_, ?_⟩, by simp, rfl⟩
  · refine Finsupp.lhom_ext fun x c => ?_
    fin_cases x <;> simp
  all_goals
    intro x y m hm
    fin_cases x <;> fin_cases y <;> simp [MvPolynomial.support_one] at hm ⊢ <;> simp [hm]

/-- A knot complex has finitely many generators. -/
theorem isEmpty_knotComplex_planted : IsEmpty (KnotComplex ℕ) :=
  ⟨fun C => C.finite_generator.false⟩

/-- In `C{i ≥ 0}` the differential of the complex `x₁ → x₀` sends `[x₁, 0]` to `[x₀, 0]`. -/
theorem region_differential_arrow : ∀ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 1 →
    ∀ (h1 : (((1 : Fin 2), 0) : Fin 2 × ℤ) ∈ regionBasis C.alexander bRegion)
      (h0 : (((0 : Fin 2), 0) : Fin 2 × ℤ) ∈ regionBasis C.alexander bRegion),
      (region C bRegion isUpperSet_bRegion.ordConnected).differential
          (single ⟨((1 : Fin 2), 0), h1⟩ 1)
        ⟨((0 : Fin 2), 0), h0⟩ = 1 := by
  intro C hC h1 h0
  show projection (infinityDifferential C.differential) _ _ (single ⟨_, h1⟩ 1) _ = 1
  rw [projection_apply_single, infinityDifferential_single, hC]
  have : toInfinity (0 : ℤ) (single (0 : Fin 2) (1 : MvPolynomial (Fin 1) (ZMod 2))) =
      single ((0 : Fin 2), (0 : ℤ)) 1 := by
    show toInfinity 0 (single 0 (MvPolynomial.monomial 0 1)) = _
    rw [toInfinity_single_monomial]
    simp
  simp [this]

/-- `U` sends `[x, 1]` to `[x, 0]` in a target copy. -/
theorem coneU_target_apply : ∀ C : KnotComplex Unit, C.alexander = 0 →
    ∀ (h : (((), 1) : Unit × ℤ) ∈ regionBasis C.alexander bRegion)
      (h' : (((), 0) : Unit × ℤ) ∈ regionBasis C.alexander bRegion),
      coneU C id (single (Sum.inr (0, ⟨((), 1), h⟩)) 1) (Sum.inr (0, ⟨((), 0), h'⟩)) = 1 := by
  intro C _ h h'
  simp only [coneU, linearCombination_single, one_smul, Sum.elim_inr, coneInclB, lmapDomain_apply]
  rw [mapDomain_apply (fun p q hpq => by simpa using hpq)]
  show projection (infinityShift Unit 1) _ _ (single ⟨_, h⟩ 1) _ = 1
  rw [projection_apply_single]
  simp [infinityShift]

/-- The line `j = 0` lies in the region `j ≥ 0`. -/
theorem bRegion'_line : ((-1, 0) : ℤ × ℤ) ∈ bRegion' := by
  simp [bRegion']

/-- The quotient complexes of one arrow are contractible: zero and the identity are homotopic. -/
theorem isHomotopic_arrow (C : KnotComplex (Fin 2)) (h1 : C.differential (single 1 1) = single 0 1)
    (h0 : C.differential (single 0 1) = 0) (hM : C.maslov = ![0, 1])
    (hA : C.alexander 1 = C.alexander 0) (S : Set (ℤ × ℤ)) (hS : IsUpperSet S) :
    IsHomotopic (region C S hS.ordConnected) (region C S hS.ordConnected) 0 0 LinearMap.id := by
  set f : (Fin 2 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 × ℤ →₀ ZMod 2) :=
    linearCombination (ZMod 2) fun p => if p.1 = 0 then single (1, p.2) 1 else 0 with hf
  have hone : ∀ a : ℤ,
      toInfinity a (single (0 : Fin 2) (1 : MvPolynomial (Fin 1) (ZMod 2))) = single (0, a) 1 := by
    intro a
    show toInfinity a (single 0 (MvPolynomial.monomial 0 1)) = _
    rw [toInfinity_single_monomial]
    simp
  have hfd : f ∘ₗ infinityDifferential C.differential +
      infinityDifferential C.differential ∘ₗ f = LinearMap.id := by
    refine Finsupp.lhom_ext fun ⟨x, a⟩ c => ?_
    rw [← smul_single_one (x, a) c, map_smul, map_smul]
    fin_cases x <;>
      simp [hf, infinityDifferential_single, h0, h1, hone, map_zero]
  have hfU : f ∘ₗ infinityShift (Fin 2) 1 = infinityShift (Fin 2) 1 ∘ₗ f := by
    refine Finsupp.lhom_ext fun ⟨x, a⟩ c => ?_
    fin_cases x <;> simp [hf, infinityShift]
  have hout : ∀ p ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander S,
      f (single p 1) r = 0 := by
    rintro ⟨x, a⟩ hp r hr
    fin_cases x <;> simp [hf]
    refine single_eq_of_ne fun e => hp ?_
    subst e
    simpa [regionBasis, hA] using hr
  have hd : ∀ p ∉ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander S,
      infinityDifferential C.differential (single p 1) r = 0 := fun p hp r hr => by
    by_contra h
    exact hp (hS (C.mem_support_infinityDifferential (mem_support_iff.2 h)).1 hr)
  refine ⟨projection f _ _, ?_, fun p q hq => ?_, ?_⟩
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hout q hq r hr)),
      projection_comp _ _ _ _ _ fun _ _ p hp r hr => Or.inr ?_, hfU]
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    refine single_eq_of_ne fun e => hp (hS ?_ hr)
    subst e
    simp only [Prod.mk_le_mk]
    omega
  · rw [mem_support_iff, projection_apply_single] at hq
    obtain ⟨⟨x, a⟩, hp⟩ := p
    fin_cases x
    · simp [hf, single_apply] at hq
      simp [infinityGrading, hM, ← hq]
      ring
    · simp [hf] at hq
  · rw [projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hout q hq r hr)),
      projection_comp _ _ _ _ _ (fun _ _ q hq r hr => Or.inr (hd q hq r hr)), zero_add]
    refine Finsupp.lhom_ext fun p c => Finsupp.ext fun q => ?_
    rw [← smul_single_one p c, map_smul, map_smul, LinearMap.add_apply, LinearMap.id_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.add_apply, projection_apply_single,
      projection_apply_single, ← Finsupp.add_apply, ← LinearMap.add_apply, hfd,
      LinearMap.id_apply]
    simp [single_apply, Subtype.ext_iff]

/-- For an acyclic complex the zero map is a homotopy equivalence, by a homotopy of degree one. -/
theorem isHomotopyEquiv_arrow_planted : ∀ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 1 → C.differential (single 0 1) = 0 →
    C.maslov = ![0, 1] → C.alexander = 0 → IsHomotopyEquiv (bComplex' C) (bComplex C) 0 := by
  intro C h1 h0 hM hA
  have hg : ∀ P Q : GradedUComplex (Fin 2 × ℤ), IsGradedChainMap P Q 0 0 :=
    fun P Q => ⟨by simp, by simp, by simp [IsHomogeneous]⟩
  have h := isHomotopic_arrow C h1 h0 hM (by rw [hA]; rfl)
  exact ⟨hg _ _, 0, hg _ _, h _ isUpperSet_bRegion, h _ isUpperSet_bRegion'⟩

/-- An acyclic complex has homotopy equivalences from `C{j ≥ 0}` to `C{i ≥ 0}`, all of them
homotopic, but it is none of a knot in the three-sphere and has no flip equivalence. -/
theorem hasFlipEquivalence_arrow_planted : ∀ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 1 → C.differential (single 0 1) = 0 →
    ¬ HasFlipEquivalence C := by
  rintro C h1 h0 ⟨-, -, -, d, c, -, hc, hn, -⟩
  have m (x : Fin 2) : (x, (0 : ℤ)) ∈ (hatComplex C).basis := rfl
  have hd : ∀ w, (hatComplex C).differential w = single ⟨_, m 0⟩ (w ⟨_, m 1⟩) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv, Finsupp.add_apply, single_add]
    | single p r =>
      obtain ⟨⟨x, a⟩, hp⟩ := p
      obtain rfl : a = 0 := hp
      refine Finsupp.ext fun q => ?_
      rw [← smul_single_one _ r, map_smul, Finsupp.smul_apply, projection_apply_single,
        infinityDifferential_single]
      have h1' : toInfinity (0 : ℤ) (single (0 : Fin 2) (1 : Poly)) = single (0, 0) 1 := by
        show toInfinity 0 (single 0 (MvPolynomial.monomial 0 1)) = _
        rw [toInfinity_single_monomial]
        simp
      fin_cases x <;> simp [h0, h1, h1', single_apply, Subtype.ext_iff]
  have h0' : c ⟨_, m 1⟩ = 0 := by simpa [hd] using hc
  refine hn ⟨single ⟨_, m 1⟩ (c ⟨_, m 0⟩), (hd _).trans (Finsupp.ext fun ⟨⟨x, a⟩, hp⟩ => ?_)⟩
  obtain rfl : a = 0 := hp
  fin_cases x <;> simp [h0']

/-- On generators of Alexander grading zero a homotopy equivalence has the same coefficients at the
place `1` as at the place `0`, as it commutes with `U`. -/
theorem isHomotopyEquiv_places_planted : ∀ C : KnotComplex (Fin 2), C.alexander = 0 →
    ∀ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e → ∀ (x y : Fin 2)
      (h₁ : (x, (1 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (h₀ : (x, (0 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (k₁ : (y, (1 : ℤ)) ∈ regionBasis C.alexander bRegion)
      (k₀ : (y, (0 : ℤ)) ∈ regionBasis C.alexander bRegion),
      e (single ⟨(x, 1), h₁⟩ 1) ⟨(y, 1), k₁⟩ = e (single ⟨(x, 0), h₀⟩ 1) ⟨(y, 0), k₀⟩ := by
  intro C _ e he x y h₁ h₀ k₁ k₀
  have hU := LinearMap.congr_fun he.1.2.1 (single ⟨(x, 1), h₁⟩ 1)
  have h := bComplex_U_apply C (e (single ⟨(x, 1), h₁⟩ 1)) y 0 k₀ k₁
  rw [LinearMap.comp_apply, LinearMap.comp_apply, show (bComplex' C).U (single ⟨(x, 1), h₁⟩ 1) =
    single ⟨(x, 0), h₀⟩ 1 from projection_single_eq _ _ _ _ _ h₀ (infinityShift_single _ _ _ _)]
    at hU
  rw [hU]
  exact h.symm

/-- On generators of equal Maslov grading a homotopy equivalence has no terms of lower degree. -/
theorem isHomotopyEquiv_lower_planted : ∀ C : KnotComplex (Fin 2), C.maslov = 0 →
    ∀ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e → ∀ (x y : Fin 2)
      (h : (x, (1 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (k : (y, (0 : ℤ)) ∈ regionBasis C.alexander bRegion),
      e (single ⟨(x, 1), h⟩ 1) ⟨(y, 0), k⟩ = 0 := by
  intro C hM e he x y h k
  by_contra hne
  have := he.1.2.2 _ _ (mem_support_iff.2 hne)
  simp [infinityGrading, hM] at this

/-- For the unknot `v₀` is bijective. -/
theorem bijective_verticalMap_unknot : ∀ C : KnotComplex Unit, C.alexander = 0 →
    Function.Bijective (verticalMap C 0).1 :=
  fun C hA => verticalMap_bijective C 0 (by simp [hA])

/-- A complex of basis elements with identity as differential has no basis, and there are complexes
with a basis. -/
theorem gradedUComplex_differential_ne_id :
    (∀ P : GradedUComplex (Unit × ℤ), P.basis.Nonempty → P.differential ≠ LinearMap.id) ∧
      ∃ P : GradedUComplex (Unit × ℤ), P.basis.Nonempty := by
  refine ⟨fun P hP h => ?_, bComplex ⟨0, 0, 0, inferInstance, by simp, by simp, by simp⟩,
    ((), 0), by simp [regionBasis, bRegion]⟩
  obtain ⟨p, hp⟩ := hP
  have := LinearMap.congr_fun P.differential_sq (single ⟨p, hp⟩ 1)
  simp [h] at this

/-- If a complex has one flip equivalence up to homotopy, then all maps that represent it give
homotopic maps `h₀`. -/
theorem horizontalMap_unique : ∀ C : KnotComplex (Fin 2), HasFlipEquivalence C →
    ∀ e e' : FlipEquivalence C,
      IsHomotopic (aComplex C 0) (bComplex C) (-(2 * 0)) (horizontalMap C 0 e).1
        (horizontalMap C 0 e').1 :=
  fun C hC e e' => horizontalMap_isHomotopic (IsHomotopic.trans
    (IsHomotopic.symm (isHomotopic_flipEquivalence C hC e)) (isHomotopic_flipEquivalence C hC e')) 0

/-- Two generators of the unknot's kind have no flip equivalence: the column `i = 0` has too much
homology. -/
theorem not_hasFlipEquivalence_two_generators : ∀ C : KnotComplex (Fin 2),
    C.differential = 0 → C.maslov = 0 → C.alexander = 0 → ¬ HasFlipEquivalence C := by
  rintro C hd - - ⟨-, -, -, d, c, -, -, hn, h⟩
  have hz : (hatComplex C).differential = 0 := by
    simp [hd, infinityDifferential, projection, ← Pi.zero_def]
  have m (x : Fin 2) : (x, (0 : ℤ)) ∈ (hatComplex C).basis := rfl
  have key (x : Fin 2) : single ⟨_, m x⟩ 1 = c := by
    have h := h (single ⟨_, m x⟩ 1)
    rw [hz, LinearMap.range_zero] at h
    exact sub_eq_zero.1 ((h rfl).resolve_left fun h => by simpa using (Submodule.mem_bot _).1 h)
  simpa using DFunLike.congr_fun ((key 0).trans (key 1).symm) ⟨_, m 0⟩

/-- A flip equivalence has the same coefficients at the place `1` as at the place `0`. -/
theorem flipEquivalence_apply_next_place : ∀ C : KnotComplex (Fin 2), C.alexander = 0 →
    ∀ e, IsFlipEquivalence C e → ∀ (x y : Fin 2)
      (h₁ : (x, (1 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (h₀ : (x, (0 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (k₁ : (y, (1 : ℤ)) ∈ regionBasis C.alexander bRegion)
      (k₀ : (y, (0 : ℤ)) ∈ regionBasis C.alexander bRegion),
      e (single ⟨(x, 1), h₁⟩ 1) ⟨(y, 1), k₁⟩ = e (single ⟨(x, 0), h₀⟩ 1) ⟨(y, 0), k₀⟩ :=
  fun C hA e he => isHomotopyEquiv_places_planted C hA e he.1

/-- A flip equivalence has no terms of lower degree. -/
theorem flipEquivalence_apply_lower : ∀ C : KnotComplex (Fin 2), C.maslov = 0 →
    ∀ e, IsFlipEquivalence C e → ∀ (x y : Fin 2)
      (h : (x, (1 : ℤ)) ∈ regionBasis C.alexander bRegion')
      (k : (y, (0 : ℤ)) ∈ regionBasis C.alexander bRegion),
      e (single ⟨(x, 1), h⟩ 1) ⟨(y, 0), k⟩ = 0 :=
  fun C hM e he => isHomotopyEquiv_lower_planted C hM e he.1

end Smallest

/-- The line `i = 0` lies in the region `i ≥ 0`. -/
theorem bRegion_line : ((0, -1) : ℤ × ℤ) ∈ bRegion := by
  simp [bRegion]

/-- A generator of Alexander grading one at the place `-1` has the level `(-1, 0)`: it is in
`C{j ≥ 0}` and not in `C{i ≥ 0}`. -/
theorem region_basis_alexander_one : ∀ C : KnotComplex Unit, C.alexander = 1 →
    (((), -1) : Unit × ℤ) ∈ (region C bRegion' isUpperSet_bRegion'.ordConnected).basis ∧
      (((), -1) : Unit × ℤ) ∉ (region C bRegion isUpperSet_bRegion.ordConnected).basis := by
  intro C h
  simp [regionBasis, bRegion, bRegion', h]

/-- The identity is no variable: `U` lowers the grading. -/
theorem gradedUComplex_U_ne_id :
    ∀ P : GradedUComplex (Unit × ℤ), P.basis.Nonempty → P.U ≠ LinearMap.id := by
  intro P ⟨p, hp⟩ h
  have := P.U_homogeneous ⟨p, hp⟩ ⟨p, hp⟩ (by simp [h])
  omega

/-- An arrow with coefficient `U` sends `[x₁, 1]` to `[x₀, 0]` in `C{i ≥ 0}`. -/
theorem region_differential_arrow_U : ∀ C : KnotComplex (Fin 2),
    C.differential (single 1 1) = single 0 (MvPolynomial.X 0) →
    ∀ (h1 : (((1 : Fin 2), 1) : Fin 2 × ℤ) ∈ regionBasis C.alexander bRegion)
      (h0 : (((0 : Fin 2), 0) : Fin 2 × ℤ) ∈ regionBasis C.alexander bRegion),
      (region C bRegion isUpperSet_bRegion.ordConnected).differential
          (single ⟨((1 : Fin 2), 1), h1⟩ 1)
        ⟨((0 : Fin 2), 0), h0⟩ = 1 := by
  intro C hC h1 h0
  show projection (infinityDifferential C.differential) _ _ (single ⟨_, h1⟩ 1) _ = 1
  rw [projection_apply_single, infinityDifferential_single, hC,
    show (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl, toInfinity_single_monomial]
  simp

end KnotFloer.MappingConeTests
