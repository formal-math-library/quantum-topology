import Canon.AGS.Monodromy
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra.Sanity
import Canon.Lemmas.AGS.BoundaryAlgebra
import Canon.Lemmas.AGS.Normalisation
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.CoendAlgebra.CrossedFlat
import Canon.Lemmas.CoendAlgebra.CrossedTorus
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.CoendAlgebra.SingleObjLine
import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct
import Canon.Lemmas.FurtherTheory.AGS.CrossedFraming
import Canon.Lemmas.FurtherTheory.AGS.FramingValues
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Models.FurtherTheory.AGS.GeneratorUnit
import Canon.TensorCat.Ribbon
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Tests for quantum monodromies

* The graph algebra is the unit algebra in genus `0` without marked points, and one more marked
  point is one more tensor factor, the coend; its loops pass each other by the linked crossing
  within a handle and by the braiding otherwise.  The matrices of a loop multiply by the fusion of
  their objects and are dinatural, so they satisfy the reflection equation and the source's first
  relation for Clebsch–Gordan maps in dual bases.
* The generators of the source: at a root `κ` of the ribbon element `v = θ⁻¹` they satisfy its first
  relation with the Clebsch–Gordan maps normalised by `κ`, the loop algebra acts on every object by
  `κ⁻¹` times the double braiding, and on an irreducible object `κ` is a number `c` with `c * c = v`
  by which the matrices of the coend are divided.
* The matrices of a loop are invertible, so the loop around the cilium has exactly one monodromy in
  every genus and for all marked points if `κ` is a root of the ribbon element, and none otherwise.
  Times `κ` it depends only on `κ²`.  In genus `0` it is `κ⁻¹` times the product of the unframed
  loops, so with one marked point it is the loop around that point.  It satisfies the relations of
  the loop algebra, which maps to the graph algebra: on the sphere in every braided category, in
  every genus in a modular one, for all marked points, since one more point multiplies it by the
  loop around that point and the coend is a bialgebra.
* A choice of the roots `κ_J` combines to exactly one framing factor, and the semion category has
  one.  In crossed sets a power of the degree is such a root when the exponent of the group is odd.
* On the free crossed set of degree `1` the monodromy around the cilium of the torus is the element
  `d c⁻¹ d⁻¹ c`, for loops that carry `c` and `d`; in a group of order `1029` this tells the order
  and orientation of the loops, and in genus `2` the order of the handles.
* In the crossed sets of an abelian group the monodromy of the loop around the cilium of the torus
  is `κ⁻¹`, so its product with `κ` carries no charge; for the group of order `3` the twist is such
  a root, and without the framing the product around the cilium is not the unit matrix.  A loop is
  never the monodromy around the cilium.
* For vector spaces a monodromy at `V` is a matrix with entries in the algebra and the product is
  the matrix product.  Matrices live at every representation, the reducible ones included, but in a
  fusion category a natural family is the same as a choice at the irreducible ones.
-/

namespace AGS.MonodromySanity

open CategoryTheory MonoidalCategory BraidedCategory MomentMapModels MonObj
open CategoryTheory.CrossedRel
open FurtherTheory.AGS FurtherTheory.CrossedFraming

attribute [local instance] isLeftAdjoint_actionLeft_unit

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {κ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The monodromy of the loop around the cilium is unique. -/
theorem isBoundaryMonodromy_unique {g m : ℕ} {M N : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (hN : IsBoundaryMonodromy κ F g m N) : M = N := by
  obtain ⟨-, B, A, hB, hA, rfl⟩ := hM
  obtain ⟨-, B', A', hB', hA', rfl⟩ := hN
  obtain rfl : B = B' := funext fun i => Units.ext ((hB i).trans (hB' i).symm)
  obtain rfl : A = A' := funext fun i => Units.ext ((hA i).trans (hA' i).symm)
  rfl

/-- The matrices of a loop have inverse matrices. -/
theorem exists_inverse_loopMonodromy (κ : 𝟭 C ≅ 𝟭 C) {n : ℕ} (P : GluingPattern n)
    (F : CoendAlgebra C) (i : Fin n) :
    ∃ N, loopMonodromy κ P F i * N = 1 ∧ N * loopMonodromy κ P F i = 1 :=
  ⟨_, (loopUnit κ P F i).mul_inv, (loopUnit κ P F i).inv_mul⟩

/-- **In every genus and for every number of marked points the loop around the cilium has exactly
one monodromy** if `κ` is a root of the ribbon element, and none otherwise. -/
theorem existsUnique_isBoundaryMonodromy_iff (κ : 𝟭 C ≅ 𝟭 C) (F : CoendAlgebra C) (g m : ℕ) :
    (∃! M, IsBoundaryMonodromy κ F g m M) ↔ TensorCat.IsRibbon (κ ≪≫ κ).symm := by
  let u := loopUnit κ (graphPattern g m) F
  refine ⟨fun ⟨_, h, _⟩ => h.1, fun hκ => ?_⟩
  exact ⟨_, ⟨hκ, fun i => u (Fin.castAdd m ⟨2 * i, by omega⟩),
    fun i => u (Fin.castAdd m ⟨2 * i + 1, by omega⟩), fun _ => rfl, fun _ => rfl, rfl⟩,
    fun _ h => isBoundaryMonodromy_unique h ⟨hκ, _, _, fun _ => rfl, fun _ => rfl, rfl⟩⟩

/-- In genus `0` without marked points the loop around the cilium is contractible: its monodromy
is `κ⁻¹` times the unit matrix. -/
theorem isBoundaryMonodromy_zero_iff (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    (M : Monodromy (graphAlgebra F 0).X) :
    IsBoundaryMonodromy κ F 0 0 M ↔ M = Monodromy.scale κ (-1) 1 := by
  constructor
  · rintro ⟨-, B, A, -, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨hκ, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- The monodromy of a loop times `κ` is the matrix of the coend. -/
theorem scale_loopMonodromy (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) {n : ℕ} (P : GluingPattern n)
    (i : Fin n) : Monodromy.scale κ 1 (loopMonodromy κ P F i) = generator P F i := by
  rw [loopMonodromy_eq_scale hκ, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero]

/-- For an automorphism that is no root of the ribbon element the loops keep the matrices of the
coend by default. -/
theorem loopMonodromy_of_not_isRibbon (hκ : ¬ TensorCat.IsRibbon (κ ≪≫ κ).symm) {n : ℕ}
    (P : GluingPattern n) (i : Fin n) : loopMonodromy κ P F i = generator P F i :=
  if_neg hκ

/-- On the sphere with one marked point the loop around the cilium is the loop around the point. -/
theorem isBoundaryMonodromy_one_point (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) :
    IsBoundaryMonodromy κ F 0 1 (loopMonodromy κ (graphPattern 0 1) F 0) := by
  refine ⟨hκ, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  simp [Monodromy.scale_zero, List.finRange_succ]

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- An even power of an automorphism is a power of its square. -/
theorem scale_two_mul {A : C} (p : ℤ) (M : Monodromy A) :
    Monodromy.scale κ (2 * p) M = Monodromy.scale (κ ≪≫ κ) p M :=
  funext fun V => by
    show _ ◁ ((show Aut V from κ.app V) ^ (2 * p)).hom ≫ _ =
      _ ◁ ((show Aut V from (κ ≪≫ κ).app V) ^ p).hom ≫ _
    rw [zpow_mul, zpow_two]
    rfl

/-- `κ` times the monodromy around the cilium is a power of `κ²`, the ribbon element, times the
commutators and the product of the unframed loops. -/
theorem scale_boundary {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) :
    ∃ a b : Fin g → (Monodromy (graphAlgebra F g m).X)ˣ,
      (∀ i, (a i).1 = generator (graphPattern g m) F (Fin.castAdd m ⟨2 * i, by omega⟩)) ∧
      (∀ i, (b i).1 = generator (graphPattern g m) F (Fin.castAdd m ⟨2 * i + 1, by omega⟩)) ∧
      Monodromy.scale κ 1 M = Monodromy.scale (κ ≪≫ κ) (2 * g)
        (((List.finRange g).map fun i => a i * (b i)⁻¹ * (a i)⁻¹ * b i).prod.1 *
          ((List.finRange m).map fun j =>
            generator (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod) := by
  obtain ⟨hκ, B, A, hB, hA, rfl⟩ := hM
  let z := Monodromy.scalarUnit (A := (graphAlgebra F g m).X) κ
  let G : Fin m → Monodromy (graphAlgebra F g m).X :=
    fun j => generator (graphPattern g m) F (Fin.natAdd (2 * g) j)
  have hu : ∀ (u : (Monodromy (graphAlgebra F g m).X)ˣ) (i : Fin (2 * g + m)),
      u.1 = loopMonodromy κ (graphPattern g m) F i →
        (u * z 1).1 = generator (graphPattern g m) F i := fun u i h => by
    show u.1 * Monodromy.scale κ 1 1 = _
    rw [Monodromy.mul_scale_one, h, scale_loopMonodromy hκ]
  have hz : z 1 * z (-1) = 1 := Units.ext <| by
    show Monodromy.scale κ 1 1 * Monodromy.scale κ (-1) 1 = 1
    rw [Monodromy.mul_scale_one, Monodromy.scale_scale, neg_add_cancel, Monodromy.scale_zero]
  have hc : ∀ (u : (Monodromy (graphAlgebra F g m).X)ˣ) (i : Fin (2 * g + m)),
      u.1 = loopMonodromy κ (graphPattern g m) F i → Commute (z (-1)) (u * z 1) :=
    fun u i h => Units.ext (by
      rw [Units.val_mul (z (-1)), Units.val_mul (u * z 1), hu u i h]
      exact commute_scale_one_generator F κ (-1) _ i)
  have key : ∀ l : List (Fin m),
      (l.map fun j => loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod =
        Monodromy.scale κ (-(l.length : ℤ)) (l.map G).prod := by
    intro l
    induction l with
    | nil => exact (Monodromy.scale_zero κ _).symm
    | cons j l ih =>
      have hl : Commute (Monodromy.scale κ (-1) 1) (l.map G).prod :=
        Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
          exact commute_scale_one_generator F κ _ _ _
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [ih, loopMonodromy_eq_scale hκ]
      show Monodromy.scale κ (-1) (G j) * _ = _
      rw [← Monodromy.mul_scale_one κ (-1) (G j), ← Monodromy.mul_scale_one κ _ (l.map G).prod,
        _root_.mul_assoc, ← _root_.mul_assoc (Monodromy.scale κ (-1) 1), hl.eq,
        _root_.mul_assoc (l.map G).prod, Monodromy.mul_scale_one κ (-(l.length : ℤ)),
        Monodromy.scale_scale, ← _root_.mul_assoc, Monodromy.mul_scale_one]
      congr 1
      push_cast
      ring
  refine ⟨fun i => B i * z 1, fun i => A i * z 1, fun i => hu _ _ (hB i), fun i => hu _ _ (hA i),
    ?_⟩
  have hw : ∀ i, B i * (A i)⁻¹ * (B i)⁻¹ * A i =
      B i * z 1 * (A i * z 1)⁻¹ * (B i * z 1)⁻¹ * (A i * z 1) := fun i => by
    have h := commutator_mul_central (hc _ _ (hB i)) (hc _ _ (hA i))
    simpa only [_root_.mul_assoc _ (z 1) (z (-1)), hz, _root_.mul_one] using h
  rw [key, List.length_finRange, Monodromy.scale_scale, ← scale_two_mul,
    ← Monodromy.mul_scale_one κ (-(m : ℤ)), ← _root_.mul_assoc, Monodromy.mul_scale_one,
    Monodromy.scale_scale]
  simp only [← hw]
  congr 1
  ring

/-- On the sphere, whatever the number of marked points, `κ` times the monodromy around the cilium
is the product of the unframed loops around the points. -/
theorem scale_boundary_sphere {m : ℕ} {M : Monodromy (graphAlgebra F 0 m).X}
    (hM : IsBoundaryMonodromy κ F 0 m M) :
    Monodromy.scale κ 1 M =
      ((List.finRange m).map fun j => generator (graphPattern 0 m) F (Fin.natAdd (2 * 0) j)).prod :=
    by
  obtain ⟨a, b, -, -, e⟩ := scale_boundary hM
  rw [e]
  simp [Monodromy.scale_zero]

/-- The choice of the root is harmless: two roots of one ribbon element give the same loops and
the same monodromy around the cilium, once each is multiplied by its root. -/
theorem scale_boundary_root {κ' : 𝟭 C ≅ 𝟭 C} (h : κ ≪≫ κ = κ' ≪≫ κ') {g m : ℕ}
    {M M' : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hM' : IsBoundaryMonodromy κ' F g m M') :
    Monodromy.scale κ 1 M = Monodromy.scale κ' 1 M' := by
  obtain ⟨a, b, ha, hb, e⟩ := scale_boundary hM
  obtain ⟨a', b', ha', hb', e'⟩ := scale_boundary hM'
  obtain rfl : a = a' := funext fun i => Units.ext ((ha i).trans (ha' i).symm)
  obtain rfl : b = b' := funext fun i => Units.ext ((hb i).trans (hb' i).symm)
  rw [e, e', h]

omit [RightRigidCategory C] in
/-- In genus `0` without marked points the graph algebra is the unit algebra. -/
theorem graphAlgebra_zero : graphAlgebra F 0 = 𝟙_ (Mon C) :=
  rfl

/-- The product of the `i`-th and the `j`-th copy of the coend in the graph algebra. -/
noncomputable def factorMul (F : CoendAlgebra C) (g m : ℕ) (i j : Fin (2 * g + m)) :
    F.X ⊗ F.X ⟶ (graphAlgebra F g m).X :=
  (factorIncl F.one _ i ⊗ₘ factorIncl F.one _ j) ≫ μ[(graphAlgebra F g m).X]

omit [RightRigidCategory C] in
/-- The exchange relations of the loop algebra: the second loop of the torus passes the first by
the linked crossing, and the loops of a later handle pass those of an earlier one by the
braiding. -/
theorem graphAlgebra_exchange :
    factorMul F 1 0 1 0 = F.linkedCrossing.hom ≫ factorMul F 1 0 0 1 ∧
      ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val →
        factorMul F 2 0 j i = (β_ F.X F.X).hom ≫ factorMul F 2 0 i j := by
  refine ⟨?_, fun i j hi hj => ?_⟩
  · have h := GluingPatternAlgebraSanity.algebra_incl_cross F
      (GluingPattern.puncturedTorus.rep 1) 0 1 (by decide)
    simp only [← factorIncl_eq] at h
    exact h.trans (congrArg (· ≫ _) (by
      unfold GluingPattern.crossing
      rw [dif_pos (by decide), if_pos (by decide)]))
  · have h := GluingPatternAlgebraSanity.algebra_incl_cross F
      (GluingPattern.puncturedTorus.rep 2) i j (Fin.lt_def.2 (by omega))
    simp only [← factorIncl_eq] at h
    refine h.trans (congrArg (· ≫ _) ?_)
    have key : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val →
        (GluingPattern.puncturedTorus.rep 2).foot (.inl i) <
            (GluingPattern.puncturedTorus.rep 2).foot (.inr i) ∧
          (GluingPattern.puncturedTorus.rep 2).foot (.inr i) <
            (GluingPattern.puncturedTorus.rep 2).foot (.inl j) ∧
          (GluingPattern.puncturedTorus.rep 2).foot (.inl j) <
            (GluingPattern.puncturedTorus.rep 2).foot (.inr j) := by decide
    obtain ⟨k₁, k₂, k₃⟩ := key i j hi hj
    unfold GluingPattern.crossing
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
    simp only [Fin.eta]
    rw [if_neg (fun h' => absurd h'.2.1 (not_lt.2 k₂.le)),
      if_neg (fun h' => absurd (k₁.trans k₂) (not_lt.2 h'.1.le)),
      if_neg (fun h' => absurd (h'.2.1.trans h'.2.2) (not_lt.2 k₂.le)),
      if_neg (fun h' => absurd (k₁.trans k₂) (not_lt.2 h'.1.le)),
      if_pos ⟨k₁, k₂, k₃⟩]

omit [RightRigidCategory C] in
/-- With one marked point in genus `0` the graph algebra is the loop algebra: the embedding of the
coend respects products and units. -/
theorem graphAlgebra_loop :
    factorMul F 0 1 0 0 = F.mul ≫ factorIncl F.one 1 0 ∧
      F.one ≫ factorIncl F.one 1 0 = η[(graphAlgebra F 0 1).X] := by
  rw [factorIncl_eq]
  exact GluingPatternAlgebraSanity.algebra_incl_same F (graphPattern 0 1) 0

omit [RightRigidCategory C] in
/-- The loop around a marked point passes the loops of the handle and of the other marked points
by the braiding. -/
theorem graphAlgebra_marked_exchange :
    (∀ i : Fin 3, i.val < 2 →
      factorMul F 1 1 2 i = (β_ F.X F.X).hom ≫ factorMul F 1 1 i 2) ∧
      factorMul F 0 2 1 0 = (β_ F.X F.X).hom ≫ factorMul F 0 2 0 1 := by
  have key : ∀ {n : ℕ} (P : GluingPattern n) (i j : Fin n), i < j →
      P.foot (.inl i) < P.foot (.inr i) → P.foot (.inr i) < P.foot (.inl j) →
      P.foot (.inl j) < P.foot (.inr j) →
      (factorIncl F.one n j ⊗ₘ factorIncl F.one n i) ≫ μ[(GluingPattern.algebra P F).X] =
        (β_ F.X F.X).hom ≫ (factorIncl F.one n i ⊗ₘ factorIncl F.one n j) ≫
          μ[(GluingPattern.algebra P F).X] := fun {n} P i j hij k₁ k₂ k₃ => by
    have h := GluingPatternAlgebraSanity.algebra_incl_cross F P i j hij
    simp only [← factorIncl_eq] at h
    refine h.trans (congrArg (· ≫ _) ?_)
    unfold GluingPattern.crossing
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
    simp only [Fin.eta]
    rw [if_neg (fun h' => absurd h'.2.1 (not_lt.2 k₂.le)),
      if_neg (fun h' => absurd (k₁.trans k₂) (not_lt.2 h'.1.le)),
      if_neg (fun h' => absurd (h'.2.1.trans h'.2.2) (not_lt.2 k₂.le)),
      if_neg (fun h' => absurd (k₁.trans k₂) (not_lt.2 h'.1.le)),
      if_pos ⟨k₁, k₂, k₃⟩]
  have hi : ∀ i : Fin 3, i.val < 2 →
      (graphPattern 1 1).foot (.inl i) < (graphPattern 1 1).foot (.inr i) ∧
        (graphPattern 1 1).foot (.inr i) < (graphPattern 1 1).foot (.inl 2) := by decide
  exact ⟨fun i h => key (graphPattern 1 1) i 2 (Fin.lt_def.2 h) (hi i h).1 (hi i h).2 (by decide),
    key (graphPattern 0 2) 0 1 (by decide) (by decide) (by decide) (by decide)⟩

/-- The product `M¹ N²` of the matrices of `M` at `V` and of `N` at `W`: the entries multiply in the
algebra and all indices stay. -/
def prodAt {A : C} [MonObj A] (M N : Monodromy A) (V W : C) :
    ((Vᘁ : C) ⊗ V) ⊗ (Wᘁ : C) ⊗ W ⟶ A :=
  (M V ⊗ₘ N W) ≫ μ[A]

/-- Functoriality: the matrices of one loop at two objects multiply to the matrix at their tensor
product. -/
theorem generator_fusion {n : ℕ} (P : GluingPattern n) (i : Fin n) (V W : C) :
    prodAt (generator P F i) (generator P F i) V W =
      coendBraid Vᘁ V Wᘁ W ≫ @CoendAlgebra.ι C _ _ _ F (V ⊗ W) hasRightDualTensor ≫
        factorIncl F.one n i := by
  have h := (GluingPatternAlgebraSanity.algebra_incl_same F P i).1
  simp only [← factorIncl_eq] at h
  refine ((congrArg (· ≫ μ[(GluingPattern.algebra P F).X])
    (tensorHom_comp_tensorHom _ _ _ _).symm).trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg ((F.ι V ⊗ₘ F.ι W) ≫ ·) h).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (F.mul_ι V W))).trans
      (Category.assoc _ _ _))

/-- Functoriality of the normalised generators: the matrices of one loop at `V` and `W` multiply
to the coend's matrix at `V ⊗ W` times `κ_V⁻¹` and `κ_W⁻¹`. -/
theorem loopMonodromy_fusion (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) {n : ℕ} (P : GluingPattern n)
    (i : Fin n) (V W : C) :
    prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) V W =
      ((Vᘁ : C) ◁ κ.inv.app V ⊗ₘ (Wᘁ : C) ◁ κ.inv.app W) ≫
        coendBraid Vᘁ V Wᘁ W ≫ @CoendAlgebra.ι C _ _ _ F (V ⊗ W) hasRightDualTensor ≫
          factorIncl F.one n i := by
  have h : ∀ X : C, loopMonodromy κ P F i X = (Xᘁ : C) ◁ κ.inv.app X ≫ generator P F i X :=
    loopMonodromy_apply hκ P F i
  exact ((congrArg₂ (fun a b => (a ⊗ₘ b) ≫ μ[(GluingPattern.algebra P F).X]) (h V) (h W)).trans
    ((congrArg (· ≫ μ[(GluingPattern.algebra P F).X])
      (tensorHom_comp_tensorHom _ _ _ _).symm).trans (Category.assoc _ _ _))).trans
        (congrArg (((Vᘁ : C) ◁ κ.inv.app V ⊗ₘ (Wᘁ : C) ◁ κ.inv.app W) ≫ ·)
          (generator_fusion P i V W))

/-- The matrices of a loop are natural in the object, as intertwiners require. -/
theorem generator_natural {n : ℕ} (P : GluingPattern n) (i : Fin n) {V W : C} (f : V ⟶ W) :
    fᘁ ▷ V ≫ generator P F i V = (Wᘁ : C) ◁ f ≫ generator P F i W :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ factorIncl F.one n i) (F.dinatural V W f)).trans (Category.assoc _ _ _))

/-- The first relation of the graph algebra for Clebsch–Gordan maps in dual bases: with maps `c a`
of `V ⊗ W` to `K a` and `c' a` back, whose composites add up to the identity, the matrices of the
coend at `V` and `W` multiply to the sum of the `(c' a) M (c a)`. -/
theorem generator_clebschGordan [Preadditive C] [MonoidalPreadditive C] {n : ℕ}
    (P : GluingPattern n) (i : Fin n) {V W : C} {I : Type*} [Fintype I] {K : I → C}
    (c : ∀ a, V ⊗ W ⟶ K a) (c' : ∀ a, K a ⟶ V ⊗ W) (h : ∑ a, c a ≫ c' a = 𝟙 (V ⊗ W)) :
    prodAt (generator P F i) (generator P F i) V W =
      coendBraid Vᘁ V Wᘁ W ≫ ∑ a,
        (@rightAdjointMate C _ _ (K a) (V ⊗ W) _ hasRightDualTensor (c' a) ⊗ₘ c a) ≫
          generator P F i (K a) := by
  have key : ∀ {D X : C} (j : D ⊗ V ⊗ W ⟶ X) {K' : I → C} (m : ∀ a, D ⟶ K' a)
      (j' : ∀ a, K' a ⊗ K a ⟶ X), (∀ a, m a ▷ K a ≫ j' a = D ◁ c' a ≫ j) →
        j = ∑ a, (m a ⊗ₘ c a) ≫ j' a := fun {D X} j {K'} m j' d => by
    calc j = D ◁ (∑ a, c a ≫ c' a) ≫ j := by rw [h, whiskerLeft_id, Category.id_comp]
      _ = _ := by
        rw [whiskerLeft_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by
          rw [whiskerLeft_comp_assoc, ← d, tensorHom_def', Category.assoc]
  exact (generator_fusion P i V W).trans (congrArg _ (key _ _ _ fun a =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ factorIncl F.one n i)
      (@CoendAlgebra.dinatural C _ _ _ F (K a) (V ⊗ W) _ hasRightDualTensor (c' a))).trans
        (Category.assoc _ _ _))))

omit [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The braid of the product of two matrices is invertible. -/
theorem isIso_coendBraid (a b c d : C) : IsIso (coendBraid a b c d) := by
  unfold coendBraid
  infer_instance

/-- The indices of a product of two matrices, in the order of the two factors. -/
noncomputable def unbraid (V W : C) :
    ((Wᘁ : C) ⊗ (Vᘁ : C)) ⊗ V ⊗ W ⟶ ((Vᘁ : C) ⊗ V) ⊗ (Wᘁ : C) ⊗ W :=
  have := isIso_coendBraid Vᘁ V Wᘁ W
  inv (coendBraid Vᘁ V Wᘁ W)

/-- The exchange relation of one loop with itself, the reflection equation: the products of its
matrices at two objects in the two orders differ by the braidings of the two objects. -/
theorem loopMonodromy_reflection (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) {n : ℕ}
    (P : GluingPattern n) (i : Fin n) (V W : C) :
    @rightAdjointMate C _ _ (V ⊗ W) (W ⊗ V) hasRightDualTensor hasRightDualTensor (β_ V W).hom ▷
          (V ⊗ W) ≫ unbraid V W ≫ prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) V W =
      ((Vᘁ : C) ⊗ (Wᘁ : C)) ◁ (β_ V W).hom ≫ unbraid W V ≫
        prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) W V := by
  have key : ∀ {D D' Z Z' X : C} {m : D ⟶ D'} {b : Z ⟶ Z'} {k : Z ⟶ Z} {k' : Z' ⟶ Z'}
      {p p' : D' ⊗ Z ⟶ X} {q q' : D ⊗ Z' ⟶ X}, m ▷ Z ≫ p = D ◁ b ≫ q → k ≫ b = b ≫ k' →
        p' = D' ◁ k ≫ p → q' = D ◁ k' ≫ q → m ▷ Z ≫ p' = D ◁ b ≫ q' := by
    rintro D D' Z Z' X m b k k' p _ q _ h hk rfl rfl
    rw [← whisker_exchange_assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc, hk,
      MonoidalCategory.whiskerLeft_comp_assoc]
  have hU : ∀ V W : C, unbraid V W ≫ prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) V W =
      ((Wᘁ : C) ⊗ (Vᘁ : C)) ◁ (κ.inv.app V ⊗ₘ κ.inv.app W) ≫
        @CoendAlgebra.ι C _ _ _ F (V ⊗ W) hasRightDualTensor ≫ factorIncl F.one n i := by
    intro V W
    have := isIso_coendBraid Vᘁ V Wᘁ W
    refine (IsIso.inv_comp_eq _).2 ((loopMonodromy_fusion hκ P i V W).trans ?_)
    have e := coendBraid_naturality (𝟙 (Vᘁ : C)) (κ.inv.app V) (𝟙 (Wᘁ : C)) (κ.inv.app W)
    rw [id_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom] at e
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))
  have d := @CoendAlgebra.dinatural C _ _ _ F (V ⊗ W) (W ⊗ V) hasRightDualTensor hasRightDualTensor
    (β_ V W).hom
  exact key ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ factorIncl F.one n i) d).trans
    (Category.assoc _ _ _)))
    (BraidedCategory.braiding_naturality (κ.inv.app V) (κ.inv.app W)) (hU V W) (hU W V)

omit [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Double braidings with one object are multiplicative. -/
theorem isActionFamily_doubleBraiding (W : C) :
    IsActionFamily fun V : C => (β_ V W).hom ≫ (β_ W V).hom where
  natural f := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  tensor U V := by
    rw [← monodromy_tensor_left]
    simp
  unit := by simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- The loop algebra acts on every object `W`, the monodromy at `V` by `κ_V⁻¹` times the double
braiding of `V` and `W`. -/
theorem exists_loop_representation (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) (F : CoendAlgebra C)
    (W : C) :
    ∃ D : (graphAlgebra F 0 1).X ⊗ W ⟶ W,
      μ[(graphAlgebra F 0 1).X] ▷ W ≫ D = (α_ _ _ W).hom ≫ _ ◁ D ≫ D ∧
      η[(graphAlgebra F 0 1).X] ▷ W ≫ D = (λ_ W).hom ∧
      ∀ V : C, matrixOperator D (loopMonodromy κ (graphPattern 0 1) F 0 V) =
        κ.inv.app V ▷ W ≫ (β_ V W).hom ≫ (β_ W V).hom := by
  have hφ := isActionFamily_doubleBraiding W
  obtain ⟨b, hb⟩ := exists_action_of_natural F _ hφ.natural
  have hone := hφ.one_comp hb
  refine ⟨iterAction (fun _ => b) 1, ?_, ?_, fun V => ?_⟩
  · exact tensorPowMul_comp_iterAction 1 (fun _ _ => hφ.mul_comp hb) fun i j hij hj => by omega
  · exact tensorPowUnit_comp_iterAction 1 fun _ _ => hone
  · rw [loopMonodromy_apply hκ]
    refine (matrixOperator_whiskerLeft _ _ _).trans (congrArg _ (matrixOperator_eq _ _ ?_))
    change (F.ι V ≫ factorIncl F.one 1 0) ▷ W ≫ iterAction (fun _ => b) 1 = _
    rw [comp_whiskerRight_assoc, factorIncl_comp_iterAction 1 fun _ _ => hone, hb]

end General

section Line

open SingleObjLine

attribute [local instance] SingleObj.commMonoidalCategory lineBraided lineRightRigid lineTensorLeft

/-- On the line the unit of a tensor power is the identity. -/
theorem tensorPowUnit_line : ∀ n,
    (show Multiplicative ℤ from GluingPattern.tensorPowUnit lineCoend.one n) = 1
  | 0 => rfl
  | n + 1 => by
    show (show Multiplicative ℤ from GluingPattern.tensorPowUnit lineCoend.one n) * 1 * 1 = 1
    rw [tensorPowUnit_line n]
    rfl

/-- On the line every embedding of a factor is the identity. -/
theorem factorIncl_line : ∀ (n : ℕ) (i : Fin n),
    (show Multiplicative ℤ from factorIncl lineCoend.one n i) = 1
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [factorIncl, Fin.lastCases_last]
      show (show Multiplicative ℤ from GluingPattern.tensorPowUnit lineCoend.one n) * 1 = 1
      rw [tensorPowUnit_line]
      rfl
    | cast i =>
      simp only [factorIncl, Fin.lastCases_castSucc]
      show (show Multiplicative ℤ from factorIncl lineCoend.one n i) * 1 * 1 = 1
      rw [factorIncl_line n i]
      rfl

/-- On the line every loop is the unit matrix. -/
theorem generator_line {n : ℕ} (P : GluingPattern n) (i : Fin n) :
    generator P lineCoend i = 1 := by
  funext V
  show ε_ V (Vᘁ : Line) ≫ factorIncl lineCoend.one n i = ε_ V (Vᘁ : Line) ≫ _
  congr 1
  exact (factorIncl_line n i).trans
    (show (1 : Multiplicative ℤ) = GluingPattern.tensorPowUnit lineCoend.one n from
      (tensorPowUnit_line n).symm)

/-- On the line the `n`-th power of the twist is `n`. -/
theorem lineTwist_zpow (V : Line) (n : ℤ) :
    (show Multiplicative ℤ from ((show Aut V from lineTwist.app V) ^ n).hom) =
      Multiplicative.ofAdd n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one]
    show (show Multiplicative ℤ from ((show Aut V from lineTwist.app V) ^ (n : ℤ)).hom) *
      Multiplicative.ofAdd (1 : ℤ) = _
    rw [ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one]
    show (show Multiplicative ℤ from ((show Aut V from lineTwist.app V) ^ (-(n : ℤ))).hom) *
      Multiplicative.ofAdd (-1 : ℤ) = _
    rw [ih]
    rfl

end Line

section Group

variable (G : Type) [Group G]

/-- The left adjoints of the tensor products in crossed sets. -/
instance isLeftAdjoint_tensorLeft (X : CrossedRel G) : (tensorLeft X).IsLeftAdjoint :=
  (ihom.adjunction X).isLeftAdjoint

/-- The twist of crossed sets: a point is moved by its degree. -/
def degTwist : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G) :=
  NatIso.ofComponents
    (fun X => isoOfEquiv
      { toFun := fun x => X.deg x • x
        invFun := fun x => (X.deg x)⁻¹ • x
        left_inv := fun x => by
          dsimp only
          rw [X.deg_smul, mul_inv_cancel_right, inv_smul_smul]
        right_inv := fun x => by
          dsimp only
          rw [X.deg_smul, inv_inv, inv_mul_cancel, _root_.one_mul, smul_inv_smul] }
      (fun g x => by
        show X.deg (g • x) • g • x = g • X.deg x • x
        rw [X.deg_smul, smul_smul, smul_smul, inv_mul_cancel_right])
      fun x => by
        show X.deg (X.deg x • x) = X.deg x
        rw [X.deg_smul, mul_inv_cancel_right])
    fun {X Y} f => hom_ext fun x y => by
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨X.deg x • x, rfl, by
          have h := smul_rel f (X.deg x) hz
          rwa [deg_eq f hz] at h ⊢⟩
      · rintro ⟨_, rfl, h⟩
        refine ⟨(X.deg x)⁻¹ • y, (rel_smul_left f _).1 h, ?_⟩
        show Y.deg ((X.deg x)⁻¹ • y) • (X.deg x)⁻¹ • y = y
        have hd : X.deg x = Y.deg y := by
          rw [← deg_eq f h]
          show X.deg x = X.deg (X.deg x • x)
          rw [X.deg_smul, mul_inv_cancel_right]
        rw [Y.deg_smul, hd, inv_inv, inv_mul_cancel, _root_.one_mul, smul_inv_smul]

/-- The twist of crossed sets is the first power of the degree. -/
theorem degTwist_eq : degTwist G = degPow G 1 :=
  Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y => by
    show X.deg x • x = y ↔ X.deg x ^ (1 : ℤ) • x = y
    rw [zpow_one]))

/-- The twist of crossed sets is a ribbon structure. -/
theorem isRibbon_degTwist : TensorCat.IsRibbon (degTwist G) := by
  rw [degTwist_eq]
  exact isRibbon_degPow_one G

/-- In the crossed sets of a nontrivial group the identity is no root of the ribbon element, so for
it nothing is a monodromy around the cilium. -/
theorem not_isBoundaryMonodromy_refl [Nontrivial G] (g m : ℕ)
    (M : Monodromy (graphAlgebra (crossedCoend G) g m).X) :
    ¬ IsBoundaryMonodromy (Iso.refl (𝟭 (CrossedRel G))) (crossedCoend G) g m M := fun h => by
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  have e : 𝟙 (orbit s ⊗ orbit s) = (β_ (orbit s) (orbit s)).hom ≫ (β_ _ _).hom := by
    simpa using h.1.1 (orbit s) (orbit s)
  have h1 : Hom.rel (𝟙 (orbit s ⊗ orbit s)) ((1, 1) : G × G) ((1, 1) : G × G) := rfl
  rw [e] at h1
  obtain ⟨q, rfl, hq⟩ := h1
  have h2 : 1 * s * 1⁻¹ * 1 = 1 := congrArg Prod.snd hq
  exact hs (by simpa using h2)

/-- The loop algebra of the torus in crossed sets. -/
noncomputable abbrev L : Mon (CrossedRel G) :=
  GluingPattern.algebra (GluingPattern.puncturedTorus.rep 1) (crossedCoend G)

/-- A point of the loop algebra of the torus. -/
abbrev pt (p q : CoendPt G) : (PUnit × CoendPt G) × CoendPt G := ((PUnit.unit, p), q)

theorem crossing_rep_one {n : CrossedRel G} (L N : n ⊗ n ≅ n ⊗ n) :
    (GluingPattern.puncturedTorus.rep 1).crossing L N 0 1 = L.hom := by
  unfold GluingPattern.crossing
  rw [dif_pos (by decide), if_pos (by decide)]

theorem rel_linked (p q : CoendPt G) (r : CoendPt G × CoendPt G) :
    Hom.rel (crossedCoend G).linkedCrossing.hom ((p, q) : CoendPt G × CoendPt G) r ↔
      r = linkedPt p q :=
  rel_of_isLinkedCrossing (L := (crossedCoend G).linkedCrossing)
    (fun V W _ _ => (crossedCoend G).ι_linkedCrossing_hom V W) p q r

/-- The product of two factors of a tensor power, on points. -/
theorem rel_tensorPowMul_two {F : CrossedRel G} (m : F ⊗ F ⟶ F)
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (x u y v r t : F.α) :
    Hom.rel (GluingPattern.tensorPowMul (fun _ => m) c 2)
        ((((PUnit.unit, x), u), ((PUnit.unit, y), v)) :
          ((PUnit × F.α) × F.α) × ((PUnit × F.α) × F.α))
        (((PUnit.unit, r), t) : (PUnit × F.α) × F.α) ↔
      ∃ (a b : F.α), Hom.rel (c 0 1) ((u, y) : F.α × F.α) ((a, b) : F.α × F.α) ∧
        Hom.rel m ((x, a) : F.α × F.α) r ∧ Hom.rel m ((b, v) : F.α × F.α) t := by
  simp only [GluingPattern.tensorPowMul, GluingPattern.passAcross, GluingPattern.tensorPow,
    rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_associator_inv,
    rel_tensorHom, rel_leftUnitor_hom, rel_leftUnitor_inv, rel_rightUnitor_hom, exists_tensor,
    exists_eq_left']
  constructor
  · rintro ⟨_, _, _, _, _, _, ⟨h0, _, _, _, _, ⟨⟨_, _, _, ⟨h3, rfl⟩, _, _, _, ⟨rfl, h4⟩, h5⟩, rfl⟩,
        h6⟩,
      ⟨_, _, _, _, ⟨rfl, _, _, _, ⟨h7, rfl⟩, h8⟩, -, h9⟩, h10⟩
    simp only [Prod.mk.injEq] at h0 h3 h5 h6 h7 h8
    obtain ⟨-, rfl⟩ := h0
    obtain ⟨-, rfl⟩ := h3
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h5
    obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := h6
    obtain ⟨-, rfl⟩ := h7
    obtain ⟨-, rfl, rfl⟩ := h8
    exact ⟨_, _, h4, h9, h10⟩
  · rintro ⟨a, b, h, h1, h2⟩
    exact ⟨PUnit.unit, x, PUnit.unit, a, b, v, ⟨rfl, PUnit.unit, a, b, v, ⟨⟨PUnit.unit, u, y,
      ⟨rfl, rfl⟩, PUnit.unit, a, b, ⟨rfl, h⟩, rfl⟩, rfl⟩, rfl⟩,
      ⟨PUnit.unit, PUnit.unit, x, a, ⟨rfl, PUnit.unit, x, a, ⟨rfl, rfl⟩, rfl⟩, rfl, h1⟩, h2⟩

/-- The product of matrices contracts the second index of the first matrix with the first index
of the second. -/
theorem rel_monodromy_mul {A : CrossedRel G} [MonObj A] (M N : Monodromy A) (V : CrossedRel G)
    (v w : V.α) (q : A.α) :
    Hom.rel ((M * N) V) ((v, w) : V.α × V.α) q ↔
      ∃ (u : V.α) (a b : A.α), Hom.rel (M V) ((v, u) : V.α × V.α) a ∧
        Hom.rel (N V) ((u, w) : V.α × V.α) b ∧ Hom.rel μ[A] ((a, b) : A.α × A.α) q := by
  let Δ' : (Vᘁ : CrossedRel G) ⊗ V ⟶ ((Vᘁ : CrossedRel G) ⊗ V) ⊗ ((Vᘁ : CrossedRel G) ⊗ V) :=
    (Vᘁ : CrossedRel G) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : CrossedRel G) ▷ V ≫ (α_ V Vᘁ V).hom) ≫
      (α_ _ _ _).inv
  have e : (M * N) V = Δ' ≫ M V ▷ _ ≫ A ◁ N V ≫ μ[A] := by
    show (matrixComonoid V).comul ≫ _ = _
    congr 1
    show (Vᘁ : CrossedRel G) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : CrossedRel G) ▷ V) ⊗≫ 𝟙 _ = Δ'
    simp only [Δ']
    monoidal
  rw [e]
  simp only [Δ', rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
    rel_associator_inv, rel_leftUnitor_inv, rel_coevaluation, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨x, y, x', y', ⟨v₁, u₁, u₂, w₁, ⟨rfl, a, b, c, ⟨rfl, rfl⟩, h⟩, h'⟩,
      a', x'', y'', ⟨h₁, hrfl⟩, c', d', ⟨rfl, h₂⟩, h₃⟩
    simp only [_root_.Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj hrfl
    exact ⟨_, _, _, h₁, h₂, h₃⟩
  · rintro ⟨u, a, b, h₁, h₂, h₃⟩
    exact ⟨v, u, u, w, ⟨v, u, u, w, ⟨rfl, u, u, w, ⟨rfl, rfl⟩, rfl⟩, rfl⟩,
      a, u, w, ⟨h₁, rfl⟩, a, b, ⟨rfl, h₂⟩, h₃⟩

/-- The unit matrix, on points. -/
theorem rel_monodromy_one {A : CrossedRel G} [MonObj A] (V : CrossedRel G) (v w : V.α)
    (q : A.α) :
    Hom.rel ((1 : Monodromy A) V) ((v, w) : V.α × V.α) q ↔
      v = w ∧ Hom.rel η[A] PUnit.unit q := by
  show Hom.rel ((ε_ V (Vᘁ : CrossedRel G)) ≫ η[A]) _ _ ↔ _
  simp only [rel_comp, rel_evaluation]
  exact ⟨fun ⟨y, h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨PUnit.unit, h, h'⟩⟩

/-- The unit of the loop algebra of the torus, on points. -/
theorem rel_one (r t : CoendPt G) :
    Hom.rel η[(L G).X] PUnit.unit (pt G r t) ↔ r.base = 1 ∧ t.base = 1 := by
  show Hom.rel (GluingPattern.tensorPowUnit (crossedCoend G).one 2) _ _ ↔ _
  simp only [GluingPattern.tensorPowUnit, GluingPattern.tensorPow]
  constructor
  · rintro ⟨_, _, ⟨_, _, ⟨h, h'⟩⟩, h''⟩
    exact ⟨h', h''⟩
  · rintro ⟨h, h'⟩
    exact ⟨(PUnit.unit, PUnit.unit), rfl, ⟨(PUnit.unit, PUnit.unit), rfl, rfl, h⟩, h'⟩

/-- The monodromy of the first loop, on points. -/
theorem rel_generator_zero (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel (generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 V)
        ((v, w) : V.α × V.α) (pt G r t) ↔
      (r.base = V.deg v ∧ r.move • v = w) ∧ t.base = 1 := by
  show Hom.rel (coendι V ≫ factorIncl (crossedCoend G).one 2 (Fin.castSucc (Fin.last 0))) _ _ ↔ _
  simp only [factorIncl, Fin.lastCases_castSucc, Fin.lastCases_last]
  constructor
  · rintro ⟨p, ⟨v', hv, hb, hm⟩, ⟨p', _⟩, hp, ⟨⟨_, p''⟩, hp', _, hpr⟩, hu⟩
    obtain rfl : v = v' := hv
    obtain rfl : p = p' := congrArg
          _root_.Prod.fst ((rel_rightUnitor_inv _ _ _).1 hp)
    obtain rfl : p = p'' := congrArg _root_.Prod.snd ((rel_leftUnitor_inv _ _ _).1 hp')
    obtain rfl : p = r := hpr
    exact ⟨⟨hb, hm.symm⟩, hu⟩
  · rintro ⟨⟨hb, hm⟩, hu⟩
    exact ⟨r, ⟨v, rfl, hb, hm.symm⟩, (r, PUnit.unit), rfl,
      ⟨(PUnit.unit, r), rfl, rfl, rfl⟩, hu⟩

/-- The monodromy of the second loop, on points. -/
theorem rel_generator_one (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel (generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 1 V)
        ((v, w) : V.α × V.α) (pt G r t) ↔
      r.base = 1 ∧ (t.base = V.deg v ∧ t.move • v = w) := by
  show Hom.rel (coendι V ≫ factorIncl (crossedCoend G).one 2 (Fin.last 1)) _ _ ↔ _
  simp only [factorIncl, Fin.lastCases_last]
  constructor
  · rintro ⟨p, ⟨v', hv, hb, hm⟩, ⟨_, p'⟩, hp, ⟨⟨_, _⟩, _, _, hu⟩, hpr⟩
    obtain rfl : v = v' := hv
    obtain rfl : p = p' := congrArg
          _root_.Prod.snd ((rel_leftUnitor_inv _ _ _).1 hp)
    obtain rfl : p = t := hpr
    exact ⟨hu, hb, hm.symm⟩
  · rintro ⟨hu, hb, hm⟩
    exact ⟨t, ⟨v, rfl, hb, hm.symm⟩, (PUnit.unit, t), rfl,
      ⟨(PUnit.unit, PUnit.unit), rfl, rfl, hu⟩, rfl⟩

/-- Two matrices of points are equal when they agree at every pair of points. -/
theorem monodromy_hom_ext {A : CrossedRel G} {M N : Monodromy A}
    (h : ∀ (V : CrossedRel G) (v w : V.α) (q : A.α),
      Hom.rel (M V) ((v, w) : V.α × V.α) q ↔ Hom.rel (N V) ((v, w) : V.α × V.α) q) : M = N :=
  funext fun V => hom_ext fun p q => h V p.1 p.2 q

/-- Every loop of every graph is an invertible matrix. -/
theorem exists_unit_generator {n : ℕ} (P : GluingPattern n) (i : Fin n) :
    ∃ u : (Monodromy (GluingPattern.algebra P (crossedCoend G)).X)ˣ,
      (u : Monodromy _) = generator P (crossedCoend G) i :=
  isUnit_generator P _ i

/-- The embedding of a factor, on flat points. -/
theorem rel_factorIncl_flat : ∀ (n : ℕ) (i : Fin n) (a : G)
    (q : (GluingPattern.tensorPow (coend G) n).α),
    Hom.rel (factorIncl (crossedCoend G).one n i) (⟨1, a⟩ : CoendPt G) q ↔
      ∃ c, q = flatPt n c ∧ c i = a
  | 0, i => i.elim0
  | n + 1, i => by
    rintro a ⟨q, b⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [factorIncl, Fin.lastCases_last]
      constructor
      · rintro ⟨⟨_, p⟩, hp, h, hb⟩
        obtain rfl : (⟨1, a⟩ : CoendPt G) = p := congrArg
          _root_.Prod.snd ((rel_leftUnitor_inv _ _ _).1 hp)
        obtain rfl : (⟨1, a⟩ : CoendPt G) = b := hb
        obtain ⟨c, rfl⟩ := (rel_tensorPowUnit_iff n _).1 h
        exact ⟨Fin.snoc c a, by simp [flatPt]; rfl, Fin.snoc_last _ _⟩
      · rintro ⟨c, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h
        exact ⟨(PUnit.unit, ⟨1, c (Fin.last n)⟩), rfl, (rel_tensorPowUnit_iff n _).2 ⟨_, rfl⟩, rfl⟩
    | cast i =>
      simp only [factorIncl, Fin.lastCases_castSucc]
      constructor
      · rintro ⟨⟨p, _⟩, hp, h, hb⟩
        obtain rfl : (⟨1, a⟩ : CoendPt G) = p := congrArg
          _root_.Prod.fst ((rel_rightUnitor_inv _ _ _).1 hp)
        obtain ⟨c, rfl, rfl⟩ := (rel_factorIncl_flat n i a q).1 h
        obtain ⟨b, d⟩ := b
        obtain rfl : b = 1 := hb
        exact ⟨Fin.snoc c d, by simp [flatPt]; rfl, Fin.snoc_castSucc _ _ _⟩
      · rintro ⟨c, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h
        exact ⟨(⟨1, c i.castSucc⟩, PUnit.unit), rfl,
          (rel_factorIncl_flat n i _ _).2 ⟨_, rfl, rfl⟩, rfl⟩

variable {n : ℕ} {P : GluingPattern n}

/-- A matrix on the free crossed set of degree `1` is given by the elements `f c` that carry the
first index to the second, when the loops carry the elements `c`. -/
def IsFreeValue (M : Monodromy (GluingPattern.algebra P (crossedCoend G)).X)
    (f : (Fin n → G) → G) : Prop :=
  ∀ (v w : G) (q : (GluingPattern.tensorPow (coend G) n).α),
    Hom.rel (M (orbit (1 : G))) ((v, w) : G × G) q ↔ ∃ c, q = flatPt n c ∧ f c * v = w

/-- The monodromy of a loop carries the element of that loop. -/
theorem isFreeValue_generator (i : Fin n) :
    IsFreeValue G (generator P (crossedCoend G) i) fun c => c i := by
  intro v w q
  show Hom.rel (coendι (orbit (1 : G)) ≫ factorIncl (crossedCoend G).one n i) _ _ ↔ _
  constructor
  · rintro ⟨⟨b, a⟩, ⟨v', hv, hb, hw⟩, h⟩
    obtain rfl : v = v' := hv
    obtain rfl : b = 1 := hb.trans (by simp)
    obtain ⟨c, rfl, rfl⟩ := (rel_factorIncl_flat G n i a q).1 h
    exact ⟨c, rfl, hw.symm⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨⟨1, c i⟩, ⟨v, rfl, by simp, h.symm⟩, (rel_factorIncl_flat G n i _ _).2 ⟨c, rfl, rfl⟩⟩

/-- The crossings of the gluing pattern exchange flat points. -/
def Flips (P : GluingPattern n) : Prop :=
  ∀ i j, i < j → j < n → FlipsFlat (G := G)
    (P.crossing (crossedCoend G).linkedCrossing (crossedCoend G).nestedCrossing i j)

/-- The product of two matrices carries the product of their elements. -/
theorem isFreeValue_mul (hP : Flips G P)
    {M N : Monodromy (GluingPattern.algebra P (crossedCoend G)).X} {f g : (Fin n → G) → G}
    (hM : IsFreeValue G M f) (hN : IsFreeValue G N g) :
    IsFreeValue G (M * N) fun c => g c * f c := by
  intro v w q
  refine (rel_monodromy_mul G M N (orbit (1 : G)) v w q).trans ?_
  constructor
  · rintro ⟨m, a, b, h₁, h₂, h₃⟩
    obtain ⟨c, rfl, e₁⟩ := (hM v m a).1 h₁
    obtain ⟨d, rfl, e₂⟩ := (hN m w b).1 h₂
    obtain ⟨rfl, rfl⟩ := (rel_tensorPowMul_flatPt _ n hP c d q).1 h₃
    exact ⟨c, rfl, by rw [_root_.mul_assoc, e₁, e₂]⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨f c * v, flatPt n c, flatPt n c, (hM _ _ _).2 ⟨c, rfl, rfl⟩,
      (hN _ _ _).2 ⟨c, rfl, by rw [← _root_.mul_assoc]; exact h⟩,
      (rel_tensorPowMul_flatPt _ n hP c c _).2 ⟨rfl, rfl⟩⟩

/-- The inverse of the monodromy of a loop carries the inverse element. -/
theorem isFreeValue_inv (hP : Flips G P) {i : Fin n}
    (u : (Monodromy (GluingPattern.algebra P (crossedCoend G)).X)ˣ)
    (hu : u.1 = generator P (crossedCoend G) i) :
    IsFreeValue G (u⁻¹).1 fun c => (c i)⁻¹ := by
  classical
  let N : Monodromy (GluingPattern.algebra P (crossedCoend G)).X :=
    Function.update (u⁻¹).1 (orbit (1 : G)) (flatBack n i)
  have hN : IsFreeValue G N fun c => (c i)⁻¹ := fun v w q => by
    rw [show N (orbit (1 : G)) = flatBack n i from Function.update_self ..]
    exact Iff.rfl
  have h₁ : (u.1 * N) (orbit (1 : G)) = (1 : Monodromy _) (orbit (1 : G)) := hom_ext fun p q => by
    refine ((isFreeValue_mul G hP (hu ▸ isFreeValue_generator G i) hN) p.1 p.2 q).trans ?_
    refine Iff.trans ?_ (rel_monodromy_one G _ p.1 p.2 q).symm
    refine Iff.trans ?_ (and_congr_right fun _ => (rel_tensorPowUnit_iff n q).symm)
    simp only [inv_mul_cancel, _root_.one_mul]
    exact ⟨fun ⟨c, hq, h⟩ => ⟨h, c, hq⟩, fun ⟨h, c, hq⟩ => ⟨c, hq, h⟩⟩
  have h₂ : ((u⁻¹).1 * (u.1 * N)) (orbit (1 : G)) = ((u⁻¹).1 * 1) (orbit (1 : G)) :=
    hom_ext fun p q => by
      refine (rel_monodromy_mul G _ _ (orbit (1 : G)) p.1 p.2 q).trans
        (Iff.trans ?_ (rel_monodromy_mul G _ _ (orbit (1 : G)) p.1 p.2 q).symm)
      rw [h₁]
  rw [← _root_.mul_assoc, Units.inv_mul, _root_.one_mul, _root_.mul_one] at h₂
  intro v w q
  rw [← h₂]
  exact hN v w q

/-- The powers of the degree fix a crossed set of degree `1`. -/
theorem degPow_app_free (k : ℕ) : (degPow G k).app (orbit (1 : G)) = Iso.refl _ :=
  Iso.ext (hom_ext fun (x y : G) => by
    show (orbit (1 : G)).deg x ^ (k : ℤ) * x = y ↔ x = y
    simp)

/-- The twist of degrees fixes a crossed set of degree `1`. -/
theorem degTwist_app_free : (degTwist G).app (orbit (1 : G)) = Iso.refl _ := by
  rw [degTwist_eq]
  exact degPow_app_free G 1

/-- The framing is the identity on a crossed set of degree `1`. -/
theorem framing_free (k p : ℕ) :
    ((show End (orbit (1 : G)) from (degPow G k ≪≫ degPow G k).symm.inv.app _) ^ p :
      End (orbit (1 : G))) = 𝟙 _ := by
  have h : (degPow G k).hom.app (orbit (1 : G)) = 𝟙 _ :=
    congrArg Iso.hom (degPow_app_free G k)
  rw [show (show End (orbit (1 : G)) from (degPow G k ≪≫ degPow G k).symm.inv.app _) = 1 from ?_,
    one_pow, End.one_def]
  show (degPow G k).hom.app _ ≫ (degPow G k).hom.app _ = 𝟙 _
  rw [h]
  exact Category.id_comp _

/-- On the free crossed set of degree `1` the powers of the framing act trivially. -/
theorem scale_free (k : ℕ) (p : ℤ) {A : CrossedRel G} (M : Monodromy A) :
    Monodromy.scale (degPow G k) p M (orbit (1 : G)) = M (orbit (1 : G)) := by
  show (_ : CrossedRel G) ◁ ((show Aut _ from (degPow G k).app _) ^ p).hom ≫ _ = _
  rw [show (show Aut _ from (degPow G k).app (orbit (1 : G))) = (1 : Aut _) from
    degPow_app_free G k, one_zpow]
  show (_ : CrossedRel G) ◁ 𝟙 _ ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_id]
  exact Category.id_comp _

/-- All crossings exchange flat points when, of two loops, the later starts after the earlier and
is linked with it or lies behind it. -/
theorem flips_of_feet {n : ℕ} (P : GluingPattern n)
    (h : ∀ i j : Fin n, i < j → P.foot (.inl i) < P.foot (.inl j) ∧
      (P.foot (.inl j) < P.foot (.inr i) ∧ P.foot (.inr i) < P.foot (.inr j) ∨
        P.foot (.inl i) < P.foot (.inr i) ∧ P.foot (.inr i) < P.foot (.inl j) ∧
          P.foot (.inl j) < P.foot (.inr j))) : Flips G P := by
  intro i j hij hj
  obtain ⟨h, h'⟩ := h ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij
  unfold GluingPattern.crossing
  rw [dif_pos ⟨hij.trans hj, hj⟩]
  rcases h' with ⟨k₁, k₂⟩ | ⟨k₁, k₂, k₃⟩
  · rw [if_pos ⟨h, k₁, k₂⟩]
    exact flipsFlat_linkedCrossing
  · rw [if_neg fun e => absurd e.2.1 (not_lt.2 k₂.le), if_neg fun e => absurd h (not_lt.2 e.1.le),
      if_neg fun e => absurd (e.2.1.trans e.2.2) (not_lt.2 k₂.le),
      if_neg fun e => absurd h (not_lt.2 e.1.le), if_pos ⟨k₁, k₂, k₃⟩]
    exact flipsFlat_braiding

/-- In genus `1` and `2` all crossings exchange flat points. -/
theorem flips_rep (g : ℕ) (hg : g ≤ 2) :
    Flips G (GluingPattern.puncturedTorus.rep g) :=
  flips_of_feet G _ (by interval_cases g <;> decide)

/-- On the free crossed set of degree `1` the monodromy around the cilium of genus `2` is that of
the handles in their order: the first handle acts first. -/
theorem isFreeValue_boundary_two {n : ℕ} {M : Monodromy (graphAlgebra (crossedCoend G) 2).X}
    (h : IsBoundaryMonodromy (degPow G n) (crossedCoend G) 2 0 M) :
    IsFreeValue (P := GluingPattern.puncturedTorus.rep 2) G M fun c =>
      (c ⟨3, by decide⟩ * (c ⟨2, by decide⟩)⁻¹ * (c ⟨3, by decide⟩)⁻¹ * c ⟨2, by decide⟩) *
      (c ⟨1, by decide⟩ * (c ⟨0, by decide⟩)⁻¹ * (c ⟨1, by decide⟩)⁻¹ * c ⟨0, by decide⟩) := by
  obtain ⟨-, a, b, ha, hb, hM⟩ := (isBoundaryMonodromy_unmarked_iff (crossedCoend G)
    (θ := (degPow G n ≪≫ degPow G n).symm) (Iso.symm_symm_eq _).symm _ M).1 h
  have hP := flips_rep G 2 le_rfl
  have hk := fun i => isFreeValue_mul G hP (isFreeValue_mul G hP (isFreeValue_mul G hP
    (ha i ▸ isFreeValue_generator G _) (isFreeValue_inv G hP (b i) (hb i)))
    (isFreeValue_inv G hP (a i) (ha i))) (hb i ▸ isFreeValue_generator G _)
  intro v w q
  rw [← scale_free G n 1 M, hM (orbit (1 : G)), framing_free, MonoidalCategory.whiskerLeft_id]
  refine Iff.trans ?_ ((isFreeValue_mul G hP (hk 0) (hk 1) v w q).trans ?_)
  · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.mul_one, Units.val_mul, Fin.succ_zero_eq_one]
    erw [Category.id_comp]
  · simp only [_root_.mul_assoc]
    exact Iff.rfl

/-- On the free crossed set of degree `1` the monodromy around the cilium of the torus is the
element `d c⁻¹ d⁻¹ c`, for loops that carry `c` and `d`. -/
theorem isFreeValue_boundary {n : ℕ} {M : Monodromy (L G).X}
    (h : IsBoundaryMonodromy (degPow G n) (crossedCoend G) 1 0 M) :
    IsFreeValue (P := GluingPattern.puncturedTorus.rep 1) G M fun c =>
      c ⟨1, by decide⟩ * (c ⟨0, by decide⟩)⁻¹ * (c ⟨1, by decide⟩)⁻¹ * c ⟨0, by decide⟩ := by
  obtain ⟨-, a, b, ha, hb, hM⟩ := (isBoundaryMonodromy_unmarked_iff (crossedCoend G)
    (θ := (degPow G n ≪≫ degPow G n).symm) (Iso.symm_symm_eq _).symm _ M).1 h
  have hP := flips_rep G 1 one_le_two
  have hk := isFreeValue_mul G hP (isFreeValue_mul G hP (isFreeValue_mul G hP
    (ha 0 ▸ isFreeValue_generator G _) (isFreeValue_inv G hP (b 0) (hb 0)))
    (isFreeValue_inv G hP (a 0) (ha 0))) (hb 0 ▸ isFreeValue_generator G _)
  intro v w q
  rw [← scale_free G n 1 M, hM (orbit (1 : G)), framing_free, MonoidalCategory.whiskerLeft_id]
  refine Iff.trans ?_ ((hk v w q).trans ?_)
  · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.mul_one, Units.val_mul]
    erw [Category.id_comp]
  · simp only [_root_.mul_assoc]
    exact Iff.rfl

/-- In the group of order `1029` a point can be moved by the tenth power of its degree. -/
def affineRoot : 𝟭 (CrossedRel Affine) ≅ 𝟭 (CrossedRel Affine) :=
  degPow Affine (10 : ℕ)

/-- This is a root of the inverse of the twist of degrees, because the exponent of the group is
`21`. -/
theorem affineRoot_twist : affineRoot ≪≫ affineRoot = (degTwist Affine).symm :=
  (degPow_sq (n := 10) Affine.pow_eq_one).trans (congrArg Iso.symm (degTwist_eq Affine).symm)

/-- The monodromy around the cilium exists for this root. -/
theorem exists_isBoundaryMonodromy_affineRoot (g m : ℕ) :
    ∃ M, IsBoundaryMonodromy affineRoot (crossedCoend Affine) g m M := by
  refine ((existsUnique_isBoundaryMonodromy_iff _ _ g m).2 ?_).exists
  rw [affineRoot_twist, Iso.symm_symm_eq]
  exact isRibbon_degTwist Affine

/-- The orientation of the loops matters: in the group of order `1029`, where `affineRoot` is a root
of the ribbon element, the monodromy around the cilium of the torus exists and is not the product
in the order `b a⁻¹ b⁻¹ a`. -/
theorem boundary_orientation :
    TensorCat.IsRibbon (degTwist Affine) ∧ affineRoot ≪≫ affineRoot = (degTwist Affine).symm ∧
      ∃ M : Monodromy (L Affine).X, IsBoundaryMonodromy affineRoot (crossedCoend _) 1 0 M ∧
        ¬ IsFreeValue (P := GluingPattern.puncturedTorus.rep 1) _ M fun c =>
          c ⟨0, by decide⟩ * (c ⟨1, by decide⟩)⁻¹ * (c ⟨0, by decide⟩)⁻¹ * c ⟨1, by decide⟩ := by
  obtain ⟨M, h⟩ := exists_isBoundaryMonodromy_affineRoot 1 0
  refine ⟨isRibbon_degTwist _, affineRoot_twist, M, h, fun h' => ?_⟩
  have h₂ := (isFreeValue_boundary _ h 1 _ _).2 ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩], rfl, rfl⟩
  obtain ⟨c, hc, h₃⟩ := (h' 1 _ _).1 h₂
  obtain rfl := flatPt_injective 2 hc
  revert h₃
  decide +kernel

/-- The order of the handles matters: in genus `2` the first handle acts first.  In the group of
order `1029`, with the class generator and a triple in the first coordinate on the first handle
and the class generator and one in the second coordinate on the second, the monodromy around the
cilium carries `1` to the product of the two commutators in this order and not in the other. -/
theorem boundary_handle_order :
    ∃ M, IsBoundaryMonodromy affineRoot (crossedCoend _) 2 0 M ∧
      Hom.rel (M (orbit (1 : Affine)))
        (((1 : Affine), (.second * .dilation⁻¹ * .second⁻¹ * .dilation) *
          (.first * .dilation⁻¹ * .first⁻¹ * .dilation)) : Affine × Affine)
        (flatPt 4 ![.dilation, .first, .dilation, .second]) := by
  obtain ⟨M, h⟩ := exists_isBoundaryMonodromy_affineRoot 2 0
  refine ⟨M, h, (isFreeValue_boundary_two _ h _ _ _).2 ⟨_, rfl, ?_⟩⟩
  decide +kernel

/-- With two marked points on the sphere the monodromy around the cilium carries the product of
the loops, the first loop at the vertex acting first. -/
theorem isFreeValue_boundary_sphere {n : ℕ} {M : Monodromy (graphAlgebra (crossedCoend G) 0 2).X}
    (h : IsBoundaryMonodromy (degPow G n) (crossedCoend G) 0 2 M) :
    IsFreeValue (P := graphPattern 0 2) G M fun c => c ⟨1, by decide⟩ * c ⟨0, by decide⟩ := by
  have hP : Flips G (graphPattern 0 2) := flips_of_feet G _ (by decide)
  intro v w q
  rw [← scale_free G n 1 M, scale_boundary_sphere h]
  refine Iff.trans ?_ (isFreeValue_mul G hP (isFreeValue_generator G _)
    (isFreeValue_generator G _) v w q)
  simp [List.finRange_succ]

/-- With a handle and a marked point the loop around the point comes after the handle. -/
theorem isFreeValue_boundary_marked {n : ℕ} {M : Monodromy (graphAlgebra (crossedCoend G) 1 1).X}
    (h : IsBoundaryMonodromy (degPow G n) (crossedCoend G) 1 1 M) :
    IsFreeValue (P := graphPattern 1 1) G M fun c => c ⟨2, by decide⟩ *
      (c ⟨1, by decide⟩ * (c ⟨0, by decide⟩)⁻¹ * (c ⟨1, by decide⟩)⁻¹ * c ⟨0, by decide⟩) := by
  obtain ⟨a, b, ha, hb, hM⟩ := scale_boundary h
  have hP : Flips G (graphPattern 1 1) := flips_of_feet G _ (by decide)
  have hk := isFreeValue_mul G hP (isFreeValue_mul G hP (isFreeValue_mul G hP
    (ha 0 ▸ isFreeValue_generator G _) (isFreeValue_inv G hP (b 0) (hb 0)))
    (isFreeValue_inv G hP (a 0) (ha 0))) (hb 0 ▸ isFreeValue_generator G _)
  intro v w q
  replace hM : Monodromy.scale (degPow G n) 1 M =
    Monodromy.scale (degPow G n ≪≫ degPow G n) (2 * 1) _ := hM
  rw [← scale_free G n 1 M, hM, ← scale_two_mul, scale_free]
  refine Iff.trans ?_ ((isFreeValue_mul G hP hk
    (isFreeValue_generator G (Fin.natAdd (2 * 1) (0 : Fin 1))) v w q).trans ?_)
  · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.mul_one, Units.val_mul]
  · simp only [_root_.mul_assoc]
    exact Iff.rfl

/-- The order of the loops around the marked points matters, as does their place after the
handles: in the group of order `1029` the monodromy around the cilium carries `1` to the product
of two loops, and of a commutator and a loop, in this order and not in the other. -/
theorem boundary_marked_order :
    (∃ M, IsBoundaryMonodromy affineRoot (crossedCoend _) 0 2 M ∧
      Hom.rel (M (orbit (1 : Affine)))
        (((1 : Affine), .first * .dilation) : Affine × Affine)
        (flatPt 2 ![.dilation, .first])) ∧
    ∃ M, IsBoundaryMonodromy affineRoot (crossedCoend _) 1 1 M ∧
      Hom.rel (M (orbit (1 : Affine)))
        (((1 : Affine), .dilation *
          (.first * .dilation⁻¹ * .first⁻¹ * .dilation)) : Affine × Affine)
        (flatPt 3 ![.dilation, .first, .dilation]) := by
  obtain ⟨M, h⟩ := exists_isBoundaryMonodromy_affineRoot 0 2
  obtain ⟨N, h'⟩ := exists_isBoundaryMonodromy_affineRoot 1 1
  refine ⟨⟨M, h, (isFreeValue_boundary_sphere _ h _ _ _).2 ⟨_, rfl, ?_⟩⟩,
    ⟨N, h', (isFreeValue_boundary_marked _ h' _ _ _).2 ⟨_, rfl, ?_⟩⟩⟩ <;>
  decide +kernel

end Group

section Crossed

variable (G : Type) [CommGroup G]

theorem linkedPt_comm (p q : CoendPt G) :
    linkedPt p q = (⟨q.base, p.base * q.move⟩, ⟨p.base, p.move * q.base⟩) := by
  refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
    simp [linkedPt, CoendPt.twist, CoendPt.target, mul_comm, mul_left_comm]

/-- The product of the loop algebra of the torus of an abelian group, on points. -/
theorem rel_mul (x u y v r t : CoendPt G) :
    Hom.rel (μ[(L G).X]) (((pt G x u), (pt G y v)) :
        ((PUnit × CoendPt G) × CoendPt G) × ((PUnit × CoendPt G) × CoendPt G)) (pt G r t) ↔
      (x.move = u.base * y.move ∧ v.move = u.move * y.base) ∧
        r = ⟨x.base * y.base, x.move⟩ ∧ t = ⟨u.base * v.base, u.move * y.base⟩ := by
  let c := (GluingPattern.puncturedTorus.rep 1).crossing (crossedCoend G).linkedCrossing
    (crossedCoend G).nestedCrossing
  have hc : ∀ a b : CoendPt G, Hom.rel (c 0 1) ((u, y) : CoendPt G × CoendPt G)
      ((a, b) : CoendPt G × CoendPt G) ↔
      a = ⟨y.base, u.base * y.move⟩ ∧ b = ⟨u.base, u.move * y.base⟩ := fun a b => by
    have h := rel_linked G u y (a, b)
    rw [linkedPt_comm, _root_.Prod.mk.injEq] at h
    rw [show c 0 1 = (crossedCoend G).linkedCrossing.hom from crossing_rep_one G _ _]
    exact h
  refine (rel_tensorPowMul_two G (F := coend G) coendMul c x u y v r t).trans ?_
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := (hc a b).1 h
    obtain ⟨g1, rfl⟩ := (rel_coendMul _ _ _).1 h1
    obtain ⟨g2, rfl⟩ := (rel_coendMul _ _ _).1 h2
    rw [twist_eq_one, _root_.mul_one] at g1 g2
    exact ⟨⟨g1.symm, g2⟩, by simp [CoendPt.mul, twist_eq_one],
      by simp [CoendPt.mul, twist_eq_one]⟩
  · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨_, _, (hc _ _).2 ⟨rfl, rfl⟩,
      (rel_coendMul _ _ _).2 ⟨by simp [twist_eq_one, h1], by simp [CoendPt.mul, twist_eq_one]⟩,
      (rel_coendMul _ _ _).2 ⟨by simp [twist_eq_one, h2], by simp [CoendPt.mul, twist_eq_one]⟩⟩

omit G in
theorem deg_smul_comm {G : Type} [CommGroup G] (V : CrossedRel G) (g : G) (v : V.α) :
    V.deg (g • v) = V.deg v := by
  rw [V.deg_smul, mul_inv_cancel_comm]

theorem smul_pt_comm (g : G) (p : CoendPt G) : g • p = p :=
  CoendPt.ext (by rw [CoendPt.smul_base, mul_inv_cancel_comm])
    (by rw [CoendPt.smul_move, mul_inv_cancel_comm])

/-- A family of relations from the matrix units into the loop algebra of the torus, from
relations on points. -/
def ofPoints (R : ∀ V : CrossedRel G, V.α → V.α → CoendPt G → CoendPt G → Prop)
    (hd : ∀ {V : CrossedRel G} {v w : V.α} {r t : CoendPt G}, R V v w r t → V.deg v = V.deg w)
    (hs : ∀ {V : CrossedRel G} {v w : V.α} {r t : CoendPt G} (g : G),
      R V v w r t → R V (g • v) (g • w) r t) : Monodromy (L G).X := fun V =>
  (⟨fun p q => R V p.1 p.2 q.1.2 q.2,
    fun {p q} h => by
      show (V.deg p.1)⁻¹ * V.deg p.2 =
        1 * CoendPt.twist (G := G) q.1.2 * CoendPt.twist (G := G) q.2
      erw [hd h, inv_mul_cancel, twist_eq_one, twist_eq_one, _root_.mul_one, _root_.mul_one],
    fun g p q h => by
      show R V (g • (p.1 : V.α)) (g • (p.2 : V.α)) (g • (q.1.2 : CoendPt G)) (g • (q.2 : CoendPt G))
      erw [smul_pt_comm, smul_pt_comm]
      exact hs g h⟩ :
    Hom ((Vᘁ : CrossedRel G) ⊗ V) (L G).X)

/-- The inverse of the monodromy of the first loop: a loop run backwards. -/
def invZero : Monodromy (L G).X :=
  ofPoints G (fun V v w r t => r.base = (V.deg w)⁻¹ ∧ r.move • w = v ∧ t.base = 1)
    (fun h => by rw [← h.2.1, deg_smul_comm])
    (fun g h => ⟨by rw [deg_smul_comm]; exact h.1, by rw [smul_comm, h.2.1], h.2.2⟩)

/-- The inverse of the monodromy of the second loop: a loop run backwards. -/
def invOne : Monodromy (L G).X :=
  ofPoints G (fun V v w r t => r.base = 1 ∧ t.base = (V.deg w)⁻¹ ∧ t.move • w = v)
    (fun h => by rw [← h.2.2, deg_smul_comm])
    (fun g h => ⟨h.1, by rw [deg_smul_comm]; exact h.2.1, by rw [smul_comm, h.2.2]⟩)

/-- A relation into the loop algebra is known from its values at the pairs of points. -/
theorem monodromy_ext {M N : Monodromy (L G).X}
    (h : ∀ (V : CrossedRel G) (v w : V.α) (r t : CoendPt G),
      Hom.rel (M V) ((v, w) : V.α × V.α) (pt G r t) ↔
        Hom.rel (N V) ((v, w) : V.α × V.α) (pt G r t)) : M = N := by
  funext V
  exact hom_ext fun p q => h V p.1 p.2 q.1.2 q.2

/-- The product of two matrices in the loop algebra of the torus, on points. -/
theorem rel_mul_pt (M N : Monodromy (L G).X) (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel ((M * N) V) ((v, w) : V.α × V.α) (pt G r t) ↔
      ∃ (m : V.α) (x u y z : CoendPt G), Hom.rel (M V) ((v, m) : V.α × V.α) (pt G x u) ∧
        Hom.rel (N V) ((m, w) : V.α × V.α) (pt G y z) ∧
        (x.move = u.base * y.move ∧ z.move = u.move * y.base) ∧
        r = ⟨x.base * y.base, x.move⟩ ∧ t = ⟨u.base * z.base, u.move * y.base⟩ := by
  refine (rel_monodromy_mul G M N V v w (pt G r t)).trans ?_
  constructor
  · rintro ⟨m, ⟨⟨_, x⟩, u⟩, ⟨⟨_, y⟩, z⟩, h₁, h₂, h₃⟩
    exact ⟨m, x, u, y, z, h₁, h₂, (rel_mul G x u y z r t).1 h₃⟩
  · rintro ⟨m, x, u, y, z, h₁, h₂, h₃⟩
    exact ⟨m, pt G x u, pt G y z, h₁, h₂, (rel_mul G x u y z r t).2 h₃⟩

theorem rel_one_pt (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel ((1 : Monodromy (L G).X) V) ((v, w) : V.α × V.α) (pt G r t) ↔
      v = w ∧ r.base = 1 ∧ t.base = 1 := by
  exact ⟨fun h => ⟨((rel_monodromy_one G (A := (L G).X) V v w (pt G r t)).1 h).1,
      (rel_one G r t).1 ((rel_monodromy_one G (A := (L G).X) V v w (pt G r t)).1 h).2⟩,
    fun h => (rel_monodromy_one G (A := (L G).X) V v w (pt G r t)).2 ⟨h.1, (rel_one G r t).2 h.2⟩⟩

theorem generator_zero_mul_inv :
    generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 * invZero G = 1 := by
  refine monodromy_ext G fun V v w r t => ?_
  rw [rel_mul_pt, rel_one_pt]
  constructor
  · rintro ⟨m, x, u, y, z, hx, ⟨hy, hyw, hz⟩, ⟨h₁, -⟩, rfl, rfl⟩
    obtain ⟨⟨hx₁, hx₂⟩, hu⟩ := (rel_generator_zero G V v m x u).1 hx
    have hvw : v = w := by
      rw [hu, _root_.one_mul] at h₁
      exact MulAction.injective x.move (hx₂.trans (h₁ ▸ hyw.symm))
    refine ⟨hvw, ?_, ?_⟩
    · show x.base * y.base = 1
      rw [hx₁, hy, hvw, mul_inv_cancel]
    · show u.base * z.base = 1
      rw [hu, hz, _root_.one_mul]
  · rintro ⟨rfl, hr, ht⟩
    refine ⟨r.move • v, ⟨V.deg v, r.move⟩, ⟨1, t.move * V.deg v⟩, ⟨(V.deg v)⁻¹, r.move⟩,
      ⟨1, t.move⟩, (rel_generator_zero G V _ _ _ _).2 ⟨⟨rfl, rfl⟩, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨(_root_.one_mul _).symm, (mul_inv_cancel_right _ _).symm⟩, ?_, ?_⟩
    · exact CoendPt.ext (hr.trans (mul_inv_cancel _).symm) rfl
    · exact CoendPt.ext (ht.trans (_root_.one_mul _).symm) (mul_inv_cancel_right _ _).symm

theorem inv_mul_generator_zero :
    invZero G * generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 = 1 := by
  refine monodromy_ext G fun V v w r t => ?_
  rw [rel_mul_pt, rel_one_pt]
  constructor
  · rintro ⟨m, x, u, y, z, ⟨hx, hxm, hu⟩, hy, ⟨h₁, -⟩, rfl, rfl⟩
    obtain ⟨⟨hy₁, hy₂⟩, hz⟩ := (rel_generator_zero G V m w y z).1 hy
    have hu' : u.base = 1 := hu
    have hx' : x.base = (V.deg m)⁻¹ := hx
    have hxm' : x.move • m = v := hxm
    rw [hu', _root_.one_mul] at h₁
    refine ⟨hxm'.symm.trans (h₁ ▸ hy₂), ?_, ?_⟩
    · show x.base * y.base = 1
      rw [hx', hy₁, inv_mul_cancel]
    · show u.base * z.base = 1
      rw [hu', hz, _root_.one_mul]
  · rintro ⟨rfl, hr, ht⟩
    refine ⟨r.move⁻¹ • v, ⟨(V.deg v)⁻¹, r.move⟩, ⟨1, t.move * (V.deg v)⁻¹⟩, ⟨V.deg v, r.move⟩,
      ⟨1, t.move⟩, ⟨(congrArg _ (deg_smul_comm V _ v)).symm, smul_inv_smul _ _, rfl⟩,
      (rel_generator_zero G V _ _ _ _).2 ⟨⟨(deg_smul_comm V _ v).symm, smul_inv_smul _ _⟩, rfl⟩,
      ⟨(_root_.one_mul _).symm, (inv_mul_cancel_right _ _).symm⟩, ?_, ?_⟩
    · exact CoendPt.ext (hr.trans (inv_mul_cancel _).symm) rfl
    · exact CoendPt.ext (ht.trans (_root_.one_mul _).symm) (inv_mul_cancel_right _ _).symm

theorem generator_one_mul_inv :
    generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 1 * invOne G = 1 := by
  refine monodromy_ext G fun V v w r t => ?_
  rw [rel_mul_pt, rel_one_pt]
  constructor
  · rintro ⟨m, x, u, y, z, hx, ⟨hy, hz, hzw⟩, ⟨-, h₂⟩, rfl, rfl⟩
    obtain ⟨hx₁, hu₁, hu₂⟩ := (rel_generator_one G V v m x u).1 hx
    have hy' : y.base = 1 := hy
    have hz' : z.base = (V.deg w)⁻¹ := hz
    have hzw' : z.move • w = m := hzw
    rw [hy', _root_.mul_one] at h₂
    have hvw : v = w := MulAction.injective u.move (hu₂.trans (h₂ ▸ hzw'.symm))
    refine ⟨hvw, ?_, ?_⟩
    · show x.base * y.base = 1
      rw [hx₁, hy', _root_.one_mul]
    · show u.base * z.base = 1
      rw [hu₁, hz', hvw, mul_inv_cancel]
  · rintro ⟨rfl, hr, ht⟩
    refine ⟨t.move • v, ⟨1, r.move⟩, ⟨V.deg v, t.move⟩, ⟨1, (V.deg v)⁻¹ * r.move⟩,
      ⟨(V.deg v)⁻¹, t.move⟩, (rel_generator_one G V _ _ _ _).2 ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨(mul_inv_cancel_left _ _).symm, (_root_.mul_one _).symm⟩, ?_, ?_⟩
    · exact CoendPt.ext (hr.trans (_root_.one_mul _).symm) rfl
    · exact CoendPt.ext (ht.trans (mul_inv_cancel _).symm) (_root_.mul_one _).symm

theorem inv_mul_generator_one :
    invOne G * generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 1 = 1 := by
  refine monodromy_ext G fun V v w r t => ?_
  rw [rel_mul_pt, rel_one_pt]
  constructor
  · rintro ⟨m, x, u, y, z, ⟨hx, hu, hum⟩, hy, ⟨-, h₂⟩, rfl, rfl⟩
    obtain ⟨hy₁, hz₁, hz₂⟩ := (rel_generator_one G V m w y z).1 hy
    have hx' : x.base = 1 := hx
    have hu' : u.base = (V.deg m)⁻¹ := hu
    have hum' : u.move • m = v := hum
    rw [hy₁, _root_.mul_one] at h₂
    refine ⟨hum'.symm.trans (h₂ ▸ hz₂), ?_, ?_⟩
    · show x.base * y.base = 1
      rw [hx', hy₁, _root_.one_mul]
    · show u.base * z.base = 1
      rw [hu', hz₁, inv_mul_cancel]
  · rintro ⟨rfl, hr, ht⟩
    refine ⟨t.move⁻¹ • v, ⟨1, r.move⟩, ⟨(V.deg v)⁻¹, t.move⟩, ⟨1, V.deg v * r.move⟩,
      ⟨V.deg v, t.move⟩, ⟨rfl, (congrArg _ (deg_smul_comm V _ v)).symm, smul_inv_smul _ _⟩,
      (rel_generator_one G V _ _ _ _).2 ⟨rfl, (deg_smul_comm V _ v).symm, smul_inv_smul _ _⟩,
      ⟨(inv_mul_cancel_left _ _).symm, (_root_.mul_one _).symm⟩, ?_, ?_⟩
    · exact CoendPt.ext (hr.trans (_root_.one_mul _).symm) rfl
    · exact CoendPt.ext (ht.trans (inv_mul_cancel _).symm) (_root_.mul_one _).symm

/-- The first loop, as an invertible matrix. -/
noncomputable def unitZero : (Monodromy (L G).X)ˣ :=
  ⟨generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0, invZero G,
    generator_zero_mul_inv G, inv_mul_generator_zero G⟩

/-- The second loop, as an invertible matrix. -/
noncomputable def unitOne : (Monodromy (L G).X)ˣ :=
  ⟨generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 1, invOne G,
    generator_one_mul_inv G, inv_mul_generator_one G⟩

/-- The product `a b⁻¹ a⁻¹` of the loops, on points. -/
theorem rel_word_three (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel ((generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 * invOne G *
        invZero G) V) ((v, w) : V.α × V.α) (pt G r t) ↔
      r.base = 1 ∧ t.base = (V.deg v)⁻¹ ∧ v = (V.deg v * V.deg v * t.move) • w := by
  rw [rel_mul_pt]
  constructor
  · rintro ⟨m, x, u, y, z, h, ⟨hy, hym, hz⟩, ⟨h₁, -⟩, rfl, rfl⟩
    obtain ⟨m', x₁, u₁, y₁, z₁, hx, ⟨hy₁, hz₁, hzm⟩, ⟨g₁, g₂⟩, rfl, rfl⟩ :=
      (rel_mul_pt G _ _ V v m x u).1 h
    obtain ⟨⟨hx₁, hxm⟩, hu₁⟩ := (rel_generator_zero G V v m' x₁ u₁).1 hx
    have hy' : y.base = (V.deg w)⁻¹ := hy
    have hym' : y.move • w = m := hym
    have hz' : z.base = 1 := hz
    have hy₁' : y₁.base = 1 := hy₁
    have hz₁' : z₁.base = (V.deg m)⁻¹ := hz₁
    have hzm' : z₁.move • m = m' := hzm
    have hmv : V.deg m = V.deg v := by
      rw [← deg_smul_comm V z₁.move m, hzm', ← hxm, deg_smul_comm]
    have hwv : V.deg w = V.deg v := by rw [← deg_smul_comm V y.move w, hym', hmv]
    have h₁' : x₁.move = u₁.base * z₁.base * y.move := h₁
    rw [hu₁, hz₁', hmv, _root_.one_mul] at h₁'
    rw [hu₁, _root_.one_mul] at g₁
    rw [hy₁', _root_.mul_one] at g₂
    refine ⟨?_, ?_, ?_⟩
    · show x₁.base * y₁.base * y.base = 1
      rw [hx₁, hy₁', hy', hwv, _root_.mul_one, mul_inv_cancel]
    · show u₁.base * z₁.base * z.base = (V.deg v)⁻¹
      rw [hu₁, hz₁', hz', hmv, _root_.one_mul, _root_.mul_one]
    · show v = (V.deg v * V.deg v * (u₁.move * y₁.base * y.base)) • w
      rw [hy₁', hy', hwv, _root_.mul_one, ← g₂, mul_comm z₁.move, ← _root_.mul_assoc,
        mul_inv_cancel_right]
      apply MulAction.injective x₁.move
      change x₁.move • v = x₁.move • (V.deg v * z₁.move) • w
      rw [hxm, ← hzm', ← hym', smul_smul, smul_smul, h₁']
      congr 1
      rw [mul_comm z₁.move, _root_.mul_mul_mul_comm, inv_mul_cancel, _root_.one_mul]
  · rintro ⟨hr, ht, hvw⟩
    set A := V.deg v with hA
    have hwd : V.deg w = A := by rw [hA]; conv_rhs => rw [hvw, deg_smul_comm]
    refine ⟨(r.move * A) • w, ⟨A, r.move⟩, ⟨A⁻¹, t.move * A⟩, ⟨A⁻¹, r.move * A⟩, ⟨1, t.move⟩,
      (rel_mul_pt G _ _ V v ((r.move * A) • w) _ _).2 ⟨r.move • v, ⟨A, r.move⟩,
        ⟨1, t.move * A⟩, ⟨1, r.move⟩, ⟨A⁻¹, t.move * A⟩,
        (rel_generator_zero G V _ _ _ _).2 ⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, ?_, ?_⟩,
        ⟨(_root_.one_mul _).symm, (_root_.mul_one _).symm⟩, ?_, ?_⟩,
      ⟨(congrArg _ hwd).symm, rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · show A⁻¹ = (V.deg ((r.move * A) • w))⁻¹
      rw [deg_smul_comm, hwd]
    · show (t.move * A) • (r.move * A) • w = r.move • v
      rw [smul_smul]
      conv_rhs => rw [hvw, smul_smul]
      congr 1
      ac_rfl
    · exact CoendPt.ext (_root_.mul_one _).symm rfl
    · exact CoendPt.ext (_root_.one_mul _).symm (_root_.mul_one _).symm
    · show r.move = A⁻¹ * (r.move * A)
      rw [mul_comm r.move, inv_mul_cancel_left]
    · show t.move = t.move * A * A⁻¹
      rw [mul_inv_cancel_right]
    · exact CoendPt.ext (hr.trans (mul_inv_cancel _).symm) rfl
    · exact CoendPt.ext (ht.trans (_root_.mul_one _).symm) (mul_inv_cancel_right _ _).symm

/-- The product `a b⁻¹ a⁻¹ b` of the loops of the torus, on points: it is the unit of the algebra
after the square of the twist. -/
theorem rel_word (V : CrossedRel G) (v w : V.α) (r t : CoendPt G) :
    Hom.rel ((generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 * invOne G *
        invZero G * generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 1) V)
        ((v, w) : V.α × V.α) (pt G r t) ↔
      r.base = 1 ∧ t.base = 1 ∧ v = (V.deg v * V.deg v) • w := by
  rw [rel_mul_pt]
  constructor
  · rintro ⟨m, x, u, y, z, h, hy, ⟨-, h₂⟩, rfl, rfl⟩
    obtain ⟨hx, hu, hvm⟩ := (rel_word_three G V v m x u).1 h
    obtain ⟨hy₁, hz₁, hzm⟩ := (rel_generator_one G V m w y z).1 hy
    rw [hy₁, _root_.mul_one] at h₂
    refine ⟨?_, ?_, ?_⟩
    · show x.base * y.base = 1
      rw [hx, hy₁, _root_.one_mul]
    · show u.base * z.base = 1
      have hmv : V.deg m = V.deg v := by conv_rhs => rw [hvm, deg_smul_comm]
      rw [hu, hz₁, hmv, inv_mul_cancel]
    · rw [← hzm, h₂, smul_smul]
      exact hvm
  · rintro ⟨hr, ht, hvw⟩
    have hwd : V.deg w = V.deg v := by conv_rhs => rw [hvw, deg_smul_comm]
    refine ⟨t.move⁻¹ • w, ⟨1, r.move⟩, ⟨(V.deg v)⁻¹, t.move⟩, ⟨1, V.deg v * r.move⟩,
      ⟨V.deg v, t.move⟩, (rel_word_three G V _ _ _ _).2 ⟨rfl, rfl, ?_⟩,
      (rel_generator_one G V _ _ _ _).2
        ⟨rfl, by rw [deg_smul_comm, hwd], smul_inv_smul _ _⟩,
      ⟨(inv_mul_cancel_left _ _).symm, (_root_.mul_one _).symm⟩, ?_, ?_⟩
    · show v = (V.deg v * V.deg v * t.move) • t.move⁻¹ • w
      rw [smul_smul, mul_inv_cancel_right]
      exact hvw
    · exact CoendPt.ext (hr.trans (_root_.one_mul _).symm) rfl
    · exact CoendPt.ext (ht.trans (inv_mul_cancel _).symm) (_root_.mul_one _).symm

/-- The product `a b⁻¹ a⁻¹ b` of the loops of the torus, framed by the inverse square of the twist
of degrees, is the unit matrix. -/
theorem framed_word_eq_one (V : CrossedRel G) :
    (1 : Monodromy (L G).X) V = (Vᘁ : CrossedRel G) ◁
      ((show End V from (degTwist G).inv.app V) ^ (2 * 1) : End V) ≫
        (unitZero G * (unitOne G)⁻¹ * (unitZero G)⁻¹ * unitOne G).1 V := by
  rw [pow_two, End.mul_def]
  refine hom_ext fun p q => ?_
  obtain ⟨v, w⟩ := p
  obtain ⟨⟨_, r⟩, t⟩ := q
  refine (rel_one_pt G V v w r t).trans ?_
  constructor
  · rintro ⟨hvw, hr, ht⟩
    subst hvw
    refine ⟨((v, (V.deg v * V.deg v)⁻¹ • v) : V.α × V.α),
      ⟨rfl, (V.deg v)⁻¹ • v, rfl, ?_⟩, (rel_word G V _ _ r t).2 ⟨hr, ht, (smul_inv_smul _ _).symm⟩⟩
    show (V.deg ((V.deg v)⁻¹ • v))⁻¹ • (V.deg v)⁻¹ • v = (V.deg v * V.deg v)⁻¹ • v
    rw [deg_smul_comm, smul_smul, ← mul_inv_rev]
  · rintro ⟨⟨v', w'⟩, ⟨hv, z, hz, hw'⟩, h⟩
    obtain ⟨hr, ht, hvw⟩ := (rel_word G V v' w' r t).1 h
    obtain rfl : v = v' := hv
    have hz' : (V.deg w)⁻¹ • w = z := hz
    have hw'' : (V.deg z)⁻¹ • z = w' := hw'
    subst hz' hw''
    have hd : V.deg w = V.deg v := by
      conv_rhs => rw [hvw, deg_smul_comm, deg_smul_comm, deg_smul_comm]
    rw [deg_smul_comm, hd, smul_smul, smul_smul, mul_inv_cancel_right, mul_inv_cancel,
      one_smul] at hvw
    exact ⟨hvw, hr, ht⟩

/-- For a root `κ` of the inverse twist, `κ` times the monodromy around the cilium of the torus is
the unit matrix: the boundary carries no charge in an abelian theory. -/
theorem isBoundaryMonodromy_one {κ : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G)}
    (hκ : κ ≪≫ κ = (degTwist G).symm) :
    IsBoundaryMonodromy κ (crossedCoend G) 1 0 (Monodromy.scale κ (-1) 1) := by
  refine (isBoundaryMonodromy_unmarked_iff _ hκ _ _).2
    ⟨isRibbon_degTwist G, fun _ => unitZero G, fun _ => unitOne G, fun i => ?_, fun i => ?_,
      fun V => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have hw : ((List.finRange 1).map fun _ : Fin 1 =>
      unitZero G * (unitOne G)⁻¹ * (unitZero G)⁻¹ * unitOne G).prod =
      unitZero G * (unitOne G)⁻¹ * (unitZero G)⁻¹ * unitOne G :=
    _root_.mul_one _
  rw [hw, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero]
  exact framed_word_eq_one G V

/-- In the loop algebra of genus `1` the two loops do not pass each other freely: on the points
of the group of order `2` the linked crossing forbids a product that unlinked loops would allow. -/
theorem not_rel_graphAlgebra_mul :
    ¬ Hom.rel (μ[(graphAlgebra (crossedCoend (Multiplicative (ZMod 2))) 1).X])
      ((((PUnit.unit, ⟨1, 1⟩), ⟨Multiplicative.ofAdd 1, 1⟩),
          ((PUnit.unit, ⟨1, 1⟩), ⟨1, 1⟩)) :
        ((PUnit × CoendPt (Multiplicative (ZMod 2))) × CoendPt (Multiplicative (ZMod 2))) ×
          ((PUnit × CoendPt (Multiplicative (ZMod 2))) × CoendPt (Multiplicative (ZMod 2))))
      (((PUnit.unit, ⟨1, 1⟩), ⟨Multiplicative.ofAdd 1, 1⟩) :
        (PUnit × CoendPt (Multiplicative (ZMod 2))) × CoendPt (Multiplicative (ZMod 2))) :=
  fun h => by
    have h' := ((rel_mul (Multiplicative (ZMod 2)) ⟨1, 1⟩ ⟨Multiplicative.ofAdd 1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩
      ⟨1, 1⟩ ⟨Multiplicative.ofAdd 1, 1⟩).1 h).1.1
    revert h'
    decide

/-- The product of the graph algebra of the torus of an abelian group, on points: to multiply, the
second loop of the left factor passes the first loop of the right one, so the base point of each is
added to what moves the other.  With the loops of the handle in the other order at the vertex the
base point of the second loop would be subtracted. -/
theorem rel_graphAlgebra_mul (x u y v r t : CoendPt G) :
    Hom.rel (μ[(graphAlgebra (crossedCoend G) 1).X])
        ((((PUnit.unit, x), u), ((PUnit.unit, y), v)) :
          ((PUnit × CoendPt G) × CoendPt G) × ((PUnit × CoendPt G) × CoendPt G))
        (((PUnit.unit, r), t) : (PUnit × CoendPt G) × CoendPt G) ↔
      (x.move = u.base * y.move ∧ v.move = u.move * y.base) ∧
        r = ⟨x.base * y.base, x.move⟩ ∧ t = ⟨u.base * v.base, u.move * y.base⟩ :=
  rel_mul G x u y v r t

/-- A loop is not the unit matrix. -/
theorem generator_zero_ne_one [Nontrivial G] :
    generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 ≠ 1 := by
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  intro h
  have h1 : Hom.rel (generator (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0 (orbit s))
      (((1 : G), (1 : G)) : G × G) (pt G ⟨s, 1⟩ ⟨1, 1⟩) :=
    (rel_generator_zero G (orbit s) (1 : G) (1 : G) _ _).2
      ⟨⟨by show s = 1 * s * 1⁻¹; group, one_smul G (1 : G)⟩, rfl⟩
  rw [h] at h1
  exact hs ((rel_one_pt G (orbit s) (1 : G) (1 : G) _ _).1 h1).2.1

/-- A loop is not the monodromy around the cilium. -/
theorem not_isBoundaryMonodromy_loop [Nontrivial G] {κ : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G)}
    (hκ : κ ≪≫ κ = (degTwist G).symm) :
    ¬ IsBoundaryMonodromy κ (crossedCoend G) 1 0
      (loopMonodromy κ (GluingPattern.puncturedTorus.rep 1) (crossedCoend G) 0) := fun h => by
  refine generator_zero_ne_one G ?_
  have e := congrArg (Monodromy.scale κ 1)
    (isBoundaryMonodromy_unique h (isBoundaryMonodromy_one G hκ))
  rwa [scale_loopMonodromy h.1, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero] at e

end Crossed

/-- For the group of order `3` the twist of degrees is itself a root of its inverse. -/
theorem degTwist_sq_three :
    degTwist (Multiplicative (ZMod 3)) ≪≫ degTwist _ = (degTwist _).symm := by
  refine Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y => ?_))
  constructor
  · rintro ⟨z, hz, hy⟩
    obtain rfl : X.deg x • x = z := hz
    obtain rfl : X.deg (X.deg x • x) • X.deg x • x = y := hy
    show (X.deg x)⁻¹ • x = _
    rw [deg_smul_comm, smul_smul]
    congr 1
    generalize X.deg x = d
    revert d
    decide
  · intro h
    obtain rfl : (X.deg x)⁻¹ • x = y := h
    refine ⟨X.deg x • x, rfl, ?_⟩
    show X.deg (X.deg x • x) • X.deg x • x = _
    rw [deg_smul_comm, smul_smul]
    congr 1
    generalize X.deg x = d
    revert d
    decide

/-- The monodromy around the cilium of the torus for the group of order `3`, where the twist of
degrees is a root of the ribbon element: `κ⁻¹` times the unit matrix. -/
theorem isBoundaryMonodromy_three :
    IsBoundaryMonodromy (C := CrossedRel (Multiplicative (ZMod 3)))
      (degPow (Multiplicative (ZMod 3)) 1) (crossedCoend _) 1 0
        (Monodromy.scale (degPow _ 1) (-1) 1) := by
  rw [← degTwist_eq]
  exact isBoundaryMonodromy_one _ degTwist_sq_three

/-- Without the framing factor the product around the cilium is not the unit matrix. -/
theorem commutator_three_ne_one :
    (unitZero (Multiplicative (ZMod 3)) * (unitOne _)⁻¹ * (unitZero _)⁻¹ * unitOne _).1 ≠ 1 := by
  let G := Multiplicative (ZMod 3)
  let V : CrossedRel G := orbit (Multiplicative.ofAdd (1 : ZMod 3) : G)
  intro h
  have h1 := (rel_one_pt G V (1 : G) (1 : G) ⟨1, 1⟩ ⟨1, 1⟩).2 ⟨rfl, rfl, rfl⟩
  rw [← h] at h1
  have h2 := ((rel_word G V (1 : G) (1 : G) ⟨1, 1⟩ ⟨1, 1⟩).1 h1).2.2
  revert h2
  show ¬ ((1 : G) = 1 * Multiplicative.ofAdd (1 : ZMod 3) * 1⁻¹ *
    (1 * Multiplicative.ofAdd (1 : ZMod 3) * 1⁻¹) * 1)
  decide

section Values

/-- The central element of the source exists and is unique: a choice of non-zero square roots
`κ_J` of the scalars of the ribbon element on the simple objects combines to exactly one framing
factor with these values. -/
theorem existsUnique_framing_values {k : Type*} [Field k] {C : Type*} [Category C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (r : TensorCat.SimpleClass C → k) (hr : ∀ a, r a ≠ 0)
    (hv : ∀ a : TensorCat.SimpleClass C, θ.inv.app a.out = (r a * r a) • 𝟙 a.out) :
    ∃! κ : 𝟭 C ≅ 𝟭 C, (∀ a : TensorCat.SimpleClass C, κ.hom.app a.out = r a • 𝟙 a.out) ∧
      TensorCat.IsRibbon (κ ≪≫ κ).symm ∧ κ ≪≫ κ = θ.symm := by
  obtain ⟨κ, ⟨h₁, h₂⟩, hu⟩ := FurtherTheory.existsUnique_root_values k (t := θ.symm) r hr hv
  exact ⟨κ, ⟨h₁, by rw [h₂, Iso.symm_symm_eq]; exact hθ, h₂⟩,
    fun κ' h => hu κ' ⟨h.1, h.2.2⟩⟩

/-- The semion category is an example of the source's kind: modular, with ribbon element of value
`-I` at the semion, so with a root that is not `±1` there; for it the monodromy around the
cilium exists in every genus. -/
theorem exists_isBoundaryMonodromy_semion :
    ∃ (F : CoendAlgebra (TensorCat.VecG ℂ
        (groupCohomology.mulAbelianCocycles₃.toCocycle TensorCat.VecG.semion)))
      (_ : ∀ X : TensorCat.VecG ℂ
        (groupCohomology.mulAbelianCocycles₃.toCocycle TensorCat.VecG.semion),
          (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (TensorCat.VecG ℂ
        (groupCohomology.mulAbelianCocycles₃.toCocycle TensorCat.VecG.semion)) ≅ 𝟭 _),
      κ ≪≫ κ = (TensorCat.VecG.twist TensorCat.VecG.semion).symm ∧
        TensorCat.twistScalar ℂ (TensorCat.VecG.twist TensorCat.VecG.semion)
          (TensorCat.VecG.semionClass TensorCat.VecG.genTwo).out = Complex.I ∧
        ∀ g, ∃ M, IsBoundaryMonodromy κ F g 0 M := by
  let D := TensorCat.VecG ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle TensorCat.VecG.semion)
  have : TensorCat.IsFusion ℂ D := TensorCat.VecG.isFusion
  let _ := TensorCat.VecG.fintypeSemionClass
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ :=
    exists_sqrt_natIso ℂ (TensorCat.VecG.twist TensorCat.VecG.semion (k := ℂ)).symm
  refine ⟨F, hadj, κ, hκ, ?_, fun g => ?_⟩
  · rw [TensorCat.VecG.twistScalar_semionClass, if_pos rfl]
  · obtain ⟨M, hM, -⟩ := exists_boundary_moduliAlgebra TensorCat.VecG.isModular_semion hκ F g
      (LinearEquiv.refl ℂ (𝟙_ D ⟶ GluingPattern.tensorPow F.X g))
    exact ⟨M, hM⟩

end Values

section Matrices

open TensorProduct

variable {K : Type} [Field K] {A : FGModuleCat.{0} K}

/-- The entry `(i, j)` of a matrix of vector spaces. -/
noncomputable def entry (M : Monodromy A) (V : FGModuleCat.{0} K)
    (i j : Module.Basis.ofVectorSpaceIndex K V) : A :=
  (M V).hom.hom ((Module.Basis.ofVectorSpace K V).coord i ⊗ₜ[K] Module.Basis.ofVectorSpace K V j)

/-- The family with the prescribed entries. -/
theorem exists_entry (V : FGModuleCat.{0} K)
    (m : Module.Basis.ofVectorSpaceIndex K V → Module.Basis.ofVectorSpaceIndex K V → A) :
    ∃ f : (Vᘁ : FGModuleCat.{0} K) ⊗ V ⟶ A, ∀ i j,
      f.hom.hom ((Module.Basis.ofVectorSpace K V).coord i ⊗ₜ[K] Module.Basis.ofVectorSpace K V j) =
        m i j := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  let l : Module.Dual K V →ₗ[K] V →ₗ[K] A :=
    b.dualBasis.constr K fun i => b.constr K fun j => m i j
  refine ⟨FGModuleCat.ofHom (TensorProduct.lift l), fun i j => ?_⟩
  show l (b.coord i) (b j) = m i j
  rw [← Module.Basis.coe_dualBasis]
  simp [l, Finsupp.single_apply]

variable [MonObj A]

/-- The unit family has the unit on the diagonal. -/
theorem entry_one (V : FGModuleCat.{0} K) (i j : Module.Basis.ofVectorSpaceIndex K V) :
    entry (1 : Monodromy A) V i j =
      ((Module.Basis.ofVectorSpace K V).coord i (Module.Basis.ofVectorSpace K V j)) •
        η[A].hom.hom (1 : K) := by
  show η[A].hom.hom ((Module.Basis.ofVectorSpace K V).coord i
    (Module.Basis.ofVectorSpace K V j)) = _
  rw [← map_smul, smul_eq_mul, _root_.mul_one]

/-- The product of matrices is the matrix product. -/
theorem entry_mul (M N : Monodromy A) (V : FGModuleCat.{0} K)
    (i j : Module.Basis.ofVectorSpaceIndex K V) :
    entry (M * N) V i j = ∑ l, μ[A].hom.hom (entry M V i l ⊗ₜ[K] entry N V l j) := by
  let W : FGModuleCat.{0} K := (Vᘁ : FGModuleCat.{0} K) ⊗ V
  let Δ' : W ⟶ W ⊗ W :=
    (Vᘁ : FGModuleCat.{0} K) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : FGModuleCat.{0} K) ▷ V ≫ (α_ V Vᘁ V).hom) ≫
      (α_ _ _ _).inv
  have e : (M * N) V = Δ' ≫ M V ▷ _ ≫ A ◁ N V ≫ μ[A] := by
    show (matrixComonoid V).comul ≫ _ = _
    congr 1
    show (Vᘁ : FGModuleCat.{0} K) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : FGModuleCat.{0} K) ▷ V) ⊗≫ 𝟙 _ = Δ'
    simp only [Δ', W]
    monoidal
  rw [entry, e]
  let b := Module.Basis.ofVectorSpace K V
  show μ[A].hom.hom ((A ◁ N V).hom.hom ((M V ▷ W).hom.hom
    ((α_ (Vᘁ : FGModuleCat.{0} K) V W).inv.hom.hom
      (b.coord i ⊗ₜ[K] (α_ V (Vᘁ : FGModuleCat.{0} K) V).hom.hom.hom
        (coevaluation K V 1 ⊗ₜ[K] b j))))) = _
  rw [coevaluation_apply_one]
  dsimp only
  erw [TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum,
    map_sum]
  exact Finset.sum_congr rfl fun l _ => rfl

end Matrices

section Reducible

/-- A representation of dimension `2`: two points of degree `1` over the trivial group. -/
abbrev planeSet : CrossedRel PUnit where
  α := Bool
  action :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  deg _ := 1
  deg_smul _ _ := Subsingleton.elim _ _

/-- The family with the entry `(a, b)` at the two points and zero elsewhere. -/
def planeEntry (a b : Bool) : Monodromy (𝟙_ (CrossedRel PUnit)) := fun W =>
  (⟨fun p _ => W = planeSet ∧ HEq (@_root_.Prod.fst W.α W.α p) a ∧
      HEq (@_root_.Prod.snd W.α W.α p) b,
    fun _ => Subsingleton.elim _ _, fun _ _ _ h => by
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨rfl, h₁, h₂⟩⟩ : Hom ((Wᘁ : CrossedRel PUnit) ⊗ W) (𝟙_ _))

/-- The matrices are those at every representation, not only at the irreducible ones: their
product does not commute, even with entries in the unit algebra. -/
theorem exists_monodromy_mul_ne :
    ∃ M N : Monodromy (𝟙_ (CrossedRel PUnit)), M * N ≠ N * M := by
  refine ⟨planeEntry false true, planeEntry true false, fun h => ?_⟩
  have h1 : Hom.rel ((planeEntry false true * planeEntry true false) planeSet)
      ((false, false) : Bool × Bool) PUnit.unit :=
    (rel_monodromy_mul PUnit _ _ planeSet false false _).2
      ⟨true, PUnit.unit, PUnit.unit, ⟨rfl, HEq.rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl, HEq.rfl⟩, rfl⟩
  rw [h] at h1
  obtain ⟨u, a, b, ⟨-, h2, -⟩, -, -⟩ := (rel_monodromy_mul PUnit _ _ planeSet false false _).1 h1
  exact Bool.false_ne_true (eq_of_heq h2)

/-- The source's families, indexed by the irreducible representations: in a fusion category a
choice of one matrix for every class of simple objects extends to exactly one family that
intertwiners respect. -/
theorem existsUnique_natural_family {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category C]
    [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [TensorCat.IsFusion k C] [Limits.HasFiniteBiproducts C] [Finite (TensorCat.SimpleClass C)]
    {A : C} (m : ∀ a : TensorCat.SimpleClass C, (a.outᘁ : C) ⊗ a.out ⟶ A) :
    ∃! M : Monodromy A, (∀ {V W : C} (f : V ⟶ W), fᘁ ▷ V ≫ M V = (Wᘁ : C) ◁ f ≫ M W) ∧
      ∀ a : TensorCat.SimpleClass C, M a.out = m a := by
  obtain ⟨ι, huniv, hdin, hι⟩ := exists_universal_dinatural k (C := C)
  let M : Monodromy A := fun V => ι V ≫ Limits.biproduct.desc m
  refine ⟨M, ⟨fun {V W} f => ?_, fun a => ?_⟩, fun N hN => funext fun V => ?_⟩
  · show fᘁ ▷ V ≫ ι V ≫ _ = (Wᘁ : C) ◁ f ≫ ι W ≫ _
    rw [← Category.assoc, hdin, Category.assoc]
  · show ι a.out ≫ _ = _
    rw [hι, Limits.biproduct.ι_desc]
  · let r : ∀ V : C, HasRightDual V := fun V => RightRigidCategory.rightDual V
    let q : ∀ (V : C) (d : HasRightDual V), d.rightDual ⟶ (r V).rightDual :=
      fun V d => @rightAdjointMate C _ _ V V (r V) d (𝟙 V)
    let n : ∀ V : C, (r V).rightDual ⊗ V ⟶ A := N
    obtain ⟨h, hh, -⟩ := huniv A (fun V d => q V d ▷ V ≫ n V) fun V W d d' f => by
      have e : @rightAdjointMate C _ _ V W d d' f ≫ q V d =
          q W d' ≫ @rightAdjointMate C _ _ V W (r V) (r W) f := by
        refine ((@comp_rightAdjointMate C _ _ V V W (r V) d d' (𝟙 V) f).symm.trans ?_).trans
          (@comp_rightAdjointMate C _ _ V W W (r V) (r W) d' f (𝟙 W))
        rw [Category.id_comp, Category.comp_id]
      rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, whisker_exchange_assoc]
      exact congrArg _ (hN.1 f)
    have hq : ∀ V : C, ι V ≫ h = N V := fun V => by
      rw [hh V]
      show (@rightAdjointMate C _ _ V V _ _ (𝟙 V)) ▷ V ≫ N V = N V
      rw [rightAdjointMate_id, id_whiskerRight]
      exact Category.id_comp _
    have hd : h = Limits.biproduct.desc m := Limits.biproduct.hom_ext' _ _ fun a => by
      rw [Limits.biproduct.ι_desc, ← hι a, hq, hN.2 a]
    rw [← hq V, hd]

end Reducible

section Source

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {κ θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- At a root `κ` of `v = θ⁻¹` for a ribbon structure `θ`, the generators carry an inverse root of
`v`, and the square of the factor in their fusion is the inverse double braiding, as the balancing
law asks. -/
theorem loopMonodromy_root (hθ : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm) {n : ℕ}
    (P : GluingPattern n) (i : Fin n) (V W : C) :
    loopMonodromy κ P F i V = (Vᘁ : C) ◁ κ.inv.app V ≫ generator P F i V ∧
      κ.inv.app V ≫ κ.inv.app V = θ.hom.app V ∧
      ((κ.inv.app V ⊗ₘ κ.inv.app W) ≫ κ.hom.app (V ⊗ W)) ≫
          ((κ.inv.app V ⊗ₘ κ.inv.app W) ≫ κ.hom.app (V ⊗ W)) ≫
        (β_ V W).hom ≫ (β_ W V).hom = 𝟙 (V ⊗ W) := by
  have h1 : ∀ X : C, κ.inv.app X ≫ κ.inv.app X = θ.hom.app X := fun X => by
    simpa using congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.inv.app X) hκ
  have h2 : κ.hom.app (V ⊗ W) ≫ κ.hom.app (V ⊗ W) = θ.inv.app (V ⊗ W) := by
    simpa using congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app (V ⊗ W)) hκ
  refine ⟨loopMonodromy_apply (by rwa [hκ, Iso.symm_symm_eq]) P F i V, h1 V, ?_⟩
  have nat : ∀ f : V ⊗ W ⟶ V ⊗ W, κ.hom.app (V ⊗ W) ≫ f = f ≫ κ.hom.app (V ⊗ W) := fun f =>
    (κ.hom.naturality f).symm
  have hn : ∀ f : V ⊗ W ⟶ V ⊗ W, θ.inv.app (V ⊗ W) ≫ f = f ≫ θ.inv.app (V ⊗ W) := fun f =>
    (θ.inv.naturality f).symm
  calc _ = ((κ.inv.app V ⊗ₘ κ.inv.app W) ≫ (κ.inv.app V ⊗ₘ κ.inv.app W)) ≫
        (κ.hom.app (V ⊗ W) ≫ κ.hom.app (V ⊗ W)) ≫ (β_ V W).hom ≫ (β_ W V).hom := by
        simp only [Category.assoc]
        rw [reassoc_of% (nat (κ.inv.app V ⊗ₘ κ.inv.app W))]
    _ = (θ.hom.app V ⊗ₘ θ.hom.app W) ≫ θ.inv.app (V ⊗ W) ≫ (β_ V W).hom ≫ (β_ W V).hom := by
        rw [h2, tensorHom_comp_tensorHom, h1, h1]
    _ = θ.inv.app (V ⊗ W) ≫ θ.hom.app (V ⊗ W) := by
        rw [reassoc_of% ((hn (θ.hom.app V ⊗ₘ θ.hom.app W)).symm), hθ.1,
          BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
    _ = _ := Iso.inv_hom_id_app θ (V ⊗ W)

/-- The first relation of the graph algebra.  For a root `κ` of `v` and intertwiners `c a` of
`V ⊗ W` to `K a` with adjoints `c' a`, normalised and complete as in the source, the matrices of
one loop at `V` and `W` multiply to the sum of the `(c' a) M (c a)`, with no further factor. -/
theorem loopMonodromy_clebschGordan [Preadditive C] [MonoidalPreadditive C]
    (hθ : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm) {n : ℕ} (P : GluingPattern n) (i : Fin n)
    {V W : C} {I : Type*} [Fintype I] {K : I → C} (c : ∀ a, V ⊗ W ⟶ K a) (c' : ∀ a, K a ⟶ W ⊗ V)
    (h : ∑ a, c a ≫ κ.hom.app (K a) ≫ c' a ≫ (β_ W V).hom = κ.hom.app V ⊗ₘ κ.hom.app W) :
    prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) V W =
      coendBraid Vᘁ V Wᘁ W ≫ ∑ a,
        (@rightAdjointMate C _ _ (K a) (V ⊗ W) _ hasRightDualTensor (c' a ≫ (β_ V W).inv) ⊗ₘ c a) ≫
          loopMonodromy κ P F i (K a) := by
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm := by rwa [hκ, Iso.symm_symm_eq]
  have h1 : ∀ X : C, κ.inv.app X = κ.hom.app X ≫ θ.hom.app X := fun X => by
    have e := congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app X) hκ
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom] at e
    rw [← cancel_epi (κ.hom.app X), Iso.hom_inv_id_app, ← Category.assoc, e, Iso.inv_hom_id_app]
  have h2 : κ.inv.app V ⊗ₘ κ.inv.app W =
      ∑ a, c a ≫ κ.inv.app (K a) ≫ c' a ≫ (β_ V W).inv := by
    have t : (θ.hom.app V ⊗ₘ θ.hom.app W) =
        (β_ W V).inv ≫ (β_ V W).inv ≫ θ.hom.app (V ⊗ W) := by
      rw [hθ.1 V W]
      simp
    have n : ∀ f : V ⊗ W ⟶ V ⊗ W, f ≫ θ.hom.app (V ⊗ W) = θ.hom.app (V ⊗ W) ≫ f :=
      fun f => θ.hom.naturality f
    calc κ.inv.app V ⊗ₘ κ.inv.app W =
        (κ.hom.app V ⊗ₘ κ.hom.app W) ≫ (θ.hom.app V ⊗ₘ θ.hom.app W) := by
          rw [tensorHom_comp_tensorHom, ← h1, ← h1]
      _ = ∑ a, (c a ≫ κ.hom.app (K a) ≫ c' a ≫ (β_ V W).inv) ≫ θ.hom.app (V ⊗ W) := by
          rw [t, ← h, Preadditive.sum_comp]
          simp
      _ = _ := Finset.sum_congr rfl fun a _ => by
          rw [n, ← Category.assoc]
          have e := θ.hom.naturality (c a)
          simp only [Functor.id_map] at e
          rw [← e, h1, Category.assoc, Category.assoc]
          have e' := κ.hom.naturality (θ.hom.app (K a))
          simp only [Functor.id_map] at e'
          rw [reassoc_of% e']
  have key : ∀ {D Z L K' X : C} (j : D ⊗ Z ⟶ X) (j' : K' ⊗ L ⟶ X) (m : D ⟶ K') (s : L ⟶ L)
      (p : Z ⟶ L) (p' : L ⟶ Z), m ▷ L ≫ j' = D ◁ p' ≫ j →
        D ◁ (p ≫ s ≫ p') ≫ j = (m ⊗ₘ p) ≫ K' ◁ s ≫ j' := fun {D Z L K' X} j j' m s p p' d => by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc, ← d,
      MonoidalCategory.tensorHom_def', Category.assoc, whisker_exchange_assoc]
  have h3 : ∀ a, ((Wᘁ : C) ⊗ (Vᘁ : C)) ◁ (c a ≫ κ.inv.app (K a) ≫ c' a ≫ (β_ V W).inv) ≫
      @CoendAlgebra.ι C _ _ _ F (V ⊗ W) hasRightDualTensor ≫ factorIncl F.one n i =
        (@rightAdjointMate C _ _ (K a) (V ⊗ W) _ hasRightDualTensor (c' a ≫ (β_ V W).inv) ⊗ₘ
          c a) ≫ loopMonodromy κ P F i (K a) := fun a => by
    have hl : loopMonodromy κ P F i (K a) =
        ((K a)ᘁ : C) ◁ κ.inv.app (K a) ≫ F.ι (K a) ≫ factorIncl F.one n i :=
      loopMonodromy_apply hr P F i (K a)
    have d := @CoendAlgebra.dinatural C _ _ _ F (K a) (V ⊗ W) _ hasRightDualTensor
      (c' a ≫ (β_ V W).inv)
    rw [hl]
    exact key _ _ _ _ _ _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ factorIncl F.one n i) d).trans (Category.assoc _ _ _)))
  have hf : prodAt (loopMonodromy κ P F i) (loopMonodromy κ P F i) V W =
      ((Vᘁ : C) ◁ κ.inv.app V ⊗ₘ (Wᘁ : C) ◁ κ.inv.app W) ≫ _ := loopMonodromy_fusion hr P i V W
  refine hf.trans ?_
  rw [← id_tensorHom, ← id_tensorHom]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (coendBraid_naturality _ _ _ _))).trans ((Category.assoc _ _ _).trans (congrArg _ ?_))
  rw [id_tensorHom_id, id_tensorHom, h2, whiskerLeft_sum]
  exact (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun a _ => h3 a)

variable {k : Type*} [Field k] [IsAlgClosed k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] [Limits.HasKernels C]

omit [IsAlgClosed k] [Limits.HasKernels C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A scalar in the second factor of a matrix multiplies it. -/
theorem scalar_comp {W V A : C} (x : k) (f : W ⊗ V ⟶ A) : W ◁ (x • 𝟙 V) ≫ f = x • f := by
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp]

/-- On an irreducible object the root is a number `c` with `c * c = v`, and the generator is that
of the coend divided by `c`. -/
theorem loopMonodromy_simple (hθ : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm) (V : C) [Simple V]
    [FiniteDimensional k (V ⟶ V)] {v : k} (hv : θ.inv.app V = v • 𝟙 V) {n : ℕ}
    (P : GluingPattern n) (i : Fin n) :
    ∃ c : k, κ.hom.app V = c • 𝟙 V ∧ c * c = v ∧
      loopMonodromy κ P F i V =
        c⁻¹ • (show (Vᘁ : C) ⊗ V ⟶ (GluingPattern.algebra P F).X from generator P F i V) := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (X := V) (κ.hom.app V)
  have one : (𝟙 V : V ⟶ V) ≠ 0 := id_nonzero V
  have hinv : c • κ.inv.app V = 𝟙 V := by
    have := κ.hom_inv_id_app V
    rw [← hc] at this
    simpa using this
  have c0 : c ≠ 0 := fun h => one (by simpa [h] using hinv.symm)
  refine ⟨c, hc.symm, ?_, ?_⟩
  · refine smul_left_injective k one (?_ : (c * c) • 𝟙 V = v • 𝟙 V)
    have e := congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) hκ
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, ← hc, hv] at e
    simpa [smul_smul] using e
  · have hi : κ.inv.app V = c⁻¹ • 𝟙 V := (eq_inv_smul_iff₀ c0).2 hinv
    rw [loopMonodromy_apply (by rwa [hκ, Iso.symm_symm_eq]), hi]
    exact scalar_comp c⁻¹ _

/-- On an irreducible object the monodromy around the cilium, times `c`, is `v ^ (2g)` times the
product of the commutators. -/
theorem isBoundaryMonodromy_simple (hκ : κ ≪≫ κ = θ.symm) (V : C) [Simple V]
    [FiniteDimensional k (V ⟶ V)] {v : k} (hv : θ.inv.app V = v • 𝟙 V) {g : ℕ}
    {M : Monodromy (graphAlgebra F g).X} (h : IsBoundaryMonodromy κ F g 0 M) :
    ∃ (c : k) (a b : Fin g → (Monodromy (graphAlgebra F g).X)ˣ), c * c = v ∧
      (∀ i, (a i).1 = generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i, by omega⟩) ∧
      (∀ i, (b i).1 = generator (GluingPattern.puncturedTorus.rep g) F ⟨2 * i + 1, by omega⟩) ∧
      c • (show (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g).X from M V) = v ^ (2 * g) •
        (show (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g).X from
          ((List.finRange g).map fun i => a i * (b i)⁻¹ * (a i)⁻¹ * b i).prod.1 V) := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (X := V) (κ.hom.app V)
  obtain ⟨-, a, b, ha, hb, e⟩ := (isBoundaryMonodromy_unmarked_iff F hκ g M).1 h
  refine ⟨c, a, b, ?_, ha, hb, ?_⟩
  · refine smul_left_injective k (id_nonzero V) (?_ : (c * c) • 𝟙 V = v • 𝟙 V)
    have e := congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) hκ
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, ← hc, hv] at e
    simpa [smul_smul] using e
  have hp : ∀ m : ℕ, ((show End V from θ.inv.app V) ^ m : End V) = (v ^ m • 𝟙 V : V ⟶ V) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih]; show θ.inv.app V ≫ _ = _; simp [hv, smul_smul, pow_succ]
  have e' := e V
  rw [hp] at e'
  have hs : Monodromy.scale κ 1 M V =
      c • (show (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g).X from M V) := by
    show (Vᘁ : C) ◁ ((show Aut V from κ.app V) ^ (1 : ℤ)).hom ≫ _ = _
    rw [zpow_one]
    show (Vᘁ : C) ◁ κ.hom.app V ≫ _ = _
    rw [← hc]
    exact scalar_comp c _
  rw [hs] at e'
  exact e'.trans (scalar_comp (v ^ (2 * g)) _)

end Source

section Embedding

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {κ θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The coend with its product, in the category of algebras. -/
abbrev coendMon (F : CoendAlgebra C) : Mon C :=
  @Mon.mk C _ _ F.X (coendMonObj F)

omit [RightRigidCategory C] in
/-- With one more marked point the graph algebra is the tensor product of algebras with the coend,
so on the sphere it is a tensor power of the coend. -/
theorem graphAlgebra_succ (g m : ℕ) :
    graphAlgebra F g (m + 1) = graphAlgebra F g m ⊗ coendMon F := by
  refine congrArg (@Mon.mk C _ _ _) (MonObj.ext _ _ ?_)
  have key : ∀ {T : C} (p : T ⊗ T ⟶ T) (a : T ⊗ F.X ≅ T ⊗ (𝟙_ C ⊗ F.X)),
      a.hom = 𝟙 T ⊗ₘ (λ_ F.X).inv →
      (a.hom ⊗ₘ a.hom) ≫ tensorμ T (𝟙_ C ⊗ F.X) T (𝟙_ C ⊗ F.X) ≫
          (p ⊗ₘ ((λ_ F.X).hom ⊗ₘ (λ_ F.X).hom) ≫ F.mul ≫ (λ_ F.X).inv) ≫ a.inv =
        tensorμ T F.X T F.X ≫ (p ⊗ₘ F.mul) := fun {T} p a ha => by
    simp only [← Category.assoc]
    rw [Iso.comp_inv_eq, ha, tensorμ_natural, Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc (tensorμ T F.X T F.X), tensorHom_comp_tensorHom]
    simp
  have h := GluingPatternSanity.algebraMul_sum (graphPattern g m) GluingPattern.annulus F
  rw [GluingPatternSanity.annulus_mul] at h
  refine h.trans (key _ _ ?_)
  show (ρ_ _).inv ▷ F.X ≫ (α_ _ (𝟙_ C) F.X).hom = _
  monoidal

/-- With one more marked point the loop around the cilium is the product of the old one and the
coend's matrix of the new point. -/
theorem isBoundaryMonodromy_succ {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) :
    IsBoundaryMonodromy κ F g (m + 1) fun V => (matrixComonoid V).comul ≫ (M V ⊗ₘ F.ι V) := by
  let _ := coendMonObj F
  have h := eq_of_heq (Mon.mk.inj (graphAlgebra_succ (F := F) g m)).2
  have hμ : μ[(graphAlgebra F g (m + 1)).X] = μ[(graphAlgebra F g m).X ⊗ F.X] :=
    congrArg (@MonObj.mul C _ _ _) h
  have hη : η[(graphAlgebra F g (m + 1)).X] = η[(graphAlgebra F g m).X ⊗ F.X] :=
    congrArg (@MonObj.one C _ _ _) h
  let T := (graphAlgebra F g m).X
  let j : T ⟶ (graphAlgebra F g (m + 1)).X := (ρ_ T).inv ≫ T ◁ F.one
  have hj : IsMonHom j := by
    have h := isMonHom_inl T F.X
    exact ⟨h.one_hom.trans hη.symm, h.mul_hom.trans (congrArg (_ ≫ ·) hμ.symm)⟩
  have hincl : ∀ i : Fin (2 * g + m), factorIncl F.one (2 * g + m + 1) i.castSucc =
      factorIncl F.one (2 * g + m) i ≫ j := factorIncl_castSucc F.one _
  have hpush : ∀ i : Fin (2 * g + m), pushHom j (loopMonodromy κ (graphPattern g m) F i) =
      loopMonodromy κ (graphPattern g (m + 1)) F i.castSucc := fun i => funext fun V =>
    (congrArg (· ≫ j) (loopMonodromy_apply hM.1 (graphPattern g m) F i V)).trans <|
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (F.ι V ≫ ·) (hincl i).symm)))).trans
          (loopMonodromy_apply hM.1 (graphPattern g (m + 1)) F i.castSucc V).symm
  let G : Monodromy (graphAlgebra F g (m + 1)).X :=
    generator (graphPattern g (m + 1)) F (Fin.last (2 * g + m))
  have hmul : ∀ N : Monodromy T,
      (fun V => (matrixComonoid V).comul ≫ (N V ⊗ₘ F.ι V)) = pushHom j N * G := fun N =>
    funext fun V => by
      have key : ∀ {X Y Z A B : C} (d : X ⟶ Y ⊗ Z) (f : Y ⟶ A) (g : Z ⟶ B) (p : A ⟶ A ⊗ B)
          (q : B ⟶ A ⊗ B) (x : (A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ B), (p ⊗ₘ q) ≫ x = 𝟙 _ →
          d ≫ (f ⊗ₘ g) = d ≫ (f ≫ p) ▷ Z ≫ (A ⊗ B) ◁ (g ≫ q) ≫ x := by
        intro X Y Z A B d f g p q x h
        rw [← MonoidalCategory.tensorHom_def_assoc, ← tensorHom_comp_tensorHom, Category.assoc, h,
          Category.comp_id]
      have hlast : factorIncl F.one (2 * g + m + 1) (Fin.last _) =
          (λ_ F.X).inv ≫ η[T] ▷ F.X := factorIncl_last F.one _
      exact key _ _ _ j _ _ ((congrArg₂ (fun q x => (j ⊗ₘ q) ≫ x) hlast hμ).trans
        (inl_inr_mul T F.X))
  obtain ⟨hκ, B, A, hB, hA, rfl⟩ := hM
  refine ⟨hκ, fun i => Units.map (pushHom j) (B i), fun i => Units.map (pushHom j) (A i),
    fun i => (congrArg (pushHom j) (hB i)).trans (hpush _),
    fun i => (congrArg (pushHom j) (hA i)).trans (hpush _), (hmul _).trans ?_⟩
  have hsc : ∀ (p : ℤ) (N : Monodromy T),
      pushHom j (Monodromy.scale κ p N) = Monodromy.scale κ p (pushHom j N) := fun p N =>
    funext fun V => Category.assoc _ _ _
  have hG : ∀ (p : ℤ) (N : Monodromy (graphAlgebra F g (m + 1)).X),
      Monodromy.scale κ p N * G = Monodromy.scale κ (p + 1) (N * Monodromy.scale κ (-1) G) :=
    fun p N => by
      rw [← Monodromy.mul_scale_one κ p N, _root_.mul_assoc,
        (commute_scale_one_generator F κ p _ _).eq, Monodromy.mul_scale_one,
        ← Monodromy.mul_scale_one κ (p + 1) (N * _), _root_.mul_assoc, Monodromy.mul_scale_one,
        Monodromy.scale_scale, add_neg_cancel_right]
  rw [hsc, hG, map_mul, List.finRange_succ_last, List.map_append, List.prod_append,
    _root_.mul_assoc, show (4 * g + m : ℤ) - 1 + 1 = 4 * g + (m + 1 : ℕ) - 1 by push_cast; ring]
  refine congrArg (Monodromy.scale κ _) (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
  · refine (congrArg Units.val (map_list_prod (Units.map (pushHom j)) _)).trans ?_
    simp only [List.map_map, Function.comp_def, map_mul, map_inv]
  · rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hpush _)
  · rw [List.map_singleton, List.prod_singleton, loopMonodromy_eq_scale hκ]
    rfl

/-- If the monodromy around the cilium satisfies the relations of the loop algebra, it does so with
one more marked point. -/
theorem exists_loopAlgebra_hom_succ {g m : ℕ}
    (h : ∃ (M : Monodromy (graphAlgebra F g m).X)
        (e₀ : (graphAlgebra F 0 1).X ⟶ (graphAlgebra F g m).X),
      IsBoundaryMonodromy κ F g m M ∧ IsMonHom e₀ ∧
        ∀ V : C, loopMonodromy κ (graphPattern 0 1) F 0 V ≫ e₀ = M V) :
    ∃ (M : Monodromy (graphAlgebra F g (m + 1)).X)
        (e₀ : (graphAlgebra F 0 1).X ⟶ (graphAlgebra F g (m + 1)).X),
      IsBoundaryMonodromy κ F g (m + 1) M ∧ IsMonHom e₀ ∧
        ∀ V : C, loopMonodromy κ (graphPattern 0 1) F 0 V ≫ e₀ = M V := by
  let _ := coendMonObj F
  obtain ⟨M, e₀, hM, he₀, h⟩ := h
  let i : F.X ≅ (graphAlgebra F 0 1).X := (λ_ F.X).symm
  have hi : factorIncl F.one 1 0 = i.hom := (factorIncl_last F.one 0).trans (by
    show (λ_ F.X).inv ≫ 𝟙 (𝟙_ C) ▷ F.X = (λ_ F.X).inv
    rw [id_whiskerRight, Category.comp_id])
  have hi' : IsMonHom i.hom := hi ▸ isMonHom_factorIncl F (graphPattern 0 1) 0
  obtain ⟨E, hE, hι⟩ := exists_tensorHom_coproduct F (i.hom ≫ e₀) inferInstance
  have h' := eq_of_heq (Mon.mk.inj (graphAlgebra_succ (F := F) g m)).2
  have hμ : μ[(graphAlgebra F g (m + 1)).X] = μ[(graphAlgebra F g m).X ⊗ F.X] :=
    congrArg (@MonObj.mul C _ _ _) h'
  have hη : η[(graphAlgebra F g (m + 1)).X] = η[(graphAlgebra F g m).X ⊗ F.X] :=
    congrArg (@MonObj.one C _ _ _) h'
  have hE' : IsMonHom (i.inv ≫ E) := inferInstance
  refine ⟨_, i.inv ≫ E, isBoundaryMonodromy_succ hM,
    ⟨hE'.one_hom.trans hη.symm, hE'.mul_hom.trans (congrArg (_ ≫ ·) hμ.symm)⟩, fun V => ?_⟩
  show _ ≫ (i.inv ≫ E : _ ⟶ (graphAlgebra F g m).X ⊗ F.X) = (matrixComonoid V).comul ≫ _
  have hl : ∀ {Y : C} (q : (graphAlgebra F 0 1).X ⟶ Y),
      loopMonodromy κ (graphPattern 0 1) F 0 V ≫ q =
        (Vᘁ : C) ◁ κ.inv.app V ≫ F.ι V ≫ i.hom ≫ q := fun q =>
    (congrArg (· ≫ q) (loopMonodromy_apply hM.1 (graphPattern 0 1) F 0 V)).trans <|
      (congrArg (fun x => ((Vᘁ : C) ◁ κ.inv.app V ≫ F.ι V ≫ x) ≫ q) hi).trans (by
        simp only [Category.assoc])
  rw [hl, Iso.hom_inv_id_assoc, hι, ← comul_comp_tensorHom, ← hl, h]
  rfl

/-- On the sphere the monodromy around the cilium satisfies the relations of the loop algebra, for
every positive number of marked points and in every braided category. -/
theorem exists_loopAlgebra_hom_sphere (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) (F : CoendAlgebra C) :
    ∀ m : ℕ,
    ∃ (M : Monodromy (graphAlgebra F 0 (m + 1)).X)
        (e₀ : (graphAlgebra F 0 1).X ⟶ (graphAlgebra F 0 (m + 1)).X),
      IsBoundaryMonodromy κ F 0 (m + 1) M ∧ IsMonHom e₀ ∧
        ∀ V : C, loopMonodromy κ (graphPattern 0 1) F 0 V ≫ e₀ = M V
  | 0 => ⟨_, 𝟙 _, isBoundaryMonodromy_one_point hκ, inferInstance, fun _ => Category.comp_id _⟩
  | m + 1 => exists_loopAlgebra_hom_succ (exists_loopAlgebra_hom_sphere hκ F m)

variable {k : Type*} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [TensorCat.IsFusion k C] [Limits.HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

include k in
/-- In a modular category the monodromy around the cilium satisfies the relations of the loop
algebra: the loop algebra maps to the graph algebra of each genus with any number of marked points,
its monodromy going to that of the loop around the cilium. -/
theorem exists_loopAlgebra_hom (h : TensorCat.IsModular k θ) (hκ : κ ≪≫ κ = θ.symm) (g m : ℕ) :
    ∃ (M : Monodromy (graphAlgebra F g m).X)
        (e₀ : (graphAlgebra F 0 1).X ⟶ (graphAlgebra F g m).X),
      IsBoundaryMonodromy κ F g m M ∧ IsMonHom e₀ ∧
        ∀ V : C, loopMonodromy κ (graphPattern 0 1) F 0 V ≫ e₀ = M V := by
  induction m with
  | succ m ih => exact exists_loopAlgebra_hom_succ ih
  | zero =>
    have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
    obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
    obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
      (coevaluation_comp_twist_sq h.1.2)
      (fun loop ω hloop hω => bijective_linkPairing h F e he loop ω hloop hω) g
    obtain ⟨act, M, hM, hmul, hone, hfaith, hop⟩ := exists_boundaryAction F h.1.2 hφ
    obtain ⟨D, hDmul, hDone, hD⟩ :=
      exists_loop_representation (by rw [hκ, Iso.symm_symm_eq]; exact h.1.2) F
        (GluingPattern.tensorPow F.X g)
    obtain ⟨e₀, he₀⟩ := (hfaith.bijective _).2 D
    replace he₀ : e₀ ▷ _ ≫ act = D := he₀
    refine ⟨Monodromy.scale κ (-1) M, e₀, hM κ hκ, ⟨?_, ?_⟩, fun V => ?_⟩
    · refine (hfaith.bijective _).1 ?_
      show (η ≫ e₀) ▷ _ ≫ act = η ▷ _ ≫ act
      rw [comp_whiskerRight_assoc, he₀, hDone, hone]
    · refine (hfaith.bijective _).1 ?_
      show (μ ≫ e₀) ▷ _ ≫ act = ((e₀ ⊗ₘ e₀) ≫ μ) ▷ _ ≫ act
      rw [comp_whiskerRight_assoc, he₀, hDmul, comp_whiskerRight_assoc, hmul,
        tensorHom_whiskerRight_comp, he₀]
    · refine (hfaith.bijective_matrixOperator V).1 ?_
      show matrixOperator act (loopMonodromy _ (graphPattern 0 1) F 0 V ≫ e₀) =
        matrixOperator act (Monodromy.scale κ (-1) M V)
      have h1 : ∀ x : (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F 0 1).X,
          matrixOperator act (x ≫ e₀) = matrixOperator D x := fun x => matrixOperator_eq _ _ (by
        rw [comp_whiskerRight_assoc, he₀, whiskerRight_comp_eq])
      have h2 : Monodromy.scale κ (-1) M V = (Vᘁ : C) ◁ κ.inv.app V ≫ M V := by
        show (Vᘁ : C) ◁ ((show Aut V from κ.app V) ^ (-1 : ℤ)).hom ≫ _ = _
        rw [zpow_neg_one]
        rfl
      rw [h2]
      exact (h1 _).trans ((hD V).trans
        ((matrixOperator_whiskerLeft act _ (M V)).trans (by rw [hop])).symm)

end Embedding

end AGS.MonodromySanity
