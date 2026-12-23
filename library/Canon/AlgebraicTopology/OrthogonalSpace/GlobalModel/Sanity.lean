import Canon.AlgebraicTopology.OrthogonalSpace.GlobalModel
import Mathlib.LinearAlgebra.Matrix.Rank

universe u

open CategoryTheory Limits HomotopicalAlgebra
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

namespace OrthogonalSpace.Sanity

/-- A finite discrete group is a (zero-dimensional) compact Lie group. -/
theorem isCompactLieGroup_of_finite (K : Type u) [Group K] [TopologicalSpace K] [Finite K]
    [DiscreteTopology K] : IsCompactLieGroup K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
  refine ⟨inferInstance, 0, ‹_›, ?_⟩
  exact
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- A map between one-point spaces is a homeomorphism. -/
theorem isIso_of_subsingleton {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) (hX : ∀ a b : X, a = b)
    (hY : ∀ a b : Y, a = b) : IsIso f :=
  ⟨⟨TopCat.ofHom (ContinuousMap.const _ x), TopCat.ext fun _ => hX _ _,
    TopCat.ext fun _ => hY _ _⟩⟩

/-- A linear isometric embedding `ℝⁿ → ℝᵏ` forces `n ≤ k`. -/
theorem le_of_hom {a b : CoordLinearIsometryCat} (A : a ⟶ b) : a.dim ≤ b.dim := by
  have h := Matrix.rank_mul_le_right A.1ᵀ A.1
  rw [A.2, Matrix.rank_one, Fintype.card_fin] at h
  exact h.trans (Matrix.rank_le_height _)

/-- A linear isometric embedding `ℝⁿ → ℝᵏ` with `n > 0` forces `k > 0`. -/
theorem pos_of_hom {a b : CoordLinearIsometryCat} (A : a ⟶ b) (h : 0 < a.dim) : 0 < b.dim :=
  h.trans_le (le_of_hom A)

/-- A map with the left lifting property against itself is an isomorphism. -/
theorem isIso_of_hasLiftingProperty_self {C : Type*} [Category C] {A B : C} (i : A ⟶ B)
    [HasLiftingProperty i i] : IsIso i :=
  have sq : CommSq (𝟙 A) i i (𝟙 B) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shiftSeq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

theorem continuous_shiftSeq : Continuous shiftSeq :=
  continuous_pi fun n => by
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_apply n

theorem shiftSeq_ne_zero {x : ℕ → ℝ} (hx : x ≠ 0) : shiftSeq x ≠ 0 := fun h =>
  hx (funext fun n => congrFun h (n + 1))

/-- The straight-line homotopy from `x` to its shift avoids `0`. -/
theorem segment_shift_ne_zero {x : ℕ → ℝ} (hx : x ≠ 0) (t : ℝ) :
    (fun n => (1 - t) * x n + t * shiftSeq x n) ≠ 0 := by
  intro h
  apply hx
  have hc : ∀ n, (1 - t) * x (n + 1) + t * x n = 0 := fun n => congrFun h (n + 1)
  by_cases ht : 1 - t = 0
  · funext n
    have := hc n
    rw [ht, show t = 1 by linarith] at this
    simpa only [Pi.zero_apply, zero_mul, one_mul, zero_add] using this
  · funext n
    induction n with
    | zero =>
      have := congrFun h 0
      simp only [shiftSeq, mul_zero, add_zero, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left ht
    | succ n ih =>
      have := hc n
      rw [ih, Pi.zero_apply, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left ht

/-- The straight-line homotopy from the shift of `x ≠ 0` to `e₀` avoids `0`. -/
theorem segment_e0_ne_zero {x : ℕ → ℝ} (hx : x ≠ 0) (t : ℝ) :
    (fun n => (1 - t) * shiftSeq x n + t * (if n = 0 then 1 else 0)) ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · subst ht
    apply hx
    funext n
    simpa only [Pi.zero_apply, sub_zero, shiftSeq, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, mul_zero, add_zero] using congrFun h (n + 1)
  · have := congrFun h 0
    simp only [shiftSeq, mul_zero, if_pos, zero_add, mul_one, Pi.zero_apply] at this
    exact ht this

/-- `(ℕ → ℝ) ∖ {0}` is contractible: `x ≃ shift x ≃ e₀` by straight lines. -/
instance : ContractibleSpace {x : ℕ → ℝ // x ≠ 0} := by
  let sh : C({x : ℕ → ℝ // x ≠ 0}, {x : ℕ → ℝ // x ≠ 0}) :=
    ⟨fun x => ⟨shiftSeq x.1, shiftSeq_ne_zero x.2⟩,
      (continuous_shiftSeq.comp continuous_subtype_val).subtype_mk _⟩
  have e0 : (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) ≠ 0 := fun h => by
    simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h 0
  let H₁ : (ContinuousMap.id _).Homotopy sh :=
    { toFun := fun p => ⟨fun n => (1 - (p.1 : ℝ)) * p.2.1 n + p.1 * shiftSeq p.2.1 n,
        segment_shift_ne_zero p.2.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun n =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul (((continuous_apply n).comp
          continuous_shiftSeq).comp (continuous_subtype_val.comp continuous_snd)))) _
      map_zero_left := fun x => Subtype.ext (funext fun n => by
        simp only [Set.Icc.coe_zero, sub_zero, ne_eq, one_mul, zero_mul, add_zero,
          ContinuousMap.id_apply])
      map_one_left := fun x => Subtype.ext (funext fun n => by
        simp only [Set.Icc.coe_one, sub_self, ne_eq, zero_mul, one_mul, zero_add,
          ContinuousMap.coe_mk, sh]) }
  let H₂ : sh.Homotopy (ContinuousMap.const _ ⟨_, e0⟩) :=
    { toFun := fun p => ⟨fun n => (1 - (p.1 : ℝ)) * shiftSeq p.2.1 n +
          p.1 * (if n = 0 then 1 else 0), segment_e0_ne_zero p.2.2 p.1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun n =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (((continuous_apply n).comp continuous_shiftSeq).comp
            (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _
      map_zero_left := fun x => Subtype.ext (funext fun n => by
        simp only [Set.Icc.coe_zero, sub_zero, ne_eq, one_mul, mul_ite, mul_one, mul_zero, ite_self,
          add_zero, ContinuousMap.coe_mk, sh])
      map_one_left := fun x => Subtype.ext (funext fun n => by
        simp only [Set.Icc.coe_one, sub_self, ne_eq, zero_mul, mul_ite, mul_one, mul_zero, zero_add,
          ContinuousMap.const_apply]) }
  exact (contractible_iff_id_nullhomotopic _).2
    ⟨_, ContinuousMap.Homotopic.trans ⟨H₁⟩ ⟨H₂⟩⟩

/-- Test weak equivalences: the homeomorphisms. -/
@[instance_reducible]
def globalIsoWE : CategoryWithWeakEquivalences TopCat.{u} := ⟨MorphismProperty.isomorphisms _⟩

/-- Test weak equivalences: the maps `f : X → Y` with `X` non-empty iff `Y` is. -/
@[instance_reducible]
def nonemptyWE : CategoryWithWeakEquivalences TopCat.{u} :=
  ⟨fun X Y _ => (Nonempty X ↔ Nonempty Y)⟩

/-- The constant orthogonal space at a space `T`. -/
def globalConstSpace (T : TopCat.{u}) : OrthogonalSpace.{u} :=
  ⟨(Functor.const _).obj T, fun _ _ => continuous_snd⟩

/-- The orthogonal space `X₊`: empty at `ℝ⁰`, a point at `ℝⁿ` for `n > 0`. -/
def posPoint : OrthogonalSpace.{u} :=
  ⟨{ obj := fun a => TopCat.of {_x : PUnit.{u + 1} // 0 < a.dim}
     map := fun A => TopCat.ofHom ⟨fun x => ⟨x.1, pos_of_hom A x.2⟩,
       continuous_of_const fun _ _ => Subtype.ext rfl⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl },
    fun _ _ => continuous_of_const fun _ _ => Subtype.ext rfl⟩

/-- The orthogonal space `X₊₊`: empty at `ℝ⁰` and `ℝ¹`, a point at `ℝⁿ` for `n ≥ 2`. -/
def posPoint2 : OrthogonalSpace.{u} :=
  ⟨{ obj := fun a => TopCat.of {_x : PUnit.{u + 1} // 1 < a.dim}
     map := fun A => TopCat.ofHom ⟨fun x => ⟨x.1, x.2.trans_le (le_of_hom A)⟩,
       continuous_of_const fun _ _ => Subtype.ext rfl⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl },
    fun _ _ => continuous_of_const fun _ _ => Subtype.ext rfl⟩

/-- The unique morphism to the point. -/
def toPt (X : OrthogonalSpace.{u}) : X ⟶ globalConstSpace (TopCat.of PUnit.{u + 1}) :=
  ObjectProperty.homMk
    { app := fun _ => TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
      naturality := fun _ _ _ => rfl }

/-- The embedding `0 → ℝ`. -/
def emb01 : (⟨0⟩ : CoordLinearIsometryCat) ⟶ ⟨1⟩ := ⟨0, Matrix.ext fun i => i.elim0⟩

/-- The embedding `ℝ → ℝ²` onto the first coordinate. -/
def emb12 : (⟨1⟩ : CoordLinearIsometryCat) ⟶ ⟨2⟩ :=
  ⟨Matrix.of fun i _ => if i = 0 then 1 else 0, by
    ext i j
    fin_cases i; fin_cases j
    simp only [Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply_eq]⟩

/-- The product tensoring `(X, A) ↦ X × A` of spaces over spaces. -/
def prodTensor : TopCat.{u} ⥤ TopCat.{u} ⥤ TopCat.{u} where
  obj X :=
    { obj A := TopCat.of (X × A)
      map g := TopCat.ofHom ((ContinuousMap.id X).prodMap g.hom)
      map_id _ := rfl
      map_comp _ _ := rfl }
  map f :=
    { app A := TopCat.ofHom (f.hom.prodMap (ContinuousMap.id A))
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit isomorphism `X × * ≅ X` of the product tensoring. -/
def prodTensorUnitIso : prodTensor.{u}.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 _ where
  hom := { app _ := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩, naturality := fun _ _ _ => rfl }
  inv :=
    { app _ := TopCat.ofHom ⟨fun x => (x, PUnit.unit), continuous_id.prodMk continuous_const⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The cyclic group of order two, discrete. -/
def C2 : Type := Multiplicative (ZMod 2)

instance : Group C2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
instance : TopologicalSpace C2 := ⊥
instance : DiscreteTopology C2 := ⟨rfl⟩

/-- The generator of `C₂`. -/
def C2.gen : C2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem C2.eq_one_or_gen (g : C2) : g = 1 ∨ g = C2.gen :=
  (by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1) g

/-- `C₂` acting on itself by left translation (a free `C₂`-space). -/
def regC2 : GSpaceCat.{0} C2 :=
  ⟨{ V := TopCat.of C2
     ρ := { toFun := fun g => TopCat.ofHom ⟨(g * ·), continuous_of_discreteTopology⟩
            map_one' := TopCat.ext fun x => one_mul x
            map_mul' := fun g h => TopCat.ext fun x => mul_assoc g h x } },
    continuous_of_discreteTopology⟩

/-- The one-point `C₂`-space. -/
def ptC2 : GSpaceCat.{0} C2 :=
  ⟨{ V := TopCat.of PUnit, ρ := 1 }, continuous_of_const fun _ _ => rfl⟩

/-- `x ↦ -x` on `(ℕ → ℝ) ∖ {0}`. -/
def negMap : TopCat.of {x : ℕ → ℝ // x ≠ 0} ⟶ TopCat.of {x : ℕ → ℝ // x ≠ 0} :=
  TopCat.ofHom ⟨fun x => ⟨-x.1, neg_ne_zero.2 x.2⟩,
    (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩

/-- The universal free `C₂`-space `E = (ℕ → ℝ) ∖ {0}`, the generator acting by `x ↦ -x`. -/
def negC2 : GSpaceCat.{0} C2 :=
  ⟨{ V := TopCat.of {x : ℕ → ℝ // x ≠ 0}
     ρ := { toFun := fun g => if g = 1 then 𝟙 _ else negMap
            map_one' := if_pos rfl
            map_mul' := fun g h => by
              rcases C2.eq_one_or_gen g with rfl | rfl <;>
                rcases C2.eq_one_or_gen h with rfl | rfl
              · simp only [ne_eq, mul_one, ↓reduceIte, End.mul_def, Category.comp_id]
              · simp only [ne_eq, one_mul, ↓reduceIte, mul_ite, End.mul_def, Category.comp_id]
              · simp only [ne_eq, mul_one, ↓reduceIte, ite_mul, End.mul_def, Category.comp_id,
                  Category.id_comp]
              · rw [if_pos (by decide), if_neg (by decide)]
                exact TopCat.ext fun x => Subtype.ext (neg_neg x.1).symm } },
    continuous_prod_of_discrete_left.2 fun g => by
      change Continuous
        (TopCat.Hom.hom (if g = 1 then 𝟙 (TopCat.of {x : ℕ → ℝ // x ≠ 0}) else negMap))
      exact ContinuousMap.continuous _⟩

theorem negC2_ρ_gen : negC2.obj.ρ C2.gen = negMap := by
  show (if C2.gen = 1 then 𝟙 _ else negMap) = negMap
  exact if_neg (by decide)

instance : ContractibleSpace negC2.obj.V :=
  inferInstanceAs (ContractibleSpace {x : ℕ → ℝ // x ≠ 0})

/-- `E = (ℕ → ℝ) ∖ {0}` is free: `E^H = ∅` for every subgroup `H ≠ 1` of `C₂`. -/
theorem negC2_free (H : Subgroup C2) (_ : IsClosed (H : Set C2)) (hH : H ≠ ⊥) :
    IsEmpty ((GSpaceCat.fixedPoints (H : Set C2)).obj negC2) := by
  refine ⟨fun x => ?_⟩
  have hg : C2.gen ∈ H := by
    by_contra hg
    exact hH ((Subgroup.eq_bot_iff_forall H).2 fun g hg' =>
      (C2.eq_one_or_gen g).resolve_right fun e => hg (e ▸ hg'))
  have hx := x.2 C2.gen hg
  rw [negC2_ρ_gen] at hx
  have h' : -x.1.1 = x.1.1 := congrArg Subtype.val hx
  exact x.1.2 (funext fun n => by
    have := congrFun h' n
    rw [Pi.neg_apply] at this
    rw [Pi.zero_apply]
    linarith)

/-- `X₊(ℝ⁰)` is empty, as a `G`-space for the trivial group. -/
theorem evalRep_posPoint_isEmpty :
    IsEmpty ((evalRep (1 : Unit →* O(0)) continuous_const).obj posPoint.{u}).obj.V :=
  ⟨fun x => Nat.lt_irrefl 0 x.2⟩

/-- On a constant orthogonal space every structure map is the identity. -/
theorem structureMap_const_apply {G : Type} [Monoid G] [TopologicalSpace G] {n k : ℕ}
    {ρ : G →* O(n)} {σ : G →* O(k)} (hρ : Continuous ρ) (hσ : Continuous σ)
    (A : (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩) (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1)
    (T : TopCat.{u}) (x : T) : ((structureMap hρ hσ A hA).app (globalConstSpace T)).hom.hom x = x :=
  rfl

/-- A global fibration is a strong level fibration. -/
theorem globalFibrations_le_strongLevel [CategoryWithWeakEquivalences TopCat.{u}]
    [CategoryWithFibrations TopCat.{u}] {X Y : OrthogonalSpace.{u}} (f : X ⟶ Y)
    (hf : globalFibrations f) : fLevelFibrations (fun K _ _ => IsCompactLieGroup K) f :=
  hf.1

/-- Identities are global fibrations, for weak equivalences and fibrations of spaces that contain
the homeomorphisms: the comparison into the pullback along an identity is an isomorphism. -/
theorem globalFibrations_id [CategoryWithWeakEquivalences TopCat.{u}]
    [CategoryWithFibrations TopCat.{u}]
    (hW : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), IsIso f → weakEquivalences TopCat f)
    (hF : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), IsIso f → fibrations TopCat f)
    (X : OrthogonalSpace.{u}) : globalFibrations (𝟙 X) := by
  refine ⟨fun G _ _ _ n ρ _ => hF _ inferInstance,
    fun G _ _ _ n k ρ σ hρ hσ _ A hA => hW _ ?_⟩
  refine (isIso_comp_right_iff _ (pullback.fst _ _)).1 ?_
  rw [pullback.lift_fst]
  infer_instance

/-- The point is static (the terminal orthogonal space is fibrant), for any weak equivalences
containing the homeomorphisms. -/
theorem isStatic_point [CategoryWithWeakEquivalences TopCat.{u}]
    (hW : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), IsIso f → weakEquivalences TopCat f) :
    IsStatic (globalConstSpace (TopCat.of PUnit.{u + 1})) := by
  intro G _ _ _ n k ρ σ hρ hσ _ A hA H _
  exact hW _ (isIso_of_subsingleton _ ⟨PUnit.unit, fun _ _ => rfl⟩ (fun _ _ => Subtype.ext rfl)
    (fun _ _ => Subtype.ext rfl))

/-- A static orthogonal space is positively static. -/
theorem IsStatic.isPositivelyStatic [CategoryWithWeakEquivalences TopCat.{u}]
    {X : OrthogonalSpace.{u}} (h : IsStatic X) : IsPositivelyStatic X :=
  fun G _ _ hG n k ρ σ hρ hσ hi _ => h G hG n k ρ σ hρ hσ hi

section Homeomorphisms

attribute [local instance] globalIsoWE

/-- `X₊` is not static: `X₊(0 → ℝ) : ∅ → *` is not a homeomorphism (`G` trivial, `V = 0`). -/
theorem not_isStatic_posPoint : ¬ IsStatic posPoint.{u} := by
  intro h
  have hi := h Unit (isCompactLieGroup_of_finite Unit) 0 1 1 1 continuous_const continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) emb01 (fun _ => Matrix.ext fun _ j => j.elim0) ⊤
    (isClosed_discrete _)
  obtain ⟨⟨g, -, -⟩⟩ := hi
  exact Nat.lt_irrefl 0 (g.hom ⟨⟨PUnit.unit, Nat.one_pos⟩, fun _ _ => rfl⟩).1.2

/-- `X₊` is positively static: above `ℝ⁰` all its fixed-point maps are maps of points. -/
theorem isPositivelyStatic_posPoint : IsPositivelyStatic posPoint.{u} := by
  intro G _ _ _ n k ρ σ hρ hσ _ hn A hA H _
  exact isIso_of_subsingleton _ ⟨⟨PUnit.unit, hn⟩, fun _ _ => rfl⟩
    (fun _ _ => Subtype.ext (Subtype.ext rfl)) (fun _ _ => Subtype.ext (Subtype.ext rfl))

/-- `X₊₊` is not positively static: `X₊₊(ℝ → ℝ²) : ∅ → *` is not a homeomorphism (`G` trivial,
`V = ℝ ≠ 0` faithful, `W = ℝ²`). -/
theorem not_isPositivelyStatic_posPoint2 : ¬ IsPositivelyStatic posPoint2.{u} := by
  intro h
  have hi := h Unit (isCompactLieGroup_of_finite Unit) 1 2 1 1 continuous_const continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) Nat.one_pos emb12 (fun _ => by
      simp only [MonoidHom.one_apply, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one]) ⊤
    (isClosed_discrete _)
  obtain ⟨⟨g, -, -⟩⟩ := hi
  exact Nat.lt_irrefl 1 (g.hom ⟨⟨PUnit.unit, Nat.one_lt_two⟩, fun _ _ => rfl⟩).1.2

/-- `X₊ → *` is not a global fibration: `X₊(0)^G = ∅` is not `* ×_* X₊(ℝ)^G = *`. -/
theorem not_globalFibration_toPt_posPoint [CategoryWithFibrations TopCat.{u}] :
    ¬ globalFibrations (toPt posPoint.{u}) := by
  rintro ⟨-, h⟩
  have hi := h Unit (isCompactLieGroup_of_finite Unit) 0 1 1 1 continuous_const continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) emb01 (fun _ => Matrix.ext fun _ j => j.elim0)
  obtain ⟨⟨g, -, -⟩⟩ := hi
  exact Nat.lt_irrefl 0 ((pullback.lift
    (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} ⟨PUnit.unit, fun _ _ => rfl⟩))
    (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} ⟨⟨PUnit.unit, Nat.one_pos⟩, fun _ _ => rfl⟩))
    (TopCat.ext fun _ => rfl) ≫ g).hom PUnit.unit).1.2

end Homeomorphisms

section PositiveCofibration

variable [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]
  [∀ m : ℤ, (restrict.{u} (atMost m)).IsRightAdjoint]
  [∀ m : ℕ, HasPushouts (GSpaceCat.{u} O(m))]

/-- `∅ → *` is not a positive cofibration: at `ℝ⁰` it is not a homeomorphism. -/
theorem not_positiveCofibration_empty :
    ¬ positiveCofibrations (toPt (globalConstSpace (TopCat.of PEmpty.{u + 1}))) := by
  rintro ⟨-, h⟩
  exact PEmpty.elim ((inv ((toPt (globalConstSpace (TopCat.of PEmpty.{u + 1}))).hom.app ⟨0⟩)).hom
    PUnit.unit)

/-- Identities are positive cofibrations: every relative latching map `ν_m (𝟙 X)` is an
isomorphism, so it is a flat cofibration, and `𝟙 X(0)` is a homeomorphism. -/
theorem positiveCofibrations_id (X : OrthogonalSpace.{u}) : positiveCofibrations (𝟙 X) := by
  refine ⟨fun m A B q _ => ?_, inferInstanceAs (IsIso (𝟙 _))⟩
  have h : pushout.inl _ _ ≫ relativeLatchingMap m (𝟙 X) = 𝟙 _ := by
    rw [relativeLatchingMap, pushout.inl_desc, CategoryTheory.Functor.map_id]
  have : IsIso (pushout.inl _ _ ≫ relativeLatchingMap m (𝟙 X)) := by rw [h]; infer_instance
  have : IsIso (relativeLatchingMap m (𝟙 X)) := IsIso.of_isIso_comp_left (pushout.inl _ _) _
  infer_instance

/-- The flat clause: when every map of spaces is a weak equivalence and a fibration, each
relative latching map `ν_m f` of a positive cofibration lifts against itself, so is an
isomorphism. -/
theorem isIso_relativeLatchingMap_of_positiveCofibration
    (hW : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), weakEquivalences TopCat f)
    (hF : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), fibrations TopCat f)
    {X Y : OrthogonalSpace.{u}} (f : X ⟶ Y) (hf : positiveCofibrations f) (m : ℕ) :
    IsIso (relativeLatchingMap m f) :=
  have := hf.1 m (relativeLatchingMap m f) fun _ _ => ⟨hW _, hF _⟩
  isIso_of_hasLiftingProperty_self _

end PositiveCofibration

/-- `c(j)` is the end `A × {0}` of the cylinder followed by `A × [0, 1] → Z(j)`: a map out of
`Z(j)` restricts along `c(j)` to its value at height `0`, not at the glued end `1`. -/
theorem mappingCylinderι_desc {C : Type*} [Category C] (T : C ⥤ TopCat.{u} ⥤ C)
    (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) [HasPushouts C] {A B W : C} (j : A ⟶ B)
    (h : (T.obj A).obj (TopCat.of (ULift.{u} unitInterval)) ⟶ W) (k : B ⟶ W)
    (w : (e.inv.app A ≫ (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
      (ULift.up.{u} (1 : unitInterval))))) ≫ h = j ≫ k) :
    mappingCylinderι T e j ≫ (pushout.desc h k w : mappingCylinder T e j ⟶ W) =
      e.inv.app A ≫ (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
        (ULift.up.{u} (0 : unitInterval)))) ≫ h := by
  simp only [mappingCylinderι, Category.assoc, pushout.inl_desc]

/-- The factorisation `j = r(j) ∘ c(j)` through the mapping cylinder. -/
theorem mappingCylinderι_π {C : Type*} [Category C] (T : C ⥤ TopCat.{u} ⥤ C)
    (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) [HasPushouts C] {A B : C} (j : A ⟶ B) :
    mappingCylinderι T e j ≫ mappingCylinderπ T e j = j := by
  have h : (T.obj A).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
      (ULift.up.{u} (0 : unitInterval))) ≫ TopCat.ofHom (ContinuousMap.const
        (ULift.{u} unitInterval) PUnit.unit)) = 𝟙 _ := (T.obj A).map_id _
  simp only [mappingCylinderι, mappingCylinderπ, Category.assoc, pushout.inl_desc]
  rw [← Functor.map_comp_assoc, h, Category.id_comp, Iso.inv_hom_id_app_assoc]

/-- `r(j)` is the identity on `B ⊆ Z(j)` and is the map out of the pushout `Z(j)` induced by
`A × [0, 1] → A → B` and `id_B`. -/
theorem mappingCylinderπ_eq_desc {C : Type*} [Category C] (T : C ⥤ TopCat.{u} ⥤ C)
    (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) [HasPushouts C] {A B : C} (j : A ⟶ B) :
    pushout.inr _ _ ≫ mappingCylinderπ T e j = 𝟙 B ∧ ∃ w, mappingCylinderπ T e j = pushout.desc
      ((T.obj A).map (TopCat.ofHom (ContinuousMap.const (ULift.{u} unitInterval) PUnit.unit)) ≫
        e.hom.app A ≫ j) (𝟙 B) w :=
  ⟨pushout.inr_desc _ _ _, _, rfl⟩

/-- `Z(j)` is the set of pushout products `c(j) □ i_k`, `k ≥ 0`, as `MorphismProperty.ofHoms`. -/
theorem mappingCylinderPushoutProducts_eq_ofHoms {C : Type*} [Category C]
    (T : C ⥤ TopCat.{u} ⥤ C) (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) [HasPushouts C]
    {A B : C} (j : A ⟶ B) :
    mappingCylinderPushoutProducts T e j = MorphismProperty.ofHoms fun k : ℕ =>
      (Functor.PushoutObjObj.ofHasPushout T (mappingCylinderι T e j)
        (TopCat.diskBoundaryInclusion.{u} k)).ι :=
  rfl

/-- Every member of `Z(j)` is, as an arrow, some `c(j) □ i_k`, and conversely. -/
theorem mappingCylinderPushoutProducts_iff {C : Type*} [Category C] (T : C ⥤ TopCat.{u} ⥤ C)
    (e : T.flip.obj (TopCat.of PUnit.{u + 1}) ≅ 𝟭 C) [HasPushouts C] {A B : C} (j : A ⟶ B)
    {X Y : C} (f : X ⟶ Y) :
    mappingCylinderPushoutProducts T e j f ↔ ∃ k : ℕ, Arrow.mk f = Arrow.mk
      (Functor.PushoutObjObj.ofHasPushout T (mappingCylinderι T e j)
        (TopCat.diskBoundaryInclusion.{u} k)).ι :=
  MorphismProperty.ofHoms_iff _ _

/-- In spaces with the product tensoring, `Z(𝟙_*)` does not contain `𝟙_∅`: every `c(j) □ i_k`
has target `Z(j) × Dᵏ ⊇ {1} × D^k ≠ ∅`. -/
theorem not_mappingCylinderPushoutProducts_id_empty :
    ¬ mappingCylinderPushoutProducts prodTensor.{u} prodTensorUnitIso
      (𝟙 (TopCat.of PUnit.{u + 1})) (𝟙 (TopCat.of PEmpty.{u + 1})) := by
  intro h
  obtain ⟨k, hk⟩ := (mappingCylinderPushoutProducts_iff _ _ _ _).1 h
  have hr := congrArg Arrow.right hk
  let Z : TopCat.{u} :=
    mappingCylinder prodTensor.{u} prodTensorUnitIso (𝟙 (TopCat.of PUnit.{u + 1}))
  let z : Z := (pushout.inr _ _ : TopCat.of PUnit.{u + 1} ⟶ Z) PUnit.unit
  let d : TopCat.disk.{u} k := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact PEmpty.elim ((eqToHom hr.symm) (show TopCat.of (_ × TopCat.disk.{u} k) from (z, d)))

/-- `X ⊗ ∅` is empty at every level. -/
theorem tensor_obj_empty_isEmpty (X : OrthogonalSpace.{u}) (V : CoordLinearIsometryCat) :
    IsEmpty (((tensor.obj X).obj (TopCat.of PEmpty.{u + 1})).obj.obj V) :=
  ⟨fun p => PEmpty.elim (show X.obj.obj V × PEmpty from p).2⟩

/-- The unit isomorphism `X ⊗ * ≅ X` forgets the point. -/
theorem tensorUnitIso_hom_app_apply (X : OrthogonalSpace.{u}) (V : CoordLinearIsometryCat)
    (x : X.obj.obj V) :
    (tensorUnitIso.hom.app X).hom.app V (show X.obj.obj V × PUnit.{u + 1} from (x, PUnit.unit)) =
      x :=
  rfl

section Restriction

variable {G : Type} [Monoid G] [TopologicalSpace G] {n k : ℕ} {ρ : G →* O(n)} {σ : G →* O(k)}
  (hρ : Continuous ρ) (hσ : Continuous σ)

/-- `ρ_φ` corepresents `X(φ)^G`: precomposition with it is `X(φ)^G` on `G`-fixed points. -/
theorem restrictionMorphism_comp (A : (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩)
    (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) {LV LW X : OrthogonalSpace.{u}}
    (eV : (evalRep ρ hρ ⋙ GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy LV)
    (eW : (evalRep σ hσ ⋙ GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy LW)
    (g : LV ⟶ X) :
    eW.homEquiv (restrictionMorphism hρ hσ A hA eV eW ≫ g) =
      (GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).map ((structureMap hρ hσ A hA).app X)
        (eV.homEquiv g) := by
  rw [eW.homEquiv_comp, restrictionMorphism, Equiv.apply_symm_apply]
  conv_rhs => rw [← Category.id_comp g, eV.homEquiv_comp]
  exact (NatTrans.naturality_apply (Functor.whiskerRight (structureMap hρ hσ A hA)
    (GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat)) g _).symm

/-- Restriction along the identity embedding is the identity of `L_{G,V}`. -/
theorem restrictionMorphism_id {LV : OrthogonalSpace.{u}}
    (eV : (evalRep ρ hρ ⋙ GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy LV) :
    restrictionMorphism hρ hρ (𝟙 _) (fun g => (mul_one (ρ g).1).trans (one_mul (ρ g).1).symm)
      eV eV = 𝟙 LV := by
  have h1 : (structureMap hρ hρ (𝟙 _)
      (fun g => (mul_one (ρ g).1).trans (one_mul (ρ g).1).symm)).app LV = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Action.Hom.ext (LV.obj.map_id _))
  rw [restrictionMorphism, h1, CategoryTheory.Functor.map_id]
  exact eV.homEquiv.symm_apply_apply _

end Restriction

section TestMaps

variable [HasPushouts OrthogonalSpace.{u}]
  [∀ (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) (ρ : G →* O(n)) (hρ : Continuous ρ),
    (evalRep.{u} ρ hρ ⋙ GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).IsCorepresentable]

/-- Each `c(ρ_φ) □ i_m` for compact Lie `G`, faithful `V` and arbitrary `W` lies in `K`. -/
theorem mem_globalTestMaps (G : Type) [Group G] [TopologicalSpace G] (hG : IsCompactLieGroup G)
    {n k : ℕ} (ρ : G →* O(n)) (σ : G →* O(k)) (hρ : Continuous ρ) (hσ : Continuous σ)
    (hi : Function.Injective ρ) (A : (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩)
    (hA : ∀ g, (σ g).1 * A.1 = A.1 * (ρ g).1) (m : ℕ) :
    globalTestMaps (Functor.PushoutObjObj.ofHasPushout tensor (mappingCylinderι tensor
      tensorUnitIso (restrictionMorphism hρ hσ A hA (Functor.corepresentableBy _)
        (Functor.corepresentableBy _))) (TopCat.diskBoundaryInclusion.{u} m)).ι :=
  ⟨G, _, _, n, k, ρ, σ, hρ, hσ, A, hA, hG, hi, MorphismProperty.ofHoms.mk m⟩

/-- `K` does not contain the identity of the empty orthogonal space: each member
`c(ρ_φ) □ i_m` has target `Z(ρ_φ) ⊗ Dᵐ`, non-empty at `V` since `L_{G,V}(V)^G ∋ 1`. -/
theorem not_globalTestMaps_id_empty :
    ¬ globalTestMaps (𝟙 (globalConstSpace (TopCat.of PEmpty.{u + 1}))) := by
  rintro ⟨G, _, _, n, k, ρ, σ, hρ, hσ, A, hA, -, -, h⟩
  obtain ⟨m, hm⟩ := (mappingCylinderPushoutProducts_iff _ _ _ _).1 h
  have hr := congrArg Arrow.right hm
  let F := evalRep.{u} ρ hρ ⋙ GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat
  let y := F.corepresentableBy.homEquiv (𝟙 _)
  let x := (show ↑((GSpaceCat.fixedPoints (Set.univ : Set G)).obj
    ((evalRep.{u} ρ hρ).obj F.coreprX)) from y).1
  let z := (pushout.inr _ _ : _ ⟶ mappingCylinder tensor tensorUnitIso
    (restrictionMorphism hρ hσ A hA (Functor.corepresentableBy _)
      (Functor.corepresentableBy _))).hom.app ⟨n⟩ x
  let d : TopCat.disk.{u} m := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact PEmpty.elim ((eqToHom hr.symm).hom.app ⟨n⟩ (show _ × TopCat.disk.{u} m from (z, d)))

end TestMaps

section Cofree

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌} (U : CompleteUniverse 𝒰)

/-- The stages of `U_K` are indexing spaces of the complete universe `𝒰` (finite-dimensional and
`K`-invariant): the coordinatised universe is an exhaustion of the library's `GUniverse`. -/
theorem range_incl_mem_indexingSet (m : ℕ) :
    LinearMap.range (U.incl m).toLinearMap ∈ 𝒰.indexingSet.carrier := by
  refine ⟨inferInstance, fun g _ ⟨x, hx⟩ => ⟨Matrix.toEuclideanLin (U.rep m g).1 x, ?_⟩⟩
  rw [LinearIsometry.coe_toLinearMap, U.incl_rep, ← hx]
  rfl

/-- Each stage of `U_K` lies in every later stage inside `𝒰`. -/
theorem range_incl_mono {m p : ℕ} (h : m ≤ p) :
    LinearMap.range (U.incl m).toLinearMap ≤ LinearMap.range (U.incl p).toLinearMap := by
  induction p, h using Nat.le_induction with
  | base => exact le_rfl
  | succ p _ ih =>
    refine ih.trans fun _ ⟨x, hx⟩ => ⟨Matrix.toEuclideanLin (U.step p).1 x, ?_⟩
    rw [LinearIsometry.coe_toLinearMap, U.incl_step, ← hx]
    rfl

/-- A complete universe is infinite-dimensional: its stages have unbounded dimension (the trivial
representation `ℝ^N` embeds in `𝒰`, hence in one stage). -/
theorem completeUniverse_dim_unbounded (N : ℕ) : ∃ p, N ≤ U.dim p := by
  obtain ⟨f, -⟩ := U.isComplete (EuclideanSpace ℝ (Fin N)) 1 fun _ => continuous_const
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  choose q x hx using fun i => U.exhaustive (f (b i))
  let p := Finset.univ.sup q
  have hle : LinearMap.range f.toLinearMap ≤ LinearMap.range (U.incl p).toLinearMap := by
    rw [LinearMap.range_eq_map, ← b.toBasis.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine range_incl_mono U (Finset.le_sup (f := q) (Finset.mem_univ i)) ⟨x i, ?_⟩
    rw [LinearIsometry.coe_toLinearMap, hx i]
    simp [b]
  refine ⟨p, ?_⟩
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj f.injective, finrank_euclideanSpace_fin] at h
  exact h.trans ((LinearMap.finrank_range_le _).trans (finrank_euclideanSpace_fin).le)

variable [HasColimitsOfShape ℕ (GSpaceCat.{u} K)]

/-- `Y(U_K)` is the colimit of the sequence `Y(ℝ^{d_0}) → Y(ℝ^{d_1}) → ⋯` of `K`-spaces. -/
theorem underlying_obj (Y : OrthogonalSpace.{u}) :
    U.underlying.obj Y = colimit ((Functor.ofSequence fun m => structureMap (U.continuous_rep m)
      (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj Y) :=
  rfl

/-- The stages `Y(ℝ^{d_m})` map compatibly to `Y(U_K)`. -/
theorem underlying_cocone (Y : OrthogonalSpace.{u}) :
    ∃ ι : ∀ m, (evalRep (U.rep m) (U.continuous_rep m)).obj Y ⟶ U.underlying.obj Y, ∀ m,
      (structureMap (U.continuous_rep m) (U.continuous_rep (m + 1)) (U.step m)
        (U.step_comm m)).app Y ≫ ι (m + 1) = ι m :=
  ⟨fun m => colimit.ι ((Functor.ofSequence fun m => structureMap (U.continuous_rep m)
      (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj Y) m, fun m => by
    have := colimit.w ((Functor.ofSequence fun m => structureMap (U.continuous_rep m)
      (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj Y)
        (homOfLE (Nat.le_add_right m 1))
    rw [Functor.flip_obj_map, Functor.ofSequence_map_homOfLE_succ] at this
    exact this⟩

/-- `X₊(U_K)` is non-empty although `X₊(ℝ⁰) = ∅`: some stage `ℝ^{d_p}` of `U_K` is non-zero. -/
theorem nonempty_underlying_posPoint : Nonempty (U.underlying.obj posPoint.{u}).obj.V := by
  obtain ⟨p, hp⟩ := completeUniverse_dim_unbounded U 1
  exact ⟨(colimit.ι ((Functor.ofSequence fun m => structureMap (U.continuous_rep m)
    (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj posPoint.{u}) p).hom.hom.hom
      ⟨PUnit.unit, hp⟩⟩

/-- The empty `K`-space. -/
def emptyKSpace (K : Type) [Group K] [TopologicalSpace K] : GSpaceCat.{u} K :=
  ⟨{ V := TopCat.of PEmpty.{u + 1}, ρ := 1 }, continuous_of_const fun p _ => p.2.elim⟩

/-- `R_K(∅)` has no point: a map `* → R_K(∅)` is a `K`-map `*(U_K) = * → ∅`. -/
theorem isEmpty_hom_cofreeFunctor_empty [U.underlying.IsLeftAdjoint] :
    IsEmpty (globalConstSpace (TopCat.of PUnit.{u + 1}) ⟶
      (cofreeFunctor U).obj (emptyKSpace.{u} K)) := by
  refine ⟨fun f => ?_⟩
  let g := ((Adjunction.ofIsLeftAdjoint U.underlying).homEquiv _ _).symm f
  exact PEmpty.elim (g.hom.hom.hom ((colimit.ι ((Functor.ofSequence fun m => structureMap
    (U.continuous_rep m) (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj
      (globalConstSpace (TopCat.of PUnit.{u + 1}))) 0).hom.hom.hom PUnit.unit))

/-- Points of `R_K(A)` are the `K`-fixed points of `A`: a map `* → R_K(A)` is a `K`-map
`*(U_K) → A`, and the image of the point of `*(U_K)` is `K`-fixed. A right adjoint computing the
wrong mapping space (non-equivariant maps, or no completion) has points off `A^K`. -/
theorem nonempty_hom_cofreeFunctor_iff [U.underlying.IsLeftAdjoint] (A : GSpaceCat.{u} K) :
    Nonempty (globalConstSpace (TopCat.of PUnit.{u + 1}) ⟶ (cofreeFunctor U).obj A) ↔
      Nonempty ((GSpaceCat.fixedPoints Set.univ).obj A) := by
  let adj := Adjunction.ofIsLeftAdjoint U.underlying
  let D := (Functor.ofSequence fun m => structureMap (U.continuous_rep m)
      (U.continuous_rep (m + 1)) (U.step m) (U.step_comm m)).flip.obj
      (globalConstSpace (TopCat.of PUnit.{u + 1}))
  let c : (U.underlying.obj (globalConstSpace (TopCat.of PUnit.{u + 1}))).obj.V :=
    (colimit.ι D 0).hom.hom.hom PUnit.unit
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨a⟩ => ?_⟩
  · let g := (adj.homEquiv _ _).symm f
    refine ⟨⟨g.hom.hom.hom c, fun k _ => ?_⟩⟩
    have hg := ConcreteCategory.congr_hom (g.hom.comm k) c
    have hc := ConcreteCategory.congr_hom ((colimit.ι D 0).hom.comm k) PUnit.unit
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at hg hc
    have hc' : ((U.underlying.obj (globalConstSpace (TopCat.of PUnit.{u + 1}))).obj.ρ k).hom c =
        c := hc.symm
    exact hg.symm.trans (congrArg g.hom.hom.hom hc')
  · exact ⟨adj.homEquiv _ _ (ObjectProperty.homMk
      { hom := TopCat.ofHom (ContinuousMap.const _ a.1)
        comm := fun k => TopCat.ext fun _ => (a.2 k (Set.mem_univ k)).symm })⟩

end Cofree

section CofreeC2

variable [HasColimitsOfShape ℕ (GSpaceCat.{0} C2)] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse C2 𝕌} (U : CompleteUniverse 𝒰)
  [U.underlying.IsLeftAdjoint]

/-- `R_{C₂}(*)` has a point, for every complete `C₂`-universe (e.g. `ℝ[C₂]^∞`, the witness
`completeUniverseC2`, which imports this file): `*^{C₂} = *`. -/
theorem nonempty_hom_cofreeFunctor_ptC2 :
    Nonempty (globalConstSpace (TopCat.of PUnit.{1}) ⟶ (cofreeFunctor U).obj ptC2) :=
  (nonempty_hom_cofreeFunctor_iff U ptC2).2 ⟨⟨PUnit.unit, fun _ _ => rfl⟩⟩

/-- `R_{C₂}(C₂)` has no point, for every complete `C₂`-universe: `C₂^{C₂} = ∅`, although `C₂` and
the non-equivariant mapping spaces into it are non-empty. -/
theorem isEmpty_hom_cofreeFunctor_regC2 :
    IsEmpty (globalConstSpace (TopCat.of PUnit.{1}) ⟶ (cofreeFunctor U).obj regC2) :=
  not_nonempty_iff.1 fun h => by
    obtain ⟨x⟩ := (nonempty_hom_cofreeFunctor_iff U regC2).1 h
    have hx : C2.gen * (show C2 from x.1) = show C2 from x.1 := x.2 C2.gen (Set.mem_univ _)
    exact absurd (mul_right_cancel (hx.trans (one_mul _).symm)) (by decide)

end CofreeC2

section CofreeKSpace

/-- Test fibrations: the homeomorphisms. -/
@[instance_reducible]
def globalIsoFib : CategoryWithFibrations TopCat.{u} := ⟨MorphismProperty.isomorphisms _⟩

/-- Test fibrations: all maps. -/
@[instance_reducible]
def allFib : CategoryWithFibrations TopCat.{u} := ⟨⊤⟩

/-- When `q^1 : A' → B` is a homeomorphism every `K`-map `E → B` lifts through `q`: `q` is then
injective, so `(q^1)⁻¹ ∘ f` is equivariant. -/
theorem exists_lift_of_isIso {K : Type} [Group K] [TopologicalSpace K] {E A' B : GSpaceCat.{u} K}
    (q : A' ⟶ B) (hq : IsIso ((GSpaceCat.fixedPoints ((⊥ : Subgroup K) : Set K)).map q))
    (f : E ⟶ B) : ∃ l : E ⟶ A', l ≫ q = f := by
  let φ := (GSpaceCat.fixedPoints ((⊥ : Subgroup K) : Set K)).map q
  have h1 : ∀ x, (inv φ).hom (φ.hom x) = x := fun x => ConcreteCategory.congr_hom
    (IsIso.hom_inv_id φ) x
  have h2 : ∀ y, φ.hom ((inv φ).hom y) = y := fun y => ConcreteCategory.congr_hom
    (IsIso.inv_hom_id φ) y
  have fix : ∀ (X : GSpaceCat.{u} K) (x : X.obj.V), ∀ g ∈ ((⊥ : Subgroup K) : Set K),
      (X.obj.ρ g).hom x = x := fun X x g hg => by
    rw [(Subgroup.mem_bot).1 hg, map_one]
    rfl
  have hinj : ∀ a b : A'.obj.V, q.hom.hom.hom a = q.hom.hom.hom b → a = b := fun a b hab =>
    congrArg Subtype.val ((h1 ⟨a, fix A' a⟩).symm.trans
      ((congrArg (inv φ).hom (Subtype.ext hab : φ.hom ⟨a, fix A' a⟩ = φ.hom ⟨b, fix A' b⟩)).trans
        (h1 ⟨b, fix A' b⟩)))
  let l : E.obj.V → A'.obj.V := fun x => ((inv φ).hom ⟨f.hom.hom.hom x, fix B _⟩).1
  have hl : ∀ x, q.hom.hom.hom (l x) = f.hom.hom.hom x := fun x =>
    congrArg Subtype.val (h2 ⟨f.hom.hom.hom x, fix B _⟩)
  refine ⟨ObjectProperty.homMk
    { hom := TopCat.ofHom ⟨l, continuous_subtype_val.comp ((inv φ).hom.continuous.comp
        ((f.hom.hom.hom.continuous).subtype_mk _))⟩
      comm := fun g => TopCat.ext fun x => hinj _ _ ?_ }, ?_⟩
  · have hq := ConcreteCategory.congr_hom (q.hom.comm g) (l x)
    have hf := ConcreteCategory.congr_hom (f.hom.comm g) x
    simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at hq hf ⊢
    change q.hom.hom.hom (l _) = q.hom.hom.hom ((A'.obj.ρ g).hom (l x))
    rw [hl, hf, hq, hl]
  · exact ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext hl))

/-- A `C₂`-space with `C₂` acting freely: its `H`-fixed points are empty once `H ∋ gen`. -/
theorem gen_mem {H : Subgroup C2} (hH : H ≠ ⊥) : C2.gen ∈ H := by
  by_contra hg
  exact hH ((Subgroup.eq_bot_iff_forall H).2 fun g hg' =>
    (C2.eq_one_or_gen g).resolve_right fun e => hg (e ▸ hg'))

/-- `C₂` with the indiscrete topology. -/
def IC2 : Type := C2

instance : Group IC2 := inferInstanceAs (Group C2)
instance : TopologicalSpace IC2 := ⊤

/-- `C₂` acting on the indiscrete `C₂` by left translation: free and contractible, but not a
`C₂`-CW complex. -/
def indiscC2 : GSpaceCat.{0} C2 :=
  ⟨{ V := TopCat.of IC2
     ρ := { toFun := fun g => TopCat.ofHom ⟨fun x : IC2 => (show IC2 from g) * x, continuous_top⟩
            map_one' := TopCat.ext fun x => one_mul (x : IC2)
            map_mul' := fun g h => TopCat.ext fun x =>
              mul_assoc (show IC2 from g) (show IC2 from h) x } },
    continuous_top⟩

instance : ContractibleSpace indiscC2.obj.V := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨(1 : IC2), ⟨?_⟩⟩
  exact
    { toFun := fun p => if (p.1 : ℝ) = 1 then (1 : IC2) else p.2
      continuous_toFun := continuous_top
      map_zero_left := fun x => if_neg zero_ne_one
      map_one_left := fun x => if_pos rfl }

/-- The indiscrete `C₂` is free. -/
theorem indiscC2_free (H : Subgroup C2) (_ : IsClosed (H : Set C2)) (hH : H ≠ ⊥) :
    IsEmpty ((GSpaceCat.fixedPoints (H : Set C2)).obj indiscC2) := by
  refine ⟨fun x => ?_⟩
  have hx : (show IC2 from C2.gen) * (show IC2 from x.1) = x.1 := x.2 _ (gen_mem hH)
  have hne : (C2.gen : C2) ≠ 1 := by decide
  exact hne (show (show IC2 from C2.gen) = 1 from mul_right_cancel (hx.trans (one_mul _).symm))

/-- A continuous map from the indiscrete `C₂` to a Hausdorff space is constant. -/
theorem const_of_indisc {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : C(IC2, Y))
    (a b : IC2) : f a = f b := by
  by_contra hne
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation hne
  have hU' : f ⁻¹' U = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff _).1 (hU.preimage f.continuous) with h | h
    · exact absurd (h ▸ ha : a ∈ (∅ : Set IC2)) id
    · exact h
  have hbU : f b ∈ U := by
    have : b ∈ f ⁻¹' U := hU' ▸ Set.mem_univ b
    exact this
  exact Set.disjoint_left.1 hUV hbU hb

instance : T2Space negC2.obj.V := inferInstanceAs (T2Space {x : ℕ → ℝ // x ≠ 0})

/-- The product `X × Y` of `K`-spaces, `K` acting diagonally. -/
def prodGSpace {K : Type} [Group K] [TopologicalSpace K] (X Y : GSpaceCat.{0} K) :
    GSpaceCat.{0} K :=
  ⟨{ V := TopCat.of (X.obj.V × Y.obj.V)
     ρ := { toFun := fun g => TopCat.ofHom ((X.obj.ρ g).hom.prodMap (Y.obj.ρ g).hom)
            map_one' := TopCat.ext fun p => by
              rw [map_one, map_one]
              rfl
            map_mul' := fun g h => TopCat.ext fun p => by
              rw [map_mul, map_mul]
              rfl } },
    (X.2.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (Y.2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- The projection `X × Y → X`. -/
def prodFst {K : Type} [Group K] [TopologicalSpace K] (X Y : GSpaceCat.{0} K) :
    prodGSpace X Y ⟶ X :=
  ObjectProperty.homMk { hom := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩, comm := fun _ => rfl }

section Homeomorphisms

attribute [local instance] nonemptyWE globalIsoFib

/-- `E = (ℕ → ℝ) ∖ {0}` meets the cofibrancy binder of `IsCofree` for the test classes
(non-emptiness, homeomorphisms): each admissible `q` has `q^1` a homeomorphism. -/
theorem negC2_cofibrant : ∀ ⦃A' B : GSpaceCat.{0} C2⦄ (q : A' ⟶ B),
    (∀ H : Subgroup C2, IsClosed (H : Set C2) →
      weakEquivalences TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q) ∧
        fibrations TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q)) →
    ∀ f : negC2 ⟶ B, ∃ l : negC2 ⟶ A', l ≫ q = f := fun _ _ q hq f =>
  exists_lift_of_isIso q (hq ⊥ (isClosed_discrete _)).2 f

/-- The universal free `C₂`-space `E` is not cofree: `E^{C₂} = ∅` while `map_{C₂}(E, E) ∋ id`. -/
theorem not_isCofree_negC2 : ¬ GSpaceCat.IsCofree negC2 negC2_free negC2_cofibrant negC2 := by
  intro h
  have h' : Nonempty _ ↔ Nonempty _ := h ⊤ (isClosed_discrete _)
  obtain ⟨x⟩ := h'.2 ⟨⟨ContinuousMap.id _, fun _ _ => rfl⟩⟩
  exact (negC2_free ⊤ (isClosed_discrete _) (by
    intro htop
    exact absurd ((Subgroup.eq_bot_iff_forall _).1 htop C2.gen (Subgroup.mem_top _))
      (by decide))).false x

/-- The point is a cofree `C₂`-space. -/
theorem isCofree_ptC2 : GSpaceCat.IsCofree negC2 negC2_free negC2_cofibrant ptC2 := fun _ _ =>
  ⟨fun _ => ⟨⟨ContinuousMap.const _ PUnit.unit, fun _ _ => rfl⟩⟩,
    fun _ => ⟨⟨PUnit.unit, fun _ _ => rfl⟩⟩⟩

/-- `C₂` (acting on itself) is a cofree `C₂`-space: `C₂^{C₂} = ∅ = map_{C₂}(E, C₂)` since `E` is
connected, and `C₂ ≠ ∅ ≠ map(E, C₂)`. -/
theorem isCofree_regC2 : GSpaceCat.IsCofree negC2 negC2_free negC2_cofibrant regC2 := by
  intro H _
  by_cases hg : C2.gen ∈ H
  · refine ⟨fun ⟨x⟩ => ?_, fun ⟨f⟩ => ?_⟩
    · have hx : C2.gen * (show C2 from x.1) = show C2 from x.1 := x.2 C2.gen hg
      exact absurd (mul_right_cancel (hx.trans (one_mul _).symm)) (by decide)
    · let e : negC2.obj.V := ⟨fun n => if n = 0 then 1 else 0, fun h => by
        simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h 0⟩
      have h1 := congrArg (fun φ : C(negC2.obj.V, regC2.obj.V) => φ e) (f.2 C2.gen hg)
      have h2 : f.1 ((negC2.obj.ρ C2.gen).hom e) = f.1 e :=
        @PreconnectedSpace.constant _ _ C2 _ (inferInstanceAs (DiscreteTopology C2))
          inferInstance f.1 f.1.continuous _ _
      have h3 : C2.gen * (show C2 from f.1 e) = show C2 from f.1 e := h1.symm.trans h2
      exact absurd (mul_right_cancel (h3.trans (one_mul _).symm)) (by decide)
  · have hH : ∀ h ∈ H, h = 1 := fun h hh =>
      (C2.eq_one_or_gen h).resolve_right fun e => hg (e ▸ hh)
    refine ⟨fun _ => ⟨⟨ContinuousMap.const _ (1 : C2), fun h hh => ?_⟩⟩,
      fun _ => ⟨⟨(1 : C2), fun h hh => ?_⟩⟩⟩
    · obtain rfl := hH h hh
      ext y
      exact (one_mul (1 : C2)).symm
    · obtain rfl := hH h hh
      exact one_mul (1 : C2)

end Homeomorphisms

section AllMaps

attribute [local instance] nonemptyWE allFib

/-- The indiscrete `C₂` is excluded by the cofibrancy binder of `IsCofree` (test classes:
non-emptiness, all maps): `id` does not lift through `q : E_ind × E → E_ind`, since the second
component of a lift would be a continuous equivariant `E_ind → E`, constant (`E` is Hausdorff) at a
`C₂`-fixed point of the free `E`. The universal free `E = (ℕ → ℝ) ∖ {0}` lifts through the same
`q` (`x ↦ (f x, x)`). Without the binder, `E_ind` makes every Hausdorff `C₂`-space cofree, `E`
itself included (`map_H(E_ind, E) = E^H`), though `E` is not cofree relative to `E`; with it, no
proof of cofreeness relative to `E_ind` can be formed. -/
theorem indiscC2_not_cofibrant :
    (¬ ∀ ⦃A' B : GSpaceCat.{0} C2⦄ (q : A' ⟶ B), (∀ H : Subgroup C2, IsClosed (H : Set C2) →
      weakEquivalences TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q) ∧
        fibrations TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q)) →
      ∀ f : indiscC2 ⟶ B, ∃ l : indiscC2 ⟶ A', l ≫ q = f) ∧
    (¬ ∃ hc, GSpaceCat.IsCofree indiscC2 indiscC2_free hc negC2) ∧
    ∀ f : negC2 ⟶ indiscC2, ∃ l : negC2 ⟶ prodGSpace indiscC2 negC2,
      l ≫ prodFst indiscC2 negC2 = f := by
  have hn : ¬ ∀ ⦃A' B : GSpaceCat.{0} C2⦄ (q : A' ⟶ B),
      (∀ H : Subgroup C2, IsClosed (H : Set C2) →
      weakEquivalences TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q) ∧
        fibrations TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map q)) →
      ∀ f : indiscC2 ⟶ B, ∃ l : indiscC2 ⟶ A', l ≫ q = f := fun h => ?_
  · exact ⟨hn, fun ⟨hc, _⟩ => hn hc, fun f => ⟨ObjectProperty.homMk
    { hom := TopCat.ofHom ⟨fun x => (f.hom.hom.hom x, x),
        f.hom.hom.hom.continuous.prodMk continuous_id⟩
      comm := fun g => TopCat.ext fun x =>
        Prod.ext (ConcreteCategory.congr_hom (f.hom.comm g) x) rfl }, rfl⟩⟩
  have hq : ∀ H : Subgroup C2, IsClosed (H : Set C2) →
      weakEquivalences TopCat
        ((GSpaceCat.fixedPoints (H : Set C2)).map (prodFst indiscC2 negC2)) ∧
      fibrations TopCat ((GSpaceCat.fixedPoints (H : Set C2)).map (prodFst indiscC2 negC2)) := by
    intro H hH
    refine ⟨?_, trivial⟩
    by_cases hg : C2.gen ∈ H
    · have hne : H ≠ ⊥ := fun h => absurd ((Subgroup.mem_bot).1 (h ▸ hg)) (by decide)
      exact ⟨fun ⟨p⟩ => ⟨(GSpaceCat.fixedPoints (H : Set C2)).map (prodFst indiscC2 negC2) p⟩,
        fun ⟨x⟩ => ((indiscC2_free H hH hne).false x).elim⟩
    · have hH1 : ∀ h ∈ H, h = 1 := fun h hh =>
        (C2.eq_one_or_gen h).resolve_right fun e => hg (e ▸ hh)
      let e : negC2.obj.V := ⟨fun n => if n = 0 then 1 else 0, fun h => by
        simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h 0⟩
      refine ⟨fun ⟨p⟩ => ⟨(GSpaceCat.fixedPoints (H : Set C2)).map (prodFst indiscC2 negC2) p⟩,
        fun _ => ⟨⟨((1 : IC2), e), fun h hh => ?_⟩⟩⟩
      obtain rfl := hH1 h hh
      rw [map_one]
      rfl
  obtain ⟨l, -⟩ := h (prodFst indiscC2 negC2) hq (𝟙 _)
  let z : C(IC2, negC2.obj.V) :=
    ⟨fun a => (l.hom.hom.hom a).2, continuous_snd.comp l.hom.hom.hom.continuous⟩
  have hc := congrArg Prod.snd (ConcreteCategory.congr_hom (l.hom.comm C2.gen) (1 : IC2))
  have hz : (negC2.obj.ρ C2.gen).hom (z 1) = z 1 :=
    (show z ((indiscC2.obj.ρ C2.gen).hom (1 : IC2)) = (negC2.obj.ρ C2.gen).hom (z 1) from
      hc).symm.trans (const_of_indisc z _ _)
  exact (negC2_free ⊤ (isClosed_discrete _) (fun htop => absurd
    ((Subgroup.eq_bot_iff_forall _).1 htop C2.gen (Subgroup.mem_top _)) (by decide))).false
      ⟨z 1, fun g _ => by
        rcases C2.eq_one_or_gen g with rfl | rfl
        · rw [map_one]
          rfl
        · exact hz⟩

end AllMaps

end CofreeKSpace

end OrthogonalSpace.Sanity
