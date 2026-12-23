import Canon.AlgebraicTopology.TQFT.TopologicalOrder.SymmetryAction
import Canon.CategoryTheory.Bicategory.StrictHigher
import Mathlib.CategoryTheory.Groupoid
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Simplicial

noncomputable section

namespace SymmetryActionSanity

section Aut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Agreement with Mathlib: `isBraided` is exactly Mathlib's `Functor.LaxBraided` on the given lax
monoidal structure. -/
theorem isBraided_iff_laxBraided [BraidedCategory C] (F : LaxMonoidalFunctor C C) :
    LaxMonoidalFunctor.isBraided C F ↔
      Nonempty {h : F.toFunctor.LaxBraided // h.toLaxMonoidal = F.laxMonoidal} := by
  refine ⟨fun hF => ⟨⟨{ toLaxMonoidal := F.laxMonoidal, braided := hF }, rfl⟩⟩, ?_⟩
  rintro ⟨⟨h, hlm⟩⟩
  cases h with
  | @mk lm hbr => subst hlm; exact hbr

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A 1-morphism of `Aut(A)` is a braided functor in Mathlib's sense (`Functor.LaxBraided`). -/
theorem unitaryBraidedAut_laxBraided {F : LaxMonoidalFunctor C C}
    (hF : LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C F) :
    Nonempty {h : F.toFunctor.LaxBraided // h.toLaxMonoidal = F.laxMonoidal} :=
  (isBraided_iff_laxBraided F).1 hF.1.1.2

/-- `Aut(A)` is locally a groupoid: every 2-morphism is invertible. -/
theorem unitaryBraidedAut_isIso {a b : UnitaryBraidedAutTwoGroupoid C} {f g : a ⟶ b}
    (η : f ⟶ g) : IsIso η :=
  IsIso.of_groupoid
    (C := Core (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory) η

open LaxMonoidalFunctor in
/-- `Aut(A)` is a 2-groupoid: every 2-morphism is invertible and every 1-morphism `F` has a weak
inverse `G`, again a unitary braided `ℂ`-linear tensor functor, with `F ∘ G ≅ 𝟭` and `G ∘ F ≅ 𝟭`
monoidally. -/
theorem unitaryBraidedAut_isTwoGroupoid :
    Bicategory.IsTwoGroupoid (UnitaryBraidedAutTwoGroupoid C) := by
  refine ⟨fun _ _ => inferInstanceAs
    (IsGroupoid (Core (isUnitaryBraidedAutoequivalence C).FullSubcategory)),
    fun {a b} f => ?_⟩
  obtain ⟨h, u, hu⟩ := f.of.property
  let Q := isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C
  let X : Q.FullSubcategory := ⟨f.of.obj, h⟩
  let Y := (fromSkeleton Q.FullSubcategory).obj (u⁻¹).val
  have hY : toSkeleton Y = (u⁻¹).val := toSkeleton_fromSkeleton_obj _
  have hYP : isUnitaryBraidedAutoequivalence C Y.obj := ⟨Y.property, hY ▸ (u⁻¹).isUnit⟩
  have e₁ : X ⊗ Y ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq]
    change toSkeleton X * _ = 1
    rw [← hu, Units.mul_inv])
  have e₂ : Y ⊗ X ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq]
    change _ * toSkeleton X = 1
    rw [← hu, Units.inv_mul])
  let g : b ⟶ a :=
    (⟨⟨Y.obj, hYP⟩⟩ : Core (isUnitaryBraidedAutoequivalence C).FullSubcategory)
  exact ⟨g, ⟨Core.isoMk (ObjectProperty.isoMk _ ((ObjectProperty.ι Q).mapIso e₁))⟩,
    ⟨Core.isoMk (ObjectProperty.isoMk _ ((ObjectProperty.ι Q).mapIso e₂))⟩⟩

/-- The 1-morphisms of `Aut(A)` are closed under composition `F ⊗ G = F ∘ G`. -/
theorem unitaryBraidedAut_tensor {F G : LaxMonoidalFunctor C C}
    (hF : LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C F)
    (hG : LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C G) :
    LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C (F ⊗ G) :=
  ObjectProperty.prop_tensor hF hG

/-- The identity functor is a 1-morphism of `Aut(A)`. -/
theorem unitaryBraidedAut_id :
    LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C (𝟙_ (LaxMonoidalFunctor C C)) :=
  ObjectProperty.prop_unit _

end Aut

section Nerve

variable {B : Type u} [Bicategory.{v, v} B]

/-- The face `d₀` of a 1-simplex of the Duskin nerve is its target vertex. -/
theorem duskinNerve_δ_zero (F : Bicategory.duskinNerve B _⦋1⦌) :
    (show StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 1)) B from
      (Bicategory.duskinNerve B).δ 0 F).obj ⟨0⟩ =
    (show StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 2)) B from F).obj ⟨1⟩ := rfl

/-- The face `d₁` of a 1-simplex of the Duskin nerve is its source vertex. -/
theorem duskinNerve_δ_one (F : Bicategory.duskinNerve B _⦋1⦌) :
    (show StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 1)) B from
      (Bicategory.duskinNerve B).δ 1 F).obj ⟨0⟩ =
    (show StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 2)) B from F).obj ⟨0⟩ := rfl

/-- The degenerate 1-simplex on the vertex `b` sends the edge `0 → 1` to `𝟙 b`. -/
theorem duskinNerve_σ_vertex (b : B) :
    (show StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 2)) B from
      (Bicategory.duskinNerve B).σ 0 (Bicategory.duskinNerve.vertex b)).map
      (⟨homOfLE (by decide)⟩ : (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩) = 𝟙 b := rfl

end Nerve

section Symmetry

/-- `g ↦ (the 1-simplex g)` is continuous `G → N₁ G`: the nerve carries the topology of `G`. -/
theorem nerveSimplex_one_continuous (G : Type u) [Group G] [TopologicalSpace G] :
    @Continuous G (IsTopologicalGroup.NerveSimplex G 1) _ _ (fun g : G =>
      ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g) := by
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  obtain ⟨⟨i, j⟩, h⟩ := p
  fin_cases i <;> fin_cases j
  all_goals first
    | exact continuous_const
    | exact continuous_id'
    | exact absurd h (by decide)

/-- The edge `F ↦ g₀₁ = F(0 → 1) ∈ G` is continuous on `N₁ G`: the topology of `N₁ G` is not coarser
than that of `G`. -/
theorem nerveSimplex_one_edge_continuous (G : Type u) [Group G] [TopologicalSpace G] :
    Continuous (fun F : IsTopologicalGroup.NerveSimplex G 1 =>
      ((show ComposableArrows (SingleObj G) 1 from F).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :
        G)) :=
  (continuous_apply (⟨(0, 1), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≤ p.2})).comp
    (continuous_induced_dom (f := fun F : IsTopologicalGroup.NerveSimplex G 1 =>
      IsTopologicalGroup.NerveSimplex.arrows G F))

/-- The composites of a simplex of `N G` are multiplicative: `g_{ik} = g_{jk} g_{ij}`. -/
theorem nerveSimplex_arrows_comp (G : Type u) [Group G] {n : ℕ}
    (x : IsTopologicalGroup.NerveSimplex G n) (i j k : Fin (n + 1)) (hij : i ≤ j)
    (hjk : j ≤ k) :
    IsTopologicalGroup.NerveSimplex.arrows G x ⟨(i, k), hij.trans hjk⟩ =
      IsTopologicalGroup.NerveSimplex.arrows G x ⟨(j, k), hjk⟩ *
        IsTopologicalGroup.NerveSimplex.arrows G x ⟨(i, j), hij⟩ :=
  Functor.map_comp (x : ComposableArrows (SingleObj G) n) (homOfLE hij) (homOfLE hjk)

/-- Homotopic maps `BG → B Aut(A)` define the same symmetry action. -/
theorem symmetryActionClass_sound (G : Type u) [Group G] [TopologicalSpace G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
    [Linear ℂ C] [DaggerCategory C]
    {f g : C(IsTopologicalGroup.classifyingSpace G,
      Bicategory.classifyingSpace (UnitaryBraidedAutTwoGroupoid C))} (h : f.Homotopic g) :
    (_root_.Quotient.mk _ f : SymmetryActionClass G C) = _root_.Quotient.mk _ g :=
  _root_.Quotient.sound h

end Symmetry

section Eigenvalue

/-- `{1}` has the no-cycle property (`ξ = 1` is not a primitive `n`-th root for `n ≥ 2`). -/
theorem noCycleProperty_singleton_one : Representation.NoCycleProperty {1} := by
  intro n hn ξ hξ u _ h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [pow_zero, mul_one, Set.mem_singleton_iff, pow_one] at h0 h1
  rw [h0, one_mul] at h1
  rw [h1] at hξ
  exact absurd (Nat.le_of_dvd one_pos (hξ.dvd_of_pow_eq_one 1 (one_pow 1))) (by omega)

/-- `{1, -1} = 1 · {1, ξ}` with `ξ = -1` fails the no-cycle property. -/
theorem not_noCycleProperty_one_neg_one : ¬ Representation.NoCycleProperty {1, -1} := by
  intro h
  refine h 2 le_rfl (-1) (IsPrimitiveRoot.neg_one 0 (by norm_num)) 1 one_ne_zero ?_
  intro k hk
  interval_cases k <;> simp

/-- A representation of the trivial group never has the 2-eigenvalue property. -/
theorem not_hasNEigenvalueProperty_two_of_subsingleton {G V : Type*} [Group G] [Subsingleton G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ¬ Representation.HasNEigenvalueProperty 2 ρ := by
  rintro ⟨-, -, g, -, hcard, -⟩
  rw [Subsingleton.elim g 1, map_one] at hcard
  rcases subsingleton_or_nontrivial (Module.End ℂ V) with hV | hV
  · rw [spectrum.of_subsingleton, Set.ncard_empty] at hcard
    omega
  · rw [spectrum.one_eq, Set.ncard_singleton] at hcard
    omega

/-- The `N`-eigenvalue property forces `N ≥ 1` (Rowell–Wang: `N` a positive integer): `V` is
nonzero by irreducibility and finite-dimensional, so `ρ(g)` has a nonempty finite spectrum. -/
theorem one_le_of_hasNEigenvalueProperty {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {N : ℕ}
    {ρ : Representation ℂ G V} (h : Representation.HasNEigenvalueProperty N ρ) : 1 ≤ N := by
  obtain ⟨-, hirr, g, -, hcard, -⟩ := h
  have : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    refine bot_ne_top (α := Subrepresentation ρ) (SetLike.ext fun x => ?_)
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊤ : Subrepresentation ρ).toSubmodule.zero_mem,
      fun _ => (⊥ : Subrepresentation ρ).toSubmodule.zero_mem⟩
  rw [← hcard, Nat.one_le_iff_ne_zero, ne_eq,
    Set.ncard_eq_zero (Module.End.finite_spectrum (ρ g))]
  exact (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (ρ g)).ne_empty

end Eigenvalue

section Anomaly

variable {Y : Type u} [TopologicalSpace Y] (y : Y)

/-- Antipodal points of `Sⁿ` have the same image in `ℝPⁿ`. -/
theorem realProjectiveSpace_proj_neg (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hp : -(p : EuclideanSpace ℝ (Fin (n + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanRealProjectiveSpace.proj n ⟨-p, hp⟩ = EuclideanRealProjectiveSpace.proj n p :=
  Quot.sound (neg_neg _).symm

variable {y} in
/-- The anomaly depends only on the homotopy class (rel the basepoint) of the action map. -/
theorem so3Anomaly_congr {φ φ' : C(EuclideanRealProjectiveSpace 3, Y)}
    (hφ : φ (EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)) = y)
    (hφ' : φ' (EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)) = y)
    (h : φ.HomotopicRel φ' {EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)}) :
    ContinuousMap.so3Anomaly φ hφ = ContinuousMap.so3Anomaly φ' hφ' := by
  obtain ⟨H⟩ := h
  exact _root_.Quotient.sound
    ⟨{ toHomotopy := H.toHomotopy.compContinuousMap (EuclideanRealProjectiveSpace.proj 3)
       prop' := fun t x hx => by
         obtain rfl := Set.mem_singleton_iff.1 hx
         exact H.eq_fst t (Set.mem_singleton _) }⟩

variable {y} in
/-- Two actions have the same anomaly iff their lifts `S³ → SO(3) → Y` are homotopic rel the
basepoint: the anomaly is the class of `φ ∘ (S³ → SO(3))`. -/
theorem so3Anomaly_eq_iff {φ φ' : C(EuclideanRealProjectiveSpace 3, Y)}
    (hφ : φ (EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)) = y)
    (hφ' : φ' (EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)) = y) :
    ContinuousMap.so3Anomaly φ hφ = ContinuousMap.so3Anomaly φ' hφ' ↔
      (φ.comp (EuclideanRealProjectiveSpace.proj 3)).HomotopicRel
        (φ'.comp (EuclideanRealProjectiveSpace.proj 3)) {sphereBasepoint 3} :=
  ⟨_root_.Quotient.exact, fun h => _root_.Quotient.sound h⟩

/-- The trivial action has trivial anomaly. -/
theorem so3Anomaly_const :
    ContinuousMap.so3Anomaly (ContinuousMap.const (EuclideanRealProjectiveSpace 3) y) rfl =
      _root_.Quotient.mk _ ⟨ContinuousMap.const _ y, rfl⟩ := rfl

end Anomaly

/-- `1` and any algebraic integer are coprime (`p = 1`, `q = 0`). -/
theorem isCoprime_one_algebraicInteger (b : integralClosure ℤ ℂ) :
    IsCoprime (1 : integralClosure ℤ ℂ) b :=
  isCoprime_one_left

/-- Degenerate case: `0` and `0` are not coprime algebraic integers (`p · 0 + q · 0 = 0 ≠ 1`). -/
theorem not_isCoprime_zero_zero_algebraicInteger :
    ¬ IsCoprime (0 : integralClosure ℤ ℂ) 0 :=
  not_isCoprime_zero_zero

end SymmetryActionSanity
