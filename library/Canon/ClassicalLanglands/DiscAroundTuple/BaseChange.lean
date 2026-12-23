import Canon.ClassicalLanglands.DiscAroundTuple
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The punctured disc around a tuple of moving points

The punctured disc is the complement in the affine disc of the union of the graphs. The affine
discs are functorial in affine changes of the test scheme.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Scheme (IdealSheafData)

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]

/-- The punctured disc: the affine disc without the union of the graphs.

See more: zhu-intro-affine-grassmannians p.39
Convention: the formula is used for any test scheme, not only an affine one. -/
def puncturedDisc (x : ι → (S ⟶ X)) : (affineDisc x).Opens :=
  ⟨(PrimeSpectrum.zeroLocus
      (SetLike.coe (RingHom.ker (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)).hom) :
        Set (discRing x)))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

variable {S' : Over B} (a : S' ⟶ S)

/-- The change of test scheme `X ×_B S' → X ×_B S`. -/
abbrev testMap : pullback X.hom S'.hom ⟶ pullback X.hom S.hom :=
  pullback.map X.hom S'.hom X.hom S.hom (𝟙 X.left) a.left (𝟙 B) (by simp) (by simp)

instance [IsAffineHom a.left] : IsAffineHom (testMap (X := X) a) := by
  have h : IsPullback (testMap (X := X) a) (pullback.snd X.hom S'.hom) (pullback.snd X.hom S.hom)
      a.left := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom S.hom)
    rw [testMap, pullback.map, pullback.lift_fst, Category.comp_id, Over.w a]
    exact IsPullback.of_hasPullback X.hom S'.hom
  exact MorphismProperty.of_isPullback h.flip ‹_›

/-- Pushforward along an affine map is lax multiplicative on ideal sheaves. -/
theorem mul_map_le {Y Z : Scheme.{u}} (I J : Y.IdealSheafData) (f : Y ⟶ Z) [IsAffineHom f] :
    I.map f * J.map f ≤ (I * J).map f := fun U ↦ by
  simp only [IdealSheafData.ideal_mul, Pi.mul_apply, IdealSheafData.ideal_map_of_isAffineHom]
  exact Ideal.le_comap_mul _

/-- The ideal of the graphs of the pulled-back tuple receives that of the tuple. -/
theorem graphsIdeal_pow_le_map [IsAffineHom a.left] (x : ι → (S ⟶ X)) (n : ℕ) :
    graphsIdeal x ^ n ≤ (graphsIdeal (fun i ↦ a ≫ x i) ^ n).map (testMap a) := by
  classical
  have hprod : ∀ s : Finset ι,
      (∏ i ∈ s, (pullback.lift (x i).left (𝟙 S.left) (by simp)).ker :
        (pullback X.hom S.hom).IdealSheafData) ≤
      (∏ i ∈ s, (pullback.lift (a ≫ x i).left (𝟙 S'.left) (by simp)).ker :
        (pullback X.hom S'.hom).IdealSheafData).map (testMap a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      refine le_trans ?_ (mul_map_le _ _ _)
      refine mul_le_mul' ?_ ih
      rw [IdealSheafData.map_ker]
      refine le_of_le_of_eq (Scheme.Hom.le_ker_comp a.left _) (congrArg Scheme.Hom.ker ?_)
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst,
          Category.comp_id, Over.comp_left]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id, Category.id_comp, Over.comp_left]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (mul_le_mul' ih (hprod _)) (mul_map_le _ _ _)

/-- The maps of neighbourhoods along a change of test scheme commute with the inclusions. -/
theorem subschemeMap_naturality [IsAffineHom a.left] (x : ι → (S ⟶ X)) {n m : ℕ} (h : n ⟶ m) :
    (graphsNeighbourhood (fun i ↦ a ≫ x i)).map h ≫
        IdealSheafData.subschemeMap _ _ (testMap a) (graphsIdeal_pow_le_map a x (m + 1)) =
      IdealSheafData.subschemeMap _ _ (testMap a) (graphsIdeal_pow_le_map a x (n + 1)) ≫
        (graphsNeighbourhood x).map h := by
  apply (cancel_mono (graphsIdeal x ^ (m + 1)).subschemeι).mp
  change (IdealSheafData.inclusion _ ≫ IdealSheafData.subschemeMap _ _ _ _) ≫ _ =
    (IdealSheafData.subschemeMap _ _ _ _ ≫ IdealSheafData.inclusion _) ≫ _
  simp

/-- The map of infinitesimal neighbourhoods along a change of test scheme. -/
def graphsNeighbourhoodMap [IsAffineHom a.left] (x : ι → (S ⟶ X)) :
    graphsNeighbourhood (fun i ↦ a ≫ x i) ⟶ graphsNeighbourhood x where
  app n := IdealSheafData.subschemeMap _ _ (testMap a) (graphsIdeal_pow_le_map a x (n + 1))
  naturality _ _ h := subschemeMap_naturality a x h

/-- Change of test scheme on the functions of the formal completion. -/
def discRingMap [IsAffineHom a.left] (x : ι → (S ⟶ X)) :
    discRing x ⟶ discRing (fun i ↦ a ≫ x i) :=
  limMap (Functor.whiskerRight (NatTrans.op (graphsNeighbourhoodMap a x)) Scheme.Γ)

/-- Change of test scheme on affine discs.

See more: zhu-intro-affine-grassmannians p.39 -/
def affineDiscMap [IsAffineHom a.left] (x : ι → (S ⟶ X)) :
    affineDisc (fun i ↦ a ≫ x i) ⟶ affineDisc x :=
  Spec.map (discRingMap a x)

end ClassicalLanglands
