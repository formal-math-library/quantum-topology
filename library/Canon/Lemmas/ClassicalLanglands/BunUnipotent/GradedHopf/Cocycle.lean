import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineTorsor
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration

/-!
# Descent cocycles of a unipotent group are coboundaries

For a group with positively graded functions in characteristic zero and a faithfully flat algebra
`B` over `A`, the one-cocycles of the Amitsur complex of the group are coboundaries: along the
filtration by the levels of the coordinates this is the same statement for the additive group.

## Main results

* `PositiveGradedBialgebra.Generators.exists_eq_inv_mul_of_cocycle`: for points in algebras.
* `PositiveGradedBialgebra.Generators.exists_specPoint_eq_inv_mul_of_cocycle`: for scheme points.
-/

noncomputable section

open HopfAlgebra Algebra.TensorProduct CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonObj

universe u w u'

namespace PositiveGradedBialgebra.Generators

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {I : Type u'} (G : Generators (k := k) 𝒜 I)
  {R : Type u} [CommRing R] [Algebra k R]

/-- In level `n` the coordinates of level at most `n` of the inverse are the negatives. -/
theorem coord_inv_of_mem_level (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g : Points k H R}
    (hg : g ∈ G.level hA n) {i : I} (hi : deg (G.degree i) ≤ n) :
    G.coord g⁻¹ i = -G.coord g i := by
  have := G.coord_mul_left hA hg g⁻¹ hi
  rw [mul_inv_cancel, G.coord_one hA] at this
  linear_combination -this

variable [CharZero k] [Finite I]

include G in
/-- Over a faithfully flat algebra, every descent one-cocycle with values in a group with
positively graded functions is a coboundary. -/
theorem exists_eq_inv_mul_of_cocycle (hA : IsPositiveGrading deg 𝒜) {A B : Type u} [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Module.FaithfullyFlat A B] {g : Points k H (B ⊗[A] B)}
    (hg : pointsMap k H ((coface₁₃ A B).restrictScalars k) g =
      pointsMap k H ((coface₁₂ A B).restrictScalars k) g *
        pointsMap k H ((coface₂₃ A B).restrictScalars k) g) :
    ∃ h : Points k H B,
      g = (pointsMap k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) h)⁻¹ *
        pointsMap k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) h := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, deg (G.degree i) ≤ (N : ℤ) := by
    cases nonempty_fintype I
    exact ⟨(Finset.univ.sup fun i => (deg (G.degree i)).toNat), fun i =>
      (Int.self_le_toNat _).trans
        (Int.ofNat_le.mpr (Finset.le_sup (f := fun i => (deg (G.degree i)).toNat)
          (Finset.mem_univ i)))⟩
  let p₁ := pointsMap k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let p₂ := pointsMap k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  refine Subgroup.exists_eq_inv_mul_of_filtration p₁ p₂
    (pointsMap k H ((coface₁₂ A B).restrictScalars k))
    (pointsMap k H ((coface₁₃ A B).restrictScalars k))
    (pointsMap k H ((coface₂₃ A B).restrictScalars k)) (fun h => ?_) (fun h => ?_) (fun h => ?_)
    (fun m => G.level hA ((m : ℤ) + 1)) N (G.level_eq_top hA (by simp))
    (G.level_eq_bot hA fun i => by have := hN i; omega) (fun m _ g hgm hcoc => ?_) hg
  all_goals try (refine G.ext_coord hA fun i => ?_; simp [p₁, p₂, G.coord_pointsMap])
  obtain ⟨y, hy⟩ := exists_sub_eq_of_amitsur_cocycle_pi
    (x := fun i : {i : I // deg (G.degree i) = (m : ℤ) + 1} => G.coord g i) fun i => by
      have := congrArg (fun z => G.coord z (i : I)) hcoc
      rwa [G.coord_mul_left hA ((G.mem_level_iff hA).mpr fun j hj => by
        rw [G.coord_pointsMap, (G.mem_level_iff hA).mp hgm j hj, map_zero]) _ i.2.le,
        G.coord_pointsMap, G.coord_pointsMap, G.coord_pointsMap] at this
  classical
  let h : Points k H B := (G.pointsEquiv hA).symm fun i =>
    if hi : deg (G.degree i) = (m : ℤ) + 1 then y ⟨i, hi⟩ else 0
  refine ⟨h, (G.mem_level_iff hA).mpr fun i hi => ?_⟩
  have hh : h ∈ G.level hA ((m : ℤ) + 1) :=
    (G.mem_level_iff hA).mpr fun j hj => by simp [h, hj.ne]
  have hp₁ : p₁ h ∈ G.level hA ((m : ℤ) + 1) := (G.mem_level_iff hA).mpr fun j hj => by
    rw [G.coord_pointsMap, (G.mem_level_iff hA).mp hh j hj, map_zero]
  have hp₂ : p₂ h ∈ G.level hA ((m : ℤ) + 1) := (G.mem_level_iff hA).mpr fun j hj => by
    rw [G.coord_pointsMap, (G.mem_level_iff hA).mp hh j hj, map_zero]
  have hi' : deg (G.degree i) ≤ (m : ℤ) + 1 := by push_cast at hi; omega
  rw [G.coord_mul_left hA (mul_mem hp₁ hgm) _ hi', G.coord_mul_left hA hp₁ _ hi',
    G.coord_inv_of_mem_level hA hp₂ hi', G.coord_pointsMap, G.coord_pointsMap]
  by_cases h' : deg (G.degree i) = (m : ℤ) + 1
  · have := hy ⟨i, h'⟩
    simp only [h, coord_pointsEquiv_symm, dif_pos h']
    simp only [AlgHom.restrictScalars_apply, includeLeft_apply, includeRight_apply]
    linear_combination -this
  · simp [h, h', (G.mem_level_iff hA).mp hgm i (lt_of_le_of_ne hi' h')]

/-- The points of the spectrum of a Hopf algebra, as a group. -/
def specPointsEquiv (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R ≃* (overSpec (k := CommRingCat.of k) R ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  ({ toFun := fun g => (g : WithConv (H →ₐ[k] R))
     invFun := fun f => Points.ofAlgHom k H f.ofConv
     left_inv := fun _ => Units.ext rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl } : Points k H R ≃* WithConv (H →ₐ[k] R)).trans Spec.mapMulEquiv

omit [CharZero k] [Finite I] in
/-- The points of the spectrum are natural in the algebra. -/
theorem specPointsEquiv_comp {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k H R) :
    overSpecMap (k := CommRingCat.of k) φ ≫ specPointsEquiv R g =
      specPointsEquiv S (pointsMap k H φ g) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (pointHom g).toRingHom) =
    Spec.map (CommRingCat.ofHom (pointHom (pointsMap k H φ g)).toRingHom)
  rw [← Spec.map_comp]
  rfl

include G in
/-- The cocycle condition on scheme points of the spectrum of a Hopf algebra with a positive
grading gives a coboundary. -/
theorem exists_specPoint_eq_inv_mul_of_cocycle (hA : IsPositiveGrading deg 𝒜) {A B : Type u}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Module.FaithfullyFlat A B]
    (g : overSpec (k := CommRingCat.of k) (B ⊗[A] B) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (hg : overSpecMap ((coface₁₃ A B).restrictScalars k) ≫ g =
      (overSpecMap ((coface₁₂ A B).restrictScalars k) ≫ g) *
        (overSpecMap ((coface₂₃ A B).restrictScalars k) ≫ g)) :
    ∃ h : overSpec (k := CommRingCat.of k) B ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
      g = (overSpecMap ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ h)⁻¹ *
        (overSpecMap ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) ≫ h) := by
  obtain ⟨g, rfl⟩ := (specPointsEquiv (H := H) _).surjective g
  simp only [specPointsEquiv_comp, ← map_mul] at hg
  obtain ⟨h, rfl⟩ := G.exists_eq_inv_mul_of_cocycle hA ((specPointsEquiv _).injective hg)
  exact ⟨specPointsEquiv B h, by simp only [specPointsEquiv_comp, map_mul, map_inv]⟩

end PositiveGradedBialgebra.Generators
