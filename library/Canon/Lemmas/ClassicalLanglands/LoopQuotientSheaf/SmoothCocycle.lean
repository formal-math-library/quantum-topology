import Canon.Lemmas.AffineGroup.Torsor.Effective
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.ArcCocycle
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Smooth.Flat

/-!
# Descent one-cocycles of a smooth group

Let `G = Spec H` be a smooth affine group over `k` and `B` a faithfully flat algebra over a
`k`-algebra `A`. A one-cocycle `g ∈ G(B ⊗[A] B)` twists the trivial torsor over `B`, which descends
to an affine scheme `Spec C` over `A` that is smooth and surjective. Over `C` the torsor has a
point, so that `g` is a coboundary there. With the descent of arcs that are the unit at the origin,
every one-cocycle of arcs becomes a coboundary over a smooth covering algebra.

## Main results

* `HopfAlgebra.exists_cover_pointsMap_eq`: a one-cocycle of points is a coboundary over a smooth
  covering algebra.
* `AlgebraicGeometry.ArcGroup.exists_cover_map_eq`: so is a one-cocycle of arcs.
-/

noncomputable section

universe u

open Coalgebra TensorProduct

namespace HopfAlgebra

/-- A flat Hopf algebra is faithfully flat, as its group has a unit. -/
theorem faithfullyFlat_of_flat (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Module.Flat k H] : Module.FaithfullyFlat k H := by
  refine .of_comap_surjective fun p =>
    ⟨PrimeSpectrum.comap (Bialgebra.counitAlgHom k H).toRingHom p, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact (congrArg (PrimeSpectrum.comap · p)
    (RingHom.ext (Bialgebra.counitAlgHom k H).commutes)).trans (congrFun PrimeSpectrum.comap_id p)

section SquareMap

variable {A B : Type*} (C : Type*) {B' : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing C] [Algebra A C] [CommRing B'] [Algebra A B'] [Algebra C B'] [IsScalarTower A C B']

/-- The map `b₁ ⊗ b₂ ↦ f b₁ ⊗ f b₂`, which takes cocycles for `B` over `A` to cocycles for `B'`
over `C`. -/
def squareMap (f : B →ₐ[A] B') : B ⊗[A] B →ₐ[A] B' ⊗[C] B' :=
  (Algebra.TensorProduct.mapOfCompatibleSMul C A A B' B').comp (Algebra.TensorProduct.map f f)

@[simp]
theorem squareMap_tmul (f : B →ₐ[A] B') (b b' : B) : squareMap C f (b ⊗ₜ b') = f b ⊗ₜ f b' :=
  rfl

end SquareMap

section Twist

variable {k H A B : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

open Algebra.TensorProduct

variable (g : Points k H (B ⊗[A] B))

/-- The universal point of the trivial torsor over `B`, multiplied by a point over `B ⊗[A] B`. -/
def twistPoint : Points k H (B ⊗[A] (B ⊗[k] H)) :=
  pointsMap k H ((map (AlgHom.id A B) (includeLeft : B →ₐ[A] B ⊗[k] H)).restrictScalars k) g *
    pointsMap k H ((includeRight : B ⊗[k] H →ₐ[A] B ⊗[A] (B ⊗[k] H)).restrictScalars k)
      (Points.ofAlgHom k H includeRight)

/-- The descent datum on the trivial torsor over `B` given by a point over `B ⊗[A] B`. -/
def twistDatum : B ⊗[k] H →ₐ[B] B ⊗[A] (B ⊗[k] H) :=
  Algebra.TensorProduct.lift (Algebra.ofId B _) (twistPoint g).toAlgHom fun _ _ => .all _ _

theorem pointsMap_twistDatum :
    pointsMap k H ((twistDatum g).restrictScalars k) (Points.ofAlgHom k H includeRight) =
      twistPoint g :=
  Points.toAlgHom_injective (lift_comp_includeRight _ _ _)

variable {g}

/-- A one-cocycle is trivial on the diagonal. -/
theorem pointsMap_lmul'_eq_one (hg : pointsMap k H ((coface₁₃ A B).restrictScalars k) g =
      pointsMap k H ((coface₁₂ A B).restrictScalars k) g *
        pointsMap k H ((coface₂₃ A B).restrictScalars k) g) :
    pointsMap k H ((lmul' A : B ⊗[A] B →ₐ[A] B).restrictScalars k) g = 1 := by
  let m : B ⊗[A] (B ⊗[A] B) →ₐ[A] B := lift (AlgHom.id A B) (lmul' A) fun _ _ => .all _ _
  have e₁₂ : m.comp (coface₁₂ A B) = lmul' A := by ext <;> simp [m]
  have e₁₃ : m.comp (coface₁₃ A B) = lmul' A := by ext <;> simp [m]
  have e₂₃ : m.comp (coface₂₃ A B) = lmul' A := by ext <;> simp [m]
  have h := congrArg (pointsMap k H (m.restrictScalars k)) hg
  rw [map_mul] at h
  change pointsMap k H ((m.comp (coface₁₃ A B)).restrictScalars k) g =
    pointsMap k H ((m.comp (coface₁₂ A B)).restrictScalars k) g *
      pointsMap k H ((m.comp (coface₂₃ A B)).restrictScalars k) g at h
  rwa [e₁₂, e₁₃, e₂₃, left_eq_mul] at h

/-- The descent datum of a one-cocycle satisfies the laws of descent data. -/
theorem isDescentDatum_twistDatum (hg : pointsMap k H ((coface₁₃ A B).restrictScalars k) g =
      pointsMap k H ((coface₁₂ A B).restrictScalars k) g *
        pointsMap k H ((coface₂₃ A B).restrictScalars k) g) :
    Algebra.IsDescentDatum (twistDatum g) := by
  let j : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[k] H) :=
    map (AlgHom.id A B) (includeLeft : B →ₐ[A] B ⊗[k] H)
  let u : Points k H (B ⊗[k] H) := Points.ofAlgHom k H includeRight
  refine ⟨?_, ?_⟩
  · let μ : B ⊗[A] (B ⊗[k] H) →ₐ[B] B ⊗[k] H :=
      lift (Algebra.ofId B (B ⊗[k] H)) (AlgHom.id A _) fun _ _ => .all _ _
    suffices h : μ.comp (twistDatum g) = AlgHom.id B _ from fun a => AlgHom.congr_fun h a
    have e₁ : (μ.restrictScalars A).comp j =
        (includeLeft : B →ₐ[A] B ⊗[k] H).comp (lmul' A) := by
      ext <;> simp [μ, j, Algebra.ofId_apply]
    have e₂ : (μ.restrictScalars A).comp includeRight = AlgHom.id A _ := by ext <;> simp [μ]
    have f₁ := (congrArg (fun φ => pointsMap k H (φ.restrictScalars k) g) e₁).trans
      ((congrArg (pointsMap k H ((includeLeft : B →ₐ[A] B ⊗[k] H).restrictScalars k))
        (pointsMap_lmul'_eq_one hg)).trans (map_one _))
    have f₂ := congrArg (fun φ => pointsMap k H (φ.restrictScalars k) u) e₂
    have h : pointsMap k H (μ.restrictScalars k) (twistPoint g) = u :=
      (map_mul _ _ _).trans ((congrArg₂ (· * ·) f₁ f₂).trans (one_mul _))
    refine Algebra.TensorProduct.ext (by ext) ?_
    exact congrArg Points.toAlgHom
      ((congrArg (pointsMap k H (μ.restrictScalars k)) (pointsMap_twistDatum g)).trans h)
  · let κ₁ : B ⊗[A] (B ⊗[k] H) →ₐ[B] B ⊗[A] (B ⊗[A] (B ⊗[k] H)) :=
      map (AlgHom.id B B) ((twistDatum g).restrictScalars A)
    let κ₂ : B ⊗[A] (B ⊗[k] H) →ₐ[B] B ⊗[A] (B ⊗[A] (B ⊗[k] H)) :=
      map (AlgHom.id B B) includeRight
    suffices h : κ₁.comp (twistDatum g) = κ₂.comp (twistDatum g) from
      fun a => AlgHom.congr_fun h a
    let ι : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] (B ⊗[A] (B ⊗[k] H)) := map (AlgHom.id A B) j
    let r : B ⊗[A] (B ⊗[k] H) →ₐ[A] B ⊗[A] (B ⊗[A] (B ⊗[k] H)) := includeRight
    let v : Points k H (B ⊗[A] (B ⊗[A] (B ⊗[k] H))) :=
      pointsMap k H ((r.comp includeRight).restrictScalars k) u
    let P (q : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)) : Points k H (B ⊗[A] (B ⊗[A] (B ⊗[k] H))) :=
      pointsMap k H ((ι.comp q).restrictScalars k) g
    let M (φ : B ⊗[A] (B ⊗[k] H) →ₐ[A] B ⊗[A] (B ⊗[A] (B ⊗[k] H))) :
        Points k H (B ⊗[A] (B ⊗[k] H)) →* Points k H (B ⊗[A] (B ⊗[A] (B ⊗[k] H))) :=
      pointsMap k H (φ.restrictScalars k)
    have hP : P (coface₁₃ A B) = P (coface₁₂ A B) * P (coface₂₃ A B) :=
      (congrArg (pointsMap k H (S := B ⊗[A] (B ⊗[A] (B ⊗[k] H))) (ι.restrictScalars k)) hg).trans
        (map_mul _ _ _)
    have hM (φ) : M φ (twistPoint g) = pointsMap k H ((φ.comp j).restrictScalars k) g *
        pointsMap k H ((φ.comp includeRight).restrictScalars k) u := map_mul (M φ) _ _
    have hb : ∀ b : B, twistDatum g (b ⊗ₜ 1) = b ⊗ₜ 1 := (twistDatum g).commutes
    have e₁ : (κ₁.restrictScalars A).comp j = ι.comp (coface₁₂ A B) := by
      ext <;> simp [κ₁, ι, j, hb, one_def]
    have e₂ : (κ₂.restrictScalars A).comp j = ι.comp (coface₁₃ A B) := by
      ext <;> simp [κ₂, ι, j]
    have e₃ : r.comp j = ι.comp (coface₂₃ A B) := by
      ext <;> simp [r, ι, j]
    have h₃ : M r (twistPoint g) = P (coface₂₃ A B) * v := by rw [hM, e₃]
    have h₂ : M (κ₂.restrictScalars A) (twistPoint g) = P (coface₁₃ A B) * v := by
      have e₄ : (κ₂.restrictScalars A).comp includeRight = r.comp includeRight := by
        ext <;> simp [κ₂, r]
      rw [hM, e₂, e₄]
    have h₁ : M (κ₁.restrictScalars A) (twistPoint g) =
        P (coface₁₂ A B) * (P (coface₂₃ A B) * v) := by
      have e₄ : (κ₁.restrictScalars A).comp includeRight =
          r.comp ((twistDatum g).restrictScalars A) := by
        ext <;> simp [κ₁, r]
      rw [hM, e₁, e₄, ← h₃, ← pointsMap_twistDatum]
      rfl
    have h := h₁.trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * v) hP).symm.trans h₂.symm))
    refine Algebra.TensorProduct.ext (by ext) (congrArg Points.toAlgHom (?_ :
      M (κ₁.restrictScalars A) (pointsMap k H ((twistDatum g).restrictScalars k) u) =
        M (κ₂.restrictScalars A) (pointsMap k H ((twistDatum g).restrictScalars k) u)))
    rw [pointsMap_twistDatum, h]

/-- Over an algebra whose base change to `B` is the twisted torsor, the point `g` is a
coboundary. -/
theorem exists_pointsMap_eq {C : Type*} [CommRing C] [Algebra k C] [Algebra A C]
    [IsScalarTower k A C] (e : B ⊗[A] C ≃ₐ[B] B ⊗[k] H)
    (he : ∀ c, twistDatum g (e (1 ⊗ₜ c)) = 1 ⊗ₜ e (1 ⊗ₜ c)) :
    let p₁ : C ⊗[A] B →ₐ[C] (C ⊗[A] B) ⊗[C] (C ⊗[A] B) := includeLeft
    let p₂ : C ⊗[A] B →ₐ[C] (C ⊗[A] B) ⊗[C] (C ⊗[A] B) := includeRight
    ∃ v : Points k H (C ⊗[A] B),
      pointsMap k H ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) g =
        (pointsMap k H (p₁.restrictScalars k) v)⁻¹ * pointsMap k H (p₂.restrictScalars k) v := by
  intro p₁ p₂
  let σ : B ⊗[k] H →ₐ[A] C ⊗[A] B :=
    (Algebra.TensorProduct.comm A B C).toAlgHom.comp (e.symm.restrictScalars A).toAlgHom
  have hσ : ∀ x, σ (e x) = Algebra.TensorProduct.comm A B C x := fun x =>
    congrArg (Algebra.TensorProduct.comm A B C) (e.symm_apply_apply x)
  let u : Points k H (B ⊗[k] H) := Points.ofAlgHom k H includeRight
  let γ : B ⊗[A] (B ⊗[k] H) →ₐ[A] (C ⊗[A] B) ⊗[C] (C ⊗[A] B) :=
    lift ((p₁.restrictScalars A).comp includeRight) ((p₂.restrictScalars A).comp σ)
      fun _ _ => .all _ _
  have hγ : ∀ b y, γ (b ⊗ₜ y) = p₁ (1 ⊗ₜ b) * p₂ (σ y) := fun b y => rfl
  have h₁ : γ.comp ((twistDatum g).restrictScalars A) = (p₁.restrictScalars A).comp σ := by
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    change γ (twistDatum g (e x)) = p₁ (σ (e x))
    rw [hσ]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c =>
      have h : (b ⊗ₜ[A] c : B ⊗[A] C) = b • (1 ⊗ₜ c) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, map_smul, he, smul_tmul', smul_eq_mul, mul_one, hγ, hσ, ← h]
      change p₁ (1 ⊗ₜ b) * p₂ (algebraMap C (C ⊗[A] B) c) = p₁ (c ⊗ₜ b)
      rw [p₂.commutes, ← p₁.commutes, ← map_mul]
      exact congrArg p₁ (by simp [Algebra.TensorProduct.algebraMap_apply])
  have h₂ : γ.comp (map (AlgHom.id A B) (includeLeft : B →ₐ[A] B ⊗[k] H)) =
      squareMap C (includeRight : B →ₐ[A] C ⊗[A] B) := by
    refine Algebra.TensorProduct.ext' fun b b' => ?_
    have h : e (b' ⊗ₜ 1) = b' ⊗ₜ 1 := e.commutes b'
    change γ (b ⊗ₜ (b' ⊗ₜ 1)) = (1 ⊗ₜ b) ⊗ₜ (1 ⊗ₜ b')
    rw [hγ, ← h, hσ]
    exact (tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl)
  have h₃ : γ.comp includeRight = (p₂.restrictScalars A).comp σ := lift_comp_includeRight' _ _ _
  have h₄ : pointsMap k H (p₁.restrictScalars k) (pointsMap k H (σ.restrictScalars k) u) =
      pointsMap k H ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) g *
        pointsMap k H (p₂.restrictScalars k) (pointsMap k H (σ.restrictScalars k) u) := by
    refine (congrArg (fun φ => pointsMap k H (AlgHom.restrictScalars k φ) u) h₁).symm.trans ?_
    refine (congrArg (pointsMap k H (γ.restrictScalars k)) (pointsMap_twistDatum g)).trans ?_
    refine (map_mul _ _ _).trans ?_
    exact congrArg₂ (· * ·) (congrArg (fun φ => pointsMap k H (AlgHom.restrictScalars k φ) g) h₂)
      (congrArg (fun φ => pointsMap k H (AlgHom.restrictScalars k φ) u) h₃)
  refine ⟨(pointsMap k H (σ.restrictScalars k) u)⁻¹, ?_⟩
  rw [map_inv, map_inv, inv_inv]
  exact eq_mul_inv_of_mul_eq h₄.symm

end Twist

variable {k H A B : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

open Algebra.TensorProduct

/-- **A one-cocycle of a smooth group is a coboundary over a smooth covering algebra.** -/
theorem exists_cover_pointsMap_eq [Algebra.Smooth k H] [Module.FaithfullyFlat A B]
    {g : Points k H (B ⊗[A] B)} (hg : pointsMap k H ((coface₁₃ A B).restrictScalars k) g =
      pointsMap k H ((coface₁₂ A B).restrictScalars k) g *
        pointsMap k H ((coface₂₃ A B).restrictScalars k) g) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra A C) (_ : IsScalarTower k A C),
      Module.FaithfullyFlat A C ∧ Algebra.Smooth A C ∧
      let p₁ : C ⊗[A] B →ₐ[C] (C ⊗[A] B) ⊗[C] (C ⊗[A] B) := includeLeft
      let p₂ : C ⊗[A] B →ₐ[C] (C ⊗[A] B) ⊗[C] (C ⊗[A] B) := includeRight
      ∃ v : Points k H (C ⊗[A] B),
        pointsMap k H ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) g =
          (pointsMap k H (p₁.restrictScalars k) v)⁻¹ * pointsMap k H (p₂.restrictScalars k) v := by
  let C := Algebra.descended (twistDatum g)
  let e : B ⊗[A] C ≃ₐ[B] B ⊗[k] H :=
    AlgEquiv.ofBijective _ (isDescentDatum_twistDatum hg).bijective_lift
  have he : ∀ c, e (1 ⊗ₜ c) = c := fun c => by
    change algebraMap B (B ⊗[k] H) 1 * (c : B ⊗[k] H) = c
    rw [map_one, one_mul]
  have : Module.FaithfullyFlat k H := faithfullyFlat_of_flat k H
  have : Module.FaithfullyFlat B (B ⊗[A] C) := .of_linearEquiv _ _ e.toLinearEquiv
  have : Algebra.Smooth B (B ⊗[A] C) := .of_equiv e.symm
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_faithfullyFlat_tensorProduct A B _,
    .of_smooth_tensorProduct_of_faithfullyFlat B, exists_pointsMap_eq e fun c => ?_⟩
  rw [he]
  exact c.2

end HopfAlgebra

namespace AlgebraicGeometry.ArcGroup

open HopfAlgebra Algebra.TensorProduct

section BaseChange

variable {k H A B C B' : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [CommRing C] [Algebra k C] [Algebra A C] [CommRing B'] [Algebra k B'] [Algebra C B']
  [IsScalarTower k C B'] [Algebra A B'] [IsScalarTower A C B'] [IsScalarTower k A B']

/-- One-cocycles of arcs are stable under base change. -/
theorem IsCocycle.map_squareMap {a : ArcGroup k H (B ⊗[A] B)} (ha : IsCocycle A a)
    (f : B →ₐ[A] B') :
    IsCocycle C (ArcGroup.map k H ((squareMap C f).restrictScalars k) a) := by
  let t : B ⊗[A] (B ⊗[A] B) →ₐ[A] B' ⊗[C] (B' ⊗[C] B') :=
    (Algebra.TensorProduct.mapOfCompatibleSMul C A A B' (B' ⊗[C] B')).comp
      (Algebra.TensorProduct.map f (squareMap C f))
  have key : ∀ (q : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B))
      (q' : B' ⊗[C] B' →ₐ[C] B' ⊗[C] (B' ⊗[C] B')),
      (q'.restrictScalars A).comp (squareMap C f) = t.comp q →
      ArcGroup.map k H (q'.restrictScalars k)
        (ArcGroup.map k H ((squareMap C f).restrictScalars k) a) =
        ArcGroup.map k H (t.restrictScalars k) (ArcGroup.map k H (q.restrictScalars k) a) := by
    intro q q' hq
    refine Points.toAlgHom_injective (AlgHom.ext fun x => PowerSeries.ext fun n => ?_)
    simp only [coeff_toAlgHom_map]
    exact AlgHom.congr_fun hq _
  rw [IsCocycle, key (coface₁₃ A B) _ (by ext <;> simp [t]),
    key (coface₁₂ A B) _ (by ext <;> simp [t]), key (coface₂₃ A B) _ (by ext <;> simp [t]),
    ← map_mul]
  exact congrArg (ArcGroup.map k H (t.restrictScalars k)) ha

end BaseChange

variable {k H A B : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- **A one-cocycle of arcs of a smooth group is a coboundary over a smooth covering algebra.** -/
theorem exists_cover_map_eq [Algebra.Smooth k H] [Module.FaithfullyFlat A B]
    {a : ArcGroup k H (B ⊗[A] B)} (ha : IsCocycle A a) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra A C) (_ : IsScalarTower k A C),
      Module.FaithfullyFlat A C ∧ Algebra.Smooth A C ∧
      ∃ e : ArcGroup k H (C ⊗[A] B),
        ArcGroup.map k H ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) a =
          (pullLeft k H C (C ⊗[A] B) e)⁻¹ * pullRight k H C (C ⊗[A] B) e := by
  let z (R : Type u) [CommRing R] [Algebra k R] : ArcGroup k H R →* Points k H R :=
    pointsMap k H
      { PowerSeries.constantCoeff with commutes' := fun c => PowerSeries.constantCoeff_C _ }
  have hz : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
      (g : ArcGroup k H R), z S (ArcGroup.map k H φ g) = pointsMap k H φ (z R g) := fun φ g =>
    Points.toAlgHom_injective (AlgHom.ext fun x => by
      have h := coeff_toAlgHom_map φ g x 0
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h)
  obtain ⟨C, _, _, _, _, hC, hC', v, hv⟩ := exists_cover_pointsMap_eq (g := z _ a) (by
    rw [← hz, ← hz, ← hz, ← map_mul]
    exact congrArg (z _) ha)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, hC, hC', ?_⟩
  let c : ArcGroup k H (C ⊗[A] B) := pointsMap k H (IsScalarTower.toAlgHom k _ _) v
  have hc : z _ c = v :=
    Points.toAlgHom_injective (AlgHom.ext fun x => PowerSeries.constantCoeff_C _)
  have hlevel : pullLeft k H C (C ⊗[A] B) c *
      ArcGroup.map k H ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) a *
        (pullRight k H C (C ⊗[A] B) c)⁻¹ ∈ level k H _ 1 := by
    refine mul_inv_mem_level_iff.2 fun x => ?_
    have h : z _ (pullLeft k H C (C ⊗[A] B) c * ArcGroup.map k H
        ((squareMap C (includeRight : B →ₐ[A] C ⊗[A] B)).restrictScalars k) a) =
        z _ (pullRight k H C (C ⊗[A] B) c) := by
      rw [map_mul, hz, hz, hz, hc, hv, mul_inv_cancel_left]
    rw [pow_one, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
    exact congrArg (fun u => Points.toAlgHom u x) h
  obtain ⟨e, he⟩ := exists_eq_inv_mul_of_isCocycle hlevel ((ha.map_squareMap _).twist c)
  refine ⟨e * c, ?_⟩
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ _ (pullRight k H C (C ⊗[A] B) c),
    ← he]
  group

end AlgebraicGeometry.ArcGroup

end
