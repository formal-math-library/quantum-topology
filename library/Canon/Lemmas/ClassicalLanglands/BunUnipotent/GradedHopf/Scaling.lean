import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Truncation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan

/-!
# Scaled points of a graded group on two charts

A group with positively graded functions is twisted on the overlap of two charts by a character of
the grading. If the character is a product of characters of the charts, the twist can be removed:
the arrows between two points are those between scaled points without a twist.

## Main definitions

* `BunUnipotent.mixedCharacter`: the product of a character of a chart and one of an algebra.
* `PositiveGradedBialgebra.Generators.scaleEquiv`: scaling by a character is invertible.

## Main results

* `PositiveGradedBialgebra.Generators.exists_isFreeExtension_carries_of_scale`: the twist can be
  removed.
-/

noncomputable section

open CategoryTheory TensorProduct HopfAlgebra BunUnipotent

universe u w

section Characters

variable {ι M : Type*} [Monoid M]

/-- Characters of a free abelian group that agree on the basis are equal. -/
theorem Multiplicative.character_ext {φ ψ : Multiplicative (ι →₀ ℤ) →* M}
    (h : ∀ i, φ (.ofAdd (.single i 1)) = ψ (.ofAdd (.single i 1))) : φ = ψ := by
  refine MonoidHom.ext fun x => ?_
  induction x using Multiplicative.rec with
  | ofAdd x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [ofAdd_add, map_mul, map_mul, hx, hy]
    | single i n =>
      have h1 : φ.comp (AddMonoidHom.toMultiplicative (Finsupp.singleAddHom i)) =
          ψ.comp (AddMonoidHom.toMultiplicative (Finsupp.singleAddHom i)) :=
        MonoidHom.ext_mint (h i)
      exact DFunLike.congr_fun h1 (.ofAdd n)

/-- There is a character of a free abelian group with given values on the basis. -/
theorem Multiplicative.exists_character {M : Type*} [CommMonoid M] (f : ι → Mˣ) :
    ∃ φ : Multiplicative (ι →₀ ℤ) →* M, ∀ i, φ (.ofAdd (.single i 1)) = f i :=
  ⟨(Units.coeHom M).comp (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun i =>
    zmultiplesHom (Additive Mˣ) (Additive.ofMul (f i)))), fun i => by simp⟩

end Characters

/-- The product of a character of a chart and one of an algebra. -/
def BunUnipotent.mixedCharacter (k : Type*) {M S C : Type*} [CommRing k] [MulOneClass M]
    [CommRing S] [Algebra k S] [CommRing C] [Algebra k C] (e : M →* S) (f : M →* C) :
    M →* S ⊗[k] C :=
  ((Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] C) : S →* S ⊗[k] C).comp e *
    ((Algebra.TensorProduct.includeRight : C →ₐ[k] S ⊗[k] C) : C →* S ⊗[k] C).comp f

@[simp]
theorem BunUnipotent.mixedCharacter_apply {k M S C : Type*} [CommRing k] [MulOneClass M]
    [CommRing S] [Algebra k S] [CommRing C] [Algebra k C] (e : M →* S) (f : M →* C) (x : M) :
    mixedCharacter k e f x = e x ⊗ₜ f x := by
  simp [mixedCharacter]

namespace PositiveGradedBialgebra.Generators

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type u} (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)

section Scale

variable {S S' : Type*} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

theorem scale_scale (s t : Multiplicative X →* S) (g : Points k H S) :
    G.scale hA s (G.scale hA t g) = G.scale hA (s * t) g :=
  G.ext_coord hA fun i => by simp [mul_assoc]

theorem pointsMap_scale (φ : S →ₐ[k] S') (t : Multiplicative X →* S) (g : Points k H S) :
    pointsMap k H φ (G.scale hA t g) = G.scale hA ((φ : S →* S').comp t) (pointsMap k H φ g) :=
  G.ext_coord hA fun i => by
    rw [coord_pointsMap, coord_scale, coord_scale, coord_pointsMap, map_mul]
    rfl

/-- Scaling by a character is invertible. -/
def scaleEquiv (t : Multiplicative X →* S) : Points k H S ≃ Points k H S where
  toFun := G.scale hA t
  invFun := G.scale hA (t.comp invMonoidHom)
  left_inv g := by
    rw [scale_scale]
    exact G.ext_coord hA fun i => by simp [← map_mul]
  right_inv g := by
    rw [scale_scale]
    exact G.ext_coord hA fun i => by simp [← map_mul]

end Scale

section Twist

variable {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {t : Multiplicative X →* R}
  {T : chartFunctor R ⋙ pointsFunctor k H ⟶ chartFunctor R ⋙ pointsFunctor k H}
  (hT : ∀ C g, T.app C g = G.scale hA (chartCharacter t C) g)
  {e₀ : Multiplicative X →* R₀} {e₁ : Multiplicative X →* R₁}
  (he : ∀ x, t x * a₀ (e₀ x) = a₁ (e₁ x)) {A : CommAlgCat.{u} k} {τ : Multiplicative X →* A}
  {g g' : Points k H ((chartFunctor R).obj A)}

include hT he

/-- On two charts the points of a graded group, twisted by a character that is a product of
characters of the charts, have the arrows of scaled points without a twist. -/
theorem exists_isFreeExtension_carries_of_scale
    (h : let d := chartCospan (pointsFunctor k H) a₀ a₁ (𝟙 _)
      let s := G.scale hA (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) τ)
      ∃ (N : ℕ) (B : CommAlgCat.{u} k) (j : A ⟶ B) (x : Fin N → B) (p : d.L.obj B × d.R.obj B),
        IsFreeExtension j x ∧ d.Carries (d.M.map j (s g)) (d.M.map j (s g')) p ∧
          ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (q : d.L.obj C × d.R.obj C),
            d.Carries (d.M.map i (s g)) (d.M.map i (s g')) q →
              ∃! h : B ⟶ C, j ≫ h = i ∧ d.mapArrow h p = q) :
    let d := chartCospan (pointsFunctor k H) a₀ a₁ T
    ∃ (N : ℕ) (B : CommAlgCat.{u} k) (j : A ⟶ B) (x : Fin N → B) (p : d.L.obj B × d.R.obj B),
      IsFreeExtension j x ∧ d.Carries (d.M.map j g) (d.M.map j g') p ∧
        ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (q : d.L.obj C × d.R.obj C),
          d.Carries (d.M.map i g) (d.M.map i g') q →
            ∃! h : B ⟶ C, j ≫ h = i ∧ d.mapArrow h p = q := by
  intro d
  obtain ⟨N, B, j, x, p, hx, hp, hB⟩ := h
  let d' := chartCospan (pointsFunctor k H) a₀ a₁ (𝟙 _)
  let w {C : CommAlgCat.{u} k} (i : A ⟶ C) : Multiplicative X →* C := (i.hom : A →* C).comp τ
  let Θ {C : CommAlgCat.{u} k} (i : A ⟶ C) : d.L.obj C × d.R.obj C ≃ d'.L.obj C × d'.R.obj C :=
    (G.scaleEquiv hA (mixedCharacter k e₀ (w i))).prodCongr
      (G.scaleEquiv hA (mixedCharacter k e₁ (w i)))
  have h1 {C D : CommAlgCat.{u} k} (i : A ⟶ C) (h : C ⟶ D) (q : d.L.obj C × d.R.obj C) :
      Θ (i ≫ h) (d.mapArrow h q) = d'.mapArrow h (Θ i q) := by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (G.pointsMap_scale hA ((chartFunctor R₀).map h).hom _ q.1).symm
      exact congrArg (fun s => G.scale hA s _) (MonoidHom.ext fun x => by simp [w])
    · refine Eq.trans ?_ (G.pointsMap_scale hA ((chartFunctor R₁).map h).hom _ q.2).symm
      exact congrArg (fun s => G.scale hA s _) (MonoidHom.ext fun x => by simp [w])
  have h2 {C : CommAlgCat.{u} k} (i : A ⟶ C) (q : d.L.obj C × d.R.obj C) :
      d'.Carries (d'.M.map i (G.scale hA (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) τ) g))
        (d'.M.map i (G.scale hA (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) τ) g'))
          (Θ i q) ↔ d.Carries (d.M.map i g) (d.M.map i g') q := by
    have h3 (g : Points k H ((chartFunctor R).obj A)) : d'.M.map i (G.scale hA
        (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) τ) g) = G.scale hA
          (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) (w i)) (d.M.map i g) := by
      refine (G.pointsMap_scale hA ((chartFunctor R).map i).hom _ g).trans ?_
      exact congrArg (fun s => G.scale hA s _) (MonoidHom.ext fun x => by simp [w])
    have h4 : d'.left.app C (Θ i q).1 = G.scale hA
        (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) (w i)) (d.left.app C q.1) := by
      refine (G.pointsMap_scale hA ((chartMap a₀).app C).hom _ q.1).trans ?_
      exact congrArg (fun s => G.scale hA s _) (MonoidHom.ext fun x => by simp [w, chartMap])
    have h5 : d'.right.app C (Θ i q).2 = G.scale hA
        (mixedCharacter k ((a₀.hom : R₀ →* R).comp e₀) (w i)) (d.right.app C q.2) := by
      refine (G.pointsMap_scale hA ((chartMap a₁).app C).hom _ q.2).trans ?_
      refine Eq.trans ?_ ((G.scale_scale hA _ _ _).symm.trans
        (congrArg (G.scale hA _) (hT C _)).symm)
      refine congrArg (fun s => G.scale hA s _) (MonoidHom.ext fun x => ?_)
      simp [w, chartMap, chartCharacter, ← he, mul_comm]
    have h6 (s : Multiplicative X →* (chartFunctor R).obj C)
        (a b c e : Points k H ((chartFunctor R).obj C)) : G.scale hA s a * G.scale hA s b =
          G.scale hA s c * G.scale hA s e ↔ a * b = c * e := by
      rw [← map_mul, ← map_mul]
      exact (G.scaleEquiv hA s).apply_eq_iff_eq
    unfold Cospan.Carries
    rw [h3, h3, h4, h5]
    exact h6 _ _ _ _ _
  refine ⟨N, B, j, x, (Θ j).symm p, hx, (h2 j _).1 (by rwa [Equiv.apply_symm_apply]),
    fun C i q hq => ?_⟩
  obtain ⟨h, ⟨h3, h4⟩, h5⟩ := hB C i (Θ i q) ((h2 i q).2 hq)
  have h6 (f : B ⟶ C) (hf : j ≫ f = i) :
      d.mapArrow f ((Θ j).symm p) = q ↔ d'.mapArrow f p = Θ i q := by
    subst hf
    rw [← (Θ (j ≫ f)).apply_eq_iff_eq, h1, Equiv.apply_symm_apply]
  exact ⟨h, ⟨h3, (h6 h h3).2 h4⟩, fun f hf => h5 f ⟨hf.1, (h6 f hf.1).1 hf.2⟩⟩

end Twist

end PositiveGradedBialgebra.Generators
