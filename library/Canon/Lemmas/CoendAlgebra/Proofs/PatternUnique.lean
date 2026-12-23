import Canon.Lemmas.FurtherTheory.AGS.GeneratorExt
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PatternAlgebra

/-!
# The product of a gluing pattern is the one of its crossings

Ben-Zvi, Brochier and Jordan give the product on `F_A^{⊗n}` of a gluing pattern by its restriction
to any two factors: the two middle factors cross, then both pairs are multiplied.  The product of
the library has these restrictions, and no other monoid structure has them in which the factors
multiply in their order to the tensor product.

## Main definitions and results

* `GluingPattern.patternPair m i j`: the product of the `i`-th and the `j`-th factor.
* `GluingPattern.mul_eq_algebraMul_iff`: the characterisation of the product.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj
open Canon.OrderedProduct FactorizationHomology.Bridge
open Published2.Links.Category Published2.Links.FactorizationHomology
open AGS (factorIncl)

namespace GluingPattern

section Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F T : C} {a : Mon C}
  {μT : T ⊗ T ⟶ T} {μF : F ⊗ F ⟶ F} {τ : F ⊗ T ⟶ T ⊗ F} {x : T ⟶ a.X} {y : F ⟶ a.X}

/-- Multiplicative maps to an algebra that exchange by `τ` have a multiplicative product on
`T ⊗ F`. -/
theorem passingMul_comp (hx : (x ⊗ₘ x) ≫ μ[a.X] = μT ≫ x) (hy : (y ⊗ₘ y) ≫ μ[a.X] = μF ≫ y)
    (h : (y ⊗ₘ x) ≫ μ[a.X] = τ ≫ (x ⊗ₘ y) ≫ μ[a.X]) :
    ((x ⊗ₘ y) ≫ μ[a.X] ⊗ₘ (x ⊗ₘ y) ≫ μ[a.X]) ≫ μ[a.X] =
      passingMul μT μF τ ≫ (x ⊗ₘ y) ≫ μ[a.X] := by
  have h' : (y ⊗ₘ (x ⊗ₘ y) ≫ μ[a.X]) ≫ μ[a.X] =
      ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom ≫ T ◁ μF) ≫ (x ⊗ₘ y) ≫ μ[a.X] := by
    rw [assoc_mul', h, ← whiskerRight_comp_tensorHom_assoc, assoc_mul, hy,
      ← whiskerLeft_comp_tensorHom_assoc]
    simp only [Category.assoc]
  rw [assoc_mul, h', ← whiskerLeft_comp_tensorHom_assoc, assoc_mul', hx,
    ← whiskerRight_comp_tensorHom_assoc]
  simp only [passingMul, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.tensorHom_def' μT μF, associator_inv_naturality_right_assoc]

variable {ηT : 𝟙_ C ⟶ T} {ηF : 𝟙_ C ⟶ F}

/-- Unital maps to an algebra with a multiplicative product on `T ⊗ F` exchange by `τ`. -/
theorem exchange_of_passingMul (hT : ηT ▷ T ≫ μT = (λ_ T).hom) (hF : F ◁ ηF ≫ μF = (ρ_ F).hom)
    (hx : ηT ≫ x = η[a.X]) (hy : ηF ≫ y = η[a.X])
    (h : ((x ⊗ₘ y) ≫ μ[a.X] ⊗ₘ (x ⊗ₘ y) ≫ μ[a.X]) ≫ μ[a.X] =
      passingMul μT μF τ ≫ (x ⊗ₘ y) ≫ μ[a.X]) :
    (y ⊗ₘ x) ≫ μ[a.X] = τ ≫ (x ⊗ₘ y) ≫ μ[a.X] := by
  have hτ : (((λ_ F).inv ≫ ηT ▷ F) ⊗ₘ ((ρ_ T).inv ≫ T ◁ ηF)) ≫ passingMul μT μF τ = τ := by
    calc
      _ = 𝟙 _ ⊗≫ ηT ▷ (F ⊗ T) ⊗≫ T ◁ ((F ⊗ T) ◁ ηF ≫ τ ▷ F) ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
        simp only [passingMul, MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ (ηT ▷ (F ⊗ T) ≫ T ◁ τ) ⊗≫ ((T ⊗ T) ◁ (F ◁ ηF) ≫ μT ▷ (F ⊗ F)) ≫ T ◁ μF := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ τ ⊗≫ (ηT ▷ T ≫ μT) ▷ F ⊗≫ T ◁ (F ◁ ηF ≫ μF) := by
        rw [← whisker_exchange ηT τ, whisker_exchange μT (F ◁ ηF)]; monoidal
      _ = _ := by
        rw [hT, hF]; monoidal
  have hx' : ((λ_ F).inv ≫ ηT ▷ F) ≫ (x ⊗ₘ y) ≫ μ[a.X] = y := by
    rw [Category.assoc, whiskerRight_comp_tensorHom_assoc, hx, unit_mul, Iso.inv_hom_id_assoc]
  have hy' : ((ρ_ T).inv ≫ T ◁ ηF) ≫ (x ⊗ₘ y) ≫ μ[a.X] = x := by
    rw [Category.assoc, whiskerLeft_comp_tensorHom_assoc, hy, mul_unit, Iso.inv_hom_id_assoc]
  refine Eq.trans ?_ (congrArg (· ≫ (x ⊗ₘ y) ≫ μ[a.X]) hτ)
  rw [Category.assoc, ← h, tensorHom_comp_tensorHom_assoc, hx', hy']

end Pair

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C} {a : Mon C}

/-- If maps to an algebra have an invertible ordered product, the unit of the last one is that of
the algebra. -/
theorem one_comp_last {e : 𝟙_ C ⟶ F} {m : F ⊗ F ⟶ F} (he : F ◁ e ≫ m = (ρ_ F).hom) {k : ℕ}
    {f : Fin (k + 1) → (F ⟶ a.X)} [IsIso (leftProd a f)]
    (hf : (f (Fin.last k) ⊗ₘ f (Fin.last k)) ≫ μ[a.X] = m ≫ f (Fin.last k)) :
    e ≫ f (Fin.last k) = η[a.X] := by
  have hL {X : C} (L : X ⟶ a.X) : ((L ⊗ₘ f (Fin.last k)) ≫ μ[a.X] ⊗ₘ e ≫ f (Fin.last k)) ≫
      μ[a.X] = (ρ_ (X ⊗ F)).hom ≫ (L ⊗ₘ f (Fin.last k)) ≫ μ[a.X] := by
    have h : (f (Fin.last k) ⊗ₘ e ≫ f (Fin.last k)) ≫ μ[a.X] = (ρ_ F).hom ≫ f (Fin.last k) := by
      rw [← whiskerLeft_comp_tensorHom_assoc, hf, reassoc_of% he]
    rw [assoc_mul, h, ← whiskerLeft_comp_tensorHom_assoc, rightUnitor_tensor_hom_assoc]
  have h : a.X ◁ (e ≫ f (Fin.last k)) ≫ μ[a.X] = (ρ_ a.X).hom := by
    rw [← cancel_epi (leftProd a f ▷ 𝟙_ C), ← MonoidalCategory.tensorHom_def_assoc,
      rightUnitor_naturality]
    exact hL _
  have hu := unit_mul (a := a) (e ≫ f (Fin.last k))
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h, rightUnitor_naturality,
    ← unitors_equal] at hu
  exact ((cancel_epi _).1 hu).symm

end Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : CoendAlgebra C) {n : ℕ}

/-- The map `F_A^{(i)} ⊗ F_A^{(j)} ⟶ F_A^{⊗n}` given by a product `m` on `F_A^{⊗n}`. -/
def patternPair (m : tensorPow A.X n ⊗ tensorPow A.X n ⟶ tensorPow A.X n) (i j : Fin n) :
    A.X ⊗ A.X ⟶ tensorPow A.X n :=
  (factorIncl A.one n i ⊗ₘ factorIncl A.one n j) ≫ m

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The factors exchange by the crossings. -/
theorem factorIncl_mul_factorIncl (P : GluingPattern n) {i j : Fin n} (h : i < j) :
    (factorIncl A.one n j ⊗ₘ factorIncl A.one n i) ≫ P.algebraMul A =
      P.crossing A.linkedCrossing A.nestedCrossing i j ≫
        (factorIncl A.one n i ⊗ₘ factorIncl A.one n j) ≫ P.algebraMul A := by
  obtain ⟨P, rfl⟩ := patternEquiv.surjective P
  obtain ⟨F, rfl⟩ := coendAlgebraEquiv.surjective A
  have hf := FurtherTheory.AGS.factor_algebra (patternEquiv P) (toCoendAlgebra F)
    (f := factorIncl (toCoendAlgebra F).one) fun _ => rfl
  let e (i : Fin n) : F.toMon ⟶ (patternEquiv P).algebra (toCoendAlgebra F) :=
    Mon.Hom.mk' (factorIncl (toCoendAlgebra F).one n i) (hf i).2 (hf i).1.symm
  obtain ⟨X, hX, hXe⟩ := (isPatternAlgebra_iff (e := e)).2
    ⟨Iso.refl _, fun i => Category.comp_id _⟩ |>.exchange i j h
  obtain ⟨_, rfl⟩ | ⟨h', _⟩ := (isCrossing_iff P F i j X).1 hX
  · exact hXe
  · exact absurd h' h.not_gt

/-- The factors are unital and multiplicative. -/
theorem factorIncl_mul_self (P : GluingPattern n) (i : Fin n) :
    (factorIncl A.one n i ⊗ₘ factorIncl A.one n i) ≫ P.algebraMul A =
        A.mul ≫ factorIncl A.one n i ∧
      A.one ≫ factorIncl A.one n i = P.algebraUnit A :=
  FurtherTheory.AGS.factor_algebra P A (f := factorIncl A.one) (fun _ => rfl) i

/-- The ordered product of the factors is the identity. -/
theorem leftProd_factorIncl (P : GluingPattern n) :
    leftProd (P.algebra A) (factorIncl A.one n) = 𝟙 (tensorPow A.X n) := by
  have hu (i : Fin n) := (factorIncl_mul_self A P i).2
  refine FurtherTheory.AGS.tensorPow_hom_ext A.one_mul A.mul_one A.mul_assoc
    (P.crossing A.linkedCrossing A.nestedCrossing) n
    (fun i j hij hj => isPassing_crossing A P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    (fun i j l hij hjl hl => isBraided_crossing A P (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne]) (by simp [Fin.ext_iff, (hij.trans hjl).ne])
      (by simp [Fin.ext_iff, hjl.ne])) (B := (P.algebra A).X) _ _
    (tensorPowUnit_leftProd _ _ hu) (Category.comp_id _)
    (tensorPowMul_leftProd _ _ _ (fun i => (factorIncl_mul_self A P i).1)
      fun i j => factorIncl_mul_factorIncl A P) ?_
    fun i => (incl_leftProd _ _ hu i).trans (Category.comp_id _).symm
  exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ μ[(P.algebra A).X]) (id_tensorHom_id _ _).symm))

/-- **The product of a gluing pattern is the one of its crossings**: it is the only product of an
algebra on `F_A^{⊗n}` in which the factors multiply in their order to the tensor product, each
factor multiplies as `F_A`, and on the `i`-th and the `j`-th factor, `i < j`, the middle two of four
factors cross before both pairs are multiplied. -/
theorem mul_eq_algebraMul_iff (P : GluingPattern n) (B : MonObj (tensorPow A.X n)) :
    B.mul = P.algebraMul A ↔ leftProd ⟨tensorPow A.X n⟩ (factorIncl A.one n) = 𝟙 _ ∧
      (∀ i, patternPair A B.mul i i = A.mul ≫ factorIncl A.one n i) ∧
      ∀ i j, i < j → (patternPair A B.mul i j ⊗ₘ patternPair A B.mul i j) ≫ B.mul =
        passingMul A.mul A.mul (P.crossing A.linkedCrossing A.nestedCrossing i j) ≫
          patternPair A B.mul i j := by
  refine ⟨fun h => ?_, fun ⟨hL, hm, hc⟩ => ?_⟩
  · obtain rfl : B = (P.algebra A).mon := MonObj.ext _ _ h
    exact ⟨leftProd_factorIncl A P, fun i => (factorIncl_mul_self A P i).1, fun i j hij =>
      passingMul_comp (a := P.algebra A) (factorIncl_mul_self A P i).1
        (factorIncl_mul_self A P j).1 (factorIncl_mul_factorIncl A P hij)⟩
  · have hu : ∀ i, A.one ≫ factorIncl A.one n i = B.one := fun i => by
      cases n with
      | zero => exact i.elim0
      | succ k =>
        have : IsIso (leftProd ⟨tensorPow A.X (k + 1)⟩ (factorIncl A.one (k + 1))) :=
          hL ▸ inferInstance
        exact ((factorIncl_mul_self A P i).2.trans (factorIncl_mul_self A P _).2.symm).trans
          (one_comp_last (a := ⟨tensorPow A.X (k + 1)⟩) A.mul_one (hm (Fin.last k)))
    have h := tensorPowMul_leftProd (a := ⟨tensorPow A.X n⟩) A.mul
      (P.crossing A.linkedCrossing A.nestedCrossing) (factorIncl A.one n) hm fun i j hij =>
        exchange_of_passingMul (a := ⟨tensorPow A.X n⟩) A.one_mul A.mul_one (hu i) (hu j)
          (hc i j hij)
    rw [hL, Category.comp_id, id_tensorHom_id, Category.id_comp] at h
    exact h.symm

end GluingPattern
