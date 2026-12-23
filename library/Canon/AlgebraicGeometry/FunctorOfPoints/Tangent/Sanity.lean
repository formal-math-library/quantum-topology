import Canon.AlgebraicGeometry.FunctorOfPoints.Tangent
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ULift
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory

namespace AlgebraicGeometry.FunctorOfPoints.Sanity

variable {R : Type u} [CommRing R]

/-- The point `Spec R`: the constant `R`-functor at a one-point set. -/
abbrev point (R : Type u) [CommRing R] : CommAlgCat.{u} R ⥤ Type u :=
  (Functor.const _).obj PUnit

/-- The unique map from the affine line `𝔸¹ = Spec R[t]` (the functor `A ↦ A`) to the point. -/
def toPoint (R : Type u) [CommRing R] : forget (CommAlgCat.{u} R) ⟶ point R where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- The element `a + bε` of `A(ε)`. -/
def dn {A : CommAlgCat.{u} R} (a b : A) : dualNumbers.obj A :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr fun _ => b

/-- The element `a + bε₁ + cε₂` of `A(ε₁, ε₂)`. -/
def dn₂ {A : CommAlgCat.{u} R} (a b c : A) : dualNumbers₂.obj A :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr fun i => ![b, c] i.down

/-- `R ⋊ 0 ≅ R` as rings; the augmentation `R ⋊ 0 → R` is bijective. -/
theorem trivSqZeroExt_zero : Function.Bijective (TrivSqZeroExt.fstHom R R PUnit.{u + 1}) :=
  ⟨fun _ _ h => TrivSqZeroExt.ext h (Subsingleton.elim _ _), fun r => ⟨TrivSqZeroExt.inl r, rfl⟩⟩

/-- Goerss's multiplication `(a, x)(b, y) = (ab, ay + bx)` on `R ⋊ M` for an `R`-module `M` with
its symmetric bimodule structure (`Module Rᵐᵒᵖ M`, `IsCentralScalar R M`). -/
theorem trivSqZeroExt_mul (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] (a b : R) (x y : M) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr x) * (TrivSqZeroExt.inl b + TrivSqZeroExt.inr y) =
      (TrivSqZeroExt.inl (a * b) + TrivSqZeroExt.inr (a • y + b • x) : TrivSqZeroExt R M) := by
  ext <;> simp [add_comm]

/-- The recipe for a bare `R`-module `M`: the opposite action through commutativity gives `R ⋊ M`
Goerss's multiplication. -/
theorem trivSqZeroExt_mul_of_module (M : Type u) [AddCommGroup M] [Module R M] (a b : R)
    (x y : M) :
    letI : Module Rᵐᵒᵖ M :=
      Module.compHom M (RingHom.fromOpposite (RingHom.id R) fun _ _ => Commute.all _ _)
    haveI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr x) * (TrivSqZeroExt.inl b + TrivSqZeroExt.inr y) =
      (TrivSqZeroExt.inl (a * b) + TrivSqZeroExt.inr (a • y + b • x) : TrivSqZeroExt R M) :=
  letI : Module Rᵐᵒᵖ M :=
    Module.compHom M (RingHom.fromOpposite (RingHom.id R) fun _ _ => Commute.all _ _)
  haveI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  trivSqZeroExt_mul M a b x y

/-- The augmentation `q : A ⋊ A^ι → A` is split by the unit `A → A ⋊ A^ι`. -/
theorem squareZeroFunctor_unit_aug (ι : Type u) (A : CommAlgCat.{u} R) :
    (squareZeroFunctor.unit ι).app A ≫ (squareZeroFunctor.aug ι).app A = 𝟙 _ :=
  CommAlgCat.hom_ext <| AlgHom.ext fun _ => by simp

/-- The kernel of the augmentation `q : A(ε) → A` squares to zero. -/
theorem dualNumbers_ker_aug_mul (A : CommAlgCat.{u} R) (x y : dualNumbers.obj A)
    (hx : ((squareZeroFunctor.aug _).app A).hom x = 0)
    (hy : ((squareZeroFunctor.aug _).app A).hom y = 0) : x * y = 0 := by
  simp at hx hy
  exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

/-- Agreement: `A(ε)` is isomorphic, as an `A`-algebra, to Mathlib's dual numbers `A[ε] = A ⋊ A`. -/
theorem dualNumbers_algEquiv (A : CommAlgCat.{u} R) :
    Nonempty (dualNumbers.obj A ≃ₐ[A] DualNumber A) :=
  ⟨AlgEquiv.ofAlgHom (TrivSqZeroExt.map (LinearEquiv.funUnique PUnit A A).toLinearMap)
    (TrivSqZeroExt.map (LinearMap.pi fun _ => LinearMap.id))
    (AlgHom.ext fun _ => TrivSqZeroExt.ext (by simp) (by simp))
    (AlgHom.ext fun _ => TrivSqZeroExt.ext (by simp) (funext fun ⟨⟩ => by simp))⟩

/-- Non-instance of `A(ε) = A`: for `A ≠ 0`, `ε` is a nonzero element of `ker q` with `ε² = 0`. -/
theorem dualNumbers_eps (A : CommAlgCat.{u} R) [Nontrivial A] :
    dn (0 : A) 1 ≠ 0 ∧ ((squareZeroFunctor.aug _).app A).hom (dn (0 : A) 1) = 0 ∧
      dn (0 : A) 1 * dn 0 1 = 0 :=
  ⟨fun h => by simpa [dn, funext_iff] using congrArg TrivSqZeroExt.snd h, by simp [dn],
    TrivSqZeroExt.ext (by simp [dn]) (by simp [dn])⟩

/-- The zero section is a section of the projection: `q ∘ s = id` on `X`. -/
theorem tangentFunctor_zeroSection_proj (X : CommAlgCat.{u} R ⥤ Type u) :
    tangentFunctor.zeroSection X ≫ tangentFunctor.proj X = 𝟙 X := by
  ext A x
  change X.map _ (X.map _ x) = x
  rw [← Functor.map_comp_apply, squareZeroFunctor_unit_aug]
  exact X.map_id_apply A x

/-- `Tan_{𝔸¹}(R) = R(ε)` has `|R|²` elements (`Tan_{𝔸¹}(A) = A ⊕ Aε`). -/
theorem tangentFunctor_affineLine_card :
    Nat.card ((tangentFunctor (forget (CommAlgCat.{u} R))).obj (CommAlgCat.of R R)) =
      Nat.card R * Nat.card R :=
  (Nat.card_congr (Equiv.prodCongr (Equiv.refl R) (Equiv.funUnique PUnit R))).trans
    (Nat.card_prod R R)

/-- `Tan` is functorial on maps: `Tan_{id} = id`. -/
theorem tangentFunctor_map_id (X : CommAlgCat.{u} R ⥤ Type u) :
    tangentFunctor.map (𝟙 X) = 𝟙 (tangentFunctor X) :=
  rfl

/-- Non-instance: for `A ≠ 0`, the tangent vector `ε ∈ Tan_{𝔸¹}(A)` is not in `Tan_{𝔸¹/𝔸¹}(A)`. -/
theorem eps_not_mem_relTangentFunctor_id (A : CommAlgCat.{u} R) [Nontrivial A] :
    (dn (0 : A) 1 : (tangentFunctor (forget (CommAlgCat.{u} R))).obj A) ∉
      (relTangentFunctor (𝟙 (forget (CommAlgCat.{u} R)))).obj A := by
  intro h
  have h' : dn (0 : A) 1 = TrivSqZeroExt.inl (dn (0 : A) 1).fst := h
  exact (dualNumbers_eps A).1 (h'.trans (by simp [dn]))

/-- Degenerate case: over the point, `Tan_{X/Spec R} = Tan_X`. -/
theorem relTangentFunctor_toPoint (X : CommAlgCat.{u} R ⥤ Type u) (f : X ⟶ point R) :
    relTangentFunctor f = ⊤ := by
  ext A t
  exact ⟨fun _ => trivial, fun _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- The zero section of `X` lands in `Tan_{X/S}`. -/
theorem zeroSection_mem_relTangentFunctor {X S : CommAlgCat.{u} R ⥤ Type u} (f : X ⟶ S)
    (A : CommAlgCat.{u} R) (x : X.obj A) :
    (tangentFunctor.zeroSection X).app A x ∈ (relTangentFunctor f).obj A := by
  change f.app _ (X.map _ x) = S.map _ (f.app A (X.map _ (X.map _ x)))
  rw [← Functor.map_comp_apply, squareZeroFunctor_unit_aug]
  exact (NatTrans.naturality_apply f _ x).trans
    (congrArg (fun y => S.map _ (f.app A y)) (X.map_id_apply A x).symm)

/-- The affine line satisfies the gluing hypothesis:
`𝔸¹(A(ε₁, ε₂)) → Tan_{𝔸¹}(A) ×_{𝔸¹(A)} Tan_{𝔸¹}(A)` is bijective. -/
theorem tangentPair_affineLine_bijective (A : CommAlgCat.{u} R) :
    Function.Bijective (tangentPair (forget (CommAlgCat.{u} R)) A) := by
  constructor
  · intro u w huw
    have h₁ : (dualNumbers₂.fst A).hom u = (dualNumbers₂.fst A).hom w :=
      congrArg (fun p => p.1.1) huw
    have h₂ : (dualNumbers₂.snd A).hom u = (dualNumbers₂.snd A).hom w :=
      congrArg (fun p => p.1.2) huw
    refine TrivSqZeroExt.ext (by simpa [dualNumbers₂.fst] using congrArg TrivSqZeroExt.fst h₁)
      (funext <| ULift.forall.2 <| Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [dualNumbers₂.fst] using congrFun (congrArg TrivSqZeroExt.snd h₁) PUnit.unit
    · simpa [dualNumbers₂.snd] using congrFun (congrArg TrivSqZeroExt.snd h₂) PUnit.unit
  · rintro ⟨⟨t₁, t₂⟩, h⟩
    let a : dualNumbers.obj A := t₁
    let b : dualNumbers.obj A := t₂
    have hab : a.fst = b.fst := h
    refine ⟨dn₂ a.fst (a.snd PUnit.unit) (b.snd PUnit.unit), Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (dualNumbers₂.fst A).hom _ = a
      exact TrivSqZeroExt.ext (by simp [dn₂, dualNumbers₂.fst])
        (funext fun ⟨⟩ => by simp [dn₂, dualNumbers₂.fst])
    · change (dualNumbers₂.snd A).hom _ = b
      exact TrivSqZeroExt.ext (by simp [dn₂, dualNumbers₂.snd, hab])
        (funext fun ⟨⟩ => by simp [dn₂, dualNumbers₂.snd])

/-- The affine line glues tangent vectors: `𝔸¹(A ⋊ A^ι) → Tan_{𝔸¹}(A) ×_{𝔸¹(A)} ⋯` is bijective
for finite nonempty `ι`, so the hypothesis of the addition is satisfiable. -/
theorem squareZeroGluing_affineLine : SquareZeroGluing (forget (CommAlgCat.{u} R)) := by
  intro ι _ _ A
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  constructor
  · intro u w huw
    have h : ∀ j, (squareZeroFunctor.coord j A).hom u = (squareZeroFunctor.coord j A).hom w :=
      fun j => congrArg (fun t => t.1 j) huw
    refine TrivSqZeroExt.ext ?_ (funext fun j => ?_)
    · simpa [squareZeroFunctor.coord] using congrArg TrivSqZeroExt.fst (h j₀)
    · simpa [squareZeroFunctor.coord] using
        congrFun (congrArg TrivSqZeroExt.snd (h j)) PUnit.unit
  · rintro ⟨t, ht⟩
    let a : ι → dualNumbers.obj A := t
    refine ⟨TrivSqZeroExt.inl (a j₀).fst + TrivSqZeroExt.inr (fun j => (a j).snd PUnit.unit),
      Subtype.ext (funext fun j => ?_)⟩
    have hj : (a j₀).fst = (a j).fst := ht j₀ j
    change (squareZeroFunctor.coord j A).hom _ = a j
    exact TrivSqZeroExt.ext (by simp [squareZeroFunctor.coord, hj])
      (funext fun ⟨⟩ => by simp [squareZeroFunctor.coord])

/-- The point separates tangent vectors (its values are one-point sets). -/
theorem squareZeroSeparated_point : SquareZeroSeparated (point R) := by
  intro ι _ _ A u w _
  exact Subsingleton.elim (α := PUnit) u w

/-- On `Tan_{𝔸¹/Spec R}`, `(a + bε) + (a + cε) = a + (b + c)ε`. -/
theorem relTangentAdd_affineLine (A : CommAlgCat.{u} R) (a b c : A) :
    (((relTangentAdd (toPoint R) squareZeroGluing_affineLine squareZeroSeparated_point).app A
      ⟨(⟨dn a b, Subsingleton.elim (α := PUnit) _ _⟩, ⟨dn a c, Subsingleton.elim (α := PUnit) _ _⟩),
        rfl⟩).1 : dualNumbers.obj A) = dn a (b + c) := by
  have h₁ : (squareZeroFunctor.coord ⟨0⟩ A).hom (dn₂ a b c) = dn a b :=
    TrivSqZeroExt.ext (by simp [dn, dn₂, squareZeroFunctor.coord])
      (funext fun ⟨⟩ => by simp [dn, dn₂, squareZeroFunctor.coord])
  have h₂ : (squareZeroFunctor.coord ⟨1⟩ A).hom (dn₂ a b c) = dn a c :=
    TrivSqZeroExt.ext (by simp [dn, dn₂, squareZeroFunctor.coord])
      (funext fun ⟨⟩ => by simp [dn, dn₂, squareZeroFunctor.coord])
  have h₃ : (dualNumbers₂.fold A).hom (dn₂ a b c) = dn a (b + c) :=
    TrivSqZeroExt.ext (by simp [dn, dn₂, dualNumbers₂.fold])
      (funext fun ⟨⟩ => by simp [dn, dn₂, dualNumbers₂.fold])
  refine (congrArg (dualNumbers₂.fold A).hom ((Equiv.symm_apply_eq _).2
    (Subtype.ext (funext (ULift.forall.2 (Fin.forall_fin_two.2 ⟨h₁.symm, h₂.symm⟩)))))).trans h₃

/-- The negation of `Tan_{𝔸¹/Spec R}` is `a + bε ↦ a - bε`. -/
theorem relTangentNeg_affineLine (A : CommAlgCat.{u} R) (a b : A) :
    (((relTangentNeg (toPoint R)).app A ⟨dn a b, Subsingleton.elim (α := PUnit) _ _⟩).1 :
      dualNumbers.obj A) = dn a (-b) := by
  change (dualNumbers.neg.app A).hom (dn a b) = dn a (-b)
  exact TrivSqZeroExt.ext (by simp [dn, dualNumbers.neg])
    (funext fun ⟨⟩ => by simp [dn, dualNumbers.neg])

end AlgebraicGeometry.FunctorOfPoints.Sanity
