import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Canon.Lemmas.ComplementaryLemmas.RanConvolution.Point
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.RepresentationTheory.Tannaka

namespace Given_bd55a6e1

namespace GivenExample

def target : Prop :=
    ∃ (P : Type)
      (inst3 : DecidableEq P),
      Nontrivial P ∧
      Nonempty (AlgebraicGeometry.CommFactorizationAlgebra Rat P)

end GivenExample

namespace GivenExampleSolution

open CategoryTheory Limits

noncomputable section

variable {P : Type}

/-- The polynomial algebra `ℚ[x_s | s ∈ S]`, as an object of `CommAlgCat ℚ`. -/
abbrev polyObj (S : Finset P) : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ (MvPolynomial S ℚ)

/-- The inclusion `ℚ[x_s | s ∈ S] ⟶ ℚ[x_t | t ∈ T]` for `S ⊆ T`, sending `x_s` to `x_s`. -/
def polyMap {S T : Finset P} (h : S ⊆ T) : polyObj S ⟶ polyObj T :=
  CommAlgCat.ofHom (MvPolynomial.rename (fun x : S => (⟨x.1, h x.2⟩ : T)))

/-- The algebra map out of `ℚ[x_s | s ∈ S]` sending the generator `x_s` to `v s`. -/
def polyDesc {S : Finset P} {B : CommAlgCat.{0} ℚ} (v : S → B) : polyObj S ⟶ B :=
  CommAlgCat.ofHom (MvPolynomial.aeval v)

/-- `polyMap h` sends the generator `x_i` to the generator `x_i`. -/
theorem polyMap_X {S T : Finset P} (h : S ⊆ T) (i : S) :
    (polyMap h).hom (MvPolynomial.X i) = MvPolynomial.X ⟨i.1, h i.2⟩ :=
  MvPolynomial.rename_X _ _

/-- `polyDesc v` sends the generator `x_i` to `v i`. -/
theorem polyDesc_X {S : Finset P} {B : CommAlgCat.{0} ℚ} (v : S → B) (i : S) :
    (polyDesc v).hom (MvPolynomial.X i) = v i :=
  MvPolynomial.aeval_X _ _

/-- Two maps out of `ℚ[x_s | s ∈ S]` are equal if they agree on every generator `x_s`. -/
theorem poly_hom_ext {S : Finset P} {B : CommAlgCat.{0} ℚ} {f g : polyObj S ⟶ B}
    (h : ∀ i : S, f.hom (MvPolynomial.X i) = g.hom (MvPolynomial.X i)) : f = g :=
  CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)

/-- `polyMap h ≫ g` sends the generator `x_i`, for `i ∈ S`, to `g x_i`. -/
theorem polyMap_comp_X {S T : Finset P} (h : S ⊆ T) {B : CommAlgCat.{0} ℚ} (g : polyObj T ⟶ B)
    (i : S) : (polyMap h ≫ g).hom (MvPolynomial.X i) = g.hom (MvPolynomial.X ⟨i.1, h i.2⟩) := by
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, polyMap_X]

/-- The functor `S ↦ ℚ[x_s | s ∈ S]` from finite subsets of `P` to commutative `ℚ`-algebras. -/
def polyFunctor (P : Type) : Finset P ⥤ CommAlgCat.{0} ℚ where
  obj S := polyObj S
  map f := polyMap (leOfHom f)
  map_id S := poly_hom_ext fun i => by
    rw [polyMap_X, CommAlgCat.hom_id, AlgHom.id_apply]
  map_comp f g := poly_hom_ext fun i => by
    rw [polyMap_comp_X, polyMap_X, polyMap_X]

/-- The polynomial algebra on no generators (that is, `ℚ` itself) is an initial object. -/
def polyIsInitial : IsInitial (polyObj (∅ : Finset P)) :=
  IsInitial.ofUniqueHom (fun _ => polyDesc (fun i => absurd i.2 (Finset.notMem_empty _)))
    (fun _ _ => poly_hom_ext fun i => absurd i.2 (Finset.notMem_empty _))

section Coproduct

variable [DecidableEq P] {S T : Finset P} {B : CommAlgCat.{0} ℚ}

/-- The map out of `ℚ[x_u | u ∈ S ∪ T]` which sends `x_u` to `f x_u` if `u ∈ S`, and to `g x_u`
otherwise (in which case `u ∈ T`). -/
def polyCopair (f : polyObj S ⟶ B) (g : polyObj T ⟶ B) : polyObj (S ∪ T) ⟶ B :=
  polyDesc (fun x : ↥(S ∪ T) =>
    if hx : x.1 ∈ S then f.hom (MvPolynomial.X ⟨x.1, hx⟩)
    else g.hom (MvPolynomial.X ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩))

/-- `polyCopair f g` restricts to `f` on `ℚ[x_s | s ∈ S]`. -/
theorem polyMap_left_comp_polyCopair (f : polyObj S ⟶ B) (g : polyObj T ⟶ B) :
    polyMap Finset.subset_union_left ≫ polyCopair f g = f :=
  poly_hom_ext fun i => by
    rw [polyMap_comp_X, polyCopair, polyDesc_X, dif_pos i.2]

/-- If `S` and `T` are disjoint, `polyCopair f g` restricts to `g` on `ℚ[x_t | t ∈ T]`. -/
theorem polyMap_right_comp_polyCopair (h : Disjoint S T) (f : polyObj S ⟶ B)
    (g : polyObj T ⟶ B) : polyMap Finset.subset_union_right ≫ polyCopair f g = g :=
  poly_hom_ext fun i => by
    rw [polyMap_comp_X, polyCopair, polyDesc_X, dif_neg (Finset.disjoint_right.mp h i.2)]

/-- A map out of `ℚ[x_u | u ∈ S ∪ T]` is determined by its restrictions to `ℚ[x_s | s ∈ S]` and
to `ℚ[x_t | t ∈ T]`. -/
theorem eq_polyCopair {f : polyObj S ⟶ B} {g : polyObj T ⟶ B} (m : polyObj (S ∪ T) ⟶ B)
    (hf : polyMap Finset.subset_union_left ≫ m = f)
    (hg : polyMap Finset.subset_union_right ≫ m = g) : m = polyCopair f g :=
  poly_hom_ext fun i => by
    rw [polyCopair, polyDesc_X]
    by_cases hi : (i : P) ∈ S
    · rw [dif_pos hi, ← hf, polyMap_comp_X]
    · rw [dif_neg hi, ← hg, polyMap_comp_X]

/-- For disjoint `S` and `T`, the algebra `ℚ[x_u | u ∈ S ∪ T]`, with the two inclusions, is the
coproduct of `ℚ[x_s | s ∈ S]` and `ℚ[x_t | t ∈ T]`. -/
def polyIsColimit (S T : Finset P) (h : Disjoint S T) :
    IsColimit (BinaryCofan.mk (polyMap (Finset.subset_union_left (s₁ := S) (s₂ := T)))
      (polyMap (Finset.subset_union_right (s₁ := S) (s₂ := T)))) :=
  BinaryCofan.isColimitMk (fun s => polyCopair s.inl s.inr)
    (fun s => polyMap_left_comp_polyCopair s.inl s.inr)
    (fun s => polyMap_right_comp_polyCopair h s.inl s.inr)
    (fun _ m hf hg => eq_polyCopair m hf hg)

end Coproduct

/-- The commutative factorization algebra `S ↦ ℚ[x_s | s ∈ S]` on `P`. -/
def polyFactorizationAlgebra (P : Type) [DecidableEq P] :
    AlgebraicGeometry.CommFactorizationAlgebra ℚ P where
  toFunctor := polyFunctor P
  isInitial_empty := polyIsInitial
  factorization S T h := polyIsColimit S T h

/-- For every type `P` with decidable equality, `CommFactorizationAlgebra ℚ P` has a term. -/
theorem nonempty_commFactorizationAlgebra (P : Type) [DecidableEq P] :
    Nonempty (AlgebraicGeometry.CommFactorizationAlgebra ℚ P) :=
  ⟨polyFactorizationAlgebra P⟩

end

end GivenExampleSolution

theorem GivenExample.solution : GivenExample.target :=
  ⟨ℕ, inferInstance, inferInstance, GivenExampleSolution.nonempty_commFactorizationAlgebra ℕ⟩

/-- The closed term that `GivenExample.solution` above gives for `CommFactorizationAlgebra`, read off
its proof term and written out explicitly. -/
theorem example_CommFactorizationAlgebra : Nonempty (AlgebraicGeometry.CommFactorizationAlgebra ℚ ℕ) :=
  GivenExampleSolution.nonempty_commFactorizationAlgebra ℕ

end Given_bd55a6e1

namespace Given_f336710a

namespace GivenExample

def target : Prop :=
    ∃ (G : Type)
      (inst3 : Group G)
      (P : Type)
      (inst5 : DecidableEq P),
      Nontrivial G ∧
      Nontrivial P ∧
      Nonempty (AlgebraicGeometry.EquivariantCommFactorizationAlgebra Rat G P)

end GivenExample

namespace GivenExampleWitness

open CategoryTheory Limits

variable {P : Type}

noncomputable abbrev polyObj (S : Finset P) : CommAlgCat.{0} Rat :=
  CommAlgCat.of Rat (MvPolynomial S Rat)

noncomputable def polyMap {S T : Finset P} (h : S ⊆ T) : polyObj S ⟶ polyObj T :=
  CommAlgCat.ofHom (MvPolynomial.rename (fun x : S => (⟨x.1, h x.2⟩ : T)))

theorem polyMap_X {S T : Finset P} (h : S ⊆ T) (x : S) :
    (polyMap h).hom (MvPolynomial.X x) = MvPolynomial.X (⟨x.1, h x.2⟩ : T) :=
  MvPolynomial.rename_X _ _

theorem polyMap_C {S T : Finset P} (h : S ⊆ T) (a : Rat) :
    (polyMap h).hom (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.rename_C _ _

theorem polyHom_ext {S : Finset P} {X : CommAlgCat.{0} Rat} {f g : polyObj S ⟶ X}
    (h : ∀ x : S, f.hom (MvPolynomial.X x) = g.hom (MvPolynomial.X x)) : f = g :=
  CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)

theorem polyMap_comp_X {S T : Finset P} {X : CommAlgCat.{0} Rat} (h : S ⊆ T) (m : polyObj T ⟶ X)
    (x : S) :
    (polyMap h ≫ m).hom (MvPolynomial.X x) = m.hom (MvPolynomial.X (⟨x.1, h x.2⟩ : T)) := by
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, polyMap_X]

theorem polyMap_id (S : Finset P) :
    polyMap (Finset.Subset.refl S) = CategoryStruct.id (polyObj S) :=
  polyHom_ext (fun x => by rw [polyMap_X]; rfl)

theorem polyMap_comp {S T U : Finset P} (h : S ⊆ T) (h' : T ⊆ U) :
    polyMap (h.trans h') = polyMap h ≫ polyMap h' :=
  polyHom_ext (fun x => by rw [polyMap_comp_X, polyMap_X, polyMap_X])

noncomputable def polyFunctor (P : Type) : Finset P ⥤ CommAlgCat.{0} Rat where
  obj S := polyObj S
  map f := polyMap (leOfHom f)
  map_id S := polyMap_id S
  map_comp f g := polyMap_comp (leOfHom f) (leOfHom g)

noncomputable def polyInitial (P : Type) : IsInitial (polyObj (∅ : Finset P)) :=
  IsInitial.ofUniqueHom
    (fun _ => CommAlgCat.ofHom
      (MvPolynomial.aeval (fun x : (∅ : Finset P) => (Finset.notMem_empty x.1 x.2).elim)))
    (fun _ _ => polyHom_ext (fun x => (Finset.notMem_empty x.1 x.2).elim))

section Factorization

variable [DecidableEq P]

noncomputable def polyDesc (S T : Finset P) {X : CommAlgCat.{0} Rat} (f : polyObj S ⟶ X)
    (g : polyObj T ⟶ X) : polyObj (S ∪ T) ⟶ X :=
  CommAlgCat.ofHom (MvPolynomial.aeval (fun x : ↥(S ∪ T) =>
    if hx : x.1 ∈ S then f.hom (MvPolynomial.X (⟨x.1, hx⟩ : S))
    else g.hom (MvPolynomial.X (⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ : T))))

theorem polyDesc_X (S T : Finset P) {X : CommAlgCat.{0} Rat} (f : polyObj S ⟶ X)
    (g : polyObj T ⟶ X) (x : ↥(S ∪ T)) :
    (polyDesc S T f g).hom (MvPolynomial.X x) =
      if hx : x.1 ∈ S then f.hom (MvPolynomial.X (⟨x.1, hx⟩ : S))
      else g.hom (MvPolynomial.X (⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ : T)) :=
  MvPolynomial.aeval_X _ _

theorem polyDesc_inl (S T : Finset P) {X : CommAlgCat.{0} Rat} (f : polyObj S ⟶ X)
    (g : polyObj T ⟶ X) : polyMap Finset.subset_union_left ≫ polyDesc S T f g = f :=
  polyHom_ext (fun x => by rw [polyMap_comp_X, polyDesc_X, dif_pos x.2])

theorem polyDesc_inr (S T : Finset P) (h : Disjoint S T) {X : CommAlgCat.{0} Rat}
    (f : polyObj S ⟶ X) (g : polyObj T ⟶ X) :
    polyMap Finset.subset_union_right ≫ polyDesc S T f g = g :=
  polyHom_ext (fun x => by
    rw [polyMap_comp_X, polyDesc_X, dif_neg (fun hS => Finset.disjoint_left.mp h hS x.2)])

theorem polyDesc_uniq (S T : Finset P) {X : CommAlgCat.{0} Rat} (f : polyObj S ⟶ X)
    (g : polyObj T ⟶ X) (m : polyObj (S ∪ T) ⟶ X)
    (h1 : polyMap Finset.subset_union_left ≫ m = f)
    (h2 : polyMap Finset.subset_union_right ≫ m = g) : m = polyDesc S T f g :=
  polyHom_ext (fun x => by
    rw [polyDesc_X]
    by_cases hx : x.1 ∈ S
    · rw [dif_pos hx, ← h1, polyMap_comp_X]
    · rw [dif_neg hx, ← h2, polyMap_comp_X])

noncomputable def polyFact (S T : Finset P) (h : Disjoint S T) :
    IsColimit (BinaryCofan.mk (polyMap (Finset.subset_union_left (s₁ := S) (s₂ := T)))
      (polyMap (Finset.subset_union_right (s₁ := S) (s₂ := T)))) :=
  BinaryCofan.isColimitMk (fun s => polyDesc S T s.inl s.inr)
    (fun s => polyDesc_inl S T s.inl s.inr)
    (fun s => polyDesc_inr S T h s.inl s.inr)
    (fun s m h1 h2 => polyDesc_uniq S T s.inl s.inr m h1 h2)

end Factorization

noncomputable def scale {σ : Type} (g : σ → Ratˣ) : MvPolynomial σ Rat →ₐ[Rat] MvPolynomial σ Rat :=
  MvPolynomial.aeval (fun s => MvPolynomial.C (g s : Rat) * MvPolynomial.X s)

theorem scale_X {σ : Type} (g : σ → Ratˣ) (s : σ) :
    scale g (MvPolynomial.X s) = MvPolynomial.C (g s : Rat) * MvPolynomial.X s :=
  MvPolynomial.aeval_X _ _

theorem scale_C {σ : Type} (g : σ → Ratˣ) (a : Rat) :
    scale g (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.aeval_C _ _

theorem scale_one {σ : Type} : scale (1 : σ → Ratˣ) = AlgHom.id Rat (MvPolynomial σ Rat) :=
  MvPolynomial.algHom_ext (fun s => by
    rw [scale_X, Pi.one_apply, Units.val_one, MvPolynomial.C_1, one_mul, AlgHom.id_apply])

theorem scale_mul {σ : Type} (g h : σ → Ratˣ) : scale (g * h) = (scale g).comp (scale h) :=
  MvPolynomial.algHom_ext (fun s => by
    rw [AlgHom.comp_apply, scale_X, scale_X, map_mul, scale_C, scale_X, Pi.mul_apply,
      Units.val_mul, MvPolynomial.C_mul, mul_left_comm, mul_assoc])

theorem scale_comp_eq_id {S : Finset P} (g h : S → Ratˣ) (hgh : h * g = 1) :
    CommAlgCat.ofHom (scale g) ≫ CommAlgCat.ofHom (scale h) =
      CategoryStruct.id (polyObj S) := by
  rw [← CommAlgCat.ofHom_comp, ← scale_mul, hgh, scale_one]; rfl

noncomputable def scaleAut {S : Finset P} (g : S → Ratˣ) : Aut (polyObj S) where
  hom := CommAlgCat.ofHom (scale g)
  inv := CommAlgCat.ofHom (scale g⁻¹)
  hom_inv_id := scale_comp_eq_id g g⁻¹ (inv_mul_cancel g)
  inv_hom_id := scale_comp_eq_id g⁻¹ g (mul_inv_cancel g)

theorem scaleAut_one {S : Finset P} : scaleAut (1 : S → Ratˣ) = 1 :=
  Iso.ext (show CommAlgCat.ofHom (scale (1 : S → Ratˣ)) = CategoryStruct.id (polyObj S) by
    rw [scale_one]; rfl)

theorem scaleAut_mul {S : Finset P} (g h : S → Ratˣ) :
    scaleAut (g * h) = scaleAut g * scaleAut h :=
  Iso.ext (show CommAlgCat.ofHom (scale (g * h)) =
      CommAlgCat.ofHom (scale h) ≫ CommAlgCat.ofHom (scale g) by
    rw [scale_mul, CommAlgCat.ofHom_comp])

noncomputable def polyAct (S : Finset P) : (S → Ratˣ) →* Aut (polyObj S) where
  toFun g := scaleAut g
  map_one' := scaleAut_one
  map_mul' g h := scaleAut_mul g h

theorem polyAct_hom (S : Finset P) (g : S → Ratˣ) : (polyAct S g).hom.hom = scale g := rfl

theorem polyAct_naturality {S T : Finset P} (h : S ⊆ T) (g : T → Ratˣ) :
    polyMap h ≫ (polyAct T g).hom = (polyAct S fun x => g ⟨x, h x.2⟩).hom ≫ polyMap h :=
  polyHom_ext (fun x => by
    rw [polyMap_comp_X, polyAct_hom, scale_X, CommAlgCat.hom_comp, AlgHom.comp_apply, polyAct_hom,
      scale_X, map_mul, polyMap_X, polyMap_C])

noncomputable def polyAlg (P : Type) [DecidableEq P] :
    AlgebraicGeometry.EquivariantCommFactorizationAlgebra Rat Ratˣ P where
  toFunctor := polyFunctor P
  isInitial_empty := polyInitial P
  factorization S T h := polyFact S T h
  act S := polyAct S
  act_naturality h g := polyAct_naturality h g

theorem ratUnits_nontrivial : Nontrivial Ratˣ :=
  ⟨⟨1, -1, fun h => by have := congrArg Units.val h; norm_num at this⟩⟩

end GivenExampleWitness

theorem GivenExample.solution : GivenExample.target :=
  ⟨Ratˣ, inferInstance, Bool, inferInstance, GivenExampleWitness.ratUnits_nontrivial, inferInstance,
    ⟨GivenExampleWitness.polyAlg Bool⟩⟩

/-- The closed term that `GivenExample.solution` above gives for
`EquivariantCommFactorizationAlgebra`, read off its proof term and written out explicitly. -/
theorem example_EquivariantCommFactorizationAlgebra : Nonempty (AlgebraicGeometry.EquivariantCommFactorizationAlgebra ℚ ℚˣ Bool) :=
  Nonempty.intro (GivenExampleWitness.polyAlg Bool)

end Given_f336710a

open CategoryTheory Limits MonoidalCategory Polynomial Representation
open scoped TensorProduct

namespace AlgebraicGeometry.Sanity

/-- `X = Spec R` as a `D_X`-scheme over itself, `∇_θ = θ`. -/
def unitConn (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : FlatConnection k R R :=
  { toLieHom := LieHom.id, map_smul_apply' := fun _ _ => rfl, apply_lie' := fun _ _ => rfl }

/-- `Der_ℤ(ℚ) = 0`. -/
theorem der_rat (θ : Derivation ℤ ℚ ℚ) (q : ℚ) : θ q = 0 := by
  rw [← Rat.num_div_den q, θ.leibniz_div, θ.map_intCast, θ.map_natCast]
  simp

/-- A `ℚ`-algebra as a `D`-scheme over `X = Spec ℚ` (base `ℤ`), zero connection. -/
def pointConn (B : Type) [CommRing B] [Algebra ℚ B] : FlatConnection ℤ ℚ B :=
  { toLieHom := 0, map_smul_apply' := fun _ _ => by simp,
    apply_lie' := fun r θ => by simp [der_rat θ r] }

/-- Over `X = Spec ℚ` every map of `D`-schemes is horizontal. -/
theorem horizontal_point {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (c : FlatConnection ℤ ℚ A) (c' : FlatConnection ℤ ℚ B) (ψ : A →ₐ[ℚ] B)
    (θ : Derivation ℤ ℚ ℚ) (a : A) : ψ (c θ a) = c' θ (ψ a) := by
  obtain rfl : θ = 0 := Derivation.ext fun r => by simp [der_rat θ r]
  simp

/-- `θ` acting on the coefficients of `ℚ[t][y]`. -/
noncomputable def coeffDer (θ : Derivation ℤ ℚ[X] ℚ[X]) : Derivation ℤ ℚ[X][X] ℚ[X][X] :=
  @Differential.mapCoeffs ℚ[X] _ ⟨θ⟩

theorem coeff_coeffDer (θ : Derivation ℤ ℚ[X] ℚ[X]) (p : ℚ[X][X]) (i : ℕ) :
    (coeffDer θ p).coeff i = θ (p.coeff i) :=
  @Differential.coeff_mapCoeffs ℚ[X] _ ⟨θ⟩ p i

theorem coeffDer_X (θ : Derivation ℤ ℚ[X] ℚ[X]) : coeffDer θ X = 0 :=
  Polynomial.ext fun i => by rcases i with _ | _ | i <;> simp [coeff_coeffDer, coeff_X]

/-- `θ ↦ coeffDer θ` as a Lie algebra map. -/
noncomputable def coeffDerLie :
    Derivation ℤ ℚ[X] ℚ[X] →ₗ⁅ℤ⁆ Derivation ℤ ℚ[X][X] ℚ[X][X] where
  toFun := coeffDer
  map_add' θ η := Derivation.ext fun p => Polynomial.ext fun i => by simp [coeff_coeffDer]
  map_smul' c θ := Derivation.ext fun p => Polynomial.ext fun i => by simp [coeff_coeffDer]
  map_lie' := fun {θ η} => Derivation.ext fun p => Polynomial.ext fun i => by
    simp [coeff_coeffDer, Derivation.commutator_apply]

theorem coeffDerLie_apply (θ : Derivation ℤ ℚ[X] ℚ[X]) : coeffDerLie θ = coeffDer θ := rfl

/-- The trivial flat connection on `X × 𝔸¹ = Spec ℚ[t][y]`: `θ` acts on coefficients. -/
noncomputable def trivialLineConn : FlatConnection ℤ ℚ[X] ℚ[X][X] where
  toLieHom := coeffDerLie
  map_smul_apply' r θ := Derivation.ext fun p => Polynomial.ext fun i => by
    simp [coeffDerLie_apply, coeff_coeffDer, coeff_C_mul]
  apply_lie' r θ := Polynomial.ext fun i => by
    rcases i with _ | i <;> simp [coeffDerLie_apply, coeff_coeffDer, coeff_C]

/-- Non-instance: the zero map is not a flat connection on `ℚ[t]` along the line, since it does
not lift `d/dt` (`∇_θ t = θ t = 1`). Catches a connection that need not lift vector fields.
Catalogue: rt-def-d-scheme. -/
theorem not_flatConnection_zero :
    ¬ ∃ c : FlatConnection ℚ ℚ[X] ℚ[X], ∀ θ, c θ = 0 := by
  rintro ⟨c, hc⟩
  have h := c.apply_lie' X derivative'
  rw [hc] at h
  simp at h

/-- Degenerate case `X = Spec ℚ` over `ℤ` (`Der_ℤ(ℚ) = 0`): a `ℚ`-algebra carries exactly one
flat connection, the zero one. Catches a structure with data beyond the vector-field action.
Catalogue: rt-def-d-scheme. -/
theorem subsingleton_flatConnection_point (B : Type) [CommRing B] [Algebra ℚ B] :
    Subsingleton (FlatConnection ℤ ℚ B) := ⟨fun c c' => by
  obtain ⟨f, _, _⟩ := c
  obtain ⟨f', _, _⟩ := c'
  congr 1
  ext θ a
  obtain rfl : θ = 0 := Derivation.ext fun r => by simp [der_rat θ r]
  simp⟩

/-- Non-instance: the fibre `ℚ = ℚ[t]/(t)` of the line at `t = 0` carries no flat connection along
the line: `∇_{d/dt} t = 1`, but `Der_ℤ(ℚ) = 0`. Catches a connection that need not lift vector
fields.
Catalogue: rt-def-d-scheme. -/
theorem isEmpty_flatConnection_fibre :
    letI := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
    IsEmpty (FlatConnection ℤ ℚ[X] ℚ) := by
  let _ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
  refine ⟨fun c => ?_⟩
  have h := c.apply_lie' X (derivative'.restrictScalars ℤ)
  simp only [Derivation.bracket_eq_fun] at h
  rw [der_rat] at h
  simp [RingHom.algebraMap_toAlgebra] at h

/-- At `k = R = ℚ[t]`, with one `Algebra ℚ[t] A` instance, the horizontality clause of
`IsJetScheme` holds, since `Der_R(R) = 0`. -/
theorem horizontal_self {A B : Type} [CommRing A] [Algebra ℚ[X] A] [CommRing B] [Algebra ℚ[X] B]
    (c : FlatConnection ℚ[X] ℚ[X] A) (c' : FlatConnection ℚ[X] ℚ[X] B) (ψ : A →ₐ[ℚ[X]] B)
    (θ : Derivation ℚ[X] ℚ[X] ℚ[X]) (a : A) : ψ (c θ a) = c' θ (ψ a) := by
  obtain rfl : θ = 0 := Derivation.ext fun r => by
    simpa using θ.map_algebraMap r
  simp

/-- Degenerate case `Der(R) = 0` (`X = Spec ℚ` over `ℤ`): `D`-schemes are schemes and
`J(Spec B) = Spec B`. Catches a universal property that cannot be met even by the identity.
Catalogue: rt-con-jet-scheme-functor. -/
theorem isJetScheme_point (B : Type) [CommRing B] [Algebra ℚ B] :
    (pointConn B).IsJetScheme B (AlgHom.id ℚ B) := by
  intro A _ _ _ _ c' φ
  refine ⟨φ, ⟨fun θ a => ?_, φ.comp_id⟩, fun ψ hψ => (ψ.comp_id).symm.trans hψ.2⟩
  obtain rfl : θ = 0 := Derivation.ext fun r => by simp [der_rat θ r]
  simp

/-- Non-instance (uniqueness): over `X = Spec ℚ`, `Spec ℚ[x]` is not the jet scheme of `X`: the
horizontal maps `x ↦ 0` and `x ↦ x` extend the same map out of `ℚ`.
Catalogue: rt-con-jet-scheme-functor. -/
theorem not_isJetScheme_polynomial :
    ¬ (pointConn ℚ[X]).IsJetScheme ℚ (Algebra.ofId ℚ ℚ[X]) := by
  intro h
  obtain ⟨ψ, -, hu⟩ := h ℚ[X] (pointConn ℚ[X]) (Algebra.ofId ℚ ℚ[X])
  have hc (f : ℚ[X] →ₐ[ℚ] ℚ[X]) : f.comp (Algebra.ofId ℚ ℚ[X]) = Algebra.ofId ℚ ℚ[X] :=
    AlgHom.ext fun r => by simp [Algebra.ofId_apply]
  have h0 := hu (aeval (0 : ℚ[X]))
    ⟨horizontal_point (pointConn ℚ[X]) (pointConn ℚ[X]) _, hc _⟩
  have h1 := hu (aeval (X : ℚ[X]))
    ⟨horizontal_point (pointConn ℚ[X]) (pointConn ℚ[X]) _, hc _⟩
  have := DFunLike.congr_fun (h0.trans h1.symm) X
  simp only [aeval_X] at this
  exact X_ne_zero this.symm

/-- Non-instance (existence): the point `x = 0` is not the jet scheme of the line over
`X = Spec ℚ`: `id : ℚ[x] → ℚ[x]` does not factor through `x ↦ 0`.
Catalogue: rt-con-jet-scheme-functor. -/
theorem not_isJetScheme_eval :
    ¬ (pointConn ℚ).IsJetScheme ℚ[X] (aeval (0 : ℚ)) := by
  intro h
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := h ℚ[X] (pointConn ℚ[X]) (AlgHom.id ℚ ℚ[X])
  have := DFunLike.congr_fun hψ X
  simp only [AlgHom.comp_apply, aeval_X, map_zero, AlgHom.coe_id, id_eq] at this
  exact X_ne_zero this.symm

/-- Non-instance (horizontality): `X × 𝔸¹` with the trivial connection is not its own jet
scheme: `y ↦ t : ℚ[t][y] → ℚ[t]` is an `X`-map to `X` that is not horizontal
(`∇ y = 0` but `d/dt (t) = 1`). Catches a universal property over all `X`-maps.
Catalogue: rt-con-jet-scheme-functor. -/
theorem not_isJetScheme_relLine :
    ¬ trivialLineConn.IsJetScheme ℚ[X][X] (AlgHom.id ℚ[X] ℚ[X][X]) := by
  intro h
  obtain ⟨ψ, ⟨hhor, hψ⟩, -⟩ := h ℚ[X] (unitConn ℤ ℚ[X]) (aeval (X : ℚ[X]))
  have hX : ψ X = (X : ℚ[X]) := by simpa using DFunLike.congr_fun hψ X
  have h1 := hhor (derivative'.restrictScalars ℤ) X
  change ψ (coeffDer (derivative'.restrictScalars ℤ) X) =
    (derivative'.restrictScalars ℤ) (ψ X) at h1
  rw [coeffDer_X, map_zero, hX] at h1
  simp at h1

/-- Degenerate case `S = ∅`: the fibre at the empty set is the unit, initial among commutative
algebras. Catches a non-unital carrier.
Catalogue: rt-con-factorization-envelope. -/
theorem subsingleton_hom_empty {P : Type} [DecidableEq P] (A : CommFactorizationAlgebra ℚ P)
    (B : CommAlgCat.{0} ℚ) : Subsingleton (A.toFunctor.obj ∅ ⟶ B) :=
  ⟨fun f g => A.isInitial_empty.hom_ext f g⟩

/-- Non-instance: the constant functor at `ℚ[t]` is not a commutative factorization algebra
(`A_∅ = ℚ[t]` is not initial: `t ↦ 0` and `t ↦ 1` differ). Catches a carrier without the unit.
Catalogue: rt-con-factorization-envelope. -/
theorem not_commFactorizationAlgebra_const (P : Type) [DecidableEq P] :
    ¬ ∃ A : CommFactorizationAlgebra ℚ P,
      A.toFunctor = (Functor.const _).obj (CommAlgCat.of ℚ ℚ[X]) := by
  rintro ⟨A, hA⟩
  have h0 : A.toFunctor.obj ∅ = CommAlgCat.of ℚ ℚ[X] := by rw [hA]; rfl
  have hi : IsInitial (CommAlgCat.of ℚ ℚ[X]) := A.isInitial_empty.ofIso (eqToIso h0)
  have h := congrArg (fun f => f.hom X)
    (hi.hom_ext (CommAlgCat.ofHom (aeval (0 : ℚ))) (CommAlgCat.ofHom (aeval (1 : ℚ))))
  simp at h

/-- Non-instance (factorization): over `P = {0, 1}`, the unital functor with `A_S = ℚ[t]` for
`S ≠ ∅` and identity maps `A_{0} → A_{0,1} ← A_{1}` is not a commutative factorization algebra:
`t ↦ 0` on `A_{0}` and `t ↦ 1` on `A_{1}` cannot both factor through `A_{0,1} = ℚ[t]`. Catches a
carrier without the factorization axiom (the unit axiom alone admits it).
Catalogue: rt-con-factorization-envelope. -/
theorem not_commFactorizationAlgebra_polynomial (A : CommFactorizationAlgebra ℚ (Fin 2))
    (e₀ : A.toFunctor.obj {0} ≅ CommAlgCat.of ℚ ℚ[X])
    (e₁ : A.toFunctor.obj {1} ≅ CommAlgCat.of ℚ ℚ[X])
    (e : A.toFunctor.obj ({0} ∪ {1}) ≅ CommAlgCat.of ℚ ℚ[X])
    (h₀ : A.toFunctor.map (homOfLE Finset.subset_union_left) = e₀.hom ≫ e.inv)
    (h₁ : A.toFunctor.map (homOfLE Finset.subset_union_right) = e₁.hom ≫ e.inv) : False := by
  have hd : Disjoint ({0} : Finset (Fin 2)) {1} := Finset.disjoint_singleton.2 (by decide)
  obtain ⟨d, hl, hr⟩ := BinaryCofan.IsColimit.desc' (A.factorization {0} {1} hd)
    (e₀.hom ≫ CommAlgCat.ofHom (aeval (0 : ℚ))) (e₁.hom ≫ CommAlgCat.ofHom (aeval (1 : ℚ)))
  have hl' : e₀.hom ≫ e.inv ≫ d = e₀.hom ≫ CommAlgCat.ofHom (aeval (0 : ℚ)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← h₀]
    exact hl
  have hr' : e₁.hom ≫ e.inv ≫ d = e₁.hom ≫ CommAlgCat.ofHom (aeval (1 : ℚ)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← h₁]
    exact hr
  have h := congrArg (fun f => f.hom X) (((cancel_epi _).1 hl').symm.trans ((cancel_epi _).1 hr'))
  simp at h

/-- Characterisation: `Fact` is a right inverse of the restriction functor along `X → Ran`,
`Fact(A)_{x} ≅ A_x`. Catches a wrong basepoint in `restrict` or an envelope ignoring `A`.
Catalogue: rt-con-factorization-envelope. -/
theorem restrict_factorizationEnvelope {k P : Type} [CommRing k] [DecidableEq P]
    (A : P → CommAlgCat.{0} k) (x : P) :
    Nonempty ((CommFactorizationAlgebra.restrict k P).obj ((factorizationEnvelope k P).obj A) x ≅
      A x) := by
  let e : (∐ fun y : ↥({x} : Finset P) => A y) ≅ A x :=
    { hom := Sigma.desc fun y => eqToHom (congrArg A (Finset.mem_singleton.1 y.2))
      inv := Sigma.ι (fun y : ↥({x} : Finset P) => A y) ⟨x, Finset.mem_singleton_self x⟩
      hom_inv_id := Sigma.hom_ext _ _ fun ⟨y, hy⟩ => by
        obtain rfl := Finset.mem_singleton.1 hy
        simp
      inv_hom_id := (Sigma.ι_desc _ _).trans (eqToHom_refl _ _) }
  exact ⟨e⟩

end AlgebraicGeometry.Sanity

namespace Representation.Sanity

/-- Test (two-sided regular action): `(g, 1)` translates `δ_x` to `δ_{g x}`. Catches the
factors of `H × H` swapped.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularBimodule_single_left (H : Type) [Group H] [DecidableEq H] (g x : H) :
    regularBimodule ℚ H (g, 1) (Pi.single x 1) = Pi.single (g * x) 1 := by
  ext y
  simp [regularBimodule, Pi.single_apply, inv_mul_eq_iff_eq_mul]

/-- Test (two-sided regular action): `(1, g)` translates `δ_x` to `δ_{x g⁻¹}`. Catches a
one-sided (left regular) action.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularBimodule_single_right (H : Type) [Group H] [DecidableEq H] (g x : H) :
    regularBimodule ℚ H (1, g) (Pi.single x 1) = Pi.single (x * g⁻¹) 1 := by
  ext y
  simp [regularBimodule, Pi.single_apply, eq_mul_inv_iff_mul_eq]

/-- Agreement with Mathlib: `(g₁, g₂)` acts on `O(H)` as
`TannakaDuality.FiniteGroup.leftRegular g₁ ∘ rightRegular g₂`.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularBimodule_eq_leftRegular_mul_rightRegular (k H : Type) [CommRing k] [Group H]
    (g₁ g₂ : H) : regularBimodule k H (g₁, g₂) =
      TannakaDuality.FiniteGroup.leftRegular g₁ * TannakaDuality.FiniteGroup.rightRegular g₂ :=
  LinearMap.ext fun _ => funext fun _ => rfl

/-- Degenerate case `H` trivial: `R_H = k` with the trivial action of `H × H`.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularBimodule_of_subsingleton (H : Type) [Group H] [Subsingleton H] (g : H × H) :
    regularBimodule ℚ H g = LinearMap.id :=
  LinearMap.ext fun f => funext fun _ => congrArg f (Subsingleton.elim _ _)

/-- The fibre of `R_H` at a point of Ran is `O(H)`. Catches the unit factorization algebra.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularFactorizationAlgebra_restrict (H P : Type) [Group H] [DecidableEq P] (x : P) :
    Nonempty ((AlgebraicGeometry.CommFactorizationAlgebra.restrict ℚ P).obj
      (regularFactorizationAlgebra ℚ H P).toCommFactorizationAlgebra x ≅
        CommAlgCat.of ℚ (H → ℚ)) :=
  AlgebraicGeometry.Sanity.restrict_factorizationEnvelope (fun _ : P => CommAlgCat.of ℚ (H → ℚ)) x

/-- The action of `(H × H)^{x}` on the fibre `O(H)` of `R_H` at a point is the two-sided regular
action. Catches a factorization algebra without (or with the trivial) `H × H`-action.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem regularFactorizationAlgebra_act (H P : Type) [Group H] [DecidableEq P] (x : P)
    (g : ({x} : Finset P) → H × H) (f : H → ℚ) :
    (Sigma.ι (fun _ : ({x} : Finset P) => CommAlgCat.of ℚ (H → ℚ))
        ⟨x, Finset.mem_singleton_self x⟩ ≫
          ((regularFactorizationAlgebra ℚ H P).act {x} g).hom).hom f =
      (Sigma.ι (fun _ : ({x} : Finset P) => CommAlgCat.of ℚ (H → ℚ))
        ⟨x, Finset.mem_singleton_self x⟩).hom
          (regularBimodule ℚ H (g ⟨x, Finset.mem_singleton_self x⟩) f) := by
  change (Sigma.ι _ _ ≫ (Sigma.mapIso fun y : ({x} : Finset P) =>
    CommAlgCat.isoMk (regularAlgAut ℚ H (g y))).hom).hom f = _
  rw [Sigma.ι_mapIso_hom]
  rfl

/-- `act_naturality` along `S, T ⊆ S ∪ T` (`S`, `T` disjoint): the action of `g` on
`A_{S ∪ T} = A_S ⊗ A_T` is the product of the actions of `g|_S` on `A_S` and `g|_T` on `A_T`, i.e.
the map induced through the factorization colimit. Catches an action not compatible with the
factorization maps.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem equivariant_act_union {P G : Type} [DecidableEq P] [Group G]
    (E : AlgebraicGeometry.EquivariantCommFactorizationAlgebra ℚ G P) (S T : Finset P)
    (h : Disjoint S T) (g : ↥(S ∪ T) → G) :
    (E.act (S ∪ T) g).hom = (E.factorization S T h).desc
      (BinaryCofan.mk
        ((E.act S fun x => g ⟨x, Finset.mem_union_left T x.2⟩).hom ≫
          E.toFunctor.map (homOfLE Finset.subset_union_left))
        ((E.act T fun x => g ⟨x, Finset.mem_union_right S x.2⟩).hom ≫
          E.toFunctor.map (homOfLE Finset.subset_union_right))) := by
  refine BinaryCofan.IsColimit.hom_ext (E.factorization S T h) ?_ ?_
  · exact (E.act_naturality Finset.subset_union_left g).trans
      ((E.factorization S T h).fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩).symm
  · exact (E.act_naturality Finset.subset_union_right g).trans
      ((E.factorization S T h).fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩).symm

/-- Exclusion through `act_naturality` along `{0} ⊆ {0, 1}` (`H` nontrivial): on the factorization
algebra of `R_H` over `Fin 2`, the regular action of `(H × H)^{0}` on `A_{0}` and the trivial
action of `(H × H)^{0,1}` on `A_{0,1}` do not form one equivariant structure. Catches an action
whose values at different finite sets are unrelated.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
theorem not_regular_singleton_trivial_univ (H : Type) [Group H] [Nontrivial H]
    (E : AlgebraicGeometry.EquivariantCommFactorizationAlgebra ℚ (H × H) (Fin 2))
    (hE : E.toCommFactorizationAlgebra =
      (regularFactorizationAlgebra ℚ H (Fin 2)).toCommFactorizationAlgebra)
    (h₀ : HEq (E.act {0}) ((regularFactorizationAlgebra ℚ H (Fin 2)).act {0}))
    (h₁ : ∀ g, E.act Finset.univ g = 1) : False := by
  obtain ⟨A, act, nat⟩ := E
  dsimp only at hE h₀ h₁
  subst hE
  have h₀' := eq_of_heq h₀
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  classical
  let g : ↥(Finset.univ : Finset (Fin 2)) → H × H := fun _ => (a, 1)
  have key := nat (Finset.subset_univ {0}) g
  rw [h₁ g, h₀', show Iso.hom (1 : Aut _) = 𝟙 _ from rfl, Category.comp_id] at key
  let D : (∐ fun _ : ↥(Finset.univ : Finset (Fin 2)) => CommAlgCat.of ℚ (H → ℚ)) ⟶
      CommAlgCat.of ℚ (H → ℚ) := Sigma.desc fun _ => 𝟙 _
  have hD : Sigma.ι (fun _ : ({0} : Finset (Fin 2)) => CommAlgCat.of ℚ (H → ℚ))
      ⟨0, Finset.mem_singleton_self 0⟩ ≫ (regularFactorizationAlgebra ℚ H (Fin 2)).toFunctor.map
        (homOfLE (Finset.subset_univ {0})) ≫ D = 𝟙 _ := by
    change Sigma.ι _ _ ≫ Sigma.desc _ ≫ Sigma.desc _ = _
    simp only [Fin.isValue, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
      Cofan.mk_ι_app, colimit.ι_desc]
  have hact (g' : ({0} : Finset (Fin 2)) → H × H) :
      Sigma.ι (fun _ : ({0} : Finset (Fin 2)) => CommAlgCat.of ℚ (H → ℚ))
        ⟨0, Finset.mem_singleton_self 0⟩ ≫
          ((regularFactorizationAlgebra ℚ H (Fin 2)).act {0} g').hom =
      (CommAlgCat.isoMk (regularAlgAut ℚ H (g' ⟨0, Finset.mem_singleton_self 0⟩))).hom ≫
        Sigma.ι (fun _ : ({0} : Finset (Fin 2)) => CommAlgCat.of ℚ (H → ℚ))
          ⟨0, Finset.mem_singleton_self 0⟩ := by
    change Sigma.ι _ _ ≫ (Sigma.mapIso fun y : ({0} : Finset (Fin 2)) =>
      CommAlgCat.isoMk (regularAlgAut ℚ H (g' y))).hom = _
    rw [Sigma.ι_mapIso_hom]
  have e := congrArg (fun φ => Sigma.ι (fun _ : ({0} : Finset (Fin 2)) =>
    CommAlgCat.of ℚ (H → ℚ)) ⟨0, Finset.mem_singleton_self 0⟩ ≫ φ ≫ D) key
  have e4 : (CommAlgCat.isoMk (regularAlgAut ℚ H (g ⟨0, Finset.mem_univ 0⟩))).hom ≫
      Sigma.ι (fun _ : ({0} : Finset (Fin 2)) => CommAlgCat.of ℚ (H → ℚ))
        ⟨0, Finset.mem_singleton_self 0⟩ ≫ (regularFactorizationAlgebra ℚ H (Fin 2)).toFunctor.map
          (homOfLE (Finset.subset_univ {0})) ≫ D = 𝟙 _ := by
    refine Eq.trans ?_ (e.symm.trans hD)
    refine ((reassoc_of% (hact fun x => g ⟨x, Finset.subset_univ _ x.2⟩))
      ((regularFactorizationAlgebra ℚ H (Fin 2)).toFunctor.map
        (homOfLE (Finset.subset_univ {0})) ≫ D)).symm.trans ?_
    erw [Category.assoc]
  rw [hD, Category.comp_id] at e4
  have e2 := congrArg (fun φ => φ.hom (Pi.single 1 1 : H → ℚ) a) e4
  simp only [regularAlgAut, regularBimodule, MonoidHom.coe_mk, OneHom.coe_mk, Prod.fst_inv,
    inv_inv, Prod.snd_inv, Fin.isValue, mul_one, inv_one, CommAlgCat.isoMk_hom,
    ConcreteCategory.hom_ofHom, AlgEquiv.coe_toAlgHom, AlgEquiv.ofLinearEquiv_apply,
    LinearEquiv.coe_ofLinearMap, LinearMap.funLeft_apply, inv_mul_cancel, Pi.single_eq_same,
    CommAlgCat.hom_id, AlgHom.coe_id, id_eq, ne_eq, ha, not_false_eq_true, Pi.single_eq_of_ne,
    one_ne_zero, g] at e2

/-- `ℚ` with `(g₁, g₂) ∈ ℚˣ × ℚˣ` acting by `g₁` (through the left factor only). -/
def leftScalar : Representation ℚ (ℚˣ × ℚˣ) ℚ where
  toFun g := (g.1 : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul, mul_comm]

/-- `ℚ` with `(g₁, g₂) ∈ ℚˣ × ℚˣ` acting by `g₂` (through the right factor only). -/
def rightScalar : Representation ℚ (ℚˣ × ℚˣ) ℚ where
  toFun g := (g.2 : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul, mul_comm]

/-- The middle `H` acts on the right factor of `V`, not the left: for `V` acted on through its
left factor only and `W` trivial, `V ⋆ W` is all of `V ⊗ W`.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolutionMiddle_leftScalar_trivial :
    (convolutionMiddle leftScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ)).invariants = ⊤ := by
  have key : ∀ h : ℚˣ, convolutionMiddle leftScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ) h =
      TensorProduct.map ((1 : ℚ) • LinearMap.id) LinearMap.id := fun _ => rfl
  exact eq_top_iff.2 fun v _ => (mem_invariants _ v).2 fun h => by
    rw [key, one_smul, TensorProduct.map_id, LinearMap.id_apply]

/-- The middle `H` acts at all: for `V = ℚ` acted on through its right factor by scalars and `W`
trivial, the middle `ℚˣ` acts by scalars on `V ⊗ W`, so `V ⋆ W = 0`.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolutionMiddle_rightScalar_trivial :
    (convolutionMiddle rightScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ)).invariants = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  have key : convolutionMiddle rightScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ) (Units.mk0 2 two_ne_zero) =
      TensorProduct.map ((2 : ℚ) • LinearMap.id) LinearMap.id := rfl
  have h2 := (mem_invariants _ v).1 hv (Units.mk0 2 two_ne_zero)
  rw [key, TensorProduct.map_smul_left, TensorProduct.map_id] at h2
  simpa [two_smul] using h2

/-- The outer `H × H` acts on the left factor of `V` (and the right factor of `W`): `(c, 1)` acts
on `leftScalar ⋆ trivial` by `c ⊗ 1`. Catches the outer factors swapped.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolution_leftScalar_trivial_apply (c : ℚˣ)
    (v : (convolutionMiddle leftScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ)).invariants) :
    (convolution leftScalar (trivial ℚ (ℚˣ × ℚˣ) ℚ) (c, 1) v : ℚ ⊗[ℚ] ℚ) =
      TensorProduct.map ((c : ℚ) • LinearMap.id) LinearMap.id (v : ℚ ⊗[ℚ] ℚ) :=
  rfl

/-- The unit of convolution (`H` finite): `R_H ⋆ W ≅ W`.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolution_regular_left (H : Type) [Group H] [Finite H] (W : Rep.{0} ℚ (H × H)) :
    Nonempty (((convolutionFunctor ℚ H).obj (Rep.of (regularBimodule ℚ H))).obj W ≅ W) :=
  ⟨convolutionLeftUnitor W⟩

/-- The unit of convolution (`H` finite): `W ⋆ R_H ≅ W`.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolution_regular_right (H : Type) [Group H] [Finite H] (W : Rep.{0} ℚ (H × H)) :
    Nonempty (((convolutionFunctor ℚ H).obj W).obj (Rep.of (regularBimodule ℚ H)) ≅ W) :=
  ⟨convolutionRightUnitor W⟩

/-- The value of the left unitor: `λ⁻¹ w = ∑ₓ δₓ ⊗ (x⁻¹, 1) · w`, read in `R_H ⊗ W` through the
inclusion of invariants. Catches a unitor that is not the canonical one (for instance `-λ`).
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolutionLeftUnitor_inv_apply (H : Type) [Group H] [Fintype H] [DecidableEq H]
    (W : Rep.{0} ℚ (H × H)) (w : W) :
    (convolutionMiddle (regularBimodule ℚ H) W.ρ).invariants.subtype
        ((convolutionLeftUnitor W).inv.hom w) =
      ∑ x : H, Pi.single x (1 : ℚ) ⊗ₜ[ℚ] W.ρ (x⁻¹, 1) w := by
  let i : Fintype H := Fintype.ofFinite H
  let d : DecidableEq H := fun a b => Classical.propDecidable (a = b)
  change (@Finset.sum H _ _ (@Finset.univ H i) fun x => (TensorProduct.mk ℚ (H → ℚ) W
    (@Pi.single H (fun _ => ℚ) _ d x 1)).comp (W.ρ (x⁻¹, 1))) w = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
  convert rfl

/-- The value of the right unitor: `ρ⁻¹ w = ∑ₓ (1, x) · w ⊗ δₓ`, read in `W ⊗ R_H` through the
inclusion of invariants. Catches a unitor that is not the canonical one (for instance `-ρ`).
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolutionRightUnitor_inv_apply (H : Type) [Group H] [Fintype H] [DecidableEq H]
    (W : Rep.{0} ℚ (H × H)) (w : W) :
    (convolutionMiddle W.ρ (regularBimodule ℚ H)).invariants.subtype
        ((convolutionRightUnitor W).inv.hom w) =
      ∑ x : H, W.ρ (1, x) w ⊗ₜ[ℚ] Pi.single x (1 : ℚ) := by
  let i : Fintype H := Fintype.ofFinite H
  let d : DecidableEq H := fun a b => Classical.propDecidable (a = b)
  change (@Finset.sum H _ _ (@Finset.univ H i) fun x => (TensorProduct.mk ℚ W (H → ℚ)).flip
    (@Pi.single H (fun _ => ℚ) _ d x 1) ∘ₗ W.ρ (1, x)) w = _
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  convert rfl

/-- The associator of convolution (`H` finite, `|H|` invertible): `(U ⋆ V) ⋆ W ≅ U ⋆ (V ⋆ W)`.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolution_assoc (H : Type) [Group H] [Fintype H] [Invertible (Fintype.card H : ℚ)]
    (U V W : Rep.{0} ℚ (H × H)) :
    Nonempty (((convolutionFunctor ℚ H).obj (((convolutionFunctor ℚ H).obj U).obj V)).obj W ≅
      ((convolutionFunctor ℚ H).obj U).obj (((convolutionFunctor ℚ H).obj V).obj W)) :=
  ⟨((convolutionAssociator.app U).app V).app W⟩

/-- The value of the associator: `x ∈ (U ⋆ V) ⋆ W ⊆ (U ⊗ V) ⊗ W` goes to `x` reassociated in
`U ⊗ (V ⊗ W)`, i.e. `(1 ⊗ ι)(α x) = assoc ((ι ⊗ 1) x)` with `ι` the inclusions of invariants.
Catches an associator that is not the canonical identification (for instance the negated one).
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
theorem convolutionAssociator_hom_apply (H : Type) [Group H] [Fintype H]
    [Invertible (Fintype.card H : ℚ)] (U V W : Rep.{0} ℚ (H × H))
    (x : ((convolutionFunctor ℚ H).obj (((convolutionFunctor ℚ H).obj U).obj V)).obj W) :
    TensorProduct.map LinearMap.id (convolutionMiddle V.ρ W.ρ).invariants.subtype
        ((convolutionMiddle U.ρ (((convolutionFunctor ℚ H).obj V).obj W).ρ).invariants.subtype
          ((((convolutionAssociator.app U).app V).app W).hom.hom x)) =
      _root_.TensorProduct.assoc ℚ U V W
        (TensorProduct.map (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id
          ((convolutionMiddle (((convolutionFunctor ℚ H).obj U).obj V).ρ W.ρ).invariants.subtype
            x)) := by
  change TensorProduct.map LinearMap.id (convolutionMiddle V.ρ W.ρ).invariants.subtype
      (TensorProduct.map LinearMap.id (LinearMap.codRestrict _
        (averageMap (convolutionMiddle V.ρ W.ρ)) (averageMap_invariant _))
        (_root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
          (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id x.1))) = _
  rw [TensorProduct.map_map, LinearMap.id_comp]
  change TensorProduct.map LinearMap.id (averageMap (convolutionMiddle V.ρ W.ρ))
      (_root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
        (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id x.1)) =
    _root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
      (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id x.1)
  have hx (h : H) : TensorProduct.map (convolution U.ρ V.ρ (1, h)) (W.ρ (h, 1)) x.1 = x.1 :=
    x.2 h
  generalize x.1 = y at hx ⊢
  have hone : U.ρ (1, 1) = LinearMap.id := by rw [← Prod.one_eq_mk, map_one]; rfl
  have hz (h : H) : TensorProduct.map LinearMap.id (TensorProduct.map (V.ρ (1, h)) (W.ρ (h, 1)))
      (_root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
        (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id y)) =
      _root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
        (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id y) := by
    rw [TensorProduct.map_map_assoc]
    congr 1
    have e : TensorProduct.map (TensorProduct.map LinearMap.id (V.ρ (1, h))) (W.ρ (h, 1)) ∘ₗ
        TensorProduct.map (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id =
        TensorProduct.map (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id ∘ₗ
          TensorProduct.map (convolution U.ρ V.ρ (1, h)) (W.ρ (h, 1)) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      congr 1
      refine LinearMap.ext fun a => ?_
      change TensorProduct.map LinearMap.id (V.ρ (1, h)) a.1 =
        TensorProduct.map (U.ρ (1, 1)) (V.ρ (1, h)) a.1
      rw [hone]
    exact (LinearMap.congr_fun e y).trans (congrArg _ (hx h))
  generalize _root_.TensorProduct.assoc ℚ U V W (TensorProduct.map
    (convolutionMiddle U.ρ V.ρ).invariants.subtype LinearMap.id y) = z at hz ⊢
  have hsum (s : H → V ⊗[ℚ] W →ₗ[ℚ] V ⊗[ℚ] W) : TensorProduct.map (LinearMap.id (M := U))
      (∑ h, s h) = ∑ h, TensorProduct.map LinearMap.id (s h) :=
    TensorProduct.ext' fun u y => by simp only [TensorProduct.map_tmul, LinearMap.sum_apply,
      LinearMap.id_apply, TensorProduct.tmul_sum]
  simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_of,
    TensorProduct.map_smul_right, hsum, LinearMap.smul_apply, LinearMap.sum_apply]
  have hz' : ⅟(Fintype.card H : ℚ) • ∑ _h : H, z = z := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      invOf_mul_self, one_smul]
  conv_rhs => rw [← hz']
  congr 1
  exact Finset.sum_congr rfl fun h _ => hz h

end Representation.Sanity

namespace Rep.Sanity

open ComplementaryLemmas ComplementaryLemmas.RanConvolution

/-- Degenerate case `Ran(X) = pt`, `res = id`: the identity is a left adjoint that respects tensor
products.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem toRan_id (G : Type) [Group G] :
    Nonempty (Rep.ToRan ℚ G (Rep.{0} ℚ G) (𝟭 _)) :=
  ⟨{ functor := 𝟭 _, adj := Adjunction.id }⟩

/-- The representations over the Ran space of a discrete set `P`, with convolution along unions of
finite subsets: a representation placed at the point `x` is left adjoint to restriction to `x`, and
respects products.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem toRan_discrete (G P : Type) [Group G] [DecidableEq P] (x : P) :
    Nonempty (Rep.ToRan ℚ G (Family P ℚ G) (value ℚ G x)) :=
  ⟨{ functor := place ℚ G x, adj := placeAdj ℚ G x }⟩

/-- Over two points convolution has no unit, so a functor into a monoidal category would not do.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem not_exists_unit_bool (G : Type) [Group G] :
    ¬ ∃ E : Family Bool ℚ G, ∀ V : Family Bool ℚ G,
      Nonempty ((SemigroupCategory.tensor (C := Family Bool ℚ G)).obj (E, V) ≅ V) :=
  not_exists_unit Bool.false_ne_true

/-- The functor is left (not right) adjoint to restriction: `Hom(F V, c) ≃ Hom(V, res c)`.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem toRan_homEquiv {G : Type} [Group G] {C : Type 1} [Category.{0} C] [SemigroupCategory C]
    {res : C ⥤ Rep.{0} ℚ G} (D : Rep.ToRan ℚ G C res) (V : Rep.{0} ℚ G) (c : C) :
    Nonempty ((D.functor.obj V ⟶ c) ≃ (V ⟶ res.obj c)) :=
  ⟨D.adj.homEquiv V c⟩

/-- The functor respects products: `F(V) ⋆ F(W) ≅ F(V ⊗ W)`.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem toRan_tensor {G : Type} [Group G] {C : Type 1} [Category.{0} C] [SemigroupCategory C]
    {res : C ⥤ Rep.{0} ℚ G} (D : Rep.ToRan ℚ G C res) (V W : Rep.{0} ℚ G) :
    Nonempty (SemigroupCategory.tensor.obj (D.functor.obj V, D.functor.obj W) ≅
      D.functor.obj (V ⊗ W)) := by
  have := D.monoidal
  exact ⟨(SemigroupFunctor.tensorIso (F := D.functor)).app (V, W)⟩

/-- Uniqueness: two left adjoints of the same restriction `res` have isomorphic functors.
Catches a structure that does not pin the functor (no adjunction, or one in the wrong direction).
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
theorem toRan_functor_unique {G : Type} [Group G] {C : Type 1} [Category.{0} C]
    [SemigroupCategory C] {res : C ⥤ Rep.{0} ℚ G} (D D' : Rep.ToRan ℚ G C res) :
    Nonempty (D.functor ≅ D'.functor) :=
  ⟨D.adj.leftAdjointUniq D'.adj⟩

end Rep.Sanity
