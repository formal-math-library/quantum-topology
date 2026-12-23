/-
Multiplicities and dimensions for the induction to the Drinfeld centre.
-/
import Canon.Lemmas.Center.Induction
import Canon.Lemmas.Semisimple.SplitProj
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.DrinfeldCenter

/-!
# Multiplicities and dimensions for the induction to the Drinfeld centre

In the setting of `Canon.Lemmas.Center.Induction`, with the additive and linear structure of
the centre of `Canon.TensorCat.DrinfeldCenter`:

* `inductionHomLinearEquiv`: the adjunction `(induction X' V h ⟶ Y) ≃ (V ⟶ Y.1)` is linear, so
  the two spaces have the same dimension (`finrank_induction_hom`);
* `exists_induction_hom_ne_zero`: every nonzero object of the centre receives a nonzero
  morphism from the induction of a member of the family;
* `cyclic_indObj`: a cyclic additive function on endomorphisms (a trace) takes an endomorphism
  of `⨁ᵢ X' i ⊗ V ⊗ X i` to the sum of its values on the diagonal blocks, and
  `cyclic_id_indObj_mul`: the dimension of the induced object is
  `d(V) · ∑ᵢ d(X' i) d(X i)` for a multiplicative trace;
* `sum_sq_cyclic_id_center`: if the inductions of the members of the family decompose over a
  finite split family `Y` of objects of the centre, then `∑ₐ d(Yₐ)² = (∑ᵢ d(Xᵢ)²)²`;
* `sum_mul_sq_cyclic_id_center`: the same count with scalars `t a` on the `Y a`:
  `∑ₐ t a · d(Yₐ)² = ∑ᵢ d(Xᵢ) · τ (th i)` for endomorphisms `th i` of the inductions acting by
  `t a` on the summands of type `Y a`.

The trace is an arbitrary family of maps `τ B : (B ⟶ B) → k` which is additive and cyclic; its
value on an identity is the dimension.

## The split simple objects of the centre

Suppose that in the centre a nonzero morphism between objects with scalar endomorphisms is an
isomorphism and every object is a finite direct sum of nonzero objects with scalar
endomorphisms. Then:

* `exists_isSplitSemisimple_center`: the centre has a finite split semisimple family `Y` of
  nonzero objects. The members are summands of the inductions of the `X i`, because every
  nonzero object of the centre receives a nonzero morphism from one of these inductions.
* `sum_sq_cyclic_id_center_of_isSplitSemisimple`: for every such family and every
  multiplicative trace, `∑ₐ d(Yₐ)² = (∑ᵢ d(Xᵢ)²)²`.

## Spherical categories

For a rigid linear spherical category with finite biproducts whose unit object has scalar
endomorphisms, `sum_sq_scalarDim_center` is the equality `dim Z(C) = (dim C)²` for the scalar
dimensions `PivotalCategoryB.scalarDim k` of the underlying objects, and
`sum_mul_sq_scalarDim_center` is the same count weighted by scalars `t a` on the `Y a`, as
needed for Gauss sums.

## Mates of the inclusions and projections in a pivotal category

In a pivotal category, with `X' i = (X i)ᘁ`, the summand `Xⱼᘁ ⊗ V ⊗ Xⱼ` has the two-sided dual
`(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` (tensor products of the pivotal pairings), and for this dual and the pivotal
dual of `⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` the two mates of the inclusions and of the projections agree
(`matesAgree_inj`, `matesAgree_prj`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]

section Linear

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X) [RigidCategory C]

/-- The adjunction between induction and the forgetful functor, as a linear equivalence. -/
noncomputable def inductionHomLinearEquiv {V : C} [HasBiproduct (summand X X' V)]
    (Y : Center C) : (induction X' V h ⟶ Y) ≃ₗ[k] (V ⟶ Y.1) where
  toFun Ψ := inductionUnit X' V h ≫ Ψ.f
  invFun Φ := inductionDesc X' h Y Φ
  map_add' Ψ Ψ' :=
    (congrArg (inductionUnit X' V h ≫ ·) (TensorCat.center_add_f Ψ Ψ')).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' r Ψ :=
    (congrArg (inductionUnit X' V h ≫ ·) (TensorCat.center_smul_f k r Ψ)).trans
      (Linear.comp_smul _ _ _ _ _ _)
  left_inv := (inductionHomEquiv X' h Y).left_inv
  right_inv := (inductionHomEquiv X' h Y).right_inv

/-- Morphisms in the centre out of the induction of `V` and morphisms out of `V` form spaces of
the same dimension. -/
theorem finrank_induction_hom {V : C} [HasBiproduct (summand X X' V)] (Y : Center C) :
    Module.finrank k (induction X' V h ⟶ Y) = Module.finrank k (V ⟶ Y.1) :=
  (inductionHomLinearEquiv X' h Y).finrank_eq

/-- Every object of the centre whose underlying object is not zero receives a morphism with
nonzero underlying morphism from the induction of a member of the family. -/
theorem exists_induction_hom_ne_zero [∀ i, HasBiproduct (summand X X' (X i))] (Y : Center C)
    (hY : 𝟙 Y.1 ≠ 0) : ∃ (i : ι) (Ψ : induction X' (X i) h ⟶ Y), Ψ.f ≠ 0 := by
  obtain ⟨T, b⟩ := Y
  change 𝟙 T ≠ 0 at hY
  obtain ⟨D⟩ := h.decomp T
  by_contra hcon
  apply hY
  rw [← D.total]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : inductionUnit X' (X (D.idx j)) h ≫ (inductionDesc X' h ⟨T, b⟩ (D.ι j)).f = D.ι j :=
    (inductionHomEquiv X' h ⟨T, b⟩).right_inv (D.ι j)
  have e0 : (inductionDesc X' h ⟨T, b⟩ (D.ι j)).f = 0 :=
    not_not.mp fun hne => hcon ⟨D.idx j, inductionDesc X' h ⟨T, b⟩ (D.ι j), hne⟩
  have e1 : D.ι j = 0 := e.symm.trans ((congrArg _ e0).trans comp_zero)
  rw [e1, comp_zero]

end Linear

section Trace

variable {ι : Type w} [Fintype ι] (X X' : ι → C) (V : C) [HasBiproduct (summand X X' V)]
variable {M : Type*} [AddCommMonoid M] (τ : ∀ B : C, (B ⟶ B) → M)

omit [MonoidalPreadditive C] in
/-- A cyclic additive function on endomorphisms takes an endomorphism of `⨁ᵢ X' i ⊗ V ⊗ X i` to
the sum of its values on the diagonal blocks. -/
theorem cyclic_indObj (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (f : indObj X X' V ⟶ indObj X X' V) :
    τ (indObj X X' V) f = ∑ i, τ (X' i ⊗ V ⊗ X i) (inj X X' V i ≫ f ≫ prj X X' V i) := by
  have hsum : ∀ (s : Finset ι) (g : ι → (indObj X X' V ⟶ indObj X X' V)),
      τ (indObj X X' V) (∑ j ∈ s, g j) = ∑ j ∈ s, τ (indObj X X' V) (g j) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have e : f = ∑ i, (f ≫ prj X X' V i) ≫ inj X X' V i := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, prj_inj_total, Category.comp_id]
  calc τ (indObj X X' V) f = τ (indObj X X' V) (∑ i, (f ≫ prj X X' V i) ≫ inj X X' V i) := by
        rw [← e]
    _ = ∑ i, τ (indObj X X' V) ((f ≫ prj X X' V i) ≫ inj X X' V i) := hsum _ _
    _ = _ := Finset.sum_congr rfl fun i _ => hcyc _ _ _ _

omit [MonoidalPreadditive C] in
/-- A cyclic additive function on endomorphisms takes the identity of `⨁ᵢ X' i ⊗ V ⊗ X i` to the
sum of its values on the identities of the summands. -/
theorem cyclic_id_indObj (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f)) :
    τ (indObj X X' V) (𝟙 _) = ∑ i, τ (X' i ⊗ V ⊗ X i) (𝟙 _) := by
  rw [cyclic_indObj X X' V τ hzero hadd hcyc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.id_comp, biproduct.ι_π_self]

omit [MonoidalPreadditive C] in
/-- **Dimension of the induced object.** For a cyclic additive function `τ` with values in a
commutative semiring which is multiplicative on identities of tensor products, the dimension
of `⨁ᵢ X' i ⊗ V ⊗ X i` is the dimension of `V` times `∑ᵢ d(X' i) d(X i)`. -/
theorem cyclic_id_indObj_mul {R : Type*} [CommSemiring R] (τ : ∀ B : C, (B ⟶ B) → R)
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B')) :
    τ (indObj X X' V) (𝟙 _) = τ V (𝟙 V) * ∑ i, τ (X' i) (𝟙 _) * τ (X i) (𝟙 _) := by
  rw [cyclic_id_indObj X X' V τ hzero hadd hcyc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul, hmul]
  ring

end Trace

section Forget

/-- The forgetful image of a decomposition in the centre: a decomposition of the underlying
object over the underlying objects of the family. -/
def decompositionForget {A : Type*} {Y : A → Center C} {Z : Center C} (E : Decomposition Y Z) :
    Decomposition (fun a => (Y a).1) Z.1 where
  n := E.n
  idx := E.idx
  ι s := (E.ι s).f
  π s := (E.π s).f
  ι_π s := congrArg Center.Hom.f (E.ι_π s)
  ι_π_ne s s' hs :=
    (congrArg Center.Hom.f (E.ι_π_ne s s' hs)).trans (TensorCat.center_zero_f _ _)
  total :=
    (TensorCat.center_sum_f Finset.univ fun s => E.π s ≫ E.ι s).symm.trans
      (congrArg Center.Hom.f E.total)

end Forget

section Count

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable [∀ i, HasBiproduct (summand X X' (X i))] (h : IsSplitSemisimple k X) [RigidCategory C]
variable {A : Type*} [Fintype A] (Y : A → Center C) (τ : ∀ B : C, (B ⟶ B) → k)

/-- The dimension of the induction of a member of the family, as a sum over a finite split
family `Y` of objects of the centre over which it decomposes: the multiplicity of `Y a` is
`dim (X i ⟶ (Y a).1)`. -/
theorem cyclic_id_induction_eq_sum (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (i : ι) (E : Decomposition Y (induction X' (X i) h)) :
    τ (indObj X X' (X i)) (𝟙 _) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := by
  have key := E.cyclic_id_eq_sum_finrank_to_smul oY hsY hY0
    (fun (B : Center C) (f : B ⟶ B) => τ B.1 f.f)
    (fun B => (congrArg (τ B.1) (TensorCat.center_zero_f B B)).trans (hzero B.1))
    (fun B f g => (congrArg (τ B.1) (TensorCat.center_add_f f g)).trans (hadd B.1 f.f g.f))
    (fun B B' f g => hcyc B.1 B'.1 f.f g.f)
  rw [show τ (indObj X X' (X i)) (𝟙 _) = τ (induction X' (X i) h).1 (Center.Hom.f (𝟙 (induction X' (X i) h)))
    from rfl, key]
  exact Finset.sum_congr rfl fun a _ => by
    rw [finrank_induction_hom X' h (Y a)]
    rfl

/-- **Dimension of the centre.** Let `X` be a finite split semisimple family of a rigid linear
monoidal category, and let `Y` be a finite Hom-orthogonal family of nonzero objects of the
centre with scalar endomorphisms over which the induction of every `X i` decomposes. Let `τ` be
a cyclic additive function on endomorphisms which is multiplicative on identities of tensor
products and takes the same value on the identities of `X i` and of its dual. Then the sum of
the squares of the dimensions of the `Y a` is the square of the sum of the squares of the
dimensions of the `X i`. -/
theorem sum_sq_cyclic_id_center (h0 : ∀ i, 𝟙 (X i) ≠ 0) (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hdY : ∀ i, Nonempty (Decomposition Y (induction X' (X i) h)))
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B'))
    (hdual : ∀ i, τ (X' i) (𝟙 _) = τ (X i) (𝟙 _)) :
    ∑ a, τ (Y a).1 (𝟙 _) ^ 2 = (∑ i, τ (X i) (𝟙 _) ^ 2) ^ 2 := by
  have step1 : ∀ a, τ (Y a).1 (𝟙 _) =
      ∑ i, Module.finrank k (X i ⟶ (Y a).1) • τ (X i) (𝟙 _) := fun a =>
    (h.decomp (Y a).1).some.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0 τ hzero hadd hcyc
  have step2 : ∀ i, τ (indObj X X' (X i)) (𝟙 _) =
      τ (X i) (𝟙 _) * ∑ j, τ (X j) (𝟙 _) ^ 2 := by
    intro i
    rw [cyclic_id_indObj_mul X X' (X i) τ hzero hadd hcyc hmul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hdual, sq]
  have step3 : ∀ i, τ (indObj X X' (X i)) (𝟙 _) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := fun i =>
    cyclic_id_induction_eq_sum X' h Y τ oY hsY hY0 hzero hadd hcyc i (hdY i).some
  calc ∑ a, τ (Y a).1 (𝟙 _) ^ 2
      = ∑ a, ∑ i, τ (X i) (𝟙 _) *
          (Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq]
        nth_rewrite 1 [step1 a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [nsmul_eq_mul]
        ring
    _ = ∑ i, τ (X i) (𝟙 _) *
          ∑ a, Module.finrank k (X i ⟶ (Y a).1) • τ (Y a).1 (𝟙 _) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, τ (X i) (𝟙 _) * (τ (X i) (𝟙 _) * ∑ j, τ (X j) (𝟙 _) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← step3 i, step2 i]
    _ = _ := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **Twisted dimension count.** In the setting of `sum_sq_cyclic_id_center`, let `τ` moreover
be linear, and let `th i` be an endomorphism of the induction of `X i` which acts on every
summand of type `Y a` of every decomposition by the scalar `t a`. Then
`∑ₐ t a · d(Yₐ)² = ∑ᵢ d(Xᵢ) · τ (th i)`. -/
theorem sum_mul_sq_cyclic_id_center (h0 : ∀ i, 𝟙 (X i) ≠ 0) (oY : HomOrthogonal Y)
    (hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a)) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0)
    (hdY : ∀ i, Nonempty (Decomposition Y (induction X' (X i) h)))
    (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hsmul : ∀ (B : C) (c : k) (f : B ⟶ B), τ B (c • f) = c * τ B f)
    (t : A → k) (th : ∀ i, indObj X X' (X i) ⟶ indObj X X' (X i))
    (hth : ∀ i (E : Decomposition Y (induction X' (X i) h)) (s : Fin E.n),
      (E.ι s).f ≫ th i ≫ (E.π s).f = t (E.idx s) • 𝟙 (Y (E.idx s)).1) :
    ∑ a, t a * τ (Y a).1 (𝟙 _) ^ 2 =
      ∑ i, τ (X i) (𝟙 _) * τ (indObj X X' (X i)) (th i) := by
  have step1 : ∀ a, τ (Y a).1 (𝟙 _) =
      ∑ i, Module.finrank k (X i ⟶ (Y a).1) • τ (X i) (𝟙 _) := fun a =>
    (h.decomp (Y a).1).some.cyclic_id_eq_sum_finrank_smul h.orth h.scalar h0 τ hzero hadd hcyc
  have step3 : ∀ i, τ (indObj X X' (X i)) (th i) =
      ∑ a, Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _)) := by
    intro i
    obtain ⟨E⟩ := hdY i
    have e1 : τ (indObj X X' (X i)) (th i) =
        ∑ s, τ (Y (E.idx s)).1 ((E.ι s).f ≫ th i ≫ (E.π s).f) :=
      (decompositionForget E).cyclic_eq_sum τ hzero hadd hcyc (th i)
    have e2 : ∑ s, t (E.idx s) * τ (Y (E.idx s)).1 (𝟙 _) =
        ∑ a, Module.finrank k (Y a ⟶ induction X' (X i) h) • (t a * τ (Y a).1 (𝟙 _)) :=
      E.sum_idx oY hsY hY0 fun a => t a * τ (Y a).1 (𝟙 _)
    rw [e1, Finset.sum_congr rfl fun s _ => by rw [hth i E s, hsmul], e2]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← E.finrank_hom_comm oY hsY hY0 a, finrank_induction_hom X' h (Y a)]
  calc ∑ a, t a * τ (Y a).1 (𝟙 _) ^ 2
      = ∑ a, ∑ i, τ (X i) (𝟙 _) *
          (Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq]
        nth_rewrite 1 [step1 a]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [nsmul_eq_mul]
        ring
    _ = ∑ i, τ (X i) (𝟙 _) *
          ∑ a, Module.finrank k (X i ⟶ (Y a).1) • (t a * τ (Y a).1 (𝟙 _)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [← step3 i]

end Count

section Simples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable [∀ i, HasBiproduct (summand X X' (X i))] (h : IsSplitSemisimple k X) [RigidCategory C]

/-- Every nonzero object of the centre receives a nonzero morphism from the induction of a
member of the family. -/
theorem exists_induction_hom_ne_zero' (A : Center C) (hA : 𝟙 A ≠ 0) :
    ∃ (i : ι) (Ψ : induction X' (X i) h ⟶ A), Ψ ≠ 0 := by
  have hA' : 𝟙 A.1 ≠ 0 := fun h0 =>
    hA (Center.Hom.ext (h0.trans (TensorCat.center_zero_f A A).symm))
  obtain ⟨i, Ψ, hΨ⟩ := exists_induction_hom_ne_zero X' h A hA'
  exact ⟨i, Ψ, fun h0 =>
    hΨ ((congrArg Center.Hom.f h0).trans (TensorCat.center_zero_f _ _))⟩

include X' h in
/-- **Finiteness of the centre.** If in the centre a nonzero morphism between objects with
scalar endomorphisms is an isomorphism and every object is a finite direct sum of nonzero
objects with scalar endomorphisms, then there are finitely many objects with scalar
endomorphisms such that every nonzero object with scalar endomorphisms is isomorphic to one of
them. -/
theorem exists_finite_family_center
    (hschur : ∀ S T : Center C, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ Z : Center C, ∃ (n : ℕ) (S : Fin n → Center C) (ι : ∀ s, S s ⟶ Z)
      (π : ∀ s, Z ⟶ S s), (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧
        (∀ s, 𝟙 (S s) ≠ 0) ∧ (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧
        ∑ s, π s ≫ ι s = 𝟙 Z) :
    ∃ (m : ℕ) (R : Fin m → Center C), (∀ j, ∀ f : R j ⟶ R j, ∃ c : k, f = c • 𝟙 (R j)) ∧
      ∀ A : Center C, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 →
        ∃ j, Nonempty (A ≅ R j) :=
  exists_finite_family_of_generators hschur hdec (fun i => induction X' (X i) h)
    fun A _ hA => exists_induction_hom_ne_zero' X' h A hA

include X' h in
/-- **A finite split semisimple family of the centre.** If in the centre a nonzero morphism
between objects with scalar endomorphisms is an isomorphism and every object is a finite
direct sum of nonzero objects with scalar endomorphisms, then the centre has a finite split
semisimple family of nonzero objects. -/
theorem exists_isSplitSemisimple_center
    (hschur : ∀ S T : Center C, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ Z : Center C, ∃ (n : ℕ) (S : Fin n → Center C) (ι : ∀ s, S s ⟶ Z)
      (π : ∀ s, Z ⟶ S s), (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧
        (∀ s, 𝟙 (S s) ≠ 0) ∧ (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧
        ∑ s, π s ≫ ι s = 𝟙 Z) :
    ∃ (m : ℕ) (Y : Fin m → Center C), IsSplitSemisimple k Y ∧ ∀ a, 𝟙 (Y a) ≠ 0 := by
  obtain ⟨m, Y, o, hs, h0, hd⟩ := exists_split_family_of_generators hschur hdec
    (fun i => induction X' (X i) h) fun A _ hA => exists_induction_hom_ne_zero' X' h A hA
  exact ⟨m, Y, ⟨o, hs, hd⟩, h0⟩

include h in
/-- **Dimension of the centre.** Let `Y` be a finite split semisimple family of nonzero objects
of the centre and `τ` a cyclic additive function on endomorphisms of `C` which is
multiplicative on identities of tensor products and takes the same value on the identities of
`X i` and of its dual. Then the sum of the squares of the dimensions of the `Y a` is the square
of the sum of the squares of the dimensions of the `X i`. -/
theorem sum_sq_cyclic_id_center_of_isSplitSemisimple (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (τ : ∀ B : C, (B ⟶ B) → k) (hzero : ∀ B : C, τ B 0 = 0)
    (hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g)
    (hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f))
    (hmul : ∀ B B' : C, τ (B ⊗ B') (𝟙 _) = τ B (𝟙 B) * τ B' (𝟙 B'))
    (hdual : ∀ i, τ (X' i) (𝟙 _) = τ (X i) (𝟙 _)) :
    ∑ a, τ (Y a).1 (𝟙 _) ^ 2 = (∑ i, τ (X i) (𝟙 _) ^ 2) ^ 2 :=
  sum_sq_cyclic_id_center X' h Y τ h0 hY.orth hY.scalar hY0 (fun _ => hY.decomp _) hzero hadd
    hcyc hmul hdual

end Simples

section ScalarDim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
variable [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [HasFiniteBiproducts C]

/-- **Dimension of the centre of a spherical category.** The sum of the squares of the scalar
dimensions of a finite split semisimple family of the centre is the square of the sum of the
squares of the scalar dimensions of a finite split semisimple family of the category. -/
theorem sum_sq_scalarDim_center (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {ι : Type w} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) :
    ∑ a, PivotalCategoryB.scalarDim k (Y a).1 ^ 2 =
      (∑ i, PivotalCategoryB.scalarDim k (X i) ^ 2) ^ 2 :=
  sum_sq_cyclic_id_center_of_isSplitSemisimple (fun i => ((X i)ᘁ : C)) h h0 Y hY hY0
    (fun _ f => PivotalCategoryB.scalarTrace k f) (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
    (fun B B' => PivotalCategoryB.scalarDim_tensor k hunit B B')
    (fun i => PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit (X i))

omit [IsSpherical C] in
/-- **Twisted dimension count in a pivotal category.** Let `th i` be an endomorphism of the
induction of `X i` which acts on every summand of type `Y a` of every decomposition by the
scalar `t a`. Then `∑ₐ t a · d(Yₐ)² = ∑ᵢ d(Xᵢ) · tr (th i)`, with scalar dimensions and scalar
traces. -/
theorem sum_mul_sq_scalarDim_center (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {ι : Type w} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {A : Type*} [Fintype A] (Y : A → Center C) (hY : IsSplitSemisimple k Y)
    (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (t : A → k)
    (th : ∀ i, indObj X (fun i => ((X i)ᘁ : C)) (X i) ⟶ indObj X (fun i => ((X i)ᘁ : C)) (X i))
    (hth : ∀ i (E : Decomposition Y (induction (fun i => ((X i)ᘁ : C)) (X i) h)) (s : Fin E.n),
      (E.ι s).f ≫ th i ≫ (E.π s).f = t (E.idx s) • 𝟙 (Y (E.idx s)).1) :
    ∑ a, t a * PivotalCategoryB.scalarDim k (Y a).1 ^ 2 =
      ∑ i, PivotalCategoryB.scalarDim k (X i) * PivotalCategoryB.scalarTrace k (th i) :=
  sum_mul_sq_cyclic_id_center (fun i => ((X i)ᘁ : C)) h Y
    (fun _ f => PivotalCategoryB.scalarTrace k f) h0 hY.orth hY.scalar hY0
    (fun _ => hY.decomp _) (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
    (fun _ c f => PivotalCategoryB.scalarTrace_smul k hunit c f) t th hth

end ScalarDim

section PivotalMates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [RightRigidCategory C] [PivotalCategoryB C]
variable {ι : Type w} (X : ι → C) (V : C)

attribute [local instance] PivotalCategoryB.leftDualPairing

omit [Preadditive C] in
/-- In a pivotal category, the two-sided dual `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` of the summand
`Xⱼᘁ ⊗ V ⊗ Xⱼ`, with the tensor products of the pivotal pairings, is compatible with the
pivotal structure. -/
theorem matesAgree_id_summand (j : ι) :
    MatesAgree ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j) ((X j)ᘁ ⊗ V ⊗ X j)
      (((X j)ᘁ ⊗ V ⊗ X j)ᘁ : C) (𝟙 _) :=
  PivotalCategoryB.matesAgree_id_tensor (PivotalCategoryB.matesAgree_id_rightDual (X j))
    (PivotalCategoryB.matesAgree_id_tensor (matesAgree_id V (Vᘁ : C))
      (matesAgree_id (X j) ((X j)ᘁ : C)))

variable [HasBiproduct (summand X (fun i => ((X i)ᘁ : C)) V)]

/-- In a pivotal category, the two mates of the inclusion of a summand into
`⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` agree, the dual of the summand `Xⱼᘁ ⊗ V ⊗ Xⱼ` being `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` with
the tensor products of the pivotal pairings. -/
theorem matesAgree_inj (j : ι) :
    MatesAgree ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j)
      (indObj X (fun i => ((X i)ᘁ : C)) V) ((indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      (inj X (fun i => ((X i)ᘁ : C)) V j) :=
  PivotalCategoryB.matesAgree_of_matesAgree_id (matesAgree_id_summand X V j)
    (matesAgree_id _ _) _

/-- In a pivotal category, the two mates of the projection of `⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` to a summand
agree, the dual of the summand `Xⱼᘁ ⊗ V ⊗ Xⱼ` being `(Xⱼᘁ ⊗ Vᘁ) ⊗ Xⱼ` with the tensor products
of the pivotal pairings. -/
theorem matesAgree_prj (j : ι) :
    MatesAgree (indObj X (fun i => ((X i)ᘁ : C)) V) ((indObj X (fun i => ((X i)ᘁ : C)) V)ᘁ : C)
      ((X j)ᘁ ⊗ V ⊗ X j) (((X j)ᘁ ⊗ (Vᘁ : C)) ⊗ X j)
      (prj X (fun i => ((X i)ᘁ : C)) V j) :=
  PivotalCategoryB.matesAgree_of_matesAgree_id (matesAgree_id _ _)
    (matesAgree_id_summand X V j) _

end PivotalMates

end CenterInduction
