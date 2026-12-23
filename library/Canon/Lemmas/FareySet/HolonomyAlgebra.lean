import Canon.Lemmas.FareySet.Holonomy
import Mathlib.Algebra.Algebra.Equiv

/-!
# Holonomy of diagonal exchanges for families of algebras

Suppose that every ideal triangulation `T` of a Farey set carries an algebra `A T` over a
commutative semiring `R`, every diagonal exchange from `T` to `T'` a homomorphism
`F T T' i : A T' →ₐ[R] A T`, and every re-indexing a homomorphism `P T T' α : A T' →ₐ[R] A T`.
This file restates the extension theorem `FareySet.IdealTriangulation.existsUnique_holonomy` for
such data: if the homomorphisms satisfy the relations `AlgFlipRelations`, they extend in
exactly one way to a family of isomorphisms of algebras `Φ T T' : A T' ≃ₐ[R] A T` between the
algebras of any two triangulations, compatible with composition.

The relations pass to a second family of algebras `A' T` that embeds in the first by injective
homomorphisms commuting with the homomorphisms of the diagonal exchanges and of the
re-indexings (`AlgFlipRelations.of_injective`).

## Main definitions and results

* `FareySet.IdealTriangulation.AlgFlipRelations`: the relations.
* `FareySet.IdealTriangulation.AlgFlipRelations.of_injective`: the relations pass to embedded
  families.
* `FareySet.IdealTriangulation.AlgFlipRelations.existsUnique_family`: the extension theorem.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

universe u₁ u₂ u₃ u v

variable {S : Type*} [TopologicalSpace S] {G : Type u₁} {C : Type u₂} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type u₃}

variable [DecidableEq ι] {R : Type u} [CommSemiring R]

/-- The relations between homomorphisms of algebras `F T T' i : A T' →ₐ[R] A T` attached to the
diagonal exchanges and `P T T' α : A T' →ₐ[R] A T` attached to the re-indexings of ideal
triangulations: the re-indexing by the identity is the identity and the re-indexing
homomorphisms compose; a diagonal exchange and the diagonal exchange back are inverse to each
other; diagonal exchanges commute with re-indexing; diagonal exchanges in two distant edges
commute; and around a pentagon cut by lifts of the edges `i` and `k`, the diagonal exchanges in
`k`, `i` followed by the transposition of `i` and `k` agree with the diagonal exchanges in `i`,
`k`, `i`. -/
structure AlgFlipRelations (R : Type u) [CommSemiring R]
    (A : IdealTriangulation G p cusp ι → Type v) [∀ T, Semiring (A T)] [∀ T, Algebra R (A T)]
    (F : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (A T' →ₐ[R] A T))
    (P : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
      (A T' →ₐ[R] A T)) : Prop where
  /-- The re-indexing by the identity is the identity. -/
  reindex_one : ∀ (T : IdealTriangulation G p cusp ι) (h : T = T.reindex 1),
    P T T 1 h = AlgHom.id R (A T)
  /-- The re-indexing homomorphisms compose. -/
  reindex_comp : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι)
    (h : T' = T.reindex α) (h' : T'' = T'.reindex β) (h'' : T'' = T.reindex (α * β)),
    (P T T' α h).comp (P T' T'' β h') = P T T'' (α * β) h''
  /-- A diagonal exchange and the diagonal exchange back are inverse to each other. -/
  flip_symm : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
    (h' : T'.IsFlip T i), (F T T' i h).comp (F T' T i h') = AlgHom.id R (A T)
  /-- Diagonal exchanges commute with re-indexing. -/
  flip_reindex : ∀ (T T' U U' : IdealTriangulation G p cusp ι) (i : ι) (α : Equiv.Perm ι)
    (h : T.IsFlip T' i) (hU : U = T.reindex α) (hU' : U' = T'.reindex α)
    (h' : U.IsFlip U' (α.symm i)),
    (P T U α hU).comp (F U U' (α.symm i) h') = (F T T' i h).comp (P T' U' α hU')
  /-- Diagonal exchanges in two distant edges commute. -/
  flip_distant : ∀ (T T₁ T₂ T₁₂ : IdealTriangulation G p cusp ι) (i k : ι) (h₁ : T.IsFlip T₁ k)
    (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip T₁₂ i) (h₂₁ : T₂.IsFlip T₁₂ k), k ≠ i →
    T.Distant i k → (F T T₁ k h₁).comp (F T₁ T₁₂ i h₁₂) = (F T T₂ i h₂).comp (F T₂ T₁₂ k h₂₁)
  /-- The pentagon relation. -/
  flip_pentagon : ∀ (T T₁ T₂ T₂₁ U U' : IdealTriangulation G p cusp ι) (i k : ι)
    (p₁ p₂ p₃ p₄ p₅ : C) (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip U i)
    (h₂₁ : T₂.IsFlip T₂₁ k) (hU : U' = U.reindex (Equiv.swap i k)) (h₃ : T₂₁.IsFlip U' i),
    k ≠ i → T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅ →
    (F T T₁ k h₁).comp ((F T₁ U i h₁₂).comp (P U U' (Equiv.swap i k) hU)) =
      (F T T₂ i h₂).comp ((F T₂ T₂₁ k h₂₁).comp (F T₂₁ U' i h₃))

omit [DecidableEq ι] [IsFareyAction G C] in
/-- If `T'` is the re-indexing of `T` by `α`, then `T` is the re-indexing of `T'` by the inverse
of `α`. -/
theorem eq_reindex_inv_of_eq_reindex {T T' : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι}
    (h : T' = T.reindex α) : T = T'.reindex α⁻¹ := by
  rw [h, reindex_reindex, mul_inv_cancel, reindex_one]

namespace AlgFlipRelations

variable {A : IdealTriangulation G p cusp ι → Type v} [∀ T, Semiring (A T)] [∀ T, Algebra R (A T)]
  {F : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (A T' →ₐ[R] A T)}
  {P : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
    (A T' →ₐ[R] A T)}

omit [IsFareyAction G C] in
/-- The relations pass to a family of algebras that embeds in a family satisfying them, by
injective homomorphisms that commute with the homomorphisms of the diagonal exchanges and of the
re-indexings. -/
theorem of_injective {A' : IdealTriangulation G p cusp ι → Type v} [∀ T, Semiring (A' T)]
    [∀ T, Algebra R (A' T)]
    {F' : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (A' T' →ₐ[R] A' T)}
    {P' : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
      (A' T' →ₐ[R] A' T)}
    (hR : AlgFlipRelations R A F P) (j : ∀ T, A' T →ₐ[R] A T)
    (hj : ∀ T, Function.Injective (j T))
    (hF : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i) (x : A' T'),
      j T (F' T T' i h x) = F T T' i h (j T' x))
    (hP : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : T' = T.reindex α)
      (x : A' T'), j T (P' T T' α h x) = P T T' α h (j T' x)) :
    AlgFlipRelations R A' F' P' where
  reindex_one T h := AlgHom.ext fun x => hj T <| by
    rw [hP, hR.reindex_one T h, AlgHom.id_apply, AlgHom.id_apply]
  reindex_comp T T' T'' α β h h' h'' := AlgHom.ext fun x => hj T <| by
    rw [AlgHom.comp_apply, hP, hP, hP, ← hR.reindex_comp T T' T'' α β h h' h'',
      AlgHom.comp_apply]
  flip_symm T T' i h h' := AlgHom.ext fun x => hj T <| by
    rw [AlgHom.comp_apply, hF, hF, AlgHom.id_apply, ← AlgHom.comp_apply (F T T' i h),
      hR.flip_symm T T' i h h', AlgHom.id_apply]
  flip_reindex T T' U U' i α h hU hU' h' := AlgHom.ext fun x => hj T <| by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hP, hF, hF, hP,
      ← AlgHom.comp_apply (P T U α hU), hR.flip_reindex T T' U U' i α h hU hU' h',
      AlgHom.comp_apply]
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hki hd := AlgHom.ext fun x => hj T <| by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hF, hF, hF, hF,
      ← AlgHom.comp_apply (F T T₁ k h₁), hR.flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hki hd,
      AlgHom.comp_apply]
  flip_pentagon T T₁ T₂ T₂₁ U U' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp :=
    AlgHom.ext fun x => hj T <| by
      have key := DFunLike.congr_fun
        (hR.flip_pentagon T T₁ T₂ T₂₁ U U' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp)
        (j U' x)
      simp only [AlgHom.comp_apply] at key ⊢
      rw [hF, hF, hP, hF, hF, hF, key]

/-- The category whose objects are the ideal triangulations and whose morphisms from `T` to `T'`
are the homomorphisms of algebras from `A T'` to `A T`. -/
structure Obj (R : Type u) [CommSemiring R] (A : IdealTriangulation G p cusp ι → Type v)
    [∀ T, Semiring (A T)] [∀ T, Algebra R (A T)] where
  /-- The triangulation. -/
  pt : IdealTriangulation G p cusp ι

instance : Category (Obj R A) where
  Hom a b := A b.pt →ₐ[R] A a.pt
  id a := AlgHom.id R (A a.pt)
  comp f g := AlgHom.comp f g

/-- A morphism of the category of triangulations, as a homomorphism of algebras. -/
def Obj.algHom {a b : Obj R A} (f : a ⟶ b) : A b.pt →ₐ[R] A a.pt :=
  f

/-- An isomorphism of algebras as an isomorphism of the category of triangulations. -/
def isoOfAlgEquiv {a b : Obj R A} (e : A b.pt ≃ₐ[R] A a.pt) : a ≅ b where
  hom := (e : A b.pt →ₐ[R] A a.pt)
  inv := (e.symm : A a.pt →ₐ[R] A b.pt)
  hom_inv_id := AlgHom.ext fun x => e.apply_symm_apply x
  inv_hom_id := AlgHom.ext fun x => e.symm_apply_apply x

/-- An isomorphism of the category of triangulations as an isomorphism of algebras. -/
def algEquivOfIso {a b : Obj R A} (f : a ≅ b) : A b.pt ≃ₐ[R] A a.pt :=
  AlgEquiv.ofAlgHom f.hom f.inv f.hom_inv_id f.inv_hom_id

omit [DecidableEq ι] in
omit [IsFareyAction G C] in
/-- The isomorphism of algebras of an isomorphism of the category acts as its morphism. -/
theorem algEquivOfIso_apply {a b : Obj R A} (f : a ≅ b) (x : A b.pt) :
    algEquivOfIso f x = Obj.algHom f.hom x :=
  rfl

variable (hR : AlgFlipRelations R A F P)
include hR

/-- The isomorphism of a diagonal exchange. -/
def flipIso (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i) :
    (⟨T⟩ : Obj R A) ≅ ⟨T'⟩ where
  hom := F T T' i h
  inv := F T' T i h.symm
  hom_inv_id := hR.flip_symm T T' i h h.symm
  inv_hom_id := hR.flip_symm T' T i h.symm h

omit [IsFareyAction G C] in
/-- The homomorphism of the re-indexing by a permutation equal to the identity is the
identity. -/
theorem reindex_eq_id (T : IdealTriangulation G p cusp ι) (β : Equiv.Perm ι) (hβ : β = 1)
    (h : T = T.reindex β) : P T T β h = AlgHom.id R (A T) := by
  subst hβ
  exact hR.reindex_one T h

/-- The isomorphism of a re-indexing. -/
def reindexIso (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : T' = T.reindex α) :
    (⟨T⟩ : Obj R A) ≅ ⟨T'⟩ where
  hom := P T T' α h
  inv := P T' T α⁻¹ (eq_reindex_inv_of_eq_reindex h)
  hom_inv_id :=
    (hR.reindex_comp T T' T α α⁻¹ h (eq_reindex_inv_of_eq_reindex h)
      (by rw [mul_inv_cancel, IdealTriangulation.reindex_one])).trans
      (hR.reindex_eq_id T _ (mul_inv_cancel α) _)
  inv_hom_id :=
    (hR.reindex_comp T' T T' α⁻¹ α (eq_reindex_inv_of_eq_reindex h) h
      (by rw [inv_mul_cancel, IdealTriangulation.reindex_one])).trans
      (hR.reindex_eq_id T' _ (inv_mul_cancel α) _)

omit [IsFareyAction G C] in
/-- The isomorphisms of the diagonal exchanges and of the re-indexings satisfy the relations of
the extension theorem. -/
theorem flipRelations :
    FlipRelations (fun T => (⟨T⟩ : Obj R A)) hR.flipIso hR.reindexIso where
  re_trans T T' T'' α β h h' h'' := Iso.ext (hR.reindex_comp T T' T'' α β h h' h'')
  flip_symm T T' i h h' := Iso.ext (hR.flip_symm T T' i h h')
  flip_reindex T T' U U' i α h hU hU' h' :=
    Iso.ext (hR.flip_reindex T T' U U' i α h hU hU' h')
  flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hki hd :=
    Iso.ext (hR.flip_distant T T₁ T₂ T₁₂ i k h₁ h₂ h₁₂ h₂₁ hki hd)
  flip_pentagon T T₁ T₂ T₂₁ U U' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp :=
    Iso.ext (hR.flip_pentagon T T₁ T₂ T₂₁ U U' i k p₁ p₂ p₃ p₄ p₅ h₁ h₂ h₁₂ h₂₁ hU h₃ hki hp)

/-- Homomorphisms of algebras attached to the diagonal exchanges and to the re-indexings of
ideal triangulations that satisfy the relations extend in exactly one way to a family of
isomorphisms of algebras `Φ T T' : A T' ≃ₐ[R] A T` between the algebras of any two
triangulations that is compatible with composition. -/
theorem existsUnique_family [Finite ι] :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι, A T' ≃ₐ[R] A T,
      (∀ (T T' T'' : IdealTriangulation G p cusp ι) (x : A T''), Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i) (x : A T'),
        Φ T T' x = F T T' i h x) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : T' = T.reindex α)
        (x : A T'), Φ T T' x = P T T' α h x) := by
  have hR' := hR.flipRelations
  obtain ⟨Ψ, ⟨hcomp, hflip, hre⟩, huniq⟩ := IdealTriangulation.existsUnique_holonomy hR'
  refine ⟨fun T T' => algEquivOfIso (Ψ T T'), ⟨fun T T' T'' x => ?_, fun T T' i h x => ?_,
    fun T T' α h x => ?_⟩, ?_⟩
  · rw [algEquivOfIso_apply, algEquivOfIso_apply, algEquivOfIso_apply, ← hcomp T T' T'']
    rfl
  · rw [algEquivOfIso_apply, hflip T T' i h]
    rfl
  · rw [algEquivOfIso_apply, hre T T' α h]
    rfl
  · rintro Φ ⟨hcomp', hflip', hre'⟩
    have h := huniq (fun T T' => (isoOfAlgEquiv (Φ T T') : (⟨T⟩ : Obj R A) ≅ ⟨T'⟩))
      ⟨fun T T' T'' => Iso.ext (AlgHom.ext fun x => hcomp' T T' T'' x),
        fun T T' i h => Iso.ext (AlgHom.ext fun x => hflip' T T' i h x),
        fun T T' α h => Iso.ext (AlgHom.ext fun x => hre' T T' α h x)⟩
    funext T T'
    refine AlgEquiv.ext fun x => ?_
    rw [algEquivOfIso_apply, ← congrFun (congrFun h T) T']
    rfl

end AlgFlipRelations

end IdealTriangulation

end FareySet
