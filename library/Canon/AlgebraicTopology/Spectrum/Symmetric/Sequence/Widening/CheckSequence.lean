import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence.Sanity

universe u

namespace SymmetricSequence.Sanity

open CategoryTheory Limits

/-- `Evₙ` at `C = S∗`: a symmetric sequence `X` of pointed simplicial sets goes to
its level `Xₙ`.
Catalogue: ht-def-evaluation-functor. -/
theorem eval_pointedSSet_obj (n : ℕ) (X : SymmetricSequence PointedSSet.{u}) :
    (eval PointedSSet.{u} n).obj X = X.obj ⟨n⟩ :=
  rfl

/-- `Evₙ` at `C = S∗`: a map `f` of symmetric sequences of pointed simplicial sets
goes to its level `fₙ`.
Catalogue: ht-def-evaluation-functor. -/
theorem eval_pointedSSet_map (n : ℕ) {X Y : SymmetricSequence PointedSSet.{u}} (f : X ⟶ Y) :
    (eval PointedSSet.{u} n).map f = f.app ⟨n⟩ :=
  rfl

/-- `G_n` at `C = S∗`: the coproducts it needs exist there, and `G_n` is left
adjoint to `Evₙ`.
Catalogue: ht-def-free-representable-symmetric-sequence-functor. -/
theorem free_adjunction_eval_pointedSSet (n : ℕ) :
    Nonempty (free PointedSSet.{u} n ⊣ eval PointedSSet.{u} n) :=
  ⟨evaluationAdjunctionRight _ _⟩

/-- `G_n` at `C = S∗`, level `n`: `(G_n K)ₙ` is the coproduct (the wedge) of
copies of `K` indexed by `Σₙ`.
Catalogue: ht-def-free-representable-symmetric-sequence-functor. -/
theorem free_pointedSSet_obj_self (n : ℕ) (K : PointedSSet.{u}) :
    ((free PointedSSet.{u} n).obj K).obj ⟨n⟩ =
      ∐ fun _ : (⟨n⟩ : PermutationCategory) ⟶ ⟨n⟩ => K :=
  rfl

/-- `G_n` at `C = S∗`, off level `n`: `(G_n K)ₘ` is initial for
`m ≠ n`, as there are no bijections `n → m`.
Catalogue: ht-def-free-representable-symmetric-sequence-functor. -/
theorem free_pointedSSet_obj_isInitial (K : PointedSSet.{u}) {n m : ℕ} (h : n ≠ m) :
    Nonempty (IsInitial (((free PointedSSet.{u} n).obj K).obj ⟨m⟩)) := by
  have hE : IsEmpty ((⟨n⟩ : PermutationCategory) ⟶ ⟨m⟩) :=
    ⟨fun e => h (Fin.equiv_iff_eq.mp ⟨e⟩)⟩
  exact ⟨IsInitial.ofUniqueHom
    (fun Z => Sigma.desc fun e : (⟨n⟩ : PermutationCategory) ⟶ ⟨m⟩ => (hE.false e).elim)
    fun Z f => Sigma.hom_ext _ _ fun e => (hE.false e).elim⟩

/-- Uniqueness of the extension to finite sets and bijections: every functor
`F : core(FintypeCat) → C` whose restriction along `Σ → core(FintypeCat)` is isomorphic to `X`
is isomorphic to `extendToFinite X`.
Catalogue: ht-con-tensor-product-and-twist-isomorphism-via-functors-on-finite. -/
theorem extendToFinite_unique {C : Type*} [Category C] (X : SymmetricSequence C)
    (F : Core FintypeCat.{0} ⥤ C) (e : PermutationCategory.toCoreFintypeCat ⋙ F ≅ X) :
    Nonempty (F ≅ (extendToFinite C).obj X) := by
  have : PermutationCategory.toCoreFintypeCat.IsEquivalence :=
    { faithful := toCoreFintypeCat_faithful
      full := toCoreFintypeCat_full
      essSurj := toCoreFintypeCat_essSurj }
  obtain ⟨e'⟩ := extendToFinite_restrict X
  exact ⟨(Equivalence.congrLeft (E := C)
    PermutationCategory.toCoreFintypeCat.asEquivalence.symm).fullyFaithfulFunctor.preimageIso
      (e ≪≫ e'.symm)⟩

end SymmetricSequence.Sanity
