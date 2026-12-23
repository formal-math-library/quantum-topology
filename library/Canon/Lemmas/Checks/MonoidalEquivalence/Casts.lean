/-
Identity matrices between tensor products of words, and their images under a monoidal equivalence.
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.Words

/-!
# Identifications of tensor products of words

The identifications of tensor products are the intertwiners whose matrix is an identity matrix.
There is at most one such intertwiner between two corepresentations, so that all equations between
composites of identifications hold.

## Main results

* `Checks.MonoidalEquivalence.isCastHom_join`: words are joined by an identification.
* `Checks.MonoidalEquivalence.IntertwinerEquiv.isCastHom_map`: an equivalence by intertwiner spaces
  respects identifications of equal words, and those which remove the trivial class.
-/

open CategoryTheory MonoidalCategory UnitaryCorep TensorCat.DaggerCategory CompactMatrixQuantumGroup

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w}

/-- The adjoint of a tensor product is the tensor product of the adjoints. -/
theorem dagger_tensorHom {V W V' W' : UnitaryCorep G} (f : V ⟶ W) (g : V' ⟶ W') :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g :=
  hom_ext (Matrix.conjTranspose_finKron _ _)

/-- The adjoint of an identity is the identity. -/
theorem dagger_id (V : UnitaryCorep G) : dagger (𝟙 V) = 𝟙 V :=
  hom_ext Matrix.conjTranspose_one

/-- The adjoint of an identification is one. -/
theorem isCastHom_dagger {V W : UnitaryCorep G} {f : V ⟶ W} (h : IsCastHom f) :
    IsCastHom (dagger f) := by
  obtain ⟨e, h⟩ := h
  exact ⟨e.symm, by rw [matrix_dagger, h, Matrix.conjTranspose_castMat]⟩

/-- Identifications are unitary. -/
theorem isCastHom_comp_dagger {V W : UnitaryCorep G} {f : V ⟶ W} (h : IsCastHom f) :
    f ≫ dagger f = 𝟙 V ∧ dagger f ≫ f = 𝟙 W :=
  ⟨(h.comp (isCastHom_dagger h)).unique (isCastHom_id V),
    ((isCastHom_dagger h).comp h).unique (isCastHom_id W)⟩

/-- The inverse of an identification is its adjoint. -/
theorem inv_eq_dagger {V W : UnitaryCorep G} {e : V ≅ W} (h : IsCastHom e.hom) :
    e.inv = dagger e.hom := by
  rw [← Category.comp_id e.inv, ← (isCastHom_comp_dagger h).1, e.inv_hom_id_assoc]

/-- The inverse of an identification is one. -/
theorem isCastHom_inv {V W : UnitaryCorep G} {e : V ≅ W} (h : IsCastHom e.hom) :
    IsCastHom e.inv :=
  inv_eq_dagger h ▸ isCastHom_dagger h

/-- Equal corepresentations are identified. -/
theorem isCastHom_eqToHom {V W : UnitaryCorep G} (h : V = W) : IsCastHom (eqToHom h) := by
  subst h
  exact isCastHom_id V

variable {X : I → UnitaryCorep G}

/-- Lists are joined by an identification. -/
theorem isCastHom_listJoin : ∀ (x : I) (l : List I) (y : I) (l' : List I),
    IsCastHom (listJoin X x l y l').hom
  | _, [], _, _ => isCastHom_id _
  | _, z :: l, y, l' => (isCastHom_associator _ _ _).comp
      (isCastHom_whiskerLeft _ (isCastHom_listJoin z l y l'))

/-- Words are joined by an identification. -/
theorem isCastHom_join (v w : FreeSemigroup I) : IsCastHom (join X v w).hom :=
  isCastHom_listJoin _ _ _ _

/-- Tensor products of identifications are identifications. -/
theorem isCastHom_tensorWord {v w v' w' : FreeSemigroup I} {S : word X v ⟶ word X w}
    {T : word X v' ⟶ word X w'} (hS : IsCastHom S) (hT : IsCastHom T) :
    IsCastHom (tensorWord S T) :=
  (isCastHom_inv (isCastHom_join v v')).comp ((hS.tensor hT).comp (isCastHom_join w w'))

namespace IntertwinerEquiv

variable {Y : J → UnitaryCorep H} {ε : I} {ε' : J} (φ : IntertwinerEquiv X Y ε ε')

/-- Identities go to identities. -/
theorem map_id (w : FreeSemigroup I) : φ.map w w (𝟙 _) = 𝟙 _ := by
  obtain ⟨e, he⟩ := (φ.map w w).surjective (𝟙 _)
  rw [← Category.comp_id (φ.map w w (𝟙 _)), ← he, ← φ.map_comp, Category.id_comp]

/-- Identifications of equal words go to identifications. -/
theorem isCastHom_map {v w : FreeSemigroup I} (h : v = w) {f : word X v ⟶ word X w}
    (hf : IsCastHom f) : IsCastHom (φ.map v w f) := by
  subst h
  rw [hf.unique (isCastHom_id _), φ.map_id]
  exact isCastHom_id _

/-- Inverses of identifications that go to identifications do so too. -/
theorem isCastHom_map_of_dagger {v w : FreeSemigroup I} {f : word X v ⟶ word X w}
    (hf : IsCastHom (φ.map _ _ (dagger f))) : IsCastHom (φ.map v w f) := by
  rw [← dagger_dagger f, φ.map_dagger]
  exact isCastHom_dagger hf

/-- The trivial class in front of a word is removed by an identification, which goes to one. -/
theorem exists_isCastHom_map_left (hε : X ε = 𝟙_ (UnitaryCorep G)) (w : FreeSemigroup I) :
    ∃ f : word X (.of ε * w) ⟶ word X w, IsCastHom f ∧ IsCastHom (φ.map _ _ f) := by
  have key : ∀ x, ∃ f : word X (.of ε * .of x) ⟶ word X (.of x),
      IsCastHom f ∧ IsCastHom (φ.map _ _ f) := fun x => by
    have h : IsCastHom (eqToHom hε ▷ X x ≫ (λ_ (X x)).hom) :=
      (isCastHom_whiskerRight _ (isCastHom_eqToHom hε)).comp (isCastHom_leftUnitor _)
    exact ⟨_, h, φ.isCastHom_map_of_dagger (φ.map_one_left x _ (isCastHom_dagger h))⟩
  obtain ⟨x, l⟩ := w
  obtain ⟨f, hf, hf'⟩ := key x
  cases l with
  | nil => exact ⟨f, hf, hf'⟩
  | cons y l =>
    have h := φ.map_tensor f (𝟙 (word X ⟨y, l⟩))
    refine ⟨tensorWord f (𝟙 (word X ⟨y, l⟩)), isCastHom_tensorWord hf (isCastHom_id _), ?_⟩
    exact h ▸ isCastHom_tensorWord hf' (φ.map_id ⟨y, l⟩ ▸ isCastHom_id _)

/-- The trivial class behind a word is removed by an identification, which goes to one. -/
theorem exists_isCastHom_map_right (hε : X ε = 𝟙_ (UnitaryCorep G)) (w : FreeSemigroup I) :
    ∃ f : word X (w * .of ε) ⟶ word X w, IsCastHom f ∧ IsCastHom (φ.map _ _ f) := by
  have key : ∀ x, ∃ f : word X (.of x * .of ε) ⟶ word X (.of x),
      IsCastHom f ∧ IsCastHom (φ.map _ _ f) := fun x => by
    have h : IsCastHom (X x ◁ eqToHom hε ≫ (ρ_ (X x)).hom) :=
      (isCastHom_whiskerLeft _ (isCastHom_eqToHom hε)).comp (isCastHom_rightUnitor _)
    exact ⟨_, h, φ.isCastHom_map_of_dagger (φ.map_one_right x _ (isCastHom_dagger h))⟩
  obtain ⟨x, l⟩ := w
  induction l generalizing x with
  | nil => exact key x
  | cons y l ih =>
    obtain ⟨f, hf, hf'⟩ := ih y
    have h := φ.map_tensor (𝟙 (word X (.of x))) f
    refine ⟨tensorWord (𝟙 (word X (.of x))) f, isCastHom_tensorWord (isCastHom_id _) hf, ?_⟩
    exact h ▸ isCastHom_tensorWord (φ.map_id (.of x) ▸ isCastHom_id _) hf'

end IntertwinerEquiv

end Checks.MonoidalEquivalence
