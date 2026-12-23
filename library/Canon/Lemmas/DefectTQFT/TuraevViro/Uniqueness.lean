import Canon.DefectTQFT.TuraevViro

/-!
# Uniqueness of the Turaev–Viro theory on surfaces and bordisms

Two Turaev–Viro theories of one family have, in the colourings of every triangulation, the same
image, that of the state sum of a cylinder.  The identification of their spaces that this gives
does not depend on the triangulation, since the state sum of a cylinder between two triangulations
carries one embedding to the other, and is natural and monoidal.

* `DefectTQFT.exists_restricts`: every colouring restricts along a map of complexes.
* `DefectTQFT.IsTuraevViroTQFT.nonempty_iso`: the monoidal natural isomorphism.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal PreAbstractSimplicialComplex

universe u v₁ u₁ w'

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- A colouring restricts along every map of vertices that keeps the order and the simplices. -/
theorem exists_restricts {J : Type w'} [Fintype J] {S : J → {X : C // IsSimpleObject k X}}
    {V U : Type} [LinearOrder V] [LinearOrder U] {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex U} {ι : U → V} (hι : StrictMono ι)
    (hmem : ∀ s ∈ L.faces, s.image ι ∈ K.faces)
    (c : Colouring k S K fun _ => (Finset.univ : Finset J)) :
    ∃ c₀ : Colouring k S L fun _ => (Finset.univ : Finset J), Restricts ι c c₀ := by
  let edge : L.OrdEdge → K.OrdEdge := fun e => ⟨(ι e.1.1, ι e.1.2), hι e.2.1,
    by simpa [Finset.image_insert, Finset.image_singleton] using hmem _ e.2.2⟩
  let tri : L.OrdTriangle → K.OrdTriangle := fun t =>
    ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), hι t.2.1, hι t.2.2.1,
      by simpa [Finset.image_insert, Finset.image_singleton] using hmem _ t.2.2.2⟩
  refine ⟨⟨fun e => c.1 (edge e), fun t => c.2 (tri t)⟩, fun e e' he => ?_, fun t t' ht => ?_⟩
  · obtain rfl : e' = edge e := Subtype.ext he
    rfl
  · obtain rfl : t' = tri t := Subtype.ext ht
    rfl

namespace IsTuraevViroTQFT

variable {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}
  {T T' : BordismB.TQFT 2 (ModuleCat.{u} k)}

/-- **Uniqueness.**  Two Turaev–Viro theories of one family are isomorphic by a monoidal natural
isomorphism, where surfaces, bordisms between triangulated surfaces and disjoint unions have
triangulations. -/
theorem nonempty_iso (hT : IsTuraevViroTQFT S T) (hT' : IsTuraevViroTQFT S T')
    (hτ : ∀ X : BordismB.ClosedOrientedManifold 2, Nonempty (OrderedTriangulation X))
    (ht : ∀ {X Y : BordismB.ClosedOrientedManifold 2} (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y),
      Nonempty (BordismTriangulation W τ₁ τ₂))
    (hsum : ∀ {X Y : BordismB.ClosedOrientedManifold 2} (τ₁ : OrderedTriangulation X)
      (τ₂ : OrderedTriangulation Y), ∃ (τ : OrderedTriangulation (X ⊗ Y))
        (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
        (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
        τ.IsSum τ₁ τ₂ f₁ f₂ ∧
          (∀ s ∈ τ₁.toTriangulation.faces, s.image f₁ ∈ τ.toTriangulation.faces) ∧
          ∀ s ∈ τ₂.toTriangulation.faces, s.image f₂ ∈ τ.toTriangulation.faces) :
    Nonempty (T ≅ T') := by
  obtain ⟨-, -, -, ι, hinj, hrange, hmap, hunit, hmul⟩ := hT
  obtain ⟨-, -, -, ι', hinj', hrange', hmap', hunit', hmul'⟩ := hT'
  let := T.laxBraided
  let := T'.laxBraided
  let τ := fun X : BordismB.ClosedOrientedManifold 2 => Classical.choice (hτ X)
  choose C hC using fun X : BordismB.ClosedOrientedManifold 2 => BordismB.Hom.exists_rep (𝟙 X)
  have he : ∀ X, ∃ e : T.obj X ≅ T'.obj X, ∀ y, ι' (τ X) (e.hom.hom y) = ι (τ X) y := fun X => by
    obtain ⟨c⟩ := ht (C X) (τ X) (τ X)
    let e : T.obj X ≃ₗ[k] T'.obj X :=
      ((LinearEquiv.ofInjective (ι (τ X)) (hinj X (τ X))).trans (LinearEquiv.ofEq _ _
        ((hrange X (τ X) (C X) c (hC X)).trans (hrange' X (τ X) (C X) c (hC X)).symm))).trans
          (LinearEquiv.ofInjective (ι' (τ X)) (hinj' X (τ X))).symm
    exact ⟨e.toModuleIso, fun y => congrArg Subtype.val
      ((LinearEquiv.ofInjective (ι' (τ X)) (hinj' X (τ X))).apply_symm_apply _)⟩
  choose e he using he
  -- the identification does not depend on the triangulation
  have hall : ∀ (X : BordismB.ClosedOrientedManifold 2) (σ : OrderedTriangulation X) y,
      ι' σ ((e X).hom.hom y) = ι σ y := fun X σ y => by
    obtain ⟨c⟩ := ht (C X) (τ X) σ
    have h := hmap X X (C X) (τ X) σ c y
    have h' := hmap' X X (C X) (τ X) σ c ((e X).hom.hom y)
    rw [hC, CategoryTheory.Functor.map_id] at h h'
    exact h'.trans ((congrArg _ (he X y)).trans h.symm)
  refine ⟨InducedCategory.isoMk (LaxMonoidalFunctor.isoOfComponents e ?_ ?_ ?_)⟩
  · intro X Y f
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    obtain ⟨t⟩ := ht W (τ X) (τ Y)
    ext y
    refine hinj' Y (τ Y) ((he Y _).trans ?_)
    refine (hmap X Y W _ _ t y).trans ((congrArg _ (he X y).symm).trans ?_)
    exact (hmap' X Y W _ _ t _).symm
  · ext
    refine hinj' _ (τ _) ((he _ _).trans ?_)
    exact funext fun c => (hunit _ c).trans (hunit' _ c).symm
  · intro X Y
    obtain ⟨σ, f₁, f₂, hσ, h₁, h₂⟩ := hsum (τ X) (τ Y)
    refine ModuleCat.hom_ext (TensorProduct.ext' fun y z => hinj' _ σ ?_)
    refine (hall _ σ _).trans (funext fun c => ?_)
    obtain ⟨a, ha⟩ := exists_restricts
      (L := (τ X).toTriangulation.complex.toPreAbstractSimplicialComplex) hσ.strictMono_left h₁ c
    obtain ⟨b, hb⟩ := exists_restricts
      (L := (τ Y).toTriangulation.complex.toPreAbstractSimplicialComplex) hσ.strictMono_right h₂ c
    refine (hmul X Y _ _ σ f₁ f₂ hσ a b c ha hb y z).trans ?_
    rw [← he X y, ← he Y z]
    exact (hmul' X Y _ _ σ f₁ f₂ hσ a b c ha hb _ _).symm

end IsTuraevViroTQFT

end DefectTQFT

end
