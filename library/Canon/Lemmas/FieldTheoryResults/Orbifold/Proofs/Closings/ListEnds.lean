/-
The triangles of the ends of a bordism out of a list of atoms.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Fillings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Independence

/-!
# The ends of a bordism out of a list

The triangles of the triangulation of the union of a list are those of the triangulations of its
atoms, with the same orders of their vertices, in either order.  So the triangles of the ends of a
bordism from the list to the empty surface are those of the atoms, moved by the surfaces of the
leaves: free faces given leaf by leaf are the free faces of the ends.

## Main results

* `FieldTheoryResults.Orbifold.range_toSingular_isSum`: the triangles of a union.
* `FieldTheoryResults.Orbifold.IsStateSum.endFaces_listTriangulation`: the triangles of the ends.
-/

open Set Function DefectTQFT CategoryTheory MonoidalCategory DGGPR
open scoped Manifold

noncomputable section

universe v u w

namespace FieldTheoryResults.Orbifold

/-- The simplices of a triangulation made of two are those of the parts, with their orders. -/
theorem range_toSingular_isSum {X Y : BordismB.ClosedOrientedManifold 2}
    {τ : OrderedTriangulation (X ⊗ Y)} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y}
    {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
    (h : τ.IsSum τ₁ τ₂ f₁ f₂) {d : ℕ} {Z Q : Type*} (g : X.carrier ⊕ Y.carrier → Z)
    (e : Q → stdSimplex ℝ (Fin (d + 1))) :
    range (fun r : τ.toTriangulation.Simplex d => g ∘ r.toSingular ∘ e) =
      range (fun r : τ₁.toTriangulation.Simplex d => g ∘ Sum.inl ∘ r.toSingular ∘ e) ∪
        range fun r : τ₂.toTriangulation.Simplex d => g ∘ Sum.inr ∘ r.toSingular ∘ e := by
  classical
  have hl : ∀ (s : τ₁.toTriangulation.Simplex d) (s' : τ.toTriangulation.Simplex d),
      s'.1 = s.1.image f₁ → g ∘ s'.toSingular ∘ e = g ∘ Sum.inl ∘ s.toSingular ∘ e :=
    fun s s' hs => funext fun q => congrArg g
      (TriangulationB.toSingular_eq_comp h.strictMono_left h.left_apply s s' hs (e q))
  have hr : ∀ (s : τ₂.toTriangulation.Simplex d) (s' : τ.toTriangulation.Simplex d),
      s'.1 = s.1.image f₂ → g ∘ s'.toSingular ∘ e = g ∘ Sum.inr ∘ s.toSingular ∘ e :=
    fun s s' hs => funext fun q => congrArg g
      (TriangulationB.toSingular_eq_comp h.strictMono_right h.right_apply s s' hs (e q))
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨s', rfl⟩
    rcases h.exists_of_mem s'.2.1 with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · have hc := s'.2.2
      rw [← hts, Finset.card_image_of_injective _ h.strictMono_left.injective] at hc
      exact Or.inl ⟨⟨t, ht, hc⟩, (hl ⟨t, ht, hc⟩ s' hts.symm).symm⟩
    · have hc := s'.2.2
      rw [← hts, Finset.card_image_of_injective _ h.strictMono_right.injective] at hc
      exact Or.inr ⟨⟨t, ht, hc⟩, (hr ⟨t, ht, hc⟩ s' hts.symm).symm⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨⟨_, h.left_mem _ s.2.1,
      (Finset.card_image_of_injective _ h.strictMono_left.injective).trans s.2.2⟩,
      hl s _ rfl⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨⟨_, h.right_mem _ s.2.1,
      (Finset.card_image_of_injective _ h.strictMono_right.injective).trans s.2.2⟩,
      hr s _ rfl⟩

/-- A triangulation of an empty surface has no simplices. -/
theorem isEmpty_simplex {Z : Type} [TopologicalSpace Z] [IsEmpty Z] (T : TriangulationB Z)
    (d : ℕ) : IsEmpty (T.Simplex d) :=
  ⟨fun s => isEmptyElim (α := Z) (s.toSingular stdSimplex.barycenter)⟩

/-- The simplices in the reversed order are the simplices read backwards. -/
theorem range_toSingular_reversedEnd {X : BordismB.ClosedOrientedManifold 2}
    (τ : OrderedTriangulation X) {Z : Type*} (g : X.carrier → Z) :
    range (fun r : (reversedEnd τ).toTriangulation.Simplex 2 => g ∘ r.toSingular) =
      range fun s : τ.toTriangulation.Simplex 2 =>
        g ∘ s.toSingular ∘ stdSimplex.map Fin.rev := by
  refine ((reversedSimplex (T := τ.toTriangulation) (d := 2)).surjective.range_comp _).symm.trans
    (congrArg range (funext fun s => funext fun q => congrArg g ?_))
  exact reversedSimplex_toSingular s q

namespace IsStateSum

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)
  {I : Type w} {A : I → BordismB.ExtendedSurface}
  (σ : ∀ a, OrderedTriangulation (A a).surface)

/-- The simplices of the triangulation of a list are those at its leaves. -/
theorem range_toSingular_listTriangulation {d : ℕ} {Z' Q : Type*}
    (e : Q → stdSimplex ℝ (Fin (d + 1))) : ∀ (l : FreeMagma (Option I))
    (g : (listSurface A l).surface.carrier → Z'),
    range (fun r : (hV.listTriangulation A σ l).toTriangulation.Simplex d =>
      g ∘ r.toSingular ∘ e) =
      ⋃ i : ListLeaf l, range fun r : (σ i.label).toTriangulation.Simplex d =>
        g ∘ ListLeaf.surfaceMap A l i ∘ r.toSingular ∘ e
  | .of none, g => by
    have : IsEmpty (listSurface A (.of none)).surface.carrier :=
      inferInstanceAs (IsEmpty BordismB.ExtendedSurface.empty.surface.carrier)
    have := isEmpty_simplex (hV.listTriangulation A σ (.of none)).toTriangulation d
    rw [range_eq_empty, eq_comm, iUnion_eq_empty]
    exact fun i => i.elim
  | .of (some a), g => (iUnion_const (ι := Unit) _).symm
  | .mul l l', g => by
    obtain ⟨f₁, f₂, h⟩ := hV.isSum_unionTriangulation _ _ (hV.listTriangulation A σ l)
      (hV.listTriangulation A σ l')
    refine (range_toSingular_isSum h g e).trans (Eq.trans (congrArg₂ _
      (range_toSingular_listTriangulation e l (g ∘ Sum.inl))
      (range_toSingular_listTriangulation e l' (g ∘ Sum.inr))) ?_)
    exact (iUnion_sum (s := fun i : ListLeaf l ⊕ ListLeaf l' =>
      range fun r : (σ (ListLeaf.label (l := .mul l l') i)).toTriangulation.Simplex d =>
        g ∘ ListLeaf.surfaceMap A (.mul l l') i ∘ r.toSingular ∘ e)).symm

/-- **The triangles of the ends of a bordism out of a list**, in the reversed orders: those of
the atoms moved by the surfaces of the leaves. -/
theorem endFaces_listTriangulation {l : FreeMagma (Option I)}
    {Y : BordismB.ClosedOrientedManifold 2} [IsEmpty Y.carrier]
    (W : BordismB (listSurface A l).surface Y) (τ' : OrderedTriangulation Y) :
    endFaces W (reversedEnd (hV.listTriangulation A σ l)) τ' =
      ⋃ i : ListLeaf l, range fun r : (reversedEnd (σ i.label)).toTriangulation.Simplex 2 =>
        W.inEnd ∘ ListLeaf.surfaceMap A l i ∘ r.toSingular := by
  have := isEmpty_simplex τ'.toTriangulation 2
  rw [endFaces, range_eq_empty (fun r : τ'.toTriangulation.Simplex 2 => W.outEnd ∘ r.toSingular),
    union_empty, range_toSingular_reversedEnd,
    hV.range_toSingular_listTriangulation σ _ l W.inEnd]
  exact iUnion_congr fun i =>
    (range_toSingular_reversedEnd (σ i.label) (W.inEnd ∘ ListLeaf.surfaceMap A l i)).symm

end IsStateSum

end FieldTheoryResults.Orbifold

end
