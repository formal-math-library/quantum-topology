/-
The vertices of comma objects and the edges of products of simplicial sets.
-/
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.Links3.SimplicialSet.MappingPathSpace

/-!
# Vertices of comma objects

A vertex of the comma object of `p : E ⟶ B` and `q : F ⟶ B` is a vertex of `E`, a vertex of `F` and
an edge of `B` between their images. An edge of a product is a family of edges of the factors.

## Main results

* `ComplementaryLemmas.CommaObject.exists_vertex_iff`: the ends of the vertices of a comma object.
* `ComplementaryLemmas.nonempty_edge_pi_iff`: the ends of the edges of a product.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory SSet Published2

namespace ComplementaryLemmas

/-- A homotopy traces an edge from the start to the end of every vertex. -/
theorem nonempty_edge_of_homotopy {T Z : SSet.{u}} (x : T _⦋0⦌) (H : T ⊗ Δ[1] ⟶ Z) :
    Nonempty (Edge ((ι₀ ≫ H).app (op ⦋0⦌) x) ((ι₁ ≫ H).app (op ⦋0⦌) x)) := by
  let α : Δ[1] ⟶ Z := lift (const x) (𝟙 _) ≫ H
  have h₀ : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ α = const x ≫ ι₀ ≫ H := by
    simp only [α, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, lift_fst, ι₀_fst, comp_const, Category.comp_id]
    · rw [Category.assoc, Category.assoc, lift_snd, ι₀_snd, comp_const, Category.comp_id]
  have h₁ : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ α = const x ≫ ι₁ ≫ H := by
    simp only [α, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, lift_fst, ι₁_fst, comp_const, Category.comp_id]
    · rw [Category.assoc, Category.assoc, lift_snd, ι₁_snd, comp_const, Category.comp_id]
  have h := Published3.MappingPathSpace.δ_yonedaEquiv α
  rw [h₀, h₁, const_comp, const_comp, yonedaEquiv_const, yonedaEquiv_const] at h
  exact ⟨Edge.mk (yonedaEquiv α) h.1 h.2⟩

/-- The ends of the constant homotopy along an edge. -/
theorem ι_comp_snd_comp {Z : SSet.{u}} {a b : Z _⦋0⦌} (e : Edge a b) :
    (ι₀ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ yonedaEquiv.symm e.edge = const a ∧
      (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ yonedaEquiv.symm e.edge = const b := by
  have h := Published3.MappingPathSpace.δ_yonedaEquiv (yonedaEquiv.symm e.edge)
  rw [Equiv.apply_symm_apply, e.src_eq, e.tgt_eq] at h
  rw [ι₀_snd_assoc, ι₁_snd_assoc]
  exact ⟨yonedaEquiv.injective (h.1.symm.trans (yonedaEquiv_const a).symm),
    yonedaEquiv.injective (h.2.symm.trans (yonedaEquiv_const b).symm)⟩

/-- A vertex `x` of `E` and a vertex `y` of `F` are the ends of a vertex of the comma object exactly
if there is an edge from the image of `x` to that of `y`. -/
theorem CommaObject.exists_vertex_iff {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (x : E _⦋0⦌)
    (y : F _⦋0⦌) : (∃ v, (CommaObject.source p q).app (op ⦋0⦌) v = x ∧
      (CommaObject.target p q).app (op ⦋0⦌) v = y) ↔
        Nonempty (Edge (p.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)) := by
  constructor
  · rintro ⟨v, rfl, rfl⟩
    have h := nonempty_edge_of_homotopy v (commaCylinder (𝟙 (comma p q)))
    rw [ι₀_commaCylinder, ι₁_commaCylinder] at h
    exact h
  · rintro ⟨e⟩
    obtain ⟨f, -, hf⟩ := exists_commaCylinder_eq (p := p) (q := q)
      (lift (const x : Δ[0] ⟶ E) (const y)) (snd _ _ ≫ yonedaEquiv.symm e.edge)
      ((ι_comp_snd_comp e).1.trans (by rw [lift_fst_assoc, const_comp]))
      ((ι_comp_snd_comp e).2.trans (by rw [lift_snd_assoc, const_comp]))
    refine ⟨yonedaEquiv f, (yonedaEquiv_comp _ _).symm.trans ?_,
      (yonedaEquiv_comp _ _).symm.trans ?_⟩
    · rw [CommaObject.source, reassoc_of% hf, lift_fst, yonedaEquiv_const]
    · rw [CommaObject.target, reassoc_of% hf, lift_snd, yonedaEquiv_const]

/-- Two vertices of a product are the ends of an edge exactly if their factors are. -/
theorem nonempty_edge_pi_iff {ι : Type*} {Z : ι → SSet.{u}} [HasProduct Z]
    (a b : (∏ᶜ Z : SSet.{u}) _⦋0⦌) : Nonempty (Edge a b) ↔
      ∀ i, Nonempty (Edge ((Pi.π Z i).app (op ⦋0⦌) a) ((Pi.π Z i).app (op ⦋0⦌) b)) := by
  refine ⟨fun ⟨e⟩ i => ⟨e.map (Pi.π Z i)⟩, fun h => ?_⟩
  let α : Δ[1] ⟶ ∏ᶜ Z := Pi.lift fun i => yonedaEquiv.symm (h i).some.edge
  have k := nonempty_edge_of_homotopy (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) (snd _ _ ≫ α)
  have h₀ : (ι₀ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ α = const a := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, Pi.lift_π, (ι_comp_snd_comp _).1, const_comp]
  have h₁ : (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫ snd _ _ ≫ α = const b := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, Pi.lift_π, (ι_comp_snd_comp _).2, const_comp]
  rw [h₀, h₁] at k
  simpa using k

end ComplementaryLemmas
