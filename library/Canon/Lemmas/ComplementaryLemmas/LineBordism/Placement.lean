/-
Disjoint unions of bordisms of directed lines.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Uncollared
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Union

/-!
# Signed points of disjoint unions of families

When a family of objects is the disjoint union of two others, its signed points are those of the two
families.

## Main definitions

* `ComplementaryLemmas.LineBordism.place`: the points of a family as those of its two parts.
-/

open Set Function Topology Manifold Module Bordism Checks
open scoped ContDiff HnManifold Bundle

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {ι ι' ι'' κ κ' κ'' : Type}

/-- Between manifolds of dimension zero a map preserves orientations when the values agree. -/
theorem preserves_of_toFun_eq {M N : BordismB.ClosedOrientedManifold 0} {f : M.carrier → N.carrier}
    (h : ∀ x, M.orientation.toFun x = N.orientation.toFun (f x)) :
    M.orientation.Preserves N.orientation f := fun x ↦
  ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)),
    fun _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, by
      rw [← h x]
      exact (DFunLike.congr_fun (Orientation.reindex_refl ..) _).trans
        (DFunLike.congr_fun (Orientation.map_refl ..) _)⟩

section Points

variable {Y : ι → HnObject.{0} ρ} {Y' : ι' → HnObject.{0} ρ} {Z : ι'' → HnObject.{0} ρ}

/-- The point of an object which a point of a family is. -/
def pt (p : Σ i, (Y i).time ⁻¹' {0}) : Σ Y : HnObject.{0} ρ, Y.time ⁻¹' {0} := ⟨Y p.1, p.2⟩

omit [Subsingleton G] in
theorem ext_pt {p q : Σ i, (Y i).time ⁻¹' {0}} (h : p.1 = q.1) (h' : pt p = pt q) : p = q := by
  obtain ⟨i, y⟩ := p
  obtain ⟨j, z⟩ := q
  obtain rfl : i = j := h
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h').2)

/-- A point of a family, as a point of a family which contains it. -/
def move {a : ι → ι''} (h : Z ∘ a = Y) (p : Σ i, (Y i).time ⁻¹' {0}) : Σ j, (Z j).time ⁻¹' {0} :=
  ⟨a p.1, cast (congrArg (fun W : HnObject.{0} ρ ↦ ↥(W.time ⁻¹' {0})) (congrFun h p.1).symm) p.2⟩

omit [Subsingleton G] in
theorem pt_move {a : ι → ι''} (h : Z ∘ a = Y) (p : Σ i, (Y i).time ⁻¹' {0}) :
    pt (move h p) = pt p := by
  subst h
  rfl

omit [Subsingleton G] in
/-- When a family is the disjoint union of two others, so are its points. -/
theorem bijective_move {a : ι → ι''} {a' : ι' → ι''} (h : Z ∘ a = Y) (h' : Z ∘ a' = Y')
    (hb : Bijective (Sum.elim a a')) : Bijective (Sum.elim (move h) (move h')) := by
  constructor
  · rintro (p | p) (q | q) hpq
    · exact congrArg Sum.inl (ext_pt (Sum.inl_injective (hb.injective (congrArg Sigma.fst hpq)))
        ((pt_move h p).symm.trans ((congrArg pt hpq).trans (pt_move h q))))
    · cases hb.injective (a₁ := .inl p.1) (a₂ := .inr q.1) (congrArg Sigma.fst hpq)
    · cases hb.injective (a₁ := .inr p.1) (a₂ := .inl q.1) (congrArg Sigma.fst hpq)
    · exact congrArg Sum.inr (ext_pt (Sum.inr_injective (hb.injective (congrArg Sigma.fst hpq)))
        ((pt_move h' p).symm.trans ((congrArg pt hpq).trans (pt_move h' q))))
  · subst h h'
    rintro ⟨j, z⟩
    obtain ⟨i | i, rfl⟩ := hb.surjective j
    · exact ⟨.inl ⟨i, z⟩, rfl⟩
    · exact ⟨.inr ⟨i, z⟩, rfl⟩

variable [Finite ι] [Finite ι'] [Finite ι'']

/-- The signed points of a disjoint union of two families. -/
def place {a : ι → ι''} {a' : ι' → ι''} (h : Z ∘ a = Y) (h' : Z ∘ a' = Y')
    (hb : Bijective (Sum.elim a a')) :
    ((points Y).sum (points Y')).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ (points Z).carrier :=
  have : DiscreteTopology ((points Y).sum (points Y')).carrier :=
    discreteTopology_of_chartedSpace_euclidean_zero _
  have : DiscreteTopology (points Z).carrier := discreteTopology_of_chartedSpace_euclidean_zero _
  { toEquiv := Equiv.ofBijective _ (bijective_move h h' hb)
    contMDiff_toFun := contMDiff_of_discreteTopology
    contMDiff_invFun := contMDiff_of_discreteTopology }

/-- The orientation of a family at a point depends on the point of the object only. -/
theorem toFun_points_eq {p : (points Y).carrier} {q : (points Z).carrier}
    (h : pt (Y := Y) p = pt (Y := Z) q) :
    (points Y).orientation.toFun p = (points Z).orientation.toFun q :=
  congrArg (fun s : Σ Y : HnObject.{0} ρ, Y.time ⁻¹' {0} ↦ if sign s.1 s.2 = 1 then
    (Manifold.Orientation.euclidean 0).toFun 0 else -(Manifold.Orientation.euclidean 0).toFun 0) h

theorem preserves_place {a : ι → ι''} {a' : ι' → ι''} (h : Z ∘ a = Y) (h' : Z ∘ a' = Y')
    (hb : Bijective (Sum.elim a a')) :
    ((points Y).sum (points Y')).orientation.Preserves (points Z).orientation (place h h' hb) := by
  refine preserves_of_toFun_eq ?_
  rintro (p | p)
  · exact toFun_points_eq (pt_move h p).symm
  · exact toFun_points_eq (pt_move h' p).symm

end Points

variable {Y₀ : ι → HnObject.{0} ρ} {Y₁ : κ → HnObject.{0} ρ} {Y₀' : ι' → HnObject.{0} ρ}
  {Y₁' : κ' → HnObject.{0} ρ} {Z₀ : ι'' → HnObject.{0} ρ} {Z₁ : κ'' → HnObject.{0} ρ}

end ComplementaryLemmas.LineBordism
