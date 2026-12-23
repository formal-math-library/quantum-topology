/-
The sum over the states of the Crane–Yetter–Kauffman invariant for graded lines.
-/
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CraneYetter.LineLabels
import Canon.Lemmas.CraneYetter.TraceDual

/-!
# States of graded lines

For the graded vector spaces of an abelian group whose braiding is a bicharacter, the dual vector of
a basis vector between two lines has the inverse scalar, and the sum over the states of an oriented
triangulation is the sum over the 2-cocycles of the values of their cup squares.

* `CraneYetter.IsInvariantValue.symbol_line`: the symbol of a 4-simplex in a state.
* `CraneYetter.IsInvariantValue.finsum_symbol_line`: the sum over the states.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG PreAbstractSimplicialComplex FurtherTheory

namespace CraneYetter.IsInvariantValue

attribute [local instance] uniqueLineTensor

/- The symbol takes the left dual of a right dual to be the object itself. -/
attribute [local instance high] hasLeftDualRightDual

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

open Classical in
/-- The dual vector of a basis vector of the morphisms between two lines has the inverse scalar. -/
theorem lineScalar_dualVector {X Y : VecG k (toCocycle ζ)} [Unique X.ι] [Unique Y.ι] {κ : Type*}
    (b : Basis κ k (X ⟶ Y)) (i : κ) :
    lineScalar (dualVector k (twist ζ) b i) = (lineScalar (b i))⁻¹ := by
  have := LineStateSum.subsingleton_index_line b
  have := isIso_of_lineScalar_ne_zero fun h0 => b.ne_zero i (hom_ext_lineScalar h0)
  have hinv : lineScalar (inv (b i)) = (lineScalar (b i))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← lineScalar_comp, IsIso.hom_inv_id, lineScalar_id])
  have key : dualVector k (twist ζ) b i = inv (b i) := by
    refine dite_existsUnique_choose_eq fun g => ⟨fun hg => ?_, fun hg j => ?_⟩
    · have h1 := hg i
      rw [if_pos rfl, LineStateSum.endScalar_ribbonTrace_line, lineScalar_comp] at h1
      exact hom_ext_lineScalar ((eq_inv_of_mul_eq_one_right h1).trans hinv.symm)
    · obtain rfl : j = i := Subsingleton.elim _ _
      rw [if_pos rfl, hg, IsIso.hom_inv_id, LineStateSum.endScalar_ribbonTrace_line, lineScalar_id]
  rw [key, hinv]

section Symbol

variable {L : Type*} (S : L → VecG k (toCocycle ζ)) [∀ a, Unique (S a).ι]
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {ι : (K.OrdTriangle → L) → K.OrdTetrahedron → Type*}
  (B : ∀ l τ, Basis (ι l τ) k (FusionSpace S l τ)) (l : K.OrdTriangle → L) (s : ∀ τ, ι l τ)

/-- The scalar of the basis vector of a tetrahedron in a state, a unit of the field. -/
noncomputable def stateScalar (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (lineScalar (B l τ (s τ))) fun h0 => (B l τ).ne_zero (s τ) (hom_ext_lineScalar h0)

open Classical in
/-- The symbol of a 4-simplex in a state of graded lines: the alternating product of the scalars of
its basis vectors times the crossings of the strand of the triangle `123`; both are inverted for a
negative 4-simplex. -/
theorem symbol_line (hζ : ∀ a b c, ζ.1.1 a b c = 1) (ξ : K.OrdFourSimplex) (positive : Prop) :
    symbol k (twist ζ) S B l s ξ positive =
      ((if positive then
          stateScalar S B l s ξ.face4 * stateScalar S B l s ξ.face2 * stateScalar S B l s ξ.face0 *
            (stateScalar S B l s ξ.face3)⁻¹ * (stateScalar S B l s ξ.face1)⁻¹
        else (stateScalar S B l s ξ.face4 * stateScalar S B l s ξ.face2 *
            stateScalar S B l s ξ.face0 * (stateScalar S B l s ξ.face3)⁻¹ *
            (stateScalar S B l s ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        ((if positive then LineStateSum.strandCrossing ζ (fun σ => (S (l σ)).deg default) ξ
          else (LineStateSum.strandCrossing ζ (fun σ => (S (l σ)).deg default) ξ)⁻¹ : kˣ) : k) := by
  have hdual : ∀ τ : K.OrdTetrahedron,
      lineScalar (X := S (l τ.face2) ⊗ S (l τ.face0)) (Y := S (l τ.face3) ⊗ S (l τ.face1))
        (ᘁ((dualVector k (twist ζ) (B l τ) (s τ))ᘁ)) = (((stateScalar S B l s τ)⁻¹ : kˣ) : k) := by
    intro τ
    rw [leftAdjointMate_rightAdjointMate, lineScalar_dualVector, Units.val_inv_eq_inv_val]
    rfl
  unfold symbol
  split_ifs with h
  · refine (LineStateSum.lineScalar_network hζ _ _ _ _ _).trans ?_
    have h3 := hdual ξ.face3
    have h1 := hdual ξ.face1
    refine (congrArg (· * _) (congrArg₂ (· * ·) (congrArg (_ * ·) h3) h1)).trans ?_
    change (stateScalar S B l s ξ.face4 : k) * (stateScalar S B l s ξ.face2 : k) *
      (stateScalar S B l s ξ.face0 : k) * _ * _ *
        ((LineStateSum.strandCrossing ζ (fun σ => (S (l σ)).deg default) ξ : kˣ) : k) = _
    push_cast
    ring
  · refine (LineStateSum.lineScalar_networkMirror hζ _ _ _ _ _).trans ?_
    have h0 := hdual ξ.face0
    have h2 := hdual ξ.face2
    have h4 := hdual ξ.face4
    refine (congrArg (· * _) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (_ * ·) h0) h2)
      h4)).trans ?_
    change (stateScalar S B l s ξ.face1 : k) * (stateScalar S B l s ξ.face3 : k) * _ * _ * _ *
        (((LineStateSum.strandCrossing ζ (fun σ => (S (l σ)).deg default) ξ)⁻¹ : kˣ) : k) = _
    push_cast
    simp only [mul_inv, inv_inv]
    ring

end Symbol

/-- **The sum over the states of graded lines.** For an abelian group `G` with a bicharacter as
braiding it is the sum over the 2-cocycles with values in `G` of the values of their cup squares,
for any representatives of the simple objects and any bases of the fusion spaces. -/
theorem finsum_symbol_line (hζ : ∀ a b c, ζ.1.1 a b c = 1) {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} {S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ)}
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle →
        SimpleClass (VecG k (toCocycle ζ))) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4) :
    ∑ᶠ s : (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle →
          SimpleClass (VecG k (toCocycle ζ)), ∀ τ, ι l τ),
        (∏ᶠ f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          ribbonScalarDim k (twist ζ) (S (s.1 f))) *
        ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          symbol k (twist ζ) S B s.1 s.2 σ
            (∃ t : T.Simplex 4, (∀ i, t.vertex i = σ.toFun i) ∧ oT.sign t = 1) =
      ∑ᶠ g : LineStateSum.Cocycle T G, (LineStateSum.cupValue ζ oT g : k) := by
  have hL : ∀ a, Nonempty (Unique (S a).ι) := fun a =>
    LineStateSum.nonempty_unique_of_simple (hS a).choose
  let _ : ∀ a, Unique (S a).ι := fun a => (hL a).some
  have hdim : ∀ a, ribbonScalarDim k (twist ζ) (S a) = 1 := fun a =>
    LineStateSum.ribbonScalarDim_line
  simp only [hdim, finprod_one, one_mul]
  exact finsum_lineLabels hζ hS B oT (fun c => stateScalar S B c.1 c.2)
    (fun c ξ P => symbol k (twist ζ) S B c.1 c.2 ξ P) fun c => symbol_line S B c.1 c.2 hζ

end CraneYetter.IsInvariantValue
