/-
Labellings of the triangles of a triangulation by graded lines.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.LineStateSum

/-!
# Labellings by graded lines

For the graded vector spaces of an abelian group `G` whose braiding is a bicharacter, take the
labellings of the triangles of a triangulation by simple objects, each with a vector of a basis of
the morphisms between the objects on the faces of every tetrahedron. They are the 2-cocycles on the
triangles with values in `G`, and over an oriented triangulation the symbols of the 4-simplices
multiply to the value of the cup square of the cocycle.

* `CraneYetter.natCard_simplex_zero`: the number of vertices.
* `CraneYetter.nonempty_index_line_iff_deg_eq`: the morphisms between two lines.
* `CraneYetter.finsum_lineLabels`: the sum over the labellings.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG PreAbstractSimplicialComplex FurtherTheory

namespace CraneYetter

attribute [local instance] uniqueLineTensor

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

/-- There is a basis vector of the morphisms between two lines exactly when their degrees agree. -/
theorem nonempty_index_line_iff_deg_eq {X Y : VecG k (toCocycle ζ)} [Unique X.ι] [Unique Y.ι]
    {κ : Type*} (b : Basis κ k (X ⟶ Y)) : Nonempty κ ↔ X.deg default = Y.deg default := by
  refine ⟨fun ⟨i⟩ => ?_, fun h => ?_⟩
  · by_contra hne
    exact b.ne_zero i (hom_ext_lineScalar (mat_eq_zero _ hne))
  · let e : X.ι ≃ Y.ι := Equiv.ofUnique _ _
    have he : Obj.DegPreserving X Y e := fun p => by
      rw [Subsingleton.elim (e p) default, Subsingleton.elim p default, h]
    have : Nontrivial (X ⟶ Y) := ⟨⟨mono e he fun _ => 1, 0, fun h => by
      have h' := congrArg (fun f => mat f default default) h
      simp only [mat_mono_apply, mat_zero, Matrix.zero_apply] at h'
      rw [if_pos (Subsingleton.elim _ _)] at h'
      exact one_ne_zero h'⟩⟩
    exact b.index_nonempty

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The simplices of dimension zero are the vertices. -/
theorem natCard_simplex_zero : Nat.card (T.Simplex 0) = T.numVertices := by
  rw [← Nat.card_fin T.numVertices]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun v => ⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩)
    ⟨fun v w hvw => Finset.singleton_inj.1 (congrArg Subtype.val hvw), fun s => ?_⟩)).symm
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
  exact ⟨v, Subtype.ext hv.symm⟩

open Classical in
/-- **The sum over the labellings by graded lines.** When the symbol of a 4-simplex is the
alternating product of scalars of its tetrahedra times the crossings of the strand of the triangle
`123`, both inverted on a negative 4-simplex, the sum over the labellings with basis vectors is the
sum over the 2-cocycles with values in `G` of the values of their cup squares. -/
theorem finsum_lineLabels (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    {S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ)} [∀ a, Unique (S a).ι]
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle →
        SimpleClass (VecG k (toCocycle ζ))) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Basis (ι l τ) k
      (S (l τ.face3) ⊗ S (l τ.face1) ⟶ S (l τ.face2) ⊗ S (l τ.face0))) (oT : T.Orientation 4)
    (r : (Σ l, ∀ τ, ι l τ) → T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → kˣ)
    (sym : (Σ l, ∀ τ, ι l τ) → T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex → Prop → k)
    (hsym : ∀ c ξ P, sym c ξ P =
      ((if P then r c ξ.face4 * r c ξ.face2 * r c ξ.face0 * (r c ξ.face3)⁻¹ * (r c ξ.face1)⁻¹
        else (r c ξ.face4 * r c ξ.face2 * r c ξ.face0 * (r c ξ.face3)⁻¹ *
          (r c ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        ((if P then LineStateSum.strandCrossing ζ (fun σ => (S (c.1 σ)).deg default) ξ
          else (LineStateSum.strandCrossing ζ (fun σ => (S (c.1 σ)).deg default) ξ)⁻¹ : kˣ) : k)) :
    ∑ᶠ c, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        sym c ξ (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1) =
      ∑ᶠ g : LineStateSum.Cocycle T G, (LineStateSum.cupValue ζ oT g : k) := by
  let e := (simpleClassEquiv k (toCocycle ζ)).symm
  have hdeg : ∀ a, (S a).deg default = e a := by
    intro a
    obtain ⟨i⟩ := SimpleClass.nonempty_iso_out_of_mk_eq hS a
    obtain ⟨j⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) (e a)
    exact LineStateSum.deg_eq_of_iso_single (i ≪≫ eqToIso (congrArg SimpleClass.out
      (e.symm_apply_apply a).symm) ≪≫ j :)
  have hne : ∀ l τ, Nonempty (ι l τ) ↔
      e (l τ.face3) * e (l τ.face1) = e (l τ.face2) * e (l τ.face0) := fun l τ =>
    (nonempty_index_line_iff_deg_eq (B l τ)).trans (by
      rw [← hdeg, ← hdeg, ← hdeg, ← hdeg]
      exact Iff.rfl)
  have hsub := fun l τ => LineStateSum.subsingleton_index_line (B l τ)
  -- the labellings are the cocycles
  let toCoc : (Σ l, ∀ τ, ι l τ) → LineStateSum.Cocycle T G := fun c =>
    ⟨fun s => e (c.1 (ordTriangleEquivSimplex s)), fun τ => by
      obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv τ
      beta_reduce
      rw [← h0, ← h1, ← h2, ← h3, mul_comm, ← (hne c.1 _).1 ⟨c.2 (ordTetrahedronEquiv τ)⟩,
        mul_comm]⟩
  have hbij : Function.Bijective toCoc := by
    refine ⟨?_, fun f => ?_⟩
    · rintro ⟨l, s⟩ ⟨l', s'⟩ h
      obtain rfl : l = l' := funext fun σ => by
        obtain ⟨t, rfl⟩ := ordTriangleEquivSimplex.surjective σ
        exact e.injective (congrFun (congrArg Subtype.val h) t)
      exact congrArg _ (funext fun τ => Subsingleton.elim _ _)
    · let l := fun σ => e.symm (f.1 (ordTriangleEquivSimplex.symm σ))
      have hl : ∀ τ, Nonempty (ι l τ) := fun τ => (hne l τ).2 (by
        simp only [l, Equiv.apply_symm_apply]
        rw [mul_comm, ← f.mul_eq τ, mul_comm])
      exact ⟨⟨l, fun τ => (hl τ).some⟩, Subtype.ext (funext fun t => (e.apply_symm_apply _).trans
        (congrArg f.1 (ordTriangleEquivSimplex.symm_apply_apply t)))⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective toCoc hbij)]
  refine finsum_congr fun c => ?_
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp only [hsym]
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl)
    (r c))
  have h' := congrArg (Units.coeHom k) (LineStateSum.finprod_strandCrossing hζ oT (toCoc c))
  rw [MonoidHom.map_finprod _ (Set.toFinite _)] at h h'
  rw [map_one] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  refine (congrArg₂ (· * ·) ((finprod_congr fun ξ => ?_).trans h)
    ((finprod_congr fun ξ => ?_).trans h')).trans (one_mul _)
  · simp only [Units.coeHom_apply, Set.mem_ofPred]
  · have hc : (fun σ => (S (c.1 σ)).deg default) =
        fun σ => (toCoc c).1 (ordTriangleEquivSimplex.symm σ) := funext fun σ => by
      simp [toCoc, hdeg]
    rw [hc]
    rfl

end CraneYetter
