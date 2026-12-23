/-
Readings of oriented triangulations in their own numbering.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Invariance

/-!
# Triangulations in their own numbering

An oriented triangulated singular combinatorial 4-manifold is read on `ℕ` by the numbers of its
vertices.  This keeps the order, so the labelled sum of the reading is that of the triangulation
itself, and no tetrahedron lies on more than two 4-simplices.

* `DouglasReutter.Locality.exists_isReading_of_triangulation`: the reading.
* `DouglasReutter.Locality.IsReading.complexSum_eq`: its sum on the numbers below `n`.
* `DouglasReutter.Locality.card_simplex_le_two`: the condition on tetrahedra.
-/

open Canon Canon.Pachner DouglasReutter.SingularPachner Function AbstractSimplicialComplex

namespace DouglasReutter.Locality

section Reading

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  (hT : T.complex.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4)
  (o : T.Orientation 4)

include hT in
/-- A singular combinatorial manifold is read along the numbers of its vertices. -/
theorem exists_isReading_of_triangulation :
    ∃ F S σ, IsReading ⟨_, T.complex, o.onComplex⟩ Fin.val F S σ :=
  exists_isReading (x := ⟨_, T.complex, o.onComplex⟩)
    (hasSphereVertexLinks_of_isSingularCombinatorialManifold hT) Fin.val_injective

include hT in
/-- In a singular combinatorial 4-manifold with an orientation no tetrahedron lies on more than
two 4-simplices. -/
theorem card_simplex_le_two (o : T.Orientation 4) (t : T.Simplex 3) :
    Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2 := by
  classical
  obtain ⟨F, S, σ, hr⟩ := exists_isReading_of_triangulation hT o
  have hmem : ∀ s : T.Simplex 4, s.1.image Fin.val ∈ F := fun s => by
    have hc : (s.1.image Fin.val).card = 5 := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, s.2.2]
    have hm : s.1.image Fin.val ∈ withPoints F S :=
      hr.faces ▸ ⟨s.1, Or.inr s.2.1, rfl⟩
    obtain ⟨f, hf, hsf⟩ := (mem_withPoints_iff_of_two_le (by omega)).1 hm
    rwa [Finset.eq_of_subset_of_card_le hsf (by rw [hc, hr.good.card_eq f hf])]
  by_contra hlt
  rw [Nat.card_eq_fintype_card] at hlt
  obtain ⟨⟨s, hs⟩⟩ : Nonempty {s : T.Simplex 4 // t.1 ⊆ s.1} :=
    Fintype.card_pos_iff.1 (by omega)
  let f : {s : T.Simplex 4 // t.1 ⊆ s.1} → {g // g ∈ F.filter (t.1.image Fin.val ⊆ ·)} := fun s =>
    ⟨s.1.1.image Fin.val, Finset.mem_filter.2 ⟨hmem s.1, Finset.image_subset_image s.2⟩⟩
  have hf : Injective f := fun a b hab => Subtype.ext (Subtype.ext
    (Finset.image_injective Fin.val_injective (congrArg Subtype.val hab)))
  have h2 := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, hr.good.tetrahedron (t.1.image Fin.val)
    (by rw [Finset.card_image_of_injective _ Fin.val_injective, t.2.2]) _ (hmem s)
    (Finset.image_subset_image hs)] at h2
  omega

end Reading

variable {x : OrientedComplex} {F : Finset (Finset ℕ)} {S : Finset ℕ} {σ : Finset ℕ → ℤˣ}

/-- The faces of a reading in the own numbering. -/
theorem IsReading.facesOf_eq (hr : IsReading x Fin.val F S σ) {D : Finset (Finset (Fin x.1))}
    (hD : ∀ s, s ∈ D ↔ s ∈ x.2.1.faces) :
    facesOf F S = (insert ∅ D).image (Finset.image Fin.val) := by
  ext t
  rw [← Finset.mem_coe, coe_facesOf, hr.faces, Finset.mem_image, Set.mem_image]
  simp only [Finset.mem_insert, hD, Stellar.baseFaces, Set.mem_insert_iff]

/-- The signs of a reading in the own numbering. -/
theorem IsReading.sign_image (hr : IsReading x Fin.val F S σ)
    (s : x.2.1.stdTriangulation.Simplex 4) : σ (s.1.image Fin.val) = x.2.2.sign s := by
  have hi : Injective ((Fin.val : Fin x.1 → ℕ) ∘ s.vertex) :=
    Fin.val_injective.comp s.vertex.injective
  have himg : Finset.univ.image ((Fin.val : Fin x.1 → ℕ) ∘ s.vertex) = s.1.image Fin.val := by
    rw [← Finset.image_image]
    exact congrArg _ (Finset.image_orderEmbOfFin_univ _ _)
  have hval := push_topChain_apply (x := x) (g := (Fin.val : Fin x.1 → ℕ)) Fin.val_injective s 1
  have hF : s.1.image Fin.val ∈ F := by
    have hc : (s.1.image Fin.val).card = 5 := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, s.2.2]
    have hm : s.1.image Fin.val ∈ withPoints F S := hr.faces ▸ ⟨s.1, Or.inr s.2.1, rfl⟩
    obtain ⟨f, hf, hsf⟩ := (mem_withPoints_iff_of_two_le (by omega)).1 hm
    rwa [Finset.eq_of_subset_of_card_le hsf (by rw [hc, hr.good.card_eq f hf])]
  rw [Equiv.Perm.coe_one, comp_id, Equiv.Perm.sign_one, Units.val_one, one_mul,
    (hr.chain _).1 ⟨hi, himg ▸ hF⟩, himg, Units.val_inj,
    tupleSign_of_strictMono (Fin.val_strictMono.comp s.vertex.strictMono), one_mul] at hval
  exact hval

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S' : Pivotal P)

/-- **The sum of a reading in the own numbering is the sum over the faces of the complex.** -/
theorem IsReading.complexSum_eq (hr : IsReading x Fin.val F S σ) {ω : Palette M}
    (R : Choice ω ℕ) {τ : Finset (Fin x.1) → ℤˣ}
    (hτ : ∀ s : x.2.1.stdTriangulation.Simplex 4, τ s.1 = x.2.2.sign s)
    {D : Finset (Finset (Fin x.1))} (hD : ∀ s, s ∈ D ↔ s ∈ x.2.1.faces)
    (f₀ : Finset ℕ → Label ω k) :
    complexSum h S' R σ (facesOf F S) f₀ =
      complexSum h S' (R.comap Fin.val) τ D (f₀ ∘ Finset.image Fin.val) := by
  rw [hr.facesOf_eq hD, complexSum_image h S' R Fin.val_strictMono, complexSum_insert_empty]
  exact complexSum_congr_sign h S' _
    (fun s hs h5 => (hr.sign_image ⟨s, (hD s).1 hs, h5⟩).trans (hτ _).symm) _

end DouglasReutter.Locality
