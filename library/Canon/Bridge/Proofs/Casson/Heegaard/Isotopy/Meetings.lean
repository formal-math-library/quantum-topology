/-
Meetings of the handlebody loci of a splitting pair, moved by isotopies of the surface locus.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Descend
import Canon.Lemmas.Manifold.TransverseMeetings
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Families
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse

/-!
# Meetings of the loci of the two handlebodies

Let a splitting pair of word families be given, a class map of the surface and maps `p₁`, `p₂` of
the irreducible tuples of the handlebodies onto their loci, under which the maps `r₁`, `r₂` to the
classes of the surface are restriction along the words.  The images of `r₁` and `r₂` meet in a
compact set, after a compactly supported isotopy the meetings still form a compact set, finite in
the transverse case, and some isotopy has an intersection number.

## Main results

* `Casson.HeegaardLift.IsClassMap.isCompact_range_inter`
* `Casson.HeegaardLift.IsClassMap.isCompact_meetings`
* `Casson.HeegaardLift.IsClassMap.finite_meetings`
* `Casson.HeegaardLift.IsClassMap.exists_isotopy_hasIntersectionNumber`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {q : ↥(surfaceRepresentations g) → N} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {A B : Type*} {p₁ : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} → A}
  {p₂ : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} → B} {r₁ : A → N} {r₂ : B → N}

/-- The restriction of an irreducible tuple of a handlebody, as a representation of the surface. -/
def restrictionRep {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : handlebodyImage w ⊆ surfaceRepresentations g)
    (u : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u}) : ↥(surfaceRepresentations g) :=
  ⟨restriction w u.1, hw ⟨u.1, u.2, rfl⟩⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The image of the locus of a handlebody among the classes. -/
theorem range_eq_image {C : Type*} {p : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u} → C}
    {r : C → N} {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : handlebodyImage w ⊆ surfaceRepresentations g) (hp : Surjective p)
    (hr : ∀ u, r (p u) = q (restrictionRep hw u)) :
    range r = q '' (Subtype.val ⁻¹' handlebodyImage w) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    obtain ⟨u, rfl⟩ := hp c
    exact ⟨restrictionRep hw u, ⟨u.1, u.2, rfl⟩, (hr u).symm⟩
  · rintro _ ⟨x, ⟨u, hu, hux⟩, rfl⟩
    exact ⟨p ⟨u, hu⟩, by rw [hr]; exact congrArg q (Subtype.ext hux)⟩

namespace IsClassMap

variable (hq : IsClassMap n q) (h : IsSplittingPair wU wV)
  (hr₁ : ∀ u, r₁ (p₁ u) = q (restrictionRep h.handlebodyImage_left_subset u))
  (hr₂ : ∀ u, r₂ (p₂ u) = q (restrictionRep h.handlebodyImage_right_subset u))

include hq hr₁ hr₂

/-- The images of the loci of the two handlebodies meet in a compact set. -/
theorem isCompact_range_inter (hp₁ : Surjective p₁) (hp₂ : Surjective p₂) :
    IsCompact (range r₁ ∩ range r₂) := by
  rw [range_eq_image _ hp₁ hr₁, range_eq_image _ hp₂ hr₂]
  refine hq.isCompact_image_inter ?_ h.handlebodyImage_left_subset h.isCompact_inter
  rintro _ ⟨v, hv, rfl⟩ k
  exact ⟨conjugate k v, hv.conj k, wordMap_conjugate wV k v⟩

variable [TopologicalSpace A] [TopologicalSpace B]

/-- After an equivariant isotopy the meetings of the loci of the handlebodies form a compact
set. -/
theorem isCompact_meetings (hp₁ : Surjective p₁) (hp₁c : Continuous p₁) (hp₂ : Surjective p₂)
    (hp₂c : Continuous p₂) (hp₂k : ∀ u v k, conjugate k u.1 = v.1 → p₂ u = p₂ v)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) {η : N → N}
    (hη : ∀ x : ↥(surfaceRepresentations g), η (q x) = q ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩) :
    IsCompact {p : A × B | η (r₁ p.1) = r₂ p.2} := by
  set Q := {x : ℝ × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) | x.1 ∈ Icc 0 1 ∧
      x.2 ∈ irreduciblePairs g ∧
        Φ x.1 ((fun _ y => y) (1 - x.1) (restriction wU x.2.1)) = restriction wV x.2.2} ∩
    {x | x.1 = 1} with hQ
  have hQc : IsCompact Q :=
    (h.isCompact_isotopy_meetings (QuaternionExample.isEquivariantIsotopy_id g) hΦ).inter_right
      (isClosed_eq continuous_fst continuous_const)
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
  let P : Q → A × B := fun x => (p₁ ⟨x.1.2.1, x.2.1.2.1.1⟩, p₂ ⟨x.1.2.2, x.2.1.2.1.2⟩)
  have hPc : Continuous P :=
    (hp₁c.comp ((continuous_subtype_val.snd.fst).subtype_mk _)).prodMk
      (hp₂c.comp ((continuous_subtype_val.snd.snd).subtype_mk _))
  convert isCompact_range hPc using 1
  refine Subset.antisymm ?_ ?_
  · rintro ⟨a, b⟩ hab
    obtain ⟨u, rfl⟩ := hp₁ a
    obtain ⟨v, rfl⟩ := hp₂ b
    change η (r₁ (p₁ u)) = r₂ (p₂ v) at hab
    rw [hr₁, hr₂, hη] at hab
    obtain ⟨k, hk⟩ := (hq.eq_iff _ _).1 hab.symm
    have hk' : restriction wV (conjugate k v.1) = Φ 1 (restriction wU u.1) :=
      (wordMap_conjugate wV k v.1).trans hk
    refine ⟨⟨(1, (u.1, conjugate k v.1)),
      ⟨right_mem_Icc.2 zero_le_one, ⟨u.2, v.2.conj k⟩, hk'.symm⟩, rfl⟩, ?_⟩
    refine Prod.ext rfl ?_
    show p₂ ⟨conjugate k v.1, _⟩ = p₂ v
    exact (hp₂k v ⟨_, v.2.conj k⟩ k rfl).symm
  · rintro _ ⟨⟨⟨t, u, v⟩, ⟨-, hirr, hx⟩, ht : t = 1⟩, rfl⟩
    subst ht
    show η (r₁ (p₁ ⟨u, hirr.1⟩)) = r₂ (p₂ ⟨v, hirr.2⟩)
    rw [hr₁, hr₂, hη]
    exact congrArg q (Subtype.ext hx)

/-- A transverse compactly supported isotopy leaves finitely many meetings. -/
theorem finite_meetings [IsManifold (𝓡 n) ∞ N] {a b : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin a)) A]
    [IsManifold (𝓡 a) ∞ A] [ChartedSpace (EuclideanSpace ℝ (Fin b)) B] [IsManifold (𝓡 b) ∞ B]
    (hp₁ : Surjective p₁) (hp₁c : Continuous p₁) (hp₂ : Surjective p₂)
    (hp₂c : Continuous p₂) (hp₂k : ∀ u v k, conjugate k u.1 = v.1 → p₂ u = p₂ v)
    (hdim : a + b = n) (hr₁s : ContMDiff (𝓡 a) (𝓡 n) ∞ r₁) (hr₂s : ContMDiff (𝓡 b) (𝓡 n) ∞ r₂)
    {ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ)
    (ht : Manifold.Transverse (𝓡 a) (𝓡 b) (𝓡 n) (ψ 1 ∘ r₁) r₂) :
    {p : A × B | ψ 1 (r₁ p.1) = r₂ p.2}.Finite := by
  obtain ⟨Φ, hΦ, hΦq⟩ := hq.exists_isEquivariantIsotopy_lift hψ
  exact ht.finite_meetings hdim ((ψ 1).contMDiff.comp hr₁s) hr₂s
    (hq.isCompact_meetings h hr₁ hr₂ hp₁ hp₁c hp₂ hp₂c hp₂k hΦ (η := ψ 1) fun x =>
      (hΦq x).choose_spec.symm)

omit hr₁ hr₂ [TopologicalSpace A] [TopologicalSpace B] in
/-- A splitting pair has an intersection number whose isotopy induces one of the classes. -/
theorem exists_isotopy_hasIntersectionNumber (h : IsSplittingPair wU wV) :
    ∃ (ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
      (Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) (k : ℤ)
      (hΦ : IsEquivariantIsotopy Φ), Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ ∧
        HasIntersectionNumber wU wV Φ k ∧
        ∀ x : ↥(surfaceRepresentations g),
          ψ 1 (q x) = q ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩ := by
  obtain ⟨k, Φ, hΦk⟩ := h.exists_hasIntersectionNumber
  obtain ⟨ψ, hψ, hψq⟩ := hq.exists_isotopy_descend hΦk.2.1
  exact ⟨ψ, Φ, k, hΦk.2.1, hψ, hΦk, fun x => hψq 1 x⟩

end IsClassMap

end Casson.HeegaardLift

end
