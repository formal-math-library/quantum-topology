/-
The Harish-Chandra homomorphism and the infinitesimal characters.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Uniqueness
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism

/-!
# The Harish-Chandra homomorphism

Let `L` be a semisimple Lie algebra with a Cartan subalgebra `H` and a base of its roots, and let
`N` be the sum of the root spaces of the positive roots.  Every element `z` of the centre of `U(L)`
is congruent to exactly one element `γ(z)` of `U(H)` modulo the right ideal `N U(L)`.  So `γ` is a
homomorphism of algebras, and the infinitesimal characters, its values at the points `λ + ρ`, are
characters of the centre.

## Main results

* `ComplementaryLemmas.HarishChandra.existsUnique_sub_mem`: the element `γ(z)` exists and is unique.
* `ComplementaryLemmas.HarishChandra.exists_algHom_harishChandraHom`: the map `γ` is a homomorphism.
* `ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter`: so are the infinitesimal
  characters.
-/

open LieModule Module LieAlgebra LieAlgebra.IsKilling UniversalEnvelopingAlgebra
open FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The sum of the root spaces of the positive roots. -/
abbrev positiveRootSpaces : Submodule K L :=
  ⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule

variable {H}

/-- A root space has the height of the root as degree. -/
theorem rootSpace_le_gradedPart {S : Set ℤ} (i : H.root) (hi : b.height i ∈ S) :
    (rootSpace H (i : Weight K H L)).toSubmodule ≤
      gradedPart (principalElement b : L) S := by
  refine fun x hx ↦ Submodule.mem_iSup_of_mem (b.height i) (Submodule.mem_iSup_of_mem hi ?_)
  rw [End.mem_eigenspace_iff, ad_apply]
  exact (lie_eq_smul_of_mem_rootSpace hx _).trans (congrArg (· • x) (root_principalElement b i))

/-- The Cartan subalgebra has degree zero. -/
theorem cartan_le_gradedPart {S : Set ℤ} (hS : 0 ∈ S) :
    H.toSubmodule ≤ gradedPart (principalElement b : L) S := by
  refine fun x hx ↦ Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem hS ?_)
  rw [End.mem_eigenspace_iff, ad_apply, Int.cast_zero, zero_smul]
  exact congrArg Subtype.val (trivial_lie_zero H H (principalElement b) ⟨x, hx⟩)

/-- The Lie algebra is the sum of the Cartan subalgebra, the root spaces of the positive roots and
those of the other roots. -/
theorem sup_rootSpaces_eq_top :
    H.toSubmodule ⊔ (positiveRootSpaces H b ⊔
      ⨆ (i : H.root) (_ : ¬b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule) = ⊤ := by
  have htop := congrArg LieSubmodule.toSubmodule
    (cartan_sup_iSup_rootSpace_eq_top (K := K) (L := L) (H := H))
  rw [LieSubmodule.top_toSubmodule, LieSubmodule.sup_toSubmodule] at htop
  refine eq_top_iff.2 (htop.ge.trans (sup_le_sup_left ?_ _))
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α ↦ ?_
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun hα ↦ ?_
  let i : H.root := ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩
  by_cases hi : b.IsPos i
  · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)

/-- The Lie algebra is the sum of its graded parts. -/
theorem gradedPart_univ : gradedPart (K := K) (principalElement b : L) Set.univ = ⊤ :=
  eq_top_iff.2 <| (sup_rootSpaces_eq_top b).ge.trans <| sup_le (cartan_le_gradedPart b trivial) <|
    sup_le (iSup₂_le fun i _ ↦ rootSpace_le_gradedPart b i trivial)
      (iSup₂_le fun i _ ↦ rootSpace_le_gradedPart b i trivial)

omit [IsKilling K L] [FiniteDimensional K L] in
/-- A part of a grading is equal to each subspace of it that has a complement in the other parts. -/
theorem gradedPart_eq {θ : L} {S : Set ℤ} {A B : Submodule K L} (hA : A ≤ gradedPart θ S)
    (hB : B ≤ gradedPart θ Sᶜ) (h : A ⊔ B = ⊤) : gradedPart θ S = A := by
  refine le_antisymm (fun x hx ↦ ?_) hA
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ A ⊔ B)
  have h0 := Submodule.disjoint_def.1 (((End.eigenspaces_iSupIndep (ad K L θ)).comp
    Int.cast_injective).disjoint_biSup_biSup disjoint_compl_right) c
    ((Submodule.add_mem_iff_right _ (hA ha)).1 hx) (hB hc)
  rwa [h0, add_zero]

/-- The part of degree zero is the Cartan subalgebra. -/
theorem gradedPart_zero : gradedPart (K := K) (principalElement b : L) {0} = H.toSubmodule :=
  gradedPart_eq (cartan_le_gradedPart b rfl) (sup_le
    (iSup₂_le fun i _ ↦ rootSpace_le_gradedPart b i (b.height_ne_zero i))
    (iSup₂_le fun i _ ↦ rootSpace_le_gradedPart b i (b.height_ne_zero i)))
    (sup_rootSpaces_eq_top b)

/-- The part of positive degree is the sum of the root spaces of the positive roots. -/
theorem gradedPart_pos :
    gradedPart (K := K) (principalElement b : L) {n | 0 < n} = positiveRootSpaces H b :=
  gradedPart_eq (iSup₂_le fun i hi ↦ rootSpace_le_gradedPart b i hi)
    (sup_le (cartan_le_gradedPart b (lt_irrefl (0 : ℤ)))
      (iSup₂_le fun i hi ↦ rootSpace_le_gradedPart b i hi))
    ((sup_left_comm _ _ _).trans (sup_rootSpaces_eq_top b))

/-- **The projection of Harish-Chandra is defined.**  An element of the centre of the enveloping
algebra is congruent to exactly one element of the enveloping algebra of the Cartan subalgebra
modulo the right ideal that the root spaces of the positive roots generate. -/
theorem existsUnique_sub_mem (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    ∃! u : UniversalEnvelopingAlgebra K H,
      (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
        (positiveRootSpaces H b).map (ι K).toLinearMap * ⊤ := by
  rw [← gradedPart_pos]
  obtain ⟨u, hu⟩ := exists_sub_mem_positiveIdeal (gradedPart_univ b) (gradedPart_zero b)
    (Subalgebra.mem_center_iff.1 z.2 (ι K (principalElement b : L)))
  refine ⟨u, hu, fun v hv ↦ sub_eq_zero.1 (eq_zero_of_mem_positiveIdeal (gradedPart_univ b)
    (gradedPart_zero b) ?_)⟩
  have h := sub_mem hu hv
  rwa [sub_sub_sub_cancel_left, ← map_sub] at h

/-- An element of the enveloping algebra of the Cartan subalgebra that is congruent to an element of
the centre is its image under the Harish-Chandra homomorphism. -/
theorem harishChandraHom_eq {z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)}
    {u : UniversalEnvelopingAlgebra K H}
    (h : (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
      (positiveRootSpaces H b).map (ι K).toLinearMap * ⊤) : harishChandraHom H b z = u := by
  have hz := existsUnique_sub_mem b z
  have h1 : harishChandraHom H b z = hz.exists.choose := dif_pos hz
  exact h1.trans (hz.unique hz.exists.choose_spec h)

/-- An element of the centre is congruent to its image under the Harish-Chandra homomorphism. -/
theorem sub_harishChandraHom_mem (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) (harishChandraHom H b z) ∈
      (positiveRootSpaces H b).map (ι K).toLinearMap * ⊤ := by
  obtain ⟨u, hu, -⟩ := existsUnique_sub_mem b z
  rwa [harishChandraHom_eq b hu]

/-- **The Harish-Chandra homomorphism is a homomorphism** of algebras. -/
theorem exists_algHom_harishChandraHom :
    ∃ γ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] UniversalEnvelopingAlgebra K H,
      ∀ z, γ z = harishChandraHom H b z := by
  have hadd (z w) :
      harishChandraHom H b (z + w) = harishChandraHom H b z + harishChandraHom H b w := by
    refine harishChandraHom_eq b ?_
    have h := add_mem (sub_harishChandraHom_mem b z) (sub_harishChandraHom_mem b w)
    rwa [← add_sub_add_comm, ← map_add] at h
  have halg (r) : harishChandraHom H b (algebraMap K _ r) = algebraMap K _ r := by
    refine harishChandraHom_eq b ?_
    rw [AlgHom.commutes]
    exact (sub_self (algebraMap K (UniversalEnvelopingAlgebra K L) r)).symm ▸ zero_mem _
  have hmul (z w) :
      harishChandraHom H b (z * w) = harishChandraHom H b z * harishChandraHom H b w := by
    refine harishChandraHom_eq b ?_
    have h1 := sub_harishChandraHom_mem b z
    have h2 := sub_harishChandraHom_mem b w
    rw [← gradedPart_pos] at h1 h2 ⊢
    have h := add_mem (mul_mem_positiveIdeal h1 w) (lift_mul_mem_positiveIdeal
      (cartan_le_gradedPart b (S := {n | 0 ≤ n}) (le_refl (0 : ℤ))) (harishChandraHom H b z) h2)
    rw [map_mul]
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at h
  exact ⟨{ toFun := harishChandraHom H b
           map_one' := by rw [← map_one (algebraMap K _), halg, map_one]
           map_mul' := hmul
           map_zero' := by rw [← map_zero (algebraMap K _), halg, map_zero]
           map_add' := hadd
           commutes' := halg }, fun z ↦ rfl⟩

/-- **The infinitesimal characters are characters** of the centre of the enveloping algebra. -/
theorem exists_algHom_infinitesimalCharacter (l : Dual K H) :
    ∃ χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K,
      ∀ z, χ z = infinitesimalCharacter H b l z := by
  obtain ⟨γ, hγ⟩ := exists_algHom_harishChandraHom b
  exact ⟨(lift K (lieCharacterEquivLinearDual.symm (l + b.rho))).comp γ, fun z ↦
    congrArg (lift K (lieCharacterEquivLinearDual.symm (l + b.rho))) (hγ z)⟩

end ComplementaryLemmas.HarishChandra
