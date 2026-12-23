/-
Tests for the equivalence of homology cylinders and the set of classes.
-/
import Canon.HomologyCylinder.Equivalence
import Canon.HomologyCylinder.NilpotentAut.Sanity
import Canon.Lemmas.HomologyCylinder.ClassesMonoid
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.HomologyCylinder.Intertwining
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.MirrorBall
import Canon.Lemmas.HomologyCylinder.TwistedCylinder
import Canon.HomologyCylinder.Surface.Sanity

/-!
# Tests for the equivalence of homology cylinders

An equivalence is a homeomorphism matching both pairs of embeddings, and it preserves the
relation between the two maps of fundamental groups.  Cylinders of a Dehn twist and of the
identity are not equivalent, though a homeomorphism matches their tops and bottom images, so
there are at least two classes on the holed torus; the ball and its mirror image are equivalent.
The classes are a monoid under the product with the trivial cylinder as unit and receive the
mapping class group; in genus `0` the closures have no first homology.
-/

noncomputable section

namespace HomologyCylinder.Sanity

open CategoryTheory AlgebraicTopology TopManifold Set

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- A homeomorphism intertwining the embeddings preserves the orientation. -/
theorem equivalent_iff (M N : HomologyCylinder S) :
    Equivalent M N ↔
      ∃ h : M.carrier ≃ₜ N.carrier, (∀ x, h (M.plus x) = N.plus x) ∧
        ∀ x, h (M.minus x) = N.minus x :=
  ⟨fun ⟨h, hp, hm, _⟩ => ⟨h, hp, hm⟩, fun ⟨h, hp, hm⟩ => equivalent_of_homeomorph h hp hm⟩

/-- Equivalent cylinders need not be equal: the ball and its mirror image. -/
theorem exists_equivalent_ne : ∃ (S : Surface.OneBoundary 0) (M N : HomologyCylinder S),
    M ≠ N ∧ Equivalent M N := by
  obtain ⟨S, M, N, hne, h, hp, hm⟩ := exists_mirrorPair
  exact ⟨S, M, N, hne, equivalent_of_homeomorph h hp hm⟩

/-- Matching the tops and the bottom as a set is not enough: the cylinder of a twist is not
equivalent to the straight one. -/
theorem exists_top_matched_not_equivalent :
    ∃ (S : Surface.OneBoundary 1) (M N : HomologyCylinder S) (h : M.carrier ≃ₜ N.carrier),
      (∀ x, h (M.plus x) = N.plus x) ∧ h '' range M.minus = range N.minus ∧ ¬Equivalent M N := by
  obtain ⟨S, M, N, h, hP, hr, hne⟩ := exists_topMatchedPair
  exact ⟨S, M, N, h, hP, hr, fun ⟨e, he, he', _⟩ => hne ⟨e, he, he'⟩⟩

/-- Equivalent cylinders induce the same relation between their two maps of fundamental
groups. -/
theorem piPlus_eq_piMinus_comp_of_equivalent {M N : HomologyCylinder S} (h : Equivalent M N)
    {f : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint}
    (hf : M.piPlus = M.piMinus.comp f) : N.piPlus = N.piMinus.comp f := by
  obtain ⟨e, hp, hm, -⟩ := h
  have e1 := mapOfEq_comp_piPlus M (e : C(M.carrier, N.carrier)) N.plus hp (hp S.basepoint) rfl
  have e2 := mapOfEq_comp_piMinus M (e : C(M.carrier, N.carrier)) N.minus hm (hp S.basepoint)
    (N.eq_on_boundary S.basepoint S.basepoint_mem).symm
  rw [FundamentalGroup.mapOfEq_rfl] at e1
  rw [show N.piPlus = _ from e1.symm, show N.piMinus = _ from e2.symm, hf, MonoidHom.comp_assoc]

/-- Classes are equal exactly for equivalent cylinders. -/
theorem mk_eq_mk_iff (M N : HomologyCylinder S) :
    (⟦M⟧ : Classes S) = ⟦N⟧ ↔ Equivalent M N :=
  Quotient.eq

/-- The cylinders of the identity and of a Dehn twist have different classes. -/
theorem exists_classes_ne : ∃ (S : Surface.OneBoundary 1) (M N : HomologyCylinder S),
    IsMappingCylinder 1 N ∧ ¬Equivalent M N ∧ (⟦M⟧ : Classes S) ≠ ⟦N⟧ := by
  obtain ⟨S, φ, hn, -⟩ := Surface.OneBoundary.Sanity.exists_twist_nontrivial
  obtain ⟨M, hM⟩ := exists_isMappingCylinder φ
  obtain ⟨N, hN⟩ := exists_isMappingCylinder (S := S) 1
  have hne : ¬Equivalent M N := fun h => by
    have e1 := piPlus_eq_piMinus_comp_of_equivalent h (piPlus_eq_piMinus_comp_piMap hM)
    have e2 := piPlus_eq_piMinus_comp_piMap hN
    rw [show (S.piMap (QuotientGroup.mk (1 : S.homeoGroup))).1.toMonoidHom = MonoidHom.id _ from
      S.loopMap_one] at e2
    refine hn (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_))
    obtain ⟨b⟩ := S.nonempty_freeGroupBasis
    refine (N.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two 1).2.1 ?_
    exact congrArg QuotientGroup.mk (DFunLike.congr_fun (e1.symm.trans e2) x)
  exact ⟨S, M, N, hN, hne, fun h => hne ((mk_eq_mk_iff M N).1 h)⟩

/-- On the holed torus there are at least two classes. -/
theorem exists_nontrivial_classes :
    ∃ S : Surface.OneBoundary 1, Nontrivial (Classes S) := by
  obtain ⟨S, M, N, -, -, h⟩ := exists_classes_ne
  exact ⟨S, ⟨_, _, h⟩⟩

/-- The classes form a monoid under the product, with the trivial cylinder as unit, and the
mapping cylinder gives a homomorphism from the mapping class group. -/
theorem exists_monoid_product_unit_hom (S : Surface.OneBoundary g) :
    ∃ inst : Monoid (Classes S),
      letI := inst
      ∃ c : S.MappingClassGroup →* Classes S,
        (∀ M N : HomologyCylinder S, ∃ P, IsProduct M N P) ∧
        (∀ M N P : HomologyCylinder S, IsProduct N M P →
          (⟦M⟧ : Classes S) * ⟦N⟧ = (⟦P⟧ : Classes S)) ∧
        (∀ M : HomologyCylinder S, IsMappingCylinder 1 M → (⟦M⟧ : Classes S) = 1) ∧
        ∀ φ : S.homeoGroup, ∃ M, IsMappingCylinder φ M ∧
          c (QuotientGroup.mk φ) = (⟦M⟧ : Classes S) := by
  obtain ⟨inst, c, hmul, hone, hc⟩ := exists_monoid_classes S
  let := inst
  exact ⟨inst, c, fun M N => exists_isProduct N M, hmul, hone,
    fun φ => (exists_isMappingCylinder φ).imp fun M hM => ⟨hM, hc φ M hM⟩⟩

/-- Homeomorphic cylinders can have different classes: the embeddings count. -/
theorem exists_homeomorphic_classes_ne : ∃ (S : Surface.OneBoundary 1) (M N : HomologyCylinder S),
    Nonempty (M.carrier ≃ₜ N.carrier) ∧ (⟦M⟧ : Classes S) ≠ ⟦N⟧ := by
  obtain ⟨S, M, N, h, -, -, hne⟩ := exists_top_matched_not_equivalent
  exact ⟨S, M, N, ⟨h⟩, fun e => hne ((mk_eq_mk_iff M N).1 e)⟩

/-- In genus `0` the closure of every cylinder is a closed 3-manifold without first homology, as a
homology sphere is. -/
theorem closure_genus_zero (S : Surface.OneBoundary 0) (M : HomologyCylinder S) :
    IsClosedManifold 3 M.Closure ∧
      Subsingleton ((singularHomologyB ℤ 1).obj (TopCat.of M.Closure)) := by
  refine ⟨M.isClosedManifold_closure, ⟨fun a b => ?_⟩⟩
  obtain ⟨-, -, e, -⟩ := S.exists_boundaryBasis
  obtain ⟨u, rfl⟩ := M.closurePlus_surjective a
  obtain ⟨v, rfl⟩ := M.closurePlus_surjective b
  obtain ⟨u, rfl⟩ := (Surface.OneBoundary.basisClass_bijective (FreeGroupBasis.ofRepr e)).2 u
  obtain ⟨v, rfl⟩ := (Surface.OneBoundary.basisClass_bijective (FreeGroupBasis.ofRepr e)).2 v
  rw [Subsingleton.elim u v]

/-- Equivalent cylinders have the same `σ_n` for every `n`. -/
theorem nilpotentAut_eq_of_equivalent {M N : HomologyCylinder S} (h : Equivalent M N) (n : ℕ) :
    M.nilpotentAut n = N.nilpotentAut n := by
  obtain ⟨e, hp, hm, -⟩ := h
  have e1 := mapOfEq_comp_piPlus M (e : C(M.carrier, N.carrier)) N.plus hp (hp S.basepoint) rfl
  have e2 := mapOfEq_comp_piMinus M (e : C(M.carrier, N.carrier)) N.minus hm (hp S.basepoint)
    (N.eq_on_boundary S.basepoint S.basepoint_mem).symm
  rw [FundamentalGroup.mapOfEq_rfl] at e1
  refine (N.nilpotentAut_eq fun x => ?_).symm
  simp only [show N.piPlus = _ from e1.symm, show N.piMinus = _ from e2.symm,
    Group.map_lowerCentralQuotient_comp, piMinus_nilpotentAut]

/-- Products of equivalent cylinders are equivalent. -/
theorem equivalent_of_isProduct {M M' N N' P P' : HomologyCylinder S} (hM : Equivalent M M')
    (hN : Equivalent N N') (hP : IsProduct N M P) (hP' : IsProduct N' M' P') :
    Equivalent P P' := by
  obtain ⟨inst, c, hmul, -⟩ := exists_monoid_classes S
  let := inst
  refine Quotient.exact (?_ : (⟦P⟧ : Classes S) = ⟦P'⟧)
  rw [← hmul M N P hP, ← hmul M' N' P' hP', show (⟦M⟧ : Classes S) = ⟦M'⟧ from Quotient.sound hM,
    show (⟦N⟧ : Classes S) = ⟦N'⟧ from Quotient.sound hN]

/-- A homeomorphism matching the top embeddings alone does not identify classes. -/
theorem exists_top_matched_classes_ne :
    ∃ (S : Surface.OneBoundary 1) (M N : HomologyCylinder S) (h : M.carrier ≃ₜ N.carrier),
      (∀ x, h (M.plus x) = N.plus x) ∧ (⟦M⟧ : Classes S) ≠ ⟦N⟧ := by
  obtain ⟨S, M, N, h, hp, -, hne⟩ := exists_top_matched_not_equivalent
  exact ⟨S, M, N, h, hp, fun e => hne (Quotient.exact e)⟩

/-- `σ_n` descends to the classes. -/
theorem exists_classes_invariant (n : ℕ) :
    ∃ σ : Classes S → MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1)),
      ∀ M : HomologyCylinder S, σ ⟦M⟧ = M.nilpotentAut n :=
  ⟨Quotient.lift (fun M => M.nilpotentAut n) fun _ _ h => nilpotentAut_eq_of_equivalent h n,
    fun _ => rfl⟩

end HomologyCylinder.Sanity

end
