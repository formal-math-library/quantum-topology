import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Existence
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineProduct

/-!
# A proper morphism through products of projective lines

For a proper morphism `f : Y ⟶ Y'` of schemes of finite type over a ring and an integral closed
subscheme `Z` of `Y`, Chow's lemma gives a product `Q` of projective lines and an integral closed
subscheme `Z'` of `Y ×[A] Q` that maps isomorphically to `Z` over a non-empty open and is
closed in `Y' ×[A] Q`. This is the step of a Noetherian induction on supports that reduces a proper
morphism to projections from products with projective lines and to closed immersions.

## Main results

* `AlgebraicGeometry.exists_chow_lineProduct`.
-/

open CategoryTheory Limits TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry

/-- An immersion that is proper is a closed immersion. -/
theorem IsClosedImmersion.of_isImmersion_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsImmersion f] [IsProper f] : IsClosedImmersion f :=
  .of_isPreimmersion f f.isClosedMap.isClosed_range

/-- A morphism into a fibre product whose first component is proper and whose second is an
immersion is a closed immersion, if the second factor is separated over the base. -/
theorem IsClosedImmersion.lift_of_isProper_of_isImmersion {X Y Q S : Scheme.{u}} {a : Y ⟶ S}
    {t : Q ⟶ S} [IsSeparated t] (k : X ⟶ pullback a t) [IsProper (k ≫ pullback.fst a t)]
    [IsImmersion (k ≫ pullback.snd a t)] : IsClosedImmersion k :=
  have := IsImmersion.of_comp k (pullback.snd a t)
  have := IsProper.of_comp k (pullback.fst a t)
  .of_isImmersion_of_isProper k

variable {A : Type u} [CommRing A]

/-- **Chow's lemma along a proper morphism.** Let `f : Y ⟶ Y'` be proper, `Y'` separated and of
finite type over a ring `A`, `Z` an integral closed subscheme of `Y`, and `C` a class of
`A`-schemes that contains the projective line and is closed under fibre products. There are a
proper member `Q` of `C`, a proper surjection `π` of an integral scheme `Z'` onto `Z` that is an
isomorphism over a non-empty open `U`, and a closed immersion `h` of `Z'` into `Y ×[A] Q` over
`π` that stays a closed immersion into `Y' ×[A] Q`. -/
theorem exists_chow_lineProduct {Y Y' Z : Scheme.{u}} (a : Y' ⟶ Spec (.of A)) [IsSeparated a]
    [LocallyOfFiniteType a] [QuasiCompact a] (f : Y ⟶ Y') [IsProper f]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hline : C (projectiveLine A).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q))
    (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z] :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A)) (Z' : Scheme.{u}) (π : Z' ⟶ Z)
      (h : Z' ⟶ pullback (f ≫ a) t) (U : Z.Opens),
      C t ∧ IsProper t ∧ IsIntegral Z' ∧ IsProper π ∧ Surjective π ∧ Nonempty U.toScheme ∧
        IsIso (π ∣_ U) ∧ IsClosedImmersion h ∧
        IsClosedImmersion
          (h ≫ pullback.map (f ≫ a) t a t f (𝟙 Q) (𝟙 _) (by simp) (by simp)) ∧
        h ≫ pullback.fst (f ≫ a) t = π ≫ i := by
  obtain ⟨Q, t, Z', π, j, U, hCt, ht, hU, hZ', hπ, hsurj, hiso, hcomp, hj, -, -⟩ :=
    exists_chow_of_exists_isImmersion (i ≫ f ≫ a) C
      (fun _ _ y _ => exists_isImmersion_lineProduct C hline hprod y) hprod
  let h : Z' ⟶ pullback (f ≫ a) t := pullback.lift (π ≫ i) j (by rw [Category.assoc]; exact hcomp)
  have hfst : h ≫ pullback.fst (f ≫ a) t = π ≫ i := pullback.lift_fst _ _ _
  have hsnd : h ≫ pullback.snd (f ≫ a) t = j := pullback.lift_snd _ _ _
  let m := pullback.map (f ≫ a) t a t f (𝟙 Q) (𝟙 _) (by simp) (by simp)
  have hmfst : (h ≫ m) ≫ pullback.fst a t = π ≫ i ≫ f := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hfst, Category.assoc]
  have hmsnd : (h ≫ m) ≫ pullback.snd a t = j := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, hsnd]
  refine ⟨Q, t, Z', π, h, U, hCt, ht, hZ', hπ, hsurj, hU, hiso, ?_, ?_, hfst⟩
  · have : IsProper (h ≫ pullback.fst (f ≫ a) t) := hfst ▸ inferInstance
    have : IsImmersion (h ≫ pullback.snd (f ≫ a) t) := hsnd ▸ hj
    exact .lift_of_isProper_of_isImmersion h
  · have : IsProper ((h ≫ m) ≫ pullback.fst a t) := hmfst ▸ inferInstance
    have : IsImmersion ((h ≫ m) ≫ pullback.snd a t) := hmsnd ▸ hj
    exact .lift_of_isProper_of_isImmersion (h ≫ m)

end AlgebraicGeometry
