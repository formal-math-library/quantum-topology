/-
Functions of cobordisms that respect the relations S, T and 4Tu.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.FreeSpan
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisCylinders

/-!
# Functions that respect the local relations

The morphisms of `BarNatan.Cob3l k` are combinations of cobordisms modulo the relations `S`, `T` and
`4Tu`.  A relation inside a stack of cobordisms is a relation at its bottom, so a function of the
cobordisms from `O` to `O'` is defined on the morphisms as soon as it respects the relations that
are read at the bottom.

## Main definitions and results

* `BarNatan.RespectsFourTube f`: the function `f` respects the three relations.
* `BarNatan.RespectsFourTube.exists_addMonoidHom`: then it extends to the morphisms.
-/

open CategoryTheory

namespace BarNatan

open ComparisonTheorems.WehrliEmbedded (cylindersBeside comp_capOn)

variable {k : ℕ} {O O' O'' : Smoothing k} {M : Type*} [AddCommGroup M]

/-- A tube of `4Tu` above a cobordism may be put below it. -/
theorem Cobordism.comp_tube (C : Cobordism O O') (a b : Fin 4) :
    C.comp (Cobordism.tube O' a b) = (Cobordism.tube O a b).comp (cylindersBeside 4 C) := by
  rw [Cobordism.tube_eq_capOn, Cobordism.tube_eq_capOn, comp_capOn]

/-- A closed component stays one when another cobordism is placed atop. -/
theorem Cobordism.addClosed_comp (C : Cobordism O O') (C' : Cobordism O' O'') (g : ℕ) :
    (C.addClosed g).comp C' = (C.comp C').addClosed g :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) <| by
    change g ::ₘ C.closed + C'.closed + _ = g ::ₘ (C.closed + C'.closed + _)
    rw [Multiset.cons_add, Multiset.cons_add]
    rfl

/-- A closed component stays one when it is placed atop another cobordism. -/
theorem Cobordism.comp_addClosed (C : Cobordism O O') (C' : Cobordism O' O'') (g : ℕ) :
    C.comp (C'.addClosed g) = (C.comp C').addClosed g :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) <| by
    change C.closed + g ::ₘ C'.closed + _ = g ::ₘ (C.closed + C'.closed + _)
    rw [Multiset.add_cons, Multiset.cons_add]
    rfl

/-- A function of the cobordisms from `O` to `O'` respects the relations `S`, `T` and `4Tu`, read at
the bottom of the cobordism. -/
structure RespectsFourTube (f : Cobordism O O' → M) : Prop where
  /-- A closed sphere is zero. -/
  sphere : ∀ C, 0 ∈ C.closed → f C = 0
  /-- A closed torus is a factor of two. -/
  torus : ∀ C, f (C.addClosed 1) = f C + f C
  /-- Joining by a tube the loops `0`, `1` or the loops `2`, `3` of four gives in total the same as
  joining `0`, `2` or `1`, `3`. -/
  fourTube : ∀ D : Cobordism (O.addLoops 4) O',
    f ((Cobordism.tube O 0 1).comp D) + f ((Cobordism.tube O 2 3).comp D) =
      f ((Cobordism.tube O 0 2).comp D) + f ((Cobordism.tube O 1 3).comp D)

namespace RespectsFourTube

variable {f : Cobordism O O' → M}

/-- The extension to formal combinations vanishes on a relation between two cobordisms. -/
theorem weightSum_eq_zero_of_mem_localGen (hf : RespectsFourTube f) {P P' : Smoothing k}
    (A : Cobordism O P) {x : Cob3.freeOf P ⟶ Cob3.freeOf P'} (hx : x ∈ localGen P P')
    (B : Cobordism P' O') :
    Cob3.weightSum f (Cob3.freeMk A ≫ x ≫ Cob3.freeMk B) = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [Cob3.freeMk_comp, Cob3.freeMk_comp, Cob3.weightSum_freeMk]
    exact hf.sphere _ (Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr
      (Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl hC))))))))
  · simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub,
      Preadditive.comp_add, map_sub, map_add, Cob3.freeMk_comp, Cob3.weightSum_freeMk]
    rw [Cobordism.addClosed_comp, Cobordism.comp_addClosed, hf.torus, sub_self]
  · have htube : ∀ a b, A.comp (((Cobordism.tube P a b).comp D).comp B) =
        (Cobordism.tube O a b).comp ((cylindersBeside 4 A).comp (D.comp B)) := fun a b => by
      rw [Cobordism.comp_assoc, ← Cobordism.comp_assoc, Cobordism.comp_tube, Cobordism.comp_assoc]
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, map_add, map_neg, Cob3.freeMk_comp, Cob3.weightSum_freeMk, htube]
    rw [← add_assoc, hf.fourTube]
    abel

/-- The extension to formal combinations vanishes on the combinations that are zero modulo the local
relations. -/
theorem weightSum_eq_zero (hf : RespectsFourTube f) (x : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (hx : (CategoryTheory.Quotient.functor (localRel k)).map x = 0) : Cob3.weightSum f x = 0 := by
  have h : localRel k x 0 := (CategoryTheory.Quotient.functor_map_eq_iff _ x 0).1
    (hx.trans ((CategoryTheory.Quotient.functor (localRel k)).map_zero _ _).symm)
  change x - 0 ∈ AddSubgroup.closure _ at h
  rw [sub_zero] at h
  refine Cob3.weightSum_eq_zero_of_mem_closure _ (fun y hy => ?_) h
  obtain ⟨P, P', a, z, b, hz, rfl⟩ := hy
  refine Cob3.weightSum_eq_zero_of_mem_closure _ (fun y hy => hy)
    (Cob3.comp_mem_closure (S := {z}) (T := {y | Cob3.weightSum f y = 0}) (fun A B y hy => ?_) a b
      (AddSubgroup.subset_closure (Set.mem_singleton z)))
  rw [Set.mem_singleton_iff.1 hy]
  exact AddSubgroup.subset_closure (hf.weightSum_eq_zero_of_mem_localGen A hz B)

/-- **A function that respects the three relations at the bottom is defined on the morphisms.** -/
theorem exists_addMonoidHom (hf : RespectsFourTube f) :
    ∃ φ : (Cob3l.of O ⟶ Cob3l.of O') →+ M, ∀ C, φ (Cob3l.homMk C) = f C :=
  ⟨AddMonoidHom.liftOfSurjective
    ((CategoryTheory.Quotient.functor (localRel k)).mapAddHom (X := Cob3.freeOf O)
      (Y := Cob3.freeOf O'))
    ((CategoryTheory.Quotient.functor (localRel k)).map_surjective)
    ⟨Cob3.weightSum f, fun x hx => hf.weightSum_eq_zero x hx⟩, fun C =>
    (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (Cob3.freeMk C)).trans
      (Cob3.weightSum_freeMk f C)⟩

end RespectsFourTube

end BarNatan
