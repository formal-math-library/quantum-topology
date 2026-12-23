/-
The identity of two circles and their exchange are different morphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.Union.Entry

/-!
# Renamings of loops are not identities

Different renamings of the loops of a smoothing without boundary points are different morphisms of
`Cob3l 0`, as Khovanov's topological field theory shows.  So the identity of two circles is not
their exchange, and their difference is not its own negative, although the exchange turns it into
its negative.  Hence a relation that identifies two morphisms when isomorphisms, chosen
independently at the two ends, carry one to the other, identifies different morphisms.

## Main results

* `ComplementaryLemmas.PlanarMorphisms.khovanovCoeff_renameLoops`: the matrix of a renaming.
* `ComplementaryLemmas.PlanarMorphisms.renameLoops_injective`: different renamings are different morphisms.
* `ComplementaryLemmas.PlanarMorphisms.exchange_ne_id`: the exchange of two circles is not the identity.
* `ComplementaryLemmas.PlanarMorphisms.antisymmetric_ne_neg`: the identity minus the exchange is not its
  own negative.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {O O' : Smoothing 0}

/-- The matrix of a renaming of loops under Khovanov's topological field theory is the matrix of a
permutation: it renames the states. -/
theorem khovanovCoeff_renameLoops (a : O.Iso O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Cob3l.khovanovCoeff (renameLoops a).hom S S' =
      if S.map a.loop.toEmbedding = S' then 1 else 0 := by
  obtain ⟨T, rfl⟩ : ∃ T : Finset O.Loop, T.map a.loop.toEmbedding = S' :=
    ⟨S'.map a.loop.symm.toEmbedding, by
      rw [Finset.map_map]
      exact (congrArg (S'.map ·) (Function.Embedding.ext a.loop.apply_symm_apply)).trans
        Finset.map_refl⟩
  have h := Cobordism.khovanovEntry_transport (Smoothing.Iso.refl O) a (Cobordism.id O) S T
  rw [show S.map (Smoothing.Iso.refl O).loop.toEmbedding = S from Finset.map_refl,
    Cobordism.khovanovEntry_id] at h
  refine (Cob3l.khovanovCoeff_homMk _ _ _).trans (h.trans (if_congr ?_ rfl rfl))
  exact (Finset.map_injective a.loop.toEmbedding).eq_iff.symm

/-- **Different renamings of loops are different morphisms** of `Cob3l 0`. -/
theorem renameLoops_injective :
    Function.Injective fun a : O.Iso O' => (renameLoops a).hom := by
  intro a b h
  refine Smoothing.Iso.ext (Equiv.ext fun l => ?_)
  have h₁ := congrArg (fun f => Cob3l.khovanovCoeff f {l} {a.loop l}) h
  simp only [khovanovCoeff_renameLoops, Finset.map_singleton, Equiv.coe_toEmbedding,
    if_true, Finset.singleton_inj] at h₁
  by_contra hne
  rw [if_neg fun h' => hne h'.symm] at h₁
  exact one_ne_zero h₁

/-- The exchange of two circles, as a renaming. -/
def exchange : (Smoothing.circles 2).Iso (Smoothing.circles 2) where
  pair_eq _ := rfl
  loop := (Equiv.swap 0 1 : Fin 2 ≃ Fin 2)

/-- **The exchange of two circles is not the identity**: the two cylinders that exchange two
circles are another morphism of `Cob3l 0` than the two cylinders that keep them. -/
theorem exchange_ne_id : (renameLoops exchange).hom ≠ 𝟙 (Cob3l.of (Smoothing.circles 2)) := by
  intro h
  have h₁ := renameLoops_injective (h.trans
    (congrArg Iso.hom (renameLoops_refl (Smoothing.circles 2))).symm)
  exact absurd (DFunLike.congr_fun (congrArg Smoothing.Iso.loop h₁) (0 : Fin 2)) (by decide)

/-- The identity of two circles minus their exchange. -/
noncomputable def antisymmetric :
    Cob3l.of (Smoothing.circles 2) ⟶ Cob3l.of (Smoothing.circles 2) :=
  𝟙 _ - (renameLoops exchange).hom

/-- The identity of two circles minus their exchange is not its own negative. -/
theorem antisymmetric_ne_neg : antisymmetric ≠ -antisymmetric := by
  let S : Finset (Smoothing.circles 2).Loop := ({0} : Finset (Fin 2))
  have hS : S.map exchange.loop.toEmbedding ≠ S := fun h => one_ne_zero
    (Finset.singleton_injective ((Finset.map_singleton exchange.loop.toEmbedding _).symm.trans h) :
      (1 : Fin 2) = 0)
  have h₂ : Cob3l.khovanovCoeff antisymmetric S S = 1 := by
    refine (congrArg (fun f => Cob3l.khovanovCoeff f S S) (sub_eq_add_neg _ _)).trans
      ((Cob3l.khovanovCoeff_add _ _ _ _).trans ?_)
    rw [Cob3l.khovanovCoeff_neg, Cob3l.khovanovCoeff_id, khovanovCoeff_renameLoops, if_pos rfl,
      if_neg hS, neg_zero, add_zero]
  intro h
  have h₁ := congrArg (fun f => Cob3l.khovanovCoeff f S S) h
  simp only [Cob3l.khovanovCoeff_neg, h₂] at h₁
  omega

end ComplementaryLemmas.PlanarMorphisms
