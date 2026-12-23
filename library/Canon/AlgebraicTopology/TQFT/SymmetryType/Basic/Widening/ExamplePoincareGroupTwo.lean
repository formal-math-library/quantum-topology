import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic

namespace Minkowski

/-- A Poincaré group in spacetime dimension `2` exists, and one is the split double cover: its
carrier is `identityComponent 2 × ℤˣ` (up to a group isomorphism `e`) and its covering
homomorphism is the first projection. The kernel of the cover is `{1} × ℤˣ`, of order two.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered.
Catalogue: qt-def-poincar-group. -/
theorem exists_poincareGroup_two_split :
    ∃ P : PoincareGroup 2, ∃ e : P.G ≃* (identityComponent 2 × ℤˣ),
      ∀ g : P.G, P.cover g = (e g).1 :=
  ⟨{ G := identityComponent 2 × ℤˣ
     cover := MonoidHom.fst _ _
     surjective_cover := Prod.fst_surjective
     isCoveringMap := fun _ =>
       IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤˣ)
         ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
           (Homeomorph.Set.univ _).trans
             ((Homeomorph.Set.univ (identityComponent 2)).symm.prodCongr (.refl ℤˣ)),
           fun _ => rfl⟩
     card_ker := by
       rw [MonoidHom.ker_fst, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
         Subgroup.card_bot, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int,
         one_mul]
     connectedSpace_of_le := fun h => absurd h (by norm_num)
     exists_section_of_le := fun _ =>
       ⟨MonoidHom.inl _ _, continuous_id.prodMk continuous_const, rfl⟩ },
    MulEquiv.refl _, fun _ => rfl⟩

end Minkowski
