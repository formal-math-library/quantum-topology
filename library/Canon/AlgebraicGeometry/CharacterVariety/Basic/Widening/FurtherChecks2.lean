import Canon.AlgebraicGeometry.CharacterVariety.Basic


namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]
  (Γ : Type*) [Group Γ] (G : Subgroup (GL n k))

omit [IsAlgClosed k] in
theorem isReduced_characterRing : IsReduced (characterRing Γ G) :=
  isReduced_of_injective (characterRing Γ G).val.toRingHom Subtype.val_injective

omit [IsAlgClosed k] in
instance : IsReduced (characterRing Γ G) := isReduced_characterRing Γ G

end Matrix.GeneralLinearGroup
