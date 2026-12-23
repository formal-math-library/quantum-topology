import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity

namespace CategoryTheory.MonoidalCategory

open PivotalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Traces

variable [LeftRigidCategory C] [PivotalCategory C]

/-- The left pivotal trace `ε_{X*} ∘ (1 ⊗ i_X f) ∘ η_X` of `f : X ⟶ X`, the loop closed on the
left.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.4, unnumbered. -/
def pivotalLeftTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁX : C) X ≫ (ᘁX : C) ◁ (f ≫ (pivot X).hom) ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)

/-- The right pivotal trace `ε_X ∘ (f i_X⁻¹ ⊗ 1) ∘ η_{X*}` of `f : X ⟶ X`, the loop closed on
the right.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.4, unnumbered. -/
def pivotalRightTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ ((pivot X).inv ≫ f) ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X

/-- The spherical axiom of `IsSpacialPivotal` is the agreement of the two traces. -/
theorem pivotalLeftTrace_eq_rightTrace [IsSpacialPivotal C] {A : C} (f : A ⟶ A) :
    pivotalLeftTrace f = pivotalRightTrace f :=
  IsSpacialPivotal.spherical f

end Traces

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The value of the pairing at the two identities is the loop
`ev_X ∘ (p⁻¹ ⊗ 1) ∘ coev_{ᘁX}`. -/
theorem homPairing_id_id {X : C} [HasLeftDual X] [HasLeftDual (ᘁX : C)]
    (p : X ≅ (ᘁ(ᘁX : C) : C)) :
    homPairing k p (𝟙 X) (𝟙 (ᘁX : C)) =
      η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ p.inv ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
  simp [homPairing]

variable [LeftRigidCategory C]

/-- For the pivotal structure of `C`, the dimension `d_X = (1_X, 1_{X*})` is invariant under
isomorphism of `X`. -/
theorem homPairing_pivot_id_eq_of_iso [PivotalCategory C] {X Y : C} (f : X ≅ Y) :
    homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = homPairing k (pivot Y) (𝟙 Y) (𝟙 (ᘁY : C)) := by
  have hn : leftAdjointMate (leftAdjointMate f.inv) =
      (pivot Y).inv ≫ f.inv ≫ (pivot X).hom := by
    rw [Iso.eq_inv_comp]
    exact (pivot_naturality f.inv).symm
  have hY : (pivot Y).inv =
      leftAdjointMate (leftAdjointMate f.inv) ≫ (pivot X).inv ≫ f.hom := by
    rw [hn]
    simp
  rw [homPairing_id_id, homPairing_id_id, hY]
  simp only [comp_whiskerRight, Category.assoc]
  conv_rhs =>
    rw [← leftAdjointMate_comp_evaluation f.hom, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← coevaluation_comp_leftAdjointMate_assoc,
      ← comp_whiskerRight_assoc, ← comp_leftAdjointMate, ← comp_leftAdjointMate]
  simp [leftAdjointMate_id]

/-- For the pivotal structure of `C`, the dimension `d_X = (1_X, 1_{X*})` of an isomorphism
class does not depend on the representative:
at the representative `x.out` of a class `x` it equals its value at any object
`X` of the class, so the choice of `Quotient.out` is immaterial. -/
theorem homPairing_pivot_id_out_eq [PivotalCategory C] (x : Quotient (isIsomorphicSetoid C))
    (X : C) (hX : Quotient.mk (isIsomorphicSetoid C) X = x) :
    homPairing k (pivot x.out) (𝟙 x.out) (𝟙 (ᘁx.out : C)) =
      homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) := by
  subst hX
  obtain ⟨e⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid C) X).out X :=
    Quotient.mk_out (s := isIsomorphicSetoid C) X
  exact homPairing_pivot_id_eq_of_iso k e

/-- The dimension `d_X` of an isomorphism class of objects, for the pivotal structure of `C`:
the value `(1_X, 1_{X*})` at any object `X` of the class.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.1). -/
noncomputable def classDim [PivotalCategory C] (x : Quotient (isIsomorphicSetoid C)) :
    𝟙_ C ⟶ 𝟙_ C :=
  Quotient.lift (fun X : C => homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)))
    (fun _ _ h => homPairing_pivot_id_eq_of_iso k (Nonempty.some h)) x

/-- The dimension of a class is the value at its representative `Quotient.out`. -/
theorem classDim_eq_out [PivotalCategory C] (x : Quotient (isIsomorphicSetoid C)) :
    classDim k x = homPairing k (pivot x.out) (𝟙 x.out) (𝟙 (ᘁx.out : C)) := by
  induction x using Quotient.inductionOn with
  | h X => exact (homPairing_pivot_id_out_eq k _ X rfl).symm

/-- The scalar dimension `dim X ∈ k` when `End(𝟙) = k` (`c ↦ c • 𝟙` bijective): the unique `c`
with `c • 𝟙 = (1_X, 1_{X*})`, the pivotal trace of `1_X`.
See more: kirillov-balsam-turaev-viro-extended-tqft, §1, prose, unnumbered. -/
noncomputable def scalarDim (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)))
    [PivotalCategory C] (X : C) : k :=
  (Equiv.ofBijective _ hk).symm (homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)))

/-- When `End(𝟙) = k`, `(1_X, 1_{X*}) = dim X • 𝟙`. This holds by the definition of `scalarDim`
and uses no property of `pivot`; that this value is the pivotal trace of `1_X` is
`homPairing_pivot_id_eq_rightTrace`. -/
theorem homPairing_pivot_id_eq_scalarDim_smul
    (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))) [PivotalCategory C] (X : C) :
    homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = scalarDim k hk X • 𝟙 (𝟙_ C) :=
  ((Equiv.ofBijective _ hk).apply_symm_apply _).symm

/-- When `End(𝟙) = k`, `dim X` is the only scalar `c` with `(1_X, 1_{X*}) = c • 𝟙`. -/
theorem existsUnique_homPairing_pivot_id_eq_smul
    (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))) [PivotalCategory C] (X : C) :
    ∃! c : k, homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = c • 𝟙 (𝟙_ C) :=
  ⟨scalarDim k hk X, homPairing_pivot_id_eq_scalarDim_smul k hk X, fun _ hc =>
    hk.1 (hc.symm.trans (homPairing_pivot_id_eq_scalarDim_smul k hk X))⟩

/-- For the pivotal structure of `C` and `End(𝟙) = k`, the scalar dimension is invariant under
isomorphism. -/
theorem scalarDim_eq_of_iso (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)))
    [PivotalCategory C] {X Y : C} (f : X ≅ Y) : scalarDim k hk X = scalarDim k hk Y := by
  simp only [scalarDim, homPairing_pivot_id_eq_of_iso k f]

/-- `(1_X, 1_{X*})` is the right pivotal trace of the identity (for any pivotal structure). -/
theorem homPairing_pivot_id_eq_rightTrace [PivotalCategory C] (X : C) :
    homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = pivotalRightTrace (𝟙 X) := by
  rw [homPairing_id_id, pivotalRightTrace, Category.comp_id]

/-- For a spherical pivotal structure (the left and right traces agree, Selinger's axiom (4.6)),
`(1_X, 1_{X*})` is also the left pivotal trace of the identity, the other-sided trace. -/
theorem homPairing_pivot_id_eq_leftTrace [PivotalCategory C]
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) (X : C) :
    homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = pivotalLeftTrace (𝟙 X) :=
  (homPairing_pivot_id_eq_rightTrace k X).trans (hsph _).symm

/-- For a spherical pivotal structure with `End(𝟙) = k`, `(1_X, 1_{X*})` equals `dim X • 𝟙`,
and equals both the left and the right pivotal trace of the identity. -/
theorem homPairing_pivot_id_eq_smul_and_traces
    (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C))) [PivotalCategory C]
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) (X : C) :
    homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = scalarDim k hk X • 𝟙 (𝟙_ C) ∧
      homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = pivotalLeftTrace (𝟙 X) ∧
      homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) = pivotalRightTrace (𝟙 X) :=
  ⟨homPairing_pivot_id_eq_scalarDim_smul k hk X, homPairing_pivot_id_eq_leftTrace k hsph X,
    homPairing_pivot_id_eq_rightTrace k X⟩

end CategoryTheory.MonoidalCategory
