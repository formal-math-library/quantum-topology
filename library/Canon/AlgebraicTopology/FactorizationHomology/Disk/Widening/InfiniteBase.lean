import Canon.AlgebraicTopology.FactorizationHomology.Disk

open CategoryTheory

namespace InfiniteBasedSetWidening

/-- The based set `ℕ_* = ℕ ⊔ {*}`, rendered as `Option ℕ` with base point `none`. It is an object of
`Pointed` that is infinite, so it is not an object of `Fin_*`.
See more: Lurie, *Higher Algebra*, Notation 2.0.0.2, pdf p. 165.

Catalogue: qt-def-active-and-inert-morphisms. -/
abbrev natPointed : Pointed := Pointed.of (none : Option ℕ)

/-- The shift up `ℕ_* → ℕ_*`: `* ↦ *`, `n ↦ n + 1`.
See more: Lurie, *Higher Algebra*, Notation 2.0.0.2, pdf p. 165.

Catalogue: qt-def-active-and-inert-morphisms. -/
def shiftUp : natPointed ⟶ natPointed := Pointed.Hom.mk (Option.map Nat.succ) rfl

/-- The shift down `ℕ_* → ℕ_*`: `* ↦ *`, `0 ↦ *`, `n + 1 ↦ n`.
See more: Lurie, *Higher Algebra*, Notation 2.0.0.2, pdf p. 165.

Catalogue: qt-def-active-and-inert-morphisms. -/
def shiftDown : natPointed ⟶ natPointed :=
  Pointed.Hom.mk (fun x ↦ x.bind fun n ↦ if n = 0 then none else some (n - 1)) rfl

/-- The dropped assumption fails: the based set `ℕ_*` is not finite.
See more: Lurie, *Higher Algebra*, Notation 2.0.0.2, pdf p. 165.
Catalogue: qt-def-active-and-inert-morphisms. -/
theorem natPointed_not_finite : ¬ Finite natPointed.X := fun h ↦
  not_finite_iff_infinite.mpr (inferInstanceAs (Infinite (Option ℕ))) h

/-- The dropped assumption fails, in the print's own terms: `ℕ_*` is isomorphic in `Pointed` to
no object `⟨m⟩ = Fin m ⊔ {*}` of `Fin_*`.
See more: Lurie, *Higher Algebra*, Notation 2.0.0.2, pdf p. 165.
Catalogue: qt-def-active-and-inert-morphisms. -/
theorem natPointed_not_iso_fin (m : ℕ) :
    IsEmpty (natPointed ≅ Pointed.of (none : Option (Fin m))) := by
  refine ⟨fun e ↦ natPointed_not_finite ?_⟩
  have hinv : Function.LeftInverse e.inv.toFun e.hom.toFun := fun x ↦
    congrArg (fun f : natPointed ⟶ natPointed ↦ f.toFun x) e.hom_inv_id
  exact Finite.of_injective _ hinv.injective

/-- At the infinite based set `ℕ_*`, the shift up is active (only `*` goes to `*`) and not inert
(`0` has no preimage).
See more: Lurie, *Higher Algebra*, Definition 2.1.1.8, pdf p. 174.
See more: Lurie, *Higher Algebra*, Definition 2.1.2.1, pdf p. 178.
Catalogue: qt-def-active-and-inert-morphisms. -/
theorem active_shiftUp_not_inert :
    Pointed.active shiftUp ∧ ¬ Pointed.inert shiftUp := by
  refine ⟨Set.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · cases x <;> simp [shiftUp]
  · obtain ⟨x, hx, -⟩ := h (some 0) (by simp)
    rcases x with _ | n
    · exact absurd hx (by simp [shiftUp])
    · exact absurd hx (by simp [shiftUp])

/-- At the infinite based set `ℕ_*`, the shift down is inert (each `n` has the one preimage
`n + 1`) and not active (`0 ↦ *`).
See more: Lurie, *Higher Algebra*, Definition 2.1.1.8, pdf p. 174.
See more: Lurie, *Higher Algebra*, Definition 2.1.2.1, pdf p. 178.
Catalogue: qt-def-active-and-inert-morphisms. -/
theorem inert_shiftDown_not_active :
    Pointed.inert shiftDown ∧ ¬ Pointed.active shiftDown := by
  refine ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩
  · rcases y with _ | n
    · exact absurd rfl hy
    · refine ⟨some (n + 1), by simp [shiftDown], fun x hx ↦ ?_⟩
      rcases x with _ | k
      · exact absurd hx (by simp [shiftDown])
      · rcases k with _ | k
        · exact absurd hx (by simp [shiftDown])
        · simp only [shiftDown, Option.bind_some, Nat.add_one_ne_zero, if_false,
            Nat.add_sub_cancel, Option.some.injEq] at hx
          rw [hx]
  · have : (some 0 : Option ℕ) ∈ Pointed.Hom.toFun shiftDown ⁻¹' {natPointed.point} := by
      simp [shiftDown]
    rw [h] at this
    simp at this

/-- Over the identity functor `𝟭 Pointed` every morphism is strongly coCartesian: a lift of `g`
along `𝟭` is `g` itself.
See more: Lurie, *Higher Algebra*, Definition 2.1.2.3, pdf p. 178.

Catalogue: qt-def-active-and-inert-morphisms. -/
theorem id_isStronglyCocartesian {X Y : Pointed.{0}} (φ : X ⟶ Y) :
    (𝟭 Pointed).IsStronglyCocartesian ((𝟭 Pointed).map φ) φ where
  universal_property' {Z} g φ' _ := by
    have hφ' : φ ≫ g = φ' := IsHomLift.eq_of_isHomLift (𝟭 Pointed) ((𝟭 Pointed).map φ ≫ g) φ'
    refine ⟨g, ⟨inferInstanceAs ((𝟭 Pointed).IsHomLift ((𝟭 Pointed).map g) g), hφ'⟩, ?_⟩
    rintro χ ⟨hχ, -⟩
    exact (IsHomLift.eq_of_isHomLift (𝟭 Pointed) g χ).symm

/-- Over the identity functor `𝟭 Pointed`, a functor that is not an operad over `Fin_*`, the shift
down of the infinite based set `ℕ_*` is inert in the operad sense: its image is inert and it is
`𝟭`-coCartesian. It is not an isomorphism, since it is not active.
See more: Lurie, *Higher Algebra*, Definition 2.1.2.3, pdf p. 178.
Catalogue: qt-def-active-and-inert-morphisms. -/
theorem inertOver_id_shiftDown : Pointed.inertOver (𝟭 Pointed) shiftDown :=
  ⟨inert_shiftDown_not_active.1, id_isStronglyCocartesian shiftDown⟩

end InfiniteBasedSetWidening
