import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Twists of factorizations up to homotopy

The tensor product of an equivariant factorization with a representation of dimension one: the group
acts through one more character, and the even and the odd part are exchanged if the line is odd.
Both are functors on factorizations that respect homotopies.

## Main definitions

* `FurtherTheory.shiftParity`: the exchange of the even and the odd part, a number of times.
* `FurtherTheory.shiftParityHomotopy`: the same on the homotopy categories.
* `FurtherTheory.characterTwistHomotopy`: the twist by a character on the homotopy categories.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

section Sign

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W''] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ'' : W'' →ₗ[ℂ] W''}
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} (k : ℕ)

theorem conjParity_pow_smul :
    conjParity ((-1 : ℂ) ^ k • σ) ((-1 : ℂ) ^ k • σ') = conjParity σ σ' := by
  ext L w
  simp [smul_smul, ← mul_pow]

/-- The operator of a field does not change when both parities do. -/
theorem act_pow_smul (f : S.Field W W') :
    S.act ((-1 : ℂ) ^ k • σ) ((-1 : ℂ) ^ k • σ') f = S.act σ σ' f := by
  funext m
  rw [BorelSpace.act, BorelSpace.act, conjParity_pow_smul]

theorem totalOp_pow_smul (d : S.Field W W) :
    S.totalOp ρ ((-1 : ℂ) ^ k • σ) d = S.totalOp ρ σ d := by
  funext m
  rw [BorelSpace.totalOp, BorelSpace.totalOp, act_pow_smul]

theorem isHomogeneous_pow_smul {p : ℤ} {f : S.Field W W'}
    (h : S.IsHomogeneous ρ σ ρ' σ' p f) :
    S.IsHomogeneous ρ ((-1 : ℂ) ^ k • σ) ρ' ((-1 : ℂ) ^ k • σ') p f :=
  ⟨h.regular, fun T z w => by simp [h.parity T z w, smul_comm ((-1 : ℂ) ^ k)], h.equivariant⟩

end Sign

/-- The parity shift, `k` times: the even and the odd part are exchanged if `k` is odd; the action,
the differentials and the maps stay the same. -/
def shiftParity (k : ℕ) : MixedFactorization S F ⥤ MixedFactorization S F where
  obj X := { X with
    sign := (-1 : ℂ) ^ k • X.sign
    sign_sign := fun w => by simp [X.sign_sign, smul_smul, ← mul_pow]
    sign_rep := fun h w => by simp [X.sign_rep]
    homogeneous := isHomogeneous_pow_smul k X.homogeneous
    filtered := let ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
      ⟨N, Φ, h0, hN, ha, hr, fun i w hw => Submodule.smul_mem _ _ (hs i w hw), hd⟩
    total_total := by rw [totalOp_pow_smul]; exact X.total_total }
  map {X Y} f :=
    { field := f.field
      homogeneous := isHomogeneous_pow_smul k f.homogeneous
      comm := fun m hm => by
        show S.act ((-1 : ℂ) ^ k • X.sign) ((-1 : ℂ) ^ k • Y.sign) f.field
          (S.totalOp X.rep ((-1 : ℂ) ^ k • X.sign) X.diff m) =
            S.totalOp Y.rep ((-1 : ℂ) ^ k • Y.sign) Y.diff
              (S.act ((-1 : ℂ) ^ k • X.sign) ((-1 : ℂ) ^ k • Y.sign) f.field m)
        rw [act_pow_smul, totalOp_pow_smul, totalOp_pow_smul]
        exact f.comm m hm }
  map_id _ := rfl
  map_comp {X Y Z} f g := EquivariantFactorization.Hom.ext (by
    show S.compField Y.sign Z.sign g.field f.field =
      S.compField ((-1 : ℂ) ^ k • Y.sign) ((-1 : ℂ) ^ k • Z.sign) g.field f.field
    rw [BorelSpace.compField, BorelSpace.compField, conjParity_pow_smul])

/-- Homotopic maps stay homotopic when the parity is shifted. -/
theorem homotopic_shiftParity (k : ℕ) {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic ((shiftParity k).map f) ((shiftParity k).map g) := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨u, isHomogeneous_pow_smul k hu, fun m hm => ?_⟩
  show S.act ((-1 : ℂ) ^ k • X.sign) ((-1 : ℂ) ^ k • Y.sign) (f.field - g.field) m =
    S.totalOp Y.rep ((-1 : ℂ) ^ k • Y.sign) Y.diff
        (S.act ((-1 : ℂ) ^ k • X.sign) ((-1 : ℂ) ^ k • Y.sign) u m) +
      S.act ((-1 : ℂ) ^ k • X.sign) ((-1 : ℂ) ^ k • Y.sign) u
        (S.totalOp X.rep ((-1 : ℂ) ^ k • X.sign) X.diff m)
  rw [act_pow_smul, act_pow_smul, totalOp_pow_smul, totalOp_pow_smul]
  exact e m hm

/-- The parity shift, `k` times, on the homotopy categories. -/
def shiftParityHomotopy (k : ℕ) :
    LargeHomotopyCategory S F (split := false) ⥤ LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Quotient.lift _ (shiftParity k ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_shiftParity k h)

/-- The twist by a regular character, on the homotopy categories. -/
def characterTwistHomotopy (χ : EquivGroup G n ℓ →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    LargeHomotopyCategory S F (split := false) ⥤ LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Quotient.lift _ (characterTwist χ hχ ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _
      (EquivariantFactorization.homotopic_twistHom (twistCharacter χ hχ) h)

end FurtherTheory
