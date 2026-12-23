import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints
import Canon.Lemmas.OrthogonalSpectrum.SignModel

universe u

open CategoryTheory OrthogonalSpectrum Matrix

noncomputable section

namespace GeometricFixedPointsSanity

section Regular

variable {G : Type u} [Group G] [Finite G]

/-- A non-identity `g` moves `ℝ ⊗ ρG` (it carries `e_{(0,1)}` to `e_{(0,g)}`), so
`regularMatrix G 1 g ≠ 1`. Catches `G` acting on `X` alone, not on the representation.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem regularMatrix_ne_one {g : G} (hg : g ≠ 1) : regularMatrix G 1 g ≠ 1 :=
  SignModel.regularMatrix_ne_one hg

/-- Degenerate case: for the trivial group every point of `X_{n·1}` is fixed, so
`Φ^{e} X` has the levels of `X`.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem mem_levelSpace_of_subsingleton [Subsingleton G] (X : GSpectrum.{u} G) (n : ℕ)
    (x : X.V.X (n * Nat.card G)) (g : G) :
    X.V.act _ (regularMatrix G n g) ((X.ρ g).f _ x) = x := by
  obtain rfl := Subsingleton.elim g 1
  have hp : regularPerm G n 1 = 1 := Equiv.ext fun j => by simp [regularPerm]
  have h1 : regularMatrix G n 1 = 1 := Subtype.ext (by simp [regularMatrix, hp])
  rw [h1, X.V.act_one, map_one]
  rfl

/-- `-1 ∈ O(1)`. -/
def negOne : Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨-1, (Matrix.mem_orthogonalGroup_iff _ _).2 (by simp)⟩

/-- `O(n)` does not act trivially on `ℝⁿ ⊗ ρG` through `A ⊗ 1`: `-1 ∈ O(1)` acts as
`-1 ≠ 1` on `ℝ ⊗ ρG`. Catches a trivial `O(n)`-action on the geometric fixed points.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem tensorOne_negOne_ne_one : tensorOne G 1 negOne ≠ 1 := by
  intro h
  have key := congrArg (fun P : Matrix.orthogonalGroup (Fin (1 * Nat.card G)) ℝ =>
    P.1 (regularIndex G 1 (0, 1)) (regularIndex G 1 (0, 1))) h
  exact absurd key (by norm_num [tensorOne, negOne, regularIndex, Matrix.kroneckerMap_apply])

/-- Characterisation: the diagonal `ℝᵐ → ℝᵐ ⊗ ρG` lands in the `G`-fixed vectors, so the
structure maps of `Φ^G X` preserve fixed points.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem regularMatrix_mulVec_regularDiagonal (m : ℕ) (g : G) (v : Fin m → ℝ) :
    (regularMatrix G m g).1 *ᵥ regularDiagonal G m v = regularDiagonal G m v :=
  RegularRep.regularMatrix_mulVec_regularDiagonal G m g v

/-- Characterisation: the diagonal `ℝᵐ → ℝᵐ ⊗ ρG` is isometric, `|Δv|² = |v|²`. Catches the
unnormalised diagonal `v ↦ Σ_g v ⊗ g`.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem sum_sq_regularDiagonal (m : ℕ) (v : Fin m → ℝ) :
    ∑ j, regularDiagonal G m v j ^ 2 = ∑ i, v i ^ 2 := by
  have : Fintype G := Fintype.ofFinite G
  rw [← (regularIndex G m).sum_comp]
  simp only [regularDiagonal, Equiv.symm_apply_apply, Fintype.sum_prod_type, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have h : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact Finset.sum_congr rfl fun i _ => mul_inv_cancel_left₀ h _

/-- Characterisation: `Φ^G` carries levelwise injective maps to levelwise injective maps (its
levels are identified with fixed points, and its maps with restrictions). Catches a carrier
whose levels only map to the fixed points.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem map_injective (Φ : GeometricFixedPoints.{u} G) {X Y : GSpectrum.{u} G} (φ : X ⟶ Y)
    (hφ : ∀ k, Function.Injective (φ.hom.f k)) (n : ℕ) :
    Function.Injective ((Φ.functor.map φ).f n) := by
  intro y y' h
  apply (Φ.level X n).injective
  apply Subtype.ext
  apply hφ
  rw [← Φ.level_map, ← Φ.level_map, h]

end Regular

section OptionSpectrum

variable (G : Type u)

/-- The discrete topology on `Option G`. -/
abbrev optionTop : TopologicalSpace (Option G) := ⊥

attribute [local instance] optionTop

/-- `Option G` is discrete. -/
theorem discreteTopology_option : DiscreteTopology (Option G) := ⟨rfl⟩

attribute [local instance] discreteTopology_option

variable [Group G]

/-- Levels `Option G` (discrete, basepoint `none`), trivial `O(n)`-action, `σ` the
identity-or-basepoint in degree `0` and the basepoint in degrees `m ≥ 1`. -/
def optionSpectrum : OrthogonalSpectrum.{u} where
  X _ := Option G
  top _ := optionTop G
  base _ := none
  act _ _ x := x
  σ _ m _ _ x v := if m = 0 then OnePoint.elim v none fun _ => x else none
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      exact continuous_of_discreteTopology
    · simp only [hm, if_false]
      exact continuous_const
  σ_base _ m _ _ v := by
    by_cases hm : m = 0
    · simp only [hm, if_true]
      cases v <;> rfl
    · simp only [hm, if_false]
  σ_infty _ m _ _ _ := by
    by_cases hm : m = 0 <;> simp only [hm, if_true, if_false, OnePoint.elim_infty]
  σ_zero _ _ := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0
    · by_cases hp : p = 0
      · subst hm hp
        simp only [if_true]
        rfl
      · simp only [hp, if_false, Nat.add_eq_zero_iff, and_false]
    · by_cases hp : p = 0
      · simp only [hm, hp, if_true, if_false, Nat.add_eq_zero_iff, false_and]
        rfl
      · simp only [hm, hp, if_false, Nat.add_eq_zero_iff, and_false]
  σ_equivariant _ m _ _ _ B _ _ x v := by
    by_cases hm : m = 0
    · simp only [hm, if_true]
      cases v <;> rfl
    · simp only [hm, if_false]

/-- Translation by `g` on every level of `optionSpectrum G`. -/
def optionTranslate (g : G) : optionSpectrum G ⟶ optionSpectrum G where
  f _ := Option.map (g * ·)
  continuous_f n := by
    have : DiscreteTopology ((optionSpectrum G).X n) := discreteTopology_option G
    exact continuous_of_discreteTopology
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ m _ _ x v := by
    change Option.map _ (if m = 0 then _ else none) = if m = 0 then _ else none
    by_cases hm : m = 0
    · simp only [hm, if_true]
      cases v <;> rfl
    · simp only [hm, if_false, Option.map_none]

omit [Group G] in
/-- Maps of `optionSpectrum G` with the same levelwise maps are equal. -/
theorem optionSpectrum_hom_ext {φ ψ : optionSpectrum G ⟶ optionSpectrum G} (h : φ.f = ψ.f) :
    φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- `G` translating `optionSpectrum G`. -/
def optionGSpectrum : GSpectrum.{u} G where
  V := optionSpectrum G
  ρ :=
    { toFun := optionTranslate G
      map_one' := optionSpectrum_hom_ext G <| funext fun _ => funext fun x => by
        change Option.map (1 * ·) x = x
        cases x
        · rfl
        · exact congrArg some (one_mul _)
      map_mul' g h := optionSpectrum_hom_ext G <| funext fun _ => funext fun x => by
        change Option.map (g * h * ·) x = Option.map (g * ·) (Option.map (h * ·) x)
        cases x
        · rfl
        · exact congrArg some (mul_assoc g h _) }

/-- The geometric fixed points of a spectrum built from free `G`-orbits vanish: for
`G ≠ 1` translating the levels `Option G` (trivial `O(n)`-action), every level of `Φ^G` is the
basepoint. Catches fixed points taken under `ℝⁿ ⊗ ρG` alone, ignoring the action on `X`.
Catalogue: ht-def-geometric-fixed-points-2. -/
theorem subsingleton_optionGSpectrum [Finite G] [Nontrivial G] (Φ : GeometricFixedPoints.{u} G)
    (n : ℕ) : Subsingleton ((Φ.functor.obj (optionGSpectrum G)).X n) := by
  have key : ∀ x : levelSpace G (optionGSpectrum G) n, x.1 = none := by
    rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    cases x with
    | none => rfl
    | some a =>
      have h := hx g
      change some (g * a) = some a at h
      exact absurd (mul_right_cancel ((Option.some_injective _ h).trans (one_mul a).symm)) hg
  constructor
  intro y y'
  apply (Φ.level _ n).injective
  apply Subtype.ext
  rw [key, key]

end OptionSpectrum

section Comparison

variable {p : ℕ} [Fact p.Prime]

/-- Characterisation: the inclusion `Sp^O ⊆ TSp^O` (trivial `T`-action) is fully faithful: every
`T`-equivariant map between trivial `T`-spectra is a map of orthogonal spectra, and conversely.
Catches an inclusion that forgets or adds maps (it is an inclusion of a full subcategory).
Catalogue: ht-con-lax-symmetric-monoidal-comparison-transformation-from-classi. -/
theorem trivialCircle_full_faithful : (trivialCircle.{u}).Full ∧ (trivialCircle.{u}).Faithful :=
  ⟨⟨fun g => ⟨g.hom.hom, rfl⟩⟩, ⟨fun h => congrArg (fun k => k.hom.hom) h⟩⟩

end Comparison

end GeometricFixedPointsSanity

namespace GeometricFixedPointsSanity

section Witness

universe v

section Construction

variable (G : Type v) [Group G] [Finite G]

/-- The geometric fixed points for any finite group `G`: `(Φ^G X)ₙ = levelSpace G X n` on the
nose (the coordinate model of `X(ℝⁿ ⊗ ρG)^G`; agreement with Definition II.2.3(i) is not
proved here) (each level identification is the identity). -/
def geometricFixedPoints : OrthogonalSpectrum.GeometricFixedPoints.{u} G where
  functor := OrthogonalSpectrum.fixedPointFunctor G
  level _ _ := Homeomorph.refl _
  level_base _ _ := rfl
  level_act _ _ _ _ := rfl
  level_σ _ _ _ _ _ _ _ := rfl
  level_map _ _ _ := rfl

end Construction

/-- The degenerate case: the geometric fixed points for the trivial group `G = 1`, where every
point is fixed and `Φ^{1} X` has the levels of `X`.

See more: Nikolaus–Scholze, On topological cyclic homology, printed page 39, pdf page 39 (the
definition of geometric fixed points, here specialised to the trivial group). -/
def geomFixedPointsTrivial : OrthogonalSpectrum.GeometricFixedPoints.{0} Unit :=
  geometricFixedPoints Unit

/-- The geometric fixed points `Φ^{C₂} : C₂Sp^O ⥤ Sp^O` at the group of order two
(`Multiplicative (ZMod 2)`), built outright: in the module's coordinates
`X(ℝⁿ ⊗ ρG) = X_{n|G|}`; the source prints the levels only, and `A ⊗ 1` and the diagonal are
choices made in this module. The member `C_p`, `p = 2`: Construction III.6.5, printed page 95,
pdf page 95 (the case `G = C_p`).
`(Φ^{C₂} X)ₙ = X(ℝⁿ ⊗ ρC₂)^{C₂}`, the points of `X_{2n}` fixed by the generator acting
diagonally: on `X` and, at once, through the swap of the two regular coordinates in each of the
`n` blocks.

See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.2.3(ii), printed page 38,
pdf page 38 (the geometric fixed points of a genuine `G`-spectrum, with levels the fixed points
of `X(ℝⁿ ⊗ ρG)`). -/
def geomFixedPointsC2 :
    OrthogonalSpectrum.GeometricFixedPoints.{0} (Multiplicative (ZMod 2)) :=
  geometricFixedPoints _

/-- Helper (projection of the constructor, `rfl`): the level identification of
`geomFixedPointsC2` is the identity. -/
theorem geomFixedPointsC2_level_apply (X : GSpectrum.{0} (Multiplicative (ZMod 2))) (n : ℕ)
    (y : levelSpace (Multiplicative (ZMod 2)) X n) :
    geomFixedPointsC2.level X n y = y :=
  rfl

/-- Unfolding, not evidence: this holds of every term of `GeometricFixedPoints G` at every `G`,
`Unit` included, since `level` is onto a subtype. This is the source's fixed-point clause
(p. 38) read at the term: a point `x` of `X_{2n}` is a point of `(Φ^{C₂} X)ₙ` exactly when
every `g ∈ C₂` fixes it, acting on `X` and on `ℝⁿ ⊗ ρC₂` together. -/
theorem geomFixedPointsC2_mem_iff (X : GSpectrum.{0} (Multiplicative (ZMod 2))) (n : ℕ)
    (x : X.V.X (n * Nat.card (Multiplicative (ZMod 2)))) :
    (∃ y, (geomFixedPointsC2.level X n y).1 = x) ↔
      ∀ g : Multiplicative (ZMod 2),
        X.V.act _ (regularMatrix (Multiplicative (ZMod 2)) n g) ((X.ρ g).f _ x) = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (geomFixedPointsC2.level X n y).2
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

/-- Check at the term; a point-set shadow of the geometric fixed points of Greenlees–May,
*Equivariant stable homotopy theory*, §3, p. 19. This is an analogue only: Greenlees–May's
`Φ^G` is the spectrum-level functor. Only the `X.ρ` half of the fixed-point clause bites (an
instance of `subsingleton_optionGSpectrum`, true of every term at `G ≠ 1`): `O(n)` acts
trivially on `optionGSpectrum`, so `regularMatrix` acts as the identity, and σ is null. With
`C₂` translating the levels `Option C₂` of `optionGSpectrum`, every level of `Φ^{C₂}` is a
single point, while the level `X_{2n}` it is cut from has the two points `some 0 ≠ some 1`
besides the basepoint. -/
theorem geomFixedPointsC2_optionGSpectrum (n : ℕ) :
    Subsingleton ((geomFixedPointsC2.functor.obj
        (optionGSpectrum (Multiplicative (ZMod 2)))).X n) ∧
      ¬ Subsingleton ((optionGSpectrum (Multiplicative (ZMod 2))).V.X
        (n * Nat.card (Multiplicative (ZMod 2)))) := by
  refine ⟨subsingleton_optionGSpectrum _ geomFixedPointsC2 n, fun h => ?_⟩
  have := h.elim (some (Multiplicative.ofAdd 0)) (some (Multiplicative.ofAdd 1))
  exact absurd (congrArg Multiplicative.toAdd (Option.some_injective _ this)) (by decide)

/-- Separation from the degenerate term on record: for the trivial group no point is lost, so
`Φ^{1}` of `optionGSpectrum` keeps the two points `none ≠ some ()` in every level (the collapse
at `C₂` is `geomFixedPointsC2_optionGSpectrum`, not this statement). -/
theorem geomFixedPointsTrivial_optionGSpectrum (n : ℕ) :
    ¬ Subsingleton ((geomFixedPointsTrivial.functor.obj (optionGSpectrum Unit)).X n) := by
  intro h
  have := h.elim
    ⟨none, mem_levelSpace_of_subsingleton (optionGSpectrum Unit) n none⟩
    ⟨some (), mem_levelSpace_of_subsingleton (optionGSpectrum Unit) n (some ())⟩
  exact absurd (congrArg Subtype.val this) (Option.some_ne_none ()).symm

section SignSpectrum

open OrthogonalSpectrum.SignModel (signAct signGSpectrum det_regularMatrix_C2)

/-- Check at the term, in earnest on `ℝ ⊗ ρC₂`: on `signGSpectrum` (`C₂` acting trivially on
`X`, `O(n)` acting through the sign of the determinant) every point of `X_2` is fixed by `X.ρ`,
and `X_2` has the three points `none`, `some false`, `some true`; but the swap of the two regular
coordinates has determinant `-1` and moves `some false` and `some true`, so level `1` of
`Φ^{C₂}` is a single point. True of every term at `C₂`. With `regularMatrix` replaced by `1` no
point would be cut (not proved here). `tensorOne`, `regularDiagonal` and σ are not
exercised. -/
theorem geomFixedPointsC2_signGSpectrum :
    Subsingleton
        ((geomFixedPointsC2.functor.obj (signGSpectrum (Multiplicative (ZMod 2)))).X 1) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : Option Bool),
        ((signGSpectrum (Multiplicative (ZMod 2))).ρ g).f
          (1 * Nat.card (Multiplicative (ZMod 2))) x = x) ∧
      ¬ Subsingleton ((signGSpectrum (Multiplicative (ZMod 2))).V.X
        (1 * Nat.card (Multiplicative (ZMod 2)))) := by
  refine ⟨⟨fun y y' => ?_⟩, fun _ _ => rfl, fun h => ?_⟩
  · have key : ∀ x : levelSpace (Multiplicative (ZMod 2))
        (signGSpectrum (Multiplicative (ZMod 2))) 1, x.1 = none := by
      have hd :
          ¬ (regularMatrix (Multiplicative (ZMod 2)) 1 (Multiplicative.ofAdd 1)).1.det = 1 := by
        rw [det_regularMatrix_C2]
        norm_num
      have aux : ∀ z : Option Bool,
          signAct (regularMatrix (Multiplicative (ZMod 2)) 1 (Multiplicative.ofAdd 1)) z = z →
            z = none := by
        intro z hz
        unfold signAct at hz
        rw [if_neg hd] at hz
        rcases z with _ | b
        · rfl
        · cases b <;> exact absurd hz (by decide)
      rintro ⟨x, hx⟩
      exact aux x (hx (Multiplicative.ofAdd 1))
    apply (geomFixedPointsC2.level _ 1).injective
    apply Subtype.ext
    rw [key, key]
  · exact Bool.false_ne_true (Option.some_injective _ (h.elim (some false) (some true)))

end SignSpectrum

end Witness

end GeometricFixedPointsSanity

