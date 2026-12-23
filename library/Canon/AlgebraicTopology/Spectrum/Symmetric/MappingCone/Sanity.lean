import Canon.AlgebraicTopology.Spectrum.Symmetric.MappingCone

noncomputable section

namespace MappingConeSanity

open CategoryTheory OnePoint SymmetricSpectrum

open Classical in
/-- The interval and space coordinates `(t, a)` of a class `[t ∧ a]` with `t ≠ 0, 1` and
`a ≠ a₀`; `none` on every other class. -/
def coneCoord {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (a₀ : A) :
    ContinuousMap.ReducedCone f a₀ → Option (unitInterval × A) :=
  Quot.lift (Sum.elim (fun p => if p.1 = 0 ∨ p.1 = 1 ∨ p.2 = a₀ then none else Option.some p)
    fun _ => none) (by
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') r
      all_goals try exact r.elim
      rcases r with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)

open Classical in
/-- The point of `B` that a class is glued to: `[b] ↦ b`, `[t ∧ a] ↦ f a` off the cone point and
the base, `f a₀` on them. -/
def coneEnd {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (a₀ : A) :
    ContinuousMap.ReducedCone f a₀ → B :=
  Quot.lift (Sum.elim (fun p => if p.1 = 0 ∨ p.2 = a₀ then f a₀ else f p.2) id) (by
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') r
      all_goals try exact r.elim
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · by_cases h : a = a₀
        · subst h
          simp
        · simp [h])

/-- The point `1/3` of the unit interval. -/
def third : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- `1/3` is not the end `0` of the interval. -/
theorem third_ne_zero : third ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [third] at this

/-- `1/3` is not the end `1` of the interval. -/
theorem third_ne_one : third ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [third] at this

/-- The transposition of `1` and `2` in `{0, 1, 2}`, as a homeomorphism. -/
def swapHomeo : Fin 3 ≃ₜ Fin 3 :=
  { Equiv.swap (1 : Fin 3) 2 with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The transposition is an involution. -/
theorem swapHomeo_mul_self : swapHomeo * swapHomeo = 1 :=
  Homeomorph.ext fun x => by fin_cases x <;> rfl

/-- `Σₙ` acting on `{0, 1, 2}` through the sign: odd permutations swap `1` and `2`. -/
def signAct (n : ℕ) : Equiv.Perm (Fin n) →* (Fin 3 ≃ₜ Fin 3) where
  toFun γ := if Equiv.Perm.sign γ = 1 then 1 else swapHomeo
  map_one' := by simp
  map_mul' γ δ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign γ) with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign δ) with h' | h' <;>
      simp [h, h', swapHomeo_mul_self]

/-- Every permutation fixes the basepoint `0`. -/
theorem signAct_zero (n : ℕ) (γ : Equiv.Perm (Fin n)) : signAct n γ 0 = 0 := by
  change (if Equiv.Perm.sign γ = 1 then (1 : Fin 3 ≃ₜ Fin 3) else swapHomeo) 0 = 0
  split_ifs
  · rfl
  · rfl

/-- The block sum `γ + τ` with `τ ∈ Σ₀` has the sign of `γ`. -/
theorem sign_blockSum_zero (n : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    Equiv.Perm.sign (Equiv.Perm.blockSum n 0 (γ, τ)) = Equiv.Perm.sign γ := by
  rw [Subsingleton.elim τ 1]
  simp [Equiv.Perm.blockSum, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- A symmetric spectrum with a non-trivial `Σ₂`-action: every level is `{0, 1, 2}`, based at
`0`, `Σₙ` acts through `signAct`, the structure maps are constant at `0`. -/
def signSpectrum : SymmetricSpectrum.{0} where
  X _ := Fin 3
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := 0
  act := signAct
  act_base := signAct_zero
  σ _ _ _ := 0
  kcont_σ _ _ _ := continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant n m γ τ x p := by
    cases m with
    | zero =>
      induction p using OnePoint.rec with
      | infty => exact (signAct_zero _ _).symm
      | coe v =>
        change signAct n γ x = signAct n (Equiv.Perm.blockSum n 0 (γ, τ)) x
        change (if Equiv.Perm.sign γ = 1 then (1 : Fin 3 ≃ₜ Fin 3) else swapHomeo) x =
          (if Equiv.Perm.sign (Equiv.Perm.blockSum n 0 (γ, τ)) = 1 then (1 : Fin 3 ≃ₜ Fin 3)
            else swapHomeo) x
        rw [sign_blockSum_zero]
    | succ m =>
      have h : ∀ (y : Fin 3) (q : sphere (m + 1)),
          SymmetricSpectrum.iterStructureMap (X := fun _ => Fin 3) (fun _ => 0)
            (fun _ _ _ => 0) n (m + 1) y q = 0 := by
        intro y q
        induction q using OnePoint.rec with
        | infty => rfl
        | coe v => rfl
      rw [h, h]
      exact (signAct_zero _ _).symm

/-- The transposition of `1` and `2`, a continuous self-map of `{0, 1, 2}` fixing `0`. -/
def swapMap : C(Fin 3, Fin 3) := swapHomeo

/-- On the square `id ∘ s = id ∘ s` (`s` the transposition of `1` and `2`), the induced map of
cones sends `[1/3 ∧ 1]` to `[1/3 ∧ 2]`: the space coordinate is moved by `s`, the interval
coordinate `1/3` is kept (not reversed, not collapsed). -/
theorem mappingConeMap_swap :
    coneCoord (ContinuousMap.id (Fin 3)) 0
        (ContinuousMap.mappingConeMap (ContinuousMap.id (Fin 3)) 0 (ContinuousMap.id (Fin 3)) 0
          swapMap swapMap rfl (fun _ => rfl) (Quot.mk _ (.inl (third, 1)))) =
      Option.some (third,2) := by
  change coneCoord (ContinuousMap.id (Fin 3)) 0 (Quot.mk _ (.inl (third, 2))) = _
  simp [coneCoord, third_ne_zero, third_ne_one]

/-- The action of `Σ₂` on the mapping cone of the identity of `signSpectrum`, computed at one point:
the transposition `(0 1) ∈ Σ₂` sends `[1/3 ∧ 1]` to `[1/3 ∧ 2]`. The sign of the transposition
is nontrivial. -/
theorem mappingConeAct_swap :
    coneCoord (ContinuousMap.id (Fin 3)) (0 : Fin 3) (mappingConeAct (𝟙 signSpectrum) 2
        (Equiv.swap 0 1) (Quot.mk _ (.inl (third, (1 : Fin 3))))) =
      Option.some (third, (2 : Fin 3)) := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    rw [Equiv.Perm.sign_swap (by decide)]
    decide
  change coneCoord (ContinuousMap.id (Fin 3)) 0
      (Quot.mk _ (.inl (third, (if Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = 1
        then (1 : Fin 3 ≃ₜ Fin 3) else swapHomeo) 1))) = _
  rw [if_neg hs]
  change coneCoord (ContinuousMap.id (Fin 3)) 0 (Quot.mk _ (.inl (third, 2))) = _
  simp [coneCoord, third_ne_zero, third_ne_one]

/-- The action is not trivial: `(0 1)` moves the class `[1/3 ∧ 1]` of level `2`. -/
theorem mappingConeAct_swap_ne :
    mappingConeAct (𝟙 signSpectrum) 2 (Equiv.swap 0 1) (Quot.mk _ (.inl (third, (1 : Fin 3)))) ≠
      Quot.mk _ (.inl (third, (1 : Fin 3))) := fun h => by
  have h1 := mappingConeAct_swap
  rw [h] at h1
  have h2 : coneCoord (ContinuousMap.id (Fin 3)) 0 (Quot.mk _ (.inl (third, (1 : Fin 3)))) =
      Option.some (third,1) := by
    simp [coneCoord, third_ne_zero, third_ne_one]
  have h3 := h1.symm.trans h2
  simp at h3

/-- `Σₙ` fixes the basepoint of the cone (for every morphism). -/
example {X Y : SymmetricSpectrum.{0}} (f : X ⟶ Y) (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    mappingConeAct f n γ (mappingConeBase f n) = mappingConeBase f n :=
  mappingConeAct_base f n γ

/-- The cone point `[0 ∧ 1]` is the basepoint of the cone of the identity of `signSpectrum`. -/
theorem mappingConeBase_conePoint :
    (Quot.mk _ (.inl (0, (1 : Fin 3))) : ContinuousMap.ReducedCone
        (ContinuousMap.id (Fin 3)) (0 : Fin 3)) = mappingConeBase (𝟙 signSpectrum) 2 :=
  Quot.sound (.inl ⟨rfl, rfl⟩)

/-- The free end `[1 ∧ 1]` is NOT the basepoint: `[0,1]` is pointed by `0`, not by `1`
(it is glued to `1`, the basepoint is glued to `0`). -/
theorem mappingConeBase_ne_freeEnd :
    (Quot.mk _ (.inl (1, (1 : Fin 3))) : ContinuousMap.ReducedCone
        (ContinuousMap.id (Fin 3)) (0 : Fin 3)) ≠ mappingConeBase (𝟙 signSpectrum) 2 :=
  fun h => by
    have h' := congrArg (coneEnd (ContinuousMap.id (Fin 3)) 0) h
    simp [coneEnd, mappingConeBase, signSpectrum] at h'

/-- The free end `[1 ∧ a]` is glued to `f a` (here `f` the identity, `a = 1`). -/
theorem mappingCone_freeEnd :
    (Quot.mk _ (.inl (1, (1 : Fin 3))) : ContinuousMap.ReducedCone
        (ContinuousMap.id (Fin 3)) (0 : Fin 3)) = Quot.mk _ (.inr 1) :=
  Quot.sound (.inr (.inr ⟨rfl, rfl⟩))

/-- The levels of a truncated sphere spectrum: `S⁰`, `S¹`, then a point. -/
def unitLevel : ℕ → Type
  | 0 => sphere 0
  | 1 => sphere 1
  | _ + 2 => PUnit

/-- The topologies of the levels of `unitLevel`. -/
instance unitLevelTop : ∀ n, TopologicalSpace (unitLevel n)
  | 0 => inferInstanceAs (TopologicalSpace (sphere 0))
  | 1 => inferInstanceAs (TopologicalSpace (sphere 1))
  | _ + 2 => inferInstanceAs (TopologicalSpace PUnit)

/-- The basepoints of the levels of `unitLevel`: `∞` on the spheres. -/
def unitBase : ∀ n, unitLevel n
  | 0 => (∞ : sphere 0)
  | 1 => (∞ : sphere 1)
  | _ + 2 => PUnit.unit

/-- The structure maps: `S⁰ ∧ S¹ → S¹` is the unit isomorphism (`x ∧ s ↦ s` off the basepoint),
the higher ones are constant. -/
def unitσ : ∀ n, unitLevel n → sphere 1 → unitLevel (n + 1)
  | 0, x, s => (x : sphere 0).elim ∞ fun _ => s
  | 1, _, _ => PUnit.unit
  | _ + 2, _, _ => PUnit.unit

/-- Every level of `unitLevel` is compactly generated. -/
theorem unitLevel_cg : ∀ n, CompactlyGeneratedSpace (unitLevel n)
  | 0 => inferInstanceAs (CompactlyGeneratedSpace (sphere 0))
  | 1 => inferInstanceAs (CompactlyGeneratedSpace (sphere 1))
  | _ + 2 => inferInstanceAs (CompactlyGeneratedSpace PUnit)

/-- Every level of `unitLevel` is Hausdorff. -/
theorem unitLevel_t2 : ∀ n, T2Space (unitLevel n)
  | 0 => inferInstanceAs (T2Space (sphere 0))
  | 1 => inferInstanceAs (T2Space (sphere 1))
  | _ + 2 => inferInstanceAs (T2Space PUnit)

/-- The structure maps `unitσ` are continuous on the product. -/
theorem unitσ_continuous : ∀ n, Continuous fun p : unitLevel n × sphere 1 => unitσ n p.1 p.2
  | 0 => by
    show Continuous fun p : sphere 0 × sphere 1 => (p.1 : sphere 0).elim ∞ fun _ => p.2
    refine continuous_prod_of_discrete_left.2 fun x => ?_
    induction x using OnePoint.rec with
    | infty => exact continuous_const
    | coe v => exact continuous_id
  | 1 => continuous_const
  | _ + 2 => continuous_const

/-- A symmetric spectrum with a structure map that is not constant: levels `S⁰`, `S¹`, then a
point; `σ₀ : S⁰ ∧ S¹ → S¹` is the unit isomorphism; every `Σₙ` acts trivially (`Σ₀`, `Σ₁` are
trivial groups, and the levels above are points). -/
def unitSpectrum : SymmetricSpectrum.{0} where
  X := unitLevel
  top := unitLevelTop
  cg := unitLevel_cg
  wh n _ g := by
    have := unitLevel_t2 n
    exact (isCompact_range g.continuous).isClosed
  base := unitBase
  act _ := 1
  act_base _ _ := rfl
  σ := unitσ
  kcont_σ n _ g := (unitσ_continuous n).comp g.continuous
  σ_base n _ := by
    rcases n with _ | _ | n <;> rfl
  σ_infty n x := by
    rcases n with _ | _ | n
    · induction x using OnePoint.rec with
      | infty => rfl
      | coe v => rfl
    · rfl
    · rfl
  equivariant n m γ τ x p := by
    rcases m with _ | _ | m
    · rw [Subsingleton.elim τ 1, map_one]
      rfl
    · rw [Subsingleton.elim (α := Equiv.Perm (Fin 1)) τ 1, map_one]
      rfl
    · exact Subsingleton.elim (α := PUnit) _ _

/-- The point `5` of the circle `S¹ = ℝ ∪ {∞}`, not the basepoint. -/
def five : sphere 1 := ((fun _ => 5 : Fin 1 → ℝ) : sphere 1)

/-- The point of `S⁰` that is not the basepoint. -/
def origin : sphere 0 := ((0 : Fin 0 → ℝ) : sphere 0)

/-- The structure map of the cone of the identity of `unitSpectrum` at level `0` sends
`[1/3 ∧ x] ∧ 5` (`x` the non-base point of `S⁰`) to `[1/3 ∧ σ(x ∧ 5)] = [1/3 ∧ 5]`: the interval
coordinate is kept and the space coordinate is moved by `σ`. A structure map constant at the
basepoint, or one that collapses or reverses the interval, gives another value. -/
theorem mappingConeσ_unit_inl :
    coneCoord (ContinuousMap.id (sphere 1)) ∞
      (mappingConeσ (𝟙 unitSpectrum) 0 (Quot.mk _ (.inl (third, origin))) five) =
      Option.some (third, five) := by
  change coneCoord (ContinuousMap.id (sphere 1)) ∞ (Quot.mk _ (.inl (third, five))) = _
  simp [coneCoord, third_ne_zero, third_ne_one, five]

/-- On the target part, the structure map of the cone sends `[y] ∧ 5` to `[σ(y ∧ 5)] = [5]`
(`y` the non-base point of `S⁰`), a class glued to `5`, not to the basepoint. -/
theorem mappingConeσ_unit_inr :
    coneEnd (ContinuousMap.id (sphere 1)) ∞
      (mappingConeσ (𝟙 unitSpectrum) 0 (Quot.mk _ (.inr origin)) five) = five :=
  rfl

/-- The mapping cone of the identity of `unitSpectrum`, a closed term of `SymmetricSpectrum`
whose structure map at level `0` is not constant (`mappingCone_unit_σ`). -/
def unitCone : SymmetricSpectrum.{0} := mappingCone (𝟙 unitSpectrum)

/-- The structure map of the assembled spectrum `C(𝟙)` at level `0` sends `[1/3 ∧ x] ∧ 5`
(`x` the non-base point of `S⁰`) to `[1/3 ∧ 5]`: the spectrum's own `σ` is the cone's structure
map, in earnest (a constant structure map gives `none`). -/
theorem mappingCone_unit_σ :
    coneCoord (ContinuousMap.id (sphere 1)) ∞
      (unitCone.σ 0 (Quot.mk _ (.inl (third, origin))) five) = Option.some (third, five) := by
  change coneCoord (ContinuousMap.id (sphere 1)) ∞ (Quot.mk _ (.inl (third, five))) = _
  simp [coneCoord, third_ne_zero, third_ne_one, five]

/-- The `Σ₂`-action of the assembled spectrum `C(𝟙)` of `signSpectrum` is the cone's action:
`(0 1)` sends `[1/3 ∧ 1]` to `[1/3 ∧ 2]`. -/
theorem mappingCone_sign_act :
    coneCoord (ContinuousMap.id (Fin 3)) (0 : Fin 3) ((mappingCone (𝟙 signSpectrum)).act 2
        (Equiv.swap 0 1) (Quot.mk _ (.inl (third, (1 : Fin 3))))) =
      Option.some (third, (2 : Fin 3)) :=
  mappingConeAct_swap

/-- The inclusion `i : Y ⟶ C(f)` is not constant: for `f` the identity of `unitSpectrum`,
`i₁ 5 = [5]` is glued to `5`, not to the basepoint `∞`. -/
theorem mappingConeInclusion_unit :
    coneEnd (ContinuousMap.id (sphere 1)) ∞ ((mappingConeInclusion (𝟙 unitSpectrum)).app 1 five) =
      five ∧
    (mappingConeInclusion (𝟙 unitSpectrum)).app 1 five ≠ unitCone.base 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := congrArg (coneEnd (ContinuousMap.id (sphere 1)) ∞) h
  change five = ∞ at h'
  simp [five] at h'

/-- The inclusion commutes with the structure maps at a non-constant structure map:
`i₁ (σ (x ∧ 5)) = σ (i₀ x ∧ 5)` in `C(𝟙)` (`x` the non-base point of `S⁰`), and both are the
class `[5]`, not the basepoint. -/
theorem mappingConeInclusion_unit_σ :
    (mappingConeInclusion (𝟙 unitSpectrum)).app 1 (unitSpectrum.σ 0 origin five) =
        unitCone.σ 0 ((mappingConeInclusion (𝟙 unitSpectrum)).app 0 origin) five ∧
      unitCone.σ 0 ((mappingConeInclusion (𝟙 unitSpectrum)).app 0 origin) five ≠
        unitCone.base 1 := by
  refine ⟨(mappingConeInclusion (𝟙 unitSpectrum)).σ 0 origin five, fun h => ?_⟩
  have h' := congrArg (coneEnd (ContinuousMap.id (sphere 1)) ∞) h
  change five = ∞ at h'
  simp [five] at h'

/-- The structure map sends `C(fₙ) ∧ ∞` to the basepoint. -/
example {X Y : SymmetricSpectrum.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : ContinuousMap.ReducedCone (f.app n) (X.base n)) :
    mappingConeσ f n c ∞ = mappingConeBase f (n + 1) :=
  mappingConeσ_infty f n c

/-- The iterated structure maps are `Σₙ × Σₘ`-equivariant. -/
example {X Y : SymmetricSpectrum.{0}} (f : X ⟶ Y) (n m : ℕ) (γ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) (c : ContinuousMap.ReducedCone (f.app n) (X.base n))
    (p : sphere m) :
    iterStructureMap (mappingConeBase f) (mappingConeσ f) n m (mappingConeAct f n γ c)
        (sphereAct m τ p) =
      mappingConeAct f (n + m) (Equiv.Perm.blockSum n m (γ, τ))
        (iterStructureMap (mappingConeBase f) (mappingConeσ f) n m c p) :=
  mappingCone_equivariant f n m γ τ c p

/-- The levels are compactly generated and the structure maps k-continuous. -/
example {X Y : SymmetricSpectrum.{0}} (f : X ⟶ Y) (n : ℕ) :
    CompactlyGeneratedSpace (ContinuousMap.ReducedCone (f.app n) (X.base n)) ∧
      Topology.KContinuous.{0}
        fun p : ContinuousMap.ReducedCone (f.app n) (X.base n) × sphere 1 =>
          mappingConeσ f n p.1 p.2 :=
  ⟨mappingCone_compactlyGeneratedSpace f n, kcont_mappingConeσ f n⟩

end MappingConeSanity
