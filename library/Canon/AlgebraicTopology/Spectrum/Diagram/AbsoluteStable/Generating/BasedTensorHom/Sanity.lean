import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.BasedTensorHom
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented
import Canon.Models.CirclePair

noncomputable section

namespace WSpace.SmashBasedSanity

open CategoryTheory PointedTop OnePoint MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented Models.CirclePair

/-- The family `e(n, k) = n(k) · k` on `ℝ^ℕ × ℕ` is jointly continuous (`ℕ` discrete): the
failure below is the smash's, not the family's.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, p. 7 (the
smash of a W-space with a based space).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_seqEval :
    Continuous fun q : (ℕ → ℝ) × ℕ => q.1 q.2 * (q.2 : ℝ) :=
  continuous_prod_of_discrete_right.2 fun k => by
    show Continuous fun n : ℕ → ℝ => n k * (k : ℝ)
    exact (continuous_apply k).mul continuous_const

/-- Compactness of `B` does not make evaluation on a smash continuous in `Top`: for the jointly
continuous `e(n, k) = n(k) · k` on `ℝ^ℕ × ℕ` and the compact interval `B = I` based at `0`, the
map `ℝ^ℕ × (ℕ ∧ I) → ℝ ∧ I`, `(n, k ∧ t) ↦ n(k)k ∧ t`, is not continuous. (For `B = K₊` it would
be: `Models.WSpaceRepresented.continuous_smash_eval`.) Catches a reading of the tensor in which
the standing `K₊` argument extends to every compact `B`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, p. 7 (the
smash of a W-space with a based space).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem not_continuous_seqEval_smash_interval :
    ¬ Continuous fun q : (ℕ → ℝ) × SmashProduct (0 : ℕ) (0 : unitInterval) =>
      (SmashProduct.map (fun k : ℕ => q.1 k * (k : ℝ)) id (by simp) rfl q.2 :
        SmashProduct (0 : ℝ) (0 : unitInterval)) := by
  refine not_continuous_smash_eval (fun (n : ℕ → ℝ) (k : ℕ) => n k * (k : ℝ)) (by simp) id
    continuous_id rfl (fun t : unitInterval => (t : ℝ)) continuous_subtype_val rfl ?_ 0 ?_
  · intro O hO
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩, hball ?_,
      lt_min (by positivity) zero_lt_one⟩
    rw [Metric.mem_ball, Subtype.dist_eq]
    show dist (min (ε / 2) 1) 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_nonneg (le_min (by positivity) zero_le_one)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · intro N hN
    rw [nhds_pi, Filter.mem_pi] at hN
    obtain ⟨I, hI, t, ht, hsub⟩ := hN
    obtain ⟨k, hk⟩ := (hI.insert 0).exists_notMem
    have hk0 : k ≠ 0 := fun h => hk (h ▸ Set.mem_insert 0 I)
    have hkI : k ∉ I := fun h => hk (Set.mem_insert_of_mem 0 h)
    refine ⟨k, fun c => ⟨Function.update 0 k |c|, hsub fun i hi => ?_, ?_⟩⟩
    · have hik : i ≠ k := fun h => hkI (h ▸ hi)
      rw [Function.update_of_ne hik]
      exact mem_of_mem_nhds (ht i)
    · show c ≤ Function.update (0 : ℕ → ℝ) k |c| k * (k : ℝ)
      rw [Function.update_self]
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hk0)
      exact (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hk1)

/-- `X ∧ B` moves with `B`: at `X = W(S¹, -)` and the reflection `h` of `B = S¹`, the map
`X(S¹) ∧ h` sends `id ∧ b` (`b ∈ ℝ¹`, `b ≠ 0`) to a point that `σ` along `S¹ ∧ S¹ → S²` tells
from `id ∧ b`. Catches a functor in `B` that ignores `h` (or applies it to the `X` factor).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, p. 7 (the
functoriality of `X ∧ B` in the based space `B`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedFunctor_map_reflect_ne (b : Fin 1 → ℝ) (hb : b ≠ 0) :
    (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        ((((smashBasedFunctor (representedW (sphereW 1))).map
          (⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
            (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩ :
            (sphere ℝ).level 1 ⟶ (sphere ℝ).level 1)).app (sphereW 1)).1
          (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (b : OnePoint (Fin 1 → ℝ)))) ≠
      (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (b : OnePoint (Fin 1 → ℝ))) := by
  intro h
  have h0 := congrArg (fun f : (sphereW 1).obj ⟶ (sphereW (1 + 1)).obj =>
    f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h
  have hneg := (circlePair_coe_inj 1 (u := 0) (u' := 0) (a := -b) (a' := b) h0).2
  refine hb (funext fun i => ?_)
  have hi := congrFun hneg i
  simp only [Pi.neg_apply] at hi
  show b i = 0
  linarith

/-- The unit natural pairing `X(C) ∧ S⁰ → X(C)`, `x ∧ 1 = x`, `x ∧ ∞ = ∗`, of any W-space `X`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, p. 7 (natural
pairings of W-spaces).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
noncomputable def unitNaturalPairing (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) :
    NaturalPairing X ((sphere ℝ).level 0) X where
  pair C :=
    { toFun := fun x s => Option.elim s (X.obj C).base fun _ => x
      continuous_toFun := by
        have : DiscreteTopology ((sphere ℝ).level 0) :=
          inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))
        refine continuous_prod_of_discrete_right.2 fun s => ?_
        cases s
        · exact continuous_const
        · exact continuous_id
      base_left := fun s => by cases s <;> rfl
      base_right := fun _ => rfl }
  natural g x s := by
    cases s
    · exact (X.map g).2
    · rfl

/-- The unit natural pairing of `W(S¹, -)` is not the zero pairing: `id ∧ 1 ↦ id ≠ ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, p. 7 (natural
pairings of W-spaces).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem unitNaturalPairing_ne_base :
    ((unitNaturalPairing (representedW (sphereW 1))).pair (sphereW 1)).toFun
        (𝟙 (sphereW 1).obj) one ≠ ((representedW (sphereW 1)).obj (sphereW 1)).base :=
  fun h => coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)

/-- (1.2) agrees with `σ` at `B = S⁰`: the map `X ∧ S⁰ → X` that `smashBasedHomEquiv` gives to
the unit natural pairing is the map `X ∧ S⁰ → X(− ∧ S⁰) = X` built from `σ` along any unit
pairings `A ∧ S⁰ → A` natural in `A`. Catches an inverse of (1.2) that reads the pairing at the
wrong level or the wrong factor, and a `σ` not built by `X(a ↦ φ(a, b))`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, display (1.2)
(p. 7), the correspondence realized here by `smashBasedHomEquiv`; §17 (p. 49), the
construction of `σ` from pairings.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedHomEquiv_symm_unit (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    (φ : ∀ A : FiniteCW.{0}, Pairing A.obj ((sphere ℝ).level 0) A.obj)
    (hφ : ∀ {A A' : FiniteCW.{0}} (g : A ⟶ A') (a : A.obj) (s : (sphere ℝ).level 0),
      ((𝟭 FiniteCW.{0}).map g).hom.1 ((φ A).toFun a s) = (φ A').toFun (g.hom.1 a) s)
    (hφ1 : ∀ (A : FiniteCW.{0}) (a : A.obj), (φ A).toFun a one = a) :
    (smashBasedHomEquiv X _ X).symm (unitNaturalPairing X) = smashBasedToShift X _ (𝟭 _) φ hφ := by
  refine NatTrans.ext (funext fun A => Subtype.ext (ContinuousMap.ext (Quot.ind fun z => ?_)))
  obtain ⟨x, s⟩ := z
  show Option.elim s (X.obj A).base (fun _ => x) =
    (X.map (ObjectProperty.homMk ((φ A).slice s))).1 x
  cases s with
  | none =>
    rw [show (ObjectProperty.homMk ((φ A).slice none) : A ⟶ A) =
        ObjectProperty.homMk (const A.obj A.obj) from
      InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a => (φ A).base_right a)),
      X.map_const]
    rfl
  | some u =>
    obtain rfl : u = 0 := Subsingleton.elim u 0
    rw [show (ObjectProperty.homMk ((φ A).slice (Option.some 0)) : A ⟶ A) = 𝟙 A from
      InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a => hφ1 A a)), X.map_id]
    rfl

end WSpace.SmashBasedSanity
