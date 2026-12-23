import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift

open Topology OnePoint

noncomputable section

universe u

namespace SymmetricSpectrum

variable {X : ℕ → SymmetricSpectrum.{u}} (f : ∀ i n, C((X i).X n, (X (i + 1)).X n))

/-- Level `n` of the mapping telescope `tel_i Xⁱ`: `(⊔ᵢ Xⁱₙ × I)/∼`, where `(x, 1)` in the `i`th
cylinder is identified with `(fⁱₙ x, 0)` in the `(i+1)`st, and all points `(∗, t)` of all cylinders
are identified (the reduced cylinders `[i, i+1]₊ ∧ Xⁱₙ`). With the quotient topology. This is
the source's level formula when the `fⁱₙ` are based (as they are in `telescope`, by `hσ` and `hb`).
See more: Schwede, Symmetric spectra, Example 2.21.
Catalogue: ht-con-mapping-telescope-4. -/
abbrev telescopeLevel (n : ℕ) : Type u :=
  Quot fun p q : Σ i, (X i).X n × unitInterval =>
    (∃ i x, p = ⟨i, (x, 1)⟩ ∧ q = ⟨i + 1, (f i n x, 0)⟩) ∨
      (p.2.1 = (X p.1).base n ∧ q.2.1 = (X q.1).base n)

set_option linter.unusedVariables false in
/-- The mapping telescope `tel_i Xⁱ` of `X⁰ → X¹ → ⋯` as a symmetric spectrum: levels
`telescopeLevel f n`, based at the collapsed basepoint lines, `Σₙ` acting by `[i, x, t] ↦
[i, γ · x, t]` and `σₙ([i, x, t], s) = [i, σₙ(x, s), t]`. The `f i` must be `Σₙ`-equivariant (`ha`)
and commute with `σ` (`hσ`), and be based (`hb`, at level `0`; at levels `≥ 1` basedness follows
from `hσ`), so the levels are the source's formula for based level maps. `hcg`, `hwh`, `hk` are the
point-set facts (levels compactly generated weak Hausdorff, `σₙ` k-continuous) that the imports
cannot prove.
See more: Schwede, Symmetric spectra, Example 2.21.
Catalogue: ht-con-mapping-telescope-4. -/
def telescope
    (ha : ∀ i n γ x, f i n ((X i).act n γ x) = (X (i + 1)).act n γ (f i n x))
    (hσ : ∀ i n x s, f i (n + 1) ((X i).σ n x s) = (X (i + 1)).σ n (f i n x) s)
    (hb : ∀ i, f i 0 ((X i).base 0) = (X (i + 1)).base 0)
    (hcg : ∀ n, CompactlyGeneratedSpace (telescopeLevel f n))
    (hwh : ∀ n (K : CompHaus.{u}) (g : C(K, telescopeLevel f n)), IsClosed (Set.range g))
    (hk : ∀ n (σ' : telescopeLevel f n → sphere 1 → telescopeLevel f (n + 1)),
      (∀ i x t s, σ' (Quot.mk _ ⟨i, (x, t)⟩) s = Quot.mk _ ⟨i, ((X i).σ n x s, t)⟩) →
      KContinuous.{u} fun p : telescopeLevel f n × sphere 1 => σ' p.1 p.2) :
    SymmetricSpectrum.{u} :=
  let lmap : ∀ {n m : ℕ} (g : ∀ i, (X i).X n → (X i).X m),
      (∀ i, g i ((X i).base n) = (X i).base m) → (∀ i x, g (i + 1) (f i n x) = f i m (g i x)) →
      telescopeLevel f n → telescopeLevel f m := fun g hb hg =>
    Quot.lift (fun p => Quot.mk _ ⟨p.1, (g p.1 p.2.1, p.2.2)⟩) (by
      rintro _ _ (⟨i, x, rfl, rfl⟩ | ⟨hp, hq⟩)
      · exact Quot.sound (Or.inl ⟨i, g i x, rfl, by rw [hg]⟩)
      · exact Quot.sound (Or.inr ⟨(congrArg _ hp).trans (hb _), (congrArg _ hq).trans (hb _)⟩))
  let bs : ∀ n, telescopeLevel f n := fun n => Quot.mk _ ⟨0, ((X 0).base n, 0)⟩
  let sm : ∀ n, telescopeLevel f n → sphere 1 → telescopeLevel f (n + 1) := fun n y s =>
    lmap (fun i x => (X i).σ n x s) (fun i => (X i).σ_base n s) (fun i x => (hσ i n x s).symm) y
  let am : ∀ n, Equiv.Perm (Fin n) → telescopeLevel f n → telescopeLevel f n := fun n γ =>
    lmap (fun i => (X i).act n γ) (fun i => (X i).act_base n γ) (fun i x => (ha i n γ x).symm)
  have cont : ∀ n γ, Continuous (am n γ) := fun n γ =>
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun i =>
      continuous_sigmaMk.comp ((((X i).act n γ).continuous.comp continuous_fst).prodMk
        continuous_snd)))
  have amul : ∀ n γ δ y, am n (γ * δ) y = am n γ (am n δ y) := fun n γ δ y => by
    induction y using Quot.ind; rename_i p; obtain ⟨i, x, t⟩ := p
    show (Quot.mk _ ⟨i, ((X i).act n (γ * δ) x, t)⟩ : telescopeLevel f n) =
      Quot.mk _ ⟨i, ((X i).act n γ ((X i).act n δ x), t)⟩
    rw [map_mul, Homeomorph.mul_apply]
  have aone : ∀ n y, am n 1 y = y := fun n y => by
    induction y using Quot.ind; rename_i p; obtain ⟨i, x, t⟩ := p
    show (Quot.mk _ ⟨i, ((X i).act n 1 x, t)⟩ : telescopeLevel f n) = Quot.mk _ ⟨i, (x, t)⟩
    rw [map_one, Homeomorph.one_apply]
  have hit : ∀ n m i (x : (X i).X n) t (p : sphere m),
      iterStructureMap bs sm n m (Quot.mk _ ⟨i, (x, t)⟩) p =
        Quot.mk _ ⟨i, (iterStructureMap (X i).base (X i).σ n m x p, t)⟩ := by
    intro n m
    induction m with
    | zero =>
      intro i x t p
      induction p using OnePoint.rec with
      | infty => exact Quot.sound (Or.inr ⟨rfl, rfl⟩)
      | coe v => rfl
    | succ m ih =>
      intro i x t p
      induction p using OnePoint.rec with
      | infty => exact Quot.sound (Or.inr ⟨rfl, rfl⟩)
      | coe v =>
        change sm (n + m) (iterStructureMap bs sm n m (Quot.mk _ ⟨i, (x, t)⟩) _) _ = _
        rw [ih]; rfl
  { X := telescopeLevel f
    cg := hcg
    wh := hwh
    base := bs
    act n :=
      { toFun γ :=
          { toFun := am n γ
            invFun := am n γ⁻¹
            left_inv y := by rw [← amul, inv_mul_cancel, aone]
            right_inv y := by rw [← amul, mul_inv_cancel, aone]
            continuous_toFun := cont n γ
            continuous_invFun := cont n γ⁻¹ }
        map_one' := Homeomorph.ext (aone n)
        map_mul' γ δ := Homeomorph.ext (amul n γ δ) }
    act_base n γ := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : telescopeLevel f n))
      ((X 0).act_base n γ)
    σ := sm
    kcont_σ n := hk n (sm n) fun _ _ _ _ => rfl
    σ_base n t := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : telescopeLevel f (n + 1)))
      ((X 0).σ_base n t)
    σ_infty n y := by
      induction y using Quot.ind; rename_i p; obtain ⟨i, x, t⟩ := p
      exact Quot.sound (Or.inr ⟨(X i).σ_infty n x, rfl⟩)
    equivariant n m γ τ y p := by
      induction y using Quot.ind; rename_i q; obtain ⟨i, x, t⟩ := q
      refine (hit n m i _ t _).trans ?_
      rw [(X i).equivariant, hit]
      rfl }

end SymmetricSpectrum
