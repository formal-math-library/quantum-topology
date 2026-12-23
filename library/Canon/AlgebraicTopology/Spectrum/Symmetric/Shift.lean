import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Canon.AlgebraicTopology.HomotopyColimit.Pushout

open CategoryTheory Limits OnePoint Topology

noncomputable section

universe u

namespace SymmetricSpectrum

variable (X : SymmetricSpectrum.{u})

/-- The identification `X_a = X_b` for `a = b`, as a homeomorphism.
See more: Schwede, Symmetric spectra, Example 3.9.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.2.12, unnumbered example (end of
the remark).
Catalogue: ht-con-shift-of-a-symmetric-spectrum. -/
def levelCast {a b : ℕ} (h : a = b) : X.X a ≃ₜ X.X b := by
  subst h; exact Homeomorph.refl _

/-- The `m`-fold shift `shᵐX`: `(shᵐX)ₙ = X_{m+n}`, `Σn` acting through
`1 + γ = blockSum m n (1, γ)`, structure maps `σ_{m+n}`. `sh⁰X` has levels `X_{0+n}`; `sh X` is
`shift X 1`.
See more: Schwede, Symmetric spectra, Example 3.9.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.2.12, unnumbered example (end of
the remark).
Catalogue: ht-con-shift-of-a-symmetric-spectrum. -/
def shift (m : ℕ) : SymmetricSpectrum.{u} where
  X n := X.X (m + n)
  cg n := X.cg (m + n)
  wh n := X.wh (m + n)
  base n := X.base (m + n)
  act n := (X.act (m + n)).comp ((Equiv.Perm.blockSum m n).comp (MonoidHom.inr _ _))
  act_base n _ := X.act_base (m + n) _
  σ n := X.σ (m + n)
  kcont_σ n := X.kcont_σ (m + n)
  σ_base n := X.σ_base (m + n)
  σ_infty n := X.σ_infty (m + n)
  equivariant n k γ τ x p := by
    show iterStructureMap (fun j => X.base (m + j)) (fun j => X.σ (m + j)) n k
        (X.act (m + n) (Equiv.Perm.blockSum m n (1, γ)) x) (sphereAct k τ p) =
      X.act (m + (n + k)) (Equiv.Perm.blockSum m (n + k) (1, Equiv.Perm.blockSum n k (γ, τ)))
        (iterStructureMap (fun j => X.base (m + j)) (fun j => X.σ (m + j)) n k x p)
    have hσ : ∀ {a b : ℕ}, a = b → ∀ (y : X.X a) (z : X.X b), HEq y z → ∀ t,
        HEq (X.σ a y t) (X.σ b z t) := by rintro a b rfl y z h t; cases h; rfl
    have hit : ∀ (k : ℕ) (y : X.X (m + n)) (q : sphere k),
        HEq (iterStructureMap (fun j => X.base (m + j)) (fun j => X.σ (m + j)) n k y q)
          (iterStructureMap X.base X.σ (m + n) k y q) := by
      intro k
      induction k with
      | zero => intro y q; exact HEq.rfl
      | succ k ih =>
        intro y q
        induction q using OnePoint.rec with
        | infty => exact congr_arg_heq X.base (Nat.add_assoc m n (k + 1)).symm
        | coe v => exact hσ (Nat.add_assoc m n k).symm _ _ (ih y _) _
    have hact : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)),
        (∀ i, (g' (Fin.cast h i) : ℕ) = g i) → ∀ (y : X.X a) (z : X.X b), HEq y z →
        HEq (X.act a g y) (X.act b g' z) := by
      rintro a b rfl g g' hg y z h; cases h
      obtain rfl : g' = g := Equiv.ext fun i => Fin.ext (hg i)
      rfl
    have bL : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin a),
        Equiv.Perm.blockSum a b (g, g') (Fin.castAdd b j) = Fin.castAdd b (g j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    have bR : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin b),
        Equiv.Perm.blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
    refine eq_of_heq ((hit k _ _).trans ((heq_of_eq (X.equivariant (m + n) k
      (Equiv.Perm.blockSum m n (1, γ)) τ x p)).trans
      (hact (Nat.add_assoc m n k) _ _ (fun i => ?_) _ _ (hit k x p).symm)))
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [show Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.castAdd n l)) =
          Fin.castAdd (n + k) l from Fin.ext rfl]
        simp only [bL, Fin.val_castAdd, Equiv.Perm.one_apply]
      · rw [show Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.natAdd m l)) =
          Fin.natAdd m (Fin.castAdd k l) from Fin.ext rfl]
        simp only [bL, bR, Fin.val_castAdd, Fin.val_natAdd]
    · rw [show Fin.cast (Nat.add_assoc m n k) (Fin.natAdd (m + n) l) =
        Fin.natAdd m (Fin.natAdd n l) from Fin.ext (Nat.add_assoc m n l)]
      simp only [bR, Fin.val_natAdd]
      omega

/-- The `Σm`-action on `shᵐX`, through `τ + 1 = blockSum m n (τ, 1)` in every level; it commutes
with the `Σn`-actions and structure maps, making `shᵐX` a `Σm`-symmetric spectrum.
See more: Schwede, Symmetric spectra, Example 3.9.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.2.12, unnumbered example (end of
the remark).
Catalogue: ht-con-shift-of-a-symmetric-spectrum. -/
def shiftAct (m : ℕ) :
    Equiv.Perm (Fin m) →* ((n : ℕ) → (X.shift m).X n ≃ₜ (X.shift m).X n) :=
  MonoidHom.pi fun n =>
    (X.act (m + n)).comp ((Equiv.Perm.blockSum m n).comp (MonoidHom.inl _ _))

/-- The shuffle `χ_{n,m} : X_{n+m} → X_{m+n}`: the action of `χ_{n,m} ∈ Σ_{n+m}`, then
`X_{n+m} = X_{m+n}`.
See more: Schwede, Symmetric spectra, Example 3.11.
Catalogue: ht-con-map-from-suspension-to-shift. -/
def shuffleHomeo (n m : ℕ) : X.X (n + m) ≃ₜ X.X (m + n) :=
  (X.act (n + m) (Equiv.Perm.blockShuffle n m)).trans (X.levelCast (Nat.add_comm n m))

/-- The level components of `λ⁽ᵐ⁾ : Sᵐ ∧ Y → shᵐY`: `(t, y) ↦ χ_{n,m} · σᵐ(y, t)` (twist, `σᵐ`,
shuffle). Only level components are given: the underlying level-`n` function of `λ⁽ᵐ⁾`, curried
on `Sᵐ × Yₙ`. Not claimed: the bundled morphism of `Σm`-symmetric spectra `Sᵐ ∧ Y → shᵐY`, nor
the coherence square of (3.39) as a square of morphisms.
See more: Schwede, Symmetric spectra, (3.39), and the unnumbered coherence diagram following it.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
def shiftStructureMap (m n : ℕ) (t : sphere m) (y : X.X n) : (X.shift m).X n :=
  X.shuffleHomeo n m (iterStructureMap X.base X.σ n m y t)

/-- The level components `λₙ : S¹ ∧ Xₙ → X_{1+n}` of `λ_X : S¹ ∧ X → sh X`,
`(t, x) ↦ χ_{n,1} · σₙ(x, t)`; `χ_{n,1}` is the cycle `(1, …, n+1)` printed in (3.12), not its
inverse. Only level components are given. Not claimed: the bundled natural morphism
`λ_X : S¹ ∧ X → sh X` of symmetric spectra.
See more: Schwede, Symmetric spectra, Example 3.11.
Catalogue: ht-con-map-from-suspension-to-shift. -/
def suspensionToShift (n : ℕ) (t : sphere 1) (x : X.X n) : (X.shift 1).X n :=
  X.shuffleHomeo n 1 (X.σ n x t)

/-- The level components `λ̃ₙ : Xₙ → Ω X_{1+n}` of `λ̃_X : X → Ω(sh X)`, adjoint to `λ_X`:
`x ↦ (t ↦ χ_{n,1} · σₙ(x, t))`, a loop `S¹ → X_{1+n}` based at `∞`.
See more: Schwede, Symmetric spectra, (4.16).
Catalogue: ht-con-canonical-morphism-x-x-sh-x. -/
def adjointSuspensionToShift (n : ℕ) (x : X.X n) :
    {f : C(sphere 1, (X.shift 1).X n) // f ∞ = (X.shift 1).base n} :=
  ⟨⟨fun t => X.suspensionToShift n t x, (X.shuffleHomeo n 1).continuous.comp <|
      (X.kcont_σ n (i := CompHaus.of (ULift.{u} (sphere 1)))
        ⟨fun t => (x, t.down), continuous_const.prodMk continuous_uliftDown⟩).comp
          continuous_uliftUp⟩,
    by
      have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
        rintro a b rfl; rfl
      show X.suspensionToShift n ∞ x = X.base (1 + n)
      simp only [suspensionToShift, shuffleHomeo, Homeomorph.trans_apply, X.σ_infty, X.act_base,
        hc]
      rfl⟩

/-- The bonding structure of the tower `Ωᵉ shᵉ X`, level `n`: `X_{e+n} × S¹ → X_{e+1+n}`,
`(y, t) ↦ (1 + χ_{n,1}) · σ(y, t)`, which is `λ̃_{shᵉX}` read in `sh¹shᵉX = sh^{e+1}X`.
See more: Schwede, Symmetric spectra, (4.18), unnumbered construction before Proposition 4.19. Catalogue: infrastructure -/
def omegaShiftBond (n e : ℕ) (y : X.X (e + n)) (t : sphere 1) : X.X (e + 1 + n) :=
  X.levelCast (Nat.add_right_comm e n 1) (X.act (e + n + 1)
    (Equiv.Perm.blockSum e (n + 1) (1, Equiv.Perm.blockShuffle n 1)) (X.σ (e + n) y t))

/-- The bonding map `Ωᵉ(λ̃_{shᵉX}) : Ωᵉ X_{e+n} → Ω^{e+1} X_{e+1+n}` on cubes (loop coordinate
last).
See more: Schwede, Symmetric spectra, (4.18), unnumbered construction before Proposition 4.19. Catalogue: infrastructure -/
def omegaShiftLoop (n e : ℕ) (p : GenLoop (Fin e) (X.X (e + n)) (X.base (e + n))) :
    GenLoop (Fin (e + 1)) (X.X (e + 1 + n)) (X.base (e + 1 + n)) :=
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
    rintro a b rfl; rfl
  stabilizationLoop (Y := fun j => X.X (j + n)) (fun j => X.base (j + n)) (X.omegaShiftBond n)
    (fun j => by
      intro K g
      exact ((X.act (j + n + 1) _).trans (X.levelCast _)).continuous.comp (X.kcont_σ (j + n) g))
    (fun j t => by simp only [omegaShiftBond, X.σ_base, X.act_base, hc])
    (fun j y => by simp only [omegaShiftBond, X.σ_infty, X.act_base, hc]) p

/-- The underlying space of level `n` of `Ω∞sh∞X` (no `Σn`-action or structure maps): the reduced
mapping telescope of `Xₙ → Ω X_{1+n} → Ω² X_{2+n} → ⋯`, that is `⊔ₑ Ωᵉ X_{e+n} × I` with `(p, 1)`
glued to `(Ωᵉλ̃(p), 0)` and the points `(*, t)` of all cylinders, `*` the constant cube, glued to
one base point (the reduced cylinders `[e, e+1]₊ ∧ Ωᵉ X_{e+n}`).
See more: Schwede, Symmetric spectra, (4.18), unnumbered construction before Proposition 4.19;
Example 2.21 for the telescope. Catalogue: infrastructure -/
abbrev OmegaShiftInfty (n : ℕ) : Type u :=
  Quot fun (p q : Σ e, GenLoop (Fin e) (X.X (e + n)) (X.base (e + n)) × unitInterval) =>
    (∃ e x, p = ⟨e, (x, 1)⟩ ∧ q = ⟨e + 1, (X.omegaShiftLoop n e x, 0)⟩) ∨
      (p.2.1 = GenLoop.const ∧ q.2.1 = GenLoop.const)

/-- On `π_d(Xₑ)`, `d ≥ 2`: `[f] ↦ [λₑ ∘ (S¹ ∧ f)] ∈ π_{d+1}(X_{1+e})`, the `S¹` coordinate last;
the structure is `λ` itself (`suspensionToShift`, read in `X_{e+1}`). The printed map
`π̂1+k (λX) ◦ (S¹ ∧ −)` puts the `S¹` coordinate first; moving it last is the cyclic coordinate
permutation of `I^{d+1}`, of sign `(−1)^d`. Not claimed: that this map is `(−1)^d` times the
printed one (the sign is not proved here).
See more: Schwede, Symmetric spectra, Definition 3.14.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.6.1.
Catalogue: ht-def-semistable-symmetric-spectrum. -/
def suspensionToShiftClass (d e : ℕ) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    HomotopyGroup (Fin (d + 1)) ((X.shift 1).X e) ((X.shift 1).base e) :=
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
    rintro a b rfl; rfl
  cast (congrArg (fun j => HomotopyGroup (Fin (d + 1)) (X.X j) (X.base j)) (Nat.add_comm e 1))
    (stabilization X.base
      (fun j y t => X.levelCast (Nat.add_comm 1 j) (X.suspensionToShift j t y))
      (fun j => by
        intro K g
        exact (((X.shuffleHomeo j 1).trans (X.levelCast _)).continuous.comp (X.kcont_σ j g)))
      (fun j t => by simp only [suspensionToShift, shuffleHomeo, Homeomorph.trans_apply,
        X.σ_base, X.act_base, hc])
      (fun j y => by simp only [suspensionToShift, shuffleHomeo, Homeomorph.trans_apply,
        X.σ_infty, X.act_base, hc])
      d e x)

/-- `X` is *semistable*: `λ_X : S¹ ∧ X → sh X` is a `π̂_*`-isomorphism, read through the
suspension isomorphism `π̂_k X ≅ π̂_{k+1}(S¹ ∧ X)`: for every `k`, a class `[x] ∈ π̂_k X` with
`λ_*[x] = 0` is zero, and every class of `π̂_{k+1}(sh X)` is some `λ_*[x]`.
See more: Schwede, Symmetric spectra, Definition 3.14.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.6.1.
Catalogue: ht-def-semistable-symmetric-spectrum. -/
def IsSemistable : Prop :=
  ∀ k : ℤ, (∀ (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e) x,
      (X.shift 1).naiveClass (k + 1) (d := d + 1) (e := e) (by omega) (by omega)
        (X.suspensionToShiftClass d e x) = 0 → X.naiveClass k hd he x = 0) ∧
    ∀ y : (X.shift 1).naiveHomotopyGroup (k + 1), ∃ (d e : ℕ) (hd : (d : ℤ) = k + e)
      (he : (-k).toNat + 2 ≤ e) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)),
      y = (X.shift 1).naiveClass (k + 1) (d := d + 1) (e := e) (by omega) (by omega)
        (X.suspensionToShiftClass d e x)

end SymmetricSpectrum
