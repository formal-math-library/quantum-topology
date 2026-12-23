/-
The monoid ring spectra of compactly generated monoids.
-/
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Discontinuous
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.SuspensionProduct

/-!
# Monoid ring spectra

Let `M` be a compactly generated space with a monoid structure whose product is continuous on the
compactly generated product `M × M`.  The suspension spectrum of `M` with the products
`(v ∧ a, w ∧ b) ↦ (v, w) ∧ ab` is the monoid ring spectrum `S[M]`.

## Main definitions

* `monoidRing`: the orthogonal ring spectrum `S[M]`.
* `monoidRingSpectrum`: it is the monoid ring spectrum of `M`.
* `ringIso`: two monoid ring spectra of `M` are isomorphic.

## Main statements

* `not_continuous_monoidRing`: for a discrete free monoid, the products of the monoid ring spectrum
  are not continuous on ordinary products.
-/

open CategoryTheory FurtherTheory KTop MatrixGroupSpectrum OnePoint OrthogonalSpectrum Topology

noncomputable section

namespace ComplementaryLemmas.OrthogonalSmash

variable {M : Type} [Monoid M]

theorem plusMap_one_left (a : M ⊕ Unit) : plusMap (· * ·) (.inl 1) a = a := by
  rcases a with a | _
  exacts [congrArg Sum.inl (one_mul a), rfl]

theorem plusMap_one_right (a : M ⊕ Unit) : plusMap (· * ·) a (.inl 1) = a := by
  rcases a with a | _
  exacts [congrArg Sum.inl (mul_one a), rfl]

theorem plusMap_assoc (a b c : M ⊕ Unit) :
    plusMap (· * ·) (plusMap (· * ·) a b) c = plusMap (· * ·) a (plusMap (· * ·) b c) := by
  rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _
  exacts [congrArg Sum.inl (mul_assoc a b c), rfl, rfl, rfl, rfl, rfl, rfl, rfl]

variable [TopologicalSpace M] [IsGeneratedBy KTest.{0} M]

/-- The orthogonal ring spectrum `S[M]` with the products `(v ∧ a, w ∧ b) ↦ (v, w) ∧ ab`. -/
def monoidRing (hM : KContinuous.{0} fun p : M × M => p.1 * p.2) : FurtherNotions.OrthogonalRing where
  toMatrixGroupSpectrum := suspension M
  μ := suspensionPairing (· * ·)
  ι := unitPoint 1
  kcont_μ := kContinuous_suspensionPairing hM
  μ_base := (suspensionBimorphism hM).map_base
  μ_equivariant := (suspensionBimorphism hM).map_equivariant
  μ_assoc n m p k l h₁ h₂ := Quot.ind fun x => Quot.ind fun y => Quot.ind fun z =>
    congrArg (Quot.mk _) (Prod.ext (sphereOrthogonalRing.μ_assoc n m p k l h₁ h₂ x.1 y.1 z.1)
      (plusMap_assoc x.2 y.2 z.2))
  μ_unit n := Quot.ind fun x =>
    ⟨congrArg (Quot.mk _) (Prod.ext (sphereOrthogonalRing.μ_unit n x.1).1 (plusMap_one_left x.2)),
      congrArg (Quot.mk _)
        (Prod.ext (sphereOrthogonalRing.μ_unit n x.1).2 (plusMap_one_right x.2))⟩
  σ_eq_μ n m k h := Quot.ind fun x v => congrArg (Quot.mk _)
    (Prod.ext (sphereOrthogonalRing.σ_eq_μ n m k h x.1 v) (plusMap_one_right x.2).symm)
  central n C hC := Quot.ind fun x t => congrArg (Quot.mk _)
    (Prod.ext (sphereOrthogonalRing.central n C hC x.1 t)
      ((plusMap_one_right x.2).trans (plusMap_one_left x.2).symm))

/-- A compactly generated monoid whose product is continuous on the compactly generated product has
a monoid ring spectrum. -/
def monoidRingSpectrum (hM : KContinuous.{0} fun p : M × M => p.1 * p.2) :
    MonoidRingSpectrum M where
  ring := monoidRing hM
  pt _ v a := point v a
  bijective := bijective_point
  isQuotientMap := isQuotientMap_point
  act_pt _ _ _ _ := rfl
  σ_pt _ _ _ h v w a := congrArg (point · a) (sphereSmash_eq_sphereJoin h v w)
  μ_pt _ _ _ h v w a b := congrArg (point · (a * b)) (sphereSmash_eq_sphereJoin h v w)
  ι_pt := rfl

section Unique

omit [IsGeneratedBy KTest.{0} M]

variable (S S' : MonoidRingSpectrum M)

/-- The point `∞ ∧ a` of a monoid ring spectrum is the basepoint. -/
theorem pt_infty (n : ℕ) (a : M) : S.pt n ∞ a = S.ring.base n :=
  (S.σ_pt n 0 n rfl ∞ ∞ a).symm.trans (S.ring.σ_infty n 0 n rfl _)

/-- A point of a monoid ring spectrum is the basepoint or `v ∧ a`. -/
theorem monoidRing_cases {n : ℕ} (x : S.ring.X n) :
    x = S.ring.base n ∨ ∃ (v : OnePoint (Fin n → ℝ)) (a : M), x = S.pt n v a := by
  obtain ⟨_ | ⟨v, a⟩, rfl⟩ := (S.bijective n).2 x
  exacts [Or.inl rfl, Or.inr ⟨v, a, rfl⟩]

/-- The map `v ∧ a ↦ v ∧ a` of the levels of two monoid ring spectra of the same monoid. -/
def levelMap (n : ℕ) (x : S.ring.X n) : S'.ring.X n :=
  ((Equiv.ofBijective _ (S.bijective n)).symm x).elim (S'.ring.base n) fun r => S'.pt n r.1 r.2

theorem levelMap_base (n : ℕ) : levelMap S S' n (S.ring.base n) = S'.ring.base n :=
  congrArg (fun q : Option ((Fin n → ℝ) × M) => q.elim (S'.ring.base n) fun r => S'.pt n r.1 r.2)
    ((Equiv.ofBijective _ (S.bijective n)).symm_apply_apply none)

theorem levelMap_pt {n : ℕ} (v : OnePoint (Fin n → ℝ)) (a : M) :
    levelMap S S' n (S.pt n v a) = S'.pt n v a := by
  induction v using OnePoint.rec with
  | infty => rw [pt_infty, pt_infty, levelMap_base]
  | coe v =>
    exact congrArg (fun q : Option ((Fin n → ℝ) × M) =>
      q.elim (S'.ring.base n) fun r => S'.pt n r.1 r.2)
        ((Equiv.ofBijective _ (S.bijective n)).symm_apply_apply (Option.some (v, a)))

theorem continuous_levelMap (n : ℕ) : Continuous (levelMap S S' n) := by
  refine (S.isQuotientMap n).continuous_iff.2 ((S'.isQuotientMap n).continuous.congr ?_)
  rintro ⟨v, a | a⟩
  exacts [(levelMap_pt S S' v a).symm, (levelMap_base S S' n).symm]

/-- The morphism `v ∧ a ↦ v ∧ a` of two monoid ring spectra of the same monoid. -/
def ringMap : S.ring ⟶ S'.ring where
  f := levelMap S S'
  continuous_f := continuous_levelMap S S'
  f_base := levelMap_base S S'
  f_act n A x := by
    obtain rfl | ⟨v, a, rfl⟩ := monoidRing_cases S x
    · rw [S.ring.act_base, levelMap_base, S'.ring.act_base]
    · rw [S.act_pt, levelMap_pt, levelMap_pt, S'.act_pt]
  f_σ n m k h x w := by
    obtain rfl | ⟨v, a, rfl⟩ := monoidRing_cases S x
    · rw [S.ring.σ_base, levelMap_base, levelMap_base, S'.ring.σ_base]
    · rw [S.σ_pt, levelMap_pt, levelMap_pt, S'.σ_pt]
  f_μ n m k h x y := by
    obtain rfl | ⟨v, a, rfl⟩ := monoidRing_cases S x
    · rw [(S.ring.μ_base n m k h (S.ring.base n) y).1, levelMap_base, levelMap_base,
        (S'.ring.μ_base n m k h (S'.ring.base n) _).1]
    obtain rfl | ⟨w, b, rfl⟩ := monoidRing_cases S y
    · rw [(S.ring.μ_base n m k h _ (S.ring.base m)).2, levelMap_base, levelMap_base,
        (S'.ring.μ_base n m k h _ (S'.ring.base m)).2]
    · rw [S.μ_pt, levelMap_pt, levelMap_pt, levelMap_pt, S'.μ_pt]
  f_ι := by rw [S.ι_pt, levelMap_pt, S'.ι_pt]

/-- Two morphisms of orthogonal ring spectra with the same values are equal. -/
theorem ringHom_ext {A B : FurtherNotions.OrthogonalRing} {φ ψ : A ⟶ B}
    (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  have e : φ.toHom = ψ.toHom :=
    OrthogonalSpectrum.hom_ext (funext fun n => funext (h n))
  obtain ⟨f, _, _⟩ := φ
  obtain ⟨g, _, _⟩ := ψ
  obtain rfl : f = g := e
  rfl

/-- Two monoid ring spectra of the same monoid are isomorphic. -/
def ringIso : S.ring ≅ S'.ring where
  hom := ringMap S S'
  inv := ringMap S' S
  hom_inv_id := ringHom_ext fun n x => by
    obtain rfl | ⟨v, a, rfl⟩ := monoidRing_cases S x
    exacts [(congrArg (levelMap S' S n) (levelMap_base S S' n)).trans (levelMap_base S' S n),
      (congrArg (levelMap S' S n) (levelMap_pt S S' v a)).trans (levelMap_pt S' S v a)]
  inv_hom_id := ringHom_ext fun n x => by
    obtain rfl | ⟨v, a, rfl⟩ := monoidRing_cases S' x
    exacts [(congrArg (levelMap S S' n) (levelMap_base S' S n)).trans (levelMap_base S S' n),
      (congrArg (levelMap S S' n) (levelMap_pt S' S v a)).trans (levelMap_pt S S' v a)]

end Unique

/-- The products of a monoid ring spectrum of the discrete free monoid on `ℕ ⊕ (ℕ → ℕ)` are not
continuous for the ordinary product topology. -/
theorem not_continuous_monoidRing [TopologicalSpace (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))]
    [DiscreteTopology (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))]
    (S : MonoidRingSpectrum (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))) :
    ¬ Continuous fun z : S.ring.X 1 × S.ring.X 1 => S.ring.μ 1 1 2 rfl z.1 z.2 := by
  have hp : ∀ a, Continuous (S.pt 1 · a) := fun a =>
    (S.isQuotientMap 1).continuous.comp (g := fun q => Sum.elim (S.pt 1 q.1) _ q.2)
      (f := fun v => (v, Sum.inl a)) (continuous_id.prodMk continuous_const)
  exact not_continuous_pairing hp (pt_infty S 1) hp (pt_infty S 1) (pt_infty S 2)
    (S.isQuotientMap 2) (S.bijective 2).1 (S.ring.μ_base 1 1 2 rfl (S.ring.base 1) _).1
    (fun v w => S.μ_pt 1 1 2 rfl v w) (fun a => .of (.inl a)) (fun b => .of (.inr b))
    (N := fun c => match c.toList with
      | [.inl a, .inr b] => b a
      | _ => 0) fun _ _ => le_rfl

end ComplementaryLemmas.OrthogonalSmash
