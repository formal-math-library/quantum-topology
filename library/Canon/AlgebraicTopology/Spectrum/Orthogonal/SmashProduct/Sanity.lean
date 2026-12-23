/-
Tests of the smash product of orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Colimits
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.MonoidRing

/-!
# Tests for the smash product of orthogonal spectra

Every two orthogonal spectra have a smash product, and it is unique.  For the suspension spectra of
discrete spaces `A` and `B` it is the suspension spectrum of `A × B`, and bimorphisms out of them
are functions on `A × B`.  A bispectrum is an orthogonal spectrum in each variable.  Every compactly
generated monoid has a monoid ring spectrum, unique up to isomorphism; its levels are `Sⁿ ∧ M₊`.
-/

namespace OrthogonalSpectrum.SmashProductSanity

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory Limits OnePoint Topology

universe u

/-- Every two orthogonal spectra have a smash product. -/
theorem nonempty_smashProduct (X Y : OrthogonalSpectrum.{u}) : Nonempty (SmashProduct X Y) :=
  ⟨smashProduct X Y⟩

/-- Two smash products of the same spectra are isomorphic by a unique isomorphism that respects the
bimorphisms. -/
theorem smashProduct_unique {X Y : OrthogonalSpectrum.{u}} (P Q : SmashProduct X Y) :
    ∃! e : P.spectrum ≅ Q.spectrum, P.ι.postcomp e.hom = Q.ι := by
  obtain ⟨f, hf⟩ := (P.universal _ Q.convenient).2 Q.ι
  obtain ⟨g, hg⟩ := (Q.universal _ P.convenient).2 P.ι
  refine ⟨⟨f, g, (P.universal _ P.convenient).1 ?_, (Q.universal _ Q.convenient).1 ?_⟩, hf,
    fun e he => Iso.ext ((P.universal _ Q.convenient).1 (he.trans hf.symm))⟩
  · exact (congrArg (Bimorphism.postcomp · g) hf).trans hg
  · exact (congrArg (Bimorphism.postcomp · f) hg).trans hf

/-- The smash product of the suspension spectra of two discrete spaces `A` and `B` is the suspension
spectrum of `A × B`, with the pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ (a, b)`. -/
theorem smashProduct_suspension {A B : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] (P : SmashProduct (suspension A) (suspension B)) :
    ∃ e : P.spectrum ≅ suspension (A × B), ∀ n m k (h : n + m = k) (v : OnePoint (Fin n → ℝ))
      (w : OnePoint (Fin m → ℝ)) a b,
        e.hom.f k (P.ι.map n m k h (point v a) (point w b)) = point (sphereJoin h v w) (a, b) := by
  obtain ⟨e, he, -⟩ := smashProduct_unique P (discreteProduct A B)
  exact ⟨e, fun n m k h v w a b => (congrArg (fun i => i.map n m k h (point v a) (point w b))
    he).trans (discreteProduct_map h v w a b)⟩

/-- The pairing of the suspension spectra of two discrete spaces is a bimorphism. -/
theorem bimorphism_suspension (A B : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] :
    ∃ i : Bimorphism (suspension A) (suspension B) (suspension (A × B)),
      i.map = OrthogonalSmash.suspensionPairing Prod.mk :=
  ⟨(discreteProduct A B).ι, rfl⟩

/-- A bimorphism out of the suspension spectra of two discrete spaces `A` and `B` is determined by
its values on the points `0 ∧ a` and `0 ∧ b`, and these are arbitrary. -/
theorem bijective_bimorphism (A B : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] (Z : OrthogonalSpectrum.{0}) :
    Function.Bijective fun (i : Bimorphism (suspension A) (suspension B) Z) (p : A × B) =>
      i.map 0 0 0 rfl (unitPoint p.1) (unitPoint p.2) := by
  refine ⟨fun i j h => bimorphism_ext (funext fun n => funext fun m => funext fun k =>
    funext fun h' => funext fun x => funext fun y => ?_), fun g => ?_⟩
  · obtain rfl | ⟨v, a, rfl⟩ := suspension_cases x
    · exact (i.map_base n m k h' ((suspension A).base n) y).1.trans
        (j.map_base n m k h' ((suspension A).base n) y).1.symm
    obtain rfl | ⟨w, b, rfl⟩ := suspension_cases y
    · exact (i.map_base n m k h' _ ((suspension B).base m)).2.trans
        (j.map_base n m k h' _ ((suspension B).base m)).2.symm
    · exact (bimorphism_point i h' v w a b).trans ((congrArg (fun z => Z.σ 0 k k _ z _)
        (congrFun h (a, b))).trans (bimorphism_point j h' v w a b).symm)
  · refine ⟨(discreteProduct A B).ι.postcomp
      (suspensionDesc ⟨g, continuous_of_discreteTopology⟩), funext fun p => ?_⟩
    exact (congrArg (Z.σ 0 0 0 _ (g p)) ((sphereSmash_coe (n := 0) (m := 0) rfl 0 0).trans
      (congrArg OnePoint.some (funext fun i => i.elim0)))).trans (Z.σ_zero 0 (g p))

/-- The points of `X(ℝⁿ) ∧ Y(ℝᵐ)`: the structure maps of the external smash product `X ∧̄ Y` act on
one factor each. -/
theorem externalSmash_σ (X Y : OrthogonalSpectrum.{u}) (n m p q r l : ℕ) (h : n + p = q)
    (h' : m + r = l) (x : X.X n) (y : Y.X m) (u : OnePoint (Fin p → ℝ)) (v : OnePoint (Fin r → ℝ)) :
    (externalSmash X Y).σ₂ q m r l h' ((externalSmash X Y).σ₁ n m p q h
      (_root_.SmashProduct.mk _ _ x y) u) v =
        _root_.SmashProduct.mk _ _ (X.σ n p q h x u) (Y.σ m r l h' y v) :=
  rfl

/-- A bispectrum with the second variable fixed is an orthogonal spectrum. -/
def row (Z : Bispectrum.{u}) (m : ℕ) : OrthogonalSpectrum.{u} where
  X n := Z.X n m
  base n := Z.base n m
  act n A := Z.act n m (A, 1)
  σ n p q h := Z.σ₁ n m p q h
  act_one n := Z.act_one n m
  act_mul n A B x := by rw [← Z.act_mul, Prod.mk_mul_mk, one_mul]
  act_base n A := Z.act_base n m (A, 1)
  continuous_act n := (Z.continuous_act n m).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  continuous_σ n p q h := Z.continuous_σ₁ n m p q h
  σ_base n p q h := Z.σ₁_base n m p q h
  σ_infty n p q h := Z.σ₁_infty n m p q h
  σ_zero n := Z.σ₁_zero n m
  σ_assoc n p r q l := Z.σ₁_assoc n m p q r l
  σ_equivariant n p q h A D C hC := Z.σ₁_equivariant n m p q h A 1 D C hC

/-- The category of the pushouts in pushout-products has pushouts. -/
theorem hasPushouts_convenientSpectrum : HasPushouts ConvenientSpectrum.{u} :=
  inferInstance

section MonoidRing

variable {M : Type} [Monoid M] [TopologicalSpace M]

/-- A compactly generated monoid whose product is continuous on the product of compactly generated
spaces has a monoid ring spectrum. -/
theorem nonempty_monoidRingSpectrum [IsGeneratedBy KTop.KTest.{0} M]
    (hM : KContinuous.{0} fun p : M × M => p.1 * p.2) : Nonempty (MonoidRingSpectrum M) :=
  ⟨monoidRingSpectrum hM⟩

/-- Every discrete monoid has a monoid ring spectrum. -/
theorem nonempty_monoidRingSpectrum_discrete [DiscreteTopology M] :
    Nonempty (MonoidRingSpectrum M) :=
  have := (KTop.isGeneratedBy_iff M).2 inferInstance
  nonempty_monoidRingSpectrum continuous_of_discreteTopology.continuousGeneratedBy

/-- The levels of a monoid ring spectrum are `Sⁿ ∧ M₊`. -/
theorem monoidRingSpectrum_level (S : MonoidRingSpectrum M) (n : ℕ) :
    ∃ e : S.ring.X n ≃ₜ _root_.SmashProduct (∞ : OnePoint (Fin n → ℝ)) (.inr () : M ⊕ Unit),
      ∀ v a, e (S.pt n v a) = _root_.SmashProduct.mk _ _ v (.inl a) := by
  let e := (Equiv.ofBijective _ (S.bijective n)).symm.trans
    (Equiv.ofBijective _ (bijective_smash_plus (Fin n → ℝ) M))
  have h₀ : e (S.ring.base n) = _root_.SmashProduct.base _ _ :=
    congrArg (Equiv.ofBijective _ (bijective_smash_plus (Fin n → ℝ) M))
      ((Equiv.ofBijective _ (S.bijective n)).symm_apply_apply none)
  have h v a : e (S.pt n v a) = _root_.SmashProduct.mk _ _ v (.inl a) := by
    induction v using OnePoint.rec with
    | infty =>
      rw [pt_infty, h₀]
      exact smash_sound (Or.inl rfl) (Or.inl rfl)
    | coe v =>
      exact congrArg (Equiv.ofBijective _ (bijective_smash_plus (Fin n → ℝ) M))
        ((Equiv.ofBijective _ (S.bijective n)).symm_apply_apply (Option.some (v, a)))
  refine ⟨⟨e, (S.isQuotientMap n).continuous_iff.2
    ((isQuotientMap_smash_plus (∞ : OnePoint (Fin n → ℝ)) M).continuous.congr ?_),
      (isQuotientMap_smash_plus (∞ : OnePoint (Fin n → ℝ)) M).continuous_iff.2
        ((S.isQuotientMap n).continuous.congr ?_)⟩, h⟩
  · rintro ⟨v, a | a⟩
    exacts [(h v a).symm, h₀.symm]
  · rintro ⟨v, a | a⟩
    exacts [(e.symm_apply_eq.2 (h v a).symm).symm, (e.symm_apply_eq.2 h₀.symm).symm]

/-- Two monoid ring spectra of the same monoid are isomorphic. -/
theorem monoidRingSpectrum_unique (S S' : MonoidRingSpectrum M) :
    ∃ e : S.ring ≅ S'.ring, ∀ n v a, e.hom.f n (S.pt n v a) = S'.pt n v a :=
  ⟨ringIso S S', fun _ => levelMap_pt S S'⟩

/-- The products of the monoid ring spectrum of the discrete free monoid on `ℕ ⊕ (ℕ → ℕ)` are not
continuous on the ordinary products of its levels. -/
theorem monoidRingSpectrum_not_continuous [TopologicalSpace (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))]
    [DiscreteTopology (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))]
    (S : MonoidRingSpectrum (FreeMonoid (ℕ ⊕ (ℕ → ℕ)))) :
    ¬ Continuous fun z : S.ring.X 1 × S.ring.X 1 => S.ring.μ 1 1 2 rfl z.1 z.2 :=
  not_continuous_monoidRing S

end MonoidRing

end OrthogonalSpectrum.SmashProductSanity
