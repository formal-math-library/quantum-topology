import Canon.AlgebraicGeometry.CharacterVariety.Rigid.ConstantTwist
import Canon.Lemmas.ComplementaryLemmas.ConstantFunctorTarget

universe u

noncomputable section

namespace AlgebraicGeometry.Space

open CategoryTheory

section General

variable {k : CommRingCat.{u}} {Γ : Type u} [Group Γ] {Q : Type u} [Group Q]

/-- (Check (a); degenerate: `G^L = Q_k`, so `G^∨ = 1`) For every `w`, the prestack of
`π = 𝟙 : Q_k → Q_k` has the object over `k` with `ρ(γ)` the constant map `w(γ)` and `z = 1`.
Catches a twisted prestack that is empty for `w ≠ 1`.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem ConstTwistedCharacterStack.twisted_nonempty_const (w : Γ →* Q) :
    Nonempty (ConstTwistedCharacterStack Γ (𝟙 (constGroupScheme k Q)) w) :=
  ⟨⟨⟨CommAlgCat.of k k, ((constGroupScheme.ι k Q).app _).hom.comp w⟩, 1, fun γ => by
    rw [inv_one, one_mul, mul_one]
    rfl⟩⟩

/-- (Check (b)) Over a nonzero `k` and for `Q ≠ 1`, the identity `π : Q_k → Q_k` is nontrivial on
points. Catches `Q_k` read as the constant presheaf, where every such `π` is trivial.
Catalogue: nt-con-constant-group-scheme. -/
theorem constGroupScheme.exists_nontrivial_π [Nontrivial k] [Nontrivial Q] :
    ∃ (π : constGroupScheme k Q ⟶ constGroupScheme k Q) (A : CommAlgCat.{u} k)
      (g : (constGroupScheme k Q).obj A), π.app A g ≠ 1 := by
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  refine ⟨𝟙 _, CommAlgCat.of k k, (constGroupScheme.ι k Q).app _ q, fun h => hq ?_⟩
  exact congrArg (fun g => (show LocallyConstant (PrimeSpectrum k) Q from g)
    (Classical.arbitrary _)) h

/-- `Q_k(0)` is trivial: `Spec 0` is empty, so there is one locally constant map `Spec 0 → Q`.
See more: edixhoven-vdgeer-moonen-av, (3.8) Examples, item 5, printed p. 32.
Catalogue: nt-con-constant-group-scheme. -/
theorem constGroupScheme_obj_zero
    (x : (constGroupScheme k Q).obj (CommAlgCat.of k PUnit.{u + 1})) : x = 1 :=
  LocallyConstant.ext fun p => isEmptyElim (show PrimeSpectrum PUnit.{u + 1} from p)

/-- So the constant group scheme is not the constant functor: every natural `π : Q_k → Q` into the
constant functor is trivial.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem constGroupScheme.app_eq_one_of_toConst
    (π : constGroupScheme k Q ⟶ (Functor.const _).obj (GrpCat.of Q)) (A : CommAlgCat.{u} k)
    (g : (constGroupScheme k Q).obj A) : π.app A g = 1 :=
  ComplementaryLemmas.ConstantFunctorTarget.app_eq_one constGroupScheme_obj_zero π A g

end General

section Field

variable {K : Type u} [Field K] (Q : Type u) [Group Q]

/-- The point `𝔭₁ = 0 × K` of `Spec (K × K)`. -/
abbrev prodPointFst : PrimeSpectrum (K × K) :=
  PrimeSpectrum.primeSpectrumProdHomeo.symm (.inl default)

/-- The point `𝔭₂ = K × 0` of `Spec (K × K)`. -/
abbrev prodPointSnd : PrimeSpectrum (K × K) :=
  PrimeSpectrum.primeSpectrumProdHomeo.symm (.inr default)

/-- `Spec (K × K)` has exactly the two points `𝔭₁`, `𝔭₂`. -/
theorem prodPoint_cases (x : PrimeSpectrum (K × K)) :
    x = prodPointFst ∨ x = prodPointSnd := by
  rcases h : PrimeSpectrum.primeSpectrumProdHomeo x with a | a
  · left
    rw [prodPointFst, ← Subsingleton.elim a default, ← h, Homeomorph.symm_apply_apply]
  · right
    rw [prodPointSnd, ← Subsingleton.elim a default, ← h, Homeomorph.symm_apply_apply]

/-- `Spec (K × K)` is discrete: it is homeomorphic to `Spec K ⊔ Spec K`, two points. -/
instance : DiscreteTopology (PrimeSpectrum (K × K)) :=
  PrimeSpectrum.primeSpectrumProdHomeo.symm.discreteTopology

/-- Evaluation at the two points, `Q_K(K × K) → Q × Q`. -/
def prodEval : (constGroupScheme (CommRingCat.of K) Q).obj (CommAlgCat.of K (K × K)) →* Q × Q :=
  (LocallyConstant.evalMonoidHom prodPointFst).prod (LocallyConstant.evalMonoidHom prodPointSnd)

/-- Evaluation at the two points is bijective: a locally constant map on `Spec (K × K)` is fixed
by its two values, and every pair of values is locally constant on the discrete two-point space. -/
theorem prodEval_bijective : Function.Bijective (prodEval (K := K) Q) := by
  constructor
  · intro f g h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine LocallyConstant.ext fun x => ?_
    rcases prodPoint_cases x with rfl | rfl
    · exact h1
    · exact h2
  · rintro ⟨a, b⟩
    refine ⟨(⟨fun x => Sum.elim (fun _ => a) (fun _ => b) (PrimeSpectrum.primeSpectrumProdHomeo x),
      IsLocallyConstant.of_discrete _⟩ : LocallyConstant (PrimeSpectrum (K × K)) Q), ?_⟩
    refine Prod.ext ?_ ?_
    · show Sum.elim (fun _ => a) (fun _ => b) (PrimeSpectrum.primeSpectrumProdHomeo
        (PrimeSpectrum.primeSpectrumProdHomeo.symm (.inl default))) = a
      rw [Homeomorph.apply_symm_apply]
      rfl
    · show Sum.elim (fun _ => a) (fun _ => b) (PrimeSpectrum.primeSpectrumProdHomeo
        (PrimeSpectrum.primeSpectrumProdHomeo.symm (.inr default))) = b
      rw [Homeomorph.apply_symm_apply]
      rfl

/-- (Check (c)) The bridge `Q_K(K × K) ≃* Q × Q` for a field `K`: a locally constant map on the
two-point space `Spec (K × K)` is a pair of elements of `Q`. Catches `Q_K` read as the constant
presheaf, whose value at `K × K` is `Q`.
Catalogue: nt-con-constant-group-scheme. -/
def constGroupScheme.prodEquiv :
    (constGroupScheme (CommRingCat.of K) Q).obj (CommAlgCat.of K (K × K)) ≃* Q × Q :=
  MulEquiv.ofBijective (prodEval Q) (prodEval_bijective Q)

/-- The bridge sends the constant map `q` to the diagonal `(q, q)`. -/
theorem constGroupScheme.prodEquiv_ι (q : Q) :
    constGroupScheme.prodEquiv (K := K) Q
      ((constGroupScheme.ι (CommRingCat.of K) Q).app (CommAlgCat.of K (K × K)) q) = (q, q) := rfl

/-- Over the field `K` itself (one point, connected) every point of `Q_K` is constant: the
constant maps `Q → Q_K(K)` are bijective. Catches `Q_k` read as all maps `Spec A → Q` with no
local constancy coupling, or as a product over points that miscounts a one-point spectrum.
See more: edixhoven-vdgeer-moonen-av, (3.8) Examples, item 5, printed p. 32, pdf p. 35.
Catalogue: nt-con-constant-group-scheme. -/
theorem constGroupScheme.ι_not_surjective_prod [Nontrivial Q] :
    ¬ Function.Surjective
      ((constGroupScheme.ι (CommRingCat.of K) Q).app (CommAlgCat.of K (K × K))) := by
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  intro h
  obtain ⟨r, hr⟩ := h ((constGroupScheme.prodEquiv (K := K) Q).symm (1, q))
  have h' := congrArg (constGroupScheme.prodEquiv (K := K) Q) hr
  rw [constGroupScheme.prodEquiv_ι, MulEquiv.apply_symm_apply] at h'
  exact hq ((congrArg Prod.snd h').symm.trans (congrArg Prod.fst h'))

/-- Over the field `K` itself (one point, connected) every point of `Q_K` is constant: the
constant maps `Q → Q_K(K)` are bijective. Catches `Q_k` read as all maps `Spec A → Q` with no
local constancy coupling, or as a product over points that miscounts a one-point spectrum.
See more: edixhoven-vdgeer-moonen-av, (3.8) Examples, item 5, printed p. 32, pdf p. 35.
Catalogue: nt-con-constant-group-scheme. -/
theorem constGroupScheme.ι_bijective_field :
    Function.Bijective ((constGroupScheme.ι (CommRingCat.of K) Q).app (CommAlgCat.of K K)) := by
  constructor
  · intro a b h
    exact congrArg (fun g => (show LocallyConstant (PrimeSpectrum K) Q from g) default) h
  · intro g
    refine ⟨(show LocallyConstant (PrimeSpectrum K) Q from g) default, ?_⟩
    refine LocallyConstant.ext fun x => ?_
    show (show LocallyConstant (PrimeSpectrum K) Q from g) default =
      (show LocallyConstant (PrimeSpectrum K) Q from g) x
    rw [Subsingleton.elim (α := PrimeSpectrum K) x default]

end Field

section ProjectivePlane

/-- The group functor `𝔾_m × (ℤ/2)_ℚ : A ↦ Aˣ × Q_ℚ(A)` with `Q = ℤˣ = {±1}`, an extension
`1 → 𝔾_m → 𝔾_m × ℤ/2 → ℤ/2 → 1`; it has one point over the zero algebra. -/
def unitsTimesSign : CommAlgCat.{0} (CommRingCat.of ℚ) ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Aˣ × (constGroupScheme (CommRingCat.of ℚ) ℤˣ).obj A)
  map f := GrpCat.ofHom ((Units.map f.hom.toMonoidHom).prodMap
    ((constGroupScheme (CommRingCat.of ℚ) ℤˣ).map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection `π : 𝔾_m × (ℤ/2)_ℚ → (ℤ/2)_ℚ`, with kernel `𝔾_m`. -/
def unitsTimesSign.sign : unitsTimesSign ⟶ constGroupScheme (CommRingCat.of ℚ) ℤˣ where
  app _ := GrpCat.ofHom (MonoidHom.snd _ _)
  naturality _ _ _ := rfl

/-- `𝔾_m × (ℤ/2)_ℚ` has one point over the zero algebra. -/
theorem unitsTimesSign_obj_zero
    (x : unitsTimesSign.obj (CommAlgCat.of (CommRingCat.of ℚ) PUnit.{1})) : x = 1 :=
  Prod.ext (Units.ext (Subsingleton.elim _ _)) (constGroupScheme_obj_zero x.2)

/-- The real projective plane (`Γ = π₁ = ℤ/2 = ℤˣ`, `w = id` its orientation character) with
`G^L = 𝔾_m × ℤ/2`: the local system `ρ(-1) = (-1, -1)` over `ℚ`, with `z = 1`, is an object of the
twisted prestack over the constant group scheme. Its `𝔾_m`-monodromy is `-1 ≠ 1` and `w ≠ 1`.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
def rp2TwistedUnits :
    ConstTwistedCharacterStack ℤˣ unitsTimesSign.sign (MonoidHom.id ℤˣ) :=
  ⟨⟨CommAlgCat.of ℚ ℚ, (Units.map (Int.castRingHom ℚ).toMonoidHom).prod
      ((constGroupScheme.ι (CommRingCat.of ℚ) ℤˣ).app _).hom⟩, 1, fun γ => by
    rw [inv_one, one_mul, mul_one]
    rfl⟩

/-- The object is non-degenerate: `w(-1) ≠ 1` and the `𝔾_m`-part of `ρ(-1)` is `-1 ≠ 1`.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2TwistedUnits_nondegenerate :
    MonoidHom.id ℤˣ (-1) ≠ 1 ∧
      (rp2TwistedUnits.toCharacterStack.rep (-1)).1 ≠ (1 : ℚˣ) := by
  refine ⟨by decide, fun h => ?_⟩
  have h' : (((-1 : ℤˣ) : ℤ) : ℚ) = 1 := congrArg (fun u : ℚˣ => (u : ℚ)) h
  norm_num at h'

/-- The constant functor would not serve: for the same `Γ`, `G = 𝔾_m × (ℤ/2)_ℚ` and `w` there is no
twisted local system for any `π : G → ℤˣ` into the constant functor.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2_isEmpty_of_constantFunctor
    (π : unitsTimesSign ⟶ (Functor.const _).obj (GrpCat.of ℤˣ)) :
    IsEmpty (TwistedCharacterStack ℤˣ π (MonoidHom.id ℤˣ)) :=
  ⟨fun ρ => rp2TwistedUnits_nondegenerate.1 (by
    rw [ComplementaryLemmas.ConstantFunctorTarget.eq_one_of_twisted unitsTimesSign_obj_zero ρ]
    rfl)⟩

/-- The same local system with `z` the constant `-1` (an object: `ℤˣ` is commutative). -/
def rp2TwistedUnitsNeg :
    ConstTwistedCharacterStack ℤˣ unitsTimesSign.sign (MonoidHom.id ℤˣ) :=
  ⟨rp2TwistedUnits.toCharacterStack,
    (constGroupScheme.ι (CommRingCat.of ℚ) ℤˣ).app _ (-1 : ℤˣ), fun γ =>
    LocallyConstant.ext fun x => by
      show (-1 : ℤˣ)⁻¹ * γ * -1 = γ
      rw [mul_comm _ γ, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- (Morphisms) From `z = 1` to `z = -1` over `𝟙 ℚ`, the conjugating element `g = (1, -1)` gives a
morphism, since `z_σ⁻¹ z_ρ = -1 = π(g)`.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2_hom_exists : Nonempty (rp2TwistedUnits ⟶ rp2TwistedUnitsNeg) :=
  ⟨⟨⟨𝟙 _, (1, (constGroupScheme.ι (CommRingCat.of ℚ) ℤˣ).app _ (-1 : ℤˣ)), fun γ =>
    Prod.ext (by
      show (1 : ℚˣ) * Units.map (Int.castRingHom ℚ).toMonoidHom γ =
        Units.map (Int.castRingHom ℚ).toMonoidHom γ * 1
      rw [one_mul, mul_one])
      (LocallyConstant.ext fun x => by
        show (-1 : ℤˣ) * γ = γ * -1
        exact mul_comm _ _)⟩,
    LocallyConstant.ext fun x => by
      show ((-1 : ℤˣ))⁻¹ * 1 = -1
      decide⟩⟩

/-- (Morphisms) No morphism from `z = 1` to `z = -1` has conjugating element `g = 1`: the
compatibility `z_σ⁻¹ f^*(z_ρ) = π(g)` fails for it. Catches a morphism condition that ignores
`z` (there `(𝟙, 1)` would be a morphism).
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2_hom_conj_ne_one (m : rp2TwistedUnits ⟶ rp2TwistedUnitsNeg) :
    CharacterStack.Hom.conj m.1 ≠ 1 := by
  intro h
  have h2 := m.2
  rw [h, map_one] at h2
  have h3 := congrArg (fun g => (show LocallyConstant (PrimeSpectrum ℚ) ℤˣ from g) default) h2
  revert h3
  show ((-1 : ℤˣ))⁻¹ * 1 ≠ 1
  decide

/-- Over the disconnected base `Spec (ℚ × ℚ)`: the base change of the local system with the
non-constant `z = (1, -1)` is an object. -/
def rp2TwistedUnitsProd :
    ConstTwistedCharacterStack ℤˣ unitsTimesSign.sign (MonoidHom.id ℤˣ) :=
  ⟨⟨CommAlgCat.of ℚ (ℚ × ℚ),
    (Units.map (algebraMap ℚ (ℚ × ℚ)).toMonoidHom).comp
      ((Units.map (Int.castRingHom ℚ).toMonoidHom)) |>.prod
      ((constGroupScheme.ι (CommRingCat.of ℚ) ℤˣ).app _).hom⟩,
    (constGroupScheme.prodEquiv (K := ℚ) ℤˣ).symm (1, -1), fun γ => by
    refine LocallyConstant.ext fun x => ?_
    show ((show LocallyConstant (PrimeSpectrum (ℚ × ℚ)) ℤˣ from
        (constGroupScheme.prodEquiv (K := ℚ) ℤˣ).symm (1, -1)) x)⁻¹ * γ *
      (show LocallyConstant (PrimeSpectrum (ℚ × ℚ)) ℤˣ from
        (constGroupScheme.prodEquiv (K := ℚ) ℤˣ).symm (1, -1)) x = γ
    rw [mul_comm _ γ, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- (Disconnected base) The object over `Spec (ℚ × ℚ)` has a `z` that is no constant map, so it
is not a twisted local system over the constant functor. Catches the constant functor in place of
the constant group scheme, and a check made only over connected bases.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2TwistedUnitsProd_iso_ne_const (q : ℤˣ) :
    rp2TwistedUnitsProd.iso ≠
      (constGroupScheme.ι (CommRingCat.of ℚ) ℤˣ).app (CommAlgCat.of ℚ (ℚ × ℚ)) q := by
  intro h
  have h' := congrArg (constGroupScheme.prodEquiv (K := ℚ) ℤˣ) h
  rw [constGroupScheme.prodEquiv_ι] at h'
  have h'' : ((1 : ℤˣ), (-1 : ℤˣ)) = (q, q) := by
    rw [← h']
    exact (MulEquiv.apply_symm_apply _ _).symm
  have h1 := congrArg Prod.fst h''
  have h2 := congrArg Prod.snd h''
  revert h1 h2
  rcases Int.units_eq_one_or q with rfl | rfl <;> decide

end ProjectivePlane

section MuTwo

open Classical

variable (A : Type) [CommRing A] [Algebra ℚ A]

/-- In a `ℚ`-algebra, `2` lies in no prime ideal. -/
theorem two_notMem (𝔭 : PrimeSpectrum A) : (2 : A) ∉ 𝔭.asIdeal := by
  intro h
  have hu : IsUnit (2 : A) := by
    have : IsUnit (algebraMap ℚ A 2) := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
    rwa [map_ofNat] at this
  exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

omit [Algebra ℚ A] in
/-- For `u² = 1`, `u - 1` or `u + 1` lies in every prime. -/
theorem sq_one_cases {u : A} (hu : u * u = 1) (𝔭 : PrimeSpectrum A) :
    u - 1 ∈ 𝔭.asIdeal ∨ u + 1 ∈ 𝔭.asIdeal := by
  have : (u - 1) * (u + 1) ∈ 𝔭.asIdeal := by
    rw [show (u - 1) * (u + 1) = u * u - 1 by ring, hu, sub_self]
    exact 𝔭.asIdeal.zero_mem
  exact 𝔭.isPrime.mem_or_mem this

/-- In a `ℚ`-algebra, `u - 1` and `u + 1` are never in the same prime. -/
theorem not_both {u : A} (𝔭 : PrimeSpectrum A) (h1 : u - 1 ∈ 𝔭.asIdeal) :
    u + 1 ∉ 𝔭.asIdeal := fun h2 =>
  two_notMem A 𝔭 (by
    have := 𝔭.asIdeal.sub_mem h2 h1
    rwa [show u + 1 - (u - 1) = 2 by ring] at this)

/-- The sign of a square root of unity `u` at `𝔭`: `1` if `u ≡ 1 mod 𝔭`, else `-1`; it is
locally constant because `u ≡ 1` and `u ≡ -1` cut `Spec A` into the open sets `D(u + 1)` and
`D(u - 1)` (`2` is a unit). -/
def sgnFun (u : A) (hu : u * u = 1) : LocallyConstant (PrimeSpectrum A) ℤˣ where
  toFun 𝔭 := if u - 1 ∈ 𝔭.asIdeal then 1 else -1
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    rcases Int.units_eq_one_or y with rfl | rfl
    · have : (fun 𝔭 : PrimeSpectrum A => if u - 1 ∈ 𝔭.asIdeal then (1 : ℤˣ) else -1) ⁻¹' {1} =
          (PrimeSpectrum.basicOpen (u + 1) : Set (PrimeSpectrum A)) := by
        ext 𝔭
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
          PrimeSpectrum.mem_basicOpen]
        by_cases h : u - 1 ∈ 𝔭.asIdeal
        · simp only [h, if_true, true_iff]
          exact not_both A 𝔭 h
        · simp only [h, if_false]
          exact iff_of_false (by decide) (not_not.2 ((sq_one_cases A hu 𝔭).resolve_left h))
      rw [this]
      exact (PrimeSpectrum.basicOpen _).isOpen
    · have : (fun 𝔭 : PrimeSpectrum A => if u - 1 ∈ 𝔭.asIdeal then (1 : ℤˣ) else -1) ⁻¹' {-1} =
          (PrimeSpectrum.basicOpen (u - 1) : Set (PrimeSpectrum A)) := by
        ext 𝔭
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
          PrimeSpectrum.mem_basicOpen]
        by_cases h : u - 1 ∈ 𝔭.asIdeal
        · simp only [h, if_true, not_true_eq_false]
          exact iff_of_false (by decide) id
        · simp only [h, if_false, not_false_eq_true]
      rw [this]
      exact (PrimeSpectrum.basicOpen _).isOpen

omit [Algebra ℚ A] in
/-- The sign is multiplicative. -/
theorem sgn_mul {u v : A} (hu : u * u = 1) (hv : v * v = 1) (𝔭 : PrimeSpectrum A) :
    (if u * v - 1 ∈ 𝔭.asIdeal then (1 : ℤˣ) else -1) =
      (if u - 1 ∈ 𝔭.asIdeal then 1 else -1) * (if v - 1 ∈ 𝔭.asIdeal then 1 else -1) := by
  by_cases h1 : u - 1 ∈ 𝔭.asIdeal <;> by_cases h2 : v - 1 ∈ 𝔭.asIdeal
  · have : u * v - 1 ∈ 𝔭.asIdeal := by
      rw [show u * v - 1 = (u - 1) * v + (v - 1) by ring]
      exact add_mem (Ideal.mul_mem_right _ _ h1) h2
    simp [h1, h2, this]
  · have : u * v - 1 ∉ 𝔭.asIdeal := fun h => h2 (by
      rw [show v - 1 = (u * v - 1) - (u - 1) * v by ring]
      exact sub_mem h (Ideal.mul_mem_right _ _ h1))
    simp [h1, h2, this]
  · have : u * v - 1 ∉ 𝔭.asIdeal := fun h => h1 (by
      rw [show u - 1 = (u * v - 1) - u * (v - 1) by ring]
      exact sub_mem h (Ideal.mul_mem_left _ _ h2))
    simp [h1, h2, this]
  · have hu' := (sq_one_cases A hu 𝔭).resolve_left h1
    have hv' := (sq_one_cases A hv 𝔭).resolve_left h2
    have : u * v - 1 ∈ 𝔭.asIdeal := by
      rw [show u * v - 1 = (u + 1) * (v + 1) - (u + 1) - (v + 1) by ring]
      exact sub_mem (sub_mem (Ideal.mul_mem_right _ _ hu') hu') hv'
    simp [h1, h2, this]

omit [Algebra ℚ A] in
/-- A square root of unity squares to `1` in `A`. -/
theorem rootsOfUnity_two_sq (ζ : rootsOfUnity 2 A) : ((ζ : Aˣ) : A) * ((ζ : Aˣ) : A) = 1 := by
  have h := (mem_rootsOfUnity 2 (ζ : Aˣ)).1 ζ.2
  rw [← Units.val_mul, ← pow_two, h, Units.val_one]

/-- The sign map `μ₂(A) → (ℤ/2)_ℚ(A)`. -/
def muTwoSignHom : rootsOfUnity 2 A →* LocallyConstant (PrimeSpectrum A) ℤˣ where
  toFun ζ := sgnFun A ((ζ : Aˣ) : A) (rootsOfUnity_two_sq A ζ)
  map_one' := LocallyConstant.ext fun 𝔭 => by
    simp [sgnFun]
  map_mul' ζ η := LocallyConstant.ext fun 𝔭 => by
    simp only [sgnFun, LocallyConstant.coe_mk, LocallyConstant.coe_mul, Pi.mul_apply,
      Subgroup.coe_mul, Units.val_mul]
    exact sgn_mul A (rootsOfUnity_two_sq A ζ) (rootsOfUnity_two_sq A η) 𝔭

end MuTwo

section MuTwoTest

/-- `μ₂ : A ↦ {u ∈ Aˣ | u² = 1}` over `ℚ`, the group scheme `Spec ℚ[x]/(x² - 1)`; it has one
point over the zero algebra. -/
def muTwo : CommAlgCat.{0} (CommRingCat.of ℚ) ⥤ GrpCat.{0} where
  obj A := GrpCat.of (rootsOfUnity 2 A)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
/-- The sign `π : μ₂ → (ℤ/2)_ℚ`, `u ↦ (𝔭 ↦ ±1 according as u ≡ ±1 mod 𝔭)`, natural in `A`. -/
def muTwoSign : muTwo ⟶ constGroupScheme (CommRingCat.of ℚ) ℤˣ where
  app A := GrpCat.ofHom (muTwoSignHom A)
  naturality A B f := by
    ext ζ
    refine LocallyConstant.ext fun 𝔭 => ?_
    show (if (f.hom (((show rootsOfUnity 2 A from ζ) : Aˣ) : A)) - 1 ∈
        (𝔭 : PrimeSpectrum B).asIdeal then (1 : ℤˣ) else -1) =
      (if (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 ∈
        (PrimeSpectrum.comap f.hom.toRingHom 𝔭).asIdeal then 1 else -1)
    have hm : f.hom (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 ∈
        (𝔭 : PrimeSpectrum B).asIdeal ↔ (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 ∈
        (PrimeSpectrum.comap f.hom.toRingHom 𝔭).asIdeal := by
      rw [show f.hom (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 =
        f.hom ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1) by rw [map_sub, map_one]]
      exact Iff.rfl
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hm.1 h1) h2
    · exact absurd (hm.2 h2) h1
    · rfl

/-- `μ₂` has one point over the zero algebra. -/
theorem muTwo_obj_zero (x : muTwo.obj (CommAlgCat.of (CommRingCat.of ℚ) PUnit.{1})) : x = 1 :=
  Subtype.ext (Units.ext (Subsingleton.elim _ _))

open Classical in
/-- The sign `μ₂(A) → (ℤ/2)_ℚ(A)` is injective: if `u ≡ 1` modulo every prime, `u - 1` is
nilpotent, `u + 1 = 2 + (u - 1)` is a unit and `(u - 1)(u + 1) = 0`. -/
theorem muTwoSign_injective (A : CommAlgCat.{0} (CommRingCat.of ℚ)) :
    Function.Injective (muTwoSign.app A) := by
  refine (injective_iff_map_eq_one (muTwoSign.app A).hom).2 fun ζ hζ => ?_
  have hmem : ∀ J : Ideal A, J.IsPrime →
      (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 ∈ J := fun J hJ => by
    have h := congrArg (fun g => (show LocallyConstant (PrimeSpectrum A) ℤˣ from g) ⟨J, hJ⟩) hζ
    change (if (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 ∈ J then (1 : ℤˣ) else -1) =
      1 at h
    by_contra hn
    rw [if_neg hn] at h
    exact absurd h (by decide)
  have hnil := (nilpotent_iff_mem_prime).2 hmem
  have hunit : IsUnit ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) + 1) := by
    have h2 : IsUnit (2 : A) := by
      have : IsUnit (algebraMap ℚ A 2) := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
      rwa [map_ofNat] at this
    have := hnil.isUnit_add_left_of_commute h2 (Commute.all _ _)
    rwa [show (2 : A) + ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1) =
      (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) + 1 by ring] at this
  have hprod : ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1) *
      ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) + 1) = 0 := by
    have hsq := rootsOfUnity_two_sq A (show rootsOfUnity 2 A from ζ)
    rw [show ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1) *
      ((((show rootsOfUnity 2 A from ζ) : Aˣ) : A) + 1) =
      (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) *
        (((show rootsOfUnity 2 A from ζ) : Aˣ) : A) - 1 by ring]
    exact sub_eq_zero.2 hsq
  exact Subtype.ext (Units.ext (sub_eq_zero.1 (hunit.mul_left_eq_zero.1 hprod)))

open Classical in
/-- The sign `μ₂(A) → (ℤ/2)_ℚ(A)` is surjective: a locally constant sign `s` is the sign of
`1 - 2e`, `e` the idempotent whose basic open set is `s = -1`. -/
theorem muTwoSign_surjective (A : CommAlgCat.{0} (CommRingCat.of ℚ)) :
    Function.Surjective (muTwoSign.app A) := by
  intro s
  let s' : LocallyConstant (PrimeSpectrum A) ℤˣ := s
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.isClopen_iff.1 (s'.isLocallyConstant.isClopen_fiber (-1))
  have hsq : (1 - 2 * e) * (1 - 2 * e) = (1 : A) := by
    have : (1 - 2 * e) * (1 - 2 * e) = 1 - 4 * e + 4 * (e * e) := by ring
    rw [this, he.eq]
    ring
  let u : Aˣ := ⟨1 - 2 * e, 1 - 2 * e, hsq, hsq⟩
  have hu : u ∈ rootsOfUnity 2 A := by
    rw [mem_rootsOfUnity]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, pow_two]; exact hsq)
  have h2u : IsUnit (2 : A) := by
    have : IsUnit (algebraMap ℚ A 2) := (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _
    rwa [map_ofNat] at this
  have key : ∀ p : PrimeSpectrum A,
      (if (1 - 2 * e) - 1 ∈ p.asIdeal then (1 : ℤˣ) else -1) = s' p := by
    intro p
    have h2 : (2 : A) ∉ p.asIdeal := fun h =>
      p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h h2u)
    have hiff : (1 - 2 * e) - 1 ∈ p.asIdeal ↔ e ∈ p.asIdeal := by
      rw [show (1 - 2 * e) - 1 = -(2 * e) by ring, neg_mem_iff]
      exact ⟨fun h => (p.isPrime.mem_or_mem h).resolve_left h2,
        fun h => Ideal.mul_mem_left _ _ h⟩
    have hfib : s' p = -1 ↔ e ∉ p.asIdeal := by
      have := congrArg (fun S : Set (PrimeSpectrum A) => p ∈ S) hU
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at this
      exact Iff.of_eq this
    by_cases hep : e ∈ p.asIdeal
    · rw [if_pos (hiff.2 hep)]
      rcases Int.units_eq_one_or (s' p) with h | h
      · exact h.symm
      · exact absurd (hfib.1 h) (not_not.2 hep)
    · rw [if_neg (fun h => hep (hiff.1 h))]
      exact (hfib.2 hep).symm
  exact ⟨⟨u, hu⟩, LocallyConstant.ext fun 𝔭 => key 𝔭⟩

/-- `π : μ₂ → (ℤ/2)_ℚ` is bijective at every `ℚ`-algebra, so `μ₂` and
the constant group scheme `(ℤ/2)_ℚ` are isomorphic group functors (`2` is invertible). Catches
`Q_k` read as any functor that is not the constant group scheme: the constant presheaf `ℤˣ` is not
`μ₂` (it has two points over `0`).
Catalogue: nt-con-constant-group-scheme. -/
theorem muTwoSign_bijective (A : CommAlgCat.{0} (CommRingCat.of ℚ)) :
    Function.Bijective (muTwoSign.app A) :=
  ⟨muTwoSign_injective A, muTwoSign_surjective A⟩

/-- (Check (e), bundled) The natural isomorphism `μ₂ ≅ (ℤ/2)_ℚ` of group functors on
`ℚ`-algebras, with the sign as its forward map.
Catalogue: nt-con-constant-group-scheme. -/
def muTwoIso : muTwo ≅ constGroupScheme (CommRingCat.of ℚ) ℤˣ :=
  NatIso.ofComponents
    (fun A => (MulEquiv.ofBijective (muTwoSign.app A).hom (muTwoSign_bijective A)).toGrpIso)
    (fun f => muTwoSign.naturality f)

/-- The tautological `ρ : ℤ/2 = ℤˣ → μ₂(ℚ)`, `-1 ↦ -1`. -/
def rp2MuTwoRep : ℤˣ →* rootsOfUnity 2 ℚ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).codRestrict (rootsOfUnity 2 ℚ) fun γ => by
    rw [mem_rootsOfUnity, ← map_pow, Int.units_sq, map_one]

open Classical in
/-- (Check (e), the witness) The real projective plane with the affine `G^L = μ₂` (`μ₂(0) = 1`),
`π : μ₂ → (ℤ/2)_ℚ` the sign and `w = id ≠ 1`: `ρ(-1) = -1 ∈ μ₂(ℚ)` with `z = 1` is an object.
Catches a twisted prestack that is empty for `w ≠ 1` and an affine `G`.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
def rp2TwistedMuTwo : ConstTwistedCharacterStack ℤˣ muTwoSign (MonoidHom.id ℤˣ) :=
  ⟨⟨CommAlgCat.of ℚ ℚ, rp2MuTwoRep⟩, 1, fun γ => by
    rw [inv_one, one_mul, mul_one]
    refine LocallyConstant.ext fun 𝔭 => ?_
    show γ = if (((γ : ℤ) : ℚ) - 1) ∈ (𝔭 : PrimeSpectrum ℚ).asIdeal then 1 else -1
    rcases Int.units_eq_one_or γ with rfl | rfl
    · rw [if_pos (by rw [Units.val_one, Int.cast_one, sub_self]; exact Ideal.zero_mem _)]
    · have h : ((((-1 : ℤˣ) : ℤ) : ℚ) - 1) ∉ (𝔭 : PrimeSpectrum ℚ).asIdeal := fun h =>
        (𝔭 : PrimeSpectrum ℚ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
          (IsUnit.mk0 ((((-1 : ℤˣ) : ℤ) : ℚ) - 1) (by norm_num)))
      rw [if_neg h]⟩

/-- The constant functor would not serve: on the same data there is no twisted local system for any
`π : μ₂ → ℤˣ` into the constant functor.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem rp2_muTwo_isEmpty_of_constantFunctor (π : muTwo ⟶ (Functor.const _).obj (GrpCat.of ℤˣ)) :
    IsEmpty (TwistedCharacterStack ℤˣ π (MonoidHom.id ℤˣ)) :=
  ⟨fun ρ => absurd (ComplementaryLemmas.ConstantFunctorTarget.eq_one_of_twisted muTwo_obj_zero ρ)
    (fun h => by
      have := congrArg (fun f : ℤˣ →* ℤˣ => f (-1)) h
      revert this
      decide)⟩

/-- A group functor with one point over the zero algebra, as every affine group scheme has, can have
twisted local systems with a non-trivial twist `w`: `μ₂` over `ℚ` has one on the projective plane.
Catches a twisted prestack that is empty for every affine group scheme and every non-orientable
surface. Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem exists_constTwistedCharacterStack :
    ∃ (G : CommAlgCat.{0} (CommRingCat.of ℚ) ⥤ GrpCat.{0})
      (π : G ⟶ constGroupScheme (CommRingCat.of ℚ) ℤˣ),
      (∀ x : G.obj (CommAlgCat.of (CommRingCat.of ℚ) PUnit.{1}), x = 1) ∧
        Nonempty (ConstTwistedCharacterStack ℤˣ π (MonoidHom.id ℤˣ)) :=
  ⟨muTwo, muTwoSign, muTwo_obj_zero, ⟨rp2TwistedMuTwo⟩⟩

end MuTwoTest

end AlgebraicGeometry.Space
