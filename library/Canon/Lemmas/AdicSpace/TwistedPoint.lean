import Canon.Lemmas.AdicSpace.DiscreteField
import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.AdicSpace.ValuedIso

/-!
# A discrete field with a non-trivial valuation at its point

For a discrete field `K` the adic spectrum `Spa(K, K)` is one point, carrying the trivial
valuation. Keeping the space and its structure sheaf but putting another valuation `v` of `K` on
the stalk gives an object `Spa.DiscreteField.twisted K v` of `(V)`. If `v` is not trivial on the
prime field, no open of it is isomorphic in `(V)` to the adic spectrum of a sheafy Huber pair with
the valuations of its points on the stalks: the trivial valuation of `K` pulls back to a point of
that spectrum, which is its only point.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace Spa.DiscreteField

variable (K : Type u) [Field K] [TopologicalSpace K] [DiscreteTopology K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- The one-point space `Spa(K, K)` of a discrete field `K` with its structure sheaf and, on the
stalk at the point, the valuation `v` of `K` in place of the trivial one. -/
def twisted (v : Valuation K Γ) : ValuedRingedSpace.{u} where
  carrier := TopCat.of (Spa (HuberPair.ofDiscrete K))
  presheaf := structurePresheaf (HuberPair.ofDiscrete K)
  IsSheaf := isSheafy K
  valuation x := ValuativeRel.ofValuation (v.comap (stalkHom K x).hom)
  isOpen_vlt x U hx b := by
    have e : {a : (structurePresheaf (HuberPair.ofDiscrete K)).obj (op U) |
        ¬ (ValuativeRel.ofValuation (v.comap (stalkHom K x).hom)).vle
          (TopCat.Presheaf.germ (structurePresheaf (HuberPair.ofDiscrete K) ⋙
            forget₂ _ CommRingCat) U x hx b)
          (TopCat.Presheaf.germ (structurePresheaf (HuberPair.ofDiscrete K) ⋙
            forget₂ _ CommRingCat) U x hx a)} =
        ev K _ (subset_of_mem K hx) ⁻¹' {k | ¬ v (ev K _ (subset_of_mem K hx) b) ≤ v k} := by
      ext a
      change ¬ v ((stalkHom K x).hom _) ≤ v ((stalkHom K x).hom _) ↔ _
      rw [stalkHom_germ, stalkHom_germ]
      rfl
    rw [e]
    exact (continuous_ev K _ (subset_of_mem K hx)).isOpen_preimage _ (isOpen_discrete _)

/-- On germs, the valuation of `twisted K v` is `v` after evaluation of the sections. -/
theorem twisted_vle_germ_iff (v : Valuation K Γ) (x : Spa (HuberPair.ofDiscrete K))
    (U : Opens (Spa (HuberPair.ofDiscrete K))) (hx : x ∈ U)
    (f g : (structurePresheaf (HuberPair.ofDiscrete K)).obj (op U)) :
    ((twisted K v).valuation x).vle
        (TopCat.Presheaf.germ (structurePresheaf (HuberPair.ofDiscrete K) ⋙
          forget₂ _ CommRingCat) U x hx f)
        (TopCat.Presheaf.germ (structurePresheaf (HuberPair.ofDiscrete K) ⋙
          forget₂ _ CommRingCat) U x hx g) ↔
      v (ev K (U : Set _) (subset_of_mem K hx) f) ≤
        v (ev K (U : Set _) (subset_of_mem K hx) g) := by
  change v ((stalkHom K x).hom _) ≤ v ((stalkHom K x).hom _) ↔ _
  rw [stalkHom_germ, stalkHom_germ]

/-- If `v` is not trivial on the prime field (`|n| < 1` for a natural number `n ≠ 0` of `K`), no
open neighbourhood of the point of `twisted K v` is isomorphic in `(V)` to the adic spectrum of a
sheafy Huber pair `(A', A'⁺)` with its structure sheaf and, on the stalks, valuations `val` that
compare germs as the points of the spectrum do. -/
theorem isEmpty_restrict_twisted_iso (v : Valuation K Γ) {n : ℕ} (hn : (n : K) ≠ 0)
    (hv : v (n : K) < 1) (U : Opens (twisted K v).carrier) (hU : point K ∈ U)
    {A' : Type u} [CommRing A'] [TopologicalSpace A'] (P' : HuberPair A') (hP' : P'.IsSheafy)
    (val : ∀ y : Spa P', ValuativeRel (StalkValuation.Stalk y))
    (hval : ∀ (y : Spa P') (a b : StalkValuation.Stalk y),
      (val y).vle a b ↔ StalkValuation.stalkRel y a b)
    (hopen : ∀ (y : Spa P') (W : Opens (Spa P')) (hy : y ∈ W)
      (b : (structurePresheaf P').obj (op W)),
      IsOpen {a : (structurePresheaf P').obj (op W) |
        ¬ (val y).vle (StalkValuation.germ W y hy b) (StalkValuation.germ W y hy a)}) :
    IsEmpty ((twisted K v).restrict U ≅
      ({ carrier := TopCat.of (Spa P')
         presheaf := structurePresheaf P'
         IsSheaf := hP'
         valuation := val
         isOpen_vlt := hopen } : ValuedRingedSpace.{u})) := by
  refine ⟨fun e => ?_⟩
  let x₀ : ((twisted K v).restrict U).carrier := ⟨point K, hU⟩
  let W₀ : Opens (Spa (HuberPair.ofDiscrete K)) :=
    U.isOpenEmbedding.functor.obj ((Opens.map e.hom.hom.base).obj ⊤)
  have hx₀ : point K ∈ W₀ := ⟨x₀, trivial, rfl⟩
  let ψ : A' →+* structureSections (HuberPair.ofDiscrete K)
      (W₀ : Set (Spa (HuberPair.ofDiscrete K))) :=
    (e.hom.hom.c.app (op ⊤)).1.comp (toStructureSections P' _)
  have hψ : Continuous ψ :=
    (e.hom.hom.c.app (op ⊤)).2.comp (continuous_toStructureSections P' _)
  let φ : A' →+* K := (ev K (W₀ : Set _) (subset_of_mem K hx₀)).comp ψ
  have hφ : Continuous φ := (continuous_ev K _ (subset_of_mem K hx₀)).comp hψ
  let y' : Spa P' := ⟨trivialRel φ,
    fun b => show IsOpen (φ ⁻¹' {k | ¬ (k = 0 → φ b = 0)}) from
      hφ.isOpen_preimage _ (isOpen_discrete _),
    fun a _ h => absurd ((map_one φ).symm.trans h) one_ne_zero⟩
  have hy : e.hom.hom.base x₀ = y' := by
    obtain ⟨z, hz⟩ := ValuedRingedSpace.base_surjective e y'
    rw [← hz]
    exact congrArg _ (Subtype.ext ((eq_point K x₀.1).trans (eq_point K z.1).symm))
  have key := e.hom.vle_germ_iff x₀ ⊤ trivial (toStructureSections P' _ 1)
    (toStructureSections P' _ (n : A'))
  have hr : ∀ y : Spa P', y = y' → StalkValuation.stalkRel y
      (StalkValuation.germ ⊤ y trivial (toStructureSections P' _ 1))
      (StalkValuation.germ ⊤ y trivial (toStructureSections P' _ (n : A'))) := by
    intro y hyy
    refine (StalkValuation.stalkRel_germ_toStructureSections_iff y 1 (n : A')).2 ?_
    rw [hyy]
    intro h0
    exact absurd ((map_natCast φ n).symm.trans h0) hn
  have hl := key.2 ((hval _ _ _).2 (hr _ hy))
  have E := PresheafedSpace.restrictStalkIso_hom_eq_germ_apply (C := CommRingCat)
    ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj
      (twisted K v).toPresheafedSpace) U.isOpenEmbedding
    ((Opens.map e.hom.hom.base).obj ⊤) x₀ trivial
  have hl' := (Iff.of_eq (congrArg₂ ((twisted K v).valuation (U.inclusion' x₀)).vle
    (E _) (E _))).1 hl
  have h1 : v (φ 1) ≤ v (φ (n : A')) := (twisted_vle_germ_iff K v (point K) W₀ hx₀ _ _).1 hl'
  rw [map_one, map_natCast, map_one] at h1
  exact not_le.2 hv h1

/-- The field `ℚ` with the discrete topology. -/
def DiscreteRat : Type := ℚ

/-- `ℚ` with the discrete topology is a field. -/
instance : Field DiscreteRat := inferInstanceAs (Field ℚ)

/-- The discrete topology on `ℚ`. -/
instance : TopologicalSpace DiscreteRat := ⊥

/-- The topology of `DiscreteRat` is discrete. -/
instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- The `2`-adic valuation on the discrete field `ℚ`. -/
def discreteRatValuation : Valuation DiscreteRat (WithZero (Multiplicative ℤ)) :=
  Rat.padicValuation 2

/-- `|2| < 1` for the `2`-adic valuation. -/
theorem discreteRatValuation_two_lt_one : discreteRatValuation ((2 : ℕ) : DiscreteRat) < 1 := by
  have h : Rat.padicValuation 2 ((2 : ℕ) : ℚ) = WithZero.exp (-1) := Rat.padicValuation_self 2
  rw [discreteRatValuation]
  refine lt_of_eq_of_lt h ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

/-- The one-point space `Spa(ℚ, ℚ)` of the discrete field `ℚ` with its structure sheaf and the
`2`-adic valuation on the stalk: an object of `(V)`. -/
def twistedRat : ValuedRingedSpace.{0} :=
  twisted DiscreteRat discreteRatValuation

/-- The space `twistedRat` has a point. -/
theorem nonempty_twistedRat : Nonempty twistedRat.carrier :=
  ⟨point DiscreteRat⟩

/-- No open neighbourhood of a point of `twistedRat` is isomorphic in `(V)` to the adic spectrum
of a sheafy Huber pair with its structure sheaf and, on the stalks, valuations that compare germs
as the points of the spectrum do. -/
theorem isEmpty_restrict_twistedRat_iso (U : Opens twistedRat.carrier) {x : twistedRat.carrier}
    (hU : x ∈ U) {A' : Type} [CommRing A'] [TopologicalSpace A'] (P' : HuberPair A')
    (hP' : P'.IsSheafy) (val : ∀ y : Spa P', ValuativeRel (StalkValuation.Stalk y))
    (hval : ∀ (y : Spa P') (a b : StalkValuation.Stalk y),
      (val y).vle a b ↔ StalkValuation.stalkRel y a b)
    (hopen : ∀ (y : Spa P') (W : Opens (Spa P')) (hy : y ∈ W)
      (b : (structurePresheaf P').obj (op W)),
      IsOpen {a : (structurePresheaf P').obj (op W) |
        ¬ (val y).vle (StalkValuation.germ W y hy b) (StalkValuation.germ W y hy a)}) :
    IsEmpty (twistedRat.restrict U ≅
      ({ carrier := TopCat.of (Spa P')
         presheaf := structurePresheaf P'
         IsSheaf := hP'
         valuation := val
         isOpen_vlt := hopen } : ValuedRingedSpace.{0})) :=
  isEmpty_restrict_twisted_iso DiscreteRat discreteRatValuation (n := 2)
    (show ((2 : ℕ) : ℚ) ≠ 0 by norm_num) discreteRatValuation_two_lt_one U
    (eq_point DiscreteRat x ▸ hU) P' hP' val hval hopen

end Spa.DiscreteField
