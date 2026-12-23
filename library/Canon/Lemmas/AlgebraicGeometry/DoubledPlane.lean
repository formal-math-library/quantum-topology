import Canon.Lemmas.AlgebraicGeometry.SymplecticSpace
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The doubled Lagrangian plane in affine four-space

The plane `y₁ = y₂ = 0` of affine four-space, doubled in the direction of `y₁`: the closed
subscheme with the equations `y₁² = y₂ = 0`.  The functions that vanish on it are closed under the
standard bracket and it has half the dimension of the space, but it is not reduced.
-/

noncomputable section

universe u

namespace AlgebraicGeometry.SymplecticSpace

open CategoryTheory TopologicalSpace MvPolynomial TrivSqZeroExt TensorProduct

/-- The coordinate ring of the doubled plane, `k[x₁, x₂, ε]/(ε²)`. -/
abbrev DoubleCoord (k : Type u) [CommRing k] : Type u := DualNumber (MvPolynomial (Fin 2) k)

variable {k : Type u} [CommRing k]

/-- The restriction to the doubled plane: `y₁` goes to `ε` and `y₂` to `0`. -/
def doubleMap : Coord k →ₐ[k] DoubleCoord k := aeval ![inl (X 0), inr 1, inl (X 1), 0]

/-- The inclusion of the doubled plane. -/
abbrev doubleIn : Spec (.of (DoubleCoord k)) ⟶ space k :=
  Spec.map (CommRingCat.ofHom (doubleMap (k := k)).toRingHom)

/-- A partial derivative along the plane, on the functions on the doubled plane. -/
def doubleDeriv (j : Fin 2) : Derivation k (DoubleCoord k) (DoubleCoord k) :=
  Derivation.mk'
    { toFun := fun a => inl (pderiv j a.fst) + inr (pderiv j a.snd)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
    fun a b => by
      ext
      · simp [Derivation.leibniz]
      · simp [Derivation.leibniz]; ring

theorem surjective_doubleMap : Function.Surjective (doubleMap (k := k)) := by
  have h : ∀ p : MvPolynomial (Fin 2) k,
      doubleMap (aeval ![(X 0 : Coord k), X 2] p) = inl p := fun p => by
    have e : (doubleMap (k := k)).comp (aeval ![(X 0 : Coord k), X 2]) =
        inlAlgHom k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) := by
      ext i : 1
      fin_cases i <;> simp [doubleMap]
    exact congrArg (fun f => f p) e
  intro a
  refine ⟨aeval ![X 0, X 2] a.fst + aeval ![X 0, X 2] a.snd * X 1, ?_⟩
  rw [map_add, map_mul, h, h]
  ext <;> simp [doubleMap]

instance : IsClosedImmersion (doubleIn (k := k)) :=
  IsClosedImmersion.spec_of_surjective _ surjective_doubleMap

theorem doubleMap_pderiv (f : Coord k) :
    doubleMap (pderiv 0 f) = doubleDeriv 0 (doubleMap f) ∧
      doubleMap (pderiv 2 f) = doubleDeriv 1 (doubleMap f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [doubleMap]
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h.1, h.2]
    fin_cases n <;> simp [doubleMap, doubleDeriv, pderiv_X]

theorem specValue_app_double {V : (space k).Opens} (x : (doubleIn (k := k)) ⁻¹ᵁ V)
    (t : Γ(space k, V)) :
    specValue x (((doubleIn (k := k)).app V).hom t) =
      Localization.localRingHom
        (PrimeSpectrum.comap (doubleMap (k := k)).toRingHom (specPoint x)).asIdeal
        (specPoint x).asIdeal (doubleMap (k := k)).toRingHom rfl
        (specValue (⟨PrimeSpectrum.comap (doubleMap (k := k)).toRingHom (specPoint x), x.2⟩ : V)
          t) :=
  StructureSheaf.comapₗ_eq_localRingHom _ V _ (fun _ h => h) t x

theorem app_double_d_eq_zero (i : Fin 4) (j : Fin 2)
    (hij : ∀ a : Coord k, doubleMap (pderiv i a) = doubleDeriv j (doubleMap a))
    {V : (space k).Opens} (s : Γ(space k, V)) (hs : ((doubleIn (k := k)).app V).hom s = 0) :
    ((doubleIn (k := k)).app V).hom (d i V s) = 0 := by
  refine specValue_injective fun x => ?_
  let φ := (doubleMap (k := k)).toRingHom
  let ψ := Localization.localRingHom (PrimeSpectrum.comap φ (specPoint x)).asIdeal
    (specPoint x).asIdeal φ rfl
  let y : V := ⟨PrimeSpectrum.comap φ (specPoint x), x.2⟩
  have key : ∀ b, ψ ((pderiv i : Derivation k (Coord k) (Coord k)).localize
        (specPoint y).asIdeal.primeCompl b) =
      (doubleDeriv (k := k) j).localize (specPoint x).asIdeal.primeCompl (ψ b) := by
    intro b
    obtain ⟨⟨a, t⟩, hb⟩ := IsLocalization.surj (specPoint y).asIdeal.primeCompl b
    have htl : ∀ a : Coord k, ψ (algebraMap _ _ a) = algebraMap _ _ (doubleMap a) :=
      fun a => Localization.localRingHom_to_map _ _ _ _ a
    have h1 := (Derivation.localize_mul (specPoint y).asIdeal.primeCompl
      (pderiv i : Derivation k (Coord k) (Coord k)) b (algebraMap _ _ (t : Coord k))).symm.trans
      (congrArg _ hb)
    rw [Derivation.localize_algebraMap, Derivation.localize_algebraMap] at h1
    have h2 := congrArg ψ hb
    rw [map_mul, htl, htl] at h2
    have h3 := (Derivation.localize_mul (specPoint x).asIdeal.primeCompl (doubleDeriv (k := k) j)
      (ψ b) (algebraMap _ _ (doubleMap (t : Coord k)))).symm.trans (congrArg _ h2)
    rw [Derivation.localize_algebraMap, Derivation.localize_algebraMap] at h3
    have h4 := congrArg ψ h1
    rw [map_add, map_mul, map_mul, htl, htl, htl, hij, hij] at h4
    have hu : IsUnit (ψ (algebraMap _ _ (t : Coord k))) :=
      (IsLocalization.map_units _ t).map ψ
    rw [htl] at hu
    refine hu.mul_right_cancel ?_
    linear_combination h4 - h3
  rw [specValue_app_double, d, specValue_specDeriv, key, ← specValue_app_double, hs, map_zero,
    map_zero]

/-- The functions that vanish on the doubled plane are closed under the bracket. -/
theorem app_double_brack_eq_zero {V : (space k).Opens} (f g : Γ(space k, V))
    (hf : ((doubleIn (k := k)).app V).hom f = 0) (hg : ((doubleIn (k := k)).app V).hom g = 0) :
    ((doubleIn (k := k)).app V).hom (brack V f g) = 0 := by
  have h0 := app_double_d_eq_zero (V := V) 0 0 fun a => (doubleMap_pderiv (k := k) a).1
  have h2 := app_double_d_eq_zero (V := V) 2 1 fun a => (doubleMap_pderiv (k := k) a).2
  simp only [brack, map_add, map_sub, map_mul, h0 f hf, h0 g hg, h2 f hf, h2 g hg]
  ring

section Field

variable {K : Type u} [Field K]

/-- The maximal ideals of the coordinate ring of the doubled plane have height two. -/
theorem height_doubleCoord (P : Ideal (DoubleCoord K)) [hP : P.IsMaximal] : P.height = 2 := by
  let π : DoubleCoord K →+* MvPolynomial (Fin 2) K :=
    (fstHom K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toRingHom
  have hπ : Function.Surjective π := fun p => ⟨inl p, rfl⟩
  have hk : RingHom.ker π ≤ nilradical (DoubleCoord K) := fun a ha => ⟨2, by
    have h : a.fst = 0 := ha
    ext <;> simp [pow_two, h]⟩
  let e : PrimeSpectrum (MvPolynomial (Fin 2) K) ≃o PrimeSpectrum (DoubleCoord K) :=
    { Equiv.ofBijective _ (PrimeSpectrum.isHomeomorph_comap π
        (fun p => ⟨1, one_pos, by rw [pow_one]; exact hπ p⟩) hk).bijective with
      map_rel_iff' := fun {a b} => Ideal.comap_le_comap_iff_of_surjective _ hπ _ _ }
  obtain ⟨y, hy⟩ := e.surjective ⟨P, hP.isPrime⟩
  have hm : y.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isMax_iff, ← e.isMax_apply, hy, PrimeSpectrum.isMax_iff]
    exact hP
  have h := Order.height_orderIso e y
  rw [hy, ← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight,
    MvPolynomial.height_eq_natCard_of_isMaximal] at h
  simpa using h

/-- At each closed point the doubled plane has half the dimension of the space. -/
theorem dimension_double (x : Spec (.of (DoubleCoord K)))
    (hx : IsClosed ({x} : Set (Spec (.of (DoubleCoord K))))) :
    ringKrullDim ((Spec (.of (DoubleCoord K))).presheaf.stalk x) +
        ringKrullDim ((Spec (.of (DoubleCoord K))).presheaf.stalk x) =
      ringKrullDim ((space K).presheaf.stalk (doubleIn x)) := by
  have h1 : IsClosed ({doubleIn x} : Set (space K)) := by
    rw [← Set.image_singleton]
    exact (doubleIn (k := K)).isClosedEmbedding.isClosedMap _ hx
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
  rw [ringKrullDim_stalk h1, ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight,
    height_doubleCoord]
  norm_cast

/-- The doubled plane is not reduced. -/
theorem not_isReduced_double : ¬ IsReduced (Spec (.of (DoubleCoord K))) := fun h => by
  have h1 := ((affine_isReduced_iff _).1 h).eq_zero (inr 1 : DoubleCoord K) ⟨2, by
    rw [pow_two]; exact inr_mul_inr _ _ _⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h1)

/-- Affine space is geometrically reduced over the field. -/
theorem geometricallyReduced_affineSpace (n : ℕ) :
    GeometricallyReduced
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing]
  intro L _ _ Y fst snd h
  have : _root_.IsReduced (MvPolynomial (Fin n) K ⊗[K] L) :=
    isReduced_of_injective ((Algebra.TensorProduct.comm K _ L).trans
      ((MvPolynomial.algebraTensorAlgEquiv K L).restrictScalars K)).toRingEquiv
      (AlgEquiv.injective _)
  exact isReduced_of_isOpenImmersion (h.isoPullback ≪≫ pullbackSpecIso K _ L).hom

/-- A plane in affine four-space is geometrically reduced over the field. -/
theorem geometricallyReduced_plane (φ : Coord K →ₐ[K] MvPolynomial (Fin 2) K) :
    GeometricallyReduced (planeIn φ ≫ proj K) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert geometricallyReduced_affineSpace (K := K) 2
  exact φ.comp_algebraMap

end Field

end AlgebraicGeometry.SymplecticSpace
