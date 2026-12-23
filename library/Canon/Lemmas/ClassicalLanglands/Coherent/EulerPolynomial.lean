/-
The Euler characteristics of the twists of a coherent module are the values of a polynomial.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.EulerCharacteristic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.LineTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorAssociator
import Canon.Lemmas.RingTheory.Nilpotent.PolynomialSequence

/-!
# The Euler characteristics of the twists of a coherent module

Let `X` be proper over a Noetherian domain, `M` a coherent module and `L` a line bundle whose
sections have no common zero.  Then `χ(X, M ⊗ Lⁿ)` is a polynomial in `n`, for all `n ≥ 0`
(Snapper).  The product with a section of `L` compares the values at `n` and `n + 1`: the difference
is the value at `n` for its cokernel and its kernel, whose supports are smaller.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPolynomialSequence_eulerCharacteristic`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

variable (L) in
/-- `M ↦ M ⊗ L ⊗ ⋯ ⊗ L`, with `n` factors `L`, on quasi-coherent modules. -/
def lineTwists [L.IsQuasicoherent] :
    ℕ → (qcProp X).FullSubcategory ⥤ (qcProp X).FullSubcategory
  | 0 => 𝟭 _
  | n + 1 => lineTwist L ⋙ lineTwists n

/-- The twists of a coherent module are coherent. -/
theorem coherent_lineTwists [L.IsQuasicoherent] (hL : L.IsInvertible) (n : ℕ) :
    ∀ {M : (qcProp X).FullSubcategory}, coherent M.obj → coherent ((lineTwists L n).obj M).obj := by
  induction n with
  | zero => exact id
  | succ n ih => exact fun hM => ih (coherent_tensorObj hM hL)

/-- Twists are exact. -/
theorem preservesFinite_lineTwists [L.IsQuasicoherent] (hL : L.IsInvertible) (n : ℕ) :
    PreservesFiniteLimits (lineTwists L n) ∧ PreservesFiniteColimits (lineTwists L n) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (PreservesFiniteLimits (𝟭 _)),
      inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
  | succ n ih =>
    have := ih.1
    have := ih.2
    have := preservesHomology_lineTwist hL
    have := Functor.preservesFiniteLimits_of_preservesHomology (lineTwist L)
    have := Functor.preservesFiniteColimits_of_preservesHomology (lineTwist L)
    exact ⟨comp_preservesFiniteLimits (lineTwist L) (lineTwists L n),
      comp_preservesFiniteColimits (lineTwist L) (lineTwists L n)⟩

/-- A quasi-coherent module without sections on an affine open vanishes at its points. -/
theorem isZeroAt_of_forall_eq_zero {M : X.Modules} [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (h : ∀ m : Γ(M, U), m = 0) : IsZeroAt M x :=
  (isZeroAt_iff_notMem_support hU hx).2 (Module.notMem_support_iff'.2 fun m =>
    ⟨1, (hU.primeIdealOf ⟨x, hx⟩).isPrime.one_notMem, by rw [h m, smul_zero]⟩)

/-- The twists are the products with the powers of `L`. -/
theorem nonempty_lineTwists_iso [L.IsQuasicoherent] (hL : L.IsInvertible) (n : ℕ) :
    ∀ M : (qcProp X).FullSubcategory,
      Nonempty (((lineTwists L n).obj M).obj ≅ tensorObj M.obj (tensorPower L n)) := by
  induction n with
  | zero => exact fun M => ⟨(tensorSwap _ _ ≪≫ tensorUnitIso M.obj).symm⟩
  | succ n ih =>
    intro M
    have := (StatementNotions.isInvertible_tensorPower hL n).isQuasicoherent
    obtain ⟨e⟩ := ih ((lineTwist L).obj M)
    exact ⟨e ≪≫ tensorAssoc M.obj L (tensorPower L n) ≪≫
      tensorMapIso (Iso.refl M.obj) (tensorSwap L (tensorPower L n))⟩

variable {A : CommRingCat.{u}} [IsDomain A] [IsNoetherianRing A] (f : X ⟶ Spec A) [IsProper f]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The Euler characteristic of a zero module. -/
theorem eulerCharacteristic_of_isZero {M : X.Modules} (hM : coherent M) (h : IsZero M) :
    eulerCharacteristic f M = 0 := by
  have := eulerCharacteristic_of_shortExact f (S := .mk (0 : M ⟶ M) (0 : M ⟶ M) zero_comp)
    { exact := ShortComplex.exact_of_isZero_X₂ _ h
      mono_f := h.mono _
      epi_g := h.epi _ } hM hM hM
  dsimp only at this
  omega

/-- The values of the Euler characteristic at the twists of the terms of a map, of its kernel and of
its cokernel. -/
theorem eulerCharacteristic_lineTwists_add_cokernel [L.IsQuasicoherent] (hL : L.IsInvertible)
    (n : ℕ) {M N : (qcProp X).FullSubcategory} (σ : M ⟶ N) (hM : coherent M.obj)
    (hN : coherent N.obj) :
    eulerCharacteristic f ((lineTwists L n).obj M).obj +
        eulerCharacteristic f ((lineTwists L n).obj (cokernel σ)).obj =
      eulerCharacteristic f ((lineTwists L n).obj N).obj +
        eulerCharacteristic f ((lineTwists L n).obj (kernel σ)).obj := by
  obtain ⟨_, _⟩ := preservesFinite_lineTwists hL n
  let F := lineTwists L n ⋙ (qcProp X).ι
  have : PreservesFiniteLimits F := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits F := comp_preservesFiniteColimits _ _
  have h := eulerCharacteristic_add_cokernel f (F.map σ) (coherent_lineTwists hL n hM)
    (coherent_lineTwists hL n hN)
  rwa [← eulerCharacteristic_congr f (PreservesKernel.iso F σ),
    ← eulerCharacteristic_congr f (PreservesCokernel.iso F σ)] at h

/-- **The Euler characteristics of the twists of a coherent module are the values of a polynomial**,
for a line bundle whose sections have no common zero. -/
theorem isPolynomialSequence_eulerCharacteristic_twists [L.IsQuasicoherent] (hL : L.IsInvertible)
    (hs : ∀ x : X, ∃ s : Γ(L, ⊤), x ∈ nonvanishingLocus L s) {M : (qcProp X).FullSubcategory}
    (hM : coherent M.obj) :
    IsPolynomialSequence fun n =>
      (eulerCharacteristic f ((lineTwists L n).obj M).obj : ℚ) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  suffices h : ∀ (W : Closeds X) (M : (qcProp X).FullSubcategory), coherent M.obj →
      SupportedIn M.obj (W : Set X) → IsPolynomialSequence fun n =>
        (eulerCharacteristic f ((lineTwists L n).obj M).obj : ℚ) from
    h ⊤ M hM fun x hx => (hx (Set.mem_univ x)).elim
  intro W
  induction W using WellFoundedLT.induction with
  | ind W ih =>
  intro M hM hMW
  obtain hW | ⟨η, hη⟩ := (W : Set X).eq_empty_or_nonempty
  · refine ⟨0, fun n => ?_⟩
    have h0 : IsZero M := (IsZero.iff_id_eq_zero _).2 <| InducedCategory.hom_ext <|
      (isZero_of_supportedIn_empty (hW ▸ hMW)).eq_of_src _ _
    obtain ⟨_, _⟩ := preservesFinite_lineTwists hL n
    have := eulerCharacteristic_of_isZero f (coherent_lineTwists hL n hM)
      ((lineTwists L n ⋙ (qcProp X).ι).map_isZero h0)
    simp [this]
  obtain ⟨s, hs⟩ := hs η
  let σ : M ⟶ (lineTwist L).obj M := ObjectProperty.homMk (sectionProduct M.obj s)
  let W' : Closeds X := W ⊓ (nonvanishingLocus L s).compl
  have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => (show η ∈ (W' : Set X) from h ▸ hη).2 hs
  have : Mono (kernel.ι σ).hom := (qcProp X).ι.map_mono (kernel.ι σ)
  have : Epi (cokernel.π σ).hom := (qcProp X).ι.map_epi (cokernel.π σ)
  have hout {x : X} (hx : x ∉ (W' : Set X)) (hW : x ∈ (W : Set X)) : x ∈ nonvanishingLocus L s :=
    not_not.1 fun h => hx ⟨hW, h⟩
  have hK := ih W' hlt (kernel σ) ((coherent (X := X)).prop_of_iso
    (PreservesKernel.iso (qcProp X).ι σ).symm (coherent_kernel σ.hom hM)) fun x hx => by
      by_cases hxW : x ∈ (W : Set X)
      · obtain ⟨U, hU, hxU, hb⟩ := exists_bijective_sectionProduct (M := M.obj) hL (hout hx hxW)
        refine isZeroAt_of_forall_eq_zero hU hxU fun m => ?_
        refine app_injective_of_mono (kernel.ι σ).hom U (hb.1 ?_)
        refine (congr(($(kernel.condition σ)).hom.app U m)).trans ?_
        rw [map_zero, map_zero]
        rfl
      · exact (hMW x hxW).of_mono (kernel.ι σ).hom
  have hT := coherent_tensorObj hM hL
  have hC := ih W' hlt (cokernel σ) ((coherent (X := X)).prop_of_iso
    (PreservesCokernel.iso (qcProp X).ι σ).symm (coherent_cokernel σ.hom hT)) fun x hx => by
      by_cases hxW : x ∈ (W : Set X)
      · obtain ⟨U, hU, hxU, hb⟩ := exists_bijective_sectionProduct (M := M.obj) hL (hout hx hxW)
        refine isZeroAt_of_forall_eq_zero hU hxU fun m => ?_
        obtain ⟨t, rfl⟩ := app_surjective_of_epi hU (cokernel.π σ).hom m
        obtain ⟨r, rfl⟩ := hb.2 t
        exact congr(($(cokernel.condition σ)).hom.app U r)
      · exact IsZeroAt.of_epi (cokernel.π σ).hom ((hMW x hxW).tensorObj hL)
  obtain ⟨p, hp⟩ := hC.add (hK.const_mul (-1))
  refine .of_succ_sub ⟨p, fun n => (hp n).trans ?_⟩
  have h : (_ : ℚ) = _ :=
    congrArg Int.cast (eulerCharacteristic_lineTwists_add_cokernel f hL n σ hM hT)
  push_cast at h
  change _ = ((eulerCharacteristic f ((lineTwists L n).obj ((lineTwist L).obj M)).obj : ℤ) : ℚ) - _
  linarith

/-- **The Euler characteristics of the `M ⊗ Lⁿ` are the values of a polynomial** for a coherent
module `M` on a proper scheme and a line bundle `L` whose sections have no common zero. -/
theorem isPolynomialSequence_eulerCharacteristic (hL : L.IsInvertible)
    (hs : ∀ x : X, ∃ s : Γ(L, ⊤), x ∈ nonvanishingLocus L s) {M : X.Modules} (hM : coherent M) :
    IsPolynomialSequence fun n =>
      (eulerCharacteristic f (tensorObj M (tensorPower L n)) : ℚ) := by
  have := hL.isQuasicoherent
  obtain ⟨p, hp⟩ := isPolynomialSequence_eulerCharacteristic_twists f hL hs (M := ⟨M, hM.1⟩) hM
  refine ⟨p, fun n => (hp n).trans ?_⟩
  obtain ⟨e⟩ := nonempty_lineTwists_iso hL n ⟨M, hM.1⟩
  exact congrArg Int.cast (eulerCharacteristic_congr f e)

end AlgebraicGeometry.Scheme.Modules
