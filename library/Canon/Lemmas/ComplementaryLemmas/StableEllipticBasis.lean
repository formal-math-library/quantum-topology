import Canon.RepresentationTheory.Endoscopy.Stabilization.Spectral
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Stable discrete series

For a compact torus over a non-archimedean local field, the characters are functions `S_ell(φ, ·)`
of `TraceFormula.StableEllipticBasis` (`compactTorus`).
-/

open MeasureTheory ComplexConjugate TraceFormula

noncomputable section

namespace ComplementaryLemmas.StableEllipticBasis

variable (T : Type*) [CommGroup T] [TopologicalSpace T]

/-- The smooth characters of `T`, those with an open kernel. -/
abbrev SmoothCharacter := {χ : T →* ℂˣ // IsOpen (χ.ker : Set T)}

variable {T}

theorem isLocallyConstant_smoothCharacter [IsTopologicalGroup T] (χ : SmoothCharacter T) :
    IsLocallyConstant fun t => (χ.1 t : ℂ) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun t => ⟨(t⁻¹ * ·) ⁻¹' χ.1.ker,
    χ.2.preimage (continuous_const_mul _), by simp [one_mem], fun s hs => ?_⟩
  have h : χ.1 (t⁻¹ * s) = 1 := hs
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  rw [h]

variable [IsTopologicalGroup T] [CompactSpace T]

/-- A smooth character of a compact group is unitary. -/
theorem norm_smoothCharacter (χ : SmoothCharacter T) (t : T) : ‖(χ.1 t : ℂ)‖ = 1 := by
  have : Finite (T ⧸ χ.1.ker) := Subgroup.quotient_finite_of_isOpen _ χ.2
  have h : IsOfFinOrder (χ.1 t) := (QuotientGroup.kerLift χ.1).isOfFinOrder
    (isOfFinOrder_of_finite (QuotientGroup.mk (s := χ.1.ker) t))
  obtain ⟨n, hn, h⟩ := h.exists_pow_eq_one
  exact Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) hn.ne'

/-- A locally constant function on a compact totally disconnected commutative group is a combination
of smooth characters. -/
theorem mem_span_smoothCharacter [TotallyDisconnectedSpace T] {f : T → ℂ}
    (hf : IsLocallyConstant f) :
    f ∈ Submodule.span ℂ (Set.range fun (χ : SmoothCharacter T) t => (χ.1 t : ℂ)) := by
  have hg : IsLocallyConstant fun z : T × T => f (z.1 * z.2) - f z.1 :=
    (hf.comp_continuous continuous_mul).sub (hf.comp_continuous continuous_fst)
  have hW : IsOpen {s | ∀ t, f (t * s) = f t} := by
    have h := isClosedMap_snd_of_compactSpace _ (hg {0}).isClosed_compl
    convert h.isOpen_compl
    ext s
    simp [sub_eq_zero]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW
    (fun t => by rw [mul_one])
  have : Finite (T ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have := Fintype.ofFinite (T ⧸ N.toSubgroup)
  have := Fintype.ofFinite ((T ⧸ N.toSubgroup) →* ℂˣ)
  let v : ((T ⧸ N.toSubgroup) →* ℂˣ) → (T ⧸ N.toSubgroup) → ℂ := fun χ q => χ q
  have hv : LinearIndependent ℂ v :=
    (linearIndependent_monoidHom (T ⧸ N.toSubgroup) ℂ).comp (fun χ => (Units.coeHom ℂ).comp χ)
      fun χ χ' h => MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun h q)
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank' (by
      rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity])
  have hf' : f = LinearMap.funLeft ℂ ℂ (QuotientGroup.mk (s := N.toSubgroup)) fun q => f q.out := by
    funext t
    have h : (t : T)⁻¹ * (QuotientGroup.mk (s := N.toSubgroup) t).out ∈ N.toSubgroup :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    have := hN h t
    rw [mul_inv_cancel_left] at this
    exact this.symm
  rw [hf']
  have hmem : (fun q : T ⧸ N.toSubgroup => f q.out) ∈ Submodule.span ℂ (Set.range v) :=
    hspan ▸ Submodule.mem_top
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ hmem)
  rintro _ ⟨_, ⟨χ, rfl⟩, rfl⟩
  refine ⟨⟨χ.comp (QuotientGroup.mk' _), Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun n hn => ?_)
    N.isOpen'⟩, rfl⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff n).2 hn, map_one]

variable (T) in
/-- `SI_cusp(T)` for a compact torus `T`: the functions on it are their own orbital integrals, every
element is elliptic, and stable conjugacy is equality. -/
abbrev cuspidalSpace : Submodule ℂ (T → ℂ) :=
  cuspidalStableSpace (LocallyConstant.evalₗ (X := T) (Y := ℂ) ℂ) (LocallyConstant.evalₗ ℂ) Set.univ

omit [CommGroup T] [IsTopologicalGroup T] [CompactSpace T] in
theorem mem_cuspidalSpace {f : T → ℂ} : f ∈ cuspidalSpace T ↔ IsLocallyConstant f := by
  constructor
  · rintro ⟨h, -, rfl⟩
    exact h.isLocallyConstant
  · refine fun hf => ⟨⟨f, hf⟩, ⟨⟨⟨f, hf⟩, rfl⟩, ?_⟩, rfl⟩
    exact LinearMap.mem_ker.2 (funext fun t => absurd (Set.mem_univ t.1) t.2)

theorem cuspidalSpace_eq_span [TotallyDisconnectedSpace T] :
    Submodule.span ℂ (Set.range fun (χ : SmoothCharacter T) t => (χ.1 t : ℂ)) = cuspidalSpace T :=
  le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨χ, rfl⟩
    exact mem_cuspidalSpace.2 (isLocallyConstant_smoothCharacter χ)))
    fun _ hf => mem_span_smoothCharacter (mem_cuspidalSpace.1 hf)

variable (T) in
omit [IsTopologicalGroup T] [CompactSpace T] in
theorem linearIndependent_smoothCharacter :
    LinearIndependent ℂ fun (χ : SmoothCharacter T) t => (χ.1 t : ℂ) :=
  (linearIndependent_monoidHom T ℂ).comp (fun χ : SmoothCharacter T => (Units.coeHom ℂ).comp χ.1)
    fun _ _ h => Subtype.ext (MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun h q))

/-- Distinct smooth characters are orthogonal. -/
theorem integral_smoothCharacter [MeasurableSpace T] [BorelSpace T] (μ : Measure T)
    [μ.IsMulLeftInvariant] {χ χ' : SmoothCharacter T} (h : χ ≠ χ') :
    ∫ t, (χ.1 t : ℂ) * conj (χ'.1 t : ℂ) ∂μ = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, χ.1 s ≠ χ'.1 s := by
    by_contra hcon
    push Not at hcon
    exact h (Subtype.ext (MonoidHom.ext hcon))
  have h1 := integral_mul_left_eq_self (μ := μ) (fun t => (χ.1 t : ℂ) * conj (χ'.1 t : ℂ)) s
  have h2 : ∀ t, (χ.1 (s * t) : ℂ) * conj (χ'.1 (s * t) : ℂ) =
      ((χ.1 s : ℂ) * conj (χ'.1 s : ℂ)) * ((χ.1 t : ℂ) * conj (χ'.1 t : ℂ)) := fun t => by
    simp only [map_mul, Units.val_mul]
    ring
  simp only [h2, integral_const_mul] at h1
  by_contra hI
  have h3 : (χ.1 s : ℂ) * conj (χ'.1 s : ℂ) = 1 :=
    mul_right_cancel₀ hI (h1.trans (one_mul _).symm)
  refine hs (Units.ext ?_)
  calc (χ.1 s : ℂ) = χ.1 s * (conj (χ'.1 s : ℂ) * χ'.1 s) := by
        rw [Complex.conj_mul', norm_smoothCharacter, Complex.ofReal_one, one_pow, mul_one]
    _ = χ'.1 s := by rw [← mul_assoc, h3, one_mul]

/-- For a compact totally disconnected commutative group `T`, such as the points of an anisotropic
torus over a non-archimedean local field, the smooth characters are the functions `S_ell(φ, ·)`. -/
def compactTorus [TotallyDisconnectedSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] :
    StableEllipticBasis (cuspidalSpace T) 1 μ (SmoothCharacter T) where
  S χ t := χ.1 t
  basis := (Module.Basis.span (linearIndependent_smoothCharacter T)).map
    (LinearEquiv.ofEq _ _ cuspidalSpace_eq_span)
  basis_apply χ := by
    funext t
    simp [Module.Basis.span_apply]
  memLp χ := by
    simpa using MemLp.of_bound (μ := μ) (p := 2)
      (isLocallyConstant_smoothCharacter χ).continuous.aestronglyMeasurable 1
      (.of_forall fun t => (norm_smoothCharacter χ t).le)
  orthogonal χ χ' h := by
    simpa using integral_smoothCharacter μ h

end ComplementaryLemmas.StableEllipticBasis
