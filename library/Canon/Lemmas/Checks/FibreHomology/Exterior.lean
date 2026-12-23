/-
The Alexander polynomial of a link in an integral homology 3-sphere from the universal abelian
covering of its exterior.
-/
import Canon.Lemmas.Checks.FibreHomology.LinkPolynomial
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkHomology
import Canon.Lemmas.FurtherProofs.UniversalPairing.FinitePresentation

/-!
# The Alexander polynomial and the exterior of a link

Let `L` be a link with `n` numbered, directed components in an oriented integral homology 3-sphere,
`X` its exterior and `p : E → X` the universal abelian covering, with the group `ℤⁿ` of covering
transformations: a path over a positive meridian of the `i`-th component ends at the translate of
its start by the `i`-th basis vector.  The homology of `E` relative to the fibre of a point is a
module over `ℤ[t₁^{±1}, …, tₙ^{±1}]`.  The Alexander polynomials
`FurtherTheorems.TorresFormula.IsAlexanderPolynomial`, orders of the first homology of the covering,
are the greatest common divisors of the minors of size `k - 1` of the presentation matrices of this
module with `k` generators.

## Main results

* `Checks.FibreHomology.isAlexanderPolynomial_iff_isIdealGCD`: this agreement.
* `Checks.FibreHomology.exists_covering_exterior`: the covering exists.
* `Checks.FibreHomology.range_map_exterior_eq_commutator`: it is the universal abelian covering.
* `Checks.FibreHomology.exists_presentation_exterior`: presentation matrices exist.
-/

open scoped Manifold ContDiff
open Set Alexander AddMonoidAlgebra Function FurtherTheorems.TorresFormula

noncomputable section

namespace Checks.FibreHomology

section Order

/-- A finitely presented group has a presentation by finite families. -/
theorem exists_presentation_of_isFinitelyPresented (G : Type*) [Group G]
    [h : Group.IsFinitelyPresented G] : ∃ (k m : ℕ) (r : Fin m → FreeGroup (Fin k))
      (π : FreeGroup (Fin k) →* G), Surjective π ∧
        π.ker = Subgroup.normalClosure (range r) := by
  obtain ⟨k, π, hπ, s, hs, hker⟩ := h.out
  obtain ⟨m, r, -, rfl⟩ := hs.fin_param
  exact ⟨k, m, r, π, hπ, hker.symm⟩

/-- The unit ideal has the units as greatest common divisors. -/
theorem isIdealGCD_top_iff {R : Type*} [CommRing R] {Δ : R} : IsIdealGCD ⊤ Δ ↔ IsUnit Δ := by
  refine ⟨fun h => Ideal.span_singleton_eq_top.1 (top_le_iff.1 h.1), fun h =>
    ⟨(Ideal.span_singleton_eq_top.2 h).ge, fun d hd => ?_⟩⟩
  exact (Ideal.span_singleton_eq_top.1 (top_le_iff.1 hd)).dvd

variable {n : ℕ} {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [AddAction (Fin n → ℤ) E]
  [PathConnectedSpace E] {p : E → X} (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) {e : E}

/-- For the trivial group of covering transformations the homology relative to a fibre is zero when
the fundamental group of the base is perfect. -/
theorem subsingleton_fibreModule [IsEmpty (Fin n)]
    (h : commutator (FundamentalGroup X (p e)) = ⊤)
    [Group.IsFinitelyPresented (FundamentalGroup X (p e))] :
    Subsingleton (FibreModule hp (p e)) := by
  obtain ⟨k, m, r, π, hπ, hker⟩ :=
    exists_presentation_of_isFinitelyPresented (FundamentalGroup X (p e))
  obtain ⟨f₀, hf₀, hker₀⟩ := exists_presentation hp hπ hker
  have hone : ∀ g, deckChar hp e g = 1 := fun g => Subsingleton.elim _ _
  have hmem : ∀ v, f₀ v = 0 := fun v => by
    obtain ⟨w, hw, rfl⟩ := exists_multiRow_eq ((deckChar_surjective hp).comp hπ) v (by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : augVec ((deckChar hp e).comp π) j = 0 := by
        unfold augVec
        rw [MonoidHom.comp_apply, hone, toAdd_one, one_def, sub_self]
      rw [this, mul_zero])
    rw [← LinearMap.mem_ker, hker₀]
    have h1 : π w ∈ (deckChar hp e).ker := MonoidHom.mem_ker.2 (hone _)
    let H : FundamentalGroup X (p e) →* Multiplicative
        ((Fin k → AddMonoidAlgebra ℤ (Fin n → ℤ)) ⧸ multiRel r ((deckChar hp e).comp π)) :=
      (multiKerToQuot r π (deckChar hp e) hπ hker).comp
        ((MonoidHom.id _).codRestrict (deckChar hp e).ker fun g => MonoidHom.mem_ker.2 (hone g))
    have h2 : H (π w) = 1 := Abelianization.commutator_subset_ker H (h ▸ Subgroup.mem_top _)
    have h3 : multiKerToQuot r π (deckChar hp e) hπ hker ⟨π w, h1⟩ = 1 := h2
    rw [multiKerToQuot_apply r π (deckChar hp e) hπ hker w h1] at h3
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Multiplicative.toAdd h3)
  exact ⟨fun a b => by
    obtain ⟨v, rfl⟩ := hf₀ a
    obtain ⟨w, rfl⟩ := hf₀ b
    rw [hmem, hmem]⟩

/-- **Orders and the homology relative to a fibre.**  Let `p : E → X` be a covering with path
connected total space and group `ℤⁿ`.  The orders of the abelianised kernel of its character are the
greatest common divisors of the first elementary ideal of a matrix that presents the homology of `E`
relative to a fibre. -/
theorem isOrderB_multiModule_iff_isIdealGCD
    [Group.IsFinitelyPresented (FundamentalGroup X (p e))]
    (h0 : n = 0 → commutator (FundamentalGroup X (p e)) = ⊤) {ι κ : Type*} [Fintype κ]
    (R : Matrix ι κ (AddMonoidAlgebra ℤ (Fin n → ℤ)))
    (f : (κ → AddMonoidAlgebra ℤ (Fin n → ℤ)) →ₗ[AddMonoidAlgebra ℤ (Fin n → ℤ)]
      FibreModule hp (p e)) (hf : Surjective f)
    (hR : LinearMap.ker f = Submodule.span (AddMonoidAlgebra ℤ (Fin n → ℤ)) (range R))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ))
        (MultiModule (deckChar hp e) (deckChar_surjective hp)) Δ ↔
      IsIdealGCD (R.elementaryIdeal 1) Δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := subsingleton_fibreModule hp (h0 rfl)
    have h1 : R.elementaryIdeal 1 = ⊤ := by
      rw [Matrix.elementaryIdeal_eq_of_surjective R
        (0 : Matrix (Fin 0) (Fin 0) (AddMonoidAlgebra ℤ (Fin 0 → ℤ))) f 0 hf
        (fun y => ⟨0, Subsingleton.elim _ _⟩) hR (Subsingleton.elim _ _) 1]
      refine (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨Fin.elim0, Fin.elim0, ?_⟩)
      exact (Matrix.det_fin_zero).symm
    let H : FundamentalGroup X (p e) →* Abelianization (deckChar hp e).ker :=
      Abelianization.of.comp ((MonoidHom.id _).codRestrict (deckChar hp e).ker fun g =>
        MonoidHom.mem_ker.2 (Subsingleton.elim _ _))
    have h2 : ∀ a : Additive (Abelianization (deckChar hp e).ker), a = 0 := fun a => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
      exact (congrArg Additive.ofMul hg).symm.trans (congrArg Additive.ofMul
        (Abelianization.commutator_subset_ker H (h0 rfl ▸ Subgroup.mem_top g.1)))
    have : Subsingleton (MultiModule (deckChar hp e) (deckChar_surjective hp)) :=
      ⟨fun a b => (h2 a).trans (h2 b).symm⟩
    rw [h1, isIdealGCD_top_iff, Module.isOrder_iff_isUnit_of_subsingleton]
  obtain ⟨k, m, r, π, hπ, hker⟩ :=
    exists_presentation_of_isFinitelyPresented (FundamentalGroup X (p e))
  let φ : PresentedGroup (range r) ≃* FundamentalGroup X (p e) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  have hφ : φ.toMonoidHom.comp (PresentedGroup.mk (range r)) = π := MonoidHom.ext fun _ => rfl
  obtain ⟨f₀, hf₀, hker₀⟩ := exists_presentation hp hπ hker
  rw [Matrix.elementaryIdeal_eq_of_surjective R _ f f₀ hf hf₀ hR hker₀ 1, ← hφ,
    ← MonoidHom.comp_assoc, ← matrix_map_lift]
  rcases (show n = 1 ∨ 2 ≤ n by lia) with rfl | hn'
  · exact isOrder_multiModule_iff_matrix_one _ _ r φ Δ
  · exact isOrder_multiModule_iff_matrix hn' _ _ r φ Δ

end Order

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The exterior of a link is semilocally simply connected. -/
theorem semilocallySimplyConnected_exterior (T : Knot.Tube L) :
    SemilocallySimplyConnected T.exterior :=
  (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) L.complement).of_retraction
    T.exteriorInclusion T.exteriorRetraction T.exteriorRetraction_exteriorInclusion

omit [IsManifold (𝓡 3) ∞ M] in
/-- The fundamental group of the exterior of a link in a compact 3-manifold is finitely
presented. -/
theorem isFinitelyPresented_exterior [CompactSpace M] [PathConnectedSpace L.complement]
    (T : Knot.Tube L) (x : T.exterior) :
    Group.IsFinitelyPresented (FundamentalGroup T.exterior x) := by
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.locallyPathConnectedSpace_exterior
  have := T.pathConnectedSpace_exterior
  exact FurtherProofs.isFinitelyPresented_fundamentalGroup (semilocallySimplyConnected_exterior T) x

omit [IsManifold (𝓡 3) ∞ M] in
/-- The complement of a link in an integral homology sphere is path connected. -/
theorem pathConnectedSpace_complement (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (T : Knot.Tube L) : PathConnectedSpace L.complement := by
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  exact isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Presentation matrices exist.**  The homology of a covering of the exterior of a link in an
integral homology sphere, relative to a fibre, is presented by a finite matrix. -/
theorem exists_presentation_exterior (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {T : Knot.Tube L} {E : Type} [TopologicalSpace E] [AddAction (Fin n → ℤ) E]
    [PathConnectedSpace E] {p : E → T.exterior} (hp : IsAddQuotientCoveringMap p (Fin n → ℤ))
    (e : E) : ∃ (m k : ℕ) (R : Matrix (Fin m) (Fin k) (AddMonoidAlgebra ℤ (Fin n → ℤ)))
      (f : (Fin k → AddMonoidAlgebra ℤ (Fin n → ℤ)) →ₗ[AddMonoidAlgebra ℤ (Fin n → ℤ)]
        FibreModule hp (p e)), Surjective f ∧
          LinearMap.ker f = Submodule.span (AddMonoidAlgebra ℤ (Fin n → ℤ)) (range R) := by
  have := hM.2.2.1
  have := pathConnectedSpace_complement hM T
  have := isFinitelyPresented_exterior T (p e)
  obtain ⟨k, m, r, π, hπ, hker⟩ := exists_presentation_of_isFinitelyPresented
    (FundamentalGroup T.exterior (p e))
  exact ⟨m, k, _, exists_presentation hp hπ hker⟩

section Main

variable {T : Knot.Tube L} {E : Type} [TopologicalSpace E] [AddAction (Fin n → ℤ) E]
  [PathConnectedSpace E] {p : E → T.exterior} (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) {e : E}
  (hmer : ∀ i a (Γ : Path e (a +ᵥ e)), IsMeridian o L i
    (FundamentalGroup.map T.exteriorInclusion (p e) (loopOver hp Γ)) → a = Pi.single i 1)

variable (e) in
/-- The character of the group of the link that sends a loop of the exterior to the covering
transformation that moves the start of a path over it to the end. -/
def linkChar : FundamentalGroup L.complement (T.exteriorHomotopyEquiv (p e)) →*
    Multiplicative (Fin n → ℤ) :=
  ((MulEquiv.inv (Multiplicative (Fin n → ℤ))).toMonoidHom.comp (deckChar hp e)).comp
    (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv (p e)).symm.toMonoidHom

omit [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace E] in
/-- The character `linkChar` on a loop of the exterior. -/
theorem linkChar_apply (g : FundamentalGroup T.exterior (p e)) :
    linkChar hp e (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv (p e) g) =
      (deckChar hp e g)⁻¹ :=
  congrArg (fun h => (deckChar hp e h)⁻¹) (MulEquiv.symm_apply_apply _ g)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The character `linkChar` is onto. -/
theorem linkChar_surjective : Surjective (linkChar hp e) :=
  ((MulEquiv.inv (Multiplicative (Fin n → ℤ))).surjective.comp (deckChar_surjective hp)).comp
    (MulEquiv.surjective _)

omit [PathConnectedSpace E] in
include hmer in
/-- The character `linkChar` sends the positive meridians to the basis vectors. -/
theorem linkChar_of_isMeridian {i : Fin n}
    {g : FundamentalGroup L.complement (T.exteriorHomotopyEquiv (p e))} (hg : IsMeridian o L i g) :
    linkChar hp e g = Multiplicative.ofAdd (Pi.single i 1) := by
  obtain ⟨g, rfl⟩ :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv (p e)).surjective g
  obtain ⟨a, Γ, rfl⟩ := exists_loopOver_eq hp g
  rw [linkChar_apply, deckChar_loopOver, hmer i a Γ hg, ofAdd_neg, inv_inv]

omit [PathConnectedSpace E] in
include hmer in
/-- The kernel of the character `linkChar` is the commutator subgroup. -/
theorem ker_linkChar (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (linkChar hp e).ker =
      commutator (FundamentalGroup L.complement (T.exteriorHomotopyEquiv (p e))) := by
  have := hM.2.2.1
  have := pathConnectedSpace_complement hM T
  obtain ⟨ψ, -, hker, hψ⟩ := exists_monoidHom_meridian hM o L (T.exteriorHomotopyEquiv (p e))
  obtain ⟨T', hT'⟩ := exists_tube_preservesOrientation L o
  rw [← hker, eq_of_apply_eq_single hker (m := fun i =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (T'.basePoint i) _) (T'.meridianClass i))
      (fun i => hψ i _ ⟨T', hT', _, rfl⟩)
      fun i => linkChar_of_isMeridian hp hmer ⟨T', hT', _, rfl⟩]

omit [PathConnectedSpace E] in
include hmer in
/-- The kernel of the character of the covering is the commutator subgroup. -/
theorem ker_deckChar (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (deckChar hp e).ker = commutator (FundamentalGroup T.exterior (p e)) := by
  refine le_antisymm (fun g hg => ?_) (Abelianization.commutator_subset_ker _)
  let φ := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv (p e)
  have h1 : φ g ∈ (linkChar hp e).ker := by
    rw [MonoidHom.mem_ker, linkChar_apply, MonoidHom.mem_ker.1 hg, inv_one]
  rw [ker_linkChar hp hmer hM] at h1
  have h2 : Abelianization.of (φ.symm (φ g)) = 1 := Abelianization.commutator_subset_ker
    (Abelianization.of.comp φ.symm.toMonoidHom) h1
  rw [MulEquiv.symm_apply_apply] at h2
  exact (QuotientGroup.eq_one_iff g).1 h2

omit [PathConnectedSpace E] in
include hmer in
/-- A covering of the exterior of a link in an integral homology sphere with group `ℤⁿ`, the
meridians acting as the basis vectors, is the universal abelian covering: its fundamental group is
the commutator subgroup. -/
theorem range_map_exterior_eq_commutator (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range =
      commutator (FundamentalGroup T.exterior (p e)) := by
  rw [← ker_deckChar hp hmer hM]
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, rfl⟩
    exact map_mem_ker_deckChar hp g
  · obtain ⟨a, Γ, rfl⟩ := exists_loopOver_eq hp g
    rw [MonoidHom.mem_ker, deckChar_loopOver, ofAdd_eq_one, neg_eq_zero] at hg
    subst hg
    exact ⟨FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Γ.cast rfl (zero_vadd (Fin n → ℤ) e).symm)), rfl⟩

include hmer in
/-- **The Alexander polynomial of a link is read from the universal abelian covering of its
exterior.**  Let `L` be a link with `n` components in an oriented integral homology 3-sphere, `X`
its exterior and `p : E → X` the universal abelian covering, on which `ℤⁿ` acts so that a path over
a positive meridian of the `i`-th component ends at the translate of its start by the `i`-th basis
vector.  Let the matrix `R` present the homology of `E` relative to the fibre of a point: `f` is
onto and the rows of `R` span its kernel.  The Alexander polynomials of the link are the greatest
common divisors of the minors of `R` whose size is one less than the number of columns. -/
theorem isAlexanderPolynomial_iff_isIdealGCD (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {ι κ : Type*} [Fintype κ] (R : Matrix ι κ (AddMonoidAlgebra ℤ (Fin n → ℤ)))
    (f : (κ → AddMonoidAlgebra ℤ (Fin n → ℤ)) →ₗ[AddMonoidAlgebra ℤ (Fin n → ℤ)]
      FibreModule hp (p e)) (hf : Surjective f)
    (hR : LinearMap.ker f = Submodule.span (AddMonoidAlgebra ℤ (Fin n → ℤ)) (range R))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsAlexanderPolynomial o L Δ ↔ IsIdealGCD (R.elementaryIdeal 1) Δ := by
  have := hM.2.2.1
  have := pathConnectedSpace_complement hM T
  have := isFinitelyPresented_exterior T (p e)
  rw [isAlexanderPolynomial_iff_isOrder hM _ (linkChar_surjective hp) (ker_linkChar hp hmer hM)
    fun i g => linkChar_of_isMeridian hp hmer, ← isOrderB_multiModule_iff_isIdealGCD hp ?_ R f hf hR]
  · exact isOrder_multiModule_congr (deckChar hp e) (deckChar_surjective hp) (linkChar hp e)
      (linkChar_surjective hp) _ (AddEquiv.neg _)
      (fun g => congrArg Multiplicative.toAdd (linkChar_apply hp g)) Δ
  · rintro rfl
    rw [← ker_deckChar hp hmer hM]
    exact eq_top_iff.2 fun g _ => MonoidHom.mem_ker.2 (Subsingleton.elim _ _)

end Main

/-- **The universal abelian covering of the exterior exists.**  The exterior of a link in an
oriented integral homology 3-sphere is the base of a covering with path connected total space and
group `ℤⁿ`, in which every path from a given point over a positive meridian of the `i`-th component
ends at the translate of this point by the `i`-th basis vector. -/
theorem exists_covering_exterior (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (x : T.exterior) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction (Fin n → ℤ) E) (p : E → T.exterior)
      (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) (e : E), PathConnectedSpace E ∧ p e = x ∧
        ∀ i a (Γ : Path e (a +ᵥ e)), IsMeridian o L i
          (FundamentalGroup.map T.exteriorInclusion (p e) (loopOver hp Γ)) →
            a = Pi.single i 1 := by
  have := pathConnectedSpace_complement hM T
  obtain ⟨ψ, hψ, -, hmer⟩ := exists_monoidHom_meridian hM o L (T.exteriorHomotopyEquiv x)
  have := T.locallyPathConnectedSpace_exterior
  have := T.pathConnectedSpace_exterior
  let φ := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
  obtain ⟨E, _, _, p, hp, ⟨e, rfl⟩, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative (Fin n → ℤ))
      ((MulOpposite.opMulEquiv (M := Multiplicative (Fin n → ℤ))).toMonoidHom.comp
        (ψ.comp φ.toMonoidHom)) (semilocallySimplyConnected_exterior T)
  let act : AddAction (Fin n → ℤ) E :=
    inferInstanceAs (AddAction (Additive (Multiplicative (Fin n → ℤ))) E)
  have hpa : IsAddQuotientCoveringMap p (Fin n → ℤ) := hp.toAdditive _
  refine ⟨E, inferInstance, act, p, hpa, e, ?_, rfl, fun i a Γ hΓ => ?_⟩
  · refine hp.pathConnectedSpace_of_surjective ⟨e, rfl⟩ ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative (Fin n → ℤ))).surjective.comp
      (hψ.comp φ.surjective)
  · have h1 : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (loopOver hpa Γ) =
        MulOpposite.op (Multiplicative.ofAdd (Pi.single i 1)) := by
      rw [he]
      exact congrArg MulOpposite.op (hmer i _ hΓ)
    have h2 := hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩)
      (ey := ⟨a +ᵥ e, hpa.map_vadd a⟩) (γ := loopOver hpa Γ) (Γ := Path.Homotopic.Quotient.mk Γ) rfl
    have h3 : a +ᵥ e = (Pi.single i 1 : Fin n → ℤ) +ᵥ e := (congrArg Subtype.val h2).symm.trans
      (hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm
    have := hpa.isCancelVAdd
    exact IsCancelVAdd.right_cancel a (Pi.single i 1) e h3

end Checks.FibreHomology
