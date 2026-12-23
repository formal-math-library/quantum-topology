import Canon.AlgebraicGeometry.Shimura.Datum.Adelic
import Canon.AlgebraicGeometry.Shimura.ConnectedDatum.Sanity
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity

noncomputable section

open CategoryTheory IsDedekindDomain TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

namespace ShimuraDatum.AdelicSanity

open ShimuraDatum ShimuraDatum.ConnectedDatumSanity ShimuraDatum.ConnectedDatumSanity.GL2Model
  AlgebraicGroup

/-- `h₁ = rhoNat : 𝕊 → GL₂,ℝ`. -/
def h₁ : DeligneHom GL2 := ⟨rhoNat⟩

/-- `2 ∈ 𝔾_m(ℝ) = (ℝ ⊗_ℝ ℝ)ˣ`. -/
def twoUnit : (ℝ ⊗[ℝ] ℝ)ˣ :=
  Units.map (Algebra.TensorProduct.rid ℝ ℝ ℝ).symm.toMonoidHom (Units.mk0 2 two_ne_zero)

/-- Test (sign): for `h(a + bi) = [[a, -b], [b, a]]`, `w_h(2) = h(2)⁻¹ = diag(1/2, 1/2)`, so
`w_h(2) · diag(2, 2) = 1` (`w(r) = r⁻¹`, not `r`).
Catalogue: nt-def-weight-homomorphism-of-a-shimura-datum. -/
theorem weight_h₁_two_mul :
    Units.val (α := Matrix (Fin 2) (Fin 2) ℝ) ((h₁.weight.app (.of ℝ ℝ)).hom twoUnit) *
      !![2, 0; 0, 2] = 1 := by
  let u : (ℂ ⊗[ℝ] ℝ)ˣ := Units.map (Algebra.TensorProduct.map (Algebra.ofId ℝ ℂ)
    (AlgHom.id ℝ ℝ) : ℝ ⊗[ℝ] ℝ →* ℂ ⊗[ℝ] ℝ) twoUnit
  have key : (h₁.weight.app (.of ℝ ℝ)).hom twoUnit = ((h₁.hom.app (.of ℝ ℝ)).hom u)⁻¹ :=
    map_inv (h₁.hom.app (.of ℝ ℝ)).hom u
  have hu0 : (u : ℂ ⊗[ℝ] ℝ) = (2 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) := by
    simp [u, twoUnit]
  have hu : Units.val (α := Matrix (Fin 2) (Fin 2) ℝ) ((h₁.hom.app (.of ℝ ℝ)).hom u) =
      !![2, 0; 0, 2] := by
    change complexRep ℝ (u : ℂ ⊗[ℝ] ℝ) = _
    rw [hu0, complexRep_tmul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [key, ← hu]
  exact Units.inv_mul _

/-- The trivial representation of `1_ℝ` on `ℝ`. -/
def trivRep :
    AlgebraicGeometry.AffineGroupScheme.Representation (restrictScalarsReal ⋙ trivQ) ℝ where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one _).symm)

/-- Degenerate case: under the trivial weight, `V = V_0`.
Catalogue: nt-def-weight-homomorphism-of-a-shimura-datum. -/
theorem weightSpace_trivial_zero : weightSpace (trivialHom trivQ).weight trivRep 0 = ⊤ :=
  eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun r => LinearMap.mem_ker.2 (by
    show (Units.val (1 : (Module.End ℝ (ℝ ⊗[ℝ] ℝ))ˣ) - (r : ℝ) ^ (0 : ℤ) • 1)
      ((1 : ℝ) ⊗ₜ[ℝ] v) = 0
    simp)

/-- Degenerate case: under the trivial weight, `V_1 = 0` (`V_n` is where `w(r)` acts by `rⁿ`).
Catalogue: nt-def-weight-homomorphism-of-a-shimura-datum. -/
theorem weightSpace_trivial_one : weightSpace (trivialHom trivQ).weight trivRep 1 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  have h : (Units.val (1 : (Module.End ℝ (ℝ ⊗[ℝ] ℝ))ˣ) - ((-1 : ℝˣ) : ℝ) ^ (1 : ℤ) • 1)
      ((1 : ℝ) ⊗ₜ[ℝ] v) = 0 :=
    LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hv (-1))
  have h2 : (2 : ℝ) • ((1 : ℝ) ⊗ₜ[ℝ] v) = 0 := by
    simpa [two_smul] using h
  have h3 := congrArg (TensorProduct.lid ℝ ℝ) ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  simpa using h3

/-- A quotient of `G` by the image of `𝟙 G` is trivial: the kernel of `q` is the whole image.
Catalogue: nt-def-shimura-datum-axiom-sv2. -/
theorem subsingleton_of_isQuotientByImage_id {G G' : CommAlgCat.{0} ℝ ⥤ GrpCat.{0}} (q : G ⟶ G')
    (hq : IsQuotientByImage (𝟙 G) q) (R : CommAlgCat.{0} ℝ) : Subsingleton (G'.obj R) := by
  obtain ⟨A, ⟨e⟩⟩ := hq.corepresentable.has_corepresentation
  have key : ∀ y : G'.obj R, y = 1 := by
    intro y
    obtain ⟨S, f, hf, -, g, hg⟩ := hq.locally_surjective R y
    have h1 : (q.app S).hom g = 1 := (hq.ker_iff S g).2 ⟨S, 𝟙 S,
      RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id _,
      g, by simp⟩
    have hinj : Function.Injective (G'.map f).hom := by
      intro a b hab
      apply e.homEquiv.symm.injective
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      apply hf.injective
      have ha := e.homEquiv_symm_comp a f
      have hb := e.homEquiv_symm_comp b f
      have : e.homEquiv.symm ((G' ⋙ forget GrpCat).map f a) =
          e.homEquiv.symm ((G' ⋙ forget GrpCat).map f b) := by
        simp only [Functor.comp_map]
        exact congrArg _ hab
      rw [← ha, ← hb] at this
      exact congrArg (fun k : A ⟶ S => k.hom x) this
    exact hinj (by rw [← hg, h1, map_one])
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- Splitting of the central tori persists along `L →ₐ[ℚ] L'` (a split torus stays split under
base change), so SV6 only asks for *some* CM splitting field.
Catalogue: nt-def-shimura-datum-axiom-sv6. -/
theorem centerTorusSplitsOver_mono (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (L L' : Type) [Field L]
    [Field L'] [Algebra ℚ L] [Algebra ℚ L'] (f : L →ₐ[ℚ] L')
    (hL : CenterTorusSplitsOver G L) : CenterTorusSplitsOver G L' := by
  intro T _ ι hT hinj hc
  obtain ⟨n, ⟨e⟩⟩ := hL T ι hT hinj hc
  let _ : Algebra L L' := f.toRingHom.toAlgebra
  let Φ := CommAlgCat.restrictScalarsAlgebraMap L L'
  let α : CommAlgCat.restrictScalarsAlgebraMap ℚ L' ≅
      Φ ⋙ CommAlgCat.restrictScalarsAlgebraMap ℚ L :=
    NatIso.ofComponents (fun A =>
      { hom := CommAlgCat.ofHom (X := (CommAlgCat.restrictScalarsAlgebraMap ℚ L').obj A)
          (Y := (CommAlgCat.restrictScalarsAlgebraMap ℚ L).obj (Φ.obj A))
          (RingHom.toRatAlgHom (RingHom.id A))
        inv := CommAlgCat.ofHom (X := (CommAlgCat.restrictScalarsAlgebraMap ℚ L).obj (Φ.obj A))
          (Y := (CommAlgCat.restrictScalarsAlgebraMap ℚ L').obj A)
          (RingHom.toRatAlgHom (RingHom.id A))
        hom_inv_id := rfl
        inv_hom_id := rfl }) (fun _ => rfl)
  let β : Φ ⋙ AlgebraicGeometry.AffineGroupScheme.splitTorus L n ≅
      AlgebraicGeometry.AffineGroupScheme.splitTorus L' n :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  exact ⟨n, ⟨Functor.isoWhiskerRight α T ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Φ e ≪≫ β⟩⟩

/-- Degenerate case: `G(𝔸_f)` itself is a compact open level of the trivial group.
Catalogue: nt-def-sh-k-g-x-g-x-g-f-k. -/
theorem isCompactOpen_top_trivQ : IsCompactOpen trivQ ⊤ := by
  let _ : TopologicalSpace (trivQ.obj 𝔸f) := .induced (coordinates trivQ 𝔸f) inferInstance
  exact ⟨Set.Subsingleton.isCompact fun _ _ _ _ => rfl, by rw [Subgroup.coe_top]; exact isOpen_univ⟩

/-- `1 ∈ T(Ẑ)`. -/
theorem one_mem_profiniteIntegralPoints (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) :
    (1 : T.obj 𝔸f) ∈ AlgebraicTorus.profiniteIntegralPoints T := fun v L _ _ _ ψ => by
  simp only [map_one]
  show RingHom.IsIntegralElem _ 1
  exact ⟨_, Polynomial.monic_X_sub_C 1, by simp⟩

/-- Non-instance: `T(ℤ_ℓ) ≠ T(ℚ_ℓ)`. For `T = 𝔾_m = Res_{ℚ/ℚ} 𝔾_m`, the point `1 ⊗ π⁻¹` of
`T(ℚ_ℓ) = (ℚ ⊗ ℚ_ℓ)ˣ` (`π` a uniformiser) is not in `T(ℤ_ℓ)`: with `ψ = id`, `π⁻¹` would be
integral over `ℤ_ℓ`, hence in `ℤ_ℓ` (integrally closed), against `v(π⁻¹) = exp 1 > 1`.
Catalogue: nt-def-class-group-of-a-torus. -/
theorem exists_not_mem_integralPoints (v : HeightOneSpectrum ℤ) :
    ∃ a, a ∉ AlgebraicTorus.integralPoints (AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ) v := by
  obtain ⟨r, hr⟩ := v.valuation_exists_uniformizer' ℚ
  obtain ⟨x, hx⟩ : ∃ x : v.adicCompletion ℚ, Valued.v x = WithZero.exp 1 :=
    ⟨_, (map_inv₀ _ _).trans (by
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hr, WithZero.exp_neg, inv_inv])⟩
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  let O := v.adicCompletionIntegers ℚ
  refine ⟨Units.map (Algebra.TensorProduct.includeRight :
    v.adicCompletion ℚ →ₐ[ℚ] ℚ ⊗[ℚ] v.adicCompletion ℚ).toMonoidHom (Units.mk0 x hx0), fun ha => ?_⟩
  obtain ⟨p, hp, hev⟩ := ha ℚ (𝟙 _)
  have hev' : Polynomial.eval₂ ((Algebra.TensorProduct.includeRight :
      v.adicCompletion ℚ →ₐ[ℚ] ℚ ⊗[ℚ] v.adicCompletion ℚ).toRingHom.comp O.toSubring.subtype)
      ((1 : ℚ) ⊗ₜ x) p = 0 := hev
  have hint : IsIntegral O x := by
    refine ⟨p, hp, ?_⟩
    have := Polynomial.hom_eval₂ p ((Algebra.TensorProduct.includeRight :
      v.adicCompletion ℚ →ₐ[ℚ] ℚ ⊗[ℚ] v.adicCompletion ℚ).toRingHom.comp O.toSubring.subtype)
      (Algebra.TensorProduct.lid ℚ (v.adicCompletion ℚ)).toRingHom ((1 : ℚ) ⊗ₜ x)
    have e1 : (Algebra.TensorProduct.lid ℚ (v.adicCompletion ℚ)).toRingHom.comp
        ((Algebra.TensorProduct.includeRight : v.adicCompletion ℚ →ₐ[ℚ]
          ℚ ⊗[ℚ] v.adicCompletion ℚ).toRingHom.comp O.toSubring.subtype) =
        algebraMap O (v.adicCompletion ℚ) := RingHom.ext fun y => by
      simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Subring.coe_subtype,
        Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.lid_tmul, one_smul, O]
      rfl
    have e2 : (Algebra.TensorProduct.lid ℚ (v.adicCompletion ℚ)).toRingHom ((1 : ℚ) ⊗ₜ x) = x := by
      simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
        Algebra.TensorProduct.lid_tmul, one_smul]
    rw [hev', map_zero, e1, e2] at this
    exact this.symm
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h1 : Valued.v (algebraMap O (v.adicCompletion ℚ) y) ≤ 1 := y.2
  rw [hx] at h1
  exact absurd h1 (not_le.2 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; exact one_pos))

/-- `T(ℚ)` dies in `H(T)`: the class of `(q, q)` is trivial.
Catalogue: nt-def-class-group-of-a-torus. -/
theorem mk_diag_eq_one (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) (q : T.obj (.of ℚ ℚ)) :
    (QuotientGroup.mk ((T.map (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))).hom q,
      (T.map (CommAlgCat.ofHom (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)))).hom q) :
        AlgebraicTorus.ClassGroup T) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure (Or.inl ⟨q, rfl⟩))

/-- `T(ℝ)` dies in `H(T)`: the class of `(t, 1)` is trivial.
Catalogue: nt-def-class-group-of-a-torus. -/
theorem mk_real_eq_one (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) (t : T.obj (.of ℚ ℝ)) :
    (QuotientGroup.mk (t, (1 : T.obj 𝔸f)) : AlgebraicTorus.ClassGroup T) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure
    (Or.inr ⟨Set.mem_univ _, one_mem_profiniteIntegralPoints T⟩))

/-- `Sh_K(T, Y)` is nonempty (`Y` is nonempty).
Catalogue: nt-def-zero-dimensional-shimura-variety. -/
theorem nonempty_shimuraVariety (Z : ZeroDimensionalShimuraDatum)
    (K : {K : Subgroup ((Z.T ⋙ forget₂ CommGrpCat GrpCat).obj 𝔸f) //
      IsCompactOpen (Z.T ⋙ forget₂ CommGrpCat GrpCat) K}) :
    Nonempty (Z.shimuraVariety.obj K) :=
  ⟨Quot.mk _ (Classical.arbitrary Z.Y, 1)⟩

/-- For `Y = {h}`, `Sh_K(T, {h}) = T(ℚ)\T(𝔸_f)/K`: `[h, q a k] = [h, a]`.
Catalogue: nt-def-zero-dimensional-shimura-variety. -/
theorem mk_eq_of_subsingleton (Z : ZeroDimensionalShimuraDatum) [Subsingleton Z.Y]
    (K : {K : Subgroup ((Z.T ⋙ forget₂ CommGrpCat GrpCat).obj 𝔸f) //
      IsCompactOpen (Z.T ⋙ forget₂ CommGrpCat GrpCat) K}) (y y' : Z.Y)
    (a : (Z.T ⋙ forget₂ CommGrpCat GrpCat).obj 𝔸f) (q : (Z.T ⋙ forget₂ CommGrpCat GrpCat).obj
      (.of ℚ ℚ)) {k : (Z.T ⋙ forget₂ CommGrpCat GrpCat).obj 𝔸f} (hk : k ∈ K.1) :
    (Quot.mk _ (y', ((Z.T ⋙ forget₂ CommGrpCat GrpCat).map (CommAlgCat.ofHom
      (Algebra.ofId ℚ (FiniteAdeleRing ℤ ℚ)))).hom q * a * k) : Z.shimuraVariety.obj K) =
        Quot.mk _ (y, a) :=
  (Quot.sound ⟨q, k, hk, Subsingleton.elim _ _, rfl⟩).symm

end ShimuraDatum.AdelicSanity
