import Canon.AlgebraicGeometry.AbelianVariety.Crystalline

universe u

open CategoryTheory MonoidalCategory
open scoped Pointwise

noncomputable section

namespace AlgebraicGeometry.AbelianScheme

attribute [local instance] sectionsAlgebra

/-- The trivial abelian scheme `Spec R ⟶ Spec R` has `ω_A = Γ(A, Ω¹_{A/S}) = 0`: `Γ(A, ⊤) = R`
has no Kähler forms over `R`, and every compatible family is determined on `⊤`. -/
theorem globalOneForms_unit_eq_bot (R : Type u) [CommRing R] :
    globalOneForms (𝟙_ (Over (Spec (.of R)))) = ⊥ := by
  set A := 𝟙_ (Over (Spec (.of R)))
  have htop : IsAffineOpen (⊤ : A.left.Opens) := isAffineOpen_top (Spec (.of R))
  have hsurj : Function.Surjective (algebraMap R Γ(A.left, ⊤)) := by
    intro y
    refine ⟨(Scheme.ΓSpecIso (.of R)).hom y, ?_⟩
    show ((Scheme.ΓSpecIso (.of R)).inv ≫ 𝟙 _ ≫
      (Spec (.of R)).presheaf.map (𝟙 (⊤ : (Spec (.of R)).Opens)).op).hom
        ((Scheme.ΓSpecIso (.of R)).hom y) = y
    rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact congrArg (fun f => CommRingCat.Hom.hom f y) (Scheme.ΓSpecIso (.of R)).hom_inv_id
  have : Subsingleton Ω[Γ(A.left, (⟨⊤, htop⟩ : A.left.affineOpens).1)⁄R] :=
    KaehlerDifferential.subsingleton_of_surjective _ _ hsurj
  refine eq_bot_iff.2 fun ω hω => (Submodule.mem_bot R).2 (funext fun U => ?_)
  have hω' : ∀ (U V : A.left.affineOpens) (h : V.1 ≤ U.1), restrictKaehler A h (ω U) = ω V := hω
  rw [← hω' ⟨⊤, htop⟩ U le_top, Subsingleton.elim (ω ⟨⊤, htop⟩) 0, map_zero]
  rfl

/-- The trivial group scheme `S ⟶ S`, the unit object of `Over S`, is an abelian scheme
(of relative dimension `0`). -/
theorem isAbelianScheme_unit (S : Scheme.{u}) : IsAbelianScheme (𝟙_ (Over S)) := by
  have hc : GeometricallyConnected (𝟙 S) := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have : IsIso snd := h.isIso_snd_of_isIso
    exact (Homeomorph.connectedSpace_iff (Scheme.homeoOfIso (asIso snd))).2 inferInstance
  have hs : Smooth (𝟙 S) := inferInstance
  have hp : IsProper (𝟙 S) := inferInstance
  exact { toSmooth := hs, toIsProper := hp, toGeometricallyConnected := hc }

attribute [local instance] isAbelianScheme_unit

namespace DeRhamCohomology

/-- `D(A)_S` has rank `2g` at every prime of `S = Spec R`, twice the rank `g` of `ω_A`. -/
theorem rankAtStalk_dieudonneValue {R : Type u} [CommRing R] {A : Over (Spec (.of R))}
    [GrpObj A] [IsAbelianScheme A] (D : DeRhamCohomology A) :
    Module.rankAtStalk (R := R) D.dieudonneValue =
      2 • Module.rankAtStalk (R := R) (globalOneForms A) :=
  D.rankAtStalk_H_one

/-- Over a field `k`, `dim_k D(A)_k = 2 dim_k ω_A` (`= 2g`). -/
theorem finrank_dieudonneValue {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianScheme A] (D : DeRhamCohomology A) :
    Module.finrank k D.dieudonneValue = 2 * Module.finrank k (globalOneForms A) := by
  have : Module.Finite k (globalOneForms A) :=
    Module.Finite.of_injective D.hodge D.hodge_injective
  have h := congrFun D.rankAtStalk_H_one (Nonempty.some inferInstance)
  simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.smul_apply, smul_eq_mul,
    Pi.natCast_apply, Nat.cast_id] using h

/-- For the trivial abelian scheme `Spec ℚ ⟶ Spec ℚ` (`g = 0`), `D(A)_S = 0` for every
de Rham datum, whereas `H^0_DR = ℚ ≠ 0`. -/
theorem subsingleton_dieudonneValue_unit (D : DeRhamCohomology (𝟙_ (Over (Spec (.of ℚ))))) :
    Subsingleton D.dieudonneValue := by
  have : Subsingleton (globalOneForms (𝟙_ (Over (Spec (.of ℚ))))) :=
    (Submodule.subsingleton_iff_eq_bot).2 (globalOneForms_unit_eq_bot ℚ)
  have h := D.rankAtStalk_H_one
  rw [Module.rankAtStalk_eq_zero_of_subsingleton (M := globalOneForms _), smul_zero] at h
  exact Module.rankAtStalk_eq_zero_iff_subsingleton.1 h

end DeRhamCohomology

namespace CrystallineCohomology

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianScheme A] (c : CrystallineCohomology p A)

/-- Oda, through the Verschiebung of `D(A)`: `D(A)/p ≅ H^1_DR(A/k)` carries `V D(A) / p D(A)` onto
`ω_A`. Fails for the dual `H(A)` (not `H^1_crys`) or for a carrier other than `H^1_crys`. -/
theorem reduction_mem_range_hodge_iff_dieudonneCrystal
    (x : c.D ⧸ (Ideal.span {(p : WittVector p k)} • ⊤ : Submodule (WittVector p k) c.D)) :
    c.reduction x ∈ LinearMap.range c.deRham.hodge ↔
      ∃ d : c.D, Submodule.Quotient.mk (c.dieudonneCrystal.ver d) = x :=
  c.hodge_reduction x

/-- `D(A)` is free of `W(k)`-rank `2 dim A = 2 dim_k ω_A`. -/
theorem finrank_dieudonneCrystal :
    Module.finrank (WittVector p k) c.dieudonneCrystal =
      2 * Module.finrank k (globalOneForms A) := by
  rw [← DeRhamCohomology.finrank_dieudonneValue c.deRham]
  show Module.finrank (WittVector p k) c.D = Module.finrank k (c.deRham.H 1)
  have := c.free
  have := c.finite
  let N : Submodule (WittVector p k) c.D := Ideal.span {(p : WittVector p k)} • ⊤
  let b := Module.Free.chooseBasis (WittVector p k) c.D
  let v : Module.Free.ChooseBasisIndex (WittVector p k) c.D → c.deRham.H 1 :=
    fun i => c.reduction (N.mkQ (b i))
  have hc (w : WittVector p k) (d : c.D) :
      c.reduction (N.mkQ (w • d)) = WittVector.constantCoeff w • c.reduction (N.mkQ d) := by
    rw [map_smul]
    exact c.reduction_smul w _
  have hmem (d : c.D) (hd : N.mkQ d = 0) (i) : WittVector.constantCoeff (b.repr d i) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hd
    have hd' : d ∈ (p : WittVector p k) • (⊤ : Submodule (WittVector p k) c.D) := by
      rw [← Submodule.ideal_span_singleton_smul]
      exact hd
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hd'
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_natCast, CharP.cast_eq_zero,
      zero_mul]
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let w := fun j => WittVector.mk p fun _ => g j
    have hw (j) : WittVector.constantCoeff (w j) = g j := rfl
    have h0 : N.mkQ (∑ j, w j • b j) = 0 := by
      refine c.reduction.injective ?_
      rw [map_sum, map_sum, map_zero, ← hg]
      exact Finset.sum_congr rfl fun j _ => by rw [hc, hw]
    have := hmem _ h0 i
    rwa [b.repr_sum_self, hw] at this
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro h -
    obtain ⟨x, rfl⟩ := c.reduction.surjective h
    obtain ⟨d, rfl⟩ := N.mkQ_surjective x
    rw [← b.sum_repr d, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    Module.finrank_eq_card_chooseBasisIndex]

/-- Non-instance: `D(A)` is not étale once `ω_A ≠ 0`: the Frobenius of `D(A)` is not surjective
(a surjective `F` gives `V D(A) = VF D(A) ⊆ p D(A)`, so `ω_A = V D(A) / p D(A) = 0` by Oda). -/
theorem not_surjective_dieudonneCrystal_frob (hω : globalOneForms A ≠ ⊥) :
    ¬ Function.Surjective c.dieudonneCrystal.frob := by
  intro hF
  obtain ⟨ω, hωm, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
  obtain ⟨x, hx⟩ := c.reduction.surjective (c.deRham.hodge ⟨ω, hωm⟩)
  obtain ⟨d, hd⟩ := (c.hodge_reduction x).1 (hx ▸ LinearMap.mem_range_self _ _)
  obtain ⟨e, he⟩ : ∃ e : c.D, c.frob e = d := hF d
  subst he
  have h0 : x = 0 := by
    rw [← hd, c.ver_frob, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  rw [h0, map_zero] at hx
  exact hne (congrArg Subtype.val (c.deRham.hodge_injective (hx.symm.trans (map_zero _).symm)))

/-- Test (degenerate, `g = 0`): `D(A)` of the trivial abelian scheme `Spec 𝔽₂ ⟶ Spec 𝔽₂` has
`W(𝔽₂)`-rank `0 = 2 dim A`, for every crystalline datum. -/
theorem finrank_dieudonneCrystal_unit
    (c : CrystallineCohomology 2 (𝟙_ (Over (Spec (.of (ZMod 2)))))) :
    Module.finrank (WittVector 2 (ZMod 2)) c.dieudonneCrystal = 0 := by
  have : Subsingleton (globalOneForms (𝟙_ (Over (Spec (.of (ZMod 2)))))) :=
    (Submodule.subsingleton_iff_eq_bot).2 (globalOneForms_unit_eq_bot (ZMod 2))
  rw [finrank_dieudonneCrystal, Module.finrank_zero_of_subsingleton, mul_zero]

end CrystallineCohomology

end AlgebraicGeometry.AbelianScheme

namespace WittVector.DieudonneFVModule

section Models

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "σ" => (WittVector.frobenius : WittVector p k →+* WittVector p k)
local notation "σ⁻¹" =>
  (RingEquiv.symm (WittVector.frobeniusEquiv p k) : WittVector p k →+* WittVector p k)

/-- `D(ℚ_p/ℤ_p) = (W(k), F = σ, V = pσ⁻¹)`: the étale Dieudonné module of rank one. -/
def etale : DieudonneFVModule p k where
  carrier := WittVector p k
  frob := RingHom.toSemilinearMap σ
  ver := (p : WittVector p k) • RingHom.toSemilinearMap σ⁻¹
  frob_ver x := by
    change σ ((p : WittVector p k) * σ⁻¹ x) = (p : WittVector p k) * x
    rw [map_mul, map_natCast]
    congr 1
    exact (frobeniusEquiv p k).apply_symm_apply x
  ver_frob x := by
    change (p : WittVector p k) * σ⁻¹ (σ x) = (p : WittVector p k) * x
    congr 1
    exact (frobeniusEquiv p k).symm_apply_apply x

/-- `D(μ_{p^∞}) = (W(k), F = pσ, V = σ⁻¹)`: the multiplicative Dieudonné module of rank one. -/
def multiplicative : DieudonneFVModule p k where
  carrier := WittVector p k
  frob := (p : WittVector p k) • RingHom.toSemilinearMap σ
  ver := RingHom.toSemilinearMap σ⁻¹
  frob_ver x := by
    change (p : WittVector p k) * σ (σ⁻¹ x) = (p : WittVector p k) * x
    congr 1
    exact (frobeniusEquiv p k).apply_symm_apply x
  ver_frob x := by
    change σ⁻¹ ((p : WittVector p k) * σ x) = (p : WittVector p k) * x
    rw [map_mul, map_natCast]
    congr 1
    exact (frobeniusEquiv p k).symm_apply_apply x

end Models

/-- The étale Dieudonné module `(W(𝔽₂), σ, 2σ⁻¹)` of `ℚ₂/ℤ₂` over `𝔽₂`. -/
def etaleZModTwo : DieudonneFVModule 2 (ZMod 2) := etale 2 (ZMod 2)

/-- The identity endomorphism of `(W(𝔽₂), σ, 2σ⁻¹)`. -/
def etaleZModTwoId : Hom etaleZModTwo etaleZModTwo := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl⟩

/-- Multiplication by `2` on `(W(𝔽₂), σ, 2σ⁻¹)`: a non-identity endomorphism (`2 ≠ 1` in
`W(𝔽₂) = ℤ₂`), commuting with `F = σ` and `V = 2σ⁻¹` because `σ(2y) = 2σ(y)`. -/
def etaleZModTwoMulTwo : Hom etaleZModTwo etaleZModTwo where
  toLinearMap := (2 : WittVector 2 (ZMod 2)) • LinearMap.id
  map_frob x := by
    obtain ⟨y, rfl⟩ : ∃ y : WittVector 2 (ZMod 2), y = x := ⟨x, rfl⟩
    change (2 : WittVector 2 (ZMod 2)) * WittVector.frobenius y =
      WittVector.frobenius ((2 : WittVector 2 (ZMod 2)) * y)
    rw [map_mul, map_ofNat]
  map_ver x := by
    obtain ⟨y, rfl⟩ : ∃ y : WittVector 2 (ZMod 2), y = x := ⟨x, rfl⟩
    change (2 : WittVector 2 (ZMod 2)) * ((2 : WittVector 2 (ZMod 2)) *
        (RingEquiv.symm (WittVector.frobeniusEquiv 2 (ZMod 2)) y)) =
      (2 : WittVector 2 (ZMod 2)) *
        (RingEquiv.symm (WittVector.frobeniusEquiv 2 (ZMod 2)) ((2 : WittVector 2 (ZMod 2)) * y))
    congr 1
    rw [map_mul, map_ofNat]

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

/-- `F` is injective on every Dieudonné module (`VF = p` on a free module over the domain `W(k)`).
Fails for torsion modules, e.g. `W(k)/p` with `F = V = 0`. -/
theorem frob_injective (M : DieudonneFVModule p k) : Function.Injective M.frob := fun x y h =>
  smul_right_injective M (WittVector.p_nonzero p k) (by
    simpa only [M.ver_frob] using congrArg M.ver h)

/-- Non-instance: the étale and multiplicative Dieudonné modules are not isomorphic. No bijective
`W(k)`-linear map commutes with `F` (a bijective `f` with `f ∘ σ = pσ ∘ f` puts `1` in `pW(k)`);
the identity of `W(k)` is a bijective `W(k)`-linear map between them. -/
theorem not_exists_hom_etale_multiplicative_bijective :
    ¬ ∃ f : Hom (etale p k) (multiplicative p k), Function.Bijective f.toLinearMap := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf.2 (1 : WittVector p k)
  have h := f.map_frob ((frobeniusEquiv p k).symm x)
  have h1 : (etale p k).frob ((frobeniusEquiv p k).symm x) = x :=
    (frobeniusEquiv p k).apply_symm_apply x
  rw [h1, hx] at h
  have h2 := congrArg WittVector.constantCoeff h
  change WittVector.constantCoeff (1 : WittVector p k) = WittVector.constantCoeff
    ((p : WittVector p k) * WittVector.frobenius (f.toLinearMap _)) at h2
  rw [map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h2
  exact one_ne_zero h2

end WittVector.DieudonneFVModule

