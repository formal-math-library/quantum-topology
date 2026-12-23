import Canon.Lemmas.ComplementaryLemmas.Hecke.Pair
import Canon.Lemmas.ComplementaryLemmas.Hecke.SmallLevel
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The Hecke action on the cohomology of `X_K` for a small level

Let `K` be a small open level.  A singular cochain of `X_K` is a function of a singular simplex of
`D = GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞` and an element of `GL_n(𝔸_{F,f})`, invariant under `K`.  In these terms
the operator `[KgK]` of the Hecke correspondence is the operator of the double coset on the
invariants of a representation.  So these operators multiply as double cosets do, and they form a
Hecke action on the cohomology of `X_K`.
-/

open CategoryTheory Opposite AlgebraicTopology NumberField IsDedekindDomain

noncomputable section

namespace ComplementaryLemmas.LocallySymmetricSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  (K : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
  (R : Type*) [CommRing R] (i : ℕ)

/-- The singular simplex `[s, x]` of `X_K`, for a simplex `s` of `D` and `x ∈ GL_n(𝔸_{F,f})`. -/
def simplexAt {i : ℕ} (p : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf) ×
    GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    (TopCat.toSSet.obj (TopCat.of (NumberField.LocallySymmetricSpace Kinf K))).obj (op (.mk i)) :=
  SingularSimplex.ofMap ((slice Kinf K p.2).comp p.1)

/-- The representation of `GL_n(𝔸_{F,f})` on the functions of a simplex of `D` and an element of
`GL_n(𝔸_{F,f})` by right translation. -/
def pairRep : Representation R (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf) ×
      GL (Fin n) (FiniteAdeleRing (𝓞 F) F) → R) where
  toFun g := LinearMap.funLeft R R fun p => (p.1, p.2 * g)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [mul_assoc]

/-- A cochain of `X_K` as a `K`-invariant function. -/
def toInvariants : singularCochain (NumberField.LocallySymmetricSpace Kinf K) R i →ₗ[R]
    Representation.invariants ((pairRep Kinf R i).comp K.subtype) :=
  (LinearMap.funLeft R R (simplexAt Kinf K)).codRestrict _ fun φ k => by
    refine funext fun p => congrArg φ (congrArg SingularSimplex.ofMap ?_)
    exact congrArg (fun f => ContinuousMap.comp f p.1) (slice_mul_of_mem p.2 k.2)

variable {Kinf K R i} (hK : IsOpen (K : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))))
  (h : IsSmallLevel Kinf K)

include hK h in
/-- For a small level every simplex of `X_K` is some `[s, x]`. -/
theorem simplexAt_surjective : Function.Surjective (simplexAt Kinf K (i := i)) := fun σ => by
  let t : stdSimplex ℝ (Fin (i + 1)) := ⟨_, single_mem_stdSimplex ℝ 0⟩
  obtain ⟨⟨a, x⟩, ht⟩ := Quotient.exists_rep (SingularSimplex.toMap σ t)
  obtain ⟨s, -, hs⟩ := exists_slice_comp_eq hK h (SingularSimplex.toMap σ) t a x ht
  exact ⟨(s, x), by rw [simplexAt, hs, SingularSimplex.ofMap_toMap]⟩

include hK h in
/-- For a small level a cochain of `X_K` is determined by its invariant function. -/
theorem toInvariants_injective : Function.Injective (toInvariants Kinf K R i) := fun φ ψ e =>
  funext fun σ => by
    obtain ⟨p, rfl⟩ := simplexAt_surjective hK h σ
    exact congrFun (congrArg Subtype.val e) p

include hK in
/-- The level `K ∩ gKg⁻¹` is open if `K` is. -/
theorem isOpen_inf_map_conj (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    IsOpen (SetLike.coe (K ⊓ K.map (MulAut.conj g).toMonoidHom)) :=
  hK.inter (((isOpenMap_mul_right g⁻¹).comp (isOpenMap_mul_left g)) _ hK)

include hK h in
/-- For a small level the lifts of `[s, x]` to the level `K ∩ gKg⁻¹` are the simplices `[s, xk]`,
one for each coset `k(K ∩ gKg⁻¹)` in `K`. -/
theorem bijOn_simplexLifts (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (p : C(stdSimplex ℝ (Fin (i + 1)), SymmetricSpace Kinf) ×
      GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (h₁ : K ⊓ K.map (MulAut.conj g).toMonoidHom ≤ K.map (MulAut.conj 1).toMonoidHom) :
    Set.BijOn (fun q : K ⧸ (K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K =>
        simplexAt Kinf (K ⊓ K.map (MulAut.conj g).toMonoidHom) (p.1, p.2 * q.out))
      Set.univ (Published3.simplexLifts (translate Kinf 1 h₁) (simplexAt Kinf K p)) := by
  refine ⟨fun q _ => ?_, fun q _ q' _ e => ?_, fun τ hτ => ?_⟩
  · refine congrArg (fun f => SingularSimplex.ofMap (ContinuousMap.comp f p.1))
      ((translate_comp_slice h₁ _).trans ?_)
    rw [mul_one, slice_mul_of_mem _ q.out.2]
  · let t : stdSimplex ℝ (Fin (i + 1)) := ⟨_, single_mem_stdSimplex ℝ 0⟩
    have e' := inv_mul_mem_of_slice_eq h inf_le_left q.out.2 q'.out.2
      (DFunLike.congr_fun (congrArg SingularSimplex.toMap e) t)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', eq_comm, QuotientGroup.eq]
    exact e'
  · obtain ⟨k, hk, e⟩ := exists_eq_slice_mul_comp hK h inf_le_left (isOpen_inf_map_conj hK g) h₁
      (τ := SingularSimplex.toMap τ) (s := p.1) (x := p.2) (congrArg SingularSimplex.toMap hτ)
    refine ⟨QuotientGroup.mk ⟨k, hk⟩, trivial, ?_⟩
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul
      ((K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K) ⟨k, hk⟩
    rw [← SingularSimplex.ofMap_toMap τ, e]
    refine congrArg (fun f => SingularSimplex.ofMap (ContinuousMap.comp f p.1)) ?_
    rw [hl, Subgroup.coe_mul, ← mul_assoc, slice_mul_of_mem _ l.2]

/-- The cosets of `K` in `KgK` correspond to the cosets of `K ∩ gKg⁻¹` in `K`. -/
theorem bijOn_leftCosets (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    Set.BijOn (fun q : K ⧸ (K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K =>
        ((q.out * g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) : _ ⧸ K))
      Set.univ (Hecke.leftCosets K g) := by
  refine ⟨fun q _ => ⟨q.out, rfl⟩, fun q _ q' _ e => ?_, ?_⟩
  · rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.2 ⟨(q.out⁻¹ * q'.out).2, _, QuotientGroup.eq.1 e, ?_⟩
    simp [mul_assoc]
  · rintro _ ⟨k, rfl⟩
    refine ⟨QuotientGroup.mk k, trivial, QuotientGroup.eq.2 ?_⟩
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul
      ((K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K) k
    obtain ⟨m, hm, e⟩ := (Subgroup.mem_subgroupOf.1 l.2).2
    have e' : g * m * g⁻¹ = ((l : K) : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := e
    have e₂ : ((QuotientGroup.mk k :
        K ⧸ (K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K).out * g :
          GL (Fin n) (FiniteAdeleRing (𝓞 F) F))⁻¹ * (k * g) = m⁻¹ := by
      rw [hl, Subgroup.coe_mul, ← e']
      group
    exact e₂ ▸ inv_mem hm

variable (hfin : ∀ g, (Hecke.leftCosets K g).Finite)

include hK h in
/-- For a small level the operator `[KgK]` of the Hecke correspondence is the operator of the double
coset on the invariant functions. -/
theorem toInvariants_heckeCochain (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (φ : singularCochain (NumberField.LocallySymmetricSpace Kinf K) R i) :
    toInvariants Kinf K R i (heckeCochain Kinf K g φ) =
      Hecke.doubleCosetOp (pairRep Kinf R i) hfin g (toInvariants Kinf K R i φ) := by
  refine Subtype.ext (funext fun p => ?_)
  rw [Hecke.coe_doubleCosetOp_apply, Finset.sum_apply, ← finsum_mem_eq_finite_toFinset_sum]
  refine (finsum_mem_eq_of_bijOn _ (bijOn_simplexLifts hK h g p _) fun q _ => rfl).symm.trans
    (finsum_mem_eq_of_bijOn _ (bijOn_leftCosets g) fun q _ => ?_)
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul K
    (q.out * g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  refine congrArg φ (congrArg (fun f => SingularSimplex.ofMap (ContinuousMap.comp f p.1))
    ((translate_comp_slice inf_le_right _).trans
      ((slice_mul_of_mem _ l.2).symm.trans (congrArg (slice Kinf K) ?_))))
  simp [hl, mul_assoc]

variable (R i) in
/-- The operator `[KgK]` on cochains, as a linear map. -/
def heckeLinear (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    Module.End R (singularCochain (NumberField.LocallySymmetricSpace Kinf K) R i) where
  toFun := heckeCochain Kinf K g
  map_add' φ ψ := toInvariants_injective hK h (by
    simp only [toInvariants_heckeCochain hK h hfin, map_add])
  map_smul' r φ := toInvariants_injective hK h (by
    simp only [toInvariants_heckeCochain hK h hfin, map_smul, RingHom.id_apply])

include hK h in
/-- For a small level the value of `[KgK] φ` at `[s, x]` is the sum of the values of `φ` at
`[s, xu]` over the cosets `uK` in `KgK`. -/
theorem heckeCochain_simplexAt (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (φ : singularCochain (NumberField.LocallySymmetricSpace Kinf K) R i) (s)
    (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    heckeCochain Kinf K g φ (simplexAt Kinf K (s, x)) =
      ∑ c ∈ (hfin g).toFinset, φ (simplexAt Kinf K (s, x * c.out)) := by
  refine (congrFun (congrArg Subtype.val (toInvariants_heckeCochain hK h hfin g φ)) (s, x)).trans ?_
  rw [Hecke.coe_doubleCosetOp_apply, Finset.sum_apply]
  rfl

include hK h hfin in
/-- For a small level the operator `[KgK]` commutes with the coboundary. -/
theorem singularCoboundary_heckeCochain (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (φ : singularCochain (NumberField.LocallySymmetricSpace Kinf K) R i) :
    singularCoboundary R _ R i (heckeCochain Kinf K g φ) =
      heckeCochain Kinf K g (singularCoboundary R _ R i φ) := by
  funext σ
  obtain ⟨⟨s, x⟩, rfl⟩ := simplexAt_surjective hK h σ
  have hδ : ∀ (j : Fin (i + 2)) (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
      (TopCat.toSSet.obj (TopCat.of (NumberField.LocallySymmetricSpace Kinf K))).δ j
        (simplexAt Kinf K (s, x)) =
      simplexAt Kinf K (s.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩, x) :=
    fun _ _ => rfl
  rw [heckeCochain_simplexAt hK h hfin]
  simp only [singularCoboundary_apply_eq_sum, hδ, heckeCochain_simplexAt hK h hfin,
    Finset.smul_sum]
  exact Finset.sum_comm

variable (R i) in
/-- For a small level the operators `[KgK]` on cochains multiply as double cosets do. -/
theorem heckeLinear_mul (g g' : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    heckeLinear R i hK h hfin g * heckeLinear R i hK h hfin g' =
      ∑ D ∈ (Hecke.finite_mulConst_ne_zero hfin g g').toFinset,
        Hecke.mulConst K g g' D.out • heckeLinear R i hK h hfin D.out := by
  refine LinearMap.ext fun φ => toInvariants_injective hK h ?_
  have e := Hecke.doubleCosetOp_mul (pairRep Kinf R i) hfin g g'
  rw [finsum_eq_sum_of_support_subset (s := (Hecke.finite_mulConst_ne_zero hfin g g').toFinset) _
    fun D hD => by
      rw [Set.Finite.coe_toFinset]
      intro h0
      refine hD ?_
      beta_reduce
      rw [h0, zero_smul]] at e
  have e' := LinearMap.congr_fun e (toInvariants Kinf K R i φ)
  rw [Module.End.mul_apply, ← toInvariants_heckeCochain hK h,
    ← toInvariants_heckeCochain hK h] at e'
  refine e'.trans ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_nsmul]
  exact Finset.sum_congr rfl fun D _ => congrArg _ (toInvariants_heckeCochain hK h hfin _ φ).symm

variable (R i) in
/-- The operator `[KgK]` on the cocycles of `X_K`. -/
def heckeCocycle (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    Module.End R (singularCocyclesB R (NumberField.LocallySymmetricSpace Kinf K) R i) :=
  (heckeLinear R i hK h hfin g).restrict fun φ hφ => by
    refine mem_singularCocycles_iff.2 ((singularCoboundary_heckeCochain hK h hfin g φ).trans ?_)
    rw [mem_singularCocycles_iff.1 hφ]
    exact map_zero (heckeLinear R (i + 1) hK h hfin g)

variable (R i) in
/-- The operator `[KgK]` on the cohomology of `X_K`. -/
def heckeOp (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    Module.End R (singularCohomologyB R (NumberField.LocallySymmetricSpace Kinf K) R i) :=
  Submodule.mapQ _ _ (heckeCocycle R i hK h hfin g) fun φ hφ => by
    cases i with
    | zero =>
      have : φ = 0 := Subtype.ext ((mem_singularCoboundaries_zero_iff (R := R)).1 hφ)
      rw [this]
      exact zero_mem _
    | succ i =>
      obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 hφ
      refine mem_singularCoboundaries_succ_iff.2 ⟨heckeCochain Kinf K g ψ, ?_⟩
      rw [singularCoboundary_heckeCochain hK h hfin, hψ]
      rfl

variable (R i) in
/-- The Hecke action on the cohomology of `X_K` for a small open level `K`. -/
def heckeActionOfIsSmallLevel
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) K K] :
    NumberField.LocallySymmetricSpace.CohomologyHeckeAction Kinf K R i where
  op := heckeOp R i hK h (Hecke.finite_leftCosets K)
  op_one := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    refine congrArg Submodule.Quotient.mk (Subtype.ext (toInvariants_injective hK h ?_))
    refine (toInvariants_heckeCochain hK h (Hecke.finite_leftCosets K) 1 φ.1).trans ?_
    rw [Hecke.doubleCosetOp_one]
    rfl
  op_mul_mem g k hk k' hk' := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    refine congrArg Submodule.Quotient.mk (Subtype.ext (toInvariants_injective hK h ?_))
    refine (toInvariants_heckeCochain hK h (Hecke.finite_leftCosets K) _ φ.1).trans ?_
    rw [Hecke.doubleCosetOp_congr _ _ hk hk']
    exact (toInvariants_heckeCochain hK h (Hecke.finite_leftCosets K) g φ.1).symm
  op_mul g g' := by
    simp only [Hecke.heckeConv_indicator, natCast_zsmul]
    rw [finsum_eq_sum_of_support_subset
      (s := (Hecke.finite_mulConst_ne_zero (Hecke.finite_leftCosets K) g g').toFinset) _
      fun D hD => by
        rw [Set.Finite.coe_toFinset]
        intro h0
        refine hD ?_
        beta_reduce
        rw [h0, zero_smul]]
    refine LinearMap.ext fun c => ?_
    rw [LinearMap.sum_apply]
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    have hf := Hecke.finite_leftCosets K
    have e : heckeCocycle R i hK h hf g (heckeCocycle R i hK h hf g' φ) =
        ∑ D ∈ (Hecke.finite_mulConst_ne_zero hf g g').toFinset,
          Hecke.mulConst K g g' D.out • heckeCocycle R i hK h hf D.out φ :=
      Subtype.ext ((LinearMap.congr_fun (heckeLinear_mul R i hK h hf g g') φ.1).trans (by
        simp only [LinearMap.sum_apply, Submodule.coe_sum]
        rfl))
    refine (congrArg (Submodule.mkQ _) e).trans ((map_sum (Submodule.mkQ _) _ _).trans ?_)
    exact Finset.sum_congr rfl fun D _ => map_nsmul (Submodule.mkQ _) _ _
  op_mk g φ := ⟨heckeCocycle R i hK h (Hecke.finite_leftCosets K) g φ, rfl, rfl⟩

end ComplementaryLemmas.LocallySymmetricSpace
