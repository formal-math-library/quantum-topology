import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.Lemmas.ComplementaryLemmas.Shimura.AdelicPoints
import Canon.Lemmas.ComplementaryLemmas.Shimura.SimplyConnectedPoints
import Canon.AlgebraicGeometry.Shimura.Variety.Witnesses.ProjectiveComponents

noncomputable section

open CategoryTheory TensorProduct Module.Free LinearMap.GeneralLinearGroup HodgeStructure
open LinearMap (GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "conjℚ" => (Complex.conjAe.toAlgHom.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ)

namespace ShimuraDatum.Sanity

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- `GL(V)` as an algebraic subgroup of itself (no equations). -/
def glGroup (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    AlgebraicSubgroup ℚ V where
  equations := ∅
  one_mem _ _ _ f hf := absurd hf (Set.notMem_empty f)
  mul_mem _ _ _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)
  inv_mem _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)

/-- Every point of `GL(A ⊗ V)` lies in `GL(V)(A)`. -/
theorem mem_glGroup (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    g ∈ (glGroup V).points A := by
  intro f hf
  exact absurd hf (Set.notMem_empty f)

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem' {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {W : Type*} [AddCommGroup W] [Module R W]
    (h : HodgeStructure R W) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] W} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] W)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

omit [FiniteDimensional ℚ V] in
/-- For `h` pure of type `(k, k)`, `h_ℂ(z)` is the scalar `z₁^{-k} z₂^{-k}`. -/
theorem pure_apply (k : ℤ) (z : ℂˣ × ℂˣ) (y : ℂ ⊗[ℚ] V) :
    ((pureOfType ℚ V k).hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] V)) y =
      ((z.1 : ℂ) ^ (-k) * (z.2 : ℂ) ^ (-k)) • y :=
  hodgeActionC_apply_of_mem' _ z (by simp [pureOfType])

omit [FiniteDimensional ℚ V] in
/-- For `h` pure, `h_ℂ(z)` commutes with every endomorphism. -/
theorem pure_mul_comm (k : ℤ) (z : ℂˣ × ℂˣ) (X : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    ((pureOfType ℚ V k).hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] V)) * X =
      X * ((pureOfType ℚ V k).hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] V)) :=
  LinearMap.ext fun x => by simp only [Module.End.mul_apply, pure_apply, map_smul]

omit [FiniteDimensional ℚ V] in
/-- For `h` pure, `h_ℂ(z)` is central in `GL(V_ℂ)`. -/
theorem commute_pure (k : ℤ) (z : ℂˣ × ℂˣ) (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :
    Commute ((pureOfType ℚ V k).hodgeActionC z) g := by
  unfold Commute SemiconjBy
  exact Units.ext (LinearMap.ext fun x => by
    simp only [Units.val_mul, Module.End.mul_apply, pure_apply, map_smul])

omit [FiniteDimensional ℚ V] in
/-- For `h` pure, `h(i) = 1`. -/
theorem pure_hodgeAction_I (k : ℤ) :
    (pureOfType ℚ V k).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) = 1 := by
  refine Units.ext (LinearMap.ext fun y => ?_)
  simp only [HodgeStructure.hodgeAction, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.prod_apply, MonoidHom.id_apply]
  rw [pure_apply, ← mul_zpow]
  simp

/-- `GL(ℂ ⊗ ℚ)` is commutative. -/
theorem commute_rankOne (f g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)) : Commute f g := by
  have d1 : Module.finrank ℂ (ℂ ⊗[ℚ] ℚ) = 1 := by
    rw [Module.finrank_baseChange, Module.finrank_self]
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 (f : Module.End ℂ _)
  obtain ⟨d, hd, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 (g : Module.End ℂ _)
  refine Units.ext (LinearMap.ext fun x => ?_)
  simp only [Units.val_mul, Module.End.mul_apply, hc, hd, LinearMap.smul_apply, LinearMap.id_apply,
    smul_smul, mul_comm]

/-- Characterisation: for `h₀` central (pure of type `(k, k)`, so `h(i) = 1`), (1.5.1)–(1.5.3)
reduce to compactness of `G'(ℝ) = {g ∈ G'(ℂ) | ḡ = g}`.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
theorem isAdmissible_pure_iff (G : AlgebraicSubgroup ℚ V) (k : ℤ)
    (hG : ∀ z, (pureOfType ℚ V k).hodgeActionC z ∈ G.points ℂ) :
    IsAdmissible G (pureOfType ℚ V k) ↔
      IsCompact {g | g ∈ ⁅G.points ℂ, G.points ℂ⁆ ∧ glMap conjℚ g = g} := by
  have hset : {g | g ∈ ⁅G.points ℂ, G.points ℂ⁆ ∧
      (pureOfType ℚ V k).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) * glMap conjℚ g =
        g * (pureOfType ℚ V k).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero)} =
      {g | g ∈ ⁅G.points ℂ, G.points ℂ⁆ ∧ glMap conjℚ g = g} := by
    simp only [pure_hodgeAction_I, one_mul, mul_one]
  refine ⟨fun hA => hset ▸ hA.cartan_compact, fun hc => ⟨hG, fun t g _ => commute_pure k _ g,
    fun X _ => ⟨0, X, 0, by rw [add_zero, zero_add], fun z => ⟨by simp, pure_mul_comm k z X,
      by simp⟩⟩, by rw [hset]; exact hc⟩⟩

/-- Instance: `G = GL₁` with `h` of type `(k, k)` satisfies (1.5.1)–(1.5.3) (the
derived group is trivial, so (1.5.3) holds although `GL₁(ℝ) = ℝˣ` is not compact).
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
theorem isAdmissible_gl_one_pure (k : ℤ) : IsAdmissible (glGroup ℚ) (pureOfType ℚ ℚ k) := by
  refine (isAdmissible_pure_iff (glGroup ℚ) k fun _ => mem_glGroup ℂ _).2 ?_
  have hbot : ⁅(glGroup ℚ).points ℂ, (glGroup ℚ).points ℂ⁆ ≤ ⊥ :=
    Subgroup.commutator_le.2 fun a _ b _ =>
      Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_commute.2 (commute_rankOne a b))
  refine Set.Subsingleton.isCompact fun x hx y hy => ?_
  rw [Subgroup.mem_bot.1 (hbot hx.1), Subgroup.mem_bot.1 (hbot hy.1)]

/-- The datum `(𝔾_m, N)`: `G = GL₁ = GL(ℚ)` and `h = N : z ↦ z z̄` (Hodge type `(-1, -1)`, i.e.
`ℚ(1)`) satisfies (1.5.1)–(1.5.3); its Shimura domain is a point.
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
theorem isAdmissible_gm_norm : IsAdmissible (glGroup ℚ) (pureOfType ℚ ℚ (-1)) :=
  isAdmissible_gl_one_pure (-1)

/-- Degenerate case `V = 0`: every `(G, h)` on the zero space satisfies (1.5.1)–(1.5.3).
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
theorem isAdmissible_of_zero (G : AlgebraicSubgroup ℚ PUnit) (h : HodgeStructure ℚ PUnit) :
    IsAdmissible G h where
  mapsTo z := by rw [Subsingleton.elim (h.hodgeActionC z) 1]; exact (G.points ℂ).one_mem
  weight_central _ _ _ := Subsingleton.elim _ _
  adjoint_type _ _ := ⟨0, 0, 0, Subsingleton.elim _ _, fun _ => ⟨Subsingleton.elim _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  cartan_compact := Set.Subsingleton.isCompact fun _ _ _ _ => Subsingleton.elim _ _

/-- For central `h₀` (pure of type `(k, k)`), `K = G(ℝ)`.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
theorem centralizerReal_pure (G : AlgebraicSubgroup ℚ V) (k : ℤ) :
    centralizerReal G (pureOfType ℚ V k) = realPoints G :=
  le_antisymm inf_le_left fun g hg => ⟨hg, Subgroup.mem_centralizer_iff.2 (by
    rintro _ ⟨z, rfl⟩
    exact (commute_pure k z g).eq)⟩

/-- For central `h₀`, `X = {h₀}`: the Shimura domain of a central `h₀` is one point.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
theorem shimuraDomain_pure (G : AlgebraicSubgroup ℚ V) (k : ℤ) :
    shimuraDomain G (pureOfType ℚ V k) = {(pureOfType ℚ V k).hodgeActionC} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    refine Set.mem_singleton_iff.2 (MonoidHom.ext fun z => ?_)
    simp only [conjHodge, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    rw [← (commute_pure k z (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))).eq, mul_inv_cancel_right]
  · intro hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, MonoidHom.ext fun z => by simp [conjHodge]⟩

section Product

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]
  {G₁ : AlgebraicSubgroup ℚ V₁} {h₁ : HodgeStructure ℚ V₁}
  {G₂ : AlgebraicSubgroup ℚ V₂} {h₂ : HodgeStructure ℚ V₂}

/-- A product of data with `h_i(𝕊) ⊆ G_{i,ℝ}` has `h(𝕊) ⊆ G_ℝ`.
Catalogue: nt-con-product-of-shimura-data. -/
theorem ProductDatum.mapsTo (P : ProductDatum G₁ h₁ G₂ h₂)
    (hm₁ : ∀ z, h₁.hodgeActionC z ∈ G₁.points ℂ) (hm₂ : ∀ z, h₂.hodgeActionC z ∈ G₂.points ℂ) :
    ∀ z, P.hodge.hodgeActionC z ∈ P.group.points ℂ := fun z => by
  rw [P.hodgeActionC_eq, P.points_eq]
  exact Subgroup.mem_map_of_mem _ ⟨hm₁ z, hm₂ z⟩

/-- A product of data satisfying (1.5.1) satisfies (1.5.1).
Catalogue: nt-con-product-of-shimura-data. -/
theorem ProductDatum.weight_central (P : ProductDatum G₁ h₁ G₂ h₂)
    (hc₁ : ∀ (t : ℂˣ), ∀ g ∈ G₁.points ℂ,
      Commute (h₁.hodgeActionC (AlgebraicTorus.deligneTorusWeightC t)) g)
    (hc₂ : ∀ (t : ℂˣ), ∀ g ∈ G₂.points ℂ,
      Commute (h₂.hodgeActionC (AlgebraicTorus.deligneTorusWeightC t)) g) :
    ∀ (t : ℂˣ), ∀ g ∈ P.group.points ℂ,
      Commute (P.hodge.hodgeActionC (AlgebraicTorus.deligneTorusWeightC t)) g := by
  intro t g hg
  rw [P.points_eq] at hg
  obtain ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, rfl⟩ := hg
  rw [P.hodgeActionC_eq]
  exact (Commute.prod (x := (_, _)) (y := (g₁, g₂)) (hc₁ t g₁ hg₁) (hc₂ t g₂ hg₂)).map (prodGL ℂ)

/-- Existence: every `(G₁, h₁)`, `(G₂, h₂)` has a product datum (`ProductDatum.mk'`).
Catalogue: nt-con-product-of-shimura-data. -/
theorem ProductDatum.nonempty (G₁ : AlgebraicSubgroup ℚ V₁) (h₁ : HodgeStructure ℚ V₁)
    (G₂ : AlgebraicSubgroup ℚ V₂) (h₂ : HodgeStructure ℚ V₂) :
    Nonempty (ProductDatum G₁ h₁ G₂ h₂) :=
  ⟨ProductDatum.mk' G₁ h₁ G₂ h₂⟩

omit [FiniteDimensional ℚ V₂] in
/-- Degenerate case `V₂ = 0`: the points of a product with a datum on the zero space are `G₁(A)`,
embedded as `g ↦ g × 1` along `V₁ × 0 ≅ V₁`; in particular for `ProductDatum.mk'`.
Catalogue: nt-con-product-of-shimura-data. -/
theorem ProductDatum.points_eq_of_zero (G₁ : AlgebraicSubgroup ℚ V₁) (h₁ : HodgeStructure ℚ V₁)
    (G₂ : AlgebraicSubgroup ℚ PUnit) (h₂ : HodgeStructure ℚ PUnit)
    (P : ProductDatum G₁ h₁ G₂ h₂) (A : Type) [CommRing A] [Algebra ℚ A] :
    P.group.points A = (G₁.points A).map ((prodGL A).comp (MonoidHom.inl _ _)) := by
  rw [P.points_eq]
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.inl_apply, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, by rw [Subsingleton.elim b 1]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, 1, ⟨ha, Subgroup.one_mem _⟩, rfl⟩

end Product

/-- If `K ⊆ G(𝔸_f)`, the level class of an object of type `(G, h₀, K)` consists of permitted
isomorphisms.
Catalogue: nt-def-objects-of-type-g-h0-k. -/
theorem ObjectOfType.level_subset_permittedIsom {G : AlgebraicSubgroup ℚ V}
    {h₀ : HodgeStructure ℚ V} {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (H : ObjectOfType G h₀ K) (hK : K ≤ G.points 𝔸f) :
    H.level ⊆ H.gStructure.permittedIsom 𝔸f := by
  obtain ⟨κ₀, hκ₀, hlev⟩ := H.level_eq
  rw [hlev]
  rintro _ ⟨k, hk, rfl⟩ t ht
  have e : ofLinearEquiv ((t.baseChange ℚ 𝔸f V H.space).trans (κ₀.trans (toLinearEquiv k))) =
      k * ofLinearEquiv ((t.baseChange ℚ 𝔸f V H.space).trans κ₀) :=
    Units.ext (LinearMap.ext fun _ => rfl)
  rw [e]
  exact mul_mem (hK hk) (hκ₀ t ht)

/-- The level class of an object of type `(G, h₀, K)` is stable under `K`.
Catalogue: nt-def-objects-of-type-g-h0-k. -/
theorem ObjectOfType.trans_mem_level {G : AlgebraicSubgroup ℚ V} {h₀ : HodgeStructure ℚ V}
    {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (H : ObjectOfType G h₀ K)
    {κ : 𝔸f ⊗[ℚ] H.space ≃ₗ[𝔸f] 𝔸f ⊗[ℚ] V} (hκ : κ ∈ H.level) {k} (hk : k ∈ K) :
    κ.trans (toLinearEquiv k) ∈ H.level := by
  obtain ⟨κ₀, -, hlev⟩ := H.level_eq
  rw [hlev] at hκ ⊢
  obtain ⟨k₀, hk₀, rfl⟩ := hκ
  exact ⟨k * k₀, K.mul_mem hk hk₀, LinearEquiv.ext fun _ => rfl⟩

/-- Degenerate case `V = 0`: objects of type `(G, h₀, K)` exist on the zero space.
Catalogue: nt-def-objects-of-type-g-h0-k. -/
theorem ObjectOfType.nonempty_of_zero (G : AlgebraicSubgroup ℚ PUnit)
    (h₀ : HodgeStructure ℚ PUnit) (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] PUnit))) :
    Nonempty (ObjectOfType G h₀ K) :=
  ⟨{ space := ModuleCat.of ℚ PUnit
     gStructure := AlgebraicSubgroup.HStructure.ofIso G (LinearEquiv.refl ℚ _)
     hodge := h₀
     level := {κ' | ∃ k ∈ K, κ' = (LinearEquiv.refl 𝔸f _).trans (toLinearEquiv k)}
     conj_mem := fun t _ => ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
     level_eq := ⟨LinearEquiv.refl 𝔸f _, fun t _ => by
       rw [Subsingleton.elim (ofLinearEquiv _) 1]; exact one_mem _, rfl⟩ }⟩

/-- (b) forces `h`: for `h₀` pure of type `(k, k)` (so `X = {h₀}`), the Hodge structure of every
object of type `(G, h₀, K)` has `h_ℂ(z) = z₁^{-k} z₂^{-k}`, i.e. is pure of type `(k, k)`.
Catalogue: nt-def-objects-of-type-g-h0-k. -/
theorem ObjectOfType.hodgeActionC_of_pure {G : AlgebraicSubgroup ℚ V} {k : ℤ}
    {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (H : ObjectOfType G (pureOfType ℚ V k) K)
    (z : ℂˣ × ℂˣ) (y : ℂ ⊗[ℚ] H.space) :
    (H.hodge.hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] H.space)) y =
      ((z.1 : ℂ) ^ (-k) * (z.2 : ℂ) ^ (-k)) • y := by
  obtain ⟨t, ht⟩ := H.gStructure.exists_eq_orbit
  have htt : t ∈ H.gStructure.isos := by
    rw [ht]
    change ofLinearEquiv ((t.trans t.symm).baseChange ℚ ℚ V V) ∈ G.points ℚ
    convert (G.points ℚ).one_mem
    refine Units.ext (LinearMap.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp
    | add x y hx hy => simp_all
  have hc := H.conj_mem t htt
  rw [shimuraDomain_pure] at hc
  set e := t.baseChange ℚ ℂ V H.space
  have key := congrArg (fun f : ℂˣ × ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) =>
    (f z : Module.End ℂ (ℂ ⊗[ℚ] V)) (e.symm y)) (Set.mem_singleton_iff.1 hc)
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    congrLinearEquiv_symm, congrLinearEquiv_apply, LinearEquiv.symm_symm, pure_apply,
    coe_ofLinearEquiv, LinearEquiv.trans_apply, coe_toLinearEquiv,
    LinearEquiv.apply_symm_apply] at key
  have := congrArg e key
  rwa [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply] at this

/-- In `Sh_K(ℂ)`, `[x, a] = [q x q⁻¹, q a]` for `q ∈ G(ℚ)`.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
theorem ShimuraPoints.mk_rational {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}
    {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} {q} (hq : q ∈ G.points ℚ)
    (x x' : shimuraDomain G h) (a a' : G.points 𝔸f)
    (hx : (x' : ℂˣ × ℂˣ →* _) = (MulAut.conj (glMap (Algebra.ofId ℚ ℂ) q)).toMonoidHom.comp x)
    (ha : (a' : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) = glMap (Algebra.ofId ℚ 𝔸f) q * a) :
    (Quot.mk _ (x, a) : ShimuraPoints G h K) = Quot.mk _ (x', a') :=
  Quot.sound ⟨q, hq, 1, K.one_mem, hx, by rw [ha, mul_one]⟩

/-- In `Sh_K(ℂ)`, `[x, ak] = [x, a]` for `k ∈ K`.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
theorem ShimuraPoints.mk_mul_mem {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}
    {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (x : shimuraDomain G h)
    (a k : G.points 𝔸f) (hk : (k : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) ∈ K) :
    (Quot.mk _ (x, a * k) : ShimuraPoints G h K) = Quot.mk _ (x, a) :=
  (Quot.sound ⟨1, (G.points ℚ).one_mem, k, hk, MonoidHom.ext fun z => by simp, by simp⟩).symm

/-- `gKg⁻¹` is compact open in `G(𝔸_f)` with `K`, for `g ∈ G(𝔸_f)`. -/
theorem map_conj_mem_levels {G : AlgebraicSubgroup ℚ V} (g : G.points 𝔸f)
    {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (hK : K ∈ levels G) :
    K.map (MulAut.conj (g : GeneralLinearGroup 𝔸f _)).toMonoidHom ∈ levels G := by
  obtain ⟨hle, hc, ho⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact mul_mem (mul_mem g.2 (hle hk)) (inv_mem g.2)
  · rw [Subgroup.coe_map]
    exact hc.image ((continuous_const.mul continuous_id).mul continuous_const)
  · have hset : ((↑) ⁻¹' (K.map (MulAut.conj (g : GeneralLinearGroup 𝔸f _)).toMonoidHom :
        Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) : Set (G.points 𝔸f)) =
        (fun y => g⁻¹ * y * g) ⁻¹' ((↑) ⁻¹' (K : Set (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)))) := by
      ext y
      simp only [MulEquiv.toMonoidHom_eq_coe, Subgroup.coe_map, MonoidHom.coe_coe,
        MulAut.conj_apply, Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Subgroup.coe_mul,
        InvMemClass.coe_inv]
      constructor
      · rintro ⟨x, hx, hxy⟩
        rw [← hxy]
        convert hx using 1
        group
      · intro hy
        exact ⟨_, hy, by group⟩
    rw [hset]
    exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- The Hecke action of `1` on `M(G)` is the identity.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
theorem InfiniteLevel.hecke_one {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}
    (x : InfiniteLevel G h) (K : levels G) : (InfiniteLevel.hecke 1 x).1 K = x.1 K := by
  have hle : K.1.map (MulAut.conj ((1 : G.points 𝔸f) :
      GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))).toMonoidHom ≤ K.1 := by
    rintro _ ⟨k, hk, rfl⟩
    simpa using hk
  have key : ∀ y, ShimuraPoints.hecke (h := h) 1 K.1 y =
      ShimuraPoints.map (G := G) (h := h) hle y := by
    intro y
    induction y using Quot.ind with | mk a => ?_
    show Quot.mk _ (a.1, a.2 * 1) = Quot.mk _ a
    rw [mul_one]
  rw [← x.2 K ⟨_, map_conj_mem_levels 1 K.2⟩ hle]
  exact key _

/-- The Hecke action on `M(G)` is a right action: `x · (g g') = (x · g) · g'`.
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
theorem InfiniteLevel.hecke_mul {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}
    (g g' : G.points 𝔸f) (x : InfiniteLevel G h) :
    InfiniteLevel.hecke (g * g') x = InfiniteLevel.hecke g' (InfiniteLevel.hecke g x) := by
  refine Subtype.ext (funext fun K => ?_)
  have hLL : (K.1.map (MulAut.conj (g' : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))).toMonoidHom).map
      (MulAut.conj (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))).toMonoidHom ≤
      K.1.map (MulAut.conj ((g * g' : G.points 𝔸f) :
        GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))).toMonoidHom := by
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by simp [mul_assoc]⟩
  change ShimuraPoints.hecke (g * g') K.1 (x.1 ⟨_, map_conj_mem_levels (g * g') K.2⟩) =
    ShimuraPoints.hecke g' K.1 (ShimuraPoints.hecke g _
      (x.1 ⟨_, map_conj_mem_levels g (map_conj_mem_levels g' K.2)⟩))
  rw [← x.2 ⟨_, map_conj_mem_levels (g * g') K.2⟩
    ⟨_, map_conj_mem_levels g (map_conj_mem_levels g' K.2)⟩ hLL]
  generalize x.1 ⟨_, map_conj_mem_levels g (map_conj_mem_levels g' K.2)⟩ = y
  induction y using Quot.ind with
  | mk p => exact congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc _ _ _).symm)

/-- `Sh_K(ℂ)` is at most one point on the zero space. -/
theorem ShimuraPoints.subsingleton_of_zero (G : AlgebraicSubgroup ℚ PUnit)
    (h : HodgeStructure ℚ PUnit) (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] PUnit))) :
    Subsingleton (ShimuraPoints G h K) :=
  ⟨fun a b => by
    induction a using Quot.ind with
    | mk p =>
      induction b using Quot.ind with
      | mk p' => exact congrArg (Quot.mk _) (Prod.ext
          (Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _))
          (Subtype.ext (Subsingleton.elim _ _)))⟩

/-- Degenerate case `V = 0`: every `Sh_K(ℂ)` is one point and `M(G)(ℂ)` is one point (no
compactness of `Ẑ` is needed: the empty family over no levels would also be one point).
Catalogue: nt-con-shimura-variety-at-infinite-level. -/
theorem InfiniteLevel.subsingleton_nonempty_of_zero (G : AlgebraicSubgroup ℚ PUnit)
    (h : HodgeStructure ℚ PUnit) :
    (∀ K, Subsingleton (ShimuraPoints G h K) ∧ Nonempty (ShimuraPoints G h K)) ∧
      Subsingleton (InfiniteLevel G h) ∧ Nonempty (InfiniteLevel G h) := by
  have hx : h.hodgeActionC ∈ shimuraDomain G h :=
    ⟨1, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
  have pt : ∀ K, ShimuraPoints G h K := fun K => Quot.mk _ (⟨_, hx⟩, 1)
  refine ⟨fun K => ⟨ShimuraPoints.subsingleton_of_zero G h K, ⟨pt K⟩⟩,
    ⟨fun x y => Subtype.ext (funext fun K =>
      (ShimuraPoints.subsingleton_of_zero G h K.1).elim _ _)⟩,
    ⟨⟨fun K => pt K.1, fun K _ _ => (ShimuraPoints.subsingleton_of_zero G h K.1).elim _ _⟩⟩⟩

/-- The diagonal image of `q ∈ G(ℚ)` is trivial in the group `π(G)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.mk_rational (G G' : AlgebraicSubgroup ℚ V)
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) {q} (hq : q ∈ G.points ℚ)
    (hmem : (glMap (Algebra.ofId ℚ ℂ) q, glMap (Algebra.ofId ℚ 𝔸f) q) ∈ adelicPoints G) :
    ComponentGroup.mk G' hG' ⟨_, hmem⟩ = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left
    (Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_left (Subgroup.mem_sup_left
      (Subgroup.mem_map_of_mem _ hq))))))

open ComplementaryLemmas.AlgebraicSubgroup in
/-- The image of `G̃(A)` lies in `G(A)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem simplyConnectedPoints_le (G : AlgebraicSubgroup ℚ V) (A : Type) [CommRing A] [Algebra ℚ A] :
    simplyConnectedPoints G A ≤ G.points A :=
  Subgroup.map_subtype_le _

open ComplementaryLemmas.AlgebraicSubgroup in
/-- A simply connected group is its own simply connected cover: all its points come from there.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem simplyConnectedPoints_eq (G : AlgebraicSubgroup ℚ V)
    [(pointsFunctor G ⋙ forget GrpCat).IsCorepresentable]
    (hG : AlgebraicGroup.IsSimplyConnected (pointsFunctor G)) (A : Type) [CommRing A]
    [Algebra ℚ A] : simplyConnectedPoints G A = G.points A := by
  refine (simplyConnectedPoints_le G A).antisymm fun g hg => ⟨⟨g, hg⟩, ?_, rfl⟩
  refine Subgroup.mem_iInf.2 fun H => Subgroup.mem_iInf.2 fun _ => Subgroup.mem_iInf.2 fun hH =>
    Subgroup.mem_iInf.2 fun φ => Subgroup.mem_iInf.2 fun hφ => ?_
  have := hG.2.2 H inferInstance φ hH.1.1 hH.2.1 hφ
  exact ⟨(inv φ).app (.of ℚ A) ⟨g, hg⟩, by
    have h := congrArg (fun ψ => ψ.app (.of ℚ A)) (IsIso.inv_hom_id φ)
    exact congrArg (fun ψ => ψ.hom ⟨g, hg⟩) h⟩

open ComplementaryLemmas.AlgebraicSubgroup in
/-- The points that come from the simply connected cover are the image of the points of any simply
connected group `H` with a central isogeny `H → G`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem simplyConnectedPoints_eq_range (G : AlgebraicSubgroup ℚ V)
    {H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (hH : AlgebraicGroup.IsSimplyConnected H) {φ : H ⟶ pointsFunctor G}
    (hφ : AlgebraicGeometry.AffineGroupScheme.IsCentralIsogeny φ) (A : Type) [CommRing A]
    [Algebra ℚ A] :
    simplyConnectedPoints G A = (φ.app (.of ℚ A)).hom.range.map (G.points A).subtype :=
  ComplementaryLemmas.SimplyConnectedPoints.simplyConnectedPoints_eq G hH hφ A

open ComplementaryLemmas.AlgebraicSubgroup in
/-- `G(𝔸_f) → π(G)` kills the image of `G̃'(𝔸_f)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.ofFinite_simplyConnectedPoints (G G' : AlgebraicSubgroup ℚ V)
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) (g : G.points 𝔸f)
    (hg : (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) ∈ simplyConnectedPoints G' 𝔸f) :
    ComponentGroup.ofFinite G' hG' g = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left
    (Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_right ⟨(⊥ : Subgroup _).one_mem, hg⟩))))

open ComplementaryLemmas.AlgebraicSubgroup in
/-- If `G'` is simply connected, `G(𝔸_f) → π(G)` kills `G'(𝔸_f)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.ofFinite_derived (G G' : AlgebraicSubgroup ℚ V)
    [(pointsFunctor G' ⋙ forget GrpCat).IsCorepresentable]
    (hsc : AlgebraicGroup.IsSimplyConnected (pointsFunctor G'))
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) (g : G.points 𝔸f)
    (hg : (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) ∈ G'.points 𝔸f) :
    ComponentGroup.ofFinite G' hG' g = 1 :=
  ofFinite_simplyConnectedPoints G G' hG' g (by rwa [simplyConnectedPoints_eq G' hsc])

/-- There are groups `G = G'` with `π(G) ≠ 1`, for instance `PGL₂`: it is its own derived group, and
a matrix whose determinant is not a rational number times a square moves the components.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.exists_ofFinite_ne_one : ∃ (G : AlgebraicSubgroup ℚ (Fin 3 → ℚ))
    (hG : G.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) (g : G.points 𝔸f),
    ComponentGroup.ofFinite G hG g ≠ 1 :=
  ⟨_, _, ComplementaryLemmas.ProjectiveLinear.exists_ofFinite_ne_one⟩

/-- `π(G)` acts faithfully on the set of connected components of `G(𝔸)/G(ℚ)`: an element of `G(𝔸)`
that fixes every component is trivial in `π(G)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.mk_eq_one_of_forall_connectedComponent_smul (G G' : AlgebraicSubgroup ℚ V)
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) {g : adelicPoints G}
    (hg : ∀ x : adelicPoints G ⧸ ((G.points ℚ).map ((glMap (Algebra.ofId ℚ ℂ)).prod
      (glMap (Algebra.ofId ℚ 𝔸f)))).subgroupOf (adelicPoints G),
        connectedComponent (g • x) = connectedComponent x) : ComponentGroup.mk G' hG' g = 1 := by
  refine (QuotientGroup.eq_one_iff _).2
    (ComplementaryLemmas.AdelicPoints.mem_of_forall_connectedComponent_smul G (N := componentKernel G G')
      (Subgroup.isClosed_topologicalClosure _) ?_ ?_ hg)
  · exact le_trans (Subgroup.comap_mono (le_sup_right.trans le_sup_left))
      (le_sup_left.trans (Subgroup.le_topologicalClosure _))
  · exact le_trans (Subgroup.comap_mono (le_sup_left.trans le_sup_left))
      (le_sup_left.trans (Subgroup.le_topologicalClosure _))

/-- Degenerate case `V = 0`: `π(G)` is trivial.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.subsingleton_of_zero (G G' : AlgebraicSubgroup ℚ PUnit)
    (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆) : Subsingleton (ComponentGroup G G' hG') :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (s := componentKernel G G') a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective (s := componentKernel G G') b
    exact congrArg _ (Subsingleton.elim a b)⟩

/-- Exercises `adjoint_type`: type `(-2,0) + (0,-2)` breaks (1.5.2) for `GL₂` (an `X` sending
`V^{0,-2}` to `V^{-2,0}` has `Ad h`-type `(-2,2)`).
Catalogue: nt-def-axioms-of-a-shimura-datum. -/
theorem not_isAdmissible_weight_four (h₀ : HodgeStructure ℚ (Fin 2 → ℚ))
    (hp : h₀.component (-2, 0) ≠ ⊥) (hq : h₀.component (0, -2) ≠ ⊥) :
    ¬ IsAdmissible (glGroup (Fin 2 → ℚ)) h₀ := by
  intro hA
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)), φ v ≠ 0 := by
    by_contra! H
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 H)
  obtain ⟨a, b, c, hX, hz⟩ := hA.adjoint_type ((φ v)⁻¹ • φ.smulRight w)
    fun f hf => absurd hf (Set.notMem_empty f)
  have hXv : a v + b v + c v = w := by
    have := LinearMap.congr_fun hX v
    simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hφ,
      one_smul, LinearMap.add_apply] at this
    exact this.symm
  have key : ∀ t : ℂ, t ≠ 0 → t ^ 2 • w = t • a v + b v + t⁻¹ • c v := by
    intro t ht
    obtain ⟨ha, hb, hc⟩ := hz (Units.mk0 t ht, 1)
    have hv' : (h₀.hodgeActionC (Units.mk0 t ht, 1) : Module.End ℂ _) v = v := by
      rw [hodgeActionC_apply_of_mem' h₀ _ hv]
      simp
    have hw' : (h₀.hodgeActionC (Units.mk0 t ht, 1) : Module.End ℂ _) w = t ^ 2 • w := by
      rw [hodgeActionC_apply_of_mem' h₀ _ hw]
      simp
    have ea := LinearMap.congr_fun ha v
    have eb := LinearMap.congr_fun hb v
    have ec := LinearMap.congr_fun hc v
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hv'] at ea eb ec
    rw [← hw', ← hXv, map_add, map_add, ea, eb, ec]
    simp
  have e1 := key 1 one_ne_zero
  have e2 := key (-1) (by norm_num)
  have e3 := key 2 (by norm_num)
  have e4 := key (-2) (by norm_num)
  apply hw0
  linear_combination (norm := module) (-1 / 6 : ℂ) • e1 + (-1 / 6 : ℂ) • e2 + (1 / 6 : ℂ) • e3 +
    (1 / 6 : ℂ) • e4

section GLOne

/-- The scalar `c` in `GL(A ⊗ ℚ)`. -/
def scal (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* GeneralLinearGroup A (A ⊗[ℚ] ℚ) :=
  Units.map (algebraMap A (Module.End A (A ⊗[ℚ] ℚ))).toMonoidHom

open scoped Classical in
/-- The matrix of the scalar `c` is `c • 1`. -/
theorem toMatrixGL_scal (A : Type) [CommRing A] [Algebra ℚ A] (c : Aˣ) :
    (toMatrixGL A (scal A c) : Matrix (ChooseBasisIndex ℚ ℚ) (ChooseBasisIndex ℚ ℚ) A) =
      Matrix.scalar _ (c : A) := by
  ext i j
  simp only [toMatrixGL, scal, Matrix.GeneralLinearGroup.toLin, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  simp [Finsupp.single_apply]
  split_ifs <;> simp_all

/-- `glMap f` sends the scalar `c` to the scalar `f c`. -/
theorem glMap_scal {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (c : Aˣ) :
    glMap f (scal A c) = scal B (Units.map f.toRingHom.toMonoidHom c) := by
  classical
  apply (toMatrixGL B).injective
  refine Units.ext ?_
  rw [glMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  ext i j
  simp [toMatrixGL_scal, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite]
  split_ifs <;> simp_all

/-- Every point of `GL(ℂ ⊗ ℚ)` is a scalar. -/
theorem eq_scal (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)) : ∃ c, g = scal ℂ c := by
  have d1 : Module.finrank ℂ (ℂ ⊗[ℚ] ℚ) = 1 := by
    rw [Module.finrank_baseChange, Module.finrank_self]
  have := Module.nontrivial_of_finrank_eq_succ d1
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d1 (g : Module.End ℂ _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact g.ne_zero (by rw [hc, zero_smul])
  refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
  rw [hc]
  ext
  simp [scal]

/-- The scalar of `GL(ℂ ⊗ ℚ)` determines `c`. -/
theorem scal_inj {c d : ℂˣ} (h : scal ℂ c = scal ℂ d) : (c : ℂ) = d := by
  have := congrArg (fun g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ) =>
    TensorProduct.rid ℚ ℂ ((g : Module.End ℂ _) (1 ⊗ₜ 1))) h
  simpa [scal, TensorProduct.smul_tmul'] using this

/-- A real scalar is a real point of `GL₁`. -/
theorem scal_mem_realPoints (u : ℂˣ) (hu : (u : ℂ) = ((u : ℂ).re : ℂ)) :
    scal ℂ u ∈ realPoints (glGroup ℚ) := by
  refine ⟨mem_glGroup ℂ _, ?_⟩
  change glMap conjℚ (scal ℂ u) = scal ℂ u
  rw [glMap_scal]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, Complex.conjAe_coe]
  rw [hu, Complex.conj_ofReal]

/-- A positive real scalar lies in `GL₁(ℝ)°`. -/
theorem scal_mem_connectedComponent (r : ℝ) (hr : 0 < r) (u : ℂˣ) (hu : (u : ℂ) = r)
    (hmem : scal ℂ u ∈ realPoints (glGroup ℚ)) :
    (⟨_, hmem⟩ : realPoints (glGroup ℚ)) ∈
      Subgroup.connectedComponentOfOne (realPoints (glGroup ℚ)) := by
  classical
  have hne : ∀ s : Set.Ioi (0 : ℝ), ((s : ℝ) : ℂ) ≠ 0 := fun s =>
    Complex.ofReal_ne_zero.2 (ne_of_gt s.2)
  let F : Set.Ioi (0 : ℝ) → realPoints (glGroup ℚ) := fun s =>
    ⟨scal ℂ (Units.mk0 _ (hne s)), scal_mem_realPoints _ (by simp)⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)) _
    · simp only [Function.comp_def, toMatrixGL_scal, Matrix.scalar_apply]
      exact Continuous.matrix_diagonal
        (continuous_pi fun _ => Complex.continuous_ofReal.comp continuous_subtype_val)
    · simp only [Function.comp_def, ← map_inv, toMatrixGL_scal, Matrix.scalar_apply,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      exact Continuous.matrix_diagonal (continuous_pi fun _ =>
        (Complex.continuous_ofReal.comp continuous_subtype_val).inv₀ hne)
  have : PreconnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  have h1 : F ⟨1, Set.mem_Ioi.2 one_pos⟩ = 1 := Subtype.ext (by
    change scal ℂ _ = 1
    rw [← map_one (scal ℂ)]
    congr 1
    ext
    simp)
  have hc : F ⟨r, Set.mem_Ioi.2 hr⟩ = ⟨_, hmem⟩ := Subtype.ext (by
    change scal ℂ _ = scal ℂ u
    congr 1
    ext
    simp [hu])
  exact (isPreconnected_range hF).subset_connectedComponent ⟨_, h1⟩ ⟨_, hc⟩

/-- `G(𝔸_f) → π(G)` is onto for `G = GL₁`: `G(ℝ) = ℝˣ` is `G(ℝ)° · {±1}` and `-1 ∈ G(ℚ)`.
Catalogue: nt-def-component-group-of-a-shimura-datum. -/
theorem ComponentGroup.ofFinite_surjective_glOne (T' : AlgebraicSubgroup ℚ ℚ)
    (hT' : T'.points ℂ = ⁅(glGroup ℚ).points ℂ, (glGroup ℚ).points ℂ⁆) :
    Function.Surjective (ComponentGroup.ofFinite (G := glGroup ℚ) T' hT') := by
  intro y
  obtain ⟨⟨⟨g, gf⟩, hg⟩, rfl⟩ := QuotientGroup.mk_surjective (s := componentKernel _ T') y
  obtain ⟨c, rfl⟩ := eq_scal g
  have hcr : (c : ℂ) = ((c : ℂ).re : ℂ) := by
    have h2 : glMap conjℚ (scal ℂ c) = scal ℂ c := hg.1.2
    rw [glMap_scal] at h2
    exact (Complex.conj_eq_iff_re.1 (by simpa using scal_inj h2)).symm
  have hre : (c : ℂ).re ≠ 0 := fun h0 => c.ne_zero (by rw [hcr, h0, Complex.ofReal_zero])
  obtain ⟨s, hs⟩ : ∃ s : ℚˣ, 0 < ((s : ℚ) : ℝ) * (c : ℂ).re := by
    rcases hre.lt_or_gt with h | h
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  set q := scal ℚ s
  set qi := glMap (Algebra.ofId ℚ ℂ) q
  set qf := glMap (Algebra.ofId ℚ 𝔸f) q
  have hu : ((c * Units.map (Algebra.ofId ℚ ℂ).toRingHom.toMonoidHom s : ℂˣ) : ℂ) =
      (((s : ℚ) : ℝ) * (c : ℂ).re : ℝ) := by
    rw [Units.val_mul, Units.coe_map, hcr]
    simp [mul_comm]
  have hmem : scal ℂ (c * Units.map (Algebra.ofId ℚ ℂ).toRingHom.toMonoidHom s) ∈
      realPoints (glGroup ℚ) := scal_mem_realPoints _ (by rw [hu, Complex.ofReal_re])
  have hqi : scal ℂ c * qi = scal ℂ (c * Units.map (Algebra.ofId ℚ ℂ).toRingHom.toMonoidHom s) := by
    rw [map_mul]
    exact congrArg _ (glMap_scal _ _)
  refine ⟨⟨gf * qf, mem_glGroup _ _⟩, (QuotientGroup.eq (s := componentKernel _ T')).2 ?_⟩
  refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 ?_))
  have e : ((scal ℂ c * qi, 1) * (qi⁻¹, qf⁻¹) : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ) ×
      GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] ℚ)) = ((1 : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))⁻¹ * scal ℂ c,
        (gf * qf)⁻¹ * gf) := Prod.ext (by simp) (by simp)
  change ((1 : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ))⁻¹ * scal ℂ c, (gf * qf)⁻¹ * gf) ∈ _
  rw [← e]
  have hmem' : scal ℂ c * qi ∈ realPoints (glGroup ℚ) := by
    rw [hqi]
    exact hmem
  have hcomp : (⟨_, hmem'⟩ : realPoints (glGroup ℚ)) ∈
      Subgroup.connectedComponentOfOne (realPoints (glGroup ℚ)) := by
    rw [show (⟨_, hmem'⟩ : realPoints (glGroup ℚ)) = ⟨_, hmem⟩ from Subtype.ext hqi]
    exact scal_mem_connectedComponent _ hs _ hu hmem
  exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_prod.2
    ⟨⟨_, hcomp, rfl⟩, Subgroup.one_mem _⟩))) (Subgroup.mem_sup_left
      (Subgroup.mem_sup_left ⟨q⁻¹, mem_glGroup ℚ _, Prod.ext (map_inv _ _) (map_inv _ _)⟩))

end GLOne

/-- `h₀` of type `(-1,0) + (0,-1)` on `ℚ²`: `V^{-1,0} = ℂ(e₀ - i e₁)`, `V^{0,-1} = ℂ(e₀ + i e₁)`.
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
def IsModularH (h₀ : HodgeStructure ℚ (Fin 2 → ℚ)) : Prop :=
  h₀.component (-1, 0) = ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) -
      Complex.I ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) ∧
    h₀.component (0, -1) = ℂ ∙ ((1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) +
      Complex.I ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))

section GLTwo

open ComplexConjugate

local notation "GL₂ℂ" => GeneralLinearGroup ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))

section ModularPlane

/-- `e₀ - i e₁ ∈ ℂ ⊗ ℚ²`. -/
def wMinus : ℂ ⊗[ℚ] (Fin 2 → ℚ) :=
  (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) - Complex.I ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)

/-- `e₀ + i e₁ ∈ ℂ ⊗ ℚ²`. -/
def wPlus : ℂ ⊗[ℚ] (Fin 2 → ℚ) :=
  (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) + Complex.I ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)

/-- The basis `1 ⊗ eᵢ` of `ℂ ⊗ ℚ²`. -/
abbrev stdBasis : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  Algebra.TensorProduct.basis ℂ (Pi.basisFun ℚ (Fin 2))

/-- Coordinates of `e₀ - i e₁` in the basis `1 ⊗ eᵢ`. -/
theorem stdBasis_repr_wMinus :
    stdBasis.repr wMinus 0 = 1 ∧ stdBasis.repr wMinus 1 = -Complex.I := by
  simp [wMinus, Algebra.TensorProduct.basis_repr_tmul]

/-- Coordinates of `e₀ + i e₁` in the basis `1 ⊗ eᵢ`. -/
theorem stdBasis_repr_wPlus : stdBasis.repr wPlus 0 = 1 ∧ stdBasis.repr wPlus 1 = Complex.I := by
  simp [wPlus, Algebra.TensorProduct.basis_repr_tmul]

/-- `e₀ - i e₁` and `e₀ + i e₁` are linearly independent. -/
theorem linearIndependent_wMinus_wPlus : LinearIndependent ℂ ![wMinus, wPlus] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun x => stdBasis.repr x 0) hst
  have h1 := congrArg (fun x => stdBasis.repr x 1) hst
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, stdBasis_repr_wMinus, stdBasis_repr_wPlus, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h0 h1
  have ht : t = s := by
    have : (t - s) * Complex.I = 0 := by linear_combination h1
    simpa [sub_eq_zero, Complex.I_ne_zero] using this
  subst ht
  have : (2 : ℂ) * t = 0 := by linear_combination h0
  simp only [mul_eq_zero, two_ne_zero, false_or] at this
  exact ⟨this, this⟩

/-- The eigenbasis `(e₀ - i e₁, e₀ + i e₁)` of `ℂ ⊗ ℚ²`. -/
def wBasis : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_wMinus_wPlus
    (by simp)

/-- `wBasis 0 = e₀ - i e₁`. -/
@[simp] theorem wBasis_zero : wBasis 0 = wMinus := by
  simp [wBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- `wBasis 1 = e₀ + i e₁`. -/
@[simp] theorem wBasis_one : wBasis 1 = wPlus := by
  simp [wBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Expansion in the eigenbasis. -/
theorem eq_wBasis (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x = wBasis.repr x 0 • wMinus + wBasis.repr x 1 • wPlus := by
  have := wBasis.sum_repr x
  rw [Fin.sum_univ_two, wBasis_zero, wBasis_one] at this
  exact this.symm

/-- Complex conjugation is conjugate-linear. -/
theorem complexConj_smul {W : Type} [AddCommGroup W] [Module ℚ W] (a : ℂ) (x : ℂ ⊗[ℚ] W) :
    TensorProduct.complexConj ℚ W (a • x) = conj a • TensorProduct.complexConj ℚ W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.complexConj, TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

/-- `σ(e₀ - i e₁) = e₀ + i e₁`. -/
theorem complexConj_wMinus : TensorProduct.complexConj ℚ _ wMinus = wPlus := by
  simp [TensorProduct.complexConj, wMinus, wPlus, sub_eq_add_neg, ← neg_tmul]

/-- `σ(e₀ + i e₁) = e₀ - i e₁`. -/
theorem complexConj_wPlus : TensorProduct.complexConj ℚ _ wPlus = wMinus := by
  simp [TensorProduct.complexConj, wMinus, wPlus, sub_eq_add_neg, ← neg_tmul]

/-- `ℂ ⊗ ℚ² = ℂ(e₀ - i e₁) ⊕ ℂ(e₀ + i e₁)`. -/
theorem isCompl_wMinus_wPlus : IsCompl (ℂ ∙ wMinus) (ℂ ∙ wPlus) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hy => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    have := (LinearIndependent.pair_iff.1 linearIndependent_wMinus_wPlus) a (-b)
      (by rw [neg_smul, hb, add_neg_cancel])
    rw [this.1, zero_smul]
  · rw [eq_wBasis x]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- The Hodge structure of type `(-1,0) + (0,-1)` on `ℚ²` with `V^{-1,0} = ℂ(e₀ - i e₁)`,
`V^{0,-1} = ℂ(e₀ + i e₁)` (the `h₀` of the modular curve). -/
def modularH : HodgeStructure ℚ (Fin 2 → ℚ) where
  component pq :=
    if pq = (-1, 0) then ℂ ∙ wMinus else if pq = (0, -1) then ℂ ∙ wPlus else ⊥
  isInternal := by
    have hcompl := isCompl_wMinus_wPlus
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h1 : i = (-1, 0)
      · subst h1
        simp only [if_pos]
        refine hcompl.disjoint.mono_right (iSup₂_le fun j hj => ?_)
        by_cases h2 : j = (0, -1)
        · simp [h2]
        · simp [hj, h2]
      · by_cases h2 : i = (0, -1)
        · subst h2
          simp only [if_neg h1, if_pos]
          refine hcompl.symm.disjoint.mono_right (iSup₂_le fun j hj => ?_)
          by_cases h3 : j = (-1, 0)
          · simp [h3]
          · simp [hj, h3]
        · simp [h1, h2]
    · rw [← hcompl.sup_eq_top]
      exact sup_le (le_iSup_of_le (-1, 0) (by simp)) (le_iSup_of_le (0, -1) (by simp))
  conj_mem p q x hx := by
    split_ifs at hx with h1 h2
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      rw [if_neg (by decide), if_pos rfl]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [complexConj_smul, complexConj_wMinus]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      rw [if_pos rfl]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [complexConj_smul, complexConj_wPlus]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · simp [(Submodule.mem_bot ℂ).1 hx]

/-- `modularH` is the `h₀` of `IsModularH`. -/
theorem isModularH_modularH : IsModularH modularH :=
  ⟨by simp [modularH, wMinus], by simp [modularH, wPlus]⟩

/-- `IsModularH` is not vacuous: `modularH` satisfies it. -/
theorem exists_isModularH : ∃ h₀ : HodgeStructure ℚ (Fin 2 → ℚ), IsModularH h₀ :=
  ⟨modularH, isModularH_modularH⟩

variable {h₀ : HodgeStructure ℚ (Fin 2 → ℚ)}

/-- `h₀,ℂ(z)` acts on `V^{-1,0}` by `z₁`. -/
theorem hodgeActionC_wMinus (hh : IsModularH h₀) (z : ℂˣ × ℂˣ) :
    (h₀.hodgeActionC z : Module.End ℂ _) wMinus = (z.1 : ℂ) • wMinus := by
  rw [hodgeActionC_apply_of_mem' h₀ z (p := -1) (q := 0)
    (by rw [hh.1]; exact Submodule.mem_span_singleton_self _)]
  simp

/-- `h₀,ℂ(z)` acts on `V^{0,-1}` by `z₂`. -/
theorem hodgeActionC_wPlus (hh : IsModularH h₀) (z : ℂˣ × ℂˣ) :
    (h₀.hodgeActionC z : Module.End ℂ _) wPlus = (z.2 : ℂ) • wPlus := by
  rw [hodgeActionC_apply_of_mem' h₀ z (p := 0) (q := -1)
    (by rw [hh.2]; exact Submodule.mem_span_singleton_self _)]
  simp

/-- `h₀,ℂ(z) = diag(z₁, z₂)` in the eigenbasis. -/
theorem hodgeActionC_eq_wBasis (hh : IsModularH h₀) (z : ℂˣ × ℂˣ) (y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    (h₀.hodgeActionC z : Module.End ℂ _) y =
      ((z.1 : ℂ) * wBasis.repr y 0) • wMinus + ((z.2 : ℂ) * wBasis.repr y 1) • wPlus := by
  conv_lhs => rw [eq_wBasis y]
  simp only [map_add, map_smul, hodgeActionC_wMinus hh, hodgeActionC_wPlus hh, smul_smul,
    mul_comm]

/-- Coordinates of `e₀ - i e₁` in the eigenbasis. -/
theorem wBasis_repr_wMinus : wBasis.repr wMinus = Finsupp.single 0 1 := by
  rw [← wBasis_zero, wBasis.repr_self]

/-- Coordinates of `e₀ + i e₁` in the eigenbasis. -/
theorem wBasis_repr_wPlus : wBasis.repr wPlus = Finsupp.single 1 1 := by
  rw [← wBasis_one, wBasis.repr_self]

/-- Coordinates of `a (e₀ - i e₁) + b (e₀ + i e₁)`. -/
theorem wBasis_repr_combo (a b : ℂ) :
    wBasis.repr (a • wMinus + b • wPlus) 0 = a ∧ wBasis.repr (a • wMinus + b • wPlus) 1 = b := by
  simp [wBasis_repr_wMinus, wBasis_repr_wPlus]

end ModularPlane

section Coordinates

open scoped Classical in
/-- The matrix of `toMatrixGL A g` is that of `g` in the basis `1 ⊗ bᵢ`. -/
theorem toMatrixGL_val (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    ((toMatrixGL A g : GL (ChooseBasisIndex ℚ V) A) :
      Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A) =
      LinearMap.toMatrix (Algebra.TensorProduct.basis A (chooseBasis ℚ V))
        (Algebra.TensorProduct.basis A (chooseBasis ℚ V)) (g : Module.End A (A ⊗[ℚ] V)) := by
  ext i j
  simp [toMatrixGL, Matrix.GeneralLinearGroup.toLin, LinearMap.toMatrix_apply]

open scoped Classical in
/-- `det (toMatrixGL A g) = det g`. -/
theorem det_toMatrixGL (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    ((toMatrixGL A g : GL (ChooseBasisIndex ℚ V) A) :
      Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A).det =
      LinearMap.det (g : Module.End A (A ⊗[ℚ] V)) := by
  rw [toMatrixGL_val, LinearMap.det_toMatrix]

open scoped Classical in
/-- `glMap f` acts on matrix entries. -/
theorem toMatrixGL_glMap {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (g : GeneralLinearGroup A (A ⊗[ℚ] V)) :
    ((toMatrixGL B (glMap f g) : GL (ChooseBasisIndex ℚ V) B) :
      Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) B) =
      ((toMatrixGL A g : GL (ChooseBasisIndex ℚ V) A) :
      Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) A).map f := by
  rw [glMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

/-- A point with `ḡ = g` commutes with complex conjugation of `ℂ ⊗ V`. -/
theorem commute_complexConj {g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)} (hg : glMap conjℚ g = g)
    (x : ℂ ⊗[ℚ] V) :
    (g : Module.End ℂ (ℂ ⊗[ℚ] V)) (TensorProduct.complexConj ℚ V x) =
      TensorProduct.complexConj ℚ V ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) x) := by
  classical
  set B := Algebra.TensorProduct.basis ℂ (chooseBasis ℚ V)
  have hB : ∀ j, TensorProduct.complexConj ℚ V (B j) = B j := fun j => by
    simp [B, TensorProduct.complexConj]
  have hM : ∀ i j, conj (B.repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) i) =
      B.repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) i := by
    intro i j
    have := congrArg (fun u => ((toMatrixGL ℂ u : GL (ChooseBasisIndex ℚ V) ℂ) :
      Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) ℂ) i j) hg
    rw [toMatrixGL_glMap, Matrix.map_apply, toMatrixGL_val, LinearMap.toMatrix_apply] at this
    simpa [B] using this
  have hgB : ∀ j, TensorProduct.complexConj ℚ V ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) =
      (g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j) := by
    intro j
    conv_lhs => rw [← B.sum_repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j))]
    conv_rhs => rw [← B.sum_repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [complexConj_smul, hB, hM]
  conv_lhs => rw [← B.sum_repr x]
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, complexConj_smul, hB, map_smul, hgB]

/-- The determinant of a point with `ḡ = g` is real. -/
theorem conj_det_of_real {g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)} (hg : glMap conjℚ g = g) :
    conj (LinearMap.det (g : Module.End ℂ (ℂ ⊗[ℚ] V))) =
      LinearMap.det (g : Module.End ℂ (ℂ ⊗[ℚ] V)) := by
  classical
  conv_rhs => rw [← hg]
  rw [← det_toMatrixGL, ← det_toMatrixGL, toMatrixGL_glMap, RingHom.map_det]
  rfl

open scoped Classical in
/-- `g ↦ det g` is continuous on `GL(ℂ ⊗ V)`. -/
theorem continuous_det_glC :
    Continuous fun g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) =>
      LinearMap.det (g : Module.End ℂ (ℂ ⊗[ℚ] V)) := by
  simp_rw [← det_toMatrixGL]
  exact (Units.continuous_val.comp continuous_induced_dom).matrix_det

/-- `x ∈ X` is `g h₀ g⁻¹` for `g ∈ G(ℝ)`. -/
def toDomain (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) (g : realPoints G) :
    shimuraDomain G h :=
  ⟨conjHodge h g, g, rfl⟩

end Coordinates

section ModularDomain

variable {h₀ : HodgeStructure ℚ (Fin 2 → ℚ)}

/-- For `(GL₂, h₀)`, a real point commuting with `h₀` has positive determinant (`K = ℂˣ`,
helper). -/
theorem det_pos_of_commute (hh : IsModularH h₀) {k : GL₂ℂ}
    (hk : glMap conjℚ k = k) (hc : ∀ z, h₀.hodgeActionC z * k = k * h₀.hodgeActionC z) :
    ∃ r : ℝ, 0 < r ∧ LinearMap.det (k : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) = r := by
  set K := (k : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)))
  have hc' : ∀ z x, (h₀.hodgeActionC z : Module.End ℂ _) (K x) =
      K ((h₀.hodgeActionC z : Module.End ℂ _) x) := fun z x => by
    simpa using congrArg (fun u : GL₂ℂ => (u : Module.End ℂ _) x) (hc z)
  set z : ℂˣ × ℂˣ := (Units.mk0 2 two_ne_zero, 1)
  have e1 := hc' z wMinus
  have e2 := hc' z wPlus
  rw [hodgeActionC_wMinus hh, map_smul, hodgeActionC_eq_wBasis hh] at e1
  rw [hodgeActionC_wPlus hh, hodgeActionC_eq_wBasis hh] at e2
  have hβ : wBasis.repr (K wMinus) 1 = 0 := by
    have := congrArg (fun x => wBasis.repr x 1) e1
    simp only [wBasis_repr_combo, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, z,
      Units.val_one, one_mul, Units.val_mk0] at this
    linear_combination -this
  have hγ : wBasis.repr (K wPlus) 0 = 0 := by
    have := congrArg (fun x => wBasis.repr x 0) e2
    simp only [wBasis_repr_combo, z, Units.val_one, one_smul, Units.val_mk0] at this
    linear_combination this
  set α := wBasis.repr (K wMinus) 0 with hαdef
  have hKm : K wMinus = α • wMinus := by
    conv_lhs => rw [eq_wBasis (K wMinus)]
    rw [hβ, zero_smul, add_zero]
  have hσ : K wPlus = conj α • wPlus := by
    have := commute_complexConj hk wMinus
    rw [complexConj_wMinus] at this
    change K wPlus = TensorProduct.complexConj ℚ _ (K wMinus) at this
    rw [this, hKm, complexConj_smul, complexConj_wMinus]
  have hδ : wBasis.repr (K wPlus) 1 = conj α := by
    rw [hσ, map_smul, wBasis_repr_wPlus]
    simp
  have hα : α ≠ 0 := by
    intro h0
    have hK : K wMinus = 0 := by rw [hKm, h0, zero_smul]
    have := congrArg (fun x => ((k⁻¹ : GL₂ℂ) : Module.End ℂ _) x) hK
    simp only [K] at this
    rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_apply, map_zero] at this
    exact linearIndependent_wMinus_wPlus.ne_zero 0 (by simpa using this)
  refine ⟨Complex.normSq α, Complex.normSq_pos.2 hα, ?_⟩
  rw [← LinearMap.det_toMatrix wBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, wBasis_zero, wBasis_one, ← hαdef, hβ, hγ, hδ, mul_zero,
    sub_zero, Complex.mul_conj]

/-- Real points of `GL₂` are the `g` with `ḡ = g`. -/
theorem mem_realPoints_glTwo {g : GL₂ℂ} :
    g ∈ realPoints (glGroup (Fin 2 → ℚ)) ↔ glMap conjℚ g = g :=
  ⟨fun h => h.2, fun h => ⟨mem_glGroup ℂ g, h⟩⟩

/-- For `(GL₂, h₀)`, `X = ℍ^±` has two components, so `X⁺ ≠ X` (`sign det` separates
`h₀` from `diag(1,-1)·h₀`).
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
theorem shimuraDomainPlus_ne_univ_glTwo (h₀ : HodgeStructure ℚ (Fin 2 → ℚ))
    (hh : IsModularH h₀) : shimuraDomainPlus (glGroup (Fin 2 → ℚ)) h₀ ≠ Set.univ := by
  classical
  set G := glGroup (Fin 2 → ℚ)
  let δ : realPoints G → ℂ := fun g =>
    LinearMap.det ((g : GL₂ℂ) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)))
  have hδc : Continuous δ := continuous_det_glC.comp continuous_subtype_val
  have hδim : ∀ g, (δ g).im = 0 := fun g => Complex.conj_eq_iff_im.1 (conj_det_of_real g.2.2)
  have hδ0 : ∀ g, δ g ≠ 0 := fun g =>
    ((g : GL₂ℂ).isUnit.map LinearMap.det).ne_zero
  set S : Set (realPoints G) := {g | 0 < (δ g).re}
  have hS : IsClopen S := by
    refine ⟨?_, isOpen_lt continuous_const (Complex.continuous_re.comp hδc)⟩
    have : S = {g | 0 ≤ (δ g).re} := Set.ext fun g =>
      ⟨fun h => (le_of_lt h : 0 ≤ (δ g).re), fun h => lt_of_le_of_ne h
      fun h' => hδ0 g (Complex.ext h'.symm (hδim g))⟩
    rw [this]
    exact isClosed_le continuous_const (Complex.continuous_re.comp hδc)
  have hsat : ∀ g g' : realPoints G, toDomain G h₀ g = toDomain G h₀ g' → g ∈ S → g' ∈ S := by
    intro g g' he hg
    have hc : ∀ z, h₀.hodgeActionC z * ((g⁻¹ * g' : realPoints G) : GL₂ℂ) =
        ((g⁻¹ * g' : realPoints G) : GL₂ℂ) * h₀.hodgeActionC z := by
      intro z
      have e := DFunLike.congr_fun (congrArg Subtype.val he) z
      simp only [toDomain, conjHodge, MonoidHom.coe_comp, Function.comp_apply,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc h₀.hodgeActionC z * ((g : GL₂ℂ)⁻¹ * g')
          = (g : GL₂ℂ)⁻¹ * (g * h₀.hodgeActionC z * (g : GL₂ℂ)⁻¹) *
            g' := by group
        _ = (g : GL₂ℂ)⁻¹ * (g' * h₀.hodgeActionC z *
            (g' : GL₂ℂ)⁻¹) * g' := by rw [e]
        _ = ((g : GL₂ℂ)⁻¹ * g') * h₀.hodgeActionC z := by group
    obtain ⟨r, hr, hdet⟩ := det_pos_of_commute hh (g⁻¹ * g').2.2 hc
    have hmul : δ g' = δ g * r := by
      simp only [δ]
      rw [← hdet, ← map_mul, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        mul_inv_cancel_left]
    change 0 < (δ g').re
    rw [hmul]
    simpa [Complex.mul_re] using mul_pos hg hr
  have hpre : toDomain G h₀ ⁻¹' (toDomain G h₀ '' S) = S := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro g ⟨g₀, hg₀, he⟩
    exact hsat g₀ g he hg₀
  have hc : IsClosed (toDomain G h₀ ⁻¹' (toDomain G h₀ '' S)) := by rw [hpre]; exact hS.1
  have ho : IsOpen (toDomain G h₀ ⁻¹' (toDomain G h₀ '' S)) := by rw [hpre]; exact hS.2
  have hU : IsClopen (toDomain G h₀ '' S) := ⟨isClosed_coinduced.2 hc, isOpen_coinduced.2 ho⟩
  have hsub : shimuraDomainPlus G h₀ ⊆ toDomain G h₀ '' S :=
    hU.connectedComponent_subset ⟨1, by simp [S, δ], Subtype.ext (MonoidHom.ext fun z => by
      simp [toDomain, conjHodge])⟩
  have : Nonempty (ChooseBasisIndex ℚ (Fin 2 → ℚ)) := by
    rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_chooseBasisIndex]
    simp
  let i₀ : ChooseBasisIndex ℚ (Fin 2 → ℚ) := Classical.arbitrary _
  let D : Matrix (ChooseBasisIndex ℚ (Fin 2 → ℚ)) (ChooseBasisIndex ℚ (Fin 2 → ℚ)) ℂ :=
    Matrix.diagonal fun i => if i = i₀ then -1 else 1
  have hD : D.det = -1 := by simp [D, Matrix.det_diagonal]
  let d : GL₂ℂ :=
    (toMatrixGL ℂ).symm (Matrix.GeneralLinearGroup.mkOfDetNeZero D (by rw [hD]; norm_num))
  have hdreal : glMap conjℚ d = d := by
    refine (toMatrixGL ℂ).injective (Units.ext ?_)
    rw [toMatrixGL_glMap, MulEquiv.apply_symm_apply]
    ext i j
    simp only [Matrix.map_apply]
    change conj (D i j) = D i j
    simp only [D, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hdet : δ ⟨d, mem_realPoints_glTwo.2 hdreal⟩ = -1 := by
    simp only [δ]
    rw [← det_toMatrixGL, MulEquiv.apply_symm_apply]
    exact hD
  intro huniv
  have hd := hsub (huniv ▸ Set.mem_univ (toDomain G h₀ ⟨d, mem_realPoints_glTwo.2 hdreal⟩))
  rw [← Set.mem_preimage, hpre] at hd
  change 0 < (δ _).re at hd
  rw [hdet] at hd
  norm_num at hd

end ModularDomain

section ModularAdmissible

variable {h₀ : HodgeStructure ℚ (Fin 2 → ℚ)}

/-- `ḡ = σ g σ` on `ℂ ⊗ V`, `σ` complex conjugation. -/
theorem glMap_conj_apply (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) (x : ℂ ⊗[ℚ] V) :
    (glMap conjℚ g : Module.End ℂ (ℂ ⊗[ℚ] V)) x = TensorProduct.complexConj ℚ V
      ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (TensorProduct.complexConj ℚ V x)) := by
  classical
  set B := Algebra.TensorProduct.basis ℂ (chooseBasis ℚ V)
  have hB : ∀ j, TensorProduct.complexConj ℚ V (B j) = B j := fun j => by
    simp [B, TensorProduct.complexConj]
  have hM : ∀ i j, B.repr ((glMap conjℚ g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) i =
      conj (B.repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) i) := by
    intro i j
    have := congrArg (fun M : Matrix (ChooseBasisIndex ℚ V) (ChooseBasisIndex ℚ V) ℂ => M i j)
      (toMatrixGL_glMap conjℚ g)
    simp only [Matrix.map_apply, toMatrixGL_val, LinearMap.toMatrix_apply] at this
    simpa [B] using this
  have hgB : ∀ j, (glMap conjℚ g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j) =
      TensorProduct.complexConj ℚ V ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j)) := by
    intro j
    conv_lhs => rw [← B.sum_repr ((glMap conjℚ g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j))]
    conv_rhs => rw [← B.sum_repr ((g : Module.End ℂ (ℂ ⊗[ℚ] V)) (B j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [complexConj_smul, hB, hM]
  conv_lhs => rw [← B.sum_repr x]
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, complexConj_smul, hB, map_smul, hgB, Complex.conj_conj]

/-- `GL₂(ℂ) ≅ GL(ℂ ⊗ ℚ²)`: matrices in the eigenbasis `(e₀ - i e₁, e₀ + i e₁)`. -/
def wGL : GL (Fin 2) ℂ ≃* GL₂ℂ :=
  Matrix.GeneralLinearGroup.toLin.trans (congrLinearEquiv wBasis.equivFun.symm)

/-- `wGL M` is `M` read in the eigenbasis. -/
theorem wGL_val (M : GL (Fin 2) ℂ) :
    (wGL M : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) = Matrix.toLin wBasis wBasis M := by
  refine LinearMap.ext fun x => ?_
  simp [wGL, Matrix.toLin_apply, Matrix.GeneralLinearGroup.toLin]

/-- Columns of `wGL M`. -/
theorem wGL_apply (M : GL (Fin 2) ℂ) (j : Fin 2) :
    (wGL M : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) (wBasis j) =
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 j • wMinus + (M : Matrix (Fin 2) (Fin 2) ℂ) 1 j • wPlus := by
  rw [wGL_val, Matrix.toLin_self, Fin.sum_univ_two, wBasis_zero, wBasis_one]

/-- First column of `wGL M`. -/
theorem wGL_apply_wMinus (M : GL (Fin 2) ℂ) :
    (wGL M : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) wMinus =
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • wMinus + (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • wPlus := by
  rw [← wGL_apply, wBasis_zero]

/-- Second column of `wGL M`. -/
theorem wGL_apply_wPlus (M : GL (Fin 2) ℂ) :
    (wGL M : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) wPlus =
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • wMinus + (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 • wPlus := by
  rw [← wGL_apply, wBasis_one]

/-- `det (wGL M) = det M`. -/
theorem det_wGL (M : GL (Fin 2) ℂ) :
    LinearMap.det (wGL M : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) =
      (M : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [wGL_val, LinearMap.det_toLin]

open scoped Classical in
/-- `wGL` is continuous for the matrix topology of `GL(ℂ ⊗ ℚ²)`. -/
theorem continuous_wGL : Continuous wGL := by
  set B := Algebra.TensorProduct.basis ℂ (chooseBasis ℚ (Fin 2 → ℚ))
  have key : ∀ M : GL (Fin 2) ℂ, ((toMatrixGL ℂ (wGL M) : GL (ChooseBasisIndex ℚ (Fin 2 → ℚ)) ℂ) :
      Matrix (ChooseBasisIndex ℚ (Fin 2 → ℚ)) (ChooseBasisIndex ℚ (Fin 2 → ℚ)) ℂ) =
      B.toMatrix wBasis * (M : Matrix (Fin 2) (Fin 2) ℂ) * wBasis.toMatrix B := by
    intro M
    rw [toMatrixGL_val, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b' := wBasis) (c' := wBasis), wGL_val, LinearMap.toMatrix_toLin]
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · simp only [Function.comp_def, key]
    exact (continuous_const.matrix_mul Units.continuous_val).matrix_mul continuous_const
  · simp only [Function.comp_def, ← map_inv, key]
    exact (continuous_const.matrix_mul Units.continuous_coe_inv).matrix_mul continuous_const

/-- `G'(ℂ) = [GL₂(ℂ), GL₂(ℂ)] = SL₂(ℂ)`. -/
theorem mem_commutator_glTwo_iff (g : GL₂ℂ) :
    g ∈ ⁅(glGroup (Fin 2 → ℚ)).points ℂ, (glGroup (Fin 2 → ℚ)).points ℂ⁆ ↔
      LinearMap.det (g : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) = 1 := by
  have htop : (glGroup (Fin 2 → ℚ)).points ℂ = ⊤ := eq_top_iff.2 fun g _ => mem_glGroup ℂ g
  rw [htop]
  constructor
  · intro hg
    let d : GL₂ℂ →* ℂˣ := Units.map LinearMap.det
    have hle : ⁅(⊤ : Subgroup (GL₂ℂ)), ⊤⁆ ≤ d.ker :=
      Subgroup.commutator_le.2 fun a _ b _ => by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _
    have := congrArg Units.val (MonoidHom.mem_ker.1 (hle hg))
    simpa [d] using this
  · intro hg
    obtain ⟨M, rfl⟩ := wGL.surjective g
    rw [det_wGL] at hg
    let f : Matrix.SpecialLinearGroup (Fin 2) ℂ →* GL₂ℂ :=
      wGL.toMonoidHom.comp Matrix.SpecialLinearGroup.toGL
    have hN : (⟨M, hg⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈
        ⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))⁆ := by
      change _ ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) ℂ)
      rw [Matrix.SL2.commutator_eq_top (a := 2) two_ne_zero (by norm_num)]
      trivial
    have := Subgroup.mem_map_of_mem f hN
    rw [Subgroup.map_commutator] at this
    have hfM : f ⟨M, hg⟩ = wGL M := congrArg wGL (Units.ext rfl)
    rw [hfM] at this
    exact Subgroup.commutator_mono le_top le_top this

/-- `h₀(i) = diag(i, -i)` in the eigenbasis. -/
theorem hodgeAction_I_apply (hh : IsModularH h₀) (y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    (h₀.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) : Module.End ℂ _) y =
      (Complex.I * wBasis.repr y 0) • wMinus + (-Complex.I * wBasis.repr y 1) • wPlus := by
  simp only [HodgeStructure.hodgeAction, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.prod_apply, MonoidHom.id_apply]
  rw [hodgeActionC_eq_wBasis hh]
  simp

/-- For `(GL₂, h₀)`, `h(i) ḡ = g h(i)` iff `g = [[a, b], [-b̄, ā]]` in the eigenbasis. -/
theorem cartan_cond_iff (hh : IsModularH h₀) (M : GL (Fin 2) ℂ) :
    h₀.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) * glMap conjℚ (wGL M) =
        wGL M * h₀.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) ↔
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = conj ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
        (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have hall : ∀ A B : GL₂ℂ, A = B ↔
      ∀ j i, wBasis.repr ((A : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) (wBasis j)) i =
        wBasis.repr ((B : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) (wBasis j)) i :=
    fun A B => ⟨fun h j i => by rw [h],
      fun h => Units.ext (wBasis.ext fun j => wBasis.repr.injective (Finsupp.ext (h j)))⟩
  rw [hall]
  simp only [Fin.forall_fin_two, Units.val_mul, Module.End.mul_apply, glMap_conj_apply,
    wBasis_zero, wBasis_one, complexConj_wMinus, complexConj_wPlus, hodgeAction_I_apply hh,
    wGL_apply_wMinus, wGL_apply_wPlus, map_add, map_smul, complexConj_smul, wBasis_repr_wMinus,
    wBasis_repr_wPlus,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  simp
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -⟩
    exact ⟨h1.symm, mul_left_cancel₀ Complex.I_ne_zero (by rw [← h2]; ring)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.symm, by rw [h2]; ring⟩, by rw [h2, map_neg, Complex.conj_conj]; ring, ?_⟩
    rw [h1, Complex.conj_conj]

/-- The sphere `|a|² + |b|² = 1` in `ℂ²`. -/
def sphereC : Set (ℂ × ℂ) := {p | Complex.normSq p.1 + Complex.normSq p.2 = 1}

/-- The sphere of `ℂ²` is compact. -/
theorem isCompact_sphereC : IsCompact sphereC := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq
    ((Complex.continuous_normSq.comp continuous_fst).add
      (Complex.continuous_normSq.comp continuous_snd)) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp => ?_
  have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := by
    simpa [sphereC, Complex.normSq_eq_norm_sq] using hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]

/-- `[[a, b], [-b̄, ā]]`. -/
def suTwoMat (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p.1, p.2; -conj p.2, conj p.1]

/-- `det [[a, b], [-b̄, ā]] = |a|² + |b|² = 1` on the sphere. -/
theorem det_suTwoMat (p : sphereC) : (suTwoMat p.1).det = 1 := by
  have := p.2
  simp only [sphereC, Set.mem_ofPred_eq] at this
  rw [suTwoMat, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.mul_conj,
    Complex.mul_conj, ← Complex.ofReal_add, this, Complex.ofReal_one]

/-- `SU(2)` parametrised by the sphere of `ℂ²`. -/
def suTwo (p : sphereC) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (suTwoMat p.1) (by rw [det_suTwoMat]; exact one_ne_zero)

/-- The sphere parametrisation of `SU(2)` is continuous. -/
theorem continuous_suTwo : Continuous suTwo := by
  have hv : Continuous fun p : sphereC => suTwoMat p.1 := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [suTwoMat] <;> fun_prop
  have hinv : ∀ p, (((suTwo p)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (suTwoMat p.1).adjugate := fun p => by
    rw [Matrix.coe_units_inv]
    change (suTwoMat p.1)⁻¹ = _
    rw [Matrix.inv_def, det_suTwoMat, Ring.inverse_one, one_smul]
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  simp_rw [hinv]
  exact hv.matrix_adjugate

/-- Test, `g = 1` Siegel case (`GSp₂ = GL₂`), first half: `(GL₂, h₀)` with `h₀` of type
`(-1,0) + (0,-1)` satisfies (1.5.1)–(1.5.3), the first non-central model of `IsAdmissible`
(`G'(ℝ) = SL₂(ℝ)` twisted by `ad h₀(i)` is `SU(2)`, compact).
Catalogue: nt-con-shimura-domain-hermitian-symmetric-domain-attached-to-g-h0. -/
theorem test_siegel_g_one_isAdmissible (hh : IsModularH h₀) :
    IsAdmissible (glGroup (Fin 2 → ℚ)) h₀ where
  mapsTo _ := mem_glGroup ℂ _
  weight_central t g _ := by
    have hw : ∀ y, (h₀.hodgeActionC (AlgebraicTorus.deligneTorusWeightC t) :
        Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) y = ((t⁻¹ : ℂˣ) : ℂ) • y := fun y => by
      rw [hodgeActionC_eq_wBasis hh]
      conv_rhs => rw [eq_wBasis y]
      simp [AlgebraicTorus.deligneTorusWeightC, smul_add, smul_smul]
    unfold Commute SemiconjBy
    exact Units.ext (LinearMap.ext fun y => by
      simp only [Units.val_mul, Module.End.mul_apply, hw, map_smul])
  adjoint_type X _ := by
    set P₁ : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (wBasis.coord 0).smulRight wMinus
    set P₂ : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (wBasis.coord 1).smulRight wPlus
    have hH : ∀ z : ℂˣ × ℂˣ, (h₀.hodgeActionC z : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) =
        (z.1 : ℂ) • P₁ + (z.2 : ℂ) • P₂ := fun z =>
      LinearMap.ext fun y => by rw [hodgeActionC_eq_wBasis hh]; simp [P₁, P₂, smul_smul]
    have h11 : P₁ * P₁ = P₁ := LinearMap.ext fun y => by simp [P₁, wBasis_repr_wMinus]
    have h12 : P₁ * P₂ = 0 := LinearMap.ext fun y => by simp [P₁, P₂, wBasis_repr_wPlus]
    have h21 : P₂ * P₁ = 0 := LinearMap.ext fun y => by simp [P₁, P₂, wBasis_repr_wMinus]
    have h22 : P₂ * P₂ = P₂ := LinearMap.ext fun y => by simp [P₂, wBasis_repr_wPlus]
    have hsum : P₁ + P₂ = 1 := LinearMap.ext fun y => by simpa [P₁, P₂] using (eq_wBasis y).symm
    refine ⟨P₁ * X * P₂, P₁ * X * P₁ + P₂ * X * P₂, P₂ * X * P₁, ?_, fun z => ?_⟩
    · calc X = (P₁ + P₂) * X * (P₁ + P₂) := by rw [hsum, one_mul, mul_one]
        _ = _ := by noncomm_ring
    rw [hH z]
    set H := (z.1 : ℂ) • P₁ + (z.2 : ℂ) • P₂
    have HP1 : H * P₁ = (z.1 : ℂ) • P₁ := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, h11, h21, smul_zero, add_zero]
    have HP2 : H * P₂ = (z.2 : ℂ) • P₂ := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, h12, h22, smul_zero, zero_add]
    have P1H : P₁ * H = (z.1 : ℂ) • P₁ := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, h11, h12, smul_zero, add_zero]
    have P2H : P₂ * H = (z.2 : ℂ) • P₂ := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, h21, h22, smul_zero, zero_add]
    have key : ∀ (Q R : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) (a b : ℂ), H * Q = a • Q →
        R * H = b • R → H * (Q * X * R) = a • (Q * X * R) ∧ Q * X * R * H = b • (Q * X * R) :=
      fun Q R a b hQ hR => ⟨by rw [← mul_assoc, ← mul_assoc, hQ, smul_mul_assoc, smul_mul_assoc],
        by rw [mul_assoc (Q * X) R H, hR, mul_smul_comm]⟩
    have hz1 : (z.1 : ℂ) ≠ 0 := z.1.ne_zero
    have hz2 : (z.2 : ℂ) ≠ 0 := z.2.ne_zero
    obtain ⟨a1, a2⟩ := key P₁ P₂ _ _ HP1 P2H
    obtain ⟨b1, b2⟩ := key P₁ P₁ _ _ HP1 P1H
    obtain ⟨b3, b4⟩ := key P₂ P₂ _ _ HP2 P2H
    obtain ⟨c1, c2⟩ := key P₂ P₁ _ _ HP2 P1H
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, a2, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ hz2]
    · rw [mul_add, b1, b3, add_mul, b2, b4]
    · rw [c1, c2, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ hz1]
  cartan_compact := by
    set T : Set (GL (Fin 2) ℂ) := {M | (M : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = conj ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
        (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 1)}
    have hS : {g | g ∈ ⁅(glGroup (Fin 2 → ℚ)).points ℂ, (glGroup (Fin 2 → ℚ)).points ℂ⁆ ∧
        h₀.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) * glMap conjℚ g =
          g * h₀.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero)} = wGL '' T := by
      ext g
      obtain ⟨M, rfl⟩ := wGL.surjective g
      rw [Set.mem_ofPred_eq, mem_commutator_glTwo_iff, det_wGL, cartan_cond_iff hh,
        wGL.injective.mem_set_image]
      rfl
    rw [hS]
    refine IsCompact.image ?_ continuous_wGL
    have : CompactSpace sphereC := isCompact_iff_compactSpace.1 isCompact_sphereC
    have hc : ∀ i j, Continuous fun M : GL (Fin 2) ℂ => (M : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      fun i j => (Units.continuous_val.matrix_elem i j)
    refine (isCompact_range continuous_suTwo).of_isClosed_subset ((isClosed_eq
      Units.continuous_val.matrix_det continuous_const).inter ((isClosed_eq (hc 0 0)
        (Complex.continuous_conj.comp (hc 1 1))).inter (isClosed_eq (hc 1 0)
          (Complex.continuous_conj.comp (hc 0 1)).neg))) ?_
    rintro M ⟨hdet, h00, h10⟩
    have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
      rw [h00, Complex.conj_conj]
    refine ⟨⟨((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1), ?_⟩, ?_⟩
    · apply Complex.ofReal_injective
      rw [Matrix.det_fin_two, h10, h11] at hdet
      push_cast
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      linear_combination hdet
    · refine Units.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [suTwo, suTwoMat, h10, h11]

end ModularAdmissible

end GLTwo

end ShimuraDatum.Sanity

/-- Non-instance: `ℂ` itself is not the domain of a locally symmetric variety (it is unbounded).
Catalogue: nt-def-locally-symmetric-variety. -/
theorem LocallySymmetricVariety.domain_ne_univ (L : LocallySymmetricVariety ℂ) :
    L.domain ≠ Set.univ := fun h =>
  NormedSpace.unbounded_univ ℂ ℂ (h ▸ L.isBounded.2)

/-- Uses `arithmetic`: `Γ` is countable, being the image of (a subset of) an arithmetic subgroup of
`H(ℚ) ⊆ GL_n(ℚ)`.
Catalogue: nt-def-locally-symmetric-variety. -/
theorem LocallySymmetricVariety.countable_group {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : LocallySymmetricVariety E) :
    (SetLike.coe L.group).Countable := by
  obtain ⟨n, H, φ, -, -, -, -, Γ, -, hΓ⟩ := L.arithmetic
  have : Countable (Matrix (Fin n) (Fin n) ℚ) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
  have : Countable (GL (Fin n) ℚ) :=
    Function.Injective.countable (f := Units.val) fun _ _ h => Units.ext h
  refine Set.Countable.mono (fun γ hγ => ?_) (Set.Countable.biUnion (Set.to_countable
    (Γ : Set (GL (Fin n) ℚ))) fun q _ => Set.Subsingleton.countable (s := {γ | ∃ g, φ g = γ ∧
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q = ((g : H.points ℝ) : GL (Fin n) ℝ)}) ?_)
  · obtain ⟨g, hg, q, hq, hgq⟩ := (hΓ γ).1 hγ
    exact Set.mem_biUnion hq ⟨g, hg, hgq⟩
  · rintro _ ⟨g, rfl, hg⟩ _ ⟨g', rfl, hg'⟩
    have hgg : g = g' := by
      apply Subtype.ext; apply Subtype.ext; exact hg.symm.trans hg'
    rw [hgg]

section Degenerate

open AlgebraicGeometry

/-- The one-point domain `D = ℂ⁰` is a bounded symmetric domain (degenerate case). -/
theorem isBoundedSymmetricDomain_zero :
    IsBoundedSymmetricDomain (Set.univ : Set (Fin 0 → ℂ)) := by
  refine ⟨⟨isOpen_univ, isConnected_univ, fun x y => ⟨1, one_mem _, Subsingleton.elim _ _⟩,
    ⟨⟨0, trivial⟩, 1, one_mem _, mul_one 1, rfl,
      Filter.Eventually.of_forall fun _ _ => Subsingleton.elim _ _⟩⟩, ?_⟩
  exact Set.finite_univ.isBounded

/-- `Spec ℂ` is geometrically reduced over itself. -/
theorem geometricallyReduced_id_spec : GeometricallyReduced (𝟙 (Spec (.of ℂ))) := by
  rw [geometricallyReduced_iff]
  intro K _ y Z fst snd h
  have := h.isIso_snd_of_isIso
  exact isReduced_of_isOpenImmersion snd

/-- `GL₀ ⊆ GL₀` with no equations (degenerate case). -/
def glZero : Matrix.GeneralLinearGroup.AlgebraicSubgroup 0 where
  equations := ∅
  one_mem _ _ _ f hf := absurd hf (Set.notMem_empty f)
  mul_mem _ _ _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)
  inv_mem _ _ _ _ _ f hf := absurd hf (Set.notMem_empty f)

/-- Degenerate locally symmetric variety: `D` the point `ℂ⁰`, `Γ = 1` (arithmetic in `GL₀`), and
`Γ\D` one point. -/
def LocallySymmetricVariety.point : LocallySymmetricVariety (Fin 0 → ℂ) where
  domain := Set.univ
  isBounded := isBoundedSymmetricDomain_zero
  group := ⊥
  le_hol := bot_le
  torsionFree γ hγ _ := hγ
  arithmetic := by
    refine ⟨0, glZero, 1, ?_, ?_, continuous_snd, ?_, ⊤,
      ⟨fun _ _ f hf => absurd hf (Set.notMem_empty f), ?_⟩, ?_⟩
    · rintro _ ⟨g, rfl⟩
      exact one_mem _
    · rw [Subgroup.relIndex]
      exact Subgroup.index_ne_zero_of_finite
    · exact Set.Subsingleton.isCompact fun a _ b _ =>
        Subtype.ext (Subtype.ext (Units.ext (Subsingleton.elim _ _)))
    · have : glZero.points ℚ ⊓ Matrix.GeneralLinearGroup.integralSubgroup 0 = ⊤ :=
        eq_top_iff.2 fun x _ => (Units.ext (Subsingleton.elim _ _) : (1 : GL (Fin 0) ℚ) = x) ▸
          one_mem _
      rw [this]
    · intro γ
      refine ⟨fun hγ => ⟨1, by rw [Subgroup.mem_bot.1 hγ]; rfl, 1, trivial,
        Units.ext (Subsingleton.elim _ _)⟩, fun ⟨g, hg, _⟩ => ?_⟩
      rw [← hg]
      exact Subgroup.mem_bot.2 rfl

/-- Degenerate case: for `D = ℂ⁰`, `Γ\D` is a single point.
Catalogue: nt-def-locally-symmetric-variety. -/
theorem LocallySymmetricVariety.subsingleton_orbitSpace (L : LocallySymmetricVariety (Fin 0 → ℂ)) :
    Subsingleton L.orbitSpace :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun x y => congrArg _ (Subsingleton.elim x y)⟩

end Degenerate

