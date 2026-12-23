import Canon.Lemmas.ComplementaryLemmas.LocalGalois.LaurentBreak
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.LaurentModule
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.PureSlope

/-!
# The Swan conductor of Laumon's module `L_r(a(π))`

Over an algebraically closed field `k`, the groups `G^v`, `v > s/r`, of the Galois group of `k((π))`
act trivially on the module `L_r(a(π))` of a datum with a pole of order `s`, and `G^(s/r)` has no
nonzero fixed vector: the module has the single slope `s/r`, and its Swan conductor is `s`.
-/

universe u

open HahnSeries Module LocalGaloisGroup

open scoped PowerSeries

noncomputable section

namespace ComplementaryLemmas.LocalGalois

variable {E k Ks : Type*} [Field E] [Field k] [IsAlgClosed k] [Field Ks]
  [Algebra (LaurentSeries k) Ks] [IsSepClosure (LaurentSeries k) Ks] [Algebra k⟦X⟧ Ks]
  [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] {p : ℕ} [Fact p.Prime] [CharP k p]
  (D : LaurentDatum E k Ks p)

omit [IsAlgClosed k] [Algebra k⟦X⟧ Ks] [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] in
/-- There is a finite Galois extension of `k((π))` in `Ks` that contains `π₁` and `y`. -/
theorem exists_finite_galois (y : Ks) : ∃ M : IntermediateField (LaurentSeries k) Ks,
    tameEmbedding D (tameRoot k D.r) ∈ M ∧ y ∈ M ∧ IsGalois (LaurentSeries k) M ∧
      FiniteDimensional (LaurentSeries k) M := by
  have : IsGalois (LaurentSeries k) Ks := IsSepClosure.isGalois
  let M := FiniteGaloisIntermediateField.adjoin (LaurentSeries k)
    {tameEmbedding D (tameRoot k D.r), y}
  have h := FiniteGaloisIntermediateField.subset_adjoin (LaurentSeries k)
    {tameEmbedding D (tameRoot k D.r), y}
  exact ⟨M.toIntermediateField, h (Set.mem_insert _ _), h (Set.mem_insert_of_mem _ rfl),
    inferInstance, inferInstance⟩

/-- Let `y^p - y = a(π₁)`. The groups `G^v`, `v > s/r`, fix `k((π₁))` and `y`, and an element of
`G^(s/r)` fixes `k((π₁))` and moves `y`. -/
theorem upperNumbering_laurent {y : Ks} (hy : y ^ p - y = D.embedding D.a) :
    (∀ v : ℝ, (D.s : ℝ) / D.r < v →
      ∀ σ ∈ InfiniteGalois.upperRamificationGroup k⟦X⟧ (LaurentSeries k) Ks v,
        σ ∈ D.G₁ ∧ σ y = y) ∧
    ∃ σ ∈ InfiniteGalois.upperRamificationGroup k⟦X⟧ (LaurentSeries k) Ks (D.s / D.r),
      σ ∈ D.G₁ ∧ σ y ≠ y := by
  have : IsGalois (LaurentSeries k) Ks := IsSepClosure.isGalois
  obtain ⟨M, hM, hyM, _, _⟩ := exists_finite_galois D y
  let e : TameField k D.r →ₐ[LaurentSeries k] M :=
    (tameEmbedding D).codRestrict M.toSubalgebra fun f => by
      rw [← (tameBasis k D.r).sum_repr f, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, tameBasis_apply, map_pow]
      exact M.smul_mem (pow_mem hM _)
  have := henselianLocalRing_powerSeries k
  have := isDiscreteValuationRing_integralClosure k⟦X⟧ (LaurentSeries k) M
  have hye : (⟨y, hyM⟩ : M) ^ p - ⟨y, hyM⟩ = e (toTame k D.r D.a) := Subtype.ext hy
  obtain ⟨h1, σ, hσ, hσN, hσy⟩ :=
    upperRamificationGroup_laurent e D.coprime.1 D.s.pos D.coprime.2 D.order_a hye
  have : IsAlgClosed (IsLocalRing.ResidueField k⟦X⟧) :=
    IsAlgClosed.of_ringEquiv _ _ (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  have hG : ∀ τ : Gal(Ks/LaurentSeries k),
      AlgEquiv.restrictNormalHom M τ ∈ e.fieldRange.fixingSubgroup → τ ∈ D.G₁ := by
    rintro τ hτ ⟨_, f, rfl⟩
    have h2 := congrArg (fun z : M => (z : Ks)) (hτ ⟨e (toTame k D.r f), _, rfl⟩)
    exact (AlgEquiv.restrictNormalHom_apply M τ _).symm.trans h2
  have hy' : ∀ τ : Gal(Ks/LaurentSeries k),
      AlgEquiv.restrictNormalHom M τ ⟨y, hyM⟩ = ⟨y, hyM⟩ ↔ τ y = y := fun τ => by
    rw [Subtype.ext_iff, AlgEquiv.restrictNormalHom_apply]
  rw [← radical_map_maximalIdeal k⟦X⟧ M] at h1 hσ
  refine ⟨fun v hv τ hτ => ?_, ?_⟩
  · have h2 := h1 v hv _ (mem_upperRamificationGroup.1 hτ M inferInstance inferInstance)
    exact ⟨hG τ h2.1, (hy' τ).1 h2.2⟩
  · rw [← map_upperNumbering (A := k⟦X⟧) (L := Ks) M] at hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    exact ⟨τ, hτ, hG τ hσN, fun h => hσy ((hy' τ).2 h)⟩

omit [IsAlgClosed k] [Algebra k⟦X⟧ Ks] [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] in
/-- Let `y^p - y = a(π₁)`. An element of `G` acts trivially on `L_r(a(π))` if all its conjugates fix
`k((π₁))` and `y`. -/
theorem module_eq_one {y : Ks} (hy : y ^ p - y = D.embedding D.a) {τ : Gal(Ks/LaurentSeries k)}
    (hτ : ∀ x : Gal(Ks/LaurentSeries k), x * τ * x⁻¹ ∈ D.G₁ ∧ (x * τ * x⁻¹) y = y) :
    D.module τ = 1 := by
  have : CharP Ks p := charP_extension k Ks p
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have h1 := f.2 ⟨x * τ * x⁻¹, (hτ x).1⟩ x
  have h2 := ArtinSchreier.representation_apply D.ψ (fun σ : D.G₁ => σ.2 ⟨_, D.a, rfl⟩)
    (σ := ⟨x * τ * x⁻¹, (hτ x).1⟩) ⟨y, hy⟩ (i := 0) (by
      rw [Nat.cast_zero, sub_zero]
      exact (hτ x).2) (f.1 x)
  rw [Nat.cast_zero, AddChar.map_zero_eq_one, one_smul] at h2
  rw [Subgroup.subtype_apply, inv_mul_cancel_right] at h1
  exact h1.trans h2

omit [IsAlgClosed k] [Algebra k⟦X⟧ Ks] [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] in
/-- Let `y^p - y = a(π₁)`. If a normal subgroup `N` of `G` contains an element that fixes `k((π₁))`
and moves `y`, it has no nonzero fixed vector in `L_r(a(π))`. -/
theorem eq_zero_of_forall_module_eq {y : Ks} (hy : y ^ p - y = D.embedding D.a)
    {N : Subgroup Gal(Ks/LaurentSeries k)} [hN : N.Normal] {σ : Gal(Ks/LaurentSeries k)}
    (hσ : σ ∈ N) (hσ₁ : σ ∈ D.G₁) (hσy : σ y ≠ y)
    {f : Representation.coindV D.G₁.subtype D.rankOne} (hf : ∀ τ ∈ N, D.module τ f = f) :
    f = 0 := by
  have : CharP Ks p := charP_extension k Ks p
  have hσ' : (σ y) ^ p - σ y = D.embedding D.a := by
    rw [← map_pow, ← map_sub, hy]
    exact hσ₁ ⟨_, D.a, rfl⟩
  obtain ⟨i, hi⟩ := ArtinSchreier.exists_eq_add_natCast ⟨σ y, hσ'⟩ ⟨y, hy⟩
  have hi' : σ y = y - i := eq_sub_of_add_eq hi.symm
  have hi0 : D.ψ i ≠ 1 := addChar_ne_one D.ψ_ne_one fun h => hσy (by
    rw [hi', (CharP.cast_eq_zero_iff Ks p i).2 ((ZMod.natCast_eq_zero_iff _ _).1 h), sub_zero])
  refine Subtype.ext (funext fun x => ?_)
  have h1 := f.2 ⟨σ, hσ₁⟩ x
  have h2 := ArtinSchreier.representation_apply D.ψ (fun σ : D.G₁ => σ.2 ⟨_, D.a, rfl⟩)
    (σ := ⟨σ, hσ₁⟩) ⟨y, hy⟩ (i := i) hi' (f.1 x)
  have h3 : f.1 (x * (x⁻¹ * σ * x)) = f.1 x := congrArg (fun f' => f'.1 x)
    (hf (x⁻¹ * σ * x) (by simpa using hN.conj_mem σ hσ x⁻¹))
  rw [mul_assoc, mul_inv_cancel_left] at h3
  have h4 : D.ψ i • f.1 x = f.1 x := h2.symm.trans (h1.symm.trans h3)
  refine Subtype.ext (funext fun z => ?_)
  have h5 : D.ψ i * (f.1 x).1 z = (f.1 x).1 z := congrFun (congrArg Subtype.val h4) z
  by_contra h6
  exact hi0 ((mul_eq_right₀ h6).1 h5)

omit [IsAlgClosed k] [Algebra k⟦X⟧ Ks] [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] in
/-- An open subgroup of `G` acts trivially on `L_r(a(π))`. -/
theorem exists_isOpen_module_eq_one : ∃ U : Subgroup Gal(Ks/LaurentSeries k),
    IsOpen (U : Set Gal(Ks/LaurentSeries k)) ∧ ∀ h ∈ U, D.module h = 1 := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (LaurentSeries k)
  have : CharP Ks p := charP_extension k Ks p
  obtain ⟨⟨y, hy⟩⟩ := ArtinSchreier.nonempty_root (p := p) (D.embedding D.a)
  obtain ⟨M, hM, hyM, _, _⟩ := exists_finite_galois D y
  refine ⟨M.fixingSubgroup, M.fixingSubgroup_isOpen, fun h hh => module_eq_one D hy fun x => ?_⟩
  have h1 : x * h * x⁻¹ ∈ M.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker] at hh ⊢
    exact (MonoidHom.normal_ker _).conj_mem h hh x
  refine ⟨?_, h1 ⟨y, hyM⟩⟩
  rintro ⟨_, f, rfl⟩
  exact DFunLike.congr_fun (algHom_ext_tameField
    (φ := (x * h * x⁻¹).toAlgHom.comp (tameEmbedding D)) (φ' := tameEmbedding D) (h1 ⟨_, hM⟩))
    (toTame k D.r f)

section Swan

variable {E k Ks : Type u} [Field E] [Field k] [IsAlgClosed k] [Field Ks]
  [Algebra (LaurentSeries k) Ks] [IsSepClosure (LaurentSeries k) Ks] [Algebra k⟦X⟧ Ks]
  [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks] {p : ℕ} [Fact p.Prime] [CharP k p]
  (D : LaurentDatum E k Ks p)

/-- `L_r(a(π))` as a representation of the Galois group of `k((π))` with its upper numbering. -/
def laurentModule : Representation E (laurentGaloisGroup k Ks p).G
    (Representation.coindV D.G₁.subtype D.rankOne) := D.module

/-- The Galois group of `k((π))` acts on `L_r(a(π))` through a finite quotient. -/
theorem isSmoothOnWildInertia_laurentModule :
    (laurentGaloisGroup k Ks p).IsSmoothOnWildInertia
      (V := Representation.coindV D.G₁.subtype D.rankOne) (MonoidHom.id _) (laurentModule D) := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_module_eq_one D
  exact ⟨U, hU, fun g _ hg => h g hg⟩

/-- The Swan conductor of `L_r(a(π))` is the pole order `s` of `a`. -/
theorem swanConductor_laurentModule (hE : ((laurentGaloisGroup k Ks p).p : E) ≠ 0) :
    (laurentGaloisGroup k Ks p).swanConductor (V := Representation.coindV D.G₁.subtype D.rankOne)
      (MonoidHom.id _) (laurentModule D) hE (isSmoothOnWildInertia_laurentModule D) = D.s := by
  have : IsSepClosed Ks := IsSepClosure.sep_closed (LaurentSeries k)
  have : CharP Ks p := charP_extension k Ks p
  obtain ⟨⟨y, hy⟩⟩ := ArtinSchreier.nonempty_root (p := p) (D.embedding D.a)
  obtain ⟨h1, σ, hσ, hσ₁, hσy⟩ := upperNumbering_laurent D hy
  have hr : (0 : ℝ) < D.r := Nat.cast_pos.2 D.r.pos
  rw [swanConductor_eq_of_pure (v₀ := D.s / D.r) _ hE _ (fun v hv g hg => ?_) (fun w hw => ?_)
    (by positivity), finrank_module, div_mul_cancel₀ _ hr.ne']
  · exact module_eq_one D hy fun x => h1 v hv _
      ((normal_upperNumbering (A := k⟦X⟧) (K := LaurentSeries k) (L := Ks) v).conj_mem g hg x)
  · have := normal_upperNumbering (A := k⟦X⟧) (K := LaurentSeries k) (L := Ks) (D.s / D.r)
    exact eq_zero_of_forall_module_eq D hy hσ hσ₁ hσy hw

end Swan

end ComplementaryLemmas.LocalGalois
