import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.TwoLattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FieldTriples

/-!
# Nested lattices over a field

## Main definitions

* `LanglandsStatement.RelativeDet.inclusionMap`: the exterior algebra of a smaller lattice in that
  of a larger one.

## Main results

* `LanglandsStatement.RelativeDet.carries_mul`
* `LanglandsStatement.RelativeDet.classOf_mul_eq_of_isComposite`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

/-- The exterior algebra of the zero module is the ring. -/
theorem exists_eq_algebraMap {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (x : ExteriorAlgebra R M) : ∃ c, algebraMap R _ c = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => exact ⟨c, rfl⟩
  | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro ha hb
    exact ⟨a * b, map_mul _ a b⟩
  | add a b ha hb =>
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro ha hb
    exact ⟨a + b, map_add _ a b⟩

variable {F A V : Type u} [Field F] [CommRing A] [Algebra F A] {J : Ideal A} [AddCommGroup V]
  [Module A V] [Module F V] [IsScalarTower F A V] {Λ₀ Λ₁ K : Submodule A V}

theorem isLattice_submoduleOf_self (Λ : Submodule A V) : IsLattice F J (Λ.submoduleOf Λ) := by
  rw [Submodule.submoduleOf_self]
  exact ⟨inferInstance, inferInstance, 0, le_top⟩

theorem finrank_quotient_self (Λ : Submodule A V) : Module.finrank F (Λ ⧸ Λ.submoduleOf Λ) = 0 := by
  rw [Submodule.submoduleOf_self]
  exact Module.finrank_zero_of_subsingleton

theorem zeroEquiv_symm_apply {M : Type u} [AddCommGroup M] [Module F M] (c : F) :
    ((exteriorPower.zeroEquiv F M).symm c : ExteriorAlgebra F M) = algebraMap F _ c := by
  rw [← mul_one c, ← smul_eq_mul, map_smul,
    ← exteriorPower.zeroEquiv_ιMulti (R := F) (M := M) Fin.elim0, LinearEquiv.symm_apply_apply,
    exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
  exact congrArg (c • ·)
    ((exteriorPower.ιMulti_apply_coe ..).trans (ExteriorAlgebra.ιMulti_zero_apply _))

theorem isLattice_submoduleOf_of_le {Λ : Submodule A V} (h : Λ₀ ≤ Λ)
    (l : IsLattice F J (K.submoduleOf Λ)) : IsLattice F J (K.submoduleOf Λ₀) := by
  obtain ⟨_, -, n, hn⟩ := l
  let q : (Λ₀ ⧸ K.submoduleOf Λ₀) →ₗ[F] Λ ⧸ K.submoduleOf Λ := LinearMap.restrictScalars F
    (Submodule.mapQ (K.submoduleOf Λ₀) (K.submoduleOf Λ) (Submodule.inclusion h) fun _ hv => hv)
  refine ⟨.of_injective q ((injective_iff_map_eq_zero q).2 fun v hv => ?_), inferInstance, n,
    Submodule.smul_le.2 fun r hr v _ => ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((Submodule.Quotient.mk_eq_zero (K.submoduleOf Λ)).1 hv)
  · exact hn (Submodule.smul_mem_smul hr (Submodule.mem_top (x := (⟨v, h v.2⟩ : Λ))))

variable (F) in
/-- The map of exterior algebras of two submodules, one in the other. -/
abbrev inclusionMap (h : Λ₀ ≤ Λ₁) : ExteriorAlgebra F Λ₀ →ₐ[F] ExteriorAlgebra F Λ₁ :=
  ExteriorAlgebra.map (LinearMap.restrictScalars F (Submodule.inclusion h))

theorem carries_mul {M : Submodule A V} (h₀ : M ≤ Λ₀) (h₁ : M ≤ Λ₁) (h : K ≤ M)
    {l₀ : IsLattice F J (M.submoduleOf Λ₀)} {l₁ : IsLattice F J (M.submoduleOf Λ₁)}
    {k₀ : IsLattice F J (K.submoduleOf Λ₀)} {k₁ : IsLattice F J (K.submoduleOf Λ₁)}
    {ω : relativeDetLine F J (equalPairs Λ₀ Λ₁)} {x y u}
    (hxy : Carries ω.1 (common h₀ h₁ l₀ l₁) x y)
    (hu : classOf (K.submoduleOf M) u ∈ determinant F (M ⧸ K.submoduleOf M)) :
    Carries ω.1 (common (h.trans h₀) (h.trans h₁) k₀ k₁) (x * inclusionMap F h₀ u)
      (y * inclusionMap F h₁ u) := by
  let s : M ≃ₗ[A] (common h₀ h₁ l₀ l₁).pairs :=
    { toFun := fun v => ⟨(⟨v, h₀ v.2⟩, ⟨v, h₁ v.2⟩), rfl, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨p.1.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext p.2.1)) }
  have := hxy.mul eq_zero_of_snd ω.2 (L' := common (h.trans h₀) (h.trans h₁) k₀ k₁)
    (inf_le_inf_left _ (Submodule.comap_mono h)) (classOf_equiv_mem s ?_ hu)
  · rwa [map_map, map_map] at this
  · ext ⟨p, hp⟩
    constructor
    · rintro ⟨v, hv, e⟩
      rw [← e]
      exact ⟨rfl, hv⟩
    · exact fun h => ⟨⟨p.1, hp.2⟩, h.2, s.apply_symm_apply ⟨p, hp⟩⟩

theorem one_mem_determinant {M : Type u} [AddCommGroup M] [Module F M] [Subsingleton M] :
    1 ∈ determinant F M := fun v => by
  rw [Subsingleton.elim v 0, map_zero, zero_mul]

theorem subsingleton_quotient_self (Λ : Submodule A V) : Subsingleton (Λ ⧸ Λ.submoduleOf Λ) := by
  rw [Submodule.submoduleOf_self]
  infer_instance

theorem exists_carries_one (h : Λ₀ ≤ Λ₁) (l : IsLattice F J (Λ₀.submoduleOf Λ₁))
    (ω : Family F J (equalPairs Λ₀ Λ₁)) :
    ∃ y, Carries ω (common le_rfl h (isLattice_submoduleOf_self Λ₀) l) 1 y := by
  have _ := subsingleton_quotient_self Λ₀
  refine Carries.exists_right ω ((classOf_mem_congr (map_fst_diagonalPairs h)).2 ?_)
  rw [map_one]
  exact one_mem_determinant

theorem exists_carries_algebraMap (h : Λ₁ ≤ Λ₀) (l : IsLattice F J (Λ₁.submoduleOf Λ₀))
    (ω : Family F J (equalPairs Λ₀ Λ₁)) {x}
    (hx : classOf (Λ₁.submoduleOf Λ₀) x ∈ determinant F (Λ₀ ⧸ Λ₁.submoduleOf Λ₀)) :
    ∃ c, Carries ω (common h le_rfl l (isLattice_submoduleOf_self Λ₁)) x (algebraMap F _ c) := by
  have _ := subsingleton_quotient_self Λ₁
  refine (Carries.exists_right (L := common h le_rfl l (isLattice_submoduleOf_self Λ₁)) ω
    ((classOf_mem_congr (map_fst_diagonalPairs le_rfl)).2 hx)).elim fun y hy => ?_
  obtain ⟨c, hc⟩ := exists_eq_algebraMap (classOf (Λ₁.submoduleOf Λ₁) y)
  refine ⟨c, hy.congr_right ((classOf_congr (map_snd_diagonalPairs h)).2 ?_)⟩
  rw [AlgHom.commutes, hc]

theorem isLattice_inf_submoduleOf {Λ : Submodule A V} (l₀ : IsLattice F J (Λ₀.submoduleOf Λ))
    (l₁ : IsLattice F J (Λ₁.submoduleOf Λ)) : IsLattice F J ((Λ₀ ⊓ Λ₁).submoduleOf Λ) := by
  rw [show (Λ₀ ⊓ Λ₁).submoduleOf Λ = Λ₀.submoduleOf Λ ⊓ Λ₁.submoduleOf Λ from rfl]
  exact isLattice_inf l₀ l₁

/-- Over a field the nonzero elements of the relative determinant give injective maps. -/
theorem eq_of_carries {L : CommonLattice F J (equalPairs Λ₀ Λ₁)}
    {ω : relativeDetLine F J (equalPairs Λ₀ Λ₁)} (hω : ω ≠ 0) {x x' y} (h : Carries ω.1 L x y)
    (h' : Carries ω.1 L x' y) : classOf L.left x = classOf L.left x' := by
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z : determinant F (Λ₀ ⧸ L.left), z = ⟨_, h.1⟩ - ⟨_, h'.1⟩ := ⟨_, rfl⟩
  have h0 : ω.1 L z = 0 := by
    rw [hz, map_sub, sub_eq_zero]
    exact Subtype.ext (h.2.trans h'.2.symm)
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff F z.1).1 fun e =>
    hne (congrArg Subtype.val (sub_eq_zero.1 (hz.symm.trans (Subtype.ext e)))))
  refine hω ((bijective_valueAt eq_zero_of_fst eq_zero_of_snd (exists_common_le eq_zero_of_fst
    eq_zero_of_snd) L).1 (LinearMap.ext fun w => (smul_eq_zero_iff_right hf).1 ?_))
  exact (map_smul (ω.1 L) _ w).symm.trans ((congrArg (ω.1 L) (apply_smul_comm f z w)).trans
    ((map_smul (ω.1 L) _ z).trans ((congrArg _ h0).trans (smul_zero _))))

theorem inclusionMap_self (Λ : Submodule A V) (x : ExteriorAlgebra F Λ) :
    inclusionMap F (le_refl Λ) x = x :=
  AlgHom.congr_fun ExteriorAlgebra.map_id x

theorem classOf_mul_eq_of_isComposite {Λ : Submodule A V} {h₀ : Λ₀ ≤ Λ} {h₁ : Λ₁ ≤ Λ} {k₀ : K ≤ Λ₀}
    {k₁ : K ≤ Λ₁} {l₀ : IsLattice F J (Λ₀.submoduleOf Λ)} {l₁ : IsLattice F J (Λ₁.submoduleOf Λ)}
    (k : IsLattice F J (K.submoduleOf Λ)) {i₀ : IsLattice F J (K.submoduleOf Λ₀)}
    {i₁ : IsLattice F J (K.submoduleOf Λ₁)}
    {γ : relativeDetLine F J (equalPairs Λ₀ Λ) ⊗[F] relativeDetLine F J (equalPairs Λ Λ₁) ≃ₗ[F]
      relativeDetLine F J (equalPairs Λ₀ Λ₁)} (hγ : IsComposite γ) {ω₀ ω₁ a b u v} (hω : ω₁ ≠ 0)
    (ha : Carries ω₀.1 (common le_rfl h₀ (isLattice_submoduleOf_self Λ₀) l₀) 1 a)
    (hb : Carries ω₁.1 (common h₁ le_rfl l₁ (isLattice_submoduleOf_self Λ₁)) b 1)
    (huv : Carries (γ (ω₀ ⊗ₜ ω₁)).1 (common k₀ k₁ i₀ i₁) u v) :
    classOf (K.submoduleOf Λ) (a * inclusionMap F h₀ u) =
      classOf (K.submoduleOf Λ) (b * inclusionMap F h₁ v) := by
  have t := isTriple_common k₀ (k₀.trans h₀) k₁ i₀ k i₁
  have m₀ := carries_mul le_rfl h₀ k₀ (k₀ := i₀) (k₁ := k) ha
    ((classOf_mem_congr (map_fst_diagonalPairs k₁)).1 huv.1)
  have m₁ := carries_mul h₁ le_rfl k₁ (k₀ := k) (k₁ := i₁) hb
    ((classOf_mem_congr (map_snd_diagonalPairs k₀)).1 huv.right_mem)
  rw [inclusionMap_self, one_mul] at m₀ m₁
  refine (Carries.exists_right ω₁.1 ((classOf_mem_congr t.middle_eq).1 m₀.right_mem)).elim
    fun w hw => ?_
  have := hγ.composesAt_of_field eq_zero_of_fst eq_zero_of_snd eq_zero_of_fst eq_zero_of_snd
    eq_zero_of_fst eq_zero_of_snd t _ _ _ _ _ m₀ hw
  have h1 := hw.congr_right ((classOf_congr t.right_eq).1 (this.unique huv))
  have h2 := eq_of_carries hω h1 m₁
  have e := map_fst_diagonalPairs (Λ₀ := Λ) k₁
  exact (classOf_congr e).1 h2

theorem apply_eq_of_carries {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module F N₀]
    [IsScalarTower F A N₀] [AddCommGroup N₁] [Module A N₁] [Module F N₁] [IsScalarTower F A N₁]
    {Γ : Submodule A (N₀ × N₁)} {L : CommonLattice F J Γ} {ω ω' : Family F J Γ}
    (h : ∀ x y, Carries ω L x y → Carries ω' L x y) : ω L = ω' L := by
  refine LinearMap.ext fun ⟨z, hz⟩ => Subtype.ext ?_
  obtain ⟨x, rfl⟩ := surjective_classOf L.left z
  obtain ⟨y, hy⟩ := Carries.exists_right ω hz
  exact hy.2.trans (h x y hy).2.symm

end LanglandsStatement.RelativeDet
