import Canon.AlgebraicGeometry.Brauer.Basic
import Mathlib.FieldTheory.Galois.Infinite

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency.types false in
/-- On the empty scheme the empty sieve covers every étale `∅`-scheme. -/
theorem bot_mem_smallEtaleTopology_empty (U : (∅ : Scheme.{u}).Etale) :
    ⊥ ∈ (∅ : Scheme.{u}).smallEtaleTopology U := by
  rw [smallEtaleTopology, smallGrothendieckTopology_eq_toGrothendieck_smallPretopology _ le_rfl]
  refine (mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) U ⊥).2 fun x => ?_
  exact IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme.{u})) (U.hom x)

/-- Every abelian étale sheaf on the empty scheme is zero. -/
theorem isZero_sheaf_empty
    (F : Sheaf (∅ : Scheme.{u}).smallEtaleTopology AddCommGrpCat.{u}) : IsZero F :=
  IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) F
    (Functor.isZero _ fun U =>
      (Sheaf.isTerminalOfBotCover F U.unop (bot_mem_smallEtaleTopology_empty U.unop)).isZero)

/-- On the empty scheme every sheaf of `𝒪`-modules is an étale line bundle (empty covering).
Catalogue: nt-def-tale-line-bundle. -/
theorem isEtaleLineBundle_of_empty
    (M : SheafOfModules.{u} (∅ : Scheme.{u}).etaleStructureSheaf) :
    (∅ : Scheme.{u}).IsEtaleLineBundle M :=
  ⟨PEmpty, PEmpty.elim, fun Y => GrothendieckTopology.superset_covering _ bot_le
    (bot_mem_smallEtaleTopology_empty Y), fun i => i.elim⟩

/-- The structure sheaf `𝒪_{X_ét}` is an étale line bundle (trivialised on `X` itself).
Catalogue: nt-def-tale-line-bundle. -/
theorem isEtaleLineBundle_unit (X : Scheme.{u}) :
    X.IsEtaleLineBundle (SheafOfModules.unit X.etaleStructureSheaf) :=
  ⟨PUnit, fun _ => Etale.mk (𝟙 X), fun Y => GrothendieckTopology.superset_covering _
    (fun Z _ _ => ⟨PUnit.unit, ⟨MorphismProperty.Over.homMk Z.hom (Category.comp_id _)⟩⟩)
    (GrothendieckTopology.top_mem _ Y), fun _ => ⟨Iso.refl _⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a nonempty étale `X`-scheme `U` the ring `𝒪_{X_ét}(U)` is nonzero: the sheafification
unit is locally injective, and `Γ(V, 𝒪_V) ≠ 0` on every nonempty member `V` of a covering.
Catalogue: nt-def-tale-line-bundle. -/
theorem etaleStructureSheaf_one_ne_zero {X : Scheme.{u}} (U : X.Etale) [Nonempty U.left] :
    (1 : X.etaleStructureSheaf.obj.obj (op U)) ≠ 0 := by
  intro h
  have h' : (toSheafify X.smallEtaleTopology X.etaleStructureRingPresheaf).app (op U) 1 =
      (toSheafify X.smallEtaleTopology X.etaleStructureRingPresheaf).app (op U) 0 := by
    rw [map_one, map_zero]
    exact h
  have hS := Presheaf.equalizerSieve_mem X.smallEtaleTopology _ _ _ h'
  rw [smallEtaleTopology, smallGrothendieckTopology_eq_toGrothendieck_smallPretopology _ le_rfl]
    at hS
  obtain ⟨x⟩ := ‹Nonempty U.left›
  obtain ⟨Y, f, y, hf, -, -⟩ :=
    (mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) U _).1 hS x
  have : Nonempty (⊤ : Y.left.Opens) := ⟨⟨y, trivial⟩⟩
  simp only [Presheaf.equalizerSieve_apply, map_one, map_zero] at hf
  exact one_ne_zero (α := Γ(Y.left, ⊤)) hf

set_option backward.isDefEq.respectTransparency.types false in
/-- Exclusion: on `Spec k`, `k` a field, the zero sheaf of `𝒪`-modules is not an étale line
bundle. A covering of the nonempty `Spec k` has a nonempty member `Uᵢ`, and `0|_{Uᵢ} ≅ 𝒪|_{Uᵢ}`
would force `𝒪_{X_ét}(Uᵢ) = 0`.
Catalogue: nt-def-tale-line-bundle. -/
theorem not_isEtaleLineBundle_of_isZero (k : Type u) [Field k]
    (M : SheafOfModules.{u} (Spec (.of k)).etaleStructureSheaf) (hM : IsZero M) :
    ¬ (Spec (.of k)).IsEtaleLineBundle M := by
  rintro ⟨I, U, hU, e⟩
  obtain ⟨x⟩ : Nonempty (Spec (.of k)) := inferInstance
  have hcov := hU (Etale.mk (𝟙 _))
  rw [smallEtaleTopology, smallGrothendieckTopology_eq_toGrothendieck_smallPretopology _ le_rfl]
    at hcov
  obtain ⟨Y, f, y, ⟨i, ⟨g⟩⟩, -, -⟩ :=
    (mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) _ _).1 hcov x
  have : Nonempty (U i).left := ⟨g.left y⟩
  obtain ⟨e⟩ := e i
  have h0 : 𝟙 M = 0 := hM.eq_of_src _ _
  let T : Over (U i) := Over.mk (𝟙 (U i))
  let o : (Spec (.of k)).etaleStructureSheaf.obj.obj (op (U i)) := 1
  have key : (e.inv.val.app (op T)) o = 0 := by
    have := congrArg (fun φ : M ⟶ M => φ.val.app (op (U i)) ((e.inv.val.app (op T)) o)) h0
    simp only [SheafOfModules.id_val, PresheafOfModules.id_app] at this
    exact this.trans rfl
  apply etaleStructureSheaf_one_ne_zero (U i)
  have h2 := congrArg (fun φ => φ.val.app (op T) o) e.inv_hom_id
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, SheafOfModules.id_val,
    PresheafOfModules.id_app] at h2
  rw [ConcreteCategory.comp_apply, key, map_zero, ConcreteCategory.id_apply] at h2
  exact h2.symm

/-- The Brauer group of the empty scheme is zero.
Catalogue: nt-def-cohomological-brauer-group. -/
theorem isZero_brauerGroup_empty : IsZero (∅ : Scheme.{u}).brauerGroup :=
  (etaleCohomology _ 2).map_isZero (isZero_sheaf_empty _)

/-- The coefficient presheaf of `Br` has trivial sections over `Spec 𝔽₂` (`𝔽₂^× = 1`), so it is
`𝔾_m`, not the additive group `𝔾_a` (whose sections there are `𝔽₂`).
Catalogue: nt-def-cohomological-brauer-group. -/
theorem subsingleton_etaleUnitsPresheaf_zmod_two :
    Subsingleton ((Spec (.of (ZMod 2))).etaleUnitsPresheaf.obj
      (op (Etale.mk (𝟙 (Spec (.of (ZMod 2))))))) := by
  change Subsingleton (Additive (Γ(Spec (.of (ZMod 2)), ⊤))ˣ)
  have : Subsingleton (ZMod 2)ˣ := ⟨fun a b => Units.ext <| by
    have ha := a.ne_zero
    have hb := b.ne_zero
    revert ha hb
    generalize (a : ZMod 2) = x
    generalize (b : ZMod 2) = y
    revert x y
    decide⟩
  exact (Additive.toMul.trans (Units.mapEquiv
    (Scheme.ΓSpecIso (.of (ZMod 2))).commRingCatIsoToRingEquiv.toMulEquiv).toEquiv).subsingleton

/-- The coefficient presheaf of `Br` has nonzero sections over `Spec 𝔽₃`: they are
`𝔽₃^× = {1, 2}`, so it is not the zero presheaf.
Catalogue: nt-def-cohomological-brauer-group. -/
theorem nontrivial_etaleUnitsPresheaf_zmod_three :
    Nontrivial ((Spec (.of (ZMod 3))).etaleUnitsPresheaf.obj
      (op (Etale.mk (𝟙 (Spec (.of (ZMod 3))))))) := by
  change Nontrivial (Additive (Γ(Spec (.of (ZMod 3)), ⊤))ˣ)
  have : Nontrivial (ZMod 3)ˣ := ⟨⟨1, -1, by decide⟩⟩
  exact (Additive.toMul.trans (Units.mapEquiv
    (Scheme.ΓSpecIso (.of (ZMod 3))).commRingCatIsoToRingEquiv.toMulEquiv).toEquiv).nontrivial

end AlgebraicGeometry.Scheme

namespace GaloisCohomology

/-- Over a separably closed field `H¹(κ, ℚ/ℤ) = 0`: the Galois group `Gal(κˢ/κ)` is trivial.
Catalogue: nt-con-residue-map-gersten-bloch-ogus-complex. -/
theorem subsingleton_H1RatModInt_of_isSepClosed (κ : Type u) [Field κ] [IsSepClosed κ] :
    Subsingleton (H1RatModInt κ) := by
  have hσ : ∀ σ : SeparableClosure κ ≃ₐ[κ] SeparableClosure κ, σ = 1 := fun σ => by
    ext x
    obtain ⟨c, rfl⟩ := IsSepClosed.algebraMap_surjective (k := κ) (K := SeparableClosure κ) x
    simp only [AlgEquiv.commutes, SubalgebraClass.coe_algebraMap]
  have : Subsingleton (continuousCharacters κ) :=
    ⟨fun a b => Subtype.ext <| MonoidHom.ext fun σ => by rw [hσ σ, map_one, map_one]⟩
  exact ⟨fun a b => Additive.toMul.injective (Subsingleton.elim _ _)⟩

open Polynomial in
/-- `𝔽₂` has a nontrivial continuous character: the character of `𝔽₄/𝔽₂`, sending `σ` to `1/2`
when `σ` moves a root `α` of `X² + X + 1`; its kernel contains the open subgroup fixing
`𝔽₂(α)`.
Catalogue: nt-con-residue-map-gersten-bloch-ogus-complex. -/
theorem continuousCharacters_zmod_two_ne_bot : continuousCharacters (ZMod 2) ≠ ⊥ := by
  classical
  set K := SeparableClosure (ZMod 2)
  have h2 : (2 : K) = 0 := by
    have := congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 from rfl)
    rwa [map_ofNat, map_zero] at this
  obtain ⟨α, hα⟩ : ∃ α : K, α ^ 2 + α + 1 = 0 := by
    have hdeg : (X ^ 2 + X + 1 : K[X]).degree ≠ 0 := by
      rw [show (X ^ 2 + X + 1 : K[X]).degree = 2 by compute_degree!]
      decide
    have hsep : (X ^ 2 + X + 1 : K[X]).Separable := by
      have hd : derivative (X ^ 2 + X + 1 : K[X]) = 1 := by
        simp only [derivative_add, derivative_X_pow_succ, Nat.cast_one, one_add_one_eq_two, h2,
          map_zero, pow_one, zero_mul, derivative_X, zero_add, derivative_one, add_zero]
      rw [Polynomial.separable_def, hd]
      exact isCoprime_one_right
    obtain ⟨α, hα⟩ := IsSepClosed.exists_root _ hdeg hsep
    exact ⟨α, by simpa only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] using hα⟩
  have hnot : α ∉ (⊥ : IntermediateField (ZMod 2) K) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨c, rfl⟩
    have hc : c ^ 2 + c + 1 = 0 := (algebraMap (ZMod 2) K).injective <| by
      rw [map_add, map_add, map_pow, map_one, map_zero]
      exact hα
    have key : ∀ c : ZMod 2, c ^ 2 + c + 1 ≠ 0 := by decide
    exact key c hc
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ZMod 2] K, σ α ≠ α := by
    by_contra h
    push Not at h
    exact hnot ((InfiniteGalois.mem_bot_iff_fixed α).2 h)
  have hroot : ∀ τ : K ≃ₐ[ZMod 2] K, τ α = α ∨ τ α = α + 1 := by
    intro τ
    have hτ : τ α ^ 2 + τ α + 1 = 0 := by
      have := congrArg τ hα
      rwa [map_add, map_add, map_pow, map_one, map_zero] at this
    have : (τ α - α) * (τ α - (α + 1)) = 0 := by
      linear_combination hτ + hα - (τ α + α * τ α + 1) * h2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have hne : α + 1 ≠ α := by
    intro h
    exact one_ne_zero (by linear_combination h)
  have hadd : α + 1 + 1 = α := by linear_combination h2
  let q : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk (1 / 2 : ℚ)
  have hq : q + q = 0 := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hq0 : q ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    rintro ⟨n, hn⟩
    have : (n : ℚ) = 1 / 2 := by simpa only [one_div, zsmul_eq_mul, mul_one] using hn
    have h1 : (2 * n : ℚ) = 1 := by rw [this]; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h1
    omega
  let χ : (K ≃ₐ[ZMod 2] K) →* Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    { toFun := fun τ => if τ α = α then 1 else Multiplicative.ofAdd q
      map_one' := by simp only [AlgEquiv.one_apply, ↓reduceIte]
      map_mul' := fun τ ρ => by
        have hρ1 : τ (α + 1) = τ α + 1 := by rw [map_add, map_one]
        simp only [AlgEquiv.mul_apply]
        rcases hroot ρ with h | h <;> rcases hroot τ with h' | h'
        · simp only [h, h', ↓reduceIte, mul_one]
        · simp only [h, h', hne, ↓reduceIte, mul_one]
        · simp only [h, hρ1, h', hne, ↓reduceIte, one_mul]
        · simp only [h, hρ1, h', hadd, ↓reduceIte, hne, ← ofAdd_add, hq, ofAdd_zero] }
  have hmem : χ ∈ continuousCharacters (ZMod 2) := by
    have : FiniteDimensional (ZMod 2) (IntermediateField.adjoin (ZMod 2) {α}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin (ZMod 2) {α}).fixingSubgroup)
      (fun τ hτ => ?_) (IntermediateField.fixingSubgroup_isOpen _)
    have : τ α = α :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ α
        (IntermediateField.mem_adjoin_simple_self _ _)
    simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, this, ↓reduceIte, χ]
  intro h
  rw [h, Subgroup.mem_bot] at hmem
  have := congrArg (fun φ : (K ≃ₐ[ZMod 2] K) →* _ => φ σ) hmem
  simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, hσ, if_false, MonoidHom.one_apply] at this
  exact hq0 (by simpa only [ofAdd_eq_one] using this)

/-- `H¹(𝔽₂, ℚ/ℤ) ≠ 0`: it contains the class of the character of `𝔽₄/𝔽₂`.
Catalogue: nt-con-residue-map-gersten-bloch-ogus-complex. -/
theorem nontrivial_H1RatModInt_zmod_two : Nontrivial (H1RatModInt (ZMod 2)) := by
  obtain ⟨χ, hχ⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 continuousCharacters_zmod_two_ne_bot
  exact ⟨⟨Additive.ofMul χ, 0, fun h => hχ (Additive.ofMul.injective h)⟩⟩

end GaloisCohomology

