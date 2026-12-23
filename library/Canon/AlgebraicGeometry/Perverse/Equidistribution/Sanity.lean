import Canon.AlgebraicGeometry.Perverse.Equidistribution
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Instances.ZMod

universe u

open CategoryTheory AlgebraicGeometry

namespace MonoidHom

/-- For the identity degree on `ℤ`, `G_i` is the single class of `i`.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
theorem conjClassesOfDegree_id (i : ℤ) :
    (MonoidHom.id (Multiplicative ℤ)).conjClassesOfDegree i =
      {ConjClasses.mk (Multiplicative.ofAdd i)} := by
  simp only [conjClassesOfDegree, MonoidHom.coe_id, Set.preimage_id_eq, id_eq,
    Set.image_singleton]

/-- Conjugacy classes of different degrees are different: `G_i ∩ G_j = ∅` for `i ≠ j`.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
theorem disjoint_conjClassesOfDegree {G : Type*} [Group G] (deg : G →* Multiplicative ℤ) {i j : ℤ}
    (hij : i ≠ j) : Disjoint (deg.conjClassesOfDegree i) (deg.conjClassesOfDegree j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, rfl⟩ ⟨h, hh, hgh⟩
  have hdeg := isConj_iff_eq.mp (deg.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hgh))
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hg hh
  exact hij (Multiplicative.ofAdd.injective (hg.symm.trans (hdeg.symm.trans hh)))

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] {P : Type*} [Group P]

/-- Deligne's degree `W(X₀, x) → ℤ` is itself a morphism of extensions to `0 → 1 → ℤ → ℤ → 0`
(geometric Frobenius of degree `1` on both sides).
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
theorem exists_weilMonodromy_weilDegree (ρ : P →* Gal(Ω/K)) :
    ∃ W : ρ.WeilMonodromy (Multiplicative ℤ), W.toHom = ρ.weilDegree :=
  ⟨⟨MonoidHom.id _, Function.surjective_id, ρ.weilDegree, MonoidHom.id_comp _⟩, rfl⟩

/-- A morphism of extensions sends the geometric fundamental group `π₁(X, x) = ker ρ` into
`G° = ker deg`.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
theorem WeilMonodromy.deg_toHom_eq_one {ρ : P →* Gal(Ω/K)} {G : Type*} [Group G]
    (W : ρ.WeilMonodromy G) (g : ρ.weilGroup) (hg : ρ g = 1) : W.deg (W.toHom g) = 1 := by
  rw [← MonoidHom.comp_apply, W.deg_comp]
  have h1 : ρ.subgroupComap (zpowersHom Gal(Ω/K) (FiniteField.geomFrobenius K Ω)).range g = 1 :=
    Subtype.ext hg
  simp only [MonoidHom.weilDegree]
  exact (MonoidHom.comp_apply _ _ g).trans ((congrArg _ h1).trans (map_one _))

/-- Deligne's normalisation: for `X₀ = Spec F_q` (`ρ = id`), every morphism of extensions sends the
geometric Frobenius `F` to an element of degree `1` in `G`.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
theorem WeilMonodromy.deg_toHom_geomFrobenius {G : Type*} [Group G]
    (W : (MonoidHom.id Gal(Ω/K)).WeilMonodromy G)
    (hF : FiniteField.geomFrobenius K Ω ∈ (MonoidHom.id Gal(Ω/K)).weilGroup) :
    W.deg (W.toHom ⟨FiniteField.geomFrobenius K Ω, hF⟩) = Multiplicative.ofAdd 1 := by
  have h1 : (MonoidHom.id Gal(Ω/K)).weilDegree ⟨FiniteField.geomFrobenius K Ω, hF⟩ =
      Multiplicative.ofAdd 1 := by
    simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_eq]
    apply Subtype.ext
    change FiniteField.geomFrobenius K Ω =
      zpowersHom Gal(Ω/K) (FiniteField.geomFrobenius K Ω) (Multiplicative.ofAdd 1)
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  exact (DFunLike.congr_fun W.deg_comp _).trans h1

open FiniteField in
/-- Deligne's degree on `W(F̄₂/F₂) = ⟨F⟩` takes `F ^ n` to `n`, so it is surjective. -/
theorem surjective_weilDegree_id_F2 :
    Function.Surjective
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree := by
  have hF : geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ∈
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilGroup :=
    ⟨Multiplicative.ofAdd 1, by
      simp only [zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one, MonoidHom.id_apply]⟩
  have h1 : (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree
      ⟨geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)), hF⟩ = Multiplicative.ofAdd 1 := by
    simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_eq]
    apply Subtype.ext
    change geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) =
      zpowersHom Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
        (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))) (Multiplicative.ofAdd 1)
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one]
  intro n
  refine ⟨⟨geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)), hF⟩ ^ Multiplicative.toAdd n, ?_⟩
  rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- For `X₀ = Spec F₂` (`P = π₁(X₀) = Gal(F̄₂/F₂)`, `ρ = id`): the identity morphism of the
extension `0 → 1 → W(F̄₂/F₂) → ℤ → 0` to itself, `G = W(F̄₂/F₂) = ⟨F⟩` with Deligne's degree
(`π₁(X, x) = 1`, so `G° = 1`).
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
noncomputable def WeilMonodromy.specF2 :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).WeilMonodromy
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilGroup where
  deg := (MonoidHom.id _).weilDegree
  surjective_deg := surjective_weilDegree_id_F2
  toHom := MonoidHom.id _
  deg_comp := MonoidHom.comp_id _

/-- `P = Gal(F̄₂/F₂) × ZMod 2` with `ρ = fst` (so `π₁(X, x) = ker ρ ≅ ZMod 2`) to
`G = ℤ × ZMod 2` with `deg = fst` (`G° ≅ ZMod 2`): `φ (σ, a) = (deg σ, a)`. `π₁(X, x)` maps
isomorphically onto `G°`, and `φ` is not the identity.
Catalogue: rt-con-setup-equidistribution-arithmetic-geometric-fundamental-grou. -/
noncomputable def WeilMonodromy.specF2ZMod2 :
    (MonoidHom.fst Gal(AlgebraicClosure (ZMod 2)/ZMod 2) (Multiplicative (ZMod 2))).WeilMonodromy
      (Multiplicative ℤ × Multiplicative (ZMod 2)) :=
  let ρ := MonoidHom.fst Gal(AlgebraicClosure (ZMod 2)/ZMod 2) (Multiplicative (ZMod 2))
  { deg := MonoidHom.fst _ _
    surjective_deg := Prod.fst_surjective
    toHom := ρ.weilDegree.prod ((MonoidHom.snd Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
      (Multiplicative (ZMod 2))).comp ρ.weilGroup.subtype)
    deg_comp := MonoidHom.fst_comp_prod _ _ }

end MonoidHom

namespace EquidistributionDatum

/-- The data (2.1.1) exist for `G = Γ = ℤ` (discrete, `G° = 1`), `q = 2`, `S = ℕ`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem nonempty_int : Nonempty (EquidistributionDatum.{0, 0} (Multiplicative ℤ)) :=
  ⟨{ deg := MonoidHom.id _
     surjective_deg := Function.surjective_id
     isOpen_ker := isOpen_discrete _
     isCompact_ker := Set.Subsingleton.isCompact fun _ ha _ hb =>
       (MonoidHom.mem_ker.mp ha).trans (MonoidHom.mem_ker.mp hb).symm
     q := 2
     one_lt_q := one_lt_two
     S := ℕ
     countable_S := inferInstance
     infinite_S := inferInstance
     x := fun n => ConjClasses.mk (Multiplicative.ofAdd ((n : ℤ) + 1)) }⟩

/-- The data (2.1.1) on `G = ℤ × ZMod 2` (discrete), `deg = fst`: `G° = 0 × ZMod 2` is compact,
open and not trivial; `q = 2`, `S = ℕ`, `x_n` the class of `(n + 1, 1)`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
noncomputable def prodZMod2 :
    EquidistributionDatum.{0, 0} (Multiplicative ℤ × Multiplicative (ZMod 2)) where
  deg := MonoidHom.fst _ _
  surjective_deg := Prod.fst_surjective
  isOpen_ker := isOpen_discrete _
  isCompact_ker := by
    refine ((Set.finite_range fun a : Multiplicative (ZMod 2) =>
      ((1 : Multiplicative ℤ), a)).subset ?_).isCompact
    rintro ⟨g, a⟩ hg
    exact ⟨a, by rw [show g = 1 from MonoidHom.mem_ker.mp hg]⟩
  q := 2
  one_lt_q := one_lt_two
  S := ℕ
  countable_S := inferInstance
  infinite_S := inferInstance
  x n := ConjClasses.mk (Multiplicative.ofAdd ((n : ℤ) + 1), Multiplicative.ofAdd 1)

/-- There is no datum on the trivial group: `deg` cannot be surjective onto `ℤ`.
Catalogue: rt-con-abstract-data-axioms-hadamard-de-la-vall-e-poussin-method. -/
theorem isEmpty_punit : IsEmpty (EquidistributionDatum.{0, 0} PUnit) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨g, hg⟩ := D.surjective_deg (Multiplicative.ofAdd 1)
  rw [show g = 1 from rfl, map_one] at hg
  exact absurd (congrArg Multiplicative.toAdd hg) (by decide)

/-- At a closed point `v` of `X₀` locally of finite type over `k`, `κ(v)` is finite over
`k`, so `deg v = [κ(v) : k] ≥ 1` (Mathlib's `residueDegree` is `0` for infinite extensions). -/
theorem residueDegree_pos {k : Type u} [Field k] {X₀ : Scheme.{u}} (s : X₀ ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (v : closedPoints X₀) : 0 < s.residueDegree v := by
  have hv : IsClosed {(v : X₀)} := v.2
  rw [isClosed_singleton_iff_isClosedImmersion] at hv
  have h1 : IsFinite (X₀.fromSpecResidueField v ≫ s) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at h1
  have h2 := IsFinite.of_comp (Spec.map (s.residueFieldMap v)) (Scheme.fromSpecResidueField _ _)
  have h3 := (IsFinite.SpecMap_iff _).mp h2
  let _ := (s.residueFieldMap v).hom.toAlgebra
  have : Module.Finite ((Spec (.of k)).residueField (s v)) (X₀.residueField v) := h3
  exact Module.finrank_pos

/-- Degenerate case `dim X₀ = 0`: `Spec k` of a field has finitely many closed points, so
`ofScheme` has no instance at `X₀ = Spec F_q` (`[Infinite (closedPoints X₀)]` cannot be supplied).
Catalogue: rt-con-instantiation-abstract-2-1-data. -/
theorem not_infinite_closedPoints_spec (k : Type u) [Field k] :
    ¬ Infinite (closedPoints (Spec (.of k))) := by
  intro h
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact not_finite (closedPoints (Spec (.of k)))

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type u} [Field k]
  [Fintype k] {X₀ : Scheme.{u}} (s : X₀ ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
  [Countable (closedPoints X₀)]
  [Infinite (closedPoints X₀)] (deg : G →* Multiplicative ℤ) (h₁ : Function.Surjective deg)
  (h₂ : IsOpen (deg.ker : Set G)) (h₃ : IsCompact (deg.ker : Set G))
  (x : ∀ v : closedPoints X₀, deg.conjClassesOfDegree (s.residueDegree v))

/-- In the instance (2.2.7), `ω₁ = q^{-deg}` takes the value `1/q = 1/|k|` in degree `1`.
Catalogue: rt-con-instantiation-abstract-2-1-data. -/
theorem ofScheme_omega₁_of_deg_eq_one (g : G) (hg : deg g = Multiplicative.ofAdd 1) :
    (ofScheme s deg h₁ h₂ h₃ x).omega₁ g = (Fintype.card k : ℝ)⁻¹ := by
  simp only [omega₁, ofScheme, hg, toAdd_ofAdd, Int.reduceNeg, zpow_neg, zpow_one]

/-- (B′) In the instance (2.2.7), `N_v = ω₁(x_v)⁻¹ = q^{deg v} = |κ(v)| > 1` at every closed
point `v` (for any representative `g` of `x_v`).
Catalogue: rt-con-instantiation-abstract-2-1-data. -/
theorem ofScheme_norm_gt_one (v : closedPoints X₀) (g : G)
    (hg : ConjClasses.mk g = (ofScheme s deg h₁ h₂ h₃ x).x v) :
    1 < ((ofScheme s deg h₁ h₂ h₃ x).omega₁ g)⁻¹ := by
  obtain ⟨g', hg', hgg'⟩ := (x v).2
  have hc : IsConj g g' := ConjClasses.mk_eq_mk_iff_isConj.mp (hg.trans hgg'.symm)
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hg'
  have hd : deg g = Multiplicative.ofAdd (s.residueDegree v : ℤ) :=
    (isConj_iff_eq.mp (deg.map_isConj hc)).trans hg'
  simp only [omega₁, ofScheme, hd, toAdd_ofAdd, zpow_neg, inv_inv]
  exact one_lt_zpow₀ (by exact_mod_cast Fintype.one_lt_card)
    (by exact_mod_cast residueDegree_pos s v)

end EquidistributionDatum
