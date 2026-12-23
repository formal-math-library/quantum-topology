import Canon.AlgebraicGeometry.Group.Reductive.Levi
import Canon.LinearAlgebra.RootSystem.Parity
import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

open scoped Pointwise

namespace LeviSanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: roots `±2`, coroots `±1`. -/
def rootDatumSL2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

/-- The root datum of `PGL₂`: roots `±1`, coroots `±2`. -/
def rootDatumPGL2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 1 one_ne_zero
  coroot := unitsScale 2 two_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

/-- The base `{1}` of a rank-one root pairing on `ℤ` indexed by `ℤˣ`. -/
def rankOneBase (P : RootPairing ℤˣ ℤ ℤ ℤ) (hr : P.root (-1) = -P.root 1)
    (hc : P.coroot (-1) = -P.coroot 1) : P.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (P.ne_zero 1)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (P.ne_zero' 1)
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by rw [hr, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by rw [hc, neg_neg]⟩)

/-- The base of `SL₂`. -/
def baseSL2 : rootDatumSL2.Base :=
  rankOneBase _ (by simp [rootDatumSL2]) (by simp [rootDatumSL2])

/-- The base of `PGL₂`. -/
def basePGL2 : rootDatumPGL2.Base :=
  rankOneBase _ (by simp [rootDatumPGL2]) (by simp [rootDatumPGL2])

lemma mem_baseSL2_support {i : ℤˣ} (hi : i ∈ baseSL2.support) : i = 1 := by
  simpa [baseSL2, rankOneBase] using hi

lemma one_mem_baseSL2_support : (1 : ℤˣ) ∈ baseSL2.support := by simp [baseSL2, rankOneBase]

lemma sl2_one_mem_corootSpan : (1 : ℤ) ∈ rootDatumSL2.corootSpan ℤ :=
  Submodule.subset_span ⟨1, by simp [rootDatumSL2]⟩

lemma pgl2_one_mem_rootSpan : (1 : ℤ) ∈ rootDatumPGL2.rootSpan ℤ :=
  Submodule.subset_span ⟨1, by simp [rootDatumPGL2]⟩

lemma sl2_two_mem_rootSpan : (2 : ℤ) ∈ rootDatumSL2.rootSpan ℤ :=
  Submodule.subset_span ⟨1, by simp [rootDatumSL2]⟩

lemma pgl2_dvd_of_mem_corootSpan {s : ℤ} (hs : s ∈ rootDatumPGL2.corootSpan ℤ) : (2 : ℤ) ∣ s := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hs
  refine Finset.dvd_sum fun u _ => ?_
  simp only [rootDatumPGL2, unitsScale_apply, smul_eq_mul]
  exact Dvd.dvd.mul_left (dvd_mul_right 2 _) _

lemma sl2_dvd_of_mem_rootSpan {s : ℤ} (hs : s ∈ rootDatumSL2.rootSpan ℤ) : (2 : ℤ) ∣ s := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hs
  refine Finset.dvd_sum fun u _ => ?_
  simp only [rootDatumSL2, unitsScale_apply, smul_eq_mul]
  exact Dvd.dvd.mul_left (dvd_mul_right 2 _) _

lemma sl2_root_image : rootDatumSL2.root '' (baseSL2.support : Set ℤˣ) = {2} := by
  simp [baseSL2, rankOneBase, rootDatumSL2]

/-- The character `1` of `SL₂` is the fundamental weight, `⟨ϖ, α^∨⟩ = 1`.
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem characterToWeight_sl2_one :
    rootDatumSL2.characterToWeight 1 ⟨1, sl2_one_mem_corootSpan⟩ = 1 := by
  show rootDatumSL2.toLinearMap 1 1 = 1
  simp [rootDatumSL2]

/-- `SL₂` is simply connected, `char_G = weight_g`.
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem characterToWeight_sl2_surjective :
    Function.Surjective rootDatumSL2.characterToWeight := by
  intro f
  refine ⟨f ⟨1, sl2_one_mem_corootSpan⟩, LinearMap.ext fun s => ?_⟩
  have hs : s = (s : ℤ) • (⟨1, sl2_one_mem_corootSpan⟩ : rootDatumSL2.corootSpan ℤ) :=
    Subtype.ext (by simp)
  conv_rhs => rw [hs]
  rw [map_smul]
  show rootDatumSL2.toLinearMap (f ⟨1, _⟩) (s : ℤ) = (s : ℤ) • f ⟨1, _⟩
  simp [rootDatumSL2, mul_comm]

/-- `PGL₂` is not simply connected, `char_G ⊊ weight_g` (the weight `α^∨ ↦ 1` is
not a character).
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem characterToWeight_pgl2_not_surjective :
    ¬ Function.Surjective rootDatumPGL2.characterToWeight := by
  intro hsurj
  let f : Module.Dual ℤ (rootDatumPGL2.corootSpan ℤ) :=
    { toFun := fun s => (s : ℤ) / 2
      map_add' := fun a b => by
        have ha := pgl2_dvd_of_mem_corootSpan a.2
        have hb := pgl2_dvd_of_mem_corootSpan b.2
        simp only [Submodule.coe_add]
        omega
      map_smul' := fun c a => by
        have ha := pgl2_dvd_of_mem_corootSpan a.2
        simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
        exact Int.mul_ediv_assoc c ha }
  obtain ⟨x, hx⟩ := hsurj f
  have h2 : (2 : ℤ) ∈ rootDatumPGL2.corootSpan ℤ :=
    Submodule.subset_span ⟨1, by simp [rootDatumPGL2]⟩
  have := LinearMap.congr_fun hx ⟨2, h2⟩
  change rootDatumPGL2.toLinearMap x 2 = (2 : ℤ) / 2 at this
  simp [rootDatumPGL2] at this
  omega

/-- Degenerate: with no coroots (a torus, `coroot_g = 0`) `weight_g = 0`, so `characterToWeight`
is surjective although `π_1 = Y` may be nonzero (characterisation 4 needs `P` semisimple).
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem surjective_characterToWeight_of_corootSpan_eq_bot {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (P : RootDatum ι X Y) (h : P.corootSpan ℤ = ⊥) :
    Function.Surjective P.characterToWeight := by
  intro f
  refine ⟨0, LinearMap.ext fun s => ?_⟩
  have hs : s = 0 := Subtype.ext (by simpa [h] using s.2)
  subst hs
  simp

/-- The cocharacter `1` of `PGL₂` pairs to `1` with the root `α = 1`.
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem cocharacterToCoweight_pgl2_one :
    rootDatumPGL2.cocharacterToCoweight 1 ⟨1, pgl2_one_mem_rootSpan⟩ = 1 := by
  show rootDatumPGL2.toLinearMap 1 1 = 1
  simp [rootDatumPGL2]

/-- The cocharacter `α^∨ = 1` of `SL₂` pairs to `2` with the root `α = 2`.
Catalogue: rt-con-root-weight-character-lattices-reductive-group. -/
theorem cocharacterToCoweight_sl2_one :
    rootDatumSL2.cocharacterToCoweight 1 ⟨2, sl2_two_mem_rootSpan⟩ = 2 := by
  show rootDatumSL2.toLinearMap 2 1 = 2
  simp [rootDatumSL2]

/-- Degenerate: for the torus (`I_M = ∅`) nothing is divided out.
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviCorootSpan_empty {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base) : b.leviCorootSpan ∅ = ⊥ := by
  simp [RootPairing.Base.leviCorootSpan]

/-- Degenerate: `π_{1,alg}(T) = Λ`; the class of the coroot of `SL₂` is nonzero for the torus.
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviFundamentalGroup_sl2_empty_ne_zero :
    (Submodule.Quotient.mk 1 : baseSL2.leviFundamentalGroup ∅) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, leviCorootSpan_empty]
  simp

/-- `π_{1,alg}(SL₂) = 0`.
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviCorootSpan_sl2_univ : baseSL2.leviCorootSpan Set.univ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : ℤ) ∈ baseSL2.leviCorootSpan Set.univ :=
    Submodule.subset_span ⟨1, ⟨Set.mem_univ _, one_mem_baseSL2_support⟩, by simp [rootDatumSL2]⟩
  simpa using Submodule.smul_mem _ y h1

/-- `π_{1,alg}(PGL₂) ≠ 0` (it is `ℤ/2`).
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviFundamentalGroup_pgl2_univ_ne_zero :
    (Submodule.Quotient.mk 1 : basePGL2.leviFundamentalGroup Set.univ) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have hsub : basePGL2.leviCorootSpan Set.univ ≤ rootDatumPGL2.corootSpan ℤ :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have := pgl2_dvd_of_mem_corootSpan (hsub h)
  omega

/-- Characterisation (`J = Δ`): the simple coroots span the coroot lattice `ℤΦ^∨`.
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviCorootSpan_univ {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base) : b.leviCorootSpan Set.univ = P.corootSpan ℤ := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
  rw [RootPairing.corootSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hcl : ∀ v ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι)),
      v ∈ b.leviCorootSpan Set.univ := fun v hv =>
    (AddSubmonoid.closure_le.2 (fun x hx => Submodule.subset_span (by simpa using hx))) hv
  rcases b.coroot_mem_or_neg_mem i with h | h
  · exact hcl _ h
  · simpa using (b.leviCorootSpan Set.univ).neg_mem (hcl _ h)

/-- Characterisation (`J = Δ`): `π_{1,alg}(G) = Y / ℤΦ^∨` is the library's
`RootPairing.DualCenterCharacters` (rt-con-identification-0-z).
Catalogue: rt-def-algebraic-fundamental-group-levi-subgroup. -/
theorem leviFundamentalGroup_univ {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base) :
    b.leviFundamentalGroup Set.univ = P.DualCenterCharacters := by
  rw [RootPairing.Base.leviFundamentalGroup, leviCorootSpan_univ]

/-- Characterisation (`M = T`): the coroot `1` of `SL₂` is dominant.
Catalogue: rt-def-lattice-cocharacters-modulo-root-lattice-levi-subgroup. -/
theorem isDominantModLevi_sl2_empty_one : baseSL2.IsDominantModLevi ∅ 1 :=
  ⟨0, fun _ _ => rfl, fun i hi => by
    obtain rfl := mem_baseSL2_support hi
    simp [rootDatumSL2]⟩

/-- Non-instance (`M = T`): the antidominant `-1` is not dominant.
Catalogue: rt-def-lattice-cocharacters-modulo-root-lattice-levi-subgroup. -/
theorem not_isDominantModLevi_sl2_empty_neg_one : ¬ baseSL2.IsDominantModLevi ∅ (-1) := by
  rintro ⟨c, hc, h⟩
  have := (h 1 one_mem_baseSL2_support).2 (by simp)
  norm_num [rootDatumSL2, hc] at this

/-- Characterisation (`M = G`): `1` projects to `0` in `Λ^Q_{G,G}`, which is dominant.
Catalogue: rt-def-lattice-cocharacters-modulo-root-lattice-levi-subgroup. -/
theorem isDominantModLevi_sl2_univ_one : baseSL2.IsDominantModLevi Set.univ 1 :=
  ⟨fun _ => 1, fun j hj => absurd (Set.mem_univ j) hj, fun i hi => by
    obtain rfl := mem_baseSL2_support hi
    norm_num [baseSL2, rankOneBase, rootDatumSL2, RootPairing.pairing, RootPairing.root']⟩

/-- The class of `1` lies in `Λ^+_{G,B}` for `SL₂`.
Catalogue: rt-def-lattice-cocharacters-modulo-root-lattice-levi-subgroup. -/
theorem mk_one_mem_dominantLeviFundamentalGroup_sl2 :
    Submodule.Quotient.mk 1 ∈ baseSL2.dominantLeviFundamentalGroup ∅ :=
  ⟨1, isDominantModLevi_sl2_empty_one, rfl⟩

/-- Non-instance: the class of `-1` is not in `Λ^+_{G,B}` for `SL₂`.
Catalogue: rt-def-lattice-cocharacters-modulo-root-lattice-levi-subgroup. -/
theorem mk_neg_one_notMem_dominantLeviFundamentalGroup_sl2 :
    Submodule.Quotient.mk (-1) ∉ baseSL2.dominantLeviFundamentalGroup ∅ := by
  rintro ⟨l, hl, he⟩
  rw [Submodule.Quotient.eq, leviCorootSpan_empty, Submodule.mem_bot, sub_eq_zero] at he
  exact not_isDominantModLevi_sl2_empty_neg_one (he ▸ hl)

/-- `1` lies in `C^{++}` for the odd coset `C` of `SL₂`.
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem one_mem_dominantCoset_sl2 :
    (1 : ℤ) ∈ baseSL2.dominantCoset (Submodule.Quotient.mk 1) :=
  ⟨rfl, fun i hi => by
    obtain rfl := mem_baseSL2_support hi
    simp [rootDatumSL2]⟩

/-- Non-instance: `-1 ∈ C` is not dominant.
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem neg_one_notMem_dominantCoset_sl2 :
    (-1 : ℤ) ∉ baseSL2.dominantCoset (Submodule.Quotient.mk 1) := by
  rintro ⟨-, h⟩
  have := h 1 one_mem_baseSL2_support
  simp [rootDatumSL2] at this

/-- `μ_C = 1` (the minuscule weight) for the odd coset `C` of `SL₂`.
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem isMinimalDominant_sl2_one : baseSL2.IsMinimalDominant (Submodule.Quotient.mk 1) 1 := by
  refine ⟨one_mem_dominantCoset_sl2, fun l hl => ?_⟩
  obtain ⟨hC, hdom⟩ := hl
  have h2 : (2 : ℤ) ∣ l - 1 := sl2_dvd_of_mem_rootSpan ((Submodule.Quotient.eq _).1 hC)
  have h0 := hdom 1 one_mem_baseSL2_support
  simp [rootDatumSL2] at h0
  rw [sl2_root_image, AddSubmonoid.mem_closure_singleton]
  obtain ⟨k, hk⟩ := h2
  have hk0 : 0 ≤ k := by omega
  exact ⟨k.toNat, by rw [nsmul_eq_mul, Int.toNat_of_nonneg hk0]; omega⟩

/-- Characterisation: `C^{++} = C ∩ Λ⁺`, with `Λ⁺ = b.dominantWeightMonoid`
(`Canon.LinearAlgebra.RootSystem.WeightLattice`, rt-def-dominant-weight): over `ℤ`,
`⟨μ, α_i^∨⟩ ≥ 0` is `⟨μ, α_i^∨⟩ ∈ ℕ`.
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem mem_dominantCoset_iff {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base) (C : X ⧸ P.rootSpan ℤ) (μ : X) :
    μ ∈ b.dominantCoset C ↔ Submodule.Quotient.mk μ = C ∧ μ ∈ b.dominantWeightMonoid :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => ⟨fun h => ⟨_, (Int.toNat_of_nonneg h).symm⟩,
    fun ⟨n, hn⟩ => hn ▸ Int.natCast_nonneg n⟩)

/-- Degenerate: `μ_0 = 0` for the root-lattice coset `C = 0` of `SL₂`.
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem isMinimalDominant_sl2_zero : baseSL2.IsMinimalDominant (Submodule.Quotient.mk 0) 0 := by
  refine ⟨⟨rfl, fun i _ => by simp⟩, fun l hl => ?_⟩
  obtain ⟨hC, hdom⟩ := hl
  have h2 : (2 : ℤ) ∣ l := by
    simpa using sl2_dvd_of_mem_rootSpan ((Submodule.Quotient.eq _).1 hC)
  have h0 := hdom 1 one_mem_baseSL2_support
  simp [rootDatumSL2] at h0
  rw [sl2_root_image, AddSubmonoid.mem_closure_singleton]
  obtain ⟨k, hk⟩ := h2
  have hk0 : 0 ≤ k := by omega
  exact ⟨k.toNat, by rw [nsmul_eq_mul, Int.toNat_of_nonneg hk0]; omega⟩

/-- Non-instance: `3 ∈ C^{++}` is not minimal (`1 - 3` is not a sum of positive roots).
Catalogue: rt-def-coset-c-dominant-chamber-c-minimal-weight-c. -/
theorem not_isMinimalDominant_sl2_three :
    ¬ baseSL2.IsMinimalDominant (Submodule.Quotient.mk 1) 3 := by
  rintro ⟨-, h⟩
  have := h 1 one_mem_dominantCoset_sl2
  rw [sl2_root_image, AddSubmonoid.mem_closure_singleton] at this
  obtain ⟨n, hn⟩ := this
  rw [nsmul_eq_mul] at hn
  omega

variable {G : Type*} [Group G]

/-- `P_L` contains `L` and `B`.
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem le_leviParabolic (L B : Subgroup G) :
    L ≤ L.leviParabolic B ∧ B ≤ L.leviParabolic B :=
  ⟨le_sup_left, le_sup_right⟩

/-- Degenerate: for `L = T ⊂ B`, `P_T = B`.
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem leviParabolic_of_le {T B : Subgroup G} (h : T ≤ B) : T.leviParabolic B = B :=
  sup_eq_right.2 h

/-- Degenerate: for `L = G`, `W_L = W`.
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem leviWeylGroup_top (T : Subgroup G) : T.leviWeylGroup ⊤ = ⊤ := by
  rw [Subgroup.leviWeylGroup, Subgroup.top_subgroupOf]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- Degenerate: for `L = T`, `W_L = 1`.
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem leviWeylGroup_self (T : Subgroup G) : T.leviWeylGroup T = ⊥ := by
  rw [Subgroup.leviWeylGroup, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- `π_L` is surjective.
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem orbitQuotientMap_surjective {W V : Type*} [Group W] [MulAction W V] (H : Subgroup W) :
    Function.Surjective (Subgroup.orbitQuotientMap (V := V) H) :=
  fun q => Quotient.inductionOn' q fun v => ⟨Quotient.mk'' v, rfl⟩

/-- Degenerate: for `L = G` (`H = W`), `π_G` is injective (a bijection).
Catalogue: rt-def-levi-subgroup-data-p-l-p-l-w-l-l. -/
theorem orbitQuotientMap_top_injective {W V : Type*} [Group W] [MulAction W V] :
    Function.Injective (Subgroup.orbitQuotientMap (V := V) (⊤ : Subgroup W)) := by
  refine fun a b => Quotient.inductionOn₂' a b fun v w h => Quotient.sound' ?_
  obtain ⟨g, hg⟩ := Quotient.exact' h
  exact ⟨⟨g, Subgroup.mem_top g⟩, hg⟩

/-- `(P, P)` is good.
Catalogue: rt-def-good-bad-g-orbits-pairs-parabolic-subgroups. -/
theorem isGoodPair_self (U : Subgroup G → Subgroup G) (hU : ∀ Q, U Q ≤ Q) (P : Subgroup G) :
    Subgroup.IsGoodPair U P P := by
  unfold Subgroup.IsGoodPair
  rw [inf_idem]
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hy
    exact P.mul_mem ha (hU P hb)
  · intro x hx
    exact Set.mem_mul.2 ⟨x, hx, 1, (U P).one_mem, mul_one x⟩

/-- The diagonal orbit (`w = 1`) is good.
Catalogue: rt-def-good-bad-g-orbits-pairs-parabolic-subgroups. -/
theorem isGoodOrbit_diagonal (U : Subgroup G → Subgroup G) (hU : ∀ Q, U Q ≤ Q)
    (P : Subgroup G) : Subgroup.IsGoodOrbit U (Quotient.mk'' (P, P)) := by
  intro x hx
  rw [MulAction.orbitRel.Quotient.mem_orbit] at hx
  obtain ⟨g, rfl⟩ := Quotient.exact' hx
  exact isGoodPair_self U hU (g • P)

/-- `(G, 1)` is good when `U_G = G`: `(G ∩ 1) U_G = G`.
Catalogue: rt-def-good-bad-g-orbits-pairs-parabolic-subgroups. -/
theorem isGoodPair_top_bot : Subgroup.IsGoodPair (fun P : Subgroup G => P) ⊤ ⊥ := by
  unfold Subgroup.IsGoodPair
  ext x
  simp

/-- Non-instance: `(G, 1)` is bad when `U_G = 1`, `G ≠ 1`.
Catalogue: rt-def-good-bad-g-orbits-pairs-parabolic-subgroups. -/
theorem not_isGoodPair_top_bot [Nontrivial G] :
    ¬ Subgroup.IsGoodPair (fun _ : Subgroup G => (⊥ : Subgroup G)) ⊤ ⊥ := by
  intro h
  simp only [Subgroup.IsGoodPair] at h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hx' : x ∈ ((⊤ : Subgroup G) : Set G) := Subgroup.mem_top x
  rw [← h] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx'
  simp at ha hb
  simp [ha, hb] at hx

/-- Non-instance: the orbit of `(G, 1)` is bad when `U = 1`, `G ≠ 1`.
Catalogue: rt-def-good-bad-g-orbits-pairs-parahoric-subgroups. -/
theorem not_isGoodOrbit_top_bot [Nontrivial G] :
    ¬ Subgroup.IsGoodOrbit (fun _ : Subgroup G => (⊥ : Subgroup G)) (Quotient.mk'' (⊤, ⊥)) :=
  fun h => not_isGoodPair_top_bot (h (⊤, ⊥) (MulAction.orbitRel.Quotient.mem_orbit.2 rfl))

/-- Helper instance: `1 ⊂ H` is normal. -/
instance bot_subgroupOf_normal (H : Subgroup G) : ((⊥ : Subgroup G).subgroupOf H).Normal := by
  rw [Subgroup.bot_subgroupOf]; infer_instance

/-- `ψ^P_P = id`.
Catalogue: rt-con-good-orbit-o-w-element-g1-g2-m-w. -/
theorem isTransporter_refl (U : Subgroup G → Subgroup G) (P : Subgroup G)
    [((U P).subgroupOf P).Normal] : Subgroup.IsTransporter U P P (MulEquiv.refl _) :=
  fun _ _ _ => rfl

/-- Characterisation: `ψ^P_P` is unique.
Catalogue: rt-con-good-orbit-o-w-element-g1-g2-m-w. -/
theorem eq_refl_of_isTransporter (U : Subgroup G → Subgroup G) (P : Subgroup G)
    [((U P).subgroupOf P).Normal] (ψ : P ⧸ (U P).subgroupOf P ≃* P ⧸ (U P).subgroupOf P)
    (h : Subgroup.IsTransporter U P P ψ) : ψ = MulEquiv.refl _ :=
  MulEquiv.ext fun q => QuotientGroup.induction_on q fun x => by simpa using h x x.2 x.2

/-- `α_{1,1} = 1`.
Catalogue: rt-con-good-orbit-o-w-element-g1-g2-m-w. -/
theorem isTransportedAutomorphism_one (U : Subgroup G → Subgroup G) (P : Subgroup G)
    [((U P).subgroupOf P).Normal] :
    Subgroup.IsTransportedAutomorphism U P P P 1 1 (MulEquiv.refl _) (MulEquiv.refl _) := by
  intro y hy z hz hz₀ hy₂ h
  have e1 : (⟨1 * y * 1⁻¹, hy₂⟩ : P) = ⟨y, hy⟩ := Subtype.ext (by simp)
  have e2 : (⟨1⁻¹ * z * 1, hz₀⟩ : P) = ⟨z, hz⟩ := Subtype.ext (by simp)
  rw [e2]
  rw [e1] at h
  exact h

/-- Characterisation: `α_{1,1}` is unique; any `α` with `(P, P, P, 1, 1, id, α)` is `1`.
Catalogue: rt-con-good-orbit-o-w-element-g1-g2-m-w. -/
theorem eq_refl_of_isTransportedAutomorphism (U : Subgroup G → Subgroup G) (P : Subgroup G)
    [((U P).subgroupOf P).Normal] (α : P ⧸ (U P).subgroupOf P ≃* P ⧸ (U P).subgroupOf P)
    (h : Subgroup.IsTransportedAutomorphism U P P P 1 1 (MulEquiv.refl _) α) :
    α = MulEquiv.refl _ := by
  refine MulEquiv.ext fun q => QuotientGroup.induction_on q fun x => ?_
  have e1 : (⟨1 * x * 1⁻¹, by simp [x.2]⟩ : P) = x := Subtype.ext (by simp)
  have e2 : (⟨1⁻¹ * x * 1, by simp [x.2]⟩ : P) = x := Subtype.ext (by simp)
  have := h x x.2 x x.2 (by simp [x.2]) (by simp [x.2]) (by rw [e1]; rfl)
  rw [e2] at this
  exact this

/-- `α_{g,g} = 1` (`P_i = G`, `U = 1`): `Ad(g⁻¹) ∘ Ad(g) = 1`.
Catalogue: rt-con-good-orbit-o-w-element-g1-g2-m-w. -/
theorem isTransportedAutomorphism_conj (g : G) :
    Subgroup.IsTransportedAutomorphism (fun _ : Subgroup G => (⊥ : Subgroup G)) ⊤ ⊤ ⊤ g g
      (MulEquiv.refl _) (MulEquiv.refl _) := by
  intro y _ z _ _ _ h
  rw [MulEquiv.refl_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_bot] at h
  rw [MulEquiv.refl_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_bot]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
  rw [inv_mul_eq_one] at h
  rw [← h, inv_mul_eq_one]
  group

end LeviSanity
