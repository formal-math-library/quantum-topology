/-
An exceptional fibre carried onto a round torus about an exceptional fibre.
-/
import Canon.Lemmas.FundamentalGroup.TorusHom
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableExterior
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableGroup
import Canon.Lemmas.Manifold3.SeifertIsotopy.CommonCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeAbelian
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityGroup
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# An exceptional fibre on a torus level

In a small fibration let a homeomorphism carry an exceptional fibre onto the torus of a round tube
about an exceptional fibre `K`. The curve is not contractible, as exceptional fibres are not. If
it runs once along the tube it is isotopic to `K`, and then the multiplicities agree as the
complements are homeomorphic. It runs along no more often: the group of its complement would be
that of a cable of `K`, and this is not the group of an exceptional fibre.

## Main results

* `Manifold3.SeifertFibration.not_nullhomotopic_coreLoop`: exceptional fibres do not contract.
* `Manifold3.SeifertFibration.α_eq_of_compl_homeomorph`: complements determine multiplicities.
* `Manifold3.SeifertFibration.exists_cable_group`: the group off a cable of an exceptional fibre.
* `Manifold3.SeifertFibration.exists_isotopic_linear_curve`: straightening on a torus.
* `Manifold3.SeifertFibration.exists_isotopic_image_core_of_subset_torus`
-/

open Set Function Topology Metric FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol} {K : Set M}

namespace ExteriorPresentation

/-- The multiplicities are at least two. -/
theorem two_le (P : ExteriorPresentation o S I K) (hI : I.IsNormalised) :
    2 ≤ P.q ∧ 2 ≤ P.r ∧ 2 ≤ P.tube.α :=
  ⟨two_le_of_mem hI (x := (P.q, P.a)) (by rw [P.pairs_eq]; simp),
    two_le_of_mem hI (x := (P.r, P.b)) (by rw [P.pairs_eq]; simp),
    two_le_of_mem hI (x := (P.tube.α, P.β)) (by rw [P.pairs_eq]; simp)⟩

/-- The torus of the tube has the group `ℤ²` in the complement. -/
theorem eq_one_of_map_eq_one (P : ExteriorPresentation o S I K) (hI : I.IsNormalised)
    {v : FundamentalGroup (Circle × Circle) (1, 1)}
    (h : FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v = 1) : v = 1 := by
  obtain ⟨hq, hr, hα⟩ := P.two_le hI
  obtain ⟨π, hx, hy, hh, -, -⟩ := P.isTwoConeGroup.exists_proj
  obtain ⟨a, b, rfl⟩ := exists_eq_torusClass (1, 1) v
  set i := a * (P.tube.α : ℤ) - b * P.tube.p with hi
  have hσ : (P.sign : ℤ) = 1 ∨ (P.sign : ℤ) = -1 := by
    rcases Int.units_eq_one_or P.sign with h | h <;> simp [h]
  have hsplit : torusClass (1, 1) a b ^ (P.tube.α : ℤ) =
      torusClass (1, 1) 1 0 ^ i * torusClass (1, 1) P.tube.p P.tube.α ^ b := by
    rw [torusClass_zpow, torusClass_zpow, torusClass_zpow, torusClass_mul]
    congr 1 <;> rw [hi] <;> ring
  have key := congrArg (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1)) hsplit
  rw [map_zpow, h, one_zpow, map_mul, map_zpow, map_zpow, P.map_meridian, P.map_fibre,
    ← zpow_mul, ← zpow_mul] at key
  have hμ : π (peripheralMeridian P.x P.y P.h P.tube.α P.β I.b) =
      coneProd P.q P.r ^ (-(P.tube.α : ℤ)) := by
    rw [peripheralMeridian, map_mul, map_pow, map_mul, map_inv, map_mul, hx, hy, map_zpow,
      map_zpow, hh, one_zpow, one_zpow, mul_one, mul_one, zpow_neg, zpow_natCast, inv_pow]
    rfl
  have h1 := congrArg π key
  rw [map_one, map_mul, map_zpow, map_zpow, hμ, hh, one_zpow, mul_one, ← zpow_mul] at h1
  have hi0 : i = 0 := by
    rcases mul_eq_zero.1 (eq_zero_of_coneProd_zpow_eq_one hq hr h1.symm) with h2 | h2
    · omega
    · rcases hσ with e | e <;> rw [e] at h2 <;> omega
  rw [hi0, mul_zero, zpow_zero, one_mul] at key
  have hb : b = 0 := by
    have := P.isTwoConeGroup.eq_zero_of_zpow_eq_one (by omega) (by omega) key.symm
    rcases hσ with e | e <;> rw [e] at this <;> omega
  have ha : a = 0 := by
    rw [hi, hb] at hi0
    rcases mul_eq_zero.1 (by linarith : a * (P.tube.α : ℤ) = 0) with h2 | h2
    · exact h2
    · omega
  rw [ha, hb]
  exact (map_one (torusEquiv (1 : Circle) (1 : Circle)).symm)

/-- The class of the fibre is primitive on the torus. -/
theorem mem_zpowers_of_zpow_mem (P : ExteriorPresentation o S I K) (hI : I.IsNormalised)
    (v : FundamentalGroup (Circle × Circle) (1, 1)) {k : ℤ} (hk : k ≠ 0)
    (h : FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v ^ k ∈
      Subgroup.zpowers P.h) :
    FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v ∈ Subgroup.zpowers P.h := by
  obtain ⟨hq, hr, -⟩ := P.two_le hI
  obtain ⟨π, hx, hy, hh, -, hker⟩ := P.isTwoConeGroup.exists_proj
  set g := FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v with hg
  have hmem : g ∈ Subgroup.closure {P.x * P.y, P.h} := P.range_eq ▸ ⟨v, rfl⟩
  have h1 : π g ∈ Subgroup.zpowers (coneProd P.q P.r) := by
    have h2 : π g ∈ (Subgroup.closure {P.x * P.y, P.h}).map π := ⟨g, hmem, rfl⟩
    rw [MonoidHom.map_closure] at h2
    refine (Subgroup.closure_le _).2 ?_ h2
    rintro _ ⟨_, rfl | rfl, rfl⟩
    · rw [map_mul, hx, hy]
      exact Subgroup.mem_zpowers _
    · rw [hh]
      exact one_mem _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 h
  have h3 : coneProd P.q P.r ^ (j * k) = 1 := by
    rw [zpow_mul, hj, ← map_zpow, ← hl, map_zpow, hh, one_zpow]
  refine hker g ?_
  rw [← hj, (mul_eq_zero.1 (eq_zero_of_coneProd_zpow_eq_one hq hr h3)).resolve_right hk, zpow_zero]

/-- A tube with the same core has the same multiplicity. -/
theorem tube_α_eq {V : S.FibredTube} (P : ExteriorPresentation o S I V.core) :
    P.tube.α = V.α := by
  exact P.tube.α_eq_of_fibreMk_eq V
    (V.mem_core_iff.1 ((Set.ext_iff.1 P.core_eq _).1 (P.tube.mem_core_iff.2 rfl)))

end ExteriorPresentation

/-- The core of a tube as a loop. -/
def coreLoop (V : S.FibredTube) : C(Circle, M) :=
  ⟨fun v => V.toFun (⟨0, mem_closedBall_self zero_le_one⟩, v),
    V.isClosedEmbedding.continuous.comp (by fun_prop)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The core loop runs over the core. -/
theorem range_coreLoop (V : S.FibredTube) : range (coreLoop V) = V.core := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨z, v⟩, hz, rfl⟩
    exact ⟨v, congrArg V.toFun (Prod.ext (Subtype.ext (Eq.symm hz)) rfl)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- The core loop is injective. -/
theorem injective_coreLoop (V : S.FibredTube) : Injective (coreLoop V) := fun _ _ h =>
  congrArg Prod.snd (V.isClosedEmbedding.injective h)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Simple loops on one curve contract together. -/
theorem nullhomotopic_of_range_subset [T2Space M] {γ δ : C(Circle, M)} (hγ : Injective γ)
    (hr : range δ ⊆ range γ) (h : γ.Nullhomotopic) : δ.Nullhomotopic := by
  let E := (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  let τ : C(Circle, Circle) := ⟨fun z => E.symm ⟨δ z, hr (mem_range_self z)⟩,
    E.symm.continuous.comp (δ.continuous.subtype_mk _)⟩
  have hτ : δ = γ.comp τ := ContinuousMap.ext fun z =>
    (congrArg Subtype.val (E.apply_symm_apply ⟨δ z, hr (mem_range_self z)⟩)).symm
  exact hτ ▸ h.comp_left τ

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **An exceptional fibre of a small fibration does not contract.** -/
theorem not_nullhomotopic_coreLoop (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) (V : S.FibredTube) (hV : 2 ≤ V.α) :
    ¬(coreLoop V).Nullhomotopic := by
  intro hnull
  obtain ⟨P⟩ := nonempty_exteriorPresentation hS hsmall V hV
  obtain ⟨hq, hr, hα⟩ := P.two_le hI
  have := P.pathConnectedSpace
  have hcore : (coreLoop P.tube).Nullhomotopic := nullhomotopic_of_range_subset
    (injective_coreLoop V) (by rw [range_coreLoop, range_coreLoop, P.core_eq]) hnull
  -- the whole torus contracts
  let inc : C(↥V.coreᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let jM : C(Circle × Circle, M) := inc.comp (boundaryMap P.tube P.boundary_mem)
  have hjM : jM.Homotopic ((coreLoop P.tube).comp ContinuousMap.snd) := by
    have hn : ∀ (t : unitInterval) (u : Circle), ‖((1 - (t : ℝ) : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 := fun t u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      linarith [t.2.1]
    refine ⟨{
      toFun := fun a => P.tube.toFun (⟨((1 - (a.1 : ℝ) : ℝ) : ℂ) * (a.2.1 : ℂ),
        mem_closedBall_zero_iff.2 (hn a.1 a.2.1)⟩, a.2.2)
      continuous_toFun := P.tube.isClosedEmbedding.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · show P.tube.toFun _ = P.tube.boundaryPoint x
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
    · show P.tube.toFun _ = P.tube.toFun _
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
  have hjnull : jM.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hcore.comp_left (ContinuousMap.snd : C(Circle × Circle, Circle))
    exact ⟨y, hjM.trans hy⟩
  have hdie : ∀ z : FundamentalGroup (Circle × Circle) (1, 1), FundamentalGroup.map inc _
      (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) z) = 1 := by
    intro z
    obtain ⟨a, b, rfl⟩ := exists_eq_torusClass (1, 1) z
    let c : C(Circle, Circle × Circle) := ⟨fun z => (z ^ a, z ^ b),
      Torus.continuous_slopeMap a b⟩
    have h1 : RepresentsLoop (torusClass (1, 1) a b) c := by
      refine (Torus.representsLoop_iff_torusEquiv c _).2
        ((torusEquiv_torusClass (1, 1) a b).trans ?_)
      rw [Torus.loopClass_slopeMap]
      rfl
    exact ((h1.map (boundaryMap P.tube P.boundary_mem)).map inc).eq_one_iff_nullhomotopic.2
      (hjnull.comp_left c)
  have hxy : FundamentalGroup.map inc _ (P.x * P.y) = 1 := by
    obtain ⟨z, hz⟩ : P.x * P.y ∈
        (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1)).range := by
      rw [P.range_eq]
      exact Subgroup.subset_closure (Or.inl rfl)
    rw [← hz]
    exact hdie z
  -- the orbifold group
  let α : Fin 3 → ℕ := ![P.tube.α, P.q, P.r]
  let C : Fin 3 → OrbifoldGroup true 0 α := fun i => PresentedGroup.of (cone i)
  have hC : ∀ i, C i ^ α i = 1 := fun i => PresentedGroup.one_of_mem
    (Set.mem_insert_of_mem _ (⟨i, rfl⟩ : coneWord true 0 α i ∈ Set.range (coneWord true 0 α)))
  have hprod : C 0 * C 1 * C 2 = 1 := by
    have h : PresentedGroup.mk (orbifoldRels true 0 α) (baseWord true 0 3) = 1 :=
      PresentedGroup.one_of_mem
        (Set.mem_insert (baseWord true 0 3) (Set.range (coneWord true 0 α)))
    simpa [C, PresentedGroup.of, baseWord, surfaceWord, List.finRange_succ, mul_assoc] using h
  have hinv : C 1 * C 2 = (C 0)⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
  obtain ⟨ξ, hξx, hξy, hξh⟩ := P.isTwoConeGroup.exists_hom (C 1) (C 2) 1
    (Commute.one_right _) (Commute.one_right _)
    (by rw [one_zpow, mul_one]; exact hC 1) (by rw [one_zpow, mul_one]; exact hC 2)
  obtain ⟨-, hext⟩ := surjective_and_exists_monoidHom_of_tubes (r := 0)
    (V := fun _ => P.tube) (fun i j hij => absurd (Fin.ext (by omega)) hij)
    (U := V.coreᶜ) (congrArg compl ((iUnion_const _).trans P.core_eq)).symm
    (x₀ := boundaryMap P.tube P.boundary_mem (1, 1)) (fun _ => P.boundary_mem)
    (fun _ => Path.refl _)
  obtain ⟨χ, hχ⟩ := hext ξ fun _ => by
    rw [fundamentalGroupMulEquivOfPath_refl, P.map_meridian, map_zpow, peripheralMeridian]
    simp only [map_mul, map_pow, map_inv, map_zpow, hξx, hξy, hξh, one_zpow, mul_one, hinv,
      inv_inv]
    rw [show C 0 ^ P.tube.α = 1 from hC 0, one_zpow]
  have h1 := hχ (P.x * P.y)
  rw [hxy, map_one, map_mul, hξx, hξy, hinv, eq_comm, inv_eq_one] at h1
  have h2 := orderOf_orbifold_cone (ε := true) (g := 0) (α := α)
    (fun i => by fin_cases i <;> simp [α] <;> assumption) (fun h => absurd h (by simp))
    (fun _ _ => le_rfl) 0
  rw [show (PresentedGroup.of (cone 0) : OrbifoldGroup true 0 α) = 1 from h1, orderOf_one] at h2
  simp [α] at h2
  omega

omit [T2Space M] in
/-- **Homeomorphic complements have fibres of one multiplicity.** -/
theorem α_eq_of_compl_homeomorph (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {V W : S.FibredTube} (hV : 2 ≤ V.α) (hW : 2 ≤ W.α)
    (E : ↥V.coreᶜ ≃ₜ ↥W.coreᶜ) : V.α = W.α := by
  obtain ⟨P⟩ := nonempty_exteriorPresentation hS hsmall V hV
  obtain ⟨P'⟩ := nonempty_exteriorPresentation hS hsmall W hW
  obtain ⟨hq, hr, -⟩ := P.two_le hI
  obtain ⟨hq', hr', -⟩ := P'.two_le hI
  have := P'.pathConnectedSpace
  let Φ := (MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥V.coreᶜ, ↥W.coreᶜ)) _)
      (map_homeomorph_bijective E (boundaryMap P.tube P.boundary_mem (1, 1)))).trans
    (fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath _ (boundaryMap P'.tube P'.boundary_mem (1, 1))))
  have hle := P.isTwoConeGroup.mul_le_mul P'.isTwoConeGroup hq hr hq' hr' Φ
  have hge := P'.isTwoConeGroup.mul_le_mul P.isTwoConeGroup hq' hr' hq hr Φ.symm
  have hprod := congrArg (fun s : Multiset (ℕ × ℤ) => (s.map Prod.fst).prod)
    (P.pairs_eq.symm.trans P'.pairs_eq)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, P.tube_α_eq, P'.tube_α_eq] at hprod
  have hqr : P.q * P.r = P'.q * P'.r := le_antisymm hle hge
  rw [← mul_assoc, ← mul_assoc, ← hqr] at hprod
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hprod

/-- **The group off a cable.** If a homeomorphism carries `A` onto a curve running `p ≥ 2` times
along the torus of a tube `e` about an exceptional fibre, the group of the complement of `A` is
that of the fibre with a `p`-th root of the slope `v` of the curve adjoined, read on the small
torus of the presentation; the tori of the two tubes differ by `F`. -/
theorem exists_cable_group (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {W : S.FibredTube} (hW : 2 ≤ W.α)
    {e : ℂ × Circle → M} (he : IsOpenEmbedding e) (hWe : W.core = e '' {a | a.1 = 0})
    {p q : ℤ} (hp : 2 ≤ p) (hpq : IsCoprime p q) {A : Set M} (g : M ≃ₜ M)
    (hg : g '' A = range fun z : Circle => e (((z ^ q : Circle) : ℂ), z ^ p))
    [PathConnectedSpace ↥Aᶜ] (a₀ : ↥Aᶜ) [Small.{0} (FundamentalGroup ↥Aᶜ a₀)] :
    ∃ (P : ExteriorPresentation o S I W.core) (v : FundamentalGroup (Circle × Circle) (1, 1))
      (c : C(Circle, Circle × Circle)) (F : C(Circle × Circle, Circle × Circle)) (G : Type)
      (_ : Group G) (eG : G ≃* FundamentalGroup ↥W.coreᶜ (boundaryMap P.tube P.boundary_mem (1, 1)))
      (j : G →* Shrink.{0} (FundamentalGroup ↥Aᶜ a₀))
      (c' : Shrink.{0} (FundamentalGroup ↥Aᶜ a₀)),
      RepresentsLoop v c ∧
      ContinuousMap.Homotopic
        (⟨fun z => (z ^ q, z ^ p), Torus.continuous_slopeMap q p⟩ : C(Circle, Circle × Circle))
        (F.comp c) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ y : Circle × Circle, ∃ a : SeifertIsotopy.puncturedTorus,
        e a.1 = P.tube.openTube ((s : ℂ) * y.1, y.2) ∧ F y = SeifertIsotopy.toTorus a) ∧
      ¬IsOfFinOrder (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v) ∧
      Alexander.IsCablePushout j c'
        (eG.symm (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v)) p := by
  obtain ⟨P⟩ := nonempty_exteriorPresentation hS hsmall W hW
  have := P.pathConnectedSpace
  set C : Set M := range fun z : Circle => e (((z ^ q : Circle) : ℂ), z ^ p) with hC
  let eK : Circle × ℂ → M := fun m => e (m.2, m.1)
  have heK : IsOpenEmbedding eK :=
    he.comp (Homeomorph.prodComm Circle ℂ).isOpenEmbedding
  have hKK : W.core = eK '' {m | m.2 = 0} := by
    rw [hWe]
    exact Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ⟨(a.2, a.1), ha, rfl⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨(a.2, a.1), ha, rfl⟩)
  -- the curve read on the small tube
  have hto : IsOpenEmbedding P.tube.openTube := P.tube.isTube_openTube.isOpenEmbedding
  have hK' : W.core = P.tube.openTube '' {a | a.1 = 0} := by
    refine P.core_eq.symm.trans ?_
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(0, a.2), rfl, congrArg P.tube.toFun
        (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans (Eq.symm ha))) rfl)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, show discMap 0 1 a.1 = 0 by rw [show a.1 = 0 from ha, discMap_zero], rfl⟩
  let c₀ : C(Circle, Circle × Circle) :=
    ⟨fun z => (z ^ q, z ^ p), Torus.continuous_slopeMap q p⟩
  obtain ⟨c, F, hcc, hFc, hFs⟩ := SeifertIsotopy.exists_homotopic_on_torus he hto hWe hK' c₀
  let γ : C(Circle, ↥W.coreᶜ) :=
    (SeifertIsotopy.offCore he hWe).comp (SeifertIsotopy.torusMap.comp c₀)
  have hbm : ((SeifertIsotopy.offCore hto hK').comp SeifertIsotopy.torusMap).Homotopic
      (boundaryMap P.tube P.boundary_mem) := by
    let k : ℂ → ℝ := fun u => 1 * (√(1 + ‖u‖ ^ 2))⁻¹
    have hk : ∀ u, 0 < k u ∧ k u ≤ 1 := fun u => by
      simp only [k, one_mul]
      exact ⟨inv_pos.2 (Real.sqrt_pos.2 (by positivity)),
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))⟩
    have hs : ∀ (t : unitInterval) (u : Circle), 0 < (1 - (t : ℝ)) * k u + t ∧
        (1 - (t : ℝ)) * k u + t ≤ 1 := fun t u => by
      obtain ⟨h1, h2⟩ := hk u
      refine ⟨?_, by nlinarith [t.2.2]⟩
      rcases t.2.1.eq_or_lt with h | h
      · simpa [← h] using h1
      · nlinarith [t.2.2]
    have hn : ∀ (t : unitInterval) (u : Circle),
        ‖(((1 - (t : ℝ)) * k u + t : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 := fun t u => by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hs t u).1.le]
      exact (hs t u).2
    have hmem : ∀ (t : unitInterval) (x : Circle × Circle), P.tube.toFun
        (⟨(((1 - (t : ℝ)) * k x.1 + t : ℝ) : ℂ) * (x.1 : ℂ),
          mem_closedBall_zero_iff.2 (hn t x.1)⟩, x.2) ∈ W.coreᶜ := by
      intro t x h
      obtain ⟨a, ha, hae⟩ := (Set.ext_iff.1 P.core_eq _).2 h
      rw [P.tube.isClosedEmbedding.injective hae] at ha
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hs t x.1).1.ne') (Circle.coe_ne_zero _) ha
    have hkc : Continuous k := continuous_const.mul
      ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun u =>
        (Real.sqrt_pos.2 (by positivity)).ne')
    refine ⟨{
      toFun := fun a => ⟨_, hmem a.1 a.2⟩
      continuous_toFun := Continuous.subtype_mk (P.tube.isClosedEmbedding.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))) _
      map_zero_left := fun x => Subtype.ext ?_
      map_one_left := fun x => Subtype.ext ?_ }⟩
    · show P.tube.toFun _ = P.tube.toFun _
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by simp [k, FibredTube.discCoord, discMap,
        SeifertIsotopy.torusMap])) rfl)
    · show P.tube.toFun _ = P.tube.toFun _
      exact congrArg P.tube.toFun (Prod.ext (Subtype.ext (by simp)) rfl)
  have : PathConnectedSpace (Circle × Circle) := FundamentalGroup.pathConnectedSpace_torus
  obtain ⟨v, hv⟩ := exists_representsLoop ((1, 1) : Circle × Circle) c
  set G := FundamentalGroup ↥W.coreᶜ (boundaryMap P.tube P.boundary_mem (1, 1))
  set m : G := FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v with hm
  have hmγ : RepresentsLoop m γ :=
    (hv.map (boundaryMap P.tube P.boundary_mem)).of_homotopic
      ((hbm.symm.comp (ContinuousMap.Homotopic.refl c)).trans hcc.symm)
  have hv1 : v ≠ 1 := fun h => Torus.not_nullhomotopic_slopeMap (Or.inr (by omega : p ≠ 0))
    (by
      obtain ⟨y, hy⟩ := hv.eq_one_iff_nullhomotopic.1 h
      exact ⟨F y, hFc.trans ((ContinuousMap.Homotopic.refl F).comp hy)⟩)
  have hminf : ¬IsOfFinOrder m := by
    intro h
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hvk : v ^ k = 1 := P.eq_one_of_map_eq_one hI (by rw [map_pow]; exact hk1)
    obtain ⟨a, b, rfl⟩ := exists_eq_torusClass (1, 1) v
    rw [← zpow_natCast, torusClass_zpow] at hvk
    have he' := congrArg (torusEquiv (1 : Circle) (1 : Circle)) hvk
    replace he' := ((torusEquiv_torusClass (1, 1) _ _).symm.trans he').trans (map_one _)
    rw [Prod.mk_eq_one, ofAdd_eq_one, ofAdd_eq_one, mul_eq_zero, mul_eq_zero] at he'
    have hk0 : (k : ℤ) ≠ 0 := by omega
    refine hv1 ?_
    rw [he'.1.resolve_left hk0, he'.2.resolve_left hk0]
    exact map_one (torusEquiv (1 : Circle) (1 : Circle)).symm
  -- the group of the curve
  obtain ⟨x₀, j, c', hrel, hex, huniq⟩ := SeifertIsotopy.exists_cable_pushout heK (by omega)
    hpq.symm hKK (C := C) rfl γ (fun z => rfl) hmγ
  let E : ↥Aᶜ ≃ₜ ↥Cᶜ := g.subtype fun a => by
    rw [mem_compl_iff, mem_compl_iff, ← hg, g.injective.mem_set_image]
  have : PathConnectedSpace ↥Cᶜ := E.surjective.pathConnectedSpace E.continuous
  let Ψ := (MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥Aᶜ, ↥Cᶜ)) _)
      (map_homeomorph_bijective E a₀)).trans
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ x₀))
  -- in the lowest universe
  have := P.isTwoConeGroup.small
  let eG : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let eP : Shrink.{0} (FundamentalGroup ↥Aᶜ a₀) ≃* FundamentalGroup ↥Cᶜ x₀ :=
    Shrink.mulEquiv.trans Ψ
  let J : Shrink.{0} G →* Shrink.{0} (FundamentalGroup ↥Aᶜ a₀) :=
    eP.symm.toMonoidHom.comp (j.comp eG.toMonoidHom)
  have hpush : Alexander.IsCablePushout J (eP.symm c') (eG.symm m) p := by
    refine ⟨?_, fun H _ f x hf => ?_, fun H _ h₁ h₂ hh hc => ?_⟩
    · simp [J, hrel]
    · obtain ⟨F, hF, hFc⟩ := hex H (f.comp eG.symm.toMonoidHom) x (by simpa using hf)
      exact ⟨F.comp eP.toMonoidHom, MonoidHom.ext fun a => by
        simpa [J] using DFunLike.congr_fun hF (eG a), by simpa using hFc⟩
    · have := huniq H (h₁.comp eP.symm.toMonoidHom) (h₂.comp eP.symm.toMonoidHom)
        (MonoidHom.ext fun a => by simpa [J] using DFunLike.congr_fun hh (eG.symm a))
        (by simpa using hc)
      exact MonoidHom.ext fun a => by simpa using DFunLike.congr_fun this (eP a)
  exact ⟨P, v, c, F, Shrink.{0} G, inferInstance, eG, J, eP.symm c', hv, hFc, hFs, hminf, hpush⟩

/-- No exceptional fibre is carried onto a curve of winding at least two on the torus of a tube
about an exceptional fibre. -/
theorem not_exists_cable (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {V W : S.FibredTube} (hV : 2 ≤ V.α) (hW : 2 ≤ W.α)
    {e : ℂ × Circle → M} (he : IsOpenEmbedding e) (hWe : W.core = e '' {a | a.1 = 0})
    {p q : ℤ} (hp : 2 ≤ p) (hpq : IsCoprime p q) (g : M ≃ₜ M) :
    g '' V.core ≠ range fun z : Circle => e (((z ^ q : Circle) : ℂ), z ^ p) := by
  intro hg
  obtain ⟨PV⟩ := nonempty_exteriorPresentation hS hsmall V hV
  obtain ⟨hqV, hrV, -⟩ := PV.two_le hI
  have := PV.pathConnectedSpace
  have := PV.isTwoConeGroup.small
  obtain ⟨P, v, c, F, G, _, eG, j, c', hv, -, -, hminf, hpush⟩ :=
    exists_cable_group hI hS hsmall hW he hWe hp hpq g hg
      (boundaryMap PV.tube PV.boundary_mem (1, 1))
  obtain ⟨hq', hr', -⟩ := P.two_le hI
  set m := FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v
  have hG := P.isTwoConeGroup.map_mulEquiv eG.symm
  have hP := PV.isTwoConeGroup.map_mulEquiv
    (Shrink.mulEquiv (α := FundamentalGroup ↥V.coreᶜ
      (boundaryMap PV.tube PV.boundary_mem (1, 1)))).symm
  obtain ⟨π, -, -, hπh, hπs, -⟩ := hG.exists_proj
  let n : Fin 2 → ℕ := ![P.q, P.r]
  let ι : Monoid.CoprodI (ConeFactor P.q P.r) →*
      Monoid.CoprodI fun i => Multiplicative (ZMod (n i)) :=
    Monoid.CoprodI.lift fun b => match b with
      | false => Monoid.CoprodI.of (M := fun i => Multiplicative (ZMod (n i))) (i := 0)
      | true => Monoid.CoprodI.of (M := fun i => Multiplicative (ZMod (n i))) (i := 1)
  have hι : Surjective ι := by
    intro w
    induction w using Monoid.CoprodI.induction_on with
    | one => exact ⟨1, map_one ι⟩
    | mul a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a * b, map_mul ι a b⟩
    | of i a =>
      fin_cases i
      · exact ⟨Monoid.CoprodI.of (i := false) a, Monoid.CoprodI.lift_of _ _⟩
      · exact ⟨Monoid.CoprodI.of (i := true) a, Monoid.CoprodI.lift_of _ _⟩
  refine SeifertIsotopy.not_isCablePushout (n := n) (fun i => by fin_cases i <;> simp [n] <;> omega)
    (ι.comp π) (hι.comp hπs) (z := eG.symm P.h) (by simp [hπh])
    (fun a ha => hG.mem_zpowers_of_mem_center hq' hr' ha)
    (fun h => hminf (by simpa using eG.toMonoidHom.isOfFinOrder h))
    (fun k hk h => ?_) (by rw [abs_of_pos (by omega)]; exact hp)
    (Subgroup.mem_center_iff.2 fun a => hP.commute_fibre a)
    (fun h => one_ne_zero (hP.eq_zero_of_zpow_eq_one (by omega) (by omega)
      (show _ ^ (1 : ℤ) = 1 by rw [zpow_one]; exact h)))
    hP.closure_eq (by omega : 0 < PV.q) (by omega : 0 < PV.r)
    (by rw [eq_inv_of_mul_eq_one_left hP.rel_left]; exact inv_mem (Subgroup.zpow_mem_zpowers _ _))
    (by rw [eq_inv_of_mul_eq_one_left hP.rel_right]; exact inv_mem (Subgroup.zpow_mem_zpowers _ _))
    hpush
  have h' : m ^ k ∈ Subgroup.zpowers P.h := by
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨l, by simpa using congrArg eG hl⟩
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (P.mem_zpowers_of_zpow_mem hI v hk h')
  exact ⟨l, show eG.symm P.h ^ l = eG.symm m by rw [← map_zpow, hl]⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
/-- The solid torus of radius `r` of a tube. -/
theorem isOpenEmbedding_scale {p : ℤ} {n : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p n φ) {r : ℝ}
    (hr : 0 < r) : IsOpenEmbedding fun a : ℂ × Circle => φ ((r : ℂ) * a.1, a.2) :=
  hφ.isOpenEmbedding.comp ((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).prodCongr
    (Homeomorph.refl Circle)).isOpenEmbedding

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- Its core. -/
theorem core_toFibredTube {p : ℤ} {n : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p n φ) {r : ℝ}
    (hr : 0 < r) : (hφ.toFibredTube hr).core =
      (fun a : ℂ × Circle => φ ((r : ℂ) * a.1, a.2)) '' {a | a.1 = 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨((a.1 : ℂ), a.2), ha, rfl⟩
  · rintro _ ⟨⟨z, v⟩, hz, rfl⟩
    exact ⟨(⟨z, by simp [show z = 0 from hz]⟩, v), hz, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
  [ConnectedSpace M] in
/-- **Straightening on a torus.** A fibre that does not contract, carried onto the torus of radius
`r` of a tube, is isotopic there to a linear curve that goes forwards along the tube. -/
theorem exists_isotopic_linear_curve (f : M ≃ₜ M) (V : S.FibredTube)
    (hV : ¬(coreLoop V).Nullhomotopic) {φ : ℂ × Circle → M} {r : ℝ} (hr : 0 < r)
    (he : IsOpenEmbedding fun a : ℂ × Circle => φ ((r : ℂ) * a.1, a.2))
    (hsub : f '' V.core ⊆ φ '' {a | ‖a.1‖ = r}) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ p q : ℤ, IsCoprime p q ∧ 1 ≤ p ∧
      (f.trans h) '' V.core =
        range fun z : Circle => φ ((r : ℂ) * ((z ^ q : Circle) : ℂ), z ^ p) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsub : ∀ x ∈ f '' V.core, ∃ a : Circle × Circle, φ ((r : ℂ) * a.1, a.2) = x := fun x hx => by
    obtain ⟨a, ha, hae⟩ := hsub hx
    refine ⟨(⟨(r : ℂ)⁻¹ * a.1, mem_sphere_zero_iff_norm.2 ?_⟩, a.2), ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        show ‖a.1‖ = r from ha, inv_mul_cancel₀ hr.ne']
    · rw [← hae]
      exact congrArg φ (Prod.ext (mul_inv_cancel_left₀ hr0 a.1) rfl)
  let e : ℂ × Circle → M := fun a => φ ((r : ℂ) * a.1, a.2)
  change IsOpenEmbedding e at he
  have hnullV : ∀ g : M ≃ₜ M, ¬((g : C(M, M)).comp (coreLoop V)).Nullhomotopic := fun g h =>
    hV (by simpa [← ContinuousMap.comp_assoc] using h.comp_right (g.symm : C(M, M)))
  let cV : C(Circle, M) := (f : C(M, M)).comp (coreLoop V)
  have hcV : range cV = f '' V.core := by
    rw [← range_coreLoop, ← range_comp]
    rfl
  have hpt : ∀ z, ∃ x : Circle × Circle, e ((x.1 : ℂ), x.2) = cV z := fun z =>
    hsub _ (hcV ▸ mem_range_self z)
  choose cf hcf using hpt
  have hcc : Continuous cf := (he.isEmbedding.comp
    ((IsEmbedding.subtypeVal (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).prodMap
      IsEmbedding.id)).continuous_iff.2 (cV.continuous.congr fun z => (hcf z).symm)
  let c : C(Circle, Circle × Circle) := ⟨cf, hcc⟩
  have hc : Injective c := fun z z' h => injective_coreLoop V
    (f.injective ((hcf z).symm.trans ((congrArg (fun x : Circle × Circle =>
      e ((x.1 : ℂ), x.2)) h).trans (hcf z'))))
  let onTorus : C(Circle × Circle, M) :=
    ⟨fun x => e ((x.1 : ℂ), x.2), he.continuous.comp (by fun_prop)⟩
  have hcnull : ¬c.Nullhomotopic := fun h => hnullV f (by
    have h' := h.comp_right onTorus
    rwa [show onTorus.comp c = cV from ContinuousMap.ext hcf] at h')
  obtain ⟨P, Q, hPQ, g, ⟨F, hF, hF0, hF1⟩, hg⟩ := Canon.exists_areAmbientIsotopic_torusCurve
    (C := range c) ⟨c, (c.continuous.isClosedEmbedding hc).isEmbedding, rfl, hcnull⟩
  obtain ⟨G, hG, hGb, hG0, hGid, hG1⟩ := SeifertIsotopy.exists_radial_family F hF hF0
  obtain ⟨h₁, hh₁, hh₁e, -⟩ := SeifertIsotopy.exists_isotopicThrough_of_supported he hG hGb hG0
    ((isCompact_closedBall 0 2).prod isCompact_univ) hGid
  have himage : h₁ '' (f '' V.core) = range fun z => e (((z ^ Q : Circle) : ℂ), z ^ P) := by
    have hval : ∀ z, h₁ (cV z) = onTorus (g (c z)) := fun z => by
      rw [← hcf z, hh₁e, hG1, Prod.mk.eta, hF1]
      rfl
    rw [← hcV, ← range_comp, show (h₁ ∘ cV) = onTorus ∘ (g ∘ c) from funext hval,
      range_comp onTorus, range_comp g, hg, ← range_comp]
    rfl
  have hP0 : P ≠ 0 := by
    rintro rfl
    let δ : C(Circle, M) := onTorus.comp (Canon.torusCurve 0 Q)
    have hδ : δ.Nullhomotopic := by
      let D : C(ℂ, M) := ⟨fun z => e (z, 1), he.continuous.comp (by fun_prop)⟩
      let u : C(Circle, ℂ) :=
        ⟨fun z => ((z ^ Q : Circle) : ℂ), continuous_subtype_val.comp (continuous_zpow Q)⟩
      have hD := ((id_nullhomotopic ℂ).comp_right D).comp_left u
      convert hD using 1
      ext1 z
      simp [δ, D, u, onTorus, Canon.torusCurve]
    have hδi : Injective δ := fun z z' h => Canon.torusCurve_injective hPQ (by
      have h' := he.injective h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg Prod.snd h' :))
    refine hnullV (f.trans h₁) (nullhomotopic_of_range_subset hδi ?_ hδ)
    rw [show range (((f.trans h₁ : M ≃ₜ M) : C(M, M)).comp (coreLoop V)) = h₁ '' (f '' V.core) by
      rw [← range_coreLoop, ← range_comp, ← range_comp]; rfl, himage]
    exact Subset.rfl
  have himage' : (f.trans h₁) '' V.core = range fun z => e (((z ^ Q : Circle) : ℂ), z ^ P) := by
    rw [show ⇑(f.trans h₁) = h₁ ∘ f from rfl, image_comp, himage]
  rcases lt_or_gt_of_ne hP0 with hneg | hpos
  · refine ⟨h₁, hh₁, -P, -Q, hPQ.neg_neg, by omega, himage'.trans ?_⟩
    refine ((Equiv.inv Circle).surjective.range_comp _).symm.trans
      (congrArg range (funext fun z => ?_))
    simp [e, inv_zpow']
  · exact ⟨h₁, hh₁, P, Q, hPQ, hpos, himage'⟩

/-- **An exceptional fibre on a round torus about an exceptional fibre.** Its image is isotopic
to the core of that torus, and the multiplicities agree. -/
theorem exists_isotopic_image_core_of_subset_torus (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (hsmall : I.IsSmallBase) (f : M ≃ₜ M) (V : S.FibredTube)
    (hV : 2 ≤ V.α) {p : ℤ} {n : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p n φ) (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (hsub : f '' V.core ⊆ φ '' {a | ‖a.1‖ = r}) :
    ∃ W : S.FibredTube, V.α = W.α ∧ ∃ h : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ h 1 ∧ h '' (f '' V.core) = W.core := by
  have he := isOpenEmbedding_scale hφ hr
  set W := hφ.toFibredTube hr
  obtain ⟨h₁, hh₁, P, Q, hPQ, hP, himage⟩ := exists_isotopic_linear_curve f V
    (not_nullhomotopic_coreLoop hI hS hsmall V hV) hr he hsub
  rcases hP.eq_or_lt with rfl | h2
  · obtain ⟨h₂, hh₂, hh₂c⟩ := SeifertIsotopy.exists_isotopic_image_eq_core he (Or.inl rfl) Q
    have hcore : W.core = range fun v => φ ((r : ℂ) * 0, v) := by
      rw [show W.core = _ from core_toFibredTube hφ hr]
      refine Subset.antisymm ?_ (range_subset_iff.2 fun v => ⟨(0, v), rfl, rfl⟩)
      rintro _ ⟨⟨z, v⟩, hz, rfl⟩
      exact ⟨v, congrArg φ (Prod.ext (by simp [show z = 0 from hz]) rfl)⟩
    have himage' : (f.trans (h₁.trans h₂)) '' V.core = W.core := by
      rw [show ⇑(f.trans (h₁.trans h₂)) = h₂ ∘ (f.trans h₁) from rfl, image_comp, himage, hcore]
      exact hh₂c
    refine ⟨W, ?_, h₂ * h₁, by simpa using hh₂.mul hh₁, ?_⟩
    · exact α_eq_of_compl_homeomorph hI hS hsmall hV hn ((f.trans (h₁.trans h₂)).subtype
        fun a => by
          rw [mem_compl_iff, mem_compl_iff, ← himage',
            (f.trans (h₁.trans h₂)).injective.mem_set_image])
    · rw [← himage', ← image_comp]
      rfl
  · exact absurd himage (not_exists_cable hI hS hsmall hV hn he (core_toFibredTube hφ hr) h2 hPQ
      (f.trans h₁))

end Manifold3.SeifertFibration

end
