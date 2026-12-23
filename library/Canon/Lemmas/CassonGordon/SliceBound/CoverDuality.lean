/-
Duality of the primitive cohomology of a finite covering of a closed oriented three-manifold.
-/
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Canon.Lemmas.CassonGordon.CyclicCoverBound.PrimitivePart
import Canon.Lemmas.CassonGordon.CyclicCoverBound.SignatureBound
import Canon.Lemmas.CassonGordon.SliceCover.CharacterCover
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitiveEnd
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Duality.Oriented.EulerOdd

/-!
# Primitive cohomology of a covering of a three-manifold

On a closed oriented manifold a homeomorphism of finite order which keeps the orientation has
primitive parts of the same dimension in complementary degrees.  In degree zero there is none as
soon as a power of exponent not divisible by the order moves every point inside its path
component; for a covering this is so when that power is a value of the holonomy.  So a finite
covering of a closed oriented three-manifold has no primitive cohomology in degree three and as
much in degree two as in degree one.

## Main results

* `CassonGordon.finrank_primitivePart_eq_of_add_eq`.
* `CassonGordon.joined_smul_fundamentalGroupToMulOpposite`.
* `CassonGordon.primitivePart_cover_two_three`.
* `CassonGordon.exists_holonomy_eq_pow`: such a power for the holonomy of a character.
-/

open Set Topology AlgebraicTopology Module MulOpposite

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- The iterates of a map give the powers of the map of cohomology. -/
theorem map_pow_eq_map_of_iterate {f f' : C(X, X)} {m : ℕ} (h : ∀ x, f' x = (f : X → X)^[m] x)
    (k : ℕ) : (singularCohomologyB.map ℚ ℚ k f : Module.End ℚ _) ^ m =
      singularCohomologyB.map ℚ ℚ k f' := by
  induction m generalizing f' with
  | zero =>
    rw [pow_zero, show f' = ContinuousMap.id X from ContinuousMap.ext h,
      singularCohomologyB.map_id]
    rfl
  | succ m ih =>
    rw [pow_succ', ih (f' := ⟨(f : X → X)^[m], f.continuous.iterate m⟩) fun _ => rfl,
      show f' = (⟨(f : X → X)^[m], f.continuous.iterate m⟩ : C(X, X)).comp f from
        ContinuousMap.ext fun x => (h x).trans (Function.iterate_succ_apply _ m x),
      singularCohomologyB.map_comp]
    rfl

/-- A map which moves each point inside its path component is the identity on cohomology of
degree zero. -/
theorem map_zero_eq_one_of_joined (f : C(X, X)) (h : ∀ x, Joined x (f x)) :
    (singularCohomologyB.map ℚ ℚ 0 f : Module.End ℚ _) = 1 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  rw [← SingularSimplex.vertexAt_toSSetObj₀Equiv σ]
  generalize TopCat.toSSetObj₀Equiv (X := TopCat.of X) σ = x
  exact (congrArg (φ : singularCochain X ℚ 0)
    (SingularSimplex.ext_toMap fun _ => rfl : _ = SingularSimplex.vertexAt (f x))).trans
    (mem_singularCocycles_zero_iff.1 φ.2 x (f x) (h x)).symm

/-- If a power of exponent not divisible by `N` moves each point inside its path component there
is no primitive part in degree zero. -/
theorem primitivePart_zero_eq_bot_of_joined {f : C(X, X)} {N m : ℕ} (hN : 0 < N) (hm : ¬N ∣ m)
    (h : ∀ x, Joined x ((f : X → X)^[m] x)) :
    primitivePart N (singularCohomologyB.map ℚ ℚ 0 f) = ⊥ :=
  primitivePart_eq_bot_of_pow_eq_one hN hm <|
    (map_pow_eq_map_of_iterate (f' := ⟨(f : X → X)^[m], f.continuous.iterate m⟩)
      (fun _ => rfl) 0).trans (map_zero_eq_one_of_joined _ h)

/-- On a compact space every cocycle has compact support: the map from cohomology to cohomology
with compact support. -/
abbrev toCompactSupportCohomology [T2Space X] [CompactSpace X] (q : ℕ) :
    singularCohomologyB ℚ X ℚ q →ₗ[ℚ]
      Submodule.Subquotient (compactSupportCocycles (univ : Set X) q)
        (compactSupportCoboundaries univ q) :=
  Submodule.mapQ ((singularCoboundariesB ℚ X ℚ q).submoduleOf (singularCocyclesB ℚ X ℚ q)) _
    (Submodule.inclusion fun _ hφ => mem_compactSupportCocycles_univ hφ)
    fun φ hφ => by
      show (φ : singularCochain X ℚ q) ∈ compactSupportCoboundaries univ q
      rw [AlgebraicTopology.Oriented.compactSupportCoboundaries_univ_eq]
      exact hφ

/-- On a compact space cohomology is cohomology with compact support. -/
theorem bijective_toCompactSupportCohomology [T2Space X] [CompactSpace X] (q : ℕ) :
    Function.Bijective (toCompactSupportCohomology (X := X) q) := by
  refine ⟨(injective_iff_map_eq_zero (toCompactSupportCohomology (X := X) q)).2
    fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h := (Submodule.Quotient.mk_eq_zero _).1 hy
    change φ ∈ compactSupportCoboundaries univ q at h
    rwa [AlgebraicTopology.Oriented.compactSupportCoboundaries_univ_eq] at h
  · obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨φ, hφ.2⟩, rfl⟩

/-- The cohomology of a closed oriented manifold is finite-dimensional, since in complementary
degrees each space is the dual of the other. -/
theorem finiteDimensional_cohomology_of_isOrientation [T2Space X] [CompactSpace X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) (hn : n ≠ 0) {j q : ℕ}
    (hjq : j + q = n) : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ j) := by
  have key : ∀ a b : ℕ, a + b = n → Module.rank ℚ (singularCohomologyB ℚ X ℚ a) =
      Module.rank ℚ (singularCohomologyB ℚ X ℚ b →ₗ[ℚ] ℚ) := by
    intro a b hab
    let e := LinearEquiv.ofBijective (toCompactSupportCohomology (X := X) b)
      (bijective_toCompactSupportCohomology b)
    let D := LinearEquiv.ofBijective (AlgebraicTopology.Oriented.cohomologyCupPairing hO hab)
      ⟨AlgebraicTopology.Oriented.cohomologyCupPairing_injective hO hn hab,
        AlgebraicTopology.Oriented.cohomologyCupPairing_surjective hO hn hab⟩
    exact D.rank_eq.trans e.dualMap.rank_eq
  by_contra h
  have hj : Cardinal.aleph0 ≤ Module.rank ℚ (singularCohomologyB ℚ X ℚ j) :=
    not_lt.1 fun h' => h (Module.rank_lt_aleph0_iff.1 h')
  have h1 := (rank_lt_rank_dual hj).trans_eq (key q j ((add_comm q j).trans hjq)).symm
  have h2 := (rank_lt_rank_dual (hj.trans h1.le)).trans_eq (key j q hjq).symm
  exact lt_asymm h1 h2

/-- **Duality of the primitive parts.**  A homeomorphism of order `N` of a closed oriented
manifold, whose inverse keeps the orientation, has primitive parts of the same dimension in
complementary degrees. -/
theorem finrank_primitivePart_eq_of_add_eq [T2Space X] [CompactSpace X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) (hn : n ≠ 0) {N : ℕ} (hN : 0 < N)
    (f : X ≃ₜ X) (hf : MapsOrientation (f.symm : C(X, X)) O O) (hfN : ∀ x, (f : X → X)^[N] x = x)
    {j q : ℕ} (hjq : j + q = n) :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ j (f : C(X, X)))) =
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ q (f : C(X, X)))) := by
  let Φ := toCompactSupportCohomology (X := X) q
  have hΦ : Function.Bijective Φ := bijective_toCompactSupportCohomology q
  let e := LinearEquiv.ofBijective Φ hΦ
  let B := (AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq).compl₂ Φ
  refine finrank_primitivePart_eq_of_pairing hN B ?_ ?_ (map_pow_eq_one (f := (f : C(X, X))) hfN j)
    (map_pow_eq_one (f := (f : C(X, X))) hfN q) fun x y => ?_
  · exact fun a b h => AlgebraicTopology.Oriented.cohomologyCupPairing_injective hO hn hjq (LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := hΦ.2 y
      exact LinearMap.congr_fun h y)
  · intro l
    obtain ⟨x, hx⟩ := AlgebraicTopology.Oriented.cohomologyCupPairing_surjective hO hn hjq (l ∘ₗ e.symm.toLinearMap)
    refine ⟨x, LinearMap.ext fun y => ?_⟩
    show AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq x (e y) = l y
    rw [hx, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  · show AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq _ (Φ _) = AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq x (Φ y)
    rw [← AlgebraicTopology.Oriented.cohomologyCupPairing_map hO hjq f hf x (Φ y)]
    congr 1
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rfl

variable {E G M : Type} [TopologicalSpace E] [TopologicalSpace M] [CommGroup G] [MulAction G E]
  {π : C(E, M)}

/-- The value of the holonomy at a loop moves every point inside its path component, when the
base is path-connected and the group commutative. -/
theorem joined_smul_fundamentalGroupToMulOpposite [PathConnectedSpace M]
    (hπ : IsQuotientCoveringMap π G) {x₀ : M} (e₀ : π ⁻¹' {x₀}) (γ : FundamentalGroup M x₀)
    (x : E) : Joined x ((hπ.fundamentalGroupToMulOpposite e₀ γ).unop • x) := by
  have hcs := hπ.toContinuousConstSMul
  -- a lifted path joins the point to a translate of the base point
  have hlift : ∀ {y : M} (x : π ⁻¹' {y}) {z : M} (w : Path y z),
      Joined (x : E) (hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk w) x : E) := by
    intro y x z w
    have h0 : (w : C(unitInterval, M)) 0 = π x.1 := w.source.trans x.2.symm
    rw [hπ.isCoveringMap.monodromy_mk_eq_of_lift w x
      (Γ := hπ.isCoveringMap.liftPath w x.1 h0)
      (hπ.isCoveringMap.liftPath w x.1 h0).continuous
      (congrFun (hπ.isCoveringMap.liftPath_lifts w x.1 h0))
      (hπ.isCoveringMap.liftPath_zero w x.1 h0)]
    exact ⟨⟨hπ.isCoveringMap.liftPath w x.1 h0, hπ.isCoveringMap.liftPath_zero w x.1 h0, rfl⟩⟩
  have he : Joined (e₀ : E) ((hπ.fundamentalGroupToMulOpposite e₀ γ).unop • (e₀ : E)) := by
    rw [hπ.unop_fundamentalGroupToMulOpposite_smul]
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    exact hlift e₀ δ
  let w := PathConnectedSpace.somePath (π x) x₀
  have hx := hlift ⟨x, rfl⟩ w
  obtain ⟨h, hh⟩ := hπ.apply_eq_iff_mem_orbit.1
    ((hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk w) ⟨x, rfl⟩).2.trans e₀.2.symm)
  set k := (hπ.fundamentalGroupToMulOpposite e₀ γ).unop
  rw [← hh] at hx
  refine hx.trans ?_
  refine (he.map (hcs.continuous_const_smul h)).trans ?_
  rw [smul_comm h k]
  exact (hx.map (hcs.continuous_const_smul k)).symm

variable [Finite G] [T2Space M] [CompactSpace M] {O : singularChain M 3 → M → Prop}

/-- **Degrees two and three of a covering.**  For a covering of a closed oriented three-manifold
with finite commutative group, of which a power of exponent not divisible by the order of `g` is
a value of the holonomy, `g` has no primitive part in degree three and in degree two one of the
same finite dimension as in degree one. -/
theorem primitivePart_cover_two_three [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [ContinuousConstSMul G E]
    (hπ : IsQuotientCoveringMap π G) (hO : IsOrientation O) {x₀ : M} (e₀ : π ⁻¹' {x₀}) (g : G)
    {m : ℕ} (hm : ¬orderOf g ∣ m) (γ : FundamentalGroup M x₀)
    (hγ : (hπ.fundamentalGroupToMulOpposite e₀ γ).unop = g ^ m) :
    FiniteDimensional ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 2
        ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)))) ∧
      finrank ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 2
          ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)))) =
        finrank ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 1
          ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)))) ∧
      primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 3
        ((Homeomorph.smul g : E ≃ₜ E) : C(E, E))) = ⊥ := by
  have : T2Space E := hπ.isCoveringMap.t2Space
  have : CompactSpace E := hπ.compactSpace_of_finite
  have hN := orderOf_pos g
  have hit : ∀ (i : ℕ) (x : E), (Homeomorph.smul g : E ≃ₜ E)^[i] x = g ^ i • x := fun i x =>
    congrFun (smul_iterate g i) x
  have hgN : ∀ x : E, (Homeomorph.smul g : E ≃ₜ E)^[orderOf g] x = x := fun x => by
    rw [hit, pow_orderOf_eq_one, one_smul]
  have hOE := hO.pullback hπ.isCoveringMap.isLocalHomeomorph
  have h2 := finiteDimensional_cohomology_of_isOrientation hOE (by decide)
    (show 2 + 1 = 3 from rfl)
  have h3 := finiteDimensional_cohomology_of_isOrientation hOE (by decide)
    (show 3 + 0 = 3 from rfl)
  have hgO : MapsOrientation ((Homeomorph.smul g : E ≃ₜ E).symm : C(E, E))
      (pullbackOrientation π O) (pullbackOrientation π O) := by
    have h := mapsOrientation_smul_pullback hπ O g⁻¹
    rwa [show ((Homeomorph.smul g⁻¹ : E ≃ₜ E) : C(E, E)) =
      ((Homeomorph.smul g : E ≃ₜ E).symm : C(E, E)) from ContinuousMap.ext fun _ => rfl] at h
  refine ⟨inferInstance, finrank_primitivePart_eq_of_add_eq hOE (by decide) hN _ hgO hgN rfl,
    Submodule.finrank_eq_zero.1 ?_⟩
  rw [finrank_primitivePart_eq_of_add_eq hOE (by decide) hN _ hgO hgN (show 3 + 0 = 3 from rfl),
    primitivePart_zero_eq_bot_of_joined hN hm fun x => ?_, finrank_bot]
  show Joined x ((Homeomorph.smul g : E ≃ₜ E)^[m] x)
  rw [hit, ← hγ]
  exact joined_smul_fundamentalGroupToMulOpposite hπ e₀ γ x

omit [Finite G] [T2Space M] [CompactSpace M] [CommGroup G] [MulAction G E] in
/-- The holonomy of a non-zero character in a cyclic group takes the value of a power of exponent
not divisible by the order of any generator. -/
theorem exists_holonomy_eq_pow [PathConnectedSpace M] {n : ℕ} [NeZero n]
    [MulAction (Multiplicative (ZMod n)) E] (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod n)))
    {x₀ : M} (e₀ : π ⁻¹' {x₀})
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ZMod n) (hχ : χ ≠ 0)
    (hmon : ∀ γ : FundamentalGroup M x₀, hπ.fundamentalGroupToMulOpposite e₀ γ =
      op (Multiplicative.ofAdd (χ (intLoopClass x₀ (Additive.ofMul γ)))))
    (g : Multiplicative (ZMod n)) (hg : orderOf g = n) :
    ∃ (m : ℕ) (γ : FundamentalGroup M x₀), ¬orderOf g ∣ m ∧
      (hπ.fundamentalGroupToMulOpposite e₀ γ).unop = g ^ m := by
  obtain ⟨c, hc⟩ := DFunLike.ne_iff.1 hχ
  obtain ⟨δ, rfl⟩ := intLoopClass_surjective x₀ c
  have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hg, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2
    (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (χ (intLoopClass x₀ δ))))
  refine ⟨m, δ.toMul, fun hd => hc ?_, ?_⟩
  · have h1 := (orderOf_dvd_iff_pow_eq_one.1 hd)
    rw [show g ^ m = Multiplicative.ofAdd (χ (intLoopClass x₀ δ)) from hm] at h1
    exact ofAdd_eq_one.1 h1
  · rw [hmon]
    exact hm.symm

end CassonGordon
