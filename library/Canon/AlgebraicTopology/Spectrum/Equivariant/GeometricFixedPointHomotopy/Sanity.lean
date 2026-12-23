import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPointHomotopy

open CategoryTheory OnePoint
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

noncomputable section

namespace OrthogonalGSpectrum

/-- The reflection `-1 ∈ O(1)`: the sign representation of `O(1)` on `ℝ¹` is `MonoidHom.id`. -/
def reflection : O(1) :=
  ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp only [Matrix.transpose_neg,
    Matrix.transpose_one, neg_mul_neg, mul_one]⟩

/-- For the sign representation `V = ℝ¹` of `O(1)`, `S^{V^G} = S⁰ = {0, ∞}`: the origin is fixed,
the point `1` is not. Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
theorem sphereFixed_sign :
    ((0 : Fin 1 → ℝ) : 𝕊 1) ∈ sphereFixed (MonoidHom.id O(1)) ∧
      ((fun _ => 1 : Fin 1 → ℝ) : 𝕊 1) ∉ sphereFixed (MonoidHom.id O(1)) := by
  refine ⟨fun g => by simp only [map_some, Matrix.mulVec_zero], fun h => ?_⟩
  have h1 := congrArg (fun z : 𝕊 1 => z.elim 0 fun v => v 0) (h reflection)
  simp only [map_some, elim_some] at h1
  change ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ => (1 : ℝ)) 0 = 1 at h1
  norm_num [Matrix.neg_mulVec] at h1

/-- For the trivial group, `S^{V^e} = S^V`: every point of `Sⁿ` is fixed.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
theorem sphereFixed_eq_univ_of_subsingleton {G : Type} [Group G] [TopologicalSpace G]
    [Subsingleton G] {n : ℕ} (ρ : G →* O(n)) : sphereFixed ρ = Set.univ := by
  refine Set.eq_univ_of_forall fun u g => ?_
  have e : Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) = id := funext Matrix.one_mulVec
  rw [Subsingleton.elim g 1, map_one, OneMemClass.coe_one, e, OnePoint.map_id, id]

variable {G : Type} [Group G] [TopologicalSpace G]
  (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- For the trivial group, `Φ^e : π₀^e(X) → Φ^e_0(X)` is onto: every class of `Φ^e_0(X)` is the
class of a `G`-map. Catalogue: ht-con-geometric-fixed-point-map. -/
theorem geometricFixedPointMap_surjective_of_subsingleton [Subsingleton G]
    (X : OrthogonalGSpectrum.{u} G) : Function.Surjective (geometricFixedPointMap U ρU X) := by
  refine Quot.ind ?_
  rintro ⟨F, f⟩
  have hmem : ∀ u, u ∈ sphereFixed F.ρ := fun u => by
    rw [sphereFixed_eq_univ_of_subsingleton]; trivial
  exact ⟨Quot.mk _ ⟨F, ⟨fun u => f.toFun ⟨u, hmem u⟩,
    f.continuous_toFun.comp (continuous_id.subtype_mk _), f.map_infty, fun g u => by
      rw [f.fixed]; exact congrArg f.toFun (Subtype.ext (hmem u g))⟩⟩, rfl⟩

/-- For the trivial group, `Φ^e : π₀^e(X) → Φ^e_0(X)` is a bijection. The
left inverse lifts a fixed map on `S^{V^e} = S^V` to a `G`-map; each `GeometricRel` step lifts to a
`StableRel` step (at `g = 1` equivariance is automatic, and an extension `e` of `f` is `f`).
Catalogue: ht-def-geometric-fixed-point-homotopy-groups, ht-con-geometric-fixed-point-map. -/
theorem geometricFixedPointMap_bijective_of_subsingleton [Subsingleton G]
    (X : OrthogonalGSpectrum.{u} G) : Function.Bijective (geometricFixedPointMap U ρU X) := by
  refine ⟨?_, geometricFixedPointMap_surjective_of_subsingleton U ρU X⟩
  have hmem : ∀ {n} (ρ : G →* O(n)) u, u ∈ sphereFixed ρ :=
    fun ρ u => by rw [sphereFixed_eq_univ_of_subsingleton]; trivial
  let lift : ∀ F : Frame U ρU, FixedMap X F.ρ → GMap X F.ρ := fun F f =>
    ⟨fun u => f.toFun ⟨u, hmem _ u⟩, f.continuous_toFun.comp (continuous_id.subtype_mk _),
      f.map_infty, fun g u => by
        rw [f.fixed]; exact congrArg f.toFun (Subtype.ext (hmem _ u g))⟩
  let back : X.geometricFixedPointHomotopyGroupZero U ρU → X.stableHomotopyGroupZero U ρU :=
    Quot.lift (fun p => Quot.mk _ ⟨p.1, lift p.1 p.2⟩) (by
      rintro _ _ (⟨F, f, f', H, hH, h0, hfix, h1, h2⟩ | ⟨F, F', m, h, C, f, f', hC, e, he, hf⟩)
      · exact Quot.sound (.homotopy _ _ _ ⟨fun p => H (p.1, ⟨p.2, hmem _ p.2⟩),
          hH.comp (continuous_fst.prodMk (continuous_snd.subtype_mk _)), fun t => h0 t,
          fun t g u => (congrArg (fun z => H (t, z)) (Subtype.ext (hmem _ u g))).trans
            (hfix t ⟨u, hmem _ u⟩ g).symm, fun u => h1 _, fun u => h2 _⟩)
      · have hfe : (lift F f).toFun = e := funext fun u => (he ⟨u, hmem _ u⟩).symm
        exact Quot.sound (.stabilization _ _ m h C _ _ hC (funext fun w => by
          rw [hfe]; exact hf ⟨w, hmem _ w⟩)))
  have hleft : ∀ x, back (geometricFixedPointMap U ρU X x) = x := Quot.ind fun _ => rfl
  exact Function.LeftInverse.injective hleft

/-- `Φ^G[f]` only depends on `f` on `S^{V^G}`: `G`-maps agreeing on the fixed points have the same
image. Catalogue: ht-con-geometric-fixed-point-map. -/
theorem geometricFixedPointMap_congr_fixed (X : OrthogonalGSpectrum.{u} G) {F : Frame U ρU}
    (f f' : GMap X F.ρ) (h : ∀ u ∈ sphereFixed F.ρ, f.toFun u = f'.toFun u) :
    geometricFixedPointMap U ρU X (Quot.mk (StableRel U ρU X) ⟨F, f⟩) =
      geometricFixedPointMap U ρU X (Quot.mk (StableRel U ρU X) ⟨F, f'⟩) :=
  congrArg (fun g => Quot.mk (GeometricRel U ρU X) ⟨F, g⟩)
    (FixedMap.ext (funext fun u => h u.1 u.2))

/-- For `Σ^∞_+ Y` and a `G`-fixed `y`, `Φ^G σ[y]` is the class of `S⁰ → (S⁰ ∧ Y₊)^G`,
`0 ↦ 0 ∧ y`, at `0 ∈ s(U)`. Catalogue: ht-con-geometric-fixed-point-map. -/
theorem geometricFixedPointMap_stabilizationMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (y : MulAction.fixedPoints G Y) :
    geometricFixedPointMap U ρU S.spectrum (S.stabilizationMap U ρU (Quotient.mk _ y)) =
      Quot.mk _ ⟨Frame.zero U ρU, (GMap.ofFixed S.spectrum (S.unit y) fun g =>
        (S.unit_smul g y).trans (congrArg S.unit (y.2 g))).toFixedMap⟩ :=
  rfl

variable {U ρU} {K : Type} [Group K] [TopologicalSpace K] {U' : Type} [NormedAddCommGroup U']
  [InnerProductSpace ℝ U'] {ρU' : K →* (U' ≃ₗᵢ[ℝ] U')}

/-- Inflation commutes with the geometric fixed-point map: `α^* ∘ Φ^G = Φ^K ∘ α^*`
(Proposition 3.3.5 (iii)).
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
theorem geometricInflation_geometricFixedPointMap (α : K →* G) (hα : Continuous α)
    (hs : Function.Surjective α) (ψ : U →ₗᵢ[ℝ] U') (hψ : ∀ k u, ψ (ρU (α k) u) = ρU' k (ψ u))
    (X : OrthogonalGSpectrum.{u} G) (x : X.stableHomotopyGroupZero U ρU) :
    geometricInflation α hα hs ψ hψ X (geometricFixedPointMap U ρU X x) =
      geometricFixedPointMap U' ρU' (X.resAlong α hα) (stablePullback α hα ψ hψ X x) := by
  change Quot (StableRel U ρU X) at x
  induction x using Quot.ind
  rfl

/-- Inflation is transitive: `β^* ∘ α^* = (αβ)^*` (Proposition 3.3.5 (i)).
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
theorem geometricInflation_comp {L : Type} [Group L] [TopologicalSpace L] {U'' : Type}
    [NormedAddCommGroup U''] [InnerProductSpace ℝ U''] {ρU'' : L →* (U'' ≃ₗᵢ[ℝ] U'')}
    (α : K →* G) (hα : Continuous α) (hsα : Function.Surjective α) (ψ : U →ₗᵢ[ℝ] U')
    (hψ : ∀ k u, ψ (ρU (α k) u) = ρU' k (ψ u)) (β : L →* K) (hβ : Continuous β)
    (hsβ : Function.Surjective β) (ψ' : U' →ₗᵢ[ℝ] U'')
    (hψ' : ∀ l u, ψ' (ρU' (β l) u) = ρU'' l (ψ' u)) (X : OrthogonalGSpectrum.{u} G)
    (x : X.geometricFixedPointHomotopyGroupZero U ρU) :
    geometricInflation β hβ hsβ ψ' hψ' (X.resAlong α hα) (geometricInflation α hα hsα ψ hψ X x) =
      geometricInflation (α.comp β) (hα.comp hβ) (hsα.comp hsβ) (ψ'.comp ψ)
        (fun l u => by simp only [LinearIsometry.coe_comp, Function.comp_apply,
          MonoidHom.comp_apply, hψ, hψ']) X x := by
  change Quot (GeometricRel U ρU X) at x
  induction x using Quot.ind
  rfl

variable [ContinuousMul G] (U ρU) (H : Subgroup G)

omit [TopologicalSpace G] [ContinuousMul G] in
/-- `c_n(h) = n⁻¹hn` (conjugation into `H`, not `nhn⁻¹`), at `n ∈ N_G(H)`, `h ∈ H`.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
theorem weylConj_apply (n : Subgroup.normalizer (H : Set G)) (h : H) :
    (weylConj H n h : G) = (n : G)⁻¹ * h * n :=
  rfl

/-- `n⋆[V, f] = [nV, l_n ∘ f]`: the translate is represented at the translated frame by
`u ↦ n · f(u)`. Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
theorem weylTranslation_mk (n : Subgroup.normalizer (H : Set G)) (X : OrthogonalGSpectrum.{u} G)
    (F : Frame U (ρU.comp H.subtype))
    (f : FixedMap (X.resAlong H.subtype continuous_subtype_val) F.ρ) :
    ∃ f' : FixedMap _ (F.ρ.comp (weylConj H n)),
      weylTranslation U ρU H n X (Quot.mk _ ⟨F, f⟩) =
        Quot.mk _ ⟨F.pullback (weylConj H n) (ρU n).toLinearIsometry (fun k u => by
          change (ρU n * ρU ((n : G)⁻¹ * k * n)) u = (ρU k * ρU n) u
          rw [← map_mul, ← map_mul]; simp only [mul_assoc, mul_inv_cancel_left]), f'⟩ ∧
      ∀ u u', u.1 = u'.1 → f'.toFun u = (X.obj.ρ n).f _ (f.toFun u') :=
  ⟨_, rfl, fun _ _ h => congrArg _ (congrArg f.toFun (Subtype.ext h))⟩

/-- A `W_G H`-action on `Φ^H_0(X)` is unique: its value at `[n]` is forced to be `n⋆`.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
theorem WeylAction.smul_unique (X : OrthogonalGSpectrum.{u} G) (A B : WeylAction U ρU H X) :
    A.smul = B.smul := by
  funext w x
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [A.smul_mk, B.smul_mk]

omit [ContinuousMul G] in
/-- The `L`-component of `Φ_total[V, f]` is the class of `f` restricted to `S^{V^L}`, at the
frame of `V` restricted to `L`. Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
theorem totalGeometricFixedPointMap_mk {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (R : Set (Subgroup G))
    (hR : ∀ L ∈ R, IsClosed (L : Set G) ∧ Finite (Subgroup.normalizer (L : Set G) ⧸
      Subgroup.subgroupOf L (Subgroup.normalizer (L : Set G))))
    (hrep : ∀ L : Subgroup G, IsClosed (L : Set G) → Finite (Subgroup.normalizer (L : Set G) ⧸
      Subgroup.subgroupOf L (Subgroup.normalizer (L : Set G))) →
      ∃! L' : Subgroup G, L' ∈ R ∧ ∃ g : G, L = L'.map (MulAut.conj g).toMonoidHom)
    (F : Frame U ρU) (f : GMap S.spectrum F.ρ) (L : R) :
    totalGeometricFixedPointMap U ρU S R hR hrep (Quot.mk _ ⟨F, f⟩) L =
      Quot.mk _ ⟨F.pullback (L : Subgroup G).subtype (ρU' := ρU.comp (L : Subgroup G).subtype)
        LinearIsometry.id (fun _ _ => rfl),
        ⟨fun u => f.toFun u.1, f.continuous_toFun.comp continuous_subtype_val, f.map_infty,
          fun u g => (f.equivariant (g : G) u.1).symm.trans (congrArg f.toFun (u.2 g))⟩⟩ :=
  rfl

omit [ContinuousMul G] in
/-- For `Σ^∞_+ Y` and a `G`-fixed `y`, the `L`-component of `Φ_total σ[y]` is the class of the
restriction of `S⁰ → S⁰ ∧ Y₊, 0 ↦ 0 ∧ y` at `0 ∈ s(U)`, not the basepoint class.
Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
theorem totalGeometricFixedPointMap_stabilizationMap {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (S : SuspensionSpectrum.{u} Y) (R : Set (Subgroup G))
    (hR : ∀ L ∈ R, IsClosed (L : Set G) ∧ Finite (Subgroup.normalizer (L : Set G) ⧸
      Subgroup.subgroupOf L (Subgroup.normalizer (L : Set G))))
    (hrep : ∀ L : Subgroup G, IsClosed (L : Set G) → Finite (Subgroup.normalizer (L : Set G) ⧸
      Subgroup.subgroupOf L (Subgroup.normalizer (L : Set G))) →
      ∃! L' : Subgroup G, L' ∈ R ∧ ∃ g : G, L = L'.map (MulAut.conj g).toMonoidHom)
    (y : MulAction.fixedPoints G Y) (L : R) :
    totalGeometricFixedPointMap U ρU S R hR hrep (S.stabilizationMap U ρU (Quotient.mk _ y)) L =
      Quot.mk _ ⟨(Frame.zero U ρU).pullback (L : Subgroup G).subtype
          (ρU' := ρU.comp (L : Subgroup G).subtype) LinearIsometry.id (fun _ _ => rfl),
        ⟨fun u => u.1.elim (S.spectrum.obj.V.base 0) fun _ => S.unit y,
          (GMap.ofFixed S.spectrum (S.unit y) fun g => (S.unit_smul g y).trans
            (congrArg S.unit (y.2 g))).continuous_toFun.comp continuous_subtype_val, rfl,
          fun u g => ((((GMap.ofFixed S.spectrum (S.unit y) fun g => (S.unit_smul g y).trans
            (congrArg S.unit (y.2 g))).pullback (L : Subgroup G).subtype
              continuous_subtype_val).toFixedMap).fixed u g)⟩⟩ :=
  rfl

omit [ContinuousMul G] in
/-- The `L`-component of `Φ_total[V, f]`, at every closed `L` with finite Weyl group, is the class
of `f` restricted to `S^{V^L}`, at the frame of `V` restricted to `L`.
Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
theorem geometricFixedPointTotal_mk {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (F : Frame U ρU) (f : GMap S.spectrum F.ρ)
    (L : {L : Subgroup G // IsClosed (L : Set G) ∧ Finite (Subgroup.normalizer (L : Set G) ⧸
      Subgroup.subgroupOf L (Subgroup.normalizer (L : Set G)))}) :
    geometricFixedPointTotal U ρU S (Quot.mk _ ⟨F, f⟩) L =
      Quot.mk _ ⟨F.pullback (L : Subgroup G).subtype (ρU' := ρU.comp (L : Subgroup G).subtype)
        LinearIsometry.id (fun _ _ => rfl),
        ⟨fun u => f.toFun u.1, f.continuous_toFun.comp continuous_subtype_val, f.map_infty,
          fun u g => (f.equivariant (g : G) u.1).symm.trans (congrArg f.toFun (u.2 g))⟩⟩ :=
  rfl

/-- For `G = S₃` (discrete), `Φ_total` has factors at two DISTINCT CONJUGATE subgroups, the
stabilizers of `2` and of `1`, and each is `Φ^K(res^G_K y)`: the product is not indexed by one
subgroup per conjugacy class. Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
theorem geometricFixedPointTotal_conjugate_factors [TopologicalSpace (Equiv.Perm (Fin 3))]
    [DiscreteTopology (Equiv.Perm (Fin 3))] {Y : Type u} [TopologicalSpace Y]
    [MulAction (Equiv.Perm (Fin 3)) Y] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρV : Equiv.Perm (Fin 3) →* (V ≃ₗᵢ[ℝ] V))
    (S : SuspensionSpectrum.{u} (G := Equiv.Perm (Fin 3)) Y)
    (y : S.spectrum.stableHomotopyGroupZero V ρV) :
    ∃ L₁ L₂ : {L : Subgroup (Equiv.Perm (Fin 3)) // IsClosed (L : Set (Equiv.Perm (Fin 3))) ∧
        Finite (Subgroup.normalizer (L : Set (Equiv.Perm (Fin 3))) ⧸
          Subgroup.subgroupOf L (Subgroup.normalizer (L : Set (Equiv.Perm (Fin 3)))))},
      L₁ ≠ L₂ ∧ (∃ g : Equiv.Perm (Fin 3),
        (L₁ : Subgroup (Equiv.Perm (Fin 3))) = (L₂ : Subgroup (Equiv.Perm (Fin 3))).map
          (MulAut.conj g).toMonoidHom) ∧
      geometricFixedPointTotal V ρV S y L₁ = geometricFixedPointMap _ _ _ (stablePullback
        (ρU' := ρV.comp (L₁ : Subgroup (Equiv.Perm (Fin 3))).subtype)
        (L₁ : Subgroup (Equiv.Perm (Fin 3))).subtype continuous_subtype_val LinearIsometry.id
        (fun _ _ => rfl) _ y) ∧
      geometricFixedPointTotal V ρV S y L₂ = geometricFixedPointMap _ _ _ (stablePullback
        (ρU' := ρV.comp (L₂ : Subgroup (Equiv.Perm (Fin 3))).subtype)
        (L₂ : Subgroup (Equiv.Perm (Fin 3))).subtype continuous_subtype_val LinearIsometry.id
        (fun _ _ => rfl) _ y) := by
  refine ⟨⟨MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3), isClosed_discrete _,
    inferInstance⟩, ⟨MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3), isClosed_discrete _,
    inferInstance⟩, fun he => ?_, ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩, rfl, rfl⟩
  · have h1 : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
      rw [MulAction.mem_stabilizer_iff]; decide
    rw [show MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) from congrArg Subtype.val he,
      MulAction.mem_stabilizer_iff] at h1
    exact absurd h1 (by decide)
  · rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    rfl

end OrthogonalGSpectrum
