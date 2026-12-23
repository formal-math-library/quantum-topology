import Canon.AlgebraicTopology.Spectrum.Equivariant.MackeyFunctor
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints

open CategoryTheory OnePoint unitInterval
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)
local notation "W[" H "]" =>
  Subgroup.normalizer (H : Set _) ⧸ Subgroup.subgroupOf H (Subgroup.normalizer (H : Set _))

noncomputable section

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] {K : Type} [Group K] [TopologicalSpace K]

/-- The fixed points `S^{V^G} = (S^V)^G ⊆ Sⁿ` of a representation `ρ : G →* O(n)`.
See more: Schwede, Global homotopy theory, Definition 3.3.1.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
def sphereFixed {n : ℕ} (ρ : G →* O(n)) : Set (𝕊 n) :=
  {u | ∀ g, OnePoint.map (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec u = u}

/-- See more: Schwede, Global homotopy theory, Definition 3.3.1.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
@[ext]
structure FixedMap (X : OrthogonalGSpectrum.{u} G) {n : ℕ} (ρ : G →* O(n)) where
  toFun : sphereFixed ρ → X.obj.V.X n
  continuous_toFun : Continuous toFun
  map_infty : toFun ⟨∞, fun _ => rfl⟩ = X.obj.V.base n
  fixed : ∀ u g, X.diagonalAct ρ g (toFun u) = toFun u

/-- Based (non-equivariant) homotopy of maps `S^{V^G} → X(V)^G`.
See more: Schwede, Global homotopy theory, Definition 3.3.1.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
def FixedMap.Homotopic {X : OrthogonalGSpectrum.{u} G} {n : ℕ} {ρ : G →* O(n)}
    (f f' : FixedMap X ρ) : Prop :=
  ∃ H : I × sphereFixed ρ → X.obj.V.X n, Continuous H ∧
    (∀ t, H (t, ⟨∞, fun _ => rfl⟩) = X.obj.V.base n) ∧
    (∀ t u g, X.diagonalAct ρ g (H (t, u)) = H (t, u)) ∧ (∀ u, H (0, u) = f.toFun u) ∧
    ∀ u, H (1, u) = f'.toFun u

variable (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- The relation presenting `colim_{V ∈ s(U)} [S^{V^G}, X(V)^G]`: homotopy at a frame, and
`(V, f) ∼ (W, f')` when `f'` is the stabilization `C_* e` (on `S^{W^G}`) of some `e : Sⁿ → X n`
extending `f`, for `C` as in `StableRel`.
See more: Schwede, Global homotopy theory, Definition 3.3.1.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
inductive GeometricRel (X : OrthogonalGSpectrum.{u} G) :
    (Σ F : Frame U ρU, FixedMap X F.ρ) → (Σ F : Frame U ρU, FixedMap X F.ρ) → Prop
  | homotopy (F : Frame U ρU) (f f' : FixedMap X F.ρ) : f.Homotopic f' →
      GeometricRel X ⟨F, f⟩ ⟨F, f'⟩
  | stabilization (F F' : Frame U ρU) (m : ℕ) (h : m + F.n = F'.n) (C : O(F'.n))
      (f : FixedMap X F.ρ) (f' : FixedMap X F'.ρ)
      (hC : ∀ y : Fin F.n → ℝ, ∑ i, ((C : Matrix (Fin F'.n) (Fin F'.n) ℝ) *ᵥ
        (Fin.append (0 : Fin m → ℝ) y ∘ Fin.cast h.symm)) i • F'.v i = ∑ i, y i • F.v i)
      (e : 𝕊 F.n → X.obj.V.X F.n) (he : ∀ u, e u.1 = f.toFun u)
      (hf : ∀ w, f'.toFun w = OrthogonalSpectrum.stabilization X.obj.V h C e w.1) :
      GeometricRel X ⟨F, f⟩ ⟨F', f'⟩

/-- The `0`th geometric fixed-point homotopy group `Φ^G_0(X) = colim_{V ∈ s(U)} [S^{V^G}, X(V)^G]`.
See more: Schwede, Global homotopy theory, Definition 3.3.1.
Catalogue: ht-def-geometric-fixed-point-homotopy-groups. -/
def geometricFixedPointHomotopyGroupZero (X : OrthogonalGSpectrum.{u} G) : Type u :=
  Quot (GeometricRel U ρU X)

/-- The restriction `f^G : S^{V^G} → X(V)^G` of a based `G`-map `f : S^V → X(V)`.
See more: Schwede, Global homotopy theory, (3.3.2), unnumbered construction.
Catalogue: ht-con-geometric-fixed-point-map. -/
def GMap.toFixedMap {X : OrthogonalGSpectrum.{u} G} {n : ℕ} {ρ : G →* O(n)} (f : GMap X ρ) :
    FixedMap X ρ where
  toFun u := f.toFun u.1
  continuous_toFun := f.continuous_toFun.comp continuous_subtype_val
  map_infty := f.map_infty
  fixed u g := (f.equivariant g u.1).symm.trans (congrArg f.toFun (u.2 g))

/-- The geometric fixed-point map `Φ^G : π₀^G(X) → Φ^G_0(X)`, `[f] ↦ [f^G]`.
See more: Schwede, Global homotopy theory, (3.3.2), unnumbered construction.
Catalogue: ht-con-geometric-fixed-point-map. -/
def geometricFixedPointMap (X : OrthogonalGSpectrum.{u} G) :
    X.stableHomotopyGroupZero U ρU → X.geometricFixedPointHomotopyGroupZero U ρU :=
  Quot.map (fun p => ⟨p.1, p.2.toFixedMap⟩) (by
    rintro _ _ (⟨F, f, f', H, hH, h0, heq, h1, h2⟩ | ⟨F, F', m, h, C, f, f', hC, hf⟩)
    · exact .homotopy _ _ _ ⟨fun p => H (p.1, p.2.1),
        hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
        fun t => h0 t, fun t u g => (heq t g u.1).symm.trans (congrArg (fun z => H (t, z)) (u.2 g)),
        fun u => h1 u.1, fun u => h2 u.1⟩
    · exact .stabilization _ _ m h C _ _ hC f.toFun (fun _ => rfl) fun w => congrFun hf w.1)

/-- The pullback `α^*X` of an orthogonal `G`-spectrum along a continuous `α : K →* G`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def resAlong (α : K →* G) (hα : Continuous α) (X : OrthogonalGSpectrum.{u} G) :
    OrthogonalGSpectrum.{u} K :=
  ⟨(Action.res _ α).obj X.obj, fun n => (X.property n).comp
    ((hα.comp continuous_fst).prodMk continuous_snd)⟩

variable {U ρU} {U' : Type} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {ρU' : K →* (U' ≃ₗᵢ[ℝ] U')}

/-- The frame `ψ(V) ∈ s(U')` of `α^*V`, for a `K`-equivariant isometric embedding `ψ : α^*U → U'`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def Frame.pullback (α : K →* G) (ψ : U →ₗᵢ[ℝ] U') (hψ : ∀ k u, ψ (ρU (α k) u) = ρU' k (ψ u))
    (F : Frame U ρU) : Frame U' ρU' where
  n := F.n
  v := ψ ∘ F.v
  orthonormal := F.orthonormal.comp_linearIsometry ψ
  ρ := F.ρ.comp α
  frame_equivariant k y := by
    have e := congrArg ψ (F.frame_equivariant (α k) y)
    rw [hψ] at e
    simpa only [map_sum, map_smul, Function.comp_apply, MonoidHom.comp_apply] using e

/-- A `G`-map `S^V → X(V)` as an `α^*`-map `S^{α^*V} → (α^*X)(α^*V)`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def GMap.pullback (α : K →* G) (hα : Continuous α) {X : OrthogonalGSpectrum.{u} G} {n : ℕ}
    {ρ : G →* O(n)} (f : GMap X ρ) : GMap (X.resAlong α hα) (ρ.comp α) :=
  ⟨f.toFun, f.continuous_toFun, f.map_infty, fun k u => f.equivariant (α k) u⟩

/-- `α^* : π₀^G(X) → π₀^K(α^*X)` along `ψ`; for `α = H.subtype`, `ψ = id`, the restriction
`res^G_H`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def stablePullback (α : K →* G) (hα : Continuous α) (ψ : U →ₗᵢ[ℝ] U')
    (hψ : ∀ k u, ψ (ρU (α k) u) = ρU' k (ψ u)) (X : OrthogonalGSpectrum.{u} G) :
    X.stableHomotopyGroupZero U ρU → (X.resAlong α hα).stableHomotopyGroupZero U' ρU' :=
  Quot.map (fun p => ⟨p.1.pullback α ψ hψ, p.2.pullback α hα⟩) (by
    rintro _ _ (⟨F, f, f', H, hH, h0, heq, h1, h2⟩ | ⟨F, F', m, h, C, f, f', hC, hf⟩)
    · exact .homotopy _ _ _ ⟨H, hH, h0, fun t k u => heq t (α k) u, h1, h2⟩
    · exact .stabilization (F.pullback α ψ hψ) (F'.pullback α ψ hψ) m h C _ _
        (fun y => by
          have e := congrArg ψ (hC y); simp only [map_sum, map_smul] at e; exact e) hf)

/-- For `α` onto, `(S^{α^*V})^K = S^{V^G}`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def sphereFixedOfSurjective {α : K →* G} (hs : Function.Surjective α) {n : ℕ} {ρ : G →* O(n)}
    (u : sphereFixed (ρ.comp α)) : sphereFixed ρ :=
  ⟨u.1, fun g => by obtain ⟨k, rfl⟩ := hs g; exact u.2 k⟩

/-- `f : S^{V^G} → X(V)^G` as a map `S^{(α^*V)^K} → ((α^*X)(α^*V))^K`, `α` onto.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def FixedMap.inflate {α : K →* G} (hα : Continuous α) (hs : Function.Surjective α)
    {X : OrthogonalGSpectrum.{u} G} {n : ℕ} {ρ : G →* O(n)} (f : FixedMap X ρ) :
    FixedMap (X.resAlong α hα) (ρ.comp α) :=
  ⟨fun u => f.toFun (sphereFixedOfSurjective hs u),
    f.continuous_toFun.comp (continuous_subtype_val.subtype_mk _), f.map_infty,
    fun _ k => f.fixed _ (α k)⟩

/-- The inflation `α^* : Φ^G_0(X) → Φ^K_0(α^*X)` along a continuous epimorphism `α`, for a
`K`-equivariant isometric embedding `ψ : α^*U → U'`: `[V, f] ↦ [ψ(V), f]`.
See more: Schwede, Global homotopy theory, Construction 3.3.4.
Catalogue: ht-con-inflation-maps-on-geometric-fixed-point-homotopy-groups. -/
def geometricInflation (α : K →* G) (hα : Continuous α) (hs : Function.Surjective α)
    (ψ : U →ₗᵢ[ℝ] U') (hψ : ∀ k u, ψ (ρU (α k) u) = ρU' k (ψ u)) (X : OrthogonalGSpectrum.{u} G) :
    X.geometricFixedPointHomotopyGroupZero U ρU →
      (X.resAlong α hα).geometricFixedPointHomotopyGroupZero U' ρU' :=
  Quot.map (fun p => ⟨p.1.pullback α ψ hψ, p.2.inflate hα hs⟩) (by
    rintro _ _ (⟨F, f, f', H, hH, h0, hfix, h1, h2⟩ | ⟨F, F', m, h, C, f, f', hC, e, he, hf⟩)
    · exact .homotopy _ _ _ ⟨fun p => H (p.1, sphereFixedOfSurjective hs p.2),
        hH.comp (continuous_fst.prodMk ((continuous_subtype_val.subtype_mk _).comp continuous_snd)),
        fun t => h0 t, fun t u k => hfix t _ (α k), fun _ => h1 _, fun _ => h2 _⟩
    · exact .stabilization (F.pullback α ψ hψ) (F'.pullback α ψ hψ) m h C _ _
        (fun y => by
          have e := congrArg ψ (hC y); simp only [map_sum, map_smul] at e; exact e) e
        (fun u => he (sphereFixedOfSurjective hs u)) fun w => hf _)

/-- The effect `φ_* : Φ^G_0(X) → Φ^G_0(Y)` of a morphism `φ : X → Y`, `[V, f] ↦ [V, φ ∘ f]`.
See more: Schwede, Global homotopy theory, Remark 3.3.6.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
def geometricPushforward {X Y : OrthogonalGSpectrum.{u} G} (φ : X.obj ⟶ Y.obj) :
    X.geometricFixedPointHomotopyGroupZero U ρU → Y.geometricFixedPointHomotopyGroupZero U ρU :=
  have hd : ∀ {n} (ρ : G →* O(n)) g x,
      Y.diagonalAct ρ g (φ.hom.f n x) = φ.hom.f n (X.diagonalAct ρ g x) := fun ρ g x => by
    rw [diagonalAct, diagonalAct, φ.hom.f_act]
    exact congrArg _ (congrArg (fun ψ => ψ.f _ x) (φ.comm g)).symm
  Quot.map (fun p => ⟨p.1, ⟨fun u => φ.hom.f _ (p.2.toFun u),
    (φ.hom.continuous_f _).comp p.2.continuous_toFun, (congrArg _ p.2.map_infty).trans
      (φ.hom.f_base _), fun u g => (hd _ g _).trans (congrArg _ (p.2.fixed u g))⟩⟩) (by
    rintro _ _ (⟨F, f, f', H, hH, h0, hfix, h1, h2⟩ | ⟨F, F', m, h, C, f, f', hC, e, he, hf⟩)
    · exact .homotopy _ _ _ ⟨fun p => φ.hom.f _ (H p), (φ.hom.continuous_f _).comp hH,
        fun t => (congrArg _ (h0 t)).trans (φ.hom.f_base _),
        fun t u g => (hd _ g _).trans (congrArg _ (hfix t u g)), fun u => congrArg _ (h1 u),
        fun u => congrArg _ (h2 u)⟩
    · refine .stabilization _ _ m h C _ _ hC (fun x => φ.hom.f _ (e x))
        (fun u => congrArg _ (he u)) fun w => ?_
      simp only [hf]
      obtain ⟨z, -⟩ := w
      induction z using OnePoint.rec with
      | infty => exact φ.hom.f_base _
      | coe v => simp only [OrthogonalSpectrum.stabilization, elim_some,
          OrthogonalSpectrum.blockStructureMap, φ.hom.f_act, φ.hom.f_σ])

variable [ContinuousMul G] (U ρU) (H : Subgroup G) (n : Subgroup.normalizer (H : Set G))

/-- Conjugation `c_n : H → H`, `h ↦ n⁻¹hn`, for `n ∈ N_G(H)`.
See more: Schwede, Global homotopy theory, Remark 3.3.6.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
def weylConj : H →* H where
  toFun h := ⟨(n : G)⁻¹ * h * n, by
    simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.1 (inv_mem n.2) h).1 h.2⟩
  map_one' := Subtype.ext (by simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel])
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left])

/-- The translation `n⋆ = (l_n)_* ∘ (c_n)^* : Φ^H_0(X) → Φ^H_0(X)` for `n ∈ N_G(H)`, inflating
along `c_n` with `ψ = n· : c_n^*U → U` and then applying `l_n : c_n^*X → X`, `x ↦ n x`.
See more: Schwede, Global homotopy theory, Remark 3.3.6.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
def weylTranslation (X : OrthogonalGSpectrum.{u} G) :
    (X.resAlong H.subtype continuous_subtype_val).geometricFixedPointHomotopyGroupZero U
      (ρU.comp H.subtype) →
    (X.resAlong H.subtype continuous_subtype_val).geometricFixedPointHomotopyGroupZero U
      (ρU.comp H.subtype) :=
  geometricPushforward (X := (X.resAlong H.subtype _).resAlong (weylConj H n) (by
      exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))
    ⟨X.obj.ρ n, fun h => by
      change X.obj.ρ n * X.obj.ρ ((n : G)⁻¹ * h * n) = X.obj.ρ h * X.obj.ρ n
      rw [← map_mul, ← map_mul]; simp only [mul_assoc, mul_inv_cancel_left]⟩ ∘
  geometricInflation (weylConj H n) _
    (fun h => ⟨⟨(n : G) * h * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2 h).1 h.2⟩,
      Subtype.ext (by
        change (n : G)⁻¹ * ((n : G) * h * (n : G)⁻¹) * n = h
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])⟩)
    (ρU n).toLinearIsometry (fun k u => by
      change (ρU n * ρU ((n : G)⁻¹ * k * n)) u = (ρU k * ρU n) u
      rw [← map_mul, ← map_mul]; simp only [mul_assoc, mul_inv_cancel_left]) _

/-- The `W_G H`-action on `Φ^H_0(X)`: an action of `N_G(H)/H` whose value at `[n]` is `n⋆`.
See more: Schwede, Global homotopy theory, Remark 3.3.6.
Catalogue: ht-con-weyl-group-action-on-fixed-points. -/
structure WeylAction (X : OrthogonalGSpectrum.{u} G) where
  smul : W[H] → geometricFixedPointHomotopyGroupZero U (ρU.comp H.subtype)
    (X.resAlong H.subtype continuous_subtype_val) →
    geometricFixedPointHomotopyGroupZero U (ρU.comp H.subtype)
      (X.resAlong H.subtype continuous_subtype_val)
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_mk : ∀ n x, smul (QuotientGroup.mk n) x = weylTranslation U ρU H n X x

omit [ContinuousMul G] in
/-- Auxiliary: `Φ_total` followed by the projection to `∏_{K ∈ R} Φ^K_0(Σ^∞_+ Y)`, where `R` is a
set of closed subgroups with finite Weyl group containing exactly one representative of each
conjugacy class of such subgroups; the printed product runs over every such `K`
(`geometricFixedPointTotal`).
See more: Schwede, Global homotopy theory, p. 299, unnumbered (within the proof of Theorem 3.3.15)
(auxiliary; the printed notion is geometricFixedPointTotal).
Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
def totalGeometricFixedPointMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (R : Set (Subgroup G))
    (hR : ∀ L ∈ R, IsClosed (L : Set G) ∧ Finite W[L])
    (hrep : ∀ L : Subgroup G, IsClosed (L : Set G) → Finite W[L] →
      ∃! L' : Subgroup G, L' ∈ R ∧ ∃ g : G, L = L'.map (MulAut.conj g).toMonoidHom)
    (y : S.spectrum.stableHomotopyGroupZero U ρU) (L : R) :
    geometricFixedPointHomotopyGroupZero U (ρU.comp (L : Subgroup G).subtype)
      (S.spectrum.resAlong (L : Subgroup G).subtype continuous_subtype_val) :=
  geometricFixedPointMap _ _ _ (stablePullback (ρU' := ρU.comp (L : Subgroup G).subtype)
    (L : Subgroup G).subtype continuous_subtype_val (LinearIsometry.id) (fun _ _ => rfl) _ y)

omit [ContinuousMul G] in
/-- The total geometric fixed-point map
`Φ_total : π₀^G(Σ^∞_+ Y) → ∏_{K : W_G K finite} Φ^K_0(Σ^∞_+ Y)`, `y ↦ (Φ^K(res^G_K y))_K`, the
product over every closed subgroup `K` of `G` with finite Weyl group (conjugate subgroups give
distinct factors). `res^G_K` is the pullback along `K.subtype` with `ψ = id`. Not claimed:
additivity (no group structures here).
See more: Schwede, Global homotopy theory, p. 299, unnumbered (within the proof of Theorem 3.3.15).
Catalogue: ht-con-total-geometric-fixed-point-homomorphism-total. -/
def geometricFixedPointTotal {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (y : S.spectrum.stableHomotopyGroupZero U ρU)
    (K : {K : Subgroup G // IsClosed (K : Set G) ∧ Finite W[K]}) :
    geometricFixedPointHomotopyGroupZero U (ρU.comp (K : Subgroup G).subtype)
      (S.spectrum.resAlong (K : Subgroup G).subtype continuous_subtype_val) :=
  geometricFixedPointMap _ _ _ (stablePullback (ρU' := ρU.comp (K : Subgroup G).subtype)
    (K : Subgroup G).subtype continuous_subtype_val (LinearIsometry.id) (fun _ _ => rfl) _ y)

end OrthogonalGSpectrum
