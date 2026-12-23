/-
A metaboliser of a bilinear form read on the levels of a circle map on the end of a manifold.
-/
import Canon.Lemmas.Duality.Oriented.EndExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Localization.Integer

/-!
# A metaboliser from the levels of a circle map

Let `P` be an oriented 4-manifold with an end `β : ℝ × V → P`, let `f` be a map to the circle
which on the end is `p ∘ snd`, and let `L` be a set on which `f` misses an arc `A` around `1`, and
off which every rational 2-cycle of `P` is seen as zero by the cocycles vanishing near `L`.  On
the levels of `p` in `A` there are 1-cycles `γ s i`, moving continuously with the level and
spanning the rational first homology of the bands, and on every band there are cocycles `u j`
dual to them; the values of `u j` on chains bounded by the cycles of the levels on either side are
a matrix `S` and its transpose.  Then `S` vanishes on a subspace of at least half the dimension.

For an arc, let `R` be the values on the `γ i` of the cocycles on the preimage of the arc in `P`.
It grows as the arc shrinks, so it is constant on the subarcs of a suitable arc.  Its annihilator
`K` consists of the combinations of the cycles that bound rationally over the arc, and of the
combinations of the `u j` that extend over the arc.  A bounded combination and an extension over
disjoint arcs do not meet, so `S` vanishes on `K`; and the cup product of a step along the arc
with a cocycle shows `R ⊆ (S - Sᵀ) K`, so that `K` has at least half the dimension.

## Main results

* `AlgebraicTopology.End.exists_isotropic_of_pages`.
-/

open CategoryTheory Simplicial Opposite Set Topology Matrix Module

noncomputable section

namespace AlgebraicTopology

section Chains

variable {X : Type} [TopologicalSpace X]

/-- A cycle in `W` which is killed by every rational cocycle on `W` has a nonzero multiple which
bounds in `W`. -/
theorem exists_zsmul_eq_boundary_of_forall_cocyclesOn {W : Set X} {k : ℕ}
    {d : singularChain X k}
    (h : ∀ ψ ∈ cocyclesOn W k, Finsupp.linearCombination ℤ ψ d = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ A ∈ singularChainsIn X W (k + 1),
      singularChainBoundary X (k + 1) A = m • d := by
  set B : Submodule ℤ (singularChain X k) :=
    (singularChainsIn X W (k + 1)).map (singularChainBoundary X (k + 1))
  by_contra hno
  have hinj : ∀ m : ℤ, m • B.mkQ d = 0 → m = 0 := fun m hm => by
    by_contra h0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨A, hA, hAd⟩ := hm
    exact hno ⟨m, h0, A, hA, hAd⟩
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℚ)
    (LinearMap.toSpanSingleton ℤ _ (B.mkQ d)) (LinearMap.toSpanSingleton ℤ ℚ 1) (fun m hm => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hm
      rw [hinj m hm]
      exact Submodule.zero_mem _)
  have he1 := LinearMap.congr_fun he 1
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul] at he1
  have h0 := h (cochainOfLinearMap (e.comp B.mkQ)) (mem_cocyclesOn.2 fun τ hτ => by
    rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero B).2
        ⟨_, single_mem_singularChainsIn_of_forall_mem τ hτ 1, rfl⟩, map_zero])
  rw [linearCombination_cochainOfLinearMap, LinearMap.comp_apply, he1] at h0
  exact one_ne_zero h0

/-- A cocycle on a set takes equal values on chains whose difference bounds in the set. -/
theorem linearCombination_eq_of_boundary_eq_sub {W : Set X} {k : ℕ} {ψ : singularCochain X ℚ k}
    (hψ : ψ ∈ cocyclesOn W k) {c c' : singularChain X k} {w : singularChain X (k + 1)}
    (hw : w ∈ singularChainsIn X W (k + 1))
    (h : singularChainBoundary X (k + 1) w = c - c') :
    Finsupp.linearCombination ℤ ψ c = Finsupp.linearCombination ℤ ψ c' := by
  have h1 := linearCombination_singularCoboundary_eq (R := ℚ) k ψ w
  rw [(mem_cocyclesOn.1 hψ).linearCombination_eq_zero hw, h, map_sub] at h1
  exact sub_eq_zero.1 h1.symm

/-- A cocycle with compact support in an open set which pairs to zero with every cocycle on it is
the coboundary of a cochain with compact support in it. -/
theorem Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing [T2Space X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) (hn : n ≠ 0) {W : Set X}
    (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q)
    (h : ∀ ψ ∈ cocyclesOn W j, Oriented.cupPairing O W ψ φ = 0) :
    φ ∈ compactSupportCoboundaries W q := by
  by_contra hnot
  obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  obtain ⟨ψ, hψ, hψl⟩ :=
    (Oriented.isPoincareDualityOn_of_isOpen hO hn hW).exists_cupPairing_eq hjq l fun χ hχ => by
      rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
      exact Submodule.mem_map_of_mem hχ
  exact hl ((hψl _ hφ).symm.trans (h ψ hψ))

/-- A rational cochain valued on finitely many vertices: the value one where the first vertex
lies in a given set. -/
def vertexIndicator (T : Set X) : singularCochain X ℚ 0 :=
  fun σ => T.indicator (fun _ => 1) (SingularSimplex.toMap σ (stdSimplex.vertex 0))

theorem vertexIndicator_vertexAt (T : Set X) (x : X) :
    vertexIndicator T (SingularSimplex.vertexAt x) = T.indicator (fun _ => 1) x := by
  rw [vertexIndicator, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap,
    ContinuousMap.const_apply]

/-- Where every simplex is in the set or misses it, the coboundary of the indicator vanishes. -/
theorem isVanishingOn_coboundary_vertexIndicator {T U : Set X}
    (hT : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, SingularSimplex.toMap σ t ∈ U) →
      (∀ t, SingularSimplex.toMap σ t ∈ T) ∨ ∀ t, SingularSimplex.toMap σ t ∉ T) :
    IsVanishingOn (singularCoboundary ℚ X ℚ 0 (vertexIndicator T)) U := fun σ hσ => by
  rw [singularCoboundary_zero_apply, sub_eq_zero]
  simp only [vertexIndicator, SingularSimplex.toMap_δ_apply]
  rcases hT σ hσ with h | h
  · rw [indicator_of_mem (h _), indicator_of_mem (h _)]
  · rw [indicator_of_notMem (h _), indicator_of_notMem (h _)]

end Chains

section Arcs

variable {X : Type} [TopologicalSpace X]

/-- The band of the levels between `a` and `b`. -/
def levelBand (p : C(X, Circle)) (a b : ℝ) : Set X :=
  p ⁻¹' (Circle.exp '' Ioo a b)

theorem isOpen_levelBand (p : C(X, Circle)) (a b : ℝ) : IsOpen (levelBand p a b) :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).preimage p.continuous

theorem levelBand_mono (p : C(X, Circle)) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    levelBand p a b ⊆ levelBand p a' b' :=
  preimage_mono (image_mono (Ioo_subset_Ioo ha hb))

variable {δ : ℝ} (hπ : δ < Real.pi)

include hπ in
theorem injOn_exp_Icc : InjOn Circle.exp (Icc (-δ) δ) :=
  Circle.exp_injOn_Icc (by linarith)

include hπ in
/-- A level lies in a band exactly if it lies between the ends. -/
theorem exp_mem_image_Ioo_iff {a b s : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ) (hs : s ∈ Icc (-δ) δ) :
    Circle.exp s ∈ Circle.exp '' Ioo a b ↔ s ∈ Ioo a b := by
  refine ⟨fun ⟨t, ht, he⟩ => ?_, mem_image_of_mem _⟩
  rwa [← injOn_exp_Icc hπ ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ hs he]

include hπ in
/-- Bands of disjoint intervals are disjoint. -/
theorem disjoint_levelBand (p : C(X, Circle)) {a b a' b' : ℝ} (ha : -δ ≤ a) (hb : b ≤ a')
    (hb' : b' ≤ δ) : Disjoint (levelBand p a b) (levelBand p a' b') := by
  rw [Set.disjoint_left]
  rintro x ⟨s, hs, he⟩ ⟨t, ht, he'⟩
  have := hs.1
  have := hs.2
  have := ht.1
  have := ht.2
  have h := injOn_exp_Icc hπ (x₁ := s) (x₂ := t) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (he.trans he'.symm)
  linarith

include hπ in
/-- A cochain supported in a band takes the value zero on the chains of a level outside it. -/
theorem linearCombination_eq_zero_of_isVanishingOn_compl {A : Type} [AddCommGroup A]
    {p : C(X, Circle)} {a b s : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ) (hs : s ∈ Icc (-δ) δ)
    (hs' : s ∉ Ioo a b) {K : Set X} (hKS : K ⊆ levelBand p a b) {k : ℕ} {η : singularCochain X A k}
    (hη : IsVanishingOn η Kᶜ) {c : singularChain X k}
    (hc : c ∈ singularChainsIn X (p ⁻¹' {Circle.exp s}) k) :
    Finsupp.linearCombination ℤ η c = 0 := by
  have hsub : p ⁻¹' {Circle.exp s} ⊆ Kᶜ := by
    intro y hy hyK
    have hy' : p y ∈ Circle.exp '' Ioo a b := hKS hyK
    rw [show p y = Circle.exp s from hy] at hy'
    exact hs' ((exp_mem_image_Ioo_iff hπ ha hb hs).1 hy')
  exact hη.linearCombination_eq_zero (singularChainsIn_mono hsub k hc)

end Arcs

namespace End

variable {V P : Type} [TopologicalSpace V] [TopologicalSpace P] {β : C(ℝ × V, P)}
  {O : singularChain V 3 → V → Prop} {O' : singularChain P 4 → P → Prop}
  {f : C(P, Circle)} {p : C(V, Circle)} (hf : ∀ t v, f (β (t, v)) = p v)
  {δ : ℝ} (hπ : δ < Real.pi) {r : ℕ} {γ : ℝ → Fin r → singularChain V 1}

include hf in
/-- A band of `f` meets the slices in the band of `p`. -/
theorem mem_levelBand_iff (a b : ℝ) (t : ℝ) (v : V) :
    β (t, v) ∈ levelBand f a b ↔ v ∈ levelBand p a b := by
  simp only [levelBand, mem_preimage, hf]

variable (γ) in
/-- The values on the cycles of the middle level of the cochains pulled back to a slice. -/
def levelValues (β : C(ℝ × V, P)) (f : C(P, Circle)) (a b : ℝ) :
    cocyclesOn (levelBand f a b) 1 →ₗ[ℚ] Fin r → ℚ where
  toFun Ξ i := Finsupp.linearCombination ℤ
    (singularCochainMap ℚ ℚ 1 (slice β (-1)) (Ξ : singularCochain P ℚ 1)) (γ ((a + b) / 2) i)
  map_add' Ξ Ξ' := funext fun i => by
    simp only [Submodule.coe_add, map_add, linearCombination_add_cochain, Pi.add_apply]
  map_smul' m Ξ := funext fun i => by
    simp only [Submodule.coe_smul, map_smul, linearCombination_smul_cochain, Pi.smul_apply,
      RingHom.id_apply]

variable (γ) in
/-- The values on the cycles of the levels of the cocycles over an arc. -/
def arcValues (β : C(ℝ × V, P)) (f : C(P, Circle)) (a b : ℝ) : Submodule ℚ (Fin r → ℚ) :=
  LinearMap.range (levelValues γ β f a b)

/-- The cycles of the levels of a band are homologous in the band. -/
def IsLevelCylinder (p : C(V, Circle)) (δ : ℝ) (γ : ℝ → Fin r → singularChain V 1) : Prop :=
  ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ i,
    ∃ w ∈ singularChainsIn V (levelBand p a b) 2, singularChainBoundary V 2 w = γ t i - γ s i

include hf in
/-- The values may be read on any level of the arc. -/
theorem levelValues_eq (hcyl : IsLevelCylinder p δ γ) {a b s : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ)
    (hs : s ∈ Ioo a b) (Ξ : cocyclesOn (levelBand f a b) 1) (i : Fin r) :
    levelValues γ β f a b Ξ i = Finsupp.linearCombination ℤ
      (singularCochainMap ℚ ℚ 1 (slice β (-1)) (Ξ : singularCochain P ℚ 1)) (γ s i) := by
  have hab := hs.1.trans hs.2
  obtain ⟨w, hw, hwd⟩ := hcyl a b ha hb s hs ((a + b) / 2) ⟨by linarith, by linarith⟩ i
  exact linearCombination_eq_of_boundary_eq_sub
    (singularCochainMap_slice_mem_cocyclesOn (fun t v => mem_levelBand_iff hf a b t v) Ξ.2 (-1))
    hw hwd

include hf in
/-- The values grow as the arc shrinks. -/
theorem arcValues_le (hcyl : IsLevelCylinder p δ γ) {a b a' b' : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ)
    (haa : a ≤ a') (hab : a' < b') (hbb : b' ≤ b) :
    arcValues γ β f a b ≤ arcValues γ β f a' b' := by
  rintro _ ⟨Ξ, rfl⟩
  refine ⟨⟨Ξ, cocyclesOn_anti (levelBand_mono f haa hbb) 1 Ξ.2⟩, funext fun i => ?_⟩
  rw [levelValues_eq hf hcyl ha hb (s := (a' + b') / 2) ⟨by linarith, by linarith⟩ Ξ i]
  rfl

variable (γ) in
/-- The dual cocycles of the bands and their values on chains bounded by the cycles outside. -/
def IsLevelDual (O : singularChain V 3 → V → Prop) (p : C(V, Circle)) (δ : ℝ)
    (S : Matrix (Fin r) (Fin r) ℚ) (k : ℚ) : Prop :=
  ∀ a b, -δ ≤ a → a < b → b ≤ δ → ∃ u : Fin r → singularCochain V ℚ 2,
    (∀ j, u j ∈ compactSupportCocycles (levelBand p a b) 2) ∧
    (∀ j, ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      Oriented.cupPairing O (levelBand p a b) x (u j) =
        k * Finsupp.linearCombination ℤ x (γ s j)) ∧
    (∀ j, ∀ z, singularChainBoundary V 2 z = 0 → Finsupp.linearCombination ℤ (u j) z = 0) ∧
    (∀ s ∈ Ioo b δ, ∀ i, ∃ A, singularChainBoundary V 2 A = γ s i ∧
      ∀ j, Finsupp.linearCombination ℤ (u j) A = S i j) ∧
    ∀ s ∈ Ioo (-δ) a, ∀ i, ∃ A, singularChainBoundary V 2 A = γ s i ∧
      ∀ j, Finsupp.linearCombination ℤ (u j) A = S j i

variable [T2Space P] [T2Space V] [CompactSpace V] [PreconnectedSpace V] [Nonempty V]
  (hβ : IsOpenEmbedding β) (hO : IsOrientation O) (hO' : IsOrientation O')
  (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
  {S : Matrix (Fin r) (Fin r) ℚ} {k : ℚ}

include hf hπ hβ hO hO' hclosed hcpt in
/-- A combination of the cycles that bounds over the right arc and a combination of the dual
cocycles that extends over the left arc give the value zero, for integral combinations. -/
theorem matrix_value_eq_zero {L : Set P} (hLβ : Disjoint L (range β))
    (hL : ∀ x ∈ L, f x ∉ Circle.exp '' Icc (-δ) δ)
    (hclass : ∀ c : singularCochain P ℚ 2, singularCoboundary ℚ P ℚ 2 c = 0 →
      ∀ N : Set P, IsOpen N → L ⊆ N → IsVanishingOn c N →
        ∀ z ∈ singularChainsIn P Lᶜ 2, singularChainBoundary P 2 z = 0 →
          Finsupp.linearCombination ℤ c z = 0)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hu : IsLevelDual γ O p δ S k)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : -δ ≤ a₁) (h₁' : a₁ < b₁) (h₁₂ : b₁ ≤ a₂) (h₂ : a₂ < b₂) (h₂' : b₂ ≤ δ)
    (x : Fin r → ℤ) (y : Fin r → ℚ)
    (hx : ∀ v ∈ arcValues γ β f a₂ b₂, (fun i => (x i : ℚ)) ⬝ᵥ v = 0)
    (hy : ∀ v ∈ arcValues γ β f a₁ b₁, y ⬝ᵥ v = 0) :
    (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ y = 0 := by
  classical
  obtain ⟨u, hucs, hupair, -, huR, -⟩ := hu a₁ b₁ h₁ h₁' (by linarith)
  set U₁ := levelBand f a₁ b₁
  set U₂ := levelBand f a₂ b₂
  set S₁ := levelBand p a₁ b₁
  have hS₁ : IsOpen S₁ := isOpen_levelBand p a₁ b₁
  have hb : ∑ j, y j • u j ∈ compactSupportCocycles S₁ 2 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hucs j)
  -- the combination of the dual cocycles extends over the left arc
  have horth : ∀ Ξ ∈ cocyclesOn U₁ 1, Oriented.cupPairing O S₁
      (singularCochainMap ℚ ℚ 1 (slice β (-1)) Ξ) (∑ j, y j • u j) = 0 := by
    intro Ξ hΞ
    have hξ := singularCochainMap_slice_mem_cocyclesOn
      (fun t v => mem_levelBand_iff hf a₁ b₁ t v) hΞ (-1)
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := 2) hO hS₁ rfl hξ
    have hm : (a₁ + b₁) / 2 ∈ Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
    have h0 := hy _ ⟨⟨Ξ, hΞ⟩, rfl⟩
    rw [← hF _ hb, map_sum]
    simp only [map_smul, smul_eq_mul, hF _ (hucs _), hupair _ _ hm _ hξ]
    rw [dotProduct] at h0
    calc ∑ j, y j * (k * Finsupp.linearCombination ℤ
          (singularCochainMap ℚ ℚ 1 (slice β (-1)) Ξ) (γ ((a₁ + b₁) / 2) j))
        = k * ∑ j, y j * Finsupp.linearCombination ℤ
          (singularCochainMap ℚ ℚ 1 (slice β (-1)) Ξ) (γ ((a₁ + b₁) / 2) j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
          rw [show ∑ j, y j * Finsupp.linearCombination ℤ
            (singularCochainMap ℚ ℚ 1 (slice β (-1)) Ξ) (γ ((a₁ + b₁) / 2) j) = 0 from h0,
            mul_zero]
  obtain ⟨ω, C, t₀, hC, hCU, ht₀, hω, hωC, hlow⟩ := exists_extension hβ hO hO' (by norm_num)
    (show 1 + 2 = 3 from rfl) hclosed hcpt (isOpen_levelBand f a₁ b₁)
    (fun t v => mem_levelBand_iff hf a₁ b₁ t v) hb horth
  set t := t₀ - 1
  have ht : t < t₀ := by simp [t]
  have hsliceω : singularCochainMap ℚ ℚ 2 (slice β t) ω = ∑ j, y j • u j := funext fun σ => by
    let g : C(V, NegPart V) :=
      ⟨fun v => ⟨(t, v), ⟨show t < 0 by linarith, mem_univ v⟩⟩, by fun_prop⟩
    exact hlow (singularSimplexMap 2 g σ) fun s => ht
  -- the combination of the cycles bounds over the right arc, far down the end
  set s := (a₂ + b₂) / 2
  have hs : s ∈ Ioo a₂ b₂ := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hsI : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set d : singularChain V 1 := ∑ i, x i • γ s i
  have hdS : d ∈ singularChainsIn V (levelBand p a₂ b₂) 1 := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (singularChainsIn_mono (fun v hv => by
      rw [mem_preimage, mem_singleton_iff] at hv
      exact ⟨s, hs, hv.symm⟩) 1 (hγ s hsI i).1)
  have hdd : singularChainBoundary V 1 d = 0 := by
    simp only [d, map_sum, map_zsmul, (hγ s hsI _).2, smul_zero, Finset.sum_const_zero]
  have hkill : ∀ ψ ∈ cocyclesOn U₂ 1,
      Finsupp.linearCombination ℤ ψ (singularChainPush 1 (slice β t) d) = 0 := by
    intro ψ hψ
    obtain ⟨d', hd'⟩ := exists_singularChainPush_eq_of_isEmbedding
      (f := subsetInclusion (levelBand p a₂ b₂)) IsEmbedding.subtypeVal (c := d) (by
        rwa [show range (subsetInclusion (levelBand p a₂ b₂)) = levelBand p a₂ b₂ from
          Subtype.range_coe])
    have hdd' : singularChainBoundary (levelBand p a₂ b₂) 1 d' = 0 := by
      refine singularChainPush_injective _ (f := subsetInclusion (levelBand p a₂ b₂))
        Subtype.val_injective ?_
      rw [← singularChainBoundary_singularChainPush, hd', hdd, map_zero]
    let H : C(unitInterval × levelBand p a₂ b₂, P) := β.comp
      ⟨fun q => ((1 - (q.1 : ℝ)) * t + (q.1 : ℝ) * (-1), q.2.1), by fun_prop⟩
    have h0 : homotopySlice H 0 = (slice β t).comp (subsetInclusion _) :=
      ContinuousMap.ext fun q => by
        change β ((1 - ((0 : unitInterval) : ℝ)) * t + ((0 : unitInterval) : ℝ) * (-1), q.1) =
          β (t, q.1)
        simp
    have h1 : homotopySlice H 1 = (slice β (-1)).comp (subsetInclusion _) :=
      ContinuousMap.ext fun q => by
        change β ((1 - ((1 : unitInterval) : ℝ)) * t + ((1 : unitInterval) : ℝ) * (-1), q.1) =
          β (-1, q.1)
        simp
    have h := linearCombination_singularChainPush_eq_of_homotopy H
      (fun q => (mem_levelBand_iff hf a₂ b₂ _ _).2 q.2.2) hψ hdd'
    rw [h0, h1, singularChainPush_comp, singularChainPush_comp, hd',
      ← linearCombination_singularCochainMap_eq (R := ℚ) 1 (slice β (-1))] at h
    rw [← h]
    have h2 := hx _ ⟨⟨ψ, hψ⟩, rfl⟩
    simp only [d, map_sum, map_zsmul, zsmul_eq_mul]
    exact h2
  obtain ⟨m, hm, A, hA, hAd⟩ := exists_zsmul_eq_boundary_of_forall_cocyclesOn hkill
  choose Av hAv hAvu using fun i => huR s ⟨h₁₂.trans_lt hs.1, hsI.2⟩ i
  set W : singularChain V 2 := ∑ i, x i • Av i
  have hWd : singularChainBoundary V 2 W = d := by simp only [W, d, map_sum, map_zsmul, hAv]
  set z : singularChain P 2 := A - m • singularChainPush 2 (slice β t) W
  have hband : ∀ {a b : ℝ}, -δ ≤ a → b ≤ δ → levelBand f a b ⊆ Lᶜ := fun ha hb y hy hyL =>
    hL y hyL (image_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)) hy)
  have hzL : z ∈ singularChainsIn P Lᶜ 2 := by
    refine Submodule.sub_mem _ (singularChainsIn_mono (hband (by linarith) h₂') 2 hA)
      (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn 2 (slice β t) (S := univ)
        (T := Lᶜ) (fun v _ hv =>
        Set.disjoint_left.1 hLβ hv ⟨(t, v), rfl⟩)
        ((mem_singularChainsIn_iff W).2 fun _ _ _ => mem_univ _)))
  have hzd : singularChainBoundary P 2 z = 0 := by
    simp only [z, map_sub, map_zsmul, singularChainBoundary_singularChainPush, hWd]
    exact sub_eq_zero.2 hAd
  have hzero := hclass ω hω Cᶜ hC.isOpen_compl
    (fun y hy hyC => hband h₁ (by linarith) (hCU hyC) hy) hωC z hzL hzd
  have hAzero : Finsupp.linearCombination ℤ ω A = 0 := hωC.linearCombination_eq_zero
    (singularChainsIn_mono (fun y hy hyC =>
      Set.disjoint_left.1 (disjoint_levelBand hπ f h₁ h₁₂ h₂') (hCU hyC) hy) 2 hA)
  rw [map_sub, hAzero, zero_sub, neg_eq_zero, map_zsmul,
    ← linearCombination_singularCochainMap_eq (R := ℚ), hsliceω] at hzero
  have hval : Finsupp.linearCombination ℤ (∑ j, y j • u j) W =
      (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ y := by
    have hlin : ∀ c : singularChain V 2, Finsupp.linearCombination ℤ (∑ j, y j • u j) c =
        ∑ j, y j * Finsupp.linearCombination ℤ (u j) c := fun c => by
      let e : singularCochain V ℚ 2 →ₗ[ℚ] ℚ :=
        { toFun := fun φ => Finsupp.linearCombination ℤ φ c
          map_add' := fun φ φ' => linearCombination_add_cochain φ φ' c
          map_smul' := fun q φ => linearCombination_smul_cochain q φ c }
      show e _ = _
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    rw [hlin]
    simp only [W, map_sum, map_zsmul, zsmul_eq_mul, hAvu, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hval, zsmul_eq_mul, mul_eq_zero] at hzero
  exact hzero.resolve_left (Int.cast_ne_zero.2 hm)

include hf hπ in
omit [T2Space P] [T2Space V] [CompactSpace V] [PreconnectedSpace V] [Nonempty V] in
/-- The cup product of a step along the arc with a cocycle over the arc, as a cocycle supported
in one level. -/
theorem exists_step_cocycle
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : IsLevelCylinder p δ γ) {a₀ b₀ c : ℝ} (h₀ : -δ ≤ a₀) (hc : c ∈ Ioo a₀ b₀)
    (h₀' : b₀ ≤ δ) (Ξ : cocyclesOn (levelBand f a₀ b₀) 1) :
    ∃ ω : singularCochain P ℚ 2, singularCoboundary ℚ P ℚ 2 ω = 0 ∧
      IsVanishingOn ω (f ⁻¹' {Circle.exp c})ᶜ ∧
      ∀ sm ∈ Ioo a₀ c, ∀ sp ∈ Ioo c b₀, ∀ i, ∀ w ∈ singularChainsIn V (levelBand p a₀ b₀) 2,
        singularChainBoundary V 2 w = γ sp i - γ sm i →
          Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ 2 (slice β (-1)) ω) w =
            levelValues γ β f a₀ b₀ Ξ i := by
  classical
  set C : Set P := f ⁻¹' {Circle.exp c}
  have hC : IsClosed C := isClosed_singleton.preimage f.continuous
  have hCU₀ : C ⊆ (levelBand f a₀ b₀) := fun y hy => ⟨c, hc, (mem_singleton_iff.1 hy).symm⟩
  -- the step along the arc
  set T := levelBand f c b₀
  set H : singularCochain P ℚ 0 := vertexIndicator T
  have hθ : IsVanishingOn (singularCoboundary ℚ P ℚ 0 H) ((levelBand f a₀ b₀) ∩ Cᶜ) := by
    refine isVanishingOn_coboundary_vertexIndicator fun σ hσ => ?_
    have hsub : range (SingularSimplex.toMap σ) ⊆ levelBand f a₀ c ∪ T := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨⟨w, hw, he⟩, hwC⟩ := hσ t
      rcases lt_trichotomy w c with h | h | h
      · exact Or.inl ⟨w, ⟨hw.1, h⟩, he⟩
      · exact (hwC (by rw [h] at he; exact he.symm)).elim
      · exact Or.inr ⟨w, ⟨h, hw.2⟩, he⟩
    have hdis : Disjoint (levelBand f a₀ c) T := disjoint_levelBand hπ f h₀ le_rfl h₀'
    have : PreconnectedSpace (stdSimplex ℝ (Fin (1 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (1 + 1))).isPreconnected
    rcases (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_or_subset
      (isOpen_levelBand f a₀ c) (isOpen_levelBand f c b₀) hdis hsub with h | h
    · exact Or.inr fun t ht => Set.disjoint_left.1 hdis (h ⟨t, rfl⟩) ht
    · exact Or.inl fun t => h ⟨t, rfl⟩
  set θ := singularCoboundary ℚ P ℚ 0 H
  set φ := cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 θ (Ξ : singularCochain P ℚ 1)
  have hφd : φ ∈ cocyclesOn (levelBand f a₀ b₀) 2 := by
    rw [mem_cocyclesOn]
    have h := singularCoboundary_cochainCupAux (R := ℚ) (X := P) (LinearMap.mul ℚ ℚ) 1 1 θ
      (Ξ : singularCochain P ℚ 1)
    rw [singularCoboundary_sq_apply, map_zero, LinearMap.zero_apply, zero_add] at h
    rw [h]
    exact (IsVanishingOn.cochainCupAux_right _ 1 _ θ (mem_cocyclesOn.1 Ξ.2)).smul _
  obtain ⟨ω, hω, hωC, hωφ⟩ := exists_cocycle_extension (isOpen_levelBand f a₀ b₀) hC hCU₀ hφd
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 2 _ hθ)
  refine ⟨ω, LinearMap.mem_ker.1 hω, hωC, fun sm hsm sp hsp i w hw hwd => ?_⟩
  set j := slice β (-1)
  have hpush : singularChainPush 2 j w ∈ singularChainsIn P (levelBand f a₀ b₀) 2 :=
    singularChainPush_mem_singularChainsIn 2 j
      (fun y hy => (mem_levelBand_iff hf a₀ b₀ (-1) y).2 hy) hw
  rw [linearCombination_singularCochainMap_eq,
    sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans
      (hωφ.linearCombination_eq_zero hpush))]
  have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 2 = 0 + 1 + 1 from rfl) H (Ξ : singularCochain P ℚ 1) (singularChainPush 2 j w)
  rw [(IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) 0 2 H
    (mem_cocyclesOn.1 Ξ.2)).linearCombination_eq_zero hpush, smul_zero, add_zero,
    singularChainBoundary_singularChainPush, hwd, map_sub, map_sub] at h
  rw [← h, levelValues_eq hf hcyl h₀ h₀' ⟨hc.1.trans hsp.1, hsp.2⟩]
  have hlev : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo a₀ b₀ →
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 0 1 1 H
          (Ξ : singularCochain P ℚ 1)) (singularChainPush 1 j (γ s i)) =
        (if c < s then 1 else 0) * Finsupp.linearCombination ℤ
          (singularCochainMap ℚ ℚ 1 j (Ξ : singularCochain P ℚ 1)) (γ s i) := by
    intro s hs hs₀
    rw [linearCombination_singularCochainMap_eq, cochainCupAux_zero_left, ← smul_eq_mul,
      ← linearCombination_smul_cochain, ← sub_eq_zero, ← linearCombination_sub_cochain]
    refine IsVanishingOn.linearCombination_eq_zero (S := f ⁻¹' {Circle.exp s}) (fun σ hσ => ?_)
      (singularChainPush_mem_singularChainsIn 1 j (fun y hy => by
        rw [mem_preimage, mem_singleton_iff] at hy
        simp only [j, slice, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_preimage,
          mem_singleton_iff, hf]
        exact hy) (hγ s hs i).1)
    have h0 := hσ (stdSimplex.vertex 0)
    rw [mem_preimage, mem_singleton_iff] at h0
    have hT : SingularSimplex.toMap σ (stdSimplex.vertex 0) ∈ T ↔ c < s := by
      rw [show SingularSimplex.toMap σ (stdSimplex.vertex 0) ∈ T ↔
        Circle.exp s ∈ Circle.exp '' Ioo c b₀ by simp only [T, levelBand, mem_preimage, h0],
        exp_mem_image_Ioo_iff hπ (by linarith [hc.1]) h₀' ⟨hs.1.le, hs.2.le⟩]
      exact and_iff_left hs₀.2
    show scaleCochain _ (Ξ : singularCochain P ℚ 1) σ -
      ((if c < s then (1 : ℚ) else 0) • (Ξ : singularCochain P ℚ 1)) σ = 0
    simp only [scaleCochain, H, vertexIndicator_vertexAt, Pi.smul_apply, smul_eq_mul,
      Set.indicator_apply, hT, sub_self]
  rw [hlev sp ⟨by linarith [hsp.1, hc.1], by linarith [hsp.2]⟩ ⟨hc.1.trans hsp.1, hsp.2⟩,
    hlev sm ⟨by linarith [hsm.1], by linarith [hsm.2, hc.2]⟩ ⟨hsm.1, hsm.2.trans hc.2⟩,
    if_pos hsp.1, if_neg hsm.2.le.not_gt, one_mul, zero_mul, sub_zero]

include hO in
omit [PreconnectedSpace V] [Nonempty V] [CompactSpace V] in
/-- A cocycle with compact support in a band is read on the cycles by some combination. -/
theorem exists_reading_combination
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hk : k ≠ 0) {a b c : ℝ} (ha : -δ ≤ a) (hc : c ∈ Ioo a b) (hb : b ≤ δ)
    {φ : singularCochain V ℚ 2} (hφ : φ ∈ compactSupportCocycles (levelBand p a b) 2) :
    ∃ w : Fin r → ℚ, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      Oriented.cupPairing O (levelBand p a b) x φ =
        k * ∑ j, w j * Finsupp.linearCombination ℤ x (γ c j) := by
  classical
  set S₁ := levelBand p a b
  have hS₁ : IsOpen S₁ := isOpen_levelBand p a b
  -- the pairing with the cocycles of the band is read on the cycles
  let e : cocyclesOn S₁ 1 →ₗ[ℚ] Fin r → ℚ :=
    { toFun := fun x j => Finsupp.linearCombination ℤ (x : singularCochain V ℚ 1) (γ c j)
      map_add' := fun x x' => funext fun j => linearCombination_add_cochain _ _ _
      map_smul' := fun q x => funext fun j => linearCombination_smul_cochain q _ _ }
  let l : cocyclesOn S₁ 1 →ₗ[ℚ] ℚ :=
    { toFun := fun x => Oriented.cupPairing O S₁ (x : singularCochain V ℚ 1) φ
      map_add' := fun x x' => Oriented.cupPairing_add_left hO hS₁ rfl x.2 x'.2 hφ
      map_smul' := fun q x => Oriented.cupPairing_smul_left hO hS₁ rfl q x.2 hφ }
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℚ (Fin r → ℚ), e.dualMap g = l := by
    rw [← LinearMap.mem_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    intro x hx
    exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hS₁ rfl
      (hspan a b ha hb c hc x x.2 fun j => congrFun (LinearMap.mem_ker.1 hx) j) hφ
  set n : Fin r → ℚ := fun j => g (Pi.single j 1) with hn
  have hgv : ∀ w, g w = n ⬝ᵥ w := fun w => by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [n, dotProduct, mul_comm]
  have hread : ∀ x ∈ cocyclesOn S₁ 1, Oriented.cupPairing O S₁ x φ =
      k * ∑ j, (k⁻¹ * n j) * Finsupp.linearCombination ℤ x (γ c j) := fun x hx => by
    show l ⟨x, hx⟩ = _
    rw [← hg, LinearMap.dualMap_apply, hgv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show n j * Finsupp.linearCombination ℤ x (γ c j) = _
    field_simp
  exact ⟨fun j => k⁻¹ * n j, hread⟩

include hπ hO in
omit [PreconnectedSpace V] [Nonempty V] [CompactSpace V] in
/-- A combination which reads a cocycle with compact support in a band gives, multiplied by
`S - Sᵀ`, the values of the cocycle on the cylinders across the band. -/
theorem linearCombination_eq_mulVec_of_reading
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hu : IsLevelDual γ O p δ S k) {a b c : ℝ} (ha : -δ ≤ a) (hc : c ∈ Ioo a b)
    (hb : b ≤ δ) {φ : singularCochain V ℚ 2}
    (hφ : φ ∈ compactSupportCocycles (levelBand p a b) 2) {w : Fin r → ℚ}
    (hread : ∀ x ∈ cocyclesOn (levelBand p a b) 1, Oriented.cupPairing O (levelBand p a b) x φ =
      k * ∑ j, w j * Finsupp.linearCombination ℤ x (γ c j))
    {sm sp : ℝ} (hsm : sm ∈ Ioo (-δ) a) (hsp : sp ∈ Ioo b δ) (i : Fin r) {W : singularChain V 2}
    (hW : singularChainBoundary V 2 W = γ sp i - γ sm i) :
    Finsupp.linearCombination ℤ φ W = ((S - Sᵀ) *ᵥ w) i := by
  classical
  set S₁ := levelBand p a b
  have hS₁ : IsOpen S₁ := isOpen_levelBand p a b
  obtain ⟨u, hucs, hupair, hu0, huR, huL⟩ := hu a b ha (hc.1.trans hc.2) hb
  set b' := φ - ∑ j, w j • u j
  have hb' : b' ∈ compactSupportCocycles S₁ 2 :=
    Submodule.sub_mem _ hφ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hucs j))
  have hcob : b' ∈ compactSupportCoboundaries S₁ 2 := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num) hS₁
      (show 1 + 2 = 3 from rfl) hb' fun x hx => ?_
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := 2) hO hS₁ rfl hx
    rw [← hF _ hb', map_sub, map_sum, hF _ hφ, hread x hx, sub_eq_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hF _ (hucs j), hupair j c hc x hx, smul_eq_mul]
    ring
  obtain ⟨η, ⟨K, -, hKS, hηK⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  have hsmI : sm ∈ Ioo (-δ) δ := ⟨hsm.1, by linarith [hsm.2, hc.1, hc.2]⟩
  have hspI : sp ∈ Ioo (-δ) δ := ⟨by linarith [hsp.1, hc.1, hc.2], hsp.2⟩
  -- the value of `η` on the two levels is zero
  have hηzero : ∀ s ∈ Ioo (-δ) δ, s ∉ Ioo a b →
      Finsupp.linearCombination ℤ η (γ s i) = 0 := fun s hs hs' =>
    linearCombination_eq_zero_of_isVanishingOn_compl (k := 1) hπ ha hb ⟨hs.1.le, hs.2.le⟩ hs'
      hKS hηK (hγ s hs i).1
  obtain ⟨Ap, hAp, hApu⟩ := huR sp ⟨hsp.1, hsp.2⟩ i
  obtain ⟨Am, hAm, hAmu⟩ := huL sm hsm i
  have huW : ∀ j, Finsupp.linearCombination ℤ (u j) W = S i j - S j i := fun j => by
    have h := hu0 j (W - (Ap - Am)) (by rw [map_sub, map_sub, hW, hAp, hAm, sub_self])
    rwa [map_sub, map_sub, hApu j, hAmu j, sub_eq_zero] at h
  have hηW : Finsupp.linearCombination ℤ b' W = 0 := by
    rw [← hη, linearCombination_singularCoboundary_eq, hW, map_sub,
      hηzero sp hspI fun h => (lt_asymm h.2 hsp.1).elim,
      hηzero sm hsmI fun h => (lt_asymm h.1 hsm.2).elim, sub_zero]
  let ev : singularCochain V ℚ 2 →ₗ[ℚ] ℚ :=
    { toFun := fun φ => Finsupp.linearCombination ℤ φ W
      map_add' := fun φ φ' => linearCombination_add_cochain φ φ' W
      map_smul' := fun q φ => linearCombination_smul_cochain q φ W }
  have h2 : ev b' = 0 := hηW
  simp only [b', map_sub, map_sum, map_smul, smul_eq_mul] at h2
  show ev φ = _
  rw [sub_eq_zero.1 h2]
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; exact congrArg (· * w j) (huW j)

include hf hπ hβ hO hO' hclosed hcpt in
/-- The values over an arc are differences of the two matrices applied to a combination which is
orthogonal to the values over an inner arc. -/
theorem exists_mem_orthogonal_eq_mulVec
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : IsLevelDual γ O p δ S k) (hk : k ≠ 0) {a₀ b₀ a₁ b₁ : ℝ} (h₀ : -δ ≤ a₀) (h₀₁ : a₀ < a₁)
    (h₁ : a₁ < b₁) (h₁₀ : b₁ < b₀) (h₀' : b₀ ≤ δ) {v : Fin r → ℚ}
    (hv : v ∈ arcValues γ β f a₀ b₀) :
    ∃ w : Fin r → ℚ, (∀ v' ∈ arcValues γ β f a₁ b₁, w ⬝ᵥ v' = 0) ∧ (S - Sᵀ) *ᵥ w = v := by
  obtain ⟨Ξ, rfl⟩ := hv
  set c := (a₁ + b₁) / 2
  have hc : c ∈ Ioo a₁ b₁ := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  obtain ⟨ω, hω, hωC, hωval⟩ := exists_step_cocycle (β := β) hf hπ hγ hcyl h₀
    (⟨h₀₁.trans hc.1, hc.2.trans h₁₀⟩ : c ∈ Ioo a₀ b₀) h₀' Ξ
  set C : Set P := f ⁻¹' {Circle.exp c}
  have hC : IsClosed C := isClosed_singleton.preimage f.continuous
  have hCU : C ⊆ levelBand f a₁ b₁ := fun y hy => ⟨c, hc, (mem_singleton_iff.1 hy).symm⟩
  set b := singularCochainMap ℚ ℚ 2 (slice β (-1)) ω with hbdef
  have hb : b ∈ compactSupportCocycles (levelBand p a₁ b₁) 2 := by
    refine ⟨⟨slice β (-1) ⁻¹' C, (hC.preimage (slice β (-1)).continuous).isCompact,
      fun y hy => (mem_levelBand_iff hf a₁ b₁ (-1) y).1 (hCU hy),
      (hωC.singularCochainMap ℚ (slice β (-1))).mono fun y hy => hy⟩, ?_⟩
    show singularCoboundary ℚ V ℚ 2 b = 0
    rw [hbdef, ← singularCochainMap_singularCoboundary, hω, map_zero]
  obtain ⟨w, hread⟩ := exists_reading_combination hO hspan hk (by linarith) hc (by linarith) hb
  refine ⟨w, ?_, funext fun i => ?_⟩
  · rintro _ ⟨⟨Ξ₁, hΞ₁⟩, rfl⟩
    have h := cupPairing_eq_zero_of_extension hβ hO hO' (by norm_num) (show 1 + 2 = 3 from rfl)
      hclosed hcpt (isOpen_levelBand f a₁ b₁) (fun t y => mem_levelBand_iff hf a₁ b₁ t y)
      hω hC hCU hωC hΞ₁
    rw [hread _ (singularCochainMap_slice_mem_cocyclesOn
      (fun t y => mem_levelBand_iff hf a₁ b₁ t y) hΞ₁ (-1))] at h
    exact (mul_eq_zero.1 h).resolve_left hk
  set sm := (a₀ + a₁) / 2
  set sp := (b₁ + b₀) / 2
  have hsm : sm ∈ Ioo a₀ a₁ := ⟨by simp only [sm]; linarith, by simp only [sm]; linarith⟩
  have hsp : sp ∈ Ioo b₁ b₀ := ⟨by simp only [sp]; linarith, by simp only [sp]; linarith⟩
  obtain ⟨W, hW, hWd⟩ := hcyl a₀ b₀ h₀ h₀' sm ⟨hsm.1, by linarith [hsm.2]⟩ sp
    ⟨by linarith [hsp.1], hsp.2⟩ i
  rw [← linearCombination_eq_mulVec_of_reading hπ hO hγ hu (by linarith) hc (by linarith) hb hread
      ⟨by linarith [hsm.1], hsm.2⟩ ⟨hsp.1, by linarith [hsp.2]⟩ i hWd,
    hωval sm ⟨hsm.1, hsm.2.trans hc.1⟩ sp ⟨hc.2.trans hsp.1, hsp.2⟩ i W hW hWd]

include hf hπ hβ hO hO' hclosed hcpt in
/-- **A metaboliser from the levels.**  Under the hypotheses described at the head of the file,
the matrix `S` vanishes on a subspace of at least half the dimension. -/
theorem exists_isotropic_of_pages (hδ : 0 < δ) {L : Set P} (hLβ : Disjoint L (range β))
    (hL : ∀ x ∈ L, f x ∉ Circle.exp '' Icc (-δ) δ)
    (hclass : ∀ c : singularCochain P ℚ 2, singularCoboundary ℚ P ℚ 2 c = 0 →
      ∀ N : Set P, IsOpen N → L ⊆ N → IsVanishingOn c N →
        ∀ z ∈ singularChainsIn P Lᶜ 2, singularChainBoundary P 2 z = 0 →
          Finsupp.linearCombination ℤ c z = 0)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : IsLevelDual γ O p δ S k) (hk : k ≠ 0) :
    ∃ K : Submodule ℚ (Fin r → ℚ), r ≤ 2 * finrank ℚ K ∧
      ∀ x ∈ K, ∀ y ∈ K, x ⬝ᵥ S *ᵥ y = 0 := by
  classical
  -- an arc on whose subarcs the values are constant
  let good : ℕ → Prop := fun d =>
    ∃ a b, -δ ≤ a ∧ a < b ∧ b ≤ δ ∧ finrank ℚ (arcValues γ β f a b) = d
  have hbound : ∀ a b, finrank ℚ (arcValues γ β f a b) ≤ r := fun a b =>
    (Submodule.finrank_le _).trans (by simp)
  obtain ⟨d, ⟨a₀, b₀, h₀, hab, h₀', hd⟩, hmax⟩ : ∃ d, good d ∧ ∀ e, good e → e ≤ d := by
    refine ⟨Nat.findGreatest good r, ?_, ?_⟩
    · exact Nat.findGreatest_spec (hbound _ _)
        ⟨-δ, δ, le_rfl, by linarith, le_rfl, rfl⟩
    · rintro e ⟨a, b, ha, hab, hb, rfl⟩
      exact Nat.le_findGreatest (hbound _ _) ⟨a, b, ha, hab, hb, rfl⟩
  set R := arcValues γ β f a₀ b₀
  have hsame : ∀ a b, a₀ ≤ a → a < b → b ≤ b₀ → arcValues γ β f a b = R := fun a b ha hab' hb =>
    (Submodule.eq_of_le_of_finrank_le (arcValues_le hf hcyl h₀ h₀' ha hab' hb)
      (by rw [hd]; exact hmax _ ⟨a, b, by linarith, hab', by linarith, rfl⟩)).symm
  set K : Submodule ℚ (Fin r → ℚ) :=
    R.dualAnnihilator.comap (dotProductEquiv ℚ (Fin r)).toLinearMap
  have hKmem : ∀ x, x ∈ K ↔ ∀ v ∈ R, x ⬝ᵥ v = 0 := fun x => by
    simp [K, Submodule.mem_dualAnnihilator]
  have hKrank : finrank ℚ K + finrank ℚ R = r := by
    have h1 : finrank ℚ K = finrank ℚ R.dualAnnihilator := by
      rw [← LinearEquiv.finrank_map_eq (dotProductEquiv ℚ (Fin r)) K]
      exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _
        (Submodule.map_comap_eq_of_surjective (dotProductEquiv ℚ (Fin r)).surjective _))
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    rw [h1, add_comm, h2, finrank_fin_fun]
  set e := (b₀ - a₀) / 3 with he
  have he0 : 0 < e := by rw [he]; linarith
  refine ⟨K, ?_, fun x hx y hy => ?_⟩
  · -- the values lie in the image of the annihilator
    have hle : R ≤ K.map (Matrix.mulVecLin (S - Sᵀ)) := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := exists_mem_orthogonal_eq_mulVec hf hπ hβ hO hO' hclosed hcpt hγ hcyl
        hspan hu hk h₀ (show a₀ < a₀ + e by linarith) (show a₀ + e < a₀ + 2 * e by linarith)
        (show a₀ + 2 * e < b₀ by rw [he]; linarith) h₀' hv
      refine ⟨w, (hKmem w).2 fun v' hv' => hw v' ?_, hwv⟩
      rwa [hsame _ _ (by linarith) (by linarith) (by rw [he]; linarith)]
    have := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ K)
    omega
  · -- clear the denominators of the first vector
    obtain ⟨⟨N, hN⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ x
    choose x' hx' using fun i => hint i (Finset.mem_univ i)
    have hN0 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hN)
    have hxeq : (fun i => (x' i : ℚ)) = (N : ℚ) • x := funext fun i => by
      have := hx' i
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
      rw [this]
      rfl
    have hmid : a₀ + e ∈ Ioo a₀ b₀ := ⟨by linarith, by rw [he]; linarith⟩
    have h := matrix_value_eq_zero hf hπ hβ hO hO' hclosed hcpt hLβ hL hclass hγ hu
      h₀ hmid.1 le_rfl hmid.2 h₀' x' y
      (fun v hv => by
        rw [hsame _ _ (by linarith) hmid.2 le_rfl] at hv
        rw [hxeq, smul_dotProduct, (hKmem x).1 hx v hv, smul_zero])
      (fun v hv => by
        rw [hsame _ _ le_rfl hmid.1 hmid.2.le] at hv
        exact (hKmem y).1 hy v hv)
    rw [hxeq, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left hN0

end End

end AlgebraicTopology
