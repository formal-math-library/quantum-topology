/-
A closed orientable 3-manifold that is none of the exceptions to the uniqueness of Seifert
fibrations up to isotopy.
-/
import Canon.Lemmas.Checks.Seifert.ProductFibration
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Homology
import Canon.Lemmas.FurtherTheory.SeifertThree.Multiplicities
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleGroup
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.Riemannian.Elliptisation.SumGroup
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.TwistedAlexander.ContractibleCover
import Canon.Manifold.Orientation.IsProduct.Sanity
import Canon.Manifold3.HalfTurnManifold.Sanity
import Canon.Manifold3.HantzscheWendt.Sanity
import Canon.Manifold3.LensSpace.Sanity
import Canon.Manifold3.RealProjectiveSpace.Sanity

/-!
# Surfaces of higher genus times the circle

The theorem that two Seifert fibrations of a closed orientable 3-manifold are isotopic leaves out a
list of manifolds.  The product of a closed orientable surface of genus at least two with the circle
is none of them: its fundamental group is not commutative, and it has two independent homomorphisms
to the integers.

## Main results

* `Checks.SeifertCase.isNoException`: the product meets every hypothesis of that theorem.
* `Checks.SeifertCase.exists_prod_circle`: there is such a closed orientable manifold.
-/

open Set Function Manifold3
open scoped Manifold ContDiff

namespace Checks.SeifertCase

/-! ### The fundamental group -/

section Group

variable {M F : Type} [TopologicalSpace M] [TopologicalSpace F] {g : ℕ}

/-- The fundamental group of a product with the circle is the product with the integers. -/
theorem exists_mulEquiv (e : M ≃ₜ F × Circle) (x : M) :
    ∃ E : FundamentalGroup M x ≃* FundamentalGroup F (e x).1 × Multiplicative ℤ, ∀ γ,
      (E γ).2 = Circle.fundamentalGroupEquiv (e x).2
        (FundamentalGroup.map (ContinuousMap.snd.comp (e : C(M, F × Circle))) x γ) :=
  ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans
    ((FundamentalGroup.prodMulEquiv (e x).1 (e x).2).trans
      ((MulEquiv.refl _).prodCongr (Circle.fundamentalGroupEquiv (e x).2))), fun γ => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
    rfl⟩

/-- A closed surface of positive genus has a loop that a homomorphism to the integers counts
once. -/
theorem exists_hom_eq_ofAdd_one (hF : Surface.IsOfType F g 0 0) (hg : 0 < g) (y : F) :
    ∃ (ρ : FundamentalGroup F y →* Multiplicative ℤ) (α : FundamentalGroup F y),
      ρ α = Multiplicative.ofAdd 1 := by
  obtain ⟨f⟩ := hF.nonempty_addEquiv_abelianization_of_closed y
  let i : Fin (2 * g) := ⟨0, by omega⟩
  obtain ⟨α, hα⟩ := QuotientGroup.mk_surjective (f.symm (Pi.single i 1)).toMul
  refine ⟨(((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp f.toAddMonoidHom).toMultiplicativeRight).comp
    Abelianization.of, α, ?_⟩
  have h : f (Additive.ofMul (Abelianization.of α)) = Pi.single i 1 :=
    (congrArg (fun a => f (Additive.ofMul a)) hα).trans (f.apply_symm_apply _)
  show Multiplicative.ofAdd (f (Additive.ofMul (Abelianization.of α)) i) = _
  rw [h, Pi.single_eq_same]

/-- The fundamental group of a closed surface of genus at least two is not commutative. -/
theorem exists_mul_ne_mul (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g) (y : F) :
    ∃ α β : FundamentalGroup F y, α * β ≠ β * α := by
  obtain ⟨ρ, α, hα⟩ := exists_hom_eq_ofAdd_one hF (by omega) y
  by_contra! h
  have h1 : α ∈ Subgroup.center (FundamentalGroup F y) :=
    Subgroup.mem_center_iff.2 fun β => h β α
  rw [hF.center_fundamentalGroup_eq_bot (by omega), Subgroup.mem_bot] at h1
  rw [h1, map_one] at hα
  exact absurd (congrArg Multiplicative.toAdd hα) (by decide)

/-- A homomorphism from a finite group to the integers is trivial. -/
theorem hom_eq_one_of_finite {G : Type*} [Group G] [Finite G] (φ : G →* Multiplicative ℤ) (a : G) :
    φ a = 1 :=
  (isOfFinOrder_iff_eq_one _).1 (φ.isOfFinOrder (isOfFinOrder_of_finite a))

/-- The second projection gives a homomorphism to the integers that is not trivial. -/
theorem exists_hom_ne_one (e : M ≃ₜ F × Circle) (x : M) :
    ∃ (φ : FundamentalGroup M x →* Multiplicative ℤ) (γ : FundamentalGroup M x), φ γ ≠ 1 := by
  obtain ⟨E, -⟩ := exists_mulEquiv e x
  exact ⟨(MonoidHom.snd _ _).comp E.toMonoidHom, E.symm (1, Multiplicative.ofAdd 1), by simp⟩

/-- A surface of genus at least two times the circle is not homeomorphic to a space with a
commutative fundamental group. -/
theorem isEmpty_of_comm (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g) (e : M ≃ₜ F × Circle) (x : M)
    {X : Type} [TopologicalSpace X] (h : ∀ (y : X) (α β : FundamentalGroup X y), α * β = β * α) :
    IsEmpty (M ≃ₜ X) := ⟨fun k => by
  obtain ⟨E, -⟩ := exists_mulEquiv e x
  obtain ⟨α, β, hαβ⟩ := exists_mul_ne_mul hF hg (e x).1
  refine hαβ (congrArg Prod.fst (E.symm.injective
    ((FundamentalGroup.map_homeomorph_bijective k x).1 ?_) : (α, (1 : Multiplicative ℤ)) * (β, 1) =
      (β, 1) * (α, 1)))
  rw [map_mul, map_mul, map_mul, map_mul, h]⟩

/-- A surface times the circle is not homeomorphic to a space whose fundamental group has no
homomorphism to the integers but the trivial one. -/
theorem isEmpty_of_forall_hom (e : M ≃ₜ F × Circle) (x : M) {X : Type} [TopologicalSpace X]
    (h : ∀ (y : X) (φ : FundamentalGroup X y →* Multiplicative ℤ) (γ : FundamentalGroup X y),
      φ γ = 1) : IsEmpty (M ≃ₜ X) := ⟨fun k => by
  obtain ⟨φ, γ, hφ⟩ := exists_hom_ne_one e x
  let K := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective k x)
  exact hφ (by simpa using h (k x) (φ.comp K.symm.toMonoidHom) (K γ))⟩

end Group

/-! ### The exceptions -/

section Exceptions

variable {M F : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace F]
  {g : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not the 3-sphere. -/
theorem isEmpty_sphere (e : M ≃ₜ F × Circle) :
    IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isEmpty_of_forall_hom e x fun y φ γ => by rw [Subsingleton.elim γ 1, map_one]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not a lens space. -/
theorem isEmpty_lensSpace (e : M ≃ₜ F × Circle) {p : ℕ} {q : ℤ} (hp : 2 ≤ p)
    (hq : IsCoprime (p : ℤ) q) : IsEmpty (M ≃ₜ LensSpace p q) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine isEmpty_of_forall_hom e x fun y φ γ => ?_
  have : Finite (FundamentalGroup (LensSpace p q) y) := Nat.finite_of_card_ne_zero (by
    rw [LensSpace.Sanity.card_fundamentalGroup p (by omega) q hq y]
    omega)
  exact hom_eq_one_of_finite φ γ

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not that of the 2-sphere with the circle. -/
theorem isEmpty_sphere_prod (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g) (e : M ≃ₜ F × Circle) :
    IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine isEmpty_of_comm hF hg e x fun y α β => ?_
  obtain ⟨f⟩ := FurtherTheory.SkeinFloer.nonempty_fundamentalGroup_sphereCircle_mulEquiv y
  exact f.injective (by rw [map_mul, map_mul, mul_comm])

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not the 3-torus. -/
theorem isEmpty_torus (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g) (e : M ≃ₜ F × Circle) :
    IsEmpty (M ≃ₜ Circle × Circle × Circle) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact isEmpty_of_comm hF hg e x fun y α β => (FundamentalGroup.torusThreeEquiv y.1 y.2.1
    y.2.2).injective (by rw [map_mul, map_mul, mul_comm])

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not the sum of two projective spaces. -/
theorem isEmpty_projectiveSum (e : M ≃ₜ F × Circle) {A A' P : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A] [TopologicalSpace A']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A'] [IsManifold (𝓡 3) ∞ A'] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [T2Space A] [T2Space A']
    {oA : Manifold.Orientation (𝓡 3) A} {oA' : Manifold.Orientation (𝓡 3) A'}
    {oP : Manifold.Orientation (𝓡 3) P} (hA : IsRealProjectiveSpace (𝓡 3) A)
    (hA' : IsRealProjectiveSpace (𝓡 3) A') (hP : IsConnectedSum oA oA' oP) :
    IsEmpty (M ≃ₜ P) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have : ConnectedSpace A := IsRealProjectiveSpace.Sanity.connectedSpace hA
  have : ConnectedSpace A' := IsRealProjectiveSpace.Sanity.connectedSpace hA'
  have : LocallyPathConnectedSpace A := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) A
  have : LocallyPathConnectedSpace A' := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) A'
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace A' := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨a'⟩ := (inferInstance : Nonempty A')
  have hfin : ∀ {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
      [IsManifold (𝓡 3) ∞ B], IsRealProjectiveSpace (𝓡 3) B → ∀ b : B,
        Finite (FundamentalGroup B b) := fun hB b => Nat.finite_of_card_ne_zero (by
    rw [IsRealProjectiveSpace.Sanity.card_fundamentalGroup hB b]
    omega)
  have := hfin hA a
  have := hfin hA' a'
  refine isEmpty_of_forall_hom e x fun y φ γ => ?_
  obtain ⟨E⟩ := hP.nonempty_coprod_mulEquiv (by simp) a a' y
  have h : φ.comp E.toMonoidHom = 1 := Monoid.Coprod.hom_ext
    (MonoidHom.ext fun b => hom_eq_one_of_finite (φ.comp (E.toMonoidHom.comp Monoid.Coprod.inl)) b)
    (MonoidHom.ext fun b => hom_eq_one_of_finite (φ.comp (E.toMonoidHom.comp Monoid.Coprod.inr)) b)
  simpa using DFunLike.congr_fun h (E.symm γ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The product is not the Hantzsche–Wendt manifold. -/
theorem not_isHantzscheWendt (e : M ≃ₜ F × Circle) : ¬IsHantzscheWendt M := fun h => by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨ψ, hψ⟩ := HantzscheWendtTests.exists_lift_circle h
    (ContinuousMap.snd.comp (e : C(M, F × Circle)))
  obtain ⟨E, hE⟩ := exists_mulEquiv e x
  have h1 := hE (E.symm (1, Multiplicative.ofAdd 1))
  rw [Circle.map_eq_one_of_lift _ ψ (fun a => (hψ a).symm), E.apply_symm_apply] at h1
  exact absurd (congrArg Multiplicative.toAdd (h1.trans (map_one (Circle.fundamentalGroupEquiv _))))
    one_ne_zero

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product is not the half-turn manifold. -/
theorem not_isHalfTurnManifold (hF : Surface.IsOfType F g 0 0) (hg : 0 < g) (e : M ≃ₜ F × Circle) :
    ¬IsHalfTurnManifold M := fun h => by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨E, hE⟩ := exists_mulEquiv e x
  obtain ⟨ρ, α, hα⟩ := exists_hom_eq_ofAdd_one hF hg (e x).1
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨f, hf⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) M)
    ((ρ.comp (MonoidHom.fst _ _)).comp E.toMonoidHom)
  let p : C(M, Circle) := ContinuousMap.snd.comp (e : C(M, F × Circle))
  obtain ⟨a, b, hab, ψ, hψ⟩ := HalfTurnTests.betti_le_one h p f
  let D : C(M, Circle) →* (FundamentalGroup M x →* Multiplicative ℤ) := MonoidHom.mk'
    (fun u => (Circle.fundamentalGroupEquiv (u x)).toMonoidHom.comp (FundamentalGroup.map u x))
    fun u v => MonoidHom.ext fun γ => Circle.fundamentalGroupEquiv_map_mul u v x γ
  have hD : D p ^ a * D f ^ b = 1 := by
    rw [← map_zpow, ← map_zpow, ← map_mul]
    refine MonoidHom.ext fun γ => ?_
    show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (p ^ a * f ^ b) x γ) = 1
    rw [Circle.map_eq_one_of_lift _ ψ fun y => (hψ y).symm]
    exact map_one (Circle.fundamentalGroupEquiv _)
  have hval : ∀ (β : FundamentalGroup F (e x).1) (m : Multiplicative ℤ),
      m ^ a * ρ β ^ b = 1 := fun β m => by
    have h1 := DFunLike.congr_fun hD (E.symm (β, m))
    have hp : D p (E.symm (β, m)) = m := (hE _).symm.trans (by rw [E.apply_symm_apply])
    have hf' : D f (E.symm (β, m)) = ρ β := (hf _).trans (by simp)
    rw [← hp, ← hf']
    exact h1
  have ha := hval 1 (Multiplicative.ofAdd 1)
  have hb := hval α 1
  rw [map_one ρ, one_zpow, mul_one] at ha
  rw [hα, one_zpow, one_mul] at hb
  rcases hab with h0 | h0
  · exact h0 (by simpa using congrArg Multiplicative.toAdd ha)
  · exact h0 (by simpa using congrArg Multiplicative.toAdd hb)

/-- The product is no prism manifold: over the sphere with three cone points of orders `2`, `2` and
`n` the first homology is finite. -/
theorem not_exists_prism (e : M ≃ₜ F × Circle) (o : Manifold.Orientation (𝓡 3) M) :
    ¬∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n := by
  rintro ⟨S, V, n, hn, hB, hV, h1, h2, h3⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨⟨b, ε, g', m⟩, ⟨hI, h⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨rfl, rfl⟩ := Surface.closedType_unique h.1
    (show if true = true then Surface.IsOfType (Quotient S.fibres) 0 0 0
      else Surface.IsNonorientableOfGenus (Quotient S.fibres) 0 by simpa using hB)
  have hm := FurtherTheory.map_fst_pairs_eq h (V := fun i : Fin 3 => V i.succ)
    (fun i k hik => hV.1 ((Fin.succ_injective 3).ne hik))
    (FurtherNotions.exists_regular_of_isTubeSystem hV)
  have hcard := h.card_abelianization x
  have hm' : m.map Prod.fst = 2 ::ₘ 2 ::ₘ {n} := by
    rw [show m.map Prod.fst = _ from hm, Fin.univ_val_map]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h1, h2]
    rw [show (V (Fin.succ 2)).α = n from h3, Multiset.filter_eq_self.2]
    · rfl
    · simp [show n ≠ 1 by omega]
  obtain ⟨⟨_, β₁⟩, hy₁, rfl, hm₁⟩ := (Multiset.map_eq_cons Prod.fst m _ 2).2 hm'
  obtain ⟨⟨_, β₂⟩, hy₂, rfl, hm₂⟩ := (Multiset.map_eq_cons Prod.fst _ _ 2).2 hm₁
  obtain ⟨⟨k, β₃⟩, hy₃, hk⟩ := Multiset.map_eq_singleton.1 hm₂
  obtain rfl : k = n := hk
  have hmeq : m = (2, β₁) ::ₘ (2, β₂) ::ₘ {(k, β₃)} := by
    rw [← hy₃, Multiset.cons_erase hy₂, Multiset.cons_erase hy₁]
  subst hmeq
  obtain ⟨h0₁, h1₁, -⟩ := hI (2, β₁) (by simp)
  obtain ⟨h0₂, h1₂, -⟩ := hI (2, β₂) (by simp)
  obtain ⟨h0₃, h1₃, -⟩ := hI (k, β₃) (by simp)
  obtain rfl : β₁ = 1 := by simp only at h0₁ h1₁; omega
  obtain rfl : β₂ = 1 := by simp only at h0₂ h1₂; omega
  have : Finite (Abelianization (FundamentalGroup M x)) := Nat.finite_of_card_ne_zero fun h0 => by
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    rw [h0] at hcard
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] at hcard
    have hsum : (b : ℚ) + (1 / 2 + (1 / 2 + β₃ / k)) = 0 := by
      simpa [hk0] using hcard.symm
    have hz : ((b + 1) * k + β₃ : ℚ) = 0 := by field_simp at hsum; linarith
    have hz' : (b + 1) * k + β₃ = 0 := by exact_mod_cast hz
    have hdvd : (k : ℤ) ∣ β₃ := ⟨-(b + 1), by linarith⟩
    exact absurd (Int.le_of_dvd h0₃ hdvd) (not_le.2 h1₃)
  obtain ⟨φ, γ, hφ⟩ := exists_hom_ne_one e x
  exact hφ (by simpa using hom_eq_one_of_finite (Abelianization.lift φ) (Abelianization.of γ))

/-- **A surface of genus at least two times the circle is no exception.**  It meets every hypothesis
of the theorem that two Seifert fibrations of a closed orientable 3-manifold are isotopic. -/
theorem isNoException (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (e : M ≃ₜ F × Circle)
    (o : Manifold.Orientation (𝓡 3) M) :
    Nonempty (SeifertFibration M) ∧
      IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∀ (p : ℕ) (q : ℤ), 2 ≤ p → IsCoprime (p : ℤ) q → IsEmpty (M ≃ₜ LensSpace p q)) ∧
      IsEmpty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
      (∀ (A : Type) [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
        [IsManifold (𝓡 3) ∞ A] (A' : Type) [TopologicalSpace A']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A'] [IsManifold (𝓡 3) ∞ A'] (P : Type)
        [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        [T2Space A] [T2Space A'] [T2Space P]
        (oA : Manifold.Orientation (𝓡 3) A) (oA' : Manifold.Orientation (𝓡 3) A')
        (oP : Manifold.Orientation (𝓡 3) P),
        IsRealProjectiveSpace (𝓡 3) A → IsRealProjectiveSpace (𝓡 3) A' →
          IsConnectedSum oA oA' oP → IsEmpty (M ≃ₜ P)) ∧
      (¬∃ (S : SeifertFibration M) (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
        Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
        (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n) ∧
      IsEmpty (M ≃ₜ Circle × Circle × Circle) ∧ ¬IsHalfTurnManifold M ∧ ¬IsHantzscheWendt M :=
  ⟨(exists_seifertFibration_of_prod_circle e o).nonempty, isEmpty_sphere e,
    fun _ _ => isEmpty_lensSpace e, isEmpty_sphere_prod hF hg e,
    fun A _ _ _ A' _ _ _ P _ _ _ _ _ _ oA oA' oP => isEmpty_projectiveSum e,
    not_exists_prism e o, isEmpty_torus hF hg e, not_isHalfTurnManifold hF (by omega) e,
    not_isHantzscheWendt e⟩

end Exceptions

/-- **There is such a manifold**: a closed connected oriented 3-manifold that is the product of a
closed orientable surface of genus `g` with the circle. -/
theorem exists_prod_circle (g : ℕ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M), T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
        Manifold.IsOrientableB (𝓡 3) M ∧ Nonempty (M ≃ₜ Surface.standard g × Circle) := by
  obtain ⟨M, _, _, _, o, φ, ⟨ψ, rfl⟩, -⟩ :=
    Manifold.Orientation.exists_isProduct_circleOrientation (Surface.standardOrientation g)
  have e : M ≃ₜ Surface.standard g × Circle := ψ.toHomeomorph
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  exact ⟨M, inferInstance, inferInstance, inferInstance, e.symm.t2Space, e.symm.compactSpace,
    e.symm.surjective.connectedSpace e.symm.continuous, ⟨o⟩, ⟨e⟩⟩

end Checks.SeifertCase
