/-
Level systems modulo two from rational classes dual to the cycles of the levels.
-/
import Canon.Lemmas.Duality.ModTwo.LevelSystem
import Canon.Lemmas.Duality.ModTwo.OpenDuality
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.MixedLemmas.Duality.CupPairing

/-!
# Level systems from dual classes

Let `p` be a map of a closed oriented 3-manifold to the circle, with cycles on its levels that move
continuously with the level.  Suppose that every band of levels has rational classes dual to the
cycles up to a sign, whose values on chains bounded by the cycles on either side of the band are an
integral matrix and its transpose, and that the cycles detect the first cohomology modulo two of the
bands.  Then the cycles and the matrix modulo two are a level system: the integral duals of the
cycles have the same values as the rational classes up to the sign, which modulo two is one.

## Main results

* `AlgebraicTopology.ModTwo.linearCombination_cup_of_isDual`: the product modulo two with an
  integral dual of a cycle.
* `AlgebraicTopology.ModTwo.isLevelSystem_of_isLevelDual`.
-/

open Set Matrix MixedLemmas.Duality

noncomputable section

namespace AlgebraicTopology.ModTwo

section Dual

variable {M : Type} [TopologicalSpace M] [T2Space M] {n p q : ℕ}
  {O : singularChain M n → M → Prop}

/-- **The product modulo two with a dual class.**  Let the integral cochain `α` with compact support
in the open set `U` be dual to the cycle `z`, and let `x` be a cocycle of `U` modulo two.  The value
of `x ⌣ α` on a fundamental chain of the support is the value of `x` on `z`. -/
theorem linearCombination_cup_of_isDual (hO : IsOrientation O) (hpq : p + q = n) {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {α : singularCochain M ℤ q}
    {z : singularChain M p} (hα : IsDual O U p q α z)
    (hαK : IsVanishingOn (Int.castAddHom (ZMod 2) ∘ α : singularCochain M (ZMod 2) q) Kᶜ)
    {μ : singularChain M n} (hμU : μ ∈ singularChainsIn M U n)
    (hμ : IsOrientedFundamentalChain O K μ) {x : singularCochain M (ZMod 2) p}
    (hx : IsVanishingOn (singularCoboundary (ZMod 2) M (ZMod 2) p x) U) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p q n x
        (Int.castAddHom (ZMod 2) ∘ α : singularCochain M (ZMod 2) q)) μ =
      Finsupp.linearCombination ℤ x z := by
  obtain ⟨K₀, hK₀, hK₀U, hα₀, μ₀, hμ₀U, hμ₀, f, hf, hfe⟩ := hα
  obtain ⟨ν, hνU, hν⟩ := exists_isOrientedFundamentalChain_mem hO (hK.union hK₀) hU
    (union_subset hKU hK₀U)
  have hδ : singularCoboundary (ZMod 2) M (ZMod 2) q
      (Int.castAddHom (ZMod 2) ∘ α : singularCochain M (ZMod 2) q) = 0 := by
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2),
      show singularCoboundary ℤ M ℤ q α = 0 from hα₀.2]
    exact funext fun σ => map_zero _
  have hαK₀ : IsVanishingOn (Int.castAddHom (ZMod 2) ∘ α : singularCochain M (ZMod 2) q) K₀ᶜ :=
    fun σ hσ => by simp [mem_relativeCochains_iff_forall.1 hα₀.1 σ hσ]
  rw [linearCombination_cup_eq_of_isOrientedFundamentalChain hO hpq hU hK hKU hx hδ hαK hμU hμ hνU
      (hν.mono subset_union_left),
    linearCombination_cup_eq_of_isOrientedFundamentalChain hO hpq hU hK₀ hK₀U hx hδ hαK₀ hνU
      (hν.mono subset_union_right) hμ₀U hμ₀]
  have h := linearCombination_singularCoboundary_eq (R := ZMod 2) p x f
  rw [hfe, hx.linearCombination_eq_zero hf, map_sub, linearCombination_capChain] at h
  rw [← sub_eq_zero.1 h.symm]
  congr 2
  funext σ
  rw [cochainCupAux_apply, zsmul_eq_mul, mul_comm]
  rfl

end Dual

/-- The value of a cochain modulo two on a chain, as a linear map. -/
def valueOn {V : Type} [TopologicalSpace V] {q : ℕ} (z : singularChain V q) :
    singularCochain V (ZMod 2) q →ₗ[ZMod 2] ZMod 2 where
  toFun φ := Finsupp.linearCombination ℤ φ z
  map_add' φ φ' := linearCombination_add_cochain φ φ' z
  map_smul' c φ := linearCombination_smul_cochain c φ z

section Levels

variable {V : Type} [TopologicalSpace V] [T2Space V] {r : ℕ}
  {O : singularChain V 3 → V → Prop} {p : C(V, Circle)} {γ : ℝ → Fin r → singularChain V 1}

/-- **The dual cochain of a cycle.**  For every cycle and every band there is a cochain modulo two
whose coboundary has compact support in the band and is dual to the cycle there, and whose values on
the cycles on either side of the band are the entries of the matrix and of its transpose. -/
theorem exists_dualCochain (hO : IsOrientation O) {S : Matrix (Fin r) (Fin r) ℤ} {k : ℚ}
    (hk : k = 1 ∨ k = -1)
    (hγ : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p 1 γ)
    (hdual : End.IsLevelDual γ O p 1 (S.map (Int.castRingHom ℚ)) k) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (j : Fin r) :
    ∃ K, IsCompact K ∧ K ⊆ levelBand p a b ∧ ∃ η : singularCochain V (ZMod 2) 1,
      IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 η) Kᶜ ∧
      (∀ μ ∈ singularChainsIn V (levelBand p a b) 3, IsOrientedFundamentalChain O K μ → ∀ x,
        IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) (levelBand p a b) →
          ∀ s ∈ Ioo a b, Finsupp.linearCombination ℤ (cochainCupAux
            (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 3 x
              (singularCoboundary (ZMod 2) V (ZMod 2) 1 η)) μ =
                Finsupp.linearCombination ℤ x (γ s j)) ∧
      (∀ s ∈ Ioo b 1, ∀ i, Finsupp.linearCombination ℤ η (γ s i) = (S i j : ZMod 2)) ∧
      ∀ s ∈ Ioo (-1) a, ∀ i, Finsupp.linearCombination ℤ η (γ s i) = (S j i : ZMod 2) := by
  set U := levelBand p a b
  have hU : IsOpen U := isOpen_levelBand p a b
  set c := (a + b) / 2 with hc
  have hcab : c ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hc1 : c ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb hcab
  -- the integral dual of the cycle at the middle level
  have hzU : γ c j ∈ singularChainsIn V U 1 :=
    singularChainsIn_mono (show p ⁻¹' {Circle.exp c} ⊆ U from fun v hv => ⟨c, hcab, hv.symm⟩) 1
      (hγ c hc1 j).1
  obtain ⟨α, hα⟩ := (hasDuality_of_isOpen hO three_ne_zero hU).exists_isDual
    (show 1 + 2 = 3 from rfl) _ hzU (hγ c hc1 j).2
  obtain ⟨K, hK, hKU, hαc, μ, hμU, hμ, -⟩ := id hα
  have hαK : IsVanishingOn (Int.castAddHom (ZMod 2) ∘ α : singularCochain V (ZMod 2) 2) Kᶜ :=
    fun σ hσ => by simp [mem_relativeCochains_iff_forall.1 hαc.1 σ hσ]
  have hδ : singularCoboundary (ZMod 2) V (ZMod 2) 2
      (Int.castAddHom (ZMod 2) ∘ α : singularCochain V (ZMod 2) 2) = 0 := by
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ (ZMod 2),
      show singularCoboundary ℤ V ℤ 2 α = 0 from hαc.2]
    exact funext fun σ => map_zero _
  -- it is a coboundary of the whole manifold, as the cycle bounds
  obtain ⟨_, -, -, η, -, hη⟩ :=
    exists_coboundary_of_forall_cup_eq_zero hO (show 1 + (1 + 1) = 3 from rfl) isOpen_univ hK
      (subset_univ K) hδ hαK (singularChainsIn_mono (subset_univ U) 3 hμU) hμ fun x hx => by
        rw [linearCombination_cup_of_isDual hO (show 1 + 2 = 3 from rfl) hU hK hKU hα hαK hμU hμ
          (hx.mono (subset_univ U))]
        obtain ⟨_, -, -, -, h, -⟩ := hdual (-1) ((-1 + c) / 2) le_rfl (by linarith [hc1.1])
          (by linarith [hc1.2])
        obtain ⟨A, hA, -⟩ := h c ⟨by linarith [hc1.1], hc1.2⟩ j
        rw [← hA, ← linearCombination_singularCoboundary_eq (R := ZMod 2)]
        exact hx.linearCombination_eq_zero ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  -- comparison with the rational class
  obtain ⟨u, hu, hup, -, hur, hul⟩ := hdual a b ha hab hb
  have hneg : (-k) • ratCochain α ∈ compactSupportCocycles U 2 :=
    Submodule.smul_mem _ _ hα.ratCochain_mem
  obtain ⟨θ, ⟨L, hL, hLU, hθL⟩, hθ⟩ := mem_compactSupportCoboundaries_succ.1
    (Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO three_ne_zero hU
      (show 1 + 2 = 3 from rfl) (Submodule.add_mem _ (hu j) hneg) fun x hx => by
        rw [Oriented.cupPairing_add_right hO hU rfl hx (hu j) hneg,
          Oriented.cupPairing_smul_right hO hU rfl _ hx hα.ratCochain_mem, hup j c hcab x hx,
          hα.cupPairing_eq hO hU rfl hx]
        ring)
  have hval : ∀ s ∈ Ioo (-1 : ℝ) 1, s ∉ Ioo a b → ∀ (i : Fin r) (m : ℤ) (A : singularChain V 2),
      singularChainBoundary V 2 A = γ s i → Finsupp.linearCombination ℤ (u j) A = m →
        Finsupp.linearCombination ℤ η (γ s i) = (m : ZMod 2) := by
    intro s hs hs' i m A hA hm
    have h0 : Finsupp.linearCombination ℤ θ (γ s i) = 0 :=
      linearCombination_eq_zero_of_isVanishingOn_compl (by linarith [Real.two_le_pi]) ha hb
        ⟨hs.1.le, hs.2.le⟩ hs' hLU hθL (hγ s hs i).1
    have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 1 θ A
    rw [hθ, hA, h0, linearCombination_add_cochain, linearCombination_smul_cochain, hm,
      linearCombination_ratCochain, smul_eq_mul] at h1
    have h2 : (m : ℚ) = k * (Finsupp.linearCombination ℤ α A : ℤ) := by linarith
    rw [← hA, ← linearCombination_singularCoboundary_eq (R := ZMod 2), hη]
    have h3 : Finsupp.linearCombination ℤ
        (Int.castAddHom (ZMod 2) ∘ α : singularCochain V (ZMod 2) 2) A =
          ((Finsupp.linearCombination ℤ α A : ℤ) : ZMod 2) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, Function.comp_apply,
        Int.coe_castAddHom, zsmul_eq_mul, Int.cast_mul, Int.cast_id]
    rw [h3]
    rcases hk with rfl | rfl
    · rw [one_mul] at h2
      rw [Int.cast_injective (α := ℚ) h2]
    · have h4 : m = -Finsupp.linearCombination ℤ α A := by
        exact_mod_cast h2.trans (neg_one_mul _)
      rw [h4, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  refine ⟨K, hK, hKU, η, hη ▸ hαK, fun ν hνU hν x hx s hs => ?_, fun s hs i => ?_, fun s hs i => ?_⟩
  · rw [hη, linearCombination_cup_of_isDual hO rfl hU hK hKU hα hαK hνU hν hx]
    obtain ⟨w, hw, hwb⟩ := hcyl a b ha hb s hs c hcab j
    have h := linearCombination_singularCoboundary_eq (R := ZMod 2) 1 x w
    rw [hx.linearCombination_eq_zero hw, hwb, map_sub] at h
    exact sub_eq_zero.1 h.symm
  · obtain ⟨A, hA, h⟩ := hur s hs i
    exact hval s ⟨by linarith [hs.1], hs.2⟩ (fun h => by linarith [h.2, hs.1]) i _ A hA (h j)
  · obtain ⟨A, hA, h⟩ := hul s hs i
    exact hval s ⟨hs.1, by linarith [hs.2]⟩ (fun h => by linarith [h.1, hs.2]) i _ A hA (h j)

/-- Modulo two a reading does not depend on the orientation. -/
theorem IsReading.of_isOrientation [PreconnectedSpace V] {O' : singularChain V 3 → V → Prop}
    {S : Matrix (Fin r) (Fin r) (ZMod 2)} {a b : ℝ} {K : Set V} {β : singularCochain V (ZMod 2) 2}
    {y : Fin r → ZMod 2} (h : IsReading O p γ S a b K β y) (hO : IsOrientation O)
    (hO' : IsOrientation O') : IsReading O' p γ S a b K β y := by
  refine ⟨fun μ hμU hμ x hx s hs => ?_, h.2⟩
  rcases hO'.eq_or_eq_reverse three_ne_zero hO with e | e
  · exact h.1 μ hμU ⟨hμ.1, fun v hv => (e μ v).1 (hμ.2 v hv)⟩ x hx s hs
  · have h1 := h.1 (-μ) (Submodule.neg_mem _ hμU) ⟨by
      rw [map_neg]; exact Submodule.neg_mem _ hμ.1, fun v hv => (e μ v).1 (hμ.2 v hv)⟩ x hx s hs
    rwa [map_neg, ZMod.neg_eq_self_mod_two] at h1

/-- **Level systems from dual classes.**  Cycles of the levels with rational dual classes, up to a
sign, which detect the first cohomology modulo two of the bands are a level system, with the matrix
of the values of the classes modulo two. -/
theorem isLevelSystem_of_isLevelDual [PreconnectedSpace V] (hO : IsOrientation O)
    {S : Matrix (Fin r) (Fin r) ℤ} {k : ℚ} (hk : k = 1 ∨ k = -1)
    (hγ : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p 1 γ)
    (hband : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → ∀ s ∈ Ioo a b, ∀ x : singularCochain V (ZMod 2) 1,
      IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) (levelBand p a b) →
        (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) →
          ∃ χ, IsVanishingOn (x - singularCoboundary (ZMod 2) V (ZMod 2) 0 χ) (levelBand p a b))
    (hdual : End.IsLevelDual γ O p 1 (S.map (Int.castRingHom ℚ)) k) :
    IsLevelSystem p γ (S.map (Int.castRingHom (ZMod 2))) := by
  refine ⟨hγ, hcyl, fun O' hO' a b ha hab hb => ?_⟩
  set U := levelBand p a b
  have hU : IsOpen U := isOpen_levelBand p a b
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  choose K hK hKU η hηK hcup hright hleft using exists_dualCochain hO hk hγ hcyl hdual ha hab hb
  -- the combinations of the dual cochains
  have hK₀ : IsCompact (⋃ j, K j) := isCompact_iUnion hK
  have hK₀U : ⋃ j, K j ⊆ U := iUnion_subset hKU
  let H : (Fin r → ZMod 2) → singularCochain V (ZMod 2) 1 := fun y => ∑ j, y j • η j
  have hH : ∀ y, singularCoboundary (ZMod 2) V (ZMod 2) 1 (H y) =
      ∑ j, y j • singularCoboundary (ZMod 2) V (ZMod 2) 1 (η j) := fun y => by
    simp only [H, map_sum, map_smul]
  have hHK : ∀ y, IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 (H y)) (⋃ j, K j)ᶜ := by
    intro y σ hσ
    rw [hH, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Pi.smul_apply, hηK j σ fun t h => hσ t (mem_iUnion_of_mem j h), smul_zero]
  have hval : ∀ y (z : singularChain V 1), Finsupp.linearCombination ℤ (H y) z =
      ∑ j, y j * Finsupp.linearCombination ℤ (η j) z := fun y z => by
    change valueOn z (H y) = ∑ j, y j • valueOn z (η j)
    simp only [H, map_sum, map_smul]
  have hHcup : ∀ y, ∀ μ ∈ singularChainsIn V U 3, IsOrientedFundamentalChain O (⋃ j, K j) μ → ∀ x,
      IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) U → ∀ s ∈ Ioo a b,
        Finsupp.linearCombination ℤ
          (cochainCupAux m 1 2 3 x (singularCoboundary (ZMod 2) V (ZMod 2) 1 (H y))) μ =
            ∑ j, y j * Finsupp.linearCombination ℤ x (γ s j) := fun y μ hμU hμ x hx s hs => by
    change valueOn μ _ = _
    rw [hH, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    exact congrArg _ (hcup j μ hμU (hμ.mono (subset_iUnion K j)) x hx s hs)
  have hHr : ∀ y, ∀ s ∈ Ioo b 1, ∀ i, Finsupp.linearCombination ℤ (H y) (γ s i) =
      (S.map (Int.castRingHom (ZMod 2)) *ᵥ y) i := fun y s hs i => by
    rw [hval, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hright j s hs i, mul_comm]; rfl
  have hHl : ∀ y, ∀ s ∈ Ioo (-1) a, ∀ i, Finsupp.linearCombination ℤ (H y) (γ s i) =
      ((S.map (Int.castRingHom (ZMod 2)))ᵀ *ᵥ y) i := fun y s hs i => by
    rw [hval, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hleft j s hs i, mul_comm]; rfl
  refine ⟨fun K' hK' hK'U β hβ hβK' => ?_, fun y => ⟨_, hK₀, hK₀U, _,
    singularCoboundary_singularCoboundary 1 (H y), hHK y,
    IsReading.of_isOrientation ⟨hHcup y, H y, rfl, hHr y, hHl y⟩ hO hO'⟩⟩
  obtain ⟨μ, hμU, hμ⟩ := exists_isOrientedFundamentalChain_mem hO (hK'.union hK₀) hU
    (union_subset hK'U hK₀U)
  -- the products with the cocycle are a combination of the values on the cycles
  have hcab : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  let X : Submodule (ZMod 2) (singularCochain V (ZMod 2) 1) :=
    (relativeCochains (ZMod 2) V (ZMod 2) U 2).comap (singularCoboundary (ZMod 2) V (ZMod 2) 1)
  let v : X →ₗ[ZMod 2] Fin r → ZMod 2 :=
    LinearMap.pi fun j => valueOn (γ ((a + b) / 2) j) ∘ₗ X.subtype
  let l : X →ₗ[ZMod 2] ZMod 2 := valueOn μ ∘ₗ (cochainCupAux m 1 2 3).flip β ∘ₗ X.subtype
  have hX : ∀ x : X, IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) U := fun x =>
    mem_relativeCochains_iff_forall.1 x.2
  have hker : LinearMap.ker v ≤ LinearMap.ker l := fun x hx => by
    obtain ⟨χ, hχ⟩ := hband a b ha hb _ hcab x (hX x) fun i => congrFun (LinearMap.mem_ker.1 hx) i
    have h1 := (hχ.cochainCupAux_left m 2 3 β).linearCombination_eq_zero hμU
    have h2 := linearCombination_cochainCupAux_boundary m (show 2 + 1 = 0 + 2 + 1 from rfl) χ β μ
    rw [hβ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero,
      (hβK'.cochainCupAux_right m 0 2 χ).linearCombination_eq_zero (singularChainsIn_mono
        (compl_subset_compl.2 subset_union_left) 2 hμ.1)] at h2
    change valueOn μ _ = 0 at h1
    change 0 = valueOn μ _ at h2
    rw [map_sub, LinearMap.sub_apply, map_sub] at h1
    exact LinearMap.mem_ker.2 ((sub_eq_zero.1 h1).trans h2.symm)
  obtain ⟨g, hg⟩ : l ∈ LinearMap.range v.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).2 hker
  let y : Fin r → ZMod 2 := fun j => g fun i => if j = i then 1 else 0
  have hl : ∀ x, IsVanishingOn (singularCoboundary (ZMod 2) V (ZMod 2) 1 x) U → ∀ s ∈ Ioo a b,
      Finsupp.linearCombination ℤ (cochainCupAux m 1 2 3 x β) μ =
        ∑ j, y j * Finsupp.linearCombination ℤ x (γ s j) := fun x hx s hs => by
    rw [← hHcup y μ hμU (hμ.mono subset_union_right) x hx s hs,
      hHcup y μ hμU (hμ.mono subset_union_right) x hx _ hcab]
    have h := LinearMap.congr_fun hg (⟨x, mem_relativeCochains_iff_forall.2 hx⟩ : X)
    rw [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ g] at h
    exact h.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  -- the cocycle and the combination of the dual cochains differ by a small coboundary
  obtain ⟨L, hL, hLU, θ, hθL, hθ⟩ := exists_coboundary_of_forall_cup_eq_zero hO
    (show 1 + (1 + 1) = 3 from rfl) hU (hK'.union hK₀) (union_subset hK'U hK₀U)
    (φ := β - singularCoboundary (ZMod 2) V (ZMod 2) 1 (H y))
    (by rw [map_sub, hβ, zero_sub, neg_eq_zero]; exact singularCoboundary_singularCoboundary 1 _)
    ((hβK'.mono (compl_subset_compl.2 subset_union_left)).sub
      ((hHK y).mono (compl_subset_compl.2 subset_union_right))) hμU hμ fun x hx => by
        change valueOn μ (cochainCupAux m 1 2 3 x _) = 0
        rw [map_sub, map_sub]
        exact sub_eq_zero.2 ((hl x hx _ hcab).trans
          (hHcup y μ hμU (hμ.mono subset_union_right) x hx _ hcab).symm)
  have hθs : ∀ s ∈ Ioo (-1 : ℝ) 1, s ∉ Ioo a b → ∀ i,
      Finsupp.linearCombination ℤ (H y + θ) (γ s i) = Finsupp.linearCombination ℤ (H y) (γ s i) :=
    fun s hs hs' i => by
      rw [linearCombination_add_cochain, linearCombination_eq_zero_of_isVanishingOn_compl
        (by linarith [Real.two_le_pi]) ha hb ⟨hs.1.le, hs.2.le⟩ hs' hLU hθL (hγ s hs i).1, add_zero]
  refine ⟨y, IsReading.of_isOrientation ⟨fun ν hνU hν x hx s hs => ?_, H y + θ, ?_,
    fun s hs i => ?_, fun s hs i => ?_⟩ hO hO'⟩
  · rw [← hl x hx s hs]
    exact linearCombination_cup_eq_of_isOrientedFundamentalChain hO rfl hU hK' hK'U hx hβ hβK' hνU
      hν hμU (hμ.mono subset_union_left)
  · rw [map_add, hθ, add_sub_cancel]
  · rw [hθs s ⟨by linarith [hs.1], hs.2⟩ (fun h => by linarith [h.2, hs.1]), hHr y s hs]
  · rw [hθs s ⟨hs.1, by linarith [hs.2]⟩ (fun h => by linarith [h.1, hs.2]), hHl y s hs]

end Levels

end AlgebraicTopology.ModTwo
