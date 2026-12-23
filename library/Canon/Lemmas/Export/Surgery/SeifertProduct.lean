/-
The product structure of a Seifert fibration over a set of regular fibres with a section.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.FibreHomeomorph

/-!
# The product over a section

Let `P` be a family of charts of the space of fibres of a Seifert fibration of an oriented
3-manifold whose changes have local degree one, with small members around every point.  Over an
open set `R` of regular fibres with a section `s` the fibration is the product `R × S¹`, the unit
of the circle on the section and the circle oriented so that the product over each chart of `P` is
positive.

## Main results

* `Export.IsNormalDisc.apply_eq_of_change`: positive normal discs over two such charts agree.
* `Export.exists_positiveProduct`: the product.
-/

open Set Filter Topology Manifold3
open scoped Manifold

namespace Export

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {T : Set (ℂ × Circle → M)} {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}
  {ψ χ : ℂ × Circle → M} {i j : ℂ → Quotient S.fibres}

/-- Two positive normal discs whose bases differ by a map of local degree one agree on a common
fibre. -/
theorem IsNormalDisc.apply_eq_of_change (hψ : S.IsNormalDisc T R s ψ j)
    (hχ : S.IsNormalDisc T R s χ i)
    (hT : ∀ φ ∈ T, ∀ φ' ∈ T, ∀ a a', φ' a' = φ a →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, φ' (a'.1, a'.2 * u ^ ε) = φ (a.1, a.2 * u))
    (hψp : ∀ a, IsPositiveAt o ψ a) (hχp : ∀ a, IsPositiveAt o χ a)
    {U : Set ℂ} {G : ℂ → ℂ} {v : ℂ} (hU : IsOpen U) (hv : v ∈ U) (hGc : ContinuousOn G U)
    (hG : ∀ w ∈ U, i (G w) = j w) (hGo : IsOrientationPreservingAt G v) (u : Circle) :
    χ (G v, u) = ψ (v, u) := by
  obtain ⟨ε, hε, hu⟩ := hψ.exists_sign hχ hT (hG v hv).symm
  obtain rfl : ε = 1 := by
    have hGi : InjOn G U := fun a ha b hb hab =>
      hψ.isOpenEmbedding.injective (by rw [← hG a ha, ← hG b hb, hab])
    rcases hψ.isTube.sign_transition hχ.isTube (hψp (v, 1)) (hχp (G v, 1)) hU hv hGc
        (fun w hw => by rw [hχ.fibreMk_eq, hψ.fibreMk_eq, hG w hw])
        (g := ⟨fun u : Circle => u ^ ε, continuous_zpow ε⟩) (fun u => hu u) with ⟨h, -⟩ | ⟨-, h⟩
    · rwa [Circle.degree_zpow] at h
    · refine absurd h (LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hU hGc hGi hv
        Complex.conjCLE ?_ hGo)
      show LinearMap.det (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) < 0
      rw [Complex.det_conjAe]
      norm_num
  simpa using hu u

variable {P : Set (ℂ → Quotient S.fibres)}

/-- **The product over a section.** -/
theorem exists_positiveProduct (o : Manifold.Orientation (𝓡 3) M)
    (hP : ∀ c ∈ P, IsOpenEmbedding c)
    (hsmall : ∀ b, ∀ O ∈ 𝓝 b, ∃ c ∈ P, c 0 = b ∧ range c ⊆ O)
    (hchange : ∀ c ∈ P, ∀ d ∈ P, ∀ v, c v ∈ range d → ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧
      v ∈ U ∧ ContinuousOn G U ∧ (∀ w ∈ U, d (G w) = c w) ∧ IsOrientationPreservingAt G v)
    (hR : IsOpen R) (hRreg : R ⊆ S.regularPart) (hs : ContinuousOn s R)
    (hsmk : ∀ b ∈ R, S.fibreMk (s b) = b) :
    ∃ F : Quotient S.fibres × Circle → M, ContinuousOn F (R ×ˢ univ) ∧ InjOn F (R ×ˢ univ) ∧
      (∀ b ∈ R, ∀ u, S.fibreMk (F (b, u)) = b) ∧ (∀ b ∈ R, F (b, 1) = s b) ∧
      (∀ x, S.fibreMk x ∈ R → ∃ u, F (S.fibreMk x, u) = x) ∧
      ∀ c ∈ P, ∀ a : ℂ × Circle, c a.1 ∈ R → IsPositiveAt o (fun a => F (c a.1, a.2)) a := by
  classical
  obtain ⟨T, hTtube, hTcov, hT⟩ := S.exists_round_tubes
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have hdisc : ∀ b ∈ R, ∀ O ∈ 𝓝 b, ∃ c ∈ P, c 0 = b ∧ range c ⊆ O ∧
      ∃ ψ, S.IsNormalDisc T R s ψ c ∧ ∀ a, IsPositiveAt o ψ a := fun b hb O hO => by
    obtain ⟨φ, hφT, hφb⟩ := hTcov (s b) (by rw [hsmk b hb]; exact hRreg hb)
    have hφo := S.isOpenMap_fibreMk _ (hTtube φ hφT).isOpenEmbedding.isOpen_range
    obtain ⟨c, hc, hc0, hcO⟩ := hsmall b (O ∩ R ∩ S.fibreMk '' range φ) (inter_mem
      (inter_mem hO (hR.mem_nhds hb)) (hφo.mem_nhds ⟨_, hφb, hsmk b hb⟩))
    obtain ⟨ψ, hψ⟩ := S.exists_isNormalDisc hφT (hTtube φ hφT) hs hsmk (hP c hc)
      (fun x hx => (hcO hx).1.2) fun x hx => (hcO hx).2
    refine ⟨c, hc, hc0, fun x hx => (hcO hx).1.1, ?_⟩
    rcases forall_isPositiveAt_or_invTorus o hψ.isTube.isOpenEmbedding with h | h
    · exact ⟨ψ, hψ, h⟩
    · exact ⟨_, hψ.flip, h⟩
  choose c hcP hc0 _ ψ hψ hψp using fun b (hb : b ∈ R) => hdisc b hb univ univ_mem
  let F : Quotient S.fibres × Circle → M := fun x =>
    if hb : x.1 ∈ R then ψ x.1 hb (0, x.2) else s x.1
  have hFdef : ∀ b (hb : b ∈ R) u, F (b, u) = ψ b hb (0, u) := fun b hb u => dif_pos hb
  have key : ∀ d ∈ P, ∀ χ, S.IsNormalDisc T R s χ d → (∀ a, IsPositiveAt o χ a) →
      ∀ v u, F (d v, u) = χ (v, u) := fun d hd χ hχ hχp v u => by
    have hb : d v ∈ R := hχ.subset (mem_range_self v)
    obtain ⟨U, G, hU, hv, hGc, hG, hGo⟩ :=
      hchange d hd (c _ hb) (hcP _ hb) v ⟨0, hc0 _ hb⟩
    rw [hFdef _ hb, show (0 : ℂ) = G v from
      (hP _ (hcP _ hb)).injective ((hc0 _ hb).trans (hG v hv).symm)]
    exact IsNormalDisc.apply_eq_of_change hχ (hψ _ hb) hT hχp (hψp _ hb) hU hv hGc hG hGo u
  have hmk : ∀ b ∈ R, ∀ u, S.fibreMk (F (b, u)) = b := fun b hb u => by
    rw [hFdef b hb, (hψ b hb).fibreMk_eq, hc0]
  refine ⟨F, ?_, ?_, hmk, fun b hb => ?_, fun x hx => ?_, fun d hd a ha => ?_⟩
  · rintro ⟨b, u⟩ ⟨hb, -⟩
    have he : IsOpenEmbedding (Prod.map (c b hb) (id : Circle → Circle)) :=
      (hP _ (hcP _ hb)).prodMap IsOpenEmbedding.id
    refine ContinuousAt.continuousWithinAt ?_
    rw [show (b, u) = Prod.map (c b hb) id ((0 : ℂ), u) from Prod.ext (hc0 b hb).symm rfl,
      ← he.continuousAt_iff,
      show F ∘ Prod.map (c b hb) id = ψ b hb from
        funext fun a => key _ (hcP _ hb) _ (hψ _ hb) (hψp _ hb) a.1 a.2]
    exact (hψ b hb).isTube.isOpenEmbedding.continuous.continuousAt
  · rintro ⟨b, u⟩ ⟨hb, -⟩ ⟨b', u'⟩ ⟨hb', -⟩ h
    obtain rfl : b = b' := by rw [← hmk b hb u, h, hmk b' hb' u']
    rw [hFdef b hb, hFdef b hb] at h
    exact Prod.ext rfl (congrArg Prod.snd ((hψ b hb).isTube.isOpenEmbedding.injective h) :)
  · rw [hFdef b hb, (hψ b hb).apply_one, hc0]
  · obtain ⟨u, hu⟩ := ((hψ _ hx).isTube.rel_iff_exists_eq (0, 1) x).1 (S.fibreMk_eq_iff.1
      (by rw [(hψ _ hx).fibreMk_eq, hc0]))
    exact ⟨u, by rw [hFdef _ hx]; exact hu.symm⟩
  · obtain ⟨e, heP, he0, he, χ, hχ, hχp⟩ := hdisc (d a.1) ha (range d)
      ((hP d hd).isOpen_range.mem_nhds (mem_range_self _))
    obtain ⟨U, G, hU, hv, hGc, hG, hGo⟩ := hchange d hd e heP a.1 ⟨0, he0⟩
    have hnear : (fun b : ℂ × Circle => F (d b.1, b.2)) =ᶠ[𝓝 a]
        χ ∘ fun b => (G b.1, b.2) := by
      filter_upwards [(hU.preimage continuous_fst).mem_nhds hv] with b hb
      rw [Function.comp_apply, ← key e heP χ hχ hχp, hG _ hb]
    refine (IsPositiveAt.comp_cover (Z := fun b : ℂ × Circle => (G b.1, b.2))
      (f := Prod.map (fun z => G (a.1 + z) - G a.1) id) (hχp _) (Prod.ext (by simp) rfl) ?_ ?_).congr hnear.symm
    · exact Eventually.of_forall fun v => by simp [coverMap]
    · exact IsOrientationPreservingAt.prodMap (isOrientationPreservingAt_iff_zero.1 hGo)
        (isOrientationPreservingAt_id (0 : ℝ))

end Export
