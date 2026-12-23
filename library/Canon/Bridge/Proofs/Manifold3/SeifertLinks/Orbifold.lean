import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.OrbifoldHom
import Canon.Lemmas.FundamentalGroup.TwicePuncturedCocycle
import Canon.Lemmas.GroupTheory.TriangleTriple
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# At most two exceptional fibres over a sphere

A Seifert fibration of a simply connected 3-manifold over the sphere has at most two exceptional
fibres. Were there three, of orders `a, b, c`, elements `g, h` of some group with `g ≠ 1` and
`g ^ a = h ^ b = (h * g) ^ c = 1` would give a homomorphism of the group of the manifold without
the three fibres which kills their small loops, so extends to the manifold and is trivial; but it
is not trivial on a parallel of the first fibre.

* `Manifold3.SeifertFibration.encard_compl_regularPart_le_two`.
* `Manifold3.SeifertFibration.encard_compl_regularPart_le_two_of_univ`: the case of the
  three-sphere.
-/

open Set Topology unitInterval VanKampen
open scoped Real OnePoint

namespace Manifold3

/-- A homeomorphism of the Riemann sphere carries any three points to `0`, `1` and `∞`. -/
theorem exists_homeomorph_onePoint_three {a b c : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, ψ a = (0 : ℂ) ∧ ψ b = (1 : ℂ) ∧ ψ c = ∞ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, ψ c = ∞ := by
    induction c using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z =>
      exact ⟨(Homeomorph.addRight (-z)).onePointCongr.trans
        Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph,
        by simp [Canon.Models.RiemannSphereOnePoint.sphereInvHomeomorph]⟩
  have hne : ∀ x, x ≠ c → ∃ z : ℂ, ψ x = z := fun x hx => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hx (ψ.injective (e.trans hψ.symm))
    exact ⟨z, hz.symm⟩
  obtain ⟨za, hza⟩ := hne a hac
  obtain ⟨zb, hzb⟩ := hne b hbc
  have hz : zb - za ≠ 0 := sub_ne_zero.2 fun e => hab (ψ.injective (by rw [hza, hzb, e]))
  refine ⟨ψ.trans ((Homeomorph.addRight (-za)).trans
    (Homeomorph.mulRight₀ (zb - za)⁻¹ (inv_ne_zero hz))).onePointCongr, ?_, ?_, ?_⟩
  · simp [hza]
  · simp [hzb, ← sub_eq_add_neg, mul_inv_cancel₀ hz]
  · simp [hψ]

variable {M : Type*} [TopologicalSpace M]

/-- A Seifert fibration of a simply connected manifold without boundary over the sphere has at
most two exceptional fibres. -/
theorem SeifertFibration.encard_compl_regularPart_le_two (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (ψ₀ : Quotient S.fibres ≃ₜ OnePoint ℂ) : S.regularPartᶜ.encard ≤ 2 := by
  by_contra hlt
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq
    (show (3 : ℕ∞) ≤ S.regularPartᶜ.encard from Order.add_one_le_of_lt (not_le.1 hlt))
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.1 hcard
  have ha : a ∈ S.regularPartᶜ := ht (by simp)
  have hb : b ∈ S.regularPartᶜ := ht (by simp)
  have hc : c ∈ S.regularPartᶜ := ht (by simp)
  obtain ⟨ψ₁, hψa, hψb, hψc⟩ := exists_homeomorph_onePoint_three (ψ₀.injective.ne hab)
    (ψ₀.injective.ne hac) (ψ₀.injective.ne hbc)
  set s : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ with hs
  have := S.t2Space_fibreSpace
  have hso : IsOpen s := (((finite_singleton _).insert _).insert _).isClosed.isOpen_compl
  let P : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]
  have hP : ∀ i, P i ∉ s := fun i => by fin_cases i <;> simp [P, hs]
  have hPs : ∀ y, y ∉ s → ∃ i, y = P i := by
    intro y hy
    simp only [hs, mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  let pr : C(M, OnePoint ℂ) :=
    ⟨fun x => ψ₁ (ψ₀ (S.fibreMk x)),
      ψ₁.continuous.comp (ψ₀.continuous.comp S.continuous_fibreMk)⟩
  -- the tubes of the three fibres
  have tube : ∀ i, ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (c' : ℂ → OnePoint ℂ),
      S.IsTube p q φ ∧ IsOpenEmbedding c' ∧ (∀ a, pr (φ a) = c' (tubeProj p q a)) ∧
        c' 0 = P i ∧ (∀ z, z ≠ 0 → c' z ∈ s) ∧ 2 ≤ q := by
    intro i
    obtain ⟨x, hx, hxi⟩ : ∃ x, x ∉ S.regularPart ∧ ψ₁ (ψ₀ x) = P i := by
      fin_cases i
      exacts [⟨a, ha, hψa⟩, ⟨b, hb, hψb⟩, ⟨c, hc, hψc⟩]
    have hfin : (sᶜ \ {P i}).Finite := by
      rw [hs, compl_compl]
      exact (((finite_singleton _).insert _).insert _).sdiff
    have hnh : s ∪ {P i} ∈ 𝓝 (P i) := by
      refine Filter.mem_of_superset (hfin.isClosed.isOpen_compl.mem_nhds (by simp)) fun y hy => ?_
      by_cases h : y ∈ s
      · exact Or.inl h
      · exact Or.inr (not_not.1 fun e => hy ⟨h, e⟩)
    rw [← hxi] at hnh ⊢
    exact S.exists_tube_irregular hM (ψ₁.isOpenEmbedding.comp ψ₀.isOpenEmbedding) hnh hx
  choose p q φ C hφ hC hprφ hC0 hCs hq using tube
  -- the representation
  obtain ⟨G, _, g, h, hg, hh, hgh, hg1, -⟩ := exists_triangle_triple (hq 0) (hq 1) (hq 2)
  obtain ⟨Φ, d, hd, e, hΦ, hd0, hds, hval⟩ := exists_isCocycleOn_thricePunctured g h
  let F : Fin 3 → G := fun i =>
    Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map (chartExp (hC i).continuous).continuous)
  have hFq : ∀ i, F i ^ q i = 1 := by
    intro i
    obtain ⟨u, n, hu⟩ := hΦ.exists_turn_eq_conj (hC i) (hd i) ((hC0 i).trans (hd0 i).symm) (hCs i)
      (hds i) 0 (e i)
    have hd' : (![g, h, (h * g)⁻¹] i) ^ q i = 1 := by
      fin_cases i
      exacts [hg, hh, (inv_pow (h * g) (q 2)).trans (by rw [hgh, inv_one])]
    simp only [F]
    rw [hu, hval, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hd',
      one_zpow, mul_one, mul_inv_cancel]
  have hF0 : F 0 ≠ 1 := fun h1 => by
    obtain ⟨u, n, hu⟩ := hΦ.exists_turn_eq_conj (hd 0) (hC 0) ((hd0 0).trans (hC0 0).symm) (hds 0)
      (hCs 0) (e 0) 0
    rw [hval, show Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map
      (chartExp (hC 0).continuous).continuous) = 1 from h1] at hu
    simp at hu
    exact hg1 hu
  -- a parallel of the first fibre is not killed
  have hoff : ∀ i a, pr (φ i a) ∈ s ↔ a.1 ≠ 0 := fun i a => by
    rw [hprφ, ne_eq, ← tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero]
    exact ⟨fun h e => hP i (by rwa [e, hC0] at h), hCs i _⟩
  have hsc : IsPreconnected (s ∩ range (ψ₁ ∘ ψ₀)) := by
    have h1 : IsPathConnected ({0, 1}ᶜ : Set ℂ) := by
      refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (Set.toFinite _).countable
      rw [Complex.rank_real_complex]
      exact Nat.one_lt_ofNat
    have h2 : s = ((↑) : ℂ → OnePoint ℂ) '' ({0, 1}ᶜ : Set ℂ) := by
      ext y
      induction y using OnePoint.rec with
      | infty => simp [hs]
      | coe z => simp [hs, OnePoint.coe_injective.mem_set_image]
    rw [(ψ₁.surjective.comp ψ₀.surjective).range_eq, inter_univ, h2]
    exact h1.isConnected.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨Ψ, hΨ⟩ := S.exists_perm_hom_of_cocycle hM pr
    (ψ₁.isOpenEmbedding.comp ψ₀.isOpenEmbedding) (fun _ => rfl) hso hsc hΦ hφ hC hprφ
    (fun i => hC0 i ▸ hP i) hCs (fun x hx => by
      obtain ⟨i, hi⟩ := hPs _ hx
      exact ⟨i, hi.trans (hC0 i).symm⟩) hFq (φ 0 (1, 1)) ((hoff 0 _).2 one_ne_zero)
  let w : I → Circle := fun t => Circle.exp (2 * π * t)
  let l₀ : Path (φ 0 (1, 1)) (φ 0 (1, 1)) :=
    { toFun := fun t => φ 0 (1, w t)
      continuous_toFun := (hφ 0).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk (Circle.exp.continuous.comp (by fun_prop)))
      source' := congrArg (φ 0) (Prod.ext rfl (by simp [w]))
      target' := congrArg (φ 0) (Prod.ext rfl (by simp [w])) }
  have h1 := hΨ l₀ fun t => (hoff 0 _).2 one_ne_zero
  rw [Subsingleton.elim (FundamentalGroup.fromPath _) (1 : FundamentalGroup M (φ 0 (1, 1))),
    map_one] at h1
  have h2 : Φ _ _ (l₀.map pr.continuous) = 1 := by
    simpa using (congrArg (fun e : Equiv.Perm G => e 1) h1).symm
  rw [congr_of_forall_eq Φ _
      ((Path.segment 0 (0 + ((-(p 0)) : ℤ) * (2 * π * Complex.I))).map
        (chartExp (hC 0).continuous).continuous) fun t => ?_,
      hΦ.segment_int_period (fun z => hCs 0 _ (Complex.exp_ne_zero _)) (fun z => by
        simp [Complex.exp_add, Complex.exp_two_pi_mul_I]) 0 0 (-(p 0))] at h2
  · simp only [conj_eq_one_iff, zpow_neg, inv_eq_one] at h2
    exact hF0 (eq_one_of_zpow_eq_one (hφ 0).isCoprime h2 (by rw [zpow_natCast]; exact hFq 0))
  · change pr (φ 0 (1, w t)) = C 0 (Complex.exp _)
    rw [hprφ]
    congr 1
    simp only [tubeProj, w, one_pow, one_mul, ← Circle.exp_zsmul, Circle.coe_exp,
      Path.segment_apply, AffineMap.lineMap_apply_module]
    congr 1
    simp
    ring

/-- A Seifert fibration of the three-sphere over the sphere has at most two exceptional
fibres. -/
theorem SeifertFibration.encard_compl_regularPart_le_two_of_univ {U : Set Canon.SphereThree}
    (hU : U = univ) (S : SeifertFibration ↥U) (ψ : Quotient S.fibres ≃ₜ OnePoint ℂ) :
    S.regularPartᶜ.encard ≤ 2 := by
  subst hU
  have : LocallyPathConnectedSpace Canon.SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Canon.SphereThree
  have : SimplyConnectedSpace Canon.SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (univ : Set Canon.SphereThree) :=
    isOpen_univ.locallyPathConnectedSpace
  have : SimplyConnectedSpace (univ : Set Canon.SphereThree) :=
    (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  exact S.encard_compl_regularPart_le_two (boundary_eq_empty_of_isOpen_sphere isOpen_univ) ψ

end Manifold3
