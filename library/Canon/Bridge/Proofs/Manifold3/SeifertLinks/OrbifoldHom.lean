import Canon.Bridge.Proofs.Manifold3.SeifertLinks.BaseLift
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FundamentalGroup.TwicePuncturedCocycle
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom

/-!
# Representations of the group of a Seifert fibred space from its base

A cocycle off some points of the base whose value on a turn about each of them is killed by the
multiplicity of a tube over it gives a representation of the fundamental group of the fibred
space: it is read on the part over the other points and kills small loops.

* `Manifold3.SeifertFibration.exists_tube_irregular`: a tube at an irregular point of the base.
* `Manifold3.SeifertFibration.exists_perm_hom_of_cocycle`: the representation.
-/

open Set Topology unitInterval VanKampen
open scoped Real

namespace Manifold3

/-- The homomorphism of a fundamental group given by a cocycle on a subset pulled back by a map
into the subset. -/
theorem exists_hom_of_isCocycleOn {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [Group G] {s : Set X} {Φ : ∀ a b : X, Path a b → G} (hΦ : IsCocycleOn s Φ) (f : C(Y, X))
    (hf : ∀ y, f y ∈ s) (y₀ : Y) :
    ∃ χ : FundamentalGroup Y y₀ →* G, ∀ l : Path y₀ y₀,
      χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        (Φ _ _ (l.map f.continuous))⁻¹ := by
  let v : Path y₀ y₀ → G := fun l => (Φ _ _ (l.map f.continuous))⁻¹
  have hv : ∀ l l' : Path y₀ y₀, l.Homotopic l' → v l = v l' := fun l l' h => by
    refine congrArg (·⁻¹) (hΦ.2 _ _ (fun t => hf _) (fun t => hf _) ?_)
    let g : C(Y, s) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
    exact Path.Homotopic.of_forall_eq (p' := l.map g.continuous) (q' := l'.map g.continuous)
      (fun t => rfl) (fun t => rfl) (h.map g)
  refine ⟨MonoidHom.mk' (fun g => Quotient.lift v hv (FundamentalGroup.toPath g)) ?_, fun l => rfl⟩
  intro g g'
  induction g using Path.Homotopic.Quotient.ind with
  | mk l =>
    induction g' using Path.Homotopic.Quotient.ind with
    | mk l' =>
      change v (l'.trans l) = v l * v l'
      simp only [v, Path.map_trans]
      rw [hΦ.1 _ _ (fun t => hf _) (fun t => hf _), mul_inv_rev]

variable {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X]

/-- About an irregular point of the base there is a tube of multiplicity at least two with its
disc in a given neighbourhood, read through an embedding of the base. -/
theorem SeifertFibration.exists_tube_irregular (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) {ψ : Quotient S.fibres → X} (hψ : IsOpenEmbedding ψ)
    {s : Set X} {b : Quotient S.fibres} (hs : s ∪ {ψ b} ∈ 𝓝 (ψ b)) (hb : b ∉ S.regularPart) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (C : ℂ → X), S.IsTube p q φ ∧ IsOpenEmbedding C ∧
      (∀ a, ψ (S.fibreMk (φ a)) = C (tubeProj p q a)) ∧ C 0 = ψ b ∧
        (∀ z, z ≠ 0 → C z ∈ s) ∧ 2 ≤ q := by
  obtain ⟨p, q, φ, c, hφ, hc, hcφ, -, hcU, hc0⟩ :=
    S.exists_tube_chart hM b (hψ.continuous.continuousAt.preimage_mem_nhds hs)
  refine ⟨p, q, φ, ψ ∘ c, hφ, hψ.comp hc, fun a => congrArg ψ (hcφ a).symm, congrArg ψ hc0,
    fun z hz => (hcU (mem_range_self z)).resolve_right fun e => hz (hc.injective ?_), ?_⟩
  · exact (hψ.injective e).trans hc0.symm
  · by_contra hq
    obtain rfl : q = 1 := by have := hφ.ne_zero; omega
    refine hb ?_
    have h := hφ.mem_regularPart ((0, 1) : ℂ × Circle)
    rwa [← hcφ, (tubeProj_eq_zero_iff (p := p) one_ne_zero).2 rfl, hc0] at h

/-- The part of the fibred space over an open connected set of the base is path-connected. -/
theorem SeifertFibration.isPathConnected_preimage (S : SeifertFibration M)
    [LocallyPathConnectedSpace M] (pr : C(M, X)) {ψ : Quotient S.fibres → X}
    (hψ : IsOpenEmbedding ψ) (hpr : ∀ x, pr x = ψ (S.fibreMk x)) {s : Set X} (hso : IsOpen s)
    (hsc : IsPreconnected (s ∩ range ψ)) {x₀ : M} (hx₀ : pr x₀ ∈ s) :
    IsPathConnected (pr ⁻¹' s) := by
  refine (hso.preimage pr.continuous).isConnected_iff_isPathConnected.1 ⟨⟨x₀, hx₀⟩, ?_⟩
  intro u v hu hv huv ⟨x, hxU, hxu⟩ ⟨y, hyU, hyv⟩
  have hop : IsOpenMap pr := by
    rw [show ⇑pr = ψ ∘ S.fibreMk from funext hpr]
    exact hψ.isOpenMap.comp S.isOpenMap_fibreMk
  obtain ⟨_, ⟨hzs, ⟨z, hzu, rfl⟩, w, hwv, hwz⟩⟩ := hsc _ _ (hop u hu) (hop v hv)
    (fun t ht => by
      obtain ⟨b, rfl⟩ := ht.2
      obtain ⟨z, rfl⟩ := S.fibreMk_surjective b
      rw [← hpr]
      exact (huv (show pr z ∈ s by rw [hpr]; exact ht.1)).imp
        (fun h => ⟨z, h, rfl⟩) fun h => ⟨z, h, rfl⟩)
    ⟨pr x, ⟨hxU, S.fibreMk x, (hpr x).symm⟩, x, hxu, rfl⟩
    ⟨pr y, ⟨hyU, S.fibreMk y, (hpr y).symm⟩, y, hyv, rfl⟩
  have hfib : {t | S.fibres.r t z} ⊆ pr ⁻¹' s := fun t ht => by
    rw [mem_preimage, show pr t = pr z by rw [hpr, hpr, S.fibreMk_eq_iff.2 ht]]
    exact hzs.1
  obtain ⟨t, ht, htuv⟩ := (S.isConnected_fibre z).isPreconnected u v hu hv (hfib.trans huv)
    ⟨z, S.fibres.refl z, hzu⟩
    ⟨w, S.fibreMk_eq_iff.1 (hψ.injective (by rw [← hpr, ← hpr, hwz])), hwv⟩
  exact ⟨t, hfib ht, htuv⟩

/-- **A representation from the base.**  A cocycle off points of the base whose turns about them
are killed by the multiplicities there gives a representation of the fundamental group of the
fibred space. -/
theorem SeifertFibration.exists_perm_hom_of_cocycle (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) [LocallyPathConnectedSpace M] {ι G : Type*} [Group G]
    (pr : C(M, X)) {ψ : Quotient S.fibres → X} (hψ : IsOpenEmbedding ψ)
    (hpr : ∀ x, pr x = ψ (S.fibreMk x)) {s : Set X} (hso : IsOpen s)
    (hsc : IsPreconnected (s ∩ range ψ)) {Φ : ∀ a b : X, Path a b → G} (hΦ : IsCocycleOn s Φ)
    {p : ι → ℤ} {q : ι → ℕ} {φ : ι → ℂ × Circle → M} {C : ι → ℂ → X}
    (hφ : ∀ i, S.IsTube (p i) (q i) (φ i)) (hC : ∀ i, IsOpenEmbedding (C i))
    (hprφ : ∀ i a, pr (φ i a) = C i (tubeProj (p i) (q i) a)) (hP : ∀ i, C i 0 ∉ s)
    (hCs : ∀ i z, z ≠ 0 → C i z ∈ s) (hPs : ∀ x, pr x ∉ s → ∃ i, pr x = C i 0)
    (hFq : ∀ i, Φ _ _ ((Path.segment 0 (0 + 2 * π * Complex.I)).map
      (chartExp (hC i).continuous).continuous) ^ q i = 1)
    (x₀ : M) (hx₀ : pr x₀ ∈ s) :
    ∃ Ψ : FundamentalGroup M x₀ →* Equiv.Perm G, ∀ l : Path x₀ x₀, (∀ t, pr (l t) ∈ s) →
      Ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        Equiv.mulRight (Φ _ _ (l.map pr.continuous)) := by
  -- the open set off the cores
  set U : Set M := pr ⁻¹' s with hU
  have hUo : IsOpen U := hso.preimage pr.continuous
  have hoff : ∀ i a, φ i a ∈ U ↔ a.1 ≠ 0 := fun i a => by
    rw [hU, mem_preimage, hprφ, ne_eq, ← tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero]
    exact ⟨fun h e => hP i (by rwa [e] at h), hCs i _⟩
  have hout : ∀ x, x ∉ U → ∃ i a, φ i a = x ∧ a.1 = 0 := fun x hx => by
    obtain ⟨i, hi⟩ := hPs _ hx
    have hrel : S.fibres.r (φ i (0, 1)) x := S.fibreMk_eq_iff.1 (hψ.injective (by
      rw [← hpr, ← hpr, hi, hprφ, (tubeProj_eq_zero_iff (p := p i) (hφ i).ne_zero).2 rfl]))
    obtain ⟨θ, rfl⟩ := ((hφ i).rel_iff _ _).1 hrel
    exact ⟨i, _, rfl, mul_zero _⟩
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    (S.isPathConnected_preimage pr hψ hpr hso hsc hx₀)
  let f : C(U, X) := pr.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hfs : ∀ y, f y ∈ s := fun y => y.2
  obtain ⟨χ, hχ⟩ := exists_hom_of_isCocycleOn hΦ f hfs ⟨x₀, hx₀⟩
  -- small loops are killed
  rsuffices ⟨Ψ, hΨ⟩ : ∃ Ψ : FundamentalGroup M x₀ →* Equiv.Perm G, ∀ γ,
      Ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx₀⟩ : U) γ) =
        Equiv.mulRight (χ γ)⁻¹
  · refine ⟨Ψ, fun l hl => ?_⟩
    let l' : Path (⟨x₀, hx₀⟩ : U) ⟨x₀, hx₀⟩ := l.subtypeMk hl
    have h := hΨ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l'))
    rw [hχ, inv_inv, congr_of_forall_eq Φ (l'.map f.continuous) (l.map pr.continuous)
      fun t => rfl] at h
    exact h
  refine Canon.exists_perm_extending χ hUo (fun x hx V hV => ?_) fun x => ?_
  · obtain ⟨i, ⟨z, w₀⟩, rfl, hz⟩ := hout x hx
    obtain rfl : z = 0 := hz
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective w₀
    have hV' : φ i ⁻¹' V ∈ 𝓝 ((0 : ℂ), Circle.exp θ₀) :=
      (hφ i).isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hV
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV'
    obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
    obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.1
      (Circle.exp.continuous.continuousAt.preimage_mem_nhds hB)
    refine ⟨φ i '' (range (discMap 0 δ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)),
      (hφ i).isOpenEmbedding.isOpenMap _ ((isOpenEmbedding_discMap _ hδ).isOpen_range.prod
        (isLocalHomeomorph_circleExp.isOpenMap _ Metric.isOpen_ball)),
      ⟨_, ⟨⟨0, discMap_zero 0 δ⟩, θ₀, Metric.mem_ball_self hη, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨⟨_, _⟩, ⟨⟨z, rfl⟩, θ, hθ, rfl⟩, rfl⟩
      exact hAB ⟨hδA (discMap_mem_ball 0 hδ z), hηB hθ⟩
    · rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff, Subtype.image_preimage_coe]
      have heq : U ∩ φ i '' (range (discMap 0 δ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)) =
          φ i '' ((discMap 0 δ '' {0}ᶜ) ×ˢ (Circle.exp '' Metric.ball θ₀ η)) := by
        ext y
        constructor
        · rintro ⟨hy, ⟨_, θ⟩, ⟨⟨z, rfl⟩, hθ⟩, rfl⟩
          exact ⟨_, ⟨⟨z, fun h0 => (hoff i _).1 hy (by simp [show z = 0 from h0, discMap_zero]),
            rfl⟩, hθ⟩, rfl⟩
        · rintro ⟨⟨_, θ⟩, ⟨⟨z, hz, rfl⟩, hθ⟩, rfl⟩
          exact ⟨(hoff i _).2 fun h0 => hz ((isOpenEmbedding_discMap _ hδ).injective
            (h0.trans (discMap_zero 0 δ).symm)), _, ⟨mem_range_self z, hθ⟩, rfl⟩
      rw [heq]
      exact ((Complex.isPathConnected_compl_zero.image
        (isOpenEmbedding_discMap _ hδ).continuous).prod (((convex_ball θ₀ η).isPathConnected
          ⟨θ₀, Metric.mem_ball_self hη⟩).image Circle.exp.continuous)).image
        (hφ i).isOpenEmbedding.continuous
  · -- conjugates of trivial values are trivial
    suffices H : ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a), (∀ t, (l t : M) ∈ V) →
        Φ _ _ (l.map f.continuous) = 1 by
      obtain ⟨V, hV, hH⟩ := H
      refine ⟨V, hV, fun a c l hl => ?_⟩
      rw [hχ, inv_eq_one, Path.map_trans, Path.map_trans,
        hΦ.1 _ _ (Path.trans_mem (fun t => hfs _) fun t => hfs _) (fun t => hfs _),
        hΦ.1 _ _ (fun t => hfs _) (fun t => hfs _), hH a l hl, mul_one,
        ← hΦ.1 _ _ (fun t => hfs _) (fun t => hfs _)]
      refine (hΦ.2 _ (Path.refl _) (Path.trans_mem (fun t => hfs _) fun t => hfs _)
        (fun t => hfs _) ?_).trans (hΦ.refl (hfs _))
      let g : C(U, s) := ⟨fun y => ⟨f y, hfs y⟩, f.continuous.subtype_mk _⟩
      exact Path.Homotopic.of_forall_eq (p' := (c.trans c.symm).map g.continuous)
        (q' := (Path.refl _).map g.continuous)
        (fun t => Subtype.ext
          (DFunLike.congr_fun (Path.map_trans c c.symm f.continuous) t).symm)
        (fun t => rfl) ((Path.Homotopic.trans_symm c).map g)
    by_cases hx : x ∈ U
    · -- off the cores
      have hn : ψ ⁻¹' s ∈ 𝓝 (S.fibreMk x) :=
        (hso.preimage hψ.continuous).mem_nhds (show ψ (S.fibreMk x) ∈ s from hpr x ▸ hx)
      obtain ⟨_, _, _, c, -, hc, -, -, hcU, hc0⟩ := S.exists_tube_chart hM _ hn
      refine ⟨S.fibreMk ⁻¹' range c, S.continuous_fibreMk.continuousAt.preimage_mem_nhds
        (hc.isOpen_range.mem_nhds ⟨0, hc0⟩), fun a l hl => ?_⟩
      choose v hv using hl
      have hvc : Continuous v := hc.isEmbedding.continuous_iff.2 (by
        rw [show c ∘ v = fun t => S.fibreMk (l t) from funext hv]
        exact S.continuous_fibreMk.comp (continuous_subtype_val.comp l.continuous))
      let e : C(ℂ, X) := ⟨fun z => ψ (c z), hψ.continuous.comp hc.continuous⟩
      have he : ∀ z, e z ∈ s := fun z => hcU (mem_range_self z)
      let P : Path (v 0) (v 0) := ⟨⟨v, hvc⟩, rfl, hc.injective (by rw [hv, hv, l.target, l.source])⟩
      rw [congr_of_forall_eq Φ _ (P.map e.continuous) fun t => (hpr _).trans
        (congrArg ψ (hv t)).symm, hΦ.map_eq e he P (Path.refl _)]
      exact hΦ.of_forall_eq_const (he (v 0)) _ fun t => rfl
    · -- near a core
      obtain ⟨i, ⟨z₀, w₀⟩, rfl, -⟩ := hout x hx
      let B : Set Circle := {w | 0 < ((w / w₀ : Circle) : ℂ).re}
      have hB : IsOpen B := isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_circleCoe.comp
          (continuous_id.div' continuous_const)))
      refine ⟨φ i '' (univ ×ˢ B), ((hφ i).isOpenEmbedding.isOpenMap _
        (isOpen_univ.prod hB)).mem_nhds ⟨(z₀, w₀), ⟨trivial, by simp [B]⟩, rfl⟩,
        fun a l hl => ?_⟩
      choose v hv hvl using hl
      have hvc : Continuous v := (hφ i).isOpenEmbedding.isEmbedding.continuous_iff.2 (by
        rw [show φ i ∘ v = fun t => (l t : M) from funext hvl]
        exact continuous_subtype_val.comp l.continuous)
      have hv0 : ∀ t, (v t).1 ≠ 0 := fun t => (hoff i _).1 (by rw [hvl]; exact (l t).2)
      have hvloop : v 0 = v 1 :=
        (hφ i).isOpenEmbedding.injective (by rw [hvl, hvl, l.source, l.target])
      -- a root of the coordinate of the base
      obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (((w₀ ^ (-(p i)) : Circle)) : ℂ)
        (Nat.pos_of_ne_zero (hφ i).ne_zero)
      have hκ0 : κ ≠ 0 := fun e =>
        Circle.coe_ne_zero _ (by rw [← hκ, e, zero_pow (hφ i).ne_zero])
      let r : I → ℂ := fun t => (v t).1 * κ *
        Complex.exp (-((p i : ℂ) / (q i : ℂ)) * (Complex.arg (((v t).2 / w₀ : Circle) : ℂ) *
          Complex.I))
      have hrc : Continuous r := by
        refine ((continuous_fst.comp hvc).mul continuous_const).mul (Complex.continuous_exp.comp
          (continuous_const.mul ((Complex.continuous_ofReal.comp ?_).mul continuous_const)))
        refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
          (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hv t).2)) ?_
        exact (continuous_circleCoe.comp
          ((continuous_snd.comp hvc).div' continuous_const)).continuousAt
      have hrq : ∀ t, r t ^ q i = tubeProj (p i) (q i) (v t) := by
        intro t
        have hqc : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hφ i).ne_zero
        simp only [r, mul_pow, hκ, tubeProj, ← Complex.exp_nat_mul, mul_assoc]
        congr 1
        conv_rhs => rw [show (v t).2 = w₀ * ((v t).2 / w₀) by simp,
          ← Circle.exp_arg ((v t).2 / w₀)]
        rw [mul_zpow, Circle.coe_mul, ← Circle.exp_zsmul, Circle.coe_exp]
        congr 1
        congr 1
        field_simp
        simp
      obtain ⟨L, hL, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hrc fun t =>
        mul_ne_zero (mul_ne_zero (hv0 t) hκ0) (Complex.exp_ne_zero _)
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hexp, hexp]; simp only [r, hvloop])
      let P : Path ((q i : ℂ) * L 0)
          ((q i : ℂ) * L 0 + (((q i : ℤ) * n : ℤ) : ℂ) * (2 * π * Complex.I)) :=
        ⟨⟨fun t => (q i : ℂ) * L t, continuous_const.mul hL⟩, rfl, by
          show (q i : ℂ) * L 1 = _
          rw [hn]; push_cast; ring⟩
      rw [congr_of_forall_eq Φ _ (P.map (chartExp (hC i).continuous).continuous) fun t => ?_,
        hΦ.map_eq _ (fun z => hCs i _ (Complex.exp_ne_zero _)) P (Path.segment _ _),
        hΦ.segment_int_period (fun z => hCs i _ (Complex.exp_ne_zero _)) (fun z => by
          simp [Complex.exp_add, Complex.exp_two_pi_mul_I]) _ 0]
      · rw [zpow_mul, zpow_natCast, hFq, one_zpow, mul_one, mul_inv_cancel]
      · change pr (l t : M) = C i (Complex.exp ((q i : ℂ) * L t))
        rw [← hvl, hprφ, ← hrq, Complex.exp_nat_mul, hexp]

end Manifold3
