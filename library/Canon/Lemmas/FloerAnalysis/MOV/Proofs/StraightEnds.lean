/-
The crossings of a knot with a collared surface made vertical lines of the collar.
-/
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightModel
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Straight ends

A knot crosses a collared surface between two sides at finitely many points, perhaps tangentially.
An orientation preserving diffeomorphism supported near these points makes the knot a line of the
collar there.  On the knot it agrees with a homeomorphism which fixes the surface and keeps both
sides, so that everything topological about the knot and the two sides is carried along.

## Main results

* `FloerAnalysis.MOV.IsEndMove`: such a diffeomorphism and homeomorphism.
* `FloerAnalysis.MOV.exists_straightEnds`: they exist.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

/-- The plane of Euclidean coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3}

/-- The diffeomorphism `Φ` moves the curve `K` near its crossings of the two sides `H₁` and `H₂`:
it preserves the orientation and ends a family from the identity supported in `O`, it and the
homeomorphism `T` are the identity off `O`, `T` fixes the surface and keeps both sides, and the two
agree on the curve. -/
structure IsEndMove (H₁ H₂ O : Set M.carrier) (K : ℝ → M.carrier)
    (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (T : M.carrier ≃ₜ M.carrier) : Prop where
  preserves : IsOrientationPreserving M.orientation M.orientation Φ
  isotopic : ∃ φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧ φ 1 = Φ ∧ ∀ t, ∀ x ∉ O, φ t x = x
  eq_self : ∀ x ∉ O, Φ x = x ∧ T x = x
  fix : ∀ x ∈ H₁ ∩ H₂, T x = x
  mem_fst : ∀ x, T x ∈ H₁ ↔ x ∈ H₁
  mem_snd : ∀ x, T x ∈ H₂ ↔ x ∈ H₂
  eq_on : ∀ s, T (K s) = Φ (K s)

variable {H₁ H₂ O : Set M.carrier} {K : ℝ → M.carrier} {Φ Φ' : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
  {T T' : M.carrier ≃ₜ M.carrier}

/-- Not moving is a move. -/
theorem IsEndMove.refl (H₁ H₂ O : Set M.carrier) (K : ℝ → M.carrier) :
    IsEndMove H₁ H₂ O K (Diffeomorph.refl (𝓡 3) M.carrier ∞) (Homeomorph.refl M.carrier) :=
  ⟨isOrientationPreserving_id M.orientation, ⟨fun _ => Diffeomorph.refl (𝓡 3) M.carrier ∞,
      contMDiff_snd, fun _ => rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩

/-- A move stays one within a larger set. -/
theorem IsEndMove.mono (h : IsEndMove H₁ H₂ O K Φ T) {O' : Set M.carrier} (hO : O ⊆ O') :
    IsEndMove H₁ H₂ O' K Φ T :=
  { h with
    isotopic :=
      let ⟨φ, hφ, hφ0, hφ1, hφO⟩ := h.isotopic
      ⟨φ, hφ, hφ0, hφ1, fun t x hx => hφO t x fun h' => hx (hO h')⟩
    eq_self := fun x hx => h.eq_self x fun h' => hx (hO h') }

/-- Moves compose. -/
theorem IsEndMove.comp (h : IsEndMove H₁ H₂ O K Φ T) (h' : IsEndMove H₁ H₂ O (Φ ∘ K) Φ' T') :
    IsEndMove H₁ H₂ O K (Φ.trans Φ') (T.trans T') where
  preserves x := by
    have e : (⇑(Φ.trans Φ')) = Φ' ∘ Φ := rfl
    rw [e, differential_comp (Φ'.contMDiff.mdifferentiable (by simp) _)
      (Φ.contMDiff.mdifferentiable (by simp) x)]
    exact (h.preserves x).comp (h'.preserves (Φ x))
  isotopic := by
    obtain ⟨φ, hφ, hφ0, hφ1, hφO⟩ := h.isotopic
    obtain ⟨φ', hφ', hφ'0, hφ'1, hφ'O⟩ := h'.isotopic
    exact ⟨fun t => (φ t).trans (φ' t), hφ'.comp (contMDiff_fst.prodMk hφ),
      fun x => (congrArg (φ' 0) (hφ0 x)).trans (hφ'0 x), by rw [← hφ1, ← hφ'1],
      fun t x hx => (congrArg (φ' t) (hφO t x hx)).trans (hφ'O t x hx)⟩
  eq_self x hx := ⟨by simp [(h.eq_self x hx).1, (h'.eq_self x hx).1],
    by simp [(h.eq_self x hx).2, (h'.eq_self x hx).2]⟩
  fix x hx := by simp [h.fix x hx, h'.fix x hx]
  mem_fst x := by simp [h'.mem_fst, h.mem_fst]
  mem_snd x := by simp [h'.mem_snd, h.mem_snd]
  eq_on s := by simpa [h.eq_on] using h'.eq_on s

/-- A point of the surface on the curve is not moved. -/
theorem IsEndMove.apply_of_mem (h : IsEndMove H₁ H₂ O K Φ T) {s : ℝ} (hs : K s ∈ H₁ ∩ H₂) :
    Φ (K s) = K s :=
  (h.eq_on s).symm.trans (h.fix _ hs)

/-- The curve `K` passes the surface at the parameter `θ`: in the direction of the sign `σ` it
goes from the side `H₁` out of it. -/
def PassesAt (H₁ H₂ : Set M.carrier) (K : ℝ → M.carrier) (θ σ : ℝ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
    ∀ᶠ v in 𝓝[>] (0 : ℝ), K (θ + σ * v) ∉ H₁ ∧ K (θ - σ * v) ∉ H₂

/-- A move keeps the passing. -/
theorem IsEndMove.passesAt (h : IsEndMove H₁ H₂ O K Φ T) {θ σ : ℝ}
    (hp : PassesAt H₁ H₂ K θ σ) : PassesAt H₁ H₂ (Φ ∘ K) θ σ :=
  ⟨hp.1, hp.2.mono fun v hv => by
    simp only [comp_apply, ← h.eq_on, h.mem_fst, h.mem_snd]
    exact hv⟩

variable {S : Type*} [TopologicalSpace S]

/-- Near `u (p, 0)` the set `R` is the line of the collar `u` over `p`. -/
def IsStraightAt (u : S × ℝ → M.carrier) (R : Set M.carrier) (p : S) : Prop :=
  ∃ W ∈ 𝓝 p, ∃ η > (0 : ℝ),
    R ∩ u '' (W ×ˢ Ioo (-η) η) = u '' ({p} ×ˢ Ioo (-η) η)

/-- A diffeomorphism which fixes a neighbourhood of the point keeps a straight end. -/
theorem IsStraightAt.image {u : S × ℝ → M.carrier} (hu : Continuous u) (hui : Injective u) {R A : Set M.carrier}
    {p : S} (h : IsStraightAt u R p) (hA : IsOpen A) (hp : u (p, 0) ∈ A) (f : M.carrier → M.carrier)
    (hf : Injective f) (hfix : ∀ x ∈ A, f x = x) : IsStraightAt u (f '' R) p := by
  obtain ⟨W, hW, η, hη, heq⟩ := h
  have hpre : u ⁻¹' A ∈ 𝓝 (p, (0 : ℝ)) := hu.continuousAt.preimage_mem_nhds (hA.mem_nhds hp)
  obtain ⟨W', hW', J, hJ, hsub⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨η', hη', hJsub⟩ := Metric.mem_nhds_iff.1 hJ
  refine ⟨W ∩ W', inter_mem hW hW', min η η', lt_min hη hη', ?_⟩
  have hbox : ∀ x ∈ u '' ((W ∩ W') ×ˢ Ioo (-min η η') (min η η')),
      x ∈ A ∧ x ∈ u '' (W ×ˢ Ioo (-η) η) := by
    rintro - ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    refine ⟨hsub ⟨hq.2, hJsub ?_⟩, ⟨(q, t), ⟨hq.1, Ioo_subset_Ioo
      (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht⟩, rfl⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.2 ht).trans_le (min_le_right _ _)
  have hp' : ∀ t ∈ Ioo (-min η η') (min η η'),
      u (p, t) ∈ u '' ((W ∩ W') ×ˢ Ioo (-min η η') (min η η')) := fun t ht =>
    ⟨(p, t), ⟨⟨mem_of_mem_nhds hW, mem_of_mem_nhds hW'⟩, ht⟩, rfl⟩
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    obtain ⟨hxA, hxb⟩ := hbox _ hx
    have hyx : f y = y := hf (hfix _ hxA)
    rw [hyx] at hx hxb ⊢
    obtain ⟨⟨q, t⟩, ⟨rfl, ht⟩, hqt⟩ := heq.le ⟨hy, hxb⟩
    obtain ⟨z', hz', hz't⟩ := hx
    have := hui (hz't.trans hqt.symm)
    subst this
    exact ⟨(q, t), ⟨rfl, hz'.2⟩, hqt⟩
  · rintro ⟨⟨q, t⟩, ⟨rfl, ht⟩, rfl⟩
    obtain ⟨hxA, hxb⟩ := hbox _ (hp' t ht)
    refine ⟨⟨u (q, t), (heq.ge ⟨(q, t), ⟨rfl, Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
      (min_le_left _ _) ht⟩, rfl⟩).1, hfix _ hxA⟩, hp' t ht⟩

/-- A map of the manifold made from a homeomorphism of space through a parametrisation. -/
theorem exists_homeomorph_implant {ψ : E3 → M.carrier} {g : M.carrier → E3}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hr : IsOpen (range ψ)) (hg : ∀ q, g (ψ q) = q)
    (hgs : ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x) {C : Set E3} (hC : IsCompact C)
    (h : E3 ≃ₜ E3) (hid : ∀ q ∉ C, h q = q) :
    ∃ T : M.carrier ≃ₜ M.carrier, ∀ x, T x = Manifold.implant ψ g h x := by
  have hgc : ContinuousOn g (range ψ) := fun x hx => (hgs x hx).continuousAt.continuousWithinAt
  have hcont : ∀ f : E3 → E3, Continuous f → (∀ q ∉ C, f q = q) →
      Continuous (Manifold.implant ψ g f) := fun f hf hfC => by
    have h1 : ContinuousOn (Manifold.implant ψ g f) (range ψ) :=
      ((hψ.continuous.comp hf).comp_continuousOn hgc).congr fun x hx =>
        Manifold.implant_of_mem f hx
    have h2 : ContinuousOn (Manifold.implant ψ g f) (ψ '' C)ᶜ :=
      continuousOn_id.congr fun x hx => Manifold.implant_of_notMem_image hg hfC hx
    have hu : range ψ ∪ (ψ '' C)ᶜ = univ := eq_univ_of_forall fun x =>
      or_iff_not_imp_right.2 fun hx => image_subset_range _ _ (not_not.1 hx)
    rw [← continuousOn_univ, ← hu]
    exact h1.union_of_isOpen h2 hr (hC.image hψ.continuous).isClosed.isOpen_compl
  have hid' : ∀ q ∉ C, h.symm q = q := fun q hq => by
    conv_lhs => rw [← hid q hq]
    exact h.symm_apply_apply q
  exact ⟨{
    toFun := Manifold.implant ψ g h
    invFun := Manifold.implant ψ g h.symm
    left_inv := Manifold.implant_implant hg h.symm_apply_apply
    right_inv := Manifold.implant_implant hg h.apply_symm_apply
    continuous_toFun := hcont h h.continuous hid
    continuous_invFun := hcont h.symm h.symm.continuous hid' }, fun _ => rfl⟩

variable [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {u : S × ℝ → M.carrier}

omit [T2Space S] in
/-- The collar read in a parametrisation of a piece of the surface about `p`, with a smooth left
inverse. -/
theorem exists_collarChart (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (p : S) :
    ∃ (σ : E2 → S) (ψ : E3 → M.carrier) (g : M.carrier → E3),
      σ 0 = p ∧ (∀ W ∈ 𝓝 (0 : E2), σ '' W ∈ 𝓝 p) ∧ (∀ q, ψ q = u (σ !₂[q 0, q 1], q 2)) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ IsOpen (range ψ) ∧ (∀ q, g (ψ q) = q) ∧
      ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x := by
  obtain ⟨e, hpe, hep, -, het, hes, hesymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡 2)
      (ContinuousLinearEquiv.refl ℝ E2) (BoundarylessManifold.isInteriorPoint (x := p)) univ_mem
  have : Nonempty (S × ℝ) := ⟨(p, 0)⟩
  have hflat : ContDiff ℝ ∞ fun q : E3 => (!₂[q 0, q 1] : E2) := (contDiff_piLp 2).2 fun l => by
    fin_cases l
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff]
  set ψ : E3 → M.carrier := fun q => u (e.symm !₂[q 0, q 1], q 2) with hψ
  set G : M.carrier → S × ℝ := invFun u with hGdef
  have hGu : ∀ z, G (u z) = z := leftInverse_invFun hui
  set g : M.carrier → E3 := fun x => !₂[e (G x).1 0, e (G x).1 1, (G x).2] with hgdef
  have hG : ∀ z, ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ G (u z) := fun z => by
    refine (hu z).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hu z).localInverse_eventuallyEq_right] with x hx
    replace hx : u ((hu z).localInverse x) = x := hx
    exact (congrArg G hx.symm).trans (hGu _)
  have hrange : range ψ = u '' (e.source ×ˢ univ) := by
    refine subset_antisymm ?_ ?_
    · rintro - ⟨q, rfl⟩
      exact ⟨_, ⟨e.map_target (het ▸ mem_univ _), trivial⟩, rfl⟩
    · rintro - ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
      refine ⟨!₂[e s 0, e s 1, t], ?_⟩
      have e1 : (!₂[e s 0, e s 1] : E2) = e s := by ext l; fin_cases l <;> simp
      simp [hψ, e1, e.left_inv hs]
  refine ⟨e.symm, ψ, g, ?_, fun W hW => ?_, fun q => rfl, ?_, ?_, fun q => ?_, fun x hx => ?_⟩
  · rw [← hep]; exact e.left_inv hpe
  · rw [← e.left_inv hpe, e.symm.map_nhds_eq (x := e p) (e.map_source hpe) |>.symm]
    exact image_mem_map (by rwa [hep])
  · refine hu.contMDiff.comp (ContMDiff.prodMk ?_ ?_)
    · exact hesymm.comp hflat.contMDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff
  · rw [hrange]
    exact hu.isOpenMap _ (e.open_source.prod isOpen_univ)
  · have h1 : e (e.symm !₂[q 0, q 1]) = !₂[q 0, q 1] := e.right_inv (het ▸ mem_univ _)
    show !₂[e (G (ψ q)).1 0, e (G (ψ q)).1 1, (G (ψ q)).2] = q
    simp only [hψ, hGu, h1]
    ext l
    fin_cases l <;> simp
  · rw [hrange] at hx
    obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hx
    have h1 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun x => e (G x).1) (u (s, t)) :=
      ContMDiffAt.comp (u (s, t)) (by rw [hGu]; exact hes.contMDiffAt (e.open_source.mem_nhds hs))
        (contMDiffAt_fst.comp _ (hG (s, t)))
    have hl : ∀ l : Fin 2, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun x => e (G x).1 l) (u (s, t)) := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contMDiff.contMDiffAt.comp _ h1
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun x => (e (G x).1 0, e (G x).1 1, (G x).2)) (u (s, t)) :=
      (hl 0).prodMk_space ((hl 1).prodMk_space (contMDiffAt_snd.comp _ (hG (s, t))))
    have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (!₂[z.1, z.2.1, z.2.2] : E3) :=
      (contDiff_piLp 2).2 fun l => by
        fin_cases l
        exacts [contDiff_fst, contDiff_fst.comp contDiff_snd, contDiff_snd.comp contDiff_snd]
    exact h3.contMDiff.contMDiffAt.comp _ h2

/-- A crossing read in a chart of the collar: the lifted curve, and how small balls of the chart
meet the knot. -/
theorem exists_lift (L : Knot.Link (𝓡 3) M.carrier 1) {θ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : E3 → M.carrier} {g : M.carrier → E3} (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ)
    (hr : IsOpen (range ψ)) (hg : ∀ q, g (ψ q) = q)
    (hgs : ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x) (h0 : ψ 0 = L 0 θ) :
    ∃ (γ : ℝ → E3) (δ : ℝ), 0 < δ ∧ (∀ v, γ v = g (L 0 (θ + σ * v))) ∧
      ContDiffOn ℝ ∞ γ (Ioo (-δ) δ) ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      (∀ v ∈ Ioo (-δ) δ, ψ (γ v) = L 0 (θ + σ * v)) ∧
      ∀ δ' ∈ Ioc 0 δ, ∀ O ∈ 𝓝 (L 0 θ), ∃ R₁ > (0 : ℝ), ψ '' Metric.closedBall 0 R₁ ⊆ O ∧
        ∀ s, L 0 s ∈ ψ '' Metric.closedBall 0 R₁ →
          ∃ v ∈ Ioo (-δ') δ', L 0 s = L 0 (θ + σ * v) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set c : ℝ → M.carrier := fun v => L 0 (θ + σ * v) with hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c :=
    (L.contMDiff 0).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hc0 : c 0 = ψ 0 := by simp [hc, h0]
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.1
    (hcs.continuous.continuousAt.preimage_mem_nhds
      (hr.mem_nhds (by rw [hc0]; exact mem_range_self (0 : E3))))
  set δ := min d 1
  have hδ : 0 < δ := lt_min hd one_pos
  have hmem : ∀ v ∈ Ioo (-δ) δ, c v ∈ range ψ := fun v hv => hdsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.2 hv).trans_le (min_le_left _ _))
  have hsmooth : ∀ v ∈ Ioo (-δ) δ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g ∘ c) v := fun v hv =>
    (hgs _ (hmem v hv)).comp v hcs.contMDiffAt
  have hγd : ContDiffOn ℝ ∞ (g ∘ c) (Ioo (-δ) δ) :=
    contMDiffOn_iff_contDiffOn.1 fun v hv => (hsmooth v hv).contMDiffWithinAt
  have hback : ∀ v ∈ Ioo (-δ) δ, ψ (g (c v)) = c v := fun v hv => by
    obtain ⟨q, hq⟩ := hmem v hv
    rw [← hq, hg]
  have hγ0 : g (c 0) = 0 := by rw [hc0, hg]
  refine ⟨g ∘ c, δ, hδ, fun v => rfl, hγd, hγ0, fun hder => ?_, hback, fun δ' hδ' O hO => ?_⟩
  · have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    have hev : c =ᶠ[𝓝 0] ψ ∘ (g ∘ c) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0mem) fun v hv => (hback v hv).symm
    have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 = 0 := by
      rw [hev.mfderiv_eq, mfderiv_comp 0 (hψ.mdifferentiable (by simp) _)
        ((hsmooth 0 h0mem).mdifferentiableAt (by simp))]
      have hz' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g ∘ c) 0 = 0 := by
        rw [mfderiv_eq_fderiv]
        ext1
        show fderiv ℝ (g ∘ c) 0 1 = 0
        rw [fderiv_apply_one_eq_deriv, hder]
      rw [hz']
      exact ContinuousLinearMap.comp_zero _
    refine L.mfderiv_ne_zero 0 θ ?_
    have hL : (L 0 : ℝ → M.carrier) = c ∘ fun s => σ * (s - θ) := funext fun s => by
      simp [hc, ← mul_assoc, hσσ]
    have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => σ * (s - θ)) θ :=
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => σ * (s - θ)) θ).mdifferentiableAt
    rw [hL, mfderiv_comp θ (hcs.mdifferentiable (by simp) _) hlin]
    have hz0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (σ * (θ - θ)) = 0 := by
      rw [sub_self, mul_zero]; exact hz
    rw [hz0]
    exact ContinuousLinearMap.zero_comp _
  -- the rest of the knot stays away
  set C : Set M.carrier := L 0 '' Icc (θ + δ') (θ + 2 * Real.pi - δ') with hC
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hd1 : δ' ≤ 1 := hδ'.2.trans (min_le_right _ _)
  have hnot : L 0 θ ∉ C := by
    rintro ⟨s, ⟨hs1, hs2⟩, he⟩
    obtain ⟨-, m, hm⟩ := L.injective he
    have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := by
      constructor <;> nlinarith [hδ'.1]
    have h1 : (0 : ℤ) < m := by exact_mod_cast this.1
    have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
    omega
  have hCc : IsClosed C := (isCompact_Icc.image (L.contMDiff 0).continuous).isClosed
  obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hψ.continuous.continuousAt.preimage_mem_nhds (x := (0 : E3))
      (h0.symm ▸ inter_mem hO (hCc.isOpen_compl.mem_nhds hnot)))
  refine ⟨R, hR, by rintro - ⟨q, hq, rfl⟩; exact (hRsub hq).1, fun s hs => ?_⟩
  obtain ⟨q, hq, hqs⟩ := hs
  set k := ⌊(s - (θ - δ')) / (2 * Real.pi)⌋ with hk
  set s' := s - k * (2 * Real.pi) with hs'
  have hper : L 0 s' = L 0 s := (L.periodic 0).sub_int_mul_eq k
  have hlo : θ - δ' ≤ s' ∧ s' < θ - δ' + 2 * Real.pi := by
    have e1 := Int.floor_le ((s - (θ - δ')) / (2 * Real.pi))
    have e2 := Int.lt_floor_add_one ((s - (θ - δ')) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos, ← hk] at e1
    rw [div_lt_iff₀ Real.two_pi_pos, ← hk] at e2
    constructor <;> nlinarith
  have hout : L 0 s' ∉ C := by
    rw [hper, ← hqs]
    exact (hRsub hq).2
  refine ⟨σ * (s' - θ), ?_, ?_⟩
  · have h1 : s' < θ + δ' := by
      by_contra! hge
      exact hout ⟨s', ⟨hge, by linarith⟩, rfl⟩
    have h2 : θ - δ' < s' := by
      refine lt_of_le_of_ne hlo.1 fun he => hout ⟨θ + 2 * Real.pi - δ', ⟨by linarith, le_rfl⟩, ?_⟩
      rw [← he, show θ + 2 * Real.pi - δ' = (θ - δ') + 2 * Real.pi by ring]
      exact L.periodic 0 _
    refine abs_lt.1 ?_
    rw [abs_mul, habs, one_mul, abs_lt]
    constructor <;> linarith
  · rw [← mul_assoc, hσσ, one_mul, add_sub_cancel, hper]

/-- The ends of a smooth family of diffeomorphisms from the identity preserve the orientation. -/
theorem isOrientationPreserving_of_family {φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) : IsOrientationPreserving M.orientation M.orientation (φ 1) := fun x => by
  refine preservesOrientation_family (f := fun p : ℝ × M.carrier => φ p.1 p.2)
    (fun t => (hφ.of_le (by simp)).contMDiffAt)
    (fun t => bijective_differential ((φ t).isLocalDiffeomorph x) (by simp)) _ _ ?_
  have h : (fun z => φ 0 z) = id := funext h0
  change PreservesOrientation (differential (𝓡 3) (𝓡 3) (fun z => φ 0 z) x).toLinearMap _
    (M.orientation.orient (φ 0 x))
  rw [h, h0]
  exact isOrientationPreserving_id M.orientation x

variable {L : Knot.Link (𝓡 3) M.carrier 1} {p : S} {θ σ : ℝ}

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- A crossing at which the height increases becomes straight. -/
theorem exists_endMove_transverse (h₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t)
    {σc : E2 → S} {ψ : E3 → M.carrier} {g : M.carrier → E3} (hσ0 : σc 0 = p)
    (hσn : ∀ W ∈ 𝓝 (0 : E2), σc '' W ∈ 𝓝 p) (hψu : ∀ q, ψ q = u (σc !₂[q 0, q 1], q 2))
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hr : IsOpen (range ψ)) (hg : ∀ q, g (ψ q) = q)
    (hgs : ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x) (hσ : σ = 1 ∨ σ = -1)
    (h0 : L 0 θ = u (p, 0)) (hd : 0 < deriv (fun v => g (L 0 (θ + σ * v)) 2) 0)
    (hO : IsOpen O) (hpO : u (p, 0) ∈ O) :
    ∃ Φ T, IsEndMove H₁ H₂ O (L 0) Φ T ∧ IsStraightAt u (range (Φ ∘ L 0)) p := by
  have hψ0 : ψ 0 = L 0 θ := by
    rw [hψu, h0, show (!₂[(0 : E3) 0, (0 : E3) 1] : E2) = 0 by ext l; fin_cases l <;> simp, hσ0]
    simp
  obtain ⟨γ, δ, hδ, hγ, hγs, hγ0, -, hback, hwin⟩ := exists_lift L hσ hψ hr hg hgs hψ0
  obtain ⟨δ', R₀, hδ', hδδ, hR₀, hshear⟩ :=
    exists_shear_straight hδ hγs hγ0 (by simpa only [hγ] using hd)
  obtain ⟨R₁, hR₁, hRO, hR⟩ := hwin δ' ⟨hδ', hδδ⟩ O (hO.mem_nhds (h0 ▸ hpO))
  set R := min R₀ R₁ with hRdef
  have hRR : Metric.closedBall (0 : E3) R ⊆ Metric.closedBall 0 R₁ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  obtain ⟨h, r, hr0, hh, hinv, hh0, hhid, hht, hhplane, hhon, hhsurj⟩ :=
    hshear R ⟨lt_min hR₀ hR₁, min_le_left _ _⟩
  obtain ⟨φ, hφ, hφv⟩ := Manifold.exists_diffeomorph_implant (I := 𝓡 3) hψ hr hg hgs
    (isCompact_closedBall 0 R) hh hhid hinv
  have hin : ∀ q, φ 1 (ψ q) = ψ (h (1, q)) := fun q => by rw [hφv, Manifold.implant_apply hg]
  have hout : ∀ x ∉ ψ '' Metric.closedBall 0 R, φ 1 x = x := fun x hx => by
    rw [hφv, Manifold.implant_of_notMem_image hg (hhid 1) hx]
  have h0' : ∀ x, φ 0 x = x := fun x => by
    rw [hφv]
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [Manifold.implant_apply hg, hh0]
    · exact Manifold.implant_of_notMem _ hx
  have hfam : ∀ t, ∀ x ∉ O, φ t x = x := fun t x hx => by
    rw [hφv, Manifold.implant_of_notMem_image hg (hhid t) fun hx' => hx (hRO (image_mono hRR hx'))]
  refine ⟨φ 1, (φ 1).toHomeomorph, ⟨isOrientationPreserving_of_family hφ h0', ⟨φ, hφ, h0', rfl, hfam⟩, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_, fun x => ?_, fun s => rfl⟩, ?_⟩
  · have := hout x fun hx' => hx (hRO (image_mono hRR hx'))
    exact ⟨this, this⟩
  · show φ 1 x = x
    by_cases hxr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hxr
      rw [hψu, mem_inter_iff, h₁, h₂] at hx
      rw [hin, hhplane q (le_antisymm hx.1 hx.2)]
    · exact hout x fun hx' => hxr (image_subset_range _ _ hx')
  · show φ 1 x ∈ H₁ ↔ x ∈ H₁
    by_cases hxr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hxr
      rw [hin, hψu, hψu, h₁, h₁, hht]
    · rw [hout x fun hx' => hxr (image_subset_range _ _ hx')]
  · show φ 1 x ∈ H₂ ↔ x ∈ H₂
    by_cases hxr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hxr
      rw [hin, hψu, hψu, h₂, h₂, hht]
    · rw [hout x fun hx' => hxr (image_subset_range _ _ hx')]
  set m := min r R / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hr0 (lt_min hR₀ hR₁))
  refine ⟨σc '' Metric.ball 0 m, hσn _ (Metric.ball_mem_nhds _ hm0), m, hm0, ?_⟩
  have hvert : ∀ z : ℝ, ψ (z • EuclideanSpace.single 2 1) = u (p, z) := fun z => by
    rw [hψu, show (!₂[(z • EuclideanSpace.single 2 1 : E3) 0, (z • EuclideanSpace.single 2 1 : E3) 1]
      : E2) = 0 by ext l; fin_cases l <;> simp, hσ0]
    simp
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨⟨q', t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, hqt⟩⟩
    set q : E3 := !₂[y 0, y 1, t] with hq
    have hψq : ψ q = u (σc y, t) := by
      rw [hψu]
      congr 2
      · congr 1
        ext l; fin_cases l <;> simp [hq]
    have hqn : ‖q‖ < min r R := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have e : q = (!₂[y 0, y 1, 0] : E3) + t • EuclideanSpace.single 2 1 := by
        ext l; fin_cases l <;> simp [hq]
      have hn : ‖(!₂[y 0, y 1, 0] : E3)‖ = ‖y‖ := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [hn, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      linarith [abs_lt.2 ht]
    have hqball : q ∈ Metric.closedBall (0 : E3) R :=
      mem_closedBall_zero_iff.2 (hqn.le.trans (min_le_right _ _))
    rw [comp_apply, ← hψq] at hqt
    obtain ⟨p', hp', hps⟩ : L 0 s ∈ ψ '' Metric.closedBall 0 R := by
      by_contra hs
      rw [hout _ hs] at hqt
      exact hs ⟨q, hqball, hqt⟩
    obtain ⟨v, hv, hvs⟩ := hR s ⟨p', hRR hp', hps⟩
    rw [comp_apply]
    rw [hvs, ← hback v (Ioo_subset_Ioo (neg_le_neg hδδ) hδδ hv), hin] at hqt ⊢
    have he : h (1, γ v) = q := by
      have := congrArg g hqt
      rw [hg, hg] at this
      exact this.symm
    rw [hhon v hv (by rw [he]; exact hqn.trans_le (min_le_left _ _)), hvert]
    refine ⟨(p, γ v 2), ⟨rfl, ?_⟩, rfl⟩
    have : γ v 2 = t := by
      rw [← hht (γ v), he]
      simp [hq]
    rwa [this]
  · rintro ⟨⟨q', z⟩, ⟨rfl, hz⟩, rfl⟩
    obtain ⟨v, hv, hvz⟩ := hhsurj z ((abs_lt.2 hz).trans_le (by
      linarith [min_le_left r R, lt_min hr0 (lt_min hR₀ hR₁)]))
    refine ⟨⟨θ + σ * v, ?_⟩, ⟨(q', z), ⟨⟨0, Metric.mem_ball_self hm0, hσ0⟩, hz⟩, rfl⟩⟩
    rw [comp_apply, ← hback v (Ioo_subset_Ioo (neg_le_neg hδδ) hδδ hv), hin, hvz, hvert]

/-- Every crossing becomes straight. -/
theorem exists_endMove_point (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (h₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t)
    (hpass : PassesAt H₁ H₂ (L 0) θ σ) (h0 : L 0 θ = u (p, 0))
    (hO : IsOpen O) (hpO : u (p, 0) ∈ O) :
    ∃ Φ T, IsEndMove H₁ H₂ O (L 0) Φ T ∧ IsStraightAt u (range (Φ ∘ L 0)) p := by
  obtain ⟨hσ, hev⟩ := hpass
  obtain ⟨σc, ψ, g, hσ0, hσn, hψu, hψ, hr, hg, hgs⟩ := exists_collarChart hu hui p
  have hψ0 : ψ 0 = L 0 θ := by
    rw [hψu, h0, show (!₂[(0 : E3) 0, (0 : E3) 1] : E2) = 0 by ext l; fin_cases l <;> simp, hσ0]
    simp
  obtain ⟨γ, δ, hδ, hγ, hγs, hγ0, hγne, hback, hwin⟩ := exists_lift L hσ hψ hr hg hgs hψ0
  obtain ⟨e, he, hesub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set δ₁ := min δ e
  have hδ₁ : 0 < δ₁ := lt_min hδ he
  have hsub₁ : Ioo (-δ₁) δ₁ ⊆ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsign : ∀ v ∈ Ioo (-δ₁) δ₁, v ≠ 0 → 0 < v * γ v 2 := fun v hv hne => by
    have hb := hback v (hsub₁ hv)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hm := (hesub ⟨neg_pos.2 hneg, by linarith [hv.1, min_le_right δ e]⟩ :
        L 0 (θ + σ * -v) ∉ H₁ ∧ L 0 (θ - σ * -v) ∉ H₂).2
      rw [mul_neg, sub_neg_eq_add, ← hb, hψu, h₂, not_le] at hm
      exact mul_pos_of_neg_of_neg hneg hm
    · have hm := (hesub ⟨hpos, by linarith [hv.2, min_le_right δ e]⟩ :
        L 0 (θ + σ * v) ∉ H₁ ∧ L 0 (θ - σ * v) ∉ H₂).1
      rw [← hb, hψu, h₁, not_le] at hm
      exact mul_pos hpos hm
  by_cases hd : 0 < deriv (fun v => γ v 2) 0
  · exact exists_endMove_transverse h₁ h₂ hσ0 hσn hψu hψ hr hg hgs hσ h0
      (by simpa only [hγ] using hd) hO hpO
  have hd0 : deriv (fun v => γ v 2) 0 = 0 := by
    refine le_antisymm (not_lt.1 hd) ?_
    have hdiff : DifferentiableAt ℝ (fun v => γ v 2) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hγs
        |>.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => ne_of_gt ht)) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₁] with v hv
    rw [slope_def_field, hγ0, sub_zero]
    exact div_nonneg (by
      simpa using (pos_of_mul_pos_right (hsign v ⟨by linarith [hv.1], hv.2⟩ hv.1.ne') hv.1.le).le)
      hv.1.le
  obtain ⟨δ', R₀, hδ', hδδ, hR₀, hpush⟩ :=
    exists_push_transverse hδ₁ (hγs.mono hsub₁) hγ0 hγne hd0 hsign
  obtain ⟨R₁, hR₁, hRO, hR⟩ := hwin δ' ⟨hδ', hδδ.trans (min_le_left _ _)⟩ O
    (hO.mem_nhds (h0 ▸ hpO))
  set R := min R₀ R₁
  have hRR : Metric.closedBall (0 : E3) R ⊆ Metric.closedBall 0 R₁ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  obtain ⟨h, T₀, hh, hinv, hh0, hhid, hTid, hTplane, hT1, hT2, hTon, hdpos⟩ :=
    hpush R ⟨lt_min hR₀ hR₁, min_le_left _ _⟩
  obtain ⟨φ, hφ, hφv⟩ := Manifold.exists_diffeomorph_implant (I := 𝓡 3) hψ hr hg hgs
    (isCompact_closedBall 0 R) hh hhid hinv
  obtain ⟨T, hT⟩ := exists_homeomorph_implant hψ hr hg hgs (isCompact_closedBall 0 R) T₀ hTid
  have h0' : ∀ x, φ 0 x = x := fun x => by
    rw [hφv]
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [Manifold.implant_apply hg, hh0]
    · exact Manifold.implant_of_notMem _ hx
  have hsupp : ∀ x ∉ ψ '' Metric.closedBall 0 R, φ 1 x = x ∧ T x = x := fun x hx =>
    ⟨by rw [hφv, Manifold.implant_of_notMem_image hg (hhid 1) hx],
      by rw [hT, Manifold.implant_of_notMem_image hg hTid hx]⟩
  have hin : ∀ q, φ 1 (ψ q) = ψ (h (1, q)) ∧ T (ψ q) = ψ (T₀ q) := fun q =>
    ⟨by rw [hφv, Manifold.implant_apply hg], by rw [hT, Manifold.implant_apply hg]⟩
  have hfam : ∀ t, ∀ x ∉ O, φ t x = x := fun t x hx => by
    rw [hφv, Manifold.implant_of_notMem_image hg (hhid t) fun hx' => hx (hRO (image_mono hRR hx'))]
  have hmove : IsEndMove H₁ H₂ O (L 0) (φ 1) T := by
    refine ⟨isOrientationPreserving_of_family hφ h0', ⟨φ, hφ, h0', rfl, hfam⟩,
      fun x hx => hsupp x fun hx' => hx (hRO (image_mono hRR hx')), fun x hx => ?_, fun x => ?_,
      fun x => ?_, fun s => ?_⟩
    · by_cases hxr : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hxr
        rw [hψu, mem_inter_iff, h₁, h₂] at hx
        rw [(hin q).2, hTplane q (le_antisymm hx.1 hx.2)]
      · exact (hsupp x fun hx' => hxr (image_subset_range _ _ hx')).2
    · by_cases hxr : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hxr
        rw [(hin q).2, hψu, hψu, h₁, h₁, hT1]
      · rw [(hsupp x fun hx' => hxr (image_subset_range _ _ hx')).2]
    · by_cases hxr : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hxr
        rw [(hin q).2, hψu, hψu, h₂, h₂, hT2]
      · rw [(hsupp x fun hx' => hxr (image_subset_range _ _ hx')).2]
    · by_cases hs : L 0 s ∈ ψ '' Metric.closedBall 0 R
      · obtain ⟨v, hv, hvs⟩ := hR s (image_mono hRR hs)
        rw [hvs, ← hback v (hsub₁ (Ioo_subset_Ioo (neg_le_neg hδδ) hδδ hv)), (hin _).2, (hin _).1,
          hTon v hv]
      · rw [(hsupp _ hs).1, (hsupp _ hs).2]
  -- the moved knot crosses transversally
  let L' : Knot.Link (𝓡 3) M.carrier 1 := L.map (φ 1) (φ 1).contMDiff (φ 1).injective fun x =>
    (((φ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hd' : 0 < deriv (fun v => g (L' 0 (θ + σ * v)) 2) 0 := by
    refine lt_of_lt_of_eq hdpos (Filter.EventuallyEq.deriv_eq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Ioo (-δ) δ)] with v hv
    show h (1, γ v) 2 = g (φ 1 (L 0 (θ + σ * v))) 2
    rw [← hback v hv, (hin _).1, hg]
  have hfix : φ 1 (L 0 θ) = u (p, 0) := by
    rw [hmove.apply_of_mem (s := θ) (by rw [h0]; exact ⟨(h₁ p 0).2 le_rfl, (h₂ p 0).2 le_rfl⟩), h0]
  obtain ⟨Φ, T', hm', hst⟩ := exists_endMove_transverse (L := L') h₁ h₂ hσ0 hσn hψu hψ hr hg
    hgs hσ hfix hd' hO hpO
  exact ⟨(φ 1).trans Φ, T.trans T', hmove.comp hm', hst⟩

/-- **Straight ends.** A knot which passes a collared surface at finitely many points becomes
straight there by a move supported near them. -/
theorem exists_straightEnds (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hui : Injective u) (h₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t)
    (L : Knot.Link (𝓡 3) M.carrier 1) {P : Set S} (hP : P.Finite)
    (hpass : ∀ q ∈ P, ∃ θ σ, L 0 θ = u (q, 0) ∧ PassesAt H₁ H₂ (L 0) θ σ)
    (hO : IsOpen O) (hPO : ∀ q ∈ P, u (q, 0) ∈ O) :
    ∃ Φ T, IsEndMove H₁ H₂ O (L 0) Φ T ∧ ∀ q ∈ P, IsStraightAt u (range (Φ ∘ L 0)) q := by
  obtain ⟨U, hU, hUd⟩ := (hP.image fun q => u (q, 0)).t2_separation
  suffices ∀ F ⊆ P, F.Finite →
      ∃ Φ T, IsEndMove H₁ H₂ (O ∩ ⋃ q ∈ F, U (u (q, 0))) (L 0) Φ T ∧
        ∀ q ∈ F, IsStraightAt u (range (Φ ∘ L 0)) q by
    obtain ⟨Φ, T, hm, hs⟩ := this P subset_rfl hP
    exact ⟨Φ, T, hm.mono inter_subset_left, hs⟩
  intro F hFP hF
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨_, _, IsEndMove.refl H₁ H₂ _ _, fun q hq => absurd hq (notMem_empty q)⟩
  | @insert a F haF _ ih =>
    obtain ⟨haP, hFP'⟩ := insert_subset_iff.1 hFP
    obtain ⟨Φ, T, hm, hs⟩ := ih hFP'
    obtain ⟨θ, σ, hθ, hpa⟩ := hpass a haP
    let L' : Knot.Link (𝓡 3) M.carrier 1 := L.map Φ Φ.contMDiff Φ.injective fun x =>
      ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
    have hfix : L' 0 θ = u (a, 0) := (hm.apply_of_mem (s := θ)
      (by rw [hθ]; exact ⟨(h₁ a 0).2 le_rfl, (h₂ a 0).2 le_rfl⟩)).trans hθ
    obtain ⟨Φ', T', hm', hs'⟩ := exists_endMove_point (L := L') hu hui h₁ h₂ (hm.passesAt hpa) hfix
      (hO.inter (hU (u (a, 0))).2) ⟨hPO a haP, (hU (u (a, 0))).1⟩
    refine ⟨Φ.trans Φ', T.trans T', (hm.mono ?_).comp (hm'.mono ?_), fun q hq => ?_⟩
    · exact inter_subset_inter_right _ (biUnion_subset_biUnion_left (subset_insert a F))
    · exact inter_subset_inter_right _
        (subset_biUnion_of_mem (u := fun q => U (u (q, 0))) (mem_insert a F))
    rcases hq with rfl | hq
    · exact hs'
    have hne : u (q, 0) ≠ u (a, 0) := fun he => haF (by rwa [← show q = a from (Prod.ext_iff.1 (hui he)).1])
    have hdisj : Disjoint (U (u (q, 0))) (U (u (a, 0))) :=
      hUd (mem_image_of_mem _ (hFP' hq)) (mem_image_of_mem _ haP) hne
    have hst := (hs q hq).image hu.contMDiff.continuous hui (hU (u (q, 0))).2 (hU _).1 Φ'
      Φ'.injective fun x hx => (hm'.eq_self x fun h' => Set.disjoint_left.1 hdisj hx h'.2).1
    rwa [← range_comp] at hst

end FloerAnalysis.MOV

end
