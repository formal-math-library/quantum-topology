/-
The discs of a bigon and of a square have families of variations.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelEdge
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelEnds
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Families of variations of the discs of a bigon and of a square

A disc of a bigon or of a square at the product structure has points given by the coordinate of
the polygon and constants.  When it is smooth up to the edges and converges exponentially at the
ends, it has a family of variations.

## Main results

* `FloerAnalysis.NICE.exists_isVariationFamily`: the family from the coefficients.
* `FloerAnalysis.NICE.exists_isVariationFamily_bigon`,
  `FloerAnalysis.NICE.exists_isVariationFamily_square`: the two polygons.
-/

open Set Metric Filter Topology Complex SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {ca cb : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- The tuple of the model with given moving points. -/
theorem points_mk_piecewise {param : ℂ → S} (I : Finset (Fin d)) (r : Fin d → ℂ) (c : Fin d → S) :
    points (mk (I.piecewise (param ∘ r) c)) = (I.val.map r).map param + Iᶜ.val.map c := by
  rw [points_mk_split _ I, Multiset.map_map]
  exact congrArg₂ _ (Multiset.map_congr rfl fun k hk => Finset.piecewise_eq_of_mem _ _ _ hk)
    (Multiset.map_congr rfl fun k hk =>
      Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.1 hk))

/-- **A family of variations from coefficients.** A disc that is smooth up to the edges,
converges exponentially at the ends, and whose points are the roots of the coefficients of a
moving family in a chart and constants has a family of variations, when on the edges the moving
points and the constants are on their curves. -/
theorem exists_isVariationFamily (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    (C : DiscChart S) {I : Finset (Fin d)} (hn : I.card = n) {e : ℂ → Fin n → ℂ}
    {de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)} {Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ}
    (hfam : IsMovingFamily I e de Λ) {c : Fin d → S} (hc : InjOn c ↑Iᶜ)
    (hout : ∀ k ∉ I, c k ∉ C.param '' closedBall 0 1) {perm : Equiv.Perm (Fin d)}
    (hcmem : ∀ k ∉ I, c k ∈ range (ca k) ∧ c k ∈ range (cb (perm k)))
    (hedge : ∀ ζ : ℂ, ζ.re = 0 ∨ ζ.re = 1 → ∃ r : Fin d → ℂ, InjOn r I ∧
      (monicPolynomial (e ζ)).roots = I.val.map r ∧
      ∀ k ∈ I, ∀ᶠ p in 𝓝 (ζ, r k), p.2 ∈ (monicPolynomial (e p.1)).roots → ‖p.2‖ ≤ 1 →
        (p.1.re = 0 → C.param p.2 ∈ range (cb (perm k))) ∧
          (p.1.re = 1 → C.param p.2 ∈ range (ca k)))
    {rx ry : Fin d → ℂ} (hrx : ∀ k ∈ I, ‖rx k‖ ≤ 1) (hrxi : InjOn rx I)
    (hx : mk (I.piecewise (C.param ∘ rx) c) = x) (hry : ∀ k ∈ I, ‖ry k‖ ≤ 1) (hryi : InjOn ry I)
    (hy : mk (I.piecewise (C.param ∘ ry) c) = y)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hpts : ∀ q ∈ strip, points (stripForm u q) =
      (monicPolynomial (e (planePoint q))).roots.map C.param + Iᶜ.val.map c)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d,
      IsVariationFamily (torus (range ∘ ca)) (torus (range ∘ cb)) x y u W := by
  classical
  have hdir : ∀ k, ∃ (θ : ℝ) (τ : ℂ), k ∉ I → θ ∈ Icc (0 : ℝ) π ∧ τ ≠ 0 ∧ ∀ s : ℝ,
      (∃ γ : ℝ → S, γ 0 = c k ∧ (∀ ε, γ ε ∈ range (cb (perm k))) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
        HasDerivAt (fun ε => chartAt ℂ (c k) (γ ε)) ((s : ℂ) * τ) 0) ∧
      ∃ γ : ℝ → S, γ 0 = c k ∧ (∀ ε, γ ε ∈ range (ca k)) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧
        HasDerivAt (fun ε => chartAt ℂ (c k) (γ ε))
          ((s : ℂ) * (cexp (Complex.I * θ) * τ)) 0 := by
    intro k
    by_cases hk : k ∈ I
    · exact ⟨0, 0, fun h => absurd hk h⟩
    obtain ⟨⟨sa, hsa⟩, sb, hsb⟩ := hcmem k hk
    obtain ⟨τ, hτ, hb⟩ := exists_tangent_curve (hcb.contMDiff (perm k))
      (hcb.velocity_ne_zero _ sb) (IsManifold.chart_mem_maximalAtlas (c k))
      (by rw [hsb]; exact mem_chart_source ℂ (c k))
    obtain ⟨α, hα, ha⟩ := exists_tangent_curve (hca.contMDiff k) (hca.velocity_ne_zero _ sa)
      (IsManifold.chart_mem_maximalAtlas (c k)) (by rw [hsa]; exact mem_chart_source ℂ (c k))
    obtain ⟨θ, hθ, σ, hσ⟩ := exists_angle hα hτ
    refine ⟨θ, τ, fun _ => ⟨hθ, hτ, fun s => ⟨?_, ?_⟩⟩⟩
    · obtain ⟨γ, h0, h1, h2, h3⟩ := hb s
      exact ⟨γ, h0.trans hsb, h1, h2, h3⟩
    · obtain ⟨γ, h0, h1, h2, h3⟩ := ha (s * σ)
      exact ⟨γ, h0.trans hsa, h1, h2, h3.congr_deriv (by rw [hσ]; push_cast; ring)⟩
  choose θ τ hdir using hdir
  have hcard : ∀ (ζ : ℂ) (z : Fin d → ℂ),
      Multiset.card ((monicPolynomial (e ζ + de ζ z)).roots.map C.param +
        Iᶜ.val.map fun l => variationSlot c θ τ ζ l (z l)) = d := fun ζ z => by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, card_roots_monicPolynomial,
      Finset.card_val, Finset.card_compl, Fintype.card_fin]
    have := I.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  set W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d := fun ζ z => ⟨_, hcard ζ z⟩
  have h : IsModelVariation C I c e de Λ θ τ u W :=
    { family := hfam
      injOn := hc
      notMem := hout
      tau_ne := fun k hk => (hdir k hk).2.1
      points_family := fun ζ z => rfl
      points_disc := hpts }
  have hu := TR.contMDiffOn_stripForm_of_smooth hsm
  have hθ : ∀ k ∉ I, θ k ∈ Icc (0 : ℝ) π := fun k hk => (hdir k hk).1
  have hpl : ∀ ζ : ℂ, planePoint (ζ.re, ζ.im) = ζ := fun ζ => Complex.re_add_im ζ
  refine ⟨W, ?_⟩
  refine
    { holomorphic := fun ζ hζ => h.contMDiffAt hζ
      value := fun ζ hζ => ?_
      injective := fun ζ hζ => h.injective_flatDeriv hζ
      edge := fun q hq hq' => h.exists_edge hu hedge (fun k hk => (hdir k hk).2.2) hq hq'
      end_top := ?_
      end_bottom := ?_ }
  · have := h.apply_zero (q := (ζ.re, ζ.im)) ⟨Ioo_subset_Icc_self hζ, trivial⟩
    rwa [hpl] at this
  · obtain ⟨ht, B, hB⟩ := exists_bound_top hends
    obtain ⟨K, hK⟩ := h.exists_end_bound hu hθ hry hryi hy inf_le_right ht hB
    rw [eventually_inf_principal, eventually_comap, eventually_atTop] at hK
    obtain ⟨R, hR⟩ := hK
    exact ⟨R, K, fun q hq hqR => hR q.2 hqR q rfl hq⟩
  · obtain ⟨ht, B, hB⟩ := exists_bound_bottom hends
    obtain ⟨K, hK⟩ := h.exists_end_bound hu hθ hrx hrxi hx inf_le_right ht hB
    rw [eventually_inf_principal, eventually_comap, eventually_atBot] at hK
    obtain ⟨R, hR⟩ := hK
    exact ⟨R, K, fun q hq hqR => hR q.2 hqR q rfl hq⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace S] in
/-- A point on two members of a pairwise disjoint family shows that they are one member. -/
theorem eq_of_mem_of_mem {a : Fin d → Set S} (hd : Pairwise (Function.onFun Disjoint a)) {p : S}
    {i j : Fin d} (hi : p ∈ a i) (hj : p ∈ a j) : i = j :=
  by_contra fun h => Set.disjoint_left.1 (hd h) hi hj

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The constant points of a tuple in two tori with given points on given curves. -/
theorem exists_constants {a b : Fin d → Set S} (hda : Pairwise (Function.onFun Disjoint a))
    (hdb : Pairwise (Function.onFun Disjoint b)) (hxa : x ∈ torus a) (hxb : x ∈ torus b)
    {I : Finset (Fin d)} {p : Fin d → S} {j : Fin d → Fin d}
    (hp : ∀ k ∈ I, p k ∈ a k ∧ p k ∈ b (j k)) {R : Multiset S}
    (hx : points x = I.val.map p + R) :
    ∃ (c : Fin d → S) (perm : Equiv.Perm (Fin d)), InjOn c ↑Iᶜ ∧ R = Iᶜ.val.map c ∧
      (∀ k ∉ I, c k ∈ a k ∧ c k ∈ b (perm k)) ∧ ∀ k ∈ I, perm k = j k := by
  obtain ⟨pa, hpa, rfl⟩ := hxa
  obtain ⟨pb, hpb, he⟩ := hxb
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff pa pb).1 he.symm
  have hb : ∀ k, pa k ∈ b (σ.symm k) := fun k => by simpa using hpb (σ.symm k)
  have hI : ∀ k ∈ I, pa k = p k := fun k hk => by
    obtain ⟨l, hl⟩ := mem_points_mk.1 (hx ▸ Multiset.mem_add.2 (Or.inl
      (Multiset.mem_map_of_mem p hk)) : p k ∈ points (mk pa))
    rw [← hl, eq_of_mem_of_mem hda (hpa l) (hl ▸ (hp k hk).1)]
  refine ⟨pa, σ.symm, fun k _ l _ h => eq_of_mem_of_mem hda (hpa k) (h ▸ hpa l), ?_,
    fun k _ => ⟨hpa k, hb k⟩,
    fun k hk => eq_of_mem_of_mem hdb (hb k) ((hI k hk).symm ▸ (hp k hk).2)⟩
  rw [points_mk_split pa I, Multiset.map_congr rfl hI] at hx
  exact (add_left_cancel hx).symm

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points of a disc read on the strip. -/
theorem stripForm_eq_apply (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {q : ℝ × ℝ}
    (hq : q ∈ strip) :
    ∃ h : stripMap (planePoint q) ∈ closedBall (0 : ℂ) 1,
      stripForm u q = u ⟨stripMap (planePoint q), h⟩ := by
  have h : stripMap (planePoint q) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (norm_stripMap_le (by simpa [planePoint] using hq.1.1) (by simpa [planePoint] using hq.1.2))
  exact ⟨h, dif_pos h⟩

/-- **The disc of a bigon has a family of variations.** -/
theorem exists_isVariationFamily_bigon (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    (M : BigonModel (range ∘ ca) (range ∘ cb) x y) {g : ℂ → ℂ} (hg : IsDiscMap M.φ₀ M.φ₁ g)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1, points (u z) = M.chart.param (g z) ::ₘ M.rest)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d,
      IsVariationFamily (torus (range ∘ ca)) (torus (range ∘ cb)) x y u W := by
  classical
  obtain ⟨a, c₀, ha, hc₀, hP, -⟩ := hg.exists_eq_stripAutomorphism M.lt M.lt'
  obtain ⟨de, Λ, hfam⟩ := exists_isMovingFamily_bigon M.i ha hc₀
  obtain ⟨c, perm, hc, hR, hcmem, hperm⟩ := exists_constants (x := x) hca.disjoint hcb.disjoint
    M.mem_torus M.mem_torus' (I := {M.i}) (p := fun _ => M.chart.param (circlePoint M.φ₀))
    (j := fun _ => M.j) (fun k hk => by
      rw [Finset.mem_singleton.1 hk]
      exact ⟨M.side _ ⟨_, left_mem_Icc.2 M.lt.le, rfl⟩,
        M.side' _ ⟨_, right_mem_Icc.2 M.lt'.le, circlePoint_add_two_pi _⟩⟩)
    (R := M.rest) (by rw [M.points_eq]; rfl)
  refine exists_isVariationFamily hca hcb M.chart (Finset.card_singleton M.i) hfam hc
    (fun k hk => M.rest_notMem _ (hR ▸ Multiset.mem_map_of_mem c (Finset.mem_compl.2 hk)))
    hcmem (fun ζ hζ => ⟨fun _ => stripAutomorphism a c₀ ζ,
      by rw [Finset.coe_singleton]; exact injOn_singleton _ _,
      by rw [roots_monicPolynomial_one]; rfl, fun k hk => ?_⟩)
    (rx := fun _ => circlePoint M.φ₀) (fun _ _ => (norm_circlePoint _).le)
    (by rw [Finset.coe_singleton]; exact injOn_singleton _ _) ?_
    (ry := fun _ => circlePoint M.φ₁) (fun _ _ => (norm_circlePoint _).le)
    (by rw [Finset.coe_singleton]; exact injOn_singleton _ _) ?_
    (fun q hq => ?_) hsm hends
  · refine Eventually.of_forall fun p hp _ => ?_
    rw [roots_monicPolynomial_one, Multiset.mem_singleton] at hp
    rw [hperm k hk, Finset.mem_singleton.1 hk, hp]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rw [← hP p.1 h0.ge (h0.le.trans zero_le_one)]
      exact M.side' _ (hg.left _ (norm_stripMap_of_re_eq_zero h0)
        (re_stripMap_neg_of_re_eq_zero h0).le)
    · rw [← hP p.1 (h1.symm ▸ zero_le_one) h1.le]
      exact M.side _ (hg.right _ (norm_stripMap_of_re_eq_one h1)
        (re_stripMap_pos_of_re_eq_one h1).le)
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, M.points_eq, ← hR]
    rfl
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, M.points_eq', ← hR]
    rfl
  · obtain ⟨h, he⟩ := stripForm_eq_apply u hq
    rw [he, hu, roots_monicPolynomial_one, ← hR,
      hP (planePoint q) (by simpa [planePoint] using hq.1.1) (by simpa [planePoint] using hq.1.2)]
    rfl

/-- **The disc of a square has a family of variations.** -/
theorem exists_isVariationFamily_square (hca : IsCurveFamily ca) (hcb : IsCurveFamily cb)
    (M : SquareModel (range ∘ ca) (range ∘ cb) x y) {s p : ℂ → ℂ}
    (hsp : M.corners.IsPairMap s p)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ∀ ζ η : ℂ, ζ + η = s z → ζ * η = p z →
      points (u z) = M.chart.param ζ ::ₘ M.chart.param η ::ₘ M.rest)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) :
    ∃ W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d,
      IsVariationFamily (torus (range ∘ ca)) (torus (range ∘ cb)) x y u W := by
  classical
  obtain ⟨C, K, hxa, hxb, R, hR₀, hx, hy, i, j, k, l, hij, hkl, hai, haj, hbk, hbl, _, _, _, _⟩ := M
  obtain ⟨a, c₀, ha, hc₀, hP, htop⟩ :=
    hsp.isDiscMap.exists_eq_stripAutomorphism K.prod_lt.1 K.prod_lt.2
  obtain ⟨de, Λ, hfam⟩ := exists_isMovingFamily_square K i j ha hc₀ htop
  have hI : ({i, j} : Finset (Fin d)).val = i ::ₘ {j} := by simp [hij]
  -- the pairs of values on the two indices
  have hpair : ∀ (r₁ r₂ : ℂ), (∀ k ∈ ({i, j} : Finset (Fin d)), ‖(if k = i then r₁ else r₂)‖ ≤ 1) ↔
      ‖r₁‖ ≤ 1 ∧ ‖r₂‖ ≤ 1 := fun r₁ r₂ => by simp [hij.symm]
  have hmap : ∀ (r₁ r₂ : ℂ),
      ({i, j} : Finset (Fin d)).val.map (fun k => if k = i then r₁ else r₂) = r₁ ::ₘ {r₂} :=
    fun r₁ r₂ => by rw [hI]; simp [hij.symm]
  have hinj : ∀ (r₁ r₂ : ℂ), r₁ ≠ r₂ →
      InjOn (fun k => if k = i then r₁ else r₂) ↑({i, j} : Finset (Fin d)) := fun r₁ r₂ h => by
    intro m hm m' hm' he
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm hm'
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;>
      simp [hij.symm, h, h.symm] at he ⊢
  have hcp : ∀ t, ‖circlePoint t‖ ≤ 1 := fun t => (norm_circlePoint t).le
  have hne : ∀ ζ ∈ arc K.θ₀ K.θ₁, ∀ η ∈ arc K.θ₂ K.θ₃, ζ ≠ η := fun ζ hζ η hη he =>
    hij (eq_of_mem_of_mem hca.disjoint (hai ζ hζ) (he ▸ haj η hη))
  obtain ⟨c, perm, hc, hR, hcmem, hperm⟩ := exists_constants (x := x) hca.disjoint hcb.disjoint
    hxa hxb (I := {i, j})
    (p := fun m => C.param (if m = i then circlePoint K.θ₀ else circlePoint K.θ₂))
    (j := fun m => if m = i then l else k) (fun m hm => by
      rcases Finset.mem_insert.1 hm with rfl | hm
      · simp only [↓reduceIte]
        exact ⟨hai _ ⟨_, left_mem_Icc.2 K.h01.le, rfl⟩,
          hbl _ ⟨_, right_mem_Icc.2 K.h30.le, circlePoint_add_two_pi _⟩⟩
      · rw [Finset.mem_singleton.1 hm]
        simp only [hij.symm, ↓reduceIte]
        exact ⟨haj _ ⟨_, left_mem_Icc.2 K.h23.le, rfl⟩,
          hbk _ ⟨_, right_mem_Icc.2 K.h12.le, rfl⟩⟩)
    (R := R) (by rw [hx, hI]; simp [hij.symm])
  have hperm' : perm i = l ∧ perm j = k :=
    ⟨(hperm i (by simp)).trans (if_pos rfl), (hperm j (by simp)).trans (if_neg hij.symm)⟩
  -- the roots of the coefficients
  have hroots : ∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 → ∀ r₁ r₂ : ℂ, s (stripMap ζ) = r₁ + r₂ →
      p (stripMap ζ) = r₁ * r₂ → (monicPolynomial ![stripAutomorphism a c₀ ζ,
        -(K.center + conj K.center * stripAutomorphism a c₀ ζ)]).roots = r₁ ::ₘ {r₂} := by
    intro ζ hζ r₁ r₂ hs hm
    rw [← hP ζ hζ.1 hζ.2, ← hsp.sum_eq _ (mem_closedBall_zero_iff.2 (norm_stripMap_le hζ.1 hζ.2)),
      hs, hm, roots_monicPolynomial_two]
  refine exists_isVariationFamily hca hcb C (Finset.card_pair hij) hfam hc
    (fun m hm => hR₀ _ (hR ▸ Multiset.mem_map_of_mem c (Finset.mem_compl.2 hm)))
    hcmem ?_ (rx := fun m => if m = i then circlePoint K.θ₀ else circlePoint K.θ₂)
    ((hpair _ _).2 ⟨hcp _, hcp _⟩) (hinj _ _ (hne _ ⟨_, left_mem_Icc.2 K.h01.le, rfl⟩ _
      ⟨_, left_mem_Icc.2 K.h23.le, rfl⟩)) ?_
    (ry := fun m => if m = i then circlePoint K.θ₁ else circlePoint K.θ₃)
    ((hpair _ _).2 ⟨hcp _, hcp _⟩) (hinj _ _ (hne _ ⟨_, right_mem_Icc.2 K.h01.le, rfl⟩ _
      ⟨_, right_mem_Icc.2 K.h23.le, rfl⟩)) ?_ (fun q hq => ?_) hsm hends
  · have hclosed : ∀ u v : ℝ, IsClosed (arc u v) := fun u v =>
      (isCompact_Icc.image continuous_circlePoint).isClosed
    rintro ζ (hζ | hζ)
    · have hr := norm_stripMap_of_re_eq_zero hζ
      obtain ⟨r₁, hr₁, r₂, hr₂, hs, hm⟩ := hsp.left _ hr (re_stripMap_neg_of_re_eq_zero hζ).le
      have hne' : ∀ ζ ∈ arc K.θ₁ K.θ₂, ∀ η ∈ arc K.θ₃ (K.θ₀ + 2 * π), ζ ≠ η := fun ζ hζ η hη he =>
        hkl (eq_of_mem_of_mem hcb.disjoint (hbk ζ hζ) (he ▸ hbl η hη))
      refine ⟨fun m => if m = i then r₂ else r₁, hinj _ _ (hne' _ hr₁ _ hr₂).symm,
        by rw [hmap, hroots ζ (by simp [hζ]) r₂ r₁ (hs.trans (add_comm _ _))
          (hm.trans (mul_comm _ _))], fun m hm' => ?_⟩
      have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (ζ, if m = i then r₂ else r₁), w.1.re ≠ 1 :=
        (Complex.continuous_re.comp continuous_fst).continuousAt.eventually_ne (by simp [hζ])
      have key : ∀ w : ℂ × ℂ, w.1.re = 0 → w.2 ∈ (monicPolynomial ![stripAutomorphism a c₀ w.1,
          -(K.center + conj K.center * stripAutomorphism a c₀ w.1)]).roots →
          w.2 ∈ arc K.θ₁ K.θ₂ ∨ w.2 ∈ arc K.θ₃ (K.θ₀ + 2 * π) := by
        intro w h0 hw
        obtain ⟨t₁, ht₁, t₂, ht₂, hs', hm''⟩ := hsp.left _ (norm_stripMap_of_re_eq_zero h0)
          (re_stripMap_neg_of_re_eq_zero h0).le
        rw [hroots w.1 (by simp [h0]) t₁ t₂ hs' hm'', Multiset.mem_cons,
          Multiset.mem_singleton] at hw
        rcases hw with hw | hw
        exacts [Or.inl (hw.symm ▸ ht₁), Or.inr (hw.symm ▸ ht₂)]
      rcases Finset.mem_insert.1 hm' with rfl | hm'
      · rw [hperm'.1]
        simp only [↓reduceIte] at h1 ⊢
        filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds
          ((hclosed K.θ₁ K.θ₂).isOpen_compl.mem_nhds fun h => hne' _ h _ hr₂ rfl)]
          with w hw1 hw2 hw _
        exact ⟨fun h0 => hbl _ ((key w h0 hw).resolve_left hw2), fun h => absurd h hw1⟩
      · obtain rfl := Finset.mem_singleton.1 hm'
        rw [hperm'.2]
        simp only [hij.symm, ↓reduceIte] at h1 ⊢
        filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds
          ((hclosed K.θ₃ (K.θ₀ + 2 * π)).isOpen_compl.mem_nhds fun h => hne' _ hr₁ _ h rfl)]
          with w hw1 hw2 hw _
        exact ⟨fun h0 => hbk _ ((key w h0 hw).resolve_right hw2), fun h => absurd h hw1⟩
    · have hr := norm_stripMap_of_re_eq_one hζ
      obtain ⟨r₁, hr₁, r₂, hr₂, hs, hm⟩ := hsp.right _ hr (re_stripMap_pos_of_re_eq_one hζ).le
      refine ⟨fun m => if m = i then r₁ else r₂, hinj _ _ (hne _ hr₁ _ hr₂),
        by rw [hmap, hroots ζ (by simp [hζ]) r₁ r₂ hs hm], fun m hm' => ?_⟩
      have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (ζ, if m = i then r₁ else r₂), w.1.re ≠ 0 :=
        (Complex.continuous_re.comp continuous_fst).continuousAt.eventually_ne (by simp [hζ])
      have key : ∀ w : ℂ × ℂ, w.1.re = 1 → w.2 ∈ (monicPolynomial ![stripAutomorphism a c₀ w.1,
          -(K.center + conj K.center * stripAutomorphism a c₀ w.1)]).roots →
          w.2 ∈ arc K.θ₀ K.θ₁ ∨ w.2 ∈ arc K.θ₂ K.θ₃ := by
        intro w h0 hw
        obtain ⟨t₁, ht₁, t₂, ht₂, hs', hm''⟩ := hsp.right _ (norm_stripMap_of_re_eq_one h0)
          (re_stripMap_pos_of_re_eq_one h0).le
        rw [hroots w.1 (by simp [h0]) t₁ t₂ hs' hm'', Multiset.mem_cons,
          Multiset.mem_singleton] at hw
        rcases hw with hw | hw
        exacts [Or.inl (hw.symm ▸ ht₁), Or.inr (hw.symm ▸ ht₂)]
      rcases Finset.mem_insert.1 hm' with rfl | hm'
      · simp only [↓reduceIte] at h1 ⊢
        filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds
          ((hclosed K.θ₂ K.θ₃).isOpen_compl.mem_nhds fun h => hne _ hr₁ _ h rfl)]
          with w hw1 hw2 hw _
        exact ⟨fun h => absurd h hw1, fun h0 => hai _ ((key w h0 hw).resolve_right hw2)⟩
      · obtain rfl := Finset.mem_singleton.1 hm'
        simp only [hij.symm, ↓reduceIte] at h1 ⊢
        filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds
          ((hclosed K.θ₀ K.θ₁).isOpen_compl.mem_nhds fun h => hne _ h _ hr₂ rfl)]
          with w hw1 hw2 hw _
        exact ⟨fun h => absurd h hw1, fun h0 => haj _ ((key w h0 hw).resolve_left hw2)⟩
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, hx, ← hR, hmap]
    simp
  · apply SymmetricProductSpace.ext
    rw [points_mk_piecewise, hy, ← hR, hmap]
    simp
  · obtain ⟨h, he⟩ := stripForm_eq_apply u hq
    have hq1 : (planePoint q).re ∈ Icc (0 : ℝ) 1 := by simpa [planePoint] using hq.1
    obtain ⟨ζ, η, -, -, hs, hm, -⟩ := K.exists_add_mul_eq
      (hsp.isDiscMap.norm_le K.prod_lt.1 K.prod_lt.2 (norm_stripMap_le hq1.1 hq1.2))
    rw [he, hu ⟨_, h⟩ ζ η (hs.trans (hsp.sum_eq _ h).symm) hm, ← hR,
      hroots _ hq1 ζ η ((hsp.sum_eq _ h).trans hs.symm) hm.symm]
    simp

end NICE

end FloerAnalysis
