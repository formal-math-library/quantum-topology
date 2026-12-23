/-
The rays at the centres of a starred network.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Coned
import Canon.Lemmas.DefectTQFT.FRS.Net.Bend
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.RadialSqueeze

/-!
# The rays of a starred network

The outer coupons and the discs of the insertions of a starred network come with discs in which
the network runs along rays outside a core; at an edge these are bent into a line at the centre.

## Main definitions

* `DefectTQFT.FRS.Network.Centre N W`: the indices of the discs.
* `DefectTQFT.FRS.Network.centreDisc U`: the discs.
* `DefectTQFT.FRS.Network.RayData N U`: the rays.

## Main results

* `DefectTQFT.FRS.Network.exists_rayData`: they exist.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A ray of nonnegative radius, read by the distance. -/
theorem Disc.exists_ray_iff {V : Disc X} {n : ℕ} (t : Fin n → ℝ) (x : X) :
    (∃ j ρ, V.coord x = polar V.centre ρ (t j) ∧ 0 ≤ ρ) ↔
      ∃ j, V.coord x = polar V.centre (dist (V.coord x) V.centre) (t j) :=
  ⟨fun ⟨j, ρ, e, hρ⟩ => ⟨j, by rw [e, Net.dist_polar, abs_of_nonneg hρ]⟩,
    fun ⟨j, e⟩ => ⟨j, _, e, dist_nonneg⟩⟩

end DefectTQFT.Net

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The outer coupons and the bulk insertions. -/
abbrev Centre (N : Network X) (W : X.Bulk → Net.Disc X.carrier) : Type :=
  {c // N.IsOuterCoupon W c} ⊕ X.Bulk

/-- The disc at a centre. -/
abbrev centreDisc {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
    (U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier) : N.Centre W → Net.Disc X.carrier :=
  Sum.elim U W

/-- Rays at all centres, outside cores which hold the coupons; straight save at edges, where they
are bent into a line. -/
structure RayData (N : Network X) {W : X.Bulk → Net.Disc X.carrier}
    (U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier) where
  /-- The radii of the cores. -/
  core : N.Centre W → ℝ
  /-- The numbers of rays. -/
  count : N.Centre W → ℕ
  /-- The angles of the rays by the radius. -/
  angle : ∀ i, Fin (count i) → ℝ → ℝ
  hasRays : ∀ i, N.HasRays (centreDisc U i) (core i) (angle i)
  inside : ∀ i c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ (centreDisc U i).carrier →
    dist ((centreDisc U i).coord (N.plaque c q)) (centreDisc U i).centre < core i
  constant : ∀ i, (∀ c, i = Sum.inl c → N.kind c.1 ≠ .edge) →
    ∀ j ρ, angle i j ρ = angle i j (core i)
  square : ∀ c, ∃ a : ℝ, 0 < a ∧ a * 2 < core (Sum.inl c) ∧
    (∀ x, x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare ↔ x ∈ (U c).chart.source ∧
      Net.maxAbs ((U c).coord x - (U c).centre) ≤ a) ∧
    ∀ x ∈ (U c).carrier, x ∉ N.plaque c.1 '' RibbonGraphB.unitSquare →
      (x ∈ N.trace ↔ ∃ j, (U c).coord x = Net.polar (U c).centre
        (dist ((U c).coord x) (U c).centre) (angle (Sum.inl c) j (core (Sum.inl c))))
  bent : ∀ c, N.kind c.1 = .edge → ∃ d β : ℝ, β ∈ Ioo (0 : ℝ) Real.pi ∧ ∀ w : Net.Plane,
    (∃ j, w = ‖w‖ • Net.dir (angle (Sum.inl c) j ‖w‖)) ↔
      ⟪w, Net.dir d⟫ = ‖w‖ * Real.cos (Net.bentAngle β (core (Sum.inl c)) ‖w‖)

variable {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier}

/-- The rays at an outer coupon. -/
theorem exists_rays_coupon (hstar : N.IsStarred W U depth proj)
    (c : {c // N.IsOuterCoupon W c}) :
    ∃ (R a : ℝ) (n : ℕ) (θ : Fin n → ℝ → ℝ), N.HasRays (U c) R θ ∧
      (∀ c', ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c' q ∈ (U c).carrier →
        dist ((U c).coord (N.plaque c' q)) (U c).centre < R) ∧
      (N.kind c.1 ≠ .edge → ∀ j ρ, θ j ρ = θ j R) ∧
      (0 < a ∧ a * 2 < R ∧
        (∀ x, x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare ↔ x ∈ (U c).chart.source ∧
          Net.maxAbs ((U c).coord x - (U c).centre) ≤ a) ∧
        ∀ x ∈ (U c).carrier, x ∉ N.plaque c.1 '' RibbonGraphB.unitSquare →
          (x ∈ N.trace ↔ ∃ j, (U c).coord x = Net.polar (U c).centre
            (dist ((U c).coord x) (U c).centre) (θ j R))) ∧
      (N.kind c.1 = .edge → ∃ d β : ℝ, β ∈ Ioo (0 : ℝ) Real.pi ∧ ∀ w : Net.Plane,
        (∃ j, w = ‖w‖ • Net.dir (θ j ‖w‖)) ↔
          ⟪w, Net.dir d⟫ = ‖w‖ * Real.cos (Net.bentAngle β R ‖w‖)) := by
  have hs := hstar.star c
  obtain ⟨a, ha, ha2, hsq⟩ := hs.square
  obtain ⟨n, t, hn, hedge, hinj, hrays⟩ := hs.rays
  set R := (a * 2 + (U c).radius) / 2 with hR
  have hR1 : a * 2 < R := by rw [hR]; linarith
  have hR2 : R < (U c).radius := by rw [hR]; linarith
  have hR0 : 0 < R := by linarith
  have hsq' : ∀ x, x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare ↔ x ∈ (U c).chart.source ∧
      Net.maxAbs ((U c).coord x - (U c).centre) ≤ a := fun x => by
    rw [hsq x]
    simp [Net.maxAbs, Fin.forall_fin_two]
  have hdist : ∀ x ∈ N.plaque c.1 '' RibbonGraphB.unitSquare,
      dist ((U c).coord x) (U c).centre < R := fun x hx => by
    rw [dist_eq_norm]
    linarith [Net.norm_le_two_mul_maxAbs ((U c).coord x - (U c).centre), ((hsq' x).1 hx).2]
  have hinside : ∀ c', ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c' q ∈ (U c).carrier →
      dist ((U c).coord (N.plaque c' q)) (U c).centre < R := fun c' q hq hm => by
    rcases eq_or_ne c' c.1 with rfl | hne
    · exact hdist _ (mem_image_of_mem _ hq)
    · exact absurd hm (disjoint_left.1 (hs.only c' hne) (mem_image_of_mem _ hq))
  have hint := Net.Disc.radius_lt_centre hs.interior
  -- the rays may be named anew
  have key : ∀ (m : ℕ) (θ : Fin m → ℝ → ℝ), 0 < m → (∀ j, ContDiff ℝ ∞ (θ j)) →
      (∀ ρ, Function.Injective fun j => Net.dir (θ j ρ)) →
      (∀ j ρ, R ≤ ρ → θ j ρ = θ j R) →
      (∀ s, (∃ j, Net.dir (θ j R) = Net.dir s) ↔ ∃ j, Net.dir (t j) = Net.dir s) →
      N.HasRays (U c) R θ ∧ ∀ x ∈ (U c).carrier, x ∉ N.plaque c.1 '' RibbonGraphB.unitSquare →
        (x ∈ N.trace ↔ ∃ j, (U c).coord x = Net.polar (U c).centre
          (dist ((U c).coord x) (U c).centre) (θ j R)) := by
    intro m θ hm hθs hsep hconst hsame
    have htr : ∀ x ∈ (U c).carrier, x ∉ N.plaque c.1 '' RibbonGraphB.unitSquare →
        (x ∈ N.trace ↔ ∃ j, (U c).coord x = Net.polar (U c).centre
          (dist ((U c).coord x) (U c).centre) (θ j R)) := fun x hx hxs => by
      rw [hrays x hx hxs, Net.Disc.exists_ray_iff]
      constructor
      · rintro ⟨j, e⟩
        obtain ⟨j', ej⟩ := (hsame (t j)).2 ⟨j, rfl⟩
        exact ⟨j', e.trans (by simp only [Net.polar, ej])⟩
      · rintro ⟨j, e⟩
        obtain ⟨j', ej⟩ := (hsame (θ j R)).1 ⟨j, rfl⟩
        exact ⟨j', e.trans (by simp only [Net.polar, ej])⟩
    exact ⟨⟨hm, hR0, hR2, hint, hθs, hsep, hconst,
      fun x hx hd => htr x hx fun hp => absurd (hdist x hp) (not_lt.2 hd)⟩, htr⟩
  by_cases he : N.kind c.1 = .edge
  · obtain rfl := hedge he
    obtain ⟨d, β, hβ0, hβπ, hd0, hd1⟩ := Net.exists_bisector (t := t 0) (t' := t 1)
      fun h => absurd (hinj h) (by decide)
    obtain ⟨hrays', htr⟩ := key 2 (Net.bentPair d β R) two_pos
      (fun j => by
        fin_cases j
        · exact contDiff_const.sub Net.contDiff_bentAngle
        · exact contDiff_const.add Net.contDiff_bentAngle)
      (Net.separated_bentPair d ⟨hβ0, hβπ⟩)
      (fun j ρ hρ => by
        fin_cases j <;> simp [Net.bentPair, Net.bentAngle_of_le hR0 hρ,
          Net.bentAngle_of_le hR0 le_rfl])
      (fun s => by simp [Fin.exists_fin_two,
         Net.bentPair, Net.bentAngle_of_le hR0 le_rfl, hd0, hd1])
    refine ⟨R, a, 2, _, hrays', hinside, fun h => absurd he h, ⟨ha, hR1, hsq', htr⟩,
      fun _ => ⟨d, β, ⟨hβ0, hβπ⟩, fun w => ?_⟩⟩
    rw [Net.inner_eq_iff]
    simp [Fin.exists_fin_two, Net.bentPair]
  · obtain ⟨hrays', htr⟩ := key n (fun j _ => t j) hn (fun j => contDiff_const) (fun _ => hinj)
      (fun _ _ _ => rfl) fun s => Iff.rfl
    exact ⟨R, a, n, _, hrays', hinside, fun _ _ _ => rfl, ⟨ha, hR1, hsq', htr⟩,
      fun h => absurd h he⟩

/-- **Rays at all centres.** -/
theorem exists_rayData (hN : N.IsSettled D depth proj W) (hW : IsInsertionDiscs W)
    (hstar : N.IsStarred W U depth proj) : Nonempty (RayData N U) := by
  choose R a n θ hrays hin hconst hsq hbent using exists_rays_coupon hstar
  choose Rb t hb0 hbR hinj htr hins hord using hN.exits
  refine ⟨⟨Sum.elim R Rb, Sum.elim n fun _ => 2,
    fun i => match i with | .inl c => θ c | .inr b => fun j _ => t b j,
    ?_, ?_, ?_, fun c => ⟨a c, hsq c⟩, hbent⟩⟩
  · rintro (c | b)
    · exact hrays c
    · exact ⟨two_pos, hb0 b, hbR b, Net.Disc.radius_lt_centre (hW.interior b),
        fun j => contDiff_const,
        fun _ => hinj b, fun _ _ _ => rfl,
        fun x hx hd => (htr b x hx hd).trans (Net.Disc.exists_ray_iff (t b) x)⟩
  · rintro (c | b)
    exacts [hin c, hins b]
  · rintro (c | b) h
    exacts [hconst c (h c rfl), fun _ _ => rfl]

end DefectTQFT.FRS.Network

end
