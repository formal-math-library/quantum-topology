/-
The dual graph of a triangulated bordism exists.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Ribbons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualShape

/-!
# The dual graph exists

The ribbons and coupons of the dual graph, read in space, satisfy at every point the conditions
of a dual graph, and their colours are those of a choice of a tetrahedron around every edge.

## Main results

* `FieldTheoryResults.Orbifold.Dual.isDualPoint_leg`: the conditions at a point of a leg.
* `FieldTheoryResults.Orbifold.Dual.exists_isDualGraph`: every triangulated bordism has a dual graph.
-/

open Set Filter Function RibbonGraphB BordismB Manifold AbstractSimplicialComplex DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Dual

section Point

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- The coordinates at the vertices of a tetrahedron are the four of its own. -/
theorem tetraCoord_eq {s : t.toTriangulation.Simplex 3} {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex s.1) :
    tetraCoord t s x = bary (cellCoord t.toTriangulation s x) :=
  (bary_cellCoord hx).symm

/-- The points of the squares across a tetrahedron. -/
def couponPoints (Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k))
    (s : t.toTriangulation.Simplex 3) : Set W.carrier :=
  {y | ∃ c, orbifoldTet t c = s ∧ y ∈ (Q c).square '' unitSquare}

/-- The framed curve `A` satisfies inside the bordism the conditions on the ribbon of the triangle
`f` in a dual graph with the squares `Q` as coupons. -/
def IsDualCurve (Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k))
    (f : t.toTriangulation.Simplex 2) (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, (A u).1 ∈ (𝓡∂ (2 + 1)).interior W.carrier → IsDualPoint t f (A u).1
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ)) (A u).2
    ((fun w => (A w).1) '' {w | w ∈ Icc 0 1 ∧ (A w).1 ∈ (𝓡∂ (2 + 1)).interior W.carrier})
    (couponPoints Q)

/-- The conditions remain with more points on the ribbon and fewer on the coupons. -/
theorem isDualPoint_mono {f : t.toTriangulation.Simplex 2} {x : W.carrier}
    {v n : TangentSpace (𝓡∂ (2 + 1)) x} {A A' : Set W.carrier}
    {K K' : t.toTriangulation.Simplex 3 → Set W.carrier} (h : IsDualPoint t f x v n A K)
    (hA : A ⊆ A') (hK : ∀ s, K' s ⊆ K s) : IsDualPoint t f x v n A' K' := by
  refine ⟨h.1, h.2.1, fun s i hi hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 s i hi hx
  exact ⟨h1.mono (principal_mono.2 (inter_subset_inter_left _ hA)), h2, fun y hy => h3 y (hK s hy),
    fun hpos => ⟨(h4 hpos).1, fun ⟨s', hs'⟩ => (h4 hpos).2 ⟨s', hK s' hs'⟩⟩⟩

variable {P L : Fin (orbifoldSystem t).card × Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  (hP : IsDualGerms t P) (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a))

include hP hL

/-- The coordinates along a leg are positive at the vertices of its triangle. -/
theorem isInStar_leg (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsInStar (arcFace t a).1 (DefectTQFT.coordinates t.toTriangulation (L a v).1) := by
  intro w hw
  rcases hv.2.eq_or_lt with rfl | hv1
  · rw [leg_one_proj hP hL, coordinates_facePoint,
      if_pos (show w ∈ ((orbifoldTet t a.1).face a.2.rev).1 from hw)]
    norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, (orbifoldTet t a.1).vertex j = w := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using Finset.mem_of_mem_erase hw
    exact (hL a).mem v ⟨hv.1, hv1⟩ j

/-- **The conditions of a dual graph at a point of a leg**, in the tetrahedron of the leg. -/
theorem isDualPoint_leg (a : Fin (orbifoldSystem t).card × Fin 4) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (K : t.toTriangulation.Simplex 3 → Set W.carrier)
    (hK : ∀ s, ∀ y ∈ K s, ∃ k, orbifoldTet t k = s ∧ ∃ q ∈ unitSquare, y = (Q k).square q)
    {p : TangentBundle (𝓡∂ (2 + 1)) W.carrier} (hp : p = L a v)
    {v' : EuclideanSpace ℝ (Fin (2 + 1))}
    (hv' : v' = legRate t a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1)))) :
    let s := orbifoldTet t a.1
    IsTowardsFace (t.sign s) a.2.rev (tetraCoord t s p.1) (tetraDeriv t s p.1 v' a.2.rev) ∧
      (∀ y ∈ K s, IsBesideCoupon (tetraCoord t s p.1) (tetraCoord t s y) (p.1 = y)) ∧
      (IsInStar Finset.univ (tetraCoord t s p.1) →
        IsFramedBySheets (t.sign s) a.2.rev (∃ s', p.1 ∈ K s')
          (tetraDeriv t s p.1 v' 1, tetraDeriv t s p.1 v' 2, tetraDeriv t s p.1 v' 3)
          (tetraDeriv t s p.1 p.2 1, tetraDeriv t s p.1 p.2 2, tetraDeriv t s p.1 p.2 3)) := by
  subst hp hv'
  intro s
  set i := a.2.rev
  set x := (L a v).1
  have hx : x ∈ t.toTriangulation.simplex s.1 := leg_mem_simplex hP hL a hv
  set d := cellVelocity t.toTriangulation s (germVelocity (L a) 1 v)
  set f := cellVelocity t.toTriangulation s (L a v)
  have hk : cellVelocity t.toTriangulation s
      ⟨x, legRate t a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩ =
        legRate t a • d := cellVelocity_smul s x _ _
  have hsign : tetSign t a.1 * (-1) ^ (i : ℕ) * legRate t a < 0 := tetSign_mul_legRate_neg t a
  refine ⟨?_, ?_, fun _ => ?_⟩
  · rw [tetraCoord_eq hx]
    refine ⟨((hL a).quarter v hv).1, ((hL a).quarter v hv).2, ?_⟩
    have e := congrFun (rate_cellVelocity t.isOfClass s (p := ⟨x,
      legRate t a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩) hx) i
    rw [hk, map_smul, Pi.smul_apply, smul_eq_mul] at e
    refine lt_of_lt_of_eq (?_ : (0 : ℝ) < tetSign t a.1 * (-1) ^ (i : ℕ) * (legRate t a * rate d i))
      (congrArg _ e)
    rw [← mul_assoc]
    exact mul_pos_of_neg_of_neg hsign ((hL a).falls v hv)
  · intro y hy h1 h2
    obtain ⟨k, hks, q, hq, rfl⟩ := hK _ y hy
    obtain rfl : k = a.1 := (orbifoldTet t).injective hks
    have hys : (Q a.1).square q ∈ t.toTriangulation.simplex s.1 :=
      cellInterior_subset s ((Q a.1).mem_cellInterior q (unitSquare_subset_wideSquare hq))
    rw [tetraCoord_eq hx, tetraCoord_eq hys] at h1 h2
    simp only [bary_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Matrix.cons_val_succ] at h1 h2
    have hsh : shadow (cellCoord t.toTriangulation s x) =
        shadow (cellCoord t.toTriangulation s ((Q a.1).square q)) := by
      rw [shadow_apply, shadow_apply]
      exact Prod.ext h1 (show -_ - _ = -_ - _ by linarith)
    obtain ⟨rfl, rfl⟩ := (hL a).beside (tetSign_eq t a.1) hv hq hsh
    exact (hL a).stretch 0 ⟨le_rfl, by norm_num⟩
  · have hdet : ∀ b c : ℝ × ℝ × ℝ, det3 (legRate t a • d) b c = legRate t a * det3 d b c :=
      fun b c => by
      simp [det3]
      ring
    have hpos : ∀ c, (-1 : ℝ) ^ (i : ℕ) * det3 d (sheetRow i) c < 0 →
        0 < tetSign t a.1 * det3 (legRate t a • d) (sheetRow i) c := fun c hc => by
      have h2 : (-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by
        rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> rw [h] <;> norm_num
      calc 0 < tetSign t a.1 * (-1) ^ (i : ℕ) * legRate t a *
            ((-1) ^ (i : ℕ) * det3 d (sheetRow i) c) := mul_pos_of_neg_of_neg hsign hc
        _ = ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (i : ℕ)) *
            (tetSign t a.1 * (legRate t a * det3 d (sheetRow i) c)) := by ring
        _ = _ := by rw [h2, one_mul, hdet]
    let u' := cellVelocity t.toTriangulation s
      ⟨x, legRate t a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1)))⟩
    let row := lastThree (i.insertNth 0 ![1, -2, 1])
    suffices h : 0 < tetSign t a.1 * det3 u' row f ∧
        ((∃ s', x ∈ K s') → 0 < tetSign t a.1 * det3 u' row (-1, 1, 1)) from h
    simp only [u', row]
    rw [hk, ← sheetRow_eq]
    refine ⟨hpos f ((hL a).sheets v hv), ?_⟩
    rintro ⟨s', hs'⟩
    obtain ⟨k, -, q, hq, e⟩ := hK _ _ hs'
    have hm := (Q k).mem_cellInterior q (unitSquare_subset_wideSquare hq)
    have hv1 : v < 1 := hv.2.lt_of_ne fun h => by
      subst h
      rw [← e, show x = _ from leg_one_proj hP hL a] at hm
      exact facePoint_notMem_cellInterior _ _ _ hm
    obtain rfl : k = a.1 := (orbifoldTet t).injective
      (eq_of_mem_cellInterior hm (e ▸ hx))
    obtain ⟨rfl, -⟩ := (hL a).beside (tetSign_eq t a.1) hv hq
      (congrArg (shadow ∘ cellCoord t.toTriangulation s) e)
    exact hpos _ (hL a).front_up

/-- **The ribbons joined from the legs satisfy the conditions of a dual graph.** -/
theorem isDualCurve_dualStrand (r : (orbifoldSystem t).Arc) :
    IsDualCurve Q (arcFace t r.1) (dualStrand t L r) := by
  intro u hu hint
  obtain ⟨a, v, hv, ha, hau⟩ := exists_arcParam t r hu
  have hpa : dualStrand t L r u = L a v := by rw [← ha, ← hau, dualStrand_arcParam hP hL a hv]
  have hface : arcFace t r.1 = arcFace t a := by rw [← ha, arcFace_arcOf]
  refine ⟨?_, ⟨orbifoldTet t a.1, ?_, ?_⟩, fun s i hi hx => ?_⟩
  · rw [hface, hpa]
    exact isInStar_leg hP hL a hv
  · rw [hface]
    exact Finset.erase_subset _ _
  · rw [hpa]
    exact leg_mem_simplex hP hL a hv
  obtain ⟨c, x, hx01, rfl, rfl, hca, hcu⟩ := exists_leg_of_mem_simplex hP hL hv
    (hi.trans hface) (hpa ▸ hx)
  have hca' : (orbifoldSystem t).arcOf c = r := hca.trans ha
  have hcu' : (orbifoldSystem t).arcParam c x = u := hcu.trans hau
  have hleg : ∀ z ∈ Icc (0 : ℝ) 1,
      dualStrand t L r ((orbifoldSystem t).arcParam c z) = L c z := fun z hz => by
    rw [← hca', dualStrand_arcParam hP hL c hz]
  have hpc : dualStrand t L r u = L c x := hcu' ▸ hleg x hx01
  refine ⟨?_, isDualPoint_leg hP hL c hx01 _ (fun s y hy => ?_) hpc ?_⟩
  · -- nearby points of the leg are on the ribbon in the tetrahedron
    obtain ⟨δ, hg⟩ := hP.isGerm c
    have hne : (𝓝[Icc 0 1 \ {x}] x).NeBot := by
      have := uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc zero_lt_one x hx01)
      rwa [accPt_principal_iff_nhdsWithin] at this
    have h1 : ∀ᶠ z in 𝓝[Icc 0 1 \ {x}] x, z < 1 := by
      rcases hx01.2.eq_or_lt with rfl | h
      · exact eventually_nhdsWithin_of_forall fun z hz => hz.1.2.lt_of_ne hz.2
      · exact nhdsWithin_le_nhds (Iio_mem_nhds h)
    rw [accPt_iff_frequently_nhdsNE, hpc]
    have htend : Tendsto (fun z => (L c z).1) (𝓝[Icc 0 1 \ {x}] x) (𝓝[≠] (L c x).1) :=
      tendsto_nhdsWithin_iff.2 ⟨((contMDiffOn_proj (hL c).smooth).continuousOn x hx01).mono_left
        (nhdsWithin_mono _ sdiff_subset), eventually_nhdsWithin_of_forall fun z hz e =>
          hz.2 ((hL c).injOn t.isOfClass hg hz.1 hx01 e)⟩
    refine htend.frequently ((h1.and self_mem_nhdsWithin).frequently.mono ?_)
    rintro z ⟨hz1, hz, -⟩
    have hm := (hL c).mem z ⟨hz.1, hz1⟩
    refine ⟨⟨_, ⟨arcParam_mem t c hz, ?_⟩, congrArg Bundle.TotalSpace.proj (hleg z hz)⟩,
      cellInterior_subset _ hm⟩
    rw [hleg z hz]
    exact cellInterior_subset_interior t.isOfClass _ hm
  · obtain ⟨k, hk, q, hq, rfl⟩ := hy
    exact ⟨k, hk, q, hq, rfl⟩
  · rw [← hca', ← hcu']
    exact mfderivWithin_dualStrand hP hL c hx01

end Point

section Existence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

variable {D} in
/-- **The graph of the system has the shape of a dual graph** if its ribbons satisfy the conditions
at their points. -/
theorem isDualShape_cobordismGraph {t : BordismTriangulation W τ τ'}
    {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
    {A : (orbifoldSystem t).Arc → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
    {hA : ∀ r, IsDualRibbon Q r (A r)} {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ}
    (hd : ∀ r, IsDualCurve Q (arcFace t r.1) (A r)) (F : (dualRibbons D hA w).Reading) :
    IsDualShape t F.cobordismGraph
      ((orbifoldSystem t).arcEquiv.symm.trans (Equiv.ofBijective _ (bijective_arcFace t)))
      (orbifoldTet t) := by
  refine isDualShape_of_isDualPoint (fun _ => rfl) (fun _ => rfl) (fun c top => ⟨?_, ?_⟩)
    (fun h c q hq => ?_) (fun h ρ u hu hcube => ?_)
  · exact map_legs t c top
  · intro b hb
    obtain ⟨i, rfl⟩ := (orbifoldSystem t).mem_legs_iff.1 hb
    show (((!top) == true) == (!top)) = true
    cases top <;> rfl
  · -- the squares lie across their tetrahedra
    have hqw := unitSquare_subset_wideSquare hq
    set s := orbifoldTet t c
    have hy : (Q c).square q ∈ F.innerDom := F.plaque_mem_innerDom c hq
    let g : ℝ × ℝ → W.carrier := F.inverse h ∘ F.square c
    have hgq : g q = (Q c).square q := by
      show F.inverse h (F.square c q) = _
      rw [F.square_eq c hq]
      exact F.inverse_map h hy
    have hsq : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (F.square c) q :=
      ((F.contDiff_square c).differentiable (by simp) q).mdifferentiableAt
    have hinv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.square c q) := by
      rw [F.square_eq c hq]
      exact (F.contMDiffAt_inverse h hy).mdifferentiableAt (by simp)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q := hinv.comp q hsq
    have hgd : ∀ z, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q z : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Q c).square q z := fun z => by
      have h' := DFunLike.congr_fun (mfderiv_comp q hinv hsq) z
      refine h'.trans ?_
      show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.square c q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (F.square c) q z) = _
      rw [mfderiv_eq_fderiv, F.square_eq c hq]
      exact (congrArg _ (F.fderiv_square c hq z)).trans (F.mfderiv_inverse h hy _)
    obtain ⟨hdiff, hder⟩ := fderiv_cellCoord_comp t.isOfClass hg
      (hgq.symm ▸ (Q c).mem_cellInterior q hqw : g q ∈ cellInterior s)
    refine ⟨fun i => ?_, fun z hz => ?_⟩
    · show 0 < DefectTQFT.coordinates t.toTriangulation (g q) (s.vertex i)
      rw [hgq]
      exact (Q c).mem_cellInterior q hqw i
    · have heq : fderiv ℝ (cellCoord t.toTriangulation s ∘ g) q z =
          fderiv ℝ (cellCoord t.toTriangulation s ∘ (Q c).square) q z := by
        rw [hder, fderiv_cellCoord_square t.isOfClass _ hqw]
        exact congrArg (cellVelocity t.toTriangulation s)
          (Bundle.TotalSpace.ext hgq (heq_of_eq (hgd z)))
      have hin : ∀ᶠ y in 𝓝 q, g y ∈ t.toTriangulation.simplex s.1 :=
        (hg.continuousAt.eventually ((isOpen_cellInterior s).mem_nhds
          (hgq.symm ▸ (Q c).mem_cellInterior q hqw))).mono fun y hy => cellInterior_subset s hy
      have hφ := shadow.hasFDerivAt.comp q hdiff.hasFDerivAt
      have h1 : HasFDerivAt (fun y => (shadow (cellCoord t.toTriangulation s (g y))).1) _ q :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hφ
      have h2 : HasFDerivAt (fun y => 1 + (shadow (cellCoord t.toTriangulation s (g y))).2) _ q :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hφ).const_add 1
      have e1 : (fun y => D.localCoord t F.cobordismGraph h s 1 (F.square c y) +
          D.localCoord t F.cobordismGraph h s 2 (F.square c y)) =ᶠ[𝓝 q]
            fun y => (shadow (cellCoord t.toTriangulation s (g y))).1 :=
        Eventually.of_forall fun y => rfl
      have e2 : (fun y => D.localCoord t F.cobordismGraph h s 0 (F.square c y) +
          D.localCoord t F.cobordismGraph h s 2 (F.square c y)) =ᶠ[𝓝 q]
            fun y => 1 + (shadow (cellCoord t.toTriangulation s (g y))).2 := by
        filter_upwards [hin] with y hy
        have hsum := sum_coordinates_eq_one hy
        rw [Fin.sum_univ_four] at hsum
        show DefectTQFT.coordinates t.toTriangulation (g y) (s.vertex 0) +
          DefectTQFT.coordinates t.toTriangulation (g y) (s.vertex 2) = _
        simp only [shadow_apply, cellCoord, lastThree_apply]
        linarith
      show 0 < z.1 * fderiv ℝ (fun y => D.localCoord t F.cobordismGraph h s 1 (F.square c y) +
          D.localCoord t F.cobordismGraph h s 2 (F.square c y)) q z +
        tetSign t c * z.2 * fderiv ℝ (fun y =>
          D.localCoord t F.cobordismGraph h s 0 (F.square c y) +
          D.localCoord t F.cobordismGraph h s 2 (F.square c y)) q z
      rw [e1.fderiv_eq, e2.fderiv_eq, h1.fderiv, h2.fderiv]
      show 0 < z.1 * (shadow (fderiv ℝ (cellCoord t.toTriangulation s ∘ g) q z)).1 +
        tetSign t c * z.2 * (shadow (fderiv ℝ (cellCoord t.toTriangulation s ∘ g) q z)).2
      rw [heq]
      exact (Q c).across q hq z hz
  · -- the conditions at a point of a ribbon
    let X := dualRibbons D hA w
    have hstrand : F.cobordismGraph.diagram.strand ρ u = F.map (X.strand ρ u) := F.curve_eq ρ hu
    have hy : X.strand ρ u ∈ F.innerDom := F.strand_mem_innerDom hu (hstrand ▸ hcube)
    have hpush : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.curve ρ u)
        (F.push (X.strand ρ u) z) = z := fun z => by
      rw [F.curve_eq ρ hu]
      exact F.mfderiv_inverse h hy z
    have key : ∀ (p : TangentBundle (𝓡∂ (2 + 1)) W.carrier) (v : EuclideanSpace ℝ (Fin (2 + 1))),
        p = A ((orbifoldSystem t).arcEquiv.symm ρ) u →
        v = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (X.strand ρ) (Icc 0 1) u (1 : ℝ) →
        IsDualPoint t (arcFace t ((orbifoldSystem t).arcEquiv.symm ρ).1) p.1 v p.2
          (ribbonSet F.cobordismGraph h ρ) (couponSet F.cobordismGraph h (orbifoldTet t)) := by
      rintro _ _ rfl rfl
      refine isDualPoint_mono (hd _ u hu hy.2) ?_ ?_
      · rintro _ ⟨z, ⟨hz, hint⟩, rfl⟩
        refine ⟨_, ⟨mem_image_of_mem _ hz, ?_⟩, ?_⟩
        · exact mem_of_eq_of_mem (F.curve_eq ρ hz)
            (F.mem_openCube _ (X.strand_mem_points ρ hz) hint)
        · exact (congrArg (F.inverse h) (F.curve_eq ρ hz)).trans
            (F.inverse_map h ⟨F.strand_mem_dom ρ hz, hint⟩)
      · rintro s y ⟨c, hc, _, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨c, hc, q, hq, ?_⟩
        exact ((congrArg (F.inverse h) (F.square_eq c hq)).trans
          (F.inverse_map h (F.plaque_mem_innerDom c hq))).symm
    refine key ⟨F.inverse h (F.curve ρ u), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h)
      (F.curve ρ u) (F.normal ρ u)⟩ (outward true • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (F.inverse h) (F.curve ρ u) (deriv (F.curve ρ) u))
      (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)) ?_
    · rw [F.curve_eq ρ hu]
      exact F.inverse_map h hy
    · exact (congrArg _ (F.normal_eq ρ hu)).trans (hpush _)
    · exact (one_smul ℝ _).trans ((congrArg _ (F.deriv_curve ρ hu)).trans (hpush _))

/-- **Every triangulated bordism has a dual graph.** -/
theorem exists_isDualGraph (t : BordismTriangulation W τ τ') :
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G := by
  classical
  obtain ⟨P, hP⟩ := exists_isDualGerms t
  let Q : ∀ c, CouponSquare (T := t.toTriangulation) (orbifoldTet t c) (tetSign t c) := fun c =>
    (exists_couponSquare t.isOfClass (orbifoldTet t c) (tetSign_eq t c)).some
  choose L hL using fun a : Fin (orbifoldSystem t).card × Fin 4 =>
    exists_isLeg t.isOfClass (Q a.1) (tetSign_eq t a.1) (hP.isGerm a).choose_spec
  choose owner howner using fun e : t.toTriangulation.Simplex 1 => t.exists_tetrahedron e.2.1
  let w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ := fun c =>
    reversedExponent (ownerExponent t owner (orbifoldTet t c))
  obtain ⟨F⟩ := (dualRibbons D (isDualRibbon_dualStrand hP hL) w).exists_reading
  refine ⟨F.cobordismGraph, isDualGraph_iff.2 ⟨_, _,
    isDualShape_cobordismGraph (isDualCurve_dualStrand hP hL) F, owner, howner, fun c => ?_⟩⟩
  refine (mk_coupon_dualRibbons D (isDualRibbon_dualStrand hP hL) w c).trans ?_
  rw [tetrahedronLabel_eq]
  exact congrArg Arrow.mk (datumCoupon_reversedExponent D (t.sign (orbifoldTet t c)) _)

end Existence

end FieldTheoryResults.Orbifold.Dual

end
