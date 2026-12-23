/-
Turned bicollars of spheres and the band of a sphere cut by a triangulation.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Topology.SectionCovering
import Canon.Lemmas.Manifold3.IrreducibleCovering

/-!
# Bands around separating spheres

A bicollar of a sphere of space can be turned so that a given side is negative, and a function
affine on a subdivision of a triangulation cuts a thin band of it in spheres.

## Main results

* `LowDimensionalTopology.Tower.exists_turned_bicollar`: the turned bicollar.
* `LowDimensionalTopology.Tower.exists_sphere_band`: the band.
-/

open Set Metric Filter Topology Canon Canon.SphereTheorem
open scoped Manifold Pointwise Topology.Homotopy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Space is squeezed into a convex body, fixing a compact set in its interior. -/
theorem exists_squeeze_into_ball {B L : Set (EuclideanSpace ℝ (Fin 3))} (hB : Convex ℝ B)
    (hBk : IsCompact B) (hL : IsCompact L)
    (hLB : L ⊆ interior B) (hne : L.Nonempty) :
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), IsOpenEmbedding φ ∧
        (∀ x, φ x ∈ interior B) ∧ EqOn φ id L := by
  obtain ⟨o, ho⟩ := hne
  set A : Set (EuclideanSpace ℝ (Fin 3)) := (-o) +ᵥ B with hA
  have hmem : ∀ x, x - o ∈ interior A ↔ x ∈ interior B := fun x => by
    rw [hA, interior_vadd, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_sub_cancel]
  have hAc : Convex ℝ A := hB.vadd _
  have h0 : A ∈ 𝓝 (0 : (EuclideanSpace ℝ (Fin 3))) :=
    mem_interior_iff_mem_nhds.1 (sub_self o ▸ (hmem o).2 (hLB ho))
  have hbd : Bornology.IsVonNBounded ℝ A :=
    (NormedSpace.isVonNBounded_iff ℝ).2 (hBk.vadd (-o)).isBounded
  have habs : Absorbent ℝ A := absorbent_nhds_zero h0
  have hg : Continuous (gauge A) := continuous_gauge hAc h0
  obtain ⟨r, hr0, hr1, hrL⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ L, gauge A (x - o) ≤ r := by
    obtain ⟨z, hz, hmax⟩ := hL.exists_isMaxOn ⟨o, ho⟩
        (hg.comp (continuous_sub_right o)).continuousOn
    refine ⟨max (gauge A (z - o)) (1 / 2), by positivity, max_lt ?_ (by norm_num),
      fun x hx => (hmax hx).trans (le_max_left _ _)⟩
    have := (hmem z).2 (hLB hz)
    rwa [← setOfPred_gauge_lt_one_eq_interior hAc h0] at this
  let s : ℝ → ℝ := fun g => (1 - (1 - r) ^ 2 / (max g r - 2 * r + 1)) / max g r
  have hden : ∀ g : ℝ, 0 < max g r - 2 * r + 1 := fun g => by linarith [le_max_right g r]
  have hmax0 : ∀ g : ℝ, 0 < max g r := fun g => hr0.trans_le (le_max_right g r)
  have hle : ∀ g, g ≤ r → s g = 1 := fun g hg => by
    have : r - 2 * r + 1 = 1 - r := by ring
    simp only [s, max_eq_right hg, this]
    field_simp
    ring
  have hgt : ∀ g, r < g → g * s g = 1 - (1 - r) ^ 2 / (g - 2 * r + 1) := fun g hg => by
    simp only [s, max_eq_left hg.le]
    rw [mul_div_cancel₀ _ (hr0.trans hg).ne']
  have hpos : ∀ g, 0 < s g := fun g => by
    refine div_pos ?_ (hmax0 g)
    rw [sub_pos, div_lt_one (hden g)]
    nlinarith [le_max_right g r]
  have hrange : ∀ g, g * s g < 1 := fun g => by
    rcases le_or_gt g r with h | h
    · rw [hle g h, mul_one]
      linarith
    · rw [hgt g h, sub_lt_self_iff]
      exact div_pos (pow_pos (sub_pos.2 hr1) 2) (by linarith)
  have hmono : StrictMono fun g => g * s g := fun a b hab => by
    show a * s a < b * s b
    rcases le_or_gt b r with hb | hb
    · rw [hle b hb, hle a (hab.le.trans hb), mul_one, mul_one]
      exact hab
    rw [hgt b hb]
    have hb' : r < 1 - (1 - r) ^ 2 / (b - 2 * r + 1) := by
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith)]
      nlinarith
    rcases le_or_gt a r with ha | ha
    · rw [hle a ha, mul_one]
      linarith
    · rw [hgt a ha]
      exact sub_lt_sub_left
        (div_lt_div_of_pos_left (pow_pos (sub_pos.2 hr1) 2) (by linarith) (by linarith)) 1
  have hs : Continuous s := by
    refine Continuous.div (continuous_const.sub (continuous_const.div (by fun_prop) fun g => ?_))
      (by fun_prop) fun g => (hmax0 g).ne'
    exact (hden g).ne'
  let φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun x => o + s
      (gauge A (x - o)) • (x - o)
  have hgφ : ∀ x, gauge A (φ x - o) = gauge A (x - o) * s (gauge A (x - o)) := fun x => by
    simp only [φ, add_sub_cancel_left, gauge_smul_of_nonneg (hpos _).le, smul_eq_mul, mul_comm]
  have hinj : Function.Injective φ := fun x y hxy => by
    have hgg : gauge A (x - o) = gauge A (y - o) :=
      hmono.injective <| ((hgφ x).symm.trans (congrArg (fun z => gauge A (z - o)) hxy)).trans
          (hgφ y)
    have := add_left_cancel hxy
    rw [hgg] at this
    exact sub_left_injective (smul_right_injective (EuclideanSpace ℝ (Fin 3)) (hpos _).ne' this)
  have hc : Continuous φ := continuous_const.add
    ((hs.comp (hg.comp (continuous_sub_right o))).smul (continuous_sub_right o))
  refine ⟨φ, .of_continuous_injective_isOpenMap hc hinj fun V hV =>
      isOpen_image_of_continuousOn_injOn hV hc.continuousOn hinj.injOn, fun x => ?_, fun x hx => ?_⟩
  · rw [← hmem, ← setOfPred_gauge_lt_one_eq_interior hAc h0]
    exact (hgφ x).trans_lt (hrange _)
  · show o + s (gauge A (x - o)) • (x - o) = x
    rw [hle _ (hrL x hx), one_smul, add_sub_cancel]

/-- A point off a compact set in the closure of a component of its complement lies in it. -/
theorem mem_connectedComponentIn_of_mem_closure {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) {x p : (EuclideanSpace ℝ (Fin 3))}
    (hp : p ∈ closure (connectedComponentIn Sᶜ x)) (hpS : p ∉ S) :
    p ∈ connectedComponentIn Sᶜ x := by
  obtain ⟨q, hqp, hqC⟩ := mem_closure_iff.1 hp _
    hS.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn (x := p) hpS)
  rw [connectedComponentIn_eq hqC, ← connectedComponentIn_eq hqp]
  exact mem_connectedComponentIn hpS

/-- An open embedding keeps two points apart which a sphere separates, if it fixes them. -/
theorem notMem_connectedComponentIn_image {φ : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} (hφ : IsOpenEmbedding φ) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) {x y : (EuclideanSpace ℝ (Fin 3))} (hφx : φ x = x) (hφy : φ y = y)
        (hxS : x ∉ S) (hyS : y ∉ S)
    (hxy : y ∉ connectedComponentIn Sᶜ x) : y ∉ connectedComponentIn (φ '' S)ᶜ x := by
  wlog hb : Bornology.IsBounded (connectedComponentIn Sᶜ x) generalizing x y
  · obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_closedBall (0 : (EuclideanSpace ℝ (Fin 3)))
    set R := max R₀ 0
    have hR : S ⊆ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
    have hout : IsConnected (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) R)ᶜ := by
      have heq : (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) R)ᶜ =
          (fun p : (EuclideanSpace ℝ (Fin 3)) × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioi R) := by
        ext v
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
          mem_sphere_zero_iff_norm, mem_Ioi]
        refine ⟨fun hv => ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨norm_smul_inv_norm fun h => ?_, hv⟩,
          smul_inv_smul₀ ((le_max_right R₀ 0).trans_lt hv).ne' v⟩, ?_⟩
        · rw [h, norm_zero] at hv
          exact hv.not_ge (le_max_right _ _)
        · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
          rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg ((le_max_right R₀ 0).trans ht.le)]
      rw [heq]
      exact ((isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).prod
        isConnected_Ioi).image _ (continuous_snd.smul continuous_fst).continuousOn
    have hunb : ∀ p, p ∉ S → ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) →
        (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) R)ᶜ ⊆ connectedComponentIn Sᶜ p := fun p hp
            hunb => by
      obtain ⟨q, hq, hqR⟩ := not_subset.1 fun h =>
        hunb (isBounded_closedBall.subset (h : connectedComponentIn Sᶜ p ⊆ closedBall 0 R))
      rw [connectedComponentIn_eq hq]
      exact hout.isPreconnected.subset_connectedComponentIn hqR (compl_subset_compl.2 hR)
    have hyb : Bornology.IsBounded (connectedComponentIn Sᶜ y) := by
      by_contra hyb
      obtain ⟨q, hq⟩ := hout.nonempty
      refine hxy ?_
      rw [connectedComponentIn_eq (hunb x hxS hb hq), ← connectedComponentIn_eq (hunb y hyS hyb hq)]
      exact mem_connectedComponentIn (show y ∈ Sᶜ from hyS)
    intro hmem
    refine this hφy hφx hyS hxS ?_ hyb ?_
    · intro h
      rw [← connectedComponentIn_eq h] at hxy
      exact hxy (mem_connectedComponentIn (show y ∈ Sᶜ from hyS))
    · rw [← connectedComponentIn_eq hmem]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hmem⟩)
  set C := connectedComponentIn Sᶜ x
  have hCo : IsOpen C := hS.isClosed.isOpen_compl.connectedComponentIn
  have hfr : closure C ⊆ C ∪ S := fun p hp =>
    (em (p ∈ S)).elim .inr fun h => .inl (mem_connectedComponentIn_of_mem_closure hS hp h)
  intro hmem
  have hcl : closure (φ '' C) ⊆ φ '' C ∪ φ '' S :=
    ((closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image hφ.continuous).isClosed)).trans
      ((image_mono hfr).trans (image_union φ C S).subset)
  have hxC : x ∈ φ '' C := ⟨x, mem_connectedComponentIn (show x ∈ Sᶜ from hxS), hφx⟩
  have hsub : connectedComponentIn (φ '' S)ᶜ x ⊆ φ '' C :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union (hφ.isOpenMap _ hCo)
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure)
      (fun p hp => by
        by_cases h : p ∈ closure (φ '' C)
        · exact .inl ((hcl h).resolve_right (connectedComponentIn_subset _ _ hp))
        · exact .inr h)
      ⟨x, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hmem⟩), hxC⟩
  obtain ⟨z, hz, hzy⟩ := hsub hmem
  exact hxy (hφ.injective (hzy.trans hφy.symm) ▸ hz)

/-- A map of the sphere with a left inverse gives non-trivial second homotopy. -/
theorem nontrivial_piTwo_of_leftInverse {X : Type*} [TopologicalSpace X]
    (g : C((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), X))
    (r : C(X, (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) (h : ∀ v, r (g v) = v) :
    Nontrivial (π_ 2 X (g (SphereCollapse.northPole 2))) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  set x₀ := g (SphereCollapse.northPole 2)
  let q := SphereCollapse.collapse 2
  let γ : Ω^ (Fin 2) X x₀ := ⟨g.comp q.1, fun u hu => congrArg g (q.2 u hu)⟩
  obtain ⟨H⟩ := Quotient.exact (hsub.elim (Quotient.mk _ γ) (Quotient.mk _ GenLoop.const))
  let Q : C(unitInterval × (Fin 2 → unitInterval), unitInterval ×
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨fun p => (p.1, q.1 p.2), continuous_fst.prodMk (q.1.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous fun p => by
    obtain ⟨u, hu⟩ := SphereCollapse.collapse_surjective (by norm_num) p.2
    exact ⟨(p.1, u), Prod.ext rfl hu⟩
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ he
    obtain ⟨rfl, he⟩ := Prod.mk.injEq _ _ _ _ ▸ he
    rcases SphereCollapse.eq_of_collapse_eq he with ⟨hb, hb'⟩ | rfl
    · exact (H.eq_fst t hb).trans ((γ.2 u hb).trans ((γ.2 u' hb').symm.trans (H.eq_fst t hb').symm))
    · rfl
  let G := hQ.lift H.toContinuousMap hfac
  have hG : ∀ p, G (Q p) = H p := fun p =>
    congrArg (fun f : C(_, X) => f p) (hQ.lift_comp H.toContinuousMap hfac)
  refine Brouwer.not_nullhomotopic_of_leftInverse g r h ⟨x₀, ⟨
    { toContinuousMap := G
      map_zero_left := fun v => ?_
      map_one_left := fun v => ?_ }⟩⟩
  all_goals obtain ⟨u, rfl⟩ := SphereCollapse.collapse_surjective (by norm_num) v
  · exact (hG (0, u)).trans (H.apply_zero u)
  · exact (hG (1, u)).trans (H.apply_one u)

/-- A bicollar which separates two points off it can be turned so that the component of the first
holds the positive half and misses the negative one. -/
theorem exists_turned_bicollar {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
    (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c) {x y : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∉ range c) (hy : y ∉ range c)
    (hxy : y ∉ connectedComponentIn (range fun z => c (z, 0))ᶜ x) :
    ∃ d : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → (EuclideanSpace ℝ (Fin 3)),
        IsOpenEmbedding d ∧ range d = range c ∧ (∀ z, d (z, 0) = c (z, 0)) ∧
      d '' (univ ×ˢ Ioi 0) ⊆ connectedComponentIn (range fun z => c (z, 0))ᶜ x ∧
      Disjoint (d '' (univ ×ˢ Iio 0)) (connectedComponentIn (range fun z => c (z, 0))ᶜ x) := by
  set Z := range fun z => c (z, (0 : ℝ))
  set pos := c '' (univ ×ˢ Ioi 0)
  set neg := c '' (univ ×ˢ Iio 0)
  have hS2 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hZc : IsCompact Z := isCompact_range (hc.continuous.comp (by fun_prop))
  have hZV : Z ⊆ range c := range_subset_iff.2 fun z => mem_range_self _
  have hsubset : ∀ (I : Set ℝ), IsPreconnected I → (0 : ℝ) ∉ I → ∀ p,
      (c '' (univ ×ˢ I) ∩ connectedComponentIn Zᶜ p).Nonempty →
      c '' (univ ×ˢ I) ⊆ connectedComponentIn Zᶜ p := fun I hI h0 p ⟨w, hw, hwp⟩ => by
    rw [connectedComponentIn_eq hwp]
    refine ((isPreconnected_univ.prod hI).image _ hc.continuous.continuousOn
      ).subset_connectedComponentIn hw ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ ⟨z', hz'⟩
    obtain ⟨-, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hc.injective hz'
    exact h0 ht
  have hneg := hsubset _ isPreconnected_Iio (lt_irrefl (0 : ℝ))
  have hpos := hsubset _ isPreconnected_Ioi (lt_irrefl (0 : ℝ))
  have hsome : ∀ p, p ∉ range c →
      pos ⊆ connectedComponentIn Zᶜ p ∨ neg ⊆ connectedComponentIn Zᶜ p := fun p hp => by
    have hpC := mem_connectedComponentIn (show p ∈ Zᶜ from fun h => hp (hZV h))
    obtain ⟨q, hq⟩ : (frontier (connectedComponentIn Zᶜ p)).Nonempty := by
      refine nonempty_frontier_iff.2 ⟨⟨p, hpC⟩, fun h => ?_⟩
      have hz : c (⟨EuclideanSpace.single 0 1, by simp⟩, 0) ∈ connectedComponentIn Zᶜ p :=
        h ▸ mem_univ _
      exact connectedComponentIn_subset _ _ hz ⟨_, rfl⟩
    rw [hZc.isClosed.isOpen_compl.connectedComponentIn.frontier_eq] at hq
    have hqZ : q ∈ Z := by_contra fun h => hq.2 (mem_connectedComponentIn_of_mem_closure hZc hq.1 h)
    obtain ⟨_, ⟨⟨z, t⟩, rfl⟩, hwp⟩ := mem_closure_iff.1 hq.1 _ hc.isOpen_range (hZV hqZ)
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact .inr (hneg p ⟨_, mem_image_of_mem c (mk_mem_prod trivial h), hwp⟩)
    · exact absurd ⟨z, rfl⟩ (connectedComponentIn_subset _ _ hwp)
    · exact .inl (hpos p ⟨_, mem_image_of_mem c (mk_mem_prod trivial h), hwp⟩)
  have hyC := mem_connectedComponentIn (show y ∈ Zᶜ from fun h => hy (hZV h))
  have hnot : ¬ (pos ⊆ connectedComponentIn Zᶜ x ∧ neg ⊆ connectedComponentIn Zᶜ x) := by
    rintro ⟨h1, h2⟩
    refine hxy ?_
    obtain ⟨v, hvx, hvy⟩ : ∃ v, v ∈ connectedComponentIn Zᶜ x ∧ v ∈ connectedComponentIn Zᶜ y := by
      let z₀ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
      rcases hsome y hy with h | h
      · exact ⟨c (z₀, 1), h1 ⟨(z₀, 1), mk_mem_prod trivial (mem_Ioi.2 one_pos), rfl⟩,
          h ⟨(z₀, 1), mk_mem_prod trivial (mem_Ioi.2 one_pos), rfl⟩⟩
      · exact ⟨c (z₀, -1), h2 ⟨(z₀, -1), mk_mem_prod trivial (mem_Iio.2 neg_one_lt_zero), rfl⟩,
          h ⟨(z₀, -1), mk_mem_prod trivial (mem_Iio.2 neg_one_lt_zero), rfl⟩⟩
    rw [connectedComponentIn_eq hvx, ← connectedComponentIn_eq hvy]
    exact hyC
  rcases hsome x hx with h | h
  · exact ⟨c, hc, rfl, fun _ => rfl, h, disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 fun hne => hnot ⟨h, hneg x hne⟩)⟩
  · let τ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ ≃ₜ
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ :=
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prodCongr (Homeomorph.neg ℝ)
    have himg : ∀ I : Set ℝ, (c ∘ τ) '' (univ ×ˢ I) = c '' (univ ×ˢ ((fun t => -t) '' I)) :=
      fun I => by
        rw [image_comp]
        congr 1
        ext ⟨z, t⟩
        constructor
        · rintro ⟨⟨z', t'⟩, ⟨-, ht⟩, he⟩
          exact ⟨trivial, t', ht, congrArg Prod.snd he⟩
        · rintro ⟨-, t', ht, he⟩
          exact ⟨(z, t'), mk_mem_prod trivial ht, Prod.ext rfl he⟩
    refine ⟨c ∘ τ, hc.comp τ.isOpenEmbedding, τ.surjective.range_comp c, fun z => by simp [τ],
      ?_, ?_⟩
    · rw [himg, image_neg_eq_neg, Set.neg_Ioi, neg_zero]
      exact h
    · rw [himg, image_neg_eq_neg, Set.neg_Iio, neg_zero]
      exact disjoint_iff_inter_eq_empty.2
        (not_nonempty_iff_eq_empty.1 fun hne => hnot ⟨hpos x hne, h⟩)

/-- A bounded bicollar holds a band of polyhedral spheres, the levels of a piecewise-affine
function, with two non-compact sides. -/
theorem exists_sphere_band {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
    (EuclideanSpace ℝ (Fin 3))} (hc : IsOpenEmbedding c)
    (hb : Bornology.IsBounded (range c)) :
    ∃ (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
        (f : (EuclideanSpace ℝ (Fin 3)) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))) (η : ℝ)
      (Φ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → (EuclideanSpace ℝ (Fin 3)))
          (H : range c → ℝ),
      R.faces.Finite ∧ R.space ⊆ range c ∧ IsPiecewiseAffineOn f R.space ∧ IsOpen U ∧
      U ⊆ R.space ∧ 0 < η ∧ ContinuousOn Φ (univ ×ˢ Ioo (-η) η) ∧
      (∀ z, ∀ t ∈ Ioo (-η) η, Φ (z, t) ∈ U ∧ f (Φ (z, t)) = t) ∧
      (∀ w ∈ U, f w ∈ Ioo (-η) η ∧ ∃ z, Φ (z, f w) = w) ∧
      (∀ z z', ∀ t ∈ Ioo (-η) η, Φ (z, t) = Φ (z', t) → z = z') ∧
      Continuous H ∧ (∀ w, H w = 0 ↔ (w : (EuclideanSpace ℝ (Fin 3))) ∈ U ∧ f w = 0) ∧
      (∀ w : range c, (w : (EuclideanSpace ℝ (Fin 3))) ∈ U → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : range c, ∀ z,
        Φ (z, f w) = w → Φ (z, r * f w) = v → SignType.sign (H v) = SignType.sign (f v)) ∧
      ¬ IsCompact {w | 0 ≤ H w} ∧ ¬ IsCompact {w | H w ≤ 0} := by
  classical
  set V := range c
  have hS2l : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : (EuclideanSpace ℝ (Fin 3)))
  let off : (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.single 0 (R₀ + 1)
  have hoff : ∀ w ∈ V, 0 < (w + off) 0 := fun w hw => by
    have h1 : |w 0| ≤ R₀ := ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le w 0)).trans
      (mem_closedBall_zero_iff.1 (hR₀ hw))
    have h2 : (w + off) 0 = w 0 + (R₀ + 1) := by simp [off]
    linarith [abs_le.1 h1]
  let chart : V → EuclideanHalfSpace 3 := fun w => ⟨w.1 + off, (hoff w w.2).le⟩
  have hval : IsOpenEmbedding fun w : V => (w : (EuclideanSpace ℝ (Fin 3))) + off :=
    (Homeomorph.addRight off).isOpenEmbedding.comp hc.isOpen_range.isOpenEmbedding_subtypeVal
  have hchart : IsOpenEmbedding chart := by
    refine ⟨.of_comp (Continuous.subtype_mk hval.continuous _) continuous_subtype_val
      hval.isEmbedding, ?_⟩
    have : range chart = (fun q : EuclideanHalfSpace 3 => q.1) ⁻¹'
        range (fun w : V => (w : (EuclideanSpace ℝ (Fin 3))) + off) := by
      ext q
      exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
    rw [this]
    exact hval.isOpen_range.preimage continuous_subtype_val
  have : Nonempty V := ⟨⟨c (⟨EuclideanSpace.single 0 1, by simp⟩, 0), mem_range_self _⟩⟩
  let cs : ChartedSpace (EuclideanHalfSpace 3) V := hchart.singletonChartedSpace
  have hcr : ClosedUnderRestriction (plGroupoid (𝓡∂ 3)) :=
    (closedUnderRestriction_iff_id_le _).2 (StructureGroupoid.le_iff.2 fun e he => by
      obtain ⟨s, hs, hes⟩ := he
      exact StructureGroupoid.mem_of_eqOnSource _ (ofSet_mem_plGroupoid hs) hes)
  have hgr : HasGroupoid V (plGroupoid (𝓡∂ 3)) := hchart.singleton_hasGroupoid _
  have : IsPLManifold (𝓡∂ 3) V := { }
  have hbdry : ∀ w : V, w ∉ (𝓡∂ 3).boundary V := fun w hw => by
    have hfr : extChartAt (𝓡∂ 3) w w ∈ frontier (range (𝓡∂ 3)) := hw
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hfr
    exact (hoff w w.2).ne (Eq.symm hfr : ((w : (EuclideanSpace ℝ (Fin 3))) + off) 0 = 0).symm
  let e : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ ≃ₜ V := hc.isEmbedding.toHomeomorph
  have hVs : SimplyConnectedSpace V :=
    have := Manifold3.simplyConnectedSpace_sphere_prod_real
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hVl : LocallyPathConnectedSpace V :=
    have := Manifold3.locallyPathConnectedSpace_sphere_prod_real
    e.symm.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨X, _, _, p, E, _, _, _, K, ρ, P, S, h, j, hp, hS, hj⟩ :=
    exists_separatingSphere (M := V)
      (isOrientableManifold_of_isOpenEmbedding hc.isOpen_range.isOpenEmbedding_subtypeVal)
      ⟨_, nontrivial_piTwo_of_leftInverse
        ⟨fun v => e (v, 0), by fun_prop⟩ ⟨fun w => (e.symm w).1, by fun_prop⟩ fun v => by simp⟩
  -- the covering is a homeomorphism
  have : ConnectedSpace X := inferInstance
  let q : X ≃ₜ V := hp.isLocalHomeomorph.toHomeomorphOfBijective hp.bijective_of_simplyConnected
  let σ : E → (EuclideanSpace ℝ (Fin 3)) := fun u => (ρ u : (EuclideanSpace ℝ (Fin 3)))
  have hσi : InjOn σ K.space := fun a ha b hb hab => hS.injOn ha hb (Subtype.ext hab)
  have hσc : ContinuousOn σ K.space :=
    continuous_subtype_val.comp_continuousOn hS.isPLMapOn.1
  have hσpa : IsPiecewiseAffineOn σ K.space := by
    have hat : hchart.toOpenPartialHomeomorph chart ∈ atlas (EuclideanHalfSpace 3) V := rfl
    have h1 := hS.isPLMapOn.isPiecewiseAffineOn_chart hat
    rw [show K.space ∩ ρ ⁻¹' (hchart.toOpenPartialHomeomorph chart).source = K.space by simp] at h1
    exact ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - ContinuousAffineMap.const ℝ
          (EuclideanSpace ℝ (Fin 3)) off) univ).comp h1
        (mapsTo_univ _ _)).congr fun u _ => by simp [σ, chart]
  obtain ⟨R, g, hR, hRs, hg, hgσ⟩ := exists_inverse_of_injOn hS.finite hσpa hσi
  have hgm : MapsTo g (σ '' K.space) K.space := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [hgσ hu]
  have hf := (isPiecewiseAffineOn_vertexMap hS.finite P).comp hg hgm
  obtain ⟨η, hη, hP⟩ := hS.exists_le_abs
  obtain ⟨hUb, hUbd⟩ := hS.levelBand_spec hP
  let f : (EuclideanSpace ℝ (Fin 3)) → ℝ := vertexMap K P ∘ g
  let U := σ '' levelBand K P η S
  have hU : IsOpen U := by
    have := hc.isOpen_range.isOpenMap_subtype_val _ (hS.isOpen_image hUb hUbd)
    rwa [← image_comp] at this
  have hfσ : ∀ u ∈ K.space, f (σ u) = vertexMap K P u := fun u hu =>
    congrArg (vertexMap K P) (hgσ hu)
  have hS0 : ∀ u ∈ S, u ∈ K.space ∧ |vertexMap K P u| < η := fun u hu =>
    ⟨(hS.mem_level hu).1, by rw [(hS.mem_level hu).2, abs_zero]; exact hη⟩
  have hflow := continuousOn_levelFlow hP hS.finite
  -- the sphere and the slide along the levels
  have : CompactSpace (plSphere 2) := isCompact_iff_compactSpace.1 (isCompact_plSphere 2)
  let js : plSphere 2 → S := fun v => ⟨j v, hj.bijOn.mapsTo v.2⟩
  have hjc : Continuous js := (hj.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val
    fun v => v.2).subtype_mk _
  have hjb : Function.Bijective js := ⟨fun a b hab => Subtype.ext
    (hj.bijOn.injOn a.2 b.2 (congrArg Subtype.val hab)), fun u =>
    let ⟨v, hv, he⟩ := hj.bijOn.surjOn u.2; ⟨⟨v, hv⟩, Subtype.ext he⟩⟩
  let sph : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ S :=
    (plSphereHomeomorph 2).symm.trans (hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective js hjb))
  let Φ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun zt =>
      σ (levelFlow K P (sph zt.1).1 zt.2)
  have hmem : ∀ u ∈ S, ∀ t ∈ Ioo (-η) η, levelFlow K P u t ∈ levelBand K P η S ∧
      f (σ (levelFlow K P u t)) = t ∧ levelFlow K P (levelFlow K P u t) 0 = u := fun u hu t ht => by
    have ht' : |t| < η := abs_lt.2 ht
    have h1 := levelFlow_mem_levelBand hP hu (hS0 u hu).1 (hS.mem_level hu).2 ht'
    refine ⟨h1, (hfσ _ h1.1).trans (levelFlow_spec hP (hS0 u hu).1 (hS0 u hu).2 ht').2.1, ?_⟩
    rw [levelFlow_levelFlow hP (hS0 u hu).1 (hS0 u hu).2 ht', ← (hS.mem_level hu).2,
      levelFlow_self]
  have hΦ : ContinuousOn Φ (univ ×ˢ Ioo (-η) η) :=
    hσc.comp (hflow.comp (f := fun zt : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ =>
        ((sph zt.1).1, zt.2))
      (Continuous.continuousOn (by fun_prop)) fun zt _ => ⟨hS0 _ (sph zt.1).2, trivial⟩)
      fun zt hzt => (hmem _ (sph zt.1).2 _ hzt.2).1.1
  let H : V → ℝ := fun w => h (q.symm w)
  refine ⟨R, f, U, η, Φ, H, hR, hRs ▸ image_subset_iff.2 fun u _ => (ρ u).2, hRs ▸ hf, hU,
    hRs ▸ image_mono (fun u hu => hu.1), hη, hΦ, fun z t ht => ?_, ?_, fun z z' t ht he => ?_,
    hS.continuous.comp q.symm.continuous, fun w => ⟨fun h0 => ?_, ?_⟩, fun w hw => ?_,
    fun hk => ?_, fun hk => ?_⟩
  · exact ⟨mem_image_of_mem σ (hmem _ (sph z).2 t ht).1, (hmem _ (sph z).2 t ht).2.1⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hfσ v hv.1]
    refine ⟨abs_lt.1 hv.2.1, sph.symm ⟨_, hv.2.2⟩, ?_⟩
    simp only [Φ, Homeomorph.apply_symm_apply]
    rw [levelFlow_levelFlow hP hv.1 hv.2.1 (by simpa using hη), levelFlow_self]
  · refine sph.injective (Subtype.ext ?_)
    rw [← (hmem _ (sph z).2 t ht).2.2, ← (hmem _ (sph z').2 t ht).2.2,
      hσi (hmem _ (sph z).2 t ht).1.1 (hmem _ (sph z').2 t ht).1.1 he]
  · obtain ⟨u, hu, huw⟩ :=
      hS.image_zero.subset (mem_image_of_mem p (show h (q.symm w) = 0 from h0))
    have hw : σ u = w := congrArg Subtype.val (huw.trans (q.apply_symm_apply w))
    rw [← hw, hfσ u (hS0 u hu).1, (hS.mem_level hu).2]
    refine ⟨⟨u, ⟨(hS0 u hu).1, (hS0 u hu).2, ?_⟩, rfl⟩, rfl⟩
    rwa [← (hS.mem_level hu).2, levelFlow_self]
  · rintro ⟨⟨v, hv, hvw⟩, hf0⟩
    rw [← hvw, hfσ v hv.1] at hf0
    have hvS : v ∈ S := by
      have := hv.2.2
      rwa [← hf0, levelFlow_self] at this
    obtain ⟨z, hz, hzw⟩ := hS.image_zero.superset (mem_image_of_mem ρ hvS)
    have : q z = w := hzw.trans (Subtype.ext hvw)
    show h (q.symm w) = 0
    rw [← this, q.symm_apply_apply]
    exact hz
  · obtain ⟨v, hv, hvw⟩ := hw
    have hfw : f w = vertexMap K P v := hvw ▸ hfσ v hv.1
    set u := levelFlow K P v 0 with hu
    obtain ⟨z₀, hz0, hzu⟩ := hS.image_zero.superset (mem_image_of_mem ρ hv.2.2)
    have hlim : Tendsto (fun r : ℝ => ρ (levelFlow K P u (r * f w))) (𝓝[>] 0) (𝓝 (q z₀)) := by
      have hcont : ContinuousWithinAt (fun r : ℝ => ρ (levelFlow K P u (r * f w))) (Icc 0 1) 0 := by
        refine (hS.isPLMapOn.1.comp (hflow.comp (f := fun r : ℝ => (u, r * f w))
          (Continuous.continuousOn (by fun_prop)) fun r _ => ⟨hS0 u hv.2.2, trivial⟩)
          fun r hr => (hmem u hv.2.2 (r * f w) ?_).1.1).continuousWithinAt
          (left_mem_Icc.2 zero_le_one)
        rw [hfw, mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt hv.2.1
      have h0 : ρ (levelFlow K P u (0 * f w)) = q z₀ := by
        rw [zero_mul, ← (hS.mem_level hv.2.2).2, levelFlow_self]
        exact hzu.symm
      exact h0 ▸ hcont.tendsto.mono_left
        (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT zero_lt_one))
    have hev : ∀ᶠ m in 𝓝 (q z₀), ∀ v' ∈ K.space, ρ v' = m →
        SignType.sign (H m) = SignType.sign (vertexMap K P v') := by
      rw [← q.map_nhds_eq, eventually_map]
      filter_upwards [hS.sign_eq z₀ hz0] with m hm v' hv' he
      show SignType.sign (h (q.symm (q m))) = _
      rw [q.symm_apply_apply]
      exact hm v' hv' he
    filter_upwards [hlim.eventually hev, Ioo_mem_nhdsGT zero_lt_one] with r hr hr01 m z hz hzm
    have hzu' : (sph z : E) = u := by
      have hη' : f w ∈ Ioo (-η) η := hfw ▸ abs_lt.1 hv.2.1
      have h1 := hσi (hmem _ (sph z).2 _ hη').1.1 hv.1 (hz.trans hvw.symm)
      rw [hu, ← h1, (hmem _ (sph z).2 _ hη').2.2]
    have hrt : r * f w ∈ Ioo (-η) η := by
      rw [hfw, mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hr01.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr01.2.le).trans_lt hv.2.1
    simp only [Φ, hzu'] at hzm
    have he : ρ (levelFlow K P u (r * f w)) = m := Subtype.ext hzm
    rw [← he, hr _ (hmem u hv.2.2 _ hrt).1.1 rfl, ← hfσ _ (hmem u hv.2.2 _ hrt).1.1]
  · obtain ⟨z, -, hz⟩ := hS.large_pos (q.isEmbedding.isCompact_iff.2 (by
      rwa [show q '' {z | 0 ≤ h z} = {w | 0 ≤ H w} by rw [← q.preimage_symm]; rfl]))
    exact hbdry _ hz
  · obtain ⟨z, -, hz⟩ := hS.large_neg (q.isEmbedding.isCompact_iff.2 (by
      rwa [show q '' {z | h z ≤ 0} = {w | H w ≤ 0} by rw [← q.preimage_symm]; rfl]))
    exact hbdry _ hz

end LowDimensionalTopology.Tower
