import Canon.Lemmas.Alexander.FiniteRationalRank
import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.CircleCollapse
import Canon.Manifold3.ThurstonNormOfHom
import Mathlib.LinearAlgebra.StdBasis

/-!
# A connected piece of a dual surface bounds the rank of the infinite cyclic covering

Let `φ` be a nonzero class of a connected space `N` and `S` a surface dual to it.  If every
component of `S` separated `N`, the class would vanish; so some component `C` has connected
complement and gives a description of `π₁(N)` as an HNN extension along `π₁(C)`.  If moreover the
Alexander module of `φ` has finite rational rank, the exponent of the stable letter is `± φ`, so
that this rank is at most the first Betti number of `C`.

## Main results

* `Topology.exists_lift_of_not_isPathConnected`: a separating collar is null.
* `Manifold3.IsDualSurface.exists_nonseparating_piece`
* `Manifold3.IsDualSurface.exists_piece_finrank_le`
-/

open Set Topology Real LaurentPolynomial Module

namespace Topology

/-- A collar whose middle separates the space gives a map to the circle, winding once across it
and constant off it, which has a real logarithm. -/
theorem exists_lift_of_not_isPathConnected {N B : Type*} [TopologicalSpace N] [TopologicalSpace B]
    [T2Space N] [PathConnectedSpace N] [LocallyPathConnectedSpace N] [CompactSpace B]
    [PathConnectedSpace B] {σ : ℝ → ℝ} (hσ : IsSaturatingProfile σ) {Φ : B × ℝ → N}
    (hΦ : IsOpenEmbedding Φ) (hsep : ¬ IsPathConnected (Φ '' {p | p.2 = 0})ᶜ) :
    ∃ L : C(N, ℝ), (∀ p, Circle.exp (L (Φ p)) = Circle.exp (π * σ p.2) * Circle.exp π) ∧
      ∀ y ∉ range Φ, Circle.exp (L y) = 1 := by
  classical
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  set U := (Φ '' {p | p.2 = 0})ᶜ with hUdef
  have hUopen : IsOpen U := by
    have hK : {p : B × ℝ | p.2 = 0} = univ ×ˢ {0} := by ext p; simp
    rw [hUdef, hK]
    exact ((isCompact_univ.prod isCompact_singleton).image hΦ.continuous).isClosed.isOpen_compl
  have hmem : ∀ p : B × ℝ, p.2 ≠ 0 → Φ p ∈ U := fun p hp ⟨q, hq, hqp⟩ =>
    hp (hΦ.injective hqp ▸ hq)
  set Xp := pathComponentIn U (Φ (b₀, 1))
  set Xm := pathComponentIn U (Φ (b₀, -1))
  have hside : ∀ (s : Set ℝ), IsPathConnected s → (∀ r ∈ s, r ≠ 0) → ∀ r₀ ∈ s, ∀ p : B × ℝ,
      p.2 ∈ s → Φ p ∈ pathComponentIn U (Φ (b₀, r₀)) := by
    intro s hs hs0 r₀ hr₀ p hp
    have hc : IsPathConnected (univ ×ˢ s : Set (B × ℝ)) := isPathConnected_univ.prod hs
    refine (hc.image hΦ.continuous).subset_pathComponentIn (mem_image_of_mem Φ ⟨trivial, hr₀⟩) ?_
      (mem_image_of_mem Φ ⟨trivial, hp⟩)
    rintro _ ⟨q, hq, rfl⟩
    exact hmem q (hs0 _ hq.2)
  have hplus : ∀ p : B × ℝ, 0 < p.2 → Φ p ∈ Xp := fun p hp =>
    hside (Ioi 0) ((convex_Ioi 0).isPathConnected nonempty_Ioi) (fun r hr => ne_of_gt hr) 1
      (show (0 : ℝ) < 1 from one_pos) p hp
  have hminus : ∀ p : B × ℝ, p.2 < 0 → Φ p ∈ Xm := fun p hp =>
    hside (Iio 0) ((convex_Iio 0).isPathConnected nonempty_Iio) (fun r hr => ne_of_lt hr)
      (-1) (by norm_num) p hp
  -- the two sides make up the complement
  have hall : Xp ∪ Xm ∪ range Φ = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨Φ (b₀, 0), Or.inr (mem_range_self _)⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      have hyU : y ∈ U := fun ⟨q, _, hq⟩ => hy (Or.inr ⟨q, hq⟩)
      refine Filter.mem_of_superset ((hUopen.pathComponentIn y).mem_nhds
        (mem_pathComponentIn_self hyU)) fun z hz hzW => hy ?_
      rcases hzW with (h | h) | ⟨q, rfl⟩
      · exact Or.inl (Or.inl (JoinedIn.trans h hz.symm))
      · exact Or.inl (Or.inr (JoinedIn.trans h hz.symm))
      · rcases lt_trichotomy q.2 0 with h | h | h
        · exact Or.inl (Or.inr (JoinedIn.trans (hminus q h) hz.symm))
        · exact absurd ⟨q, h, rfl⟩ hz.target_mem
        · exact Or.inl (Or.inl (JoinedIn.trans (hplus q h) hz.symm))
    · exact ((hUopen.pathComponentIn _).union (hUopen.pathComponentIn _)).union hΦ.isOpen_range
  have hdisj : ∀ y, y ∈ Xp → y ∉ Xm := by
    intro y hp hm
    refine hsep ⟨Φ (b₀, 1), hmem _ one_ne_zero, fun {z} hz => ?_⟩
    rcases hall.symm ▸ mem_univ z with (h | h) | ⟨q, rfl⟩
    · exact h
    · exact (JoinedIn.trans hp hm.symm).trans h
    · rcases lt_trichotomy q.2 0 with h | h | h
      · exact (JoinedIn.trans hp hm.symm).trans (hminus q h)
      · exact absurd ⟨q, h, rfl⟩ hz
      · exact hplus q h
  let L : N → ℝ := Function.extend Φ (fun p => π * (σ p.2 + 1))
    fun y => if y ∈ Xp then 2 * π else 0
  have hLΦ : ∀ p, L (Φ p) = π * (σ p.2 + 1) := fun p => hΦ.injective.extend_apply _ _ p
  have hLoff : ∀ y ∉ range Φ, L y = if y ∈ Xp then 2 * π else 0 := fun y hy =>
    Function.extend_apply' _ _ _ hy
  have hband : IsClosed (Φ '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
  have hLc : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ range Φ
    · obtain ⟨p, rfl⟩ := hy
      refine hΦ.continuousAt_iff.1 ?_
      rw [show L ∘ Φ = fun p => π * (σ p.2 + 1) from funext hLΦ]
      exact (continuous_const.mul ((hσ.continuous.comp continuous_snd).add
        continuous_const)).continuousAt
    · have hout : y ∈ (Φ '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩
      rcases hall.symm ▸ mem_univ y with (h | h) | h
      · refine (continuousAt_const (y := 2 * π)).congr (Filter.eventuallyEq_of_mem
          (Filter.inter_mem ((hUopen.pathComponentIn _).mem_nhds h) (hband.isOpen_compl.mem_nhds
            hout)) fun z hz => ?_)
        by_cases hzr : z ∈ range Φ
        · obtain ⟨⟨b, t⟩, rfl⟩ := hzr
          rcases lt_or_ge 1 t with ht | ht
          · rw [hLΦ, hσ.eq_one t ht.le]
            ring
          rcases lt_or_ge t (-1) with ht' | ht'
          · exact absurd (hminus (b, t) (show t < 0 by linarith)) (hdisj _ hz.1)
          · exact absurd ⟨(b, t), ⟨trivial, ht', ht⟩, rfl⟩ hz.2
        · rw [hLoff z hzr, if_pos hz.1]
      · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventuallyEq_of_mem
          (Filter.inter_mem ((hUopen.pathComponentIn _).mem_nhds h) (hband.isOpen_compl.mem_nhds
            hout)) fun z hz => ?_)
        by_cases hzr : z ∈ range Φ
        · obtain ⟨⟨b, t⟩, rfl⟩ := hzr
          rcases lt_or_ge t (-1) with ht | ht
          · rw [hLΦ, hσ.eq_neg_one t ht.le]
            ring
          rcases lt_or_ge 1 t with ht' | ht'
          · exact absurd hz.1 (hdisj _ (hplus (b, t) (show (0 : ℝ) < t by linarith)))
          · exact absurd ⟨(b, t), ⟨trivial, ht, ht'⟩, rfl⟩ hz.2
        · rw [hLoff z hzr, if_neg fun h' => hdisj z h' hz.1]
      · exact absurd h hy
  refine ⟨⟨L, hLc⟩, fun p => ?_, fun y hy => ?_⟩
  · show Circle.exp (L (Φ p)) = _
    rw [hLΦ, ← Circle.exp_add]
    congr 1
    ring
  · show Circle.exp (L y) = 1
    rw [hLoff y hy]
    split_ifs
    · exact Circle.exp_two_pi
    · exact Circle.exp_zero

end Topology

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [PathConnectedSpace N]
  [LocallyPathConnectedSpace N] {x₀ : N}

/-- **A piece with connected complement.**  A surface dual to a nonzero class has a piece with a
collar whose middle does not separate, and some map in the class is constant on each of the
levels `±1` of this collar. -/
theorem IsDualSurface.exists_nonseparating_piece
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1) {S : Set N}
    (hS : IsDualSurface φ S) {c : ℕ} (hc : Surface.HasChiMinus S c) :
    ∃ (C : Set S) (g n : ℕ) (Φ : C × ℝ → N) (G : C(N, Circle)),
      Surface.IsOfType C g n 0 ∧ Surface.chiMinusOfType g n ≤ c ∧ IsOpenEmbedding Φ ∧
      IsPathConnected (Φ '' {p | p.2 = 0})ᶜ ∧
      (∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = φ γ) ∧
      ∀ p : C × ℝ, |p.2| = 1 → G (Φ p) = Circle.exp π := by
  classical
  obtain ⟨f, p, U, h, hU, hp, -, hh, hφf⟩ := hS
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := hc
  set σ : ℝ → ℝ := fun t => max (-1) (min t 1) with hσdef
  have hσ : IsSaturatingProfile σ :=
    ⟨continuous_const.max (continuous_id.min continuous_const),
      fun t ht => by simp [hσdef, ht], fun t ht => by
        simp only [hσdef]
        rw [min_eq_left (by linarith), max_eq_left ht]⟩
  obtain ⟨e, he, G, hG, hfG⟩ := exists_collapseCircle_homotopic hσ f hU hp h hh
  have hGφ : ∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = φ γ := fun γ => by
    rw [← Circle.windingNumber_eq_of_homotopic_maps hfG, hφf]
  let Φ : ∀ j, C j × ℝ → N := fun j q => e (q.1.1, q.2)
  have hΦ : ∀ j, IsOpenEmbedding (Φ j) := fun j =>
    he.comp ((hopen j).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  by_contra! hno
  apply hφ
  have hsep : ∀ j, ¬ IsPathConnected (Φ j '' {q | q.2 = 0})ᶜ := fun j hj => by
    obtain ⟨q, hq, hne⟩ := hno (C j) (g j) (n j) (Φ j) G (htype j)
      (Finset.single_le_sum (f := fun j => Surface.chiMinusOfType (g j) (n j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hΦ j) hj hGφ
    refine hne ?_
    show G (e (q.1.1, q.2)) = _
    rw [hG, collapseCircle_apply he.injective]
    rcases (abs_eq zero_le_one).1 hq with h | h <;> rw [h]
    · rw [hσ.eq_one 1 le_rfl, mul_one]
    · rw [hσ.eq_neg_one _ le_rfl]
      exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  have hlift : ∀ j, ∃ L : C(N, ℝ),
      (∀ q, Circle.exp (L (Φ j q)) = Circle.exp (π * σ q.2) * Circle.exp π) ∧
        ∀ y ∉ range (Φ j), Circle.exp (L y) = 1 := fun j => by
    have := (htype j).compactSpace
    have := (htype j).pathConnectedSpace
    exact exists_lift_of_not_isPathConnected hσ (hΦ j) (hsep j)
  choose L hLΦ hLoff using hlift
  have hexp : ∀ (s : Finset (Fin k)) (a : Fin k → ℝ),
      Circle.exp (∑ j ∈ s, a j) = ∏ j ∈ s, Circle.exp (a j) := fun s a => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih]
  have hππ : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hlog : ∀ y, Circle.exp ((∑ j, L j y) + π) = G y := by
    intro y
    rw [Circle.exp_add, hexp, hG]
    by_cases hy : y ∈ range e
    · obtain ⟨⟨s, t⟩, rfl⟩ := hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset (mem_univ s))
      have hyi : e (s, t) = Φ i (⟨s, hi⟩, t) := rfl
      rw [Finset.prod_eq_single i, collapseCircle_apply he.injective, hyi, hLΦ, mul_assoc, hππ,
        mul_one]
      · intro j _ hji
        refine hLoff j _ fun ⟨q, hq⟩ => ?_
        have : q.1.1 = s := congrArg Prod.fst (he.injective hq)
        exact (hdisj hji).le_bot ⟨q.1.2, this ▸ hi⟩
      · exact fun h => absurd (Finset.mem_univ i) h
    · rw [collapseCircle_of_notMem hy, Finset.prod_eq_one fun j _ => hLoff j y fun ⟨q, hq⟩ =>
        hy ⟨(q.1.1, q.2), hq⟩, one_mul]
  refine MonoidHom.ext fun γ => ?_
  rw [← hGφ γ, Circle.map_eq_one_of_lift G
    ⟨fun y => (∑ j, L j y) + π, (continuous_finsetSum _ fun j _ => (L j).continuous).add
      continuous_const⟩ hlog, map_one]
  rfl

/-- **The rank of the infinite cyclic covering is at most that of a piece of a dual surface.**
Let `φ` be onto, with Alexander module of finite rational rank, and let `S` be dual to it.  Then
a piece of type `(g, n)` of `S`, with a collar whose middle does not separate, has a first Betti
number that is at least this rank, and `φ` vanishes on the loops off its middle. -/
theorem IsDualSurface.exists_piece_finrank_le
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    [FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ)] {S : Set N}
    (hS : IsDualSurface φ S) {c : ℕ} (hc : Surface.HasChiMinus S c) :
    ∃ (C : Set S) (g n : ℕ) (Φ : C × ℝ → N) (G : C(N, Circle)),
      Surface.IsOfType C g n 0 ∧ Surface.chiMinusOfType g n ≤ c ∧ IsOpenEmbedding Φ ∧
      (∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = φ γ) ∧
      (∀ p : C × ℝ, |p.2| = 1 → G (Φ p) = Circle.exp π) ∧
      (∀ (a : ↥(Φ '' {p | p.2 = 0})ᶜ) (δ : FundamentalGroup ↥(Φ '' {p | p.2 = 0})ᶜ a),
        Circle.windingNumber (G a) (FundamentalGroup.map G a
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a δ)) = 1) ∧
      (0 < n → finrank ℚ (Alexander.Module φ hφ →+ ℚ) + 1 ≤ 2 * g + n) ∧
      (n = 0 → finrank ℚ (Alexander.Module φ hφ →+ ℚ) ≤ 2 * g) := by
  have hne : φ ≠ 1 := by
    rintro rfl
    obtain ⟨γ, hγ⟩ := hφ (Multiplicative.ofAdd 1)
    exact one_ne_zero (congrArg Multiplicative.toAdd hγ).symm
  obtain ⟨C, g, n, Φ, G, htype, hle, hΦ, hUp, hG, hlevel⟩ :=
    IsDualSurface.exists_nonseparating_piece hne hS hc
  refine ⟨C, g, n, Φ, G, htype, hle, hΦ, hG, hlevel, ?_⟩
  have := htype.compactSpace
  have := htype.pathConnectedSpace
  obtain ⟨b₀⟩ : Nonempty C := inferInstance
  set U := (Φ '' {p | p.2 = 0})ᶜ with hUdef
  have hK : {p : C × ℝ | p.2 = 0} = univ ×ˢ {0} := by ext p; simp
  have hUo : IsOpen U := by
    rw [hUdef, hK]
    exact ((isCompact_univ.prod isCompact_singleton).image hΦ.continuous).isClosed.isOpen_compl
  have hmem : ∀ (b : C) (r : ℝ), r ≠ 0 → Φ (b, r) ∈ U := fun b r hr ⟨q, hq, hqp⟩ =>
    hr ((congrArg Prod.snd (hΦ.injective hqp)).symm.trans hq)
  have hUc : Uᶜ = Φ '' {p | p.2 = 0} := compl_compl _
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUp
  let ip : C(C, U) := ⟨fun b => ⟨Φ (b, 1), hmem b 1 one_ne_zero⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(C, U) := ⟨fun b => ⟨Φ (b, -1), hmem b (-1) (by norm_num)⟩,
    (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let u₀ : U := ip b₀
  obtain ⟨δm⟩ : Nonempty (Path u₀ (im b₀)) := ⟨PathConnectedSpace.somePath _ _⟩
  let δp : Path u₀ (ip b₀) := Path.refl _
  let j := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)) u₀
  let kp := VanKampen.pushHom ip δp
  let km := VanKampen.pushHom im δm
  let s : FundamentalGroup N (u₀ : N) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (VanKampen.crossLoop hΦ.continuous ip im (fun _ => rfl) (fun _ => rfl) δp δm))
  have hex : ∀ (H : Type) [Group H] (F : FundamentalGroup U u₀ →* H) (h : H),
      (∀ β, h * F (kp β) * h⁻¹ = F (km β)) → ∃ Ψ : FundamentalGroup N (u₀ : N) →* H,
        Ψ.comp j = F ∧ Ψ s = h := fun H _ F h hF =>
    VanKampen.exists_monoidHom_of_collar hΦ hUo hUp hUc ip im (fun _ => rfl) (fun _ => rfl)
      δp δm F h hF
  have huniq : ∀ (H : Type) [Group H] (Ψ Ψ' : FundamentalGroup N (u₀ : N) →* H),
      Ψ.comp j = Ψ'.comp j → Ψ s = Ψ' s → Ψ = Ψ' := fun H _ Ψ Ψ' h1 h2 =>
    VanKampen.monoidHom_ext_of_collar hΦ hUo hUp hUc ip im (fun _ => rfl) (fun _ => rfl)
      δp δm h1 h2
  obtain ⟨ν, hν, hj, hνs, hrel, huniv⟩ := Alexander.exists_module_universal_of_hnn j s kp km
    (fun β => VanKampen.crossLoop_mul_map_pushHom hΦ hUp hUc ip im (fun _ => rfl) (fun _ => rfl)
      δp δm β) hex huniq
  -- the class at the base point on the collar
  obtain ⟨η⟩ : Nonempty (Path x₀ (u₀ : N)) := ⟨PathConnectedSpace.somePath _ _⟩
  set E := FundamentalGroup.fundamentalGroupMulEquivOfPath η
  let ψ : FundamentalGroup N (u₀ : N) →* Multiplicative ℤ := φ.comp E.symm.toMonoidHom
  have hψ : Function.Surjective ψ := hφ.comp E.symm.surjective
  have hw : ∀ z (δ : FundamentalGroup Circle z),
      Circle.windingNumber z δ = Circle.fundamentalGroupEquiv z δ :=
    Circle.ofAdd_round_monodromy_exp
  have hψG : ∀ γ, ψ γ = Circle.windingNumber (G u₀) (FundamentalGroup.map G u₀ γ) := fun γ => by
    obtain ⟨δ, rfl⟩ := E.surjective γ
    show φ (E.symm (E δ)) = _
    rw [E.symm_apply_apply, ← hG, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      hw, hw, Circle.fundamentalGroupEquiv_mulEquivOfPath]
  -- it is trivial on the pushed loops of the piece
  have hpush : ∀ (i : C(C, U)) (r : ℝ), |r| = 1 → (∀ b, (i b : N) = Φ (b, r)) →
      ∀ (δ : Path u₀ (i b₀)) β, ψ (j (VanKampen.pushHom i δ β)) = 1 := by
    intro i r hr hi δ β
    rw [hψG]
    refine (congrArg _ (FundamentalGroup.map_comp_apply G
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, N)) u₀ _).symm).trans ?_
    show Circle.windingNumber _ (FundamentalGroup.map _ _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
        (FundamentalGroup.map i b₀ β))) = 1
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← FundamentalGroup.map_comp_apply,
      Circle.map_eq_one_of_forall_eq _ (Circle.exp π) (fun b => by
        show G (i b : N) = _
        rw [hi]
        exact hlevel _ hr), map_one, map_one]
  -- `ν` is `± ψ`
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ γ, Multiplicative.toAdd (ν γ) = a * Multiplicative.toAdd (ψ γ) := by
    let F : FundamentalGroup U u₀ →*
        Multiplicative ℤ[T;T⁻¹] ⋊[Alexander.tAut ℤ[T;T⁻¹]] Multiplicative ℤ :=
      SemidirectProduct.inr.comp (ψ.comp j)
    obtain ⟨Ψ, hΨj, hΨs⟩ := hex _ F ⟨Multiplicative.ofAdd 1, ψ s⟩ fun β => by
      have h1 : F (kp β) = 1 := by
        show SemidirectProduct.inr (ψ (j (kp β))) = _
        rw [hpush ip 1 abs_one (fun _ => rfl) δp β, map_one]
      have h2 : F (km β) = 1 := by
        show SemidirectProduct.inr (ψ (j (km β))) = _
        rw [hpush im (-1) (by simp) (fun _ => rfl) δm β, map_one]
      rw [h1, h2, mul_one, mul_inv_cancel]
    have hright : (SemidirectProduct.rightHom.comp Ψ) = ψ := huniq _ _ _
      (by rw [MonoidHom.comp_assoc, hΨj]; exact MonoidHom.ext fun γ => rfl)
      (by show (Ψ s).right = _; rw [hΨs])
    have hc : ∀ γ δ, (Ψ (γ * δ)).left.toAdd = (Ψ γ).left.toAdd +
        (T (Multiplicative.toAdd (ψ γ)) : ℤ[T;T⁻¹]) * (Ψ δ).left.toAdd := fun γ δ => by
      rw [map_mul, SemidirectProduct.mul_left, Alexander.tAut_apply,
        show (Ψ γ).right = ψ γ from DFunLike.congr_fun hright γ]
      rfl
    have : FiniteDimensional ℚ (Alexander.Module ψ hψ →+ ℚ) :=
      LinearEquiv.finiteDimensional ((Alexander.Module.congr φ hφ ψ hψ E (MonoidHom.ext fun γ =>
        congrArg φ (E.symm_apply_apply γ))).toAddEquiv.addMonoidHomDualEquiv)
    obtain ⟨a, ha⟩ := Alexander.exists_sum_coeff_eq_mul ψ hψ (fun γ => (Ψ γ).left.toAdd) hc
    refine ⟨a, fun γ => (?_ : _ = _).trans (ha γ)⟩
    let ev : FundamentalGroup N (u₀ : N) →* Multiplicative ℤ := MonoidHom.mk'
      (fun γ => Multiplicative.ofAdd (eval₂ (RingHom.id ℤ) 1 (Ψ γ).left.toAdd)) fun γ δ => by
        rw [hc, map_add, map_mul, eval₂_T, one_zpow, Units.val_one, one_mul, ofAdd_add]
    have hev : ev = ν := huniq _ _ _ (MonoidHom.ext fun δ => by
      show Multiplicative.ofAdd (eval₂ (RingHom.id ℤ) 1 (Ψ (j δ)).left.toAdd) = ν (j δ)
      rw [show Ψ (j δ) = F δ from DFunLike.congr_fun hΨj δ, MonoidHom.mem_ker.1 (hj δ)]
      simp [F]) (by
      show Multiplicative.ofAdd (eval₂ (RingHom.id ℤ) 1 (Ψ s).left.toAdd) = ν s
      rw [hΨs, hνs]
      simp)
    rw [← hev]
    rfl
  have hker : ν.ker = ψ.ker := by
    obtain ⟨γ, hγ⟩ := hν (Multiplicative.ofAdd 1)
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := ha γ
      rw [hγ, toAdd_ofAdd, zero_mul] at this
      exact one_ne_zero this
    refine Subgroup.ext fun δ => ?_
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← toAdd_eq_zero, ha, mul_eq_zero,
      or_iff_right ha0, toAdd_eq_zero]
  let e₁ : Alexander.Module ν hν ≃+ Alexander.Module φ hφ :=
    (Alexander.Module.addEquivOfKerEq ψ hψ hν hker).trans
      (Alexander.Module.congr φ hφ ψ hψ E (MonoidHom.ext fun γ =>
        congrArg φ (E.symm_apply_apply γ))).symm.toAddEquiv
  have : FiniteDimensional ℚ (Alexander.Module ν hν →+ ℚ) :=
    LinearEquiv.finiteDimensional e₁.symm.addMonoidHomDualEquiv
  obtain ⟨r, ⟨θ⟩, hr1, hr2⟩ := htype.exists_addEquiv_abelianization b₀
  let θ' : (Additive (Abelianization (FundamentalGroup C b₀)) →+ ℚ) ≃ₗ[ℚ] (Fin r → ℚ) :=
    θ.addMonoidHomDualEquiv.trans (AddMonoidHom.piDualEquiv r)
  have : FiniteDimensional ℚ (Additive (Abelianization (FundamentalGroup C b₀)) →+ ℚ) :=
    LinearEquiv.finiteDimensional θ'.symm
  have hfin := Alexander.finrank_le_of_hnn ν hν j hj kp km hrel huniv
  rw [θ'.finrank_eq, Module.finrank_fin_fun, e₁.addMonoidHomDualEquiv.finrank_eq] at hfin
  refine ⟨fun a δ => ?_, fun hn => by have := hr1 hn; omega, fun hn => by have := hr2 hn; omega⟩
  -- the class vanishes off the middle of the piece
  obtain ⟨q⟩ : Nonempty (Path u₀ a) := ⟨PathConnectedSpace.somePath _ _⟩
  obtain ⟨δ₀, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).surjective δ
  have hmem' : j δ₀ ∈ ψ.ker := hker ▸ hj δ₀
  rw [MonoidHom.mem_ker, hψG] at hmem'
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hw,
    Circle.fundamentalGroupEquiv_mulEquivOfPath, ← hw]
  exact hmem'

end Manifold3
