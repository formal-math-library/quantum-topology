/-
Over the projective plane finitely many representations leave at most one exceptional fibre.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertProjectiveMany.Band
import Canon.Bridge.Proofs.Manifold3.SeifertProjectiveMany.DiscPart
import Canon.Bridge.Proofs.Manifold3.SeifertProjectiveMany.Points
import Canon.Lemmas.FundamentalGroup.AnnulusTorus
import Canon.Lemmas.FundamentalGroup.TwistedBandParity
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Gauge.SeifertRigid.Projective

/-!
# The projective plane with several irregular points

Let the base of an oriented closed Seifert fibred 3-manifold be the projective plane and let at
least two points of it be irregular.  The part over a disc with the irregular points and the part
over the band round it meet in an annulus times a circle; gluing homomorphisms of the two parts
gives infinitely many classes of homomorphisms of the fundamental group into `SU(2)`.

## Main result

* `Manifold3.SeifertFibration.encard_compl_regularPart_le_one_of_projectivePlane`.
-/

open Set Function Topology FundamentalGroup Matrix
open scoped Manifold
open Canon (RealProjectivePlane)
open Canon.AxisPunctures (complement)

noncomputable section

namespace Manifold3

universe v

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

set_option maxHeartbeats 1600000 in
/-- If the irregular points are at least two and the base is the projective plane, some class of
loops takes, under homomorphisms built from the solutions of the relations, all the products of
the values of two of the generators. -/
theorem SeifertFibration.exists_monoidHom_of_projectivePlane (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M)
    (hB : Nonempty (Quotient S.fibres ≃ₜ RealProjectivePlane))
    (hlt : 1 < S.regularPartᶜ.encard) :
    ∃ (L : List (ℕ × ℤ)) (b : ℤ) (x₀ : M) (a : FundamentalGroup M x₀),
      2 ≤ L.length ∧ (∀ x ∈ L, 2 ≤ x.1 ∧ IsCoprime x.2 (x.1 : ℤ)) ∧
      ∀ {G : Type v} [Group G] (H A : G), (∀ g, Commute H g) → H ^ 2 = 1 → ∀ Ys : List G,
        List.Forall₂ (fun Y x => Y ^ x.1 * H ^ x.2 = 1) Ys L → A ^ 2 * H ^ b = Ys.prod →
          ∃ (φ : FundamentalGroup M x₀ →* G) (g : G), φ a = g * (Ys.take 2).prod * g⁻¹ := by
  obtain ⟨h₀⟩ := hB
  have hCircle : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have hcompact : IsCompact (univ : Set (Quotient S.fibres)) :=
    isCompact_univ_iff.2 (S.fibreMk_surjective.compactSpace S.continuous_fibreMk)
  have hF : (S.regularPartᶜ).Finite := by
    simpa [Set.compl_eq_univ_sdiff] using S.finite_compl_regularPart_inter hM hcompact
  set n := hF.toFinset.card
  have hn : 2 ≤ n := by
    rw [hF.encard_eq_coe_toFinset_card] at hlt
    exact_mod_cast hlt
  let en : Fin n ≃ hF.toFinset := hF.toFinset.equivFin.symm
  obtain ⟨h, hh⟩ := exists_homeomorph_projectivePlane_nat h₀ (x := fun k => (en k).1)
    (Subtype.val_injective.comp en.injective)
  let j : ℂ → Quotient S.fibres := fun z => h.symm (projectiveDisc z)
  have hj : IsOpenEmbedding j := h.symm.isOpenEmbedding.comp isOpenEmbedding_projectiveDisc
  have hhj : ∀ z, h (j z) = projectiveDisc z := fun z => h.apply_symm_apply _
  have hirr : ∀ b, b ∉ S.regularPart ↔ ∃ k : Fin n, b = j ((k : ℕ) : ℂ) := by
    intro b
    constructor
    · intro hb
      obtain ⟨k, hk⟩ := en.surjective ⟨b, hF.mem_toFinset.2 hb⟩
      exact ⟨k, h.injective (by rw [hhj, ← hh k, hk])⟩
    · rintro ⟨k, rfl⟩
      have : j ((k : ℕ) : ℂ) = (en k).1 := h.injective (by rw [hhj, hh])
      exact this ▸ hF.mem_toFinset.1 (en k).2
  have hirr' : ∀ z, j z ∉ S.regularPart ↔ z ∉ complement n := fun z => by
    rw [hirr]
    simp [complement, hj.injective.eq_iff]
  -- the circle round the punctures
  set R : ℝ := (n : ℝ) + 4 with hRdef
  have hR0 : 0 < R := by positivity
  have hμmem : ∀ u : Circle, (R : ℂ) * u ∈ complement n := fun u k hk => by
    have h1 := congrArg norm hk
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR0.le,
      Complex.norm_natCast] at h1
    have : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2.le
    linarith
  let μ : C(Circle, complement n) :=
    ⟨fun u => ⟨_, hμmem u⟩, (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  obtain ⟨e, L, ι, he, hι, hL, hUc, a₀, ha₀⟩ :=
    S.exists_monoidHom_of_disc_chart.{v, _} o (n := n) ⟨0, by omega⟩ ⟨1, by omega⟩ hj hirr' μ
      (R := R⁻¹) (inv_pos.2 hR0) (inv_mul_cancel₀ hR0.ne').le fun t => by
        show (R : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) = _
        simp [Canon.AxisPunctures.endPoint, Circle.coe_exp]
  have hιj : ∀ z, S.fibreMk (ι z).1 = j z.1 := fun z => by
    rw [hι, ← he, e.apply_symm_apply]
  -- the band
  obtain ⟨J, P, hJ, hPc, hflip, hker, hcl, hop, hfull⟩ :=
    S.exists_twisted_band h (r := n) (by positivity) fun b hb => by
      by_contra hbi
      obtain ⟨k, rfl⟩ := (hirr b).1 hbi
      exact hb _ (by rw [Complex.norm_natCast]; exact_mod_cast k.2) (hhj _)
  let W : Set M := {m | ∀ v : ℂ, ‖v‖ ≤ n → h (S.fibreMk m) ≠ projectiveDisc v}
  have hWo : IsOpen W := by
    have : W = ((fun m => h (S.fibreMk m)) ⁻¹' (projectiveDisc '' Metric.closedBall 0 n))ᶜ := by
      ext m
      simp [W, eq_comm]
    rw [this]
    have := Canon.RealProjectivePlane.t2Space
    exact ((((isCompact_closedBall (0 : ℂ) n).image
      isOpenEmbedding_projectiveDisc.continuous).isClosed).preimage
        (h.continuous.comp S.continuous_fibreMk)).isOpen_compl
  have hWj : ∀ m z, S.fibreMk m = j z → (m ∈ W ↔ (n : ℝ) < ‖z‖) := fun m z hm => by
    refine ⟨fun hmW => lt_of_not_ge fun hle => hmW z hle (by rw [hm, hhj]), fun hz v hv hmv => ?_⟩
    rw [hm, hhj] at hmv
    rw [isOpenEmbedding_projectiveDisc.injective hmv] at hz
    exact hz.not_ge hv
  have hWc : IsPathConnected W := by
    have : W = P '' ((univ ×ˢ Ioo (-1) 1) ×ˢ univ) := by
      ext m
      refine (hop m).trans ⟨fun ⟨x, hx, e⟩ => ⟨x, ?_, e⟩, fun ⟨x, hx, e⟩ => ⟨x, ?_, e⟩⟩
      · simpa [abs_lt] using hx
      · simpa [abs_lt] using hx
    rw [this]
    refine IsPathConnected.image ((IsPathConnected.prod ?_ ?_)) hPc
    · exact isPathConnected_univ.prod ((convex_Ioo (-1 : ℝ) 1).isPathConnected
        ⟨0, by norm_num⟩)
    · exact isPathConnected_univ
  let U : Set M := S.fibreMk ⁻¹' range j
  have hUo : IsOpen U := hj.isOpen_range.preimage S.continuous_fibreMk
  have hUW : U ∪ W = univ := eq_univ_of_forall fun m => by
    by_cases hm : S.fibreMk m ∈ range j
    · exact Or.inl hm
    · exact Or.inr fun v _ hv => hm ⟨v, by rw [← h.symm_apply_apply (S.fibreMk m), hv]⟩
  -- the intersection
  have hzc : ∀ z : {z : ℂ // (n : ℝ) < ‖z‖}, z.1 ∈ complement n := fun z k hk => by
    have h1 := z.2
    rw [hk, Complex.norm_natCast] at h1
    have : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2.le
    linarith
  let prU : C((U ∩ W : Set M), ℂ) :=
    ⟨fun m => hj.isEmbedding.toHomeomorph.symm ⟨S.fibreMk m.1, m.2.1⟩,
      hj.isEmbedding.toHomeomorph.symm.continuous.comp
        ((S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _)⟩
  have hjpr : ∀ m, j (prU m) = S.fibreMk m.1 := fun m => congrArg Subtype.val
    (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨S.fibreMk m.1, m.2.1⟩)
  have hprn : ∀ m, (n : ℝ) < ‖prU m‖ := fun m => (hWj _ _ (hjpr m).symm).1 m.2.2
  have hprc : ∀ m : (U ∩ W : Set M), m.1 ∈ S.fibreMk ⁻¹' (j '' complement n) := fun m =>
    ⟨prU m, hzc ⟨_, hprn m⟩, hjpr m⟩
  let eT : (U ∩ W : Set M) ≃ₜ {z : ℂ // (n : ℝ) < ‖z‖} × Circle :=
    { toFun := fun m => (⟨prU m, hprn m⟩, (e ⟨m.1, hprc m⟩).2)
      invFun := fun z => ⟨(ι (⟨z.1.1, hzc z.1⟩, z.2)).1, (ι _).2,
        (hWj _ _ (hιj _)).2 z.1.2⟩
      left_inv := fun m => by
        refine Subtype.ext ?_
        have e1 : ((⟨prU m, hzc ⟨_, hprn m⟩⟩, (e ⟨m.1, hprc m⟩).2) : complement n × Circle) =
            e ⟨m.1, hprc m⟩ :=
          Prod.ext (Subtype.ext (hj.injective ((hjpr m).trans (he ⟨m.1, hprc m⟩).symm))) rfl
        show (ι (⟨prU m, _⟩, _)).1 = m.1
        rw [e1, hι, e.symm_apply_apply]
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext (hj.injective ((hjpr _).trans (hιj _)))) ?_
        show (e ⟨(ι _).1, _⟩).2 = z.2
        simp only [hι, Subtype.coe_eta, e.apply_symm_apply]
      continuous_toFun := (prU.continuous.subtype_mk _).prodMk
        (continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _)))
      continuous_invFun := (continuous_subtype_val.comp (ι.continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).subtype_mk _)).prodMk
          continuous_snd))).subtype_mk _ }
  have hμn : ∀ u, (n : ℝ) < ‖(μ u : ℂ)‖ := fun u => by
    show (n : ℝ) < ‖(R : ℂ) * u‖
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR0.le]
    linarith
  have hιT : ∀ p : Circle × Circle, (ι (μ p.1, p.2)).1 ∈ U ∩ W := fun p =>
    ⟨(ι _).2, (hWj _ _ (hιj _)).2 (hμn p.1)⟩
  let ιT : C(Circle × Circle, (U ∩ W : Set M)) :=
    ⟨fun p => ⟨_, hιT p⟩, (continuous_subtype_val.comp (ι.continuous.comp
      ((μ.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩
  have heT : ∀ p, ((eT (ιT p)).1 : ℂ) = (R : ℂ) * p.1 ∧ (eT (ιT p)).2 = p.2 := fun p => by
    refine ⟨hj.injective ((hjpr _).trans (hιj _)), ?_⟩
    show (e ⟨(ι (μ p.1, p.2)).1, _⟩).2 = p.2
    simp only [hι, Subtype.coe_eta, e.apply_symm_apply]
  have hTc : IsPathConnected (U ∩ W) := by
    have : PathConnectedSpace {z : ℂ // (n : ℝ) < ‖z‖} := by
      have h2 : {z : ℂ | (n : ℝ) < ‖z‖} =
          (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ioi (n : ℝ) ×ˢ univ) := by
        ext z
        constructor
        · intro hz
          have hz0 : z ≠ 0 := by
            rintro rfl
            have : (n : ℝ) < 0 := by simpa using hz
            linarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨(‖z‖, Jordan.dir z), ⟨hz, mem_univ _⟩, by
            simp only [Jordan.coe_dir hz0]
            exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0))⟩
        · rintro ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩
          have ht' : (n : ℝ) < t := ht
          show (n : ℝ) < ‖(t : ℂ) * u‖
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg ((Nat.cast_nonneg n).trans ht'.le)]
          exact ht'
      refine isPathConnected_iff_pathConnectedSpace.1
        (show IsPathConnected {z : ℂ | (n : ℝ) < ‖z‖} from ?_)
      rw [h2]
      exact IsPathConnected.image
        (((convex_Ioi (n : ℝ)).isPathConnected ⟨n + 1, by simp⟩).prod
          (@isPathConnected_univ Circle _ hCircle))
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
    exact isPathConnected_iff_pathConnectedSpace.2
      (eT.symm.surjective.pathConnectedSpace eT.symm.continuous)
  set x₀ : M := (ι (μ 1, 1)).1 with hx₀
  have hxU : x₀ ∈ U := (ι _).2
  have hxW : x₀ ∈ W := (hιT (1, 1)).2
  -- the degree and the parity on the band
  obtain ⟨ε, hεc, hεd⟩ := exists_projective_turn
  let εW : C(W, Circle) := ⟨fun m => ε (h (S.fibreMk m.1)),
    hεc.comp_continuous (h.continuous.comp (S.continuous_fibreMk.comp continuous_subtype_val))
      fun m hm => m.2 0 (by simp) (hm.trans projectiveDisc_zero.symm)⟩
  let incT : C((U ∩ W : Set M), W) := ContinuousMap.inclusion inter_subset_right
  let ℓ : C(Circle, W) := incT.comp (ιT.comp (sliceRight 1))
  let s : C(Circle, W) := incT.comp (ιT.comp (sliceLeft 1))
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  let deg : FundamentalGroup W ⟨x₀, hxW⟩ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (εW ⟨x₀, hxW⟩)).toMonoidHom.comp
      (FundamentalGroup.map εW ⟨x₀, hxW⟩)
  have hdegℓ : deg (FundamentalGroup.map ℓ 1 gen) = 1 := by
    have hc : εW.comp ℓ = ContinuousMap.const Circle (εW (ℓ 1)) := ContinuousMap.ext fun u => by
      show ε (h (S.fibreMk (ι (μ 1, u)).1)) = ε (h (S.fibreMk (ι (μ 1, 1)).1))
      rw [hιj, hιj]
    refine (congrArg (Circle.fundamentalGroupEquiv (εW (ℓ 1)))
      (map_comp_apply εW ℓ 1 gen).symm).trans ?_
    refine (Circle.fundamentalGroupEquiv_map (εW.comp ℓ) 1 gen).trans ?_
    rw [hgen, hc, Circle.degree_const, zpow_zero]
  have hdegs : deg (FundamentalGroup.map s 1 gen) = Multiplicative.ofAdd 2 := by
    have hc : εW.comp s = ⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ :=
      ContinuousMap.ext fun u => by
        show ε (h (S.fibreMk (ι (μ u, 1)).1)) = u ^ (2 : ℤ)
        rw [hιj, hhj, hεd _ (fun h0 => ?_), zpow_ofNat]
        · show Jordan.dir ((R : ℂ) * u) ^ 2 = u ^ 2
          rw [Jordan.dir_ofReal_mul hR0]
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR0.ne') (Circle.coe_ne_zero u) h0
    refine (congrArg (Circle.fundamentalGroupEquiv (εW (s 1)))
      (map_comp_apply εW s 1 gen).symm).trans ?_
    refine (Circle.fundamentalGroupEquiv_map (εW.comp s) 1 gen).trans ?_
    rw [hgen, hc, Circle.degree_zpow, ← ofAdd_zsmul]
    rfl
  have hWsub : ∀ m ∈ W, m ∈ P '' {x | |x.1.2| ≤ 1} := fun m hm => by
    obtain ⟨x, hx, rfl⟩ := (hop m).1 hm
    exact ⟨x, hx.le, rfl⟩
  let incC : C(W, P '' {x | |x.1.2| ≤ 1}) := ⟨fun m => ⟨m.1, hWsub _ m.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  obtain ⟨x₁, hx₁, hx₁m⟩ := (hop x₀).1 hxW
  obtain ⟨χ, hχ⟩ := exists_parity_of_twisted_band hPc hJ hflip hker (b := x₁.1) hx₁.le
    (incC.comp ℓ) (fun u u' he' => by
      have h1 : ι (μ 1, u) = ι (μ 1, u') := Subtype.ext (congrArg Subtype.val he' :)
      have h2 : e.symm (μ 1, u) = e.symm (μ 1, u') :=
        Subtype.ext (by rw [← hι, ← hι, h1])
      exact (Prod.ext_iff.1 (e.symm.injective h2)).2)
    fun u => by
      obtain ⟨v, hv⟩ := hfull x₁ hx₁.le (ι (μ 1, u)).1 (by rw [hx₁m, hx₀, hιj, hιj])
      exact ⟨v, hv.symm⟩
  let par : FundamentalGroup W ⟨x₀, hxW⟩ →* Multiplicative (ZMod 2) :=
    χ.comp (FundamentalGroup.map incC ⟨x₀, hxW⟩)
  have hparℓ : par (FundamentalGroup.map ℓ 1 gen) ≠ 1 := fun h1 =>
    hχ ((congrArg χ (map_comp_apply incC ℓ 1 gen)).trans h1)
  let b : ℤ := if par (FundamentalGroup.map s 1 gen) = 1 then 0 else 1
  refine ⟨List.ofFn L, b, x₀, FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ a₀,
    by rw [List.length_ofFn]; exact hn, fun x hx => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact hL k
  intro G _ H A hH hH2 Ys hYs hprod
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin n → G, List.ofFn Y = Ys := by
    have hlen : Ys.length = n := by simpa using hYs.length_eq
    exact ⟨fun k => Ys[(k : ℕ)]'(k.2.trans_eq hlen.symm),
      List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by simp⟩
  obtain ⟨θ, hθℓ, hθs, g, hg⟩ := ha₀ H hH Y fun k => by
    have := (List.forall₂_iff_get.1 hYs).2 k (by simp) (by simp)
    simpa using this
  let η : Multiplicative (ZMod 2) →* G :=
    { toFun := fun z => if z = 1 then 1 else H
      map_one' := if_pos rfl
      map_mul' := fun z w => by
        have hz : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
        have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
        have hHH : H * H = 1 := by rw [← sq, hH2]
        rcases hz z with rfl | rfl <;> rcases hz w with rfl | rfl <;> simp [h11, hHH] }
  have hcomm : ∀ z w, Commute ((zpowersHom G A) z) (η w) := fun z w => by
    show Commute _ (if w = 1 then 1 else H)
    split_ifs
    · exact Commute.one_right _
    · exact (hH _).symm
  let θW : FundamentalGroup W ⟨x₀, hxW⟩ →* G :=
    ((zpowersHom G A).noncommCoprod η hcomm).comp (deg.prod par)
  have hθW : ∀ a, θW a = A ^ (deg a).toAdd * if par a = 1 then 1 else H := fun a => rfl
  have hWℓ : θW (FundamentalGroup.map ℓ 1 gen) = H := by
    refine (hθW _).trans ?_
    rw [if_neg hparℓ, hdegℓ, toAdd_one, zpow_zero, one_mul]
  have hWs : θW (FundamentalGroup.map s 1 gen) = A ^ 2 * H ^ b := by
    refine (hθW _).trans ?_
    rw [hdegs, toAdd_ofAdd, zpow_ofNat]
    simp only [b]
    split_ifs <;> simp
  obtain ⟨φ, ⟨hφU, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hUo hWo hUW hUc hWc hTc hxU hxW
    θ θW fun c => by
      refine DFunLike.congr_fun (monoidHom_eq_of_annulus (Nat.cast_nonneg n)
        (show (n : ℝ) < R by linarith) eT ιT heT
        (θ.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _))
        (θW.comp (FundamentalGroup.map incT _)) ?_ ?_) c
      · refine ((congrArg θ (map_comp_apply _ (ιT.comp (sliceLeft 1)) 1 gen).symm).trans
          (hθs.trans hprod.symm)).trans ?_
        exact ((congrArg θW (map_comp_apply incT (ιT.comp (sliceLeft 1)) 1 gen).symm).trans
          hWs).symm
      · refine ((congrArg θ (map_comp_apply _ (ιT.comp (sliceRight 1)) 1 gen).symm).trans
          hθℓ).trans ?_
        exact ((congrArg θW (map_comp_apply incT (ιT.comp (sliceRight 1)) 1 gen).symm).trans
          hWℓ).symm
  refine ⟨φ, g, ((DFunLike.congr_fun hφU a₀).trans hg).trans ?_⟩
  have key : ∀ (m : ℕ) (hm : 2 ≤ m) (Z : Fin m → G),
      Z ⟨0, by omega⟩ * Z ⟨1, by omega⟩ = ((List.ofFn Z).take 2).prod := by
    intro m hm Z
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp [List.ofFn_succ]
  rw [key n hn Y]

/-- **Several exceptional fibres over the projective plane.**  An oriented closed 3-manifold with
a Seifert fibration over the projective plane whose homomorphisms into `SU(2)` fall into finitely
many classes has at most one irregular point in the base. -/
theorem SeifertFibration.encard_compl_regularPart_le_one_of_projectivePlane [ConnectedSpace M]
    (S : SeifertFibration M) (o : Manifold.Orientation (𝓡 3) M)
    (hB : Nonempty (Quotient S.fibres ≃ₜ RealProjectivePlane)) {x : M}
    (hfin : ∃ T : Finset (FundamentalGroup M x →* specialUnitaryGroup (Fin 2) ℂ),
      ∀ φ : FundamentalGroup M x →* _, ∃ ψ ∈ T, ∃ g, ∀ a, φ a = g * ψ a * g⁻¹) :
    S.regularPartᶜ.encard ≤ 1 := by
  classical
  by_contra hlt
  obtain ⟨L, b, x₀, a, hlen, hL, hlift⟩ :=
    S.exists_monoidHom_of_projectivePlane o hB (not_le.1 hlt)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  obtain ⟨T, hT⟩ := hfin
  refine Gauge.not_finite_representations_of_projective hlen hL b a hlift
    ⟨T.image fun ψ => ψ.comp e.symm.toMonoidHom, fun φ => ?_⟩
  obtain ⟨ψ, hψ, g, hg⟩ := hT (φ.comp e.toMonoidHom)
  exact ⟨_, Finset.mem_image_of_mem _ hψ, g, fun c => by simpa using hg (e.symm c)⟩

end Manifold3
