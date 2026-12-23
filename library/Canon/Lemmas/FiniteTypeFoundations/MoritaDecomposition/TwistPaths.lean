import Canon.Lemmas.Surface.AnnulusTwist
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The twist of a band with a height, on loops

Let `b` be an embedded band `Circle × [0, 1]` in a space `S` and `h` a continuous function on `S`
which is the height on the band and takes values in `[0, 1]` only there.  Let `f` be a map which is
the twist by `s` whole turns on the band and the identity off it.  It fixes the part of height at
most `1 / 3`.  On loops of height at least `t ≤ 1 / 3`, based on the circle at height `t`, it is
the conjugation by `s` turns round that circle.

## Main results

* `FiniteTypeFoundations.BandTwist.map_eq_self`: the points fixed.
* `FiniteTypeFoundations.BandTwist.map_eq_conj_of_ge`: the loops of the other side.
* `FiniteTypeFoundations.BandTwist.coreClass_eq_zpow`: the turns are the powers of the circle.
-/

open Set Topology Function unitInterval

noncomputable section

namespace FiniteTypeFoundations.BandTwist

variable {S : Type*} [TopologicalSpace S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- The function `h` is a height of the band `b` on the whole space. -/
structure IsHeight (b : Circle × Icc (0 : ℝ) 1 → S) (h : S → ℝ) : Prop where
  isEmbedding : IsEmbedding b
  continuous : Continuous h
  apply_band : ∀ p, h (b p) = p.2
  mem_range : ∀ x, h x ∈ Icc (0 : ℝ) 1 → x ∈ range b

/-- The height of the core. -/
def coreHeight : Icc (0 : ℝ) 1 :=
  ⟨1 / 6, by norm_num, by norm_num⟩

/-- The core as a circle in the side of lower height. -/
def lowerCore (hb : IsHeight b h) :
    C(Circle, {x | h x ≤ 1 / 6}) :=
  ⟨fun z => ⟨b (z, coreHeight), (hb.apply_band _).le⟩,
    (hb.isEmbedding.continuous.comp
      (Continuous.prodMk continuous_id continuous_const)).subtype_mk _⟩

/-- The band is the part of heights in `[0, 1]`. -/
theorem IsHeight.range_eq (hb : IsHeight b h) : range b = h ⁻¹' Icc 0 1 := by
  refine Subset.antisymm ?_ hb.mem_range
  rintro _ ⟨p, rfl⟩
  rw [mem_preimage, hb.apply_band]
  exact p.2.2

/-- The map which turns the circle at height `t` of the band by `θ t` and fixes the rest. -/
def turn (b : Circle × Icc (0 : ℝ) 1 → S) (θ : ℝ → ℝ) : S → S :=
  Function.extend b (fun p => b (p.1 * Circle.exp (θ p.2), p.2)) id

/-- The formula on the band. -/
theorem turn_band (hb : IsHeight b h) (θ : ℝ → ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    turn b θ (b p) = b (p.1 * Circle.exp (θ p.2), p.2) :=
  hb.isEmbedding.injective.extend_apply _ _ p

omit [TopologicalSpace S] in
/-- The turn fixes the points off the band. -/
theorem turn_of_notMem (θ : ℝ → ℝ) {x : S} (hx : x ∉ range b) : turn b θ x = x :=
  Function.extend_apply' _ _ x hx

/-- A turn by whole turns at the height of a point fixes it. -/
theorem turn_eq_self (hb : IsHeight b h) {θ : ℝ → ℝ} {x : S}
    (hx : h x ∈ Icc (0 : ℝ) 1 → Circle.exp (θ (h x)) = 1) : turn b θ x = x := by
  by_cases hxb : x ∈ range b
  · obtain ⟨p, rfl⟩ := hxb
    rw [hb.apply_band] at hx
    rw [turn_band hb, hx p.2.2, mul_one]
  · exact turn_of_notMem θ hxb

/-- Turns with the same angles up to whole turns agree. -/
theorem turn_congr (hb : IsHeight b h) {θ θ' : ℝ → ℝ} {x : S}
    (hx : h x ∈ Icc (0 : ℝ) 1 → Circle.exp (θ (h x)) = Circle.exp (θ' (h x))) :
    turn b θ x = turn b θ' x := by
  by_cases hxb : x ∈ range b
  · obtain ⟨p, rfl⟩ := hxb
    rw [hb.apply_band] at hx
    rw [turn_band hb, turn_band hb, hx p.2.2]
  · rw [turn_of_notMem θ hxb, turn_of_notMem θ' hxb]

/-- A family of turns which are whole turns at the heights in a closed set `T` is continuous on
the part of heights in `T ∪ [0, 1]`. -/
theorem continuousOn_turn (hb : IsHeight b h) {Y : Type*} [TopologicalSpace Y] {θ : Y → ℝ → ℝ}
    (hθ : Continuous fun q : Y × ℝ => θ q.1 q.2) {T : Set ℝ} (hT : IsClosed T)
    (h1 : ∀ y, ∀ t ∈ T, Circle.exp (θ y t) = 1) :
    ContinuousOn (fun q : Y × S => turn b (θ q.1) q.2) {q | h q.2 ∈ T ∪ Icc 0 1} := by
  have hA : IsClosed {q : Y × S | h q.2 ∈ T} := hT.preimage (hb.continuous.comp continuous_snd)
  have hB : IsClosed {q : Y × S | h q.2 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (hb.continuous.comp continuous_snd)
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · exact continuousOn_snd.congr fun q hq => turn_eq_self hb fun _ => h1 q.1 _ hq
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hmem : ∀ q : {q : Y × S | h q.2 ∈ Icc (0 : ℝ) 1}, q.1.2 ∈ range b := fun q =>
      hb.mem_range _ q.2
    have hp : Continuous fun q : {q : Y × S | h q.2 ∈ Icc (0 : ℝ) 1} =>
        hb.isEmbedding.toHomeomorph.symm ⟨q.1.2, hmem q⟩ :=
      hb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hq : ∀ q : {q : Y × S | h q.2 ∈ Icc (0 : ℝ) 1},
        b (hb.isEmbedding.toHomeomorph.symm ⟨q.1.2, hmem q⟩) = q.1.2 := fun q =>
      congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply _)
    refine (hb.isEmbedding.continuous.comp ((((hp.fst).mul
      (Circle.exp.continuous.comp (hθ.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp hp.snd))))).prodMk hp.snd))).congr fun q => ?_
    change _ = turn b (θ q.1.1) q.1.2
    conv_rhs => rw [← hq q, turn_band hb]
    rfl

/-! ### Lifts to the strip -/

/-- The strip over the band, `(θ, t) ↦ b (exp θ, t)`. -/
def cylinder (hb : IsHeight b h) : C(ℝ × ℝ, S) where
  toFun q := b (Circle.exp q.1, projIcc 0 1 zero_le_one q.2)
  continuous_toFun := hb.isEmbedding.continuous.comp
    ((Circle.exp.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))

/-- Paths which lift to the strip with the same ends are homotopic. -/
theorem homotopic_of_lift (hb : IsHeight b h) {x y : S} (γ₀ γ₁ : Path x y) {a c : ℝ × ℝ}
    (c₀ c₁ : Path a c) (h₀ : ∀ t, γ₀ t = cylinder hb (c₀ t))
    (h₁ : ∀ t, γ₁ t = cylinder hb (c₁ t)) : γ₀.Homotopic γ₁ := by
  have hx : x = cylinder hb a := by simpa using h₀ 0
  have hy : y = cylinder hb c := by simpa using h₀ 1
  have e₀ : γ₀ = (c₀.map (cylinder hb).continuous).cast hx hy := by
    ext t
    exact h₀ t
  have e₁ : γ₁ = (c₁.map (cylinder hb).continuous).cast hx hy := by
    ext t
    exact h₁ t
  rw [e₀, e₁]
  exact ((SimplyConnectedSpace.paths_homotopic c₀ c₁).map (cylinder hb)).pathCast hx hy

/-- The loop which runs `n` times round the circle at height `t`. -/
def coreLoop (hb : IsHeight b h) (t : Icc (0 : ℝ) 1) (n : ℤ) : Path (b (1, t)) (b (1, t)) :=
  ((Path.segment (E := ℝ × ℝ) (0, (t : ℝ)) (2 * Real.pi * n, (t : ℝ))).map
    (cylinder hb).continuous).cast
    (congrArg b (Prod.ext Circle.exp_zero.symm (projIcc_val zero_le_one t).symm))
    (congrArg b (Prod.ext (by
      change 1 = Circle.exp (2 * Real.pi * n)
      rw [show 2 * Real.pi * (n : ℝ) = n * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi])
      (projIcc_val zero_le_one t).symm))

/-- The formula for the loop round the circle. -/
theorem coreLoop_apply (hb : IsHeight b h) (t : Icc (0 : ℝ) 1) (n : ℤ) (u : I) :
    coreLoop hb t n u = b (Circle.exp (2 * Real.pi * n * u), t) := by
  change b (Circle.exp (AffineMap.lineMap (k := ℝ) ((0 : ℝ), (t : ℝ)) (2 * Real.pi * n, (t : ℝ))
    (u : ℝ)).1, projIcc 0 1 zero_le_one (AffineMap.lineMap (k := ℝ) ((0 : ℝ), (t : ℝ))
    (2 * Real.pi * n, (t : ℝ)) (u : ℝ)).2) = _
  refine congrArg b (Prod.ext (congrArg Circle.exp ?_) ?_)
  · simp [AffineMap.lineMap_apply_module, mul_comm]
  · rw [show (AffineMap.lineMap (k := ℝ) ((0 : ℝ), (t : ℝ)) (2 * Real.pi * n, (t : ℝ))
      (u : ℝ)).2 = (t : ℝ) by simp [AffineMap.lineMap_apply_module]; ring, projIcc_val]

/-- Turns round a circle compose by addition. -/
theorem coreLoop_add (hb : IsHeight b h) (t : Icc (0 : ℝ) 1) (m n : ℤ) :
    ((coreLoop hb t m).trans (coreLoop hb t n)).Homotopic (coreLoop hb t (m + n)) := by
  refine homotopic_of_lift hb _ _
    ((Path.segment (E := ℝ × ℝ) (0, (t : ℝ)) (2 * Real.pi * m, (t : ℝ))).trans
      (Path.segment (E := ℝ × ℝ) (2 * Real.pi * m, (t : ℝ)) (2 * Real.pi * (m + n : ℤ), (t : ℝ))))
    (Path.segment (E := ℝ × ℝ) (0, (t : ℝ)) (2 * Real.pi * (m + n : ℤ), (t : ℝ))) (fun u => ?_)
    fun u => rfl
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with hu
  · rfl
  · rw [coreLoop_apply]
    set v : ℝ := 2 * (u : ℝ) - 1
    change _ = b (Circle.exp (AffineMap.lineMap (k := ℝ) (2 * Real.pi * (m : ℝ), (t : ℝ))
      (2 * Real.pi * (m + n : ℤ), (t : ℝ)) v).1, projIcc 0 1 zero_le_one (AffineMap.lineMap
      (k := ℝ) (2 * Real.pi * (m : ℝ), (t : ℝ)) (2 * Real.pi * (m + n : ℤ), (t : ℝ)) v).2)
    refine congrArg b (Prod.ext ?_ ?_)
    · have hm : Circle.exp (2 * Real.pi * m) = 1 := by
        rw [show 2 * Real.pi * (m : ℝ) = m * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi]
      rw [show (AffineMap.lineMap (k := ℝ) (2 * Real.pi * (m : ℝ), (t : ℝ))
        (2 * Real.pi * (m + n : ℤ), (t : ℝ)) v).1 = 2 * Real.pi * m + 2 * Real.pi * n * v by
          simp [AffineMap.lineMap_apply_module]; ring, Circle.exp_add, hm, one_mul]
    · rw [show (AffineMap.lineMap (k := ℝ) (2 * Real.pi * (m : ℝ), (t : ℝ))
        (2 * Real.pi * (m + n : ℤ), (t : ℝ)) v).2 = (t : ℝ) by
          simp [AffineMap.lineMap_apply_module]; ring, projIcc_val]

/-- The class of the loop round the circle. -/
def coreClass (hb : IsHeight b h) (t : Icc (0 : ℝ) 1) (n : ℤ) : FundamentalGroup S (b (1, t)) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coreLoop hb t n))

/-- The class of `n` turns is the `n`-th power of that of one turn. -/
theorem coreClass_eq_zpow (hb : IsHeight b h) (t : Icc (0 : ℝ) 1) (n : ℤ) :
    coreClass hb t n = coreClass hb t 1 ^ n := by
  let φ : Multiplicative ℤ →* FundamentalGroup S (b (1, t)) :=
    MonoidHom.mk' (fun k => coreClass hb t (Multiplicative.toAdd k)) fun i j => by
      change coreClass hb t (Multiplicative.toAdd i + Multiplicative.toAdd j) = _
      rw [add_comm]
      exact (Path.Homotopic.Quotient.eq.2 (coreLoop_add hb t _ _)).symm
  have h1 := map_zpow φ (Multiplicative.ofAdd 1) n
  rw [← ofAdd_zsmul, zsmul_one, Int.cast_id] at h1
  exact h1

/-! ### The twist -/

variable (hb : IsHeight b h) {s : ℤ} {f : C(S, S)}

include hb

/-- The twist is a turn. -/
theorem eq_turn (hfe : ∀ p, f (b p) = b (Surface.AnnulusTwist.twist s p))
    (hfo : ∀ x, x ∉ range b → f x = x) (x : S) :
    f x = turn b (fun t => 2 * Real.pi * s * Surface.AnnulusTwist.profile t) x := by
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    rw [hfe, turn_band hb, Surface.AnnulusTwist.twist_apply]
  · rw [hfo x hx, turn_of_notMem _ hx]

/-- The twist fixes the points of height at most `1 / 3` or at least `2 / 3`. -/
theorem map_eq_self (hfe : ∀ p, f (b p) = b (Surface.AnnulusTwist.twist s p))
    (hfo : ∀ x, x ∉ range b → f x = x) {x : S} (hx : h x ≤ 1 / 3 ∨ 2 / 3 ≤ h x) : f x = x := by
  refine (eq_turn hb hfe hfo x).trans (turn_eq_self hb fun _ => ?_)
  rcases hx with hx | hx
  · rw [Surface.AnnulusTwist.profile_of_le hx, mul_zero, Circle.exp_zero]
  · rw [Surface.AnnulusTwist.profile_of_ge hx, mul_one,
      show 2 * Real.pi * (s : ℝ) = s * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi]

/-- On loops of height at least `t ≤ 1 / 3` based on the circle at that height, the twist is the
conjugation by `s` turns round the circle. -/
theorem map_eq_conj_of_ge (hfe : ∀ p, f (b p) = b (Surface.AnnulusTwist.twist s p))
    (hfo : ∀ x, x ∉ range b → f x = x) {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ≤ 1 / 3)
    (γ : Path (b (1, t)) (b (1, t))) (hγ : ∀ u, (t : ℝ) ≤ h (γ u)) (hfx : f (b (1, t)) = b (1, t)) :
    FundamentalGroup.mapOfEq f hfx (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (coreClass hb t 1 ^ s)⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) * coreClass hb t 1 ^ s := by
  have hρ := Surface.AnnulusTwist.contDiff_profile.continuous
  let θ : I → ℝ → ℝ := fun u r =>
    2 * Real.pi * s * (Surface.AnnulusTwist.profile r - 1) * (1 - u)
  have hmem : ∀ v, h (γ v) ∈ Ici (2 / 3) ∪ Icc 0 1 := fun v => by
    rcases le_or_gt (2 / 3) (h (γ v)) with hv | hv
    · exact .inl hv
    · exact .inr ⟨t.2.1.trans (hγ v), by linarith⟩
  have hθ : Continuous fun q : I × ℝ => θ q.1 q.2 :=
    ((continuous_const.mul ((hρ.comp continuous_snd).sub continuous_const)).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
  have hθT : ∀ u, ∀ r ∈ Ici (2 / 3 : ℝ), Circle.exp (θ u r) = 1 := fun u r hr => by
    change Circle.exp (2 * Real.pi * s * (Surface.AnnulusTwist.profile r - 1) * (1 - u)) = 1
    rw [Surface.AnnulusTwist.profile_of_ge hr, sub_self, mul_zero, zero_mul, Circle.exp_zero]
  have hon := continuousOn_turn hb hθ isClosed_Ici hθT
  have hγ2 : Continuous fun q : I × I => (q.1, γ q.2) :=
    continuous_fst.prodMk (γ.continuous.comp continuous_snd)
  have hFc := hon.comp_continuous hγ2 fun q => hmem q.2
  let F : C(I × I, S) := ⟨fun q => turn b (θ q.1) (γ q.2), hFc⟩
  -- the two ends of the family and its track
  have hs : Circle.exp (2 * Real.pi * s) = 1 := by
    rw [show 2 * Real.pi * (s : ℝ) = s * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi]
  have h0 : ∀ v, F (0, v) = f (γ v) := fun v => by
    change turn b (θ 0) (γ v) = _
    rw [eq_turn hb hfe hfo (γ v)]
    refine turn_congr hb fun _ => ?_
    rw [show θ 0 (h (γ v)) = 2 * Real.pi * s * Surface.AnnulusTwist.profile (h (γ v)) -
      2 * Real.pi * s by simp [θ]; ring, Circle.exp_sub, hs, div_one]
  have h1 : ∀ v, F (1, v) = γ v := fun v => turn_eq_self hb fun _ => by simp [θ]
  have htrack : ∀ u, F (u, 0) = coreLoop hb t s u := fun u => by
    change turn b (θ u) (γ 0) = _
    rw [γ.source, turn_band hb, coreLoop_apply, one_mul]
    refine congrArg b (Prod.ext ?_ rfl)
    rw [show θ u t = 2 * Real.pi * s * u - 2 * Real.pi * s by
      simp only [θ, Surface.AnnulusTwist.profile_of_le ht]; ring, Circle.exp_sub, hs, div_one]
  have htrack' : ∀ u, F (u, 1) = coreLoop hb t s u := fun u => by
    rw [← htrack u]
    change turn b (θ u) (γ 1) = turn b (θ u) (γ 0)
    rw [γ.source, γ.target]
  -- in the square the side is homotopic to the three others
  let idI : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hsq : (((Path.refl (0 : I)).prod idI)).Homotopic
      ((idI.prod (Path.refl 0)).trans (((Path.refl 1).prod idI).trans
        (idI.symm.prod (Path.refl 1)))) := SimplyConnectedSpace.paths_homotopic _ _
  have hF00 : b (1, t) = F (0, 0) := ((htrack 0).trans (coreLoop hb t s).source).symm
  have hF01 : b (1, t) = F (0, 1) := ((htrack' 0).trans (coreLoop hb t s).source).symm
  have hmap := (hsq.map F).pathCast hF00 hF01
  let C := coreLoop hb t s
  have e0 : ((γ.map f.continuous).cast hfx.symm hfx.symm) =
      (((Path.refl (0 : I)).prod idI).map F.continuous).cast hF00 hF01 := by
    ext v
    exact (h0 v).symm
  have e1 : (C.trans (γ.trans C.symm)) =
      (((idI.prod (Path.refl 0)).trans (((Path.refl 1).prod idI).trans
        (idI.symm.prod (Path.refl 1)))).map F.continuous).cast hF00 hF01 := by
    ext v
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · exact (htrack _).symm
    · exact (h1 _).symm
    · exact (htrack' _).symm
  have key : ((γ.map f.continuous).cast hfx.symm hfx.symm).Homotopic
      (C.trans (γ.trans C.symm)) := by
    rw [e0, e1]
    exact hmap
  rw [← coreClass_eq_zpow hb, FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.eq.2 key

end FiniteTypeFoundations.BandTwist
