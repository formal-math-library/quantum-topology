/-
A side of a torus less the disc which compresses the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutSides
import Canon.Lemmas.Topology.UnitInterval

/-!
# A side of a torus less a compressing disc

Let the first coordinate circle of a cut torus bound a thick disc in the first side `A`.  Then the
group of `A` is the free product of the group of `A` less the disc and an infinite cyclic group,
whose generator is the image of a class of the torus which generates its group with the circle.

## Main definitions

* `Manifold3.CyclicSurgery.circleClass`: the class of the first coordinate circle.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_free_splitting`
-/

noncomputable section

open Set Topology Function Metric VanKampen

namespace Manifold3.CyclicSurgery

/-- The class of the first coordinate circle of the torus. -/
def circleClass : FundamentalGroup (Circle × Circle) (1, 1) :=
  (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)

/-- The first coordinate circle at another height is the image of a loop of the circle. -/
theorem exists_map_eq_circleClass :
    ∃ g : FundamentalGroup Circle 1, FundamentalGroup.map
      ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle (1 : Circle))) 1 g =
        circleClass := by
  let i : C(Circle, Circle × Circle) :=
    (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)
  let g : FundamentalGroup Circle 1 :=
    (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)
  refine ⟨g, (MulEquiv.eq_symm_apply _).2 (Prod.ext ?_ ?_)⟩
  · show Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (i 1) (FundamentalGroup.map i 1 g)) = _
    rw [← FundamentalGroup.map_comp_apply]
    exact (congrArg (Circle.fundamentalGroupEquiv 1) (FundamentalGroup.map_id_apply 1 g)).trans
      (MulEquiv.apply_symm_apply _ _)
  · show Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.snd (i 1) (FundamentalGroup.map i 1 g)) = 1
    rw [← FundamentalGroup.map_comp_apply]
    exact (congrArg (Circle.fundamentalGroupEquiv 1) (FundamentalGroup.map_eq_one_of_nullhomotopic
      (ContinuousMap.snd.comp i) ⟨1, .refl _⟩ 1 g)).trans (map_one _)

namespace IsTorusCut

variable {W : Type} [TopologicalSpace W] {e : (Circle × Circle) × ℝ → W} {A B : Set W}

/-- **The side with the disc.**  Its group is the free product of a group `K` (of the side less
the disc) and an infinite cyclic group on the image of a class `γ` of the torus. -/
theorem exists_free_splitting [T2Space W] [PathConnectedSpace W] (hc : IsTorusCut e A B)
    {d : ℂ × ℝ → W} (hd : IsOpenEmbedding d) (hA : ∀ p, d p ∈ A ↔ ‖p.1‖ ≤ 1)
    (hlev : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {b : Circle} (hb : b ≠ 1)
    (hrim : ∀ ζ : Circle, e ((ζ, b), 0) = d ((ζ : ℂ), 0)) :
    FundamentalGroup.map hc.leftTorus (1, 1) circleClass = 1 ∧
      ∃ (K : Type) (_ : Group K)
        (j : K →* FundamentalGroup A (hc.leftTorus (1, 1)))
        (γ : FundamentalGroup (Circle × Circle) (1, 1)),
        (∀ P, ∃ m n : ℤ, P = circleClass ^ m * γ ^ n) ∧
        (∀ (H : Type) [Group H] (F : K →* H) (g : H),
          ∃ Ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H,
            Ψ.comp j = F ∧ Ψ (FundamentalGroup.map hc.leftTorus (1, 1) γ) = g) ∧
        ∀ (H : Type) [Group H] (Ψ₁ Ψ₂ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H),
          Ψ₁.comp j = Ψ₂.comp j →
            Ψ₁ (FundamentalGroup.map hc.leftTorus (1, 1) γ) =
              Ψ₂ (FundamentalGroup.map hc.leftTorus (1, 1) γ) → Ψ₁ = Ψ₂ := by
  have he := hc.isOpenEmbedding
  have hlt : ∀ {z w : Circle × Circle}, e (z, 0) = e (w, 0) → z = w := fun h =>
    congrArg Prod.fst (he.injective h)
  have := hc.pathConnectedSpace_left
  have hDS : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  -- the thick disc in the side
  have hΦmem : ∀ p : closedBall (0 : ℂ) 1 × ℝ, d ((p.1 : ℂ), p.2) ∈ A := fun p =>
    (hA _).2 (mem_closedBall_zero_iff.1 p.1.2)
  let Φ : closedBall (0 : ℂ) 1 × ℝ → A := fun p => ⟨d ((p.1 : ℂ), p.2), hΦmem p⟩
  have hΦ : IsOpenEmbedding Φ := by
    refine ⟨(hd.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)).codRestrict A
      hΦmem, ?_⟩
    rw [show range Φ = Subtype.val ⁻¹' range d from Set.ext fun a =>
      ⟨fun ⟨p, hp⟩ => ⟨_, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ =>
        ⟨(⟨p.1, mem_closedBall_zero_iff.2 ((hA p).1 (hp ▸ a.2))⟩, p.2), Subtype.ext hp⟩⟩]
    exact hd.isOpen_range.preimage continuous_subtype_val
  let U : Set A := (Φ '' {z | z.2 = 0})ᶜ
  have hcut : Uᶜ = Φ '' {z | z.2 = 0} := compl_compl _
  have hU : IsOpen U := by
    refine (IsCompact.image ?_ hΦ.continuous).isClosed.isOpen_compl
    rw [show {z : closedBall (0 : ℂ) 1 × ℝ | z.2 = 0} = univ ×ˢ {0} from Set.ext fun z => by simp]
    exact isCompact_univ.prod isCompact_singleton
  have hmemU : ∀ x : Circle × Circle, x.2 ≠ b → hc.leftTorus x ∈ U := fun x hx ⟨z, hz, hzx⟩ => by
    have h0 : d ((z.1 : ℂ), z.2) = e (x, 0) := congrArg Subtype.val hzx
    have hn : ‖(z.1 : ℂ)‖ = 1 := (hlev _).1 ⟨x, h0.symm⟩
    let ζ : Circle := ⟨(z.1 : ℂ), mem_sphere_zero_iff_norm.2 hn⟩
    refine hx (congrArg Prod.snd (hlt (z := x) (w := (ζ, b)) (h0.symm.trans ?_)) :)
    rw [show z.2 = 0 from hz]
    exact (hrim ζ).symm
  let k : C({x : Circle × Circle | x.2 ≠ b}, U) :=
    ⟨fun x => ⟨hc.leftTorus x, hmemU x x.2⟩,
      (hc.leftTorus.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hYc : IsPathConnected {x : Circle × Circle | x.2 ≠ b} := by
    rw [show {x : Circle × Circle | x.2 ≠ b} = univ ×ˢ {z : Circle | z ≠ b} from
      Set.ext fun x => by simp, Circle.compl_singleton_eq_image]
    exact isPathConnected_univ.prod (((convex_Ioo _ _).isPathConnected
      (nonempty_Ioo.2 (neg_lt_self Real.pi_pos))).image (by fun_prop))
  -- the core of the collar of the disc on the torus
  have hex : ∀ t : ℝ, ∃ y, e (y, 0) = d (1, t) := fun t => (hlev (1, t)).2 (by simp)
  choose v hv using hex
  have hvc : Continuous v := by
    have hj : IsEmbedding fun x : Circle × Circle => e (x, (0 : ℝ)) :=
      he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    rw [hj.continuous_iff, show (fun x : Circle × Circle => e (x, (0 : ℝ))) ∘ v =
      fun t => d (1, t) from funext hv]
    exact hd.continuous.comp (continuous_const.prodMk continuous_id)
  have hvne : ∀ t, t ≠ 0 → (v t).2 ≠ b := fun t ht h => by
    have h1 := (hrim (v t).1).symm.trans
      (((congrArg (fun x => e (x, (0 : ℝ))) (Prod.ext rfl h :
        v t = ((v t).1, b))).symm).trans (hv t))
    exact ht (congrArg Prod.snd (hd.injective h1)).symm
  let b₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hΦv : ∀ t, Φ (b₀, t) = hc.leftTorus (v t) := fun t => Subtype.ext (hv t).symm
  -- the complement of the disc is path connected
  have hUc : IsPathConnected U := by
    have htor : ∀ x : Circle × Circle, x.2 ≠ b → JoinedIn U (hc.leftTorus x)
        (hc.leftTorus (1, 1)) := fun x hx =>
      ((hYc.image hc.leftTorus.continuous).joinedIn _ ⟨x, hx, rfl⟩ _
        ⟨(1, 1), Ne.symm hb, rfl⟩).mono (by rintro _ ⟨y, hy, rfl⟩; exact hmemU y hy)
    refine ⟨hc.leftTorus (1, 1), hmemU _ (Ne.symm hb), fun {x} hx => JoinedIn.symm ?_⟩
    let γ := PathConnectedSpace.somePath x (hc.leftTorus (1, 1))
    by_cases hmiss : ∀ t, γ t ∈ U
    · exact ⟨γ, hmiss⟩
    obtain ⟨t₀, ht₀⟩ := not_forall.1 hmiss
    obtain ⟨s, hs⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
      (hU.isClosed_compl.preimage γ.continuous_extend)).exists_isLeast ⟨t₀, t₀.2, by
        simpa [Path.extend_apply] using ht₀⟩
    have hsU : γ.extend s ∈ Uᶜ := hs.1.2
    have hs0 : 0 < s := hs.1.1.1.lt_of_ne fun h => by
      rw [← h, Path.extend_zero] at hsU
      exact hsU hx
    have hnear : ∀ᶠ t in 𝓝[<] s, γ.extend t ∈ range Φ := by
      refine (γ.continuous_extend.continuousWithinAt.tendsto (x := s) (s := Iio s)).eventually
        (hΦ.isOpen_range.mem_nhds ?_)
      exact image_subset_range _ _ (hcut ▸ hsU)
    obtain ⟨t, ⟨⟨z, r⟩, hz⟩, ht0, hts⟩ :=
      (hnear.and (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs0) fun _ h => h)).exists
    have hseg : γ.extend '' Icc 0 t ⊆ U := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra h
      exact not_lt.2 (hs.2 ⟨⟨hu.1, hu.2.trans ((le_of_lt hts).trans hs.1.1.2)⟩, h⟩)
        (hu.2.trans_lt hts)
    have hle : (0 : ℝ) ≤ t := le_of_lt ht0
    refine (((((convex_Icc 0 t).isPathConnected (nonempty_Icc.2 hle)).image
      γ.continuous_extend).joinedIn x ⟨0, left_mem_Icc.2 hle, γ.extend_zero⟩ (Φ (z, r))
      ⟨t, right_mem_Icc.2 hle, hz.symm⟩).mono hseg).trans ?_
    have hr : r ≠ 0 := (apply_mem_iff_of_cut hΦ hcut (z, r)).1 (by
      rw [hz]; exact hseg ⟨t, right_mem_Icc.2 hle, rfl⟩)
    have hslice : IsPathConnected ((fun w => Φ (w, r)) '' (univ : Set (closedBall (0 : ℂ) 1))) :=
      isPathConnected_univ.image (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
    refine ((hslice.joinedIn _ ⟨z, mem_univ _, rfl⟩ _ ⟨b₀, mem_univ _, rfl⟩).mono ?_).trans
      (show JoinedIn U (Φ (b₀, r)) _ from (hΦv r) ▸ htor _ (hvne r hr))
    rintro _ ⟨w, -, rfl⟩
    exact (apply_mem_iff_of_cut hΦ hcut (w, r)).2 hr
  -- the push-offs and the crossing loop
  let push : ∀ r : ℝ, r ≠ 0 → C(closedBall (0 : ℂ) 1, U) := fun r hr =>
    ⟨fun z => ⟨Φ (z, r), (apply_mem_iff_of_cut hΦ hcut (z, r)).2 hr⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hm : (-1 : ℝ) ≠ 0 := by norm_num
  let u₀ : U := k ⟨(1, 1), Ne.symm hb⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hYc
  let Pp := PathConnectedSpace.somePath
    (⟨(1, 1), Ne.symm hb⟩ : {x : Circle × Circle | x.2 ≠ b}) ⟨v 1, hvne 1 one_ne_zero⟩
  let Pm := PathConnectedSpace.somePath
    (⟨(1, 1), Ne.symm hb⟩ : {x : Circle × Circle | x.2 ≠ b}) ⟨v (-1), hvne (-1) hm⟩
  let δp : Path u₀ (push 1 one_ne_zero b₀) :=
    (Pp.map k.continuous).cast rfl (Subtype.ext (hΦv 1))
  let δm : Path u₀ (push (-1) hm b₀) := (Pm.map k.continuous).cast rfl (Subtype.ext (hΦv (-1)))
  let L : Path ((1 : Circle), (1 : Circle)) (1, 1) := (Pp.map continuous_subtype_val).trans
    (((linePath 1 (-1)).map hvc).trans (Pm.map continuous_subtype_val).symm)
  let γT := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)
  have hcross : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (crossLoop hΦ.continuous (push 1 one_ne_zero) (push (-1) hm) (fun _ => rfl) (fun _ => rfl)
        δp δm)) = FundamentalGroup.map hc.leftTorus (1, 1) γT := by
    refine congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => ?_) : _ = L.map hc.leftTorus.continuous)
    simp only [crossLoop, L, δp, δm, Path.trans_apply, Path.map_coe, Path.cast_coe, comp_apply,
      Path.symm_apply]
    split_ifs
    · rfl
    · exact hΦv _
    · rfl
  -- homomorphisms on the group of the side
  let jU := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, A)) u₀
  have hex' : ∀ (H : Type) [Group H] (F : FundamentalGroup U u₀ →* H) (g : H),
      ∃ Ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H,
        Ψ.comp jU = F ∧ Ψ (FundamentalGroup.map hc.leftTorus (1, 1) γT) = g := fun H _ F g => by
    obtain ⟨Ψ, hΨU, hΨ⟩ := exists_monoidHom_of_collar hΦ hU hUc hcut (push 1 one_ne_zero)
      (push (-1) hm) (fun _ => rfl) (fun _ => rfl) δp δm F g fun β => by
        rw [Subsingleton.elim β 1, map_one, map_one, map_one, map_one, mul_one, mul_inv_cancel]
    rw [hcross] at hΨ
    exact ⟨Ψ, hΨU, hΨ⟩
  -- the circle bounds in the side
  have hcirc : FundamentalGroup.map hc.leftTorus (1, 1) circleClass = 1 := by
    obtain ⟨g, hg⟩ := exists_map_eq_circleClass
    rw [← hg]
    refine (FundamentalGroup.map_comp_apply hc.leftTorus _ 1 g).symm.trans
      (FundamentalGroup.map_eq_one_of_nullhomotopic _ ?_ 1 g)
    let F : C(closedBall (0 : ℂ) 1, A) :=
      ⟨fun z => Φ (z, 0), hΦ.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let incl : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun ζ => ⟨(ζ : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, by fun_prop⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      Metric.contractibleSpace_closedBall zero_le_one
    obtain ⟨y, hy⟩ : (hc.leftTorus.comp
        ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle b))).Nullhomotopic := by
      have h0 := (((contractible_iff_id_nullhomotopic _).1 this).comp_right F).comp_left incl
      rwa [show (F.comp (ContinuousMap.id _)).comp incl = hc.leftTorus.comp
          ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle b)) from
        ContinuousMap.ext fun ζ => Subtype.ext (hrim ζ).symm] at h0
    let p := PathConnectedSpace.somePath (1 : Circle) b
    exact ⟨y, (ContinuousMap.Homotopic.comp (.refl _) ((ContinuousMap.Homotopic.refl _).prodMk
      (⟨{ toFun := fun q => p q.1
          map_zero_left := fun _ => p.source
          map_one_left := fun _ => p.target }⟩ :
        (ContinuousMap.const Circle (1 : Circle)).Homotopic (ContinuousMap.const Circle b)))).trans
      hy⟩
  refine ⟨hcirc, FundamentalGroup U u₀, inferInstance, jU, γT, ?_, hex', ?_⟩
  · -- the crossing loop completes the circle to a basis
    obtain ⟨φ, -, hφ⟩ := hex' (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)
    let E := FundamentalGroup.torusEquiv (1 : Circle) 1
    let ψ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
      (φ.comp (FundamentalGroup.map hc.leftTorus (1, 1))).comp E.symm.toMonoidHom
    obtain ⟨m₀, n₀, hγ⟩ : ∃ m₀ n₀ : ℤ, E γT = (Multiplicative.ofAdd m₀, Multiplicative.ofAdd n₀) :=
      ⟨Multiplicative.toAdd (E γT).1, Multiplicative.toAdd (E γT).2, rfl⟩
    have hunit : n₀ * n₀ = 1 := by
      have h1 : ψ ((Multiplicative.ofAdd 1, 1) ^ m₀ * ((1 : Multiplicative ℤ),
          Multiplicative.ofAdd (1 : ℤ)) ^ n₀) = Multiplicative.ofAdd 1 := by
        rw [show ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ m₀ *
            ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ n₀) = E γT by
          rw [hγ]; simp [← ofAdd_zsmul]]
        show φ (FundamentalGroup.map hc.leftTorus (1, 1) (E.symm (E γT))) = _
        rw [E.symm_apply_apply, hφ]
      rw [map_mul, map_zpow, map_zpow, show ψ (Multiplicative.ofAdd 1, 1) = 1 from
        (congrArg φ hcirc).trans (map_one φ), one_zpow, one_mul] at h1
      have h2 := congrArg Multiplicative.toAdd h1
      rw [toAdd_zpow, smul_eq_mul, toAdd_ofAdd] at h2
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h <;> simp [h]
    intro P
    refine ⟨Multiplicative.toAdd (E P).1 - Multiplicative.toAdd (E P).2 * n₀ * m₀,
      Multiplicative.toAdd (E P).2 * n₀, E.injective ?_⟩
    rw [map_mul, map_zpow, map_zpow, circleClass, E.apply_symm_apply, hγ]
    refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp [toAdd_zpow]
    · apply Multiplicative.toAdd.injective
      simp [toAdd_zpow, mul_assoc, hunit]
  · intro H _ Ψ₁ Ψ₂ hU₁ hg
    exact monoidHom_ext_of_collar hΦ hU hUc hcut (push 1 one_ne_zero) (push (-1) hm)
      (fun _ => rfl) (fun _ => rfl) δp δm hU₁ (by rw [hcross]; exact hg)

end IsTorusCut

end Manifold3.CyclicSurgery
