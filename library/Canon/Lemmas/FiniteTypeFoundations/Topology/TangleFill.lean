/-
Filling the tubes of a bottom-top tangle back in.
-/
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Mathlib.Analysis.Complex.Circle

/-!
# Filling the tubes of a bottom-top tangle

The exterior of a bottom-top tangle carries the first homology of the cobordism in which the
tangle lives, the meridians die there, and the bottom surface of a presented cobordism extends
over the handlebody to a map which misses the top components.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.surjective_map_exteriorIncl`: exterior to cobordism.
* `FiniteTypeFoundations.BottomTopTangle.map_exteriorIncl_meridian`: meridians die.
* `FiniteTypeFoundations.BottomTopTangle.exists_bottom_extension`: the map of the handlebody.
-/

open Set Topology TopManifold Metric CategoryTheory AlgebraicTopology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- The inclusion of the exterior. -/
def exteriorIncl : C(T.exterior, T.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The factor by which the disc coordinate of modulus `r` is stretched: `2` up to `1/2`, then
up to modulus `1`. -/
def stretchFactor (r : ℝ) : ℝ :=
  max 1 (1 / max r (1 / 2))

theorem stretchFactor_of_one_le {r : ℝ} (h : 1 ≤ r) : stretchFactor r = 1 := by
  rw [stretchFactor, max_eq_left (show (1 : ℝ) / 2 ≤ r by linarith), max_eq_left]
  rw [div_le_one (by linarith)]
  exact h

theorem stretchFactor_spec {r : ℝ} (h : 0 ≤ r) (h2 : r ≤ 2) :
    1 ≤ stretchFactor r ∧ r * stretchFactor r ≤ 2 ∧ (1 / 2 ≤ r → 1 ≤ r * stretchFactor r) := by
  refine ⟨le_max_left _ _, ?_, fun hr => ?_⟩
  · rw [stretchFactor, mul_max_of_nonneg _ _ h, mul_one, max_le_iff, mul_one_div,
      div_le_iff₀ (lt_max_of_lt_right (by norm_num))]
    exact ⟨h2, by linarith [le_max_left r (1 / 2)]⟩
  · rw [stretchFactor, mul_max_of_nonneg _ _ h, max_eq_left hr, mul_one_div,
      div_self (show r ≠ 0 by linarith)]
    exact le_max_right _ _

/-- Stretching the tubes, at time `s`: a homotopy of the identity of the cobordism which carries
what lies outside the tubes of radius `1/2` into the exterior. -/
theorem exists_stretch : ∃ H : C(I × T.carrier, T.carrier), (∀ x, H (0, x) = x) ∧
    (∀ s, ∀ x ∈ T.exterior, H (s, x) = x) ∧
      ∀ (s : I) (a : ArcIndex g f) (p : TubeDomain), ∃ q : TubeDomain,
        H (s, T.tube a p) = T.tube a q ∧ (1 / 2 < ‖(p.2 : ℂ)‖ → 1 / 2 < ‖(q.2 : ℂ)‖) ∧
          (s = 1 → 1 / 2 ≤ ‖(p.2 : ℂ)‖ → 1 ≤ ‖(q.2 : ℂ)‖) := by
  let e : C(ArcIndex g f × TubeDomain, T.carrier) :=
    ⟨fun p => T.tube p.1 p.2, T.isEmbedding_tube.continuous⟩
  have he : IsClosedEmbedding e := e.continuous.isClosedEmbedding T.isEmbedding_tube.injective
  let c : I → ℂ → ℝ := fun s w => (1 - (s : ℝ)) + s * stretchFactor ‖w‖
  have hfac : ∀ (s : I) (w : closedBall (0 : ℂ) 2), 1 ≤ c s w ∧ ‖(c s w : ℂ) * w‖ = c s w * ‖(w : ℂ)‖ ∧
      c s w * ‖(w : ℂ)‖ ≤ 2 := by
    intro s w
    obtain ⟨h1, h2, -⟩ := stretchFactor_spec (norm_nonneg (w : ℂ)) (mem_closedBall_zero_iff.1 w.2)
    have hc : 1 ≤ c s w := by simp only [c]; nlinarith [s.2.1, s.2.2]
    refine ⟨hc, by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (zero_le_one.trans hc)], ?_⟩
    simp only [c]
    nlinarith [s.2.1, s.2.2, mem_closedBall_zero_iff.1 w.2]
  let move : I × (ArcIndex g f × TubeDomain) → T.carrier := fun p =>
    T.tube p.2.1 (TubeDomain.of p.2.2.1 ((c p.1 p.2.2.2 : ℂ) * p.2.2.2)
      ((hfac p.1 p.2.2.2).2.1.trans_le (hfac p.1 p.2.2.2).2.2))
  let K : I × T.carrier → T.carrier := fun q =>
    Function.extend e (fun p => move (q.1, p)) (fun x => x) q.2
  have hKe : ∀ s p, K (s, e p) = move (s, p) := fun s p => he.injective.extend_apply _ _ p
  have hKE : ∀ s, ∀ x ∈ T.exterior, K (s, x) = x := fun s x hx => by
    by_cases h : x ∈ range e
    · obtain ⟨⟨a, p⟩, rfl⟩ := h
      rw [hKe]
      refine congrArg (T.tube a) (Prod.ext rfl (Subtype.ext ?_))
      have hp : 1 ≤ ‖(p.2 : ℂ)‖ := by
        by_contra hlt
        exact hx (mem_iUnion.2 ⟨a, p, not_le.1 hlt, rfl⟩)
      show (c s p.2 : ℂ) * p.2 = p.2
      rw [show c s p.2 = 1 by simp [c, stretchFactor_of_one_le hp], Complex.ofReal_one, one_mul]
    · exact Function.extend_apply' _ _ x h
  have hcov : ∀ x, x ∈ range e ∨ x ∈ T.exterior := fun x => by
    by_cases h : x ∈ T.exterior
    · exact Or.inr h
    · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 (not_not.1 h)
      exact Or.inl ⟨(a, p), rfl⟩
  have hK : Continuous K := by
    rw [← continuousOn_univ]
    refine ((ContinuousOn.union_of_isClosed (f := K) (s := Prod.snd ⁻¹' range e) ?_
      (continuous_snd.continuousOn.congr fun q hq => hKE q.1 q.2 hq)
      (he.isClosed_range.preimage continuous_snd)
      (T.isClosed_exterior.preimage continuous_snd))).mono fun q _ => hcov q.2
    rw [continuousOn_iff_continuous_domRestrict]
    let u : (Prod.snd ⁻¹' range e : Set (I × T.carrier)) → ArcIndex g f × TubeDomain := fun q =>
      he.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2⟩
    have hu : Continuous u := he.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hsf : Continuous fun r : ℝ => stretchFactor r :=
      continuous_const.max (continuous_const.div (continuous_id.max continuous_const)
        fun r => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne')
    have hw : Continuous fun q => ((u q).2.2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hu))
    have hs : Continuous fun q : (Prod.snd ⁻¹' range e : Set (I × T.carrier)) => (q.1.1 : ℝ) := by
      fun_prop
    have hm : Continuous fun q : (Prod.snd ⁻¹' range e : Set (I × T.carrier)) =>
        move (q.1.1, u q) :=
      T.isEmbedding_tube.continuous.comp ((continuous_fst.comp hu).prodMk
        (((continuous_fst.comp (continuous_snd.comp hu))).prodMk (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp ((continuous_const.sub hs).add
            (hs.mul (hsf.comp hw.norm)))).mul hw) _)))
    refine hm.congr fun q => ((hKe q.1.1 (u q)).symm.trans ?_)
    exact congrArg (fun x => K (q.1.1, x))
      (congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2⟩))
  refine ⟨⟨K, hK⟩, fun x => ?_, hKE, fun s a p => ⟨_, hKe s (a, p), fun hp => ?_, fun hs hp => ?_⟩⟩
  · rcases hcov x with ⟨⟨a, p⟩, rfl⟩ | h
    · show K (0, e (a, p)) = _
      rw [hKe]
      refine congrArg (T.tube a) (Prod.ext rfl (Subtype.ext ?_))
      show (c 0 p.2 : ℂ) * p.2 = p.2
      rw [show c 0 p.2 = 1 by simp [c], Complex.ofReal_one, one_mul]
    · exact hKE 0 x h
  · show 1 / 2 < ‖(c s p.2 : ℂ) * p.2‖
    rw [(hfac s p.2).2.1]
    nlinarith [(hfac s p.2).1, norm_nonneg (p.2 : ℂ)]
  · subst hs
    show 1 ≤ ‖(c 1 p.2 : ℂ) * p.2‖
    rw [(hfac 1 p.2).2.1, show c 1 p.2 = stretchFactor ‖(p.2 : ℂ)‖ by simp [c], mul_comm]
    exact (stretchFactor_spec (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)).2.2 hp

/-- **The exterior carries the first homology of the cobordism.** -/
theorem surjective_map_exteriorIncl [PathConnectedSpace T.exterior] :
    Function.Surjective (integralH1.map T.exteriorIncl) := by
  classical
  obtain ⟨H, h0, hE, hmove⟩ := T.exists_stretch
  let e : C(ArcIndex g f × TubeDomain, T.carrier) :=
    ⟨fun p => T.tube p.1 p.2, T.isEmbedding_tube.continuous⟩
  have hein : Function.Injective e := T.isEmbedding_tube.injective
  -- what lies outside the tubes of radius one half
  let U : Set T.carrier := (e '' {p | ‖(p.2.2 : ℂ)‖ ≤ 1 / 2})ᶜ
  have hUo : IsOpen U := ((isClosed_le (by fun_prop) continuous_const).isCompact.image
    e.continuous).isClosed.isOpen_compl
  have hext : T.exterior ⊆ U := fun x hx ⟨⟨a, p⟩, hp, he⟩ =>
    hx (mem_iUnion.2 ⟨a, p, (hp.out.trans_lt (by norm_num) : ‖(p.2 : ℂ)‖ < 1), he⟩)
  have hHU : ∀ s, ∀ x ∈ U, H (s, x) ∈ U ∧ (s = 1 → H (s, x) ∈ T.exterior) := by
    intro s x hx
    by_cases hxe : x ∈ T.exterior
    · rw [hE s x hxe]
      exact ⟨hx, fun _ => hxe⟩
    · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 (not_not.1 hxe)
      have hp : 1 / 2 < ‖(p.2 : ℂ)‖ := not_le.1 fun h => hx ⟨(a, p), h, rfl⟩
      obtain ⟨q, hq, h2, h1⟩ := hmove s a p
      rw [hq]
      refine ⟨fun ⟨r, hr, he⟩ => ?_, fun hs => T.tube_mem_exterior a q (h1 hs hp.le)⟩
      obtain rfl : r = (a, q) := hein (he : e r = e (a, q))
      exact not_le.2 (h2 hp) hr
  let P : C(U, T.exterior) :=
    ⟨fun x => ⟨H (1, x), (hHU 1 x x.2).2 rfl⟩, by fun_prop⟩
  let j : C(U, T.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : ContinuousMap.Homotopic j (T.exteriorIncl.comp P) :=
    ⟨⟨⟨fun q => H (q.1, q.2), by fun_prop⟩, fun x => h0 _, fun x => rfl⟩⟩
  have hUpc : PathConnectedSpace U := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty T.exterior)
    refine isPathConnected_iff_pathConnectedSpace.1 ⟨x₀, hext x₀.2, fun {y} hy => ?_⟩
    have h1 : JoinedIn U y (H (1, y)) := ⟨{
      toFun := fun s => H (s, y), continuous_toFun := by fun_prop,
      source' := h0 y, target' := rfl }, fun s => (hHU s y hy).1⟩
    have h2 : JoinedIn U (x₀ : T.carrier) (H (1, y)) := by
      obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ ⟨H (1, y), (hHU 1 y hy).2 rfl⟩
      exact ⟨γ.map continuous_subtype_val, fun s => hext (γ s).2⟩
    exact h2.trans h1.symm
  suffices key : ∀ s : Finset (ArcIndex g f), ∃ (A : Type) (_ : TopologicalSpace A)
      (_ : PathConnectedSpace A) (u : C(A, T.carrier)),
      IsOpenEmbedding u ∧ range u = U ∪ ⋃ a ∈ s, T.marginSet a ∧
        LinearMap.range (integralH1.map u) ≤ LinearMap.range (integralH1.map T.exteriorIncl) by
    obtain ⟨A, _, _, u, hu, hr, hle⟩ := key Finset.univ
    have hall : ∀ x, x ∈ range u := fun x => by
      rw [hr]
      by_cases hx : x ∈ U
      · exact Or.inl hx
      · obtain ⟨⟨a, p⟩, hp, rfl⟩ := not_not.1 hx
        refine Or.inr (mem_biUnion (Finset.mem_univ a) ⟨(p.1, ⟨p.2, ?_⟩), rfl⟩)
        rw [mem_ball_zero_iff]
        linarith [hp.out]
    let h : A ≃ₜ T.carrier :=
      hu.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (eq_univ_of_forall hall)).trans
        (Homeomorph.Set.univ _))
    intro x
    obtain ⟨y, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id (f := u)
      (g := (h.symm : C(T.carrier, A))) (by
        rw [show u.comp (h.symm : C(T.carrier, A)) = ContinuousMap.id _ from
          ContinuousMap.ext fun x => h.apply_symm_apply x]) x
    exact hle ⟨y, rfl⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨U, inferInstance, hUpc, j, hUo.isOpenEmbedding_subtypeVal,
      by simp [j], ?_⟩
    rw [integralH1.map_eq_of_homotopic hj, integralH1.map_comp]
    exact LinearMap.range_comp_le_range _ _
  | insert a s ha ih =>
    obtain ⟨A, _, _, u, hu, hr, hle⟩ := ih
    have : ContractibleSpace (ball (0 : ℂ) 2) :=
      (convex_ball 0 2).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let V : C(I × ball (0 : ℂ) 2, T.carrier) :=
      ⟨T.tube a ∘ margin, (T.tube a).continuous.comp continuous_margin⟩
    have hV : IsOpenEmbedding V := T.isOpenEmbedding_margin a
    have hint : range u ∩ range V = (fun q : I × (Ioo (1 / 2 : ℝ) 2 × Circle) =>
        T.tube a (TubeDomain.of q.1 ((q.2.1 : ℝ) * (q.2.2 : ℂ)) (by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_trans (by norm_num) q.2.1.2.1)]
          exact q.2.1.2.2.le))) '' univ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hx, ⟨⟨t, w⟩, rfl⟩⟩
        have hx' : V (t, w) ∈ U := by
          rcases hr ▸ hx with h | h
          · exact h
          · obtain ⟨b, hb, hm⟩ := mem_iUnion₂.1 h
            exact absurd ⟨(t, w), rfl⟩ ((T.pairwise_disjoint_marginSet
              (fun e : b = a => ha (e ▸ hb))).notMem_of_mem_left hm)
        have hw : 1 / 2 < ‖(w : ℂ)‖ := not_le.1 fun h => hx' ⟨(a, margin (t, w)), h, rfl⟩
        have hw0 : (w : ℂ) ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hw)
        refine ⟨(t, ⟨‖(w : ℂ)‖, hw, mem_ball_zero_iff.1 w.2⟩,
          ⟨(w : ℂ) / ‖(w : ℂ)‖, by simp [Submonoid.unitSphere, hw0]⟩), trivial, ?_⟩
        refine congrArg (T.tube a) (Prod.ext rfl (Subtype.ext ?_))
        show ((‖(w : ℂ)‖ : ℝ) : ℂ) * ((w : ℂ) / ‖(w : ℂ)‖) = w
        field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)]
      · rintro _ ⟨⟨t, r, z⟩, -, rfl⟩
        have hn : ‖((r : ℝ) : ℂ) * (z : ℂ)‖ = r := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_trans (by norm_num) r.2.1)]
        refine ⟨hr ▸ Or.inl fun ⟨p, hp, he⟩ => ?_,
          ⟨(t, ⟨_, mem_ball_zero_iff.2 (hn.trans_lt r.2.2)⟩), rfl⟩⟩
        obtain rfl : p = (a, TubeDomain.of t ((r : ℝ) * (z : ℂ)) (hn.trans_le r.2.2.le)) := hein he
        exact not_le.2 r.2.1 (hn.symm.trans_le hp.out)
    have : PathConnectedSpace (Ioo (1 / 2 : ℝ) 2) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num)))
    have hW : IsPathConnected (range u ∩ range V) := by
      rw [hint]
      exact isPathConnected_univ.image (by
        exact (T.tube a).continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk
          (by fun_prop) _)))
    obtain ⟨ι, hι, hιr, hpc, hιle⟩ := integralH1.exists_union u V hu hV hW
    refine ⟨_, inferInstance, hpc, ι, hι, ?_, hιle.trans (sup_le hle ?_)⟩
    · rw [hιr, hr, Finset.set_biUnion_insert, union_assoc, union_comm (⋃ b ∈ s, _)]
      rfl
    · have : Subsingleton (integralH1 (I × ball (0 : ℂ) 2)) :=
        subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
          one_ne_zero _
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
      exact zero_mem _

/-- **The meridians die in the cobordism.** -/
theorem map_exteriorIncl_meridian (a : ArcIndex g f) :
    firstHomologyMap T.exteriorIncl (T.exteriorClass (T.meridian a)) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let d : C(closedBall (0 : ℂ) 1, T.carrier) :=
    ⟨fun w => T.tube a (TubeDomain.of 1 w (by linarith [mem_closedBall_zero_iff.1 w.2])),
      (T.tube a).continuous.comp (Continuous.prodMk continuous_const
        (Continuous.subtype_mk continuous_subtype_val _))⟩
  have hz : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let c : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, hz z⟩, continuous_subtype_val.subtype_mk hz⟩
  rw [exteriorClass_meridian_eq]
  refine (integralH1.map_comp_apply T.exteriorIncl (T.endMap a) _).symm.trans ?_
  show firstHomologyMap (T.exteriorIncl.comp (T.endMap a)) _ = 0
  rw [show T.exteriorIncl.comp (T.endMap a) = d.comp c from rfl, firstHomologyMap_loopClassInt]
  exact loopClassInt_eq_zero_of_simplyConnected d _ rfl ((Circle.loop 0 1).map c.continuous)
    fun _ => rfl

/-- **The bottom surface extends over the handlebody**, away from the top components. -/
theorem exists_bottom_extension {M : Cobordism g f} {j : C(M.carrier, T.carrier)}
    (hflat : ∀ (q : standardSurface f) (q' : standardSurface 0),
      (q' : Space) = q → j (M.bottom q) = T.bottom q')
    (htube : ∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
      (q : Space) = handleTubePoint i t θ → j (M.bottom q) =
        T.tube (.inr i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num))) :
    ∃ G : C(standardHandlebody f, T.carrier),
      G.comp (handlebodyInclusion f) = j.comp M.bottom ∧ ∀ x i, G x ∉ T.core (.inl i) := by
  classical
  let rad : Fin f → Space → ℝ := fun i q => √(handleCoord f i q ^ 2 + q 2 ^ 2)
  let disc : Fin f → Space → ℂ := fun i q => ⟨-(12 * q 1), 12 * (rad i q - 1 / 4)⟩
  let time : Fin f → Space → I := fun i q =>
    ⟨Real.arccos (handleCoord f i q / rad i q) / Real.pi,
      div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
  have hdisc : ∀ i q, coreDistSq f i q ≤ (1 / 12) ^ 2 → ‖disc i q‖ ≤ 1 := fun i q h => by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [coreDistSq] at h
    simp only [rad]
    nlinarith
  let face : Space → T.carrier := fun q => T.param (facePoint false (q 0) (q 1))
  let F : standardHandlebody f → T.carrier := fun x =>
    if h : 0 < (x : Space) 2 ∧ ∃ i, coreDistSq f i (x : Space) ≤ (1 / 12) ^ 2
    then T.tube (.inr h.2.choose) (TubeDomain.of (time h.2.choose x) (disc h.2.choose x)
      ((hdisc _ _ h.2.choose_spec).trans one_le_two))
    else face x
  have hface : ∀ x : standardHandlebody f, (x : Space) 2 ≤ 0 → F x = face x :=
    fun x hx => dif_neg fun h => absurd h.1 (not_lt.2 hx)
  have htub : ∀ (x : standardHandlebody f) i (hx : 0 ≤ (x : Space) 2)
      (hi : coreDistSq f i (x : Space) ≤ (1 / 12) ^ 2), F x = T.tube (.inr i)
        (TubeDomain.of (time i x) (disc i x) ((hdisc _ _ hi).trans one_le_two)) := by
    intro x i hx hi
    rcases hx.lt_or_eq with hz | hz
    · have h : 0 < (x : Space) 2 ∧ ∃ k, coreDistSq f k (x : Space) ≤ (1 / 12) ^ 2 := ⟨hz, i, hi⟩
      have e : h.2.choose = i := handle_unique h.2.choose_spec hi
      rw [show F x = _ from dif_pos h]
      simp only [e]
    · rw [hface x hz.ge]
      have hR : rad i x = |handleCoord f i (x : Space)| := by
        simp only [rad]
        rw [← hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      have hR0 : 0 < rad i x := lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hi).1
      obtain ⟨l, hl⟩ : ∃ l : Bool, handleCoord f i (x : Space) = (if l then -1 else 1) * rad i x := by
        rcases le_total 0 (handleCoord f i (x : Space)) with h | h
        · exact ⟨false, by rw [hR, abs_of_nonneg h]; simp⟩
        · exact ⟨true, by rw [hR, abs_of_nonpos h]; simp⟩
      have ht : time i x = if l then 1 else 0 := Subtype.ext (by
        show Real.arccos (handleCoord f i (x : Space) / rad i x) / Real.pi = _
        rw [hl, mul_div_assoc, div_self hR0.ne', mul_one]
        cases l
        · simp
        · simp)
      show T.param (facePoint false ((x : Space) 0) ((x : Space) 1)) = _
      rw [show TubeDomain.of (time i x) (disc i x) ((hdisc _ _ hi).trans one_le_two) =
        ((if l then 1 else 0 : I), (TubeDomain.of 0 (disc i x)
          ((hdisc _ _ hi).trans one_le_two)).2) from Prod.ext ht rfl, T.tube_end, endPoint_inr]
      refine congrArg T.param ?_
      have e1 : (if l then -1 else 1 : ℝ) * (1 / 4 + (disc i x).im / 12) =
          handleCoord f i (x : Space) := by
        rw [hl]
        show _ * (1 / 4 + 12 * (rad i x - 1 / 4) / 12) = _
        ring
      show _ = facePoint false (handlePoint i ((if l then -1 else 1) *
        (1 / 4 + (disc i x).im / 12)) 0 0 0) (-((disc i x).re / 12))
      rw [e1]
      refine congrArg₂ (facePoint false) ?_ ?_
      · exact (congrArg (fun q : Space => q 0) (handlePoint_handleCoord i (x : Space))).symm
      · show _ = -(-(12 * (x : Space) 1) / 12)
        ring
  let S : Option (Fin f) → Set (standardHandlebody f) := fun o =>
    o.elim {x | (x : Space) 2 ≤ 0}
      fun i => {x | 0 ≤ (x : Space) 2 ∧ coreDistSq f i (x : Space) ≤ (1 / 12) ^ 2}
  have hv : Continuous fun x : standardHandlebody f => (x : Space) := continuous_subtype_val
  have hz : ∀ k : Fin 3, Continuous fun x : standardHandlebody f => (x : Space) k := fun k =>
    (EuclideanSpace.proj k).continuous.comp hv
  have hF : Continuous F := by
    refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun x => ?_) (fun o => ?_)
      fun o => ?_
    · rcases x.2.2.2 with h | ⟨h, i, hi⟩
      · exact mem_iUnion.2 ⟨none, h.2⟩
      · exact mem_iUnion.2 ⟨some i, h, hi⟩
    · cases o with
      | none => exact isClosed_le (hz 2) continuous_const
      | some i =>
        exact (isClosed_le continuous_const (hz 2)).and
          (isClosed_le ((continuous_coreDistSq i).comp hv) continuous_const)
    · cases o with
      | none => exact (T.param.continuous.comp ((continuous_facePoint false).comp
          ((hz 0).prodMk (hz 1)))).continuousOn.congr fun x hx => hface x hx
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        have hr : Continuous fun x : S (some i) => rad i (x.1 : Space) :=
          ((((continuous_handleCoord i).comp hv).comp continuous_subtype_val).pow 2 |>.add
            (((hz 2).comp continuous_subtype_val).pow 2)).sqrt
        have htime : Continuous fun x : S (some i) => time i (x.1 : Space) :=
          Continuous.subtype_mk ((Real.continuous_arccos.comp ((((continuous_handleCoord i).comp
            hv).comp continuous_subtype_val).div hr fun x =>
              (lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le x.2.2).1).ne')).div_const _) _
        have hd : Continuous fun x : S (some i) => disc i (x.1 : Space) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            ((((hz 1).comp continuous_subtype_val).const_mul 12).neg.prodMk
              ((hr.sub continuous_const).const_mul 12))
        exact ((T.tube (.inr i)).continuous.comp (htime.prodMk (hd.subtype_mk _))).congr
          fun x => (htub x.1 i x.2.1 x.2.2).symm
  refine ⟨⟨F, hF⟩, ContinuousMap.ext fun q => ?_, fun x i hcore => ?_⟩
  · show F (handlebodyInclusion f q) = j (M.bottom q)
    rcases q.2.2.2.1.lt_or_eq with hq | hq
    · obtain ⟨i, hi⟩ := q.2.2.2.2.resolve_left fun e => hq.ne' e.1
      rw [htub (handlebodyInclusion f q) i hq.le hi.le]
      set w := disc i (q : Space)
      have hw : ‖w‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        simp only [coreDistSq] at hi
        simp only [rad]
        nlinarith
      have hexp : (Circle.exp w.arg : ℂ) = w := by
        rw [Circle.coe_exp]
        simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
      refine Eq.trans ?_ (htube i (time i q) w.arg q ?_).symm
      · exact congrArg (T.tube _) (Prod.ext rfl (Subtype.ext hexp.symm))
      · have hR0 : 0 < rad i q := lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hi.le).1
        have hsin : Real.sin w.arg = 12 * (rad i q - 1 / 4) := by
          rw [Complex.sin_arg, hw, div_one]
        have hcos : Real.cos w.arg = -(12 * (q : Space) 1) := by
          rw [Complex.cos_arg (fun h => by simp [h] at hw), hw, div_one]
        have hb : |handleCoord f i (q : Space) / rad i q| ≤ 1 := by
          rw [abs_div, abs_of_pos hR0, div_le_one hR0]
          exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        rw [handleTubePoint, hsin, hcos]
        have hpi : Real.pi * ((time i q : I) : ℝ) =
            Real.arccos (handleCoord f i (q : Space) / rad i q) := by
          show Real.pi * (_ / Real.pi) = _
          field_simp
        rw [hpi, Real.cos_arccos (abs_le.1 hb).1 (abs_le.1 hb).2, Real.sin_arccos]
        have hsq : rad i q * √(1 - (handleCoord f i (q : Space) / rad i q) ^ 2) = (q : Space) 2 := by
          have e : rad i q * √(1 - (handleCoord f i (q : Space) / rad i q) ^ 2) =
              √(rad i q ^ 2 * (1 - (handleCoord f i (q : Space) / rad i q) ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0.le]
          rw [e, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hR0.ne')]
          simp only [rad]
          rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq q.2.2.2.1]
        rw [show 1 / 4 + 12 * (rad i q - 1 / 4) / 12 = rad i q by ring, hsq,
          mul_div_cancel₀ _ hR0.ne', show -(-(12 * (q : Space) 1) / 12) = (q : Space) 1 by ring,
          handlePoint_handleCoord]
    · rw [hface (handlebodyInclusion f q) hq.ge,
        hflat q (squarePoint ((q : Space) 0) ((q : Space) 1)) ?_]
      · rfl
      · refine PiLp.ext fun k => ?_
        fin_cases k <;> simp [squarePoint, projIcc_of_mem _ (abs_le.1 q.2.1),
          projIcc_of_mem _ (abs_le.1 q.2.2.1), ← hq]
  · obtain ⟨p, hp, hpe⟩ := hcore
    rcases le_or_gt ((x : Space) 2) 0 with h | h
    · have hb : T.tube (.inl i) p ∈ boundary 3 T.carrier := by
        show _ ∈ manifoldBoundary 3 T.carrier
        rw [hpe, show (⟨F, hF⟩ : C(standardHandlebody f, T.carrier)) x = face x from hface x h,
          ← T.range_param]
        exact mem_range_self _
      have key : ∀ e : Bool, T.param (endPoint (.inl i) e p.2) = face x → False := fun e he => by
        have h2 : (endPoint (Sum.inl i : ArcIndex g f) e (p.2 : ℂ) : Space) 2 =
            (facePoint false ((x : Space) 0) ((x : Space) 1) : Space) 2 :=
          congrArg (fun q : modelSurface 0 0 => (q : Space) 2) (T.isEmbedding_param.injective he)
        simp [endPoint, facePoint_apply_two, faceHeight, ArcIndex.isTop] at h2
        norm_num at h2
      have hx : T.tube (.inl i) p = face x := hpe.trans (hface x h)
      obtain ⟨t, w⟩ := p
      rcases (T.tube_mem_boundary_iff (.inl i) (t, w)).1 hb with h0 | h0
      · exact key false ((T.tube_zero _ w).symm.trans (by rwa [show t = 0 from h0] at hx))
      · exact key true ((T.tube_one _ w).symm.trans (by rwa [show t = 1 from h0] at hx))
    · obtain ⟨-, k, hk⟩ := x.2.2.2.resolve_left fun e => absurd e.2 (not_le.2 h)
      have e := hpe.trans (htub x k h.le hk)
      exact Sum.inl_ne_inr (congrArg Prod.fst (T.isEmbedding_tube.injective
        (a₁ := ((Sum.inl i : ArcIndex g f), p)) (a₂ := (Sum.inr k, _)) e))

end FiniteTypeFoundations.BottomTopTangle

end
