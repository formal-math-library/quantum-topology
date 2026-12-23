/-
Halves with a handle that stay injective with all strands filled.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfBases
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfInfinite
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalvesInjective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PositiveBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeTransfer
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.BandExists
import Canon.Lemmas.Manifold3.DehnFillingSlope

/-!
# Injective capped halves with a handle

Over a band split the two copies of the group of the surface in that of the first piece are the
groups of the two halves, moved along paths through the tubed surface.  Across the annuli of the
second piece the circles of the halves have the same classes in the surface, so if both halves
stay injective with all strands filled the two copies are killed along one subgroup, and with a
handle what is left is not cyclic.  So neither is the filling along the circles.

## Main results

* `CyclicSurgery.Split.isDehnFilling_tubeSplit`: the circles of the split along a tube.
* `CyclicSurgery.IsBandSplit.exists_conj_halfHom`: a copy is a half.
* `CyclicSurgery.IsBandSplit.map_halfProj_circleKernel_eq`: the circles have the same classes.
* `CyclicSurgery.Split.IsDoubled.not_isCyclic_filling_of_injectiveAt`: the filling.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery

namespace Split

variable {M : Type} [TopologicalSpace M] [T2Space M] (S : Split M) {l : ℕ}

/-- A filling along the circles of a split is one along those of the split along a tube. -/
theorem isDehnFilling_tubeSplit (hl : Odd l) (hn : 2 ≤ S.num) {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W) :
    Manifold3.IsDehnFilling M (fun _ : Unit => range (S.tubeSplit hl hn).torus)
      (fun _ u => (S.tubeSplit hl hn).torus (u, 1)) W := by
  simp only [range_tubeSplit_torus, tubeSplit_torus]
  obtain ⟨α, hα⟩ := Circle.exp_surjective (S.tubeTurn l hn 1)
  let a : Circle × Circle ≃ₜ range S.torus :=
    (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0) :
      IsEmbedding S.torus).toHomeomorph
  let H : Unit → I × range S.torus → range S.torus := fun _ p =>
    a ((a.symm p.2).1, (a.symm p.2).2 * Circle.exp (p.1 * α))
  refine hW.of_isotopy H (fun _ => by fun_prop) (fun _ t => ?_) (fun _ x => ?_) fun _ u =>
    ⟨a (u, 1), rfl, ?_⟩
  · exact a.bijective.comp (((Homeomorph.refl Circle).prodCongr
      (Homeomorph.mulRight (Circle.exp ((t : ℝ) * α)))).bijective.comp a.symm.bijective)
  · simp [H]
  · simp [H, hα]
    rfl

end Split

namespace IsBandSplit

variable {M : Type} [TopologicalSpace M] [T2Space M] {P : Split M} {C : Canon.TwoSidedCut M}
  {R : C(M, M)} (hD : IsBandSplit P C R) (H : P.DoubledHalves)

include hD in
omit [T2Space M] in
/-- **The circles of the two halves have the same classes in the surface.** -/
theorem map_halfProj_circleKernel_eq {pr : ∀ b, C(H.half b, C.surface)}
    (hpr : ∀ b z, C.collar (pr b z, cond b 1 (-1)) = R (z : M)) {s : C.surface}
    {y : ∀ b, H.half b}
    {π : ∀ b, FundamentalGroup (H.half b) (y b) ≃* FundamentalGroup C.surface s}
    (hπ : ∀ b w f, RepresentsLoop w f → RepresentsLoop (π b w) ((pr b).comp f)) (b b' : Bool) :
    (P.circleKernel (y b) univ).map (π b).toMonoidHom =
      (P.circleKernel (y b') univ).map (π b').toMonoidHom := by
  suffices key : ∀ b, (P.circleKernel (y b) univ).map (π b).toMonoidHom ≤
      (P.circleKernel (y !b) univ).map (π !b).toMonoidHom by
    cases b <;> cases b'
    exacts [rfl, le_antisymm (key false) (key true), le_antisymm (key true) (key false), rfl]
  intro b
  have hN : ((P.circleKernel (y !b) univ).map (π !b).toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance _ (π !b).surjective
  refine Subgroup.map_le_iff_le_comap.2 (le_of_le_of_eq (P.circleKernel_le_of_representsLoop
    ((QuotientGroup.mk' ((P.circleKernel (y !b) univ).map (π !b).toMonoidHom)).comp
      (π b).toMonoidHom) fun k _ f hf => ?_)
    (by rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']))
  have hkb : decide (Odd k) = b := H.decide_odd_eq (u := 1) (hf 1 ▸ (f 1).2)
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected b)
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected !b)
  obtain ⟨w, hw⟩ := exists_representsLoop (y b) f
  -- the circle across the annulus
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, cond b (Even k' ∧ k' + 1 ≡ k [MOD 2 * P.num])
      (k' = k + 1) := by
    cases b
    · exact ⟨k + 1, rfl⟩
    · have hk : Odd k := of_decide_eq_true hkb
      obtain ⟨i, rfl⟩ := hk
      exact ⟨2 * i, even_two_mul i, rfl⟩
  have hk'b : decide (Odd k') = !b := by
    cases b
    · subst hk'
      simpa [parity_simps] using hkb
    · simpa [Nat.not_odd_iff_even] using hk'.1
  let f' : C(Circle, H.half !b) :=
    ⟨fun u => ⟨P.circle k' u, hk'b ▸ H.circle_mem k' u⟩, (P.circle k').continuous.subtype_mk _⟩
  obtain ⟨w', hw'⟩ := exists_representsLoop (y !b) f'
  have hhom : ((pr b).comp f).Homotopic ((pr !b).comp f') := by
    cases b
    · subst hk'
      exact hD.homotopic_halfProj_circle H (Nat.not_odd_iff_even.1 (of_decide_eq_false hkb)) hpr f
        hf f' fun _ => rfl
    · exact (hD.homotopic_halfProj_circle H hk'.1 hpr f' (fun _ => rfl) f fun u =>
        (hf u).trans (DFunLike.congr_fun (P.circle_eq_of_modEq hk'.2.symm) u)).symm
  refine ⟨w, hw, (QuotientGroup.eq_one_iff _).2 ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.1
    ((hπ _ _ _ hw').isConj ((hπ _ _ _ hw).of_homotopic hhom))
  exact hc ▸ hN.conj_mem _ (Subgroup.mem_map_of_mem _
    (P.mem_circleKernel_of_representsLoop (mem_univ k') f' (fun _ => rfl) hw')) c

variable {l : ℕ} {hl : Odd l} {hn : 2 ≤ P.num} {x₀ : (P.tubeSplit hl hn).surface}

include hD in
/-- **A copy is a half.** The copy at the level of a half of the classes of the surface is the
group of the half, moved by one path of the tubed surface and one loop of it. -/
theorem exists_conj_halfHom [CompactSpace M] (hx₀ : (x₀ : M) ∈ range P.torus)
    (hconn : IsPathConnected (P.tubedAt l)) (hinj : Injective ((P.tubeSplit hl hn).pieceHomOne x₀))
    {b : Bool} {pr : C(H.half b, C.surface)}
    (hpr : ∀ z, C.collar (pr z, cond b 1 (-1)) = R (z : M)) {y : H.half b} {s : C.surface}
    (qb : Path (pr y) s) {γ : Path.Homotopic.Quotient (x₀ : M) (C.collar (s, cond b 1 (-1)))}
    (hγ : IsTubed C R (P.tubedAt l) γ) {j : FundamentalGroup C.surface s →*
      FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)}
    (hj : ∀ d, (P.tubeSplit hl hn).pieceHomOne x₀ (j d) =
      FundamentalGroup.fromPath ((γ.trans (levelClass C (cond b 1 (-1)) d.toPath)).trans γ.symm)) :
    ∃ (p : Path (P.pushedIncl l (Set.inclusion inter_subset_left x₀))
        (Set.inclusion (H.half_subset b) y))
      (u : FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)),
      ∀ w, ∃ g, j (fundamentalGroupMulEquivOfPath qb (FundamentalGroup.map pr y w)) =
          u * g * u⁻¹ ∧
        FundamentalGroup.map (P.pushedIncl l) _ g = fundamentalGroupMulEquivOfPath p.symm
          (FundamentalGroup.map
            ⟨Set.inclusion (H.half_subset b), continuous_inclusion _⟩ y w) := by
  have hε : cond b (1 : ℝ) (-1) = -1 ∨ cond b (1 : ℝ) (-1) = 1 := by cases b <;> simp
  have hx := (mem_tubedAt_of_mem_torus x₀.2 hx₀).1
  let ι : C(H.half b, P.tubedAt l) :=
    ⟨fun z => ⟨z, Or.inl (H.half_subset_surface b z.2)⟩, continuous_subtype_val.subtype_mk _⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hconn
  let q : Path (ι y) ⟨x₀, hx⟩ := PathConnectedSpace.somePath _ _
  have hsub : P.tubedAt l ⊆ P.pieceOne :=
    union_subset inter_subset_left (P.annulus_subset_pieceOne hl)
  let p : Path (P.pushedIncl l (Set.inclusion inter_subset_left x₀))
      (Set.inclusion (H.half_subset b) y) :=
    ((q.map (continuous_inclusion hsub)).symm).cast (Subtype.ext rfl) (Subtype.ext rfl)
  obtain ⟨v, hv, hlink⟩ := 
    hD.exists_conj_levelClass hx₀ (ι := ι) (fun _ => rfl) hx hε pr hpr qb q hγ
  rw [loopsIn_tubedAt_eq hx₀] at hv
  obtain ⟨u, -, rfl⟩ := hv
  refine ⟨p, u, fun w => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup (P.tubeSplit hl hn).pieceOne
      (Set.inclusion inter_subset_left x₀), FundamentalGroup.map (P.pushedIncl l) _ g =
        fundamentalGroupMulEquivOfPath p.symm (FundamentalGroup.map
          ⟨Set.inclusion (H.half_subset b), continuous_inclusion _⟩ y w) :=
    (P.bijective_map_pushedIncl hl (Set.inclusion inter_subset_left x₀)).2 _
  refine ⟨g, hinj ?_, hg⟩
  have hval : (P.tubeSplit hl hn).pieceHomOne x₀ g =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P.tubedAt l, M)) ⟨x₀, hx⟩
        (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map ι y w)) := by
    refine Eq.trans ?_ (congrArg (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(P.pieceOne, M)) _) hg |>.trans ?_)
    · induction g using Path.Homotopic.Quotient.ind with | mk _ => rfl
    · induction w using Path.Homotopic.Quotient.ind with | mk w₀ => ?_
      exact congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => by
        show (((p.symm.symm.trans ((w₀.map _).trans p.symm)) t : P.pieceOne) : M) =
          ((q.symm.trans ((w₀.map ι.continuous).trans q)) t : P.tubedAt l)
        simp only [Path.trans_apply]
        split_ifs <;> simp [p, ι])))
  rw [map_mul, map_mul, map_inv, hval, hlink, hj, closeUp]
  group

end IsBandSplit

namespace Split.IsDoubled

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {τ : C(Circle × Circle, M)} {r : ℤ × ℤ}
  {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
  {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}

/-- **Halves with a handle, injective with all strands filled**: the filling along the circles
does not have a cyclic group. -/
theorem not_isCyclic_filling_of_injectiveAt (h : P.IsDoubled τ r φ E f R Ψ) (H : P.DoubledHalves)
    (hg : H.genus ≠ 0) (hn : 2 ≤ P.num) (hinj : H.InjectiveAt (Finset.range P.num))
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range P.torus)
      (fun _ u => P.torus (u, 1)) W) :
    ¬ ∀ w : W, IsCyclic (FundamentalGroup W w) := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨C, -, hD, hCE, -, -, -⟩ := h.exists_isBandSplit
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hS : IsPathConnected C.surface := hCE ▸ h.isPathConnected
  have hinjC : Canon.IsPi1Injective C.surface := hCE ▸ h.isPi1Injective
  set T := P.tubeSplit odd_one hn
  have hconn := h.isPathConnected_tubedAt 1
  have : PathConnectedSpace T.surface := isPathConnected_iff_pathConnectedSpace.1
    (P.isPathConnected_tubeSplit_surface odd_one hn hconn)
  let x₀ : T.surface := ⟨T.circle 1 1, T.circle_mem_surface 1 1⟩
  have hx₀ : (x₀ : M) ∈ range P.torus := by
    rw [← P.range_tubeSplit_torus odd_one hn]
    exact mem_range_self _
  obtain ⟨s, σm, σp, jm, jp, θ, hconj, hσm, hσp, hjm, hjp, -, -, -, -, hθ, hinj', hbij⟩ :=
    hD.exists_stableLetter hx₀ hM hinjC hS hconn
  obtain ⟨pr, hpr, hy⟩ := hD.exists_halfProj H hS hinjC
  choose y hy using hy
  have : PathConnectedSpace C.surface := isPathConnected_iff_pathConnectedSpace.1 hS
  let qb : ∀ b, Path (pr b (y b)) s := fun b => PathConnectedSpace.somePath _ _
  let π : ∀ b, FundamentalGroup (H.half b) (y b) ≃* FundamentalGroup C.surface s := fun b =>
    (MulEquiv.ofBijective _ (hy b)).trans (fundamentalGroupMulEquivOfPath (qb b))
  set N := (P.circleKernel (y true) univ).map (π true).toMonoidHom
  have hN : N.Normal := Subgroup.Normal.map inferInstance _ (π true).surjective
  have hNb : ∀ b, (P.circleKernel (y b) univ).map (π b).toMonoidHom = N := fun b =>
    hD.map_halfProj_circleKernel_eq H hpr
      (fun b w g hw => (representsLoop_mulEquivOfPath_iff _).2 (hw.map (pr b))) b true
  -- the piece with all circles killed
  have hxP : (x₀ : M) ∈ P.pushedOne 1 := x₀.2.1
  let q : FundamentalGroup T.pieceOne (Set.inclusion inter_subset_left x₀) →*
      FundamentalGroup P.pieceOne (P.pushedIncl 1 ⟨x₀, hxP⟩) ⧸
        P.circleKernel (P.pushedIncl 1 ⟨x₀, hxP⟩) univ :=
    (QuotientGroup.mk' _).comp (FundamentalGroup.map (P.pushedIncl 1) ⟨x₀, hxP⟩)
  have hker : ∀ b (γ : Path.Homotopic.Quotient (x₀ : M) (C.collar (s, cond b 1 (-1))))
      (j : FundamentalGroup C.surface s →*
        FundamentalGroup T.pieceOne (Set.inclusion inter_subset_left x₀)),
      IsTubed C R (P.tubedAt 1) γ → (∀ d, T.pieceHomOne x₀ (j d) = FundamentalGroup.fromPath
        ((γ.trans (levelClass C (cond b 1 (-1)) d.toPath)).trans γ.symm)) →
      (q.comp j).ker = N := by
    intro b γ j hγ hj
    obtain ⟨p, u, hu⟩ := hD.exists_conj_halfHom H hx₀ hconn hinj' (hpr b) (qb b) hγ hj
    rw [← hNb b]
    ext d
    obtain ⟨w, rfl⟩ := (π b).surjective d
    obtain ⟨g, hg₁, hg₂⟩ := hu w
    rw [MonoidHom.mem_ker]
    show q (j (fundamentalGroupMulEquivOfPath (qb b)
      (FundamentalGroup.map (pr b) (y b) w))) = 1 ↔ _
    rw [hg₁, map_mul, map_mul, map_inv, conj_eq_one_iff]
    show QuotientGroup.mk' (P.circleKernel (P.pushedIncl 1 ⟨x₀, hxP⟩) univ)
      (FundamentalGroup.map (P.pushedIncl 1) ⟨x₀, hxP⟩ g) = 1 ↔ _
    rw [show FundamentalGroup.map (P.pushedIncl 1) ⟨x₀, hxP⟩ g = _ from hg₂]
    refine (QuotientGroup.eq_one_iff _).trans ?_
    rw [
      ← P.map_circleKernel_mulEquivOfPath p.symm univ,
      ← (fundamentalGroupMulEquivOfPath p.symm).coe_toMonoidHom,
      Subgroup.mem_map_iff_mem (fundamentalGroupMulEquivOfPath p.symm).injective,
      show (π b) w = (π b).toMonoidHom w from rfl, Subgroup.mem_map_iff_mem (π b).injective]
    refine ⟨fun hw => ?_, fun hw => P.map_circleKernel_le_of_subset _ _ _ ⟨w, hw, rfl⟩⟩
    rw [← P.circleKernel_filledCircles_range] at hw ⊢
    exact hinj b (y b) hw
  let cm : FundamentalGroup C.surface s ⧸ N →* _ :=
    QuotientGroup.lift N (q.comp jm) (hker false σm jm hσm hjm).ge
  let cp : FundamentalGroup C.surface s ⧸ N →* _ :=
    QuotientGroup.lift N (q.comp jp) (hker true σp jp hσp hjp).ge
  have hinjlift : ∀ {j : FundamentalGroup C.surface s →*
      FundamentalGroup T.pieceOne (Set.inclusion inter_subset_left x₀)} (hk : (q.comp j).ker = N),
      Injective (QuotientGroup.lift N (q.comp j) hk.ge) := by
    intro j hk
    refine (injective_iff_map_eq_one _).2 fun c hc => ?_
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective c
    exact (QuotientGroup.eq_one_iff d).2 (hk ▸ hc)
  -- the first circle dies
  have hloop : q (T.surfaceHomOne x₀ (T.loop x₀ 0)) = 1 := by
    have hle : T.circleKernel x₀ univ ≤ (q.comp (T.surfaceHomOne x₀)).ker := by
      refine T.circleKernel_le_of_representsLoop _ fun k _ g hgk => ?_
      obtain ⟨z, hz⟩ := exists_representsLoop x₀ g
      obtain ⟨k', ⟨i, hi, hk'⟩, hkk⟩ := exists_filledCircles_modEq T.num_pos k
      rw [Finset.mem_range, show T.num = P.num - 1 from rfl] at hi
      refine ⟨z, hz, (QuotientGroup.eq_one_iff _).2 (P.mem_circleKernel_of_representsLoop
        (mem_univ (k' + 1 + 1)) _ (fun v => ?_) ((hz.map _).map _))⟩
      show (g v : M) = _
      rw [hgk v, T.circle_eq_of_modEq hkk, P.tubeSplit_circle odd_one hn (by omega) (by omega)]
    exact hle (T.loop_zero_mem_circleKernel x₀)
  -- the capped half is not cyclic
  have hC : ¬ IsCyclic (FundamentalGroup C.surface s ⧸ N) := by
    intro hcyc
    let i₀ : Fin H.genus := ⟨0, Nat.pos_of_ne_zero hg⟩
    let v : Fin H.genus ⊕ Fin H.genus → Multiplicative (ℤ × ℤ) :=
      Sum.elim (fun _ => .ofAdd (1, 0)) fun _ => .ofAdd (0, 1)
    obtain ⟨χ, hχ, hχker⟩ := H.exists_handleCharacter (y true) v
    have hNχ : N ≤ (χ.comp (π true).symm.toMonoidHom).ker := Subgroup.map_le_iff_le_comap.2
      fun w hw => by simpa using hχker univ hw
    let χ' := QuotientGroup.lift N _ hNχ
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := FundamentalGroup C.surface s ⧸ N)
    have key : ∀ x, ∃ k : ℤ, χ' z ^ k = v x := fun x => by
      obtain ⟨w, hw⟩ := hχ x
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz (QuotientGroup.mk (π true w)))
      refine ⟨k, ?_⟩
      rw [← map_zpow, hk]
      simpa [χ'] using hw
    obtain ⟨a, ha⟩ := key (.inl i₀)
    obtain ⟨c, hc⟩ := key (.inr i₀)
    have h₁ := congrArg (fun x => (Multiplicative.toAdd x).1) ha
    have h₂ := congrArg (fun x => (Multiplicative.toAdd x).2) ha
    have h₃ := congrArg (fun x => (Multiplicative.toAdd x).2) hc
    simp [v] at h₁ h₂ h₃
    rcases h₂ with h | h <;> simp [h] at h₁ h₃
  refine T.not_isCyclic_filling_of_injective_halves x₀ (P.isDehnFilling_tubeSplit odd_one hn hW)
    hbij (fun a => ?_) (cap := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hC q hloop
    (hinjlift (hker false σm jm hσm hjm)) (hinjlift (hker true σp jp hσp hjp))
    (fun d => rfl) fun d => rfl
  obtain ⟨_, d, rfl⟩ := a
  exact ⟨d, rfl, (congrArg Subtype.val (hθ d)).symm⟩

end Split.IsDoubled

end CyclicSurgery

end
