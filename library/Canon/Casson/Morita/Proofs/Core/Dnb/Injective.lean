/-
A mapping class of a bordered surface is determined by its action on the fundamental group.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Casson.Morita.Proofs.Core.Dnb.Marking
import Canon.Casson.Morita.Proofs.Core.Dnb.NormalForm
import Canon.Casson.Morita.Proofs.Core.Dnb.Turn
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Unique

/-!
# The mapping classes act faithfully

A class that fixes the fundamental group extends to a diffeomorphism of the capped surface fixing
the capping disc and acting trivially, which is smoothly isotopic to the identity.  The centre of
the surface group being trivial the isotopy can be made to fix the centre of the disc, and turned
until it fixes a disc about it; the turns it needs act as powers of the conjugation by the word,
so there are none.

## Main results

* `FiniteTypeFoundations.MoritaCore.injective_frameHom`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval Real
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

/-- Induced maps commute with the change of base point along a path and its image. -/
theorem mapOfEq_fundamentalGroupMulEquivOfPath {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (k : C(X, Y)) {x y : X} {x' y' : Y} (hx : k x = x') (hy : k y = y')
    (q : Path x y) (q' : Path x' y') (h : ∀ t, q' t = k (q t)) (a : FundamentalGroup X x) :
    mapOfEq k hy (fundamentalGroupMulEquivOfPath q a) =
      fundamentalGroupMulEquivOfPath q' (mapOfEq k hx a) := by
  subst hx hy
  obtain rfl : q' = q.map k.continuous := Path.ext (funext h)
  simp only [FundamentalGroup.mapOfEq_rfl_apply,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1)
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀)
  (hιb : ∀ z : Circle, κ.map (c z) = planeDisc κ (z : ℂ))
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
  (hγ : ∀ t, (circleLoop c).cast hc.symm hc.symm t ∈ (𝓡∂ 2).boundary S)
  (hE : E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
    Surface.surfaceRelator g)

include hιb in
/-- **The action on the fundamental group is faithful.** -/
theorem injective_frameHom (hg : 2 ≤ g)
    (hκ : o.Preserves (QuantumRep.closedModelOrientation g) κ.map)
    (hsurj : Surjective ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
      C(S, Canon.HandlebodyProfile.Surface g)) x₀).comp E.symm.toMonoidHom)) :
    Injective (frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE) := by
  set X := Canon.HandlebodyProfile.Surface g
  let Sg : Surface.ClosedOriented X g :=
    ⟨QuantumRep.closedModelOrientation g,
      Surface.isOfType_of_homeomorph_standard
        (Surface.nonempty_homeomorph_closedModel_standard g).some⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.compactSpace
  refine (injective_iff_map_eq_one _).2 fun φ hφ => ?_
  obtain ⟨f₀, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨f, hf₀, U, hU, hUb, hfU⟩ := exists_eq_id_near_boundary κ hκ f₀
  rw [← hf₀] at hφ ⊢
  obtain ⟨F, hF, hFκ, r, hr, hFr⟩ := exists_extend hκ f hU hUb hfU
  set e := planeDisc κ
  set p := e 0 with hp
  have hy : κ.map x₀ = e 1 := by simpa [hc] using hιb 1
  -- the extension fixes the fundamental group at the centre
  have hF1 : F (κ.map x₀) = κ.map x₀ := by rw [← hFκ, f.2.1.2 x₀ hx₀]
  have hFp : F p = p := hFr 0 (mem_ball_self (by linarith))
  set ι : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  have hι : ∀ a, mapOfEq (F : C(X, X)) hF1 (FundamentalGroup.map ι x₀ a) =
      FundamentalGroup.map ι x₀ (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a) := fun a => by
    rw [← FundamentalGroup.mapOfEq_rfl_apply, ← FundamentalGroup.mapOfEq_rfl_apply]
    refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ι (F : C(X, X)) rfl hF1 hF1) a).trans
      (Eq.trans ?_ (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((f : S ≃ₜ S) : C(S, S)) ι
        (f.2.1.2 x₀ hx₀) rfl (congrArg ι (f.2.1.2 x₀ hx₀))) a).symm)
    congr 2
    exact ContinuousMap.ext fun z => (hFκ z).symm
  have hfix : ∀ a, mapOfEq (F : C(X, X)) hF1 a = a := fun a => by
    obtain ⟨w, rfl⟩ := hsurj a
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hι]
    refine congrArg _ (E.injective ?_)
    rw [← frameHom_mk hx₀ E _ hγ hE, hφ, E.apply_symm_apply]
    rfl
  let q : Path (κ.map x₀) p :=
    { toFun := fun t => e ((1 - (t : ℝ) : ℝ) : ℂ)
      continuous_toFun := (contMDiff_planeDisc κ).continuous.comp (by fun_prop)
      source' := by simp [hy]
      target' := by simp [hp] }
  have hFp_fix : ∀ a, mapOfEq (F : C(X, X)) hFp a = a := fun a => by
    obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath q).surjective a
    rw [mapOfEq_fundamentalGroupMulEquivOfPath (F : C(X, X)) hF1 hFp q q (fun t => ?_), hfix]
    refine (hFr _ ?_).symm
    have := t.2.1
    have := t.2.2
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  -- so it is smoothly isotopic to the identity
  have hconj : ∀ a, fundamentalGroupMulEquivOfPath ((Path.refl p).cast hFp rfl)
      (FundamentalGroup.map (F : C(X, X)) p a) = MulAut.conj 1 a := fun a => by
    rw [map_one, MulAut.one_apply]
    refine Eq.trans ?_ (hFp_fix a)
    have key : ∀ (z : X) (h : F p = z), fundamentalGroupMulEquivOfPath ((Path.refl z).cast h rfl)
        (FundamentalGroup.map (F : C(X, X)) p a) = mapOfEq (F : C(X, X)) h a := by
      rintro z rfl
      rw [FundamentalGroup.mapOfEq_rfl_apply]
      exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _
    exact key p hFp
  have htop := Sg.isOfType.isotopicThrough_one_of_conj (by omega) F _ 1 hconj
  have hmk : (QuotientGroup.mk ⟨F, hF⟩ : Surface.Mod Sg.orientation (∅ : Set X)) = 1 := by
    refine (Sg.bijective_toHomeoMod (by omega)).1 ?_
    rw [map_one, ← QuotientGroup.mk_one]
    exact Surface.HomeoMod.mk_eq_mk_iff.2 (Surface.isotopicThrough_homeoGroup_of_top htop)
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := (Surface.Mod.mk_eq_mk_iff.1 hmk).symm
  -- the track of the centre is trivial
  let H : (ContinuousMap.id X).Homotopy (F : C(X, X)) :=
    { toFun := fun z => G z.1 z.2
      continuous_toFun := hGs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [hG0]
      map_one_left := fun x => by simp [hG1] }
  let τ : Path p p :=
    { toFun := fun t => H (t, p)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simp
      target' := by simpa using hFp }
  have hτ : fromPath (Path.Homotopic.Quotient.mk τ) = 1 := by
    rw [← Subgroup.mem_bot, ← Sg.isOfType.center_fundamentalGroup_eq_bot (by omega) p,
      Subgroup.mem_center_iff]
    intro a
    have h := (mapOfEq_eq_conj_track H hFp τ (fun _ => rfl) a).symm.trans (hFp_fix a)
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  have hτh : τ.Homotopic (Path.refl p) :=
    Path.Homotopic.Quotient.exact hτ
  obtain ⟨M₀, hM₀, hM₀s, hM₀0, hM₀1⟩ := (Surface.smoothIsotopicThrough_of_homotopic_tracks
    Sg.orientation p BoundarylessManifold.isInteriorPoint hG hGs hG0
    (F' := fun _ => 1) (fun _ => one_mem _) contMDiff_snd rfl
    (p := τ) (p' := Path.refl p) (fun _ => rfl) (fun _ => rfl) hτh).symm
  -- turned until it fixes a disc
  obtain ⟨M, hM, hMs, hM0, ⟨ε, hε, hMε⟩, m, hMT⟩ := exists_turned_isotopy
    (o' := Sg.orientation) (injective_planeDisc κ) (contMDiff_planeDisc κ)
    (bijective_mfderiv_planeDisc κ) (G := M₀)
    (fun t => Surface.mem_diffeoGroup_empty_of_mem_singleton (hM₀ t)) hM₀s hM₀0
    (fun t => (Surface.mem_diffeoGroup_singleton_iff.1 (hM₀ t)).2) (r := r) (by linarith)
    (fun z hz => by rw [hM₀1, hG1, hFr z hz])
  obtain ⟨Ψf, hΨf, -, -, -, hΨo, r', a, hr', -, hΨe⟩ := exists_discScale Sg.orientation
    (injective_planeDisc κ) (contMDiff_planeDisc κ) (bijective_mfderiv_planeDisc κ)
    (lt_min hε (show (0 : ℝ) < 1 / 3 by norm_num)) hr
  set Ψ := Ψf 1
  have hΨF : F * Ψ = Ψ * F := Homeomorph.ext fun y => by
    show F (Ψ y) = Ψ (F y)
    by_cases hy : y ∈ e '' ball 0 r
    · have hΨy : Ψ y ∈ e '' ball 0 r := by
        by_contra h
        exact h ((Ψ.injective (hΨo 1 _ h)).symm ▸ hy)
      obtain ⟨z, hz, hzy⟩ := hy
      obtain ⟨w, hw, hwy⟩ := hΨy
      rw [← hwy, hFr w hw, hwy, ← hzy, hFr z hz]
    · have hFy : F y ∉ e '' ball 0 r := fun ⟨z, hz, hzy⟩ => hy
        ⟨z, hz, F.injective ((hFr z hz).trans hzy)⟩
      rw [hΨo 1 y hy, hΨo 1 _ hFy]
  obtain ⟨T, -, hTe, hTo, -, fT, hfT, hfTm⟩ := exists_turnClass (κ := κ) hx₀ c hc hιb E hγ hE hκ
    (hΨf 1) hr' (fun z hz => ⟨(hΨe z hz).1, ball_subset_ball (min_le_right _ _) (hΨe z hz).2⟩) m
  have hK : ∀ t, ∀ z ∈ ball (0 : ℂ) r', (Ψ⁻¹ * M t * Ψ) (e z) = e z := fun t z hz => by
    show Ψ.symm (M t (Ψ (e z))) = e z
    rw [(hΨe z hz).1, hMε t _ (ball_subset_ball (min_le_left _ _) (hΨe z hz).2),
      ← (hΨe z hz).1, Ψ.symm_apply_apply]
  have hclass : (QuotientGroup.mk (fT * f) : Surface.Mod o (∅ : Set S)) = 1 := by
    rw [← QuotientGroup.mk_one]
    refine (mk_eq_of_family hκ (F := fun t => Ψ⁻¹ * M t * Ψ)
      (fun t => mul_mem (mul_mem (inv_mem (hΨf 1)) (hM t)) (hΨf 1)) ?_
      (fun t => image_range_map_of_eqOn κ hr'.le (hK t)) (fun t b hb => ?_) (fun x => ?_)
      fun x => ?_).symm
    · exact (Surface.contMDiff_symm_of_mem_diffeoGroup (hΨf 1)).comp
        (hMs.comp (contMDiff_fst.prodMk
          ((Surface.contMDiff_of_mem_diffeoGroup (hΨf 1)).comp contMDiff_snd)))
    · obtain ⟨z, hz, hzb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
      rw [← hzb, hK t z (by simpa [mem_sphere_zero_iff_norm.1 hz] using hr')]
    · simp [hM0]
    · show κ.map ((fT : S ≃ₜ S) ((f : S ≃ₜ S) x)) = _
      rw [hfT, hFκ, hMT T hTe hTo, hM₀1, hG1]
      show _ = Ψ.symm (T ((F * Ψ) (κ.map x)))
      rw [hΨF]
      rfl
  have hm : m = 0 := relatorConj_zpow_eq_one (by omega : 1 ≤ g) (by
    have h := congrArg (frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE) hclass
    rwa [QuotientGroup.mk_mul, map_mul, hfTm, hφ, mul_one, map_one] at h)
  have hT : T = 1 := Homeomorph.ext fun y => by
    by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      rw [hTe, hm]
      simp [Surface.radialTurn]
      rfl
    · exact hTo y hy
  have hfT1 : fT = 1 := Subtype.ext (Homeomorph.ext fun x => κ.injective_map (by
    rw [hfT, hT]; simp))
  rwa [hfT1, one_mul] at hclass

end FiniteTypeFoundations.MoritaCore
