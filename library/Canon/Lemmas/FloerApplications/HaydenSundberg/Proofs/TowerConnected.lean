/-
A tower domain over a sheet is simply connected when the shelf kills the group of its cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.NullLinking
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetSlices
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.TubeCollapse

/-!
# Simply connected tower domains

Let the slices of a tower pair over a sheet be the placed slab, thin tubes and balls carried by
a homeomorphism of space, and let the carried circles be a link whose group has only trivial
homomorphisms killing the loops of the shelf that shrink in the thick sheet.  Then the domain is
simply connected: the group of the middle column is a quotient of that of the link, and the shelf
has a point outside the carried balls, as otherwise the linking number with one of the components
would kill all these loops.

## Main results

* `FarFloer.HaydenSundberg.IsTowerPair.simplyConnectedSpace_of_shelf_killed`.
-/

open Set Function Metric Knot FundamentalGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A part of the directions that holds the point at infinity leaves the directions of the rest
of space, so it has a path connected complement when the rest of space is path connected. -/
theorem isPathConnected_sphere_diff {V : Set E3} {K : Set E4} (hV : IsPathConnected Vᶜ)
    (hK : ∀ u : E4, ‖u‖ = 1 → (u ∈ K ↔ u 3 = 1 ∨ ∃ p ∈ V, u = stereoInv p)) :
    IsPathConnected (sphere (0 : E4) 1 \ K) := by
  suffices h : sphere (0 : E4) 1 \ K = (fun p : E3 => (stereoInv p : E4)) '' Vᶜ from
    h ▸ hV.image contDiff_coe_stereoInv.continuous
  refine Subset.antisymm ?_ ?_
  · rintro u ⟨hu, hn⟩
    have hu' := mem_sphere_zero_iff_norm.1 hu
    rw [hK u hu', not_or] at hn
    obtain ⟨p, rfl⟩ := (eq_pole_or_stereoInv hu').resolve_left hn.1
    exact ⟨p, fun hp => hn.2 ⟨p, hp, rfl⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(stereoInv p).2, fun h => ?_⟩
    rcases (hK _ (norm_coe_stereoInv p)).1 h with h | ⟨q, hq, he⟩
    · exact stereoInv_apply_three_ne_one p h
    · exact hp (stereoInv_injective (Subtype.ext he) ▸ hq)

variable {S : SheetData} (H : S.IsGood) {ι ι' : E3 → E3} (P : IsSheetPlacement S ι ι')
  {C : Fin 2 → E3} {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i)
  (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j))
  (Z : E3 ≃ₜ E3) {L : Knot.Link (𝓡 3) E3 2}
  (hL : ∀ i, Set.range (L i) = Z '' {p | torusQ (C i) (R i) p = 0})
  (hgroup : ∀ {G : Type} [Group G] {p : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p →* G),
    (∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ S.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ S.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → KillsLoop φ γ) → φ = 1)

include H hR hsep hL hgroup in
/-- **The shelf does not lie in the carried balls**: it is connected, and inside one ball the
linking number with the other component would kill its loops. -/
theorem exists_shelf_two_le_ballFun : ∃ p ∈ S.shelf, 2 ≤ ballFun C R (Z.symm p) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  obtain ⟨d, hd, hiff⟩ := exists_ballFun_lt_two_iff (C := C) hR hsep
  have hball : ∀ p, ballFun C R p < 2 → ∃ j, p ∈ ball (C j) (2 * R j) := fun p hp => by
    obtain ⟨j, hj⟩ := (hiff p).1 hp
    refine ⟨j, mem_ball.2 ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR j])
      ((hj.trans (hd j).2).trans_eq (by ring))
  have hdis : ∀ i j, i ≠ j → Disjoint (ball (C i) (2 * R i)) (ball (C j) (2 * R j)) :=
    fun i j hij => ball_disjoint_ball (hsep i j hij)
  -- the shelf lies in one piece
  obtain ⟨i, j, hij, hpiece⟩ : ∃ i j, i ≠ j ∧
      ∀ p ∈ S.shelf, Z.symm p ∈ {q | ballFun C R q < 2} ∩ ball (C j) (2 * R j) := by
    have hpre := (H.isPathConnected_shelf.image Z.symm.continuous).isConnected.isPreconnected
    rcases hpre.subset_or_subset isOpen_ball isOpen_ball (hdis 0 1 (by decide)) (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨k, hk⟩ := hball _ (hcon p hp)
      fin_cases k
      exacts [Or.inl hk, Or.inr hk]) with h | h
    · exact ⟨1, 0, by decide, fun p hp => ⟨hcon p hp, h (mem_image_of_mem _ hp)⟩⟩
    · exact ⟨0, 1, by decide, fun p hp => ⟨hcon p hp, h (mem_image_of_mem _ hp)⟩⟩
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  have hi : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
  let f : C(L.complementOf Finset.univ, ↥(range (L i))ᶜ) := ⟨fun v => ⟨v, fun ⟨t, ht⟩ =>
    (L.mem_complementOf Finset.univ _).1 v.2 i (Finset.mem_univ i) t ht⟩,
    continuous_subtype_val.subtype_mk _⟩
  let p : L.complementOf Finset.univ := T.meridianOf Finset.univ i 1
  have hkill := hgroup ((Knot.linkingHom hi (L.periodic i) (f p)).comp
    (FundamentalGroup.map f p)) fun γ hγ _ _ _ => KillsLoop.comp_map f
      (killsLoop_of_nullhomotopic _ ?_)
  · obtain ⟨μ, hμ⟩ : ∃ μ, RepresentsLoop μ (T.meridianOf Finset.univ i) :=
      ⟨_, representsLoop_circleClass _⟩
    let m : C(Circle, E3) := ⟨fun z => T i (0, z), (T.continuous i).comp
      (continuous_const.prodMk continuous_subtype_val)⟩
    have hm : ∀ z, m z ∉ range (L i) := fun z => (f (T.meridianOf Finset.univ i z)).2
    have h := DFunLike.congr_fun hkill μ
    rw [MonoidHom.comp_apply, Knot.linkingHom_eq_linkingWith hi (L.periodic i) f hμ m hm
      (fun _ => rfl), MonoidHom.one_apply, ofAdd_eq_one] at h
    exact linkingWith_meridian_ne_zero T i m (fun _ => rfl) hm h
  -- the loop shrinks in the piece
  have hsub : ∀ q ∈ {q | ballFun C R q < 2} ∩ ball (C j) (2 * R j), Z q ∉ range (L i) := by
    intro q hq hL'
    obtain ⟨q', hq', he⟩ := (hL i).le hL'
    obtain rfl := Z.injective he
    have h0 : torusQ (C i) (R i) q' = 0 := hq'
    refine (hdis i j hij).ne_of_mem (mem_ball.2 ?_) hq.2 rfl
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith [hR i]) ((norm_sub_sq_le_of_torusQ_lt (hR i)
      (by rw [h0]; have := hR i; positivity)).trans_le ?_)
    nlinarith [hR i]
  have : ContractibleSpace ↥({q | ballFun C R q < 2} ∩ ball (C j) (2 * R j)) :=
    (convex_ballFun_lt hR hsep j).contractibleSpace ⟨_, hpiece _ (hγ 1)⟩
  let γp : C(Circle, ↥({q | ballFun C R q < 2} ∩ ball (C j) (2 * R j))) :=
    ⟨fun z => ⟨Z.symm (γ z : E3), hpiece _ (hγ z)⟩,
      (Z.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
  let back : C(↥({q | ballFun C R q < 2} ∩ ball (C j) (2 * R j)), ↥(range (L i))ᶜ) :=
    ⟨fun q => ⟨Z q, hsub q q.2⟩, (Z.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have e : f.comp γ = back.comp γp :=
    ContinuousMap.ext fun z => Subtype.ext (Z.apply_symm_apply _).symm
  exact e ▸ ((id_nullhomotopic _).comp_right back).comp_left γp

variable {r : ℝ} (hr : 0 < r) (hrR : ∀ i, r ≤ R i / 2) {δ : ℝ} {e e' k k' g g' : E4 → ℝ}
  {χ χ' ψ ψ' : E4 → E4}
  (hg : ∀ u : E4, ‖u‖ = 1 → (g u < 2 ↔ u 3 = 1 ∨
    ∃ p ∈ ι '' {q | S.slabFun q < 2}, u = stereoInv p))
  (hk : ∀ u : E4, ‖u‖ = 1 → (k u < 1 ↔ ∃ p, roundTube C R r p < 1 ∧ u = stereoInv (Z p)))
  (he : ∀ u : E4, ‖u‖ = 1 → (e u < 2 ↔ ∃ p, ballFun C R p < 2 ∧ u = stereoInv (Z p)))

include H P hR hsep hL hgroup hr hrR hg hk he in
/-- **The domain of a tower over a sheet is simply connected** when homomorphisms of the group
of its cores that kill the loops of the shelf contractible in the thick sheet are trivial. -/
theorem IsTowerPair.simplyConnectedSpace_of_shelf_killed
    (T : IsTowerPair δ e e' k k' g g' (sphereFun (1/2) S.colFun) χ χ' ψ ψ') :
    SimplyConnectedSpace {y | 0 ≤ towerFun e k g (sphereFun (1/2) S.colFun) y} := by
  obtain ⟨Tb⟩ := Knot.Tube.nonempty L
  have hU : ∀ y : E3, y ∈ L.complementOf Finset.univ ↔
      ∀ i, torusQ (C i) (R i) (Z.symm y) ≠ 0 := fun y => by
    rw [Knot.Link.mem_complementOf]
    refine ⟨fun h i h0 => ?_, fun h i _ t ht => h i ?_⟩
    · obtain ⟨t, ht⟩ : y ∈ Set.range (L i) := (hL i).ge ⟨_, h0, Z.apply_symm_apply y⟩
      exact h i (Finset.mem_univ i) t ht
    · obtain ⟨q, hq, rfl⟩ : y ∈ Z '' {p | torusQ (C i) (R i) p = 0} := (hL i).le ⟨t, ht⟩
      rwa [Z.symm_apply_apply]
  obtain ⟨a, ha, -, hTiff⟩ := exists_roundTube_lt_one_iff (C := C) hR hsep hr hrR
  obtain ⟨Q, hQ, hQ1, hQid⟩ := exists_tubeRetraction (C := C) hR hsep hr hrR
  -- the middle column
  have hFU : ∀ p, 1 ≤ roundTube C R r p → Z p ∈ L.complementOf Finset.univ := fun p hp => by
    rw [hU, Z.symm_apply_apply]
    exact fun i h0 => hp.not_gt ((hTiff p).2 ⟨i, by rwa [h0]⟩)
  obtain ⟨hcK, ρ, hρ, hsurj⟩ := exists_sphereCollapse (K := {u | k u < 1}) Z
    contDiff_roundTube.continuous (isCompact_roundTube_le hR hr hrR)
    (L.complementOf Finset.univ).isOpen (Tb.isPathConnected_complementOf Finset.univ) hFU
    (hQ.mono fun p hp => by simpa using (hU (Z p)).1 hp)
    (fun p hp => hQ1 p (by simpa using (hU (Z p)).1 hp)) hQid hk
  -- the inner slab
  obtain ⟨Qb, hQb, hQb2, hQbid⟩ := exists_ballRetraction (C := C) hR hsep
  obtain ⟨d, hd, hBiff⟩ := exists_ballFun_lt_two_iff (C := C) hR hsep
  have hmemb : ∀ p, Z p ∈ (Z '' Set.range C)ᶜ → p ∉ Set.range C := fun p h hp =>
    h (mem_image_of_mem Z hp)
  obtain ⟨hcE, -⟩ := exists_sphereCollapse (K := {u | e u < 2}) Z contDiff_ballFun.continuous
    (isCompact_ballFun_le hR) ((finite_range C).image Z).isClosed.isOpen_compl
    (((finite_range C).image Z).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num))
    (fun p hp => by
      rintro ⟨_, ⟨i, rfl⟩, h⟩
      refine hp.not_gt ((hBiff p).2 ⟨i, ?_⟩)
      rw [Z.injective h, sub_self, norm_zero, zero_pow two_ne_zero]
      exact (hd i).1)
    (hQb.mono hmemb) (fun p hp => hQb2 p (hmemb p hp)) hQbid he
  -- the outer slab and column
  have hcG : IsPathConnected (sphere (0 : E4) 1 \ {u | g u < 2}) :=
    isPathConnected_sphere_diff (IsSheetPlacement.isPathConnected_compl_slab H P) hg
  have hcΓ : IsPathConnected (sphere (0 : E4) 1 \ {u | sphereFun (1/2) S.colFun u < 1}) := by
    refine isPathConnected_sphere_diff (V := {p | S.colFun p < 1})
      (by simpa only [compl_ofPred, not_lt] using H.isPathConnected_thickSheet) fun u hu => ?_
    show sphereFun (1/2) S.colFun u < 1 ↔ _
    rcases eq_pole_or_stereoInv hu with h | ⟨p, rfl⟩
    · rw [sphereFun_of_pole hu h]
      exact iff_of_true (by norm_num) (Or.inl h)
    · rw [sphereFun_stereoInv]
      refine ⟨fun hp => Or.inr ⟨p, hp, rfl⟩, fun h => ?_⟩
      obtain ⟨q, hq, hpq⟩ := h.resolve_left (stereoInv_apply_three_ne_one p)
      rwa [stereoInv_injective (Subtype.ext hpq)]
  -- the shelf is off the slices
  have hkg : ∀ u : E4, ‖u‖ = 1 → k u < 1 → g u < 2 := fun u hu hlt => by
    rcases T.mid u hu with h | ⟨h, -⟩ | ⟨-, h⟩ <;> linarith [T.pos]
  have hshelf : ∀ p ∈ S.shelf, 2 ≤ g (stereoInv p : E4) := fun p hp => not_lt.1 fun hlt => by
    obtain ⟨q, ⟨x, hx, rfl⟩, he'⟩ := ((hg _ (norm_coe_stereoInv p)).1 hlt).resolve_left
      (stereoInv_apply_three_ne_one p)
    have hx' : S.slabFun x < 2 := hx
    refine P.notMem_image_of_shelf H hp (stereoInv_injective (Subtype.ext he') ▸ ?_)
    exact mem_image_of_mem ι (H.mem_modelRegion_of_slabFun_lt (by linarith))
  have hshelf1 : ∀ p ∈ S.shelf, 1 ≤ roundTube C R r (Z.symm p) := fun p hp => not_lt.1 fun hlt =>
    (hshelf p hp).not_gt (hkg _ (norm_coe_stereoInv p)
      ((hk _ (norm_coe_stereoInv p)).2 ⟨_, hlt, by rw [Z.apply_symm_apply]⟩))
  have hshelfU : ∀ p ∈ S.shelf, p ∈ L.complementOf Finset.univ := fun p hp => by
    simpa using hFU _ (hshelf1 p hp)
  -- the base point
  obtain ⟨p₀, hp₀, hp₀e⟩ := exists_shelf_two_le_ballFun H hR hsep Z hL hgroup
  have hwΓ : (stereoInv p₀ : E4) ∈ sphere (0 : E4) 1 \ {u | sphereFun (1/2) S.colFun u < 1} :=
    ⟨(stereoInv p₀).2, by simpa using H.one_le_colFun_of_shelf hp₀⟩
  have hwK : (stereoInv p₀ : E4) ∈ sphere (0 : E4) 1 \ {u | k u < 1} :=
    ⟨(stereoInv p₀).2, fun h => (hshelf p₀ hp₀).not_gt (hkg _ (norm_coe_stereoInv p₀) h)⟩
  have hwE : 2 ≤ e (stereoInv p₀ : E4) := not_lt.1 fun hlt => by
    obtain ⟨q, hq, he'⟩ := (he _ (norm_coe_stereoInv p₀)).1 hlt
    rw [stereoInv_injective (Subtype.ext he'), Z.symm_apply_apply] at hp₀e
    exact hp₀e.not_gt hq
  refine (T.isSimplyConnected_towerFun hcE hcG hcK hcΓ _ hwΓ hwK (hshelf p₀ hp₀) hwE
    fun {G} _ φ φ₁ hagree _ => H.eq_one_of_shelf_killed hshelf hkg hp₀ hwΓ hwK
      (fun χ₁ hχ₁ => ?_) φ φ₁ hagree).simplyConnectedSpace
  -- the loops of the shelf in the group of the cores
  let x₀ : L.complementOf Finset.univ := ⟨p₀, hshelfU p₀ hp₀⟩
  have hρ₀ : ρ x₀ = ⟨_, hwK⟩ := Subtype.ext (hρ x₀ (hshelf1 p₀ hp₀))
  suffices key : ∀ w, ρ x₀ = w →
      ∀ χ₁ : FundamentalGroup ↥(sphere (0 : E4) 1 \ {u | k u < 1}) w →* G,
      (∀ (γ : Path (⟨p₀, hp₀⟩ : S.shelf) ⟨p₀, hp₀⟩) (q : Path w w),
        (γ.map (continuous_inclusion (t := {p : E3 | 1 ≤ S.colFun p})
          fun _ h => H.one_le_colFun_of_shelf h)).Homotopic (Path.refl _) →
        (∀ t, (q t : E4) = stereoInv (γ t : E3)) →
          χ₁ (fromPath (Path.Homotopic.Quotient.mk q)) = 1) → χ₁ = 1 from
    key _ hρ₀ χ₁ hχ₁
  rintro _ rfl χ₁ hχ₁
  suffices h : χ₁.comp (FundamentalGroup.map ρ x₀) = 1 by
    refine MonoidHom.ext fun z => ?_
    obtain ⟨v, rfl⟩ := hsurj x₀ (hshelf1 p₀ hp₀) z
    exact DFunLike.congr_fun h v
  refine hgroup _ fun γ hγ γ' hγ' hnull => ?_
  have : PathConnectedSpace S.shelf := isPathConnected_iff_pathConnectedSpace.1
    H.isPathConnected_shelf
  let γs : C(Circle, S.shelf) := ⟨fun z => ⟨γ z, hγ z⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let j : C(S.shelf, L.complementOf Finset.univ) := ⟨fun p => ⟨p, hshelfU p p.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let thick : C(S.shelf, {p : E3 | 1 ≤ S.colFun p}) := ⟨_,
    continuous_inclusion (t := {p : E3 | 1 ≤ S.colFun p}) fun _ h => H.one_le_colFun_of_shelf h⟩
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop (⟨p₀, hp₀⟩ : S.shelf) γs
  have ej : j.comp γs = γ := ContinuousMap.ext fun z => Subtype.ext rfl
  have et : thick.comp γs = γ' := ContinuousMap.ext fun z => Subtype.ext (hγ' z).symm
  have h1 : FundamentalGroup.map thick _ g₀ = 1 :=
    (et ▸ hg₀.map thick).eq_one_iff_nullhomotopic.2 hnull
  refine KillsLoop.of_representsLoop (ej ▸ hg₀.map j) ?_
  induction g₀ using Quotient.inductionOn with
  | _ β =>
    exact hχ₁ β ((β.map j.continuous).map ρ.continuous) (Path.Homotopic.Quotient.eq.1 h1)
      fun t => hρ _ (hshelf1 _ (β t).2)

end FarFloer.HaydenSundberg

end
