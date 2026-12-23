/-
The two images of the surface in the free product of the capped tubed surface and the letters.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Tubed
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledGenerators
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy

/-!
# The data of two halves in a band

Let the split along the surface tubed at the strand `i` have an injective homomorphism of its
capped surface and one letter for each of its strands into the first piece, as the pairing gives.
The halves lift: the capped tubed surface is the group of two copies joined along a circle, the
two images of the group of a half go to its two factors as capping does, and, up to conjugation
and inverses, the circle of the strand `i` becomes the joined circle and each other the letter of
its strand.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_doubledData`
-/

open Set Function Topology FundamentalGroup Surface Port.SurfaceWord
open Monoid (Coprod)
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {S : Split M}
  (H : S.DoubledHalves) (y : ∀ b, H.half b) {m : ℕ} (hm : S.num = m + 1)
  (e : ∀ b, FundamentalGroup (H.half b) (y b) ≃*
    FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m)) (δ : ℤˣ)
  (he : ∀ (j : Fin (m + 1)) (f : C(Circle, H.half true)),
    (∀ u, (f u : M) = S.circle (2 * (j : ℕ) + 1) u) →
      RepresentsLoop ((e true).symm (peripheralWord H.genus m j ^ (δ : ℤ))) f)
  (he' : ∀ (j : Fin (m + 1)) (f : C(Circle, H.half false)),
    (∀ u, (f u : M) = S.circle (2 * (j : ℕ) + 2) u) →
      RepresentsLoop ((e false).symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ))) f)

include hm he he' in
/-- **The data.** The two lifts `jb`, their images in the two factors of `p`, the letter or the
joined circle of each strand, and the loops of the manifold that the lifts stand for. -/
theorem exists_doubledData (i : Fin (m + 1)) (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one (i : ℕ)) hn).surface]
    (x₀ : (S.tubeSplit (odd_two_mul_add_one (i : ℕ)) hn).surface) {u₀ : Circle} {k₀ : ℕ}
    (hk₀ : S.rimAngle k₀ ∉ S.band (2 * (i : ℕ) + 1)) (hx₀ : (x₀ : M) = S.circle k₀ u₀) :
    let T := S.tubeSplit (odd_two_mul_add_one (i : ℕ)) hn
    let B := FundamentalGroup T.surface x₀ ⧸ T.circleKernel x₀ univ
    let C := PresentedGroup {orientableWord H.genus}
    ∀ {U : Type} (idx : ↥(univ : Set ℕ) → U), Surjective idx →
      (∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * T.num] → idx k = idx k') →
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → (k' : ℕ) ≡ k + 1 [MOD 2 * T.num] →
        idx k' = idx k) →
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → Odd (k' : ℕ) → idx k = idx k' →
        (k : ℕ) ≡ k' [MOD 2 * T.num]) →
      ∀ h : Coprod B (FreeGroup U) →*
          FundamentalGroup T.pieceOne (Set.inclusion inter_subset_left x₀),
      (∀ g, ∃ k ∈ T.circleKernel x₀ univ,
        h (.inl (QuotientGroup.mk g)) = T.surfaceHomOne x₀ (g * k)) →
      h.range = (T.surfaceHomOne x₀).range →
      (∀ (k : (univ : Set ℕ)) (f : C(Circle, T.surface)), (∀ u, (f u : M) = T.circle k u) →
        ∀ z, RepresentsLoop z f → ∃ d ∈ (T.surfaceHomOne x₀).range,
          T.surfaceHomOne x₀ z = d * h (.inr (.of (idx k))) * d⁻¹ ∨
            T.surfaceHomOne x₀ z = d * (h (.inr (.of (idx k))))⁻¹ * d⁻¹) →
      Injective h →
      ∃ (hx : (x₀ : M) ∈ S.tubedAt (2 * (i : ℕ) + 1))
        (θB : FreeGroup ((Fin H.genus × Fin 2) ⊕ (Fin H.genus × Fin 2)) →* B)
        (p : B →* Coprod C C)
        (jb : Bool → FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →* Coprod B (FreeGroup U))
        (σ : Fin (m + 1) → Option U),
        Surjective θB ∧ θB.ker = Subgroup.normalClosure {doubledRelator H.genus} ∧
        p.comp (θB.comp (FreeGroup.map Sum.inl)) =
          Coprod.inl.comp (PresentedGroup.mk {orientableWord H.genus}) ∧
        p.comp (θB.comp (FreeGroup.map Sum.inr)) =
          Coprod.inr.comp (PresentedGroup.mk {orientableWord H.genus}) ∧
        (∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jb true d)) = Coprod.inl (capAll H.genus m d)) ∧
        (∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jb false d)) = Coprod.inr (capAll H.genus m d)) ∧
        Bijective σ ∧ σ i = none ∧
        (∀ j, σ j = none → ∃ (z : B) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B) (jb true (peripheralWord H.genus m j))
            = z * θB (FreeGroup.map Sum.inl (orientableWord H.genus)) ^ ε * z⁻¹) ∧
        (∀ j u, σ j = some u → ∃ (z : Coprod B (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          jb true (peripheralWord H.genus m j) = z * Coprod.inr (FreeGroup.of u) ^ ε * z⁻¹) ∧
        ∀ b, ∃ q : Path (H.halfIncl b (2 * (i : ℕ) + 1) (y b)) ⟨x₀, hx⟩, ∀ d,
          T.pieceHomOne x₀ (h (jb b d)) =
            FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
              C(S.tubedAt (2 * (i : ℕ) + 1), M)) ⟨x₀, hx⟩
              (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map
                (H.halfIncl b (2 * (i : ℕ) + 1)) (y b) ((e b).symm d))) := by
  intro T B C U idx hidx hmod hadj hone h hdef hrange hcirc hh
  classical
  have hTn : T.num = m := by rw [show T.num = S.num - 1 from rfl, hm, Nat.add_sub_cancel]
  have hm0 : 0 < m := by omega
  have hl := odd_two_mul_add_one (i : ℕ)
  obtain ⟨E₀, G, hG0, hG1, -, hfix⟩ := S.exists_tubedAt_homeomorph_pushedTube hl
  let E : S.tubedAt (2 * (i : ℕ) + 1) ≃ₜ T.surface :=
    E₀.trans (Homeomorph.setCongr (S.tubeSplit_surface hl hn).symm)
  have hx : (x₀ : M) ∈ S.tubedAt (2 * (i : ℕ) + 1) :=
    hx₀ ▸ Or.inl (S.circle_mem_surface _ _)
  set x : S.tubedAt (2 * (i : ℕ) + 1) := ⟨x₀, hx⟩
  have hGx : ∀ t, G (t, x) = x := fun t => (hfix u₀ k₀ hk₀ t x hx₀).trans hx₀.symm
  have hEx : E x = x₀ := Subtype.ext ((hG1 x).symm.trans (hGx 1))
  -- the group of the tubed surface is that of the new surface
  let eE : FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x ≃* FundamentalGroup T.surface x₀ :=
    MulEquiv.ofBijective (mapOfEq (E : C(_, T.surface)) hEx)
      (bijective_mapOfEq_of_homotopicRel _ (E.symm : C(T.surface, _)) hEx
        (E.symm_apply_eq.2 hEx.symm)
        (by rw [Homeomorph.symm_comp_toContinuousMap]; exact .refl _)
        (by rw [Homeomorph.toContinuousMap_comp_symm]; exact .refl _))
  let incl : C(S.tubedAt (2 * (i : ℕ) + 1), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hpiece : ∀ g, T.pieceHomOne x₀ (T.surfaceHomOne x₀ (eE g)) =
      FundamentalGroup.map incl x g := by
    intro g
    have hrel : incl.HomotopicRel
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(T.surface, M)).comp (E : C(_, T.surface)))
        {x} := ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hG0
      map_one_left := hG1
      prop' := fun t z (hz : z = x) => by
        subst hz
        exact (hGx t).trans rfl }⟩
    refine Eq.trans ?_ (DFunLike.congr_fun
      (mapOfEq_eq_of_homotopicRel hrel rfl (congrArg Subtype.val hEx)).symm g) |>.trans
        (mapOfEq_rfl_apply incl g)
    obtain ⟨w, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    simp only [eE, MulEquiv.ofBijective_apply, mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    rfl
  -- the numbers of the circles
  have hnum : ∀ j : Fin (m + 1), j ≠ i → ((j - i - 1 : Fin (m + 1)) : ℕ) < m ∧
      ∀ p, p = 1 ∨ p = 2 →
        T.circle (2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + p) = S.circle (2 * (j : ℕ) + p) := by
    intro j hj
    have hr : ((j - i - 1 : Fin (m + 1)) : ℕ) < m := by
      refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (j - i - 1 : Fin (m + 1)).2) fun h => hj ?_
      have h' : j - i - 1 = Fin.last m := Fin.ext h
      rw [sub_eq_iff_eq_add, Fin.last_add_one, sub_eq_zero] at h'
      exact h'
    refine ⟨hr, fun p hp => ?_⟩
    rw [S.tubeSplit_circle hl hn (by omega) (by omega)]
    refine S.circle_eq_of_modEq ?_
    have hsum : (((j - i - 1 : Fin (m + 1)) : ℕ) + (i : ℕ) + 1) % (m + 1) = (j : ℕ) := by
      have h := congrArg Fin.val (show (j - i - 1 : Fin (m + 1)) + i + 1 = j by abel)
      rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod] at h
      exact h
    rw [hm, Nat.ModEq, ← hsum,
      show 2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + p + (2 * (i : ℕ) + 1) + 1 =
        2 * (((j - i - 1 : Fin (m + 1)) : ℕ) + (i : ℕ) + 1) + p by ring]
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod_mul_left]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod]
  have hoff : ∀ (j : Fin (m + 1)) (p : ℕ), p = 1 ∨ p = 2 →
      (2 * (j : ℕ) + p ∈ S.otherCircles (2 * (i : ℕ) + 1) ↔ j ≠ i) := fun j p hp => by
    have hj := j.2
    have hi := i.2
    show ¬ _ ≡ 2 * (i : ℕ) + 1 [MOD _] ∧ ¬ _ ≡ 2 * (i : ℕ) + 2 [MOD _] ↔ _
    rw [filledCircles_modEq (by omega) (by omega) hp (Or.inl rfl),
      filledCircles_modEq (by omega) (by omega) hp (Or.inr rfl), Ne, Fin.ext_iff]
    omega
  have hoff' : ∀ k ∈ S.otherCircles (2 * (i : ℕ) + 1), ∃ (j : Fin (m + 1)) (p : ℕ),
      j ≠ i ∧ (p = 1 ∨ p = 2) ∧ S.circle k = S.circle (2 * (j : ℕ) + p) := by
    intro k hk
    obtain ⟨k', ⟨j, hj, hk'⟩, hkk⟩ := exists_filledCircles_modEq S.num_pos k
    obtain ⟨p, hp, rfl⟩ : ∃ p, (p = 1 ∨ p = 2) ∧ k' = 2 * j + p := by
      rcases hk' with rfl | rfl
      exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
    exact ⟨⟨j, hm ▸ Finset.mem_range.1 hj⟩, p, (hoff _ p hp).1
      ⟨fun h => hk.1 (hkk.trans h), fun h => hk.2 (hkk.trans h)⟩, hp, S.circle_eq_of_modEq hkk⟩
  have hback : ∀ k : ℕ, ∃ (j : Fin (m + 1)) (p : ℕ), j ≠ i ∧ (p = 1 ∨ p = 2) ∧
      k ≡ 2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + p [MOD 2 * T.num] := by
    intro k
    obtain ⟨k', ⟨r, hr, hk'⟩, hkk⟩ := exists_filledCircles_modEq T.num_pos k
    rw [Finset.mem_range, hTn] at hr
    obtain ⟨p, hp, rfl⟩ : ∃ p, (p = 1 ∨ p = 2) ∧ k' = 2 * r + p := by
      rcases hk' with rfl | rfl
      exacts [⟨1, .inl rfl, rfl⟩, ⟨2, .inr rfl, rfl⟩]
    let r' : Fin (m + 1) := ⟨r, by omega⟩
    refine ⟨r' + 1 + i, p, fun h => ?_, hp, by
      rwa [show r' + 1 + i - i - 1 = r' by abel]⟩
    rw [add_eq_right] at h
    have h' := congrArg Fin.val (add_right_cancel (h.trans (Fin.last_add_one m).symm))
    exact hr.ne h'
  -- the circles and the kernels along the homeomorphism
  have hE : ∀ k ∈ S.otherCircles (2 * (i : ℕ) + 1), ∀ (u : Circle)
      (z : S.tubedAt (2 * (i : ℕ) + 1)), (z : M) = S.circle k u → (E z : M) = S.circle k u :=
    fun k hk u z hz => (hG1 z).symm.trans (hfix u k (S.rimAngle_notMem_band hk) 1 z hz)
  have heE : ∀ {g} {f : C(Circle, S.tubedAt (2 * (i : ℕ) + 1))}, RepresentsLoop g f →
      RepresentsLoop (eE g) ((E : C(_, T.surface)).comp f) := fun hg =>
    hg.map_of_eq _ hEx
  set K₀ := S.circleKernel x (S.otherCircles (2 * (i : ℕ) + 1))
  have hKK : K₀.map eE.toMonoidHom = T.circleKernel x₀ univ := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ?_) ?_
    · refine le_of_le_of_eq (S.circleKernel_le_of_representsLoop
        ((QuotientGroup.mk' (T.circleKernel x₀ univ)).comp eE.toMonoidHom) fun k hk f hf => ?_) ?_
      · obtain ⟨j, p, hj, hp, hkp⟩ := hoff' k hk
        have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected_tubedAt i)
        obtain ⟨z, hz⟩ := exists_representsLoop x f
        refine ⟨z, hz, (QuotientGroup.eq_one_iff _).2
          (T.mem_circleKernel_of_representsLoop
            (mem_univ (2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + p)) _ (fun u => ?_) (heE hz))⟩
        rw [(hnum j hj).2 p hp, ← hkp]
        exact hE k hk u _ (hf u)
      · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    · have : (K₀.map eE.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance _ eE.surjective
      refine le_of_le_of_eq (T.circleKernel_le_of_representsLoop
        (QuotientGroup.mk' (K₀.map eE.toMonoidHom)) fun k _ g hg => ?_) (QuotientGroup.ker_mk' _)
      obtain ⟨j, p, hj, hp, hkp⟩ := hback k
      have hmem := (hoff j p hp).2 hj
      let g₀ : C(Circle, S.tubedAt (2 * (i : ℕ) + 1)) :=
        ⟨fun u => ⟨S.circle (2 * (j : ℕ) + p) u, Or.inl (S.circle_mem_surface _ u)⟩,
          (S.circle _).continuous.subtype_mk _⟩
      have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected_tubedAt i)
      obtain ⟨z, hz⟩ := exists_representsLoop x g₀
      refine ⟨eE z, ?_, (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem _
        (S.mem_circleKernel_of_representsLoop hmem g₀ (fun u => rfl) hz))⟩
      rw [show g = (E : C(_, T.surface)).comp g₀ from ContinuousMap.ext fun u => Subtype.ext <| by
        rw [hg u, T.circle_eq_of_modEq hkp, (hnum j hj).2 p hp]
        exact (hE _ hmem u (g₀ u) rfl).symm]
      exact heE hz
  obtain ⟨θ, p₀, ι, hθs, hθk, hpl, hpr, hpT, hpF, hW, hι⟩ :=
    H.exists_doubledGenerators y hm e δ he he' i x
  let q := QuotientGroup.congr K₀ (T.circleKernel x₀ univ) eE hKK
  -- lifts
  set kill := Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B)
  let L : FundamentalGroup T.surface x₀ →* Coprod B (FreeGroup U) :=
    (MonoidHom.ofInjective hh).symm.toMonoidHom.comp
      ((T.surfaceHomOne x₀).codRestrict h.range fun g => hrange ▸ ⟨g, rfl⟩)
  have hL : ∀ g, h (L g) = T.surfaceHomOne x₀ g := fun g =>
    MonoidHom.apply_ofInjective_symm hh _
  let N := (kill.ker.map h).comap (T.surfaceHomOne x₀)
  have hNn : N.Normal := ⟨fun n hn g => by
    obtain ⟨v, hv, hv'⟩ := Subgroup.mem_comap.1 hn
    refine Subgroup.mem_comap.2
      ⟨L g * v * (L g)⁻¹, (MonoidHom.normal_ker kill).conj_mem v hv _, ?_⟩
    simp only [map_mul, map_inv, hL, hv']⟩
  have hconj : ∀ (k : (univ : Set ℕ)) (f : C(Circle, T.surface)),
      (∀ u, (f u : M) = T.circle k u) → ∀ z, RepresentsLoop z f →
        ∃ (w : Coprod B (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          L z = w * Coprod.inr (FreeGroup.of (idx k)) ^ ε * w⁻¹ := by
    intro k f hf z hz
    obtain ⟨d, hd, hd'⟩ := hcirc k f hf z hz
    rw [← hrange] at hd
    obtain ⟨w, rfl⟩ := hd
    rcases hd' with hd' | hd'
    exacts [⟨w, 1, .inl rfl, hh (by rw [hL, hd']; simp)⟩,
      ⟨w, -1, .inr rfl, hh (by rw [hL, hd']; simp)⟩]
  have hK : T.circleKernel x₀ univ ≤ N := by
    refine le_of_le_of_eq (T.circleKernel_le_of_representsLoop (QuotientGroup.mk' N)
      fun k hk f hf => ?_) (QuotientGroup.ker_mk' N)
    obtain ⟨z, hz⟩ := exists_representsLoop x₀ f
    obtain ⟨w, ε, -, hw⟩ := hconj ⟨k, hk⟩ f hf z hz
    refine ⟨z, hz, (QuotientGroup.eq_one_iff z).2 (Subgroup.mem_comap.2 ⟨L z, ?_, hL z⟩)⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hw]
    simp [kill]
  have hkill : ∀ g, kill (L g) = QuotientGroup.mk g := fun g => by
    obtain ⟨k, hk, hk'⟩ := hdef g
    obtain ⟨v, hv, hv'⟩ := Subgroup.mem_comap.1 (hK hk)
    rw [map_mul, ← hL, ← hv', ← map_mul h] at hk'
    have e := congrArg kill (hh hk')
    rw [map_mul, MonoidHom.mem_ker.1 hv, mul_one, Coprod.lift_apply_inl] at e
    exact e.symm
  let jb : Bool → FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →* Coprod B (FreeGroup U) :=
    fun b => L.comp (eE.toMonoidHom.comp (ι b))
  have hjb : ∀ b d, kill (jb b d) = q (QuotientGroup.mk' K₀ (ι b d)) := fun b d => hkill _
  -- the letters
  have hodd : ∀ j : Fin (m + 1), Odd (2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + 1) := fun j =>
    odd_two_mul_add_one _
  let σ : Fin (m + 1) → Option U := fun j =>
    if j = i then none else some (idx ⟨2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + 1, mem_univ _⟩)
  have hσi : Injective σ := fun j j' hjj => by
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj']
    all_goals simp [σ, hj, hj'] at hjj
    have h1 := (hnum j hj).1
    have h2 := (hnum j' hj').1
    have hmod' : 2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + 1 =
        2 * ((j' - i - 1 : Fin (m + 1)) : ℕ) + 1 :=
      Nat.ModEq.eq_of_lt_of_lt (m := 2 * m) (by
        have h := hone _ _ (hodd j) (hodd j') hjj
        rwa [hTn] at h) (by omega) (by omega)
    exact sub_left_injective (sub_left_injective
      (Fin.ext (by omega) : j - i - 1 = j' - i - 1))
  have hσs : Surjective σ := by
    rintro (_ | u)
    · exact ⟨i, if_pos rfl⟩
    obtain ⟨k, rfl⟩ := hidx u
    obtain ⟨j, p, hj, hp, hkp⟩ := hback k
    refine ⟨j, ?_⟩
    simp only [σ, if_neg hj, Option.some.injEq]
    rcases hp with rfl | rfl
    · exact (hmod k _ hkp).symm
    · exact (hadj ⟨_, mem_univ _⟩ k (hodd j) (by simpa using hkp)).symm
  refine ⟨hx, q.toMonoidHom.comp θ, p₀.comp q.symm.toMonoidHom, jb, σ,
    q.surjective.comp hθs, ?_, ?_, ?_, fun d => ?_, fun d => ?_, ⟨hσi, hσs⟩, if_pos rfl,
    fun j hj => ?_, fun j u hj => ?_, fun b => ?_⟩
  · exact (MonoidHom.ker_mulEquiv_comp θ q).trans hθk
  · refine MonoidHom.ext fun w => ?_
    show p₀ (q.symm (q (θ _))) = _
    rw [q.symm_apply_apply]
    exact DFunLike.congr_fun hpl w
  · refine MonoidHom.ext fun w => ?_
    show p₀ (q.symm (q (θ _))) = _
    rw [q.symm_apply_apply]
    exact DFunLike.congr_fun hpr w
  · show p₀ (q.symm (kill (jb true d))) = _
    rw [hjb, q.symm_apply_apply, hpT]
  · show p₀ (q.symm (kill (jb false d))) = _
    rw [hjb, q.symm_apply_apply, hpF]
  · obtain rfl : j = i := by_contra fun hne => by simp [σ, hne] at hj
    refine ⟨1, -1, .inr rfl, ?_⟩
    rw [hjb, hW, map_inv, one_mul, inv_one, mul_one, zpow_neg_one]
    rfl
  · have hji : j ≠ i := fun hne => by simp [σ, hne] at hj
    simp only [σ, if_neg hji, Option.some.injEq] at hj
    subst hj
    obtain ⟨f, hf⟩ := H.exists_circle_in_half (k := 2 * (j : ℕ) + 1) (b := true)
      (by simp [parity_simps])
    obtain ⟨pth, hpth⟩ := hι true
    have hrep : RepresentsLoop (ι true (peripheralWord H.genus m j ^ (δ : ℤ)))
        ((H.halfIncl true (2 * (i : ℕ) + 1)).comp f) := by
      rw [hpth, representsLoop_mulEquivOfPath_iff]
      exact (he j f hf).map _
    obtain ⟨w, ε, hε, hw⟩ := hconj ⟨2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + 1, mem_univ _⟩ _
      (fun u => (hE _ ((hoff j 1 (.inl rfl)).2 hji) u
        ((H.halfIncl true (2 * (i : ℕ) + 1)) (f u)) (hf u)).trans
          (by rw [(hnum j hji).2 1 (.inl rfl)])) _ (heE hrep)
    have hδ : (jb true (peripheralWord H.genus m j)) ^ (δ : ℤ) =
        w * Coprod.inr (FreeGroup.of (idx ⟨2 * ((j - i - 1 : Fin (m + 1)) : ℕ) + 1,
          mem_univ _⟩)) ^ ε * w⁻¹ := by
      rw [← map_zpow]
      exact hw
    refine ⟨w, ε * δ, ?_, ?_⟩
    · rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
    · have h2 := congrArg (· ^ (δ : ℤ)) hδ
      simp only [← zpow_mul, conj_zpow, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        zpow_one] at h2
      exact h2
  · obtain ⟨pth, hpth⟩ := hι b
    refine ⟨pth, fun d => ?_⟩
    rw [← hpth]
    show T.pieceHomOne x₀ (h (L (eE (ι b d)))) = _
    rw [hL, hpiece]

end CyclicSurgery.Split.DoubledHalves

end
