/-
The homomorphisms of the group of a closed braid knot onto the integers, on the loops of a page
and on the loop around the axis.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Braid.BookRegionsCharts
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Burau.FoxOrder
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.Knot.SphereComplementGroup

/-!
# The loop around the axis of a closed braid knot

Let `L` be the closed braid of a non-empty word `w` on `n` strands, and suppose that `L` is a
knot. The slice of the page at the depth `1 / 4` carries the loops of the page to loops of the
complement of `L`. Every homomorphism `Φ` from the group of the complement onto the infinite
cyclic group takes one and the same value, a generator, on the images of the `n` free generators
of the group of the page: the map of the whole word permutes these generators up to conjugacy,
and this permutation is a cycle because `L` is a knot. So the value of `Φ` on the image of a loop
`l` of the page is, up to sign, the number of times that `l` crosses the rays going up from the
removed points of the page, counted with signs.

The boundary of a rectangle of the page that contains the `n` removed points crosses each ray
once. Its slice is a loop of the complement of `L` in the 3-sphere that runs through the tube
around the axis and comes back through the cap around the pole, and every homomorphism onto the
infinite cyclic group sends it to `n` or `-n`.

## Main results

* `Braid.Straighten.crossing_eq_sum_of_im_pos`: a crossing function of the paths of the page
  counts, on a path above the real axis, the removed points that the path passes.
* `Braid.exists_crossing_natAbs_toAdd_eq`: the crossing number `E` of the paths of the page and
  the values, up to sign, of the homomorphisms onto the integers on the slices of the loops of
  the page, at every base point.
* `Braid.IsClosedBraid.exists_path_axis_monodromy`: the loop around the axis of a closed braid
  knot on `n` strands, through the tube around the axis and the cap around the pole, on which
  every homomorphism of the knot group onto the integers takes the value `n` or `-n`.
-/

open Set MulOpposite
open scoped Manifold

namespace Braid

namespace Straighten

variable {n : ℕ}

/-- A function of the paths of the plane that is invariant under the homotopies inside the page
takes the same value on two paths with the same end points inside a convex subset of the
page. -/
theorem crossing_eq_of_convex {E : ∀ a b : ℂ, Path a b → ℤ}
    (hhom : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → E _ _ p = E _ _ q)
    {S : Set ℂ} (hS : Convex ℝ S) (hSp : S ⊆ page n) {a b : ℂ} (p q : Path a b)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : E _ _ p = E _ _ q := by
  have := hS.contractibleSpace ⟨a, by simpa using hp 0⟩
  refine hhom p q (fun t => hSp (hp t)) (fun t => hSp (hq t)) ?_
  have h := (SimplyConnectedSpace.paths_homotopic (p.subtypeMk hp) (q.subtypeMk hq)).map
    (⟨Set.inclusion hSp, continuous_inclusion hSp⟩ : C(↥S, ↥(page n)))
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) h

/-- **Counting crossings above the removed points.** Let `E` be a function of the paths of the
plane that is additive and invariant under homotopy on the paths of the page, vanishes on the
paths that avoid the rays going up from the removed points, and counts the crossings of the ray
on the paths inside the strip around a ray. Then on a path that stays above the real axis, in
the half-plane of the page, `E` is the number of removed points to the right of the end point
minus the number of removed points to the right of the starting point. -/
theorem crossing_eq_sum_of_im_pos {E : ∀ a b : ℂ, Path a b → ℤ}
    (hadd : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → E _ _ (p.trans q) = E _ _ p + E _ _ q)
    (hhom : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → E _ _ p = E _ _ q)
    (hcut : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → E _ _ p = 0)
    (hsheet : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      E _ _ p = (if b.re < k.val then 1 else 0) - (if a.re < k.val then 1 else 0))
    {a b : ℂ} (p : Path a b) (hp : ∀ t, (p t).re < n ∧ 0 < (p t).im) :
    E _ _ p = (∑ k : Fin n, if b.re < k.val then (1 : ℤ) else 0) -
      ∑ k : Fin n, if a.re < k.val then (1 : ℤ) else 0 := by
  -- the upper part of the half-plane of the page
  set U : Set ℂ := {z | z.re < n} ∩ {z | 0 < z.im} with hU
  have hUc : Convex ℝ U := (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _)
  have hUp : U ⊆ page n := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, fun k hk => ?_⟩
    have h0 : (0 : ℝ) < z.im := hz2
    rw [hk] at h0
    simp at h0
  set N : ℂ → ℤ := fun z => ∑ k : Fin n, if z.re < k.val then (1 : ℤ) else 0 with hN
  -- the statement, for all paths between two points
  let P : ℂ → ℂ → Prop := fun x y => ∀ s : Path x y, (∀ t, s t ∈ U) → E _ _ s = N y - N x
  -- it holds inside a convex set on which `E` is known
  have hloc : ∀ W : Set ℂ, Convex ℝ W → W ⊆ U →
      (∀ x ∈ W, ∀ y ∈ W, ∀ s : Path x y, (∀ t, s t ∈ W) → E _ _ s = N y - N x) →
      ∀ x ∈ W, ∀ y ∈ W, P x y := by
    intro W hWc hWU hW x hx y hy s hs
    have hj : JoinedIn W x y := (hWc.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy
    rw [crossing_eq_of_convex hhom hUc hUp s hj.somePath hs fun t => hWU (hj.somePath_mem t)]
    exact hW x hx y hy _ hj.somePath_mem
  have hU0 : ∀ t, p t ∈ U := fun t => ⟨(hp t).1, (hp t).2⟩
  have ha : a ∈ U := by simpa using hU0 0
  have hb : b ∈ U := by simpa using hU0 1
  refine hUc.isPreconnected.induction₂' P ?_ ?_ ha hb p hU0
  · -- near every point
    intro x hx
    by_cases hk : ∃ k : Fin n, x ∈ sheet n k
    · -- inside the strip around a ray
      obtain ⟨k, hk⟩ := hk
      have hWU : sheet n k ⊆ U := fun z hz =>
        ⟨re_lt_of_mem_sheet hz, hz.2⟩
      have hW : ∀ x ∈ sheet n k, ∀ y ∈ sheet n k, ∀ s : Path x y, (∀ t, s t ∈ sheet n k) →
          E _ _ s = N y - N x := by
        intro x hx y hy s hs
        rw [hsheet k s hs, hN]
        simp only
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · intro j _ hjk
          have h1 := abs_lt.1 hx.1
          have h2 := abs_lt.1 hy.1
          have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hjk' with h | h
          · have h3 : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
            rw [if_neg (by linarith), if_neg (by linarith), sub_zero]
          · have h3 : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
            rw [if_pos (by linarith), if_pos (by linarith), sub_self]
        · exact fun h => absurd (Finset.mem_univ k) h
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_sheet k).mem_nhds hk)] with y hy
      exact ⟨hloc _ (convex_sheet k) hWU hW x hk y hy, hloc _ (convex_sheet k) hWU hW y hy x hk⟩
    · -- away from the rays
      set W : Set ℂ := U ∩ ({z | x.re - 1 / 4 < z.re} ∩ {z | z.re < x.re + 1 / 4}) with hWdef
      have hWc : Convex ℝ W :=
        hUc.inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
      have hWo : IsOpen W :=
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_im)).inter
          ((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const))
      have hxW : x ∈ W := ⟨hx, by
        change x.re - 1 / 4 < x.re
        linarith, by
        change x.re < x.re + 1 / 4
        linarith⟩
      -- no ray meets the strip
      have hfar : ∀ (j : Fin n) (z : ℂ), z ∈ W → z.re ≠ j.val := by
        rintro j z ⟨-, hz1, hz2⟩ hzj
        have hz1' : x.re - 1 / 4 < z.re := hz1
        have hz2' : z.re < x.re + 1 / 4 := hz2
        refine hk ⟨j, ?_, hx.2⟩
        rw [abs_lt]
        constructor <;> linarith
      have hside : ∀ (j : Fin n) (y z : ℂ), y ∈ W → z ∈ W → (y.re < j.val ↔ z.re < j.val) := by
        intro j y z hy hz
        by_contra hcon
        have key : ∀ u v : ℂ, u ∈ W → v ∈ W → u.re < j.val → ¬ v.re < j.val → False := by
          rintro u v ⟨-, hu1, hu2⟩ ⟨-, hv1, hv2⟩ huj hvj
          have hu1' : x.re - 1 / 4 < u.re := hu1
          have hv2' : v.re < x.re + 1 / 4 := hv2
          refine hk ⟨j, ?_, hx.2⟩
          rw [abs_lt]
          constructor <;> linarith
        by_cases hyj : y.re < j.val
        · exact key y z hy hz hyj fun hzj => hcon ⟨fun _ => hzj, fun _ => hyj⟩
        · by_cases hzj : z.re < j.val
          · exact key z y hz hy hzj hyj
          · exact hcon ⟨fun h => absurd h hyj, fun h => absurd h hzj⟩
      have hW : ∀ y ∈ W, ∀ z ∈ W, ∀ s : Path y z, (∀ t, s t ∈ W) → E _ _ s = N z - N y := by
        intro y hy z hz s hs
        have hs' : ∀ t, s t ∈ pageCut n := fun t =>
          ⟨(hs t).1.1, fun j hj => hfar j _ (hs t) hj.1⟩
        rw [hcut s hs', hN]
        simp only
        rw [eq_comm, sub_eq_zero]
        exact Finset.sum_congr rfl fun j _ => if_congr (hside j z y hz hy) rfl rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW)] with y hy
      exact ⟨hloc W hWc inter_subset_left hW x hxW y hy, hloc W hWc inter_subset_left hW y hy x hxW⟩
  · -- transitivity
    intro x y z hx hy hz hxy hyz s hs
    have hj₁ : JoinedIn U x y := (hUc.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy
    have hj₂ : JoinedIn U y z := (hUc.isPathConnected ⟨x, hx⟩).joinedIn y hy z hz
    rw [crossing_eq_of_convex hhom hUc hUp s (hj₁.somePath.trans hj₂.somePath) hs
        (Path.trans_mem hj₁.somePath_mem hj₂.somePath_mem),
      hadd _ _ (fun t => hUp (hj₁.somePath_mem t)) (fun t => hUp (hj₂.somePath_mem t)),
      hxy _ hj₁.somePath_mem, hyz _ hj₂.somePath_mem]
    ring

end Straighten

open Straighten

variable {n : ℕ}

/-- **The homomorphisms of the group of a closed braid knot onto the integers, on the loops of
the page.** There is a crossing number `E` of the paths of the plane with the following
properties. It is additive on the paths of the page and zero on the paths that avoid the rays
going up from the removed points; on a path of the page above the real axis it is the number of
removed points to the right of the end point minus the number of removed points to the right of
the starting point. Let `L` be a knot that is the closed braid of a non-empty word `w`, let `l`
be a loop of the page at any point `q`, and let `γ` be its slice `t ↦ wordChart w (l t, 1 / 4)`
in the complement of `L`. Then every homomorphism from the fundamental group of the complement
of `L` onto the infinite cyclic group takes on the class of `γ` the value `E l` or `-E l`. -/
theorem exists_crossing_natAbs_toAdd_eq (n : ℕ) :
    ∃ E : ∀ a b : ℂ, Path a b → ℤ,
      (∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
        (∀ t, q t ∈ page n) → E _ _ (p.trans q) = E _ _ p + E _ _ q) ∧
      (∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → E _ _ p = 0) ∧
      (∀ {a b : ℂ} (p : Path a b), (∀ t, (p t).re < n ∧ 0 < (p t).im) →
        E _ _ p = (∑ k : Fin n, if b.re < k.val then (1 : ℤ) else 0) -
          ∑ k : Fin n, if a.re < k.val then (1 : ℤ) else 0) ∧
      ∀ (w : List (Fin (n - 1) × Bool)), w ≠ [] →
        ∀ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
          IsClosedBraid w L →
        ∀ (q : ℂ) (hq : q ∈ page n) (l : Path q q) (hl : ∀ t, l t ∈ page n)
          (hy : wordChart w (⟨q, hq⟩, 1 / 4) ∈ L.carrierᶜ)
          (Φ : FundamentalGroup ↥(L.carrierᶜ) ⟨wordChart w (⟨q, hq⟩, 1 / 4), hy⟩ →*
            Multiplicative ℤ),
          Function.Surjective Φ →
          ∀ (γ : Path (wordChart w (⟨q, hq⟩, 1 / 4)) (wordChart w (⟨q, hq⟩, 1 / 4)))
            (hγ : ∀ t, γ t ∈ L.carrierᶜ), (∀ t, γ t = wordChart w (⟨l t, hl t⟩, 1 / 4)) →
            (Multiplicative.toAdd (Φ (VanKampen.loopClass hy γ hγ))).natAbs =
              (E _ _ l).natAbs := by
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hLoop, hArt⟩ := exists_page_cocycle_artin n
  -- the exponent sum
  set eS : FreeGroup (Fin n) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ) with heS
  have hside : ∀ (k : Fin n) (x : ℂ),
      Multiplicative.toAdd (eS (side k x)) = if x.re < k.val then 1 else 0 := by
    intro k x
    unfold side
    split_ifs
    · rw [heS, FreeGroup.lift_apply_of, toAdd_ofAdd]
    · rw [map_one, toAdd_one]
  have hadd : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) →
      Multiplicative.toAdd (eS (Ψ _ _ (p.trans q)).unop) =
        Multiplicative.toAdd (eS (Ψ _ _ p).unop) + Multiplicative.toAdd (eS (Ψ _ _ q).unop) := by
    intro a b c p q hp hq
    rw [hM p q hp hq, unop_mul, map_mul, toAdd_mul, add_comm]
  have hcut : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) →
      Multiplicative.toAdd (eS (Ψ _ _ p).unop) = 0 := by
    intro a b p hp
    rw [hC p hp, unop_one, map_one, toAdd_one]
  refine ⟨fun a b p => Multiplicative.toAdd (eS (Ψ a b p).unop), hadd, hcut, ?_, ?_⟩
  · intro a b p hp
    refine crossing_eq_sum_of_im_pos
      (E := fun a b p => Multiplicative.toAdd (eS (Ψ a b p).unop)) hadd ?_ hcut ?_ p hp
    · intro a b p q hp hq h
      rw [hH p q hp hq h]
    · intro k a b p hp
      rw [hS k p hp, unop_op, map_mul, map_inv, toAdd_mul, toAdd_inv, hside, hside,
        sub_eq_add_neg]
  intro w hw L hL q hq l hl hy Φ hΦ γ hγ hγl
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  obtain ⟨-, hx₀, π, hslice, hπ, hker⟩ := hL.exists_slice_hom_page hw
  -- the slice of the page, and a path of the page from the base point to `q`
  have hfmem : ∀ x : ↥(page n), wordChart w (x, 1 / 4) ∈ L.carrierᶜ := fun x =>
    hL.image_wordChart_subset_compl_carrier hw
      ⟨(x, 1 / 4), ⟨mem_univ _, by norm_num, by linarith⟩, rfl⟩
  let F : C(↥(page n), ↥(L.carrierᶜ)) :=
    ⟨fun x => ⟨wordChart w (x, 1 / 4), hfmem x⟩,
      (continuous_wordChart_left w (1 / 4)).subtype_mk _⟩
  have hj : JoinedIn (page n) (base n) q :=
    (isPathConnected_page n).joinedIn _ (base_mem_page n) _ hq
  let η : Path (base n) q := hj.somePath
  have hη : ∀ t, η t ∈ page n := hj.somePath_mem
  let ηs : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) ⟨q, hq⟩ := η.subtypeMk hη
  let ls : Path (⟨q, hq⟩ : ↥(page n)) ⟨q, hq⟩ := l.subtypeMk hl
  let ηY : Path (⟨wordChart w (⟨base n, base_mem_page n⟩, 1 / 4), hx₀⟩ : ↥(L.carrierᶜ))
      ⟨wordChart w (⟨q, hq⟩, 1 / 4), hy⟩ := ηs.map F.continuous
  let γY : Path (⟨wordChart w (⟨q, hq⟩, 1 / 4), hy⟩ : ↥(L.carrierᶜ))
      ⟨wordChart w (⟨q, hq⟩, 1 / 4), hy⟩ := γ.subtypeMk hγ
  have hγY : γY = ls.map F.continuous := Path.ext (funext fun t => Subtype.ext (hγl t))
  -- the loop at the base point, and the homomorphism at the base point
  have hl' : ∀ t, ((η.trans l).trans η.symm) t ∈ page n :=
    Path.trans_mem (Path.trans_mem hη hl) (Path.symm_mem hη)
  let γ' : Path (wordChart w (⟨base n, base_mem_page n⟩, 1 / 4))
      (wordChart w (⟨base n, base_mem_page n⟩, 1 / 4)) :=
    (((η.trans l).trans η.symm).subtypeMk hl').map (continuous_wordChart_left w (1 / 4))
  have hγ' : ∀ t, γ' t ∈ L.carrierᶜ := fun t => hfmem _
  let Φ' : FundamentalGroup ↥(L.carrierᶜ) ⟨wordChart w (⟨base n, base_mem_page n⟩, 1 / 4), hx₀⟩ →*
      Multiplicative ℤ :=
    Φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath ηY).toMonoidHom
  have hΦ' : Function.Surjective Φ' :=
    hΦ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath ηY).surjective
  have K1 : VanKampen.loopClass hx₀ γ' hγ' =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((ηY.trans γY).trans ηY.symm)) := by
    have e1 : γ'.subtypeMk hγ' = (((η.trans l).trans η.symm).subtypeMk hl').map F.continuous :=
      rfl
    have e2 : ((η.trans l).trans η.symm).subtypeMk hl' = (ηs.trans ls).trans ηs.symm := by
      rw [Path.subtypeMk_trans (η.trans l) η.symm (Path.trans_mem hη hl) (Path.symm_mem hη),
        Path.subtypeMk_trans η l hη hl]
      rfl
    unfold VanKampen.loopClass
    rw [e1, e2, Path.map_trans, Path.map_trans, Path.map_symm, hγY]
  have K2 : Φ' (VanKampen.loopClass hx₀ γ' hγ') = Φ (VanKampen.loopClass hy γ hγ) := by
    rw [K1, FundamentalGroup.mk_trans_trans_symm ηY γY]
    change Φ (FundamentalGroup.fundamentalGroupMulEquivOfPath ηY
      (FundamentalGroup.fundamentalGroupMulEquivOfPath ηY.symm _)) = _
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply ηY.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γY))
    rw [Path.symm_symm] at h
    rw [h]
    rfl
  -- the homomorphism of the free group
  set χ : FreeGroup (Fin n) →* Multiplicative ℤ := Φ'.comp (π.comp ψ.symm.toMonoidHom) with hχ
  have hχs : Function.Surjective χ := hΦ'.comp (hπ.comp ψ.symm.surjective)
  have hχψ : ∀ c, χ (ψ c) = Φ' (π c) := fun c => by
    rw [hχ]
    exact congrArg (fun x => Φ' (π x)) (ψ.symm_apply_apply c)
  have hχrel : ∀ k, χ (artinRelator w k) = 1 := by
    intro k
    obtain ⟨lk, hlk, hc⟩ :=
      VanKampen.exists_loopClass_eq (base_mem_page n) (ψ.symm (FreeGroup.of k))
    have hlk' := pushLoop_wordMap_mem_page w hlk
    have e := mulEquiv_loopClass_pushLoop_wordMap ψ hArt w lk hlk hlk'
    rw [hc, ψ.apply_symm_apply] at e
    have hmem : (VanKampen.loopClass (base_mem_page n) lk hlk)⁻¹ *
        VanKampen.loopClass (base_mem_page n)
          (pushLoop (wordMap w w.length) (continuous_wordMap w _) (wordMap_base w _) lk) hlk' ∈
        π.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨lk, hlk, hlk', rfl⟩
    have e2 : artinRelator w k = ψ ((VanKampen.loopClass (base_mem_page n) lk hlk)⁻¹ *
        VanKampen.loopClass (base_mem_page n)
          (pushLoop (wordMap w w.length) (continuous_wordMap w _) (wordMap_base w _) lk)
          hlk') := by
      rw [map_mul, map_inv, e, hc, ψ.apply_symm_apply]
      rfl
    rw [e2, hχψ, MonoidHom.mem_ker.1 hmem, map_one]
  -- all generators have the same value, a generator of the infinite cyclic group
  obtain ⟨hn, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w L
    ⟨w, L, rfl, hL, Knot.Link.IsotopicB.refl L⟩
  have hall : ∀ k : Fin n, χ (FreeGroup.of k) = χ (FreeGroup.of (⟨0, hn⟩ : Fin n)) := by
    intro k
    obtain ⟨i, hi⟩ := hcyc.2 (mem_univ (⟨0, hn⟩ : Fin n)) (mem_univ k)
    rw [← hi, Burau.apply_of_zpow_strandPerm_of_artinRelator w χ hχrel]
  have hr := Alexander.eq_one_or_neg_one_of_forall_generator χ hχs
    (Multiplicative.toAdd (χ (FreeGroup.of (⟨0, hn⟩ : Fin n)))) (fun a => by rw [hall a])
  have hχe : ∀ g : FreeGroup (Fin n), Multiplicative.toAdd (χ g) =
      Multiplicative.toAdd (eS g) * Multiplicative.toAdd (χ (FreeGroup.of (⟨0, hn⟩ : Fin n))) := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of k => rw [hall k, heS, FreeGroup.lift_apply_of, toAdd_ofAdd, one_mul]
    | inv_of k h => rw [map_inv χ, map_inv eS, toAdd_inv, toAdd_inv, h, neg_mul]
    | mul u v hu hv => rw [map_mul χ, map_mul eS, toAdd_mul, toAdd_mul, hu, hv, add_mul]
  -- the value on the loop at the base point
  have hval : Multiplicative.toAdd (Φ (VanKampen.loopClass hy γ hγ)) =
      Multiplicative.toAdd (eS (Ψ _ _ ((η.trans l).trans η.symm)).unop) *
        Multiplicative.toAdd (χ (FreeGroup.of (⟨0, hn⟩ : Fin n))) := by
    rw [← K2, ← hslice ((η.trans l).trans η.symm) hl' γ' hγ' (fun t => rfl), ← hχψ,
      hLoop _ hl', hχe]
  -- the crossing number of the loop at the base point is that of the loop
  have hsymm : Multiplicative.toAdd (eS (Ψ _ _ η).unop) +
      Multiplicative.toAdd (eS (Ψ _ _ η.symm).unop) = 0 := by
    rw [← hadd η η.symm hη (Path.symm_mem hη)]
    have h1 : ∀ t, (η.trans η.symm) t ∈ page n := Path.trans_mem hη (Path.symm_mem hη)
    have h2 : ∀ t, (Path.refl (base n)) t ∈ page n := fun _ => base_mem_page n
    have h3 : ((η.trans η.symm).subtypeMk h1).Homotopic ((Path.refl (base n)).subtypeMk h2) :=
      Path.Homotopic.of_forall_eq (p' := ηs.trans ηs.symm)
        (q' := Path.refl (⟨base n, base_mem_page n⟩ : ↥(page n)))
        (fun t => by
          rw [Path.subtypeMk_trans η η.symm hη (Path.symm_mem hη)]
          rfl)
        (fun _ => rfl) ⟨(Path.Homotopy.reflTransSymm ηs).symm⟩
    rw [hH _ _ h1 h2 h3]
    exact hcut _ fun _ => base_mem_pageCut n
  have hE : Multiplicative.toAdd (eS (Ψ _ _ ((η.trans l).trans η.symm)).unop) =
      Multiplicative.toAdd (eS (Ψ _ _ l).unop) := by
    rw [hadd (η.trans l) η.symm (Path.trans_mem hη hl) (Path.symm_mem hη), hadd η l hη hl]
    linarith
  change (Multiplicative.toAdd (Φ (VanKampen.loopClass hy γ hγ))).natAbs =
    (Multiplicative.toAdd (eS (Ψ _ _ l).unop)).natAbs
  rw [hval, hE, Int.natAbs_mul]
  rcases hr with h | h
  · rw [h, Int.natAbs_one, mul_one]
  · rw [h, Int.natAbs_neg, Int.natAbs_one, mul_one]

/-! ### The rectangle around the removed points of the page -/

namespace Straighten

/-- The chart away from the seam carries the points of the collar of the page into the tube
around the axis. -/
private theorem wordChart_mem_axisTube (w : List (Fin (n - 1) × Bool)) (q : ↥(page n))
    (hq : (n : ℝ) - 1 / 2 < (q : ℂ).re) (s : ℝ) : wordChart w (q, s) ∈ axisTube := by
  change cylMap n w.length (wordMap w s q, s) 0 ^ 2 + cylMap n w.length (wordMap w s q, s) 1 ^ 2 <
    1 / 4
  rw [cylMap_sq_add_sq, wordMap_of_le_re w s hq.le]
  have := q.2.1
  nlinarith

/-- The chart away from the seam at a far point of the page is the winding map. -/
private theorem wordChart_of_far (w : List (Fin (n - 1) × Bool)) (q : ↥(page n))
    (hq : (n : ℝ) + 2 < ‖(q : ℂ) - n‖) (s : ℝ) :
    wordChart w (q, s) = cylMap n w.length ((q : ℂ), s) := by
  change cylMap n w.length (wordMap w s q, s) = _
  rw [wordMap_of_lt_norm w s hq]

/-- The points of the plane high above or far below the real axis are far from the point
`n`. -/
private theorem far_of_abs_im {z : ℂ} (h : (n : ℝ) + 2 < |z.im|) : (n : ℝ) + 2 < ‖z - n‖ := by
  have h1 : (z - n).im = z.im := by simp
  calc (n : ℝ) + 2 < |z.im| := h
    _ = |(z - n).im| := by rw [h1]
    _ ≤ ‖z - n‖ := Complex.abs_im_le_norm _

/-- The points of the plane of real part less than `-2` are far from the point `n`. -/
private theorem far_of_re_lt {z : ℂ} (h : z.re < -2) : (n : ℝ) + 2 < ‖z - n‖ := by
  have h1 : (z - n).re = z.re - n := by simp
  calc (n : ℝ) + 2 < |z.re - n| := by
        rw [abs_of_neg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)]
        linarith
    _ = |(z - n).re| := by rw [h1]
    _ ≤ ‖z - n‖ := Complex.abs_re_le_norm _

/-- The far points of the half-plane of real part less than `n` belong to the page. -/
private theorem mem_page_of_far {z : ℂ} (h₁ : z.re < n) (h₂ : (n : ℝ) + 2 < ‖z - n‖) :
    z ∈ page n := by
  refine ⟨h₁, fun k hk => ?_⟩
  have h3 : ‖z - n‖ = (n : ℝ) - k.val := by
    have h4 : z - n = ((-((n : ℝ) - k.val) : ℝ) : ℂ) := by
      rw [hk]
      push_cast
      ring
    have h5 : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
    rw [h4, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
  have := (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)
  linarith

/-- A segment between two points of a convex set of the plane stays in the set. -/
private theorem segment_mem_of_convex {S : Set ℂ} (hS : Convex ℝ S) {a b : ℂ} (ha : a ∈ S)
    (hb : b ∈ S) (t : unitInterval) : Path.segment a b t ∈ S :=
  hS.segment_subset ha hb (by rw [← Path.range_segment]; exact mem_range_self t)

/-- The near side of the rectangle around the removed points of the page: the segment of the
collar from the point `n - 1 / 4 - (n + 3) i` to the point `n - 1 / 4 + (n + 3) i`. -/
private noncomputable def nearSide (n : ℕ) :
    Path (⟨n - 1 / 4, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, n + 3⟩ :=
  Path.segment _ _

/-- The three far sides of the rectangle around the removed points of the page: from the point
`n - 1 / 4 + (n + 3) i` to the left, down and back to the point `n - 1 / 4 - (n + 3) i`. -/
private noncomputable def farSides (n : ℕ) :
    Path (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩ :=
  (Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩).trans <|
    (Path.segment (⟨-3, n + 3⟩ : ℂ) ⟨-3, -(n + 3)⟩).trans <|
      Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩

/-- The near side of the rectangle lies in the collar of the half-plane of the page. -/
private theorem nearSide_mem (n : ℕ) (t : unitInterval) :
    (n : ℝ) - 1 / 2 < (nearSide n t).re ∧ (nearSide n t).re < n :=
  segment_mem_of_convex ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
    (S := {z : ℂ | (n : ℝ) - 1 / 2 < z.re} ∩ {z : ℂ | z.re < n})
    ⟨by change (n : ℝ) - 1 / 2 < n - 1 / 4; linarith, by change (n : ℝ) - 1 / 4 < n; linarith⟩
    ⟨by change (n : ℝ) - 1 / 2 < n - 1 / 4; linarith, by change (n : ℝ) - 1 / 4 < n; linarith⟩ t

/-- The upper side of the rectangle lies high above the real axis. -/
private theorem upperSide_mem (n : ℕ) (t : unitInterval) :
    (Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩ t).re < n ∧
      (n : ℝ) + 2 < (Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩ t).im := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  exact segment_mem_of_convex ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _))
    (S := {z : ℂ | z.re < n} ∩ {z : ℂ | (n : ℝ) + 2 < z.im})
    ⟨by change (n : ℝ) - 1 / 4 < n; linarith, by change (n : ℝ) + 2 < n + 3; linarith⟩
    ⟨by change (-3 : ℝ) < n; linarith, by change (n : ℝ) + 2 < n + 3; linarith⟩ t

/-- The left side of the rectangle lies to the left of the removed points. -/
private theorem leftSide_mem (n : ℕ) (t : unitInterval) :
    (Path.segment (⟨-3, n + 3⟩ : ℂ) ⟨-3, -(n + 3)⟩ t).re < -2 :=
  segment_mem_of_convex (convex_halfSpace_re_lt _) (S := {z : ℂ | z.re < -2})
    (by change (-3 : ℝ) < -2; norm_num) (by change (-3 : ℝ) < -2; norm_num) t

/-- The lower side of the rectangle lies far below the real axis. -/
private theorem lowerSide_mem (n : ℕ) (t : unitInterval) :
    (Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩ t).re < n ∧
      (Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩ t).im < -((n : ℝ) + 2) := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  exact segment_mem_of_convex ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_lt _))
    (S := {z : ℂ | z.re < n} ∩ {z : ℂ | z.im < -((n : ℝ) + 2)})
    ⟨by change (-3 : ℝ) < n; linarith, by change -((n : ℝ) + 3) < -(n + 2); linarith⟩
    ⟨by change (n : ℝ) - 1 / 4 < n; linarith, by change -((n : ℝ) + 3) < -(n + 2); linarith⟩ t

/-- The far sides of the rectangle lie in the half-plane of the page, far from the point
`n`. -/
private theorem farSides_mem (n : ℕ) (t : unitInterval) :
    (farSides n t).re < n ∧ (n : ℝ) + 2 < ‖farSides n t - n‖ := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine Path.trans_mem (s := {z : ℂ | z.re < n ∧ (n : ℝ) + 2 < ‖z - n‖}) (fun t => ?_)
    (Path.trans_mem (fun t => ?_) fun t => ?_) t
  · obtain ⟨h1, h2⟩ := upperSide_mem n t
    exact ⟨h1, far_of_abs_im (h2.trans_le (le_abs_self _))⟩
  · have h1 := leftSide_mem n t
    exact ⟨by linarith, far_of_re_lt h1⟩
  · obtain ⟨h1, h2⟩ := lowerSide_mem n t
    exact ⟨h1, far_of_abs_im (by rw [abs_of_neg (by linarith)]; linarith)⟩

/-- The near side of the rectangle lies in the page. -/
private theorem nearSide_mem_page (n : ℕ) (t : unitInterval) : nearSide n t ∈ page n := by
  obtain ⟨h1, h2⟩ := nearSide_mem n t
  refine ⟨h2, fun k hk => ?_⟩
  rw [hk, Complex.natCast_re] at h1
  have h3 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  linarith

/-- The far sides of the rectangle lie in the page. -/
private theorem farSides_mem_page (n : ℕ) (t : unitInterval) : farSides n t ∈ page n :=
  mem_page_of_far (farSides_mem n t).1 (farSides_mem n t).2

/-- The boundary of the rectangle crosses the rays going up from the removed points `n` times:
a crossing function that is additive on the paths of the page, vanishes on the paths that avoid
the rays, and counts the removed points passed by a path above the real axis, takes the value
`n` on it. -/
private theorem crossing_rectangle {E : ∀ a b : ℂ, Path a b → ℤ}
    (hadd : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → E _ _ (p.trans q) = E _ _ p + E _ _ q)
    (hcut : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → E _ _ p = 0)
    (hup : ∀ {a b : ℂ} (p : Path a b), (∀ t, (p t).re < n ∧ 0 < (p t).im) →
      E _ _ p = (∑ k : Fin n, if b.re < k.val then (1 : ℤ) else 0) -
        ∑ k : Fin n, if a.re < k.val then (1 : ℤ) else 0) :
    E _ _ ((nearSide n).trans (farSides n)) = n := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  -- the sides of the rectangle lie in the page
  have h₁ : ∀ t, Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩ t ∈ page n := fun t =>
    mem_page_of_far (upperSide_mem n t).1
      (far_of_abs_im ((upperSide_mem n t).2.trans_le (le_abs_self _)))
  have h₂ : ∀ t, Path.segment (⟨-3, n + 3⟩ : ℂ) ⟨-3, -(n + 3)⟩ t ∈ page n := fun t =>
    mem_page_of_far (by have := leftSide_mem n t; linarith) (far_of_re_lt (leftSide_mem n t))
  have h₃ : ∀ t, Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩ t ∈ page n := fun t =>
    mem_page_of_far (lowerSide_mem n t).1
      (far_of_abs_im (by
        have := (lowerSide_mem n t).2
        rw [abs_of_neg (by linarith)]
        linarith))
  -- the near side, the left side and the lower side avoid the rays
  have e₀ : E _ _ (nearSide n) = 0 := by
    refine hcut _ fun t => ⟨(nearSide_mem n t).2, fun k hk => ?_⟩
    have h1 := (nearSide_mem n t).1
    rw [hk.1] at h1
    have h3 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith
  have e₂ : E _ _ (Path.segment (⟨-3, n + 3⟩ : ℂ) ⟨-3, -(n + 3)⟩) = 0 := by
    refine hcut _ fun t => ⟨by have := leftSide_mem n t; linarith, fun k hk => ?_⟩
    have h1 := leftSide_mem n t
    rw [hk.1] at h1
    have := (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)
    linarith
  have e₃ : E _ _ (Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩) = 0 := by
    refine hcut _ fun t => ⟨(lowerSide_mem n t).1, fun k hk => ?_⟩
    have h1 := (lowerSide_mem n t).2
    linarith [hk.2]
  -- the upper side passes all the removed points
  have e₁ : E _ _ (Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩) = n := by
    rw [hup _ fun t => ⟨(upperSide_mem n t).1, by have := (upperSide_mem n t).2; linarith⟩]
    have h1 : ∀ k : Fin n, (if (⟨-3, n + 3⟩ : ℂ).re < (k.val : ℝ) then (1 : ℤ) else 0) = 1 :=
      fun k => if_pos (by
        change (-3 : ℝ) < k.val
        have := (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)
        linarith)
    have h2 : ∀ k : Fin n,
        (if (⟨n - 1 / 4, n + 3⟩ : ℂ).re < (k.val : ℝ) then (1 : ℤ) else 0) = 0 :=
      fun k => if_neg (by
        change ¬ ((n : ℝ) - 1 / 4 < k.val)
        have h3 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
        linarith)
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_zero, sub_zero]
  change E _ _ ((nearSide n).trans ((Path.segment (⟨n - 1 / 4, n + 3⟩ : ℂ) ⟨-3, n + 3⟩).trans
    ((Path.segment (⟨-3, n + 3⟩ : ℂ) ⟨-3, -(n + 3)⟩).trans
      (Path.segment (⟨-3, -(n + 3)⟩ : ℂ) ⟨n - 1 / 4, -(n + 3)⟩)))) = n
  rw [hadd _ _ (nearSide_mem_page n) (Path.trans_mem h₁ (Path.trans_mem h₂ h₃)),
    hadd _ _ h₁ (Path.trans_mem h₂ h₃), hadd _ _ h₂ h₃, e₀, e₁, e₂, e₃]
  ring

/-! ### The loop around the axis -/

open Metric Knot

/-- **The loop around the axis of a closed braid knot on `n` strands is sent to `± n` by every
homomorphism of the knot group onto the infinite cyclic group.** The loop runs from the upper
end of the tube around the axis to its lower end through the tube, and back through the cap
around the pole of the 3-sphere. It is the slice at the depth `1 / 4` of the boundary of a
rectangle of the page that contains the `n` removed points. -/
theorem _root_.Braid.IsClosedBraid.exists_path_axis_monodromy
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsClosedBraid w L) :
    ∃ (a b : ↥((stereoInv '' L.carrier)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (γN : Path a b) (γB : Path b a),
      a ∈ sphereLift L.carrier (upperEnd n) ∧ b ∈ sphereLift L.carrier (lowerEnd n) ∧
      (∀ t, γN t ∈ sphereLift L.carrier axisTube) ∧
      (∀ t, γB t ∈ sphereCap L.carrier ((n : ℝ) + 2)) ∧
      ∀ ψ : FundamentalGroup
          ↥((stereoInv '' L.carrier)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) a →*
            Multiplicative ℤ,
        Function.Surjective ψ →
          (Multiplicative.toAdd (ψ (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (γN.trans γB))))).natAbs = n := by
  obtain ⟨E, hadd, hcut, hup, hE⟩ := exists_crossing_natAbs_toAdd_eq n
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  obtain ⟨hpc, -⟩ := hL.exists_slice_hom_page hw
  -- the complement in the 3-sphere
  have hC : IsCompact L.carrier := L.isCompact_carrier
  have hconn := isPathConnected_compl_image_stereoInv hC hpc
  have hA : IsClosed (stereoInv '' L.carrier) := (hC.image continuous_stereoInv).isClosed
  have hpole : spherePole ∉ stereoInv '' L.carrier := by
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  have hAC : ∀ z, stereoInv z ∈ stereoInv '' L.carrier ↔ z ∈ L.carrier := fun z =>
    ⟨fun ⟨z', hz', h⟩ => stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have : PathConnectedSpace ↥(stereoInv '' L.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hconn
  let ι : C(↥(L.carrierᶜ), ↥(stereoInv '' L.carrier)ᶜ) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  -- the slice of the page at the depth `1 / 4`
  have hfmem : ∀ x : ↥(page n), wordChart w (x, 1 / 4) ∈ L.carrierᶜ := fun x =>
    hL.image_wordChart_subset_compl_carrier hw
      ⟨(x, 1 / 4), ⟨mem_univ _, by norm_num, by linarith⟩, rfl⟩
  let F : C(↥(page n), ↥(L.carrierᶜ)) :=
    ⟨fun x => ⟨wordChart w (x, 1 / 4), hfmem x⟩,
      (continuous_wordChart_left w (1 / 4)).subtype_mk _⟩
  -- the sides of the rectangle, in the page and in the complement
  let pN := (nearSide n).subtypeMk (nearSide_mem_page n)
  let pB := (farSides n).subtypeMk (farSides_mem_page n)
  have hl : ∀ t, ((nearSide n).trans (farSides n)) t ∈ page n :=
    Path.trans_mem (nearSide_mem_page n) (farSides_mem_page n)
  have hfar : ∀ q : ↥(page n), (n : ℝ) + 2 < ‖(q : ℂ) - n‖ →
      (n : ℝ) + 2 < ‖wordChart w (q, 1 / 4)‖ := fun q hq => by
    rw [wordChart_of_far w q hq, norm_cylMap]
    exact hq
  have hheight : ∀ q : ↥(page n), (n : ℝ) + 2 < ‖(q : ℂ) - n‖ →
      wordChart w (q, 1 / 4) 2 = -(q : ℂ).im := fun q hq => by
    rw [wordChart_of_far w q hq, cylMap_apply_two]
  -- the end points
  have ha₁ : (n : ℝ) - 1 / 2 < (⟨n - 1 / 4, -(n + 3)⟩ : ℂ).re := by
    change (n : ℝ) - 1 / 2 < n - 1 / 4
    linarith
  have ha₂ : (n : ℝ) + 2 < ‖(⟨n - 1 / 4, -(n + 3)⟩ : ℂ) - n‖ := far_of_abs_im (by
    change (n : ℝ) + 2 < |-((n : ℝ) + 3)|
    rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith)
  have hb₁ : (n : ℝ) - 1 / 2 < (⟨n - 1 / 4, n + 3⟩ : ℂ).re := by
    change (n : ℝ) - 1 / 2 < n - 1 / 4
    linarith
  have hb₂ : (n : ℝ) + 2 < ‖(⟨n - 1 / 4, n + 3⟩ : ℂ) - n‖ := far_of_abs_im (by
    change (n : ℝ) + 2 < |(n : ℝ) + 3|
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hqa : (⟨n - 1 / 4, -(n + 3)⟩ : ℂ) ∈ page n := by simpa using nearSide_mem_page n 0
  have hqb : (⟨n - 1 / 4, n + 3⟩ : ℂ) ∈ page n := by simpa using nearSide_mem_page n 1
  refine ⟨ι (F ⟨_, hqa⟩), ι (F ⟨_, hqb⟩), pN.map (ι.comp F).continuous,
    pB.map (ι.comp F).continuous, ?_, ?_, ?_, ?_, ?_⟩
  · -- the starting point lies in the upper end of the tube
    refine ⟨wordChart w (⟨_, hqa⟩, 1 / 4), ⟨⟨wordChart_mem_axisTube w _ ha₁ _, hfar _ ha₂⟩, ?_⟩,
      rfl⟩
    change 0 < wordChart w (⟨_, hqa⟩, 1 / 4) 2
    rw [hheight _ ha₂]
    change 0 < -(-((n : ℝ) + 3))
    linarith
  · -- the end point lies in the lower end of the tube
    refine ⟨wordChart w (⟨_, hqb⟩, 1 / 4), ⟨⟨wordChart_mem_axisTube w _ hb₁ _, hfar _ hb₂⟩, ?_⟩,
      rfl⟩
    change wordChart w (⟨_, hqb⟩, 1 / 4) 2 < 0
    rw [hheight _ hb₂]
    change -((n : ℝ) + 3) < 0
    linarith
  · -- the near side runs through the tube
    intro t
    exact ⟨wordChart w (pN t, 1 / 4), wordChart_mem_axisTube w _ (nearSide_mem n t).1 _, rfl⟩
  · -- the far sides run through the cap
    rintro t ⟨z, hz, hzt⟩
    have h1 : z = wordChart w (pB t, 1 / 4) := stereoInv_injective hzt
    have h2 := hfar (pB t) (farSides_mem n t).2
    rw [← h1] at h2
    rw [mem_closedBall_zero_iff] at hz
    linarith
  · -- the value of a homomorphism onto the integers
    intro ψ hψ
    have hbij := map_bijective_of_coe_eq_stereoInv hA hpole hAC ι (fun _ => rfl) (F ⟨_, hqa⟩)
    let Φ : FundamentalGroup ↥(L.carrierᶜ) (F ⟨_, hqa⟩) →* Multiplicative ℤ :=
      ψ.comp (FundamentalGroup.map ι (F ⟨_, hqa⟩))
    have hΦ : Function.Surjective Φ := hψ.comp hbij.2
    have hγ : ∀ t, (((nearSide n).trans (farSides n)).subtypeMk hl).map
        (continuous_wordChart_left w (1 / 4)) t ∈ L.carrierᶜ := fun t => hfmem _
    have key := hE w hw L hL _ hqa ((nearSide n).trans (farSides n)) hl (hfmem ⟨_, hqa⟩) Φ hΦ
      ((((nearSide n).trans (farSides n)).subtypeMk hl).map
        (continuous_wordChart_left w (1 / 4))) hγ fun _ => rfl
    rw [crossing_rectangle hadd hcut hup, Int.natAbs_natCast] at key
    have e : (pN.map (ι.comp F).continuous).trans (pB.map (ι.comp F).continuous) =
        (((((nearSide n).trans (farSides n)).subtypeMk hl).map
          (continuous_wordChart_left w (1 / 4))).subtypeMk hγ).map ι.continuous := by
      rw [← Path.map_trans, ← Path.subtypeMk_trans (nearSide n) (farSides n)
        (nearSide_mem_page n) (farSides_mem_page n) hl]
      rfl
    rw [e]
    exact key

end Straighten

end Braid
