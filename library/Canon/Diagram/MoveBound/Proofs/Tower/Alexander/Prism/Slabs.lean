/-
Straightening a moving polygon between two heights, slab after slab.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.SlabMap

/-!
# Slabs of a moving polygon

Of `m ^ 2 + 1` shears one keeps all vertices of a simple polygon apart.  When the polygon moves
linearly, two vertices of one shear meet at one height at most or always, so there are at most
`(m + 2) ^ 4` heights at which some shear fails.  Between midpoints of successive such heights one
shear does for the whole slab, and the maps of the slabs are composed from the top downwards.

## Main results

* `LowDimensionalTopology.Tower.exists_levelHomeomorph`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The pieces that suffice for one slab. -/
def slabPieces (m : ℕ) : ℕ :=
  10 ^ 15 * (m + 2) ^ 4 * (10 ^ 15 * (m + 2) ^ 4)

/-- The shear of the plane along the real axis by `n`. -/
def shear (n : ℝ) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨z.re + n * z.im, z.im⟩
      invFun := fun z => ⟨z.re - n * z.im, z.im⟩
      map_add' := fun z w => Complex.ext (by simp; ring) (by simp)
      map_smul' := fun r z => Complex.ext (by simp; ring) (by simp)
      left_inv := fun z => Complex.ext (by simp) rfl
      right_inv := fun z => Complex.ext (by simp) rfl }

/-- A linear map without kernel keeps a polygon simple. -/
theorem Plane.IsSimple.image {m : ℕ} {v : ℕ → ℂ} (hv : Plane.IsSimple m v) (L : ℂ ≃L[ℝ] ℂ) :
    Plane.IsSimple m fun j => L (v j) where
  three_le := hv.three_le
  periodic j := by rw [hv.periodic]
  eq_of_edgeAt a ha b hb s hs t ht e := hv.eq_of_edgeAt a ha b hb s hs t ht (L.injective (by
    simpa [Plane.edgeAt, map_add, map_smul, -Complex.real_smul] using e))

/-- A linear map carries the chain of a polygon to that of the images of the vertices. -/
theorem Plane.image_chain (L : ℂ ≃L[ℝ] ℂ) (v : ℕ → ℂ) (i j : ℕ) :
    L '' Plane.chain v i j = Plane.chain (fun l => L (v l)) i j := by
  simp only [Plane.chain, image_iUnion]
  exact iUnion₂_congr fun l _ => image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap _ _

/-- The slab map for a slab good for a shear. -/
theorem exists_shearedSlab {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {s s' top : ℝ} (n : ℝ) (hs : s ≤ s')
    (hp : ∀ t ∈ Icc s s', Plane.IsSimple m fun j => p j t)
    (hpar : ∀ j, ∃ d : ℂ, ∀ t, ∃ k : ℝ, p (j + 1) t - p j t = k • d)
    (hre : ∀ t ∈ Icc s s', ∀ i < m, ∀ j < m,
      (p i t).re + n * (p i t).im = (p j t).re + n * (p j t).im → i = j) :
    ∃ h : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces (slabPieces m) h ∧
      Bornology.IsBounded {q | h q ≠ q} ∧ (∀ q, (h q).1 = q.1) ∧ (∀ q, q.1 ≤ s → h q = q) ∧
      ∀ t ∈ Icc s top, (fun z => (h (t, z)).2) '' Plane.chain (fun j => p j (min t s')) 0 m =
        Plane.chain (fun j => p j s) 0 m := by
  set L := shear n with hL
  let A : ℂ →ᵃ[ℝ] ℂ := L.toLinearEquiv.toLinearMap.toAffineMap
  obtain ⟨g, hg, hgb, hgk, hgid, hgimg⟩ := exists_slabHomeomorph (p := fun j => A.comp (p j))
    (top := top) hs (fun t ht => (hp t ht).image L)
    (fun j => (hpar j).elim fun d hd => ⟨L d, fun t => (hd t).imp fun k hk => by
      show L (p (j + 1) t) - L (p j t) = k • L d
      rw [← map_sub, hk, map_smul]⟩)
    (fun t ht i hi j hj h => hre t ht i hi j hj h)
  let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  refine ⟨(e.toHomeomorph.trans g).trans e.symm.toHomeomorph, ?_, ?_, fun q => hgk (e q),
    fun q hq => ?_, fun t ht => ?_⟩
  · have : HasPieces (1 * (slabPieces m * 1)) (e.symm ∘ g ∘ e) :=
      HasPieces.comp (hasPieces_one e.symm.toLinearEquiv.toLinearMap.toAffineMap)
        (HasPieces.comp hg (hasPieces_one e.toLinearEquiv.toLinearMap.toAffineMap))
    rwa [one_mul, mul_one] at this
  · refine ((e.symm : (ℝ × ℂ) →L[ℝ] ℝ × ℂ).lipschitz.isBounded_image hgb).subset fun q hq => ?_
    refine ⟨e q, fun h => hq ?_, e.symm_apply_apply q⟩
    show e.symm (g (e q)) = q
    rw [h, e.symm_apply_apply]
  · show e.symm (g (e q)) = q
    rw [hgid (e q) hq, e.symm_apply_apply]
  · have h := congrArg (L.symm '' ·) (hgimg t ht)
    simp only [A, AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, ← Plane.image_chain L,
      image_image, L.symm_apply_apply, image_id'] at h
    exact h

/-- The only height at which an affine function not vanishing everywhere can vanish. -/
theorem eq_root_of_eq_zero (f : ℝ →ᵃ[ℝ] ℝ) {r t : ℝ} (hr : f r ≠ 0) (ht : f t = 0) :
    t = -f 0 / (f 1 - f 0) := by
  have e : ∀ x, f x = f 0 + x * (f 1 - f 0) := fun x => by
    have h := f.map_vadd (0 : ℝ) x
    have h1 := f.map_vadd (0 : ℝ) (1 : ℝ)
    have hl := f.linear.map_smul x (1 : ℝ)
    simp only [vadd_eq_add, add_zero, smul_eq_mul, mul_one] at h h1 hl
    rw [h, h1, hl]
    ring
  have hne : f 1 - f 0 ≠ 0 := fun h0 => hr (by rw [e t, h0] at ht; rw [e r, h0]; simpa using ht)
  rw [eq_div_iff hne]
  linarith [e t]

/-- **A moving polygon is straightened between two heights** by a homeomorphism of space that keeps
the heights and moves only a bounded set above the lower one. -/
theorem exists_levelHomeomorph {m : ℕ} {p : ℕ → ℝ →ᵃ[ℝ] ℂ} {a c : ℝ} (hac : a ≤ c)
    (hp : ∀ t ∈ Icc a c, Plane.IsSimple m fun j => p j t)
    (hpar : ∀ j, ∃ d : ℂ, ∀ t, ∃ k : ℝ, p (j + 1) t - p j t = k • d) :
    ∃ h : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces (slabPieces m ^ ((m + 2) ^ 4 + 1)) h ∧
      Bornology.IsBounded {q | h q ≠ q} ∧ (∀ q, (h q).1 = q.1) ∧
      ∀ t ∈ Icc a c, (fun z => (h (t, z)).2) '' Plane.chain (fun j => p j t) 0 m =
        Plane.chain (fun j => p j a) 0 m := by
  classical
  -- the bad heights
  let f : (Fin m × Fin m) × Fin (m ^ 2 + 1) → ℝ →ᵃ[ℝ] ℝ := fun o =>
    ((Complex.reCLM + ((o.2 : ℕ) : ℝ) • Complex.imCLM).toLinearMap.toAffineMap).comp
      (p o.1.1 - p o.1.2)
  have hf : ∀ i j n t, f ((i, j), n) t =
      (p i t).re + (n : ℕ) * (p i t).im - ((p j t).re + (n : ℕ) * (p j t).im) := fun i j n t => by
    simp [f]
    ring
  set B : Finset ℝ := Finset.univ.image fun o => -f o 0 / (f o 1 - f o 0) with hB
  have hBcard : B.card ≤ (m + 2) ^ 4 := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc m * m * (m ^ 2 + 1) ≤ (m + 2) * (m + 2) * (m + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by
            rw [sq, sq]
            nlinarith)
      _ = (m + 2) ^ 4 := by ring
  -- at each height a shear that keeps the vertices apart
  have hgood : ∀ t ∈ Icc a c, ∃ n : Fin (m ^ 2 + 1),
      ∀ i j : Fin m, i ≠ j → f ((i, j), n) t ≠ 0 := by
    intro t ht
    by_contra hall
    push Not at hall
    choose i j hij h0 using hall
    have : Injective fun n => (i n, j n) := fun n n' e => by
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      have h₁ := h0 n
      have h₂ := h0 n'
      rw [← e₁, ← e₂, hf] at h₂
      rw [hf] at h₁
      by_contra hnn
      have hnat : ((n : ℕ) : ℝ) - (n' : ℕ) ≠ 0 :=
        sub_ne_zero.2 fun h => hnn (Fin.ext (by exact_mod_cast h))
      have him : (p (i n) t).im = (p (j n) t).im := by
        refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : ((n : ℕ) - (n' : ℕ) : ℝ) *
          ((p (i n) t).im - (p (j n) t).im) = 0)).resolve_left hnat)
        linear_combination h₁ - h₂
      rw [him] at h₁
      have he : p (i n) t = p (j n) t := Complex.ext (by linarith) him
      have := (hp t ht).mod_eq_of_apply_eq (a := (i n : ℕ)) (b := (j n : ℕ)) he
      rw [Nat.mod_eq_of_lt (i n).2, Nat.mod_eq_of_lt (j n).2] at this
      exact hij n (Fin.ext this)
    have := Fintype.card_le_of_injective _ this
    simp [sq] at this
  -- the slabs, from the top downwards
  suffices key : ∀ (k : ℕ) (u : ℝ), u ∈ Icc a c → (B.filter fun x => x ∈ Icc u c).card ≤ k →
      ∃ h : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces (slabPieces m ^ (k + 1)) h ∧
        Bornology.IsBounded {q | h q ≠ q} ∧ (∀ q, (h q).1 = q.1) ∧ (∀ q, q.1 ≤ u → h q = q) ∧
        ∀ t ∈ Icc u c, (fun z => (h (t, z)).2) '' Plane.chain (fun j => p j t) 0 m =
          Plane.chain (fun j => p j u) 0 m by
    obtain ⟨h, h₁, h₂, h₃, -, h₄⟩ :=
      key _ a (left_mem_Icc.2 hac) ((Finset.card_filter_le _ _).trans hBcard)
    exact ⟨h, h₁, h₂, h₃, h₄⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hu hk
  set S := B.filter fun x => x ∈ Icc u c
  have hsub : Icc u c ⊆ Icc a c := Icc_subset_Icc_left hu.1
  -- a slab good for one shear
  have hslab : ∀ r ∈ Icc u c, ∀ σ ∈ Icc u c, (∀ t ∈ Icc u σ, t ∈ S → t = r) →
      ∃ g : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces (slabPieces m) g ∧
        Bornology.IsBounded {q | g q ≠ q} ∧ (∀ q, (g q).1 = q.1) ∧ (∀ q, q.1 ≤ u → g q = q) ∧
        ∀ t ∈ Icc u c, (fun z => (g (t, z)).2) '' Plane.chain (fun j => p j (min t σ)) 0 m =
          Plane.chain (fun j => p j u) 0 m := by
    intro r hr σ hσ honly
    obtain ⟨n, hn⟩ := hgood r (hsub hr)
    refine exists_shearedSlab (n : ℕ) hσ.1 (fun t ht => hp t (hsub ⟨ht.1, ht.2.trans hσ.2⟩)) hpar
      fun t ht i hi j hj e => ?_
    by_contra hij
    have hne : f ((⟨i, hi⟩, ⟨j, hj⟩), n) r ≠ 0 := hn _ _ (by simpa using hij)
    have h0 : f ((⟨i, hi⟩, ⟨j, hj⟩), n) t = 0 := by rw [hf]; exact sub_eq_zero.2 e
    have hroot := eq_root_of_eq_zero _ hne h0
    have htr : t = r := honly t ht (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, hroot.symm⟩, ht.1, ht.2.trans hσ.2⟩)
    exact hne (htr ▸ h0)
  have h1 : 1 ≤ slabPieces m := Nat.one_le_iff_ne_zero.2 (by simp [slabPieces])
  by_cases hlast : ∃ r ∈ S, ∃ r' ∈ S, r < r'
  · obtain ⟨r₀, hr₀, r₁, hr₁, hlt⟩ := hlast
    have hS : S.Nonempty := ⟨r₀, hr₀⟩
    set r := S.min' hS
    have hrS : r ∈ S := S.min'_mem hS
    set S' := S.filter (r < ·)
    have hS' : S'.Nonempty :=
      ⟨r₁, Finset.mem_filter.2 ⟨hr₁, (S.min'_le r₀ hr₀).trans_lt hlt⟩⟩
    set r' := S'.min' hS'
    obtain ⟨hr'S, hrr'⟩ := Finset.mem_filter.1 (S'.min'_mem hS')
    have hru : r ∈ Icc u c := (Finset.mem_filter.1 hrS).2
    have hr'u : r' ∈ Icc u c := (Finset.mem_filter.1 hr'S).2
    set σ := (r + r') / 2 with hσ
    have hrσ : r < σ := by rw [hσ]; linarith
    have hσr' : σ < r' := by rw [hσ]; linarith
    have hσu : σ ∈ Icc u c := ⟨hru.1.trans hrσ.le, hσr'.le.trans hr'u.2⟩
    obtain ⟨g, hg, hgb, hgk, hgid, hgimg⟩ := hslab r hru σ hσu fun t ht htS =>
      ((S.min'_le t htS).lt_or_eq).elim (fun h => absurd (S'.min'_le t
        (Finset.mem_filter.2 ⟨htS, h⟩)) (not_le.2 (ht.2.trans_lt hσr'))) Eq.symm
    have hlt' : (B.filter fun x => x ∈ Icc σ c).card < S.card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨r, hrS, ?_⟩)
      · obtain ⟨hxB, hx₁, hx₂⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hxB, hσu.1.trans hx₁, hx₂⟩
      · exact fun h => absurd (Finset.mem_filter.1 h).2.1 (not_le.2 hrσ)
    obtain ⟨h', hh, hhb, hhk, hhid, hhimg⟩ :=
      ih (k - 1) (by omega) σ (hsub hσu) (by omega)
    refine ⟨h'.trans g, ?_, ?_, fun q => by rw [Homeomorph.trans_apply, hgk, hhk],
      fun q hq => ?_, fun t ht => ?_⟩
    · refine (hg.comp hh).mono ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right h1 (by omega)
    · refine (hhb.union hgb).subset fun q hq => ?_
      by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
      exact hq (by rw [Homeomorph.trans_apply, hno.1, hno.2])
    · rw [Homeomorph.trans_apply, hhid q (hq.trans hσu.1), hgid q hq]
    · have hcomp : (fun z => (h'.trans g (t, z)).2) =
          (fun z => (g (t, z)).2) ∘ fun z => (h' (t, z)).2 := funext fun z => by
        have : h' (t, z) = (t, (h' (t, z)).2) := Prod.ext (hhk _) rfl
        conv_lhs => rw [Homeomorph.trans_apply, this]
        rfl
      rw [hcomp, image_comp, ← hgimg t ht]
      congr 1
      rcases le_total t σ with hts | hts
      · rw [min_eq_left hts]
        exact (image_congr fun z _ => by rw [hhid (t, z) hts]).trans (image_id' _)
      · rw [min_eq_right hts]
        exact hhimg t ⟨hts, ht.2⟩
  · push Not at hlast
    obtain ⟨r, hr, honly⟩ : ∃ r ∈ Icc u c, ∀ t ∈ S, t = r := by
      rcases S.eq_empty_or_nonempty with h | ⟨r, hr⟩
      · exact ⟨u, left_mem_Icc.2 hu.2, by simp [h]⟩
      · exact ⟨r, (Finset.mem_filter.1 hr).2,
          fun t ht => le_antisymm (hlast r hr t ht) (hlast t ht r hr)⟩
    obtain ⟨g, hg, hgb, hgk, hgid, hgimg⟩ :=
      hslab r hr c (right_mem_Icc.2 hu.2) fun t _ htS => honly t htS
    refine ⟨g, hg.mono (Nat.le_self_pow (by omega) _), hgb, hgk, hgid, fun t ht => ?_⟩
    simpa [min_eq_left ht.2] using hgimg t ht

end LowDimensionalTopology.Tower
