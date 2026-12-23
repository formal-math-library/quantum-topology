/-
For every braid a map of the sphere that moves the marked points like it.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ExchangeWords
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Paths
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetryMul

/-!
# Maps of braids

For every braid there is a map of the sphere that moves the marked points like the braid and
translates small discs around them.  On paths from a point above the real line it acts by Artin's
automorphism and by the longitudes of the strands.

## Main definitions

* `DefectTQFT.RTDefect.IsBraidMap V β B`: the map `B` moves the marked points like the braid `β`.
* `DefectTQFT.RTDefect.exchangeWord N`: products of exchanges.

## Main results

* `DefectTQFT.RTDefect.isBraidMap_exchangeWord`: products of exchanges are maps of braids.
* `DefectTQFT.RTDefect.exists_isBraidMap`: every braid has a map.
* `DefectTQFT.RTDefect.exists_braidMap`: what this map does to paths.
-/

open OnePoint Set
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- The point straight above the marked point `j`. -/
def tip (N j : ℕ) : Unmarked N := drop N j (1 / 4)

/-- The map `B` of the sphere moves the marked points like the braid `β` and translates small discs
around them.  On the words `V` of paths from the point `i` to itself and to the marked points it
acts by Artin's automorphism and by the longitudes of the strands. -/
structure IsBraidMap
    (V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1)))
    (β : BraidGroup N) (B : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop where
  translate (j : Fin N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    B ((j + z : ℂ) : OnePoint ℂ) = ((BraidGroup.toPerm N β j + z : ℂ) : OnePoint ℂ)
  fixed : B (Complex.I : ℂ) = (Complex.I : ℂ)
  loop {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B a) {a b : Unmarked N}
    (ha : a = above N) (hb : b = above N) {γ : Path.Homotopic.Quotient a b} {w : FreeGroup (Fin N)}
    (hγ : V _ _ γ = crossWord N w) : V _ _ (γ.map g) = crossWord N (artinRepresentation N β w)
  tip {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B a) (j : Fin N)
    {a b : Unmarked N} (ha : a = above N) (hb : b = tip N j) {γ : Path.Homotopic.Quotient a b}
    {w : FreeGroup (Fin N)} (hγ : V _ _ γ = crossWord N w) :
    V _ _ (γ.map g) =
      crossWord N (artinRepresentation N β w * closedBraidLongitude.strand β j)

variable {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}

/-- Maps of the sphere that permute the marked points are maps of the unmarked points. -/
theorem exists_unmarkedMap {F : OnePoint ℂ ≃ₜ OnePoint ℂ} {σ : Equiv.Perm (Fin N)}
    (h : ∀ j : Fin N, F (j : ℂ) = (σ j : ℂ)) :
    ∃ g : C(Unmarked N, Unmarked N), ∀ a, (g a : OnePoint ℂ) = F a :=
  ⟨⟨fun a => ⟨F a, fun j ha => a.2 (σ.symm j) (F.injective (ha.trans (by
    rw [h, Equiv.apply_symm_apply])))⟩,
    Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _⟩, fun _ => rfl⟩

theorem IsBraidMap.apply_natCast {β : BraidGroup N} {B : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (h : IsBraidMap V β B) (j : Fin N) : B (j : ℂ) = (BraidGroup.toPerm N β j : ℂ) := by
  simpa using h.translate j (z := 0) (by simp)

theorem IsBraidMap.map_above {β : BraidGroup N} {B : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (h : IsBraidMap V β B) {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B a)
    {a : Unmarked N} (ha : a = above N) : g a = above N :=
  Subtype.ext ((hg a).trans (by rw [ha]; exact h.fixed))

theorem IsBraidMap.map_tip {β : BraidGroup N} {B : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (h : IsBraidMap V β B) {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B a)
    {j : Fin N} {a : Unmarked N} (ha : a = RTDefect.tip N j) :
    g a = RTDefect.tip N (BraidGroup.toPerm N β j) := by
  refine Subtype.ext ((hg a).trans ?_)
  rw [ha]
  exact h.translate j (by norm_num)

/-- The map of a product of braids. -/
theorem IsBraidMap.mul {β γ : BraidGroup N} {B C : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hB : IsBraidMap V β B) (hC : IsBraidMap V γ C) : IsBraidMap V (β * γ) (B * C) := by
  obtain ⟨b, hb⟩ := exists_unmarkedMap hB.apply_natCast
  obtain ⟨c, hc⟩ := exists_unmarkedMap hC.apply_natCast
  have key {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = (B * C) a) :
      g = b.comp c := ContinuousMap.ext fun a => Subtype.ext ((hg a).trans (by
        rw [ContinuousMap.comp_apply, hb, hc]; rfl))
  refine ⟨fun j z hz => ?_, ?_, fun {g} hg {x y} hx hy {p w} hp => ?_,
    fun {g} hg j {x y} hx hy {p w} hp => ?_⟩
  · show B (C _) = _
    rw [hC.translate j hz, hB.translate _ hz, map_mul, Equiv.Perm.mul_apply]
  · show B (C _) = _
    rw [hC.fixed, hB.fixed]
  · obtain rfl := key hg
    rw [Path.Homotopic.Quotient.map_comp, map_mul, MulAut.mul_apply]
    exact hB.loop hb (hC.map_above hc hx) (hC.map_above hc hy) (hC.loop hc hx hy hp)
  · obtain rfl := key hg
    rw [Path.Homotopic.Quotient.map_comp, strand_mul, map_mul (artinRepresentation N),
      MulAut.mul_apply, ← mul_assoc, ← map_mul]
    exact hB.tip hb _ (hC.map_above hc hx) (hC.map_tip hc hy) (hC.tip hc j hx hy hp)

/-- Words do not change if nothing moves. -/
theorem word_map_id {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = a)
    {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) : V _ _ (γ.map g) = V _ _ γ := by
  obtain rfl : g = .id _ := ContinuousMap.ext fun a => Subtype.ext (hg a)
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  rfl

/-- The map of the trivial braid. -/
theorem isBraidMap_one : IsBraidMap V 1 1 := by
  refine ⟨fun j z _ => by rw [map_one]; rfl, rfl, fun {g} hg {x y} hx hy {p w} hp => ?_,
    fun {g} hg j {x y} hx hy {p w} hp => ?_⟩
  · rw [word_map_id (V := V) hg, hp, map_one, MulAut.one_apply]
  · rw [word_map_id (V := V) hg, hp, map_one, MulAut.one_apply, strand_one, mul_one]

/-- The map of the inverse of a braid. -/
theorem IsBraidMap.inv {β : BraidGroup N} {B : OnePoint ℂ ≃ₜ OnePoint ℂ} (hB : IsBraidMap V β B) :
    IsBraidMap V β⁻¹ B⁻¹ := by
  obtain ⟨b, hb⟩ := exists_unmarkedMap hB.apply_natCast
  have hperm (j : Fin N) : BraidGroup.toPerm N β (BraidGroup.toPerm N β⁻¹ j) = j := by
    rw [map_inv]
    exact (BraidGroup.toPerm N β).apply_symm_apply j
  have hsymm {x y : OnePoint ℂ} (h : B x = y) : B⁻¹ y = x := h ▸ B.symm_apply_apply x
  have htrans (j : Fin N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : B⁻¹ ((j + z : ℂ) : OnePoint ℂ) =
      ((BraidGroup.toPerm N β⁻¹ j + z : ℂ) : OnePoint ℂ) :=
    hsymm (by rw [hB.translate _ hz, hperm])
  have hword {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B⁻¹ a)
      {x y : Unmarked N} (p : Path.Homotopic.Quotient x y) : V _ _ ((p.map g).map b) = V _ _ p := by
    rw [← Path.Homotopic.Quotient.map_comp]
    refine word_map_id (fun a => ?_) p
    rw [ContinuousMap.comp_apply, hb, hg]
    exact B.apply_symm_apply a
  have hinv (w : FreeGroup (Fin N)) :
      artinRepresentation N β⁻¹ (artinRepresentation N β w) = w := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  have hker {u v : FreeGroup (Fin N)}
      (h : crossWord N (artinRepresentation N β u) = crossWord N v) :
      crossWord N u = crossWord N (artinRepresentation N β⁻¹ v) := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ker_crossWord] at h ⊢
    have h1 := artinRepresentation_mem_normalClosure β⁻¹ h
    rwa [map_mul, map_inv (artinRepresentation N β⁻¹), hinv] at h1
  refine ⟨fun j z hz => htrans j hz, hsymm hB.fixed, fun {g} hg {x y} hx hy {p w} hp => ?_,
    fun {g} hg j {x y} hx hy {p w} hp => ?_⟩
  · obtain ⟨u, hu⟩ := crossWord_surjective N (V _ _ (p.map g))
    rw [← hu]
    refine hker ?_
    rw [← hp, ← hword hg p]
    refine (hB.loop hb (Subtype.ext ((hg x).trans ?_)) (Subtype.ext ((hg y).trans ?_)) hu.symm).symm
    · rw [hx]
      exact hsymm hB.fixed
    · rw [hy]
      exact hsymm hB.fixed
  · obtain ⟨u, hu⟩ := crossWord_surjective N (V _ _ (p.map g))
    set k := BraidGroup.toPerm N β⁻¹ j with hk
    have hs : artinRepresentation N β⁻¹ (closedBraidLongitude.strand β k) *
        closedBraidLongitude.strand β⁻¹ j = 1 := by
      have h := strand_mul β⁻¹ β k
      rwa [hperm, inv_mul_cancel, strand_one, eq_comm] at h
    rw [← hu, map_mul (crossWord N), eq_inv_of_mul_eq_one_right hs, map_inv (crossWord N),
      eq_mul_inv_iff_mul_eq, ← map_mul]
    refine hker ?_
    have hinv' (w : FreeGroup (Fin N)) :
        artinRepresentation N β (artinRepresentation N β⁻¹ w) = w := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [← hp, ← hword hg p, map_mul (artinRepresentation N β), hinv']
    refine (hB.tip hb k (Subtype.ext ((hg x).trans ?_)) (Subtype.ext ((hg y).trans ?_))
      hu.symm).symm
    · rw [hx]
      exact hsymm hB.fixed
    · rw [hy]
      exact htrans j (by norm_num)

/-- Exchanges are the maps of the standard generators. -/
theorem isBraidMap_exchange (hV : IsPathValue V) (i : Fin (N - 1)) :
    IsBraidMap V (BraidGroup.σ i) (exchange i).onePointCongr := by
  have hi : (i : ℕ) + 2 ≤ N := by omega
  have hlevel {y : ℝ} (hy : y ≠ 0) (s t : ℝ) : V _ _ (piece (level N hy) s t) = 1 := by
    refine (hV.piece (Nat.zero_le N) (q := fun t => t + y * Complex.I) (fun t => rfl)
      fun u _ h => (hy (by simpa using h)).elim).trans ?_
    simp
  have hcross {g : C(Unmarked N, Unmarked N)}
      (hg : ∀ a, (g a : OnePoint ℂ) = (exchange i).onePointCongr a) {k : ℕ} (hk : k ≤ N) :
      V _ _ ((Path.Homotopic.Quotient.mk (crossing N k)).map g) =
        if k = i + 1 then gap N i * (gap N (i + 1))⁻¹ * gap N (i + 2) else gap N k := by
    obtain ⟨δ, hδ⟩ := (hV.bijective (upright N k 1) (below N)).surjective (gap N k)
    have hup : V _ _ (piece (upright N k) 1 (-1)) = gap N k := by
      refine (hV.piece hk (q := fun t => (k - 1 / 2 : ℝ) + t * Complex.I) (fun t => rfl)
        fun u _ _ => ?_).trans (by norm_num)
      constructor <;> simp
      norm_num
    have e1 := hV.map_mul (η := .mk (crossing N k)) (γ := piece (level N one_ne_zero) 0 (k - 1 / 2))
      (δ := δ) (Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by simp))) rfl rfl
      (by rw [hV.crossing hk, hδ, hlevel, one_mul]) g
    have e2 := hV.map_mul (η := δ) (γ := piece (upright N k) 1 (-1))
      (δ := piece (level N (neg_ne_zero.2 one_ne_zero)) (k - 1 / 2) 0) rfl rfl
      (Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by simp)))
      (by rw [hδ, hup, hlevel, mul_one]) g
    rw [e1, e2, word_level hV hg _ (by simp), word_level hV hg _ (by simp),
      word_upright hV hg hi hk, one_mul, mul_one]
  have hgen {g : C(Unmarked N, Unmarked N)}
      (hg : ∀ a, (g a : OnePoint ℂ) = (exchange i).onePointCongr a) (w : FreeGroup (Fin N)) :
      V _ _ ((wordPath N w).map g) = crossWord N (artinRepresentation N (BraidGroup.σ i) w) := by
    let W : (FundamentalGroup (Unmarked N) (above N))ᵐᵒᵖ →* FreeGroup (Fin (N - 1)) :=
      MonoidHom.mk' (fun γ => V _ _ (γ.unop.toPath.map g)) fun γ δ =>
        hV.map_mul rfl rfl rfl (hV.trans _ _) g
    refine DFunLike.congr_fun (FreeGroup.ext_hom (W.comp (FreeGroup.lift _))
      ((crossWord N).comp (artinRepresentation N (BraidGroup.σ i)).toMonoidHom) fun j => ?_) w
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    have h : V _ _ ((Path.Homotopic.Quotient.mk
        ((crossing N j).trans (crossing N (j + 1)).symm)).map g) = _ * (_)⁻¹ :=
      (hV.map_mul (γ := .mk (crossing N j)) (δ := (.symm (.mk (crossing N (j + 1))))) rfl rfl rfl
        (hV.trans _ _) g).trans (congrArg _ (hV.map_symm _ g))
    rw [hcross hg j.2.le, hcross hg j.2] at h
    refine h.trans ?_
    have hpq : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := by simp
    show _ = crossWord N (artinRepresentation N (BraidGroup.σ i) (FreeGroup.of j))
    rw [FloerTheory.AbsoluteGrading.artinRepresentation_σ_apply, Braid.artinEndomorphism]
    by_cases h1 : (j : ℕ) = i
    · rw [show j = ⟨i, by omega⟩ from Fin.ext h1, FreeGroup.artinHom_of_left]
      simp [mul_assoc]
    by_cases h2 : (j : ℕ) = i + 1
    · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext h2, FreeGroup.artinHom_of_right hpq]
      simp
    · rw [FreeGroup.artinHom_of_ne (fun h => h1 (congrArg Fin.val h))
        fun h => h2 (congrArg Fin.val h)]
      simp [h1, h2]
  refine ⟨fun j z hz => congrArg ((↑) : ℂ → OnePoint ℂ) ?_, ?_,
    fun {g} hg {a b} ha hb {γ w} hγ => ?_, fun {g} hg j {a b} ha hb {γ w} hγ => ?_⟩
  · by_cases h1 : (j : ℕ) = i
    · rw [show j = ⟨i, by omega⟩ from Fin.ext h1, BraidGroup.toPerm_σ_apply_left,
        exchange_left (by simpa using hz)]
      push_cast
      ring
    by_cases h2 : (j : ℕ) = i + 1
    · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext h2, BraidGroup.toPerm_σ_apply_right,
        exchange_right (by simpa using hz)]
      push_cast
      ring
    · rw [BraidGroup.toPerm_σ_apply_of_ne i j h1 h2, exchange_of_le]
      have h3 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz))
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have h4 : ((j : ℕ) + z - ((i : ℕ) + 1 / 2) : ℂ).re = (j : ℕ) + z.re - (i : ℕ) - 1 / 2 := by
        simp
        ring
      rw [h4, le_abs]
      rcases lt_or_ge (j : ℕ) i with h | h
      · have h : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact Or.inr (by linarith)
      · have h : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
        have h : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast h
        exact Or.inl (by linarith)
  · exact congrArg ((↑) : ℂ → OnePoint ℂ) (exchange_of_im (by simp))
  · subst ha hb
    obtain rfl : γ = wordPath N w := (hV.bijective _ _).injective (hγ.trans (hV.wordPath w).symm)
    exact hgen hg w
  · subst ha hb
    have hs : closedBraidLongitude.strand (BraidGroup.σ i) j = if (j : ℕ) = i then .of j else 1 :=
      strand_eq (Published3.closedBraidLongitude.isStrandLongitude_σ i j)
    have hdrop : V _ _ (piece (drop N j) 1 (1 / 4)) = 1 := by
      have hpos (u : ℝ) : 0 < (j + (max u (1 / 4) : ℝ) * Complex.I : ℂ).im := by
        have := le_max_right u (1 / 4 : ℝ)
        simp [-one_div]
      refine (hV.piece (Nat.zero_le N) (q := fun t => j + (max t (1 / 4) : ℝ) * Complex.I)
        (fun t => rfl) fun u _ h => ((hpos u).ne' h).elim).trans (by simp)
    obtain ⟨δ, hδ⟩ := (hV.bijective (above N) (drop N j 1)).surjective (crossWord N w)
    have e1 := hV.map_mul (η := δ) (γ := wordPath N w) (δ := piece (level N one_ne_zero) 0 j)
      rfl (Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by simp)))
      (Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (by norm_num)))
      (by rw [hV.wordPath, hδ, hlevel, mul_one]) g
    have e2 := hV.map_mul (η := γ) (γ := δ) (δ := piece (drop N j) 1 (1 / 4)) rfl rfl rfl
      (by rw [hδ, hγ, hdrop, mul_one]) g
    rw [e2, e1, hgen hg, word_level hV hg _ (by simp), word_drop hV hg hi, hs, map_mul]
    split_ifs with h <;> simp [h]

/-- The map of the plane of a word in the standard generators, as a product of exchanges. -/
def exchangeWord (N : ℕ) : FreeGroup (Fin (N - 1)) →* (ℂ ≃ₜ ℂ) :=
  FreeGroup.lift fun i => exchange i

/-- Products of exchanges are maps of products of generators. -/
theorem isBraidMap_exchangeWord (hV : IsPathValue V) (w : FreeGroup (Fin (N - 1))) :
    IsBraidMap V (FreeGroup.lift BraidGroup.σ w) (exchangeWord N w).onePointCongr := by
  have hmul (f g : ℂ ≃ₜ ℂ) : (f * g).onePointCongr = f.onePointCongr * g.onePointCongr :=
    Homeomorph.ext fun x => by induction x using OnePoint.rec <;> rfl
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, map_one]
    convert isBraidMap_one using 1
    exact Homeomorph.ext fun x => by induction x using OnePoint.rec <;> rfl
  | of i =>
    rw [exchangeWord, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact isBraidMap_exchange hV i
  | inv_of i h =>
    rw [map_inv, map_inv]
    exact h.inv
  | mul v w hv hw =>
    rw [map_mul, map_mul, hmul]
    exact hv.mul hw

/-- **Every braid has a map.** -/
theorem exists_isBraidMap (hV : IsPathValue V) (β : BraidGroup N) : ∃ B, IsBraidMap V β B := by
  obtain ⟨w, rfl⟩ : β ∈ (FreeGroup.lift (BraidGroup.σ (n := N))).range := by
    rw [FreeGroup.range_lift_eq_closure, BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  exact ⟨_, isBraidMap_exchangeWord hV w⟩

/-- The word of a path off the real line is trivial. -/
theorem IsPathValue.of_isOff (hV : IsPathValue V) {a b : Unmarked N}
    {γ : Path.Homotopic.Quotient a b} (h : IsOff γ) : V _ _ γ = 1 := by
  rw [hV.through (Nat.zero_le N) (h.isThrough 0), gap_zero, sideWord, sideWord, ite_self, ite_self,
    inv_one, mul_one]

/-- **Every braid moves the marked points of the sphere.**  Its map translates small discs around
these points.  On loops it is Artin's automorphism, and the paths straight to a marked point become
the paths along its strand. -/
theorem exists_braidMap (hN : 1 ≤ N) (β : BraidGroup N) :
    ∃ (B : OnePoint ℂ ≃ₜ OnePoint ℂ) (g : C(Unmarked N, Unmarked N))
      (ε : Path.Homotopic.Quotient (above N) (g (above N))),
      (∀ (j : Fin N) (z : ℂ), ‖z‖ ≤ 1 / 4 →
        B ((j + z : ℂ) : OnePoint ℂ) = ((BraidGroup.toPerm N β j + z : ℂ) : OnePoint ℂ)) ∧
      (∀ a, (g a : OnePoint ℂ) = B a) ∧
      (∀ w, ε.trans ((wordPath N w).map g) =
        (wordPath N (artinRepresentation N β w)).trans ε) ∧
      ∀ (j : Fin N) {a : Unmarked N} {γ : Path.Homotopic.Quotient (above N) a}
        {γ' : Path.Homotopic.Quotient (above N) (g a)},
        (a : OnePoint ℂ) = ((j + 1 / 4 * Complex.I : ℂ) : OnePoint ℂ) → IsOff γ → IsOff γ' →
          ε.trans (γ.map g) = (wordPath N (closedBraidLongitude.strand β j)).trans γ' := by
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  obtain ⟨B, hB⟩ := exists_isBraidMap hV β
  obtain ⟨g, hg⟩ := exists_unmarkedMap hB.apply_natCast
  obtain ⟨ε, hε⟩ := (hV.bijective (above N) (g (above N))).surjective 1
  refine ⟨B, g, ε, fun j z hz => hB.translate j hz, hg, fun w => (hV.bijective _ _).injective ?_,
    fun j {a γ γ'} ha hγ hγ' => (hV.bijective _ _).injective ?_⟩
  · rw [hV.trans, hV.trans, hε, one_mul, mul_one, hV.wordPath]
    exact hB.loop hg rfl rfl (hV.wordPath w)
  · rw [hV.trans, hV.trans, hε, one_mul, hV.of_isOff hγ', mul_one, hV.wordPath]
    refine (hB.tip hg j rfl (Subtype.ext (ha.trans (congrArg _ ?_))) (w := 1) ?_).trans ?_
    · norm_num
    · rw [hV.of_isOff hγ, map_one]
    · rw [map_one, one_mul]

end DefectTQFT.RTDefect
