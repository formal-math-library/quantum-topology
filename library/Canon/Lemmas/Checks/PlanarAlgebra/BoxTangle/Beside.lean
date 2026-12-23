/-
Drawings with upright boxes beside vertical lines.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Storeys

/-!
# Every list of slices has a drawing with upright boxes

The slices are drawn one below the other, each beside vertical lines, which are the strings that it
does not touch. So strings that no slice touches may be drawn as vertical lines.

## Main results

* `Checks.BoxTangle.exists_isStorey_lines`: a drawing with given ends.
* `Checks.BoxTangle.exists_isUprightBoxDrawing_lines`: a drawing in the standard box in which the
  first strings are vertical lines.
* `Checks.BoxTangle.exists_isUprightBoxDrawing`: a drawing in the standard box.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy PlanarAlgebraB.Presentation
open ShadedPlanar (Slice discs discs_cons)
open Checks.LabelledTangle (colour label labelSlice)
open scoped ContDiff

universe u

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {m : ι → ℕ} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {x : List (Slice ι)}
  {S : Set ℂ} {g : Slice ι} {z : ℂ}

/-- A storey is moved to the side. -/
theorem IsStorey.const_add (h : IsStorey m v s t r A x B S) (c : ℝ) :
    IsStorey m (fun i => c + v i) s t (|c| + r) ((fun a => c + a) '' A) x ((fun a => c + a) '' B)
      ((fun z : ℂ => c + z) '' S) := by
  have hre (z : ℂ) : ((c : ℂ) + z).re = c + z.re := by simp
  have hq : IsStretch (c : ℂ).im 1 (Homeomorph.addLeft (c : ℂ)) :=
    ⟨contDiff_const.add contDiff_id, fun z => by simp, fun y a b hab => by simpa using hab⟩
  have h1 := h.image one_pos hq (fun z _ _ _ => by simp) le_rfl le_rfl (r' := |c| + r)
    (fun z hz => (congrArg abs (hre z)).trans_lt
      ((abs_add_le _ _).trans_lt (add_lt_add_right (h.abs_re_lt z hz) _)))
    (fun z _ _ => hre z) (fun z _ _ => hre z) fun i _ => rfl
  simpa using h1

/-! ### Lists of slices beside vertical lines -/

/-- There is a point with a given number of elements of a finite set on its left. -/
theorem exists_ncard_inter_Iio {a b : ℝ} (hab : a < b) (hB : B.Finite) (hBab : B ⊆ Ioo a b) {p : ℕ}
    (hp : p ≤ B.ncard) : ∃ c ∈ Ioo a b, c ∉ B ∧ (B ∩ Iio c).ncard = p := by
  obtain ⟨B, rfl⟩ := hB.exists_finset_coe
  induction B using Finset.induction_on_max generalizing b with
  | empty =>
    obtain ⟨c, hc⟩ := exists_between hab
    exact ⟨c, hc, by simp, by simpa [eq_comm] using hp⟩
  | insert m B hm ih =>
    have hmB : m ∉ B := fun h => lt_irrefl m (hm m h)
    rw [Finset.coe_insert] at hp hBab ⊢
    rw [ncard_insert_of_notMem (by simpa using hmB)] at hp
    have hmab := hBab (mem_insert m _)
    rcases hp.lt_or_eq with h | h
    · obtain ⟨c, hc, hcB, hcp⟩ := ih hmab.1 B.finite_toSet
        (fun x hx => ⟨(hBab (mem_insert_of_mem m hx)).1, hm x hx⟩) (Nat.lt_succ_iff.1 h)
      refine ⟨c, ⟨hc.1, hc.2.trans hmab.2⟩, fun h => h.elim hc.2.ne hcB, ?_⟩
      rwa [insert_inter_of_notMem (t := Iio c) fun h => hc.2.not_gt h]
    · obtain ⟨c, hc⟩ := exists_between hmab.2
      have h1 : insert m (B : Set ℝ) ⊆ Iio c :=
        insert_subset hc.1 fun x hx => (hm x hx).trans hc.1
      refine ⟨c, ⟨hmab.1.trans hc.1, hc.2⟩, fun h => lt_irrefl c (h1 h), ?_⟩
      rw [inter_eq_left.2 h1, ncard_insert_of_notMem (by simpa using hmB), h]

variable {L : ℕ → Type u}

/-- **A slice beside vertical lines.** The strings that the slice does not touch are vertical. -/
theorem exists_isStorey_slice (f : ι → Sigma L) (g : Slice ι) (hst : s < t) (hr : 0 < r)
    (hB : B.Finite) (hBr : ∀ b ∈ B, |b| < r) (hBn : g.pos + (labelSlice f g).top ≤ B.ncard) :
    ∃ (C : Set ℝ) (v : ι → ℂ) (S : Set ℂ), C.Finite ∧ (∀ c ∈ C, |c| < r) ∧
      C.ncard + (labelSlice f g).top = B.ncard + (labelSlice f g).bot ∧
      IsStorey (fun i => (f i).1) v s t r C [g] B S ∧
      ∀ c ∈ B, ∀ p, straight.pass (labelSlice f g) (B ∩ Iio c).ncard = some p →
        c ∈ C ∧ (C ∩ Iio c).ncard = p ∧ (∀ y, (⟨c, y⟩ : ℂ) ∈ S) ∧ ∀ i ∈ g.name?, (v i).re ≠ c := by
  set top := (labelSlice f g).top
  set bot := (labelSlice f g).bot with hbot
  obtain ⟨β, hβ, hβB, hβn⟩ := exists_ncard_inter_Iio (neg_lt_self hr) hB
    (fun b hb => abs_lt.1 (hBr b hb)) hBn
  obtain ⟨α, hα, hαB, hαn⟩ := exists_ncard_inter_Iio (B := B ∩ Iio β) (p := g.pos) hβ.1
    (hB.subset inter_subset_left) (fun b hb => ⟨(abs_lt.1 (hBr b hb.1)).1, hb.2⟩)
    (by rw [hβn]; omega)
  have hα1 : B ∩ Iio β ∩ Iio α = B ∩ Iio α := by
    rw [inter_assoc, inter_eq_right.2 (Iio_subset_Iio hα.2.le)]
  replace hαB : α ∉ B := fun h => hαB ⟨h, hα.2⟩
  rw [hα1] at hαn
  set M := B ∩ Ioo α β with hM
  set W := B \ Ioo α β with hW
  have hMfin : M.Finite := hB.subset inter_subset_left
  have hWfin : W.Finite := hB.subset sdiff_subset
  have hMn : M.ncard = top := by
    have h1 : B ∩ Iio β = B ∩ Iio α ∪ M := by
      ext b
      have : b ∈ B → b ≠ α := fun h h' => hαB (h' ▸ h)
      simp only [hM, mem_inter_iff, mem_union, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact (this h1).lt_or_gt.imp (fun h => ⟨h1, h⟩) fun h => ⟨h1, h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        exacts [⟨h1, h2.trans hα.2⟩, ⟨h1, h3⟩]
    have h2 : Disjoint (B ∩ Iio α) M := disjoint_left.2 fun b h h' => lt_asymm h.2 h'.2.1
    rw [h1, ncard_union_eq h2 (hB.subset inter_subset_left) hMfin, hαn] at hβn
    omega
  have hMW : M ∪ W = B := inter_union_sdiff B _
  have hdMW : Disjoint M W := disjoint_sdiff_right.mono_left inter_subset_right
  -- the slice between the other strings
  set c₀ := (α + β) / 2 with hc₀
  set ρ := (β - α) / 2 with hρ
  have hρ0 : 0 < ρ := by linarith [hα.2]
  obtain ⟨E, hEρ, hE, hEn⟩ := (Ioo_infinite (neg_lt_self hρ0)).exists_subset_ncard_eq bot
  have hinj : Function.Injective fun a : ℝ => c₀ + a := add_right_injective c₀
  have hM' : (fun a => c₀ + a) '' ((fun a => c₀ + a) ⁻¹' M) = M :=
    image_preimage_eq _ (add_left_surjective c₀)
  have hg : (labelSlice f (g.setPos 0)).top = top ∧ (labelSlice f (g.setPos 0)).bot = bot := by
    cases g <;> exact ⟨rfl, rfl⟩
  obtain ⟨v, S, h⟩ := exists_isStorey_single f (g := g.setPos 0) (by cases g <;> rfl) hst hρ0 hE
    (fun a ha => abs_lt.2 (hEρ ha)) (hEn.trans hg.2.symm) (B := (fun a => c₀ + a) ⁻¹' M)
    (hMfin.preimage hinj.injOn)
    (fun a ha => abs_lt.2 ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩)
    (by rw [hg.1, ← ncard_image_of_injective _ hinj, hM', hMn])
  have h1 := h.const_add c₀
  have hαβ : ∀ z ∈ (fun z : ℂ => c₀ + z) '' S, z.re ∈ Ioo α β := by
    rintro _ ⟨z, hz, rfl⟩
    have := abs_lt.1 (h.abs_re_lt z hz)
    simp only [Complex.add_re, Complex.ofReal_re]
    constructor <;> linarith
  have hcr : |c₀| + ρ ≤ r := by
    rcases abs_cases c₀ with h | h <;> linarith [hα.1, hβ.2]
  have hWz : ∀ c ∈ B, c ∉ Ioo α β → c < α ∨ β < c := fun c hc h => by
    by_contra! h'
    exact h ⟨h'.1.lt_of_ne fun h => hαB (h ▸ hc), h'.2.lt_of_ne fun h => hβB (h ▸ hc)⟩
  have h2 : IsBeside g.pos W ((fun z : ℂ => c₀ + z) '' S) := fun z hz => by
    refine ⟨fun h => h.2 (hαβ z hz), ?_⟩
    rw [← hαn]
    congr 1
    ext b
    constructor
    · rintro ⟨⟨hb, hb'⟩, hbz⟩
      exact ⟨hb, (hWz b hb hb').resolve_right (hbz.trans (hαβ z hz).2).not_gt⟩
    · rintro ⟨hb, hbα⟩
      exact ⟨⟨hb, fun h => lt_asymm h.1 hbα⟩, lt_trans hbα (hαβ z hz).1⟩
  have h3 := h1.union_lines hWfin hcr (fun a ha => hBr a ha.1) h2
  have h4 : [g.setPos 0].map (Slice.shift g.pos) = [g] := by cases g <;> rfl
  rw [hM', hMW, h4] at h3
  have hEW : ∀ c ∈ (fun a => c₀ + a) '' E, c ∈ Ioo α β := by
    rintro _ ⟨a, ha, rfl⟩
    have := hEρ ha
    constructor <;> linarith [this.1, this.2]
  have hdE (X : Set ℝ) : Disjoint ((fun a => c₀ + a) '' E) (W ∩ X) :=
    disjoint_left.2 fun c h h' => h'.1.2 (hEW c h)
  have hEn' : ((fun a => c₀ + a) '' E).ncard = bot := by rw [ncard_image_of_injective _ hinj, hEn]
  have hn (X : Set ℝ) (hX : Ioo α β ⊆ X) : (B ∩ X).ncard = top + (W ∩ X).ncard := by
    rw [← hMn, ← ncard_union_eq (hdMW.mono_right inter_subset_left) hMfin
      (hWfin.subset inter_subset_left), ← hMW, union_inter_distrib_right,
      inter_eq_left.2 (inter_subset_right.trans hX)]
  refine ⟨_, _, _, (hE.image _).union hWfin, ?_, ?_, h3, fun c hc p hp => ?_⟩
  · rintro c (hc | hc)
    · exact abs_lt.2 ⟨hα.1.trans (hEW c hc).1, (hEW c hc).2.trans hβ.2⟩
    · exact hBr c hc.1
  · have h5 := hn univ (subset_univ _)
    have h6 := hdE univ
    rw [inter_univ, inter_univ] at h5
    rw [inter_univ] at h6
    rw [ncard_union_eq h6 (hE.image _) hWfin, hEn', h5]
    omega
  · have hlt {a b : ℝ} (ha : a ∈ B) (hab : a < b) : (B ∩ Iio a).ncard < (B ∩ Iio b).ncard :=
      ncard_lt_ncard ((ssubset_iff_of_subset (inter_subset_inter_right _ (Iio_subset_Iio hab.le))).2
        ⟨a, ⟨ha, hab⟩, fun h => lt_irrefl a h.2⟩) (hB.subset inter_subset_left)
    have hle {a b : ℝ} (hab : a ≤ b) : (B ∩ Iio a).ncard ≤ (B ∩ Iio b).ncard :=
      ncard_le_ncard (inter_subset_inter_right _ (Iio_subset_Iio hab)) (hB.subset inter_subset_left)
    have hgp : (labelSlice f g).pos = g.pos := by cases g <;> rfl
    rw [straight.pass, hgp] at hp
    have hcW : c ∉ Ioo α β := fun h => by
      have h5 := hle h.1.le
      have h6 := hlt hc h.2
      rw [if_neg (by omega), if_neg (by omega)] at hp
      cases hp
    have hcS : ∀ i ∈ g.name?, (c₀ + v i).re ≠ c := fun i hi h5 => by
      refine hcW (h5 ▸ hαβ _ (mem_image_of_mem _ ?_))
      obtain ⟨e, -, he, -⟩ := h.events
      obtain ⟨z, -, hz, -⟩ := List.forall₂_cons_left_iff.1 he
      cases g with
      | min p => cases hi
      | max p => cases hi
      | disc p j =>
        cases hi
        exact hz.2.2.1 ▸ hz.1
    rcases hWz c hc hcW with h | h
    · have h5 := hlt hc h
      rw [if_pos (by omega)] at hp
      refine ⟨.inr ⟨hc, hcW⟩, ?_, fun y => .inr ⟨hc, hcW⟩, hcS⟩
      rw [← Option.some.inj hp]
      congr 1
      ext b
      constructor
      · rintro ⟨hb | hb, hbc⟩
        · exact absurd (hEW b hb).1 (lt_trans hbc h).not_gt
        · exact ⟨hb.1, hbc⟩
      · rintro ⟨hb, hbc⟩
        exact ⟨.inr ⟨hb, fun h' => lt_asymm h'.1 (lt_trans hbc h)⟩, hbc⟩
    · have h5 := hle h.le
      have h6 : Ioo α β ⊆ Iio c := fun a ha => ha.2.trans h
      rw [if_neg (by omega), if_pos (by omega), hn _ h6] at hp
      refine ⟨.inr ⟨hc, hcW⟩, ?_, fun y => .inr ⟨hc, hcW⟩, hcS⟩
      rw [← Option.some.inj hp, union_inter_distrib_right,
        inter_eq_left.2 fun a ha => h6 (hEW a ha),
        ncard_union_eq (hdE _) (hE.image _) (hWfin.subset inter_subset_left), hEn']
      omega

/-- **Every list of slices has a drawing with upright boxes in which given strings that it does not
touch are vertical lines.** -/
theorem exists_isStorey_lines {f : ι → Sigma L} {a b : ℕ}
    (hx : PlanarAlgebraB.Valid false a (label f x) b) (hd : (discs x).Nodup) (hst : s < t)
    (hr : 0 < r) (hA : A.Finite) (hAr : ∀ a ∈ A, |a| < r) (hAn : A.ncard = b) (hB : B.Finite)
    (hBr : ∀ b ∈ B, |b| < r) (hBn : B.ncard = a) {V : Set ℝ} (hVA : V ⊆ A) (hVB : V ⊆ B)
    (hV : ∀ c ∈ V, straight.passWord (label f x) (B ∩ Iio c).ncard = some (A ∩ Iio c).ncard) :
    ∃ v S, IsStorey (fun i => (f i).1) v s t r A x B S ∧ lines V ⊆ S ∧
      ∀ i ∈ discs x, (v i).re ∉ V := by
  induction x generalizing a t B with
  | nil =>
    obtain ⟨S, hS, h⟩ := exists_isDrawing_nil_lines (colour f) 0 hst hA hB
      (hAn.trans (hx.symm.trans hBn.symm)) hAr hBr
    exact ⟨0, S, .of_nil hS, fun z hz => h ⟨⟨hVA hz, hVB hz⟩, (Option.some.inj (hV _ hz)).symm⟩,
      fun i hi => by cases hi⟩
  | cons g x ih =>
    obtain ⟨hg, hx⟩ := hx
    have hle : g.pos + (labelSlice f g).top ≤ a := by
      cases g with
      | min p => exact hg
      | max p => exact hg
      | disc p i => exact hg.1
    obtain ⟨u, hsu, hut⟩ := exists_between hst
    obtain ⟨C, v₁, S₁, hC, hCr, hCn, h₁, hV₁⟩ :=
      exists_isStorey_slice f g hut hr hB hBr (hBn ▸ hle)
    rw [discs_cons, List.nodup_append] at hd
    have hV' : ∀ c ∈ V, ∃ p, straight.pass (labelSlice f g) (B ∩ Iio c).ncard = some p ∧
        straight.passWord (label f x) p = some (A ∩ Iio c).ncard := fun c hc =>
      Option.bind_eq_some_iff.1 (hV c hc)
    obtain ⟨v₂, S₂, h₂, hV₂, hV₃⟩ := ih hx hd.2.1 hsu hC hCr (by omega)
      (fun c hc => (hV' c hc).elim fun p hp => (hV₁ c (hVB hc) p hp.1).1) fun c hc => by
        obtain ⟨p, hp, hp'⟩ := hV' c hc
        rw [(hV₁ c (hVB hc) p hp).2.1, hp']
    classical
    refine ⟨fun i => if i ∈ discs x then v₂ i else v₁ i, _,
      (h₂.congr_vertex fun i hi => if_pos hi).stack (h₁.congr_vertex fun i hi => ?_) hsu.le hut.le,
      fun z hz => ?_, fun i hi => ?_⟩
    · have hi' : i ∈ g.name?.toList := by simpa [discs_cons, discs] using hi
      exact if_neg fun h => hd.2.2 i hi' i h rfl
    · obtain ⟨p, hp, -⟩ := hV' _ hz
      have h3 := (hV₁ _ (hVB hz) p hp).2.2.1 z.im
      exact (le_total z.im u).imp (fun h => ⟨h, hV₂ hz⟩) fun h => ⟨h, h3⟩
    · by_cases h : i ∈ discs x
      · simpa only [if_pos h] using hV₃ i h
      · simp only [if_neg h]
        rw [discs_cons, List.mem_append, or_iff_left h, Option.mem_toList] at hi
        intro hi'
        obtain ⟨p, hp, -⟩ := hV' _ hi'
        exact (hV₁ _ (hVB hi') p hp).2.2.2 i hi rfl

/-! ### Drawings in the standard box -/

/-- Among points with distance one there are `n` on the left of the one with the number `n`. -/
theorem ncard_inter_Iio {k n : ℕ} {c : ℝ} (hB : ∀ b, b ∈ B ↔ ∃ j < k, b = (j : ℝ) + c) (h : n ≤ k) :
    (B ∩ Iio ((n : ℝ) + c)).ncard = n := by
  have h1 : B ∩ Iio ((n : ℝ) + c) = (fun j : ℕ => (j : ℝ) + c) '' Iio n := by
    ext b
    rw [mem_inter_iff, hB]
    constructor
    · rintro ⟨⟨j, -, rfl⟩, h1⟩
      exact ⟨j, by simpa using h1, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, (mem_Iio.1 hj).trans_le h, rfl⟩, by simpa using hj⟩
  rw [h1, ncard_image_of_injective _ fun i j hij => by simpa using hij, ← Finset.coe_Iio,
    ncard_coe_finset, Nat.card_Iio]

/-- **A list of slices that does not touch the first strings has a drawing in the standard box in
which these strings are vertical lines** and keep away from the boxes. -/
theorem exists_isUprightBoxDrawing_lines {f : ι → Sigma L} {j k : ℕ}
    (h : PlanarAlgebraB.Valid false k (label f x) k) (hd : (discs x).Nodup)
    (hx : ∀ i, i ∈ discs x) (hjk : j ≤ k)
    (hj : ∀ p < j, straight.passWord (label f x) p = some p) :
    ∃ v l S, IsUprightBoxDrawing (fun i => (f i).1) k x v l S ∧ ∀ n < j, ∀ y : ℝ,
      (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ S ∧
        ∀ i, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∉ closedBall (v i) (l i * ((f i).1 + 2)) := by
  set a : ℝ := 1 - (k + 1) / 2 with ha
  have hk (b : ℝ) : b ∈ places k ↔ ∃ n < k, b = (n : ℝ) + a := by
    simp only [places, mem_ofPred_eq, ha, add_sub_assoc]
  set V : Set ℝ := {b | ∃ n < j, b = (n : ℝ) + a} with hV
  have hVk : V ⊆ places k := fun b ⟨n, hn, hb⟩ => (hk b).2 ⟨n, hn.trans_le hjk, hb⟩
  obtain ⟨v, S, hS, hVS, hvV⟩ := exists_isStorey_lines h hd (by norm_num : (1 / 4 : ℝ) < 1 - 1 / 4)
    (by positivity : 0 < ((k : ℝ) + 1) / 2) (finite_places k) (fun _ => abs_lt_of_mem_places)
    (ncard_places k) (finite_places k) (fun _ => abs_lt_of_mem_places) (ncard_places k) hVk hVk (by
      rintro _ ⟨n, hn, rfl⟩
      rw [ncard_inter_Iio hk (hn.trans_le hjk).le, hj n hn])
  have hN : IsClosed ((fun z : ℂ => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' lines V) :=
    (((finite_places k).subset hVk).isClosed.preimage Complex.continuous_re).preimage
      (continuous_sub_right _)
  have : Finite ι := finite_univ_iff.1 ((discs x).finite_toSet.subset fun i _ => hx i)
  have h1 : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i, closedBall (v i + (((k : ℝ) + 1) / 2 : ℝ))
      (l * ((f i).1 + 2)) ⊆ ((fun z : ℂ => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' lines V)ᶜ :=
    eventually_all.2 fun i => by
      have h2 : Tendsto (fun l : ℝ => l * ((f i).1 + 2)) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_mul_const _).tendsto' _ _ (zero_mul _)).mono_left nhdsWithin_le_nhds
      refine ((tendsto_closedBall_smallSets _).comp h2).eventually
        (eventually_smallSets_subset.2 (hN.isOpen_compl.mem_nhds fun h3 => hvV i (hx i) ?_))
      rwa [mem_preimage, add_sub_cancel_right] at h3
  obtain ⟨l, hl, hlV⟩ :=
    ((hS.eventually_isUprightBoxDrawing (by norm_num) (by norm_num) hx).and h1).exists
  refine ⟨_, _, _, hl, fun n hn y => ?_⟩
  have h2 : (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ (fun z : ℂ => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' lines V :=
    ⟨n, hn, by simp [ha]; ring⟩
  exact ⟨hVS h2, fun i hi => hlV i hi h2⟩

/-- **Every list of slices has a drawing with upright boxes in the standard box.** -/
theorem exists_isUprightBoxDrawing {f : ι → Sigma L} {k : ℕ}
    (h : PlanarAlgebraB.Valid false k (label f x) k) (hd : (discs x).Nodup)
    (hx : ∀ i, i ∈ discs x) : ∃ v l S, IsUprightBoxDrawing (fun i => (f i).1) k x v l S := by
  obtain ⟨v, l, S, hS, -⟩ := exists_isUprightBoxDrawing_lines h hd hx k.zero_le nofun
  exact ⟨v, l, S, hS⟩

end Checks.BoxTangle

end
