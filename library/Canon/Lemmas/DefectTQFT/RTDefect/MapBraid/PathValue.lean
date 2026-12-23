/-
The word of a path on the sphere without the marked points of the real line.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Basic
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.CrossWord
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.FurtherProofs.GraphManifold.PathInduction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Words of paths on the sphere without the marked points

A path on the sphere without the points `0, …, N - 1` crosses the intervals between them.  The word
of these crossings determines the path up to homotopy.

## Main definitions

* `DefectTQFT.RTDefect.IsPathValue V`: the function `V` gives the word of a path.

## Main results

* `DefectTQFT.RTDefect.exists_isPathValue`
* `DefectTQFT.RTDefect.wordPath_eq_iff`: words that stand for one loop.
-/

open OnePoint Set Topology MulOpposite

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- `g` at the points above the real line, and `1` at the other ones. -/
def sideWord (g : FreeGroup (Fin (N - 1))) (a : Unmarked N) : FreeGroup (Fin (N - 1)) :=
  open Classical in if ∃ z : ℂ, (z : OnePoint ℂ) = a ∧ 0 < z.im then g else 1

theorem sideWord_of_coe {g : FreeGroup (Fin (N - 1))} {a : Unmarked N} {z : ℂ}
    (h : (z : OnePoint ℂ) = a) : sideWord g a = if 0 < z.im then g else 1 := by
  have h1 : (∃ w : ℂ, (w : OnePoint ℂ) = a ∧ 0 < w.im) ↔ 0 < z.im :=
    ⟨fun ⟨w, hw, h'⟩ => by rwa [← coe_injective (hw.trans h.symm)], fun h' => ⟨z, h, h'⟩⟩
  simp only [sideWord, h1]

/-- `V` gives the classes of paths on the sphere without `0, …, N - 1` words: the word is the letter
of an interval if a path crosses it downwards and no other one.  Different classes have different
words. -/
structure IsPathValue
    (V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))) : Prop where
  trans {a b c : Unmarked N} (γ : Path.Homotopic.Quotient a b) (δ : Path.Homotopic.Quotient b c) :
    V _ _ (γ.trans δ) = V _ _ γ * V _ _ δ
  bijective (a b : Unmarked N) : Function.Bijective (V a b)
  through {i : ℕ} (hi : i ≤ N) {a b : Unmarked N} {γ : Path.Homotopic.Quotient a b}
    (h : IsThrough i γ) : V _ _ γ = sideWord (gap N i) a * (sideWord (gap N i) b)⁻¹

/-- The sphere without the segment from `0` to `N - 1`. -/
def offSegment (N : ℕ) : Set (Unmarked N) :=
  {x | ∀ t : ℝ, 0 ≤ t → t ≤ N - 1 → (x : OnePoint ℂ) ≠ ((t : ℂ) : OnePoint ℂ)}

/-- The points of a set of the plane on the sphere without `0, …, N - 1`. -/
def ofPlane (N : ℕ) (C : Set ℂ) : Set (Unmarked N) :=
  {x | (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' C}

/-- The points between the vertical lines through `i` and `i + 1`. -/
def strip (i : ℕ) : Set ℂ :=
  {z | (i : ℝ) < z.re ∧ z.re < i + 1}

/-- The points outside the segment, as points of the sphere. -/
theorem image_offSegment (N : ℕ) : Subtype.val '' offSegment N =
    {x : OnePoint ℂ | ∀ t : ℝ, 0 ≤ t → t ≤ N - 1 → x ≠ ((t : ℂ) : OnePoint ℂ)} := by
  ext x
  refine ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨⟨x, fun k => ?_⟩, h, rfl⟩⟩
  have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  exact h k (by positivity) (by linarith)

/-- The sphere without the segment is simply connected. -/
theorem isSimplyConnected_offSegment (hn : 1 ≤ N) : IsSimplyConnected (offSegment N) := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  let c : ℝ := (N - 1) / 2
  have hc : 0 ≤ c := by simp only [c]; linarith
  let S : Set ℂ := {w | ∀ t : ℝ, |t| ≤ c → w * t ≠ 1}
  have hS : IsSimplyConnected S := by
    have h0 : (0 : ℂ) ∈ S := fun t _ => by simp
    have : StarConvex ℝ 0 S := starConvex_zero_iff.2 fun w hw s hs hs1 t ht h => by
      refine hw (s * t) ?_ ?_
      · rw [abs_mul, abs_of_nonneg hs]
        exact (mul_le_of_le_one_left (abs_nonneg t) hs1).trans ht
      · rw [← h, Complex.real_smul]
        push_cast
        ring
    have := this.contractibleSpace ⟨0, h0⟩
    show SimplyConnectedSpace S
    infer_instance
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (Homeomorph.addRight (-(c : ℂ))).onePointCongr.trans MarkedSurface.sphereInv
  have he (x : OnePoint ℂ) :
      e x ∈ ((↑) : ℂ → OnePoint ℂ) '' S ↔ x ∈ Subtype.val '' offSegment N := by
    rw [image_offSegment]
    induction x using OnePoint.rec with
    | infty => exact ⟨fun _ t _ _ => (coe_ne_infty _).symm, fun _ => ⟨0, fun t _ => by simp, rfl⟩⟩
    | coe z =>
      have h1 : e z = MarkedSurface.sphereInv ((z - c : ℂ) : OnePoint ℂ) := by
        rw [sub_eq_add_neg]; rfl
      rcases eq_or_ne z c with rfl | hz
      · rw [h1, sub_self, MarkedSurface.sphereInv_zero]
        refine iff_of_false (fun ⟨w, _, hw⟩ => coe_ne_infty w hw) fun h => h c hc ?_ rfl
        simp only [c]
        linarith
      · rw [h1, MarkedSurface.sphereInv_coe (sub_ne_zero.2 hz),
          coe_injective.mem_set_image]
        refine ⟨fun h t h0 h1 he => ?_, fun h t ht he => ?_⟩
        · refine h (t - c) (abs_le.2 ⟨by linarith, by simp only [c]; linarith⟩) ?_
          rw [coe_injective he, Complex.ofReal_sub]
          exact inv_mul_cancel₀ (by rw [← coe_injective he]; exact sub_ne_zero.2 hz)
        · obtain ⟨h0, h1⟩ := abs_le.1 ht
          refine h (c + t) (by linarith) (by simp only [c] at h1 ⊢; linarith) ?_
          rw [inv_mul_eq_one₀ (sub_ne_zero.2 hz)] at he
          rw [Complex.ofReal_add, ← he, add_sub_cancel]
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, ← e.isSimplyConnected_image]
  have h : e '' (Subtype.val '' offSegment N) = ((↑) : ℂ → OnePoint ℂ) '' S := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image, he]
  rw [h, isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
  exact hS

/-- Open sets of the plane are open on the sphere. -/
theorem isOpen_ofPlane {C : Set ℂ} (hC : IsOpen C) : IsOpen (ofPlane N C) :=
  (isOpenEmbedding_coe.isOpenMap _ hC).preimage continuous_subtype_val

/-- A set of the plane that contains no mark. -/
theorem image_ofPlane {C : Set ℂ} (hC : ∀ k : Fin N, (k : ℂ) ∉ C) :
    Subtype.val '' ofPlane N C = ((↑) : ℂ → OnePoint ℂ) '' C := by
  ext x
  refine ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun ⟨z, hz, h⟩ => ⟨⟨x, fun k hx => hC k ?_⟩, ⟨z, hz, h⟩,
    rfl⟩⟩
  rwa [← coe_injective (h.trans hx)]

/-- A convex set that contains no mark. -/
theorem isSimplyConnected_ofPlane {C : Set ℂ} (hC : ∀ k : Fin N, (k : ℂ) ∉ C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) : IsSimplyConnected (ofPlane N C) := by
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_ofPlane hC,
    isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
  have := hconv.contractibleSpace hne
  show SimplyConnectedSpace C
  infer_instance

/-- No mark lies between two neighbouring marks. -/
theorem natCast_notMem_strip (i k : ℕ) : (k : ℂ) ∉ strip i := fun ⟨h, h'⟩ => by
  rw [Complex.natCast_re] at h h'
  have h1 : i < k := by exact_mod_cast h
  have h2 : k < i + 1 := by exact_mod_cast h'
  omega

/-- Strips are open and convex. -/
theorem isOpen_convex_strip (i : ℕ) : IsOpen (strip i) ∧ Convex ℝ (strip i) :=
  ⟨(isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const),
    (convex_halfSpace_gt Complex.reLm.isLinear _).inter
      (convex_halfSpace_lt Complex.reLm.isLinear _)⟩

/-- Classes of paths that differ by a null-homotopic loop. -/
theorem eq_of_conj_eq_refl {X : Type*} [TopologicalSpace X] {x a b : X}
    {G : Path.Homotopic.Quotient x a} {P Q : Path.Homotopic.Quotient a b}
    (h : (G.trans (P.trans Q.symm)).trans G.symm = .refl x) : P = Q := by
  have h1 := congrArg (fun r => r.trans G) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h1
  have h2 := congrArg (fun r => G.symm.trans r) h1
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  have h3 := congrArg (fun r => r.trans Q) h2
  simpa [Path.Homotopic.Quotient.trans_assoc] using h3

/-- A property of paths in a set that passes to composites and holds for small paths. -/
theorem path_induction_of_mem {X : Type*} [TopologicalSpace X] {S : Set X}
    {P : ∀ {x y : X}, Path x y → Prop}
    (trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), P p → P q → P (p.trans q))
    (small : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ {y z : X} (p : Path y z), (∀ t, p t ∈ U) → (∀ t, p t ∈ S) → P p)
    {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ S) : P p := by
  have hx : x ∈ S := p.source ▸ hp 0
  have hy : y ∈ S := p.target ▸ hp 1
  exact Path.induction_of_small (X := S) (P := fun p => P (p.map continuous_subtype_val))
    (fun p q hp hq => by rw [Path.map_trans]; exact trans _ _ hp hq) (fun x => by
      obtain ⟨U, hU, h⟩ := small x x.2
      exact ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, fun p hp =>
        h _ (fun t => hp (mem_range_self t)) fun t => (p t).2⟩)
    (⟨⟨fun t => ⟨p t, hp t⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩ :
      Path (⟨x, hx⟩ : S) ⟨y, hy⟩)

/-- **The word of a path** on the sphere without the marked points. -/
theorem exists_isPathValue (hN : 1 ≤ N) :
    ∃ V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1)),
      IsPathValue V := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let O (i : Fin (N - 1)) : Set (Unmarked N) := ofPlane N (strip i)
  let Sm (i : Fin (N - 1)) : Set (Unmarked N) := ofPlane N (strip i ∩ {z | z.im < 0})
  let Sp (i : Fin (N - 1)) : Set (Unmarked N) := ofPlane N (strip i ∩ {z | 0 < z.im})
  have hopen : IsOpen (offSegment N) := by
    have h : offSegment N = Subtype.val ⁻¹' ((fun t : ℝ => ((t : ℂ) : OnePoint ℂ)) ''
        Icc (0 : ℝ) (N - 1))ᶜ := by
      ext x
      simp only [offSegment, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, mem_Icc,
        not_exists, not_and, and_imp]
      exact forall₃_congr fun t _ _ => ne_comm
    rw [h]
    exact (isCompact_Icc.image
      (continuous_coe.comp Complex.continuous_ofReal)).isClosed.isOpen_compl.preimage
      continuous_subtype_val
  have hpoint (i : ℕ) (y : ℝ) : ((i + 1 / 2 : ℝ) : ℂ) + y * Complex.I ∈ strip i := by
    constructor <;> simp
    norm_num
  have hup (i : Fin (N - 1)) : IsPathConnected (Sp i) :=
    (isSimplyConnected_ofPlane (fun k h => natCast_notMem_strip i k h.1)
      ((isOpen_convex_strip i).2.inter (convex_halfSpace_gt Complex.imLm.isLinear 0))
      ⟨_, hpoint i 1, by simp⟩).isPathConnected
  have hlow (i : Fin (N - 1)) : IsPathConnected (Sm i) :=
    (isSimplyConnected_ofPlane (fun k h => natCast_notMem_strip i k h.1)
      ((isOpen_convex_strip i).2.inter (convex_halfSpace_lt Complex.imLm.isLinear 0))
      ⟨_, hpoint i (-1), by simp⟩).isPathConnected
  have hcov : offSegment N ∪ ⋃ i, O i = univ := eq_univ_of_forall fun x => by
    refine or_iff_not_imp_left.2 fun h => ?_
    simp only [offSegment, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨t, h0, h1, hx⟩ := h
    have hf := Nat.floor_le h0
    have hfN : ⌊t⌋₊ < N := by exact_mod_cast (show (⌊t⌋₊ : ℝ) < N by linarith)
    have hlt : (⌊t⌋₊ : ℝ) < t := hf.lt_of_ne fun he => x.2 ⟨⌊t⌋₊, hfN⟩
      (by rw [hx, ← Complex.ofReal_natCast, he])
    have hi : ⌊t⌋₊ < N - 1 := by
      have : (⌊t⌋₊ : ℝ) + 1 < N := by linarith
      have : ⌊t⌋₊ + 1 < N := by exact_mod_cast this
      omega
    exact mem_iUnion.2 ⟨⟨_, hi⟩, t, ⟨by simpa using hlt, by simpa using Nat.lt_floor_add_one t⟩,
      hx.symm⟩
  have hoff {z : ℂ} {x : Unmarked N} (h0 : z.im ≠ 0) (hx : (z : OnePoint ℂ) = x) :
      x ∈ offSegment N := fun t _ _ h => h0 (by rw [coe_injective (hx.trans h), Complex.ofReal_im])
  have hside (i : Fin (N - 1)) : O i ∩ offSegment N = Sm i ∪ Sp i := by
    have hi : (i : ℝ) + 1 ≤ N - 1 := by
      have h : (i : ℕ) + 1 + 1 ≤ N := by omega
      have : ((i : ℕ) : ℝ) + 1 + 1 ≤ N := by exact_mod_cast h
      linarith
    ext x
    constructor
    · rintro ⟨⟨z, hz, hx⟩, h⟩
      rcases lt_trichotomy z.im 0 with h0 | h0 | h0
      · exact Or.inl ⟨z, ⟨hz, h0⟩, hx⟩
      · refine (h z.re ((Nat.cast_nonneg _).trans hz.1.le) (hz.2.le.trans hi) ?_).elim
        rw [← hx]
        exact congrArg _ (Complex.ext rfl h0)
      · exact Or.inr ⟨z, ⟨hz, h0⟩, hx⟩
    · rintro (⟨z, hz, hx⟩ | ⟨z, hz, hx⟩)
      · exact ⟨⟨z, hz.1, hx⟩, hoff (ne_of_lt hz.2) hx⟩
      · exact ⟨⟨z, hz.1, hx⟩, hoff (ne_of_gt hz.2) hx⟩
  have hOc (i : Fin (N - 1)) : IsSimplyConnected (O i) :=
    isSimplyConnected_ofPlane (fun k => natCast_notMem_strip i k) (isOpen_convex_strip i).2
      ⟨_, hpoint i 0⟩
  let y₀ : Unmarked N := above N
  have hy₀ : y₀ ∈ offSegment N := hoff (z := Complex.I) (by simp) rfl
  have hdisj (i j : Fin (N - 1)) (x : Unmarked N) (hi : x ∈ O i) (hj : x ∈ O j) : i = j := by
    obtain ⟨z, hz, hzx⟩ := hi
    obtain ⟨w, hw, hwx⟩ := hj
    obtain rfl := coe_injective (hzx.trans hwx.symm)
    have h1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast hz.1.trans hw.2
    have h2 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast hw.1.trans hz.2
    omega
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hL, -⟩ := FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ
    (Y₀ := offSegment N) (O := O) (Sm := Sm) (Sp := Sp) hopen
    (fun i => isOpen_ofPlane (isOpen_convex_strip i).1) hcov (isSimplyConnected_offSegment hN) hOc
    (fun i j hij => disjoint_left.2 fun x hi hj => hij (hdisj i j x hi hj))
    (fun i => isOpen_ofPlane ((isOpen_convex_strip i).1.inter
      (isOpen_lt Complex.continuous_im continuous_const)))
    (fun i => isOpen_ofPlane ((isOpen_convex_strip i).1.inter
      (isOpen_lt continuous_const Complex.continuous_im)))
    hside (fun i => disjoint_left.2 fun x ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩ => by
      obtain rfl := coe_injective (hzx.trans hwx.symm)
      exact lt_asymm (show z.im < 0 from hz.2) hw.2) hlow hup hy₀
  have hpath (a : Unmarked N) : Joined y₀ a := by
    have hslit := (isSimplyConnected_offSegment hN).isPathConnected
    obtain h | h := hcov.symm.subset (mem_univ a)
    · exact (hslit.joinedIn _ hy₀ _ h).joined
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨b, hb⟩ := (hup i).nonempty
      have hb' := (hside i).symm.subset (Or.inr hb)
      exact (hslit.joinedIn _ hy₀ _ hb'.2).joined.trans
        ((hOc i).isPathConnected.joinedIn _ hb'.1 _ hi).joined
  have h1 (a : Unmarked N) : Ψ _ _ (Path.refl a) = 1 := by
    have h := hM (Path.refl a) (Path.refl a)
    rw [Path.refl_trans_refl] at h
    exact (mul_eq_left.1 h.symm)
  have hsymm {a b : Unmarked N} (p : Path a b) : Ψ _ _ p.symm = (Ψ _ _ p)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [← hM, ← h1 a]
      exact hH _ _ ⟨(Path.Homotopy.reflTransSymm p).symm⟩)
  refine ⟨fun a b => Quotient.lift (fun p => (Ψ a b p).unop⁻¹) fun p q h => by rw [hH p q h],
    fun {a b c} γ δ => ?_, fun a b => ⟨fun γ δ h => ?_, fun g => ?_⟩, fun {i} hi {a b} γ h => ?_⟩
  · induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
    show (Ψ _ _ (p.trans q)).unop⁻¹ = (Ψ _ _ p).unop⁻¹ * (Ψ _ _ q).unop⁻¹
    rw [hM, unop_mul, mul_inv_rev]
  · induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
    obtain ⟨γ⟩ := hpath a
    have h2 : Ψ _ _ p = Ψ _ _ q := unop_injective (inv_injective h)
    have h3 := hL ((γ.trans (p.trans q.symm)).trans γ.symm)
    rw [hM, hM, hM, hsymm, hsymm, h2, mul_inv_cancel, mul_one, mul_inv_cancel, unop_one,
      map_eq_one_iff ψ ψ.injective] at h3
    exact eq_of_conj_eq_refl (G := .mk γ) h3
  · obtain ⟨γ⟩ := hpath a
    obtain ⟨δ⟩ := hpath b
    obtain ⟨l, hl⟩ := ψ.surjective ((Ψ _ _ γ * op g⁻¹ * (Ψ _ _ δ)⁻¹).unop)
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    refine ⟨.mk (γ.symm.trans (l.trans δ)), ?_⟩
    have h2 : Ψ _ _ l = Ψ _ _ γ * op g⁻¹ * (Ψ _ _ δ)⁻¹ := unop_injective ((hL l).symm.trans hl)
    show (Ψ _ _ (γ.symm.trans (l.trans δ))).unop⁻¹ = g
    simp [hM, hsymm, h2]
  · obtain ⟨p, rfl, hp⟩ := h
    show (Ψ _ _ p).unop⁻¹ = _
    -- paths on one side of the real line
    have hsame {C : Set ℂ} (hC0 : ∀ z ∈ C, z.im ≠ 0) (h : ∀ z ∈ C, ∀ w ∈ C, 0 < z.im ↔ 0 < w.im)
        {a b : Unmarked N} (p : Path a b) (hp : ∀ t, p t ∈ ofPlane N C) :
        (Ψ _ _ p).unop⁻¹ = sideWord (gap N i) a * (sideWord (gap N i) b)⁻¹ := by
      rw [hC p fun t => by obtain ⟨z, hz, hz'⟩ := hp t; exact hoff (hC0 z hz) hz']
      obtain ⟨z, hz, hz'⟩ := p.source ▸ hp 0
      obtain ⟨w, hw, hw'⟩ := p.target ▸ hp 1
      rw [sideWord_of_coe hz', sideWord_of_coe hw', if_congr (h z hz w hw) rfl rfl]
      simp
    refine path_induction_of_mem (S := {a : Unmarked N | (a : OnePoint ℂ) ∈ slit i})
      (P := fun {a b} p => (Ψ _ _ p).unop⁻¹ = sideWord (gap N i) a * (sideWord (gap N i) b)⁻¹)
      (fun p q hp hq => by rw [hM, unop_mul, mul_inv_rev, hp, hq]; group) (fun x hx => ?_) p hp
    obtain ⟨w, hw, h⟩ := hx
    rcases lt_trichotomy w.im 0 with h0 | h0 | h0
    · exact ⟨_, (isOpen_ofPlane (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds
        ⟨w, h0, hw.symm⟩, fun p hp _ => hsame (C := {z | z.im < 0}) (fun z hz => ne_of_lt hz)
          (fun z hz w hw => iff_of_false (lt_asymm hz) (lt_asymm hw)) p hp⟩
    · let C : Set ℂ := {z | (i : ℝ) - 1 < z.re ∧ z.re < i}
      have hCo : IsOpen C := (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
      refine ⟨ofPlane N C, (isOpen_ofPlane hCo).mem_nhds ⟨w, h h0, hw.symm⟩,
        fun {a b} p hp _ => ?_⟩
      by_cases hi' : 0 < i ∧ i < N
      · let j : Fin (N - 1) := ⟨i - 1, by omega⟩
        have hj : (((j : ℕ) : ℝ)) = i - 1 := by
          rw [show (j : ℕ) = i - 1 from rfl, Nat.cast_sub hi'.1, Nat.cast_one]
        have hCj : C = strip j := by
          ext z
          simp only [C, strip, hj, sub_add_cancel]
        have hval {x : Unmarked N} (hx : x ∈ ofPlane N C) :
            FundamentalGroup.sideValue Sp x = sideWord (gap N i) x := by
          obtain ⟨z, hz, hzx⟩ := hx
          rw [sideWord_of_coe hzx, gap, dif_pos hi']
          split_ifs with h1
          · refine FundamentalGroup.sideValue_of_mem (fun k l y hk hl => hdisj k l y ?_ ?_) (i := j)
              ⟨z, ⟨hCj ▸ hz, h1⟩, hzx⟩
            · exact hk.imp fun _ h => ⟨h.1.1, h.2⟩
            · exact hl.imp fun _ h => ⟨h.1.1, h.2⟩
          · refine FundamentalGroup.sideValue_of_forall_notMem fun k ⟨z', hz', hzx'⟩ => h1 ?_
            rw [coe_injective (hzx.trans hzx'.symm)]
            exact hz'.2
        have hp' : ∀ t, p t ∈ O j := fun t => by
          have h := hp t
          rwa [hCj] at h
        rw [hS j p hp', unop_op, mul_inv_rev, inv_inv, hval (p.source ▸ hp 0),
          hval (p.target ▸ hp 1)]
      · have h1 : gap N i = 1 := dif_neg hi'
        have h2 (a : Unmarked N) : sideWord (gap N i) a = 1 := by rw [h1, sideWord, ite_self]
        rw [h2, h2, hC p fun t => ?_]
        · simp
        · obtain ⟨z, hz, hzx⟩ := hp t
          intro s hs0 hs1 hs
          obtain rfl := coe_injective (hzx.trans hs)
          have h3 : (i : ℝ) - 1 < s := hz.1
          have h4 : s < (i : ℝ) := hz.2
          obtain rfl | rfl : i = 0 ∨ i = N := by omega
          · simp at h4
            linarith
          · linarith
    · exact ⟨_, (isOpen_ofPlane (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
        ⟨w, h0, hw.symm⟩, fun p hp _ => hsame (C := {z | 0 < z.im}) (fun z hz => ne_of_gt hz)
          (fun z hz w hw => iff_of_true hz hw) p hp⟩

namespace IsPathValue

variable {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}
  (hV : IsPathValue V)
include hV

theorem refl (a : Unmarked N) : V _ _ (.refl a) = 1 := by
  have h := hV.trans (.refl a) (.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact mul_eq_left.1 h.symm

theorem symm {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) : V _ _ γ.symm = (V _ _ γ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by
    rw [← hV.trans, Path.Homotopic.Quotient.trans_symm, hV.refl])

/-- The word of the path from `i` to `-i` through an interval. -/
theorem crossing {i : ℕ} (hi : i ≤ N) : V _ _ (.mk (RTDefect.crossing N i)) = gap N i := by
  rw [hV.through hi ⟨_, rfl, fun t => ⟨_, rfl, fun h => ?_⟩⟩, sideWord_of_coe (z := Complex.I) rfl,
    sideWord_of_coe (z := -Complex.I) rfl]
  · simp
  · have ht : (t : ℝ) = 1 / 2 := by
      simp only at h
      linarith
    simp only [ht]
    constructor <;> linarith

/-- The word of a loop. -/
theorem wordPath (w : FreeGroup (Fin N)) : V _ _ (RTDefect.wordPath N w) = crossWord N w := by
  let W : (FundamentalGroup (Unmarked N) (above N))ᵐᵒᵖ →* FreeGroup (Fin (N - 1)) :=
    MonoidHom.mk' (fun γ => V _ _ γ.unop.toPath) fun γ δ => hV.trans _ _
  refine DFunLike.congr_fun
    (FreeGroup.ext_hom (W.comp (FreeGroup.lift _)) (crossWord N) fun j => ?_) w
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, crossWord_of, ← hV.crossing j.2.le,
    ← hV.crossing j.2, ← hV.symm, ← hV.trans]
  rfl

end IsPathValue

/-- **Words that stand for one loop** on the sphere. -/
theorem wordPath_eq_iff (hN : 1 ≤ N) {v w : FreeGroup (Fin N)} : wordPath N v = wordPath N w ↔
    v⁻¹ * w ∈ Subgroup.normalClosure {((List.finRange N).map FreeGroup.of).prod} := by
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  rw [← (hV.bijective _ _).injective.eq_iff, hV.wordPath, hV.wordPath, ← ker_crossWord,
    MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

/-- Every loop on the sphere is given by a word. -/
theorem wordPath_surjective (hN : 1 ≤ N) : Function.Surjective (wordPath N) := fun γ => by
  obtain ⟨V, hV⟩ := exists_isPathValue hN
  obtain ⟨w, hw⟩ := crossWord_surjective N (V _ _ γ)
  exact ⟨w, (hV.bijective _ _).injective ((hV.wordPath w).trans hw)⟩

end DefectTQFT.RTDefect
