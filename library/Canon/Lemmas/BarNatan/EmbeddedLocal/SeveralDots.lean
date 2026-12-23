/-
Surfaces with several dots.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Implants
import Canon.Lemmas.BarNatan.EmbeddedLocal.ThinWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface

/-!
# Several dots

Fix a point `b` that lies on all surfaces of a tube theory.  A dot on a surface stands for a tube
from its place to the component of `b`.  Along a line that crosses other sheets it is replaced by a
sum: a handle on the first plane of the line, a tube between any two neighbouring planes, less a
handle on the first of them.  If for surfaces with one dot this sum does not depend on the line,
then the same is true for surfaces with any number of dots.

## Main definitions

* `RefinedNotions.EmbeddedLocal.expand`: the sum that replaces a dot.
* `RefinedNotions.EmbeddedLocal.dotCls`: the class of a surface with dots.

## Main results

* `RefinedNotions.EmbeddedLocal.isInvariant_and_isExpanded`: the class of a surface with dots respects
  isotopies, and every dot may be replaced along every line.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open ComparisonTheorems.WehrliEmbedded (isWindow_comp)
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U P M N : Set (ℂ × ℝ)} {f g κ : ℂ × ℝ → ℂ × ℝ}

/-- Away from the axis the planes with a tube are the planes. -/
theorem mem_tubedPlanes_iff_of_ge {m i : ℕ} (hi : i + 1 < m) {q : ℂ × ℝ}
    (hq : 1 ≤ q.1.im ^ 2 + q.2 ^ 2) : q ∈ tubedPlanes m i ↔ q ∈ planes m := by
  have h1 : (q.1 - i, q.2) ∈ tube ↔ q.1.re - i = 1 ∨ q.1.re - i = 2 := by
    simpa using mem_tube_of_ge (q := (q.1 - i, q.2)) (by simpa using hq)
  rw [tubedPlanes, mem_ofPred_eq, h1, planes, mem_ofPred_eq]
  constructor
  · rintro (⟨j, -, -, hj⟩ | h | h)
    exacts [⟨j, hj⟩, ⟨⟨i, by omega⟩, by linarith⟩, ⟨⟨i + 1, hi⟩, by push_cast; linarith⟩]
  · rintro ⟨j, hj⟩
    rcases eq_or_ne (j : ℕ) i with h | h
    · exact Or.inr (Or.inl (by rw [hj, h]; ring))
    rcases eq_or_ne (j : ℕ) (i + 1) with h' | h'
    · exact Or.inr (Or.inr (by rw [hj, h']; push_cast; ring))
    · exact Or.inl ⟨j, h, h', hj⟩

/-- Away from the axis the planes with a handle are the planes. -/
theorem mem_handledPlanes_iff_of_ge {m i : ℕ} (hi : i < m) {q : ℂ × ℝ}
    (hq : 1 ≤ q.1.im ^ 2 + q.2 ^ 2) : q ∈ handledPlanes m i ↔ q ∈ planes m := by
  have h1 : toPlane i q ∈ handle ↔ 2 * (q.1.re - (i + 1)) = 0 :=
    isPlaneModel_handle.mem_iff _ fun h => by
      have h2 := (norm_fst_le _).trans (mem_closedBall_zero_iff.1 h)
      have h3 : ‖(toPlane i q).1‖ ^ 2 = (2 * q.1.im) ^ 2 + (2 * q.2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, toPlane]
        ring
      nlinarith [norm_nonneg (toPlane i q).1]
  rw [handledPlanes_eq, mem_union, mem_preimage, h1, planes, mem_ofPred_eq]
  constructor
  · rintro (⟨j, -, hj⟩ | h)
    exacts [⟨j, hj⟩, ⟨⟨i, hi⟩, by linarith⟩]
  · rintro ⟨j, hj⟩
    rcases eq_or_ne (j : ℕ) i with h | h
    exacts [Or.inr (by rw [hj, h]; ring), Or.inl ⟨j, h, hj⟩]

/-- The sets that are put in for a dot. -/
def IsLineModel (m : ℕ) (M : Set (ℂ × ℝ)) : Prop :=
  (∃ i < m, M = tubedPlanes (m + 1) i) ∨ ∃ i ≤ m, M = handledPlanes (m + 1) i

theorem IsLineModel.mem_iff_of_ge {m : ℕ} (h : IsLineModel m M) {q : ℂ × ℝ}
    (hq : 1 ≤ q.1.im ^ 2 + q.2 ^ 2) : q ∈ M ↔ q ∈ planes (m + 1) := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact mem_tubedPlanes_iff_of_ge (by omega) hq
  · exact mem_handledPlanes_iff_of_ge (by omega) hq

theorem IsLineModel.mem_iff_of_notMem {m : ℕ} (h : IsLineModel m M) {q : ℂ × ℝ}
    (hq : q ∉ closedBall (0 : ℂ × ℝ) (m + 3)) : q ∈ M ↔ q ∈ planes (m + 1) := by
  have h1 : ∀ i ≤ m, q ∉ closedBall (0 : ℂ × ℝ) (i + 3) := fun i hi h =>
    hq (closedBall_subset_closedBall (by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi
      linarith) h)
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  exacts [mem_tubedPlanes_iff (by omega) (h1 i hi.le), mem_handledPlanes_iff (by omega) (h1 i hi)]

/-- The point of the axis on the plane `re z = m + 1`. -/
def lastPoint (m : ℕ) : ℂ × ℝ := (((m + 1 : ℝ) : ℂ), 0)

/-- A line window may be replaced by a thin one in the same place. -/
theorem exists_thin_lineWindow (m : ℕ) : ∃ R : ℝ, ∀ {Ω U N : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ},
    IsWindow Ω f → f ⁻¹' U = planes (m + 1) → IsOpen N →
      (∀ x : ℝ, |x| ≤ R → f ((x : ℂ), (0 : ℝ)) ∈ N) → ∃ κ, Injective κ ∧ IsWindow Ω (f ∘ κ) ∧
        range (f ∘ κ) ⊆ N ∧ (f ∘ κ) ⁻¹' U = planes (m + 1) ∧ κ (1, 0) = (1, 0) ∧
          κ (lastPoint m) = lastPoint m ∧ ∀ M, IsLineModel m M →
            IsotopicIn (range f) (implant f U M) (implant (f ∘ κ) U M) := by
  obtain ⟨R, hR⟩ := exists_thin_coordinates (m + 3)
  refine ⟨R, fun {Ω U N f} hf hfU hN hfN => ?_⟩
  have hNo := hN.preimage hf.contDiff.continuous
  obtain ⟨κ, hκ, hκs, hκx, hκM⟩ := hR (f ⁻¹' N) hNo hfN
  have hp : planes (m + 1) = {q : ℂ × ℝ | q.1.re ∈ {s : ℝ | ∃ i : Fin (m + 1), s = i + 1}} := rfl
  have hA : ∀ s ∈ {s : ℝ | ∃ i : Fin (m + 1), s = i + 1}, |s| ≤ m + 3 := by
    rintro _ ⟨i, rfl⟩
    have : (i : ℝ) + 1 ≤ m + 1 := by exact_mod_cast i.2
    rw [abs_of_nonneg (by positivity)]
    linarith
  refine ⟨κ, hκ.injective, isWindow_comp hκ hNo hf.contDiff.contDiffOn hf.injective.injOn
    (fun x _ => hf.bijective_fderiv x) fun q _ => hf.range_subset ⟨q, rfl⟩, ?_, ?_, ?_, ?_,
    fun M hM => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hκ.range_subset ⟨q, rfl⟩
  · rw [preimage_comp, hfU]
    exact Set.ext fun q => exists_congr fun i => hκs q _ (hA _ ⟨i, rfl⟩)
  · simpa using hκx 1 (by rw [abs_one]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  · exact hκx _ (by rw [abs_of_nonneg (by positivity)]; linarith)
  · have h1 := IsotopicIn.implant (U := U) { hf with range_subset := Subset.rfl }
      (hκM _ M hA fun q hq => hM.mem_iff_of_notMem hq)
    rwa [← hp, ← hfU, ← implant_comp hf.injective hκ.injective] at h1

variable {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)

theorem IsLineModel.isSurface_implant {m : ℕ} (h : IsLineModel m M) (hU : L.IsSurface U)
    (hf : IsWindow Ω f) (hfU : f ⁻¹' U = planes (m + 1)) : L.IsSurface (implant f U M) := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  exacts [L.isSurface_implant_tubedPlanes hU hf hfU (by omega),
    L.isSurface_implant_handledPlanes hU hf hfU (by omega)]

/-- The sum of the values `c W` that replaces a dot of the surface `U` on the last plane of the
window `f`. -/
def expand (f : ℂ × ℝ → ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ) : (Set (ℂ × ℝ) → V) →+ V :=
  let ev := Pi.evalAddMonoidHom fun _ : Set (ℂ × ℝ) => V
  ev (implant f U (handledPlanes (m + 1) 0)) + ∑ i ∈ Finset.range m,
    (ev (implant f U (tubedPlanes (m + 1) i)) - ev (implant f U (handledPlanes (m + 1) i)))

theorem expand_apply (f : ℂ × ℝ → ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ) (c : Set (ℂ × ℝ) → V) :
    expand f U m c = c (implant f U (handledPlanes (m + 1) 0)) +
      ∑ i ∈ Finset.range m, (c (implant f U (tubedPlanes (m + 1) i)) -
        c (implant f U (handledPlanes (m + 1) i))) := by
  simp only [expand, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.sub_apply,
    Pi.evalAddMonoidHom_apply]

theorem expand_congr {c c' : Set (ℂ × ℝ) → V} {U' : Set (ℂ × ℝ)} {f' : ℂ × ℝ → ℂ × ℝ} {m : ℕ}
    (h : ∀ M, IsLineModel m M → c (implant f U M) = c' (implant f' U' M)) :
    expand f U m c = expand f' U' m c' := by
  rw [expand_apply, expand_apply, h _ (Or.inr ⟨0, Nat.zero_le m, rfl⟩)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h _ (Or.inl ⟨i, hi, rfl⟩), h _ (Or.inr ⟨i, hi.le, rfl⟩)]

/-- Two dots may be replaced in any order. -/
theorem expand_comm (hf : Injective f) (hg : Injective g) (h : Disjoint (range f) (range g))
    (m k : ℕ) (c : Set (ℂ × ℝ) → V) :
    expand f U m (fun W => expand g W k c) = expand g U k fun W => expand f W m c := by
  have h1 : ∀ N, expand f U m (fun W => c (implant g W N)) = expand f (implant g U N) m c :=
    fun N => expand_congr fun M _ => congrArg c (implant_comm hf hg h)
  have h2 : (fun W => expand g W k c) = (fun W => c (implant g W (handledPlanes (k + 1) 0))) +
      ∑ i ∈ Finset.range k, ((fun W => c (implant g W (tubedPlanes (k + 1) i))) -
        fun W => c (implant g W (handledPlanes (k + 1) i))) := by
    ext W
    simp only [expand_apply, Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
  rw [h2, map_add, map_sum, h1, expand_apply g]
  simp only [map_sub, h1]

/-! ### Lines and dots -/

/-- The window `f` of a line that crosses the surface `U`, with its first plane on the component of
the point `b`. -/
structure IsBaseLine (Ω : Set (ℂ × ℝ)) (b : ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ)
    (f : ℂ × ℝ → ℂ × ℝ) : Prop where
  isWindow : IsWindow Ω f
  preimage_eq : f ⁻¹' U = planes (m + 1)
  base_mem : f (1, 0) ∈ connectedComponentIn U b

/-- The window `f` of a line from the component of the point `b` to one of the dots `P`, which
contains no other dot. -/
structure IsDotLine (Ω : Set (ℂ × ℝ)) (b : ℂ × ℝ) (U P : Set (ℂ × ℝ)) (m : ℕ)
    (f : ℂ × ℝ → ℂ × ℝ) : Prop extends IsBaseLine Ω b U m f where
  preimage_dots : f ⁻¹' P = {lastPoint m}

/-- The class of the surface `U` with the set `P` of `n` dots. -/
def dotCls (b : ℂ × ℝ) : ℕ → Set (ℂ × ℝ) → Set (ℂ × ℝ) → V
  | 0, U, _ => L.cls U
  | n + 1, U, P =>
    open scoped Classical in
    if h : ∃ x : ℕ × (ℂ × ℝ → ℂ × ℝ), IsDotLine Ω b U P x.1 x.2 then
      expand h.choose.2 U h.choose.1 fun W => dotCls b n W (P \ range h.choose.2)
    else 0

/-- A surface with `n` dots. -/
structure IsDotted (U P : Set (ℂ × ℝ)) (n : ℕ) : Prop where
  isSurface : L.IsSurface U
  subset : P ⊆ U ∩ Ω
  finite : P.Finite
  ncard_eq : P.ncard = n

variable {L} {b : ℂ × ℝ} {m m' k n : ℕ} {U' P' C C' : Set (ℂ × ℝ)} {f' : ℂ × ℝ → ℂ × ℝ}

theorem IsBaseLine.implant (hg : IsBaseLine Ω b U k g) (hf : IsWindow Ω f)
    (hfU : f ⁻¹' U = planes (m + 1)) (h : Disjoint (range f) (range g)) (hb : b ∉ Ω)
    (hM : IsLineModel m M) : IsBaseLine Ω b (implant f U M) k g where
  isWindow := hg.isWindow
  preimage_eq := by rw [preimage_implant_of_disjoint h.symm, hg.preimage_eq]
  base_mem := mem_connectedComponentIn_implant hf hfU (fun _ => hM.mem_iff_of_ge)
    (fun h => hb (hf.range_subset h)) (disjoint_right.1 h ⟨_, rfl⟩) hg.base_mem

theorem IsDotLine.apply_mem (hf : IsDotLine Ω b U P m f) : f (lastPoint m) ∈ P :=
  hf.preimage_dots.symm.subset rfl

theorem IsDotLine.eq_of_mem (hf : IsDotLine Ω b U P m f) {x : ℂ × ℝ} (hx : x ∈ P)
    (hxf : x ∈ range f) : x = f (lastPoint m) := by
  obtain ⟨q, rfl⟩ := hxf
  exact congrArg f (hf.preimage_dots.subset hx)

theorem IsDotLine.diff_range (hf : IsDotLine Ω b U P m f) :
    P \ range f = P \ {f (lastPoint m)} := by
  ext x
  rw [Set.mem_sdiff, Set.mem_sdiff, mem_singleton_iff]
  exact and_congr_right fun hx => not_congr ⟨hf.eq_of_mem hx, fun h => h ▸ mem_range_self _⟩

theorem IsDotted.implant (h : IsDotted L U P (n + 1)) (hf : IsDotLine Ω b U P m f)
    (hM : IsLineModel m M) : IsDotted L (implant f U M) (P \ range f) n where
  isSurface := hM.isSurface_implant L h.isSurface hf.isWindow hf.preimage_eq
  subset x hx := ⟨(mem_implant_of_notMem hx.2).2 (h.subset hx.1).1, (h.subset hx.1).2⟩
  finite := h.finite.sdiff
  ncard_eq := by
    rw [hf.diff_range, ncard_sdiff_singleton_of_mem hf.apply_mem, h.ncard_eq, Nat.add_sub_cancel]

variable (L b) in
/-- The classes of surfaces with `n` dots respect isotopies. -/
def IsInvariant (n : ℕ) : Prop :=
  ∀ ⦃U U' P P' : Set (ℂ × ℝ)⦄ ⦃Θ : ℝ → ℂ × ℝ → ℂ × ℝ⦄, IsDotted L U P n → L.IsSurface U' →
    IsSupportedFamily Ω Θ → (∀ x, Θ 1 x ∈ U' ↔ x ∈ U) → (∀ x, Θ 1 x ∈ P' ↔ x ∈ P) →
      dotCls L b n U P = dotCls L b n U' P'

variable (L b) in
/-- Each of `n + 1` dots may be replaced along every line. -/
def IsExpanded (n : ℕ) : Prop :=
  ∀ ⦃U P : Set (ℂ × ℝ)⦄ ⦃m : ℕ⦄ ⦃f : ℂ × ℝ → ℂ × ℝ⦄, IsDotted L U P (n + 1) →
    IsDotLine Ω b U P m f →
      dotCls L b (n + 1) U P = expand f U m fun W => dotCls L b n W (P \ range f)

/-- An isotopy keeps the sets off its support. -/
theorem apply_mem_iff_of_disjoint {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : IsSupportedFamily C Θ)
    (h : Disjoint P C) (t : ℝ) (x : ℂ × ℝ) : Θ t x ∈ P ↔ x ∈ P := by
  by_cases hx : x ∈ C
  · exact iff_of_false (disjoint_right.1 h ((hΘ.mem_iff t x).2 hx)) (disjoint_right.1 h hx)
  · rw [hΘ.eq_of_notMem t hx]

/-- A line may be replaced by a thin one in the same place. -/
theorem exists_thin_line (hn : IsInvariant L b n) (m : ℕ) : ∃ R : ℝ, ∀ {U P N : Set (ℂ × ℝ)}
    {f : ℂ × ℝ → ℂ × ℝ}, IsDotted L U P (n + 1) → IsDotLine Ω b U P m f → IsOpen N →
      (∀ x : ℝ, |x| ≤ R → f ((x : ℂ), (0 : ℝ)) ∈ N) → ∃ f', IsDotLine Ω b U P m f' ∧ range f' ⊆ N ∧
        (expand f U m fun W => dotCls L b n W (P \ range f)) =
          expand f' U m fun W => dotCls L b n W (P \ range f') := by
  obtain ⟨R, hR⟩ := exists_thin_lineWindow m
  refine ⟨R, fun {U P N f} h hf hN hfN => ?_⟩
  obtain ⟨κ, hκ, hw, hr, hpl, h1, hlast, hM⟩ := hR hf.isWindow hf.preimage_eq hN hfN
  have hf' : IsDotLine Ω b U P m (f ∘ κ) := by
    refine ⟨⟨hw, hpl, ?_⟩, ?_⟩
    · rw [comp_apply, h1]
      exact hf.base_mem
    · rw [preimage_comp, hf.preimage_dots]
      ext q
      exact ⟨fun h => hκ (h.trans hlast.symm), fun h => (congrArg κ h).trans hlast⟩
  refine ⟨f ∘ κ, hf', hr, expand_congr fun M hM' => ?_⟩
  obtain ⟨Θ, hΘ, hΘM⟩ := hM M hM'
  refine hn (h.implant hf hM') (hM'.isSurface_implant L h.isSurface hw hpl)
    (hΘ.mono hf.isWindow.range_subset) hΘM fun x => ?_
  rw [hf'.diff_range, comp_apply, hlast, ← hf.diff_range]
  exact apply_mem_iff_of_disjoint hΘ disjoint_sdiff_left 1 x

/-- Two dots with disjoint lines may be replaced in any order. -/
theorem expand_eq_of_disjoint (hn : IsExpanded L b n) (hb : b ∉ Ω) (h : IsDotted L U P (n + 2))
    (hf : IsDotLine Ω b U P m f) (hg : IsDotLine Ω b U P k g) (hfg : Disjoint (range f) (range g)) :
    (expand f U m fun W => dotCls L b (n + 1) W (P \ range f)) =
      expand g U k fun W => dotCls L b (n + 1) W (P \ range g) := by
  have key : ∀ {m k : ℕ} {f g : ℂ × ℝ → ℂ × ℝ}, IsDotLine Ω b U P m f → IsDotLine Ω b U P k g →
      Disjoint (range f) (range g) →
      (expand f U m fun W => dotCls L b (n + 1) W (P \ range f)) =
        expand f U m fun W => expand g W k fun W' => dotCls L b n W' ((P \ range f) \ range g) := by
    refine fun {m k f g} hf hg hfg => expand_congr fun M hM => hn (h.implant hf hM)
      ⟨hg.toIsBaseLine.implant hf.isWindow hf.preimage_eq hfg hb hM, ?_⟩
    rw [← hg.preimage_dots]
    ext q
    exact and_iff_left (disjoint_right.1 hfg ⟨q, rfl⟩)
  rw [key hf hg hfg, key hg hf hfg.symm,
    expand_comm hf.isWindow.injective hg.isWindow.injective hfg, sdiff_sdiff_comm]

/-- A line may be replaced by one to another dot that stays away from a part of its axis. -/
theorem exists_expand_eq (hn : IsInvariant L b (n + 1)) (hn' : IsExpanded L b n) (hb : b ∉ Ω)
    (m : ℕ) : ∃ R : ℝ, ∀ {U P : Set (ℂ × ℝ)} {k : ℕ} {f g : ℂ × ℝ → ℂ × ℝ},
      IsDotted L U P (n + 2) → IsDotLine Ω b U P m f → IsDotLine Ω b U P k g →
        Disjoint (closure (range g)) ((fun x : ℝ => f ((x : ℂ), (0 : ℝ))) '' Icc (-R) R) →
          (expand f U m fun W => dotCls L b (n + 1) W (P \ range f)) =
            expand g U k fun W => dotCls L b (n + 1) W (P \ range g) := by
  obtain ⟨R, hR⟩ := exists_thin_line hn m
  refine ⟨R, fun {U P k f g} h hf hg hfg => ?_⟩
  obtain ⟨f', hf', hr, he⟩ := hR h hf isClosed_closure.isOpen_compl fun x hx =>
    disjoint_right.1 hfg ⟨x, abs_le.1 hx, rfl⟩
  rw [he]
  exact expand_eq_of_disjoint hn' hb h hf' hg
    (disjoint_left.2 fun x hx hxg => hr hx (subset_closure hxg))

/-! ### Lines that avoid curves -/

/-- A set that is covered by countably many smooth curves. -/
def IsThin (C : Set (ℂ × ℝ)) : Prop :=
  ∃ s : Set (ℝ → ℂ × ℝ), s.Countable ∧ (∀ γ ∈ s, ContDiff ℝ ∞ γ) ∧ C ⊆ ⋃ γ ∈ s, range γ

theorem IsThin.union (h : IsThin C) (h' : IsThin C') : IsThin (C ∪ C') := by
  obtain ⟨s, hs, hγ, hC⟩ := h
  obtain ⟨s', hs', hγ', hC'⟩ := h'
  refine ⟨s ∪ s', hs.union hs', fun γ hγs => hγs.elim (hγ γ) (hγ' γ), ?_⟩
  rw [biUnion_union]
  exact union_subset_union hC hC'

theorem isThin_of_finite (h : C.Finite) : IsThin C :=
  ⟨(fun p _ => p) '' C, h.countable.image _, by
    rintro _ ⟨p, -, rfl⟩
    exact contDiff_const, fun p hp => mem_biUnion (mem_image_of_mem _ hp) ⟨0, rfl⟩⟩

theorem isThin_image {γ : ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ γ) (s : Set ℝ) : IsThin (γ '' s) :=
  ⟨{γ}, countable_singleton γ, by simpa using hγ, by simp⟩

variable (L b) in
/-- Each point of a surface is the end of a line that avoids a given thin closed set. -/
def HasLines : Prop :=
  ∀ ⦃U C : Set (ℂ × ℝ)⦄ ⦃r : ℂ × ℝ⦄, L.IsSurface U → r ∈ U ∩ Ω → IsClosed C → IsThin C → r ∉ C →
    ∃ k g, IsBaseLine Ω b U k g ∧ g (lastPoint k) = r ∧ Disjoint (closure (range g)) C

/-- Each dot has a line that avoids a given thin closed set. -/
theorem HasLines.exists_isDotLine (hL : HasLines L b) (h : IsDotted L U P n) {r : ℂ × ℝ}
    (hr : r ∈ P) (hC : IsClosed C) (hCt : IsThin C) (hrC : r ∉ C) :
    ∃ k g, IsDotLine Ω b U P k g ∧ g (lastPoint k) = r ∧ Disjoint (closure (range g)) C := by
  obtain ⟨k, g, hg, hgr, hgC⟩ := hL (C := C ∪ P \ {r}) h.isSurface (h.subset hr)
    (hC.union h.finite.sdiff.isClosed) (hCt.union (isThin_of_finite h.finite.sdiff))
    fun h => h.elim hrC fun h => h.2 rfl
  refine ⟨k, g, ⟨hg, Subset.antisymm (fun q hq => ?_) ?_⟩, hgr, hgC.mono_right subset_union_left⟩
  · by_contra hne
    exact disjoint_left.1 hgC (subset_closure ⟨q, rfl⟩)
      (Or.inr ⟨hq, fun h => hne (hg.isWindow.injective (h.trans hgr.symm))⟩)
  · rintro _ rfl
    rwa [mem_preimage, hgr]

/-! ### The class of a surface with dots -/

/-- **Two or more dots.**  The sum that replaces a dot does not depend on the dot and its line. -/
theorem expand_eq (hL : HasLines L b) (hn : IsInvariant L b (n + 1)) (hn' : IsExpanded L b n)
    (hb : b ∉ Ω) (h : IsDotted L U P (n + 2)) (hf : IsDotLine Ω b U P m f)
    (hf' : IsDotLine Ω b U P m' f') :
    (expand f U m fun W => dotCls L b (n + 1) W (P \ range f)) =
      expand f' U m' fun W => dotCls L b (n + 1) W (P \ range f') := by
  choose R hR using exists_expand_eq (L := L) (b := b) hn hn' hb
  let A : ℕ → (ℂ × ℝ → ℂ × ℝ) → Set (ℂ × ℝ) := fun m f =>
    (fun x : ℝ => f ((x : ℂ), (0 : ℝ))) '' Icc (-R m) (R m)
  have hA : ∀ {m f}, IsDotLine Ω b U P m f → IsClosed (A m f) ∧ IsThin (A m f) := fun {m f} hf => by
    have h1 : ContDiff ℝ ∞ fun x : ℝ => f ((x : ℂ), (0 : ℝ)) :=
      hf.isWindow.contDiff.comp (Complex.ofRealCLM.contDiff.prodMk contDiff_const)
    exact ⟨(isCompact_Icc.image h1.continuous).isClosed, isThin_image h1 _⟩
  have hrA : ∀ {m f r}, IsDotLine Ω b U P m f → r ∈ P → r ≠ f (lastPoint m) → r ∉ A m f := by
    rintro m f _ hf hr hne ⟨x, -, rfl⟩
    exact hne (hf.eq_of_mem hr ⟨_, rfl⟩)
  -- two lines, and a dot at the end of neither of them
  have same : ∀ {r m f m' f'}, r ∈ P → IsDotLine Ω b U P m f → IsDotLine Ω b U P m' f' →
      r ≠ f (lastPoint m) → r ≠ f' (lastPoint m') →
        (expand f U m fun W => dotCls L b (n + 1) W (P \ range f)) =
          expand f' U m' fun W => dotCls L b (n + 1) W (P \ range f') := by
    intro r m f m' f' hr hf hf' hrf hrf'
    obtain ⟨k, g, hg, -, hgC⟩ := hL.exists_isDotLine h hr ((hA hf).1.union (hA hf').1)
      ((hA hf).2.union (hA hf').2) fun h => h.elim (hrA hf hr hrf) (hrA hf' hr hrf')
    rw [hR m h hf hg (hgC.mono_right subset_union_left),
      hR m' h hf' hg (hgC.mono_right subset_union_right)]
  by_cases hpp : f (lastPoint m) = f' (lastPoint m')
  · obtain ⟨r, hr, hne⟩ : ∃ r ∈ P, r ≠ f (lastPoint m) :=
      exists_ne_of_one_lt_ncard (by rw [h.ncard_eq]; omega) _
    exact same hr hf hf' hne (hpp ▸ hne)
  · obtain ⟨k, g, hg, hgp, hgC⟩ := hL.exists_isDotLine h hf'.apply_mem (hA hf).1 (hA hf).2
      (hrA hf hf'.apply_mem (Ne.symm hpp))
    rw [hR m h hf hg hgC]
    exact same hf.apply_mem hg hf' (hgp ▸ hpp) hpp

theorem isExpanded_of_forall_eq (h : ∀ {U P : Set (ℂ × ℝ)} {m m' : ℕ} {f f' : ℂ × ℝ → ℂ × ℝ},
    IsDotted L U P (n + 1) → IsDotLine Ω b U P m f → IsDotLine Ω b U P m' f' →
      (expand f U m fun W => dotCls L b n W (P \ range f)) =
        expand f' U m' fun W => dotCls L b n W (P \ range f')) : IsExpanded L b n := by
  intro U P m f hU hf
  have h1 : ∃ x : ℕ × (ℂ × ℝ → ℂ × ℝ), IsDotLine Ω b U P x.1 x.2 := ⟨(m, f), hf⟩
  rw [dotCls, dif_pos h1]
  exact h hU h1.choose_spec hf

/-- An isotopy carries the lines of a dot to lines of its image. -/
theorem IsDotLine.image (hf : IsDotLine Ω b U P m f) (hΩ : IsOpen Ω) (hb : b ∉ Ω)
    {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : IsSupportedFamily Ω Θ) (hU : ∀ x, Θ 1 x ∈ U' ↔ x ∈ U)
    (hP : ∀ x, Θ 1 x ∈ P' ↔ x ∈ P) : IsDotLine Ω b U' P' m (Θ 1 ∘ f) := by
  refine ⟨⟨isWindow_comp hf.isWindow hΩ (hΘ.contDiff 1).contDiffOn (hΘ.bijective 1).1.injOn
    (fun x _ => hΘ.bijective_fderiv 1 x) (hΘ.mapsTo 1), ?_, ?_⟩, ?_⟩
  · rw [← hf.preimage_eq]
    exact Set.ext fun q => hU (f q)
  · have h1 := (isPreconnected_connectedComponentIn (F := U) (x := b)).image (Θ 1)
      (hΘ.contDiff 1).continuous.continuousOn
    have h2 : b ∈ U := by
      by_contra hbU
      exact (connectedComponentIn_eq_empty hbU).subset hf.base_mem
    refine h1.subset_connectedComponentIn
      ⟨b, mem_connectedComponentIn h2, hΘ.eq_of_notMem 1 hb⟩ ?_ (mem_image_of_mem _ hf.base_mem)
    rintro _ ⟨x, hx, rfl⟩
    exact (hU x).2 (connectedComponentIn_subset _ _ hx)
  · rw [← hf.preimage_dots]
    exact Set.ext fun q => hP (f q)

theorem IsExpanded.isInvariant (hn : IsExpanded L b n) (hn' : IsInvariant L b n)
    (hL : HasLines L b) (hb : b ∉ Ω) : IsInvariant L b (n + 1) := by
  intro U U' P P' Θ h hU' hΘ hΘU hΘP
  have hi := (hΘ.bijective 1).1
  have hs : ∀ {A A' : Set (ℂ × ℝ)}, (∀ x, Θ 1 x ∈ A' ↔ x ∈ A) → A' = Θ 1 '' A := by
    intro A A' hA
    ext x
    obtain ⟨x, rfl⟩ := (hΘ.bijective 1).2 x
    rw [hA, hi.mem_set_image]
  have h' : IsDotted L U' P' (n + 1) := by
    refine ⟨hU', ?_, hs hΘP ▸ h.finite.image _, ?_⟩
    · rw [hs hΘP]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hΘU x).2 (h.subset hx).1, hΘ.mapsTo 1 (h.subset hx).2⟩
    · rw [hs hΘP, ncard_image_of_injective _ hi, h.ncard_eq]
  obtain ⟨p, hp⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)
  obtain ⟨m, f, hf, -⟩ := hL.exists_isDotLine h hp isClosed_empty (isThin_of_finite finite_empty)
    (notMem_empty p)
  have hg := hf.image L.isOpen hb hΘ hΘU hΘP
  rw [hn h hf, hn h' hg]
  refine expand_congr fun M hM => hn' (h.implant hf hM)
    (hM.isSurface_implant L hU' hg.isWindow hg.preimage_eq) hΘ (fun x => ?_) fun x => ?_
  · rw [hs hΘU, ← image_implant hi, hi.mem_set_image]
  · rw [Set.mem_sdiff, Set.mem_sdiff, hΘP, range_comp, hi.mem_set_image]

variable (L b) in
/-- The class of a surface with one dot depends neither on the line nor on the place of the dot on
its component. -/
def HasDot : Prop :=
  ∀ ⦃U : Set (ℂ × ℝ)⦄ ⦃m m' : ℕ⦄ ⦃f f' : ℂ × ℝ → ℂ × ℝ⦄, L.IsSurface U → IsBaseLine Ω b U m f →
    IsBaseLine Ω b U m' f' → f' (lastPoint m') ∈ connectedComponentIn U (f (lastPoint m)) →
      expand f U m L.cls = expand f' U m' L.cls

/-- **Several dots.**  If the class of a surface with one dot does not depend on the line, then the
class of a surface with any number of dots respects isotopies, and each dot may be replaced along
every line. -/
theorem isInvariant_and_isExpanded (hL : HasLines L b) (hD : HasDot L b) (hb : b ∉ Ω) (n : ℕ) :
    IsInvariant L b n ∧ IsExpanded L b n := by
  induction n with
  | zero =>
    refine ⟨fun {U U' P P' Θ} h hU' hΘ hΘU _ => L.cls_eq_of_isotopicIn h.isSurface hU' ⟨Θ, hΘ, hΘU⟩,
      isExpanded_of_forall_eq (n := 0) fun {U P m m' f f'} h hf hf' =>
        hD h.isSurface hf.toIsBaseLine hf'.toIsBaseLine ?_⟩
    obtain ⟨p, rfl⟩ := ncard_eq_one.1 h.ncard_eq
    rw [show f _ = p from hf.apply_mem, show f' _ = p from hf'.apply_mem]
    exact mem_connectedComponentIn (h.subset rfl).1
  | succ n ih =>
    have h1 := IsExpanded.isInvariant ih.2 ih.1 hL hb
    exact ⟨h1, isExpanded_of_forall_eq fun h hf hf' => expand_eq hL h1 ih.2 hb h hf hf'⟩

end RefinedNotions.EmbeddedLocal
