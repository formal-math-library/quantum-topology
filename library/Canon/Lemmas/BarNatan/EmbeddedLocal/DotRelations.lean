/-
Relations between surfaces with any number of dots.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.SeveralDots

/-!
# Relations between surfaces with dots

A relation between surfaces with at most one dot holds as well if there are more dots elsewhere:
these are replaced along lines which stay away from the place of the relation.

## Main results

* `RefinedNotions.EmbeddedLocal.dotCls_insert_eq`: a dot moves freely on its component.
* `RefinedNotions.EmbeddedLocal.dotCls_insert`: a dot on the component of `b` is a handle.
* `RefinedNotions.EmbeddedLocal.dotCls_tube_add`: a tube between two sheets, together with a handle on
  the component of `b`, is the sum of two dots, one on each of the sheets.
-/

open Set Function Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U P Q C : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] {L : TubeTheory Ω V}
  {b x y : ℂ × ℝ} {f g : ℂ × ℝ → ℂ × ℝ} {m k n : ℕ}

/-- The sum that replaces a dot is additive. -/
theorem map_expand (η : V →+ V) (f : ℂ × ℝ → ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ)
    (c : Set (ℂ × ℝ) → V) : η (expand f U m c) = expand f U m fun W => η (c W) := by
  simp only [expand_apply, map_add, map_sum, map_sub]

theorem IsDotted.of_insert (h : IsDotted L U (insert x P) (n + 1)) (hx : x ∉ P) :
    IsDotted L U P n where
  isSurface := h.isSurface
  subset := (subset_insert x P).trans h.subset
  finite := h.finite.subset (subset_insert x P)
  ncard_eq := by
    have h1 := h.ncard_eq
    rw [ncard_insert_of_notMem hx (h.finite.subset (subset_insert x P))] at h1
    omega

/-- A surface with dots may be changed where there are no dots. -/
theorem IsDotted.implant_of_disjoint (h : IsDotted L U P n) (hf : IsWindow Ω f)
    (hfU : f ⁻¹' U = planes (m + 1)) (hP : Disjoint P (range f)) {M : Set (ℂ × ℝ)}
    (hM : IsLineModel m M) : IsDotted L (EmbeddedLocal.implant f U M) P n where
  isSurface := hM.isSurface_implant L h.isSurface hf hfU
  subset _ hx :=
    ⟨(mem_implant_of_notMem (disjoint_left.1 hP hx)).2 (h.subset hx).1, (h.subset hx).2⟩
  finite := h.finite
  ncard_eq := h.ncard_eq

theorem IsDotted.insert (h : IsDotted L U P n) (hx : x ∈ U ∩ Ω) (hxP : x ∉ P) :
    IsDotted L U (insert x P) (n + 1) where
  isSurface := h.isSurface
  subset := insert_subset hx h.subset
  finite := h.finite.insert x
  ncard_eq := by rw [ncard_insert_of_notMem hxP h.finite, h.ncard_eq]

/-- The line of a dot is one for other sets of dots that agree near the line. -/
theorem IsDotLine.congr (hg : IsDotLine Ω b U P k g) (h : g ⁻¹' Q = g ⁻¹' P) :
    IsDotLine Ω b U Q k g :=
  ⟨hg.toIsBaseLine, h.trans hg.preimage_dots⟩

theorem preimage_insert_of_notMem (h : x ∉ range g) : g ⁻¹' insert x P = g ⁻¹' P := by
  ext q
  exact or_iff_right fun hq => h ⟨q, hq⟩

/-- **Further dots.**  If there is a dot besides `x`, it has a line that stays away from `x` and
from a given thin closed set. -/
theorem HasLines.exists_further (hL : HasLines L b) (h : IsDotted L U (insert x P) (n + 2))
    (hx : x ∉ P) (hC : IsClosed C) (hCt : IsThin C) (hPC : Disjoint P C) :
    ∃ k g, IsDotLine Ω b U P k g ∧ x ∉ range g ∧ Disjoint (closure (range g)) C := by
  obtain ⟨r, hr⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by
    rw [(h.of_insert hx).ncard_eq]
    omega)
  have hrx : r ≠ x := fun h => hx (h ▸ hr)
  obtain ⟨k, g, hg, -, hgC⟩ := hL.exists_isDotLine (h.of_insert hx) hr (hC.union isClosed_singleton)
    (hCt.union (isThin_of_finite (finite_singleton x)))
    fun h => h.elim (disjoint_left.1 hPC hr) hrx
  exact ⟨k, g, hg, fun h => disjoint_left.1 hgC (subset_closure h) (Or.inr rfl),
    hgC.mono_right subset_union_left⟩

/-- One of the dots besides `x` is replaced. -/
theorem IsExpanded.insert_eq (hE : IsExpanded L b (n + 1)) (h : IsDotted L U (insert x P) (n + 2))
    (hg : IsDotLine Ω b U P k g) (hx : x ∉ range g) : dotCls L b (n + 2) U (insert x P) =
      expand g U k fun W => dotCls L b (n + 1) W (insert x (P \ range g)) := by
  rw [hE h (hg.congr (preimage_insert_of_notMem hx)), insert_sdiff_of_notMem _ hx]

/-- **A dot moves freely** on its component. -/
theorem dotCls_insert_eq (hL : HasLines L b) (hD : HasDot L b) (hb : b ∉ Ω)
    (h : IsDotted L U (insert x P) (n + 1)) (h' : IsDotted L U (insert y P) (n + 1)) (hx : x ∉ P)
    (hy : y ∉ P) (hxy : y ∈ connectedComponentIn U x) :
    dotCls L b (n + 1) U (insert x P) = dotCls L b (n + 1) U (insert y P) := by
  have hE := fun n => (isInvariant_and_isExpanded hL hD hb n).2
  induction n generalizing U P with
  | zero =>
    obtain ⟨m, f, hf, hfx, -⟩ := hL.exists_isDotLine h (mem_insert x P) isClosed_empty
      (isThin_of_finite finite_empty) (notMem_empty x)
    obtain ⟨m', f', hf', hfy, -⟩ := hL.exists_isDotLine h' (mem_insert y P) isClosed_empty
      (isThin_of_finite finite_empty) (notMem_empty y)
    rw [hE 0 h hf, hE 0 h' hf']
    exact hD h.isSurface hf.toIsBaseLine hf'.toIsBaseLine (by rwa [hfx, hfy])
  | succ n ih =>
    obtain ⟨k, g, hg, hxg, hyg⟩ := hL.exists_further h hx isClosed_singleton
      (isThin_of_finite (finite_singleton y)) (disjoint_singleton_right.2 hy)
    have hyg : y ∉ range g := fun h => disjoint_left.1 hyg (subset_closure h) rfl
    rw [(hE (n + 1)).insert_eq h hg hxg, (hE (n + 1)).insert_eq h' hg hyg]
    refine expand_congr fun M hM => ih ?_ ?_ (fun h => hx h.1) (fun h => hy h.1)
      (mem_connectedComponentIn_implant hg.isWindow hg.preimage_eq (fun _ => hM.mem_iff_of_ge) hxg
        hyg hxy)
    · rw [← insert_sdiff_of_notMem _ hxg]
      exact h.implant (hg.congr (preimage_insert_of_notMem hxg)) hM
    · rw [← insert_sdiff_of_notMem _ hyg]
      exact h'.implant (hg.congr (preimage_insert_of_notMem hyg)) hM

variable (L b) in
/-- A dot on the component of `b` is the operator `η`. -/
def HasHandle (η : V →+ V) : Prop :=
  ∀ ⦃U : Set (ℂ × ℝ)⦄ ⦃m : ℕ⦄ ⦃f : ℂ × ℝ → ℂ × ℝ⦄, L.IsSurface U → IsBaseLine Ω b U m f →
    f (lastPoint m) ∈ connectedComponentIn U b → expand f U m L.cls = η (L.cls U)

/-- **A dot on the component of `b`** is a handle. -/
theorem dotCls_insert {η : V →+ V} (hη : HasHandle L b η) (hL : HasLines L b) (hD : HasDot L b)
    (hb : b ∉ Ω) (h : IsDotted L U (insert x P) (n + 1)) (hx : x ∉ P)
    (hxb : x ∈ connectedComponentIn U b) :
    dotCls L b (n + 1) U (insert x P) = η (dotCls L b n U P) := by
  have hE := fun n => (isInvariant_and_isExpanded hL hD hb n).2
  induction n generalizing U P with
  | zero =>
    obtain ⟨m, f, hf, hfx, -⟩ := hL.exists_isDotLine h (mem_insert x P) isClosed_empty
      (isThin_of_finite finite_empty) (notMem_empty x)
    rw [hE 0 h hf]
    exact hη h.isSurface hf.toIsBaseLine (by rwa [hfx])
  | succ n ih =>
    obtain ⟨k, g, hg, hxg, -⟩ := hL.exists_further h hx isClosed_empty
      (isThin_of_finite finite_empty) (disjoint_empty _)
    rw [(hE (n + 1)).insert_eq h hg hxg, hE n (h.of_insert hx) hg, map_expand]
    refine expand_congr fun M hM => ih ?_ (fun h => hx h.1)
      (mem_connectedComponentIn_implant hg.isWindow hg.preimage_eq (fun _ => hM.mem_iff_of_ge)
        (fun h => hb (hg.isWindow.range_subset h)) hxg hxb)
    rw [← insert_sdiff_of_notMem _ hxg]
    exact h.implant (hg.congr (preimage_insert_of_notMem hxg)) hM

variable (L b) in
/-- A tube between two sheets, together with the operator `η`, is the sum of two dots, one on each
of the sheets. -/
def HasTube (η : V →+ V) : Prop :=
  ∀ ⦃U : Set (ℂ × ℝ)⦄ ⦃m m' : ℕ⦄ ⦃e f f' : ℂ × ℝ → ℂ × ℝ⦄, L.IsSurface U → IsWindow Ω e →
    e ⁻¹' U = planes 2 → IsBaseLine Ω b U m f → f (lastPoint m) = e (1, 0) →
      IsBaseLine Ω b U m' f' → f' (lastPoint m') = e (lastPoint 1) →
        L.cls (implant e U (tubedPlanes 2 0)) + η (L.cls U) =
          expand f U m L.cls + expand f' U m' L.cls

/-- **A tube between two sheets**, together with a handle on the component of `b`, is the sum of two
dots, one on each of the sheets. -/
theorem dotCls_tube_add {η : V →+ V} (hη : HasTube L b η) (hL : HasLines L b) (hD : HasDot L b)
    (hb : b ∉ Ω) (h : IsDotted L U P n) {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow Ω e)
    (heU : e ⁻¹' U = planes 2) (hP : Disjoint P (range e)) :
    dotCls L b n (implant e U (tubedPlanes 2 0)) P + η (dotCls L b n U P) =
      dotCls L b (n + 1) U (insert (e (1, 0)) P) +
        dotCls L b (n + 1) U (insert (e (lastPoint 1)) P) := by
  have hE := fun n => (isInvariant_and_isExpanded hL hD hb n).2
  have key : ∀ {U P e n}, IsDotted L U P n → IsWindow Ω e → e ⁻¹' U = planes 2 →
      Disjoint P (range e) → ∀ q ∈ planes 2, IsDotted L U (insert (e q) P) (n + 1) :=
    fun {U P e n} h he heU hP q hq => h.insert ⟨heU.superset hq, he.range_subset ⟨q, rfl⟩⟩
      (disjoint_right.1 hP ⟨q, rfl⟩)
  have h1 : (1, 0) ∈ planes 2 := ⟨0, by simp⟩
  have h2 : lastPoint 1 ∈ planes 2 := ⟨1, by simp [lastPoint]⟩
  induction n generalizing U P e with
  | zero =>
    obtain ⟨m, f, hf, hf1, -⟩ := hL.exists_isDotLine (key h he heU hP _ h1) (mem_insert _ P)
      isClosed_empty (isThin_of_finite finite_empty) (notMem_empty _)
    obtain ⟨m', f', hf', hf2, -⟩ := hL.exists_isDotLine (key h he heU hP _ h2) (mem_insert _ P)
      isClosed_empty (isThin_of_finite finite_empty) (notMem_empty _)
    rw [hE 0 (key h he heU hP _ h1) hf, hE 0 (key h he heU hP _ h2) hf']
    exact hη h.isSurface he heU hf.toIsBaseLine hf1 hf'.toIsBaseLine hf2
  | succ n ih =>
    obtain ⟨R, hR⟩ := exists_thin_lineWindow 1
    have hγ : ContDiff ℝ ∞ fun x : ℝ => e ((x : ℂ), (0 : ℝ)) :=
      he.contDiff.comp (Complex.ofRealCLM.contDiff.prodMk contDiff_const)
    obtain ⟨r, hr⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)
    obtain ⟨k, g, hg, -, hgC⟩ := hL.exists_isDotLine h hr ((isCompact_Icc (a := -R) (b := R)).image
      hγ.continuous).isClosed (isThin_image hγ _) (by
        rintro ⟨x, -, hx⟩
        exact disjoint_left.1 hP hr ⟨_, hx⟩)
    -- the window of the tube is squeezed away from the line of another dot
    obtain ⟨κ, -, hw, hr, hpl, hκ1, hκ2, hM⟩ := hR he heU isClosed_closure.isOpen_compl fun x hx =>
      disjoint_right.1 hgC ⟨x, abs_le.1 hx, rfl⟩
    have hd : Disjoint (range (e ∘ κ)) (range g) :=
      disjoint_left.2 fun x hx hxg => hr hx (subset_closure hxg)
    have hT : IsLineModel 1 (tubedPlanes 2 0) := Or.inl ⟨0, one_pos, rfl⟩
    obtain ⟨Θ, hΘ, hΘT⟩ := hM _ hT
    have hP' : Disjoint P (range (e ∘ κ)) := hP.mono_right (range_comp_subset_range κ e)
    have ha : ∀ q ∈ planes 2, κ q = q → dotCls L b (n + 2) U (insert (e q) P) =
        expand g U k fun W => dotCls L b (n + 1) W (insert ((e ∘ κ) q) (P \ range g)) :=
      fun q hq hκ => by
        rw [(hE (n + 1)).insert_eq (key h he heU hP q hq) hg fun h => disjoint_left.1 hd ⟨q, by
          rw [comp_apply, hκ]⟩ h, comp_apply, hκ]
    rw [(isInvariant_and_isExpanded hL hD hb (n + 1)).1 (h.implant_of_disjoint he heU hP hT)
      (hT.isSurface_implant L h.isSurface hw hpl) (hΘ.mono he.range_subset) hΘT
      (apply_mem_iff_of_disjoint hΘ hP 1),
      hE n (h.implant_of_disjoint hw hpl hP' hT) ⟨hg.toIsBaseLine.implant hw hpl hd hb hT,
        hg.preimage_dots⟩, hE n h hg, map_expand, ha _ h1 hκ1, ha _ h2 hκ2]
    have hT' : (expand g (implant (e ∘ κ) U (tubedPlanes 2 0)) k fun W =>
        dotCls L b n W (P \ range g)) = expand g U k fun W =>
          dotCls L b n (implant (e ∘ κ) W (tubedPlanes 2 0)) (P \ range g) :=
      expand_congr fun M _ => by rw [implant_comm hg.isWindow.injective hw.injective hd.symm]
    rw [hT', ← map_add, ← map_add]
    refine expand_congr fun M hM => ih (h.implant hg hM) hw ?_ (hP'.mono_left sdiff_subset)
    rw [preimage_implant_of_disjoint hd, hpl]

end RefinedNotions.EmbeddedLocal
