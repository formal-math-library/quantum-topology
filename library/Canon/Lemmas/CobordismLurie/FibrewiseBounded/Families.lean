import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Bordism.Higher.VerticalSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families that are bounded in one sense or not in another

Families in `ℝ × ℝ^d` over an extended simplex that separate the meanings of boundedness and
properness for families of bordisms.  Most are cut out over the boxes by an equation
`v h(t, s) = g(t, s)` with `h` zero-free there, and so are graphs over the boxes.

* `FamilyExamples.levelFamily I h g`: that family, with its submersivity, closedness and
  properness.
* `FamilyExamples.slide I c`: the boxes at the height `s_0 + c` over the point `s`: each member
  lies at one height, and the heights have no common bound once `l ≥ 1`; framed by
  `FamilyExamples.slideTriv`.
* `FamilyExamples.pole`: the curves `v (1 - t) = s_0 s_1` over `0 < t < 1`: the members over the
  two vertices lie at height `0`, the one over the midpoint runs off to infinity.
* `FamilyExamples.outerPole`: the curves `v (1 - t) = ψ(-s_0)`, `ψ` smooth and zero exactly on
  `(-∞, 0]`: the members over the standard simplex lie at height `0`, one outside it runs off to
  infinity.
* `FamilyExamples.spike`: the curves `v ((1 - t)^2 + s_0^2) = s_0`: each member is bounded, and
  those over the standard simplex have no common bound.
* `FamilyExamples.hyperbola`: the points `v s_0 = 1` over the extended `1`-simplex: closed, with
  at most one point in each member, but not proper.
-/

open HigherBord
open scoped ContDiff

namespace CobordismLurie.FamilyExamples

variable {d l : ℕ} {k : Fin d → ℕ}

/-- Submersivity read off from a smooth equation and its derivatives along lines. -/
theorem isSubmersiveOnAt_of_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c n : ℕ} (hn : c + n = Module.finrank ℝ E) {M : Set E} {x : E} {U : Set E} (hU : IsOpen U)
    (hxU : x ∈ U) {F : E → Fin c → ℝ} (hF : ContDiff ℝ ∞ F) (hM : M ∩ U = F ⁻¹' {0} ∩ U)
    (hxM : x ∈ M) (D : E → Fin c → ℝ) (hFD : ∀ e, fderiv ℝ F x e = D e)
    (hsurj : Function.Surjective D) {G : Type*} [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G)
    (T : Submodule ℝ G) (hmaps : ∀ e, D e = 0 → p e ∈ T)
    (hT : ∀ w ∈ T, ∃ e, D e = 0 ∧ p e = w) : IsSubmersiveOnAt n M p T x := by
  refine ⟨hxM, c, F, hn, ⟨hF, fun y => ?_, U, hU, hxU, hM⟩,
    fun e he => hmaps e (by rw [← hFD]; exact he), fun w hw => ?_⟩
  · obtain ⟨e, he⟩ := hsurj y
    exact ⟨e, by rw [hFD]; exact he⟩
  · obtain ⟨e, he, hpe⟩ := hT w hw
    exact ⟨e, by rw [hFD]; exact he, hpe⟩

/-- Over the boxes of `I`, the solutions `(v, t, s)` of `v h(t, s) = g(t, s)`. -/
def levelFamily (I : ∀ i : Fin d, IntSimplex (k i) l)
    (h g : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) : Set (Total 1 d l) :=
  {x | x.2 ∈ boxFamily I ∧ x.1 0 * h (x.2.1, x.2.2.1) = g (x.2.1, x.2.2.1)}

/-- The two functions that cut out the solutions. -/
def levelEquation (h g : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (e : Ambient 1 d l) : Fin 2 → ℝ :=
  ![e.1 0 * h e.2 - g e.2, (∑ i, e.2.2 i) - 1]

variable {h g : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- The two functions are smooth. -/
theorem contDiff_levelEquation (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (levelEquation h g) := by
  have hh' : ContDiff ℝ ∞ fun e : Ambient 1 d l => h e.2 := hh.comp contDiff_snd
  have hg' : ContDiff ℝ ∞ fun e : Ambient 1 d l => g e.2 := hg.comp contDiff_snd
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [levelEquation] <;> fun_prop

/-- The derivative of the two functions. -/
theorem fderiv_levelEquation (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (x e : Ambient 1 d l) :
    fderiv ℝ (levelEquation h g) x e =
      ![e.1 0 * h x.2 + x.1 0 * fderiv ℝ h x.2 e.2 - fderiv ℝ g x.2 e.2, ∑ i, e.2.2 i] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_levelEquation hh hg).differentiable (by simp) x) fun i => ?_
  have hline : HasDerivAt (fun τ : ℝ => x.2 + τ • e.2) e.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e.2).const_add x.2
  have hh0 := ((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  have hg0 := ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  have ha := ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  fin_cases i
  · simpa [levelEquation, Function.comp_def, Pi.mul_def, Pi.sub_def] using
      (ha.mul hh0).sub hg0
  · have hs : HasDerivAt (fun τ : ℝ => ∑ i, (x.2.2 i + τ * e.2.2 i)) (∑ i, e.2.2 i) 0 :=
      HasDerivAt.fun_sum fun i _ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 i)).const_add (x.2.2 i)
    simpa [levelEquation] using hs.sub_const 1

variable {I : ∀ i : Fin d, IntSimplex (k i) l}

/-- Over an open set cutting out the boxes the family is the zero set of the two functions. -/
theorem image_levelFamily_inter {W : Set (Ambient 1 d l)}
    (hW : ∀ x : Total 1 d l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I) :
    Total.toAmbient '' levelFamily I h g ∩ W = levelEquation h g ⁻¹' {0} ∩ W := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine and_congr_left fun heW => ⟨?_, fun hF => ?_⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    funext i
    fin_cases i <;> simp [levelEquation, Total.toAmbient, hx, x.2.2.2]
  · have h0 := congrFun hF 0
    have h1 := congrFun hF 1
    simp [levelEquation, sub_eq_zero] at h0 h1
    exact ⟨(e.1, e.2.1, ⟨e.2.2, h1⟩), ⟨(hW _).1 heW, h0⟩, rfl⟩

/-- A family with `h` zero-free on the boxes is submersed along every linear map that keeps
some of the box coordinates and the simplex coordinates. -/
theorem levelFamily_submersed (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ q ∈ boxFamily I, h (q.1, q.2.1) ≠ 0) {x : Total 1 d l} (hx : x ∈ levelFamily I h g)
    {G : Type*} [AddCommGroup G] [Module ℝ G] (p : Ambient 1 d l →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hmaps : ∀ e : Ambient 1 d l, ∑ i, e.2.2 i = 0 → p e ∈ T)
    (hT : ∀ w ∈ T, ∃ u : (Fin d → ℝ) × (Fin (l + 1) → ℝ),
      ∑ i, u.2 i = 0 ∧ ∀ v, p (v, u) = w) :
    IsSubmersiveOnAt (d + l) (Total.toAmbient '' levelFamily I h g) p T x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  have h0 : h x.toAmbient.2 ≠ 0 := hne x.2 hx.1
  refine isSubmersiveOnAt_of_equation (by rw [finrank_coords]; omega) hWo ((hW x).2 hx.1)
    (contDiff_levelEquation hh hg) (image_levelFamily_inter hW) ⟨x, hx, rfl⟩ _
    (fderiv_levelEquation hh hg x.toAmbient) (fun y => ?_) p T
    (fun e he => hmaps e (congrFun he 1)) fun w hw => ?_
  · let u : (Fin d → ℝ) × (Fin (l + 1) → ℝ) := (0, Pi.single 0 (y 1))
    refine ⟨(fun _ => (y 0 - x.toAmbient.1 0 * fderiv ℝ h x.toAmbient.2 u +
      fderiv ℝ g x.toAmbient.2 u) / h x.toAmbient.2, u), ?_⟩
    funext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp [u]
  · obtain ⟨u, hu, hp⟩ := hT w hw
    refine ⟨(fun _ => (fderiv ℝ g x.toAmbient.2 u - x.toAmbient.1 0 *
      fderiv ℝ h x.toAmbient.2 u) / h x.toAmbient.2, u), ?_, hp _⟩
    funext i
    fin_cases i
    · simp
      field_simp
      ring
    · simpa using hu

/-- Such a family is submersed onto the extended simplex. -/
theorem levelFamily_submersion (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ q ∈ boxFamily I, h (q.1, q.2.1) ≠ 0) {x : Total 1 d l}
    (hx : x ∈ levelFamily I h g) :
    IsSubmersiveOnAt (d + l) (Total.toAmbient '' levelFamily I h g) (simplexProj 1 d l)
      (simplexDirection l) x.toAmbient :=
  levelFamily_submersed hh hg hne hx _ _ (fun _ he => (mem_simplexDirection _).2 he)
    fun w hw => ⟨(0, w), (mem_simplexDirection w).1 hw, fun _ => rfl⟩

/-- Such a family is submersed onto the later box coordinates and the extended simplex. -/
theorem levelFamily_cut_submersive (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ q ∈ boxFamily I, h (q.1, q.2.1) ≠ 0) (i : Fin d) {x : Total 1 d l}
    (hx : x ∈ levelFamily I h g) :
    IsSubmersiveOnAt (d + l) (Total.toAmbient '' levelFamily I h g) (cutProj 1 d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  refine levelFamily_submersed hh hg hne hx _ _
    (fun _ he => ⟨trivial, (mem_simplexDirection _).2 he⟩) fun w hw => ?_
  refine ⟨(fun j => if hj : i ≤ j then w.1 ⟨j, hj⟩ else 0, w.2),
    (mem_simplexDirection w.2).1 hw.2, fun v => Prod.ext (funext fun j => ?_) rfl⟩
  show (if hj : i ≤ j.1 then w.1 ⟨j.1, hj⟩ else 0) = w.1 j
  rw [dif_pos j.2]

/-- The coordinates of a point of the boxes are continuous in the point. -/
theorem continuous_coord :
    Continuous fun q : (Fin d → ℝ) × ExtSimplex l => (q.1, q.2.1) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- Such a family is closed in `ℝ` times the boxes. -/
theorem levelFamily_isClosed (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g) (x : Total 1 d l)
    (hx : x ∈ closure (levelFamily I h g)) (hbox : x.2 ∈ boxFamily I) : x ∈ levelFamily I h g := by
  refine ⟨hbox, ?_⟩
  have hcl : IsClosed {y : Total 1 d l | y.1 0 * h (y.2.1, y.2.2.1) = g (y.2.1, y.2.2.1)} :=
    isClosed_eq (((continuous_apply (0 : Fin 1)).comp continuous_fst).mul
      (hh.continuous.comp (continuous_coord.comp continuous_snd)))
      (hg.continuous.comp (continuous_coord.comp continuous_snd))
  exact closure_minimal (fun y hy => hy.2) hcl hx

/-- Such a family is proper over the boxes. -/
theorem levelFamily_proper (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ q ∈ boxFamily I, h (q.1, q.2.1) ≠ 0) (K : Set ((Fin d → ℝ) × ExtSimplex l))
    (hK : K ⊆ boxFamily I) (hKc : IsCompact K) :
    IsCompact (levelFamily I h g ∩ Prod.snd ⁻¹' K) := by
  let φ : (Fin d → ℝ) × ExtSimplex l → Total 1 d l :=
    fun q => ((fun _ => g (q.1, q.2.1) / h (q.1, q.2.1)), q)
  have hφ : ContinuousOn φ K :=
    (continuousOn_pi.2 fun _ => (hg.continuous.comp continuous_coord).continuousOn.div
      (hh.continuous.comp continuous_coord).continuousOn fun q hq => hne q (hK hq)).prodMk
      continuousOn_id
  have himg : levelFamily I h g ∩ Prod.snd ⁻¹' K = φ '' K := by
    ext x
    constructor
    · rintro ⟨hx, hxK⟩
      refine ⟨x.2, hxK, Prod.ext (funext fun i => ?_) rfl⟩
      rw [Fin.fin_one_eq_zero i]
      exact (eq_div_iff (hne _ hx.1)).2 hx.2 |>.symm
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨hK hq, div_mul_cancel₀ _ (hne _ (hK hq))⟩, hq⟩
  rw [himg]
  exact hKc.image_of_continuousOn hφ

/-- The boxes of `I`, lifted to the height `s_0 + c` over the point `s`. -/
def slide (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) : Set (Total 1 d l) :=
  levelFamily I (fun _ => 1) fun q => q.2 0 + c

/-- The height of a sliding family is smooth. -/
theorem contDiff_slideHeight (c : ℝ) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => q.2 0 + c :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).add contDiff_const

/-- The height of a point of a sliding family. -/
theorem height_of_mem_slide {c : ℝ} {x : Total 1 d l} (hx : x ∈ slide I c) :
    x.1 0 = x.2.2.1 0 + c := by
  simpa using hx.2

/-- A sliding family is submersed onto the extended simplex. -/
theorem slide_submersion (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) {x : Total 1 d l}
    (hx : x ∈ slide I c) :
    IsSubmersiveOnAt (d + l) (Total.toAmbient '' slide I c) (simplexProj 1 d l)
      (simplexDirection l) x.toAmbient :=
  levelFamily_submersion contDiff_const (contDiff_slideHeight c) (fun _ _ => one_ne_zero) hx

/-- A sliding family is submersed onto the later box coordinates and the extended simplex. -/
theorem slide_cut_submersive (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) (i : Fin d)
    {x : Total 1 d l} (hx : x ∈ slide I c) :
    IsSubmersiveOnAt (d + l) (Total.toAmbient '' slide I c) (cutProj 1 d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient :=
  levelFamily_cut_submersive contDiff_const (contDiff_slideHeight c) (fun _ _ => one_ne_zero) i hx

/-- A sliding family is closed in `ℝ` times the boxes. -/
theorem slide_isClosed (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) (x : Total 1 d l)
    (hx : x ∈ closure (slide I c)) (hbox : x.2 ∈ boxFamily I) : x ∈ slide I c :=
  levelFamily_isClosed contDiff_const (contDiff_slideHeight c) x hx hbox

/-- A sliding family is proper over the boxes. -/
theorem slide_proper (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ)
    (K : Set ((Fin d → ℝ) × ExtSimplex l)) (hK : K ⊆ boxFamily I) (hKc : IsCompact K) :
    IsCompact (slide I c ∩ Prod.snd ⁻¹' K) :=
  levelFamily_proper contDiff_const (contDiff_slideHeight c) (fun _ _ => one_ne_zero) K hK hKc

/-- Each member of a sliding family lies at one height. -/
theorem slide_isBounded_fibre (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) (s : ExtSimplex l) :
    Bornology.IsBounded (Prod.fst '' {x : Total 1 d l | x ∈ slide I c ∧ x.2.2 = s}) := by
  refine (Set.finite_singleton (fun _ : Fin 1 => s.1 0 + c)).isBounded.subset ?_
  rintro v ⟨x, ⟨hx, rfl⟩, rfl⟩
  exact funext fun i => by rw [Fin.fin_one_eq_zero i]; exact height_of_mem_slide hx

/-- The middle of every box belongs to a sliding family. -/
theorem mid_mem_slide (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) (s : ExtSimplex l) :
    (((fun _ => s.1 0 + c), (fun i => ((I i).a 0 s + (I i).b (Fin.last (k i)) s) / 2), s) :
      Total 1 d l) ∈ slide I c := by
  refine ⟨fun i => ?_, mul_one _⟩
  have h := lt_of_lt_of_le ((I i).lt 0 s) ((I i).b_mono 0 (Fin.last (k i)) (Fin.zero_le _) s)
  show (I i).a 0 s < ((I i).a 0 s + (I i).b (Fin.last (k i)) s) / 2 ∧
    ((I i).a 0 s + (I i).b (Fin.last (k i)) s) / 2 < (I i).b (Fin.last (k i)) s
  constructor <;> linarith

/-- Over the extended `1`-simplex the heights of a sliding family have no common bound. -/
theorem not_isBounded_slide {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) 1) (c : ℝ) :
    ¬ Bornology.IsBounded (Prod.fst '' slide I c) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  let s : ExtSimplex 1 := ⟨![C + 1 - c, 1 - (C + 1 - c)], by simp⟩
  have h2 := (norm_le_pi_norm (fun _ : Fin 1 => s.1 0 + c) 0).trans
    (hC _ ⟨_, mid_mem_slide I c s, rfl⟩)
  have h3 : s.1 0 + c = C + 1 := by simp [s]
  rw [h3, Real.norm_eq_abs] at h2
  linarith [le_abs_self (C + 1)]

/-- Two sliding families at different heights are disjoint. -/
theorem disjoint_slide (I : ∀ i : Fin d, IntSimplex (k i) l) {c c' : ℝ} (h : c ≠ c') :
    Disjoint (slide I c) (slide I c') :=
  Set.disjoint_left.2 fun x hx hx' =>
    h (by linarith [height_of_mem_slide hx, height_of_mem_slide hx'])

/-- The vertical vectors of a sliding family are those without component in `ℝ`. -/
theorem mem_verticalSpace_slide (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ) {x : Total 1 d l}
    (hx : x ∈ slide I c) (u : (Fin 1 → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (slide I c) x ↔ u.1 0 = 0 := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  have hD : ∀ q v : (Fin d → ℝ) × (Fin (l + 1) → ℝ),
      fderiv ℝ (fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => q.2 0) q v = v.2 0 := by
    intro q v
    exact congrArg (fun f => f v) ((ContinuousLinearMap.proj (0 : Fin (l + 1))).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)) :
        (Fin d → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ).fderiv
  have hF : IsLocalEquation (Total.toAmbient '' slide I c) x.toAmbient
      (levelEquation (fun _ => 1) fun q => q.2 0 + c) := by
    refine ⟨contDiff_levelEquation contDiff_const (contDiff_slideHeight c), fun y =>
      ⟨(fun _ => y 0 + y 1, 0, Pi.single 0 (y 1)), ?_⟩, W, hWo, (hW x).2 hx.1,
      image_levelFamily_inter hW⟩
    rw [fderiv_levelEquation contDiff_const (contDiff_slideHeight c)]
    funext i
    fin_cases i <;> simp [hD]
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace (Total.toAmbient '' slide I c)
    x.toAmbient ↔ _
  rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_levelEquation contDiff_const (contDiff_slideHeight c)]
  constructor
  · intro h
    simpa [hD] using congrFun h 0
  · intro h
    funext i
    fin_cases i <;> simp [hD, h]

/-- The framing of a sliding family by the box coordinates. -/
noncomputable def slideTriv (I : ∀ i : Fin d, IntSimplex (k i) l) (c : ℝ)
    (x : Total 1 d l) (hx : x ∈ slide I c) :
    verticalSpace (slide I c) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofBijective
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((LinearMap.snd ℝ (Fin 1 → ℝ) (Fin d → ℝ)).comp (verticalSpace (slide I c) x).subtype))
    ⟨fun u v h => by
      have h2 : u.1.2 = v.1.2 := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective h
      refine Subtype.ext (Prod.ext (funext fun i => ?_) h2)
      rw [Fin.fin_one_eq_zero i, (mem_verticalSpace_slide I c hx u.1).1 u.2,
        (mem_verticalSpace_slide I c hx v.1).1 v.2],
    fun w => ⟨⟨(0, w.ofLp), (mem_verticalSpace_slide I c hx _).2 rfl⟩, rfl⟩⟩

/-- One interval `(0, 1)` in one direction, constant over the extended `1`-simplex. -/
def unitBox : ∀ _ : Fin 1, IntSimplex 0 1 := fun _ => IntSimplex.const 0 1 0 1 one_pos

/-- The curves `v (1 - t) = s_0 s_1` over `0 < t < 1`. -/
def pole : Set (Total 1 1 1) :=
  levelFamily unitBox (fun q => 1 - q.1 0) fun q => q.2 0 * q.2 1

/-- The curves `v (1 - t) = ψ(-s_0)` over `0 < t < 1`, where `ψ` is Mathlib's smooth transition
from `0` to `1`. -/
noncomputable def outerPole : Set (Total 1 1 1) :=
  levelFamily unitBox (fun q => 1 - q.1 0) fun q => Real.smoothTransition (-q.2 0)

/-- The curves `v ((1 - t)^2 + s_0^2) = s_0` over `0 < t < 1`. -/
def spike : Set (Total 1 1 1) :=
  levelFamily unitBox (fun q => (1 - q.1 0) ^ 2 + q.2 0 ^ 2) fun q => q.2 0

/-- The denominator `1 - t` is smooth. -/
theorem contDiff_poleDenominator :
    ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) => 1 - q.1 0 :=
  contDiff_const.sub ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)

/-- The denominator `1 - t` has no zero over the boxes. -/
theorem poleDenominator_ne_zero (q : (Fin 1 → ℝ) × ExtSimplex 1) (hq : q ∈ boxFamily unitBox) :
    1 - q.1 0 ≠ 0 :=
  (sub_pos.2 (hq 0).2).ne'

/-- The height `s_0 s_1` is smooth. -/
theorem contDiff_poleHeight :
    ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) => q.2 0 * q.2 1 :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)

/-- The height `ψ(-s_0)` is smooth. -/
theorem contDiff_outerPoleHeight :
    ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) => Real.smoothTransition (-q.2 0) :=
  Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).neg

/-- The denominator `(1 - t)^2 + s_0^2` is smooth. -/
theorem contDiff_spikeDenominator :
    ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) => (1 - q.1 0) ^ 2 + q.2 0 ^ 2 :=
  (contDiff_poleDenominator.pow 2).add (((contDiff_apply ℝ ℝ 0).comp contDiff_snd).pow 2)

/-- The height `s_0` is smooth. -/
theorem contDiff_spikeHeight :
    ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) => q.2 0 :=
  (contDiff_apply ℝ ℝ 0).comp contDiff_snd

/-- The denominator `(1 - t)^2 + s_0^2` has no zero over the boxes. -/
theorem spikeDenominator_ne_zero (q : (Fin 1 → ℝ) × ExtSimplex 1) (hq : q ∈ boxFamily unitBox) :
    (1 - q.1 0) ^ 2 + q.2.1 0 ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (pow_pos (sub_pos.2 (hq 0).2) 2) (sq_nonneg _)).ne'

/-- The members over the two vertices lie at height `0`. -/
theorem pole_isBounded_vertex (i : Fin 2) :
    Bornology.IsBounded
      (Prod.fst '' {x : Total 1 1 1 | x ∈ pole ∧ x.2.2 = ExtSimplex.vertex i}) := by
  refine (Set.finite_singleton (0 : Fin 1 → ℝ)).isBounded.subset ?_
  rintro v ⟨x, ⟨⟨hbox, hx⟩, hs⟩, rfl⟩
  refine funext fun j => ?_
  rw [Fin.fin_one_eq_zero j]
  have h0 : x.2.2.1 0 * x.2.2.1 1 = 0 := by
    rw [hs]
    fin_cases i <;> simp [ExtSimplex.vertex]
  exact (mul_eq_zero.1 (hx.trans h0)).resolve_right (poleDenominator_ne_zero _ hbox)

/-- The members over the standard simplex lie at height `0`. -/
theorem outerPole_isBounded_standard (s : ExtSimplex 1) (hs : ∀ i, 0 ≤ s.1 i) :
    Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ outerPole ∧ x.2.2 = s}) := by
  refine (Set.finite_singleton (0 : Fin 1 → ℝ)).isBounded.subset ?_
  rintro v ⟨x, ⟨⟨hbox, hx⟩, rfl⟩, rfl⟩
  refine funext fun j => ?_
  rw [Fin.fin_one_eq_zero j]
  exact (mul_eq_zero.1 (hx.trans (Real.smoothTransition.zero_of_nonpos
    (neg_nonpos.2 (hs 0))))).resolve_right (poleDenominator_ne_zero _ hbox)

/-- A member on which `v (1 - t)` is one positive constant is unbounded. -/
theorem not_isBounded_of_pole {M : Set (Total 1 1 1)} {s : ExtSimplex 1} {a : ℝ} (ha : 0 < a)
    (hM : ∀ v t : ℝ, 0 < t → t < 1 → v * (1 - t) = a →
      (((fun _ => v), (fun _ => t), s) : Total 1 1 1) ∈ M) :
    ¬ Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ M ∧ x.2.2 = s}) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  have hD : 0 < max C a + a + 1 := by linarith [le_max_right C a]
  have hlt : a / (max C a + a + 1) < 1 := (div_lt_one hD).2 (by linarith [le_max_right C a])
  have hmem := hM (max C a + a + 1) (1 - a / (max C a + a + 1)) (by linarith)
    (by linarith [div_pos ha hD]) (by rw [sub_sub_cancel]; exact mul_div_cancel₀ a hD.ne')
  have h1 := (norm_le_pi_norm (fun _ : Fin 1 => max C a + a + 1) 0).trans
    (hC _ ⟨_, ⟨hmem, rfl⟩, rfl⟩)
  rw [Real.norm_eq_abs, abs_of_pos hD] at h1
  linarith [le_max_left C a]

/-- The member over the midpoint of the simplex is unbounded. -/
theorem not_isBounded_pole_fibre :
    ¬ ∀ s : ExtSimplex 1,
      Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ pole ∧ x.2.2 = s}) := fun h =>
  not_isBounded_of_pole (s := ⟨![1 / 2, 1 / 2], by rw [Fin.sum_univ_two]; norm_num⟩)
    (a := (1 / 2) * (1 / 2)) (by norm_num)
    (fun v t h0 h1 hv => show _ ∧ _ from ⟨fun _ => ⟨h0, h1⟩, hv⟩) (h _)

/-- The member over the point `(-1, 2)`, outside the standard simplex, is unbounded. -/
theorem not_isBounded_outerPole_fibre :
    ¬ ∀ s : ExtSimplex 1,
      Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ outerPole ∧ x.2.2 = s}) := fun h =>
  not_isBounded_of_pole (s := ⟨![-1, 2], by rw [Fin.sum_univ_two]; norm_num⟩) one_pos
    (fun v t h0 h1 hv => show _ ∧ _ from ⟨fun _ => ⟨h0, h1⟩, hv.trans
      (Real.smoothTransition.one_of_one_le (by norm_num)).symm⟩) (h _)

/-- Each member of the spike is bounded: it lies at height `0` over `s_0 = 0` and within
`1 / |s_0|` elsewhere. -/
theorem spike_isBounded_fibre (s : ExtSimplex 1) :
    Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ spike ∧ x.2.2 = s}) := by
  refine isBounded_iff_forall_norm_le.2 ⟨1 / |s.1 0|, ?_⟩
  rintro v ⟨x, ⟨⟨hbox, hx⟩, rfl⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Fin.fin_one_eq_zero j, Real.norm_eq_abs]
  have hx' : x.1 0 * ((1 - x.2.1 0) ^ 2 + x.2.2.1 0 ^ 2) = x.2.2.1 0 := hx
  rcases eq_or_ne (x.2.2.1 0) 0 with h0 | h0
  · rw [(mul_eq_zero.1 (hx'.trans h0)).resolve_right (spikeDenominator_ne_zero _ hbox), h0]
    simp
  · have habs : |x.1 0| * ((1 - x.2.1 0) ^ 2 + x.2.2.1 0 ^ 2) = |x.2.2.1 0| := by
      calc _ = |x.1 0 * ((1 - x.2.1 0) ^ 2 + x.2.2.1 0 ^ 2)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
              (1 - x.2.1 0) ^ 2 + x.2.2.1 0 ^ 2)]
        _ = _ := congrArg abs hx'
    rw [le_div_iff₀ (abs_pos.2 h0)]
    nlinarith [sq_abs (x.2.2.1 0), abs_pos.2 h0, abs_nonneg (x.1 0), sq_nonneg (1 - x.2.1 0)]

/-- The members of the spike over the standard simplex have no common bound. -/
theorem not_isBounded_spike_standard :
    ¬ Bornology.IsBounded
      (Prod.fst '' {x : Total 1 1 1 | x ∈ spike ∧ ∀ i, 0 ≤ x.2.2.1 i}) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  let D : ℝ := max C 0 + 1
  have hD : 1 ≤ D := by linarith [le_max_right C 0]
  have hD0 : 0 < D := one_pos.trans_le hD
  let ε : ℝ := 1 / (2 * D)
  have hε : 0 < ε ∧ ε ≤ 1 / 2 := ⟨by positivity, by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith⟩
  let s : ExtSimplex 1 := ⟨![ε, 1 - ε], by simp [Fin.sum_univ_two]⟩
  have hmem : (((fun _ => D), (fun _ => 1 - ε), s) : Total 1 1 1) ∈ spike := by
    refine ⟨fun _ => ⟨(by linarith [hε.2] : (0 : ℝ) < 1 - ε),
      (by linarith [hε.1] : 1 - ε < 1)⟩, ?_⟩
    show D * ((1 - (1 - ε)) ^ 2 + ε ^ 2) = ε
    simp only [ε]
    field_simp
    ring
  have hpos : ∀ i, 0 ≤ s.1 i := fun i => by fin_cases i <;> simp [s] <;> linarith [hε.1, hε.2]
  have h1 := (norm_le_pi_norm (fun _ : Fin 1 => D) 0).trans (hC _ ⟨_, ⟨hmem, hpos⟩, rfl⟩)
  rw [Real.norm_eq_abs, abs_of_pos hD0] at h1
  linarith [le_max_left C 0]

/-- The points `v s_0 = 1` over the extended `1`-simplex, with no box direction. -/
def hyperbola : Set (Total 1 0 1) :=
  {x | x.1 0 * x.2.2.1 0 = 1}

/-- An equation of the points. -/
def hyperbolaEquation (e : Ambient 1 0 1) : Fin 2 → ℝ :=
  ![e.1 0 * e.2.2 0 - 1, e.2.2 0 + e.2.2 1 - 1]

/-- The equation is smooth. -/
theorem contDiff_hyperbolaEquation : ContDiff ℝ ∞ hyperbolaEquation := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [hyperbolaEquation] <;> fun_prop

/-- The derivative of the equation. -/
theorem fderiv_hyperbolaEquation (x e : Ambient 1 0 1) :
    fderiv ℝ hyperbolaEquation x e =
      ![e.1 0 * x.2.2 0 + x.1 0 * e.2.2 0, e.2.2 0 + e.2.2 1] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_hyperbolaEquation.differentiable (by simp) x) fun i => ?_
  have ha := ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 1)).const_add (x.2.2 1)
  fin_cases i
  · simpa [hyperbolaEquation] using (ha.mul h0).sub_const 1
  · simpa [hyperbolaEquation] using (h0.add h1).sub_const 1

/-- The points are submersed onto the extended simplex. -/
theorem hyperbola_submersion {x : Total 1 0 1} (hx : x ∈ hyperbola) :
    IsSubmersiveOnAt (0 + 1) (Total.toAmbient '' hyperbola) (simplexProj 1 0 1)
      (simplexDirection 1) x.toAmbient := by
  have hx' : x.toAmbient.1 0 * x.toAmbient.2.2 0 = 1 := hx
  have h0 : x.toAmbient.2.2 0 ≠ 0 := right_ne_zero_of_mul_eq_one hx'
  have himg : Total.toAmbient '' hyperbola ∩ Set.univ =
      hyperbolaEquation ⁻¹' {0} ∩ Set.univ := by
    ext e
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hs := y.2.2.2
      rw [Fin.sum_univ_two] at hs
      funext i
      fin_cases i
      · have hy' : y.1 0 * y.2.2.1 0 = 1 := hy
        simpa [hyperbolaEquation, Total.toAmbient, sub_eq_zero] using hy'
      · simp [hyperbolaEquation, Total.toAmbient, hs]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [hyperbolaEquation] at h0 h1
      exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_two]; linarith⟩),
        by show e.1 0 * e.2.2 0 = 1; linarith, rfl⟩
  refine isSubmersiveOnAt_of_equation (by rw [finrank_coords]) isOpen_univ trivial
    contDiff_hyperbolaEquation himg ⟨x, hx, rfl⟩ _ (fderiv_hyperbolaEquation x.toAmbient)
    (fun y => ?_) _ _ (fun e he => (mem_simplexDirection _).2 ?_) fun w hw => ?_
  · refine ⟨(fun _ => (y 0 - x.toAmbient.1 0 * y 1) / x.toAmbient.2.2 0, 0, ![y 1, 0]), ?_⟩
    funext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
  · simpa [simplexProj, Fin.sum_univ_two] using congrFun he 1
  · have hw' : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using (mem_simplexDirection w).1 hw
    refine ⟨(fun _ => -(x.toAmbient.1 0 * w 0) / x.toAmbient.2.2 0, 0, w), ?_, rfl⟩
    funext i
    fin_cases i
    · simp
      field_simp
      ring
    · simpa using hw'

/-- The points form a closed set. -/
theorem isClosed_hyperbola : IsClosed hyperbola :=
  isClosed_eq (((continuous_apply (0 : Fin 1)).comp continuous_fst).mul
    ((continuous_apply (0 : Fin 2)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))) continuous_const

/-- Each member has at most one point. -/
theorem hyperbola_fibre_subsingleton (s : ExtSimplex 1) :
    Set.Subsingleton {x : Total 1 0 1 | x ∈ hyperbola ∧ x.2.2 = s} := by
  rintro x ⟨hx, rfl⟩ y ⟨hy, hys⟩
  have hy' : y.1 0 * x.2.2.1 0 = 1 := by rw [← hys]; exact hy
  have hx' : x.1 0 * x.2.2.1 0 = 1 := hx
  refine Prod.ext (funext fun i => ?_) (Prod.ext (Subsingleton.elim _ _) hys.symm)
  rw [Fin.fin_one_eq_zero i]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hx') (hx'.trans hy'.symm)

/-- The points escape to infinity over a compact piece of the simplex. -/
theorem not_isCompact_hyperbola :
    ∃ K : Set ((Fin 0 → ℝ) × ExtSimplex 1), IsCompact K ∧
      ¬ IsCompact (hyperbola ∩ Prod.snd ⁻¹' K) := by
  let g : ℝ → (Fin 0 → ℝ) × ExtSimplex 1 := fun a =>
    (0, ⟨![a, 1 - a], by simp [Fin.sum_univ_two]⟩)
  have hg : Continuous g :=
    continuous_const.prodMk (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop) _)
  refine ⟨g '' Set.Icc 0 1, isCompact_Icc.image hg, fun hc => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hc.image (continuous_fst (X := Fin 1 → ℝ) (Y := (Fin 0 → ℝ) × ExtSimplex 1))).isBounded
  let D : ℝ := max C 0 + 1
  have hD : 1 ≤ D := by have := le_max_right C 0; simp only [D]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hmem : (((fun _ => D), g (1 / D)) : Total 1 0 1) ∈ hyperbola := by
    show D * (1 / D) = 1
    field_simp
  have hg' : g (1 / D) ∈ g '' Set.Icc 0 1 :=
    ⟨1 / D, ⟨by positivity, (div_le_one hD0).2 hD⟩, rfl⟩
  have h1 := (norm_le_pi_norm (fun _ : Fin 1 => D) 0).trans (hC _ ⟨_, ⟨hmem, hg'⟩, rfl⟩)
  rw [Real.norm_eq_abs, abs_of_pos hD0] at h1
  have := le_max_left C 0
  simp only [D] at h1
  linarith

end CobordismLurie.FamilyExamples
