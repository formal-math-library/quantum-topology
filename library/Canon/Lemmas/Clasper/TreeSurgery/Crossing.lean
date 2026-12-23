/-
Crossing curves by two isotopies changes a signed sum by signed sums with one more double point.
-/
import Canon.Lemmas.Clasper.TreeSurgery.CrossingSetup
import Canon.Lemmas.Clasper.TreeSurgery.GlueFamily
import Canon.Lemmas.Clasper.SignSum
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The crossing lemma

Let `h` be a function of curve systems which does not notice isotopies avoiding a set `Av`, and
let `F` be an unfolding which stands still where two isotopies act, one inside and one outside a
closed set.  The signed sum of `h` over the members carried by both isotopies differs from that
over the members carried by the inside one alone by signed sums of `h` over unfoldings with one
more double point, which avoid `Av` and stand still in the set that the crossings are pushed out
of.

## Main results

* `Clasper.TreeSurgery.CrossingData.sub_mem`: the crossing lemma.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c j : ℕ}

omit [IsManifold I ∞ M] in
/-- An ambient isotopy of supported kind gives a homotopy of curves with ends on the boundary. -/
theorem curveHomotopic_supportedIsotopy (ψ : SupportedIsotopy I M) {S : CurveParam a c → M}
    (hS : Continuous S) (hsame : ∀ x y, SameParam x y → S x = S y)
    (hb : ∀ i : Fin a, S (Sum.inl (i, 0)) ∈ I.boundary M ∧ S (Sum.inl (i, 1)) ∈ I.boundary M) :
    CurveHomotopic S (ψ.toFun 1 ∘ S) := by
  refine ⟨fun t x => ψ.toFun t (S x), ?_, funext fun x => ψ.map_zero _, rfl, fun t i =>
    ⟨ψ.fixed_of_mem_boundary t (hb i).1, ψ.fixed_of_mem_boundary t (hb i).2⟩,
    fun t x y h => congrArg _ (hsame x y h)⟩
  exact ψ.contMDiff_toFun.continuous.comp (continuous_fst.prodMk (hS.comp continuous_snd))

/-- The vertices of a cube of one more dimension. -/
theorem corner_snoc {k : ℕ} (ε : Fin k → Bool) (b : Bool) :
    corner (Fin.snoc (α := fun _ => Bool) ε b) =
      Fin.snoc (α := fun _ => ℝ) (corner ε) (if b then 1 else -1) := by
  funext l
  refine Fin.lastCases ?_ (fun i => ?_) l <;> simp [corner]

namespace CrossingData

variable {o : Manifold.Orientation I M} (d : CrossingData o)

open Classical in
/-- The map which is `B` in the inside set and `A` outside. -/
def moved (A B : M → M) (p : M) : M := if p ∈ d.U then B p else A p

/-- In the inside set the moved point is moved by `B`. -/
theorem moved_of_mem {A B : M → M} {p : M} (hp : p ∈ d.U) : d.moved A B p = B p := if_pos hp

/-- Outside the inside set the moved point is moved by `A`. -/
theorem moved_of_notMem {A B : M → M} {p : M} (hp : p ∉ d.U) : d.moved A B p = A p := if_neg hp

omit [IsManifold I ∞ M] in
/-- A supported isotopy which avoids a set does not move points into it. -/
theorem notMem_of_disjoint (ψ : SupportedIsotopy I M) {Av : Set M} (h : Disjoint ψ.support Av)
    {p : M} (hp : p ∉ Av) (t : ℝ) : ψ.toFun t p ∉ Av := by
  by_cases hs : p ∈ ψ.support
  · exact disjoint_left.1 h (ψ.mapsTo_support t hs)
  · rwa [ψ.fixed t p hs]

variable {G : Type*} [AddCommGroup G] {h : (CurveParam a c → M) → G}
  (hinv : ∀ ψ : SupportedIsotopy I M, Disjoint ψ.support d.Av →
    ∀ X : CurveParam a c → M, (∀ x, X x ∉ d.Av) → h (ψ.toFun 1 ∘ X) = h X)
  {F : (Fin j → ℝ) → CurveParam a c → M} (hforb : ∀ u x, F u x ∉ d.Forb)

include hinv hforb in
/-- Signed sums over members moved in two ways agree if an isotopy avoiding the avoided set
carries the one to the other. -/
theorem cornerSum_moved_congr (hmove : ∀ u x, F u x ∈ d.R → F u x = F 0 x)
    {A B A' B' : SupportedIsotopy I M} (hA : Disjoint A.support d.Av)
    (hB : Disjoint B.support d.Av) (ψ : SupportedIsotopy I M) (hψ : Disjoint ψ.support d.Av)
    (hin : ∀ x, F 0 x ∈ d.R → F 0 x ∈ d.U → ψ.toFun 1 (B.toFun 1 (F 0 x)) = B'.toFun 1 (F 0 x))
    (hout : ∀ x, F 0 x ∈ d.R → F 0 x ∉ d.U → ψ.toFun 1 (A.toFun 1 (F 0 x)) = A'.toFun 1 (F 0 x))
    (hfix : ∀ p ∉ d.R, ψ.toFun 1 (A.toFun 1 p) = A'.toFun 1 p) :
    cornerSum h (fun u => d.moved (A'.toFun 1) (B'.toFun 1) ∘ F u) =
      cornerSum h (fun u => d.moved (A.toFun 1) (B.toFun 1) ∘ F u) := by
  refine Finset.sum_congr rfl fun ε _ => congrArg _ ?_
  have e : d.moved (A'.toFun 1) (B'.toFun 1) ∘ F (corner ε) =
      ψ.toFun 1 ∘ (d.moved (A.toFun 1) (B.toFun 1) ∘ F (corner ε)) := by
    funext x
    simp only [comp_apply]
    by_cases hR : F (corner ε) x ∈ d.R
    · have e := hmove _ x hR
      rw [e] at hR ⊢
      by_cases hU : F 0 x ∈ d.U
      · rw [d.moved_of_mem hU, d.moved_of_mem hU, hin x hR hU]
      · rw [d.moved_of_notMem hU, d.moved_of_notMem hU, hout x hR hU]
    · have hU := fun hU => hR (d.U_subset hU)
      rw [d.moved_of_notMem hU, d.moved_of_notMem hU, hfix _ hR]
  show h (d.moved (A'.toFun 1) (B'.toFun 1) ∘ F (corner ε)) = _
  rw [e]
  refine hinv ψ hψ _ fun x => ?_
  have hAv : F (corner ε) x ∉ d.Av := fun h => hforb _ x (d.Av_subset h)
  by_cases hU : F (corner ε) x ∈ d.U
  · rw [comp_apply, d.moved_of_mem hU]; exact notMem_of_disjoint B hB hAv 1
  · rw [comp_apply, d.moved_of_notMem hU]; exact notMem_of_disjoint A hA hAv 1

/-- A place of coordinates. -/
def placeCoords : Set (ℝ × ℂ) := d.Q ∩ d.chart ⁻¹' d.P

/-- The place of coordinates is open. -/
theorem isOpen_placeCoords : IsOpen d.placeCoords :=
  d.contMDiffOn_chart.continuousOn.isOpen_inter_preimage d.isOpen_Q d.isOpen_P

/-- The open set of coordinates of points off the avoided set. -/
def freeCoords : Set (ℝ × ℂ) := d.Q ∩ d.chart ⁻¹' d.Avᶜ

/-- The coordinates of points off the avoided set form an open set. -/
theorem isOpen_freeCoords : IsOpen d.freeCoords :=
  d.contMDiffOn_chart.continuousOn.isOpen_inter_preimage d.isOpen_Q d.isClosed_Av.isOpen_compl

/-- The support outside is free of the avoided set. -/
theorem support_k_subset_freeCoords : d.k.support ⊆ d.freeCoords := fun _ hq =>
  ⟨d.support_k hq, disjoint_left.1 d.disjoint_kM (d.support_kM.symm ▸ mem_image_of_mem _ hq)⟩

/-- The place of the meetings is free of the avoided set. -/
theorem placeCoords_subset_freeCoords : d.placeCoords ⊆ d.freeCoords := fun _ hq =>
  ⟨hq.1, disjoint_left.1 d.disjoint_P (subset_closure hq.2)⟩

variable [T2Space M] [CompleteSpace E]

/-- An isotopy of coordinates, pushed to the manifold. -/
theorem exists_pushed (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (h : φ.support ⊆ d.Q) :
    ∃ ψ : SupportedIsotopy I M, ψ.support = d.chart '' φ.support ∧
      ∀ t, ∀ q ∈ d.Q, ψ.toFun t (d.chart q) = d.chart (φ.toFun t q) := by
  obtain ⟨ψ, h1, h2, -⟩ := φ.exists_push d.isOpen_Q
    (fun _ _ => BoundarylessManifold.isInteriorPoint) d.contMDiffOn_chart d.injOn_chart
    (fun _ hq => d.bijective_mfderiv hq) h
  exact ⟨ψ, h1, h2⟩

omit [T2Space M] [CompleteSpace E] in
/-- The velocity of a curve system which runs, near a parameter, through the embedding. -/
theorem velocity_eq_of_eventually {X : CurveParam a c → M}
    (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => X (Sum.inl (i, t)))
    {x : CurveParam a c} (hx : coord x ∈ componentDomain (componentOf x)) {γ : ℝ → ℝ × ℂ}
    (hγ : DifferentiableAt ℝ γ (coord x)) (hQ : γ (coord x) ∈ d.Q)
    (he : ∀ᶠ t in 𝓝 (coord x), X (component (componentOf x) t) = d.chart (γ t)) :
    velocity I X x = mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart (γ (coord x)) (deriv γ (coord x)) := by
  conv_lhs => rw [← component_componentOf x]
  rw [velocity_component harc hx]
  have h1 : (X ∘ component (componentOf x)) =ᶠ[𝓝 (coord x)] d.chart ∘ γ := he
  rw [h1.mfderiv_eq]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I d.chart (γ (coord x)) :=
    (d.contMDiffOn_chart.contMDiffAt (d.isOpen_Q.mem_nhds hQ)).mdifferentiableAt (by simp)
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) γ (coord x) := hγ.mdifferentiableAt
  refine (mfderiv_comp_apply (coord x) hd hγ' (1 : ℝ)).trans ?_
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart (γ (coord x))) ?_
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ γ (coord x) (1 : ℝ) = deriv γ (coord x)
  exact fderiv_apply_one_eq_deriv

omit [T2Space M] [CompleteSpace E] in
/-- The derivative of the image of a point that runs along a line of coordinates. -/
theorem mfderiv_chart_line {r v : ℝ × ℂ} (hr : r ∈ d.Q) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun om => d.chart (r + f om • v)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r (f' • v) := by
  have hl : HasDerivAt (fun om => r + f om • v) (f' • v) 0 := (hf.smul_const v).const_add r
  have h0 : r + f 0 • v = r := by rw [hf0, zero_smul, add_zero]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I d.chart ((fun om => r + f om • v) 0) :=
    (d.contMDiffOn_chart.contMDiffAt (d.isOpen_Q.mem_nhds
        (by show r + f 0 • v ∈ d.Q; rw [h0]; exact hr))
      ).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply (0 : ℝ) hd hl.differentiableAt.mdifferentiableAt (1 : ℝ)).trans ?_
  have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun om => r + f om • v) 0 (1 : ℝ) = f' • v := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun om => r + f om • v) 0 (1 : ℝ) = _
    exact fderiv_apply_one_eq_deriv.trans hl.deriv
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart (r + f 0 • v)) e1).trans ?_
  rw [h0]

omit [T2Space M] in
/-- The curve of coordinates of a moved curve is smooth. -/
theorem contDiffAt_curveAt {S : CurveParam a c → M} (hS : d.IsAdmissible S) {φ : M → M}
    (hφ : ContMDiff I I ∞ φ) {x : CurveParam a c}
    (hx : coord x ∈ componentDomain (componentOf x)) (hQ : φ (S x) ∈ d.chart '' d.Q) :
    ContDiffAt ℝ ∞ (d.curveAt φ S x) (coord x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (S ∘ component (componentOf x)) (coord x) :=
    (contMDiffOn_component hS.arc hS.circle _).contMDiffAt
      ((isOpen_componentDomain _).mem_nhds hx)
  have h2 : φ (S (component (componentOf x) (coord x))) ∈ d.chart '' d.Q := by
    rwa [component_componentOf]
  exact ((d.contMDiffAt_coords h2).comp (coord x) ((hφ _).comp (coord x) h1)).contDiffAt

omit [T2Space M] in
/-- The velocity of a moved curve, in coordinates. -/
theorem velocity_moved {S : CurveParam a c → M} (hS : d.IsAdmissible S) {φ : M → M}
    (hφ : ContMDiff I I ∞ φ) {x : CurveParam a c}
    (hx : coord x ∈ componentDomain (componentOf x)) (hQ : φ (S x) ∈ d.chart '' d.Q) :
    velocity I (φ ∘ S) x = mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart (d.coords (φ (S x)))
      (deriv (d.curveAt φ S x) (coord x)) := by
  have hv : d.curveAt φ S x (coord x) = d.coords (φ (S x)) := by
    simp only [curveAt, component_componentOf]
  have hev : ∀ᶠ t in 𝓝 (coord x),
      (φ ∘ S) (component (componentOf x) t) = d.chart (d.curveAt φ S x t) := by
    have hc : Tendsto (fun t => φ (S (component (componentOf x) t))) (𝓝 (coord x))
        (𝓝 (φ (S x))) :=
      (hφ.continuous.comp (hS.continuous.comp (continuous_component _))).tendsto' _ _
        (by simp [component_componentOf])
    filter_upwards [hc.eventually ((d.isOpen_image d.isOpen_Q Subset.rfl).mem_nhds hQ)] with t h1
    exact (d.chart_coords h1).symm
  rw [d.velocity_eq_of_eventually (fun i => hφ.comp (hS.arc i)) hx (γ := d.curveAt φ S x)
    ((d.contDiffAt_curveAt hS hφ hx hQ).differentiableAt (by simp))
    (hv.symm ▸ d.coords_mem hQ) hev, hv]

omit [T2Space M] in
/-- The velocity of a curve carried by a map which is, near a point, the outside isotopy at one
time. -/
theorem velocity_carried {S : CurveParam a c → M} (hS : d.IsAdmissible S) {φ : M → M}
    (hφ : ContMDiff I I ∞ φ) {x : CurveParam a c}
    (hx : coord x ∈ componentDomain (componentOf x)) (hxQ : S x ∈ d.chart '' d.Q) (v₀ : ℝ)
    (he : ∀ᶠ q in 𝓝 (d.coords (S x)), φ (d.chart q) = d.chart (d.k.toFun v₀ q)) :
    velocity I (φ ∘ S) x = mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart (d.k.toFun v₀ (d.coords (S x)))
      (fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x))
        (0, deriv (d.curveAt id S x) (coord x))) := by
  have haf := d.contDiffAt_curveAt hS (φ := id) contMDiff_id hx hxQ
  have hv : d.curveAt id S x (coord x) = d.coords (S x) := by
    simp only [curveAt, component_componentOf, id]
  have hc0 : HasDerivAt (fun t => uncurry d.k.toFun (v₀, d.curveAt id S x t))
      (fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (S x))
        (0, deriv (d.curveAt id S x) (coord x))) (coord x) :=
    ((contDiff_uncurry d.k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
      (coord x) ((hasDerivAt_const _ v₀).prodMk (haf.differentiableAt (by simp)).hasDerivAt)
      (by rw [hv])
  have hv' : uncurry d.k.toFun (v₀, d.curveAt id S x (coord x)) =
      d.k.toFun v₀ (d.coords (S x)) := by rw [hv]; rfl
  have hev : ∀ᶠ t in 𝓝 (coord x), (φ ∘ S) (component (componentOf x) t) =
      d.chart (uncurry d.k.toFun (v₀, d.curveAt id S x t)) := by
    have hc : Tendsto (fun t => S (component (componentOf x) t)) (𝓝 (coord x)) (𝓝 (S x)) :=
      (hS.continuous.comp (continuous_component _)).tendsto' _ _
        (by simp [component_componentOf])
    have hn : ∀ᶠ t in 𝓝 (coord x), φ (d.chart (d.curveAt id S x t)) =
        d.chart (d.k.toFun v₀ (d.curveAt id S x t)) :=
      haf.continuousAt.eventually (p := fun q => φ (d.chart q) = d.chart (d.k.toFun v₀ q))
        (hv.symm ▸ he)
    filter_upwards [hc.eventually ((d.isOpen_image d.isOpen_Q Subset.rfl).mem_nhds hxQ), hn]
      with t h1 h2
    rw [comp_apply, ← d.chart_coords h1]
    exact h2
  rw [d.velocity_eq_of_eventually (fun i => hφ.comp (hS.arc i)) hx
    (γ := fun t => uncurry d.k.toFun (v₀, d.curveAt id S x t)) hc0.differentiableAt
    (hv'.symm ▸ d.k_mem (d.coords_mem hxQ)) hev, hv']
  exact congrArg _ hc0.deriv

omit [T2Space M] [CompleteSpace E] in
/-- Three independent vectors of coordinates give, with one sign, a positive frame. -/
theorem exists_sign_isPositiveFrame [FiniteDimensional ℝ E] {r u₀ u₁ w : ℝ × ℂ} (hr : r ∈ d.Q)
    (h : LinearIndependent ℝ ![w, u₀, u₁]) {s : ℝ} (hs : s ≠ 0) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ IsPositiveFrame o (d.chart r)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r u₀, mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r u₁,
        mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r ((sgn * s) • w)] := by
  have h' : LinearIndependent ℝ ![u₀, u₁, s • w] := by
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    have key := h ![g 2 * s, g 0, g 1] (by
      refine Eq.trans ?_ hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_smul]
      abel)
    intro l
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_eq_zero] at k0 k1 k2
    fin_cases l
    · exact k1
    · exact k2
    · exact k0.resolve_right hs
  have himg := h'.map' (mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r).toLinearMap
    (LinearMap.ker_eq_bot.2 (d.bijective_mfderiv hr).1)
  have hlin : LinearIndependent ℝ ![mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r u₀,
      mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r u₁, mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r (s • w)] := by
    rw [Fintype.linearIndependent_iff] at himg ⊢
    intro g hg
    refine himg g (Eq.trans ?_ hg)
    simp only [Fin.sum_univ_three]
    rfl
  obtain ⟨e, -, -⟩ := (d.chart_spec r hr).1
  have he : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex] at he
  rcases isPositiveFrame_or_neg o (d.chart r) he.symm hlin with hp | hn
  · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hneg := hn.neg (o' := o) (neg_neg (o.toFun (d.chart r))).symm
    convert hneg using 4
    rw [neg_one_mul, neg_smul]
    exact congrArg (fun z : E => ![z]) (map_neg _ _)

variable {d} {A₀ B₀ : Fin j → CurveParam a c}

omit [CompleteSpace E] in
/-- An unfolding which stands still where something moves has an admissible centre, if the centre
has no meeting at the end. -/
theorem isAdmissible_zero (hF : Link.vassilievFiltration.IsUnfolding o F A₀ B₀)
    (hforb : ∀ u x, F u x ∉ d.Forb) (hst : IsStatic F d.R)
    (hfree : ∀ x y, F 0 x ∉ d.U → F 0 y ∈ d.U →
      d.kM.toFun 1 (F 0 x) ≠ d.g.toFun 1 (F 0 y)) : d.IsAdmissible (F 0) := by
  obtain ⟨-, hproper, -, hinj, -⟩ := hF.2.2 0
  obtain ⟨D, hD, hDR, hmove⟩ := hst
  refine ⟨fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id),
    fun i => (hF.2.1 i).comp (contMDiff_const.prodMk contMDiff_id),
    fun x y h => (hinj x y).2 (Or.inl h), hproper, hforb 0, fun x y hx he => ?_, hfree⟩
  rcases (hinj x y).1 he with h | ⟨l, hl, h⟩
  · exact h
  · exfalso
    have hA := Gluing.doublePoint_mem hF hD hmove hl
    have hAB : F 0 (B₀ l) = F 0 (A₀ l) :=
      (hinj _ _).2 (Or.inr ⟨l, hl, Or.inr ⟨SameParam.refl _, SameParam.refl _⟩⟩)
    refine disjoint_left.1 hDR hA ?_
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rwa [(hinj x (A₀ l)).2 (Or.inl h1)] at hx
    · rwa [← hAB, ← (hinj x (B₀ l)).2 (Or.inl h1)]

variable (d) in
/-- The signed sum of `h` over the members moved at the time `v` outside and by `B` inside. -/
def sumAt (B : SupportedIsotopy I M) (h : (CurveParam a c → M) → G)
    (F : (Fin j → ℝ) → CurveParam a c → M) (v : ℝ) : G :=
  cornerSum h fun u => d.moved (d.kM.toFun v) (B.toFun 1) ∘ F u

variable (d) in
/-- A time without meetings. -/
def IsFreeTime (B : SupportedIsotopy I M) (S : CurveParam a c → M) (v : ℝ) : Prop :=
  ∀ x ∈ d.outParams S, ∀ y ∈ d.inParams S, d.kM.toFun v (S x) ≠ B.toFun 1 (S y)

section Jump

variable {B : SupportedIsotopy I M} (hBU : B.support ⊆ interior d.U)
  (hBAv : Disjoint B.support d.Av)
  (hF : Link.vassilievFiltration.IsUnfolding o F A₀ B₀) (hst : IsStatic F d.R)
  (hS : d.IsAdmissible (F 0))

omit [T2Space M] [CompleteSpace E] in
/-- Meetings in coordinates are meetings. -/
theorem meeting_iff {v : ℝ} {x y : CurveParam a c} (hx : x ∈ d.outParams (F 0))
    (hy : y ∈ d.landParams B (F 0)) :
    d.k.toFun v (d.coords (F 0 x)) = d.coords (B.toFun 1 (F 0 y)) ↔
      d.kM.toFun v (F 0 x) = B.toFun 1 (F 0 y) := by
  have hxQ := (d.coords_mem_support hx.2.1).1
  have hyQ : B.toFun 1 (F 0 y) ∈ d.chart '' d.Q :=
    hy.2.elim (fun h => (d.coords_mem_support h).1) fun h => (d.closure_P_subset h).1
  rw [← d.coords_kM hxQ v]
  refine ⟨fun he => ?_, congrArg _⟩
  have h1 : d.kM.toFun v (F 0 x) ∈ d.chart '' d.Q :=
    (d.coords_mem_support (d.kM.mapsTo_support v hx.2.1)).1
  rw [← d.chart_coords h1, he, d.chart_coords hyQ]

omit [T2Space M] [CompleteSpace E] in
/-- A meeting lands where meetings can land. -/
theorem mem_landParams_of_meet {v : ℝ} {x y : CurveParam a c} (hx : x ∈ d.outParams (F 0))
    (hy : y ∈ d.inParams (F 0)) (he : d.kM.toFun v (F 0 x) = B.toFun 1 (F 0 y)) :
    y ∈ d.landParams B (F 0) :=
  ⟨hy, Or.inl (by show B.toFun 1 _ ∈ _; rw [← he]; exact d.kM.mapsTo_support v hx.2.1)⟩

omit [T2Space M] [CompleteSpace E] in
include hBU in
/-- An unmoving family of members is not moved at time zero outside. -/
theorem moved_zero (u : Fin j → ℝ) :
    d.moved (d.kM.toFun 0) (B.toFun 1) ∘ F u = B.toFun 1 ∘ F u := by
  funext x
  by_cases hU : F u x ∈ d.U
  · rw [comp_apply, d.moved_of_mem hU]; rfl
  · rw [comp_apply, d.moved_of_notMem hU, d.kM.map_zero, comp_apply,
      B.fixed 1 _ fun h => hU (interior_subset (hBU h))]

variable {S₀ : CurveParam a c → M} (hhom : CurveHomotopic (F 0) S₀) {Gen : AddSubgroup G}
  (hGen : ∀ (F' : (Fin (j + 1) → ℝ) → CurveParam a c → M) (A' B' : Fin (j + 1) → CurveParam a c),
    Link.vassilievFiltration.IsUnfolding o F' A' B' → CurveHomotopic (F' 0) S₀ →
    (∀ u x, F' u x ∉ d.Av) → IsStatic F' d.R' → cornerSum h F' ∈ Gen)

omit [CompleteSpace E] in
include hinv hforb hBU hBAv hF hst hS hhom hGen in
/-- Changing the side of one meeting changes the signed sum by an allowed element. -/
theorem flip_mem {A ρ : SupportedIsotopy I M} (hAR : A.support ⊆ d.R)
    (hAAv : Disjoint A.support d.Av)
    (hAf : ∀ p, p ∉ d.Forb → p ∈ frontier d.U → p ∉ A.support)
    (hρR : ρ.support ⊆ d.R) (hρAv : Disjoint ρ.support d.Av)
    (hρf : ∀ p, p ∉ d.Forb → p ∈ frontier d.U → p ∉ ρ.support)
    {β : Set M} (hβ : IsClosed β) (hρβ : ρ.support ⊆ β) {ψ : SupportedIsotopy I M}
    (hψ : Disjoint ψ.support d.Av) (hψβ : Disjoint (ψ.toFun 1 '' β) d.R')
    (hψR : MapsTo (ψ.toFun 1) d.Rᶜ d.R'ᶜ)
    {x₀ y₀ : CurveParam a c} (hx₀ : F 0 x₀ ∉ d.U) (hy₀ : F 0 y₀ ∈ d.U)
    (hmeet : ∀ (om : ℝ) (x y : CurveParam a c), F 0 x ∉ d.U → F 0 y ∈ d.U →
      (ρ.toFun om (A.toFun 1 (F 0 x)) = B.toFun 1 (F 0 y) ↔
        om = 0 ∧ SameParam x x₀ ∧ SameParam y y₀))
    (hframe : IsPositiveFrame o (B.toFun 1 (F 0 y₀))
      ![velocity I (A.toFun 1 ∘ F 0) x₀, velocity I (B.toFun 1 ∘ F 0) y₀,
        mfderiv 𝓘(ℝ, ℝ) I (fun om => ρ.toFun om (A.toFun 1 (F 0 x₀))) 0 (1 : ℝ)])
    [FiniteDimensional ℝ E] :
    (cornerSum h fun u => d.moved (ρ.toFun 1 ∘ A.toFun 1) (B.toFun 1) ∘ F u) -
      (cornerSum h fun u => d.moved (ρ.toFun (-1) ∘ A.toFun 1) (B.toFun 1) ∘ F u) ∈ Gen := by
  obtain ⟨D, hDc, hDR, hmove⟩ := hst
  let g : Gluing I M :=
    { U := d.U, R := d.R, Ω := d.Forbᶜ, A := A, B := B, isClosed_U := d.isClosed_U,
      isClosed_R := d.isClosed_R, U_subset := d.U_subset, support_A_subset := hAR,
      support_B_subset := hBU.trans interior_subset,
      frontier_notMem := fun p hp hf => ⟨hAf p hp hf, fun hb => hf.2 (hBU hb)⟩ }
  have hfam := g.isUnfolding hF hDc hDR hmove hforb hρR hρf hx₀ hy₀ hmeet hframe
  set F' : (Fin (j + 1) → ℝ) → CurveParam a c → M := fun u => ψ.toFun 1 ∘ g.family ρ F u
  have hF' := isUnfolding_comp hfam isOpen_univ (ψ.contMDiff 1).contMDiffOn
    (LeftInverse.injective (ψ.left_inv 1)).injOn (fun p _ => ψ.preservesAt o 1 p)
    (fun p _ hp => ψ.eventuallyEq_id 1 hp) fun _ _ => mem_univ _
  have hAv : ∀ u x, g.family ρ F u x ∉ d.Av := by
    intro u x
    have h0 : F (Fin.init u) x ∉ d.Av := fun h => hforb _ x (d.Av_subset h)
    show g.map ρ 1 _ (F (Fin.init u) x) ∉ d.Av
    by_cases hU : F (Fin.init u) x ∈ d.U
    · rw [g.map_of_mem _ _ _ hU]; exact notMem_of_disjoint B hBAv h0 1
    · rw [g.map_of_notMem_U _ _ _ hU]
      exact notMem_of_disjoint ρ hρAv (notMem_of_disjoint A hAAv h0 1) _
  have hb : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) ∈ I.boundary M ∧
      F 0 (Sum.inl (i, 1)) ∈ I.boundary M := fun i =>
    ⟨(hS.proper.1 i _).2 (Or.inl rfl), (hS.proper.1 i _).2 (Or.inr rfl)⟩
  have h1 : CurveHomotopic (F' 0) S₀ := by
    have e : g.family ρ F 0 = g.map ρ 1 0 ∘ F 0 := rfl
    have hc1 : CurveHomotopic (F 0) (g.family ρ F 0) :=
      e ▸ g.curveHomotopic hS.continuous hS.same hb hρf (hforb 0)
    obtain ⟨-, hpr, -, hinj', -⟩ := hfam.2.2 0
    have hc2 := curveHomotopic_supportedIsotopy ψ hc1.continuous_right
      (fun x y hxy => (hinj' x y).2 (Or.inl hxy))
      fun i => ⟨(hpr.1 i _).2 (Or.inl rfl), (hpr.1 i _).2 (Or.inr rfl)⟩
    exact (hc2.symm.trans hc1.symm).trans hhom
  have h3 : IsStatic F' d.R' := by
    refine ⟨ψ.toFun 1 '' (D ∪ β), ((ψ.diffeo 1).toHomeomorph.isClosed_image).2 (hDc.union hβ),
      ?_, fun u x hne => ?_⟩
    · rw [image_union, disjoint_union_left]
      refine ⟨?_, hψβ⟩
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩
      exact hψR (disjoint_left.1 hDR hp)
    · obtain ⟨k1, k2⟩ := g.isStatic_family hρR hDR hmove u x fun e => hne (congrArg _ e)
      exact ⟨mem_image_of_mem _ (k1.elim Or.inl fun k => Or.inr (hρβ k)),
        mem_image_of_mem _ (k2.elim Or.inl fun k => Or.inr (hρβ k))⟩
  have hmem := hGen F' _ _ hF' h1 (fun u x => notMem_of_disjoint ψ hψ (hAv u x) 1) h3
  have e1 : cornerSum h F' = cornerSum h (g.family ρ F) :=
    Finset.sum_congr rfl fun ε _ => congrArg _ (hinv ψ hψ _ (hAv _))
  have e2 : ∀ om : ℝ, g.map ρ 1 om = d.moved (ρ.toFun om ∘ A.toFun 1) (B.toFun 1) := fun om => by
    funext p
    by_cases hp : p ∈ d.U
    · rw [g.map_of_mem _ _ _ hp, d.moved_of_mem hp]
    · rw [g.map_of_notMem_U _ _ _ hp, d.moved_of_notMem hp]; rfl
  rw [e1] at hmem
  refine (congrArg (· ∈ Gen) ?_).mp hmem
  simp only [cornerSum, cornerSign]
  rw [sum_sign_snoc]
  congr 1 <;> refine Finset.sum_congr rfl fun ε _ => ?_ <;>
    simp [Gluing.family, corner_snoc, e2]

include hinv hforb hBU hBAv hF hst hS hhom hGen in
/-- **The jump at one time.**  Shortly before and shortly after any time there is no meeting, and
the signed sums differ by an allowed element. -/
theorem eventually_jump [FiniteDimensional ℝ E]
    (hland : ∀ y ∈ d.inParams (F 0), B.toFun 1 (F 0 y) ∈ d.kM.support → B.toFun 1 (F 0 y) ∈ d.P)
    (v₀ : ℝ)
    (hreg : ∀ x ∈ d.outParams (F 0), ∀ y ∈ d.landParams B (F 0),
      d.kM.toFun v₀ (F 0 x) = B.toFun 1 (F 0 y) →
      LinearIndependent ℝ ![fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (F 0 x)) (1, 0),
        fderiv ℝ (uncurry d.k.toFun) (v₀, d.coords (F 0 x))
          (0, deriv (d.curveAt id (F 0) x) (coord x)),
        deriv (d.curveAt (B.toFun 1) (F 0) y) (coord y)]) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), d.IsFreeTime B (F 0) (v₀ + δ) ∧ d.IsFreeTime B (F 0) (v₀ - δ) ∧
      d.sumAt B h F (v₀ + δ) - d.sumAt B h F (v₀ - δ) ∈ Gen := by
  classical
  set S := F 0 with hSdef
  set α : CurveParam a c → ℝ × ℂ := fun x => d.coords (S x) with hαdef
  set b : CurveParam a c → ℝ × ℂ := fun y => d.coords (B.toFun 1 (S y)) with hbdef
  have hinterior : ∀ {p : M}, p ∈ d.chart '' d.Q → p ∈ I.interior M := by
    rintro _ ⟨q, hq, rfl⟩; exact (d.chart_spec q hq).2
  have hyQ : ∀ y ∈ d.landParams B S, B.toFun 1 (S y) ∈ d.chart '' d.Q := fun y hy =>
    hy.2.elim (fun h => (d.coords_mem_support h).1) fun h => (d.closure_P_subset h).1
  have hyint : ∀ y ∈ d.landParams B S, S y ∈ I.interior M := fun y hy => by
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
      ⟨B.fixed_of_mem_boundary 1 hb ▸ hinterior (hyQ y hy), hb⟩
  have hcurve : ∀ (f : M → M), ContMDiff I I ∞ f → ∀ x : CurveParam a c,
      coord x ∈ componentDomain (componentOf x) → f (S x) ∈ d.chart '' d.Q →
      ContDiffAt ℝ ∞ (d.curveAt f S x) (coord x) :=
    fun f hf x hx hQ' => d.contDiffAt_curveAt hS hf hx hQ'
  have hreg' : ∀ x ∈ d.outParams S, ∀ y ∈ d.landParams B S, d.k.toFun v₀ (α x) = b y →
      IsRegularMeeting d.k v₀ α b (d.outParams S) (d.landParams B S) x y := by
    intro x hx y hy he
    have hxc := coord_mem_componentDomain hS.proper (hinterior (d.coords_mem_support hx.2.1).1)
    have hyc := coord_mem_componentDomain hS.proper (hyint y hy)
    refine ⟨coord, d.curveAt id S x, coord, d.curveAt (B.toFun 1) S y,
      continuous_coord.continuousAt, continuous_coord.continuousAt,
      hcurve id contMDiff_id x hxc (d.coords_mem_support hx.2.1).1,
      hcurve _ (B.contMDiff 1) y hyc (hyQ y hy), ?_, ?_,
      hreg x hx y hy ((meeting_iff hx hy).1 he)⟩
    · exact (eventually_componentOf x).filter_mono nhdsWithin_le_nhds |>.mono fun w hw => by
        simp only [hαdef, curveAt, ← hw, component_componentOf, id]
    · exact (eventually_componentOf y).filter_mono nhdsWithin_le_nhds |>.mono fun w hw => by
        simp only [hbdef, curveAt, ← hw, component_componentOf]
  -- the pushes
  have : Nonempty (SupportedIsotopy I M) := ⟨SupportedIsotopy.refl⟩
  choose! β hβn hβc ψp hψAv hψβ hψR using d.push
  set N : ℝ × ℂ → Set (ℝ × ℂ) := fun q =>
    d.placeCoords ∩ d.chart ⁻¹' (if d.chart q ∈ d.P then interior (β (d.chart q)) else univ)
    with hNdef
  have hNP : ∀ q, N q ⊆ d.placeCoords := fun q => inter_subset_left
  have hN : ∀ y ∈ d.landParams B S, ∀ x ∈ d.outParams S, d.k.toFun v₀ (α x) = b y →
      N (b y) ∈ 𝓝 (b y) := by
    intro y hy x hx he
    have hm : d.kM.toFun v₀ (S x) = B.toFun 1 (S y) := (meeting_iff hx hy).1 he
    have hP : B.toFun 1 (S y) ∈ d.P := hland y hy.1 (hm ▸ d.kM.mapsTo_support v₀ hx.2.1)
    have hbQ : b y ∈ d.Q := d.coords_mem (hyQ y hy)
    have hbe : d.chart (b y) = B.toFun 1 (S y) := d.chart_coords (hyQ y hy)
    have hc : ContinuousAt d.chart (b y) :=
      (d.contMDiffOn_chart.contMDiffAt (d.isOpen_Q.mem_nhds hbQ)).continuousAt
    refine inter_mem (d.isOpen_placeCoords.mem_nhds ⟨hbQ, by rw [mem_preimage, hbe]; exact hP⟩)
      (hc.preimage_mem_nhds ?_)
    rw [hbe, if_pos hP]
    exact interior_mem_nhds.2 (hβn _ hP)
  have hαc : ContinuousOn α (d.outParams S) := hS.continuousOn_out
  have hbc : ContinuousOn b (d.landParams B S) := hS.continuousOn_land B
  obtain ⟨Yf, hYf, hev⟩ := exists_resolution (k := d.k) (v₀ := v₀) hS.isCompact_outParams
    (hS.isCompact_landParams B) hαc hbc hreg'
    d.isOpen_freeCoords d.support_k_subset_freeCoords
    (fun x hx => (d.coords_mem_support hx.2.1).2) N hN
    (fun q => (hNP q).trans d.placeCoords_subset_freeCoords)
  filter_upwards [hev, self_mem_nhdsWithin]
    with δ ⟨ρ, St, Rest, hρN, hStN, hRestN, hStRest, hlocal, hfree, ⟨φp, hφpV, hφpb, hφpf, hφp⟩,
      ⟨φm, hφmV, hφmb, hφmf, hφm⟩⟩ (hδ : 0 < δ)
  set W : Set (ℝ × ℂ) := d.k.support ∪ ⋃ q ∈ Yf, N q
  have hWQ : W ⊆ d.Q := union_subset d.support_k
    (iUnion₂_subset fun q _ => (hNP q).trans inter_subset_left)
  have himN : ∀ q, d.chart '' N q ⊆ d.P := by
    rintro q _ ⟨p, hp, rfl⟩; exact (hNP q hp).2
  have himW : d.chart '' W ⊆ d.kM.support ∪ d.P := by
    rw [image_union, image_iUnion₂, ← d.support_kM]
    exact union_subset_union le_rfl (iUnion₂_subset fun q _ => himN q)
  have hPR : d.P ⊆ d.R := fun p hp =>
    d.U_subset (interior_subset (d.closure_P_subset (subset_closure hp)).2)
  have hWR : d.chart '' W ⊆ d.R := himW.trans (union_subset d.kM_subset hPR)
  have hWAv : Disjoint (d.chart '' W) d.Av :=
    (d.disjoint_kM.union_left (d.disjoint_P.mono_left subset_closure)).mono_left himW
  have hWf : ∀ p, p ∉ d.Forb → p ∈ frontier d.U → p ∉ d.chart '' W := fun p hp hf hW => by
    rcases himW hW with h | h
    · exact (d.frontier_notMem hf hp).1 h
    · exact hf.2 (d.closure_P_subset (subset_closure h)).2
  -- everything in the manifold
  have hρ' : ∀ q, ∃ φ : SupportedIsotopy I M, q ∈ Yf → φ.support = d.chart '' (ρ q).support ∧
      ∀ t, ∀ p ∈ d.Q, φ.toFun t (d.chart p) = d.chart ((ρ q).toFun t p) := fun q => by
    by_cases hq : q ∈ Yf
    · obtain ⟨φ, h1, h2⟩ := d.exists_pushed (ρ q)
        ((hρN q hq).trans ((hNP q).trans inter_subset_left))
      exact ⟨φ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨SupportedIsotopy.refl, fun h => absurd h hq⟩
  choose ρM hρM using hρ'
  choose StM hStMs hStM using fun T => d.exists_pushed (St T) ((hStN T).trans hWQ)
  choose RM hRMs hRM using fun r T => d.exists_pushed (Rest r T) ((hRestN r T).trans hWQ)
  have hStW : ∀ T, (StM T).support ⊆ d.chart '' W := fun T => by
    rw [hStMs]; exact image_mono (hStN T)
  have hRW : ∀ r T, (RM r T).support ⊆ d.chart '' W := fun r T => by
    rw [hRMs]; exact image_mono (hRestN r T)
  have hρW : ∀ q ∈ Yf, (ρM q).support ⊆ d.chart '' W := fun q hq => by
    rw [(hρM q hq).1]
    exact image_mono ((hρN q hq).trans fun p hp => Or.inr (mem_iUnion₂.2 ⟨q, hq, hp⟩))
  have himQ : d.chart '' W ⊆ d.chart '' d.Q := image_mono hWQ
  have hmQ : ∀ (φ : SupportedIsotopy I M), φ.support ⊆ d.chart '' W → ∀ t p,
      p ∉ d.chart '' d.Q → φ.toFun t p = p := fun φ hφ t p hp =>
    φ.fixed t p fun hh => hp (himQ (hφ hh))
  set f : Finset (ℝ × ℂ) → G := fun T =>
    cornerSum h fun u => d.moved ((StM T).toFun 1) (B.toFun 1) ∘ F u
  -- one flip
  have hflip : ∀ r ∈ Yf, ∀ T, r ∉ T → f (insert r T) - f T ∈ Gen := by
    intro r hr T hrT
    have hmem : ∀ x ∈ d.outParams S, (RM r T).toFun 1 (S x) =
        d.chart ((Rest r T).toFun 1 (α x)) := fun x hx => by
      have hxQ := (d.coords_mem_support hx.2.1).1
      rw [← hRM r T 1 _ (d.coords_mem hxQ), d.chart_coords hxQ]
    have hrestQ : ∀ p ∈ d.Q, (Rest r T).toFun 1 p ∈ d.Q := fun p hp => by
      by_cases hm : p ∈ (Rest r T).support
      · exact hWQ (hRestN r T ((Rest r T).mapsTo_support 1 hm))
      · rwa [(Rest r T).fixed 1 p hm]
    have hρQ : ∀ om, ∀ p ∈ d.Q, (ρ r).toFun om p ∈ d.Q := fun om p hp => by
      by_cases hm : p ∈ (ρ r).support
      · exact ((hρN r hr).trans ((hNP r).trans inter_subset_left)) ((ρ r).mapsTo_support om hm)
      · rwa [(ρ r).fixed om p hm]
    have hpt : ∀ p, (StM (insert r T)).toFun 1 p = (ρM r).toFun 1 ((RM r T).toFun 1 p) ∧
        (StM T).toFun 1 p = (ρM r).toFun (-1) ((RM r T).toFun 1 p) := by
      intro p
      by_cases hp : p ∈ d.chart '' d.Q
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hStM _ 1 q hq, hStM _ 1 q hq, hRM r T 1 q hq,
          (hρM r hr).2 1 _ (hrestQ q hq), (hρM r hr).2 (-1) _ (hrestQ q hq)]
        exact ⟨congrArg _ (hStRest r hr T hrT q).1, congrArg _ (hStRest r hr T hrT q).2⟩
      · rw [hmQ _ (hStW _) 1 p hp, hmQ _ (hStW _) 1 p hp, hmQ _ (hRW r T) 1 p hp,
          hmQ _ (hρW r hr) 1 p hp, hmQ _ (hρW r hr) (-1) p hp]
        exact ⟨rfl, rfl⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hrx, hry⟩ := (hYf r).1 hr
    obtain ⟨hrest, hρr, hmeet⟩ := hlocal r hr T
    have hrQ : r ∈ d.Q := hry ▸ d.coords_mem (hyQ y₀ hy₀)
    have hxU : S x₀ ∉ d.U := hS.notMem_U hx₀
    have hrP : d.chart r ∈ d.P := by
      rw [← hry, show d.chart (b y₀) = B.toFun 1 (S y₀) from d.chart_coords (hyQ y₀ hy₀)]
      exact hland y₀ hy₀.1
        ((meeting_iff hx₀ hy₀).1 (hrx.trans hry.symm) ▸ d.kM.mapsTo_support v₀ hx₀.2.1)
    have hpre : d.k.invFun v₀ r = α x₀ := by rw [← hrx, d.k.left_inv]
    have hAx₀ : (RM r T).toFun 1 (S x₀) = d.chart r := by
      rw [hmem x₀ hx₀]
      congr 1
      have := hrest.self_of_nhds
      rw [hpre] at this
      rw [this, hrx]
    have hBy₀ : B.toFun 1 (S y₀) = d.chart r := by rw [← hry]; exact
        (d.chart_coords (hyQ y₀ hy₀)).symm
    have hmeetM : ∀ (om : ℝ) (x y : CurveParam a c), S x ∉ d.U → S y ∈ d.U →
        ((ρM r).toFun om ((RM r T).toFun 1 (S x)) = B.toFun 1 (S y) ↔
          om = 0 ∧ SameParam x x₀ ∧ SameParam y y₀) := by
      intro om x y hx hy
      constructor
      · intro he
        have hBU' : B.toFun 1 (S y) ∈ d.U := by
          by_cases hs : S y ∈ B.support
          · exact interior_subset (hBU (B.mapsTo_support 1 hs))
          · rwa [B.fixed 1 _ hs]
        have hxK : S x ∈ d.kM.support := by
          by_contra hn
          have hW : S x ∉ d.chart '' W := fun hW => (himW hW).elim hn fun hP =>
            hx (interior_subset (d.closure_P_subset (subset_closure hP)).2)
          rw [(RM r T).fixed 1 _ fun hh => hW (hRW r T hh),
            (ρM r).fixed om _ fun hh => hW (hρW r hr hh)] at he
          exact hx (he ▸ hBU')
        obtain ⟨x', hx', hxx⟩ := hS.exists_outParam hx hxK
        obtain ⟨y', hy', hyy⟩ := hS.exists_inParam hy
        rw [hS.same x x' hxx, hS.same y y' hyy] at he
        have hq : (ρ r).toFun om ((Rest r T).toFun 1 (α x')) ∈ W := by
          have h0 : (Rest r T).toFun 1 (α x') ∈ W := by
            by_cases hm : α x' ∈ (Rest r T).support
            · exact hRestN r T ((Rest r T).mapsTo_support 1 hm)
            · rw [(Rest r T).fixed 1 _ hm]; exact Or.inl (d.coords_mem_support hx'.2.1).2
          by_cases hm : (Rest r T).toFun 1 (α x') ∈ (ρ r).support
          · exact Or.inr (mem_iUnion₂.2 ⟨r, hr, hρN r hr ((ρ r).mapsTo_support om hm)⟩)
          · rwa [(ρ r).fixed om _ hm]
        have hxQ := (d.coords_mem_support hx'.2.1).1
        rw [hmem x' hx', (hρM r hr).2 om _ (hrestQ _ (d.coords_mem hxQ))] at he
        have hyl : y' ∈ d.landParams B S := by
          refine ⟨hy', ?_⟩
          show B.toFun 1 (S y') ∈ d.kM.support ∪ closure d.P
          rw [← he]
          exact union_subset_union le_rfl subset_closure (himW (mem_image_of_mem _ hq))
        obtain ⟨h1, h2, h3⟩ := (hmeet om x' hx' y' hyl).1 (by
          rw [hbdef]; simp only; rw [← he, d.coords_chart (hWQ hq)])
        refine ⟨h1, hxx.trans (hS.sameParam_of_eq x' x₀ (d.kM_subset hx'.2.1) ?_),
          hyy.trans (hS.sameParam_of_eq y' y₀ (d.U_subset hy'.2) ?_)⟩
        · have : α x' = α x₀ := (LeftInverse.injective (d.k.left_inv v₀)) (h2.trans hrx.symm)
          rw [← d.chart_coords hxQ, ← d.chart_coords (d.coords_mem_support hx₀.2.1).1]
          exact congrArg _ this
        · refine (LeftInverse.injective (B.left_inv 1)) ?_
          rw [hBy₀, ← he]
          refine congrArg _ ?_
          refine Eq.trans ?_ h3
          rw [hbdef]; simp only; rw [← he, d.coords_chart (hWQ hq)]
      · rintro ⟨rfl, hxx, hyy⟩
        rw [hS.same x x₀ hxx, hS.same y y₀ hyy, (ρM r).map_zero, hAx₀, hBy₀]
    -- the frame
    have hxQ := (d.coords_mem_support hx₀.2.1).1
    have hx₀c := coord_mem_componentDomain hS.proper (hinterior hxQ)
    have hy₀c := coord_mem_componentDomain hS.proper (hyint y₀ hy₀)
    have hKx : d.k.toFun v₀ (d.coords (S x₀)) = r := hrx
    have vx : velocity I ((RM r T).toFun 1 ∘ S) x₀ = mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r
        (fderiv ℝ (uncurry d.k.toFun) (v₀, α x₀)
          (0, deriv (d.curveAt id S x₀) (coord x₀))) := by
      have hev : ∀ᶠ q in 𝓝 (d.coords (S x₀)),
          (RM r T).toFun 1 (d.chart q) = d.chart (d.k.toFun v₀ q) := by
        rw [hpre] at hrest
        filter_upwards [hrest, d.isOpen_Q.mem_nhds (d.coords_mem hxQ)] with q h1 h2
        rw [hRM r T 1 q h2, h1]
      rw [d.velocity_carried hS ((RM r T).contMDiff 1) hx₀c hxQ v₀ hev, hKx]
    have vy : velocity I (B.toFun 1 ∘ S) y₀ = mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r
        (deriv (d.curveAt (B.toFun 1) S y₀) (coord y₀)) := by
      rw [d.velocity_moved hS (B.contMDiff 1) hy₀c (hyQ y₀ hy₀),
        show d.coords (B.toFun 1 (S y₀)) = r from hry]
    set v := pointVelocity d.k v₀ r
    set c₀ := deriv pushRate 0
    have hc₀ : c₀ ≠ 0 := by
      have : HasDerivAt pushRate (1 / (1 + (0 : ℝ) ^ 2) / Real.arctan 1) 0 :=
        (Real.hasDerivAt_arctan 0).div_const _
      rw [show c₀ = _ from this.deriv, Real.arctan_one]
      positivity
    have hv : v = fderiv ℝ (uncurry d.k.toFun) (v₀, α x₀) (1, 0) := by rw [← hpre]; rfl
    obtain ⟨sgn, hsgn1, hpos⟩ := d.exists_sign_isPositiveFrame hrQ
      (hreg x₀ hx₀ y₀ hy₀ ((meeting_iff hx₀ hy₀).1 (hrx.trans hry.symm)))
      (s := δ * c₀) (mul_ne_zero hδ.ne' hc₀)
    have dd : mfderiv 𝓘(ℝ, ℝ) I (fun om => (ρM r).toFun (sgn * om)
        ((RM r T).toFun 1 (S x₀))) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) I d.chart r ((sgn * (δ * c₀)) • v) := by
      have h1 : HasDerivAt (fun om : ℝ => δ * pushRate (sgn * om)) (sgn * (δ * c₀)) 0 := by
        have h2 : HasDerivAt (fun om : ℝ => pushRate (sgn * om)) (c₀ * sgn) 0 :=
          ((contDiff_pushRate.differentiable (by simp) 0).hasDerivAt).comp_of_eq 0
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul sgn) (by simp)
        rw [show sgn * (δ * c₀) = δ * (c₀ * sgn) by ring]
        exact h2.const_mul δ
      rw [← d.mfderiv_chart_line hrQ h1 (by simp)]
      congr 2
      funext om
      rw [hAx₀, (hρM r hr).2 _ r hrQ, hρr]
    have hframe : IsPositiveFrame o (B.toFun 1 (S y₀))
        ![velocity I ((RM r T).toFun 1 ∘ S) x₀, velocity I (B.toFun 1 ∘ S) y₀,
          mfderiv 𝓘(ℝ, ℝ) I (fun om => (ρM r).toFun (sgn * om)
            ((RM r T).toFun 1 (S x₀))) 0 (1 : ℝ)] := by
      rw [vx, vy, dd, hBy₀, hv]
      exact hpos
    have hρR : ((ρM r).reparam (s := fun om => sgn * om) (contDiff_const.mul contDiff_id)
        (mul_zero _)).support ⊆ d.chart '' W := hρW r hr
    have key := flip_mem (d := d) hinv hforb hBU hBAv hF hst hS hhom hGen
      (A := RM r T) (ρ := (ρM r).reparam (s := fun om => sgn * om)
        (contDiff_const.mul contDiff_id) (mul_zero _))
      ((hRW r T).trans hWR) (hWAv.mono_left (hRW r T))
      (fun p hp hf hh => hWf p hp hf (hRW r T hh))
      (hρR.trans hWR) (hWAv.mono_left hρR) (fun p hp hf hh => hWf p hp hf (hρR hh))
      (hβc _ hrP)
      (by
        rw [SupportedIsotopy.reparam_support, (hρM r hr).1]
        rintro _ ⟨p, hp, rfl⟩
        have := (hρN r hr hp).2
        simp only [mem_preimage, if_pos hrP] at this
        exact interior_subset this)
      (hψAv _ hrP) (hψβ _ hrP) (hψR _ hrP) hxU hy₀.1.2
      (fun om x y hx hy => by
        rw [SupportedIsotopy.reparam_toFun, hmeetM (sgn * om) x y hx hy, mul_eq_zero,
          or_iff_right (by rcases hsgn1 with h | h <;> rw [h] <;> norm_num)])
      hframe
    have e1 : f (insert r T) = cornerSum h fun u =>
        d.moved ((ρM r).toFun 1 ∘ (RM r T).toFun 1) (B.toFun 1) ∘ F u := by
      simp only [f]; congr 1; funext u; congr 2; funext p; exact (hpt p).1
    have e2 : f T = cornerSum h fun u =>
        d.moved ((ρM r).toFun (-1) ∘ (RM r T).toFun 1) (B.toFun 1) ∘ F u := by
      simp only [f]; congr 1; funext u; congr 2; funext p; exact (hpt p).2
    rw [e1, e2]
    rcases hsgn1 with hs | hs
    · simpa [hs, SupportedIsotopy.reparam_toFun, Function.comp_def] using key
    · simpa [hs, SupportedIsotopy.reparam_toFun, Function.comp_def] using Gen.neg_mem key
  have htele : ∀ T, T ⊆ Yf → f T - f ∅ ∈ Gen := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert r T hrT ih =>
      have := Gen.add_mem (hflip r (hT (Finset.mem_insert_self r T)) T hrT)
        (ih fun q hq => hT (Finset.mem_insert_of_mem hq))
      simpa using this
  -- the two ends
  have hfreev : ∀ v, (∀ x ∈ d.outParams S, ∀ y ∈ d.landParams B S, d.k.toFun v (α x) ≠ b y) →
      d.IsFreeTime B S v := fun v hv x hx y hy he =>
    hv x hx y (mem_landParams_of_meet hx hy he)
      ((meeting_iff hx (mem_landParams_of_meet hx hy he)).2 he)
  have hend : ∀ (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) (T : Finset (ℝ × ℂ)) (v : ℝ),
      φ.support ⊆ d.freeCoords → (∀ t, ∀ y ∈ d.landParams B S, φ.toFun t (b y) = b y) →
      (∀ t p, p ∉ d.k.support → (∀ q ∈ Yf, p ∉ N q) → φ.toFun t p = p) →
      (∀ x ∈ d.outParams S, φ.toFun 1 ((St T).toFun 1 (α x)) = d.k.toFun v (α x)) →
      d.sumAt B h F v = f T := by
    intro φ T v hφV hφb hφf hφ
    obtain ⟨φM, hφs, hφM⟩ := d.exists_pushed φ (hφV.trans inter_subset_left)
    have hφAv : Disjoint φM.support d.Av := by
      rw [hφs, disjoint_left]; rintro _ ⟨q, hq, rfl⟩; exact (hφV hq).2
    have hφW : ∀ p, p ∉ d.chart '' W → φM.toFun 1 p = p := by
      intro p hp
      by_cases hpQ : p ∈ d.chart '' d.Q
      · obtain ⟨q, hq, rfl⟩ := hpQ
        rw [hφM 1 q hq, hφf 1 q (fun hk => hp ⟨q, Or.inl hk, rfl⟩)
          fun q' hq' hN' => hp ⟨q, Or.inr (mem_iUnion₂.2 ⟨q', hq', hN'⟩), rfl⟩]
      · exact φM.fixed 1 p fun hh => hpQ (image_mono (hφV.trans inter_subset_left) (hφs ▸ hh))
    let kv := d.kM.reparam (s := fun t : ℝ => v * t) (contDiff_const.mul contDiff_id) (mul_zero v)
    have hkv : kv.toFun 1 = d.kM.toFun v := funext fun p => by simp [kv]
    show cornerSum h (fun u => d.moved (d.kM.toFun v) (B.toFun 1) ∘ F u) = _
    rw [← hkv]
    refine d.cornerSum_moved_congr hinv hforb (fun u x hR => ?_) (A' := kv) (B' := B)
      (hWAv.mono_left (hStW T)) hBAv φM hφAv (fun x _ hU => ?_) (fun x _ hU => ?_) fun p hp => ?_
    · obtain ⟨D, -, hDR, hmove⟩ := hst
      exact by_contra fun hne => disjoint_left.1 hDR (hmove u x hne).1 hR
    · obtain ⟨y, hy, hxy⟩ := hS.exists_inParam hU
      rw [show F 0 x = S y from hS.same x y hxy]
      by_cases hW : B.toFun 1 (S y) ∈ d.chart '' W
      · have hyl : y ∈ d.landParams B S :=
          ⟨hy, union_subset_union le_rfl subset_closure (himW hW)⟩
        rw [← d.chart_coords (hyQ y hyl), hφM 1 _ (d.coords_mem (hyQ y hyl))]
        exact congrArg _ (hφb 1 y hyl)
      · exact hφW _ hW
    · rw [hkv]
      by_cases hK : F 0 x ∈ d.kM.support
      · obtain ⟨x', hx', hxx⟩ := hS.exists_outParam hU hK
        rw [show F 0 x = S x' from hS.same x x' hxx]
        have hxQ := (d.coords_mem_support hx'.2.1).1
        have hStQ : (St T).toFun 1 (α x') ∈ d.Q := by
          by_cases hm : α x' ∈ (St T).support
          · exact hWQ (hStN T ((St T).mapsTo_support 1 hm))
          · rw [(St T).fixed 1 _ hm]; exact d.coords_mem hxQ
        rw [← d.chart_coords hxQ, hStM T 1 _ (d.coords_mem hxQ), hφM 1 _ hStQ,
          d.kM_chart v _ (d.coords_mem hxQ)]
        exact congrArg _ (hφ x' hx')
      · have hW : F 0 x ∉ d.chart '' W := fun hW => (himW hW).elim hK fun hP =>
          hU (interior_subset (d.closure_P_subset (subset_closure hP)).2)
        rw [(StM T).fixed 1 _ fun hh => hW (hStW T hh), hφW _ hW, d.kM.fixed v _ hK]
    · have hW : p ∉ d.chart '' W := fun hW => hp (hWR hW)
      rw [(StM T).fixed 1 _ fun hh => hW (hStW T hh), hφW _ hW, hkv,
        d.kM.fixed v _ fun hh => hp (d.kM_subset hh)]
  refine ⟨hfreev _ fun x hx y hy => (hfree x hx y hy).1,
    hfreev _ fun x hx y hy => (hfree x hx y hy).2, ?_⟩
  rw [hend φp Yf _ hφpV hφpb hφpf hφp, hend φm ∅ _ hφmV hφmb hφmf hφm]
  exact htele Yf Finset.Subset.rfl

include hinv hforb hBAv hst hS in
/-- Between two times with no meeting between them the signed sum does not change. -/
theorem sumAt_eq_of_free {v v' : ℝ} (hvv : v ≤ v')
    (hgood : ∀ w ∈ Icc v v', d.IsFreeTime B (F 0) w) :
    d.sumAt B h F v' = d.sumAt B h F v := by
  set S := F 0
  have hA : IsCompact ((fun x => d.coords (S x)) '' d.outParams S) :=
    hS.isCompact_outParams.image_of_continuousOn hS.continuousOn_out
  have hb : IsCompact ((fun y => d.coords (B.toFun 1 (S y))) '' d.landParams B S) :=
    (hS.isCompact_landParams B).image_of_continuousOn (hS.continuousOn_land B)
  obtain ⟨φ, hφV, hφb, hφfix, hφ⟩ := SupportedIsotopy.exists_carry
    (κ := fun w q => d.k.toFun w q) (κ' := fun w q => d.k.invFun w q)
    (contDiff_uncurry d.k) (contDiff_uncurry_inv d.k) d.k.left_inv d.k.right_inv hvv hA
    hb.isClosed d.isOpen_freeCoords
    (by
      rintro w hw _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact hgood w hw x hx y hy.1 ((meeting_iff hx hy).1 he.symm))
    (by
      rintro w - _ ⟨x, hx, rfl⟩
      exact d.support_k_subset_freeCoords
        (d.k.mapsTo_support w (d.coords_mem_support hx.2.1).2))
  obtain ⟨φM, hφs, hφM⟩ := d.exists_pushed φ (hφV.trans inter_subset_left)
  have hφAv : Disjoint φM.support d.Av := by
    rw [hφs, disjoint_left]; rintro _ ⟨q, hq, rfl⟩; exact (hφV hq).2
  have hφK : ∀ p, p ∉ d.kM.support → φM.toFun 1 p = p := by
    intro p hp
    by_cases hpQ : p ∈ d.chart '' d.Q
    · obtain ⟨q, hq, rfl⟩ := hpQ
      rw [hφM 1 q hq, hφfix 1 q fun w _ => d.k.fixed w q
        fun hk => hp (d.support_kM.symm ▸ mem_image_of_mem _ hk)]
    · exact φM.fixed 1 p fun hh => hpQ (image_mono (hφV.trans inter_subset_left) (hφs ▸ hh))
  let kr := fun w : ℝ =>
    d.kM.reparam (s := fun t : ℝ => w * t) (contDiff_const.mul contDiff_id) (mul_zero w)
  have hkr : ∀ w, (kr w).toFun 1 = d.kM.toFun w := fun w => funext fun p => by simp [kr]
  show cornerSum h (fun u => d.moved (d.kM.toFun v') (B.toFun 1) ∘ F u) =
    cornerSum h (fun u => d.moved (d.kM.toFun v) (B.toFun 1) ∘ F u)
  rw [← hkr v', ← hkr v]
  refine d.cornerSum_moved_congr hinv hforb (fun u x hR => ?_) (A := kr v) (A' := kr v')
    (B := B) (B' := B) d.disjoint_kM hBAv φM hφAv (fun x _ hU => ?_) (fun x _ hU => ?_) fun p
        hp => ?_
  · obtain ⟨D, -, hDR, hmove⟩ := hst
    exact by_contra fun hne => disjoint_left.1 hDR (hmove u x hne).1 hR
  · obtain ⟨y, hy, hxy⟩ := hS.exists_inParam hU
    rw [show F 0 x = S y from hS.same x y hxy]
    by_cases hK : B.toFun 1 (S y) ∈ d.kM.support
    · have hQ' := (d.coords_mem_support hK).1
      conv_lhs => rw [← d.chart_coords hQ', hφM 1 _ (d.coords_mem hQ'),
        hφb 1 _ ⟨y, ⟨hy, Or.inl hK⟩, rfl⟩, d.chart_coords hQ']
    · exact hφK _ hK
  · simp only [hkr]
    by_cases hK : F 0 x ∈ d.kM.support
    · obtain ⟨x', hx', hxx⟩ := hS.exists_outParam hU hK
      rw [show F 0 x = S x' from hS.same x x' hxx]
      have hxQ := (d.coords_mem_support hx'.2.1).1
      rw [← d.chart_coords hxQ, d.kM_chart v _ (d.coords_mem hxQ),
        d.kM_chart v' _ (d.coords_mem hxQ), hφM 1 _ (d.k_mem (d.coords_mem hxQ)),
        hφ _ ⟨x', hx', rfl⟩]
    · rw [d.kM.fixed v _ hK, d.kM.fixed v' _ hK, hφK _ hK]
  · simp only [hkr]
    rw [d.kM.fixed v _ fun hh => hp (d.kM_subset hh), d.kM.fixed v' _ fun hh => hp (d.kM_subset hh),
      hφK _ fun hh => hp (d.kM_subset hh)]

omit [CompleteSpace E] in
include hS in
/-- Times without meetings form an open set. -/
theorem isOpen_freeTimes : IsOpen {v | d.IsFreeTime B (F 0) v} := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  have hc : Continuous fun p : ℝ × (CurveParam a c × CurveParam a c) =>
      (d.kM.toFun p.1 (F 0 p.2.1), B.toFun 1 (F 0 p.2.2)) :=
    (d.kM.contMDiff_toFun.continuous.comp (continuous_fst.prodMk
      (hS.continuous.comp continuous_snd.fst))).prodMk
      ((B.contMDiff 1).continuous.comp (hS.continuous.comp continuous_snd.snd))
  have key := (hS.isCompact_outParams.prod hS.isCompact_inParams
    ).eventually_forall_of_forall_eventually (x₀ := v)
    (P := fun w q => d.kM.toFun w (F 0 q.1) ≠ B.toFun 1 (F 0 q.2)) fun q hq =>
      hc.continuousAt.preimage_mem_nhds
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (show (d.kM.toFun v (F 0 q.1), B.toFun 1 (F 0 q.2)) ∈ {y : M × M | y.1 ≠ y.2} from
            hv q.1 hq.1 q.2 hq.2))
  filter_upwards [key] with w hw x hx y hy
  exact hw (x, y) ⟨hx, hy⟩

end Jump

include hinv hforb in
/-- **The crossing lemma.** -/
theorem sub_mem [FiniteDimensional ℝ E]
    (hF : Link.vassilievFiltration.IsUnfolding o F A₀ B₀) (hst : IsStatic F d.R)
    (hfree : ∀ x y, F 0 x ∉ d.U → F 0 y ∈ d.U →
      d.kM.toFun 1 (F 0 x) ≠ d.g.toFun 1 (F 0 y))
    {S₀ : CurveParam a c → M} (hhom : CurveHomotopic (F 0) S₀) {Gen : AddSubgroup G}
    (hGen : ∀ (F' : (Fin (j + 1) → ℝ) → CurveParam a c → M)
      (A' B' : Fin (j + 1) → CurveParam a c),
      Link.vassilievFiltration.IsUnfolding o F' A' B' → CurveHomotopic (F' 0) S₀ →
      (∀ u x, F' u x ∉ d.Av) → IsStatic F' d.R' → cornerSum h F' ∈ Gen) :
    (cornerSum h fun u => d.moved (d.kM.toFun 1) (d.g.toFun 1) ∘ F u) -
      (cornerSum h fun u => d.g.toFun 1 ∘ F u) ∈ Gen := by
  have hS := isAdmissible_zero hF hforb hst hfree
  obtain ⟨B, hBU, hBAv, hland, hreg, ⟨ψ₀, hψ₀, hψ₀e⟩, ψ₁, hψ₁, hψ₁R, hψ₁in, hψ₁out⟩ :=
    CrossingData.exists_translation hS
  have hmove : ∀ u x, F u x ∈ d.R → F u x = F 0 x := fun u x hR => by
    obtain ⟨D, -, hDR, hm⟩ := hst
    exact by_contra fun hne => disjoint_left.1 hDR (hm u x hne).1 hR
  -- the two ends
  have e0 : d.sumAt B h F 0 = cornerSum h fun u => d.g.toFun 1 ∘ F u := by
    show cornerSum h (fun u => d.moved (d.kM.toFun 0) (B.toFun 1) ∘ F u) = _
    refine Finset.sum_congr rfl fun ε _ => congrArg _ ?_
    show h (d.moved (d.kM.toFun 0) (B.toFun 1) ∘ F (corner ε)) = h (d.g.toFun 1 ∘ F (corner ε))
    rw [moved_zero hBU]
    have e : B.toFun 1 ∘ F (corner ε) = ψ₀.toFun 1 ∘ (d.g.toFun 1 ∘ F (corner ε)) :=
      funext fun x => (hψ₀e _).symm
    rw [e]
    exact hinv ψ₀ hψ₀ _ fun x =>
      notMem_of_disjoint d.g d.disjoint_g (fun hh => hforb _ x (d.Av_subset hh)) 1
  have e1 : d.sumAt B h F 1 = cornerSum h fun u =>
      d.moved (d.kM.toFun 1) (d.g.toFun 1) ∘ F u := by
    refine d.cornerSum_moved_congr hinv hforb hmove (A' := d.kM) (B' := B) d.disjoint_kM
      d.disjoint_g ψ₁ hψ₁ (fun x _ hU => hψ₁in x hU) (fun x _ hU => hψ₁out x hU) fun p hp => ?_
    rw [d.kM.fixed 1 p fun hh => hp (d.kM_subset hh), ψ₁.fixed 1 p fun hh => hp (hψ₁R hh)]
  have hgood0 : d.IsFreeTime B (F 0) 0 := fun x hx y hy he => by
    rw [d.kM.map_zero] at he
    refine hS.notMem_U hx (he ▸ ?_)
    by_cases hs : F 0 y ∈ B.support
    · exact interior_subset (hBU (B.mapsTo_support 1 hs))
    · rw [B.fixed 1 _ hs]; exact hy.2
  have hgood1 : d.IsFreeTime B (F 0) 1 := fun x hx y hy he => by
    rw [← hψ₁in y hy.2, ← hψ₁out x (hS.notMem_U hx)] at he
    exact hfree x y (hS.notMem_U hx) hy.2 (LeftInverse.injective (ψ₁.left_inv 1) he)
  -- the class modulo the allowed elements near each time
  set q : ℝ → G ⧸ Gen := fun v => QuotientAddGroup.mk (d.sumAt B h F v) with hq
  have hside : ∀ v₀, ∃ z, ∀ᶠ v in 𝓝[≠] v₀, q v = z := by
    intro v₀
    obtain ⟨ε, (hε : 0 < ε), hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (eventually_jump hinv hforb hBU hBAv hF hst hS hhom hGen hland v₀ (hreg v₀))
    have hr : ∀ δ ∈ Ioo 0 ε, q (v₀ + δ) = q (v₀ + ε / 2) := by
      intro δ hδ
      have hm : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
      rcases le_total δ (ε / 2) with hle | hle
      · refine congrArg (QuotientAddGroup.mk (s := Gen))
            (sumAt_eq_of_free hinv hforb hBAv hst hS (by linarith) ?_).symm
        intro w hw
        have := (hsub (show w - v₀ ∈ Ioo 0 ε from ⟨by linarith [hw.1, hδ.1],
          by linarith [hw.2, hm.2]⟩)).1
        rwa [add_sub_cancel] at this
      · refine congrArg (QuotientAddGroup.mk (s := Gen))
            (sumAt_eq_of_free hinv hforb hBAv hst hS (by linarith) ?_)
        intro w hw
        have := (hsub (show w - v₀ ∈ Ioo 0 ε from ⟨by linarith [hw.1, hm.1],
          by linarith [hw.2, hδ.2]⟩)).1
        rwa [add_sub_cancel] at this
    have hl : ∀ δ ∈ Ioo 0 ε, q (v₀ - δ) = q (v₀ + δ) := fun δ hδ =>
      QuotientAddGroup.eq.2 (by simpa [neg_add_eq_sub] using (hsub hδ).2.2)
    refine ⟨q (v₀ + ε / 2), ?_⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (show v₀ - ε < v₀ by linarith) (show v₀ < v₀ + ε by linarith)]
      with v hv hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hδ : v₀ - v ∈ Ioo 0 ε := ⟨by linarith, by linarith [hv.1]⟩
      have := hl _ hδ
      rw [sub_sub_cancel] at this
      rw [this, hr _ hδ]
    · have hδ : v - v₀ ∈ Ioo 0 ε := ⟨by linarith, by linarith [hv.2]⟩
      have := hr _ hδ
      rwa [add_sub_cancel] at this
  choose z hz using hside
  have hconst : IsLocallyConstant z := by
    refine (IsLocallyConstant.iff_eventually_eq z).2 fun v₀ => ?_
    have h0 := eventually_nhdsWithin_iff.1 (hz v₀)
    filter_upwards [h0.eventually_nhds] with v hv
    by_cases hne : v = v₀
    · rw [hne]
    have h1 : ∀ᶠ w in 𝓝[≠] v, q w = z v₀ := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hv, isOpen_ne.mem_nhds hne] with w hw hw'
      exact hw hw'
    obtain ⟨w, hw1, hw2⟩ := ((hz v).and h1).exists
    rw [← hw1, hw2]
  have hat : ∀ v, d.IsFreeTime B (F 0) v → z v = q v := by
    intro v hv
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_freeTimes hS).mem_nhds hv)
    have h1 : ∀ᶠ w in 𝓝[≠] v, q w = q v := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Metric.ball_mem_nhds v hε] with w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
      rcases le_total v w with hle | hle
      · refine congrArg (QuotientAddGroup.mk (s := Gen))
            (sumAt_eq_of_free hinv hforb hBAv hst hS hle fun s hs => hball ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, hw.2]
      · refine congrArg (QuotientAddGroup.mk (s := Gen))
            (sumAt_eq_of_free hinv hforb hBAv hst hS hle fun s hs => hball ?_).symm
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, hw.1]
    obtain ⟨w, hw1, hw2⟩ := ((hz v).and h1).exists
    rw [← hw1, hw2]
  have key : q 1 = q 0 := by
    rw [← hat 1 hgood1, ← hat 0 hgood0]
    exact hconst.apply_eq_of_preconnectedSpace 1 0
  rw [← e1, ← e0]
  exact (QuotientAddGroup.eq_iff_sub_mem).1 key

end CrossingData

end Clasper.TreeSurgery
