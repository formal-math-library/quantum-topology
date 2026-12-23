import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints
import Mathlib.Topology.Covering.Basic

/-!
# A finite covering as links

Let `B` and `B₁` be bundles of rank `n + 1` and `n`, `proj₁ : E → X₁` a finite covering of the
base of `B₁`, `ι : E → ℝ^r` a map that separates the points of each fibre, and `V` a map that sends
a point of `E`, a radial component and a vector of `B₁` at its label into `B`, by a linear
isomorphism at every point.  Then the covering, embedded by `ι`, is the links of a datum of length
one: the laws of a datum add nothing to those of a bundle of finite sets with structures.

## Main results

* `CobordismSingularities.CoveringLink.exists_datum`: this datum.
-/

open Bundle HigherBord Filter

open scoped ContDiff Topology

namespace CobordismSingularities.CoveringLink

variable {n r : ℕ} {B : StratumBundle (n + 1)} {B₁ : StratumBundle n}
  {E : Type} [TopologicalSpace E] {proj₁ : E → B₁.Base} {ι : E → Fin r → ℝ}
  {V : E × (ℝ × B₁.Total) → B.Total}

/-- The links: over a label the points of the fibre, embedded, at rest, with their values. -/
def linkSet (proj₁ : E → B₁.Base) (ι : E → Fin r → ℝ) (V : E × (ℝ × B₁.Total) → B.Total) :
    Set ((PointVector × (ℝ × B₁.Total)) × B.Total) :=
  {z | ∃ a, proj₁ a = z.1.2.2.proj ∧ z.1.1 = (extendZero r (ι a), 0) ∧ z.2 = V (a, z.1.2)}

/-- The shape of length one of the links. -/
def shape (proj₁ : E → B₁.Base) (ι : E → Fin r → ℝ) (V : E × (ℝ × B₁.Total) → B.Total) :
    StructuredShape (n + 1) 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => B | ⟨1, _⟩ => B₁,
    fun i j => match i, j with | ⟨0, _⟩, ⟨0, _⟩ => linkSet proj₁ ι V,
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- A box at any place of `ℝ^r` with a constant structure. -/
theorem exists_boxAt {r d : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [TopologicalSpace (TotalSpace F W)] [∀ x, TopologicalSpace (W x)] [FiberBundle F W]
    [VectorBundle ℝ F W] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    {K : Fin d → ℕ} {l : ℕ} (I : ∀ c : Fin d, IntSimplex (K c) l) (v : Fin r → ℝ) (x : X)
    (g : (Fin d → ℝ) ≃ₗ[ℝ] W x) :
    ∃ τ : StrSimplex F W r d d K l, τ.I = I ∧ ∀ z, z ∈ τ.graphInf ↔
      z.1.1.1 = extendZero r v ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨x, g z.1.2.2⟩ := by
  induction r with
  | zero =>
    refine ⟨StrSimplex.box I x g, rfl, fun z => (StrSimplex.mem_graphInf_box I x g z).trans ?_⟩
    have h : extendZero 0 v = 0 := funext fun c => by simp [extendZero]
    rw [h]
  | succ r ih =>
    obtain ⟨τ, hI, hτ⟩ := ih fun c => v c.succ
    have hv : shiftInf (v 0) (extendZero r fun c => v c.succ) = extendZero (r + 1) v :=
      (extendZero_eq_shiftInf v rfl).symm
    have h0 : shiftInf (0 : ℝ) 0 = 0 := funext fun c => by cases c <;> rfl
    refine ⟨τ.shift (v 0), hI, fun z => ?_⟩
    rw [StrSimplex.graphInf_shift]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (hτ u).1 hu
      exact ⟨(congrArg (shiftInf (v 0)) h1).trans hv, h2, (congrArg (shiftInf 0) h3).trans h0, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(((extendZero r fun c => v c.succ, z.1.1.2), (0, z.1.2.2)), z.2),
        (hτ _).2 ⟨rfl, h2, rfl, h4⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (hv.trans h1.symm) rfl)
        (Prod.ext (h0.trans h3.symm) rfl)) rfl

omit [TopologicalSpace E] in
/-- Read through any frame the fibre of the covering is a fibre of links. -/
theorem isLinkFibre_shape (hfin : ∀ x, (proj₁ ⁻¹' {x}).Finite)
    (hinj : ∀ a a', proj₁ a = proj₁ a' → ι a = ι a' → a = a')
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (proj₁ a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨proj₁ a, w⟩)) = ⟨y, e (b, w)⟩)
    (α : OrthonormalFrameB (n + 1 - (((0 : Fin 1) : ℕ) + 1))
      ((shape proj₁ ι V).bundle (Fin.succ 0)).Fiber) :
    (shape proj₁ ι V).IsLinkFibre 0 α := by
  suffices main : ∀ (x : B₁.Base) (b₀ : OrthonormalBasis (Fin n) ℝ (B₁.Fiber x)),
      (shape proj₁ ι V).IsLinkFibre 0 (OrthonormalFrameB.mk x b₀) from main α.proj α.basis
  intro x b₀
  let I := linkIntervals (n + 1) 0
  have hdir : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      linkDirection (n + 1) 0 b v = Fin.cons b fun a => v a := fun b v => by
    funext d
    refine Fin.cases ?_ (fun a => ?_) d <;> simp [linkDirection]
  have hval : ∀ a : proj₁ ⁻¹' {x}, ∃ (y : B.Base) (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] B.Fiber y),
      ∀ b v, V (a.1, (b, ⟨x, b₀.repr.symm v⟩)) = ⟨y, g (linkDirection (n + 1) 0 b v)⟩ := by
    rintro ⟨a, ha⟩
    obtain rfl : proj₁ a = x := ha
    obtain ⟨y, e, he⟩ := hlin a
    refine ⟨y, ((Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).symm.trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
        b₀.repr.symm.toLinearEquiv))).trans e, fun b v => (he b _).trans ?_⟩
    rw [hdir]
    simp [Fin.consLinearEquiv]
  choose y g hg using hval
  choose τ hτI hτ using fun a : proj₁ ⁻¹' {x} =>
    exists_boxAt (F := EuclideanSpace ℝ (Fin (n + 1))) (W := B.Fiber) I (ι a.1) (y a) (g a)
  have := (hfin x).fintype
  let w : Fin (Fintype.card (proj₁ ⁻¹' {x})) ≃ proj₁ ⁻¹' {x} := (Fintype.equivFin _).symm
  have h : IsBundleStratum (j := 0) 0 I fun β => (τ (w β)).graphInf := by
    refine (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨r, fun β => ⟨τ (w β), hτI _, rfl⟩⟩,
      fun β β' hne => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    have h : extendZero r (ι (w β).1) = extendZero r (ι (w β').1) :=
      ((hτ _ z).1 hz).1.symm.trans ((congrArg Prod.fst e).symm.trans ((hτ _ z').1 hz').1)
    exact hne (w.injective (Subtype.ext (hinj _ _ ((w β).2.trans (w β').2.symm)
      (extendZero_injective r h))))
  let c : Fin (Fintype.card (proj₁ ⁻¹' {x}) + 1) → Fin 2 := Fin.cases 0 fun _ => 1
  have key : (fun b : Fin 1 => ⋃ β, ⋃ (_ : c β.succ = b.succ), (τ (w β)).graphInf) =
      fun _ => (shape proj₁ ι V).frameCylinder 0 (OrthonormalFrameB.mk x b₀) 0 := by
    funext b
    obtain rfl : b = 0 := Fin.fin_one_eq_zero b
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨β, -, hz⟩
      obtain ⟨h1, h2, h3, h4⟩ := (hτ _ z).1 hz
      have hu : z.1.2.2 =
          linkDirection (n + 1) 0 (z.1.2.2 0) (WithLp.toLp 2 (Fin.tail z.1.2.2)) :=
        ((hdir _ _).trans (Fin.cons_self_tail z.1.2.2)).symm
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), _, _, hu, (w β).1, (w β).2,
        Prod.ext h1 h3, h4.trans ?_⟩
      exact ((congrArg (fun u => (⟨y (w β), g (w β) u⟩ : B.Total)) hu).trans (hg _ _ _).symm)
    · rintro ⟨h2, -, b, v, hu, a, ha, he, hy⟩
      obtain ⟨β, hβ⟩ := w.surjective ⟨a, ha⟩
      refine ⟨β, by simp [c], (hτ _ z).2 ⟨?_, h2, congrArg Prod.snd he, ?_⟩⟩
      · rw [hβ]
        exact congrArg Prod.fst he
      · rw [hβ]
        exact hy.trans ((hg ⟨a, ha⟩ b v).trans
          (congrArg (fun u => (⟨y _, g ⟨a, ha⟩ u⟩ : B.Total)) hu.symm))
  exact (StructuredShape.isStratified_zero_iff _ _ _ _).2 (key ▸ h.gamma c)

/-- The pairs of a label and an embedded point over it. -/
abbrev Points (proj₁ : E → B₁.Base) (ι : E → Fin r → ℝ) : Type :=
  {p : B₁.Base × (ℕ → ℝ) // ∃ a, proj₁ a = p.1 ∧ extendZero r (ι a) = p.2}

/-- The point of the covering at a pair of a label and an embedded point. -/
noncomputable def pointOf (p : Points proj₁ ι) : E := p.2.choose

omit [TopologicalSpace E] in
/-- It lies over the label and is embedded at the point. -/
theorem pointOf_spec (p : Points proj₁ ι) :
    proj₁ (pointOf p) = p.1.1 ∧ extendZero r (ι (pointOf p)) = p.1.2 :=
  p.2.choose_spec

/-- An embedded covering is recovered continuously from labels and points. -/
theorem continuous_pointOf (hproj₁ : IsCoveringMap proj₁) (hfin : ∀ x, (proj₁ ⁻¹' {x}).Finite)
    (hι : Continuous ι) (hinj : ∀ a a', proj₁ a = proj₁ a' → ι a = ι a' → a = a') :
    Continuous (pointOf (proj₁ := proj₁) (ι := ι)) := by
  have hext : Continuous (extendZero r) := continuous_pi fun c => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hI, U, hxU, hU, -, H, hH⟩ := hproj₁ p₀.1.1
  have := (hfin p₀.1.1).to_subtype
  have hsymm : ∀ (x : U) i, proj₁ (H.symm (x, i)).1 = x.1 := fun x i => by
    rw [← hH, H.apply_symm_apply]
  let i₀ := (H ⟨pointOf p₀, by rw [Set.mem_preimage, (pointOf_spec p₀).1]; exact hxU⟩).2
  let O : Set (Points proj₁ ι) := {p | p.1.1 ∈ U}
  have hO : IsOpen O := hU.preimage (continuous_fst.comp continuous_subtype_val)
  refine ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hxU)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have hmem : ∀ q : O, pointOf q.1 ∈ proj₁ ⁻¹' U := fun q => by
    rw [Set.mem_preimage, (pointOf_spec q.1).1]
    exact q.2
  let idx : O → proj₁ ⁻¹' {p₀.1.1} := fun q => (H ⟨pointOf q.1, hmem q⟩).2
  have hsec : ∀ q : O, pointOf q.1 = (H.symm (⟨q.1.1.1, q.2⟩, idx q)).1 := fun q => by
    have h : H ⟨pointOf q.1, hmem q⟩ = (⟨q.1.1.1, q.2⟩, idx q) :=
      Prod.ext (Subtype.ext ((hH _).trans (pointOf_spec q.1).1)) rfl
    rw [← h, H.symm_apply_apply]
  let s : O → E := fun q => (H.symm (⟨q.1.1.1, q.2⟩, idx q₀)).1
  have hs : Continuous s := continuous_subtype_val.comp (H.symm.continuous.comp
    ((((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk
      _).prodMk continuous_const))
  refine hs.continuousAt.congr ?_
  have hne : ∀ᶠ q : O in 𝓝 q₀, ∀ i : proj₁ ⁻¹' {p₀.1.1}, i ≠ idx q₀ →
      extendZero r (ι (H.symm (⟨q.1.1.1, q.2⟩, i)).1) ≠ q.1.1.2 := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : i = idx q₀
    · exact Eventually.of_forall fun q h => absurd hi h
    have hc : Continuous fun q : O => extendZero r (ι (H.symm (⟨q.1.1.1, q.2⟩, i)).1) :=
      hext.comp (hι.comp (continuous_subtype_val.comp
        (H.symm.continuous.comp ((((continuous_fst.comp continuous_subtype_val).comp
          continuous_subtype_val).subtype_mk _).prodMk continuous_const))))
    have h0 : extendZero r (ι (H.symm (⟨q₀.1.1.1, q₀.2⟩, i)).1) ≠ q₀.1.1.2 := fun h => by
      have h' := extendZero_injective r (h.trans (pointOf_spec q₀.1).2.symm)
      have he := hinj _ _ ((hsymm _ i).trans (pointOf_spec q₀.1).1.symm) h'
      rw [hsec q₀] at he
      exact hi (congrArg Prod.snd (H.symm.injective (Subtype.ext he)))
    filter_upwards [(isOpen_ne_fun hc ((continuous_snd.comp continuous_subtype_val).comp
      continuous_subtype_val)).mem_nhds h0] with q hq _ using hq
  filter_upwards [hne] with q hq
  show (H.symm (⟨q.1.1.1, q.2⟩, idx q₀)).1 = pointOf q.1
  rw [hsec q]
  by_cases hi : idx q = idx q₀
  · rw [hi]
  · refine absurd ?_ (hq (idx q) hi)
    rw [← hsec q]
    exact (pointOf_spec q.1).2

/-- The embedded covering is a bundle of links. -/
theorem isLinkBundle_shape (hproj₁ : IsCoveringMap proj₁) (hfin : ∀ x, (proj₁ ⁻¹' {x}).Finite)
    (hι : Continuous ι) (hinj : ∀ a a', proj₁ a = proj₁ a' → ι a = ι a' → a = a')
    (hV : ContinuousOn V {p | proj₁ p.1 = p.2.2.proj}) : (shape proj₁ ι V).IsLinkBundle 0 := by
  have hp := continuous_pointOf hproj₁ hfin hι hinj
  have hext : Continuous (extendZero r) := continuous_pi fun c => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0, fun (x₀ : B₁.Base) => ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    let P : ↥(Prod.fst '' linkSet proj₁ ι V) → Points proj₁ ι := fun q =>
      ⟨(q.1.2.2.proj, q.1.1.1), by
      obtain ⟨z, ⟨a, ha, he, -⟩, hz⟩ := q.2
      exact ⟨a, ha.trans (congrArg (fun u => u.2.2.proj) hz),
        (congrArg Prod.fst he).symm.trans (congrArg (fun u => u.1.1) hz)⟩⟩
    have hP : Continuous P := (((FiberBundle.continuous_proj _ _).comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val))).prodMk (continuous_fst.comp
        (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    refine ⟨fun q => V (pointOf (P q), q.1.2), ?_, ?_⟩
    · exact hV.comp_continuous ((hp.comp hP).prodMk (continuous_snd.comp continuous_subtype_val))
        fun q => (pointOf_spec (P q)).1
    · ext z
      constructor
      · intro hz
        refine ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl ?_⟩
        obtain ⟨a, ha, he, hy⟩ := id hz
        obtain ⟨h1, h2⟩ := pointOf_spec (P ⟨z.1, z, hz, rfl⟩)
        have : pointOf (P ⟨z.1, z, hz, rfl⟩) = a := hinj _ _ (h1.trans ha.symm)
          (extendZero_injective r (h2.trans (congrArg Prod.fst he)))
        exact (congrArg (fun u => V (u, z.1.2)) this).trans hy.symm
      · rintro ⟨q, rfl⟩
        obtain ⟨z, hz, hq⟩ := q.2
        obtain ⟨a, ha, he, -⟩ := hz
        refine ⟨pointOf (P q), (pointOf_spec (P q)).1,
          Prod.ext (pointOf_spec (P q)).2.symm ?_, rfl⟩
        exact (congrArg (fun u => u.1.2) hq).symm.trans (congrArg Prod.snd he)
  · obtain ⟨hI, U, hxU, hU, -, H, hH⟩ := hproj₁ x₀
    have := (hfin x₀).fintype
    refine ⟨U, r, 1, hU, hxU, one_pos, fun j => ?_,
      fun α _ => ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hsymm : ∀ (x : U) i, proj₁ (H.symm (x, i)).1 = x.1 := fun x i => by
      rw [← hH, H.apply_symm_apply]
    let i₀ : U := ⟨x₀, hxU⟩
    have hvec : ∀ (x : B₁.Base) q, (x, q) ∈ (shape proj₁ ι V).linkVectors 0 0 ↔
        ∃ a, proj₁ a = x ∧ q = (extendZero r (ι a), 0) := fun x q => by
      constructor
      · rintro ⟨z, ⟨a, ha, he, -⟩, hz⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
        exact ⟨a, ha, he⟩
      · rintro ⟨a, rfl, rfl⟩
        let v : B₁.Total := ⟨proj₁ a, 0⟩
        exact ⟨(((extendZero r (ι a), 0), ((0 : ℝ), v)), V (a, ((0 : ℝ), v))),
          ⟨a, rfl, rfl, rfl⟩, rfl⟩
    let p : proj₁ ⁻¹' {x₀} → Fin r → ℝ := fun i => ι (H.symm (i₀, i)).1
    have hpinj : Function.Injective p := fun i i' h => congrArg Prod.snd (H.symm.injective
      (Subtype.ext (hinj _ _ ((hsymm _ i).trans (hsymm _ i').symm) h)))
    let w : Fin (Fintype.card (proj₁ ⁻¹' {x₀})) ≃ proj₁ ⁻¹' {x₀} := (Fintype.equivFin _).symm
    obtain ⟨φ, hφ, hφp⟩ := exists_contDiff_apply_eq_ite (P := fun β => p (w β))
      (hpinj.comp w.injective)
    classical
    let ψ : B₁.Base → (Fin r → ℝ) → Fin r → ℝ := fun x e =>
      if h : x ∈ U then ∑ β, φ e β • ι (H.symm (⟨x, h⟩, w β)).1 else 0
    have hψ : ∀ (x : U) i, ψ x.1 (p i) = ι (H.symm (x, i)).1 := fun x i => by
      obtain ⟨β, rfl⟩ := w.surjective i
      simp only [ψ, dif_pos x.2]
      rw [Finset.sum_eq_single β (fun β' _ hne => by rw [hφp, if_neg hne.symm, zero_smul])
        (fun h => absurd (Finset.mem_univ β) h), hφp, if_pos rfl, one_smul]
    let restr : (ℕ → ℝ) → Fin r → ℝ := fun v c => v c
    have hrestr : ∀ v, restr (extendZero r v) = v := fun v => funext fun c => by
      simp [restr, extendZero]
    have hsm : IsSmoothFamily U ψ := by
      let L : U → (Fin (Fintype.card (proj₁ ⁻¹' {x₀})) → ℝ) →L[ℝ] (Fin r → ℝ) := fun x =>
        ∑ β, (ContinuousLinearMap.proj β).smulRight (ι (H.symm (x, w β)).1)
      have hL : Continuous L := continuous_finsetSum _ fun β _ =>
        (ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (Fintype.card (proj₁ ⁻¹' {x₀})) => ℝ) β)).continuous.comp
          (hι.comp (continuous_subtype_val.comp (H.symm.continuous.comp
            (continuous_id.prodMk continuous_const))))
      have h := isSmoothFamily_comp (U := (Set.univ : Set U)) hL hφ
      have heq : ∀ x : U, ψ x.1 = fun e => L x (φ e) :=
        fun x => funext fun e => by simp [ψ, L, x.2]
      refine ⟨fun x hx => by rw [heq ⟨x, hx⟩]; exact h.1 _ trivial, fun q => ?_⟩
      rw [continuousOn_iff_continuous_domRestrict]
      have hq := (h.2 q).comp_continuous
        (f := fun u : ↥(U ×ˢ (Set.univ : Set (Fin r → ℝ))) =>
          ((⟨u.1.1, u.2.1⟩ : U), u.1.2))
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)) fun u => ⟨trivial, trivial⟩
      refine hq.congr fun u => ?_
      show iteratedFDeriv ℝ q _ u.1.2 = iteratedFDeriv ℝ q (ψ u.1.1) u.1.2
      rw [heq ⟨u.1.1, u.2.1⟩]
    let mov : B₁.Base × PointVector → PointVector := fun q =>
      (extendZero r (ψ q.1 (restr q.2.1)), 0)
    let back : B₁.Base × PointVector → PointVector := fun q =>
      if h : ∃ a, proj₁ a = q.1 ∧ extendZero r (ι a) = q.2.1 then
        if hx : proj₁ (pointOf ⟨(q.1, q.2.1), h⟩) ∈ U then
          (extendZero r (p (H ⟨_, hx⟩).2), 0) else 0
      else 0
    have hback : ∀ (x : U) i, back (x.1, (extendZero r (ι (H.symm (x, i)).1), 0)) =
        (extendZero r (p i), 0) := fun x i => by
      have h : ∃ a, proj₁ a = x.1 ∧ extendZero r (ι a) = extendZero r (ι (H.symm (x, i)).1) :=
        ⟨_, hsymm x i, rfl⟩
      simp only [back, dif_pos h]
      have e : pointOf ⟨(x.1, extendZero r (ι (H.symm (x, i)).1)), h⟩ = (H.symm (x, i)).1 :=
        hinj _ _ ((pointOf_spec _).1.trans (hsymm x i).symm)
          (extendZero_injective r (pointOf_spec _).2)
      have hx : proj₁ (pointOf ⟨(x.1, extendZero r (ι (H.symm (x, i)).1)), h⟩) ∈ U :=
        Set.mem_of_eq_of_mem
          (pointOf_spec ⟨(x.1, extendZero r (ι (H.symm (x, i)).1)), h⟩).1 x.2
      rw [dif_pos hx, show (⟨_, hx⟩ : proj₁ ⁻¹' U) = H.symm (x, i) from Subtype.ext e,
        H.apply_symm_apply]
    have hsheet : ∀ (x : U) a, proj₁ a = x.1 → ∃ i, a = (H.symm (x, i)).1 := fun x a ha => by
      have hm : a ∈ proj₁ ⁻¹' U := by rw [Set.mem_preimage, ha]; exact x.2
      refine ⟨(H ⟨a, hm⟩).2, ?_⟩
      rw [show (x, (H ⟨a, hm⟩).2) = H ⟨a, hm⟩ from
        Prod.ext (Subtype.ext ((hH _).trans ha).symm) rfl, H.symm_apply_apply]
    refine ⟨mov, back, ?_, ?_, fun x hx => ⟨fun q hq => ?_, fun q hq => ?_⟩, ψ, hsm,
      fun x hx q hq => ?_⟩
    · refine ContinuousOn.prodMk (hext.comp_continuousOn ?_)
        continuousOn_const
      have h0 := (continuousMultilinearCurryFin0 ℝ (Fin r → ℝ) (Fin r → ℝ)).continuous
        |>.comp_continuousOn (hsm.2 0)
      have hr : Continuous fun q : B₁.Base × PointVector => (q.1, restr q.2.1) :=
        continuous_fst.prodMk (continuous_pi fun c => (continuous_apply _).comp
          (continuous_fst.comp continuous_snd))
      exact (h0.comp hr.continuousOn fun q hq => ⟨hq.1, trivial⟩).congr fun q _ => by simp
    · let S : Set (B₁.Base × PointVector) :=
        {q | (∃ a, proj₁ a = q.1 ∧ extendZero r (ι a) = q.2.1) ∧ q.1 ∈ U}
      refine ContinuousOn.mono (s := S) ?_ fun q hq => ⟨?_, hq.2⟩
      · refine continuousOn_iff_continuous_domRestrict.2 ?_
        have hu : ∀ u : S, pointOf ⟨(u.1.1, u.1.2.1), u.2.1⟩ ∈ proj₁ ⁻¹' U := fun u =>
          show proj₁ _ ∈ U from
            Set.mem_of_eq_of_mem (pointOf_spec ⟨(u.1.1, u.1.2.1), u.2.1⟩).1 u.2.2
        have hc : Continuous fun u : S =>
            ((extendZero r (p (H ⟨_, hu u⟩).2), 0) : PointVector) := by
          have : Continuous p := continuous_of_discreteTopology
          exact (hext.comp (this.comp (continuous_snd.comp (H.continuous.comp
            ((hp.comp (((continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp
              (continuous_snd.comp continuous_subtype_val))).subtype_mk fun u : S =>
                u.2.1)).subtype_mk hu))))).prodMk continuous_const
        refine hc.congr fun u => Eq.symm ?_
        exact (dif_pos u.2.1).trans (dif_pos (hu u))
      · obtain ⟨a, ha, he⟩ := (hvec _ _).1 hq.1
        exact ⟨a, ha, (congrArg Prod.fst he).symm⟩
    · obtain ⟨a, ha, rfl⟩ := (hvec _ _).1 hq
      obtain ⟨i, rfl⟩ := hsheet i₀ a ha
      have e : mov (x, (extendZero r (ι (H.symm (i₀, i)).1), 0)) =
          (extendZero r (ι (H.symm (⟨x, hx⟩, i)).1), 0) := by
        simp only [mov, hrestr]
        exact congrArg (fun v => (extendZero r v, (0 : ℕ → ℝ))) (hψ ⟨x, hx⟩ i)
      rw [e]
      exact ⟨(hvec _ _).2 ⟨_, hsymm _ i, rfl⟩, hback ⟨x, hx⟩ i⟩
    · obtain ⟨a, ha, rfl⟩ := (hvec _ _).1 hq
      obtain ⟨i, rfl⟩ := hsheet ⟨x, hx⟩ a ha
      rw [hback ⟨x, hx⟩ i]
      refine ⟨(hvec _ _).2 ⟨_, hsymm i₀ i, rfl⟩, ?_⟩
      simp only [mov, hrestr]
      exact congrArg (fun v => (extendZero r v, (0 : ℕ → ℝ))) (hψ ⟨x, hx⟩ i)
    · obtain ⟨a, ha, rfl⟩ := (hvec _ _).1 hq
      have h0 : (0 : ℕ → ℝ) = extendZero r 0 := funext fun c => by simp [extendZero]
      refine ⟨ι a, 0, Prod.ext rfl h0, ?_⟩
      simp [mov, hrestr, ← h0]

/-- **A finite covering as links.** An embedded finite covering with fibrewise isomorphisms of a
line plus the bundle of the singular labels onto the regular bundle is the links of a datum of
length one. -/
theorem exists_datum (hproj₁ : IsCoveringMap proj₁) (hfin : ∀ x, (proj₁ ⁻¹' {x}).Finite)
    (hι : Continuous ι) (hinj : ∀ a a', proj₁ a = proj₁ a' → ι a = ι a' → a = a')
    (hV : ContinuousOn V {p | proj₁ p.1 = p.2.2.proj})
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (proj₁ a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨proj₁ a, w⟩)) = ⟨y, e (b, w)⟩) :
    ∃ X : StructuredSingularityDatum (n + 1) 1, X.toStructuredShape = shape proj₁ ι V :=
  ⟨{  length_le := Nat.le_add_left 1 n
      bundle := (shape proj₁ ι V).bundle
      link := (shape proj₁ ι V).link
      linkWall := (shape proj₁ ι V).linkWall
      isLink := fun i α => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact isLinkFibre_shape hfin hinj hlin α
      isLinkBundle := fun i => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact isLinkBundle_shape hproj₁ hfin hι hinj hV }, rfl⟩

end CobordismSingularities.CoveringLink
