/-
Finite coverings of a paracompact space of labels are singularity data of length one.
-/
import Canon.Lemmas.CobordismSingularities.Structured.CoveringLink
import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Existence
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Finite coverings are singularity data of length one

Lurie's singularity data of length one have as bundle of links a finite covering `p : E → X₁` of the
labels, with isomorphisms `V` of `ℝ ⊕ ζ₁` with the fibres of `ζ₀` at the points of `E`.  A
`StructuredSingularityDatum` records the covering in an embedding in `ℝ^∞` over the labels.  Here
the covering is given without one.  It is a bundle in the sense of
`FurtherNotions.LinkBundle.BundleAtlas`, whose placements near a label number the sheets; so over a
paracompact Hausdorff space of labels it has an embedding that makes it a singularity datum.

## Main results

* `Checks.CoveringBundle.exists_bundleAtlas`: a finite covering with structures is a bundle of
  closed manifolds of dimension zero.
* `Checks.CoveringBundle.exists_singularityDatum`: over a paracompact Hausdorff space of labels it
  is the bundle of links of a singularity datum.
-/

open Bundle CobordismSingularities Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace Checks.CoveringBundle

open FurtherNotions.LinkBundle FurtherNotions.LinkBundle.FibreFamily

/-! ### Sheets -/

section Sheets

variable {X₁ E : Type} [TopologicalSpace X₁] [TopologicalSpace E] {p : E → X₁}

/-- Over the open set `U` the map `p` is a finite covering whose sheets are numbered by `ν`, with
numbers in `S`. -/
structure IsSheeted (p : E → X₁) (U : Set X₁) (S : Set ℝ) (ν : E → ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- There are finitely many sheets. -/
  finite : S.Finite
  /-- Every point over `U` lies on a sheet. -/
  mem : ∀ a, p a ∈ U → ν a ∈ S
  /-- The number is constant on the sheets. -/
  continuousOn : ContinuousOn ν (p ⁻¹' U)
  /-- Every sheet is the image of a section. -/
  exists_section : ∀ c ∈ S, ∃ s : U → E, Continuous s ∧
    ∀ x, p (s x) = x ∧ ν (s x) = c ∧ ∀ a, p a = x → ν a = c → a = s x

/-- A covering with finite fibres has numbered sheets near every point. -/
theorem exists_isSheeted (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (x₀ : X₁) :
    ∃ (U : Set X₁) (S : Set ℝ) (ν : E → ℝ), x₀ ∈ U ∧ IsSheeted p U S ν := by
  classical
  obtain ⟨hI, U, hxU, hU, hpU, H, hH⟩ := hp x₀
  have := (hfin x₀).fintype
  let w : p ⁻¹' {x₀} ≃ Fin (Fintype.card (p ⁻¹' {x₀})) := Fintype.equivFin _
  let f : p ⁻¹' {x₀} → ℝ := fun i => ((w i : ℕ) : ℝ)
  have hf : Function.Injective f := fun i i' h => w.injective (Fin.ext (Nat.cast_injective h))
  let ν : E → ℝ := fun a => if h : a ∈ p ⁻¹' U then f (H ⟨a, h⟩).2 else 0
  have hν : ∀ a (h : a ∈ p ⁻¹' U), ν a = f (H ⟨a, h⟩).2 := fun a h => dif_pos h
  refine ⟨U, range f, ν, hxU, hU, finite_range f, fun a ha => ⟨(H ⟨a, ha⟩).2, (hν a ha).symm⟩,
    ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (p ⁻¹' U).domRestrict ν = fun a => f (H a).2 := funext fun a => hν a.1 a.2
    rw [h1]
    exact (continuous_of_discreteTopology (f := f)).comp (continuous_snd.comp H.continuous)
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun x => (H.symm (x, i)).1, continuous_subtype_val.comp
      (H.symm.continuous.comp (continuous_id.prodMk continuous_const)), fun x => ⟨?_, ?_, ?_⟩⟩
    · rw [← hH, H.apply_symm_apply]
    · rw [hν _ (H.symm (x, i)).2]
      exact congrArg f (congrArg Prod.snd (H.apply_symm_apply (x, i)))
    · rintro a ha hc
      have hm : a ∈ p ⁻¹' U := by rw [mem_preimage, ha]; exact x.2
      rw [hν a hm] at hc
      have h1 : H ⟨a, hm⟩ = (x, i) := Prod.ext (Subtype.ext ((hH _).trans ha)) (hf hc)
      show a = (H.symm (x, i)).1
      rw [← h1, H.symm_apply_apply]

/-- The points of a fibre have different numbers. -/
theorem IsSheeted.eq_of_eq {U : Set X₁} {S : Set ℝ} {ν : E → ℝ} (h : IsSheeted p U S ν) {y : X₁}
    (hy : y ∈ U) {a a' : E} (ha : p a = y) (ha' : p a' = y) (hν : ν a = ν a') : a = a' := by
  obtain ⟨s, -, hs⟩ := h.exists_section (ν a) (h.mem a (by rw [ha]; exact hy))
  exact ((hs ⟨y, hy⟩).2.2 a ha rfl).trans ((hs ⟨y, hy⟩).2.2 a' ha' hν.symm).symm

/-- Near a point the numbers of one numbering are a function of those of another. -/
theorem IsSheeted.exists_eventually_eq {U U' : Set X₁} {S S' : Set ℝ} {ν ν' : E → ℝ}
    (h : IsSheeted p U S ν) (h' : IsSheeted p U' S' ν') {y : X₁} (hy : y ∈ U) (hy' : y ∈ U') :
    ∃ σ : ℝ → ℝ, ∀ᶠ x in 𝓝 y, ∀ a, p a = x → ν' a = σ (ν a) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨id, Eventually.of_forall fun _ a => hE.elim a⟩
  choose! s hs hsν using h.exists_section
  refine ⟨fun c => ν' (s c ⟨y, hy⟩), ?_⟩
  rw [← h.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩, eventually_map]
  have key : ∀ c ∈ S, ∀ᶠ x : U in 𝓝 ⟨y, hy⟩, ν' (s c x) = ν' (s c ⟨y, hy⟩) := by
    intro c hc
    have hO : IsOpen (Subtype.val ⁻¹' U' : Set U) := h'.isOpen.preimage continuous_subtype_val
    have hm : ∀ x ∈ (Subtype.val ⁻¹' U' : Set U), s c x ∈ p ⁻¹' U' := fun x hx => by
      rw [mem_preimage, (hsν c hc x).1]
      exact hx
    have h1 : ContinuousAt (fun x => ν' (s c x)) ⟨y, hy⟩ :=
      (h'.continuousOn.comp (hs c hc).continuousOn hm).continuousAt (hO.mem_nhds hy')
    have h2 : IsClosed (S' \ {ν' (s c ⟨y, hy⟩)}) := (h'.finite.subset sdiff_subset).isClosed
    filter_upwards [h1.eventually (h2.isOpen_compl.mem_nhds fun h0 => h0.2 rfl),
      hO.mem_nhds hy'] with x hx hxU
    exact not_not.1 fun h0 => hx ⟨h'.mem _ (hm x hxU), h0⟩
  filter_upwards [h.finite.eventually_all.2 key] with x hx a ha
  have hc := h.mem a (by rw [ha]; exact x.2)
  rw [← hx _ hc, ← (hsν _ hc x).2.2 a ha rfl]

/-- A function on a finite set of numbers is the restriction of a smooth one. -/
theorem exists_contDiff_eq {S : Set ℝ} (hS : S.Finite) (σ : ℝ → ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ c ∈ S, φ c = σ c :=
  ⟨fun x => Polynomial.aeval x (Lagrange.interpolate hS.toFinset id σ),
    Polynomial.contDiff_aeval _ ∞, fun c hc => (congrFun (Polynomial.coe_aeval_eq_eval c) _).trans
      (Lagrange.eval_interpolate_at_node σ (injOn_id _) (hS.mem_toFinset.2 hc))⟩

end Sheets

/-! ### The family of a covering -/

variable {n : ℕ} {B : StratumBundle (n + 1)} {B₁ : StratumBundle n} {E : Type}
  {p : E → B₁.Base} {V : E × (ℝ × B₁.Total) → B.Total}

/-- Two bundles as a shape of length one, with no links yet. -/
abbrev bundles (B : StratumBundle (n + 1)) (B₁ : StratumBundle n) : StructuredShape (n + 1) 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => B | ⟨1, _⟩ => B₁, fun _ _ => ∅, fun _ _ _ => ∅⟩

/-- A map `p : E → X₁` with structures `V` as a family of sets of points: the only vector at a
point of `E` is zero. -/
def family (p : E → B₁.Base) (V : E × (ℝ × B₁.Total) → B.Total) :
    FibreFamily (bundles B B₁) where
  Vec _ := E
  link j := match j with | ⟨0, _⟩ => {z | p z.1.1 = z.1.2.2.proj ∧ z.2 = V z.1}
  linkWall i := i.elim0
  exists_fst i := i.elim0
  exists_snd i := i.elim0

/-- The vectors of the fibre over a label are the points of `E` over it. -/
theorem mem_vectors (x : B₁.Base) (a : E) : a ∈ (family p V).vectors 0 x ↔ p a = x := by
  constructor
  · rintro ⟨z, ⟨h, -⟩, rfl, rfl⟩
    exact h
  · rintro rfl
    exact ⟨((a, ((0 : ℝ), (⟨p a, 0⟩ : B₁.Total))), V (a, ((0 : ℝ), (⟨p a, 0⟩ : B₁.Total)))),
      ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The point of `ℝ^∞` with first coordinate `c`, at rest. -/
def pointAt (c : ℝ) : PointVector := (extendZero 1 fun _ => c, 0)

/-- The first coordinate of the point `c`. -/
theorem pointAt_fst (c : ℝ) : (pointAt c).1 0 = c := by simp [pointAt, extendZero]

/-- Different numbers give different points. -/
theorem pointAt_injective : Function.Injective pointAt := fun c c' h => by
  rw [← pointAt_fst c, h, pointAt_fst]

/-- The placement of the points of `E` by numbers. -/
def number (ν : E → ℝ) : (family p V).Placement B₁.Base := fun _ _ a => pointAt (ν a)

variable [TopologicalSpace E]

/-- Two numberings of sheets are smooth along each other. -/
theorem isSmoothAlong_number {U U' : Set B₁.Base} {S S' : Set ℝ} {ν ν' : E → ℝ}
    (h : IsSheeted p U S ν) (h' : IsSheeted p U' S' ν') {y : B₁.Base} (hy : y ∈ U) (hy' : y ∈ U') :
    IsSmoothAlong (E := family p V) id (number ν) (number ν') y := by
  obtain ⟨σ, hσ⟩ := h.exists_eventually_eq h' hy hy'
  obtain ⟨W, hWσ, hW, hyW⟩ := eventually_nhds_iff.1 hσ
  obtain ⟨φ, hφ, hφσ⟩ := exists_contDiff_eq h.finite σ
  let ψ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun e _ => φ (e 0)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_pi.2 fun _ => hφ.comp (contDiff_apply ℝ ℝ 0)
  refine ⟨W ∩ U, 1, 1, fun _ _ => ψ, hW.inter h.isOpen, ⟨hyW, hy⟩, Nat.zero_le 1, one_pos,
    fun _ => ⟨fun _ _ => hψ, fun q => ?_⟩,
    fun _ _ _ => ⟨fun _ _ hc => ?_, fun e e' he c _ => ?_⟩, ?_⟩
  · exact ((hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      continuous_snd).continuousOn
  · exact absurd hc (Nat.not_lt_zero _)
  · rw [show e = e' from funext fun c => by_contra fun hc => Nat.not_lt_zero _ (he c hc).1]
  · rintro j x ⟨hx, hxU⟩ a ha
    obtain rfl : j = 0 := Fin.eq_zero j
    have hpa : p a = x := (mem_vectors x a).1 ha
    have h0 : vectorMap ψ (pointAt (ν a)) = pointAt (φ (ν a)) := by
      have h1 : (0 : ℕ → ℝ) = extendZero 1 0 := funext fun c => by simp [extendZero]
      rw [pointAt, h1, vectorMap_extendZero, map_zero]
      exact Prod.ext rfl h1.symm
    exact h0.trans (congrArg pointAt ((hφσ _ (h.mem a (by rw [hpa]; exact hxU))).trans
      (hWσ x hx a hpa).symm))

/-- A numbering of sheets places the fibres as a bundle of links. -/
theorem isBundleAt_number {U : Set B₁.Base} {S : Set ℝ} {ν : E → ℝ}
    (h : IsSheeted p U S ν) (hV : ContinuousOn V {q | p q.1 = q.2.2.proj})
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (p a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨p a, w⟩)) = ⟨y, e (b, w)⟩) {y : B₁.Base} (hy : y ∈ U) :
    IsBundleAt (place (E := family p V) (number ν)) y := by
  have hmem : ∀ (q : PointVector) (r : ℝ × B₁.Total) (t : B.Total),
      ((q, r), t) ∈ (place (E := family p V) (number ν)).link (Fin.last 0) 0 ↔
        ∃ a, p a = r.2.proj ∧ t = V (a, r) ∧ pointAt (ν a) = q := fun q r t =>
    (mem_link_place (E := family p V) (e := number ν) (j := 0)).trans
      ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩
  have hvec : ∀ (x : B₁.Base) (q : PointVector),
      (x, q) ∈ (place (E := family p V) (number ν)).linkVectors (Fin.last 0) 0 ↔
        ∃ a, p a = x ∧ pointAt (ν a) = q := fun x q => by
    constructor
    · rintro ⟨⟨⟨q, r⟩, t⟩, hz, hx⟩
      obtain ⟨a, h1, -, h3⟩ := (hmem _ _ _).1 hz
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
      exact ⟨a, h1, h3⟩
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨((pointAt (ν a), ((0 : ℝ), (⟨p a, 0⟩ : B₁.Total))), V (a, ((0 : ℝ), ⟨p a, 0⟩))),
        (hmem _ _ _).2 ⟨a, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨fun α hα => ?_, fun j z hz hzy => ?_, fun i => i.elim0, fun i => i.elim0,
    ⟨U, 1, 1, h.isOpen, hy, one_pos, fun j => ?_, fun α _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  · -- the fibre as links of a family that is empty over the other labels
    have hfin : Finite (p ⁻¹' {y}) := by
      have := h.finite.to_subtype
      refine Finite.of_injective (fun a : p ⁻¹' {y} => (⟨ν a, h.mem a ?_⟩ : S)) fun a a' ha => ?_
      · rw [show p a = y from a.2]
        exact hy
      · exact Subtype.ext (h.eq_of_eq hy a.2 a'.2 (congrArg Subtype.val ha))
    let V' : (p ⁻¹' {y}) × (ℝ × B₁.Total) → B.Total := fun q => V (q.1.1, q.2)
    have h1 := CoveringLink.isLinkFibre_shape (B := B) (B₁ := B₁) (proj₁ := fun _ : p ⁻¹' {y} => y)
      (ι := fun a (_ : Fin 1) => ν a.1) (V := V') (fun x => toFinite _)
      (fun a a' _ ha => Subtype.ext (h.eq_of_eq hy a.2 a'.2 (congrFun ha 0)))
      (fun a => by
        obtain ⟨a, rfl⟩ := a
        exact hlin a) α
    have key : (fun _ : Fin 1 => (place (E := family p V) (number ν)).frameCylinder
        (Fin.last 0) α 0) = fun _ => (CoveringLink.shape (B := B) (B₁ := B₁)
          (fun _ : p ⁻¹' {y} => y) (fun a (_ : Fin 1) => ν a.1) V').frameCylinder 0 α 0 := by
      funext _
      ext z
      refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun b =>
        exists_congr fun v => and_congr_right fun _ => (hmem _ _ _).trans ⟨?_, ?_⟩
      · rintro ⟨a, h1, h2, h3⟩
        exact ⟨⟨a, h1.trans hα⟩, hα.symm, h3.symm, h2⟩
      · rintro ⟨⟨a, ha⟩, h1, h2, h3⟩
        exact ⟨a, Eq.trans ha h1, h3, h2.symm⟩
    exact (StructuredShape.isStratified_zero_iff _ _ _ _).2
      (key ▸ (StructuredShape.isStratified_zero_iff _ _ _ _).1 h1)
  · -- the structures are continuous along the sheets
    obtain rfl : j = 0 := Fin.eq_zero j
    obtain ⟨⟨q, r⟩, t⟩ := z
    obtain ⟨a, ha, rfl, rfl⟩ := (hmem _ _ _).1 hz
    have hay : p a = y := ha.trans hzy
    obtain ⟨s, hs, hsν⟩ := h.exists_section (ν a) (h.mem a (by rw [hay]; exact hy))
    have hr : r.2.proj ∈ U := by
      rw [show r.2.proj = y from hzy]
      exact hy
    refine ⟨fun t' ht' => ?_, fun N hN => ?_⟩
    · obtain ⟨a', ha', rfl, h'⟩ := (hmem _ _ _).1 ht'
      rw [h.eq_of_eq hr ha' ha (pointAt_injective h')]
    · let O : Set (PointVector × (ℝ × B₁.Total)) := {u | u.2.2.proj ∈ U}
      have hpr : Continuous fun u : PointVector × (ℝ × B₁.Total) => u.2.2.proj :=
        (FiberBundle.continuous_proj _ _).comp (continuous_snd.comp continuous_snd)
      have hO : IsOpen O := h.isOpen.preimage hpr
      let G : O → B.Total := fun u => V (s ⟨u.1.2.2.proj, u.2⟩, u.1.2)
      have hG : Continuous G := hV.comp_continuous
        ((hs.comp ((hpr.comp continuous_subtype_val).subtype_mk _)).prodMk
          (continuous_snd.comp continuous_subtype_val)) fun u => (hsν ⟨_, u.2⟩).1
      let u₀ : O := ⟨(pointAt (ν a), r), hr⟩
      have hu₀ : G u₀ = V (a, r) :=
        congrArg (fun a => V (a, r)) ((hsν ⟨r.2.proj, hr⟩).2.2 a ha rfl).symm
      have hS : IsClosed (S \ {ν a}) := (h.finite.subset sdiff_subset).isClosed
      have hfst : Continuous fun u : O => u.1.1.1 0 := by fun_prop
      have h1 : ∀ᶠ u : O in 𝓝 u₀, G u ∈ N := hG.continuousAt.eventually_mem (hu₀ ▸ hN)
      have h2 : ∀ᶠ u : O in 𝓝 u₀, u.1.1.1 0 ∉ S \ {ν a} :=
        hfst.continuousAt.eventually (hS.isOpen_compl.mem_nhds (by simp [u₀, pointAt_fst]))
      rw [show ((pointAt (ν a), r) : PointVector × (ℝ × B₁.Total)) = u₀.1 from rfl,
        ← hO.isOpenEmbedding_subtypeVal.map_nhds_eq u₀, eventually_map]
      filter_upwards [h1, h2] with u hu hu' t' ht'
      obtain ⟨a', ha', rfl, h'⟩ := (hmem _ _ _).1 ht'
      have h0 : u.1.1.1 0 = ν a' := by rw [← h', pointAt_fst]
      have hc : ν a' = ν a := by
        by_contra hne
        exact hu' ⟨h0 ▸ h.mem a' (by rw [ha']; exact u.2), fun h3 => hne (h0.symm.trans h3)⟩
      rw [(hsν ⟨u.1.2.2.proj, u.2⟩).2.2 a' ha' hc]
      exact hu
  · obtain rfl : j = 0 := Fin.eq_zero j
    have hU : ∀ x ∈ U, ∀ q, (x, q) ∈ (place (E := family p V) (number ν)).linkVectors (Fin.last 0) 0
        ↔ ∃ c ∈ S, pointAt c = q := fun x hx q => by
      refine (hvec x q).trans ⟨fun ⟨a, ha, hq⟩ => ⟨ν a, h.mem a (by rw [ha]; exact hx), hq⟩,
        fun ⟨c, hc, hq⟩ => ?_⟩
      obtain ⟨s, -, hs⟩ := h.exists_section c hc
      exact ⟨s ⟨x, hx⟩, (hs ⟨x, hx⟩).1, by rw [(hs ⟨x, hx⟩).2.1, hq]⟩
    refine ⟨Prod.snd, Prod.snd, continuous_snd.continuousOn, continuous_snd.continuousOn,
      fun x hx => ⟨fun q hq => ⟨(hU x hx q).2 ((hU y hy q).1 hq), rfl⟩,
        fun q hq => ⟨(hU y hy q).2 ((hU x hx q).1 hq), rfl⟩⟩, fun _ => id,
      ⟨fun _ _ => contDiff_id, fun q => ?_⟩, fun x hx q hq => ?_⟩
    · exact ((contDiff_id.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        continuous_snd).continuousOn
    · obtain ⟨c, hc, rfl⟩ := (hU y hy q).1 hq
      have h1 : (0 : ℕ → ℝ) = extendZero 1 0 := funext fun c => by simp [extendZero]
      exact ⟨fun _ => c, 0, Prod.ext rfl h1, Prod.ext rfl
        (h1.trans (congrArg (extendZero 1) (map_zero _).symm))⟩

/-- **A finite covering is a bundle** of closed manifolds of dimension zero: near every label its
points are placed by the numbers of their sheets. -/
theorem exists_bundleAtlas (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hV : ContinuousOn V {q | p q.1 = q.2.2.proj})
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (p a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨p a, w⟩)) = ⟨y, e (b, w)⟩) :
    ∃ A : BundleAtlas (family p V), ∀ x, ∃ (S : Set ℝ) (ν : E → ℝ),
      IsSheeted p (A.dom x) S ν ∧ A.chart x = number ν := by
  choose U S ν hU h using exists_isSheeted hp hfin
  exact ⟨{ dom := U
           isOpen_dom := fun x => (h x).isOpen
           mem_dom := hU
           chart := fun x => number (ν x)
           isBundleAt := fun x _ hy => isBundleAt_number (h x) hV hlin hy
           isSmoothAlong := fun x x' _ hy => isSmoothAlong_number (h x) (h x') hy.1 hy.2 },
    fun x => ⟨S x, ν x, h x, rfl⟩⟩

/-- A map `ι` of `E` to `ℝ^∞` and structures `V` as links: over a label the points of the fibre, at
rest, with their values. -/
def shape (p : E → B₁.Base) (ι : E → ℕ → ℝ) (V : E × (ℝ × B₁.Total) → B.Total) :
    StructuredShape (n + 1) 1 :=
  ⟨(bundles B B₁).bundle, fun i j => match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => {z | ∃ a, p a = z.1.2.2.proj ∧ z.1.1 = (ι a, 0) ∧ z.2 = V (a, z.1.2)},
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- **Every finite covering of a paracompact Hausdorff space of labels** `X₁`, with isomorphisms `V`
of `ℝ ⊕ ζ₁` with `ζ₀` at its points, is the bundle of links of a singularity datum of length one, in
a map `ι` to `ℝ^∞` that separates the points of every fibre. -/
theorem exists_singularityDatum [T2Space B₁.Base] [ParacompactSpace B₁.Base]
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hV : ContinuousOn V {q | p q.1 = q.2.2.proj})
    (hlin : ∀ a, ∃ (y : B.Base) (e : (ℝ × B₁.Fiber (p a)) ≃ₗ[ℝ] B.Fiber y),
      ∀ b w, V (a, (b, ⟨p a, w⟩)) = ⟨y, e (b, w)⟩) :
    ∃ (ι : E → ℕ → ℝ) (D : StructuredSingularityDatum (n + 1) 1),
      D.toStructuredShape = shape p ι V ∧ ∀ a a', p a = p a' → ι a = ι a' → a = a' := by
  have : T2Space (topBundle (bundles B B₁)).Base := ‹T2Space B₁.Base›
  have : ParacompactSpace (topBundle (bundles B B₁)).Base := ‹ParacompactSpace B₁.Base›
  obtain ⟨A, hA⟩ := exists_bundleAtlas hp hfin hV hlin
  obtain ⟨e, he, D, hD⟩ := A.exists_singularityDatum (Nat.le_add_left 1 n)
    ⟨Nat.zero_le _, fun i => i.elim0, fun i => i.elim0⟩
  have hvec : ∀ a, a ∈ (family p V).vectors 0 (p a) := fun a => (mem_vectors (p a) a).2 rfl
  have hrest : ∀ a, (e 0 (p a) a).2 = 0 := fun a => by
    obtain ⟨U, R, ε, ψ, -, hU, -, -, hψ⟩ := (he (p a)).of_chart
    obtain ⟨S, ν, -, hν⟩ := hA (p a)
    rw [← hψ.map 0 (p a) hU a (hvec a), id, hν]
    refine (congrArg (extendZero R) (map_zero (fderiv ℝ (ψ 0 (p a)) _))).trans ?_
    exact funext fun c => by simp [extendZero]
  refine ⟨fun a => (e 0 (p a) a).1, D, hD.trans ?_, fun a a' h h' => ?_⟩
  · refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · funext i j
      obtain rfl : i = Fin.last 0 := Fin.eq_zero i
      obtain rfl : j = (0 : Fin 1) := Fin.eq_zero (j : Fin 1)
      ext ⟨⟨q, r⟩, t⟩
      refine (mem_link_place (e := e) (j := 0)).trans ⟨?_, ?_⟩
      · rintro ⟨a, ⟨h1, h2⟩, h3⟩
        have h1' : p a = r.2.proj := h1
        rw [← h1'] at h3
        exact ⟨a, h1, h3.symm.trans (Prod.ext rfl (hrest a)), h2⟩
      · rintro ⟨a, h1, h2, h3⟩
        have h1' : p a = r.2.proj := h1
        refine ⟨a, ⟨h1, h3⟩, ?_⟩
        rw [← h1']
        have h4 : e 0 (p a) a = ((e 0 (p a) a).1, 0) := Prod.ext rfl (hrest a)
        exact h4.trans h2.symm
    · funext i i'
      obtain rfl : i = Fin.last 0 := Fin.eq_zero i
      exact i'.elim0
  · obtain ⟨U, R, ε, ψ, -, hU, -, -, hψ⟩ := (he (p a)).to_chart
    have h1 : e 0 (p a) a = e 0 (p a) a' := by
      refine Prod.ext ?_ ?_
      · exact h'.trans (by rw [h])
      · rw [hrest a, h, hrest a']
    obtain ⟨S, ν, hS, hν⟩ := hA (p a)
    have h2 := hψ.map 0 (p a) hU a (hvec a)
    rw [h1, hψ.map 0 (p a) hU a' (h ▸ hvec a'), id, hν] at h2
    exact hS.eq_of_eq (A.mem_dom _) rfl h.symm (pointAt_injective h2.symm)

end Checks.CoveringBundle
