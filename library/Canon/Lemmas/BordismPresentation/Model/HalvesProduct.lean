/-
Spaces made of two balls along squares as products over a surface made of two discs.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Ball
import Canon.Lemmas.BordismPresentation.Model.Fill.Square
import Canon.Lemmas.Topology.BallCuts

/-!
# Products from halves

Let a surface `X` be made of two discs which meet in finitely many arcs, each with its ends in a
closed set `B` of the rims, and let a space `Z` be made of two balls which meet in finitely many
squares on both spheres.  Let the bottom and the sides over `B` of `[0, 1] × X` be embedded in
`Z` so that halves go to the spheres of halves and the bottom and the two sides over each arc to
the rim of its square.  Then the embedding extends to a homeomorphism `[0, 1] × X ≅ Z`: first
over the squares, then over the two balls.

## Main results

* `BordismPresentation.Model.exists_square_fill`: the bottom and the two sides of a square in the
  rim of a disc extend to a homeomorphism of the square and the disc.
* `BordismPresentation.Model.exists_homeomorph_prod_of_halves`: the product.
-/

open Set Metric Function Topology Module BallCut
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Model

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- **Filling a square.**  An injective map of the bottom and the two sides of the square over an
arc `e` into the rim of a disc `R` extends to a bijection of the square with the disc. -/
theorem exists_square_fill [T2Space X] [T2Space Z] {e B : Set X} {R C : Set Z}
    (he : IsBallPair ℝ e B) (hR : IsBallPair ℂ R C) {f : I × X → Z}
    (hf : ContinuousOn f {p | p.2 ∈ e ∧ (p.1 = 0 ∨ p.2 ∈ B)})
    (hfi : InjOn f {p | p.2 ∈ e ∧ (p.1 = 0 ∨ p.2 ∈ B)})
    (hfR : MapsTo f {p | p.2 ∈ e ∧ (p.1 = 0 ∨ p.2 ∈ B)} (R ∩ C)) :
    ∃ g : I × X → Z, ContinuousOn g (univ ×ˢ e) ∧ BijOn g (univ ×ˢ e) R ∧
      ∀ p : I × X, p.2 ∈ e → (p.1 = 0 ∨ p.2 ∈ B) → g p = f p := by
  classical
  obtain ⟨a, ha⟩ := he
  obtain ⟨c, hc⟩ := hR
  -- the arc as a segment
  let k : closedBall (0 : ℝ) 1 ≃ₜ I :=
    { toFun := fun x => ⟨((x : ℝ) + 1) / 2, by
        have := abs_le.1 (mem_closedBall_zero_iff.1 x.2 : |(x : ℝ)| ≤ 1)
        constructor <;> linarith⟩
      invFun := fun t => ⟨2 * (t : ℝ) - 1, mem_closedBall_zero_iff.2
        (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩
      left_inv := fun x => Subtype.ext (by show 2 * (((x : ℝ) + 1) / 2) - 1 = x; ring)
      right_inv := fun t => Subtype.ext (by show ((2 * (t : ℝ) - 1) + 1) / 2 = t; ring)
      continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop
      continuous_invFun := by refine Continuous.subtype_mk ?_ _; fun_prop }
  have hk : ∀ x, k x = 0 ∨ k x = 1 ↔ ‖(x : ℝ)‖ = 1 := fun x => by
    rw [Real.norm_eq_abs, abs_eq zero_le_one]
    simp only [k, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Subtype.ext_iff,
      Set.Icc.coe_zero, Set.Icc.coe_one]
    constructor <;> rintro (h | h)
    exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]
  let τ : e ≃ₜ I := a.trans k
  have hτ : ∀ x : e, τ x = 0 ∨ τ x = 1 ↔ (x : X) ∈ B := fun x => (hk _).trans (ha x).symm
  -- the three sides in the disc
  let P : Fill.ThreeSides → I × X := fun q => (q.1.1, τ.symm q.1.2)
  have hP : ∀ q, (P q).2 ∈ e ∧ ((P q).1 = 0 ∨ (P q).2 ∈ B) := fun q =>
    ⟨(τ.symm q.1.2).2, q.2.imp_right fun h => (hτ _).1 (by rwa [τ.apply_symm_apply])⟩
  have hPc : Continuous P := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_subtype_val.comp
      (τ.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)))
  obtain ⟨w, hw, -⟩ := Fill.exists_homeomorph_fill_square c
    ⟨fun q => ⟨f (P q), (hfR (hP q)).1⟩, (hf.comp_continuous hPc hP).subtype_mk _⟩
    (fun q q' h => by
      have h' := hfi (hP q) (hP q') (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (congrArg Prod.fst h' :)
        (τ.symm.injective (Subtype.ext (congrArg Prod.snd h' :)))))
    fun q => (hc _).1 (hfR (hP q)).2
  let g : I × X → Z := fun p => if h : p.2 ∈ e then w (p.1, τ ⟨p.2, h⟩) else f p
  refine ⟨g, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hG : Continuous fun p : (univ ×ˢ e : Set (I × X)) =>
        (w (p.1.1, τ ⟨p.1.2, p.2.2⟩) : Z) :=
      continuous_subtype_val.comp (w.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk (τ.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2))))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG.congr fun p => by simp [g, p.2.2]
  · intro p hp
    simp only [g, dif_pos hp.2]
    exact Subtype.coe_prop _
  · intro p hp q hq h
    simp only [g, dif_pos hp.2, dif_pos hq.2] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (w.injective (Subtype.ext h))
    exact Prod.ext h₁ (congrArg Subtype.val (τ.injective h₂) :)
  · intro z hz
    refine ⟨((w.symm ⟨z, hz⟩).1, τ.symm (w.symm ⟨z, hz⟩).2),
      ⟨mem_univ _, (τ.symm _).2⟩, ?_⟩
    simp [g]
  · intro p hp hpB
    have hq : p.1 = 0 ∨ τ ⟨p.2, hp⟩ = 0 ∨ τ ⟨p.2, hp⟩ = 1 := hpB.imp_right (hτ _).2
    simp only [g, dif_pos hp]
    refine (congrArg Subtype.val (hw ⟨(p.1, τ ⟨p.2, hp⟩), hq⟩)).trans (congrArg f ?_)
    simp [P]

/-- **A product from halves.**  The halves `X' b` of the surface are discs meeting in the arcs
`e k`; the halves `Z' b` of the space are balls meeting in the squares `R k` on their spheres; the
map `f` embeds the bottom and the sides over `B` into the spheres, respecting halves, and the
bottom and sides over each arc into the rim of its square.  Then `f` extends to a homeomorphism
which respects halves. -/
theorem exists_homeomorph_prod_of_halves [T2Space X] [T2Space Z] {κ : Type*} [Finite κ]
    {B : Set X} (hB : IsClosed B) (X' : Bool → Set X) (e : κ → Set X) (Z' S : Bool → Set Z)
    (R C : κ → Set Z) (f : I × X → Z)
    (hf : ContinuousOn f {p | p.1 = 0 ∨ p.2 ∈ B}) (hfi : InjOn f {p | p.1 = 0 ∨ p.2 ∈ B})
    (hXcover : X' true ∪ X' false = univ) (hXmeet : X' true ∩ X' false = ⋃ k, e k)
    (hX : ∀ b, IsBallPair ℂ (X' b) (B ∪ X' (!b))) (he : ∀ k, IsBallPair ℝ (e k) B)
    (hZcover : Z' true ∪ Z' false = univ) (hZmeet : Z' true ∩ Z' false = ⋃ k, R k)
    (hRdisj : Pairwise fun j k => Disjoint (R j) (R k))
    (hZ : ∀ b, IsBallPair (EuclideanSpace ℝ (Fin 3)) (Z' b) (S b))
    (hR : ∀ k, IsBallPair ℂ (R k) (C k)) (hRS : ∀ b k, R k ⊆ S b)
    (hhalf : ∀ b p, (p.1 = 0 ∨ p.2 ∈ B) → (f p ∈ Z' b ↔ p.2 ∈ X' b))
    (hfS : ∀ b p, (p.1 = 0 ∨ p.2 ∈ B) → p.2 ∈ X' b → f p ∈ S b)
    (hfR : ∀ k p, (p.1 = 0 ∨ p.2 ∈ B) → p.2 ∈ e k → f p ∈ R k ∩ C k) :
    ∃ H : I × X ≃ₜ Z, (∀ p : I × X, (p.1 = 0 ∨ p.2 ∈ B) → H p = f p) ∧
      ∀ b p, H p ∈ Z' b ↔ p.2 ∈ X' b := by
  classical
  set D : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ B} with hD
  have hDc : IsClosed D := (isClosed_eq continuous_fst continuous_const).union
    (hB.preimage continuous_snd)
  have hmem : ∀ (b : Bool) (k : κ), R k ⊆ Z' b := fun b k z hz => by
    have hz' : z ∈ Z' true ∩ Z' false := hZmeet ▸ mem_iUnion.2 ⟨k, hz⟩
    cases b
    exacts [hz'.2, hz'.1]
  have hemem : ∀ (b : Bool) (k : κ), e k ⊆ X' b := fun b k x hx => by
    have hx' : x ∈ X' true ∩ X' false := hXmeet ▸ mem_iUnion.2 ⟨k, hx⟩
    cases b
    exacts [hx'.2, hx'.1]
  -- over the squares
  have hsub : ∀ k, {p : I × X | p.2 ∈ e k ∧ (p.1 = 0 ∨ p.2 ∈ B)} ⊆ D := fun k p hp => hp.2
  choose g hg hgb hgf using fun k => exists_square_fill (he k) (hR k) (hf.mono (hsub k))
    (hfi.mono (hsub k)) fun p hp => hfR k p hp.2 hp.1
  -- an arc and its square are recognised from the value
  have harc : ∀ k p, p ∈ D → f p ∈ R k → p.2 ∈ e k := by
    intro k p hp hk
    have hx : p.2 ∈ X' true ∩ X' false :=
      ⟨(hhalf true p hp).1 (hmem true k hk), (hhalf false p hp).1 (hmem false k hk)⟩
    rw [hXmeet] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain rfl : j = k := by_contra fun hne =>
      Set.disjoint_left.1 (hRdisj hne) (hfR j p hp hj).1 hk
    exact hj
  have hedisj : ∀ {j k : κ} {x : X}, x ∈ e j → x ∈ e k → j = k := fun {j k x} hj hk =>
    by_contra fun hne => Set.disjoint_left.1 (hRdisj hne) (hfR j (0, x) (.inl rfl) hj).1
      (hfR k (0, x) (.inl rfl) hk).1
  let G : I × X → Z := fun p =>
    if p ∈ D then f p else if h : ∃ k, p.2 ∈ e k then g h.choose p else f p
  have hGD : ∀ p ∈ D, G p = f p := fun p hp => if_pos hp
  have hGe : ∀ k, ∀ p : I × X, p.2 ∈ e k → G p = g k p := by
    intro k p hp
    by_cases hpD : p ∈ D
    · rw [hGD p hpD, hgf k p hp hpD]
    · have h : ∃ k, p.2 ∈ e k := ⟨k, hp⟩
      simp only [G, if_neg hpD, dif_pos h]
      rw [hedisj h.choose_spec hp]
  set D' : Set (I × X) := D ∪ ⋃ k, univ ×ˢ e k with hD'
  have hclosed : ∀ k, IsClosed (univ ×ˢ e k : Set (I × X)) := fun k =>
    isClosed_univ.prod (he k).isClosed
  have hGc : ContinuousOn G D' := by
    refine ContinuousOn.union_of_isClosed (hf.congr hGD) ?_ hDc
      (isClosed_iUnion_of_finite hclosed)
    exact (locallyFinite_of_finite _).continuousOn_iUnion hclosed
      fun k => (hg k).congr fun p hp => hGe k p hp.2
  have hGi : InjOn G D' := by
    have hmix : ∀ p ∈ D, ∀ k q, q.2 ∈ e k → G p = G q → p = q := by
      intro p hp k q hq h
      rw [hGe k q hq] at h
      have hpk : p.2 ∈ e k := harc k p hp (by
        rw [← hGD p hp, h]; exact (hgb k).mapsTo ⟨mem_univ _, hq⟩)
      rw [hGe k p hpk] at h
      exact (hgb k).injOn ⟨mem_univ _, hpk⟩ ⟨mem_univ _, hq⟩ h
    rintro p (hp | hp) q (hq | hq) h
    · exact hfi hp hq (by rwa [← hGD p hp, ← hGD q hq])
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      exact hmix p hp k q hk.2 h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      exact (hmix q hq k p hk.2 h.symm).symm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      rw [hGe j p hj.2, hGe k q hk.2] at h
      obtain rfl : j = k := by_contra fun hne =>
        Set.disjoint_left.1 (hRdisj hne) ((hgb j).mapsTo hj) (h ▸ (hgb k).mapsTo hk)
      exact (hgb j).injOn hj hk h
  have hGS : ∀ b p, p ∈ D' → p.2 ∈ X' b → G p ∈ Z' b ∩ S b := by
    rintro b p (hp | hp) hb
    · rw [hGD p hp]
      exact ⟨(hhalf b p hp).2 hb, hfS b p hp hb⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      rw [hGe k p hk.2]
      exact ⟨hmem b k ((hgb k).mapsTo hk), hRS b k ((hgb k).mapsTo hk)⟩
  -- over the two halves
  have hrim : ∀ b, ∀ p : I × X, p.2 ∈ X' b → (p.1 = 0 ∨ p.2 ∈ B ∪ X' (!b)) → p ∈ D' := by
    rintro b p hb (h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · have hx : p.2 ∈ X' true ∩ X' false := by
        cases b
        exacts [⟨h, hb⟩, ⟨hb, h⟩]
      rw [hXmeet] at hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨k, mem_univ _, hk⟩)
  have hball : ∀ b, ∃ H : (univ ×ˢ X' b : Set (I × X)) ≃ₜ Z' b,
      ∀ p : (univ ×ˢ X' b : Set (I × X)), (p : I × X) ∈ D' → (H p : Z) = G p := by
    intro b
    obtain ⟨φ, hφ⟩ := hX b
    obtain ⟨θ, hθ⟩ := hZ b
    let P : Fill.BottomSides → I × X := fun q => (q.1.2, φ.symm q.1.1)
    have hPc : Continuous P := (continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (φ.symm.continuous.comp
        (continuous_fst.comp continuous_subtype_val)))
    have hPD : ∀ q, P q ∈ D' := fun q => hrim b _ (φ.symm q.1.1).2
      (q.2.imp_right fun h => (hφ _).2 (by rwa [φ.apply_symm_apply]))
    have hPS : ∀ q, G (P q) ∈ Z' b ∩ S b := fun q => hGS b _ (hPD q) (φ.symm q.1.1).2
    obtain ⟨w, hw, -⟩ := Fill.exists_homeomorph_fill θ
      ⟨fun q => ⟨G (P q), (hPS q).1⟩, (hGc.comp_continuous hPc hPD).subtype_mk _⟩
      (fun q q' h => by
        have h' := hGi (hPD q) (hPD q') (congrArg Subtype.val h)
        exact Subtype.ext (Prod.ext (φ.symm.injective (Subtype.ext (congrArg Prod.snd h')))
          (congrArg Prod.fst h')))
      fun q => (hθ _).1 (hPS q).2
    let H : (univ ×ˢ X' b : Set (I × X)) ≃ₜ Z' b :=
      ((Homeomorph.Set.prod (univ : Set I) (X' b)).trans
        (((Homeomorph.Set.univ I).prodCongr φ).trans (Homeomorph.prodComm _ _))).trans w
    refine ⟨H, fun p hp => ?_⟩
    have hq : p.1.1 = 0 ∨ ‖(φ ⟨p.1.2, p.2.2⟩ : ℂ)‖ = 1 := by
      rcases hp with (h | h) | h
      · exact .inl h
      · exact .inr ((hφ _).1 (.inl h))
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact .inr ((hφ _).1 (.inr (hemem _ k hk.2)))
    have h' : P ⟨(φ ⟨p.1.2, p.2.2⟩, p.1.1), hq⟩ = (p : I × X) := by simp [P]
    exact (congrArg Subtype.val (hw ⟨(φ ⟨p.1.2, p.2.2⟩, p.1.1), hq⟩)).trans (congrArg G h')
  obtain ⟨H₁, hH₁⟩ := hball true
  obtain ⟨H₂, hH₂⟩ := hball false
  have hboth : ∀ p : I × X, p.2 ∈ X' true → p.2 ∈ X' false → p ∈ D' := fun p h h' =>
    hrim true p h (.inr (.inr h'))
  obtain ⟨H, h₁, h₂⟩ := exists_homeomorph_of_closedCover
    (A₁ := univ ×ˢ X' true) (A₂ := univ ×ˢ X' false) (B₁ := Z' true) (B₂ := Z' false)
    (isClosed_univ.prod (hX true).isClosed) (isClosed_univ.prod (hX false).isClosed)
    (by rw [← prod_union, hXcover, univ_prod_univ]) (hZ true).isClosed (hZ false).isClosed
    hZcover H₁ H₂
    (fun p => by
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · have hp' := hboth p p.2.2 hp.2
        rw [hH₁ p hp']
        exact (hGS false p hp' hp.2).1
      · have hz : (H₁ p : Z) ∈ ⋃ k, R k := hZmeet ▸ ⟨(H₁ p).2, hp⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 hz
        obtain ⟨q, hq, hqz⟩ := (hgb k).surjOn hk
        have hq₁ : q.2 ∈ X' true := hemem true k hq.2
        have hqD : q ∈ D' := .inr (mem_iUnion.2 ⟨k, hq⟩)
        have hpq : (⟨q, mem_univ _, hq₁⟩ : (univ ×ˢ X' true : Set (I × X))) = p :=
          H₁.injective (Subtype.ext (by rw [hH₁ _ hqD, hGe k q hq.2, hqz]))
        rw [← hpq]
        exact ⟨mem_univ _, hemem false k hq.2⟩)
    (fun p h h' => by
      have hp := hboth p h.2 h'.2
      rw [hH₁ _ hp, hH₂ _ hp])
  refine ⟨H, fun p hp => ?_, fun b p => ⟨fun h => ?_, fun h => ?_⟩⟩
  rotate_left
  · cases b
    · obtain ⟨q, hq⟩ := H₂.surjective ⟨H p, h⟩
      exact H.injective ((h₂ q).trans (congrArg Subtype.val hq)) ▸ q.2.2
    · obtain ⟨q, hq⟩ := H₁.surjective ⟨H p, h⟩
      exact H.injective ((h₁ q).trans (congrArg Subtype.val hq)) ▸ q.2.2
  · cases b
    · rw [show H p = H₂ ⟨p, mem_univ _, h⟩ from h₂ ⟨p, mem_univ _, h⟩]
      exact (H₂ _).2
    · rw [show H p = H₁ ⟨p, mem_univ _, h⟩ from h₁ ⟨p, mem_univ _, h⟩]
      exact (H₁ _).2
  rcases (hXcover ▸ mem_univ p.2 : p.2 ∈ X' true ∪ X' false) with h | h
  · rw [show H p = H₁ ⟨p, mem_univ _, h⟩ from h₁ ⟨p, mem_univ _, h⟩,
      hH₁ ⟨p, mem_univ _, h⟩ (Or.inl hp), hGD p hp]
  · rw [show H p = H₂ ⟨p, mem_univ _, h⟩ from h₂ ⟨p, mem_univ _, h⟩,
      hH₂ ⟨p, mem_univ _, h⟩ (Or.inl hp), hGD p hp]

end BordismPresentation.Model
