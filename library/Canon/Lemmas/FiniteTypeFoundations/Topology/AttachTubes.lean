/-
Solid cylinders attached to a manifold along annuli of its boundary.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleTube
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenGluing
import Canon.Lemmas.TopManifold.Corner

/-!
# Attaching solid cylinders

Annuli of the boundary of a compact connected oriented 3-manifold, given with collars in it,
bound attached solid cylinders.  The result is again such a manifold, in which the cylinders of
radius `2`, made of the attached ones and the collars, are tubes with the old manifold as their
exterior.

## Main definitions and results

* `FiniteTypeFoundations.shellPoint`: the collar coordinates of a cylinder.
* `FiniteTypeFoundations.exists_attachTubes`: the attached cylinders.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The open gluing of two Hausdorff spaces along a closed graph is Hausdorff. -/
theorem t2Space_of_isClosed_glued {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [T2Space A] [T2Space B] {a : A → X} {b : B → X} (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b) (hab : range a ∪ range b = univ)
    (hcl : IsClosed {p : A × B | a p.1 = b p.2}) : T2Space X := by
  have mixed : ∀ x y, a x ≠ b y → ∃ U W, IsOpen U ∧ IsOpen W ∧ a x ∈ U ∧ b y ∈ W ∧ Disjoint U W := by
    intro x y h
    obtain ⟨U, W, hU, hW, hx, hy, hUW⟩ := isOpen_prod_iff.1 hcl.isOpen_compl x y h
    refine ⟨a '' U, b '' W, ha.isOpenMap U hU, hb.isOpenMap W hW, mem_image_of_mem a hx,
      mem_image_of_mem b hy, disjoint_left.2 ?_⟩
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', e⟩
    exact hUW (mk_mem_prod hx' hy') e.symm
  refine ⟨fun u v huv => ?_⟩
  have same : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {k : Y → X}, IsOpenEmbedding k →
      u ∈ range k → v ∈ range k →
      ∃ U W, IsOpen U ∧ IsOpen W ∧ u ∈ U ∧ v ∈ W ∧ Disjoint U W := by
    rintro Y _ _ k hk ⟨p, rfl⟩ ⟨q, rfl⟩
    obtain ⟨U, W, hU, hW, hp, hq, hd⟩ := t2_separation fun e : p = q => huv (congrArg k e)
    exact ⟨k '' U, k '' W, hk.isOpenMap U hU, hk.isOpenMap W hW, mem_image_of_mem k hp,
      mem_image_of_mem k hq, hd.image hk.injective.injOn (subset_univ _) (subset_univ _)⟩
  rcases hab.symm.subset (mem_univ u) with hu | hu <;>
    rcases hab.symm.subset (mem_univ v) with hv | hv
  · exact same ha hu hv
  · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := hu, hv
    exact mixed x y huv
  · obtain ⟨⟨y, rfl⟩, x, rfl⟩ := hu, hv
    obtain ⟨U, W, hU, hW, hx, hy, hd⟩ := mixed x y huv.symm
    exact ⟨W, U, hW, hU, hy, hx, hd.symm⟩
  · exact same hb hu hv

/-- The point of the solid cylinder with the collar coordinates angle, distance from the side
and parameter along it. -/
def shellPoint (q : (Circle × I) × I) : TubeDomain :=
  TubeDomain.of q.2 ((1 + (q.1.2 : ℝ)) • (q.1.1 : ℂ)) (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [q.1.2.2.1])]
    linarith [q.1.2.2.2])

theorem norm_shellPoint (q : (Circle × I) × I) :
    ‖((shellPoint q).2 : ℂ)‖ = 1 + (q.1.2 : ℝ) := by
  show ‖(1 + (q.1.2 : ℝ)) • (q.1.1 : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [q.1.2.2.1])]

theorem continuous_shellPoint : Continuous shellPoint := by
  unfold shellPoint TubeDomain.of
  fun_prop

theorem shellPoint_injective : Function.Injective shellPoint := fun p q e => by
  have hs : (p.1.2 : ℝ) = q.1.2 := by
    have := congrArg (fun r : TubeDomain => ‖(r.2 : ℂ)‖) e
    simp only [norm_shellPoint] at this
    linarith
  have hz : (1 + (p.1.2 : ℝ)) • (p.1.1 : ℂ) = (1 + (p.1.2 : ℝ)) • (q.1.1 : ℂ) := by
    have := congrArg (fun r : TubeDomain => (r.2 : ℂ)) e
    simp only [shellPoint, TubeDomain.of] at this
    rwa [← hs] at this
  exact Prod.ext (Prod.ext (Circle.ext (smul_right_injective ℂ
    (by linarith [p.1.2.2.1] : (1 + (p.1.2 : ℝ)) ≠ 0) hz)) (Subtype.ext hs))
    (congrArg (fun r : TubeDomain => r.1) e :)

theorem exists_shellPoint_eq {p : TubeDomain} (hp : 1 ≤ ‖(p.2 : ℂ)‖) : ∃ q, shellPoint q = p := by
  have hpos : (0 : ℝ) < ‖(p.2 : ℂ)‖ := one_pos.trans_le hp
  refine ⟨((⟨(p.2 : ℂ) / ‖(p.2 : ℂ)‖, by simp [Submonoid.unitSphere, hpos.ne']⟩,
    ⟨‖(p.2 : ℂ)‖ - 1, sub_nonneg.2 hp, by linarith [mem_closedBall_zero_iff.1 p.2.2]⟩), p.1),
    Prod.ext rfl (Subtype.ext ?_)⟩
  show (1 + (‖(p.2 : ℂ)‖ - 1)) • ((p.2 : ℂ) / ‖(p.2 : ℂ)‖) = _
  rw [add_sub_cancel, Complex.real_smul, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- **Solid cylinders attached along annuli of the boundary.**  The annuli are `Φ (c, (ζ, 0), t)`
and `Φ` gives their collars, which meet the boundary only there and over their ends. -/
theorem exists_attachTubes {ι M : Type} [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) (Φ : C(ι × (Circle × I) × I, M))
    (hinj : Function.Injective Φ)
    (hbd : ∀ c q, Φ (c, q) ∈ boundary 3 M ↔ q.1.2 = 0 ∨ q.2 = 0 ∨ q.2 = 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (j : C(M, X)) (τ : ι → C(TubeDomain, X)),
      IsTopologicalManifold 3 X ∧ CompactSpace X ∧ ConnectedSpace X ∧
      Nonempty (TopManifold.Orientation 3 X) ∧ IsEmbedding j ∧
      IsEmbedding (fun p : ι × TubeDomain => τ p.1 p.2) ∧
      range j = (⋃ c, τ c '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ ∧
      (∀ c q, τ c (shellPoint q) = j (Φ (c, q))) ∧
      (∀ y, j y ∈ boundary 3 X ↔ y ∈ boundary 3 M ∧
        ∀ c ζ t, y = Φ (c, (ζ, 0), t) → t = 0 ∨ t = 1) ∧
      ∀ c p, τ c p ∈ boundary 3 X ↔ p.1 = 0 ∨ p.1 = 1 := by
  classical
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have := hM.secondCountableTopology
  have : Nonempty M := inferInstance
  -- the collars are open off their outer sides
  let D : Set (ι × (Circle × I) × I) := {p | (p.2.1.2 : ℝ) < 1}
  have hD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hsl : ∀ c : ι, IsOpenEmbedding (Prod.mk c : (Circle × I) × I → (ι × (Circle × I) × I)) := fun c =>
    .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.mk_inj.1 h).2)
      fun S hS => by
        rw [show Prod.mk c '' S = {c} ×ˢ S from singleton_prod.symm]
        exact (isOpen_discrete _).prod hS
  have hΦD : IsOpenMap fun p : D => Φ p := by
    refine isOpenMap_of_injective_of_boundary (n := 3) (fun p => ?_) hM.exists_halfSpace_chart
      (Φ.continuous.comp continuous_subtype_val) (hinj.comp Subtype.val_injective) fun p => ?_
    · obtain ⟨⟨c, ⟨u, s⟩, t⟩, hp⟩ := p
      obtain ⟨ψ, hψ⟩ := exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle u)
        (exists_halfSpaceChart_unitInterval s)
      obtain ⟨χ, hχ⟩ := exists_halfSpaceChart_unitInterval t
      obtain ⟨Ψ, hΨ, -⟩ := exists_chart_prod_of_halfSpace_charts ψ hψ χ hχ
      have : Nonempty D := ⟨⟨_, hp⟩⟩
      have : Nonempty ((Circle × I) × I) := ⟨((u, s), t)⟩
      refine ⟨(hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        (((hsl c).toOpenPartialHomeomorph _).symm.trans Ψ), trivial, ?_, ?_⟩
      · show (c, (u, s), t) ∈ ((hsl c).toOpenPartialHomeomorph _).target
        rw [(hsl c).toOpenPartialHomeomorph_target]
        exact mem_range_self _
      · show ((hsl c).toOpenPartialHomeomorph _).symm (c, (u, s), t) ∈ Ψ.source
        rw [(hsl c).toOpenPartialHomeomorph_left_inv]
        exact hΨ
    · obtain ⟨⟨c, q⟩, hp⟩ := p
      rw [hbd, boundary_subtype_of_isOpen hD, mem_preimage,
        mem_boundary_iff_of_isOpenEmbedding (hsl c) q, boundary_annulus_prod_unitInterval]
      have : q.1.2 ≠ 1 := fun e => (ne_of_lt hp) (congrArg Subtype.val e)
      show _ ↔ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 0 ∨ q.2 = 1
      simp [this]
  have hΦo : ∀ O : Set (ι × (Circle × I) × I), IsOpen O → O ⊆ D → IsOpen (Φ '' O) := fun O hO hOD => by
    have := hΦD _ (hO.preimage continuous_subtype_val)
    rwa [← image_image, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hOD] at this
  -- the pieces
  let A : Set M := (Φ '' {p | p.2.1.2 = 0})ᶜ
  have hA : IsOpen A := ((isClosed_eq (by fun_prop) continuous_const).isCompact.image
    Φ.continuous).isClosed.isOpen_compl
  have hΦA : ∀ p : (ι × (Circle × I) × I), Φ p ∈ A ↔ 0 < (p.2.1.2 : ℝ) := fun p => by
    refine ⟨fun h => lt_of_le_of_ne p.2.1.2.2.1 fun e => h ⟨p, Subtype.ext e.symm, rfl⟩, ?_⟩
    rintro h ⟨q, hq, e⟩
    rw [hinj e] at hq
    exact h.ne' (congrArg Subtype.val hq)
  let L : (ι × (Circle × I) × I) → ι × TubeDomain := Prod.map id shellPoint
  have hLc : Continuous L := continuous_id.prodMap continuous_shellPoint
  have hLi : Function.Injective L := Function.injective_id.prodMap shellPoint_injective
  have hLn : ∀ p, ‖((L p).2.2 : ℂ)‖ = 1 + (p.2.1.2 : ℝ) := fun p => norm_shellPoint p.2
  let mg : (ι × I × ball (0 : ℂ) 2) → ι × TubeDomain := fun y => (y.1, y.2.1, ⟨y.2.2, ball_subset_closedBall y.2.2.2⟩)
  have hmg : Continuous mg := by fun_prop
  have hmgi : Function.Injective mg := fun y y' e => by
    simp only [mg, Prod.mk.injEq, Subtype.ext_iff] at e
    exact Prod.ext e.1 (Prod.ext (Subtype.ext e.2.1) (Subtype.ext e.2.2))
  let V : Set (ι × I × ball (0 : ℂ) 2) := {y | 1 < ‖(y.2.2 : ℂ)‖}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  let e := (hLc.isClosedEmbedding hLi).isEmbedding.toHomeomorph
  have hVL : ∀ y : V, mg y ∈ range L := fun y => by
    obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := (mg y.1).2) y.2.le
    exact ⟨(y.1.1, q), Prod.ext rfl hq⟩
  let k : V → (ι × (Circle × I) × I) := fun y => e.symm ⟨mg y, hVL y⟩
  have hk : Continuous k := e.symm.continuous.comp ((hmg.comp continuous_subtype_val).subtype_mk _)
  have hLk : ∀ y, L (k y) = mg y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨mg y, hVL y⟩)
  have hks : ∀ y : V, 0 < ((k y).2.1.2 : ℝ) ∧ ((k y).2.1.2 : ℝ) < 1 := fun y => by
    have h := hLn (k y)
    rw [hLk] at h
    change ‖(y.1.2.2 : ℂ)‖ = _ at h
    exact ⟨by linarith [show 1 < ‖(y.1.2.2 : ℂ)‖ from y.2],
      by linarith [mem_ball_zero_iff.1 y.1.2.2.2]⟩
  let G : V → A := fun y => ⟨Φ (k y), (hΦA _).2 (hks y).1⟩
  let O₁ : Set (ι × (Circle × I) × I) := {p | 0 < (p.2.1.2 : ℝ) ∧ (p.2.1.2 : ℝ) < 1}
  have hO₁ : IsOpen O₁ := IsOpen.inter (s := {p : ι × (Circle × I) × I | 0 < (p.2.1.2 : ℝ)})
    (isOpen_lt continuous_const (by fun_prop)) hD
  let back : O₁ → V := fun p => ⟨(p.1.1, p.1.2.2, ⟨((L p).2.2 : ℂ), mem_ball_zero_iff.2 (by
    rw [hLn]; linarith [p.2.2])⟩), show 1 < ‖((L p).2.2 : ℂ)‖ by rw [hLn]; linarith [p.2.1]⟩
  have hbc : Continuous back := by
    refine Continuous.subtype_mk ((by fun_prop : Continuous fun p : O₁ => p.1.1).prodMk
      ((by fun_prop : Continuous fun p : O₁ => p.1.2.2).prodMk (Continuous.subtype_mk ?_ _))) _
    exact (by fun_prop : Continuous fun r : ι × TubeDomain => (r.2.2 : ℂ)).comp
      (hLc.comp continuous_subtype_val)
  have hkback : ∀ p : O₁, k (back p) = p := fun p => hLi (hLk (back p))
  have hbackk : ∀ y : V, back ⟨k y, hks y⟩ = y := fun y => Subtype.ext (hmgi (hLk y))
  have hG : IsOpenEmbedding G := by
    refine .of_continuous_injective_isOpenMap ((Φ.continuous.comp hk).subtype_mk _)
      (fun y y' h => Subtype.ext (hmgi ?_)) fun O hO => ?_
    · rw [← hLk, ← hLk, hinj (congrArg Subtype.val h)]
    · have himg : G '' O = Subtype.val ⁻¹' (Φ '' (Subtype.val '' (back ⁻¹' O))) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨k y, ⟨⟨k y, hks y⟩, ?_, rfl⟩, rfl⟩
          show back ⟨k y, hks y⟩ ∈ O
          rwa [hbackk]
        · rintro ⟨_, ⟨p, hp, rfl⟩, e'⟩
          exact ⟨back p, hp, Subtype.ext ((congrArg Φ (hkback p)).trans e')⟩
      rw [himg]
      exact (hΦo _ (hO₁.isOpenEmbedding_subtypeVal.isOpenMap _ (hO.preimage hbc))
        (Subtype.coe_image_subset _ _ |>.trans fun p hp => hp.2)).preimage continuous_subtype_val
  obtain ⟨X, _, a, b, ha, hb, hab, hglue⟩ := exists_openGluing hV hG
  -- the collars in the glued space
  have hab' : ∀ (y : (ι × I × ball (0 : ℂ) 2)) (h : 1 < ‖(y.2.2 : ℂ)‖), b y = a (G ⟨y, h⟩) := fun y h =>
    ((hglue _ y).2 ⟨h, rfl⟩).symm
  have hna : ∀ y : (ι × I × ball (0 : ℂ) 2), ‖(y.2.2 : ℂ)‖ ≤ 1 → b y ∉ range a := fun y h ⟨x, hx⟩ =>
    absurd ((hglue x y).1 hx).1 (not_lt.2 h)
  let inB : ∀ p : (ι × (Circle × I) × I), (p.2.1.2 : ℝ) < 1 → (ι × I × ball (0 : ℂ) 2) := fun p h => (p.1, p.2.2,
    ⟨((L p).2.2 : ℂ), mem_ball_zero_iff.2 (by rw [hLn]; linarith)⟩)
  let u : (ι × (Circle × I) × I) → X := fun p => if h : (p.2.1.2 : ℝ) < 1 then b (inB p h)
    else a ⟨Φ p, (hΦA p).2 (one_pos.trans_le (not_lt.1 h))⟩
  have hua : ∀ p (h : 0 < (p.2.1.2 : ℝ)), u p = a ⟨Φ p, (hΦA p).2 h⟩ := fun p h => by
    by_cases h1 : (p.2.1.2 : ℝ) < 1
    · simp only [u, dif_pos h1]
      rw [hab' (inB p h1) (show 1 < ‖((L p).2.2 : ℂ)‖ by rw [hLn]; linarith)]
      exact congrArg a (Subtype.ext (congrArg Φ (hkback ⟨p, h, h1⟩)))
    · simp only [u, dif_neg h1]
  have huc : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : (p.2.1.2 : ℝ) < 1
    · refine ContinuousOn.continuousAt ?_ (hD.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have hq : D.domRestrict u = b ∘ fun q : D => inB q q.2 := funext fun q => by
        show u q = b (inB q q.2)
        simp only [u, dif_pos (show (q.1.2.1.2 : ℝ) < 1 from q.2)]
      rw [hq]
      refine hb.continuous.comp ?_
      exact (by fun_prop : Continuous fun q : D => q.1.1).prodMk
        ((by fun_prop : Continuous fun q : D => q.1.2.2).prodMk (Continuous.subtype_mk
          ((by fun_prop : Continuous fun r : ι × TubeDomain => (r.2.2 : ℂ)).comp
            (hLc.comp continuous_subtype_val)) _))
    · have h0 : 0 < (p.2.1.2 : ℝ) := one_pos.trans_le (not_lt.1 h)
      have hD0 : IsOpen {q : (ι × (Circle × I) × I) | 0 < (q.2.1.2 : ℝ)} := isOpen_lt continuous_const (by fun_prop)
      refine ContinuousOn.continuousAt ?_ (hD0.mem_nhds h0)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (ha.continuous.comp (f := fun q : {q : (ι × (Circle × I) × I) | 0 < (q.2.1.2 : ℝ)} =>
        (⟨Φ q, (hΦA q).2 q.2⟩ : A)) ((Φ.continuous.comp continuous_subtype_val).subtype_mk _)).congr
          fun q => (hua q q.2).symm
  -- the tubes
  obtain ⟨τ, hτL, hτZ⟩ := exists_map_of_cover hLc hLi
    (Z := {r : ι × TubeDomain | ‖(r.2.2 : ℂ)‖ ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    (eq_univ_of_forall fun r => by
      by_cases h : ‖(r.2.2 : ℂ)‖ ≤ 1
      · exact Or.inr h
      · obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := r.2) (not_le.1 h).le
        exact Or.inl ⟨(r.1, q), Prod.ext rfl hq⟩)
    huc (v := fun r => if h : ‖(r.2.2 : ℂ)‖ < 2 then b (r.1, r.2.1, ⟨r.2.2, mem_ball_zero_iff.2 h⟩)
      else b (r.1, r.2.1, ⟨0, mem_ball_self two_pos⟩))
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hb.continuous.comp (f := fun r : {r : ι × TubeDomain // ‖(r.2.2 : ℂ)‖ ≤ 1} =>
        ((r.1.1, r.1.2.1, ⟨r.1.2.2, mem_ball_zero_iff.2 (lt_of_le_of_lt r.2 one_lt_two)⟩) : (ι × I × ball (0 : ℂ) 2)))
          (by fun_prop)).congr fun r => ?_
      simp [Set.domRestrict, lt_of_le_of_lt r.2 one_lt_two])
    (fun p hp => by
      have hs : (p.2.1.2 : ℝ) < 1 := by
        have : ‖((L p).2.2 : ℂ)‖ ≤ 1 := hp
        rw [hLn] at this
        linarith [p.2.1.2.2.1]
      simp only [u, dif_pos hs]
      rw [dif_pos (lt_of_le_of_lt (hp : ‖((L p).2.2 : ℂ)‖ ≤ 1) one_lt_two)]
      rfl)
  have hτb : ∀ y, τ (mg y) = b y := fun y => by
    by_cases h : ‖(y.2.2 : ℂ)‖ ≤ 1
    · rw [hτZ _ (show ‖((mg y).2.2 : ℂ)‖ ≤ 1 from h)]
      exact dif_pos (mem_ball_zero_iff.1 y.2.2.2)
    · rw [← hLk ⟨y, not_le.1 h⟩, hτL, hua _ (hks _).1]
      exact (hab' y (not_le.1 h)).symm
  -- the old manifold
  obtain ⟨j, hjΦ, hjZ⟩ := exists_map_of_cover Φ.continuous hinj
    (Z := (Φ '' D)ᶜ) (hΦo D hD subset_rfl).isClosed_compl
    (eq_univ_of_forall fun y => (em (y ∈ range Φ)).imp id fun h h' => h (image_subset_range _ _ h'))
    huc (v := fun y => if h : y ∈ A then a ⟨y, h⟩ else u (not_not.1 h).choose)
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : ∀ y ∈ (Φ '' D)ᶜ, y ∈ A := fun y hy ⟨p, hp, e'⟩ =>
        hy ⟨p, show (p.2.1.2 : ℝ) < 1 by rw [show p.2.1.2 = 0 from hp]; exact one_pos, e'⟩
      exact (ha.continuous.comp (f := fun y : ((Φ '' D)ᶜ : Set M) => (⟨y, hsub y y.2⟩ : A))
        (by fun_prop)).congr fun y => by simp [Set.domRestrict, hsub y y.2])
    (fun p hp => by
      have h : ¬(p.2.1.2 : ℝ) < 1 := fun h => hp ⟨p, h, rfl⟩
      have h0 : 0 < (p.2.1.2 : ℝ) := one_pos.trans_le (not_lt.1 h)
      rw [dif_pos ((hΦA p).2 h0), hua p h0])
  have hja : ∀ y : A, j y = a y := fun y => by
    by_cases h : (y : M) ∈ range Φ
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hjΦ, hua p ((hΦA p).1 (hp ▸ y.2))]
      exact congrArg a (Subtype.ext hp)
    · rw [hjZ _ fun h' => h (image_subset_range _ _ h'), dif_pos y.2]
  have hcase : ∀ z : X, z ∈ range a ∨ ∃ y : (ι × I × ball (0 : ℂ) 2), ‖(y.2.2 : ℂ)‖ ≤ 1 ∧ b y = z := fun z => by
    rcases hab.symm.subset (mem_univ z) with h | ⟨y, rfl⟩
    · exact Or.inl h
    · by_cases h : ‖(y.2.2 : ℂ)‖ ≤ 1
      · exact Or.inr ⟨y, h, rfl⟩
      · exact Or.inl ⟨_, (hab' y (not_le.1 h)).symm⟩
  have hτA : ∀ r, τ r ∈ range a ↔ 1 < ‖(r.2.2 : ℂ)‖ := fun r => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc
      have hy := hτb (r.1, r.2.1, ⟨r.2.2, mem_ball_zero_iff.2 ((not_lt.1 hc).trans_lt one_lt_two)⟩)
      exact hna _ (not_lt.1 hc) (hy ▸ h)
    · obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := r.2) h.le
      have hs : 0 < (q.1.2 : ℝ) := by rw [← hq, norm_shellPoint] at h; linarith
      refine ⟨⟨Φ (r.1, q), (hΦA _).2 hs⟩, ?_⟩
      rw [← hua (r.1, q) hs, ← hτL]
      exact congrArg τ (Prod.ext rfl hq)
  have hτi : Function.Injective τ := fun r r' e' => by
    by_cases h : ‖(r.2.2 : ℂ)‖ ≤ 1
    · have h' : ‖(r'.2.2 : ℂ)‖ ≤ 1 := not_lt.1 fun h' => not_lt.2 h
        ((hτA r).1 (e' ▸ (hτA r').2 h'))
      have hy := hτb (r.1, r.2.1, ⟨r.2.2, mem_ball_zero_iff.2 (h.trans_lt one_lt_two)⟩)
      have hy' := hτb (r'.1, r'.2.1, ⟨r'.2.2, mem_ball_zero_iff.2 (h'.trans_lt one_lt_two)⟩)
      exact congrArg mg (hb.injective (hy.symm.trans (e'.trans hy')))
    · have h' : 1 < ‖(r'.2.2 : ℂ)‖ := (hτA r').1 (e' ▸ (hτA r).2 (not_le.1 h))
      obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := r.2) (not_le.1 h).le
      obtain ⟨q', hq'⟩ := exists_shellPoint_eq (p := r'.2) h'.le
      have hr : r = L (r.1, q) := Prod.ext rfl hq.symm
      have hr' : r' = L (r'.1, q') := Prod.ext rfl hq'.symm
      have h0 : 0 < (q.1.2 : ℝ) := by
        have := not_le.1 h; rw [← hq, norm_shellPoint] at this; linarith
      have h0' : 0 < (q'.1.2 : ℝ) := by rw [← hq', norm_shellPoint] at h'; linarith
      rw [hr, hr', hτL, hτL, hua (r.1, q) h0, hua (r'.1, q') h0'] at e'
      rw [hr, hr', hinj (congrArg Subtype.val (ha.injective e'))]
  have hjτ : ∀ p : (ι × (Circle × I) × I), τ (L p) = j (Φ p) := fun p => (hτL p).trans (hjΦ p).symm
  have hout : ∀ y : M, y ∉ A → ∃ p : (ι × (Circle × I) × I), p.2.1.2 = 0 ∧ Φ p = y ∧ j y = τ (L p) ∧ j y ∉ range a := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := not_not.1 hy
    refine ⟨p, hp, rfl, (hjτ p).symm, ?_⟩
    rw [← hjτ, hτA, hLn, show p.2.1.2 = 0 from hp]
    simp
  have hji : Function.Injective j := fun y y' e' => by
    by_cases h : y ∈ A <;> by_cases h' : y' ∈ A
    · rw [hja ⟨y, h⟩, hja ⟨y', h'⟩] at e'
      exact congrArg Subtype.val (ha.injective e')
    · obtain ⟨p, -, -, -, hn⟩ := hout y' h'
      exact absurd ⟨⟨y, h⟩, ((hja ⟨y, h⟩).symm.trans e')⟩ hn
    · obtain ⟨p, -, -, -, hn⟩ := hout y h
      exact absurd ⟨⟨y', h'⟩, ((hja ⟨y', h'⟩).symm.trans e'.symm)⟩ hn
    · obtain ⟨p, -, rfl, hp, -⟩ := hout y h
      obtain ⟨q, -, rfl, hq, -⟩ := hout y' h'
      rw [hp, hq] at e'
      rw [hLi (hτi e')]
  -- the topology
  have : T2Space X := by
    refine t2Space_of_isClosed_glued ha hb hab ?_
    rw [show {p : A × (ι × I × ball (0 : ℂ) 2) | a p.1 = b p.2} = (fun p : A × (ι × I × ball (0 : ℂ) 2) => ((p.1 : M), mg p.2)) ⁻¹'
      range (fun p : (ι × (Circle × I) × I) => (Φ p, L p)) from ?_]
    · exact (isCompact_range (Φ.continuous.prodMk hLc)).isClosed.preimage (by fun_prop)
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨hy, hx⟩ := (hglue x y).1 h
      exact ⟨k ⟨y, hy⟩, Prod.ext (congrArg Subtype.val hx) (hLk _)⟩
    · rintro ⟨p, hp⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hp
      have hyV : y ∈ V := by
        show 1 < ‖((mg y).2.2 : ℂ)‖
        rw [← hy, hLn]
        linarith [(hΦA p).1 (hx.symm ▸ x.2)]
      refine (hglue x y).2 ⟨hyV, Subtype.ext ?_⟩
      show Φ (k ⟨y, hyV⟩) = x
      rw [show k ⟨y, hyV⟩ = p from hLi ((hLk _).trans hy.symm)]
      exact hx
  have : CompactSpace X := by
    refine ⟨?_⟩
    rw [show (univ : Set X) = range j ∪ range τ from (eq_univ_of_forall fun z => ?_).symm]
    · exact (isCompact_range j.continuous).union (isCompact_range τ.continuous)
    rcases hcase z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · exact Or.inl ⟨x, hja x⟩
    · exact Or.inr ⟨mg y, hτb y⟩
  have : SecondCountableTopology X := by
    have : SecondCountableTopology (ι × I × ball (0 : ℂ) 2) := inferInstance
    have := ha.isEmbedding.toHomeomorph.symm.secondCountableTopology
    have := hb.isEmbedding.toHomeomorph.symm.secondCountableTopology
    have : ∀ i : Bool, SecondCountableTopology ↥(cond i (range a) (range b)) := by
      rintro (_ | _) <;> assumption
    exact TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun i => cond i (range a) (range b))
      (by rintro (_ | _); exacts [hb.isOpen_range, ha.isOpen_range])
      (by rw [← union_eq_iUnion]; exact hab)
  -- charts and boundary
  have hbc : ∀ c, IsOpenEmbedding fun q : I × ball (0 : ℂ) 2 => b (c, q) := fun c =>
    hb.comp (.of_continuous_injective_isOpenMap (by fun_prop) (fun x y h => (Prod.mk_inj.1 h).2)
      fun S hS => by
        rw [show Prod.mk c '' S = {c} ×ˢ S from singleton_prod.symm]
        exact (isOpen_discrete _).prod hS)
  have hball : ∀ w : ball (0 : ℂ) 2, ∃ φ : OpenPartialHomeomorph (ball (0 : ℂ) 2)
      (EuclideanSpace ℝ (Fin 2)), w ∈ φ.source := fun w => by
    have : Nonempty (ball (0 : ℂ) 2) := ⟨w⟩
    exact ⟨((isOpen_ball (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      _).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, trivial⟩
  have hX : IsTopologicalManifold 3 X := by
    refine isTopologicalManifold_of_forall_exists_chart fun z => ?_
    rcases hcase z with ⟨x, rfl⟩ | ⟨⟨c, t, w⟩, -, rfl⟩
    · exact (hM.of_isOpen hA).exists_halfSpace_chart_apply ha x
    · obtain ⟨ψ, hψ⟩ := exists_halfSpaceChart_unitInterval t
      obtain ⟨φ, hφ⟩ := hball w
      have : Nonempty (I × ball (0 : ℂ) 2) := ⟨(t, w)⟩
      refine ⟨((hbc c).toOpenPartialHomeomorph _).symm.trans
        ((ψ.prod φ).trans (halfSpaceAppend 1 2).toOpenPartialHomeomorph), ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨?_, ?_⟩
      · show b (c, t, w) ∈ ((hbc c).toOpenPartialHomeomorph _).target
        rw [(hbc c).toOpenPartialHomeomorph_target]
        exact ⟨(t, w), rfl⟩
      · rw [mem_preimage, show b (c, t, w) = (fun q => b (c, q)) (t, w) from rfl,
          (hbc c).toOpenPartialHomeomorph_left_inv]
        simp [hψ, hφ]
  have hba : ∀ y : (ι × I × ball (0 : ℂ) 2), b y ∈ boundary 3 X ↔ y.2.1 = 0 ∨ y.2.1 = 1 := fun ⟨c, t, w⟩ => by
    rw [show b (c, t, w) = (fun q => b (c, q)) (t, w) from rfl,
      mem_boundary_iff_of_isOpenEmbedding (hbc c)]
    have h := mem_boundary_prod_iff (k := 1) (m := 2) (y := t) (x := w)
      (exists_halfSpaceChart_unitInterval t) (hball w)
    change (t, w) ∈ boundary 3 (I × ball (0 : ℂ) 2) ↔ _ at h
    rw [h, boundary_unitInterval]
    rfl
  have haa : ∀ x : A, a x ∈ boundary 3 X ↔ (x : M) ∈ boundary 3 M := fun x => by
    rw [mem_boundary_iff_of_isOpenEmbedding ha, boundary_subtype_of_isOpen hA]
    rfl
  have hτbd : ∀ r, τ r ∈ boundary 3 X ↔ r.2.1 = 0 ∨ r.2.1 = 1 := fun r => by
    by_cases h : ‖(r.2.2 : ℂ)‖ < 2
    · rw [← hba (r.1, r.2.1, ⟨r.2.2, mem_ball_zero_iff.2 h⟩), ← hτb]
    · obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := r.2) (by linarith [not_lt.1 h])
      have hs : 0 < (q.1.2 : ℝ) := by
        have := not_lt.1 h; rw [← hq, norm_shellPoint] at this; linarith
      rw [show r = L (r.1, q) from Prod.ext rfl hq.symm, hτL, hua (r.1, q) hs, haa, hbd,
        or_iff_right fun e' : q.1.2 = 0 => hs.ne' (congrArg Subtype.val e')]
      rfl
  have hjbd : ∀ y, j y ∈ boundary 3 X ↔ y ∈ boundary 3 M ∧
      ∀ c ζ t, y = Φ (c, (ζ, 0), t) → t = 0 ∨ t = 1 := fun y => by
    by_cases hy : y ∈ A
    · rw [hja ⟨y, hy⟩, haa, and_iff_left]
      intro c ζ t e'
      exact absurd ⟨_, rfl, e'.symm⟩ hy
    · obtain ⟨⟨c, ⟨ζ, s⟩, t⟩, hs, rfl, hp, -⟩ := hout y hy
      obtain rfl : s = 0 := hs
      rw [hp, hτbd, and_iff_right ((hbd _ _).2 (Or.inl rfl))]
      refine ⟨fun h c' ζ' t' e' => ?_, fun h => h c ζ t rfl⟩
      rw [← (Prod.mk.inj (Prod.mk.inj (hinj e')).2).2]
      exact h
  have hrange : range j = (⋃ c, (fun p => τ (c, p)) '' {p : TubeDomain | ‖(p.2 : ℂ)‖ < 1})ᶜ := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩ hz
      obtain ⟨c, p, hp, e'⟩ := mem_iUnion.1 hz
      have hp' : ‖(p.2 : ℂ)‖ < 1 := hp
      by_cases hy : y ∈ A
      · exact not_lt.2 hp'.le ((hτA (c, p)).1 ⟨⟨y, hy⟩, (hja ⟨y, hy⟩).symm.trans e'.symm⟩)
      · obtain ⟨q, -, -, hq, -⟩ := hout y hy
        have := congrArg (fun r : ι × TubeDomain => ‖(r.2.2 : ℂ)‖) (hτi (e'.trans hq))
        simp only [hLn] at this
        linarith [q.2.1.2.2.1]
    · intro hz
      rcases hcase z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨x, hja x⟩
      · have h1 : 1 ≤ ‖((mg y).2.2 : ℂ)‖ := not_lt.1 fun h =>
          hz (mem_iUnion.2 ⟨y.1, (mg y).2, h, hτb y⟩)
        obtain ⟨q, hq⟩ := exists_shellPoint_eq (p := (mg y).2) h1
        exact ⟨Φ (y.1, q), by rw [← hjτ, ← hτb]; exact congrArg τ (Prod.ext rfl hq)⟩
  -- connectedness
  have : ConnectedSpace X := by
    obtain ⟨y₀⟩ : Nonempty M := inferInstance
    have : PreconnectedSpace (closedBall (0 : ℂ) 2) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 2).isPreconnected
    have hpj : IsPreconnected (range j) := isPreconnected_range j.continuous
    let S : Option ι → Set X := fun c => c.elim (range j) fun c => range j ∪ range fun p => τ (c, p)
    have hS : ∀ c, IsPreconnected (S c) := fun c => c.rec hpj fun c =>
      hpj.union' ⟨j (Φ (c, (1, 0), 0)), mem_range_self _, _, hjτ (c, (1, 0), 0)⟩
        (isPreconnected_range (τ.continuous.comp (by fun_prop)))
    have hU : (⋃ c, S c) = univ := eq_univ_of_forall fun z => by
      rcases hcase z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact mem_iUnion.2 ⟨none, x, hja x⟩
      · exact mem_iUnion.2 ⟨some y.1, Or.inr ⟨(mg y).2, hτb y⟩⟩
    have : PreconnectedSpace X := ⟨hU ▸ isPreconnected_iUnion
      ⟨j y₀, mem_iInter.2 fun c => c.rec ⟨y₀, rfl⟩ fun c => Or.inl ⟨y₀, rfl⟩⟩ hS⟩
    exact { toNonempty := ⟨j y₀⟩ }
  -- orientation
  let U : Set M := A ∩ manifoldInterior 3 M
  have hUo : IsOpen U := hA.inter (isOpen_manifoldInterior hM)
  have hjU : IsOpenEmbedding (U.domRestrict j) := by
    rw [show U.domRestrict j = a ∘ inclusion (inter_subset_left : U ⊆ A) from
      funext fun y => hja ⟨y, y.2.1⟩]
    exact ha.comp (IsOpenEmbedding.of_comp _ hA.isOpenEmbedding_subtypeVal
      hUo.isOpenEmbedding_subtypeVal)
  have hch : ∀ p : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2), ∃ e' : OpenPartialHomeomorph (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) (EuclideanSpace ℝ (Fin 3)),
      p ∈ e'.source := fun ⟨c, t, w⟩ => by
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨t⟩
    have : Nonempty (ball (0 : ℂ) 2) := ⟨w⟩
    have : Nonempty (Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) := ⟨(t, w)⟩
    have hc : IsOpenEmbedding (Prod.mk c : _ → (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2)) :=
      .of_continuous_injective_isOpenMap (by fun_prop) (fun x y h => (Prod.mk_inj.1 h).2)
        fun S hS => by
          rw [show Prod.mk c '' S = {c} ×ˢ S from singleton_prod.symm]
          exact (isOpen_discrete _).prod hS
    refine ⟨(hc.toOpenPartialHomeomorph _).symm.trans
      (((isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).prod
        (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).transHomeomorph
        (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
          (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
            finrank_euclideanSpace_fin])).toHomeomorph), ?_, ?_⟩
    · show (c, t, w) ∈ (hc.toOpenPartialHomeomorph _).target
      rw [hc.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    · rw [mem_preimage, OpenPartialHomeomorph.symm_symm, hc.toOpenPartialHomeomorph_left_inv]
      exact ⟨trivial, trivial⟩
  obtain ⟨n, ⟨N⟩⟩ := Finite.exists_equiv_fin ι
  let K : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) → Space := fun p => !₂[((N p.1 : ℕ) : ℝ) + p.2.1, (p.2.2 : ℂ).re, (p.2.2 : ℂ).im]
  have hKc : Continuous K := continuous_prod_of_discrete_left.2 fun c => by fun_prop
  have hKi : Function.Injective K := by
    rintro ⟨c, t, w⟩ ⟨c', t', w'⟩ h
    obtain ⟨h0, h1, h2⟩ := eq_iff_coord.1 h
    change ((N c : ℕ) : ℝ) + (t : ℝ) = (N c' : ℕ) + (t' : ℝ) at h0
    have hlt : (N c : ℕ) < (N c' : ℕ) + 1 ∧ (N c' : ℕ) < (N c : ℕ) + 1 := by
      constructor <;> rw [← Nat.cast_lt (α := ℝ)] <;> push_cast <;>
        linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    obtain rfl : c = c' := N.injective (Fin.ext (by omega))
    exact Prod.ext rfl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (Complex.ext h1 h2)))
  obtain ⟨hKe, -⟩ := isOpenEmbedding_interior_of_injective
    (isTopologicalManifold_euclideanSpace (n := 3)) hch hKc hKi
  obtain ⟨μB, hμB⟩ := exists_isFamilyOn_pullback isFamilyOn_spaceClass hKe fun _ => mem_univ _
  have : RegularSpace (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) := hKe.isEmbedding.isInducing.regularSpace
  let inI : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) → (ι × I × ball (0 : ℂ) 2) := fun p => (p.1, ⟨p.2.1, p.2.1.2.1.le, p.2.1.2.2.le⟩, p.2.2)
  obtain ⟨hb', hb'I⟩ := isOpenEmbedding_interior_of_injective hX hch
    (hb.continuous.comp (by fun_prop : Continuous inI)) (hb.injective.comp fun p q h => by
      simp only [inI, Prod.mk.injEq, Subtype.ext_iff] at h
      exact Prod.ext h.1 (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2)))
  have hI0 : ∀ p : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2), ¬((inI p).2.1 = 0 ∨ (inI p).2.1 = 1) := fun p h => h.elim
    (fun h => p.2.1.2.1.ne' (congrArg Subtype.val h)) fun h => p.2.1.2.2.ne (congrArg Subtype.val h)
  have hpre : ∀ p : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2), b (inI p) ∈ j '' U ↔ 1 < ‖(p.2.2 : ℂ)‖ := fun p => by
    constructor
    · rintro ⟨y, hy, e'⟩
      rw [hja ⟨y, hy.1⟩] at e'
      exact ((hglue _ _).1 e').1
    · intro h
      refine ⟨G ⟨inI p, h⟩, ⟨(G ⟨inI p, h⟩).2, fun {_} hb'' => hI0 p ?_⟩, (hja _).trans
        (hab' _ h).symm⟩
      exact (hba _).1 (hab' (inI p) h ▸ (haa (G ⟨inI p, h⟩)).2 hb'')
  refine ⟨X, inferInstance, j, fun c => ⟨fun p => τ (c, p), by fun_prop⟩, hX, inferInstance,
    inferInstance, ?_, (j.continuous.isClosedEmbedding hji).isEmbedding,
    ((τ.continuous.isClosedEmbedding hτi).isEmbedding : IsEmbedding fun p => τ p), hrange,
    fun c q => hjτ (c, q), hjbd, fun c p => hτbd (c, p)⟩
  refine nonempty_orientation_of_openCover hX ((isFamilyOn_localClass o hM).mono hUo
    inter_subset_right) hμB hjU hb' (C := fun c : ι => {p : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) | p.1 = c})
    (fun c => (isOpen_discrete ({c} : Set ι)).preimage continuous_fst) (fun p => ⟨p.1, rfl⟩)
    (fun _ _ p h h' => h.symm.trans h') (fun c => ?_) ?_
  · rw [show {p : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2) | p.1 = c} ∩ (b ∘ inI) ⁻¹' (j '' U) =
      range (fun q : Ioo (0 : ℝ) 1 × Circle × Ioo (1 : ℝ) 2 => ((c, q.1, ⟨q.2.2.1 • (q.2.1 : ℂ), by
        rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [q.2.2.2.1])]
        exact q.2.2.2.2⟩) : (ι × Ioo (0 : ℝ) 1 × ball (0 : ℂ) 2))) from ?_]
    · have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
      have : PreconnectedSpace (Ioo (1 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioo
      exact isPreconnected_range (by fun_prop)
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply, hpre]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨(p.2.1, Circle.exp (p.2.2 : ℂ).arg, ⟨‖(p.2.2 : ℂ)‖, h, mem_ball_zero_iff.1 p.2.2.2⟩),
        Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))⟩
      simp [Circle.coe_exp, Complex.real_smul]
    · rintro ⟨q, rfl⟩
      refine ⟨rfl, ?_⟩
      show 1 < ‖q.2.2.1 • (q.2.1 : ℂ)‖
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [q.2.2.2.1])]
      exact q.2.2.2.1
  · refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ (range_subset_iff.2 hb'I))
    · rcases hcase z with ⟨x, rfl⟩ | ⟨⟨c, t, w⟩, -, rfl⟩
      · exact Or.inl ⟨x, ⟨x.2, fun {_} h => hz ((haa x).2 h)⟩, hja x⟩
      · have ht : ¬(t = 0 ∨ t = 1) := fun h => hz ((hba _).2 h)
        push Not at ht
        exact Or.inr ⟨(c, ⟨t, lt_of_le_of_ne t.2.1 fun h => ht.1 (Subtype.ext h.symm),
          lt_of_le_of_ne t.2.2 fun h => ht.2 (Subtype.ext h)⟩, w), rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      intro _ h
      refine hy.2 ?_
      have h' : j y ∈ boundary 3 X := h
      rwa [hja ⟨y, hy.1⟩, haa] at h'

end FiniteTypeFoundations

end
