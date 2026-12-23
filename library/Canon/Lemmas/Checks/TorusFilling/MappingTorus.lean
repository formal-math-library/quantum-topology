/-
The filled mapping torus of a homeomorphism of a surface with boundary.
-/
import Canon.Lemmas.Checks.TorusFilling.Collapse
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# The filled mapping torus

Let `φ` be a homeomorphism of a compact surface `F` that fixes every point of the boundary.  The
boundary of the mapping torus of `φ` is the product of the boundary of `F` with the circle.

* `FilledMappingTorus φ`: the closed manifold got by pasting in `D² × ∂F`, so that the circles
  over the points of `∂F` bound discs.
* `exists_homeomorph`: collapsing these circles gives the same space.
-/

open Set Topology Metric TopManifold Real
open scoped unitInterval

noncomputable section

namespace Checks.TorusFilling

/-! ### The boundary of the mapping torus -/

/-- The point of the circle at the time `s`. -/
def turn : C(I, Circle) :=
  ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩

/-- Every point of the circle is reached. -/
theorem turn_surjective : Function.Surjective turn := by
  intro u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine ⟨⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Circle.exp_eq_exp.2 ⟨-⌊t / (2 * π)⌋, ?_⟩⟩
  have := Int.self_sub_floor (t / (2 * π))
  have h := pi_pos
  push_cast
  rw [← this]
  field_simp
  ring

/-- Only the first and the last time agree. -/
theorem turn_eq_iff {s t : I} :
    turn s = turn t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h := pi_pos
    have hm' : (s : ℝ) = t + m := by
      have : 2 * π * ((s : ℝ) - (t + m)) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have h1 : m ≤ 1 := by exact_mod_cast (by linarith [s.2.2, t.2.1] : (m : ℝ) ≤ 1)
    have h2 : -1 ≤ m := by exact_mod_cast (by linarith [s.2.1, t.2.2] : (-1 : ℝ) ≤ m)
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hm'
      have h0 : (s : ℝ) = 0 := by linarith [s.2.1, t.2.2]
      exact Or.inr (Or.inl ⟨Subtype.ext h0, Subtype.ext (by linarith : (t : ℝ) = 1)⟩)
    · exact Or.inl (Subtype.ext (by simpa using hm'))
    · push_cast at hm'
      have h0 : (t : ℝ) = 0 := by linarith [s.2.2, t.2.1]
      exact Or.inr (Or.inr ⟨Subtype.ext (by linarith : (s : ℝ) = 1), Subtype.ext h0⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Circle.exp_eq_exp.2 ⟨-1, by simp⟩
    · exact Circle.exp_eq_exp.2 ⟨1, by simp⟩

variable {F : Type*} [TopologicalSpace F] [CompactSpace F] {φ : F ≃ₜ F}

/-- The mapping torus of a surface is a manifold of dimension three. -/
theorem isTopologicalManifold_mappingTorus (hF : IsTopologicalManifold 2 F) :
    IsTopologicalManifold 3 (MappingTorusB φ) := by
  have := hF.t2Space
  have := (MappingTorusB.isPresentation_mk φ).t2Space
  refine isTopologicalManifold_of_compactSpace (n := 3) fun m => ?_
  obtain ⟨a, rfl⟩ := MappingTorusB.mk_surjective φ m
  obtain ⟨e, ha, he⟩ := MappingTorusB.isLocalHomeomorph_mk φ a
  obtain ⟨Φ, hΦ⟩ := (hF.prod_one isTopologicalManifold_real).exists_halfSpace_chart a
  refine ⟨e.symm.trans Φ, ?_⟩
  rw [he]
  simp [ha, hΦ]

omit [CompactSpace F] in
/-- Its boundary lies over the boundary of the surface. -/
theorem mk_mem_boundary_iff (hF : IsTopologicalManifold 2 F) (x : F) (t : ℝ) :
    MappingTorusB.mk φ (x, t) ∈ boundary 3 (MappingTorusB φ) ↔ x ∈ boundary 2 F := by
  rw [apply_mem_boundary_iff_of_isLocalHomeomorph (MappingTorusB.isLocalHomeomorph_mk φ)]
  exact mem_boundary_prod_iff (k := 2) (m := 1) (hF.exists_halfSpace_chart x)
    (exists_chart_euclideanSpace t)

/-- **The boundary of the mapping torus is `∂F × S¹`** when every point of `∂F` is fixed. -/
theorem exists_boundaryTorus (hF : IsTopologicalManifold 2 F) (hφ : ∀ x ∈ boundary 2 F, φ x = x) :
    ∃ h : C(boundary 2 F × Circle, MappingTorusB φ), Function.Injective h ∧
      range h = boundary 3 (MappingTorusB φ) ∧
      ∀ y s, h (y, turn s) = MappingTorusB.mk φ (y, 1 - s) := by
  have := hF.t2Space
  have hc : IsClosed (boundary 2 F) :=
    isClosed_boundary_of_forall_exists_chart fun x => hF.exists_halfSpace_chart x
  have : CompactSpace (boundary 2 F) := isCompact_iff_compactSpace.1 hc.isCompact
  let T : C(boundary 2 F × I, boundary 2 F × Circle) := (ContinuousMap.id _).prodMap turn
  have hT : IsQuotientMap T := T.continuous.isClosedMap.isQuotientMap T.continuous
    (Function.surjective_id.prodMap turn_surjective)
  let k : C(boundary 2 F × I, MappingTorusB φ) :=
    ⟨fun p => MappingTorusB.mk φ (p.1, 1 - p.2),
      (MappingTorusB.continuous_mk φ).comp (by fun_prop)⟩
  have hk : ∀ p q, k p = k q ↔ T p = T q := by
    rintro ⟨⟨x, hx⟩, s⟩ ⟨⟨y, hy⟩, t⟩
    refine ((MappingTorusB.isPresentation_mk φ).apply_eq_iff_of_mem_Icc (x := x) (y := y)
      (σ s).2 (σ t).2).trans ?_
    rw [hφ x hx, hφ y hy]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨h0, h1, rfl⟩ | ⟨h0, h1, rfl⟩) <;>
        refine Prod.ext rfl (turn_eq_iff.2 ?_)
      · exact Or.inl (unitInterval.symm_bijective.1 (Subtype.ext h))
      · exact Or.inr (Or.inr ⟨unitInterval.symm_bijective.1 (Subtype.ext (by simpa using h0)),
          unitInterval.symm_bijective.1 (Subtype.ext (by simpa using h1))⟩)
      · exact Or.inr (Or.inl ⟨unitInterval.symm_bijective.1 (Subtype.ext (by simpa using h0)),
          unitInterval.symm_bijective.1 (Subtype.ext (by simpa using h1))⟩)
    · intro h
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
      obtain rfl : x = y := congrArg Subtype.val h1
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := turn_eq_iff.1 h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp, by simp, rfl⟩)
      · exact Or.inr (Or.inl ⟨by simp, by simp, rfl⟩)
  have hf : Function.FactorsThrough k T := fun p q h => (hk p q).2 h
  have hl : ∀ p, hT.lift k hf (T p) = k p := fun p =>
    congrArg (fun f : C(boundary 2 F × I, MappingTorusB φ) => f p) (hT.lift_comp k hf)
  refine ⟨hT.lift k hf, fun a b h => ?_, ?_, fun y s => hl (y, s)⟩
  · obtain ⟨p, rfl⟩ := hT.surjective a
    obtain ⟨q, rfl⟩ := hT.surjective b
    rw [hl, hl] at h
    exact (hk p q).1 h
  · ext m
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨p, rfl⟩ := hT.surjective a
      rw [hl]
      exact (mk_mem_boundary_iff hF _ _).2 p.1.2
    · intro hm
      obtain ⟨x, t, ht, rfl⟩ := (MappingTorusB.isPresentation_mk φ).exists_mem_Icc m
      refine ⟨T (⟨x, (mk_mem_boundary_iff hF _ _).1 hm⟩, σ ⟨t, ht⟩), (hl _).trans ?_⟩
      exact congrArg (fun s => MappingTorusB.mk φ (x, s)) (sub_sub_self 1 t)

/-! ### Pasting in a solid torus -/

/-- The pastings that make the filled mapping torus from `[0, 1] × F` and `D² × ∂F`: the point
`(1, x)` is pasted to `(0, φ x)`, and over a point `y` of the boundary of `F` the interval is
wrapped around the circle `∂D² × {y}`. -/
inductive Pasting (φ : F ≃ₜ F) :
    (I × F) ⊕ Disc × boundary 2 F → (I × F) ⊕ Disc × boundary 2 F → Prop
  | ends (x : F) : Pasting φ (Sum.inl (1, x)) (Sum.inl (0, φ x))
  | torus (s : I) (y : boundary 2 F) :
      Pasting φ (Sum.inl (s, y)) (Sum.inr (rim (turn s), y))

/-- The filled mapping torus: the mapping torus of `φ`, closed by the solid torus `D² × ∂F`. -/
def FilledMappingTorus (φ : F ≃ₜ F) : Type _ :=
  Quot (Pasting φ)

instance : TopologicalSpace (FilledMappingTorus φ) :=
  inferInstanceAs (TopologicalSpace (Quot (Pasting φ)))

/-- The fibre at the time zero. -/
def fibre (φ : F ≃ₜ F) : C(F, FilledMappingTorus φ) :=
  ⟨fun x => Quot.mk _ (Sum.inl (0, x)), continuous_quot_mk.comp (by fun_prop)⟩

/-- **Filling is collapsing.**  The filled mapping torus is homeomorphic to every Hausdorff
quotient of the cylinder `F × [0, 1]` in which the ends are identified as in the mapping torus,
the circles over the boundary points of `F` are collapsed, and nothing else happens.  The core of
the solid torus goes to the images of the circles, and the inclusion of the fibre is homotopic to
that of the bottom of the cylinder. -/
theorem exists_homeomorph (hF : IsTopologicalManifold 2 F) (hφ : ∀ x ∈ boundary 2 F, φ x = x)
    {C : Type*} [TopologicalSpace C] [T2Space C] (p : C(F × I, C)) (hs : Function.Surjective p)
    (hp : ∀ x y s t, p (x, s) = p (y, t) ↔
      MappingTorusB.mk φ (x, s) = MappingTorusB.mk φ (y, t) ∨ x = y ∧ x ∈ boundary 2 F) :
    ∃ e : FilledMappingTorus φ ≃ₜ C,
      (∀ y : boundary 2 F, e (Quot.mk _ (Sum.inr (centre, y))) = p (y, 0)) ∧
      ((e : C(_, C)).comp (fibre φ)).Homotopic (p.comp ⟨fun x => (x, 0), by fun_prop⟩) := by
  have := hF.t2Space
  have hc : IsClosed (boundary 2 F) :=
    isClosed_boundary_of_forall_exists_chart fun x => hF.exists_halfSpace_chart x
  have : CompactSpace (boundary 2 F) := isCompact_iff_compactSpace.1 hc.isCompact
  have hmk := MappingTorusB.isPresentation_mk φ
  obtain ⟨h, hi, hr, hh⟩ := exists_boundaryTorus hF hφ
  let Q : C(F × I, MappingTorusB φ) := ⟨fun a => MappingTorusB.mk φ (a.1, a.2),
    hmk.isQuotientMap_restrict_Icc.continuous⟩
  have hQ : IsQuotientMap Q := hmk.isQuotientMap_restrict_Icc
  have hf : Function.FactorsThrough p Q := fun a b H => (hp _ _ _ _).2 (Or.inl H)
  let c : C(MappingTorusB φ, C) := hQ.lift p hf
  have hcQ : ∀ a, c (Q a) = p a := fun a =>
    congrArg (fun f : C(F × I, C) => f a) (hQ.lift_comp p hf)
  have hx : ∀ x s a u, h (a, u) = Q (x, s) → x = a := by
    intro x s a u H
    obtain ⟨r, rfl⟩ := turn_surjective u
    rcases (hmk.apply_eq_iff_of_mem_Icc (σ r).2 s.2).1 ((hh a r).symm.trans H) with
      ⟨H, -⟩ | ⟨-, -, H⟩ | ⟨-, -, H⟩
    · exact H.symm
    · exact H.trans (hφ a a.2)
    · exact φ.injective (H.symm.trans (hφ a a.2).symm)
  have hhQ : ∀ (a : boundary 2 F) s, h (a, turn (σ s)) = Q (a, s) := fun a s =>
    (hh a (σ s)).trans (congrArg (fun t => MappingTorusB.mk φ (a, t)) (sub_sub_self 1 (s : ℝ)))
  have hck : ∀ m m', c m = c m' ↔ m = m' ∨ ∃ a u v, h (a, u) = m ∧ h (a, v) = m' := by
    intro m m'
    obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    obtain ⟨⟨y, t⟩, rfl⟩ := hQ.surjective m'
    rw [hcQ, hcQ, hp]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨⟨x, hb⟩, _, _, hhQ ⟨x, hb⟩ s, hhQ ⟨x, hb⟩ t⟩
    · rintro ⟨a, u, v, h1, h2⟩
      exact ⟨(hx _ _ _ _ h1).trans (hx _ _ _ _ h2).symm, (hx _ _ _ _ h1).symm ▸ a.2⟩
  obtain ⟨G, hG, hG1, hG2, hG3, hG4, hG5⟩ := exists_filling
    (isTopologicalManifold_mappingTorus hF) h hi hr c
    (fun z => (hs z).imp' Q fun a ha => (hcQ a).trans ha) hck
  let J : C(I × F, MappingTorusB φ) := Q.comp ⟨fun a => (φ a.2, σ a.1), by fun_prop⟩
  have hJ : ∀ s x t y, J (s, x) = J (t, y) ↔
      (x = y ∧ s = t) ∨ (s = 1 ∧ t = 0 ∧ y = φ x) ∨ (s = 0 ∧ t = 1 ∧ x = φ y) := by
    intro s x t y
    refine (hmk.apply_eq_iff_of_mem_Icc (x := φ x) (y := φ y) (σ s).2 (σ t).2).trans ?_
    simp only [φ.injective.eq_iff, Subtype.ext_iff, unitInterval.coe_symm_eq, Icc.coe_one,
      Icc.coe_zero, sub_eq_zero, sub_right_inj, eq_comm (a := (1 : ℝ)), sub_eq_self]
  have hJh : ∀ s (y : boundary 2 F), J (s, y) = h (y, turn s) := fun s y =>
    (congrArg (fun x => MappingTorusB.mk φ (x, ((σ s : I) : ℝ))) (hφ y y.2)).trans (hh y s).symm
  let K : C((I × F) ⊕ Disc × boundary 2 F, C) := G.comp ⟨Sum.map J id, by fun_prop⟩
  have hK : ∀ a b, Pasting φ a b → K a = K b := by
    rintro _ _ (x | ⟨s, y⟩)
    · exact congrArg (fun m => G (Sum.inl m)) ((hJ _ _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact (hG3 _ _ _).2 ⟨turn s, (hJh s y).symm, rfl⟩
  have hll : ∀ s x t y, J (s, x) = J (t, y) →
      Quot.mk (Pasting φ) (Sum.inl (s, x)) = Quot.mk (Pasting φ) (Sum.inl (t, y)) := by
    intro s x t y H
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := (hJ _ _ _ _).1 H
    · rfl
    · exact Quot.sound (Pasting.ends x)
    · exact (Quot.sound (Pasting.ends y)).symm
  have hlr : ∀ s x z y, K (Sum.inl (s, x)) = K (Sum.inr (z, y)) →
      Quot.mk (Pasting φ) (Sum.inl (s, x)) = Quot.mk (Pasting φ) (Sum.inr (z, y)) := by
    intro s x z y H
    obtain ⟨u, hu, rfl⟩ := (hG3 _ _ _).1 H
    obtain ⟨t, rfl⟩ := turn_surjective u
    refine Eq.trans ?_ (Quot.sound (Pasting.torus t y))
    exact hll _ _ _ _ ((hJh t y).trans hu).symm
  have hinj : ∀ a b, K a = K b → Quot.mk (Pasting φ) a = Quot.mk (Pasting φ) b := by
    rintro (⟨s, x⟩ | ⟨z, y⟩) (⟨t, x'⟩ | ⟨z', y'⟩) H
    · exact hll _ _ _ _ (hG1 _ _ H)
    · exact hlr _ _ _ _ H
    · exact (hlr _ _ _ _ H.symm).symm
    · exact congrArg (fun q => Quot.mk (Pasting φ) (Sum.inr q)) (hG2 _ _ H)
  have hKs : Function.Surjective K := by
    refine hG.comp (Function.Surjective.sumMap (fun m => ?_) Function.surjective_id)
    obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    exact ⟨(σ s, φ.symm x), congrArg Q (Prod.ext (φ.apply_symm_apply x) (unitInterval.symm_symm s))⟩
  have : CompactSpace (FilledMappingTorus φ) := inferInstanceAs (CompactSpace (Quot (Pasting φ)))
  let E : FilledMappingTorus φ ≃ C := Equiv.ofBijective (Quot.lift K hK)
    ⟨fun a b => Quot.induction_on₂ a b hinj, (Quot.surjective_lift hK).2 hKs⟩
  have hE : Continuous E := continuous_quot_lift hK K.continuous
  refine ⟨hE.homeoOfEquivCompactToT2, fun y => (hG4 y (turn 1)).trans ?_, ?_⟩
  · refine (congrArg c ?_).trans (hcQ ((y : F), 0))
    exact (hh y 1).trans (congrArg (fun t => MappingTorusB.mk φ (y, t)) (sub_self 1))
  · have hJ0 : ∀ x, J (0, x) = Q (x, 0) := fun x =>
      (hmk.apply_eq_iff_of_mem_Icc (σ 0).2 (0 : I).2).2 (Or.inr (Or.inr ⟨by simp, by simp, rfl⟩))
    have H := hG5.comp (.refl (Q.comp ⟨fun x => (x, 0), by fun_prop⟩))
    convert H using 1
    · exact ContinuousMap.ext fun x => congrArg (fun m => G (Sum.inl m)) (hJ0 x)
    · exact ContinuousMap.ext fun x => (hcQ (x, 0)).symm

end Checks.TorusFilling

end
