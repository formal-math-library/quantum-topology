/-
Structured manifolds with a specified collar as bordisms with coloured boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Collared

/-!
# Structures on manifolds with boundary and a specified collar

A structure on a manifold with boundary and a specified collar need not continue beyond the
boundary. It continues if the collar is turned round: then all of it maps back to the manifold, and
the structure is pulled back. So the manifold is a bordism with coloured boundary.

## Main definition and results

* `HigherBord.CollaredFamily.Str`: the structures.
* `HigherBord.CollaredFamily.exists_strSimplex`: they continue beyond the boundary.
* `HigherBord.CollaredFamily.exists_stableBdryTuple`: they give bordisms with coloured boundary.
-/

open Bundle Set Function
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

section Vertical

variable {i₀ : Fin d} {Φ : ℝ × ℝ → ℝ × ℝ} {P Q : (Fin (l + 1) → ℝ) → ℝ} {ε : ℝ}

/-- The derivative of the turn on vertical vectors. -/
def turnVertical (i₀ : Fin d) (Φ : ℝ × ℝ → ℝ × ℝ) (P Q : (Fin (l + 1) → ℝ) → ℝ)
    (x : Total (r + 1) d l) :
    (Fin (r + 1) → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  (ContinuousLinearMap.prodMap (.id ℝ _) (.fst ℝ _ _)).comp
    ((fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient).comp
      (ContinuousLinearMap.prodMap (.id ℝ _) (.inl ℝ _ _)))

/-- The derivative of the turn on vertical vectors, as a vector of the ambient space. -/
theorem fderiv_turnAmbient_vertical {k : ℕ} {J : IntSimplex k l} (hΦ : IsPlaneTurn ε Φ)
    (hPQ : J.IsCentre P Q) (x : Total (r + 1) d l) (a : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient (a.1, a.2, 0) =
      ((turnVertical i₀ Φ P Q x a).1, (turnVertical i₀ Φ P Q x a).2, 0) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [fderiv_turnAmbient hΦ.contDiff hPQ.1 hPQ.2 hPQ.3 x.toAmbient _ rfl rfl]

/-- The derivative of the turn is injective on vertical vectors. -/
theorem injective_turnVertical {k : ℕ} {J : IntSimplex k l} (hΦ : IsPlaneTurn ε Φ)
    (hPQ : J.IsCentre P Q) (x : Total (r + 1) d l) :
    Injective (turnVertical i₀ Φ P Q x) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨w, hw⟩ : ∃ w, (x.2.1 i₀ - P x.2.2.1) / Q x.2.2.1 = w := ⟨_, rfl⟩
  have h0 := (hPQ.pos x.2.2.1).ne'
  obtain ⟨L, hL⟩ : ∃ L, fderiv ℝ Φ (x.1 0, w) (a.1 0, a.2 i₀ / Q x.2.2.1) = L := ⟨_, rfl⟩
  have h := fderiv_turnAmbient hΦ.contDiff hPQ.1 hPQ.2 hPQ.3 x.toAmbient (a.1, a.2, 0) hw (L := L)
    (by simpa [Total.toAmbient] using hL)
  rw [fderiv_turnAmbient_vertical hΦ hPQ, ha] at h
  have h1 := congrFun (congrArg (fun e => e.1) h)
  have h2 := congrFun (congrArg (fun e => e.2.1) h)
  have h3 : L = 0 := Prod.ext (by simpa using (h1 0).symm)
    (by simpa [Total.toAmbient, h0] using (h2 i₀).symm)
  have h4 := (hΦ.bijective (x.1 0, w)).1 ((hL.trans h3).trans (map_zero _).symm)
  simp only [Prod.mk_eq_zero, div_eq_zero_iff, h0, or_false] at h4
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · exact h4.1
    · simpa [hj] using (h1 j).symm
  · rcases eq_or_ne j i₀ with rfl | hj
    · exact h4.2
    · simpa [hj] using (h2 j).symm

/-- The turn fixes the points of the half-space and their vertical vectors. -/
theorem turnTotal_eq_self {k : ℕ} {J : IntSimplex k l} (hΦ : IsPlaneTurn ε Φ) (hPQ : J.IsCentre P Q)
    {x : Total (r + 1) d l} (hx : 0 ≤ x.1 0) :
    turnTotal i₀ Φ P Q x = x ∧ ∀ a, turnVertical i₀ Φ P Q x a = a := by
  obtain ⟨δ, hδ, h⟩ := hΦ.eq_self
  have h1 (e : Ambient (r + 1) d l) (he : -δ < e.1 0) : turnAmbient i₀ Φ P Q e = e := by
    have h2 := (hPQ.pos e.2.2).ne'
    have h3 : P e.2.2 + Q e.2.2 * ((e.2.1 i₀ - P e.2.2) / Q e.2.2) = e.2.1 i₀ := by
      field_simp
      ring
    simp [turnAmbient, h (e.1 0, _) he, h3]
  have h4 : IsOpen {e : Ambient (r + 1) d l | -δ < e.1 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : turnAmbient i₀ Φ P Q =ᶠ[𝓝 x.toAmbient] id :=
    Filter.eventually_of_mem (h4.mem_nhds ((neg_neg_of_pos hδ).trans_le hx)) h1
  refine ⟨Total.toAmbient_injective h2.eq_of_nhds, fun a => ?_⟩
  rw [turnVertical, h2.fderiv_eq, fderiv_id]
  rfl

end Vertical

/-- The halves of disjoint families of structured bordisms that cross the hyperplane transversally
form a simplex of tuples of bordisms with coloured boundary. -/
theorem StableBdryTuple.exists_of_strSimplex {X : Type} [TopologicalSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {I : ∀ i, IntSimplex (k i) l}
    {τ : Fin m → StrSimplex F E r n d k l} (hI : ∀ β, (τ β).I = I)
    (hτ : Pairwise (Function.onFun Disjoint fun β => (τ β).M))
    (h : ∀ β, GraphInf.IsTransverse I (τ β).graphInf) : ∃ p : StableBdryTuple F E n d m k l,
      p.1 = (I, fun β => (τ β).graphInf ∩ GraphInf.halfSpace F E d l) := by
  refine ⟨⟨(I, fun β => (τ β).graphInf ∩ GraphInf.halfSpace F E d l), ⟨(I, fun β => (τ β).graphInf),
    ⟨r, fun β => ⟨τ β, hI β, rfl⟩⟩, fun β β' hβ => ?_⟩, rfl, h, fun _ => rfl⟩, rfl⟩
  rw [onFun, GraphInf.support, GraphInf.support, (τ β).image_graphInf, (τ β').image_graphInf]
  exact (disjoint_image_iff Total.toInf_injective).2 (hτ hβ)

namespace CollaredFamily

variable {D : CutDomain d l} {I : ∀ i, IntSimplex (k i) l}

/-- In the collar and the cylinder the vertical tangent spaces do not change. -/
theorem verticalSpace_update (σ : CollaredFamily r n D) {ε : ℝ} (hσ : HasCollar ε σ.cylinder)
    {x : Total (r + 1) d l} (hx : x ∈ σ.cylinder) (hxε : x.1 0 < ε) {a : ℝ} (ha : a < ε) :
    verticalSpace σ.cylinder (update x.1 0 a, x.2) = verticalSpace σ.cylinder x := by
  obtain ⟨b, rfl⟩ : ∃ b, a = x.1 0 + b := ⟨a - x.1 0, by ring⟩
  refine ((σ.hasEquationAt_cylinder (hσ x hx hxε _ ha)).translate (V := Iio (min ε (ε - b)))
    isOpen_Iio (lt_min hxε (lt_sub_iff_add_lt.2 ha)) fun y hy => ?_).2 hx |>.symm
  have h1 : y.1 0 < ε := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : y.1 0 + b < ε := lt_sub_iff_add_lt.1 (lt_of_lt_of_le hy (min_le_right _ _))
  exact ⟨fun h => hσ y h h1 _ h2, fun h => by simpa using hσ _ h (by simpa using h2) (y.1 0) h1⟩

/-- In the cylinder the vertical tangent spaces are those of the boundary. -/
theorem verticalSpace_push (σ : CollaredFamily r n D) {x : Total (r + 1) d l}
    (hx : x ∈ σ.cylinder) : verticalSpace σ.cylinder x.push = verticalSpace σ.cylinder x := by
  rcases le_total 0 (x.1 0) with h | h
  · rw [Total.push_eq_self h]
  · obtain ⟨ε, hε, hσ⟩ := σ.exists_hasCollar
    exact σ.verticalSpace_update hσ hx (h.trans_lt hε) (max_lt (h.trans_lt hε) hε)

section Turn

variable {i₀ : Fin d} {Φ : ℝ × ℝ → ℝ × ℝ} {P Q : (Fin (l + 1) → ℝ) → ℝ} {ε : ℝ}
  (σ : CollaredFamily r n (boxDomain I)) (hb : Bornology.IsBounded (Prod.fst '' σ.M))

/-- The derivative of the turn sends the vertical tangent spaces of the turned manifold to those of
the manifold. -/
theorem verticalSpace_turned (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ)
    (hPQ : (I i₀).IsCentre P Q) (hσ : HasCollar ε σ.cylinder) {x : Total (r + 1) d l}
    (hx : x ∈ turned I i₀ Φ P Q σ.cylinder) :
    verticalSpace (turned I i₀ Φ P Q σ.cylinder) x =
      (verticalSpace σ.cylinder (turnTotal i₀ Φ P Q x).push).comap
        (LinearEquiv.ofInjectiveEndo (turnVertical i₀ Φ P Q x).toLinearMap
          (injective_turnVertical hΦ hPQ x)).toLinearMap := by
  ext a
  rw [σ.verticalSpace_push hx.2, verticalSpace,
    (hasEquationAt_turned hi₀ hΦ hPQ hσ hx (σ.hasEquationAt_cylinder hx.2)).2]
  change fderiv ℝ (turnAmbient i₀ Φ P Q) x.toAmbient (a.1, a.2, 0) ∈
    tangentSpace (Total.toAmbient '' σ.cylinder) (turnTotal i₀ Φ P Q x).toAmbient ↔ _
  rw [fderiv_turnAmbient_vertical hΦ hPQ]
  rfl

/-- The vertical tangent bundle of a manifold with a specified collar. At a point of the boundary
the collar is continued by a cylinder. -/
def bundle (σ : CollaredFamily r n D) :
    Set (Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ))) :=
  {q | q.1 ∈ σ.M ∧ q.2 ∈ verticalSpace σ.cylinder q.1}

/-- The map of vertical tangent bundles that the turn gives. -/
def turnBundle (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ) (hPQ : (I i₀).IsCentre P Q)
    (hσ : HasCollar ε σ.cylinder) (q : verticalBundle (σ.turn hb hi₀ hΦ hPQ hσ).M) : σ.bundle :=
  ⟨((turnTotal i₀ Φ P Q q.1.1).push, turnVertical i₀ Φ P Q q.1.1 q.1.2), q.2.1.2,
    (σ.verticalSpace_turned hi₀ hΦ hPQ hσ q.2.1).le q.2.2⟩

/-- The map of vertical tangent bundles that the turn gives is continuous. -/
theorem continuous_turnBundle (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ)
    (hPQ : (I i₀).IsCentre P Q) (hσ : HasCollar ε σ.cylinder) :
    Continuous (σ.turnBundle hb hi₀ hΦ hPQ hσ) := by
  have h1 := (contDiff_turnAmbient (r := r) (i₀ := i₀) hΦ.contDiff hPQ.1 hPQ.2
    hPQ.3).continuous_fderiv (by simp)
  have h2 : Continuous fun q : Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) =>
      turnVertical i₀ Φ P Q q.1 q.2 := by
    have h3 := (h1.comp (Total.continuous_toAmbient.comp continuous_fst)).clm_apply
      (g := fun q : Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) => (q.2.1, q.2.2, 0))
      (by fun_prop)
    exact h3.fst.prodMk h3.snd.fst
  exact ((Total.continuous_push.comp ((continuous_turnTotal hΦ hPQ).comp
    continuous_subtype_val.fst)).prodMk (h2.comp continuous_subtype_val)).subtype_mk _

end Turn

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (σ : CollaredFamily r n D)

variable (F E) in
/-- An **`(X, E)`-structure** on a manifold with boundary and a specified collar: a continuous map
to `X`, and an isomorphism of the vertical tangent bundle with the pullback of `E`. -/
structure Str where
  base : σ.M → X
  continuous_base : Continuous base
  triv (x : σ.M) : verticalSpace σ.cylinder x ≃ₗ[ℝ] E (base x)
  continuous_triv : Continuous fun q : σ.bundle =>
    (TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) : TotalSpace F E)

namespace Str

/-- The map from the vertical tangent bundle to the total space of the bundle `E`. -/
def total {σ : CollaredFamily r n D} (s : σ.Str F E) (q : σ.bundle) : TotalSpace F E :=
  TotalSpace.mk' F (s.base ⟨q.1.1, q.2.1⟩) (s.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)

/-- The graph of the structure in `ℝ^∞`, recorded as for structured bordisms. -/
def graph {σ : CollaredFamily r n D} (s : σ.Str F E) : Set (GraphInf F E d l) :=
  range fun q : σ.bundle => ((q.1.1.toInf, (extendZero (r + 1) q.1.2.1, q.1.2.2)), s.total q)

variable {i₀ : Fin d} {Φ : ℝ × ℝ → ℝ × ℝ} {P Q : (Fin (l + 1) → ℝ) → ℝ} {ε : ℝ}
  {σ : CollaredFamily r n (boxDomain I)} (s : σ.Str F E)
  (hb : Bornology.IsBounded (Prod.fst '' σ.M))

/-- The structure on the manifold turned round behind the hyperplane. -/
def turn (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ) (hPQ : (I i₀).IsCentre P Q)
    (hσ : HasCollar ε σ.cylinder) : StrSimplex F E (r + 1) n d k l :=
  .ofContinuous (σ.turn hb hi₀ hΦ hPQ hσ) (fun x => s.base ⟨(turnTotal i₀ Φ P Q x.1).push, x.2.2⟩)
    (s.continuous_base.comp (((Total.continuous_push.comp (continuous_turnTotal hΦ hPQ)).comp
      continuous_subtype_val).subtype_mk _))
    (fun x => ((LinearEquiv.ofEq _ _ (σ.verticalSpace_turned hi₀ hΦ hPQ hσ x.2)).trans
      (LinearEquiv.ofSubmodule' _ _)).trans (s.triv ⟨_, x.2.2⟩))
    (s.continuous_triv.comp (σ.continuous_turnBundle hb hi₀ hΦ hPQ hσ))

/-- The turned structured manifold agrees in the half-space with the given one. -/
theorem graphInf_turn (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ) (hPQ : (I i₀).IsCentre P Q)
    (hσ : HasCollar ε σ.cylinder) :
    (s.turn hb hi₀ hΦ hPQ hσ).graphInf ∩ GraphInf.halfSpace F E d l = s.graph := by
  have h1 (q : verticalBundle (σ.turn hb hi₀ hΦ hPQ hσ).M) (hq : 0 ≤ q.1.1.1 0) :
      (σ.turnBundle hb hi₀ hΦ hPQ hσ q).1 = q.1 := by
    obtain ⟨h2, h3⟩ := turnTotal_eq_self (i₀ := i₀) hΦ hPQ hq
    exact Prod.ext ((congrArg Total.push h2).trans (Total.push_eq_self hq)) (h3 _)
  have h4 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  have h5 (q : verticalBundle (σ.turn hb hi₀ hΦ hPQ hσ).M) (hq : 0 ≤ q.1.1.1 0) {q' : σ.bundle}
      (hqq' : q'.1 = q.1) : ((q'.1.1.toInf, (extendZero (r + 1) q'.1.2.1, q'.1.2.2)), s.total q') =
        ((q.1.1.toInf, (extendZero (r + 1) q.1.2.1, q.1.2.2)),
          (s.turn hb hi₀ hΦ hPQ hσ).total q) := by
    obtain rfl : q' = σ.turnBundle hb hi₀ hΦ hPQ hσ q := Subtype.ext (hqq'.trans (h1 q hq).symm)
    rw [hqq']
    rfl
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    have hq0 : 0 ≤ q.1.1.1 0 := h4 q.1.1.1 ▸ hq
    exact ⟨σ.turnBundle hb hi₀ hΦ hPQ hσ q, h5 q hq0 (h1 q hq0)⟩
  · rintro ⟨q, rfl⟩
    have hq0 := σ.nonneg _ q.2.1
    obtain ⟨h2, h3⟩ := turnTotal_eq_self (i₀ := i₀) hΦ hPQ hq0
    have hqM : q.1.1 ∈ turned I i₀ Φ P Q σ.cylinder :=
      ⟨σ.subset_base _ q.2.1, h2.symm ▸ (σ.mem_cylinder_iff hq0).2 q.2.1⟩
    refine ⟨⟨⟨q.1, hqM, ?_⟩, (h5 _ hq0 rfl).symm⟩,
      show 0 ≤ extendZero (r + 1) q.1.1.1 0 from (h4 q.1.1.1).symm ▸ hq0⟩
    refine (σ.verticalSpace_turned hi₀ hΦ hPQ hσ hqM).ge ?_
    change turnVertical i₀ Φ P Q q.1.1 q.1.2 ∈
      verticalSpace σ.cylinder (turnTotal i₀ Φ P Q q.1.1).push
    rw [h3, h2, Total.push_eq_self hq0]
    exact q.2.2

/-- The turned structured manifold crosses the hyperplane transversally. -/
theorem isTransverse_turn (hi₀ : ∀ i, i ≤ i₀) (hΦ : IsPlaneTurn ε Φ)
    (hPQ : (I i₀).IsCentre P Q) (hσ : HasCollar ε σ.cylinder) (hε : 0 < ε) :
    GraphInf.IsTransverse I (s.turn hb hi₀ hΦ hPQ hσ).graphInf := by
  have h (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  have key (z) (hz : z ∈ (s.turn hb hi₀ hΦ hPQ hσ).graphInf) (hz0 : z.1.1.1 0 = 0) :
      ∃ z' ∈ (s.turn hb hi₀ hΦ hPQ hσ).graphInf,
        z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ z'.1.2.2 = 0 := by
    obtain ⟨q, rfl⟩ := hz
    have hq0 : q.1.1.1 0 = 0 := (h q.1.1.1).symm.trans hz0
    obtain ⟨h2, h3⟩ := turnTotal_eq_self (i₀ := i₀) hΦ hPQ hq0.ge
    refine ⟨_, ⟨⟨(q.1.1, Pi.single 0 1, 0), q.2.1, ?_⟩, rfl⟩, rfl, ?_, rfl⟩
    · refine (σ.verticalSpace_turned hi₀ hΦ hPQ hσ q.2.1).ge ?_
      change turnVertical i₀ Φ P Q q.1.1 (Pi.single 0 1, 0) ∈
        verticalSpace σ.cylinder (turnTotal i₀ Φ P Q q.1.1).push
      rw [h3, h2, Total.push_eq_self hq0.ge]
      exact hσ.mem_tangentSpace (h2 ▸ q.2.1.2) (hq0.trans_lt hε)
    · exact ((h _).trans (Pi.single_eq_same 0 1)).trans_ne one_ne_zero
  refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 _ _ => ?_⟩ <;>
    obtain ⟨z', h1, h2, h3, h4⟩ := key z hz hz0
  · exact ⟨z', h1, h2, h3⟩
  · exact ⟨z', h1, h2, h3, fun i' _ => congrFun h4 i'⟩

end Str

/-- **Structures on manifolds with boundary and a specified collar continue beyond the boundary.**
Let `d` be positive, and let `(X, E)`-structures be given on disjoint families of manifolds with
boundary and a specified collar. They are the halves of disjoint families of structured bordisms. -/
theorem exists_strSimplex (hd : 0 < d) {I : ∀ i, IntSimplex (k i) l}
    {σ : Fin m → CollaredFamily r n (boxDomain I)}
    (hb : ∀ β, Bornology.IsBounded (Prod.fst '' (σ β).M))
    (hσ : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) (s : ∀ β, (σ β).Str F E) :
    ∃ τ : Fin m → StrSimplex F E (r + 1) n d k l, (∀ β, (τ β).I = I) ∧
      Pairwise (Function.onFun Disjoint fun β => (τ β).M) ∧ ∀ β,
        GraphInf.IsTransverse I (τ β).graphInf ∧
          (τ β).graphInf ∩ GraphInf.halfSpace F E d l = (s β).graph := by
  -- the collars have a common width
  obtain ⟨ε, hcol, hε⟩ : ∃ ε, (∀ β, HasCollar ε (σ β).cylinder) ∧ 0 < ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ β, HasCollar ε (σ β).cylinder :=
      Filter.eventually_all.2 fun β => by
        obtain ⟨ε, hε, h⟩ := (σ β).exists_hasCollar
        filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ x hx hxδ a ha
        exact h x hx (hxδ.trans_le hδ.2) a (ha.trans_le hδ.2)
    exact (h.and self_mem_nhdsWithin).exists
  -- turn in the last box direction
  have hi₀ (i : Fin d) : i ≤ ⟨d - 1, Nat.sub_one_lt_of_lt hd⟩ := Nat.le_sub_one_of_lt i.2
  obtain ⟨P, Q, hPQ⟩ := (I ⟨d - 1, Nat.sub_one_lt_of_lt hd⟩).exists_isCentre
  obtain ⟨Φ, hΦ⟩ := exists_isPlaneTurn hε
  exact ⟨fun β => (s β).turn (hb β) hi₀ hΦ hPQ (hcol β), fun _ => rfl, fun β β' hβ =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hσ hβ) hx.2 hx'.2, fun β =>
      ⟨(s β).isTransverse_turn (hb β) hi₀ hΦ hPQ (hcol β) hε,
        (s β).graphInf_turn (hb β) hi₀ hΦ hPQ (hcol β)⟩⟩

/-- **Manifolds with boundary and a specified collar are bordisms with coloured boundary.** Let `d`
be positive, and let `(X, E)`-structures be given on disjoint families of manifolds with boundary
and a specified collar. Their graphs form a simplex of tuples of bordisms with coloured boundary.
The structures are given on these manifolds alone and need not continue beyond the boundary. -/
theorem exists_stableBdryTuple (hd : 0 < d) {I : ∀ i, IntSimplex (k i) l}
    {σ : Fin m → CollaredFamily r n (boxDomain I)}
    (hb : ∀ β, Bornology.IsBounded (Prod.fst '' (σ β).M))
    (hσ : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) (s : ∀ β, (σ β).Str F E) :
    ∃ p : StableBdryTuple F E n d m k l, p.1 = (I, fun β => (s β).graph) := by
  obtain ⟨τ, hτI, hτ, h⟩ := exists_strSimplex hd hb hσ s
  obtain ⟨p, hp⟩ := StableBdryTuple.exists_of_strSimplex hτI hτ fun β => (h β).1
  exact ⟨p, hp.trans (Prod.ext rfl (funext fun β => (h β).2))⟩

end CollaredFamily

end HigherBord
