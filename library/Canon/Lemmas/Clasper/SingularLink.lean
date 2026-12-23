/-
Singular links of a pattern: first properties, links as the singular links without double points,
singular links given by marked pairs of parameters, and the passage to and from singular links of
closed curves with numbered double points.
-/
import Canon.Clasper.SingularLink
import Canon.Clasper.Vassiliev
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Clasper.VassilievBridge

/-!
# Singular links of a pattern

* `Clasper.velocity_eq_of_sameParam`: parameters of the same point carry the same velocity.
* `Clasper.SingularLink.ext`: a singular link is determined by its curves.
* `Clasper.SingularLink.doublePoint_mem_interior`: the double points are interior points.
* `Clasper.SingularLink.ofLink`, `Clasper.SingularLink.exists_link_iff`: the links of a pattern
  are its singular links without double points.
* `Clasper.SingularLink.ofMarked`: a curve system whose coincidences are `k` marked pairs of
  parameters with independent velocities is a singular link with `k` double points.
* `Clasper.SingularLink.ofKnot`, `Clasper.SingularLink.exists_knot`: without arcs and boundary,
  singular links are the singular links of `Knot.MarkedSingularLink` with their chords forgotten.
* `Clasper.SingularLink.ofUnfolding`: the centre of an unfolding is a singular link.
-/

open scoped Manifold ContDiff
open Set

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c k : ℕ}
  {P : Fin a × Bool → M}

/-- Parameters that stand for the same point carry the same velocity, for a curve system that is
well defined on the circles and has smooth closed curves. -/
theorem velocity_eq_of_sameParam {S : CurveParam a c → M}
    (hS : ∀ x y, SameParam x y → S x = S y)
    (hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s)))
    {x y : CurveParam a c} (h : SameParam x y) : velocity I S x = velocity I S y := by
  rcases x with p | p <;> rcases y with q | q
  · rw [sameParam_inl_inl.1 h]
  · exact absurd h not_sameParam_inl_inr
  · exact absurd h not_sameParam_inr_inl
  · obtain ⟨j, s⟩ := p
    obtain ⟨j', s'⟩ := q
    obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 h
    simp only at h1 hn
    subst h1
    have hs : s = s' + n * (2 * Real.pi) := by linarith
    subst hs
    have hper : Function.Periodic (fun t => S (Sum.inr (j, t))) (n * (2 * Real.pi)) := fun t =>
      hS _ _ (sameParam_inr_inr.2 ⟨rfl, n, by ring⟩)
    exact Knot.velocity_add_of_periodic hper s' ((hcirc j).mdifferentiableAt (by simp))

namespace SingularLink

/-! ### First properties -/

/-- A singular link is determined by its curves: the set of double points is read off them. -/
theorem ext {γ γ' : SingularLink I M P c} (h : γ.curves = γ'.curves) : γ = γ' := by
  have hd : γ.doublePoints = γ'.doublePoints := by
    ext p
    rw [γ.mem_doublePoints, γ'.mem_doublePoints, h]
  obtain ⟨S, D⟩ := γ
  obtain ⟨S', D'⟩ := γ'
  simp only at h hd
  subst h hd
  rfl

/-- Parameters of the same point of a singular link carry the same velocity. -/
theorem velocity_eq_of_sameParam (γ : SingularLink I M P c) {x y : CurveParam a c}
    (h : SameParam x y) : velocity I γ.curves x = velocity I γ.curves y :=
  Clasper.velocity_eq_of_sameParam γ.curves_eq_of_sameParam γ.circle_contMDiff h

/-- A singular link has no double point exactly when it identifies two parameters only if they
stand for the same point. -/
theorem doublePoints_eq_empty_iff (γ : SingularLink I M P c) :
    γ.doublePoints = ∅ ↔ ∀ x y, γ.curves x = γ.curves y → SameParam x y := by
  constructor
  · intro h x y hxy
    by_contra hs
    have hm : γ.curves x ∈ γ.doublePoints := (γ.mem_doublePoints _).2 ⟨x, y, hs, rfl, hxy.symm⟩
    rw [h] at hm
    exact absurd hm (Finset.notMem_empty _)
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨x, y, hs, hx, hy⟩ := (γ.mem_doublePoints p).1 hp
    exact hs (h x y (hx.trans hy.symm))

/-- The end points of the arcs of a singular link are the points of its pattern. -/
theorem curves_endPoint (γ : SingularLink I M P c) (e : Fin a × Bool) :
    γ.curves (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0)) = P e := by
  obtain ⟨i, b⟩ := e
  cases b
  · exact γ.arc_zero i
  · exact γ.arc_one i

/-- The points of the pattern of a singular link lie on the boundary of the manifold. -/
theorem pattern_mem_boundary (γ : SingularLink I M P c) (e : Fin a × Bool) :
    P e ∈ I.boundary M := by
  rw [← γ.curves_endPoint e]
  refine (γ.isProper.1 e.1 _).2 ?_
  cases e.2
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A parameter of a singular link whose image lies on the boundary is an end point of an arc. -/
theorem exists_eq_endPoint (γ : SingularLink I M P c) {x : CurveParam a c}
    (hx : γ.curves x ∈ I.boundary M) :
    ∃ e : Fin a × Bool, x = Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0) := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · rcases (γ.isProper.1 i t).1 hx with h | h
    · exact ⟨(i, false), congrArg Sum.inl (Prod.ext rfl (Subtype.ext h))⟩
    · exact ⟨(i, true), congrArg Sum.inl (Prod.ext rfl (Subtype.ext h))⟩
  · have hint := γ.isProper.2.2 j s
    rw [← ModelWithCorners.compl_boundary] at hint
    exact absurd hx hint

/-- The double points of a singular link are interior points of the manifold: two different end
points of arcs are placed at different points by the pattern, and no other point of the link lies
on the boundary. -/
theorem doublePoint_mem_interior (γ : SingularLink I M P c) {p : M} (hp : p ∈ γ.doublePoints) :
    p ∈ I.interior M := by
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  obtain ⟨x, y, hs, hx, hy⟩ := (γ.mem_doublePoints p).1 hp
  obtain ⟨e, rfl⟩ := γ.exists_eq_endPoint (x := x) (by rw [hx]; exact hb)
  obtain ⟨e', rfl⟩ := γ.exists_eq_endPoint (x := y) (by rw [hy]; exact hb)
  rw [γ.curves_endPoint] at hx hy
  obtain rfl : e = e' := γ.pattern_injective (hx.trans hy.symm)
  exact hs (SameParam.refl _)

/-- A singular link in a manifold without boundary has no arcs. -/
theorem arcs_eq_zero_of_boundaryless [BoundarylessManifold I M] (γ : SingularLink I M P c) :
    a = 0 := by
  by_contra ha
  have hb := γ.pattern_mem_boundary (⟨0, Nat.pos_of_ne_zero ha⟩, false)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

/-! ### Links are the singular links without double points -/

/-- A link of a pattern, as a singular link of that pattern without double points. -/
def ofLink (L : Link I M P c) : SingularLink I M P c where
  isManifold := L.toLink.isManifold
  t2Space := L.toLink.t2Space
  curves := L.curves
  doublePoints := ∅
  curves_eq_of_sameParam _ _ h := L.curves_eq_iff.2 h
  arc_contMDiff i := L.arc_contMDiff i
  circle_contMDiff j := L.toLink.contMDiff j
  velocity_ne_zero := L.velocity_curves_ne_zero
  isProper := L.isProper_curves
  arc_zero i := L.arc_zero i
  arc_one i := L.arc_one i
  pattern_injective := L.pattern_injective
  mem_doublePoints p := by
    refine ⟨fun h => absurd h (Finset.notMem_empty _), ?_⟩
    rintro ⟨x, y, hs, hx, hy⟩
    exact absurd (L.curves_eq_iff.1 (hx.trans hy.symm)) hs
  sameParam_of_eq _ _ _ h _ := Or.inl (L.curves_eq_iff.1 h)
  linearIndependent_velocity _ _ hs h := absurd (L.curves_eq_iff.1 h) hs

/-- The curves of a link regarded as a singular link. -/
@[simp] theorem curves_ofLink (L : Link I M P c) : (ofLink L).curves = L.curves := rfl

/-- A link regarded as a singular link has no double points. -/
@[simp] theorem doublePoints_ofLink (L : Link I M P c) : (ofLink L).doublePoints = ∅ := rfl

/-- A singular link is a link of its pattern exactly when it has no double points. -/
theorem exists_link_iff (γ : SingularLink I M P c) :
    (∃ L : Link I M P c, L.curves = γ.curves) ↔ γ.doublePoints = ∅ := by
  rw [doublePoints_eq_empty_iff]
  constructor
  · rintro ⟨L, hL⟩ x y hxy
    rw [← hL] at hxy
    exact L.curves_eq_iff.1 hxy
  · intro h
    have := γ.isManifold
    have := γ.t2Space
    exact Link.exists_curves_eq γ.arc_contMDiff γ.circle_contMDiff γ.velocity_ne_zero γ.isProper
      (fun x y => ⟨h x y, γ.curves_eq_of_sameParam x y⟩) fun i => ⟨γ.arc_zero i, γ.arc_one i⟩

/-! ### Singular links given by marked pairs of parameters -/

/-- A curve system `S` whose coincidences are given by `k` marked pairs of parameters is a
singular link with `k` double points: `S` is smooth with nowhere vanishing velocity and sits
properly in the manifold, its arcs have the pairwise distinct end points of the pattern, two
parameters have the same image exactly when they stand for the same point or for the two points
`A l`, `B l` of one marked pair, the `2k` marked parameters stand for pairwise different points,
and the velocities at the two points of each pair are linearly independent. -/
noncomputable def ofMarked [hM : IsManifold I ∞ M] [hT : T2Space M] (S : CurveParam a c → M)
    (A B : Fin k → CurveParam a c)
    (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
    (hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s)))
    (hvel : ∀ x, velocity I S x ≠ 0) (hproper : IsProper I S)
    (hP : ∀ i : Fin a, S (Sum.inl (i, 0)) = P (i, false) ∧ S (Sum.inl (i, 1)) = P (i, true))
    (hPinj : Function.Injective P)
    (hinj : ∀ x y, S x = S y ↔ SameParam x y ∨ ∃ l b,
      SameParam x (branchParam A B l b) ∧ SameParam y (branchParam A B l !b))
    (hmark : ∀ l l' b b', SameParam (branchParam A B l b) (branchParam A B l' b') →
      l = l' ∧ b = b')
    (hLI : ∀ l, LinearIndependent ℝ ![velocity I S (A l), velocity I S (B l)]) :
    SingularLink I M P c where
  curves := S
  doublePoints := by
    classical
    exact Finset.univ.image fun l => S (A l)
  curves_eq_of_sameParam x y h := (hinj x y).2 (Or.inl h)
  arc_contMDiff := harc
  circle_contMDiff := hcirc
  velocity_ne_zero := hvel
  isProper := hproper
  arc_zero i := (hP i).1
  arc_one i := (hP i).2
  pattern_injective := hPinj
  mem_doublePoints p := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨A l, B l, fun h => ?_, rfl, ?_⟩
      · exact Bool.noConfusion (hmark l l true false h).2
      · exact ((hinj (A l) (B l)).2
          (Or.inr ⟨l, true, SameParam.refl _, SameParam.refl _⟩)).symm
    · rintro ⟨x, y, hxy, rfl, hy⟩
      rcases (hinj y x).1 hy with h | ⟨l, b, h1, h2⟩
      · exact absurd h.symm hxy
      · refine ⟨l, ?_⟩
        cases b
        · exact ((hinj _ _).2 (Or.inl h2)).symm
        · exact ((hinj _ _).2 (Or.inl h1)).symm.trans hy
  sameParam_of_eq x y z h h' := by
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    rcases (hinj x y).1 h with hxy | ⟨l, b, hx, hy⟩
    · exact h1 hxy
    rcases (hinj y z).1 h' with hyz | ⟨l', b', hy', hz⟩
    · exact h2 hyz
    obtain ⟨rfl, rfl⟩ := hmark _ _ _ _ (hy.symm.trans hy')
    rw [Bool.not_not] at hz
    exact h3 (hx.trans hz.symm)
  linearIndependent_velocity x y hxy h := by
    rcases (hinj x y).1 h with h1 | ⟨l, b, hx, hy⟩
    · exact absurd h1 hxy
    have hS : ∀ x y, SameParam x y → S x = S y := fun x y h => (hinj x y).2 (Or.inl h)
    rw [Clasper.velocity_eq_of_sameParam hS hcirc hx, Clasper.velocity_eq_of_sameParam hS hcirc hy]
    cases b
    · exact LinearIndependent.pair_symm_iff.1 (hLI l)
    · exact hLI l


section Marked

variable [IsManifold I ∞ M] [T2Space M] {S : CurveParam a c → M} {A B : Fin k → CurveParam a c}
  (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
  (hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s)))
  (hvel : ∀ x, velocity I S x ≠ 0) (hproper : IsProper I S)
  (hP : ∀ i : Fin a, S (Sum.inl (i, 0)) = P (i, false) ∧ S (Sum.inl (i, 1)) = P (i, true))
  (hPinj : Function.Injective P)
  (hinj : ∀ x y, S x = S y ↔ SameParam x y ∨ ∃ l b,
    SameParam x (branchParam A B l b) ∧ SameParam y (branchParam A B l !b))
  (hmark : ∀ l l' b b', SameParam (branchParam A B l b) (branchParam A B l' b') →
    l = l' ∧ b = b')
  (hLI : ∀ l, LinearIndependent ℝ ![velocity I S (A l), velocity I S (B l)])

/-- The curves of the singular link given by marked pairs of parameters. -/
@[simp] theorem curves_ofMarked :
    (ofMarked S A B harc hcirc hvel hproper hP hPinj hinj hmark hLI).curves = S := rfl

/-- The double points of the singular link given by marked pairs of parameters are the images
of the marked parameters. -/
theorem mem_doublePoints_ofMarked (p : M) :
    p ∈ (ofMarked S A B harc hcirc hvel hproper hP hPinj hinj hmark hLI).doublePoints ↔
      ∃ l, S (A l) = p := by
  classical
  show p ∈ Finset.univ.image (fun l => S (A l)) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

omit [TopologicalSpace M] in
include hinj hmark in
/-- Differently numbered marked pairs of parameters have different images. -/
theorem marked_injective : Function.Injective fun l => S (A l) := by
  intro l l' h
  rcases (hinj (A l) (A l')).1 h with h1 | ⟨m, b, h1, h2⟩
  · exact (hmark l l' true true h1).1
  · have e1 := (hmark l m true b h1).2
    have e2 := (hmark l' m true (!b) h2).2
    rw [← e1] at e2
    exact Bool.noConfusion e2

/-- The singular link given by `k` marked pairs of parameters has `k` double points. -/
theorem card_doublePoints_ofMarked :
    (ofMarked S A B harc hcirc hvel hproper hP hPinj hinj hmark hLI).doublePoints.card = k := by
  classical
  show (Finset.univ.image fun l => S (A l)).card = k
  rw [Finset.card_image_of_injective _ (marked_injective hinj hmark), Finset.card_univ,
    Fintype.card_fin]

end Marked

/-! ### Closed curves: singular links with numbered double points -/

section Closed

variable {P₀ : Fin 0 × Bool → M}

/-- A singular link of closed curves with `k` numbered double points, as a singular link of the
pattern without arcs: the numbering of the double points and the order of the two preimages of
each are forgotten. -/
noncomputable def ofKnot (K : Knot.MarkedSingularLink I M c k) :
    SingularLink I M P₀ c :=
  ofMarked (hM := K.isManifold) (hT := K.t2Space)
    (fun x => K (closedParam x).1 (closedParam x).2)
    (fun l => Sum.inr (K.branch l true)) (fun l => Sum.inr (K.branch l false))
    (fun i => i.elim0) (fun j => K.contMDiff j)
    (fun x => by
      rw [velocity_eq_knot_velocity]
      exact K.velocity_ne_zero _ _)
    ⟨fun i => i.elim0, fun i => i.elim0, fun j => K.isInteriorPoint j⟩ (fun i => i.elim0)
    (fun e => e.1.elim0)
    (fun x y => by
      rw [K.eq_iff, sameParam_iff_closedParam]
      refine or_congr_right (exists_congr fun l => exists_congr fun b => ?_)
      rw [sameParam_iff_closedParam, sameParam_iff_closedParam]
      cases b <;> rfl)
    (fun l l' b b' h => by
      refine K.branch_injective l b l' b' ?_
      have h' := sameParam_iff_closedParam.1 h
      cases b <;> cases b' <;> exact h')
    (fun l => K.transversal l)

/-- The curves of a singular link with numbered double points, regarded as a singular link of
the pattern without arcs. -/
theorem curves_ofKnot (K : Knot.MarkedSingularLink I M c k) (j : Fin c)
    (s : ℝ) : (ofKnot (P₀ := P₀) K).curves (Sum.inr (j, s)) = K j s := rfl

/-- A singular link with `k` numbered double points has `k` double points. -/
theorem card_doublePoints_ofKnot (K : Knot.MarkedSingularLink I M c k) :
    (ofKnot (P₀ := P₀) K).doublePoints.card = k := by
  have := K.isManifold
  have := K.t2Space
  exact card_doublePoints_ofMarked _ _ _ _ _ _ _ _ _

/-- The double points of a singular link with numbered double points are the images of the
marked parameter points. -/
theorem mem_doublePoints_ofKnot (K : Knot.MarkedSingularLink I M c k)
    (p : M) : p ∈ (ofKnot (P₀ := P₀) K).doublePoints ↔
      ∃ l, K (K.branch l true).1 (K.branch l true).2 = p := by
  have := K.isManifold
  have := K.t2Space
  exact mem_doublePoints_ofMarked _ _ _ _ _ _ _ _ _ p

/-- The double points of a singular link without arcs can be numbered, and the two preimages of
each ordered: its closed curves are those of a singular link in the sense of
`Knot.MarkedSingularLink`
with as many chords as there are double points. -/
theorem exists_knot (γ : SingularLink I M P₀ c) :
    ∃ K : Knot.MarkedSingularLink I M c γ.doublePoints.card,
      ∀ j s, K j s = γ.curves (Sum.inr (j, s)) := by
  classical
  have := γ.isManifold
  have := γ.t2Space
  let e : Fin γ.doublePoints.card ≃ γ.doublePoints := γ.doublePoints.equivFin.symm
  have hex : ∀ l : Fin γ.doublePoints.card, ∃ x y : CurveParam 0 c,
      ¬ SameParam x y ∧ γ.curves x = (e l : M) ∧ γ.curves y = (e l : M) := fun l =>
    (γ.mem_doublePoints _).1 (e l).2
  choose X Y hXY hX hY using hex
  have hbr : ∀ l b, γ.curves (bif b then X l else Y l) = (e l : M) := by
    intro l b
    cases b
    · exact hY l
    · exact hX l
  have hcl : ∀ x : CurveParam 0 c, γ.curves (Sum.inr (closedParam x)) = γ.curves x := fun x => by
    rw [inr_closedParam]
  refine ⟨Knot.MarkedSingularLink.mk
            (toFun := fun j s => γ.curves (Sum.inr (j, s)))
            (branch := fun l b => closedParam (bif b then X l else Y l))
            (contMDiff := γ.circle_contMDiff)
            (isInteriorPoint := fun j s => γ.isProper.2.2 j s)
            (mfderiv_ne_zero := fun j s h => γ.velocity_ne_zero (Sum.inr (j, s)) (by
                rw [velocity_inr, h]
                rfl))
            (eq_iff := ?_)
            (branch_injective := ?_)
            (transversal := ?_), fun _ _ => rfl⟩
  · intro p q
    have hp : Sum.inr (closedParam (Sum.inr p : CurveParam 0 c)) = (Sum.inr p : CurveParam 0 c) :=
      rfl
    constructor
    · intro h
      by_cases hs : SameParam (Sum.inr p : CurveParam 0 c) (Sum.inr q)
      · exact Or.inl (sameParam_inr_inr.1 hs)
      · right
        have hz : γ.curves (Sum.inr p) ∈ γ.doublePoints :=
          (γ.mem_doublePoints _).2 ⟨Sum.inr p, Sum.inr q, hs, rfl, h.symm⟩
        obtain ⟨l, hl⟩ : ∃ l, (e l : M) = γ.curves (Sum.inr p) :=
          ⟨e.symm ⟨_, hz⟩, by rw [Equiv.apply_symm_apply]⟩
        have hpX : SameParam (Sum.inr p : CurveParam 0 c) (X l) ∨ SameParam (Sum.inr p) (Y l) := by
          rcases γ.sameParam_of_eq (Sum.inr p) (X l) (Y l) ((hX l).trans hl).symm
            ((hX l).trans (hY l).symm) with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd h1 (hXY l)
          · exact Or.inr h1
        have hqX : SameParam (Sum.inr q : CurveParam 0 c) (X l) ∨ SameParam (Sum.inr q) (Y l) := by
          rcases γ.sameParam_of_eq (Sum.inr q) (X l) (Y l) ((hX l).trans (hl.trans h)).symm
            ((hX l).trans (hY l).symm) with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd h1 (hXY l)
          · exact Or.inr h1
        rcases hpX with h1 | h1 <;> rcases hqX with h2 | h2
        · exact absurd (h1.trans h2.symm) hs
        · exact ⟨l, true, sameParam_iff_closedParam.1 h1, sameParam_iff_closedParam.1 h2⟩
        · exact ⟨l, false, sameParam_iff_closedParam.1 h1, sameParam_iff_closedParam.1 h2⟩
        · exact absurd (h1.trans h2.symm) hs
    · rintro (h | ⟨l, b, h1, h2⟩)
      · exact γ.curves_eq_of_sameParam _ _ (sameParam_inr_inr.2 h)
      · have e1 : γ.curves (Sum.inr p) = γ.curves (bif b then X l else Y l) :=
          γ.curves_eq_of_sameParam _ _ (sameParam_iff_closedParam.2 h1)
        have e2 : γ.curves (Sum.inr q) = γ.curves (bif !b then X l else Y l) :=
          γ.curves_eq_of_sameParam _ _ (sameParam_iff_closedParam.2 h2)
        show γ.curves (Sum.inr p) = γ.curves (Sum.inr q)
        rw [e1, e2, hbr, hbr]
  · intro l b l' b' h
    have h' : SameParam (bif b then X l else Y l) (bif b' then X l' else Y l') :=
      sameParam_iff_closedParam.2 h
    have hll : l = l' := by
      have h1 := γ.curves_eq_of_sameParam _ _ h'
      rw [hbr, hbr] at h1
      exact e.injective (Subtype.ext h1)
    subst hll
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact absurd h'.symm (hXY l)
    · exact absurd h' (hXY l)
    · rfl
  · intro l
    have h := γ.linearIndependent_velocity (X l) (Y l) (hXY l) ((hX l).trans (hY l).symm)
    rw [velocity_eq_knot_velocity, velocity_eq_knot_velocity] at h
    exact h

end Closed

/-! ### The centre of an unfolding -/

section Unfolding

variable [IsManifold I 1 M] {o : Manifold.Orientation I M} {F : (Fin k → ℝ) → CurveParam a c → M}
  {A B : Fin k → CurveParam a c}

/-- The end points of the arcs in the centre of an unfolding are pairwise distinct: a double
point at two end points would persist in all members of the family, because the end points do
not move. -/
theorem pattern_injective_of_isUnfolding (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)) :
    Function.Injective P := by
  have hinj := fun u => (hF.2.2 u).2.2.2.1
  have hframe : ∀ (u : Fin k → ℝ) (l : Fin k), u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l),
        drift I F u l (A l) - drift I F u l (B l)] := fun u l hl => (hF.2.2 u).2.2.2.2 l hl
  have hend : ∀ (u : Fin k → ℝ) (e : Fin a × Bool),
      F u (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0)) = P e := by
    rintro u ⟨i, b⟩
    cases b
    · exact ((hF.2.2 u).2.2.1 i).1.trans (hP i).1
    · exact ((hF.2.2 u).2.2.1 i).2.trans (hP i).2
  intro e e' hee
  by_contra hne
  have hs : ¬ SameParam (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0) : CurveParam a c)
      (Sum.inl (e'.1, if e'.2 then (1 : unitInterval) else 0)) := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (sameParam_inl_inl.1 h)
    apply hne
    refine Prod.ext h1 ?_
    cases h3 : e.2 <;> cases h4 : e'.2
    · rfl
    · rw [h3, h4] at h2
      exact absurd (congrArg Subtype.val h2) (by norm_num)
    · rw [h3, h4] at h2
      exact absurd (congrArg Subtype.val h2) (by norm_num)
    · rfl
  have h0 : F 0 (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0)) =
      F 0 (Sum.inl (e'.1, if e'.2 then (1 : unitInterval) else 0)) := by
    rw [hend, hend, hee]
  rcases (eq_iff_branchParam hinj 0 _ _).1 h0 with h1 | ⟨l, b, -, h1, h2⟩
  · exact hs h1
  · have hu : F (Function.update (0 : Fin k → ℝ) l 1)
          (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0)) =
        F (Function.update (0 : Fin k → ℝ) l 1)
          (Sum.inl (e'.1, if e'.2 then (1 : unitInterval) else 0)) := by
      rw [hend, hend, hee]
    rcases (eq_iff_branchParam hinj _ _ _).1 hu with h3 | ⟨l', b', hl', h3, h4⟩
    · exact hs h3
    · have hll := (branchParam_injective hinj hframe (h1.symm.trans h3)).1
      subst hll
      rw [Function.update_self] at hl'
      exact one_ne_zero hl'

variable [IsManifold I ∞ M] [T2Space M]

/-- The singular link in the centre of an unfolding with `k` double points in a Hausdorff smooth
manifold: the member `F 0` of the family, whose double points are the images of the marked
parameters. -/
noncomputable def ofUnfolding (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)) :
    SingularLink I M P c :=
  ofMarked (F 0) A B
    (fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id))
    (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id))
    (hF.2.2 0).1 (hF.2.2 0).2.1 hP (pattern_injective_of_isUnfolding hF hP)
    (fun x y => by
      rw [eq_iff_branchParam (fun u => (hF.2.2 u).2.2.2.1) 0 x y]
      simp only [Pi.zero_apply, true_and])
    (fun _ _ _ _ h => branchParam_injective (fun u => (hF.2.2 u).2.2.2.1)
      (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) h)
    (fun l => Knot.linearIndependent_pair_of_three ((hF.2.2 0).2.2.2.2 l rfl).linearIndependent)

/-- The curves of the singular link in the centre of an unfolding. -/
@[simp] theorem curves_ofUnfolding (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)) :
    (ofUnfolding hF hP).curves = F 0 := rfl

/-- The singular link in the centre of an unfolding over `ℝ ^ k` has `k` double points. -/
theorem card_doublePoints_ofUnfolding (hF : Link.vassilievFiltration.IsUnfolding o F A B)
    (hP : ∀ i : Fin a, F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true)) :
    (ofUnfolding hF hP).doublePoints.card = k :=
  card_doublePoints_ofMarked _ _ _ _ _ _ _ _ _

end Unfolding

end SingularLink

end Clasper
