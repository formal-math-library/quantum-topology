/-
Maps out of a closed-up 3-manifold minus the inside of one of its cylinders.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces

/-!
# The rim of a cylinder in a closed-up 3-manifold

The rim of the cylinder over the bounding surface of an end is `{0, 1} × F ∪ [0, 1] × ∂F`: there,
and only there, the cylinder meets the four other pieces.  Maps of these four pieces which agree
on their faces are one map of the closed-up 3-manifold, read on the rim through its faces.

## Main results

* `BordismB.CSig.InRim`: the rim.
* `BordismB.CSig.IsClosedUpBordism.exists_map_off_out`, `exists_map_off_in`: maps off the inside
  of a cylinder.
* `BordismB.CSig.IsClosedUpBordism.inRim_of_mem_out`, `inRim_of_mem_in`: a cylinder meets the
  other pieces only on its rim.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

/-- The **rim** of the cylinder over the bounding surface of `B`: the points over the two ends
of the segment and over the boundary of the surface. -/
def InRim (B : Obj) (q : Icc (0 : ℝ) 1 × B.bounding.carrier) : Prop :=
  q.1 = 0 ∨ q.1 = 1 ∨ q.2 ∈ range B.bounding.outEnd

variable {A B : Obj}

/-- In the closed-up surface, an end of the surface is the boundary of the bounding surface of
the outgoing object. -/
theorem Hom.inclOut_outEnd (f : Hom A B) (y : B.manifold.carrier) :
    f.inclOut (B.bounding.outEnd y) = f.inclBordism (f.bordism.outEnd y) := by
  obtain ⟨G, a₁, a₂, c, hG, hc, -, hS⟩ := f.isClosedUp
  obtain ⟨ε, hε, ho⟩ := hG.exists_outCollar
  rw [congrFun hS (f.bordism.outEnd y)]
  exact ((hc.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans
    (congrArg c (ho _ (halfLineMk_zero_lt hε y)).symm)

/-- In the closed-up surface, an end of the surface is the boundary of the bounding surface of
the incoming object. -/
theorem Hom.inclIn_outEnd (f : Hom A B) (y : A.manifold.carrier) :
    f.inclIn (A.bounding.outEnd y) = f.inclBordism (f.bordism.inEnd y) := by
  obtain ⟨G, a₁, a₂, c, hG, -, hI, hS⟩ := f.isClosedUp
  rw [congrFun hS (f.bordism.inEnd y), congrFun hI (A.bounding.outEnd y)]
  exact congrArg c ((hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩)

variable {f g : Hom A B} {X : TwoBordism f.bordism g.bordism}
  {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : f.bounding.carrier → C.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier}
  {iX : X.carrier → C.carrier}
  {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
  {iT : g.bounding.carrier → C.carrier}

/-- The corner of the side of `X` over the outgoing end and its source. -/
theorem sourceCollar_outEnd (X : TwoBordism f.bordism g.bordism) (y : B.manifold.carrier) :
    X.sourceCollar (halfLineMk 0, f.bordism.outEnd y) =
      X.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (0, y)) := by
  obtain ⟨ε, hε, h⟩ := X.exists_sourceCollar_outCollar
  refine (h _ _ y (halfLineMk_zero_lt hε y) (halfLineMk_zero_lt hε y)).trans
    (congrArg (fun c => X.outCollar (halfLineMk 0, c)) ?_)
  exact (cylinderDiffeomorph B.manifold).injective
    ((cylinderInCollar_zero y).trans
      ((cylinderDiffeomorph B.manifold).apply_symm_apply _).symm)

/-- The corner of the side of `X` over the outgoing end and its target. -/
theorem targetCollar_outEnd (X : TwoBordism f.bordism g.bordism) (y : B.manifold.carrier) :
    X.targetCollar (halfLineMk 0, g.bordism.outEnd y) =
      X.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (1, y)) := by
  obtain ⟨ε, hε, h⟩ := X.exists_targetCollar_outCollar
  refine (h _ _ y (halfLineMk_zero_lt hε y) (halfLineMk_zero_lt hε y)).trans
    (congrArg (fun c => X.outCollar (halfLineMk 0, c)) ?_)
  exact (cylinderDiffeomorph B.manifold).injective
    ((cylinderOutCollar_zero y).trans
      ((cylinderDiffeomorph B.manifold).apply_symm_apply _).symm)

/-- The corner of the side of `X` over the incoming end and its source. -/
theorem sourceCollar_inEnd (X : TwoBordism f.bordism g.bordism) (y : A.manifold.carrier) :
    X.sourceCollar (halfLineMk 0, f.bordism.inEnd y) =
      X.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (0, y)) := by
  obtain ⟨ε, hε, h⟩ := X.exists_sourceCollar_inCollar
  refine (h _ _ y (halfLineMk_zero_lt hε y) (halfLineMk_zero_lt hε y)).trans
    (congrArg (fun c => X.inCollar (halfLineMk 0, c)) ?_)
  exact (cylinderDiffeomorph A.manifold).injective
    ((cylinderInCollar_zero y).trans
      ((cylinderDiffeomorph A.manifold).apply_symm_apply _).symm)

/-- The corner of the side of `X` over the incoming end and its target. -/
theorem targetCollar_inEnd (X : TwoBordism f.bordism g.bordism) (y : A.manifold.carrier) :
    X.targetCollar (halfLineMk 0, g.bordism.inEnd y) =
      X.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (1, y)) := by
  obtain ⟨ε, hε, h⟩ := X.exists_targetCollar_inCollar
  refine (h _ _ y (halfLineMk_zero_lt hε y) (halfLineMk_zero_lt hε y)).trans
    (congrArg (fun c => X.inCollar (halfLineMk 0, c)) ?_)
  exact (cylinderDiffeomorph A.manifold).injective
    ((cylinderOutCollar_zero y).trans
      ((cylinderDiffeomorph A.manifold).apply_symm_apply _).symm)

namespace IsClosedUpBordism

/-- **A map off the inside of the outgoing cylinder.**  Four maps of the pieces other than the
cylinder over the bounding surface of `B` which agree on their five common faces are one map of
the closed-up 3-manifold. -/
theorem exists_map_off_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {Y : Type*}
    {φS : f.bounding.carrier → Y} {φI : (TwoBordism.cylinder A.bounding).carrier → Y}
    {φX : X.carrier → Y} {φT : g.bounding.carrier → Y}
    (hSI : ∀ p, φS (f.boundaryIncl (f.inclIn p)) = φI (0, p))
    (hSX : ∀ p, φS (f.boundaryIncl (f.inclBordism p)) = φX (X.sourceCollar (halfLineMk 0, p)))
    (hTI : ∀ p, φT (g.boundaryIncl (g.inclIn p)) = φI (1, p))
    (hTX : ∀ p, φT (g.boundaryIncl (g.inclBordism p)) = φX (X.targetCollar (halfLineMk 0, p)))
    (hIX : ∀ (u : Icc (0 : ℝ) 1) (y : A.manifold.carrier), φI (u, A.bounding.outEnd y) =
      φX (X.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (u, y)))) :
    ∃ φ : C.carrier → Y, (∀ p, φ (iS p) = φS p) ∧ (∀ p, φ (iIn p) = φI p) ∧
      (∀ p, φ (iX p) = φX p) ∧ ∀ p, φ (iT p) = φT p := by
  classical
  have hinj : Injective B.bounding.outEnd := fun y y' h =>
    congrArg Prod.snd (B.bounding.injective_outCollar h)
  refine (hC.exists_map (Y := Y) (φS := φS) (φI := φI) (φX := φX)
    (φT := φT)
    (φO := fun q : Icc (0 : ℝ) 1 × B.bounding.carrier => if q.1 = 1
      then φT (g.boundaryIncl (g.inclOut q.2))
      else if h : ∃ y, B.bounding.outEnd y = q.2
        then φX (X.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (q.1, h.choose)))
        else φS (f.boundaryIncl (f.inclOut q.2)))
    ⟨⟨hSI, hSX, fun p => ?_⟩, ⟨hTI, hTX, fun p => ?_⟩, hIX, fun u y => ?_⟩).imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · dsimp only
    rw [if_neg zero_ne_one]
    split_ifs with h
    · refine Eq.trans ?_ (congrArg φX (sourceCollar_outEnd X h.choose))
      rw [← hSX, ← f.inclOut_outEnd, h.choose_spec]
    · rfl
  · exact (if_pos rfl).symm
  · dsimp only
    split_ifs with h1 h
    · subst h1
      rw [← targetCollar_outEnd, ← hTX, ← g.inclOut_outEnd]
    · rw [hinj h.choose_spec]
    · exact absurd ⟨y, rfl⟩ h

/-- **A map off the inside of the incoming cylinder.**  Four maps of the pieces other than the
cylinder over the bounding surface of `A` which agree on their five common faces are one map of
the closed-up 3-manifold. -/
theorem exists_map_off_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {Y : Type*}
    {φS : f.bounding.carrier → Y} {φX : X.carrier → Y}
    {φO : (TwoBordism.cylinder B.bounding.reverse).carrier → Y} {φT : g.bounding.carrier → Y}
    (hSO : ∀ p, φS (f.boundaryIncl (f.inclOut p)) = φO (0, p))
    (hSX : ∀ p, φS (f.boundaryIncl (f.inclBordism p)) = φX (X.sourceCollar (halfLineMk 0, p)))
    (hTO : ∀ p, φT (g.boundaryIncl (g.inclOut p)) = φO (1, p))
    (hTX : ∀ p, φT (g.boundaryIncl (g.inclBordism p)) = φX (X.targetCollar (halfLineMk 0, p)))
    (hXO : ∀ (u : Icc (0 : ℝ) 1) (y : B.manifold.carrier),
      φX (X.outCollar (halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (u, y))) =
        φO (u, B.bounding.outEnd y)) :
    ∃ φ : C.carrier → Y, (∀ p, φ (iS p) = φS p) ∧ (∀ p, φ (iX p) = φX p) ∧
      (∀ p, φ (iOut p) = φO p) ∧ ∀ p, φ (iT p) = φT p := by
  classical
  have hinj : Injective A.bounding.outEnd := fun y y' h =>
    congrArg Prod.snd (A.bounding.injective_outCollar h)
  refine (hC.exists_map (Y := Y) (φS := φS) (φX := φX) (φO := φO)
    (φT := φT)
    (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => if q.1 = 1
      then φT (g.boundaryIncl (g.inclIn q.2))
      else if h : ∃ y, A.bounding.outEnd y = q.2
        then φX (X.inCollar (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (q.1, h.choose)))
        else φS (f.boundaryIncl (f.inclIn q.2)))
    ⟨⟨fun p => ?_, hSX, hSO⟩, ⟨fun p => ?_, hTX, hTO⟩, fun u y => ?_, hXO⟩).imp
      fun _ h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · dsimp only
    rw [if_neg zero_ne_one]
    split_ifs with h
    · refine Eq.trans ?_ (congrArg φX (sourceCollar_inEnd X h.choose))
      rw [← hSX, ← f.inclIn_outEnd, h.choose_spec]
    · rfl
  · exact (if_pos rfl).symm
  · dsimp only
    split_ifs with h1 h
    · subst h1
      rw [← targetCollar_inEnd, ← hTX, ← g.inclIn_outEnd]
    · rw [hinj h.choose_spec]
    · exact absurd ⟨y, rfl⟩ h

/-- The outgoing cylinder meets the four other pieces only on its rim. -/
theorem inRim_of_mem_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT)
    {q : Icc (0 : ℝ) 1 × B.bounding.carrier}
    (hq : iOut q ∈ range iS ∨ iOut q ∈ range iIn ∨ iOut q ∈ range iX ∨ iOut q ∈ range iT) :
    InRim B q := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := hC.exists_map (Y := Prop) (φS := fun _ => True)
    (φI := fun _ => True) (φX := fun _ => True) (φO := InRim B) (φT := fun _ => True)
    ⟨⟨fun _ => rfl, fun _ => rfl, fun p => (eq_true (Or.inl rfl)).symm⟩,
      ⟨fun _ => rfl, fun _ => rfl, fun p => (eq_true (Or.inr (Or.inl rfl))).symm⟩,
      fun _ _ => rfl, fun u y => (eq_true (Or.inr (Or.inr ⟨y, rfl⟩))).symm⟩
  rw [← h₄ q]
  rcases hq with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
  · rw [h₁]; trivial
  · rw [h₂]; trivial
  · rw [h₃]; trivial
  · rw [h₅]; trivial

/-- The incoming cylinder meets the four other pieces only on its rim. -/
theorem inRim_of_mem_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT)
    {q : Icc (0 : ℝ) 1 × A.bounding.carrier}
    (hq : iIn q ∈ range iS ∨ iIn q ∈ range iX ∨ iIn q ∈ range iOut ∨ iIn q ∈ range iT) :
    InRim A q := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := hC.exists_map (Y := Prop) (φS := fun _ => True)
    (φI := InRim A) (φX := fun _ => True) (φO := fun _ => True) (φT := fun _ => True)
    ⟨⟨fun p => (eq_true (Or.inl rfl)).symm, fun _ => rfl, fun _ => rfl⟩,
      ⟨fun p => (eq_true (Or.inr (Or.inl rfl))).symm, fun _ => rfl, fun _ => rfl⟩,
      fun u y => eq_true (Or.inr (Or.inr ⟨y, rfl⟩)), fun _ _ => rfl⟩
  rw [← h₂ q]
  rcases hq with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ <;> rw [← hp]
  · rw [h₁]; trivial
  · rw [h₃]; trivial
  · rw [h₄]; trivial
  · rw [h₅]; trivial

/-- The inclusion of the outgoing cylinder is injective. -/
theorem injective_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT) : Injective iOut := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, ⟨-, -, hQs, -⟩, -,
    ⟨hRs, -⟩, hn, -, -, -, rfl⟩ := hC
  exact hn.2.1.1.comp (hRs.2.1.2.comp hQs.2.1.2)

/-- The inclusion of the incoming cylinder is injective. -/
theorem injective_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT) : Injective iIn := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, ⟨-, -, hPs, -⟩,
    ⟨-, -, hQs, -⟩, -, ⟨hRs, -⟩, hn, -, rfl, -, -⟩ := hC
  exact hn.2.1.1.comp (hRs.2.1.2.comp (hQs.2.1.1.comp hPs.2.1.1))

end IsClosedUpBordism

end BordismB.CSig

end
