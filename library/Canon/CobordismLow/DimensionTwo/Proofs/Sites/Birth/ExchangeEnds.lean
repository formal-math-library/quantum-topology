import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Exchange

/-!
# The upper left box of the first pair step and the saddle passing a cusp

The upper left box of a configuration of births of indices zero and one is, at each parameter, the
start of the path to the saddle side of the saddle passing a cusp with sign one, with the frame and
the label of the parameter.  These are aligned with every fold, so along the path the data stay
those of a saddle: the box is in the component of that side in every class with all saddles.  A
path of frames then reaches the sides which the lower right boxes of the other sign reach.

## Main results

* `CobordismLow.Sites.BirthPath.mk_sideMember_of_path`: the sides along a path of frames.
* `CobordismLow.Sites.PairData.mk_upperLeft_eq_sideMember`: **the box is in the component of the
  side**; `mk_upperLeft_eq_sideMember_diagonal`: with the frames of the end of sign minus one.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (pairIndex unitIndex upperLeftVertices)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- The upper left box is in the configuration. -/
theorem face_upperLeftVertices_mem :
    Local.face (Local.faceHom upperLeftVertices (Function.Embedding.refl (Fin 1))) ∈
      Local.pairRegion := by
  rw [← Category.comp_id (Local.faceHom upperLeftVertices (Function.Embedding.refl (Fin 1))),
    Local.face_faceHom_comp]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _) fun y ↦
        (by decide : ∀ y : Fin 2, (![1, 2] : Fin 2 → Fin 3) y ≠ 0) y
    | exact Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
        (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 4) y ≠ 1) y

namespace BirthPath

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

/-- Saddle sides with equal frames are equal. -/
theorem sideMember_congr {v v' : Fin 2 → Fin 2 → ℝ} (h : v = v') (hv : LinearIndependent ℝ v)
    (hv' : LinearIndependent ℝ v') (r : I) : sideMember hη hv r = sideMember hη hv' r := by
  subst h
  rfl

include hη in
/-- **Moving the frame.** Along a path of independent frames the saddle sides stay in one component
of every class which has all saddles. -/
theorem mk_sideMember_of_path {Q : CriticalData → Prop}
    (hQ : ∀ J, CriticalData.IsSaddle J → Q J) (w : C(I, Fin 2 → Fin 2 → ℝ))
    (hw : ∀ c, LinearIndependent ℝ (w c)) (r : I) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨sideMember hη (hw 0) r, hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨sideMember hη (hw 1) r, hy⟩ := by
  have h := Exchange.isAdmissible_saddleSide
    (r := ContinuousMap.const (Canon.TopologicalSimplex 1) (r : ℝ))
    (s := ContinuousMap.const _ η) (M := w.comp share) (fun c ↦ hw (share c)) (fun _ ↦ r.2.1)
    (fun _ ↦ r.2.2) fun _ ↦ hη
  refine mk_eq_mk_of_edge (d := Local.Index.mk 1 unitIndex)
    (z := (h.labelled (fun _ ↦ (0 : Fin 1)) (ContinuousMap.id _) :
      ((Opens.fieldBord labelType).obj (Local.Index.mk 1 unitIndex)) _⦋1⦌)) ?_ ?_ ?_
  · exact h.hasCriticalPointsIn _ fun x _ _ _ ↦
      ⟨by show abs η ≤ 1; rcases hη with rfl | rfl <;> norm_num, hQ⟩
  all_goals
    refine (h.isPlaced.labelled_comp_map (fun _ ↦ (Exchange.continuous_tag _).continuousOn)
      (ContinuousMap.id _) _).symm.trans ?_
  · exact h.labelled_congr _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x ↦ congrArg w (share_map_δ 1 x)) rfl (fun _ ↦ rfl) fun _ _ _ ↦ Iff.rfl
  · exact h.labelled_congr _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x ↦ congrArg w (share_map_δ 0 x)) rfl (fun _ ↦ rfl) fun _ _ _ ↦ Iff.rfl

end BirthPath

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] (A : PairData P 1) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P) {Q : CriticalData → Prop}

/-- **The upper left box is in the component of the saddle side.** This holds at every parameter,
with the fold coordinate turned by either sign, in every class which has all saddles. -/
theorem mk_upperLeft_eq_sideMember (hQ : IsKernelDetermined Q)
    (hsaddle : ∀ J, CriticalData.IsSaddle J → Q J) {e : ℝ} (he : e = 1 ∨ e = -1)
    (x : S _⦋0⦌) {p : P} (hp : ∀ y, Rd.read x y = p)
    (hv : LinearIndependent ℝ (BirthPath.exchangeFrame 1 e (A.frame p))) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨((A.pairMap Rd).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌)
          (⟨Local.faceHom upperLeftVertices (Function.Embedding.refl (Fin 1)),
            face_upperLeftVertices_mem⟩, x), hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨BirthPath.sideMember (η := 1) (Or.inl rfl) hv 1, hy⟩ := by
  have hM : LinearIndependent ℝ (A.frame p) := linearIndependent_of_frameDet (A.aligned p 0).1
  rw [A.pairMap_app_eq_boxMember (Or.inl rfl) Rd (v := upperLeftVertices) (fun r j ↦ by
      fin_cases r <;> fin_cases j <;>
        refine ⟨ContinuousMap.ext fun _ ↦ ?_, ContinuousMap.ext fun _ ↦ ?_⟩ <;>
        norm_num [pairGrid, upperLeftVertices, Local.boxVertices, Exchange.boxGrid, BirthPath.lo,
          BirthPath.hi, BirthPath.startLo, BirthPath.startHi, BirthPath.moving,
          BirthPath.shrinking, BirthPath.centre, BirthPath.value] <;> rfl)
    face_upperLeftVertices_mem x hp hM]
  refine BirthPath.mk_eq_mk_sideMember (Or.inl rfl) he hQ hsaddle hM _ _
    (fun c hc κ J hJ ↦ hsaddle J ((A.aligned _ _).isSaddle hJ.label hJ.hessian
      (by linarith [hc.1, hc.2])))
    fun w hw κ J hJ ↦ hsaddle J (IsAligned.isSaddle hJ.label
      ((A.aligned _ _).combine ?_ (fun h ↦ absurd h (by norm_num)) (sub_nonneg.2 hw.2) hw.1
        (sub_add_cancel 1 w)) hJ.hessian (by norm_num))
  have hd := frameDet_ne_zero hM
  generalize A.frame p = M at hd ⊢
  have hX : labelX M (BirthPath.exchangeLabel 1 e M) = 5 / 2 := by
    rw [labelX, div_eq_iff hd, BirthPath.exchangeLabel, Sites.frameDet]
    ring
  have hY : labelY M (BirthPath.exchangeLabel 1 e M) = -3 * e := by
    rw [labelY, div_eq_iff hd, BirthPath.exchangeLabel, Sites.frameDet]
    ring
  refine ⟨hd, Or.inl ⟨rfl, by rw [hX]; norm_num, ?_⟩⟩
  rw [hX, hY]
  rcases he with rfl | rfl <;> norm_num

/-- **The upper left box at a multiple of the identity and the other sign.** When the frame of the
parameter is `a` times the identity, the box is in the component of the side with the frame which
the end of sign minus one has at the frame `diag (a, b)`. -/
theorem mk_upperLeft_eq_sideMember_diagonal (hQ : IsKernelDetermined Q)
    (hsaddle : ∀ J, CriticalData.IsSaddle J → Q J) {a b e : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (he : e = 1 ∨ e = -1)
    (x : S _⦋0⦌) {p : P} (hp : ∀ y, Rd.read x y = p) (hframe : A.frame p = ![![a, 0], ![0, a]])
    (hv : LinearIndependent ℝ (BirthPath.exchangeFrame (-1) e ![![a, 0], ![0, b]])) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨((A.pairMap Rd).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌)
          (⟨Local.faceHom upperLeftVertices (Function.Embedding.refl (Fin 1)),
            face_upperLeftVertices_mem⟩, x), hx⟩ =
      SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
        ⟨BirthPath.sideMember (η := 1) (Or.inl rfl) hv 1, hy⟩ := by
  have he' : e * b * a = 1 ∨ e * b * a = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have hv' : LinearIndependent ℝ (BirthPath.exchangeFrame 1 (e * b * a) (A.frame p)) :=
    BirthPath.linearIndependent_exchangeFrame (by rcases he' with h | h <;> simp [h])
      (linearIndependent_of_frameDet (A.aligned p 0).1)
  obtain ⟨hx, _, h⟩ := A.mk_upperLeft_eq_sideMember Rd hQ hsaddle he' x hp hv'
  let w : C(I, Fin 2 → Fin 2 → ℝ) :=
    ⟨fun c ↦ ![![a, (2 * (c : ℝ) - 1) * (a / 2)], ![0, e * b]], by fun_prop⟩
  have hw : ∀ c, LinearIndependent ℝ (w c) := fun c ↦ linearIndependent_of_frameDet (by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
      simp [w, Sites.frameDet])
  obtain ⟨_, hy, h'⟩ :=
    BirthPath.mk_sideMember_of_path (η := 1) (Or.inl rfl) hsaddle w hw 1
  have e₀ : BirthPath.exchangeFrame 1 (e * b * a) (A.frame p) = w 0 := by
    rw [hframe]
    funext i j
    rcases ha with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [w, BirthPath.exchangeFrame]
  have e₁ : BirthPath.exchangeFrame (-1) e ![![a, 0], ![0, b]] = w 1 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [w, BirthPath.exchangeFrame]
    ring
  have c₁ := BirthPath.sideMember_congr (η := 1) (Or.inl rfl) e₁ hv (hw 1) 1
  have c₀ := BirthPath.sideMember_congr (η := 1) (Or.inl rfl) e₀ hv' (hw 0) 1
  refine ⟨hx, c₁ ▸ hy, h.trans ?_⟩
  simp only [c₀, c₁]
  exact h'

end PairData

end CobordismLow.Sites
