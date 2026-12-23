/-
The flat disc read in squeezed coordinates, and the ball over it.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.FlatFilling
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Chart
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Squeeze

/-!
# The squeezed two-point disc and the ball over it

The flat disc with two boundary fields is a two-point disc in the coordinates that undo the squeeze
towards the vertical axis; the loop of its network then lies in a narrow strip about that axis.
The unit ball, turned so that its arc is vertical, lies over the disc as its connecting manifold.

## Main definitions

* `DefectTQFT.TwoPointFilling.squeezedTwoPoint`: the two-point disc.
* `DefectTQFT.TwoPointFilling.connect B`: the ball over the disc.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB Set Module
open DefectTQFT.FRS DefectTQFT.FlatDisc DefectTQFT.ArcBall DefectTQFT.RoundSheets
  DefectTQFT.RoundSphere

noncomputable section

universe w v u

namespace DefectTQFT.TwoPointFilling

/-- The coordinates of the flat disc that undo the squeeze. -/
def widenCoord (x : Carrier) : ℝ × ℝ :=
  widen (flatCoord x)

theorem contMDiff_widenCoord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ widenCoord :=
  contDiff_widen.contMDiff.comp contMDiff_flatCoord

theorem widenCoord_injective : Function.Injective widenCoord := fun x _ h => flatCoord_injective
  ((squeeze_widen (flatCoord x)).symm.trans ((congrArg squeeze h).trans (squeeze_widen _)))

theorem flatDeriv_widenCoord {x : Carrier} (w : TangentSpace (𝓡∂ 2) x) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) widenCoord x w : ℝ × ℝ) =
      fderiv ℝ widen (flatCoord x) (flatDeriv w) := by
  refine (mfderiv_comp_apply x (contDiff_widen.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_flatCoord.mdifferentiableAt (by simp)) w).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

section Sheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] (ms : Bool → Mod C A) {c : Bool → C}
  (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- The flat disc with two fields, in the coordinates that undo the squeeze. -/
def squeezedTwoPoint : TwoPointDisc A (ms true) (ms false) (c true) (c false)
    ⟨ψ true, hψ true⟩ ⟨ψ false, hψ false⟩ where
  sheet := discPair ms ψ hψ
  coord := widenCoord
  coord_smooth := contMDiff_widenCoord
  coord_injective := widenCoord_injective
  coord_range := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine (squeeze_mem_disc_iff _).1 ?_
      show (squeeze (widen (flatCoord x))).1 ^ 2 + _ ≤ 1
      erw [squeeze_widen]
      exact flatCoord_mem x
    · intro hp
      exact ⟨flatPt (squeeze p), (congrArg widen
        (flatCoord_flatPt ((squeeze_mem_disc_iff p).2 hp))).trans (widen_squeeze p)⟩
  coord_positive x u v h := by
    have hu := flatDeriv_widenCoord u
    have hv := flatDeriv_widenCoord v
    show (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) widenCoord x u : ℝ × ℝ).1 *
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) widenCoord x v : ℝ × ℝ).2 -
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) widenCoord x u : ℝ × ℝ).2 *
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) widenCoord x v : ℝ × ℝ).1 < 0
    erw [hu, hv]
    exact (area_widen _ _ _).2 ((FlatDisc.isPositivePair_iff u v).1 h)
  isEmpty_bulk := inferInstanceAs (IsEmpty Empty)
  bdryEquiv := Equiv.refl Bool
  bdry_pole b := by
    refine ⟨?_, isBoundaryPositive_endVec b⟩
    show widen (flatCoord (rimPath (endAngle b))) = (0, side b)
    rw [flatCoord_end, ← squeeze_axis, widen_squeeze]
    cases b <;> rfl
  upper_field := ⟨rfl, rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl, rfl⟩

/-- The point with given squeezed coordinates. -/
theorem squeezedTwoPoint_pt {p : ℝ × ℝ} (hp : p ∈ unitDisc) :
    (squeezedTwoPoint ms ψ hψ).pt p = flatPt (squeeze p) := by
  refine (squeezedTwoPoint ms ψ hψ).coord_injective
    (((squeezedTwoPoint ms ψ hψ).coord_pt hp).trans ?_)
  show p = widen (flatCoord (flatPt (squeeze p)))
  rw [flatCoord_flatPt ((squeeze_mem_disc_iff p).2 hp), widen_squeeze]

end Sheet

/-! ### The ball over the disc -/

/-- The solid cylinder over the disc in space: disc in the plane `y = 0`, height along `y`. -/
def solidPoint (z : Carrier × ℝ) : ℝ × ℝ × ℝ :=
  ((flatCoord z.1).1, z.2, (flatCoord z.1).2)

theorem solidPoint_injective : Function.Injective solidPoint := fun z z' h => by
  simp only [solidPoint, Prod.mk.injEq] at h
  exact Prod.ext (flatCoord_injective (Prod.ext h.1 h.2.2)) h.2.1

/-- The shuffle `((x, z), y) ↦ (x, y, z)`. -/
def shuffle : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))

theorem hasMFDerivAt_solidPoint (z : Carrier × ℝ) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) solidPoint z
      (shuffle.comp ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord z.1).prodMap
        (ContinuousLinearMap.id ℝ ℝ))) := by
  have h1 := HasMFDerivAt.prodMap (p := z)
    ((contMDiff_flatCoord z.1).mdifferentiableAt (by simp)).hasMFDerivAt
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) z.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  rw [mfderiv_id] at h1
  exact shuffle.hasMFDerivAt.comp z h1

theorem contMDiff_solidPoint :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ solidPoint := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp
    (contMDiff_flatCoord.comp (contMDiff_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (M := Carrier) (N := ℝ)))
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp
    (contMDiff_flatCoord.comp (contMDiff_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ)) (M := Carrier) (N := ℝ)))
  exact h1.prodMk_space (contMDiff_snd.prodMk_space h2)

/-- The product orientation of the disc and the line is that of space. -/
theorem preserves_solidPoint :
    (planarDisc.orientation.prod realLine).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) solidPoint := by
  rintro ⟨x, t⟩
  have hsurj : ∀ e : ℝ × ℝ, ∃ u : TangentSpace (𝓡∂ 2) x, flatDeriv u = e := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord x
    have h : Function.Injective L := fun u v h => by
      refine sub_eq_zero.1 (eq_zero_of_flatDeriv (x := x) ?_)
      show L (u - v) = 0
      exact (map_sub _ u v).trans (sub_eq_zero.2 h)
    intro e
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 h e
  obtain ⟨u, hu⟩ := hsurj (0, 1)
  obtain ⟨v, hv⟩ := hsurj (1, 0)
  obtain ⟨b, hb, ho⟩ := (FlatDisc.isPositivePair_iff u v).2 (by rw [hu, hv]; norm_num)
  let c : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [finrank_prod, h2, finrank_self]
  let P : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ((b'.prod c).reindex (Orientation.finSumFinrankEquiv ℝ _ _)).reindex (finCongr h3)
  refine Manifold.Orientation.preservesAt_of_basis_det_pos h3 RibbonGraphB.finrank_space
    (show Basis (Fin 3) ℝ (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, t)) from P)
    (Basis.ofEquivFun RibbonGraphB.spaceCoord) ?_ rfl ?_
  · have ho' : b'.orientation = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from planarDisc.orientation.toFun x) := ho
    change _root_.Orientation.prod (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from planarDisc.orientation.toFun x)
      c.orientation = _
    rw [← ho']
    refine (Orientation.prod_basis_orientation b' c).trans (congrArg Basis.orientation ?_)
    have key : ∀ (Q : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) ℝ
        (EuclideanSpace ℝ (Fin 2) × ℝ)), (Q.reindex (finCongr h3)).reindex (finCongr h3.symm) = Q :=
      fun Q => Basis.eq_of_apply_eq fun i => by simp
    exact (key _).symm
  · have hP : (fun i => mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) solidPoint (x, t) (P i)) =
        ![((0, 0, 1) : ℝ × ℝ × ℝ), (1, 0, 0), (0, 1, 0)] := by
      funext i
      rw [(hasMFDerivAt_solidPoint (x, t)).mfderiv]
      obtain ⟨j, rfl⟩ := (finCongr h3).surjective i
      obtain ⟨l, rfl⟩ :=
        (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).surjective j
      rcases l with l | l
      · have e : P ((finCongr h3) ((Orientation.finSumFinrankEquiv ℝ _ ℝ) (Sum.inl l))) =
            (b' l, 0) := by
          simp [P]
        obtain ⟨m, rfl⟩ : ∃ m, Fin.cast h2.symm m = l := ⟨Fin.cast h2 l, by simp⟩
        erw [e]
        change shuffle (flatDeriv (b (Fin.cast h2.symm m)), (0 : ℝ)) = _
        rw [hb]
        fin_cases m
        · show shuffle (flatDeriv u, (0 : ℝ)) = _
          rw [hu]
          refine Eq.trans (b := ![((0, 0, 1) : ℝ × ℝ × ℝ), (1, 0, 0), (0, 1, 0)] 0) ?_
            (congrArg _ (Fin.ext ?_))
          · simp [shuffle]
          · simp [Orientation.finSumFinrankEquiv]
        · show shuffle (flatDeriv v, (0 : ℝ)) = _
          rw [hv]
          refine Eq.trans (b := ![((0, 0, 1) : ℝ × ℝ × ℝ), (1, 0, 0), (0, 1, 0)] 1) ?_
            (congrArg _ (Fin.ext ?_))
          · simp [shuffle]
          · simp [Orientation.finSumFinrankEquiv]
      · have e : P ((finCongr h3) ((Orientation.finSumFinrankEquiv ℝ _ ℝ) (Sum.inr l))) =
            (0, c l) := by
          simp [P]
        obtain ⟨m, rfl⟩ : ∃ m, Fin.cast (finrank_self ℝ).symm m = l :=
          ⟨Fin.cast (finrank_self ℝ) l, by simp⟩
        fin_cases m
        erw [e]
        change shuffle (flatDeriv (0 : TangentSpace (𝓡∂ 2) x), c (Fin.cast (finrank_self ℝ).symm 0)) = _
        rw [show flatDeriv (0 : TangentSpace (𝓡∂ 2) x) = 0 from map_zero _]
        refine Eq.trans (b := ![((0, 0, 1) : ℝ × ℝ × ℝ), (1, 0, 0), (0, 1, 0)] 2) ?_
          (congrArg _ (Fin.ext ?_))
        · simp [shuffle, c]
        · simp [Orientation.finSumFinrankEquiv, h2]
    have hd := CGP.UnitBall.det_spaceCoord_eq_det3 ![((0, 0, 1) : ℝ × ℝ × ℝ), (1, 0, 0), (0, 1, 0)]
    refine lt_of_lt_of_eq ?_ ((congrArg (Basis.ofEquivFun RibbonGraphB.spaceCoord).det hP).trans
      hd).symm
    simp [RibbonGraphB.det3]

variable (B : CGP.UnitBall.Model)

/-- The turned ball over the disc. -/
def connect (w : B.W.carrier) : Carrier × ℝ :=
  (flatPt (planeLin (ballPoint B w)), sideLin (ballPoint B w))

theorem ballPoint_mem (w : B.W.carrier) :
    (ballPoint B w).1 ^ 2 + (ballPoint B w).2.1 ^ 2 + (ballPoint B w).2.2 ^ 2 ≤ 1 :=
  ((range_arcPoint B).subset (mem_range_self w)).2

theorem planeLin_ballPoint_mem (w : B.W.carrier) : planeLin (ballPoint B w) ∈ FlatDisc.disc := by
  show (ballPoint B w).1 ^ 2 + (ballPoint B w).2.2 ^ 2 ≤ 1
  nlinarith [ballPoint_mem B w, sq_nonneg (ballPoint B w).2.1]

theorem solidPoint_connect (w : B.W.carrier) : solidPoint (connect B w) = ballPoint B w := by
  simp only [solidPoint, connect]
  rw [flatCoord_flatPt (planeLin_ballPoint_mem B w)]
  rfl

theorem connect_injective : Function.Injective (connect B) := fun v w h =>
  ballPoint_injective B (by rw [← solidPoint_connect, ← solidPoint_connect, h])

theorem contMDiff_connect : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (connect B) :=
  (contMDiffOn_flatPt.comp_contMDiff (planeLin.contMDiff.comp (contMDiff_ballPoint B))
    (planeLin_ballPoint_mem B)).prodMk (sideLin.contMDiff.comp (contMDiff_ballPoint B))

theorem preserves_connect :
    B.W.orientation.Preserves (planarDisc.orientation.prod realLine) (connect B) := by
  intro w
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_solidPoint (connect B w)) ?_
    ((contMDiff_solidPoint _).mdifferentiableAt (by simp))
    ((contMDiff_connect B w).mdifferentiableAt (by simp))
  rw [show solidPoint ∘ connect B = ballPoint B from funext (solidPoint_connect B)]
  exact preserves_ballPoint B w

theorem range_connect : range (connect B) = {z | z.2 ^ 2 ≤ flatHeight z.1} := by
  ext z
  have hz : flatHeight z.1 = 1 - (flatCoord z.1).1 ^ 2 - (flatCoord z.1).2 ^ 2 := rfl
  constructor
  · rintro ⟨w, rfl⟩
    have h := ballPoint_mem B w
    rw [← solidPoint_connect] at h
    simp only [solidPoint] at h
    show (connect B w).2 ^ 2 ≤ _
    rw [show flatHeight (connect B w).1 = 1 - (flatCoord (connect B w).1).1 ^ 2 -
      (flatCoord (connect B w).1).2 ^ 2 from rfl]
    linarith
  · intro h
    have h' : z.2 ^ 2 ≤ flatHeight z.1 := h
    rw [hz] at h'
    obtain ⟨w, hw⟩ : ((0 : Fin 1), solidPoint z) ∈ range fun x => ((0 : Fin 1), ballPoint B x) :=
      (range_arcPoint B).symm.subset ⟨trivial, by
        show (flatCoord z.1).1 ^ 2 + z.2 ^ 2 + (flatCoord z.1).2 ^ 2 ≤ 1
        linarith⟩
    exact ⟨w, solidPoint_injective ((solidPoint_connect B w).trans (congrArg Prod.snd hw :))⟩

theorem connect_outEnd (s : S2) : connect B (B.W.outEnd s) = turnedIncl s := by
  have h : ballPoint B (B.W.outEnd s) = spacePoint (turn s) :=
    (congrArg ArcBall.rotation (B.ι_outEnd s)).trans (spacePoint_turn s).symm
  show (flatPt (planeLin (ballPoint B (B.W.outEnd s))), sideLin (ballPoint B (B.W.outEnd s))) = _
  rw [h]
  rfl

end DefectTQFT.TwoPointFilling

end
