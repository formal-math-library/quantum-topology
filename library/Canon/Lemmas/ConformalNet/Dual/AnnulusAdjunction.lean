/-
The annulus of the triangle as an adjunction.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleReflection
import Canon.Lemmas.ConformalNet.Dual.CounitImages
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuumCoevaluation
import Canon.Lemmas.ConformalNet.Dual.FourArcsAdjunction
import Canon.Lemmas.ConformalNet.Dual.GluingSurjective
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# The annulus as an adjunction

The vacuum circle of the coevaluation, cut at `-1/3`, `1/3`, `5/3` and `7/3`, is a bimodule of the
inner and the outer arc over the gluing interval of `T`. The reflection `t ↦ -t` turns its
conjugate into the vacuum circle of the evaluation, with the gluing interval acting as in a
horizontal fusion. For a finite conformal net the two are adjoint, so their fusion, the space of
a gluing of the two vacuum sectors, carries a counit to the standard space of the two arcs.

## Main definitions

* `ConformalNet.Net.IsCoevaluation.annulusBimodule`: the bimodule of the two arcs.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_annulusAdjunction`: the adjunction.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

/-- The arc around the upper point of an annulus. -/
def innerArc : Interval := ⟨-1 / 3, 1 / 3, by norm_num⟩

/-- The arc around the lower point of an annulus. -/
def outerArc : Interval := ⟨5 / 3, 7 / 3, by norm_num⟩

/-- The reflection of the inner arc about `0`. -/
def innerArcReflect : Interval.Emb innerArc innerArc :=
  Interval.Emb.reflect 0 (by norm_num [innerArc]) (by norm_num [innerArc])

/-- The reflection of the outer arc about `2`. -/
def outerArcReflect : Interval.Emb outerArc outerArc :=
  Interval.Emb.reflect 4 (by norm_num [outerArc]) (by norm_num [outerArc])

/-- The two arcs have gaps on both sides. -/
theorem separated_innerArc_outerArc : innerArc.Separated outerArc :=
  ⟨by norm_num [innerArc, outerArc], by norm_num [innerArc, outerArc]⟩

variable {A T : Net} {τ : TensorProduct A A.reverse T}

namespace IsCoevaluation

variable {s : BicolouredNet trivial T} (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal)
  (C : CircleRep A)

/-- **The bimodule of the inner and the outer arc** over the gluing interval, on the vacuum
circle of the coevaluation. -/
def annulusBimodule :
    Bimodule (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)
      (T.alg gluingInterval).alg where
  space := C.space
  left := C.pairRep hA separated_innerArc_outerArc (M := A.alg innerArc) (N := A.alg outerArc)
    (NormalStarAlgHom.id (A.alg innerArc).alg) (NormalStarAlgHom.id (A.alg outerArc).alg)
  right := (vacuumSector hs hA C).firstBimodule.right
  left_normal := C.pairRep_normal hA _ _ _
  right_normal := (vacuumSector hs hA C).firstBimodule.right_normal
  left_right_comm x y := by
    refine (C.commute_pairRep_pairRep hA isBlack_gluingBlack.separated _ _
      separated_innerArc_outerArc _ _ ?_ ?_ ?_ ?_ x (τ.swap.iso gluingBlack
        (T.map toGluingBlack y))).eq
    · exact .inr ⟨by norm_num [innerArc, gluingBlack, Interval.reverse],
        by norm_num [innerArc, gluingBlack, Interval.reverse]⟩
    · exact .inl ⟨by norm_num [innerArc, gluingBlack], by norm_num [innerArc, gluingBlack]⟩
    · exact .inr ⟨by norm_num [outerArc, gluingBlack, Interval.reverse],
        by norm_num [outerArc, gluingBlack, Interval.reverse]⟩
    · exact .inr ⟨by norm_num [outerArc, gluingBlack], by norm_num [outerArc, gluingBlack]⟩

/-- The left image of the bimodule is the algebra of the two arcs. -/
theorem mem_leftImage_annulusBimodule (z : C.space →L[ℂ] C.space) :
    z ∈ C.twoArcs innerArc outerArc separated_innerArc_outerArc.left_length
        separated_innerArc_outerArc.right_length ↔
      z ∈ (annulusBimodule hs hA C).leftImage := by
  refine (C.mem_twoArcs_iff_exists_pairRep hA separated_innerArc_outerArc
    (R := tensorAlg (A.alg innerArc) (A.alg outerArc))
    (NormalStarAlgHom.id (A.alg innerArc).alg) (NormalStarAlgHom.id (A.alg outerArc).alg)
    (NormalStarAlgHom.id (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg))
    Function.surjective_id Function.surjective_id Function.bijective_id
    z).trans ?_
  exact IsNormalMap.mem_range.symm

/-- The commutant of its right action is that of the two gluing arcs. -/
theorem mem_rightCommutant_annulusBimodule (h₂ : (5 / 3 : ℝ) - 1 / 3 < 4)
    (h₄ : -1 / 3 + 4 - (7 / 3 : ℝ) < 4) (z : C.space →L[ℂ] C.space) :
    z ∈ (C.twoArcs ⟨1 / 3, 5 / 3, by norm_num⟩ ⟨7 / 3, -1 / 3 + 4, by norm_num⟩ h₂ h₄).commutant ↔
      z ∈ (annulusBimodule hs hA C).rightCommutant := by
  have h := isBlack_gluingBlack.separated
  have e : C.algebra ⟨7 / 3, -1 / 3 + 4, by norm_num⟩ h₄ =
      C.algebra gluingBlack.reverse h.left_length :=
    C.algebra_translate h.left_length h₄ (by norm_num [gluingBlack, Interval.reverse])
      (by norm_num [gluingBlack, Interval.reverse])
  have harcs : C.twoArcs ⟨1 / 3, 5 / 3, by norm_num⟩ ⟨7 / 3, -1 / 3 + 4, by norm_num⟩ h₂ h₄ =
      C.twoArcs gluingBlack.reverse gluingBlack h.left_length h.right_length := by
    rw [C.twoArcs_comm h.left_length h.right_length]
    exact congrArg generated (congrArg (fun R : VonNeumannAlgebra C.space =>
      (C.algebra gluingBlack h.right_length : Set (C.space →L[ℂ] C.space)) ∪
        (R : Set (C.space →L[ℂ] C.space))) e)
  have hrange : ∀ g : C.space →L[ℂ] C.space,
      g ∈ C.twoArcs gluingBlack.reverse gluingBlack h.left_length h.right_length ↔
        ∃ y, ((annulusBimodule hs hA C).right y).unop = g := fun g => by
    refine (C.mem_twoArcs_iff_exists_pairRep hA h
      (NormalStarAlgHom.id (A.alg gluingBlack.reverse).alg)
      (NormalStarAlgHom.id (A.alg gluingBlack).alg) (τ.swap.iso gluingBlack)
      Function.surjective_id Function.surjective_id (τ.swap.bijective _) g).trans
      ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, hy⟩ => ⟨T.map toGluingBlack y, hy⟩⟩
    obtain ⟨y, rfl⟩ := map_toGluingBlack_surjective T w
    exact ⟨y, hw⟩
  rw [harcs]
  refine mem_commutant_iff.trans (Iff.trans ?_ Bimodule.mem_rightCommutant.symm)
  refine ⟨fun h y => (h _ ((hrange _).2 ⟨y, rfl⟩)).symm, fun h g hg => ?_⟩
  obtain ⟨y, rfl⟩ := (hrange g).1 hg
  exact (h y).symm

end IsCoevaluation

namespace IsEvaluation

variable {r : BicolouredNet T trivial} {s : BicolouredNet trivial T} (hr : IsEvaluation τ r)
  (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal) {C : CircleRep A}

/-- **The conjugate of the bimodule is the vacuum circle of the evaluation**: the gluing interval
acts from the left as in a horizontal fusion. -/
theorem conjugate_annulusBimodule_left (j : C.space ≃ₗᵢ⋆[ℂ] C.space) (hj : ∀ v, j (j v) = v)
    (hjr : ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
      (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = -t) → ∀ x,
        transpose j (C.act J hJ x) = C.act J' hJ' (A.map f x))
    (n : (T.alg gluingInterval).Elements) :
    ((IsCoevaluation.annulusBimodule hs hA C).conjugate j hj).left n =
      (vacuumSector hr hA C).secondBimodule.left n := by
  have hb := isBlack_gluingBlack.separated
  have hw := isWhite_gluingWhite.separated
  refine rep_ext_of_tensor (τ.iso gluingInterval) (τ.bijective _)
    (((IsCoevaluation.annulusBimodule hs hA C).conjugate j hj).left_normal)
    ((vacuumSector hr hA C).secondBimodule.left_normal) (fun z x hz => ?_) (fun z y hz => ?_) n
  · obtain rfl : z = τ.first _ x := (τ.bijective _).1 (hz.trans (τ.iso_first _ x).symm)
    show transpose j (IsCoevaluation.blackAct τ.swap hA C gluingBlack isBlack_gluingBlack
      (T.map toGluingBlack (τ.first _ x))) =
        whiteAct τ hA C gluingWhite isWhite_gluingWhite (T.map toGluingWhite (τ.first _ x))
    rw [τ.map_first, τ.map_first, ← τ.swap_second]
    refine ((congrArg (transpose j) (C.tensorAct_second hA τ.swap hb _ _ _)).trans ?_).trans
      (C.tensorAct_first hA τ hw _ _ _).symm
    let f : Interval.Emb gluingBlack gluingWhite := Interval.Emb.reflect 0
      (by norm_num [gluingBlack, gluingWhite]) (by norm_num [gluingBlack, gluingWhite])
    refine (hjr hb.right_length hw.left_length f (fun t => zero_sub (t : ℝ)) _).trans ?_
    refine (congrArg (C.act _ _) (A.map_comp _ _ x).symm).trans ?_
    refine C.act_map_eq _ _ _ _ (fun t => ?_) x
    show 0 - (1 - (t : ℝ)) = t + -1
    ring
  · obtain rfl : z = τ.second _ y := (τ.bijective _).1 (hz.trans (τ.iso_second _ y).symm)
    show transpose j (IsCoevaluation.blackAct τ.swap hA C gluingBlack isBlack_gluingBlack
      (T.map toGluingBlack (τ.second _ y))) =
        whiteAct τ hA C gluingWhite isWhite_gluingWhite (T.map toGluingWhite (τ.second _ y))
    rw [τ.map_second, τ.map_second, ← τ.swap_first]
    refine ((congrArg (transpose j) (C.tensorAct_first hA τ.swap hb _ _ _)).trans ?_).trans
      (C.tensorAct_second hA τ hw _ _ _).symm
    let f : Interval.Emb gluingBlack.reverse gluingWhite.reverse := Interval.Emb.reflect 0
      (by norm_num [gluingBlack, gluingWhite, Interval.reverse])
      (by norm_num [gluingBlack, gluingWhite, Interval.reverse])
    refine (hjr hb.left_length hw.right_length f (fun t => zero_sub (t : ℝ)) _).trans ?_
    refine (congrArg (C.act _ _) (A.map_comp _ _ y).symm).trans ?_
    refine C.act_map_eq _ _ _ _ (fun t => ?_) y
    show 0 - -(1 - -(t : ℝ)) = -(-(t : ℝ) + -1)
    ring

include hr in
/-- **The annulus as an adjunction.** The bimodule of the two arcs has as an adjoint the vacuum
circle of the evaluation, the arcs acting from the right through their reflections; the right
action kills no more than the left one. -/
theorem exists_annulusAdjunction (hC : C.IsVacuum) (hf : A.IsFinite)
    (S : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg))
    (Tn : StandardForm (T.alg gluingInterval).alg) :
    ∃ (Y : Bimodule (T.alg gluingInterval).alg
        (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg))
      (W : Y.space ≃ₗᵢ[ℂ] C.space),
      Nonempty (Bimodule.Adjunction S Tn (IsCoevaluation.annulusBimodule hs hA C) Y) ∧
      (∀ n v, W (Y.left n v) = (vacuumSector hr hA C).secondBimodule.left n (W v)) ∧
      (∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
        C.act innerArc separated_innerArc_outerArc.left_length
          (A.map innerArcReflect x) (W v)) ∧
      (∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
        C.act outerArc separated_innerArc_outerArc.right_length
          (A.map outerArcReflect x) (W v)) ∧
      ∀ c, (Y.right c).unop = 0 → (IsCoevaluation.annulusBimodule hs hA C).left c = 0 := by
  obtain ⟨j, hj, hjr⟩ := hC.exists_reflection hA
  set X := IsCoevaluation.annulusBimodule hs hA C
  have hi := separated_innerArc_outerArc.left_length
  have ho := separated_innerArc_outerArc.right_length
  have := hA.separable innerArc
  have := hA.separable outerArc
  have : TopologicalSpace.SeparableSpace
      (HilbertTensor (A.alg innerArc).space (A.alg outerArc).space) :=
    HilbertTensor.separableSpace
  have hX := hC.nonempty_adjunction_fourArcs hA hf (a := -1 / 3) (b := 1 / 3) (c := 5 / 3)
    (d := 7 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi (by norm_num) ho
    (by norm_num) S Tn X (LinearIsometryEquiv.refl ℂ C.space)
    (fun z => IsCoevaluation.mem_leftImage_annulusBimodule hs hA C z)
    (fun z => IsCoevaluation.mem_rightCommutant_annulusBimodule hs hA C (by norm_num)
      (by norm_num) z) j hj
  refine ⟨X.conjugate j hj, LinearIsometryEquiv.refl ℂ C.space, hX, fun n v => ?_,
    fun x v => ?_, fun x v => ?_, fun c hc => ?_⟩
  · exact DFunLike.congr_fun (conjugate_annulusBimodule_left hr hs hA j hj hjr n) v
  · refine DFunLike.congr_fun (?_ : transpose j (X.left (leftFactor _ x)) =
      C.act innerArc hi (A.map innerArcReflect x)) v
    rw [show X.left (leftFactor _ x) = C.act innerArc hi x from
      C.pairRep_left hA separated_innerArc_outerArc _ _ x]
    exact hjr hi hi innerArcReflect (fun t => zero_sub (t : ℝ)) x
  · refine DFunLike.congr_fun (?_ : transpose j (X.left (rightFactor _ x)) =
      C.act outerArc ho (A.map outerArcReflect x)) v
    rw [show X.left (rightFactor _ x) = C.act outerArc ho x from
      C.pairRep_right hA separated_innerArc_outerArc _ _ x]
    let f : Interval.Emb outerArc outerArc.reverse := Interval.Emb.reflect 0
      (by norm_num [outerArc, Interval.reverse]) (by norm_num [outerArc, Interval.reverse])
    have hl : outerArc.reverse.hi - outerArc.reverse.lo < 4 := by
      norm_num [outerArc, Interval.reverse]
    refine (hjr ho hl f (fun t => zero_sub (t : ℝ)) x).trans ?_
    refine (C.act_map_eq_add_four hl ho f outerArcReflect (fun t => ?_) x).symm
    show 4 - (t : ℝ) = 0 - t + 4
    ring
  · have hc' : transpose j (X.left c) = 0 := hc
    exact (transpose_transpose hj (X.left c)).symm.trans (by rw [hc', map_zero]; rfl)

end IsEvaluation

end Net

end ConformalNet
