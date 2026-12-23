import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Actions
import Canon.Topology.Knot.Khovanov.Functor.Bimodule

/-!
# Flat tangles have bimodules

The group `F(T)` of a flat tangle `T` with its grading and its two actions is a graded bimodule
over the arc rings, since it is isomorphic to the bimodule of a code of `T`.
-/

open CategoryTheory TangleB KhovanovArc LabelTensor
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- The code of a crossingless diagram with `L` circles. -/
def crossinglessCode (κ : TemperleyLiebB.Diagram (2 * n) (2 * m)) (L : ℕ) :
    PD (2 * n) (2 * m) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (κ.1 p)
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · exact congrArg Sum.inr (κ.2.1 p)
  edge_ne := by
    rintro (x | p)
    · exact x.1.elim0
    · exact fun h => κ.2.2.1 p (Sum.inr_injective h)
  oddOver c := c.elim0
  loops := L
  planar := PD.isPlanar_of_isDiagram κ.2

/-- Every flat tangle has a code. -/
theorem exists_isCode (T : FlatTangle m n) : ∃ κ, IsCode (crossinglessCode κ T.numCircles) κ T := by
  obtain ⟨κ, hκ⟩ := T.exists_draws
  exact ⟨κ, Fin.isEmpty', fun _ => rfl, hκ, rfl⟩

/-- The bimodule of a resolved code, over the arc rings. -/
def codeBimodule (D : PD (2 * n) (2 * m)) (s : D.State) : Khovanov.ArcBimodule m n where
  carrier := Generator D s → ℤ
  grading := supportedIn Generator.degree
  isInternal := isInternal_supportedIn _
  actLeft := (leftMul D s).comp toArc.symm.toLinearMap
  actRight := (rightMul D s).compl₂ toArc.symm.toLinearMap
  actLeft_mul x y v := by
    obtain ⟨x, rfl⟩ := toArc.surjective x
    obtain ⟨y, rfl⟩ := toArc.surjective y
    simp only [← Published.Links.ArcAlgebra.toArc_leftMul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (leftMul_leftMul D s x y v).symm
  actLeft_one v := by
    have h : toArc.symm (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) m) = unitVector m :=
      toArc.symm_apply_eq.2 Published.Links.ArcAlgebra.arcEquiv_one.symm
    show leftMul D s (toArc.symm _) v = v
    rw [h]
    exact leftMul_unitVector D s v
  actRight_mul v x y := by
    obtain ⟨x, rfl⟩ := toArc.surjective x
    obtain ⟨y, rfl⟩ := toArc.surjective y
    simp only [← Published.Links.ArcAlgebra.toArc_leftMul, LinearMap.compl₂_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (rightMul_rightMul D s v x y).symm
  actRight_one v := by
    have h : toArc.symm (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n) = unitVector n :=
      toArc.symm_apply_eq.2 Published.Links.ArcAlgebra.arcEquiv_one.symm
    show rightMul D s v (toArc.symm _) = v
    rw [h]
    exact rightMul_unitVector D s v
  act_comm x v y := leftMul_rightMul D s _ v _
  actLeft_mem i j x v hx hv := by
    obtain ⟨x, rfl⟩ := toArc.surjective x
    show leftMul D s (toArc.symm (toArc x)) v ∈ _
    rw [toArc.symm_apply_apply]
    exact bilinearOfCoeff_mem (κ := leftCoeff D s)
      (fun _ _ _ h => degree_of_leftCoeff_ne_zero D s h)
      ((Published.Links.ArcAlgebra.mem_arcRingGrading_iff x i).1 hx) hv
  actRight_mem i j v y hv hy := by
    obtain ⟨y, rfl⟩ := toArc.surjective y
    show rightMul D s v (toArc.symm (toArc y)) ∈ _
    rw [toArc.symm_apply_apply]
    exact bilinearOfCoeff_mem (κ := rightCoeff D s)
      (fun _ _ _ h => degree_of_rightCoeff_ne_zero D s h) hv
      ((Published.Links.ArcAlgebra.mem_arcRingGrading_iff y j).1 hy)

variable {D : PD (2 * n) (2 * m)} {κ : TemperleyLiebB.Diagram (2 * n) (2 * m)} {T : FlatTangle m n}
  {s : D.State}

/-- The identification of a flat tangle with its code respects the left action. -/
theorem toTangle_actLeft (h : IsCode D κ T) (x : Khovanov.ArcRing m) (v : Generator D s → ℤ) :
    toTangle h ((codeBimodule D s).actLeft x v) =
      Khovanov.DiagramBimodule.actLeft T x (toTangle h v) := by
  obtain ⟨x, rfl⟩ := toArc.surjective x
  rw [← toTangle_leftMul]
  show toTangle h (leftMul D s (toArc.symm (toArc x)) v) = _
  rw [toArc.symm_apply_apply]

/-- The identification of a flat tangle with its code respects the right action. -/
theorem toTangle_actRight (h : IsCode D κ T) (v : Generator D s → ℤ) (y : Khovanov.ArcRing n) :
    toTangle h ((codeBimodule D s).actRight v y) =
      Khovanov.DiagramBimodule.actRight T (toTangle h v) y := by
  obtain ⟨y, rfl⟩ := toArc.surjective y
  rw [← toTangle_rightMul]
  show toTangle h (rightMul D s v (toArc.symm (toArc y))) = _
  rw [toArc.symm_apply_apply]

/-- **`F(T)` is a graded bimodule**, for every flat tangle `T`. -/
theorem isArcBimodule (T : FlatTangle m n) : Khovanov.DiagramBimodule.IsArcBimodule T := by
  obtain ⟨κ, h⟩ := exists_isCode T
  let s : (crossinglessCode κ T.numCircles).State := fun k => k.elim0
  let e : (codeBimodule _ s).carrier ≃ₗ[ℤ] Khovanov.DiagramBimodule T := toTangle h
  have hl : ∀ x v, Khovanov.DiagramBimodule.actLeft T x (e v) =
      e ((codeBimodule _ s).actLeft x v) := fun x v => (toTangle_actLeft h x v).symm
  have hr : ∀ v y, Khovanov.DiagramBimodule.actRight T (e v) y =
      e ((codeBimodule _ s).actRight v y) := fun v y => (toTangle_actRight h v y).symm
  have hg : ∀ j v, e v ∈ Khovanov.DiagramBimodule.grading T j ↔ v ∈ (codeBimodule _ s).grading j :=
    fun j v => toTangle_mem_grading_iff h v j
  refine ⟨?_, fun x y v => ?_, fun v => ?_, fun v x y => ?_, fun v => ?_, fun x v y => ?_,
    fun i j x v hx hv => ?_, fun i j v y hv hy => ?_⟩
  · have h1 := (codeBimodule _ s).isInternal
    have h2 : Khovanov.DiagramBimodule.grading T =
        fun j => ((codeBimodule _ s).grading j).map e.toLinearMap := funext fun j => by
      ext v
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [hg]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ => e.injective hwv ▸ hw⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h1
    have h3 : iSupIndep fun j => ((codeBimodule _ s).grading j).map e.toLinearMap :=
      (iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e)).2 h1.1
    rw [h2]
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (R := ℤ)
      (M := Khovanov.DiagramBimodule T) _).2 ⟨h3, (Submodule.map_iSup _ _).symm.trans
        (by rw [h1.2, Submodule.map_top, LinearEquiv.range])⟩
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hl, hl, hl, (codeBimodule _ s).actLeft_mul]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hl, (codeBimodule _ s).actLeft_one]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hr, hr, hr, (codeBimodule _ s).actRight_mul]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hr, (codeBimodule _ s).actRight_one]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hr, hl, hl, hr, (codeBimodule _ s).act_comm]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hl, hg]
    exact (codeBimodule _ s).actLeft_mem i j x v hx ((hg j v).1 hv)
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hr, hg]
    exact (codeBimodule _ s).actRight_mem i j v y ((hg i v).1 hv) hy

/-- The bimodule `F(T)` of a flat tangle. -/
def flat (T : FlatTangle m n) : Khovanov.ArcBimodule m n :=
  Khovanov.DiagramBimodule.toArcBimodule T (isArcBimodule T)

/-- An isomorphism of bimodules from a bijection that respects the actions and the degrees. -/
def isoOfEquiv {M N : Khovanov.ArcBimodule m n} (e : M.carrier ≃ₗ[ℤ] N.carrier)
    (hl : ∀ x v, e (M.actLeft x v) = N.actLeft x (e v))
    (hr : ∀ v y, e (M.actRight v y) = N.actRight (e v) y)
    (hg : ∀ j v, e v ∈ N.grading j ↔ v ∈ M.grading j) : M ≅ N where
  hom := ⟨e.toLinearMap, hl, hr, fun j v => (hg j v).2⟩
  inv := ⟨e.symm.toLinearMap, fun x v => e.injective (by simp [hl]), fun v y =>
    e.injective (by simp [hr]), fun j v hv => (hg j _).1 (by simpa using hv)⟩
  hom_inv_id := Subtype.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext e.apply_symm_apply)

/-- The bimodule of a flat tangle is that of its code. -/
def flatIso (h : IsCode D κ T) : codeBimodule D s ≅ flat T :=
  isoOfEquiv (N := flat T) (toTangle h) (toTangle_actLeft h) (toTangle_actRight h)
    fun j v => toTangle_mem_grading_iff h v j

end ComplementaryLemmas.GeometricBimodule
