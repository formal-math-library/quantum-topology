import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Constant
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.DerivedGeometry.KilledTwoPoints
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.StableSections.ZeroDetection

/-!
# The pullback of D-modules from the point needs a connected space

A transformation between constant maps on a space with two parts can be an identity on one part and
zero on the other.  So constant maps are fully faithful only for a connected space.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.bitOf_eq_of_isFullyFaithful`: the space is connected.
* `ComplementaryLemmas.ContractiblePrestack.not_isFullyFaithful_of_isEmpty`,
  `ComplementaryLemmas.ContractiblePrestack.not_isFullyFaithful_twoPoints`: the pullback of D-modules from
  the point is not fully faithful for a prestack without points and for two points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack FurtherTheory.IntegralKernel
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- The constant map at an object. -/
theorem constFunctor_app_vertex {K D : SSet.{u}} (x : D _⦋0⦌) :
    (constFunctor K D).app _ x = MapEdge.mapVertex (SSet.const x) := by
  have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj D =>
    φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (const_comp_constFunctor (K := Δ[0]) (L := K) x)
  simp only [SSet.const_comp, SSet.const_app_vertex] at h
  exact h

/-- If constant maps are fully faithful, a transformation between constant maps has the same class
at all vertices. -/
theorem homMk_eq_of_isFullyFaithful {K D : SSet.{u}} [Quasicategory D]
    (h : InfinityCat.IsFullyFaithful (constFunctor K D)) {x y : D _⦋0⦌} (E : K ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ E = SSet.const x) (h₁ : ι₁ ≫ E = SSet.const y) {a b : K _⦋0⦌} {e f : Edge x y}
    (ha : SSet.yonedaEquiv (lift (SSet.const a) (𝟙 _) ≫ E) = e.edge)
    (hb : SSet.yonedaEquiv (lift (SSet.const b) (𝟙 _) ≫ E) = f.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated := by
  let E' := MapEdge.mapEdge E h₀ h₁
  let E'' : Edge ((constFunctor K D).app _ x) ((constFunctor K D).app _ y) :=
    Edge.mk E'.edge (E'.src_eq.trans (constFunctor_app_vertex x).symm)
      (E'.tgt_eq.trans (constFunctor_app_vertex y).symm)
  obtain ⟨d, hd⟩ :=
    exists_homMk_map_eq_of_isFullyFaithful ((isFullyFaithful_iff_infinityCat _).2 h) E''
  have key : ∀ (c : K _⦋0⦌) (g : Edge x y),
      SSet.yonedaEquiv (lift (SSet.const c) (𝟙 _) ≫ E) = g.edge →
      Truncated.HomotopyCategory.homMk d.toTruncated =
        Truncated.HomotopyCategory.homMk g.toTruncated := fun c g hg => by
    have hv : constFunctor K D ≫ evalAt D c = 𝟙 D := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
    have hE := comp_evalAt (SSet.yonedaEquiv.symm (TwoCells.funSimplex E)) c
    rw [uncurry_yonedaEquiv_symm_funSimplex] at hE
    exact CoherentNerve.homMk_congr_of_edge_eq (a := (d.map (constFunctor K D)).map (evalAt D c))
      (b := E''.map (evalAt D c)) (congrArg (fun φ : D ⟶ D => φ.app _ d.edge) hv)
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hE).trans hg))
      (congrArg (fun φ : D ⟶ D => φ.app _ x) hv) (congrArg (fun φ : D ⟶ D => φ.app _ y) hv)
      (congrArg (Truncated.mapHomotopyCategory ((truncation 2).map (evalAt D c))).map hd)
  exact (key a e ha).symm.trans (key b f hb)

variable {K D : SSet.{u + 1}}

/-- The transformation that is one of two edges on the two parts of a space. -/
def onParts (c : K ⟶ bits) (f : Bool → (Δ[1] ⟶ D)) : K ⊗ Δ[1] ⟶ D where
  app n := ↾fun z => (f (bitOf (c.app n z.1))).app n z.2
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (f (bitOf (c.app m (K.map φ z.1)))).app m _ = _
    rw [NatTrans.naturality_apply c, bitOf_map]
    exact NatTrans.naturality_apply (f _) φ z.2

/-- **If constant maps are fully faithful, the space is connected**, unless all objects are zero. -/
theorem bitOf_eq_of_isFullyFaithful [Quasicategory D]
    (h : InfinityCat.IsFullyFaithful (constFunctor K D)) {z v : D _⦋0⦌} (hz : IsZeroVertex D z)
    (hv : ¬ IsZeroVertex D v) (c : K ⟶ bits) (a b : K _⦋0⦌) :
    bitOf (c.app _ a) = bitOf (c.app _ b) := by
  by_contra hab
  have hz' := isZero_hoObj hz
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := D) (x := v) (y := v) (hz'.from_ _ ≫ hz'.to_ _)
  let f : Bool → Edge v v := fun i => if i = bitOf (c.app _ a) then e else Edge.id v
  have hc : ∀ y : K _⦋0⦌, lift (SSet.const y) (𝟙 _) ≫
      onParts c (fun i => SSet.yonedaEquiv.symm (f i).edge) =
        SSet.yonedaEquiv.symm (f (bitOf (c.app _ y))).edge := fun y => by
    ext n x
    refine congrArg (fun i => (SSet.yonedaEquiv.symm (f i).edge).app n x) ?_
    exact (congrArg bitOf (NatTrans.naturality_apply c _ y)).trans (bitOf_map _ _)
  have hf := homMk_eq_of_isFullyFaithful h (onParts c fun i => SSet.yonedaEquiv.symm (f i).edge)
    (x := v) (y := v) (a := a) (b := b) (e := f (bitOf (c.app _ a))) (f := f (bitOf (c.app _ b)))
    ?_ ?_ ((congrArg SSet.yonedaEquiv (hc a)).trans (Equiv.apply_symm_apply _ _))
    ((congrArg SSet.yonedaEquiv (hc b)).trans (Equiv.apply_symm_apply _ _))
  · simp only [f, if_pos, if_neg (Ne.symm hab)] at hf
    refine hv (isZeroVertex_of_iso (i := ⟨hz'.to_ _, hz'.from_ _, hz'.eq_of_src _ _, ?_⟩) hz)
    exact he.symm.trans (hf.trans (Truncated.HomotopyCategory.homMk_id _))
  · ext n x
    have h₀ := congrArg (fun φ : K ⟶ D => φ.app n x) ((SSet.const_comp (X := K) _ _).trans
      (congrArg SSet.const (Edge.yonedaEquiv_symm_app_zero (f (bitOf (c.app n x))))))
    exact h₀
  · ext n x
    have h₁ := congrArg (fun φ : K ⟶ D => φ.app n x) ((SSet.const_comp (X := K) _ _).trans
      (congrArg SSet.const (Edge.yonedaEquiv_symm_app_one (f (bitOf (c.app n x))))))
    exact h₁

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k]

/-- **The pullback from the point to a prestack without points is not fully faithful.** -/
theorem not_isFullyFaithful_of_isEmpty {Y : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    ¬ InfinityCat.IsFullyFaithful (underlyingPullback (deRhamMap (toPoint Y))) := fun h => by
  have := quasicategory_qcoh (deRham (point k))
  have := quasicategory_qcoh (deRham Y)
  obtain ⟨M, hM⟩ := exists_not_isZeroVertex_dmod_point k
  exact hM (isZeroVertex_of_isFullyFaithful ((isFullyFaithful_iff_infinityCat _).2 h)
    exists_isZeroVertex_dmod_point (isZeroVertex_dmod_of_isEmpty hY _))

variable (k) in
/-- **The pullback from the point to two points is not fully faithful.** -/
theorem not_isFullyFaithful_twoPoints :
    ¬ InfinityCat.IsFullyFaithful (underlyingPullback (deRhamMap (toPoint (twoPoints k)))) :=
  fun h => by
  let : Groupoid.{u + 1} (Discrete (ULift.{u + 1} Bool)) := Groupoid.ofIsGroupoid
  have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} Bool))
  have := quasicategory_qcoh (deRham (point k))
  obtain ⟨z, hz⟩ := exists_isZeroVertex_dmod_point (k := k)
  obtain ⟨v, hv⟩ := exists_not_isZeroVertex_dmod_point k
  exact Bool.false_ne_true (bitOf_eq_of_isFullyFaithful (isFullyFaithful_constFunctor_dmod k bits h)
    hz hv (𝟙 _) (nerveEquiv.symm ⟨⟨false⟩⟩) (nerveEquiv.symm ⟨⟨true⟩⟩))

end ComplementaryLemmas.ContractiblePrestack

end
