/-
Classes carried into a set along a whisker.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.ModelLoops
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.Analysis.Convex.Contractible

/-!
# Classes carried into a set along a whisker

An element of the fundamental group is carried into `U` by a path `ω` when along `ω` it is the
class of a loop in `U`.  Such elements stay carried when `ω` goes on inside `U`, and are obtained
from free loops by the tracks of homotopies.  Carried into the image of a side of the finger model
at the corner, an element is a power of the image of that side's meridian.  Paths with lifts to a
convex set are homotopic.

## Main definitions and results

* `DiscEmbedding.IsCarried`.
* `DiscEmbedding.homotopic_of_lift`.
* `DiscEmbedding.IsCarried.mem_zpowers`.
-/

open Set Topology unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath circleClass)
open CategoryTheory

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {S U U' : Set M} {y P P' : S}

/-- Along `ω` the element `a` is the class of a loop in `U`. -/
def IsCarried (U : Set M) (ω : Path y P) (a : FundamentalGroup S y) : Prop :=
  ∃ ℓ : Path P P, (∀ t, (ℓ t : M) ∈ U) ∧
    fundamentalGroupMulEquivOfPath ω a = fromPath (Path.Homotopic.Quotient.mk ℓ)

namespace IsCarried

variable {ω ω' : Path y P} {a : FundamentalGroup S y}

/-- Only the homotopy class of the whisker matters. -/
theorem congr (h : IsCarried U ω a) (e : fundamentalGroupMulEquivOfPath ω' a =
    fundamentalGroupMulEquivOfPath ω a) : IsCarried U ω' a :=
  let ⟨ℓ, hℓ, he⟩ := h; ⟨ℓ, hℓ, e.trans he⟩

/-- Going on inside the set. -/
theorem trans (h : IsCarried U ω a) (p : Path P P') (hp : ∀ t, (p t : M) ∈ U) :
    IsCarried U (ω.trans p) a := by
  obtain ⟨ℓ, hℓ, he⟩ := h
  refine ⟨p.symm.trans (ℓ.trans p), fun t => ?_, ?_⟩
  · simp only [Path.trans_apply]
    split_ifs
    exacts [hp _, hℓ _, hp _]
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, he,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    rfl

end IsCarried

/-- From a free loop, along the track of a homotopy into the set. -/
theorem isCarried_of_homotopy {γ γ' : C(Circle, S)} {ω : Path y (γ 1)}
    {a : FundamentalGroup S y} (h : fundamentalGroupMulEquivOfPath ω a = circleClass γ)
    (F : γ.Homotopy γ') (hU : ∀ z, (γ' z : M) ∈ U) : IsCarried U (ω.trans (F.evalAt 1)) a := by
  refine ⟨FundamentalGroup.circleLoop γ', fun t => hU _, ?_⟩
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, h,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp]
  have key := FundamentalGroup.circleClass_comp_evalAt F
  show Groupoid.inv _ ≫ FundamentalGroup.toArrow (circleClass γ) ≫ _ = _
  rw [key, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
  rfl

/-- Paths with lifts to a convex set with the same ends are homotopic. -/
theorem homotopic_of_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hC : Convex ℝ C) (f : V → M) (hf : ContinuousOn f C) (hS : MapsTo f C S) {u v : V}
    (p q : Path u v) (hp : ∀ t, p t ∈ C) (hq : ∀ t, q t ∈ C) {A B : S} (p' q' : Path A B)
    (hp' : ∀ t, (p' t : M) = f (p t)) (hq' : ∀ t, (q' t : M) = f (q t)) : p'.Homotopic q' := by
  have hu : u ∈ C := p.source ▸ hp 0
  have hv : v ∈ C := p.target ▸ hp 1
  have : ContractibleSpace C := hC.contractibleSpace ⟨u, hu⟩
  have : SimplyConnectedSpace C := SimplyConnectedSpace.ofContractible C
  let F : C(C, S) := ⟨fun x => ⟨f x, hS x.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩
  let up : Path (⟨u, hu⟩ : C) ⟨v, hv⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let uq : Path (⟨u, hu⟩ : C) ⟨v, hv⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact Path.Homotopic.of_forall_eq (fun t => Subtype.ext (hp' t))
    (fun t => Subtype.ext (hq' t)) ((SimplyConnectedSpace.paths_homotopic up uq).map F)

/-- Lifts concatenate. -/
theorem lift_trans {V : Type*} [TopologicalSpace V] {f : V → M} {u v w : V} {A B C : S}
    {p : Path u v} {q : Path v w} {p' : Path A B} {q' : Path B C}
    (hp : ∀ t, (p' t : M) = f (p t)) (hq : ∀ t, (q' t : M) = f (q t)) (t : I) :
    ((p'.trans q') t : M) = f ((p.trans q) t) := by
  simp only [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- Lifts reverse. -/
theorem lift_symm {V : Type*} [TopologicalSpace V] {f : V → M} {u v : V} {A B : S}
    {p : Path u v} {p' : Path A B} (hp : ∀ t, (p' t : M) = f (p t)) (t : I) :
    (p'.symm t : M) = f (p.symm t) :=
  hp _

open SimplyConnectedFour.Finger in
/-- Carried into the image of a piece of the model at the base point of the piece, an element is a
power of the image of a generator of that piece. -/
theorem IsCarried.mem_zpowers {V : Type*} [TopologicalSpace V] {side : Set V} {c : side}
    {m : FundamentalGroup side c} (hgen : ∀ g, g ∈ Subgroup.zpowers m) {e : V → M}
    (he : IsEmbedding e) (f : C(side, S)) (hf : ∀ z, (f z : M) = e z) {ω : Path y (f c)}
    {a : FundamentalGroup S y} (h : IsCarried (e '' side) ω a) :
    fundamentalGroupMulEquivOfPath ω a ∈ Subgroup.zpowers (FundamentalGroup.map f c m) := by
  obtain ⟨ℓ, hℓ, he'⟩ := h
  choose z hzm hz using hℓ
  have hzc : Continuous z := he.continuous_iff.2
    ((continuous_subtype_val.comp ℓ.continuous).congr fun t => (hz t).symm)
  let ℓ' : Path c c :=
    { toFun := fun t => ⟨z t, hzm t⟩
      continuous_toFun := hzc.subtype_mk _
      source' := Subtype.ext (he.injective (by simp [hz, hf]))
      target' := Subtype.ext (he.injective (by simp [hz, hf])) }
  rw [he', show fromPath (Path.Homotopic.Quotient.mk ℓ) =
    FundamentalGroup.map f c (fromPath (Path.Homotopic.Quotient.mk ℓ')) from ?_,
    ← MonoidHom.map_zpowers]
  · exact Subgroup.mem_map_of_mem _ (hgen _)
  · refine Quotient.sound (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => ?_)
      (Path.Homotopic.refl ℓ))
    exact Subtype.ext ((hf ⟨z t, hzm t⟩).trans (hz t))

end DiscEmbedding
