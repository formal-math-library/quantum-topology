import Canon.Lemmas.DerivedGeometry.QCohFibration.FamilyLocalization

/-!
# The fibres of the family of the categories of sheaves

The family of the categories `QCoh (G c)` is `QCoh (G c)` over each object `c`, and its coCartesian
edges over a map are given by pullback.  Functors to it that keep coCartesian edges are families of
modules.

## Main results

* `DerivedGeometry.QCohFibration.isPullback_inclusion`: the fibres.
* `DerivedGeometry.QCohFibration.isCoCartesianEdge_mk_iff`: the coCartesian edges.
* `DerivedGeometry.QCohFibration.exists_isFamilyOver_iff`: functors to the family.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.QCohFibration

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  (G : C ⥤ Prestack k)

/-- Pointed finite sets over one object of `C`. -/
abbrev atObject (c : C) : NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) :=
  lift (SSet.const (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj (op c)))) (𝟙 _) ≫ toPairs C

/-- **The family is `QCoh (G c)` over the object `c`.** -/
theorem isPullback_inclusion (c : C) :
    IsPullback (inclusion G c) (qcohProj (G.obj c)) (proj G ≫ toPairs C) (atObject c) := by
  have := mono_inclusion (G := G) c
  have hw : inclusion G c ≫ proj G ≫ toPairs C = qcohProj (G.obj c) ≫ atObject c := rfl
  have hj : Mono (atObject.{u} (C := C) c) := by
    have : Mono (lift (SSet.const (nerveEquiv.symm (AsSmall.up.{u, u + 1, u + 1}.obj (op c))))
      (𝟙 _) : NFin.{u + 1} ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1}) :=
        mono_of_mono_fac (lift_snd _ _)
    exact mono_comp _ _
  have key (s : Limits.PullbackCone (proj G ≫ toPairs C) (atObject c)) :
      ∃ l, l ≫ inclusion G c = s.fst := by
    have h : s.fst ≫ proj G = s.snd ≫ lift (SSet.const (nerveEquiv.symm
        (AsSmall.up.{u, u + 1, u + 1}.obj (op c)))) (𝟙 _) :=
      (cancel_mono (toPairs C)).1 (by simpa only [Category.assoc] using s.condition)
    refine Monadicity.exists_eq_comp_valueIncl (F := diagram G)
      (X := AsSmall.up.{u, u + 1, u + 1}.obj (op c)) s.fst ?_
    have h₁ := congrArg (· ≫ fst _ _) h
    simp only [Category.assoc, lift_fst] at h₁
    exact h₁.trans (SSet.comp_const _ _)
  refine ⟨⟨hw⟩, ⟨Limits.PullbackCone.IsLimit.mk hw (fun s => (key s).choose)
    (fun s => (key s).choose_spec) (fun s => ?_) fun s m h _ =>
      (cancel_mono (inclusion G c)).1 (h.trans (key s).choose_spec.symm)⟩⟩
  rw [← cancel_mono (atObject c), Category.assoc, ← hw, ← Category.assoc, (key s).choose_spec]
  exact s.condition

/-- An edge of a relative nerve, given by a vertex and an edge out of its image, is coCartesian
exactly when this edge is. -/
theorem isCoCartesianEdge_overProj_mk_iff {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {S : SSet.{u}} (ε : F ⟶ (Functor.const I).obj S)
    (hF : ∀ {i j : I} (f : i ⟶ j) (e : (F.obj i) _⦋1⦌),
      IsCoCartesianEdge (ε.app i) e → IsCoCartesianEdge (ε.app j) ((F.map f).app _ e)) {i j : I}
    (g : i ⟶ j) (x : (F.obj i) _⦋0⦌) (v : (F.obj j) _⦋1⦌)
    (h : (F.obj j).δ 1 v = (F.map g).app _ x) :
    IsCoCartesianEdge (RelativeNerve.overProj ε) (Published3.RelativeNerveEdge.mk g x v h) ↔
      IsCoCartesianEdge (ε.app j) v :=
  (RelativeNerve.isCoCartesianEdge_overProj_iff ε hF _).trans (iff_of_eq (congrArg
    (IsCoCartesianEdge (ε.app j)) (Published3.RelativeNerveEdge.family_id_mk g x v h)))

/-- The same edges are coCartesian over pairs of chains and over chains of pairs. -/
theorem isCoCartesianEdge_comp_toPairs_iff (e : (total G) _⦋1⦌) :
    IsCoCartesianEdge (proj G ≫ toPairs C) e ↔ IsCoCartesianEdge (proj G) e :=
  ⟨IsCoCartesianEdge.of_isPullback (t := 𝟙 _) (g := toPairs C)
    (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩), Monadicity.isCoCartesianEdge_comp_iso _⟩

/-- **An edge over `f` from `M`, given by an edge out of the pullback of `M`, is coCartesian exactly
when this edge is.** -/
theorem isCoCartesianEdge_mk_iff {c c' : C} (f : c' ⟶ c)
    (M : (QCohTensor (G.obj c) : SSet.{u + 1}) _⦋0⦌)
    (v : (QCohTensor (G.obj c') : SSet.{u + 1}) _⦋1⦌)
    (hv : (QCohTensor (G.obj c') : SSet.{u + 1}).δ 1 v = (pullback (G.map f)).app _ M) :
    IsCoCartesianEdge (proj G ≫ toPairs C) (Published3.RelativeNerveEdge.mk (F := diagram G)
        (AsSmall.up.{u, u + 1, u + 1}.map f.op) M v
          (hv.trans (diagram_map_app G f.op rfl M).symm)) ↔
      IsCoCartesianEdge (qcohProj (G.obj c')) v :=
  (isCoCartesianEdge_comp_toPairs_iff G _).trans
    (isCoCartesianEdge_overProj_mk_iff (F := diagram G) (diagramProj G)
      (isCoCartesianEdge_diagram_map G) (AsSmall.up.{u, u + 1, u + 1}.map f.op) M v
        (hv.trans (diagram_map_app G f.op rfl M).symm))

variable {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G}

/-- **Families of modules that restrict to functors on the fibres are functors to this family.** -/
theorem exists_isFamilyOver_iff
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)} :
    (∃ φ, IsFamilyOver pr G φ Λ) ↔ ∃ Φ : nerve T ⟶ total G, Φ ≫ proj G ≫ toPairs C = nerveMap pr ∧
      (∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
        IsCoCartesianEdge (proj G ≫ toPairs C) (Φ.app _ (ComposableArrows.mk₁ f))) ∧
      ∀ c, Λ c ≫ inclusion G c = (operatorFibre pr c).ι ≫ Φ := by
  obtain ⟨e, he⟩ := exists_equiv_functors pr G
  constructor
  · rintro ⟨φ, h⟩
    let p : Families pr G := ⟨(φ, Λ), h⟩
    exact ⟨(e p).1, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toPairs C) (e p).2.1).trans (lift_toPairs pr)),
      fun f hf => (isCoCartesianEdge_comp_toPairs_iff G _).2 ((e p).2.2 f hf),
      fun c => ((he p).1 c).symm⟩
  · rintro ⟨Φ, h₁, h₂, h₃⟩
    have hL : Φ ≫ proj G = lift (smallBase pr) (operatorToNFin pr) :=
      (cancel_mono (toPairs C)).1
        ((Category.assoc _ _ _).trans (h₁.trans (lift_toPairs pr).symm))
    let L : CoCartesianFunctors pr G :=
      ⟨Φ, hL, fun f hf => (isCoCartesianEdge_comp_toPairs_iff G _).1 (h₂ f hf)⟩
    obtain ⟨p, hp⟩ := e.surjective L
    have hΛ : p.1.2 = Λ := funext fun c => by
      have := mono_inclusion (G := G) c
      refine (cancel_mono (inclusion G c)).1 ?_
      rw [← (he p).1 c, hp, h₃]
    exact ⟨p.1.1, hΛ ▸ p.2⟩

end DerivedGeometry.QCohFibration

end
