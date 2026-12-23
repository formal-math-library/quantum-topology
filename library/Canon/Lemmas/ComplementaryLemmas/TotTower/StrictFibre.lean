/-
The strict fibre of a fibration of based spaces has the homotopy groups of the homotopy fibre.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.PointedTower
import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre

/-!
# Strict fibres of based maps

For a map of based spaces that is a Serre fibration, the points over the base point have the same
homotopy groups as the homotopy fibre.

## Main definitions

* `ComplementaryLemmas.basedFibre`: the homotopy fibre of a based map.
* `ComplementaryLemmas.strictFibre`: the points over the base point.

## Main results

* `ComplementaryLemmas.strictToFibre_bijective`: they have the same homotopy groups, for a fibration.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas

variable {E B : PointedTop.{u}} (p : E ⟶ B)

/-- The homotopy fibre of a based map `p : E → B`: a point of `E` with a path in `B` from its image
to the base point. -/
abbrev basedFibre : PointedTop.{u} :=
  ⟨p.1.MappingFiber B.base, ContinuousMap.MappingFiber.base p.1 p.2⟩

/-- The strict fibre of a based map `p : E → B`: the points of `E` over the base point. -/
abbrev strictFibre : PointedTop.{u} := ⟨{e : E // p.1 e = B.base}, ⟨E.base, p.2⟩⟩

/-- The points over the base point, with constant paths, as points of the homotopy fibre. -/
def strictToFibre : strictFibre p ⟶ basedFibre p :=
  ⟨⟨fun e => ⟨(e.1, ContinuousMap.const I B.base), e.2.symm, rfl⟩,
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _⟩, rfl⟩

/-- The part of a path of the homotopy fibre after the time `t`, preceded by a rest at the point at
time `t`. -/
def restPath : C(I × basedFibre p, C(I, B)) :=
  ContinuousMap.curry ⟨fun x => x.1.2.1.2 (max x.2 x.1.1), continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.max (continuous_fst.comp continuous_fst)))⟩

variable {p} {n : ℕ}

/-- Every cube of the homotopy fibre of a fibration can be moved into the strict fibre. -/
theorem strictToFibre_surjective (hp : IsSerreFibration p.1) (n : ℕ) :
    Function.Surjective (basedHomotopyMap (strictToFibre p) n) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ γ =>
    have hγ (b : Cube.boundary (Fin n)) : γ b = (basedFibre p).base := γ.2 b b.2
    obtain ⟨G, hG0, hGb, hpG⟩ := exists_lift_rel hp n
      ((ContinuousMap.MappingFiber.proj p.1).comp γ.1) (ContinuousMap.const _ E.base)
      ⟨fun q => (γ q.1).1.2 q.2, continuous_eval.comp ((continuous_snd.comp
        (continuous_subtype_val.comp (γ.1.continuous.comp continuous_fst))).prodMk continuous_snd)⟩
      (fun b => (congrArg (ContinuousMap.MappingFiber.proj p.1) (hγ b)).symm)
      (fun c => (γ c).2.1) (fun b t => by
        refine (congrArg (fun z : basedFibre p => z.1.2 t) (hγ b)).trans ?_
        exact p.2.symm)
    have hG (c : I^(Fin n)) (t : I) : p.1 (G (c, t)) = (γ c).1.2 t := DFunLike.congr_fun hpG (c, t)
    refine ⟨Quotient.mk' ⟨⟨fun c => ⟨G (c, 1), (hG c 1).trans (γ c).2.2⟩, by fun_prop⟩,
      fun c hc => Subtype.ext (hGb ⟨c, hc⟩ 1)⟩, Quotient.sound (GenLoop.Homotopic.symm ⟨{
        toFun q := ⟨(G (q.2, q.1), restPath p (q.1, γ q.2)), by
          refine Eq.trans ?_ (hG q.2 q.1).symm
          exact congrArg (γ q.2).1.2 (max_eq_right q.1.2.1), by
          refine Eq.trans ?_ (γ q.2).2.2
          exact congrArg (γ q.2).1.2 (max_eq_left q.1.2.2)⟩
        continuous_toFun := Continuous.subtype_mk ((G.continuous.comp
          (continuous_snd.prodMk continuous_fst)).prodMk ((restPath p).continuous.comp
            (continuous_fst.prodMk (γ.1.continuous.comp continuous_snd)))) _
        map_zero_left c := ContinuousMap.MappingFiber.ext (hG0 c) fun r =>
          congrArg (γ c).1.2 (max_eq_left r.2.1)
        map_one_left c := ContinuousMap.MappingFiber.ext rfl fun r =>
          (congrArg (γ c).1.2 (max_eq_right r.2.2)).trans (γ c).2.2
        prop' t c hc := by
          refine ContinuousMap.MappingFiber.ext ?_ fun r => ?_
          · exact (hGb ⟨c, hc⟩ t).trans (congrArg (ContinuousMap.MappingFiber.proj p.1)
              (hγ ⟨c, hc⟩)).symm
          · have e : γ c = (basedFibre p).base := hγ ⟨c, hc⟩
            exact (congrArg (fun z : basedFibre p => z.1.2 (max r t)) e).trans
              (congrArg (fun z : basedFibre p => z.1.2 r) e).symm }⟩)⟩

/-- Cubes of the strict fibre of a fibration that are homotopic in the homotopy fibre are homotopic
in the strict fibre. -/
theorem strictToFibre_injective (hp : IsSerreFibration p.1) (n : ℕ) :
    Function.Injective (basedHomotopyMap (strictToFibre p) n) := by
  intro x y h
  induction x, y using Quotient.inductionOn₂ with
  | _ δ δ' =>
    obtain ⟨L⟩ := Quotient.exact h
    let Λ (x : I^(Fin (n + 1))) : basedFibre p := L (x 0, cubeTail x)
    have hΛ : Continuous Λ :=
      L.continuous.comp ((continuous_apply 0).prodMk (continuous_cubeTail n))
    have hb (x : I^(Fin (n + 1))) (hx : x ∈ Cube.boundary (Fin (n + 1))) :
        ∃ e : strictFibre p, Λ x = (strictToFibre p).1 e := by
      rcases (mem_boundary_succ_iff x).1 hx with (h | h) | h
      · exact ⟨δ (cubeTail x), (congrArg (fun t => L (t, cubeTail x)) h).trans (L.apply_zero _)⟩
      · exact ⟨δ' (cubeTail x), (congrArg (fun t => L (t, cubeTail x)) h).trans (L.apply_one _)⟩
      · exact ⟨δ (cubeTail x), L.eq_fst _ h⟩
    obtain ⟨G, hG0, hGb, hpG⟩ := exists_lift_rel hp (n + 1)
      ⟨fun x => (Λ x).1.1, continuous_fst.comp (continuous_subtype_val.comp hΛ)⟩
      ⟨fun q => (Λ q.1).1.1, continuous_fst.comp (continuous_subtype_val.comp
        (hΛ.comp (continuous_subtype_val.comp continuous_fst)))⟩
      ⟨fun q => (Λ q.1).1.2 q.2, continuous_eval.comp ((continuous_snd.comp
        (continuous_subtype_val.comp (hΛ.comp continuous_fst))).prodMk continuous_snd)⟩
      (fun _ => rfl) (fun x => (Λ x).2.1) (fun b t => by
        obtain ⟨e, he⟩ := hb b b.2
        refine (congrArg (fun z : basedFibre p => z.1.2 t) he).trans ?_
        exact e.2.symm.trans (congrArg (fun z : basedFibre p => p.1 z.1.1) he).symm)
    have hG (x : I^(Fin (n + 1))) (t : I) : p.1 (G (x, t)) = (Λ x).1.2 t :=
      DFunLike.congr_fun hpG (x, t)
    refine Quotient.sound ⟨{
      toFun q := ⟨G (cubeCons q.1 q.2, 1), (hG _ 1).trans (Λ _).2.2⟩
      continuous_toFun := Continuous.subtype_mk (G.continuous.comp
        ((continuous_cubeCons n).prodMk continuous_const)) _
      map_zero_left c := Subtype.ext ((hGb ⟨cubeCons 0 c, (mem_boundary_succ_iff _).2
        (Or.inl (Or.inl rfl))⟩ 1).trans (congrArg (fun z : basedFibre p => z.1.1) (L.apply_zero c)))
      map_one_left c := Subtype.ext ((hGb ⟨cubeCons 1 c, (mem_boundary_succ_iff _).2
        (Or.inl (Or.inr rfl))⟩ 1).trans (congrArg (fun z : basedFibre p => z.1.1) (L.apply_one c)))
      prop' t c hc := Subtype.ext ((hGb ⟨cubeCons t c, (mem_boundary_succ_iff _).2
        (Or.inr hc)⟩ 1).trans (congrArg (fun z : basedFibre p => z.1.1) (L.eq_fst t hc))) }⟩

/-- The strict fibre of a fibration has the homotopy groups of the homotopy fibre. -/
theorem strictToFibre_bijective (hp : IsSerreFibration p.1) (n : ℕ) :
    Function.Bijective (basedHomotopyMap (strictToFibre p) n) :=
  ⟨strictToFibre_injective hp n, strictToFibre_surjective hp n⟩

end ComplementaryLemmas
