import Canon.Homfly.ClosedSkein
import Canon.Lemmas.SkeinStructure.AnnulusBridge.CurveClass

/-!
# Framed closed curves over a plane region

The proofs on the skein of the annulus use families of disjoint closed curves with nowhere tangent
fields in the thickening of a subset `F` of the plane, and their isotopy classes.  These families
are the official closed links `Homfly.ClosedLink F`, and their classes are those from which the
official skein `Homfly.ClosedSkein` is built.

## Main results

* `Published2.Links.Homfly.closedLinkEquiv`: the families are the closed links.
* `Published2.Links.Homfly.mk_closedLinkEquiv`: the official element of the skein given by such a
  family is that of its class.
-/

open Set Function SkeinStructure.BandBridge

namespace Published2.Links.Homfly

open _root_.Homfly

variable {F : Set ℂ} {n : ℕ} {γ f : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Closed curves with fields are disjoint framed curves over `F` in the sense of the proofs exactly
when they form a framed link over `F` in the official sense. -/
theorem isCurvesIn_iff : IsCurvesIn F γ f ↔ IsSurfaceTangle F ∅ ∅ (closedCurves γ f) := by
  refine ⟨IsCurvesIn.isSurfaceTangle, fun ⟨_, h, _, hi, _, _, hF, _⟩ => ⟨⟨fun j => (h j).1,
    fun j => (h j).2.1, fun j => (h j).2.2.1, fun j => (h j).2.2.2.1, fun i j s t hst => ?_,
    fun j t => ?_⟩, hF⟩⟩
  · have e j u : γ j (Int.fract u) = γ j u := by
      have hp : Periodic (γ j) 1 := (h j).2.2.1
      simpa using hp.sub_int_mul_eq (x := u) ⌊u⌋
    obtain ⟨hij, hf⟩ := hi i j _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((e i s).trans (hst.trans (e j t).symm))
    exact ⟨hij, Int.fract_eq_fract.1 hf⟩
  · exact (LinearIndependent.pair_iff' ((h j).2.2.2.2 t).1).2 fun a => ((h j).2.2.2.2 t).2 a |>.symm

/-- The families of disjoint framed closed curves over `F` in the sense of the proofs are the
official framed links over `F`, for all subsets `F` of the plane. -/
noncomputable def closedLinkEquiv (F : Set ℂ) :
    {p : Σ n, (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) × (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) //
      IsCurvesIn F p.2.1 p.2.2} ≃ ClosedLink F :=
  Equiv.ofBijective (fun p => ⟨closedCurves p.1.2.1 p.1.2.2, p.2.isSurfaceTangle⟩) <| by
    constructor
    · rintro ⟨⟨n, γ, f⟩, h⟩ ⟨⟨n', γ', f'⟩, h'⟩ e
      obtain ⟨-, e⟩ := Sigma.mk.inj (Subtype.mk.inj e)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
      have e' := (Prod.mk.inj (eq_of_heq e)).2
      obtain rfl : γ = γ' := funext fun i => congrArg Prod.fst (congrFun e' i)
      obtain rfl : f = f' := funext fun i => congrArg Prod.snd (congrFun e' i)
      rfl
    · rintro ⟨⟨m, n, a, c⟩, h⟩
      obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hm => by
        simpa using h.2.2.2.2.2.2.2.1.subset (mem_range_self ⟨0, hm⟩)
      obtain rfl : a = fun i => i.elim0 := Subsingleton.elim _ _
      exact ⟨⟨⟨n, fun i => (c i).1, fun i => (c i).2⟩, isCurvesIn_iff.2 h⟩, rfl⟩

/-- The element of the official skein that such a family of curves represents is the one given by
the isotopy class of the family, for all subsets of the plane and all parameters. -/
theorem mk_closedLinkEquiv {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    (h : IsCurvesIn F γ f) :
    ClosedSkein.mk x v z (closedLinkEquiv F ⟨⟨n, γ, f⟩, h⟩) =
      Submodule.Quotient.mk (Finsupp.single (curveClass F γ f h) 1) :=
  rfl

end Published2.Links.Homfly
