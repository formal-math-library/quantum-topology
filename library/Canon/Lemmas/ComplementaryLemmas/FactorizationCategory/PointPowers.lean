import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.TensorPowers
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# The tensor power over a point

The tensor powers of a commutative algebra `A` over the finite subsets of a set have the value `A`
at the one-point subsets.

## Main results

* `ComplementaryLemmas.PointFamily.exists_edge_singleton`
-/

universe u

open CategoryTheory InfinityCat Simplicial SSet CartesianMonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas.PointFamily

variable {P : Type u} {E : SSet.{u}} {q : E ⟶ NFin.{u}}
  {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {s : nerve (PointFamily P) ⟶ E}

/-- **The tensor power of an algebra over a point is the algebra.** -/
theorem exists_edge_singleton (hq : IsCoCartesianFibration q)
    (hs : IsPushforward q (points P).toIndex (nerveMap (points P).toFinPtd ≫ algebraSection q A) s)
    (p : P) {a x : (underlying q : SSet.{u}) _⦋0⦌}
    (ha : a.1 = (algebraSection q A).app (op ⦋0⦌) (NFin.pt 1))
    (hx : x.1 = s.app (op ⦋0⦌) (single {p}).pt) : ∃ e : Edge a x, IsInvertibleEdge e := by
  obtain ⟨H, hH, h₀, h₁, hc⟩ := hs
  have hone : (points P).toFinPtd.obj (single {p}) = FinPtd.of 1 := by
    have : Unique ((points P).Elem (single {p})) :=
      { default := ⟨(0 : Fin 1), some p, Finset.mem_singleton_self p⟩
        uniq := by
          rintro ⟨i, r, hr⟩
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          cases r with
          | none => exact hr.elim
          | some p' =>
            obtain rfl : p' = p := Finset.mem_singleton.1 hr
            rfl }
    exact congrArg FinPtd.of Nat.card_unique
  have hid : ∀ {b : FinPtd.{u}} (_ : b = FinPtd.of 1) (f : b ⟶ FinPtd.of 1),
      (∀ i, ∃ j, f i = some j) → ComposableArrows.mk₁ f = NFin.σ 0 (NFin.pt 1) := by
    rintro _ rfl f hf
    obtain rfl : f = 𝟙 _ := funext fun i => by
      obtain ⟨j, hj⟩ := hf i
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    exact ComposableArrows.ext₁ rfl rfl rfl
  let k := (single {p} : PointFamily P).pt
  let g := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)
  have hg : q.app (op ⦋1⦌) g = NFin.σ 0 (NFin.pt 1) :=
    (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hH))).trans ((component_nerveHomotopy (points P).toIndex _).trans
        (hid hone _ fun i => ⟨_, rfl⟩)))
  let e : (underlying q : SSet.{u}) _⦋1⦌ :=
    ⟨g, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hg.symm⟩⟩
  obtain rfl : (underlying q : SSet.{u}).δ 1 e = a := Subtype.ext <|
    (δ_one_component H k).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) k) h₀).trans (Eq.trans
      (congrArg ((algebraSection q A).app (op ⦋0⦌)) (ComposableArrows.ext₀ hone)) ha.symm))
  obtain rfl : (underlying q : SSet.{u}).δ 0 e = x := Subtype.ext <|
    (δ_zero_component H k).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) k) h₁).trans hx.symm)
  exact ⟨Edge.mk' e, Straightening.isInvertibleEdge_fibre hq e (hc k)⟩

end ComplementaryLemmas.PointFamily

end
