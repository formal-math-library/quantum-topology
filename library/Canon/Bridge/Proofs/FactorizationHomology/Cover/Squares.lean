/-
Maps which are equivalences of fundamental groupoids, in squares and products.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Product

/-!
# Squares and products of equivalences of fundamental groupoids

In a commuting square whose sides are equivalences of fundamental groupoids, one of the other two
maps is an equivalence exactly when the other is; homotopy equivalences and homeomorphisms are
such sides. A product of equivalences is an equivalence, and so is a map of empty spaces.

## Main results

* `FactorizationHomology.Bridge.isEquivalence_map_of_homotopyInverse`
* `FactorizationHomology.Bridge.isEquivalence_map_iff_of_square`
* `FactorizationHomology.Bridge.isEquivalence_map_piMap`
-/

open CategoryTheory ContinuousMap

noncomputable section

namespace FactorizationHomology.Bridge

universe u

/-- A map with a homotopy inverse is an equivalence of fundamental groupoids. -/
theorem isEquivalence_map_of_homotopyInverse {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (.id X))
    (h' : (f.comp g).Homotopic (.id Y)) : (FundamentalGroupoid.map f).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv ⟨f, g, h, h'⟩).isEquivalence_functor

/-- A map with a right homotopy inverse through which the identity of its domain factors up to
homotopy is an equivalence of fundamental groupoids. -/
theorem isEquivalence_map_of_section {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} {h : C(X, Y)} (hfg : (f.comp g).Homotopic (.id Y))
    (hgh : (ContinuousMap.id X).Homotopic (g.comp h)) :
    (FundamentalGroupoid.map f).IsEquivalence :=
  isEquivalence_map_of_homotopyInverse
    (((Homotopic.refl g).comp ((Homotopic.refl f).comp hgh)).trans
      (((Homotopic.refl g).comp (hfg.comp (Homotopic.refl h))).trans hgh.symm)) hfg

theorem isEquivalence_map_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : (FundamentalGroupoid.map (e : C(X, Y))).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv).isEquivalence_functor

/-- Two maps joined by equivalences of fundamental groupoids are equivalences at the same time. -/
theorem isEquivalence_map_iff_of_square {X X' Y Y' : Type u} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {f : C(X, Y)}
    {f' : C(X', Y')} (eX : C(X, X')) (eY : C(Y, Y')) (h : f'.comp eX = eY.comp f)
    (hX : (FundamentalGroupoid.map eX).IsEquivalence)
    (hY : (FundamentalGroupoid.map eY).IsEquivalence) :
    (FundamentalGroupoid.map f).IsEquivalence ↔ (FundamentalGroupoid.map f').IsEquivalence := by
  have e : FundamentalGroupoid.map eX ⋙ FundamentalGroupoid.map f' =
      FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map eY := by
    rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp, h]
  constructor <;> intro hf
  · have : (FundamentalGroupoid.map eX ⋙ FundamentalGroupoid.map f').IsEquivalence :=
      e ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left (FundamentalGroupoid.map eX) _
  · have : (FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map eY).IsEquivalence :=
      e ▸ inferInstance
    exact Functor.isEquivalence_of_comp_right _ (FundamentalGroupoid.map eY)

/-- A map to an empty space is an equivalence of fundamental groupoids. -/
theorem isEquivalence_map_of_isEmpty {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty Y] (f : C(X, Y)) : (FundamentalGroupoid.map f).IsEquivalence :=
  ⟨⟨fun {x} => isEmptyElim (f x.as)⟩, ⟨fun {x} => isEmptyElim (f x.as)⟩,
    ⟨fun y => isEmptyElim y.as⟩⟩

section Pi

variable {ι : Type*} {A B : ι → Type u} [∀ i, TopologicalSpace (A i)]
  [∀ i, TopologicalSpace (B i)]

theorem proj_map_piMap (f : ∀ i, C(A i, B i)) (i : ι) {a a' : ∀ i, A i}
    (p : Path.Homotopic.Quotient a a') :
    Path.Homotopic.proj i ((FundamentalGroupoid.map (ContinuousMap.piMap f)).map
      (X := ⟨a⟩) (Y := ⟨a'⟩) p) =
      (FundamentalGroupoid.map (f i)).map (X := ⟨a i⟩) (Y := ⟨a' i⟩) (Path.Homotopic.proj i p) := by
  induction p using Quotient.ind
  rfl

/-- A product of equivalences of fundamental groupoids is an equivalence. -/
theorem isEquivalence_map_piMap (f : ∀ i, C(A i, B i))
    (hf : ∀ i, (FundamentalGroupoid.map (f i)).IsEquivalence) :
    (FundamentalGroupoid.map (ContinuousMap.piMap f)).IsEquivalence where
  faithful := ⟨fun {x y} p q h => by
    rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
    refine congrArg Path.Homotopic.pi (funext fun i => ?_)
    exact (FundamentalGroupoid.map (f i)).map_injective
      (X := ⟨x.as i⟩) (Y := ⟨y.as i⟩) ((proj_map_piMap f i p).symm.trans
        ((congrArg (Path.Homotopic.proj i) h).trans (proj_map_piMap f i q)))⟩
  full := ⟨fun {x y} m => by
    have hex : ∀ i, ∃ p : Path.Homotopic.Quotient (x.as i) (y.as i),
        (FundamentalGroupoid.map (f i)).map (X := ⟨x.as i⟩) (Y := ⟨y.as i⟩) p =
          Path.Homotopic.proj i m :=
      fun i => (FundamentalGroupoid.map (f i)).map_surjective (X := ⟨x.as i⟩) (Y := ⟨y.as i⟩) _
    choose p hp using hex
    refine ⟨Path.Homotopic.pi p, ?_⟩
    conv_rhs => rw [← Path.Homotopic.pi_proj m]
    rw [← Path.Homotopic.pi_proj ((FundamentalGroupoid.map _).map _)]
    exact congrArg Path.Homotopic.pi (funext fun i => (proj_map_piMap f i _).trans
      ((congrArg _ (Path.Homotopic.proj_pi i p)).trans (hp i)))⟩
  essSurj := ⟨fun b => by
    have hex : ∀ i, ∃ a : FundamentalGroupoid (A i),
        Nonempty ((FundamentalGroupoid.map (f i)).obj a ≅ ⟨b.as i⟩) :=
      fun i => (hf i).essSurj.mem_essImage _
    choose a ha using hex
    exact ⟨⟨fun i => (a i).as⟩, ⟨(Groupoid.isoEquivHom _ _).symm
      (Path.Homotopic.pi fun i => (ha i).some.hom)⟩⟩⟩

end Pi

end FactorizationHomology.Bridge

end
