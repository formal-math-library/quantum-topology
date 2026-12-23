import Canon.Lemmas.AlgebraicTopology.SteenrodSquares.Restriction
import Canon.Lemmas.SSet.CupDetection

/-!
# A universal class modulo 2

The tautological cocycle of degree `n + 1` gives a class of the realisation of the simplicial set of
cocycles from which all classes of degree `n + 1` come by pullback.  In the stable range the
cohomology of this realisation is detected by a product of classes of degrees `1` and `n`.

## Main results

* `AlgebraicTopology.exists_universal_class`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open Set (mapsTo_empty)

namespace AlgebraicTopology

/-- A class of a realisation that restricts to a product of cocycles is the product of the classes
that restrict to the factors. -/
theorem RestrictsTo.of_eq_of_cup {K : SSet.{u}} {p q N : ℕ} (hN : p + q = N)
    {x : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ N}
    {a : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ p}
    {b : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ q}
    {c : K _⦋p⦌ → TwoElements.{u}} {d : K _⦋q⦌ → TwoElements.{u}}
    (hx : RestrictsTo x (simplicialCup p q N c d)) (ha : RestrictsTo a c) (hb : RestrictsTo b d)
    (hc : SSet.coboundary c = 0) :
    DirectSum.of (relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅) N x =
      DirectSum.of (relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅) (p + q)
        (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) a b) := by
  subst hN
  rw [(hx.eq_iff (ha.cup hb hc)).2 (isCoboundary_sub_self _)]

/-- The class of `SSet.cocycleSpace.cupMap` is the product of the classes of the factors. -/
theorem pullCochain_cupMap_eq_simplicialCup (n : ℕ) :
    SSet.pullCochain (SSet.cocycleSpace.cupMap (ZMod 2) TwoElements.{u} n) SSet.cocycleSpace.gen =
      simplicialCup 1 n (n + 1) (SSet.pullCochain (snd _ _) SSet.cocycleSpace.gen)
        (SSet.pullCochain (fst _ _) SSet.cocycleSpace.gen) :=
  (SSet.cocycleSpace.pullCochain_cupMap (ZMod 2) TwoElements.{u} n).trans (funext fun _ => rfl)

/-- **A universal class modulo 2** of degree `n + 1`: a class `κ` of a space `K` from which every
class of degree `n + 1` comes by pullback, up to maps that are injective in cohomology.  The
pullback of `κ` along a map `g : P → K` is the product of a class of degree one and a class of
degree `n`, and `g` is injective in the cohomology of the degrees up to `2 n + 1`. -/
theorem exists_universal_class (n : ℕ) : ∃ (K P : TopCat.{u}) (g : C(P, K))
    (κ : relativeCohomology (ZMod 2) K (ZMod 2) ∅ (n + 1))
    (s : relativeCohomology (ZMod 2) P (ZMod 2) ∅ 1)
    (b : relativeCohomology (ZMod 2) P (ZMod 2) ∅ n),
    DirectSum.of (relativeCohomology (ZMod 2) P (ZMod 2) ∅) (n + 1)
        (relativeCohomology.map (ZMod 2) (ZMod 2) (n + 1) g (mapsTo_empty g ∅) κ) =
      DirectSum.of (relativeCohomology (ZMod 2) P (ZMod 2) ∅) (1 + n)
        (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) s b) ∧
    (∀ m ≤ 2 * n, Function.Injective
      (relativeCohomology.map (ZMod 2) (ZMod 2) (m + 1) g (mapsTo_empty g ∅))) ∧
    ∀ (X : Type u) [TopologicalSpace X] (a : relativeCohomology (ZMod 2) X (ZMod 2) ∅ (n + 1)),
      ∃ (Y : TopCat.{u}) (f : C(Y, X)) (k : C(Y, K)),
        relativeCohomology.map (ZMod 2) (ZMod 2) (n + 1) f (mapsTo_empty f ∅) a =
          relativeCohomology.map (ZMod 2) (ZMod 2) (n + 1) k (mapsTo_empty k ∅) κ ∧
        ∀ m, Function.Injective
          (relativeCohomology.map (ZMod 2) (ZMod 2) m f (mapsTo_empty f ∅)) := by
  let S : SSet.{u} := SSet.cocycleSpace TwoElements.{u} n ⊗ SSet.cocycleSpace TwoElements.{u} 1
  let f : S ⟶ SSet.cocycleSpace TwoElements.{u} (n + 1) := SSet.cocycleSpace.cupMap (ZMod 2) _ n
  obtain ⟨κ, hκ⟩ := exists_restrictsTo
    (SSet.cocycleSpace.coboundary_gen (A := TwoElements.{u}) (n := n + 1))
  obtain ⟨s, hs⟩ := exists_restrictsTo
    (SSet.cocycleSpace.coboundary_pullCochain_gen (snd _ _ : S ⟶ SSet.cocycleSpace _ 1))
  obtain ⟨b, hb⟩ := exists_restrictsTo
    (SSet.cocycleSpace.coboundary_pullCochain_gen (fst _ _ : S ⟶ SSet.cocycleSpace _ n))
  refine ⟨SSet.toTop.obj (SSet.cocycleSpace TwoElements.{u} (n + 1)), SSet.toTop.obj S,
    (SSet.toTop.map f).hom, κ, s, b, ?_, fun m hm x y hxy => ?_, fun X _ a => ?_⟩
  · have h := hκ.map f
    rw [pullCochain_cupMap_eq_simplicialCup] at h
    exact RestrictsTo.of_eq_of_cup (Nat.add_comm 1 n) h hs hb
      (SSet.cocycleSpace.coboundary_pullCochain_gen _)
  · obtain ⟨c, hc, hx⟩ := exists_cocycle_restrictsTo x
    obtain ⟨d, hd, hy⟩ := exists_cocycle_restrictsTo y
    obtain ⟨e, he⟩ := ((hx.map f).eq_iff (hy.map f)).1 hxy
    refine (hx.eq_iff hy).2 (SSet.cocycleSpace.exists_coboundary_eq_of_cupMap hm ?_ he)
    rw [← SSet.coboundaryHom_apply, map_sub, SSet.coboundaryHom_apply, SSet.coboundaryHom_apply, hc,
      hd, sub_zero]
  · obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq a
    have hφ : SSet.coboundary (upCochain φ.1) = 0 :=
      (coboundary_upCochain φ.1).trans (congrArg upCochain φ.2.2)
    have h := hκ.map (SSet.cocycleSpace.lift _ hφ)
    rw [SSet.cocycleSpace.pullCochain_lift] at h
    exact ⟨_, realizationMap X, (SSet.toTop.map (SSet.cocycleSpace.lift _ hφ)).hom,
      ((restrictsTo_map_realizationMap φ).eq_iff h).2 (isCoboundary_sub_self _),
      fun m => map_realizationMap_injective⟩

end AlgebraicTopology
