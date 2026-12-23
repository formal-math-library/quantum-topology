import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.Braid.Homological.Config.Connected

/-!
# The action of the homeomorphisms of the disc on the homology of the cover through fixed lifts

The lifts that commute with the covering transformations and fix one point above boundary points
compose, so the homeomorphisms of the disc that fix the boundary and keep the marked points act
on the homology of the cover by permutations.

## Main results

* `Braid.Config.exists_liftAction`: the action, given by the map of every such lift.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

namespace Braid.Config

variable (R : Type) [CommRing R] {P : Finset (ball (0 : ℂ) 1)} {n : ℕ} (k : ℕ)

/-- **The action through fixed lifts.** -/
theorem exists_liftAction {x₀ : LogCover.Total (funs (P := P) (n := n))} {w₀ : Tuples P n}
    (hw : ∀ i, ‖point w₀ i‖ = 1) (hx₀ : LogCover.proj x₀ = mk w₀) :
    ∃ ρ : discHomeoGroup P →* Equiv.Perm
        ((singularChainComplexB R (LogCover.Total (funs (P := P) (n := n)))).homology k),
      ∀ (g : discHomeoGroup P)
        (F : C(LogCover.Total (funs (P := P) (n := n)), LogCover.Total (funs (P := P) (n := n)))),
        (∀ x, LogCover.proj (F x) = mapFun g (LogCover.proj x)) →
        (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) → F x₀ = x₀ →
        ∀ y, ρ g y = (HomologicalComplex.homologyMap (singularChainMap R F) k).hom y := by
  have hfix : ∀ g : discHomeoGroup P, mapFun g (LogCover.proj x₀) = LogCover.proj x₀ := fun g => by
    rw [hx₀, mapFun_of_norm_eq_one g w₀ hw]
  choose L hLc hLp hLd hL0 using fun g : discHomeoGroup P => exists_lift g (hfix g)
  have huniq : ∀ (g : discHomeoGroup P)
      (F : C(LogCover.Total (funs (P := P) (n := n)), LogCover.Total (funs (P := P) (n := n)))),
      (∀ x, LogCover.proj (F x) = mapFun g (LogCover.proj x)) →
      (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) → F x₀ = x₀ →
      F = ⟨L g, hLc g⟩ := fun g F hp hd h0 => DFunLike.coe_injective
    (lift_unique F.continuous (hLc g) (fun x => (hp x).trans (hLp g x).symm) hd (hLd g)
      (h0.trans (hL0 g).symm))
  let act : discHomeoGroup P →
      (singularChainComplexB R (LogCover.Total (funs (P := P) (n := n)))).homology k →
        (singularChainComplexB R (LogCover.Total (funs (P := P) (n := n)))).homology k :=
    fun g y => (HomologicalComplex.homologyMap (singularChainMap R ⟨L g, hLc g⟩) k).hom y
  have hmul : ∀ g h y, act g (act h y) = act (g * h) y := fun g h y => by
    have e := huniq (g * h) ((⟨L g, hLc g⟩ : C(_, _)).comp ⟨L h, hLc h⟩)
      (fun x => by
        show LogCover.proj (L g (L h x)) = _
        rw [hLp, hLp, mapFun_mul])
      (fun a x => by
        show L g (L h (LogCover.deck a x)) = LogCover.deck a (L g (L h x))
        rw [hLd, hLd])
      (by show L g (L h x₀) = x₀; rw [hL0, hL0])
    show (HomologicalComplex.homologyMap (singularChainMap R ⟨L g, hLc g⟩) k).hom
      ((HomologicalComplex.homologyMap (singularChainMap R ⟨L h, hLc h⟩) k).hom y) =
      (HomologicalComplex.homologyMap (singularChainMap R ⟨L (g * h), hLc (g * h)⟩) k).hom y
    rw [← e, singularChainMap_comp, HomologicalComplex.homologyMap_comp]
    rfl
  have hone : ∀ y, act 1 y = y := fun y => by
    have e := huniq 1 (ContinuousMap.id _) (fun x => (mapFun_one _).symm) (fun _ _ => rfl) rfl
    show (HomologicalComplex.homologyMap (singularChainMap R ⟨L 1, hLc 1⟩) k).hom y = y
    rw [← e, singularChainMap_id, HomologicalComplex.homologyMap_id]
    rfl
  refine ⟨{ toFun := fun g => ⟨act g, act g⁻¹,
              fun y => by rw [hmul, inv_mul_cancel, hone],
              fun y => by rw [hmul, mul_inv_cancel, hone]⟩
            map_one' := Equiv.ext hone
            map_mul' := fun g h => Equiv.ext fun y => (hmul g h y).symm },
    fun g F hp hd h0 y => ?_⟩
  rw [huniq g F hp hd h0]
  rfl

end Braid.Config
