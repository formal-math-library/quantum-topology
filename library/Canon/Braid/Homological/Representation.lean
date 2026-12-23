import Canon.Braid.Homological.Cover
import Canon.Lemmas.Braid.Homological.Lift
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The homological Lawrence–Krammer representation

Let `P` be a finite set of marked interior points of the closed unit disc, `C` the configuration
space of unordered pairs of distinct unmarked points of the disc and `LKCover P` its covering
space with covering group `ℤ × ℤ`.  A homeomorphism of the disc that fixes the boundary and
preserves `P` acts on `C`, and this action lifts to the covering space.  The lifts act on the
homology of the covering space by automorphisms that are linear over the group ring
`ℤ[ℤ × ℤ] = ℤ[q, q⁻¹, t, t⁻¹]` of the covering group, and isotopic homeomorphisms act in the same
way.  The resulting representation of the braid group on the homology of degree two is the
Lawrence–Krammer representation in its topological form.

## Main definitions

* `Braid.LKCover.lift P`: the lift to the covering space of the action of the homeomorphisms.
* `Braid.coverHomology P k`: the homology of degree `k` of the covering space, a module over the
  group ring of the covering group.
* `Braid.coverHomologyRep P k`: the representation of the braid group on it.
-/

open CategoryTheory

namespace Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

namespace LKCover

/-- A self-map `F` of the cover is a lift of the member `h` of `discHomeoGroup P` when it is
continuous, lies above the action of `h` on the configuration space, commutes with the covering
transformations and fixes the base point. -/
def IsLift (h : discHomeoGroup P) (F : LKCover P → LKCover P) : Prop :=
  Continuous F ∧ (∀ x, proj P (F x) = PairConfig.map P h (proj P x)) ∧
    (∀ a x, F (deck P a x) = deck P a (F x)) ∧ F (base P) = base P

/-- Every member of `discHomeoGroup P` has a lift. -/
theorem exists_isLift (h : discHomeoGroup P) : ∃ F, IsLift P h F :=
  exists_lift P h

variable {P}

/-- A member of `discHomeoGroup P` has only one lift. -/
theorem IsLift.unique {h : discHomeoGroup P} {F F' : LKCover P → LKCover P}
    (hF : IsLift P h F) (hF' : IsLift P h F') : F = F' :=
  eq_of_proj_eq P hF.1 hF'.1 (fun x => (hF.2.1 x).trans (hF'.2.1 x).symm) hF.2.2.1 hF'.2.2.1
    (hF.2.2.2.trans hF'.2.2.2.symm)

/-- Lifts compose. -/
theorem IsLift.comp {h g : discHomeoGroup P} {F G : LKCover P → LKCover P}
    (hF : IsLift P h F) (hG : IsLift P g G) : IsLift P (h * g) (F ∘ G) := by
  refine ⟨hF.1.comp hG.1, fun x => ?_, fun a x => ?_, ?_⟩
  · show proj P (F (G x)) = PairConfig.map P (h * g) (proj P x)
    rw [hF.2.1, hG.2.1]
    exact (PairConfig.mapFun_mul P h g _).symm
  · show F (G (deck P a x)) = deck P a (F (G x))
    rw [hG.2.2.1, hF.2.2.1]
  · show F (G (base P)) = base P
    rw [hG.2.2.2, hF.2.2.2]

variable (P)

/-- The identity map of the cover is the lift of the identity. -/
theorem isLift_one : IsLift P 1 id :=
  ⟨continuous_id, fun _ => (PairConfig.mapFun_one P _).symm, fun _ _ => rfl, rfl⟩

/-- The lift to the cover of the action of a member `h` of `discHomeoGroup P`, as a map. -/
noncomputable def liftFun (h : discHomeoGroup P) : LKCover P → LKCover P :=
  Classical.choose (exists_isLift P h)

/-- The map `liftFun P h` is the lift of `h`. -/
theorem isLift_liftFun (h : discHomeoGroup P) : IsLift P h (liftFun P h) :=
  Classical.choose_spec (exists_isLift P h)

/-- The lift of a composite is the composite of the lifts. -/
theorem liftFun_mul (h g : discHomeoGroup P) (x : LKCover P) :
    liftFun P (h * g) x = liftFun P h (liftFun P g x) :=
  congrFun ((isLift_liftFun P (h * g)).unique ((isLift_liftFun P h).comp (isLift_liftFun P g))) x

/-- The lift of the identity is the identity. -/
theorem liftFun_one (x : LKCover P) : liftFun P 1 x = x :=
  congrFun ((isLift_liftFun P 1).unique (isLift_one P)) x

/-- The lift to the covering space `LKCover P` of the action on the configuration space of the
homeomorphisms of the disc that fix the boundary and preserve the marked points.  The lift of
`h` is the homeomorphism `F` of the covering space such that `F` lies above the action of `h`,
that is `proj (F x) = {h y, h z}` when `proj x = {y, z}`, such that `F` fixes the base point of
the covering space, and such that `F` commutes with the covering transformations; there is
exactly one continuous map with these properties.  Lifting is a homomorphism of groups.

See more: bigelow-braid-groups-linear p.2
Convention: besides fixing the base point, the lift is required to commute with the covering transformations; this pins it down also when the covering space is not connected, which happens when there are no marked points. -/
noncomputable def lift : discHomeoGroup P →* (LKCover P ≃ₜ LKCover P) where
  toFun h :=
    { toFun := liftFun P h
      invFun := liftFun P h⁻¹
      left_inv := fun x => by rw [← liftFun_mul, inv_mul_cancel, liftFun_one]
      right_inv := fun x => by rw [← liftFun_mul, mul_inv_cancel, liftFun_one]
      continuous_toFun := (isLift_liftFun P h).1
      continuous_invFun := (isLift_liftFun P h⁻¹).1 }
  map_one' := by
    ext x
    exact liftFun_one P x
  map_mul' h g := by
    ext x
    exact liftFun_mul P h g x

/-- The lifts of the members of `discHomeoGroup P` commute with the covering transformations. -/
theorem lift_deck (h : discHomeoGroup P) (a : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    lift P h (deck P a x) = deck P a (lift P h x) :=
  (isLift_liftFun P h).2.2.1 a x

end LKCover

/-- The map induced on the singular homology of degree `k` with coefficients in `R` of the cover
by a continuous self-map of the cover. -/
noncomputable def coverHomologyMap (R : Type) [CommRing R] (k : ℕ)
    (f : C(LKCover P, LKCover P)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (LKCover P)) →ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (LKCover P)) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).map
    (TopCat.ofHom f)).hom

/-- The identity map of the cover induces the identity on homology. -/
theorem coverHomologyMap_id (R : Type) [CommRing R] (k : ℕ) :
    coverHomologyMap P R k (ContinuousMap.id (LKCover P)) = LinearMap.id := by
  unfold coverHomologyMap
  have h : TopCat.ofHom (ContinuousMap.id (LKCover P)) = 𝟙 (TopCat.of (LKCover P)) := rfl
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- The map induced on homology by a composite is the composite of the induced maps. -/
theorem coverHomologyMap_comp (R : Type) [CommRing R] (k : ℕ) (f g : C(LKCover P, LKCover P)) :
    coverHomologyMap P R k (f.comp g) = coverHomologyMap P R k f ∘ₗ coverHomologyMap P R k g := by
  unfold coverHomologyMap
  have h : TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f := rfl
  rw [h, CategoryTheory.Functor.map_comp]
  rfl

/-- Homotopic self-maps of the cover induce the same map on homology. -/
theorem coverHomologyMap_eq_of_homotopic (R : Type) [CommRing R] (k : ℕ)
    {f g : C(LKCover P, LKCover P)} (h : f.Homotopic g) :
    coverHomologyMap P R k f = coverHomologyMap P R k g := by
  unfold coverHomologyMap
  rw [AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of R R) k
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h]

/-- The linear representation of the covering group `ℤ × ℤ` on the singular homology of degree
`k` of the cover with coefficients in `R`: a covering transformation acts by the map that it
induces on homology. -/
noncomputable def deckRep (R : Type) [CommRing R] (k : ℕ) :
    Representation R (Multiplicative (ℤ × ℤ))
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of (LKCover P))) where
  toFun g := coverHomologyMap P R k (LKCover.deck P g : LKCover P ≃ₜ LKCover P)
  map_one' := by
    have h : ((LKCover.deck P 1 : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ContinuousMap.id (LKCover P) := by
      rw [map_one]
      rfl
    rw [h, coverHomologyMap_id]
    rfl
  map_mul' g g' := by
    have h : ((LKCover.deck P (g * g') : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp
          ((LKCover.deck P g' : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) := by
      rw [map_mul]
      rfl
    rw [h, coverHomologyMap_comp]
    rfl

/-- The map induced on the homology of the cover by a continuous self-map that commutes with the
covering transformations, as a map that is linear over the group ring of the covering group. -/
noncomputable def coverHomologyLinearMap (R : Type) [CommRing R] (k : ℕ)
    (f : C(LKCover P, LKCover P))
    (hf : ∀ a x, f (LKCover.deck P a x) = LKCover.deck P a (f x)) :
    (deckRep P R k).asModule →ₗ[MonoidAlgebra R (Multiplicative (ℤ × ℤ))]
      (deckRep P R k).asModule :=
  MonoidAlgebra.equivariantOfLinearOfComm (R := R) (M := Multiplicative (ℤ × ℤ))
    (V := (deckRep P R k).asModule) (W := (deckRep P R k).asModule)
    (show (deckRep P R k).asModule →ₗ[R] (deckRep P R k).asModule from coverHomologyMap P R k f)
    (fun g v => by
      have h : f.comp ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
          ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp f :=
        ContinuousMap.ext fun x => hf g x
      have h' := congrArg (coverHomologyMap P R k) h
      rw [coverHomologyMap_comp, coverHomologyMap_comp] at h'
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact LinearMap.congr_fun h' v)

/-- The underlying map of `coverHomologyLinearMap` is the map induced on homology. -/
theorem coverHomologyLinearMap_apply (R : Type) [CommRing R] (k : ℕ)
    (f : C(LKCover P, LKCover P))
    (hf : ∀ a x, f (LKCover.deck P a x) = LKCover.deck P a (f x))
    (v : (deckRep P R k).asModule) :
    coverHomologyLinearMap P R k f hf v = coverHomologyMap P R k f v :=
  rfl

/-- The action of `discHomeoGroup P` on the homology of the cover: a homeomorphism acts by the
map that its lift to the cover induces on homology, an endomorphism that is linear over the group
ring of the covering group. -/
noncomputable def liftHomologyEnd (R : Type) [CommRing R] (k : ℕ) :
    discHomeoGroup P →*
      Module.End (MonoidAlgebra R (Multiplicative (ℤ × ℤ))) (deckRep P R k).asModule where
  toFun h := coverHomologyLinearMap P R k (LKCover.lift P h : LKCover P ≃ₜ LKCover P)
    (LKCover.lift_deck P h)
  map_one' := by
    ext v
    have h : ((LKCover.lift P 1 : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ContinuousMap.id (LKCover P) := by
      rw [map_one]
      rfl
    rw [coverHomologyLinearMap_apply, h, coverHomologyMap_id]
    rfl
  map_mul' h g := by
    ext v
    have h' : ((LKCover.lift P (h * g) : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ((LKCover.lift P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp
          ((LKCover.lift P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) := by
      rw [map_mul]
      rfl
    rw [coverHomologyLinearMap_apply, h', coverHomologyMap_comp]
    rfl

/-- A member of `discHomeoGroup P` that is isotopic to the identity through the group acts
trivially on the homology of the cover: the isotopy lifts to a homotopy from the identity of the
cover to the lift of the homeomorphism. -/
theorem liftHomologyEnd_eq_one (R : Type) [CommRing R] (k : ℕ) {h : discHomeoGroup P}
    (hh : h ∈ Homeomorph.isotopicToOne (discHomeoGroup P)) : liftHomologyEnd P R k h = 1 := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦdeck, hΦbase⟩ :=
    LKCover.exists_homotopy_of_isotopicThrough P h (Homeomorph.mem_isotopicToOne.1 hh).symm
  have hlift : LKCover.IsLift P h fun x => Φ (1, x) :=
    ⟨hΦ.comp (continuous_const.prodMk continuous_id), hΦ1, hΦdeck, hΦbase⟩
  have heq : ∀ x, Φ (1, x) = LKCover.lift P h x := fun x =>
    congrFun (hlift.unique (LKCover.isLift_liftFun P h)) x
  have hhom : (ContinuousMap.id (LKCover P)).Homotopic
      ((LKCover.lift P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) :=
    ⟨{ toFun := Φ
       continuous_toFun := hΦ
       map_zero_left := hΦ0
       map_one_left := heq }⟩
  ext v
  show coverHomologyMap P R k _ v = v
  rw [← coverHomologyMap_eq_of_homotopic P R k hhom, coverHomologyMap_id]
  rfl

noncomputable section

/-- The homology `H_k` of the covering space `LKCover P`, as a module over the ring
`Λ = ℤ[q, q⁻¹, t, t⁻¹]` of Laurent polynomials in two variables.  The underlying group is the
singular homology of degree `k` with integer coefficients; `Λ` is the group ring over `ℤ` of the
covering group `ℤ × ℤ`, and the element of `Λ` given by a covering transformation acts by the map
that the covering transformation induces on homology.

See more: bigelow-braid-groups-linear p.2
Convention: `Λ` is `MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))`, with `q` the group element `(1, 0)` and `t` the group element `(0, 1)`; the degree `k` is a parameter, the source's module being the case `k = 2`. -/
def coverHomology (k : ℕ) : Type :=
  (deckRep P ℤ k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

end

/-- The Lawrence–Krammer representation in its topological form: the homomorphism from the
braid group of the disc with marked points `P`, the group of isotopy classes of the
homeomorphisms of the disc that fix the boundary and preserve `P`, to the group of automorphisms
of the module `coverHomology P k` over `Λ = ℤ[q, q⁻¹, t, t⁻¹]`.  The class of a homeomorphism `h`
goes to the automorphism induced on the homology of the covering space by the lift of the action
of `h` that fixes the base point.

See more: bigelow-braid-groups-linear p.2
Convention: the general linear group of a module is the group of units of its ring of linear endomorphisms; the degree `k` is a parameter, the source's representation being the case `k = 2`. -/
noncomputable def coverHomologyRep (k : ℕ) : DiscBraidGroup P →*
    LinearMap.GeneralLinearGroup (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (coverHomology P k) :=
  QuotientGroup.lift (Homeomorph.isotopicToOne (discHomeoGroup P))
    (liftHomologyEnd P ℤ k).toHomUnits fun _ hh =>
      Units.ext (liftHomologyEnd_eq_one P ℤ k hh)

end Braid
