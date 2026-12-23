import Canon.AlgebraicTopology.StableHomotopy.TrivialAction.HomotopyFixedPointFunctor
import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits.Sanity
import Canon.Lemmas.FoundationalLemmas.FixedPointValues.OmegaValues
import Canon.Lemmas.FoundationalLemmas.FixedPoints.Coinduced
import Canon.Lemmas.FoundationalLemmas.FixedPoints.EuclideanRetract
import Canon.Lemmas.FoundationalLemmas.FixedPoints.Retract
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.LoopEquiv
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.Truncation
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the Ω-spectrum replacement and the homotopy fixed point functor

* The replacement is an Ω-spectrum: its levels, base points and adjoint structure maps are those
  of an Ω-spectrum, its suspension homomorphisms are bijective, and the comparison `X → LX` is a
  natural Borel weak equivalence, so its levels compute the stable homotopy groups. The truncated
  sphere spectrum is not equal to its replacement: a level that is a point becomes a space with
  non-trivial `π_2`.
* The homotopy fixed point functor is induced by `X ↦ (LX)^{h'G}` and is the only such functor; it
  is right adjoint to the trivial-action functor, so it agrees with the functor of every other
  replacement, and on Ω-spectra with `X ↦ X^{h'G}`; a trivial action gives a retract; for the trivial group it is forgetting the action, and for a non-trivial finite
  group it is not, as coinduced spectra show.
* Compact manifolds satisfy the hypothesis on the group; the circle group is an example.
-/

namespace FoundationalLemmas.HomotopyFixedPointFunctorSanity

universe u

open CategoryTheory SequentialSpectrum
open FoundationalLemmas.OmegaReplacement FoundationalLemmas.FixedPoints
open Action (trivialHomotopyFunctor homotopyFixedPointFunctor)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The replacement -/

/-- The levels of the replacement, based at their base points, with the adjoints of the structure
maps, form an Ω-spectrum: each adjoint `(LX)_n → Ω(LX)_{n+1}` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_adjoint (X : GSpectrum.{u} G) (n : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (((omegaReplacement G).obj X).space n)
        (Path (((omegaReplacement G).obj X).base (n + 1))
          (((omegaReplacement G).obj X).base (n + 1))),
      ∀ p t, e.toFun p t = ((omegaReplacement G).obj X).structMap n (t, p) :=
  ⟨loopEquiv X.toSequentialSpectrum n, fun p t => loopEquiv_apply _ n p t⟩

/-- Every suspension homomorphism `π_m (LX)_k → π_{m+1} (LX)_{k+1}` is bijective. -/
theorem bijective_suspensionHom_omegaReplacement (X : GSpectrum.{u} G) (k m : ℕ)
    [Nonempty (Fin m)] :
    Function.Bijective (((omegaReplacement G).obj X).suspensionHom k m) :=
  bijective_suspensionHom_equivariantReplacement X k m

/-- The canonical maps `X → LX` form a natural transformation by Borel weak equivalences. -/
theorem exists_natTrans_borelWeakEquivalences :
    ∃ η : 𝟭 (GSpectrum.{u} G) ⟶ omegaReplacement G,
      ∀ X, GSpectrum.borelWeakEquivalences G (η.app X) :=
  ⟨equivariantReplacementUnit G, borelWeakEquivalences_toEquivariantReplacement⟩

/-- The structure maps of the replacement extend those of the spectrum along the canonical map,
with the same orientation of the circle. -/
theorem structMap_omegaReplacement_unit (X : GSpectrum.{u} G) (n : ℕ) (t : unitInterval)
    (x : X.space n) :
    ((omegaReplacement G).obj X).structMap n (t, (toEquivariantReplacement X).hom.app n x) =
      (toEquivariantReplacement X).hom.app (n + 1) (X.structMap n (t, x)) :=
  ((toEquivariantReplacement X).hom.app_structMap n t x).symm

/-- The replacement takes Borel weak equivalences to Borel weak equivalences. -/
theorem borelWeakEquivalences_omegaReplacement_map {X Y : GSpectrum.{u} G} (f : X ⟶ Y)
    (hf : GSpectrum.borelWeakEquivalences G f) :
    GSpectrum.borelWeakEquivalences G ((omegaReplacement G).map f) :=
  borelWeakEquivalences_equivariantReplacementMap hf

/-- The replacement does not change the homotopy groups of a spectrum. -/
theorem nonempty_homotopyGroup_equiv_omegaReplacement (X : GSpectrum.{u} G) (n : ℤ) :
    Nonempty (X.toSequentialSpectrum.homotopyGroup n ≃
      ((omegaReplacement G).obj X).toSequentialSpectrum.homotopyGroup n) :=
  ⟨Equiv.ofBijective _ (borelWeakEquivalences_toEquivariantReplacement X n)⟩

/-- The levels of the replacement compute the stable homotopy groups of `X`, as the homotopy
colimit of the `Ω^j X_{k+j}` does: `π_{n+k} (LX)_k` is `π_n X` for every level `k ≥ max (-n) 0 + 2`. -/
theorem nonempty_stage_equiv_homotopyGroup (X : GSpectrum.{u} G) (n : ℤ) (j : ℕ) :
    Nonempty (((omegaReplacement G).obj X).toSequentialSpectrum.Stage n.toNat ((-n).toNat + 2) j ≃
      X.toSequentialSpectrum.homotopyGroup n) :=
  ⟨(Equiv.ofBijective _ (bijective_homotopyGroupOf
      (fun k m _ => bijective_suspensionHom_omegaReplacement X k m) n j)).trans
    (Equiv.ofBijective _ (borelWeakEquivalences_toEquivariantReplacement X n)).symm⟩

omit [Group G] [TopologicalSpace G] in
/-- For spectra without an action, the case of the trivial group: every spectrum maps by a weak
equivalence to its replacement, whose suspension homomorphisms are bijective. -/
theorem exists_weakEquivalences_trivialGroup (Y : SequentialSpectrum.{u}) :
    let L := ((omegaReplacement PUnit.{u + 1}).obj
      ((GSpectrum.trivial PUnit.{u + 1}).obj Y)).toSequentialSpectrum
    (∃ f : Y ⟶ L, weakEquivalences f) ∧
      ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (L.suspensionHom k m) :=
  ⟨⟨_, borelWeakEquivalences_toEquivariantReplacement
      ((GSpectrum.trivial PUnit.{u + 1}).obj Y)⟩,
    fun k m _ => bijective_suspensionHom_omegaReplacement _ k m⟩

/-- Where the action is trivial it stays trivial on the replacement. -/
theorem act_omegaReplacement_trivial (X : SequentialSpectrum.{u}) (n : ℕ) (g : G)
    (p : ((omegaReplacement G).obj ((GSpectrum.trivial G).obj X)).space n) :
    ((omegaReplacement G).obj ((GSpectrum.trivial G).obj X)).act n g p = p := by
  refine Telescope.ext_of rfl fun k _ _ => ?_
  exact iterMap_id k n _

/-- A level that is a point does not stay contractible: in the replacement of the sphere spectrum
truncated below level `3`, whose level `2` is a point, `π_2` of level `2` is not trivial. -/
theorem not_subsingleton_homotopyGroup_omegaReplacement_truncation :
    Subsingleton ((sphereSpectrum.{u}.truncation 3).space 2) ∧
    ¬ Subsingleton (HomotopyGroup (Fin 2)
      (((omegaReplacement G).obj
        ((GSpectrum.trivial G).obj (sphereSpectrum.{u}.truncation 3))).space 2)
      (((omegaReplacement G).obj
        ((GSpectrum.trivial G).obj (sphereSpectrum.{u}.truncation 3))).base 2)) := by
  refine ⟨⟨fun a b => Subtype.ext ((a.2.resolve_left (by omega)).trans
    (b.2.resolve_left (by omega)).symm)⟩, fun h => ?_⟩
  set Z := (omegaReplacement G).obj ((GSpectrum.trivial G).obj (sphereSpectrum.{u}.truncation 3))
  have hs : ∀ j, Subsingleton (Z.toSequentialSpectrum.Stage 0 2 j) := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      exact (bijective_suspensionHom_omegaReplacement
        (G := G) _ (2 + j) (0 + 2 + j)).2.subsingleton
  have hz : Subsingleton (Z.toSequentialSpectrum.homotopyGroup 0) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨j, x, rfl⟩ := Z.toSequentialSpectrum.homotopyGroupOf_surjective 0 a
    obtain ⟨j', y, rfl⟩ := Z.toSequentialSpectrum.homotopyGroupOf_surjective 0 b
    rw [(hs j).elim x 1, (hs j').elim y 1, map_one, map_one]
  have ht : Subsingleton ((sphereSpectrum.{u}.truncation 3).homotopyGroup 0) :=
    @Function.Injective.subsingleton _ _ _ (borelWeakEquivalences_toEquivariantReplacement
      ((GSpectrum.trivial G).obj (sphereSpectrum.{u}.truncation 3)) 0).1 hz
  exact not_subsingleton (sphereSpectrum.{u}.homotopyGroup 0)
    ((weakEquivalences_truncationι sphereSpectrum.{u} 3) 0).2.subsingleton

/-- The group acts on the replacement through its action on the spaces: on the coinduced sphere
spectrum of the group of order two some element moves a point of level `0`. -/
theorem exists_act_omegaReplacement_ne :
    ∃ (g : ℤˣ) (p : ((omegaReplacement ℤˣ).obj ((coinduced ℤˣ).obj sphereSpectrum.{0})).space 0),
      ((omegaReplacement ℤˣ).obj ((coinduced ℤˣ).obj sphereSpectrum.{0})).act 0 g p ≠ p := by
  let b : sphereSpectrum.{0}.space 0 := sphereSpectrum.{0}.base 0
  let a : sphereSpectrum.{0}.space 0 := SmashSphere.mk (fun i => i.elim0) ⟨true⟩
  have hab : a ≠ b := fun h => by
    rcases SmashSphere.mk_eq_base_iff.1 h with ⟨i, -⟩ | h'
    · exact i.elim0
    · exact absurd (congrArg ULift.down h') (by decide)
  let x : ((coinduced ℤˣ).obj sphereSpectrum.{0}).space 0 := fun h : ℤˣ => if h = 1 then a else b
  refine ⟨-1, (toEquivariantReplacement ((coinduced ℤˣ).obj sphereSpectrum.{0})).hom.app 0 x,
    fun h => hab ?_⟩
  have h0 := Telescope.pt_congr h 0 (by
    change (0 : ℝ) < (0 : ℕ) + 1
    norm_num)
  have h1 := congrFun (show (fun k : ℤˣ => x (k * -1)) = x from h0) 1
  change (if (1 : ℤˣ) * -1 = 1 then a else b) = if (1 : ℤˣ) = 1 then a else b at h1
  rw [if_neg (by decide), if_pos rfl] at h1
  exact h1.symm

/-! ### The functor -/

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (hG : Topology.IsEuclideanNeighborhoodRetract G)

/-- The functor on classes: `X` goes to `(LX)^{h'G}`, a map to the induced map. -/
theorem toBorelHomotopyCategory_comp_homotopyFixedPointFunctor :
    GSpectrum.toBorelHomotopyCategory G ⋙ homotopyFixedPointFunctor G hG =
      omegaReplacement G ⋙ fixedPointsFunctor G ⋙ toHomotopyCategory :=
  Localization.Construction.fac _ _

/-- No other functor `ho Sh_G ⥤ ho S` is induced by `X ↦ (LX)^{h'G}`. -/
theorem eq_homotopyFixedPointFunctor_of_comp_eq
    (F : GSpectrum.BorelHomotopyCategory.{u} G ⥤ HomotopyCategory.{u})
    (h : GSpectrum.toBorelHomotopyCategory G ⋙ F =
      omegaReplacement G ⋙ fixedPointsFunctor G ⋙ toHomotopyCategory) :
    F = homotopyFixedPointFunctor G hG :=
  Localization.Construction.uniq _ _
    (h.trans (toBorelHomotopyCategory_comp_homotopyFixedPointFunctor hG).symm)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The action of `(-)^{h'G}` on maps is that of the tests of `X^{h'G}`. -/
theorem fixedPointsFunctor_map_eq {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    (fixedPointsFunctor G).map f = GSpectrum.preHomotopyFixedPointsMap f :=
  rfl

include hG in
/-- The property from which the functor is defined: `Y ↦ Y^{h'G}` takes Borel weak equivalences
between Ω-spectra to weak equivalences. -/
theorem weakEquivalences_fixedPointsFunctor_map {Y Z : GSpectrum.{u} G}
    (hY : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (Y.suspensionHom k m))
    (hZ : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (Z.suspensionHom k m))
    (f : Y ⟶ Z) (hf : GSpectrum.borelWeakEquivalences G f) :
    weakEquivalences ((fixedPointsFunctor G).map f) :=
  weakEquivalences_fixedPointsMap hG hY hZ f hf

/-- The replacement functor of the homotopy fixed point functor, as data of a derived adjunction. -/
noncomputable def compactReplacement (hG : Topology.IsEuclideanNeighborhoodRetract G) :
    Replacement G where
  L := omegaReplacement G
  ι := equivariantReplacementUnit G
  ι_weq := borelWeakEquivalences_toEquivariantReplacement
  fixedPoints_weq {Y Z} f hf := weakEquivalences_fixedPointsMap hG
    (fun k m _ => bijective_suspensionHom_omegaReplacement Y k m)
    (fun k m _ => bijective_suspensionHom_omegaReplacement Z k m) f hf

/-- Homotopy fixed points are right adjoint to the trivial action, as in Freed–Hopkins (6.14). -/
theorem nonempty_trivialHomotopyFunctor_adjunction :
    Nonempty (trivialHomotopyFunctor G ⊣ homotopyFixedPointFunctor G hG) :=
  ⟨(compactReplacement hG).trivialAdjunction⟩

/-- The natural bijection `[A, Y]^{hG} ≃ [A, Y^{hG}]` for a spectrum `A` with the trivial
action. -/
theorem nonempty_homEquiv (A : HomotopyCategory.{u}) (Y : GSpectrum.BorelHomotopyCategory.{u} G) :
    Nonempty (((trivialHomotopyFunctor G).obj A ⟶ Y) ≃
      (A ⟶ (homotopyFixedPointFunctor G hG).obj Y)) :=
  ⟨(compactReplacement hG).trivialAdjunction.homEquiv A Y⟩

/-- The functor does not depend on the replacement: every replacement that preserves weak
equivalences on fixed points gives a naturally isomorphic functor. -/
theorem nonempty_iso_homotopyFixedPoints (R : Replacement G) :
    Nonempty (R.homotopyFixedPoints ≅ homotopyFixedPointFunctor G hG) :=
  ⟨R.trivialAdjunction.rightAdjointUniq (compactReplacement hG).trivialAdjunction⟩

/-- On an Ω-spectrum the functor is the pre-homotopy fixed points: no replacement is needed. -/
theorem nonempty_iso_preHomotopyFixedPoints (X : GSpectrum.{u} G)
    (hX : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (X.suspensionHom k m)) :
    Nonempty ((homotopyFixedPointFunctor G hG).obj ((GSpectrum.toBorelHomotopyCategory G).obj X) ≅
      toHomotopyCategory.obj X.preHomotopyFixedPoints) :=
  (FoundationalLemmas.FixedPointValues.nonempty_iso_preHomotopyFixedPoints hG hX).map Iso.symm

/-- A spectrum with the trivial action is a retract, in `ho S`, of its homotopy fixed points. -/
theorem nonempty_retract_homotopyFixedPointFunctor (A : HomotopyCategory.{u}) :
    Nonempty (Retract A
      ((homotopyFixedPointFunctor G hG).obj ((trivialHomotopyFunctor G).obj A))) :=
  nonempty_retract_homotopyFixedPoints_trivial (compactReplacement hG) A

/-- For a trivial group homotopy fixed points are forgetting the action. -/
theorem nonempty_iso_forget_of_subsingleton [Subsingleton G] :
    Nonempty (homotopyFixedPointFunctor G hG ≅ hoUnderlying G) := by
  have h : trivialHomotopyFunctor G ⋙ hoUnderlying G = 𝟭 _ := trivial_comp_hoUnderlying G
  have h' : hoUnderlying G ⋙ trivialHomotopyFunctor G =
      𝟭 (GSpectrum.BorelHomotopyCategory.{u} G) := by
    refine Localization.Construction.uniq _ _ ?_
    change (GSpectrum.forget G ⋙ GSpectrum.trivial G) ⋙ GSpectrum.toBorelHomotopyCategory G = _
    have e : GSpectrum.forget G ⋙ GSpectrum.trivial G = 𝟭 (GSpectrum.{u} G) := by
      refine CategoryTheory.Functor.ext (fun X => ?_) fun X Y f => ?_
      · obtain ⟨X, act, h₁, h₂, h₃, h₄, h₅⟩ := X
        have : act = fun _ _ x => x := by
          funext n g x
          rw [Subsingleton.elim g 1]
          exact h₁ n x
        subst this
        rfl
      · apply GSpectrum.hom_ext
        have he : ∀ {A B : GSpectrum.{u} G} (p : A = B), GSpectrum.Hom.hom (eqToHom p) =
            eqToHom (congrArg GSpectrum.toSequentialSpectrum p) := by
          intro A B p
          subst p
          rfl
        simp only [GSpectrum.comp_hom, he]
        rfl
    rw [e]
    rfl
  exact ⟨Adjunction.rightAdjointUniq (compactReplacement hG).trivialAdjunction
    (CategoryTheory.Equivalence.mk (trivialHomotopyFunctor G) (hoUnderlying G)
      (eqToIso h.symm) (eqToIso h')).toAdjunction⟩

/-- For a finite discrete group the fixed points of a coinduced spectrum are the spectrum. -/
theorem nonempty_iso_coinduced [DiscreteTopology G] [Finite G] :
    Nonempty (hoCoinduced G ⋙ homotopyFixedPointFunctor G hG ≅ 𝟭 HomotopyCategory.{u}) :=
  nonempty_iso_homotopyFixedPoints_coinduced G (compactReplacement hG)

/-- For a non-trivial finite discrete group homotopy fixed points are not forgetting the action. -/
theorem isEmpty_iso_forget [DiscreteTopology G] [Finite G] [Nontrivial G] :
    IsEmpty (homotopyFixedPointFunctor G hG ≅ hoUnderlying G) :=
  isEmpty_iso_homotopyFixedPoints_forget G (compactReplacement hG)

/-- Being a right adjoint, the functor takes the point to a terminal object of `ho S`. -/
theorem nonempty_isTerminal_point :
    Nonempty (Limits.IsTerminal ((homotopyFixedPointFunctor G hG).obj
      ((GSpectrum.toBorelHomotopyCategory G).obj ((GSpectrum.trivial G).obj point.{u})))) :=
  have : (homotopyFixedPointFunctor G hG).IsRightAdjoint :=
    (compactReplacement hG).trivialAdjunction.isRightAdjoint
  ⟨Limits.IsTerminal.isTerminalObj (homotopyFixedPointFunctor G hG) _
    (GSpectrum.pointIsTerminalHo G)⟩

/-! ### Groups -/

omit [Group G] [IsTopologicalGroup G] in
/-- A compact Lie group satisfies the hypothesis: only its charts on `ℝ^d` matter. -/
theorem isEuclideanNeighborhoodRetract_of_lieGroup (d : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] : Topology.IsEuclideanNeighborhoodRetract G :=
  isEuclideanNeighborhoodRetract_of_chartedSpace G d

/-- The circle group satisfies the hypothesis. -/
theorem isEuclideanNeighborhoodRetract_circle : Topology.IsEuclideanNeighborhoodRetract Circle :=
  isEuclideanNeighborhoodRetract_of_chartedSpace Circle 1

/-- A finite discrete group satisfies the hypothesis. -/
theorem isEuclideanNeighborhoodRetract_of_finite (H : Type u) [TopologicalSpace H]
    [DiscreteTopology H] [Finite H] : Topology.IsEuclideanNeighborhoodRetract H :=
  isEuclideanNeighborhoodRetract_of_exists_chart H 0 fun x => ⟨
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => rfl
      left_inv' := fun _ hy => (Set.mem_singleton_iff.1 hy).symm
      right_inv' := fun _ _ => Subsingleton.elim _ _
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const }, rfl⟩

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- Every compact Lie group, that is every compact topological group charted on `ℝ^d`, has a
homotopy fixed point functor, right adjoint to the functor of the trivial action. -/
theorem exists_homotopyFixedPointFunctor_adjunction_of_chartedSpace (d : ℕ) [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] :
    ∃ hG : Topology.IsEuclideanNeighborhoodRetract G,
      Nonempty (trivialHomotopyFunctor G ⊣ homotopyFixedPointFunctor G hG) :=
  ⟨_, nonempty_trivialHomotopyFunctor_adjunction
    (isEuclideanNeighborhoodRetract_of_lieGroup (G := G) d)⟩

/-- The circle group has a homotopy fixed point functor, right adjoint to the functor of the
trivial action. -/
theorem exists_homotopyFixedPointFunctor_adjunction_circle :
    ∃ hG : Topology.IsEuclideanNeighborhoodRetract Circle,
      Nonempty (trivialHomotopyFunctor Circle ⊣ homotopyFixedPointFunctor Circle hG) :=
  exists_homotopyFixedPointFunctor_adjunction_of_chartedSpace 1

/-- For the group of order two the homotopy fixed points are not forgetting the action. -/
theorem isEmpty_iso_forget_units :
    IsEmpty (homotopyFixedPointFunctor ℤˣ (isEuclideanNeighborhoodRetract_of_finite ℤˣ) ≅
      hoUnderlying ℤˣ) :=
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  isEmpty_iso_forget _

end FoundationalLemmas.HomotopyFixedPointFunctorSanity
