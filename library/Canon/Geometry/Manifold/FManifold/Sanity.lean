import Canon.Geometry.Manifold.FManifold
import Canon.Lemmas.Manifold.InclusionSite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for `F`-manifolds

* The example: for a space `X` the continuous maps to `X` form a stack on `Man_d`, whose
  `F`-manifolds are the `d`-manifolds with a continuous map to `X`.
* Values: for `X` a point an `F`-manifold is a `d`-manifold and nothing more; for `X` empty only
  empty manifolds carry an `F`-structure, so `ℝ^d` is not the underlying manifold of an
  `F`-manifold; for `X` two discrete points `ℝ^d` underlies exactly two `F`-manifolds, the two
  constant maps, which differ although their underlying manifolds agree.
* A pseudofunctor that is not a stack on `Man_d`: the constant presheaf with value `Bool`.
* The `F`-manifolds of a stack `F` are the objects of the fibred category of `F`, Mathlib's
  contravariant Grothendieck construction.
* `F`-structures glue along open covers, uniquely up to isomorphism.
-/

namespace FManifoldTests

universe w v u

open CategoryTheory Opposite ManifoldWithInclusions

noncomputable section

/-- The Euclidean space `ℝ^d`, a `d`-manifold. -/
abbrev euclidean (d : ℕ) : ManifoldWithInclusions.{0} d :=
  ⟨EuclideanSpace ℝ (Fin d)⟩

/-- The empty `d`-manifold, the empty open subset of `ℝ^d`. -/
abbrev empty (d : ℕ) : ManifoldWithInclusions.{0} d :=
  ofOpens (euclidean d) ⊥

/-- The stack of maps to a space `X` on the `d`-manifolds: the fibre over `M` is the discrete
category on the continuous maps `M → X`. -/
abbrev mapsStack (d : ℕ) (X : Type) [TopologicalSpace X] :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  (continuousMaps d X ⋙ typeToCat.{0}).toPseudofunctor'

/-- A `d`-manifold with a continuous map to `X`, as an `F`-manifold for the stack of maps to
`X`. -/
abbrev ofMap {d : ℕ} {X : Type} [TopologicalSpace X] (M : ManifoldWithInclusions.{0} d)
    (s : C(M, X)) : FManifold (mapsStack d X) :=
  ⟨M, ⟨s⟩⟩

/-- The map of an `F`-manifold for the stack of maps to `X`. -/
abbrev map {d : ℕ} {X : Type} [TopologicalSpace X] (Y : FManifold (mapsStack d X)) :
    C(Y.base, X) :=
  Y.str.as

/-- Two maps to `X` on the same manifold give different `F`-manifolds: the `F`-structure is part
of an `F`-manifold. -/
theorem ofMap_const_ne (d : ℕ) :
    ofMap (euclidean d) (ContinuousMap.const _ true) ≠
      ofMap (euclidean d) (ContinuousMap.const _ false) := by
  intro h
  have h₁ : HEq (⟨ContinuousMap.const _ true⟩ : Discrete C(euclidean d, Bool))
      (⟨ContinuousMap.const _ false⟩ : Discrete C(euclidean d, Bool)) :=
    congr_arg_heq FManifold.str h
  have h₂ := congrArg (fun s : Discrete C(euclidean d, Bool) ↦ s.as 0) (eq_of_heq h₁)
  simp at h₂

/-- For the stack of maps to a point an `F`-manifold is a `d`-manifold and nothing more. -/
theorem bijective_base_punit (d : ℕ) :
    Function.Bijective (FManifold.base : FManifold (mapsStack d PUnit) → _) := by
  refine ⟨?_, fun M ↦ ⟨ofMap M (ContinuousMap.const _ PUnit.unit), rfl⟩⟩
  rintro ⟨M, ⟨s⟩⟩ ⟨N, ⟨t⟩⟩ h
  obtain rfl : M = N := h
  have : s = t := ContinuousMap.ext fun _ ↦ rfl
  rw [this]

/-- For the stack of maps to the empty space only the empty manifolds carry an `F`-structure. -/
theorem isEmpty_base_pempty (d : ℕ) (Y : FManifold (mapsStack d PEmpty)) : IsEmpty Y.base :=
  ⟨fun y ↦ (map Y y).elim⟩

/-- `ℝ^d` carries no `F`-structure for the stack of maps to the empty space. -/
theorem base_ne_euclidean_pempty (d : ℕ) (Y : FManifold (mapsStack d PEmpty)) :
    Y.base ≠ euclidean d := by
  intro h
  have := isEmpty_base_pempty d Y
  rw [h] at this
  exact this.false (0 : EuclideanSpace ℝ (Fin d))

/-- The empty `d`-manifold carries an `F`-structure for the stack of maps to the empty space. -/
theorem exists_base_eq_empty_pempty (d : ℕ) :
    ∃ Y : FManifold (mapsStack d PEmpty), Y.base = empty d :=
  ⟨ofMap (empty d) ⟨fun y ↦ (y.2 : False).elim,
    continuous_iff_continuousAt.2 fun y ↦ (y.2 : False).elim⟩, rfl⟩

/-- Over `ℝ^d` there are exactly two `F`-manifolds for the stack of maps to a two-point discrete
space: the two constant maps. -/
theorem card_base_eq_euclidean_bool (d : ℕ) :
    Nat.card {Y : FManifold (mapsStack d Bool) // Y.base = euclidean d} = 2 := by
  have e : Bool ≃ {Y : FManifold (mapsStack d Bool) // Y.base = euclidean d} :=
    Equiv.ofBijective (fun b ↦ ⟨ofMap (euclidean d) (ContinuousMap.const _ b), rfl⟩) <| by
      constructor
      · intro b c h
        have h₁ : HEq (⟨ContinuousMap.const _ b⟩ : Discrete C(euclidean d, Bool))
            (⟨ContinuousMap.const _ c⟩ : Discrete C(euclidean d, Bool)) :=
          congr_arg_heq FManifold.str (congrArg Subtype.val h)
        simpa using congrArg (fun s : Discrete C(euclidean d, Bool) ↦ s.as 0) (eq_of_heq h₁)
      · rintro ⟨⟨M, ⟨s⟩⟩, h⟩
        obtain rfl : M = euclidean d := h
        refine ⟨s 0, Subtype.ext ?_⟩
        have : ContinuousMap.const (euclidean d) (s 0) = s :=
          ContinuousMap.ext fun x ↦ PreconnectedSpace.constant inferInstance s.continuous
        change ofMap (euclidean d) (ContinuousMap.const _ (s 0)) = ofMap (euclidean d) s
        rw [this]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The constant presheaf with value `Bool`, as a pseudofunctor of discrete categories. -/
abbrev constBool (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  ((Functor.const (ManifoldWithInclusions.{0} d)ᵒᵖ).obj Bool ⋙ typeToCat.{0}).toPseudofunctor'

/-- The constant presheaf with value `Bool` is not a stack on `Man_d`, so it has no
`F`-manifolds: the empty family covers the empty manifold, over which the two sections would have
to agree. -/
theorem not_isStack_constBool (d : ℕ) : ¬ (constBool d).IsStack (grothendieckTopology d) := by
  intro h
  have hcov : (⊥ : Sieve (empty d)) ∈ grothendieckTopology d (empty d) := by
    rw [mem_grothendieckTopology_iff]
    exact fun x ↦ (x.2 : False).elim
  have hs := (constBool d).isStackFor' ⊥ hcov
  rw [Pseudofunctor.isStackFor_iff] at hs
  let a : (constBool d).obj ⟨op (empty d)⟩ := (⟨true⟩ : Discrete Bool)
  let b : (constBool d).obj ⟨op (empty d)⟩ := (⟨false⟩ : Discrete Bool)
  let G := (constBool d).toDescentData
    (fun f : (⊥ : Sieve (empty d)).arrows.category ↦ f.obj.hom)
  have e : G.obj a ≅ G.obj b :=
    Pseudofunctor.DescentData.isoMk (fun i ↦ (i.property : False).elim)
      (fun _ _ i _ _ _ _ _ ↦ (i.property : False).elim)
  have hab : (⟨true⟩ : Discrete Bool) = ⟨false⟩ :=
    Discrete.ext (Discrete.eq_of_hom (G.preimageIso e).hom)
  simp at hab

section General

variable {d : ℕ} (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{u} d)ᵒᵖ) Cat.{v, w})
  [F.IsStack (grothendieckTopology d)]

/-- The `F`-manifolds are the objects of the fibred category over `Man_d` that Mathlib attaches to
the pseudofunctor `F`, the contravariant Grothendieck construction. -/
theorem bijective_coGrothendieck :
    Function.Bijective (fun Y : FManifold F ↦ (⟨Y.base, Y.str⟩ : F.CoGrothendieck)) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl, fun ⟨M, s⟩ ↦ ⟨⟨M, s⟩, rfl⟩⟩

/-- `F`-structures glue: for a family of inclusions into `M` whose images cover `M`, every descent
datum of `F` along the family is that of the restrictions of an `F`-manifold `(M, s)`. -/
theorem exists_eq_mk_of_descentData {M : ManifoldWithInclusions.{u} d} {ι : Type*}
    {U : ι → ManifoldWithInclusions.{u} d} (f : ∀ i, U i ⟶ M)
    (hf : ∀ x : M, ∃ i, x ∈ Set.range (Hom.toFun (f i))) (D : F.DescentData f) :
    ∃ (Y : FManifold F) (s : F.obj ⟨op M⟩),
      Y = ⟨M, s⟩ ∧ Nonempty ((F.toDescentData f).obj s ≅ D) := by
  have hcov : Sieve.ofArrows _ f ∈ grothendieckTopology d M := by
    rw [mem_grothendieckTopology_iff]
    intro x
    obtain ⟨i, hi⟩ := hf x
    exact ⟨U i, f i, Sieve.ofArrows_mk _ _ i, hi⟩
  have := F.isEquivalence_toDescentData f hcov
  exact ⟨⟨M, (F.toDescentData f).objPreimage D⟩, _, rfl, ⟨(F.toDescentData f).objObjPreimageIso D⟩⟩

/-- The glued `F`-structure is unique up to isomorphism: an `F`-structure `t` on the underlying
manifold of an `F`-manifold `Y` whose restrictions to a covering family of inclusions are
compatibly isomorphic to those of the `F`-structure of `Y` is isomorphic to it. -/
theorem nonempty_str_iso_of_toDescentData_iso (Y : FManifold F) {ι : Type*}
    {U : ι → ManifoldWithInclusions.{u} d} (f : ∀ i, U i ⟶ Y.base)
    (hf : ∀ x : Y.base, ∃ i, x ∈ Set.range (Hom.toFun (f i))) (t : F.obj ⟨op Y.base⟩)
    (e : (F.toDescentData f).obj Y.str ≅ (F.toDescentData f).obj t) : Nonempty (Y.str ≅ t) := by
  have hcov : Sieve.ofArrows _ f ∈ grothendieckTopology d Y.base := by
    rw [mem_grothendieckTopology_iff]
    intro x
    obtain ⟨i, hi⟩ := hf x
    exact ⟨U i, f i, Sieve.ofArrows_mk _ _ i, hi⟩
  have := F.isEquivalence_toDescentData f hcov
  exact ⟨(F.toDescentData f).preimageIso e⟩

end General

end

end FManifoldTests
