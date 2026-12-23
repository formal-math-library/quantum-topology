import Canon.AlgebraicTopology.Quasicategory.Model.Covariant

open CategoryTheory Limits Opposite
open Simplicial HomotopicalAlgebra TypeCat

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Model.Covariant

section TruncatedSet

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (inj : Function.Injective j) (onto : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {u v} sq => ?_⟩
  -- Over each `t`, choose a preimage of `v t`, forced to be `u s` when `t` is the image of `s`.
  have pointwise : ∀ t : T, ∃ c : U, q c = v t ∧ ∀ s, j s = t → u s = c := by
    intro t
    by_cases ht : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := ht
      have comm := ConcreteCategory.congr_hom sq.w s
      exact ⟨u s, comm, fun s' hs' => by rw [inj hs']⟩
    · obtain ⟨c, hc⟩ := onto (v t)
      exact ⟨c, hc, fun s hs => (ht ⟨s, hs⟩).elim⟩
  choose d below above using pointwise
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext s
    exact (above (j s) s rfl).symm
  · ext t
    exact below t

/-- If the target of `j` is empty, then `j` lifts on the left against any map. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map counts
as one when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun P Q _ => (Nonempty P ↔ Nonempty Q)⟩

/-- The fibrations for the (−1)-truncated model structure: maps that are surjective or
have empty source. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun P _ k => IsEmpty P ∨ Function.Surjective k⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms, that is,
the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {P Q : Type} (k : P ⟶ Q) :
    weakEquivalences Type k ↔ (Nonempty P ↔ Nonempty Q) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {P Q : Type} (k : P ⟶ Q) :
    fibrations Type k ↔ IsEmpty P ∨ Function.Surjective k :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {P Q : Type} (k : P ⟶ Q) :
    cofibrations Type k ↔ Function.Injective k :=
  mono_iff_injective k

/-- Every (−1)-truncated trivial fibration is surjective. -/
theorem trunc_surjective_of_trivialFibration {P Q : Type} (k : P ⟶ Q)
    (triv : trivialFibrations Type k) : Function.Surjective k := by
  obtain ⟨fib, weq⟩ := triv
  refine fun b => ((trunc_fibrations_iff k).1 fib).elim (fun void => ?_) (fun onto => onto b)
  obtain ⟨a⟩ := ((trunc_weakEquivalences_iff k).1 weq).2 ⟨b⟩
  exact (void.false a).elim

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hk hl := ⟨fun a => hl.1 (hk.1 a), fun c => hk.2 (hl.2 c)⟩
  of_postcomp _ _ hl hkl := ⟨fun a => hl.2 (hkl.1 a), fun b => hkl.2 (hl.1 b)⟩
  of_precomp _ _ hk hkl := ⟨fun b => hkl.1 (hk.2 b), fun c => hk.1 (hkl.2 c)⟩

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret weq => by
    refine ⟨fun ⟨a⟩ => ?_, fun ⟨b⟩ => ?_⟩
    · obtain ⟨b'⟩ := weq.1 ⟨ret.i.left a⟩
      exact ⟨ret.r.right b'⟩
    · obtain ⟨a'⟩ := weq.2 ⟨ret.i.right b⟩
      exact ⟨ret.r.left a'⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret fib => by
    rcases fib with void | onto
    · exact Or.inl ⟨fun a => void.false (ret.i.left a)⟩
    · refine Or.inr fun b => ?_
      -- Include `b` in the larger map, lift it there, and retract the lift.
      obtain ⟨a, ha⟩ := onto (ret.i.right b)
      have comm := ConcreteCategory.congr_hom ret.r.w a
      have back := ConcreteCategory.congr_hom ret.retract_right b
      simp only [ConcreteCategory.comp_apply, Arrow.mk_hom] at comm back
      refine ⟨ret.r.left a, comm.trans ?_⟩
      rw [ha]
      exact back⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  obtain void | onto := (trunc_fibrations_iff q).1 (mem_fibrations q)
  · have weq := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    refine ⟨fun {u _} square => ?_⟩
    -- A point of `T` would give one of `S`, hence one of the empty type `U`.
    have noPoint : IsEmpty T := by
      refine ⟨fun t => ?_⟩
      obtain ⟨s⟩ := weq.2 ⟨t⟩
      exact void.false (u s)
    exact (types_hasLiftingProperty_of_isEmpty j q).sq_hasLift square
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) onto

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a, every map `P ⟶ Q` is a trivial cofibration followed by a fibration; the
middle object is `P ⊕ (P × Q)`. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {P Q} k => ⟨⟨P ⊕ (P × Q), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a => k a) (fun ab => ab.2)), by ext; rfl, ?_, ?_⟩⟩⟩
  · refine ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨fun ⟨a⟩ => ⟨Sum.inl a⟩, ?_⟩⟩
    rintro ⟨a | ab⟩
    · exact ⟨a⟩
    · exact ⟨ab.1⟩
  · rcases isEmpty_or_nonempty P with void | ⟨⟨a⟩⟩
    · exact Or.inl ⟨fun c => c.elim (fun a => void.false a) (fun ab => void.false ab.1)⟩
    · exact Or.inr fun b => ⟨Sum.inr (a, b), rfl⟩

/-- Axiom CM5b, every map `P ⟶ Q` is a cofibration followed by a trivial fibration; the
middle object is `P ⊕ Q`. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {P Q} k => ⟨⟨P ⊕ Q, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun a => k a) id), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨Or.inr fun b => ⟨Sum.inr b, rfl⟩,
      ⟨fun ⟨c⟩ => ⟨Sum.elim (fun a => k a) id c⟩, fun ⟨b⟩ => ⟨Sum.inr b⟩⟩⟩

/-- The (−1)-truncated model structure on `Type`. Its cofibrations are the injections, its weak
equivalences the maps `k : P ⟶ Q` for which `Nonempty P ↔ Nonempty Q`, and its fibrations the
maps that are surjective or start from the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The vertex functions of the cotensor `E^{Δ^•}`, as a simplicial type
`⦋n⦌ ↦ (Fin (n + 1) → E)` on which simplicial operators act by precomposition. -/
def vertexSimplicial (E : Type) : SimplicialObject Type where
  obj k := Fin (k.unop.len + 1) → E
  map α := ↾fun w => w ∘ α.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coaugmentation `E ⟶ (Fin (n + 1) → E)`, sending a point to the constant function
at it. -/
def vertexSimplicialι (E : Type) :
    (SimplicialObject.const Type).obj E ⟶ vertexSimplicial E where
  app _ := ↾fun e _ => e
  naturality _ _ _ := rfl

section Matching

variable (E : Type) (m : ℕ)

/-- The `0`-simplex of `Δᵐ` given by its vertex `a`. -/
abbrev vertexOf (a : Fin (m + 1)) : (Δ[m] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ a)

/-- The function on vertices read off from a matching family. At a vertex lying in `∂Δᵐ`
it takes the value of the family there; elsewhere, which happens only when `m = 0`, it is `e`. -/
noncomputable def matchingVertices (e : E)
    (fam : SimplicialObject.matchingObject m (vertexSimplicial E)) : Fin (m + 1) → E := by
  classical
  exact fun a => if ha : vertexOf m a ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj _ then
    ((∂Δ[m] : SSet.{0}).weightedLimObjObjπ (vertexSimplicial E) (j := op ⦋0⦌) ⟨_, ha⟩ fam) 0
  else e

/-- For inhabited `E`, each matching map of `(Fin (n + 1) → E)` is surjective. -/
theorem matchingMap_surjective (e : E) :
    Function.Surjective (SimplicialObject.matchingMap m (vertexSimplicial E)) := by
  intro fam
  refine ⟨matchingVertices E m e fam, ?_⟩
  -- Points of the matching object are maps out of `PUnit`, which the projections separate.
  let image : PUnit ⟶ SimplicialObject.matchingObject m (vertexSimplicial E) :=
    ↾fun _ => SimplicialObject.matchingMap m (vertexSimplicial E) (matchingVertices E m e fam)
  let given : PUnit ⟶ SimplicialObject.matchingObject m (vertexSimplicial E) := ↾fun _ => fam
  suffices same : image = given from ConcreteCategory.congr_hom same PUnit.unit
  refine Functor.weightedLimObjObj.hom_ext fun {c} x => ?_
  ext ⟨⟩
  refine funext fun a => ?_
  -- The vertex `a` of the simplex `x`, as a `0`-simplex of the boundary.
  let pt := (∂Δ[m] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ c.unop a).op x
  have pt_eq : pt =
      ⟨vertexOf m ((SSet.stdSimplex.objEquiv x.1).toOrderHom a), pt.2⟩ := by
    apply Subtype.ext
    apply Equiv.injective SSet.stdSimplex.objEquiv
    ext o
    fin_cases o
    rfl
  -- The family `fam` is compatible with restriction to that vertex.
  have restr := ConcreteCategory.congr_hom ((∂Δ[m] : SSet.{0}).weightedLimObjObj_w
    (F := vertexSimplicial E) x (SimplexCategory.const ⦋0⦌ c.unop a).op) fam
  have at_pt : (∂Δ[m] : SSet.{0}).weightedLimObjObjπ (vertexSimplicial E) x fam a =
      (∂Δ[m] : SSet.{0}).weightedLimObjObjπ (vertexSimplicial E) pt fam 0 :=
    congrFun restr 0
  -- Projecting the matching map at `x` gives restriction along `x`.
  have fac := ConcreteCategory.congr_hom ((∂Δ[m] : SSet.{0}).isLimitWeightedLimCone_fac
    (F := vertexSimplicial E) (Z := (vertexSimplicial E).obj (op ⦋m⦌))
    (fun _ w ↦ (vertexSimplicial E).map (SSet.stdSimplex.objEquiv w.1).op)
    (fun _ _ _ _ ↦ ((vertexSimplicial E).map_comp _ _).symm) x) (matchingVertices E m e fam)
  have along : (SimplicialObject.matchingMap m (vertexSimplicial E) ≫
      (∂Δ[m] : SSet.{0}).weightedLimObjObjπ (vertexSimplicial E) x)
        (matchingVertices E m e fam) =
      matchingVertices E m e fam ∘ (SSet.stdSimplex.objEquiv x.1).toOrderHom := fac
  refine (congrFun along a).trans ?_
  refine Eq.trans ?_ at_pt.symm
  have inBoundary := (congrArg Subtype.val pt_eq) ▸ pt.2
  rw [pt_eq]
  exact dif_pos inBoundary

end Matching

/-- The simplicial type `⦋n⦌ ↦ (Fin (n + 1) → E)` of vertex functions of `E^{Δ^•}` is a simplicial
resolution of `E` for the (−1)-truncated model structure on `Type`. The coaugmentations
`E ⟶ (Fin (n + 1) → E)` are weak equivalences, and the matching maps are fibrations, being
surjective when `E` is inhabited and having empty source otherwise. -/
noncomputable def vertexSimplicialResolution (E : Type) : SimplicialResolution E where
  obj := vertexSimplicial E
  ι := vertexSimplicialι E
  weakEquivalence_ι _ := ⟨⟨fun ⟨e⟩ => ⟨fun _ => e⟩, fun ⟨w⟩ => ⟨w 0⟩⟩⟩
  fibration_matchingMap k := by
    constructor
    refine (trunc_fibrations_iff _).2 ?_
    rcases isEmpty_or_nonempty E with void | inhab
    · exact Or.inl ⟨fun w => void.false (w 0)⟩
    · exact Or.inr (matchingMap_surjective E k inhab.some)

/-- Inhabitant: `Bool` is resolved, in the (−1)-truncated model structure on `Type`, by the
simplicial type `⦋n⦌ ↦ (Fin (n + 1) → Bool)` of vertex functions of the cotensor `Bool^{Δ^•}`.
Catalogue: ht-def-cosimplicial-resolution. -/
noncomputable def boolSimplicialResolution :
    SimplicialResolution Bool :=
  vertexSimplicialResolution Bool

/-- Non-degeneracy: level `1` of the resolution has four elements, so the resolution is not the
constant one. -/
theorem boolSimplicialResolution_card_one : Nat.card
    (boolSimplicialResolution.obj.obj (op ⦋1⦌)) = 4 := by
  have four : Nat.card (Fin 2 → Bool) = 4 := by simp
  exact four

end TruncatedSet

end HT.Witnesses.AlgebraicTopology.Quasicategory.Model.Covariant
