import Canon.Lemmas.Cluster.TorusGluingField

/-!
# Existence of the scheme glued from copies of the torus along positive birational maps

A family of positive birational automorphisms `P v` of the split torus `(G_m)^I`, indexed by a
set `V` with a root at which the automorphism is the identity, gives a positive space with one
torus for each element of `V`, and the scheme glued from the tori of a positive space exists.
So a scheme glued from copies of the torus along the birational maps whose coordinates are the
pullbacks of the coordinates along the `P v` exists.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I] {V : Type}

/-- The positive space of a family `P` of positive birational automorphisms of the torus
`(G_m)^I`: one copy of the torus for each element of `V`, and from the copy of `a` to the copy
of `b` the birational map `(P a)⁻¹` followed by `P b`. -/
def familySpace (root : V)
    (P : V → PositiveBirationalIso (positiveTorus I) (positiveTorus I)) : PositiveSpace.{0} :=
  letI : Groupoid (Codiscrete V) := Groupoid.ofHomUnique fun {_ _} => Codiscrete.uniqueHom _ _
  haveI : IsConnected (Codiscrete V) :=
    IsConnected.of_induct (j₀ := ⟨root⟩) fun _ h0 h j =>
      (h (j₁ := ⟨root⟩) (j₂ := j) ⟨⟩).1 h0
  { G := Codiscrete V
    ψ :=
      { obj := fun _ => (positiveTorus I : PositiveTorus.Birational)
        map := fun {a b} _ =>
          (⟨(P b.as).pullback.trans (P a.as).pullback.symm,
            fun _ hx => (P a.as).mapsTo_pullback_symm ((P b.as).mapsTo_pullback hx),
            fun _ hx => (P b.as).mapsTo_pullback_symm ((P a.as).mapsTo_pullback hx)⟩ :
            PositiveBirationalIso (positiveTorus I) (positiveTorus I))
        map_id := fun a => PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
          (P a.as).pullback.symm_apply_apply x
        map_comp := fun {a b e} _ _ => PositiveBirationalIso.ext <| RingEquiv.ext fun x => by
          show (P a.as).pullback.symm ((P e.as).pullback x) =
            (P a.as).pullback.symm ((P b.as).pullback ((P b.as).pullback.symm
              ((P e.as).pullback x)))
          rw [RingEquiv.apply_symm_apply] } }

variable (root : V) (P : V → PositiveBirationalIso (positiveTorus I) (positiveTorus I))

/-- The object of the root in the positive space of a family. -/
def familySpace.base : (familySpace root P).G :=
  (⟨root⟩ : Codiscrete V)

/-- The index of the chart of `v` in a gluing of the positive space of a family. -/
def familySpace.index (v : V) :
    Σ α : (familySpace root P).G, α ⟶ familySpace.base root P :=
  ⟨(⟨v⟩ : Codiscrete V), (⟨⟩ : Unit)⟩

omit [DecidableEq I] in
theorem familySpace.index_surjective (c : Σ α : (familySpace root P).G,
    α ⟶ familySpace.base root P) : ∃ v, familySpace.index root P v = c :=
  ⟨c.1.as, rfl⟩

omit [DecidableEq I] in
/-- The transition of the positive space of a family between two charts. -/
theorem familySpace.pullback_map (v w : V) (F : (torusScheme ℚ (I → ℤ)).functionField) :
    ((familySpace root P).ψ.map ((familySpace.index root P v).2 ≫
      Groupoid.inv (familySpace.index root P w).2)).pullback F =
      (P v).pullback.symm ((P w).pullback F) :=
  rfl

/-- A scheme glued from copies of the torus along the birational maps of a family of positive
birational automorphisms of the torus exists. -/
theorem exists_isTorusGluing (hroot : ∀ F, (P root).pullback F = F)
    (c : V → I → (torus I).functionField)
    (hc : ∀ v i, latticeTorus.functionFieldEquiv (I → ℤ) (c v i) =
      (P v).pullback (rationalCoordinate i)) :
    ∃ (X : Scheme.{0}) (ι : V → (torus I ⟶ X)), IsTorusGluing root c X ι := by
  let G := PositiveSpace.gluedScheme (familySpace root P) (familySpace.base root P)
  let ι : V → (torus I ⟶ G.toScheme) := fun v => G.chart (familySpace.index root P v)
  have hι (v : V) : IsOpenImmersion (ι v) := G.isOpenImmersion (familySpace.index root P v)
  have hrel (v w : V) (F : G.toScheme.functionField) :
      latticeTorus.functionFieldEquiv (I → ℤ) ((ι v).functionFieldPullback.hom F) =
        (P v).pullback.symm ((P w).pullback
          (latticeTorus.functionFieldEquiv (I → ℤ) ((ι w).functionFieldPullback.hom F))) :=
    G.pullback_chart (familySpace.index root P w) (familySpace.index root P v) F
  refine ⟨G.toScheme, ι, G.isIntegral, hι, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    rw [← G.iSup_opensRange]
    refine iSup_le fun c => ?_
    obtain ⟨v, rfl⟩ := familySpace.index_surjective root P c
    exact le_iSup (fun v => (ι v).opensRange) v
  · intro v i
    obtain ⟨F, hF⟩ :=
      GluedComparison.functionFieldPullback_surjective (ι v) (torus.coordinate i)
    refine ⟨F, hF, (latticeTorus.functionFieldEquiv (I → ℤ)).injective ?_⟩
    rw [hrel root v F, hF, functionFieldEquiv_coordinate, hc, ← hroot ((P root).pullback.symm _),
      RingEquiv.apply_symm_apply]
  · intro v w U hU φ hφ h
    refine @PositiveSpace.GluedScheme.maximal (familySpace root P) (familySpace.base root P) G
      (familySpace.index root P w) (familySpace.index root P v) U hU φ hφ fun F' => ?_
    obtain ⟨F, rfl⟩ := GluedComparison.functionFieldPullback_surjective (ι w) F'
    refine (h F).trans (congrArg _ ?_)
    exact ((latticeTorus.functionFieldEquiv (I → ℤ)).eq_symm_apply).2 (hrel v w F)

end CoordinateSeed

end Cluster
