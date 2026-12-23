/-
The bracket of a tangle diagram placed into an arc diagram.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.CubeReorder
import Canon.Lemmas.BarNatan.CubeOperation
import Canon.Lemmas.BarNatan.WireAct

/-!
# The bracket of a composite tangle diagram

Let `D` be an arc diagram and let `T i` be tangle diagrams placed into its holes.  The cube of
smoothings and cobordisms of the composite diagram `D.wireAct hD T` is, up to the renaming of its
coordinates and up to natural isomorphisms of its vertices, the cube that the planar composition
along `D` makes out of the cubes of the `T i`.  Hence the bracket of the composite diagram is
isomorphic to the complex that `D` induces on the brackets of the pieces, in the sense of
`BarNatan.complexOperation` (Bar-Natan, *Khovanov's homology for tangles and cobordisms*,
Theorem 2, part 3), and a homotopy equivalence between the brackets of two diagrams placed into
one hole extends to the composite diagrams (the step of the invariance theorem that performs a
Reidemeister move inside a larger diagram).

The results are stated for a functor `F` on the categories `Cob3l` that is additive in each slot
and realises the planar composition along `D` through natural isomorphisms `θ`, and for natural
isomorphisms `ψ` from the two-stage planar composition to the composition along the substituted
diagram with renumbered holes; `BarNatan.ArcDiagram.exists_nested_iso_reindex_subst` builds `ψ`
from the associativity and the renumbering isomorphisms of planar composition.

## Main results

* `BarNatan.ArcDiagram.numNegative_wireActOriented`: negative crossings add up.
* `BarNatan.ArcDiagram.isCommCube_act`: the cube of a composite diagram is commutative.
* `BarNatan.ArcDiagram.nonempty_bracket_wireActOriented_iso`: the bracket of a composite diagram is
  the operation applied to the brackets of the pieces.
* `BarNatan.ArcDiagram.nonempty_iso_bracket_wireActOriented`: a move inside a larger diagram.
* `BarNatan.KomH.nonempty_iso_iff`: isomorphism modulo homotopy is homotopy equivalence.
-/

open CategoryTheory

namespace BarNatan

section Count

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The crossings of a composite tangle diagram are the crossings of its pieces. -/
def ArcDiagram.actCrossingEquiv {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (T : ∀ i, TangleDiagram (ks i)) :
    (Σ i, Fin (T i).numCrossings) ≃ Fin (D.wireAct hD T).numCrossings :=
  finSigmaFinEquiv

/-- The number of negative crossings of a composite oriented tangle diagram is the sum of the
numbers of negative crossings of its pieces. -/
theorem ArcDiagram.numNegative_wireActOriented
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) :
    (D.wireActOriented hD hO T).numNegative = ∑ i, (T i).numNegative := by
  unfold OrientedTangleDiagram.numNegative
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
    if (T i).sign j = -1 then 1 else 0)]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

/-- The map of the cube of a tangle diagram from a state to itself is the identity. -/
theorem TangleDiagram.cubeEdgeMap_self {k : ℕ} (T : TangleDiagram k) (hO : T.HasComposedArcs)
    (u : T.State) : T.cubeEdgeMap u u = 𝟙 _ :=
  (congrArg Cob3l.homMk (T.cubeCob_self hO u)).trans (Cob3l.homMk_id _)

end Count

/-- A cobordism with a two-sided inverse is an isomorphism of `Cob3l`. -/
noncomputable def Cob3l.isoMk {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O) (h : C.comp C' = Cobordism.id O) (h' : C'.comp C = Cobordism.id O') :
    Cob3l.of O ≅ Cob3l.of O' where
  hom := Cob3l.homMk C
  inv := Cob3l.homMk C'
  hom_inv_id := by rw [Cob3l.homMk_comp, h, Cob3l.homMk_id]
  inv_hom_id := by rw [Cob3l.homMk_comp, h', Cob3l.homMk_id]

section Cube

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {C : Type*} [Category C]

/-- A cube that is isomorphic to a commutative cube, through isomorphisms at the vertices that
commute with the maps along the edges, is commutative. -/
theorem IsCommCube.of_isCubeHom {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} (he : IsCommCube e) (α : ∀ s, X s ≅ X' s)
    (hα : IsCubeHom e e' fun s => (α s).hom) : IsCommCube e' := by
  intro s s₁ s₂ t h₁ h₂ h₃ h₄
  have key : ∀ u v w, IsCubeEdge u v → IsCubeEdge v w →
      e' u v ≫ e' v w = (α u).inv ≫ (e u v ≫ e v w) ≫ (α w).hom := by
    intro u v w huv hvw
    have h1 : e u v ≫ (α v).hom = (α u).hom ≫ e' u v := hα u v huv
    have h2 : e v w ≫ (α w).hom = (α v).hom ≫ e' v w := hα v w hvw
    rw [Category.assoc, h2, ← Category.assoc (e u v), h1, Category.assoc,
      Iso.inv_hom_id_assoc]
  rw [key s s₁ t h₁ h₂, key s s₂ t h₃ h₄, he s s₁ s₂ t h₁ h₂ h₃ h₄]

/-- A cube is commutative as soon as it is commutative after renaming its coordinates. -/
theorem IsCommCube.of_reindex (f : ι ≃ ι') {X : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (h : IsCommCube (X := fun s => X (cubeReindex f s))
      (fun s s' => e (cubeReindex f s) (cubeReindex f s'))) : IsCommCube e := by
  intro s s₁ s₂ t h₁ h₂ h₃ h₄
  obtain ⟨s, rfl⟩ := cubeReindex_surjective f s
  obtain ⟨s₁, rfl⟩ := cubeReindex_surjective f s₁
  obtain ⟨s₂, rfl⟩ := cubeReindex_surjective f s₂
  obtain ⟨t, rfl⟩ := cubeReindex_surjective f t
  exact h s s₁ s₂ t ((isCubeEdge_cubeReindex f).1 h₁) ((isCubeEdge_cubeReindex f).1 h₂)
    ((isCubeEdge_cubeReindex f).1 h₃) ((isCubeEdge_cubeReindex f).1 h₄)

end Cube

section Nested

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Natural isomorphisms of cobordisms, from the two-stage planar composition to the composition
along the substituted diagram and from the latter to the composition along the substituted
diagram with renamed holes, compose to natural isomorphisms of `Cob3l`. -/
theorem ArcDiagram.exists_nested_iso_reindex_subst (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (e : (Σ i, κ i) ≃ ι')
    (h3 : ∃ (ρ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩)
          ((D.subst E).smoothing O))
      (ρ' : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism ((D.subst E).smoothing O)
          (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
          (ρ O).comp ((D.subst E).map C) =
            (D.map fun i => (E i).map fun j => C ⟨i, j⟩).comp (ρ O'))
    (h5 : ∃ (ρ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism ((D.subst E).smoothing O)
          (((D.subst E).reindex e).smoothing fun c => O (e.symm c)))
      (ρ' : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism (((D.subst E).reindex e).smoothing fun c => O (e.symm c))
          ((D.subst E).smoothing O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
          (ρ O).comp (((D.subst E).reindex e).map fun c => C (e.symm c)) =
            ((D.subst E).map C).comp (ρ O')) :
    ∃ ψ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩) ≅
          Cob3l.of (((D.subst E).reindex e).smoothing fun c => O (e.symm c)),
      ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
        (ψ O).hom ≫ Cob3l.homMk (((D.subst E).reindex e).map fun c => C (e.symm c)) =
          Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) ≫ (ψ O').hom := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := h3
  obtain ⟨σ, σ', h1', h2', hn'⟩ := h5
  refine ⟨fun O => Cob3l.isoMk (ρ O) (ρ' O) (h1 O) (h2 O) ≪≫
    Cob3l.isoMk (σ O) (σ' O) (h1' O) (h2' O), fun O O' C => ?_⟩
  change (Cob3l.homMk (ρ O) ≫ Cob3l.homMk (σ O)) ≫ _ = _ ≫ Cob3l.homMk (ρ O') ≫ Cob3l.homMk (σ O')
  rw [Category.assoc, Cob3l.homMk_comp (σ O), hn', ← Cob3l.homMk_comp, ← Category.assoc,
    Cob3l.homMk_comp (ρ O), hn, ← Cob3l.homMk_comp, Category.assoc]

end Nested

section Act

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- The smoothings of the crossings of the pieces of a composite tangle diagram in a state. -/
def ArcDiagram.actSmoothing (T : ∀ i, TangleDiagram (ks i))
    (s : (Σ i, Fin (T i).numCrossings) → Bool) (x : Σ i, Fin (T i).numCrossings) : Smoothing 4 :=
  crossingSmoothing ((T x.1).oddOver x.2) (s x)

/-- The cobordisms at the crossings of the pieces of a composite tangle diagram between two
states. -/
def ArcDiagram.actCob (T : ∀ i, TangleDiagram (ks i))
    (s t : (Σ i, Fin (T i).numCrossings) → Bool) (x : Σ i, Fin (T i).numCrossings) :
    Cobordism (ArcDiagram.actSmoothing T s x) (ArcDiagram.actSmoothing T t x) :=
  crossingCob ((T x.1).oddOver x.2) (s x) (t x)

variable (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable) (T : ∀ i, TangleDiagram (ks i))
  (F : (∀ i, Cob3l (ks i)) ⥤ Cob3l k)
  (θ : ∀ P : ∀ i, Smoothing (ks i), F.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
  (hθ : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
    F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom = (θ P).hom ≫ Cob3l.homMk (D.map C))
  (ψ : ∀ O : (Σ i, Fin (T i).numCrossings) → Smoothing 4,
    Cob3l.of (D.smoothing fun i => (T i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
      Cob3l.of (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).smoothing
        fun c => O (finSigmaFinEquiv.symm c)))
  (hψ : ∀ (O O' : (Σ i, Fin (T i).numCrossings) → Smoothing 4)
    (C : ∀ x, Cobordism (O x) (O' x)),
    (ψ O).hom ≫ Cob3l.homMk (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).map
        fun c => C (finSigmaFinEquiv.symm c)) =
      Cob3l.homMk (D.map fun i => (T i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ O').hom)

/-- The isomorphism, at a vertex, between the cube that the operation of an arc diagram makes
out of the cubes of tangle diagrams and the cube of the composite tangle diagram. -/
noncomputable def ArcDiagram.actCubeIso (s : (Σ i, Fin (T i).numCrossings) → Bool) :
    operationCubeObj F (fun i (u : (T i).State) => Cob3l.of ((T i).smoothing u)) s ≅
      Cob3l.of ((D.wireAct hD T).smoothing (cubeReindex (D.actCrossingEquiv hD T) s)) :=
  θ (fun i => (T i).smoothing (cubeSlice s i)) ≪≫ ψ (ArcDiagram.actSmoothing T s)

include hθ hψ in
/-- The isomorphisms `ArcDiagram.actCubeIso` commute with the maps of the two cubes. -/
theorem ArcDiagram.actCubeIso_comm (s t : (Σ i, Fin (T i).numCrossings) → Bool) :
    operationCubeEdge F (fun i => (T i).cubeEdgeMap) s t ≫ (D.actCubeIso hD T F θ ψ t).hom =
      (D.actCubeIso hD T F θ ψ s).hom ≫ (D.wireAct hD T).cubeEdgeMap
        (cubeReindex (D.actCrossingEquiv hD T) s) (cubeReindex (D.actCrossingEquiv hD T) t) :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (fun m => m ≫ (ψ (ArcDiagram.actSmoothing T t)).hom)
      (hθ (fun i => (T i).smoothing (cubeSlice s i)) (fun i => (T i).smoothing (cubeSlice t i))
        (fun i => (T i).cubeCob (cubeSlice s i) (cubeSlice t i)))).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (fun m => (θ fun i => (T i).smoothing (cubeSlice s i)).hom ≫ m)
      (hψ (ArcDiagram.actSmoothing T s) (ArcDiagram.actSmoothing T t)
        (ArcDiagram.actCob T s t)).symm).trans (Category.assoc _ _ _).symm

include hθ hψ in
/-- The cube of a composite tangle diagram is commutative when the cubes of the pieces are. -/
theorem ArcDiagram.isCommCube_act (hT : ∀ i, IsCommCube (T i).cubeEdgeMap)
    (hdiag : ∀ i (u : (T i).State), (T i).cubeEdgeMap u u = 𝟙 _) :
    IsCommCube (D.wireAct hD T).cubeEdgeMap :=
  IsCommCube.of_reindex (D.actCrossingEquiv hD T)
    ((isCommCube_operationCubeEdge F (fun i => (T i).cubeEdgeMap) hT hdiag).of_isCubeHom
      (D.actCubeIso hD T F θ ψ) fun s t _ => D.actCubeIso_comm hD T F θ hθ ψ hψ s t)

include hθ hψ in
/-- **The formal complex of the cube of a composite tangle diagram is the operation applied to
the formal complexes of the cubes of the pieces**, for every functor `F` on cobordisms that is
additive in each slot and realises the planar composition along `D`, and for all auxiliary
orders and shifts. -/
theorem ArcDiagram.nonempty_cubeComplex_act_iso (hF : IsSlotAdditive F)
    (hT : ∀ i, IsCommCube (T i).cubeEdgeMap)
    (hdiag : ∀ i (u : (T i).State), (T i).cubeEdgeMap u u = 𝟙 _)
    (hA : IsCommCube (D.wireAct hD T).cubeEdgeMap)
    (lo : LinearOrder (D.wireAct hD T).Crossing) (so : LinearOrder (D.wireAct hD T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State)
    (shift : Fin d → ℤ) :
    Nonempty ((⟨cubeComplex (D.wireAct hD T).cubeEdgeMap hA lo so (∑ i, shift i),
        finiteLength_cubeComplex _ hA lo so _⟩ : Kom (Mat_ (Cob3l k))) ≅
      complexOperation F fun i =>
        ⟨cubeComplex (T i).cubeEdgeMap (hT i) (lo' i) (so' i) (shift i),
          finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _⟩) := by
  have hE := isCommCube_operationCubeEdge F (fun i => (T i).cubeEdgeMap) hT hdiag
  let lo₁ : LinearOrder (Σ i, Fin (T i).numCrossings) :=
    @LinearOrder.lift' _ _ lo (D.actCrossingEquiv hD T) (D.actCrossingEquiv hD T).injective
  let so₁ : LinearOrder ((Σ i, Fin (T i).numCrossings) → Bool) :=
    @LinearOrder.lift' _ _ so (cubeReindex (D.actCrossingEquiv hD T))
      (cubeReindex_injective (D.actCrossingEquiv hD T))
  have i3 := cubeComplexReindexIso (D.actCrossingEquiv hD T) hA lo₁ lo (fun _ _ => Iff.rfl) so₁ so
    (∑ i, shift i)
  have i2 := cubeComplexMapIso hE (hA.reindex (D.actCrossingEquiv hD T)) (D.actCubeIso hD T F θ ψ)
    (fun s t _ => D.actCubeIso_comm hD T F θ hθ ψ hψ s t) lo₁ so₁ (∑ i, shift i)
  obtain ⟨i1⟩ := nonempty_cubeComplex_iso (operationCubeEdge F fun i => (T i).cubeEdgeMap) hE
    (sigmaLexOrder lo') lo₁ so₁ so₁ (∑ i, shift i)
  have i4 := complexOperationCubeIso (fun i => (T i).cubeEdgeMap) hT lo' so' shift hF hdiag hE
    (sigmaLexOrder lo') (sigmaLexOrder_lt_of_lt lo') (sigmaLexOrder_lt_iff lo') so₁
    (fun i => finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _)
    (finiteLength_cubeComplex _ hE _ so₁ _)
  exact ⟨(ObjectProperty.isoMk _ (i3.symm ≪≫ i2.symm ≪≫ i1.symm)) ≪≫ i4.symm⟩

end Act

section Bracket

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
  (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
  (F : (∀ i, Cob3l (ss i).length) ⥤ Cob3l s.length)
  (θ : ∀ P : ∀ i, Smoothing (ss i).length,
    F.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
  (hθ : ∀ (P P' : ∀ i, Smoothing (ss i).length) (C : ∀ i, Cobordism (P i) (P' i)),
    F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom = (θ P).hom ≫ Cob3l.homMk (D.map C))
  (ψ : ∀ O : (Σ i, Fin (T i).numCrossings) → Smoothing 4,
    Cob3l.of (D.smoothing fun i => (T i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
      Cob3l.of (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).smoothing
        fun c => O (finSigmaFinEquiv.symm c)))
  (hψ : ∀ (O O' : (Σ i, Fin (T i).numCrossings) → Smoothing 4)
    (C : ∀ x, Cobordism (O x) (O' x)),
    (ψ O).hom ≫ Cob3l.homMk (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).map
        fun c => C (finSigmaFinEquiv.symm c)) =
      Cob3l.homMk (D.map fun i => (T i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ O').hom)

include hθ hψ in
/-- **The bracket of a composite tangle diagram is the operation applied to the brackets of the
pieces**: for an oriented arc diagram `D`, a functor `F` on cobordisms additive in each slot
that realises the planar composition along `D`, and oriented tangle diagrams `T i` whose cubes
are commutative with identities on the diagonal, the bracket of the diagram obtained by placing
the `T i` into the holes of `D` is isomorphic, as a formal complex, to the complex that `F`
induces on the brackets of the `T i`; this holds for all the auxiliary orders. -/
theorem ArcDiagram.nonempty_bracket_wireActOriented_iso (hF : IsSlotAdditive F)
    (hT : ∀ i, IsCommCube (T i).cubeEdgeMap)
    (hdiag : ∀ i (u : (T i).State), (T i).cubeEdgeMap u u = 𝟙 _)
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (bracket (D.wireActOriented hD hO T) lo so ≅
      complexOperation F fun i => bracket (T i) (lo' i) (so' i)) := by
  have hA : IsCommCube (D.wireActOriented hD hO T).cubeEdgeMap :=
    D.isCommCube_act hD (fun i => (T i).toTangleDiagram) F θ hθ ψ hψ hT hdiag
  have hn : ((D.wireActOriented hD hO T).numNegative : ℤ) = ∑ i, ((T i).numNegative : ℤ) := by
    rw [D.numNegative_wireActOriented hD hO T, Nat.cast_sum]
  have hb : bracket (D.wireActOriented hD hO T) lo so =
      ⟨cubeComplex _ hA lo so (D.wireActOriented hD hO T).numNegative,
        finiteLength_cubeComplex _ hA lo so _⟩ := dif_pos hA
  have hb' : (fun i => bracket (T i) (lo' i) (so' i)) = fun i =>
      ⟨cubeComplex _ (hT i) (lo' i) (so' i) (T i).numNegative,
        finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _⟩ := funext fun i => dif_pos (hT i)
  rw [hb, hb']
  have key : ∀ x : ℤ, x = ∑ i, ((T i).numNegative : ℤ) →
      Nonempty ((⟨cubeComplex _ hA lo so x, finiteLength_cubeComplex _ hA lo so x⟩ :
          Kom (Mat_ (Cob3l s.length))) ≅
        complexOperation F fun i =>
          ⟨cubeComplex (T i).cubeEdgeMap (hT i) (lo' i) (so' i) (T i).numNegative,
            finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _⟩) := by
    rintro x rfl
    exact D.nonempty_cubeComplex_act_iso hD (fun i => (T i).toTangleDiagram) F θ hθ ψ hψ hF hT hdiag
      hA lo so lo' so' fun i => ((T i).numNegative : ℤ)
  exact key _ hn

/-- Isomorphic formal complexes are homotopy equivalent. -/
theorem Kom.nonempty_homotopyEquiv_of_iso {C : Type*} [Category C] [Preadditive C]
    [Limits.HasZeroObject C] {K L : Kom C} (e : K ≅ L) : Nonempty (HomotopyEquiv K.obj L.obj) :=
  ⟨HomotopyEquiv.ofIso ((ObjectProperty.ι _).mapIso e)⟩

omit T ψ hψ in
include hθ in
/-- **A homotopy equivalence inside a larger diagram**: if the brackets of the oriented tangle
diagrams `T i` and `T' i` are homotopy equivalent for every hole `i` of the oriented arc diagram
`D`, for some choice of the auxiliary orders, then the brackets of the diagrams obtained by
placing the `T i`, respectively the `T' i`, into the holes of `D` are homotopy equivalent, for
every choice of the auxiliary orders. -/
theorem ArcDiagram.nonempty_homotopyEquiv_bracket_wireActOriented (hF : IsSlotAdditive F)
    (T T' : ∀ i, OrientedTangleDiagram (ss i))
    (ψ : ∀ O : (Σ i, Fin (T i).numCrossings) → Smoothing 4,
      Cob3l.of (D.smoothing fun i => (T i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
        Cob3l.of (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).smoothing
          fun c => O (finSigmaFinEquiv.symm c)))
    (hψ : ∀ (O O' : (Σ i, Fin (T i).numCrossings) → Smoothing 4)
      (C : ∀ x, Cobordism (O x) (O' x)),
      (ψ O).hom ≫ Cob3l.homMk (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).map
          fun c => C (finSigmaFinEquiv.symm c)) =
        Cob3l.homMk (D.map fun i => (T i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ O').hom)
    (ψ' : ∀ O : (Σ i, Fin (T' i).numCrossings) → Smoothing 4,
      Cob3l.of (D.smoothing fun i => (T' i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
        Cob3l.of (((D.subst fun i => (T' i).arcs).reindex finSigmaFinEquiv).smoothing
          fun c => O (finSigmaFinEquiv.symm c)))
    (hψ' : ∀ (O O' : (Σ i, Fin (T' i).numCrossings) → Smoothing 4)
      (C : ∀ x, Cobordism (O x) (O' x)),
      (ψ' O).hom ≫ Cob3l.homMk (((D.subst fun i => (T' i).arcs).reindex finSigmaFinEquiv).map
          fun c => C (finSigmaFinEquiv.symm c)) =
        Cob3l.homMk (D.map fun i => (T' i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ' O').hom)
    (hT : ∀ i, IsCommCube (T i).cubeEdgeMap)
    (hdiag : ∀ i (u : (T i).State), (T i).cubeEdgeMap u u = 𝟙 _)
    (hT' : ∀ i, IsCommCube (T' i).cubeEdgeMap)
    (hdiag' : ∀ i (u : (T' i).State), (T' i).cubeEdgeMap u u = 𝟙 _)
    (h : ∀ i, ∃ (lo₁ : LinearOrder (T i).Crossing) (so₁ : LinearOrder (T i).State)
      (lo₂ : LinearOrder (T' i).Crossing) (so₂ : LinearOrder (T' i).State),
      Nonempty (HomotopyEquiv (bracket (T i) lo₁ so₁).obj (bracket (T' i) lo₂ so₂).obj))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : LinearOrder (D.wireActOriented hD hO T').Crossing)
    (so' : LinearOrder (D.wireActOriented hD hO T').State) :
    Nonempty (HomotopyEquiv (bracket (D.wireActOriented hD hO T) lo so).obj
      (bracket (D.wireActOriented hD hO T') lo' so').obj) := by
  choose lo₁ so₁ lo₂ so₂ hh using h
  obtain ⟨e₁⟩ := D.nonempty_bracket_wireActOriented_iso hD hO T F θ hθ ψ hψ hF hT hdiag lo so lo₁ so₁
  obtain ⟨e₂⟩ := D.nonempty_bracket_wireActOriented_iso hD hO T' F θ hθ ψ' hψ' hF hT' hdiag' lo' so'
    lo₂ so₂
  obtain ⟨a₁⟩ := Kom.nonempty_homotopyEquiv_of_iso e₁
  obtain ⟨a₂⟩ := Kom.nonempty_homotopyEquiv_of_iso e₂
  obtain ⟨m⟩ := nonempty_homotopyEquiv_complexOperation hF (fun i => (hh i).some)
  exact ⟨(a₁.trans m).trans a₂.symm⟩

/-- For some auxiliary orders, the brackets of two equal oriented tangle diagrams are homotopy
equivalent. -/
theorem exists_homotopyEquiv_bracket_of_eq {s : List Bool} {A B : OrientedTangleDiagram s}
    (h : A = B) :
    ∃ (lo₁ : LinearOrder A.Crossing) (so₁ : LinearOrder A.State)
      (lo₂ : LinearOrder B.Crossing) (so₂ : LinearOrder B.State),
      Nonempty (HomotopyEquiv (bracket A lo₁ so₁).obj (bracket B lo₂ so₂).obj) := by
  subst h
  exact ⟨inferInstance, LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _), inferInstance,
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _), ⟨HomotopyEquiv.refl _⟩⟩

end Bracket

section Bridge

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Homotopy of chain maps is a congruence on the category of formal complexes. -/
theorem Kom.congruence_homotopic : Congruence (Kom.homotopic C) where
  equivalence :=
    ⟨fun f => ⟨Homotopy.refl f.hom⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩
  comp_left := fun f _ _ ⟨h⟩ => ⟨h.compLeft f.hom⟩
  comp_right := fun g ⟨h⟩ => ⟨h.compRight g.hom⟩

/-- The images of two formal complexes under the quotient functor to the category of formal
complexes modulo homotopy are isomorphic exactly when the complexes are homotopy equivalent. -/
theorem KomH.nonempty_quotient_obj_iso_iff (K L : Kom C) :
    Nonempty ((KomH.quotient C).obj K ≅ (KomH.quotient C).obj L) ↔
      Nonempty (HomotopyEquiv K.obj L.obj) := by
  have hq : ∀ {K L : Kom C} (f g : K ⟶ L),
      (KomH.quotient C).map f = (KomH.quotient C).map g ↔ Nonempty (Homotopy f.hom g.hom) :=
    fun f g => @CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C)
      Kom.congruence_homotopic _ _ f g
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective
      (X := K) (Y := L) e.hom
    obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective
      (X := L) (Y := K) e.inv
    have h₁ : (KomH.quotient C).map (f ≫ g) = (KomH.quotient C).map (𝟙 K) := by
      rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
      exact (congrArg₂ (· ≫ ·) hf hg).trans e.hom_inv_id
    have h₂ : (KomH.quotient C).map (g ≫ f) = (KomH.quotient C).map (𝟙 L) := by
      rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
      exact (congrArg₂ (· ≫ ·) hg hf).trans e.inv_hom_id
    obtain ⟨H₁⟩ := (hq _ _).1 h₁
    obtain ⟨H₂⟩ := (hq _ _).1 h₂
    exact ⟨⟨f.hom, g.hom, H₁, H₂⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨(KomH.quotient C).map (ObjectProperty.homMk e.hom),
      (KomH.quotient C).map (ObjectProperty.homMk e.inv), ?_, ?_⟩⟩
    · rw [← (KomH.quotient C).map_comp, ← (KomH.quotient C).map_id, hq]
      exact ⟨e.homotopyHomInvId⟩
    · rw [← (KomH.quotient C).map_comp, ← (KomH.quotient C).map_id, hq]
      exact ⟨e.homotopyInvHomId⟩

/-- Two formal complexes are isomorphic in the category of formal complexes modulo homotopy
exactly when they are homotopy equivalent. -/
theorem KomH.nonempty_iso_iff (K L : Kom C) :
    Nonempty ((⟨K⟩ : KomH C) ≅ ⟨L⟩) ↔ Nonempty (HomotopyEquiv K.obj L.obj) :=
  KomH.nonempty_quotient_obj_iso_iff K L

end Bridge

section Move

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
  (hO : D.IsOrientedBy ss s) (F : (∀ i, Cob3l (ss i).length) ⥤ Cob3l s.length)
  (θ : ∀ P : ∀ i, Smoothing (ss i).length,
    F.obj (fun i => Cob3l.of (P i)) ≅ Cob3l.of (D.smoothing P))
  (hθ : ∀ (P P' : ∀ i, Smoothing (ss i).length) (C : ∀ i, Cobordism (P i) (P' i)),
    F.map (fun i => Cob3l.homMk (C i)) ≫ (θ P').hom = (θ P).hom ≫ Cob3l.homMk (D.map C))

include hθ in
/-- **A move inside a larger diagram**: let the oriented tangle diagrams `T i` and `T' i`, placed
into the holes of the oriented arc diagram `D`, agree in all holes but one, where their brackets
are isomorphic modulo homotopy for all auxiliary orders.  Then the brackets of the two composite
diagrams are isomorphic modulo homotopy, for all auxiliary orders. -/
theorem ArcDiagram.nonempty_iso_bracket_wireActOriented (hF : IsSlotAdditive F)
    (T T' : ∀ i, OrientedTangleDiagram (ss i))
    (ψ : ∀ O : (Σ i, Fin (T i).numCrossings) → Smoothing 4,
      Cob3l.of (D.smoothing fun i => (T i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
        Cob3l.of (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).smoothing
          fun c => O (finSigmaFinEquiv.symm c)))
    (hψ : ∀ (O O' : (Σ i, Fin (T i).numCrossings) → Smoothing 4)
      (C : ∀ x, Cobordism (O x) (O' x)),
      (ψ O).hom ≫ Cob3l.homMk (((D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv).map
          fun c => C (finSigmaFinEquiv.symm c)) =
        Cob3l.homMk (D.map fun i => (T i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ O').hom)
    (ψ' : ∀ O : (Σ i, Fin (T' i).numCrossings) → Smoothing 4,
      Cob3l.of (D.smoothing fun i => (T' i).arcs.smoothing fun j => O ⟨i, j⟩) ≅
        Cob3l.of (((D.subst fun i => (T' i).arcs).reindex finSigmaFinEquiv).smoothing
          fun c => O (finSigmaFinEquiv.symm c)))
    (hψ' : ∀ (O O' : (Σ i, Fin (T' i).numCrossings) → Smoothing 4)
      (C : ∀ x, Cobordism (O x) (O' x)),
      (ψ' O).hom ≫ Cob3l.homMk (((D.subst fun i => (T' i).arcs).reindex finSigmaFinEquiv).map
          fun c => C (finSigmaFinEquiv.symm c)) =
        Cob3l.homMk (D.map fun i => (T' i).arcs.map fun j => C ⟨i, j⟩) ≫ (ψ' O').hom)
    (hT : ∀ i, IsCommCube (T i).cubeEdgeMap)
    (hdiag : ∀ i (u : (T i).State), (T i).cubeEdgeMap u u = 𝟙 _)
    (hT' : ∀ i, IsCommCube (T' i).cubeEdgeMap)
    (hdiag' : ∀ i (u : (T' i).State), (T' i).cubeEdgeMap u u = 𝟙 _)
    (i₀ : Fin d) (hne : ∀ j, j ≠ i₀ → T j = T' j)
    (h₀ : ∀ (lo₁ : LinearOrder (T i₀).Crossing) (so₁ : LinearOrder (T i₀).State)
      (lo₂ : LinearOrder (T' i₀).Crossing) (so₂ : LinearOrder (T' i₀).State),
      Nonempty ((⟨bracket (T i₀) lo₁ so₁⟩ : KomH (Mat_ (Cob3l (ss i₀).length))) ≅
        ⟨bracket (T' i₀) lo₂ so₂⟩))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : LinearOrder (D.wireActOriented hD hO T').Crossing)
    (so' : LinearOrder (D.wireActOriented hD hO T').State) :
    Nonempty ((⟨bracket (D.wireActOriented hD hO T) lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅
      ⟨bracket (D.wireActOriented hD hO T') lo' so'⟩) := by
  rw [KomH.nonempty_iso_iff]
  refine D.nonempty_homotopyEquiv_bracket_wireActOriented hD hO F θ hθ hF T T' ψ hψ ψ' hψ' hT hdiag hT'
    hdiag' (fun i => ?_) lo so lo' so'
  by_cases hi : i = i₀
  · subst hi
    exact ⟨inferInstance, LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _),
      inferInstance, LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _),
      (KomH.nonempty_iso_iff _ _).1 (h₀ _ _ _ _)⟩
  · exact exists_homotopyEquiv_bracket_of_eq (hne i hi)

end Move

end BarNatan

