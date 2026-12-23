import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.OverState
import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# From the cube of a diagram with three crossings to a cube of models

The two sides of the third Reidemeister move are diagrams with three crossings and six ends.
To compute with the cobordisms of their cubes, every smoothing is replaced by a *model*: a
smoothing given by a table of its arcs, whose loops are numbered (`BarNatan.tableSmoothing`).

For an arc diagram `A` with three holes and a family `V` of smoothings indexed by the states,
`BarNatan.IsTriModel A V` says that `V u` has the arcs and as many loops as the smoothing of the
diagram with arcs `A` and odd strands over in the state `u`.  Then the cobordisms between the
smoothings become cobordisms `IsTriModel.cob` between the models, and the formal complex of
the cube of the diagram with arcs `A`, whichever strands are over, is isomorphic to the formal
complex of a cube of models, with the coordinates renamed at will
(`BarNatan.IsTriModel.exists_iso_cubeComplex`).
-/

open CategoryTheory

namespace BarNatan

/-- The isomorphism of `Cob3l` given by two mutually inverse cobordisms is given by the first
of them. -/
theorem Cob3l.isoMk_hom {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O)
    (h : C.comp C' = Cobordism.id O) (h' : C'.comp C = Cobordism.id O') :
    (Cob3l.isoMk C C' h h').hom = Cob3l.homMk C :=
  rfl

/-- The state of a diagram with three crossings and odd strands over that corresponds to the
state `s` of a cube whose coordinates `0`, `1`, `2` are the crossings `i₀`, `i₁`, `i₂`: the
smoothing of a crossing is kept when its bit among `o₀`, `o₁`, `o₂` is `true` and exchanged
otherwise. -/
abbrev triState (i₀ i₁ i₂ : Fin 3) (o₀ o₁ o₂ : Bool) (s : Fin 3 → Bool) : Fin 3 → Bool :=
  ![s i₀ == o₀, s i₁ == o₁, s i₂ == o₂]

/-- The smoothings `V u` are models of the smoothings of the diagram with arcs `A` whose odd
strands are over: in every state they have the same arcs and the same number of loops. -/
def IsTriModel (A : ArcDiagram (Fin 3) (fun _ => 4) 6) (V : (Fin 3 → Bool) → Smoothing 6) :
    Prop :=
  ∀ u, (∀ q, (A.smoothing (triO u)).pair q = (V u).pair q) ∧
    Fintype.card (A.smoothing (triO u)).Loop = Fintype.card (V u).Loop

namespace IsTriModel

variable {A : ArcDiagram (Fin 3) (fun _ => 4) 6} {V : (Fin 3 → Bool) → Smoothing 6}
  {m : ℕ} {rg : ArcEnd (Fin 3) (fun _ => 4) 6 → Fin m} {bs : Option (Fin 3) → Fin m}
  {sd : Fin A.loops → Sym2 (Fin m)}

/-- The renaming of the loops of a smoothing of the diagram to those of its model. -/
noncomputable def iso (hV : IsTriModel A V) (u : Fin 3 → Bool) :
    (A.smoothing (triO u)).Iso (V u) :=
  Smoothing.Iso.ofCard (hV u).1 (hV u).2

/-- The cobordism between two models that corresponds to the cobordism between the smoothings
of the diagram: the loops of its ends are renamed. -/
noncomputable def cob (hV : IsTriModel A V) (u u' : Fin 3 → Bool) : Cobordism (V u) (V u') :=
  (A.map (triC u u')).transport (hV.iso u) (hV.iso u')

/-- The cobordism between two models is given by labels as soon as the cobordism between the
smoothings of the diagram is given by the same labels. -/
theorem cob_eq (hV : IsTriModel A V) (u u' : Fin 3 → Bool) (t : Fin 6 → ℕ) (lb lt : ℕ)
    (h : ∀ i, portLabel (O := A.smoothing (triO u)) (O' := A.smoothing (triO u')) t lb lt
        (Sum.inl i) = portLabel t lb lt (Sum.inl ((A.smoothing (triO u)).pair i)))
    (h' : ∀ i, portLabel (O := A.smoothing (triO u)) (O' := A.smoothing (triO u')) t lb lt
        (Sum.inl i) = portLabel t lb lt (Sum.inl ((A.smoothing (triO u')).pair i)))
    (hA : A.map (triC u u') = Cobordism.ofLabel (portLabel t lb lt) h h')
    (h₂ : ∀ i, portLabel (O := V u) (O' := V u') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl ((V u).pair i)))
    (h₂' : ∀ i, portLabel (O := V u) (O' := V u') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl ((V u').pair i))) :
    hV.cob u u' = Cobordism.ofLabel (portLabel t lb lt) h₂ h₂' :=
  (congrArg (Cobordism.transport (hV.iso u) (hV.iso u')) hA).trans
    (Cobordism.transport_ofLabel_portLabel _ _ _ _ _ _ _ _ _)

/-- The isomorphism of `Cob3l` from a smoothing of the diagram with arcs `A`, the odd strands
at the crossings `c` with `o c = true` being over, to the model of this smoothing. -/
noncomputable def vertexIso (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (s : Fin 3 → Bool) :
    Cob3l.of ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing s) ≅
      Cob3l.of (V ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)) :=
  eqToIso (congrArg Cob3l.of ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing_eq_overState s)) ≪≫
    Cob3l.isoMk (Cobordism.ofIso (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)))
      (Cobordism.ofIso (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)).symm)
      (Cobordism.ofIso_comp_ofIso_symm _) (Cobordism.ofIso_symm_comp_ofIso _)

/-- The isomorphisms to the models commute with the cobordisms between the states. -/
theorem vertexIso_naturality (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (s s' : Fin 3 → Bool) :
    (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap s s' ≫ (hV.vertexIso hA o s').hom =
      (hV.vertexIso hA o s).hom ≫
        Cob3l.homMk (hV.cob ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)
          ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s')) := by
  have h1 := (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap_comp_eqToHom s s'
  have h2 := Cobordism.ofIso_comp_eq_comp_ofIso
    (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s))
    (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s'))
    (A.map (triC ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)
      ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s')))
    (hV.cob _ _) rfl
  unfold IsTriModel.vertexIso
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Cob3l.isoMk_hom, Cob3l.isoMk_hom,
    ← Category.assoc, h1, Category.assoc, Category.assoc, Cob3l.homMk_comp, Cob3l.homMk_comp,
    h2]

/-- **From a diagram to its models.**  The formal complex of the cube of the diagram with arcs
`A`, the odd strands at the crossings `c` with `o c = true` being over, is isomorphic to the
formal complex of the cube of models whose vertex `s` is the model `V (g s)`, where `g s` is
the state of the diagram with odd strands over that corresponds to `s` after the renaming `f`
of the coordinates; the cube of models is commutative when the cube of the diagram is, and the
auxiliary orders are arbitrary. -/
theorem exists_iso_cubeComplex (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (f : Fin 3 ≃ Fin 3) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (hg : ∀ s, g s = (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))
    (hT : IsCommCube (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap) :
    ∃ hM : IsCommCube (X := fun s => Cob3l.of (V (g s)))
        (fun s s' => Cob3l.homMk (hV.cob (g s) (g s'))),
      ∀ (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool))
        (lo' : LinearOrder (Fin 3)) (so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ),
        Nonempty (cubeComplex (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap hT lo so shift ≅
          cubeComplex _ hM lo' so' shift) := by
  obtain rfl : g = fun s => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s) :=
    funext hg
  have hα : IsCubeHom (X := fun s => Cob3l.of ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing
        (cubeReindex f s)))
      (X' := fun s => Cob3l.of (V ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))))
      (fun s s' => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap (cubeReindex f s)
        (cubeReindex f s'))
      (fun s s' => Cob3l.homMk (hV.cob
        ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))
        ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s'))))
      (fun s => (hV.vertexIso hA o (cubeReindex f s)).hom) :=
    fun s s' _ => hV.vertexIso_naturality hA o _ _
  have hM := IsCommCube.of_isCubeHom (hT.reindex f)
    (fun s => hV.vertexIso hA o (cubeReindex f s)) hα
  refine ⟨hM, fun lo so lo' so' shift => ?_⟩
  obtain ⟨i⟩ := nonempty_cubeComplex_iso _ hM
    (@LinearOrder.lift' (Fin 3) (Fin 3) lo f f.injective) lo' so so' shift
  exact ⟨(cubeComplexReindexIso f hT (@LinearOrder.lift' (Fin 3) (Fin 3) lo f f.injective) lo
    (fun _ _ => Iff.rfl) so so shift).symm ≪≫
    cubeComplexMapIso (hT.reindex f) hM (fun s => hV.vertexIso hA o (cubeReindex f s)) hα _ so
      shift ≪≫ i⟩

end IsTriModel

end BarNatan
