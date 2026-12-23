/-
The cube of a tangle diagram and the cubes of models of the third Reidemeister move, with
degree shifts.
-/
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.GradedCob
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.ReidemeisterThreeModel
import Canon.Lemmas.BarNatan.WireAct

/-!
# Cubes of smoothings with degree shifts

The cobordism along an edge of the cube of a tangle diagram is a saddle, of degree `-1`.  Hence
the cube lifts to the category `BarNatan.GCob3l k` of smoothings with degree shifts, the vertex
of a state being its smoothing shifted by the height of the state
(`BarNatan.TangleDiagram.gradedEdge`).  The same holds for the cubes of models of the third
Reidemeister move (`BarNatan.IsTriModel.gradedEdge`), and the isomorphism between the formal
complex of the cube of a diagram with three crossings and that of a cube of models lifts as
well (`BarNatan.IsTriModel.exists_iso_gradedCubeComplex`).  A homotopy equivalence between the
formal complexes of the cubes with degree shifts of two diagrams has entries that are
homogeneous of degree the difference of the heights of the states
(`BarNatan.TangleDiagram.exists_cubeEquivData_of_graded`).
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- Renaming the loops of its two ends does not change the degree of a cobordism. -/
theorem Cobordism.degree_transport {O₁ O₂ O₁' O₂' : Smoothing k} (a : O₁.Iso O₁')
    (b : O₂.Iso O₂') (C : Cobordism O₁ O₂) : (C.transport a b).degree = C.degree := by
  unfold Cobordism.degree
  rw [← Finset.map_univ_equiv (portEquiv a b), Cobordism.sum_partWeight_transport]
  rfl

/-- The product cobordism to a copy with renamed loops has degree `0`. -/
theorem Cobordism.degree_ofIso {O O' : Smoothing k} (a : O.Iso O') :
    (Cobordism.ofIso a).degree = 0 :=
  (Cobordism.degree_transport _ a _).trans (Cobordism.degree_id O)

/-- The cobordism between two smoothings of a crossing has degree `0` if they are equal, and
`-1`, the degree of a saddle, if not. -/
theorem degree_crossingCob (ov b b' : Bool) :
    (crossingCob ov b b').degree = if b = b' then 0 else -1 := by
  revert ov b b'
  decide

/-- Along an edge of a cube exactly one coordinate changes. -/
theorem sum_ite_eq_neg_one_of_isCubeEdge {ι : Type} [Fintype ι] [DecidableEq ι]
    {s s' : ι → Bool} (h : IsCubeEdge s s') :
    ∑ c, (if s c = s' c then (0 : ℤ) else -1) = -1 := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  rw [Finset.sum_eq_single c (fun c' _ hc' => by
      rw [Function.update_of_ne hc', if_pos rfl])
      (fun h' => (h' (Finset.mem_univ _)).elim),
    Function.update_self, hc, if_neg (by decide)]

namespace TangleDiagram

/-- The degree of the cobordism between two smoothings of a tangle diagram: minus the number
of crossings at which the two states differ. -/
theorem degree_cubeCob (T : TangleDiagram k) (s s' : T.State) :
    (T.cubeCob s s').degree = ∑ c, if s c = s' c then (0 : ℤ) else -1 :=
  (ArcDiagram.degree_map T.arcs T.planar _).trans
    (Finset.sum_congr rfl fun c _ => degree_crossingCob (T.oddOver c) (s c) (s' c))

/-- The cobordism along an edge of the cube of a tangle diagram lowers the height of the state
by its degree: it is a saddle, of degree `-1`. -/
theorem degree_cubeCob_of_isCubeEdge (T : TangleDiagram k) {s s' : T.State}
    (h : IsCubeEdge s s') : (T.cubeCob s s').degree = (cubeHeight s : ℤ) - cubeHeight s' := by
  rw [T.degree_cubeCob, sum_ite_eq_neg_one_of_isCubeEdge h, h.2]
  push_cast
  ring

/-- The smoothing of a tangle diagram in a state, shifted by the height of the state. -/
abbrev gradedVertex (T : TangleDiagram k) (s : T.State) : GCob3l k :=
  ⟨T.smoothing s, cubeHeight s⟩

/-- The cube of a tangle diagram in the category of smoothings with degree shifts: along an
edge, the class of the saddle cobordism. -/
noncomputable def gradedEdge (T : TangleDiagram k) (s s' : T.State) :
    T.gradedVertex s ⟶ T.gradedVertex s' :=
  if h : IsCubeEdge s s' then
    GCob3l.homMk (T.cubeCob s s') _ _ (T.degree_cubeCob_of_isCubeEdge h)
  else 0

/-- Along an edge, the cube with degree shifts has the morphism of the cube of the diagram. -/
theorem val_gradedEdge (T : TangleDiagram k) {s s' : T.State} (h : IsCubeEdge s s') :
    GCob3l.Hom.val (T.gradedEdge s s') = T.cubeEdgeMap s s' :=
  congrArg GCob3l.Hom.val (dif_pos h)

/-- The cube with degree shifts of a tangle diagram is commutative when the cube of the
diagram is. -/
theorem isCommCube_gradedEdge (T : TangleDiagram k) (hT : IsCommCube T.cubeEdgeMap) :
    IsCommCube T.gradedEdge := fun s s₁ s₂ t h1 h2 h3 h4 => by
  refine GCob3l.hom_ext ?_
  rw [GCob3l.val_comp, GCob3l.val_comp, T.val_gradedEdge h1, T.val_gradedEdge h2,
    T.val_gradedEdge h3, T.val_gradedEdge h4]
  exact hT s s₁ s₂ t h1 h2 h3 h4

/-- **From degree shifts to homogeneous entries.**  A homotopy equivalence between the formal
complexes of the cubes with degree shifts of two tangle diagrams gives the entries of a
homotopy equivalence between the formal complexes of their cubes, and the entries of its two
chain maps are homogeneous of degree the difference of the heights of the two states. -/
theorem exists_cubeEquivData_of_graded (T T' : TangleDiagram k)
    (hT : IsCommCube T.cubeEdgeMap) (hT' : IsCommCube T'.cubeEdgeMap)
    {lo : LinearOrder T.Crossing} {so : LinearOrder T.State} {shift : ℤ}
    {lo' : LinearOrder T'.Crossing} {so' : LinearOrder T'.State} {shift' : ℤ}
    (E : HomotopyEquiv (cubeComplex T.gradedEdge (T.isCommCube_gradedEdge hT) lo so shift)
      (cubeComplex T'.gradedEdge (T'.isCommCube_gradedEdge hT') lo' so' shift')) :
    ∃ D : CubeEquivData T.cubeEdgeMap lo shift T'.cubeEdgeMap lo' shift',
      (∀ s t, D.hom s t ∈ Cob3l.homogeneous (T.smoothing s) (T'.smoothing t)
        ((cubeHeight s : ℤ) - cubeHeight t)) ∧
      ∀ t s, D.inv t s ∈ Cob3l.homogeneous (T'.smoothing t) (T.smoothing s)
        ((cubeHeight t : ℤ) - cubeHeight s) := by
  obtain ⟨D⟩ := nonempty_cubeEquivData E
  exact ⟨(D.map (GCob3l.forget k)).congr (fun s s' h => T.val_gradedEdge h)
    (fun t t' h => T'.val_gradedEdge h), fun s t => GCob3l.Hom.val_mem (D.hom s t),
    fun t s => GCob3l.Hom.val_mem (D.inv t s)⟩

end TangleDiagram

/-- A morphism of `Cob3l k` given by an equality of smoothings is homogeneous of degree `0`. -/
theorem Cob3l.eqToHom_mem_homogeneous {O O' : Smoothing k} (h : O = O') :
    eqToHom (congrArg Cob3l.of h) ∈ Cob3l.homogeneous O O' 0 := by
  subst h
  exact Cob3l.id_mem_homogeneous O

/-- An isomorphism of `Cob3l k` whose two morphisms are homogeneous of degree `0`, as an
isomorphism between smoothings with the same degree shift. -/
noncomputable def GCob3l.isoOf {X Y : GCob3l k}
    (i : Cob3l.of X.smoothing ≅ Cob3l.of Y.smoothing) (hn : X.shift = Y.shift)
    (h : i.hom ∈ Cob3l.homogeneous X.smoothing Y.smoothing 0)
    (h' : i.inv ∈ Cob3l.homogeneous Y.smoothing X.smoothing 0) : X ≅ Y where
  hom := GCob3l.homOf i.hom (by
    rw [hn, sub_self]
    exact h)
  inv := GCob3l.homOf i.inv (by
    rw [hn, sub_self]
    exact h')
  hom_inv_id := GCob3l.hom_ext i.hom_inv_id
  inv_hom_id := GCob3l.hom_ext i.inv_hom_id

/-- The height of a state of three crossings, as the sum of its three bits. -/
def triHeight (s : Fin 3 → Bool) : ℤ :=
  (s 0).toNat + (s 1).toNat + (s 2).toNat

/-- The sum of the three bits of a state of three crossings is its height. -/
theorem triHeight_eq : ∀ s : Fin 3 → Bool, triHeight s = cubeHeight s := by
  decide

namespace IsTriModel

variable {A : ArcDiagram (Fin 3) (fun _ => 4) 6} {V : (Fin 3 → Bool) → Smoothing 6}
  {m : ℕ} {rg : ArcEnd (Fin 3) (fun _ => 4) 6 → Fin m} {bs : Option (Fin 3) → Fin m}
  {sd : Fin A.loops → Sym2 (Fin m)}

/-- The degree of the cobordism between two models: minus the number of crossings at which the
two states differ. -/
theorem degree_cob (hV : IsTriModel A V) (hA : A.IsDrawable) (u u' : Fin 3 → Bool) :
    (hV.cob u u').degree = ∑ c, if u c = u' c then (0 : ℤ) else -1 :=
  (Cobordism.degree_transport _ _ _).trans ((ArcDiagram.degree_map A hA _).trans
    (Finset.sum_congr rfl fun c _ => degree_crossingCob true (u c) (u' c)))

/-- The cobordism between the models of the two ends of an edge of the cube of the diagram with
arcs `A`, the odd strands at the crossings `c` with `o c = true` being over and the coordinates
being renamed by `f`, lowers the height by its degree. -/
theorem degree_cob_of_isCubeEdge (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (f : Fin 3 ≃ Fin 3) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (hg : ∀ s, g s = (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))
    {s s' : Fin 3 → Bool} (h : IsCubeEdge s s') :
    (hV.cob (g s) (g s')).degree = triHeight s - triHeight s' := by
  have h1 : ∀ c : Fin 3, (if g s c = g s' c then (0 : ℤ) else -1) =
      if cubeReindex f s c = cubeReindex f s' c then (0 : ℤ) else -1 := by
    intro c
    rw [hg s, hg s']
    change (if (cubeReindex f s c == o c) = (cubeReindex f s' c == o c) then (0 : ℤ) else -1) = _
    cases cubeReindex f s c <;> cases cubeReindex f s' c <;> cases o c <;> rfl
  rw [hV.degree_cob hA.1, Finset.sum_congr rfl fun c _ => h1 c,
    sum_ite_eq_neg_one_of_isCubeEdge ((isCubeEdge_cubeReindex f).2 h), triHeight_eq,
    triHeight_eq, h.2]
  push_cast
  ring

/-- The model of the smoothing in the state `g s`, shifted by the height of `s`. -/
abbrev gradedVertex (V : (Fin 3 → Bool) → Smoothing 6) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (s : Fin 3 → Bool) : GCob3l 6 :=
  ⟨V (g s), triHeight s⟩

/-- The cube of models in the category of smoothings with degree shifts: along an edge, the
class of the cobordism between the two models. -/
noncomputable def gradedEdge (hV : IsTriModel A V) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (hd : ∀ s s', IsCubeEdge s s' → (hV.cob (g s) (g s')).degree = triHeight s - triHeight s')
    (s s' : Fin 3 → Bool) : gradedVertex V g s ⟶ gradedVertex V g s' :=
  if h : IsCubeEdge s s' then GCob3l.homMk (hV.cob (g s) (g s')) _ _ (hd s s' h) else 0

/-- Along an edge, the cube of models with degree shifts has the class of the cobordism between
the two models. -/
theorem val_gradedEdge (hV : IsTriModel A V) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (hd : ∀ s s', IsCubeEdge s s' → (hV.cob (g s) (g s')).degree = triHeight s - triHeight s')
    {s s' : Fin 3 → Bool} (h : IsCubeEdge s s') :
    GCob3l.Hom.val (hV.gradedEdge g hd s s') = Cob3l.homMk (hV.cob (g s) (g s')) :=
  congrArg GCob3l.Hom.val (dif_pos h)

/-- The isomorphism from a smoothing of the diagram to its model is homogeneous of degree `0`
in both directions. -/
theorem vertexIso_mem_homogeneous (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (s : Fin 3 → Bool) :
    (hV.vertexIso hA o s).hom ∈ Cob3l.homogeneous
        ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing s)
        (V ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)) 0 ∧
      (hV.vertexIso hA o s).inv ∈ Cob3l.homogeneous
        (V ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s))
        ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing s) 0 := by
  have h1 := Cob3l.comp_mem_homogeneous
    (Cob3l.eqToHom_mem_homogeneous
      ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing_eq_overState s))
    (Cob3l.homMk_mem_homogeneous (Cobordism.ofIso
      (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s))))
  have h2 := Cob3l.comp_mem_homogeneous
    (Cob3l.homMk_mem_homogeneous (Cobordism.ofIso
      (hV.iso ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState s)).symm))
    (Cob3l.eqToHom_mem_homogeneous
      ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).smoothing_eq_overState s).symm)
  rw [Cobordism.degree_ofIso, add_zero] at h1 h2
  unfold IsTriModel.vertexIso
  rw [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Cob3l.isoMk_hom]
  exact ⟨h1, h2⟩

/-- **From a diagram to its models, with degree shifts.**  The formal complex of the cube with
degree shifts of the diagram with arcs `A`, the odd strands at the crossings `c` with
`o c = true` being over, is isomorphic to the formal complex of the cube of models with degree
shifts whose vertex `s` is the model `V (g s)`; the cube of models is commutative when the
cube of the diagram is, and the auxiliary orders are arbitrary. -/
theorem exists_iso_gradedCubeComplex (hV : IsTriModel A V) (hA : A.IsRegions m rg bs sd) (o : Fin 3 → Bool)
    (f : Fin 3 ≃ Fin 3) (g : (Fin 3 → Bool) → Fin 3 → Bool)
    (hg : ∀ s, g s = (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))
    (hT : IsCommCube (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).cubeEdgeMap) :
    ∃ hM : IsCommCube (hV.gradedEdge g fun _ _ h => hV.degree_cob_of_isCubeEdge hA o f g hg h),
      ∀ (lo : LinearOrder (Fin 3)) (so : LinearOrder (Fin 3 → Bool))
        (lo' : LinearOrder (Fin 3)) (so' : LinearOrder (Fin 3 → Bool)) (shift : ℤ),
        Nonempty (cubeComplex (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).gradedEdge
            ((⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).isCommCube_gradedEdge hT) lo so shift ≅
          cubeComplex _ hM lo' so' shift) := by
  obtain rfl : g = fun s => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s) :=
    funext hg
  have hc := (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).isCommCube_gradedEdge hT
  let θ : ∀ s : Fin 3 → Bool,
      (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).gradedVertex (cubeReindex f s) ≅
        gradedVertex V (fun s => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).overState (cubeReindex f s))
          s :=
    fun s => GCob3l.isoOf (hV.vertexIso hA o (cubeReindex f s))
      ((congrArg Nat.cast (cubeHeight_cubeReindex f s)).trans (triHeight_eq s).symm)
      (hV.vertexIso_mem_homogeneous hA o (cubeReindex f s)).1
      (hV.vertexIso_mem_homogeneous hA o (cubeReindex f s)).2
  have hα : IsCubeHom
      (X := fun s => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).gradedVertex (cubeReindex f s))
      (fun s s' => (⟨3, A, o, m, rg, bs, sd, hA⟩ : TangleDiagram 6).gradedEdge (cubeReindex f s)
        (cubeReindex f s'))
      (hV.gradedEdge _ fun _ _ h => hV.degree_cob_of_isCubeEdge hA o f _ hg h)
      (fun s => (θ s).hom) := by
    intro s s' h
    refine GCob3l.hom_ext ?_
    rw [GCob3l.val_comp, GCob3l.val_comp,
      TangleDiagram.val_gradedEdge _ ((isCubeEdge_cubeReindex f).2 h), hV.val_gradedEdge _ _ h]
    exact hV.vertexIso_naturality hA o _ _
  have hM := IsCommCube.of_isCubeHom (hc.reindex f) θ hα
  refine ⟨hM, fun lo so lo' so' shift => ?_⟩
  obtain ⟨i⟩ := nonempty_cubeComplex_iso _ hM
    (@LinearOrder.lift' (Fin 3) (Fin 3) lo f f.injective) lo' so so' shift
  exact ⟨(cubeComplexReindexIso f hc (@LinearOrder.lift' (Fin 3) (Fin 3) lo f f.injective) lo
    (fun _ _ => Iff.rfl) so so shift).symm ≪≫
    cubeComplexMapIso (hc.reindex f) hM θ hα _ so shift ≪≫ i⟩

end IsTriModel

end BarNatan
