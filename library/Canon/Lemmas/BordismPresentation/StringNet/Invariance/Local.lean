import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Null
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class

/-!
# Local functions of coloured graphs

A function of the coloured graphs in a part of a surface is local in a part `W` when it does not
see the numbering and the parameters of a graph and kills the null combinations of every disc in
`W`.  The class in the string nets of a part is local in that part.  A graph may have vertices
outside `W`: what happens there is not read.

## Main definitions

* `BordismPresentation.StringNets.IsLocalIn`: local functions.

## Main results

* `BordismPresentation.StringNets.isLocalIn_netClass`: the class is local.
* `BordismPresentation.StringNets.IsLocalIn.eq_of_hasValue`: one value in a disc.
* `BordismPresentation.StringNets.IsLocalIn.sum_smul_recolour`: linearity at a vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w w' z s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W W' : Set S}

/-- The function `f` of coloured graphs is local in `W`: it takes one value on graphs that agree
everywhere and kills the null combinations of all discs in `W`. -/
structure IsLocalIn (k : Type z) [Semiring k] [Linear k C] {M : Type w} [AddCommMonoid M]
    [Module k M] (W : Set S) (f : ColouredGraph C σ U → M) : Prop where
  /-- The null combinations of a disc. -/
  kills : ∀ ⦃g : ℂ → S⦄, IsEmbeddedDisc σ W g → KillsNullGraphs k f g
  /-- Graphs that agree everywhere. -/
  congr : ∀ ⦃G G' : ColouredGraph C σ U⦄, G.AgreeOutside G'.toGraphData ∅ → f G = f G'

/-- **The class in the string nets of a part is local** in this part. -/
theorem isLocalIn_netClass {k : Type z} [Field k] [Linear k C] :
    IsLocalIn k U fun G : ColouredGraph C σ U => netClass k σ (Finsupp.single G 1) where
  kills _ hd _ a G _ y ha hy h0 := sum_smul_netClass_eq_zero hd a G y hy ha h0
  congr _ _ ha := netClass_eq_of_agreeOutside_empty ha

omit [Preadditive C] [PivotalCategoryB C] in
/-- A disc in `U` lies in `W` when the vertices of a graph in it do, if the part of `U` outside `W`
consists of vertices of the graph. -/
theorem isEmbeddedDisc_of_vertex {G : ColouredGraph C σ U} {h : ℂ → S}
    (hU : U ⊆ W ∪ range G.vertex) (hd : IsEmbeddedDisc σ U h)
    (hv : ∀ v, G.vertex v ∈ h '' unitSquare → G.vertex v ∈ W) : IsEmbeddedDisc σ W h :=
  ⟨hd.isPLMap, hd.injOn, fun z hz => (hU (hd.mapsTo hz)).elim id fun ⟨v, e⟩ =>
    e ▸ hv v ⟨z, hz, e.symm⟩, hd.positive⟩

namespace IsLocalIn

section Semiring

variable {k : Type z} [Semiring k] [Linear k C] {M : Type w} [AddCommMonoid M] [Module k M]
  {f : ColouredGraph C σ U → M}

/-- A local function is local in every smaller part. -/
theorem mono (hf : IsLocalIn k W f) (hW : W' ⊆ W) : IsLocalIn k W' f :=
  ⟨fun _ hd => hf.kills (hd.mono hW), hf.congr⟩

/-- A linear map after a local function. -/
theorem comp {N : Type w'} [AddCommMonoid N] [Module k N] (hf : IsLocalIn k W f) (g : M →ₗ[k] N) :
    IsLocalIn k W (g ∘ f) where
  kills _ hd _ a G L y ha hy h0 := by
    simpa using congrArg g (hf.kills hd a G L y ha hy h0)
  congr _ _ ha := congrArg g (hf.congr ha)

/-- A local function restricted to the graphs in a smaller part. -/
theorem comp_ofSubset {U' : Set S} (hf : IsLocalIn k W f) (hU : U' ⊆ U) :
    IsLocalIn k W fun G : ColouredGraph C σ U' => f (G.ofSubset hU) where
  kills _ hd _ a G L y ha hy h0 := hf.kills hd a (fun i => (G i).ofSubset hU) L y ha hy h0
  congr _ _ ha := hf.congr ha

/-- Values in a disc that cancel give values of a local function that cancel. -/
theorem sum_smul_eq_zero (hf : IsLocalIn k W f) {h : ℂ → S} (hd : IsEmbeddedDisc σ W h) {n : ℕ}
    (x : Fin n → k) (G : Fin n → ColouredGraph C σ U) {L : List (Leg C)}
    (y : Fin n → (𝟙_ C ⟶ legsObj L)) (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • f (G i) = 0 :=
  hf.kills hd x G L y ha hy h0

/-- **A local function is linear in the colour of a vertex** in its part. -/
theorem sum_smul_recolour (hf : IsLocalIn k W f) (G : ColouredGraph C σ U)
    (hU : U ⊆ W ∪ range G.vertex) {v : Fin G.numVertices} (hv : G.vertex v ∈ W) {n : ℕ}
    (x : Fin n → k) (a : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (h0 : ∑ i, x i • a i = 0) :
    ∑ i, x i • f (recolourGraph G v (a i)) = 0 := by
  obtain ⟨h, hd, hs⟩ := G.star v
  set q : List ℂ := (List.range (G.halfEdges v).length).map fun i =>
    ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩
  have hq : q.length = (G.ends v).length := by simp [q, GraphData.ends]
  let L : List (Leg C) := (q.zip (G.ends v)).map fun p => ⟨p.1, p.2⟩
  have hp : L.map Leg.point = q := by simpa [L, Function.comp_def] using List.map_fst_zip hq.le
  have hcol : G.ends v = L.map Leg.colour := by
    simpa [L, Function.comp_def] using (List.map_snd_zip hq.ge).symm
  refine hf.sum_smul_eq_zero (isEmbeddedDisc_of_vertex hU hd fun w hw =>
      hs.2.2.2.2.2.1 w hw ▸ hv) x _ (L := L) (fun i => a i ≫ castLine hcol) (fun i => ?_)
    (fun i j => agreeOutside_recolour G v _ _
      (.inl ⟨_, openUnitSquare_subset (interior_unitSquare ▸ hs.1), hs.2.2.2.1.symm⟩)) ?_
  · have := HasValue.vertex (G := recolour G.toGraphData v (a i)) v _ hcol (by rw [hp]; exact hs)
    rwa [show (recolour G.toGraphData v (a i)).vertexColour v = a i from
      Function.update_self _ _ _] at this
  · simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

end Semiring

/-- **Graphs with one value in a disc and one outside have one value.** -/
theorem eq_of_hasValue {k : Type z} [Ring k] [Linear k C] {M : Type w} [AddCommGroup M]
    [Module k M] {f : ColouredGraph C σ U → M} (hf : IsLocalIn k W f) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ W h) {G G' : ColouredGraph C σ U} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c)
    (hc' : HasValue G'.toGraphData h unitSquare L c)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) : f G = f G' := by
  have h0 := hf.sum_smul_eq_zero hd ![(1 : k), -1] ![G, G'] ![c, c]
    (fun i => by fin_cases i <;> assumption)
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self _ _, ha, ⟨ha.2, ha.1⟩, agreeOutside_self _ _])
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h0

end IsLocalIn

end BordismPresentation.StringNets
