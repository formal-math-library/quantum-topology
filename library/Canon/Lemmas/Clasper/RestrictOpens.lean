/-
Graph claspers and surgery maps restricted to an open subset of the manifold.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Graph claspers in an open subset

A graph clasper in an oriented manifold `M` whose star charts take their values in an open subset
`U` is a graph clasper in `U`, with the restricted orientation, and a map which realises surgery
on it inside `M` realises the surgery inside `U`.  This is how a clasper with a leaf around a
hole of a manifold is obtained from a clasper in a model space: the hole is the part of the model
space which is left out, through the hole of the leaf.

## Main definitions and results

* `Clasper.opensLift U g`: a map `g` with values in `M`, as a map into `U`.
* `Clasper.IsAtlas.restrictOpens`, `Clasper.GraphClasper.restrictOpens`: the restriction of an
  atlas of star charts and of a graph clasper to `U`.
* `Clasper.GraphClasper.IsSurgeryTube.restrictOpens`: the solid tori of the framed link.
* `Clasper.IsTubeExchange.restrictOpens`, `Clasper.GraphClasper.IsSurgeryMap.restrictOpens`: the
  restriction of a surgery map.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Lift

variable {X : Type*} (U : Opens M) [Nonempty U]

/-- A map `g` with values in `M`, as a map into the open subset `U`: where `g p` lies in `U` the
value is `g p`, elsewhere it is arbitrary. -/
def opensLift (g : X → M) (p : X) : U := Function.invFun (Subtype.val : U → M) (g p)

variable {U}

/-- Where `g p` lies in `U`, the lift of `g` has the value `g p`. -/
theorem coe_opensLift {g : X → M} {p : X} (h : g p ∈ U) : (opensLift U g p : M) = g p :=
  Function.invFun_eq (f := (Subtype.val : U → M)) ⟨⟨g p, h⟩, rfl⟩

/-- Where `g p` lies in `U`, the lift of `g` takes the value `y` exactly when `g` does. -/
theorem opensLift_eq_iff {g : X → M} {p : X} (h : g p ∈ U) (y : U) :
    opensLift U g p = y ↔ g p = y :=
  ⟨fun e => by rw [← e, coe_opensLift h], fun e => Subtype.ext ((coe_opensLift h).trans e)⟩

/-- The image under the lift of a set which `g` maps into `U` is the image under `g`, as a
subset of `U`. -/
theorem image_opensLift {g : X → M} {s : Set X} (h : ∀ p ∈ s, g p ∈ U) :
    opensLift U g '' s = Subtype.val ⁻¹' (g '' s) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (coe_opensLift (h p hp)).symm⟩
  · rintro ⟨p, hp, e⟩
    exact ⟨p, hp, (opensLift_eq_iff (h p hp) y).2 e⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]

/-- The lift of a map which is smooth within a set that it maps into `U` is smooth within that
set. -/
theorem contMDiffWithinAt_opensLift {g : X → M} {s : Set X} {p : X}
    (hg : ContMDiffWithinAt I' I ∞ g s p) (hs : ∀ q ∈ s, g q ∈ U) (hp : g p ∈ U) :
    ContMDiffWithinAt I' I ∞ (opensLift U g) s p :=
  (ContMDiffWithinAt.subtypeVal_comp_iff U _ s p).1
    (hg.congr (fun q hq => coe_opensLift (hs q hq)) (coe_opensLift hp))

/-- The lift of a map which is smooth on a set that it maps into `U` is smooth on that set. -/
theorem contMDiffOn_opensLift {g : X → M} {s : Set X} (hg : ContMDiffOn I' I ∞ g s)
    (hs : ∀ q ∈ s, g q ∈ U) : ContMDiffOn I' I ∞ (opensLift U g) s := fun p hp =>
  contMDiffWithinAt_opensLift (hg p hp) hs (hs p hp)

variable [IsManifold I 1 M] [IsManifold I' 1 X]

/-- A map into `M` which preserves orientation at `p` and maps a neighbourhood of `p` into the
open subset `U` preserves orientation at `p` as a map into `U` with the restricted
orientation. -/
theorem preservesAt_opensLift {oX : Manifold.Orientation I' X} {o : Manifold.Orientation I M}
    {g : X → M} {s : Set X} {p : X} (hs : IsOpen s) (hp : p ∈ s)
    (hg : ContMDiffOn I' I ∞ g s) (hsU : ∀ q ∈ s, g q ∈ U) (hor : oX.PreservesAt o g p) :
    oX.PreservesAt (o.restrictOpens U) (opensLift U g) p := by
  have hev : (Subtype.val : U → M) ∘ opensLift U g =ᶠ[𝓝 p] g := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact coe_opensLift (hsU q hq)
  have h1 : oX.PreservesAt o ((Subtype.val : U → M) ∘ opensLift U g) p :=
    hor.congr_of_eventuallyEq hev.symm
  have hd : MDifferentiableAt I' I (opensLift U g) p :=
    ((contMDiffOn_opensLift hg hsU).contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U → M))
    (o.restrictOpens_preserves U _) h1
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hd

end Lift

variable [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} (U : Opens M) [Nonempty U]

/-- The restriction of an atlas of star charts to an open subset `U` that contains the images of
the chart domains: the charts, seen as maps into `U`, form an atlas of the pieces, seen as
subsets of `U`, in standard position with respect to the part of `γ` in `U`. -/
theorem IsAtlas.restrictOpens {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hU : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U) :
    IsAtlas (o.restrictOpens U) (Subtype.val ⁻¹' γ) (fun l => Subtype.val ⁻¹' leaf l)
      (fun d => Subtype.val ⁻¹' diskLeaf d) (fun v => Subtype.val ⁻¹' node v)
      (fun e => Subtype.val ⁻¹' edge e) ends twist (fun c => opensLift U (χ c)) := by
  obtain ⟨hsm, hint, hleaf, hdisk, hnode, hedge, hinj, hγl, hγn, hγd⟩ := h
  have hpiece : ∀ c, ∀ p ∈ stdPiece c, χ c p ∈ U := fun c p hp =>
    hU c p (stdPiece_subset_chartDomain c hp)
  refine ⟨fun c => contMDiffOn_opensLift (hsm c) (hU c), fun c p hp => ⟨?_, ?_⟩, fun l => ?_,
    fun d => ?_, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ?_, fun l p hp => ?_,
    fun v p hp => ?_, fun d => ?_⟩
  · rw [ModelWithCorners.interior_open, mem_preimage, coe_opensLift (hU c p hp)]
    exact (hint c p hp).1
  · exact preservesAt_opensLift (isOpen_chartDomain c) hp (hsm c) (hU c) (hint c p hp).2
  · change Subtype.val ⁻¹' leaf l = opensLift U (χ (Sum.inl l)) '' stdAnnulus
    rw [hleaf l]
    exact (image_opensLift (hpiece (Sum.inl l))).symm
  · change Subtype.val ⁻¹' diskLeaf d = opensLift U (χ (Sum.inr (Sum.inl d))) '' stdDisc
    rw [hdisk d]
    exact (image_opensLift (hpiece (Sum.inr (Sum.inl d)))).symm
  · change Subtype.val ⁻¹' node v = opensLift U (χ (Sum.inr (Sum.inr v))) '' stdDisc
    rw [hnode v]
    exact (image_opensLift (hpiece (Sum.inr (Sum.inr v)))).symm
  · change Subtype.val ⁻¹' edge (ends x).1 =
      opensLift U (χ (endConstituent x)) '' (slotRot (endSlot x) '' stdBand)
    rw [hedge x]
    exact (image_opensLift fun p hp =>
      hU _ p (slotRot_image_stdBand_subset_chartDomain x hp)).symm
  · change opensLift U (χ c) p = opensLift U (χ c') p' ↔ _
    rw [← hinj c c' p p' hp hp', opensLift_eq_iff (hU c p hp), coe_opensLift (hU c' p' hp')]
  · change (opensLift U (χ (Sum.inl l)) p : M) ∉ γ
    rw [coe_opensLift (hU (Sum.inl l) p hp)]
    exact hγl l p hp
  · change (opensLift U (χ (Sum.inr (Sum.inr v))) p : M) ∉ γ
    rw [coe_opensLift (hU (Sum.inr (Sum.inr v)) p hp)]
    exact hγn v p hp
  · obtain ⟨F, hF, hγ⟩ := hγd d
    refine ⟨F, hF, fun p hp => ?_⟩
    change (opensLift U (χ (Sum.inr (Sum.inl d))) p : M) ∈ γ ↔ _
    rw [coe_opensLift (hU (Sum.inr (Sum.inl d)) p hp)]
    exact hγ p hp

namespace GraphClasper

/-- The restriction of a graph clasper to an open subset `U` which contains the images of the
chart domains of one of its atlases: the same pieces, as subsets of `U`, form a graph clasper
for the part of `γ` in `U`. -/
def restrictOpens (G : GraphClasper o γ)
    (hU : ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
        ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U) :
    GraphClasper (o.restrictOpens U) (Subtype.val ⁻¹' γ) where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := Subtype.val ⁻¹' G.leaf l
  diskLeaf d := Subtype.val ⁻¹' G.diskLeaf d
  node v := Subtype.val ⁻¹' G.node v
  edge e := Subtype.val ⁻¹' G.edge e
  exists_atlas' := by
    obtain ⟨ends, twist, χ, h, hχ⟩ := hU
    exact ⟨ends, twist, fun c => opensLift U (χ c), h.restrictOpens U hχ⟩

variable {U}

omit [Nonempty U] in
/-- A system of solid tori in a neighbourhood `N ⊆ U` of a graph clasper provides an atlas whose
charts take their values in `U`. -/
theorem IsSurgeryTube.exists_isAtlas_of_subset {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) (hN : N ⊆ U) :
    ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
        ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U := by
  obtain ⟨ends, twist, χ, hχ, hNeq, -⟩ := h
  exact ⟨ends, twist, χ, hχ, fun c p hp => hN (hNeq ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩)⟩

variable (G : GraphClasper o γ)
  (hU : ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
    IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U)

/-- The surface of the restriction of a graph clasper is its surface, as a subset of `U`. -/
theorem carrier_restrictOpens :
    (G.restrictOpens U hU).carrier = Subtype.val ⁻¹' G.carrier := by
  simp only [carrier, preimage_union, preimage_iUnion]
  rfl

/-- The restriction of a system of solid tori of a graph clasper, in a neighbourhood `N ⊆ U` of
the clasper, is a system of solid tori of the restricted clasper. -/
theorem IsSurgeryTube.restrictOpens {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) (hN : N ⊆ U) :
    (G.restrictOpens U (h.exists_isAtlas_of_subset hN)).IsSurgeryTube (Subtype.val ⁻¹' N)
      (fun x => opensLift U (κ x)) := by
  obtain ⟨ends, twist, χ, hχ, hNeq, hκ⟩ := h
  have hχU : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U := fun c p hp =>
    hN (hNeq ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩)
  refine ⟨ends, twist, fun c => opensLift U (χ c), hχ.restrictOpens U hχU, ?_,
    fun x t w hw => ?_⟩
  · subst hNeq
    rw [preimage_iUnion]
    exact iUnion_congr fun c => (image_opensLift (hχU c)).symm
  · exact congrArg (Function.invFun (Subtype.val : U → M)) (hκ x t w hw)

end GraphClasper

section Exchange

variable {U}

omit [Nonempty U] in
/-- A map that is the identity outside a subset `K` of the open set `U` and injective off a
subset `C` of `U` maps the points of `U` off `C` into `U`. -/
theorem apply_mem_opens_of_injOn {f : M → M} {K C : Set M} (hKU : K ⊆ U) (hCU : C ⊆ U)
    (hfK : ∀ p, p ∉ K → f p = p) (hinj : InjOn f Cᶜ) {p : M} (hp : p ∈ U) (hpC : p ∉ C) :
    f p ∈ U := by
  by_contra hy
  have h1 : f (f p) = f p := hfK _ fun h => hy (hKU h)
  have h2 : f p = p := hinj (fun h => hy (hCU h)) hpC h1
  exact hy (by rw [h2]; exact hp)

/-- The cores of the restricted solid tori are the cores, as a subset of `U`. -/
theorem tubeCores_opensLift {ι : Type*} {κ : ι → ℝ × ℂ → M}
    (hκU : ∀ x t, κ x (t, 0) ∈ U) :
    GraphClasper.tubeCores (fun x => opensLift U (κ x)) =
      Subtype.val ⁻¹' GraphClasper.tubeCores κ := by
  ext y
  simp only [GraphClasper.tubeCores, mem_iUnion, mem_range, mem_preimage]
  exact exists_congr fun x => exists_congr fun t => opensLift_eq_iff (hκU x t) y

/-- Restriction of a surgery realised inside a manifold to an open subset.  Let `f` and the
solid tori `ν x` realise inside `M` the surgery along the solid tori `κ x`, whose cores form a
closed set, and let `U` be an open subset of `M` which contains the solid tori `κ x` and `ν x`
and a set outside which `f` is the identity.  Then `f` maps the complement of the cores in `U`
into `U`, and `f` and the solid tori `ν x`, as maps into `U`, realise inside `U` the surgery
along the solid tori `κ x`. -/
theorem IsTubeExchange.restrictOpens {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) (hc : IsClosed (GraphClasper.tubeCores κ)) {K : Set M}
    (hKU : K ⊆ U) (hfK : ∀ p, p ∉ K → f p = p)
    (hκU : ∀ x t w, ‖w‖ < 1 → κ x (t, w) ∈ U)
    (hνU : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q ∈ U) :
    IsTubeExchange (o.restrictOpens U) (fun x => opensLift U (κ x))
      (fun x => opensLift U (ν x)) (opensLift U (f ∘ Subtype.val)) := by
  obtain ⟨hsm, hfinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hκ0 : ∀ x t, κ x (t, 0) ∈ U := fun x t => hκU x t 0 (by simp)
  have hCU : GraphClasper.tubeCores κ ⊆ U := by
    intro y hy
    obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = y := by
      simpa [GraphClasper.tubeCores] using hy
    exact hκ0 x t
  rw [IsTubeExchange, IsTubeRegluing, tubeCores_opensLift hκ0]
  set C : Set M := GraphClasper.tubeCores κ with hC
  have hfU : ∀ p : U, (p : M) ∉ C → f p ∈ U := fun p hp =>
    apply_mem_opens_of_injOn hKU hCU hfK hfinj p.2 hp
  have hval : ∀ p : U, (p : M) ∉ C → (opensLift U (f ∘ Subtype.val) p : M) = f p := fun p hp =>
    coe_opensLift (g := f ∘ Subtype.val) (hfU p hp)
  have hopen : IsOpen ((Subtype.val : U → M) ⁻¹' C)ᶜ :=
    (hc.preimage continuous_subtype_val).isOpen_compl
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hfval : ContMDiffOn I I ∞ (f ∘ (Subtype.val : U → M)) ((Subtype.val : U → M) ⁻¹' C)ᶜ :=
    fun p hp => (hsm p hp).comp p (contMDiff_subtype_val p).contMDiffWithinAt fun q hq => hq
  refine ⟨contMDiffOn_opensLift hfval fun p hp => hfU p hp, fun p hp q hq e => ?_,
    fun p hp => ?_, fun x => contMDiffOn_opensLift (hνs x) (hνU x),
    fun x q hq => preservesAt_opensLift hball hq (hνs x) (hνU x) (hνo x q hq),
    fun x x' q hq q' hq' => ⟨fun e => ?_, fun e => ?_⟩, ?_, ?_, fun x t φ r hr => ?_⟩
  · exact Subtype.ext (hfinj hp hq (by rw [← hval p hp, ← hval q hq, e]))
  · refine preservesAt_opensLift hopen hp hfval (fun q hq => hfU q hq) ?_
    exact Manifold.Orientation.PreservesAt.comp (hfor p hp) (o.restrictOpens_preserves U p)
      (((hsm.contMDiffAt (hc.isOpen_compl.mem_nhds hp))).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · refine (hνinj x x' q hq q' hq').1 ?_
    rw [← coe_opensLift (hνU x q hq), ← coe_opensLift (hνU x' q' hq')]
    exact congrArg Subtype.val e
  · refine Subtype.ext ?_
    rw [coe_opensLift (hνU x q hq), coe_opensLift (hνU x' q' hq')]
    exact (hνinj x x' q hq q' hq').2 e
  · rintro x s ⟨z, hz, e⟩
    refine hcore x s ⟨z, hz, ?_⟩
    rw [← hval z hz, ← coe_opensLift (hνU x (s, 0) ⟨mem_univ _, by simp⟩)]
    exact congrArg Subtype.val e
  · refine eq_univ_of_forall fun y => ?_
    have hy : (y : M) ∈ f '' Cᶜ ∪ ⋃ x, ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [hcov]
      exact mem_univ _
    rcases hy with ⟨p, hp, e⟩ | hy
    · have hpU : p ∈ U := by
        by_contra hpU
        rw [hfK p fun h => hpU (hKU h)] at e
        exact hpU (e ▸ y.2)
      exact Or.inl ⟨⟨p, hpU⟩, hp, Subtype.ext ((hval ⟨p, hpU⟩ hp).trans e)⟩
    · obtain ⟨x, q, hq, e⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨x, q, hq, Subtype.ext ((coe_opensLift (hνU x q hq)).trans e)⟩)
  · have hn : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := fun θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hκq := hκU x t _ (hn φ)
    have hνq : ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∈ U :=
      hνU x _ ⟨mem_univ _, mem_ball_zero_iff.2 (hn t)⟩
    apply Subtype.ext
    rw [coe_opensLift hνq, ← hglue x t φ r hr, ← coe_opensLift hκq]
    refine coe_opensLift (g := f ∘ Subtype.val) ?_
    show f (opensLift U (κ x) (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : M) ∈ U
    rw [coe_opensLift hκq, hglue x t φ r hr]
    exact hνq

end Exchange

namespace GraphClasper

variable {U}

/-- Restriction of a surgery map to an open subset.  Let the map `f` and the solid tori `ν x`
realise surgery on the graph clasper `G` inside `M`, along solid tori `κ x` in a neighbourhood
`N` of `G`, and let `U` be an open subset of `M` that contains `N` and the solid tori `ν x`.
Then the restriction of `f` to `U`, a map of `U` off the cores, realises surgery on the
restriction of `G` inside `U`. -/
theorem IsSurgeryMap.restrictOpens [T2Space M] {G : GraphClasper o γ} {f : M → M} {N : Set M}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) (hN : N ⊆ U)
    {K : Set M} (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hex : IsTubeExchange o κ ν f)
    (hνU : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q ∈ U) :
    (G.restrictOpens U (hκ.exists_isAtlas_of_subset hN)).IsSurgeryMap
      (opensLift U (f ∘ Subtype.val)) := by
  have hκU : ∀ x t w, ‖w‖ < 1 → κ x (t, w) ∈ U := by
    intro x t w hw
    obtain ⟨ends, twist, χ, -, hNeq, hκf⟩ := hκ
    obtain ⟨y, rfl⟩ := ends.surjective x
    rw [hκf y t w hw.le]
    exact hN (hNeq ▸ mem_iUnion.2 ⟨endConstituent y, _,
      slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (hw.le.trans (by norm_num)), rfl⟩)
  refine GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨Subtype.val ⁻¹' N, _,
    fun x => opensLift U (ν x), hκ.restrictOpens hN,
    ⟨Subtype.val ⁻¹' K, ?_, preimage_mono hKN, fun p hp => ?_⟩,
    hex.restrictOpens hκ.isCompact_tubeCores.isClosed (hKN.trans hN) hfK hκU hνU⟩
  · have himg : (Subtype.val : U → M) '' (Subtype.val ⁻¹' K) = K := by
      ext y
      exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun hy => ⟨⟨y, hN (hKN hy)⟩, hy, rfl⟩⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hK
  · have hp' : f p = p := hfK p hp
    exact (opensLift_eq_iff (g := f ∘ Subtype.val) (by show f p ∈ U; rw [hp']; exact p.2) p).2 hp'

end GraphClasper

end Clasper
