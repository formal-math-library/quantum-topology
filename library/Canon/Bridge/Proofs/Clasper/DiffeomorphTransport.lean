/-
Links, graph claspers and `A_k`-moves carried along a diffeomorphism of oriented manifolds.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# `A_k`-moves along a diffeomorphism

An orientation-preserving diffeomorphism `Φ` of two oriented manifolds, possibly over different
models, carries links to links, equivalent links to equivalent links, graph claspers to graph
claspers with the same `A`-degree and surgery maps to surgery maps.  So it carries
`A_k`-equivalent links to `A_k`-equivalent ones.  The case of use is a change of the model vector
space, `Φ` being the identity.

## Main definitions and results

* `Clasper.Link.mapDiffeomorph`: the image of a link.
* `Clasper.Link.Equivalent.mapDiffeomorph`, `Clasper.Link.AEquivalent.mapDiffeomorph`.
* `Clasper.Link.aEquivalent_mapDiffeomorph_iff`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {a c : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'}

namespace Link

variable [IsManifold I' ∞ M'] [T2Space M']

/-- The image of a link under a diffeomorphism, of the pattern carried by it. -/
def mapDiffeomorph (γ : Link I M P c) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e) :
    Link I' M' P' c where
  toLink := γ.toLink.mapDiffeo Φ
  arc i t := Φ (γ.arc i t)
  arc_zero' i := (congrArg Φ (γ.arc_zero i)).trans (hP _)
  arc_one' i := (congrArg Φ (γ.arc_one i)).trans (hP _)
  arc_contMDiff' i := Φ.contMDiff.comp (γ.arc_contMDiff i)
  arc_mfderiv_ne_zero' i t h := by
    have hc : mfderiv (𝓡∂ 1) I' (Φ ∘ γ.arc i) t = 0 := h
    rw [mfderiv_comp t (Φ.mdifferentiable (by simp) _)
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp))] at hc
    refine γ.arc_mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => ?_)
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (γ.arc i t)).injective
      ((congrArg (fun A => A v) hc).trans (map_zero _).symm)
  arc_injective' i i' t t' h := γ.arc_injective (Φ.injective h)
  arc_ne_circle' i t j s h := γ.arc_ne_circle i t j s (Φ.injective h)
  arc_mem_boundary_iff' i t := by
    rw [← γ.arc_mem_boundary_iff i t, ← Φ.preimage_boundary (by simp)]
    rfl
  arc_transverse' i t ht := by
    obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i t ht
    refine ⟨f ∘ Φ.symm, hf.comp Φ.symm.contMDiff, fun y hy => hf0 _ ?_, ?_⟩
    · have := (Φ.symm.image_boundary (n := ∞) (by simp)).subset (mem_image_of_mem _ hy)
      exact this
    · have hcongr : (fun s => (f ∘ Φ.symm) (Φ (γ.arc i s))) = fun s => f (γ.arc i s) :=
        funext fun s => congrArg f (Φ.symm_apply_apply _)
      rw [hcongr]
      exact hne
  circle_mem_interior' j s := by
    have := (Φ.preimage_interior (n := ∞) (by simp)).symm.subset (γ.circle_mem_interior j s)
    exact this

variable (γ : Link I M P c) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e)

/-- The arcs of the image of a link. -/
@[simp] theorem mapDiffeomorph_arc (i : Fin a) (t : Set.Icc (0 : ℝ) 1) :
    (γ.mapDiffeomorph Φ hP).arc i t = Φ (γ.arc i t) := rfl

/-- The circles of the image of a link. -/
@[simp] theorem mapDiffeomorph_toFun (j : Fin c) (s : ℝ) :
    (γ.mapDiffeomorph Φ hP).toFun j s = Φ (γ.toFun j s) := rfl

/-- The points of the image of a link are the images of its points. -/
theorem carrier_mapDiffeomorph : (γ.mapDiffeomorph Φ hP).carrier = Φ '' γ.carrier := by
  simp only [carrier, image_union, image_iUnion, ← range_comp]
  rw [← Knot.Link.carrier_mapDiffeo]
  rfl

/-- A point lies on the image of a link when its preimage lies on the link. -/
theorem apply_mem_carrier_mapDiffeomorph_iff (x : M) :
    Φ x ∈ (γ.mapDiffeomorph Φ hP).carrier ↔ x ∈ γ.carrier := by
  rw [carrier_mapDiffeomorph]
  exact Φ.injective.mem_set_image

variable {γ}

/-- A diffeomorphism carries equivalent links to equivalent links. -/
theorem Equivalent.mapDiffeomorph {γ' : Link I M P c} (h : γ.Equivalent γ') :
    (γ.mapDiffeomorph Φ hP).Equivalent (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  refine ⟨fun t => (Φ.symm.trans (ψ t)).trans Φ, ?_, ?_, fun t e => ?_, fun i => ?_, fun j => ?_⟩
  · exact Φ.contMDiff.comp (hsm.comp (contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd)))
  · ext y
    simp [h0]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply, ← hP, Diffeomorph.symm_apply_apply, hfix]
  · obtain ⟨φ, hφ0, hφ⟩ := harc i
    exact ⟨φ, hφ0, fun t => by simp [hφ]⟩
  · obtain ⟨φ, hφp, hφ⟩ := hcirc j
    exact ⟨φ, hφp, fun s => by simp [hφ]⟩

/-- Carrying a link back gives the link. -/
theorem mapDiffeomorph_symm_mapDiffeomorph [IsManifold I ∞ M] [T2Space M] (γ : Link I M P c)
    (hP' : ∀ e, Φ.symm (P' e) = P e) :
    (γ.mapDiffeomorph Φ hP).mapDiffeomorph Φ.symm hP' = γ :=
  Link.ext (fun _ _ => Φ.symm_apply_apply _) fun _ _ => Φ.symm_apply_apply _

/-- A link of the carried pattern is the image of a link. -/
theorem exists_mapDiffeomorph_eq [IsManifold I ∞ M] [T2Space M] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e)
    (δ : Link I' M' P' c) : ∃ γ : Link I M P c, γ.mapDiffeomorph Φ hP = δ :=
  ⟨δ.mapDiffeomorph Φ.symm fun e => by rw [← hP e]; exact Φ.symm_apply_apply _,
    Link.ext (fun i t => Φ.apply_symm_apply _) fun j s => Φ.apply_symm_apply _⟩

end Link

section Clasper

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The image of an atlas of star charts under an orientation-preserving diffeomorphism. -/
theorem IsAtlas.mapDiffeomorph [IsManifold I 1 M] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {nl nd nn ne : ℕ}
    {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    IsAtlas o' γ' (fun l => Φ '' leaf l) (fun d => Φ '' diskLeaf d) (fun v => Φ '' node v)
      (fun e => Φ '' edge e) ends twist (fun c => Φ ∘ χ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun c => Φ.contMDiff.comp_contMDiffOn (h1 c), fun c p hp => ⟨?_, ?_⟩, fun l => ?_,
    fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => Φ.injective.eq_iff.trans (h7 c c' p p' hp hp'),
    fun l p hp => (hγ _).not.2 (h8 l p hp), fun v p hp => (hγ _).not.2 (h9 v p hp),
    fun d => ?_⟩
  · have := (Φ.preimage_interior (n := ∞) (by simp)).symm.subset (h2 c p hp).1
    exact this
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (h2 c p hp).2
      (Φ.mdifferentiable (by simp) _)
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)).mdifferentiableAt (by simp))
  · change Φ '' leaf l = _
    rw [h3 l, image_image]
    rfl
  · change Φ '' diskLeaf d = _
    rw [h4 d, image_image]
    rfl
  · change Φ '' node v = _
    rw [h5 v, image_image]
    rfl
  · change Φ '' edge (ends x).1 = _
    rw [h6 x, image_image]
    rfl
  · obtain ⟨F, hF1, hF2⟩ := h10 d
    exact ⟨F, hF1, fun p hp => (hγ _).trans (hF2 p hp)⟩

namespace GraphClasper

/-- The image of a graph clasper under an orientation-preserving diffeomorphism. -/
def mapDiffeomorph (G : GraphClasper o γ) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ)
    (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) : GraphClasper o' γ' where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := Φ '' G.leaf l
  diskLeaf d := Φ '' G.diskLeaf d
  node v := Φ '' G.node v
  edge e := Φ '' G.edge e
  exists_atlas' := by
    obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
    exact ⟨ends, twist, fun c => Φ ∘ χ c, h.mapDiffeomorph Φ hor hγ⟩

variable (G : GraphClasper o γ) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ)
  (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ)

/-- The surface of the image of a graph clasper. -/
theorem carrier_mapDiffeomorph : (G.mapDiffeomorph Φ hor hγ).carrier = Φ '' G.carrier := by
  simp only [carrier, mapDiffeomorph, image_union, image_iUnion]

/-- A piece of the image lies in the component of an image point exactly when the piece lies in
the component of the point. -/
theorem image_subset_connectedComponentIn_iff {x : M} (hx : x ∈ G.carrier) (A : Set M) :
    Φ '' A ⊆ connectedComponentIn (G.mapDiffeomorph Φ hor hγ).carrier (Φ x) ↔
      A ⊆ connectedComponentIn G.carrier x := by
  have h : Φ '' connectedComponentIn G.carrier x =
      connectedComponentIn (Φ '' G.carrier) (Φ x) :=
    Φ.toHomeomorph.image_connectedComponentIn hx
  rw [carrier_mapDiffeomorph, ← h]
  exact image_subset_image_iff Φ.injective

/-- The image of an admissible graph clasper is admissible. -/
theorem IsAdmissible.mapDiffeomorph {G : GraphClasper o γ} (h : G.IsAdmissible)
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsAdmissible := by
  intro y hy
  rw [carrier_mapDiffeomorph] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨d, hd⟩ := h x hx
  exact ⟨d, (G.image_subset_connectedComponentIn_iff Φ hor hγ hx _).2 hd⟩

/-- The image of a simple graph clasper is simple. -/
theorem IsSimple.mapDiffeomorph {G : GraphClasper o γ} (h : G.IsSimple)
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsSimple := fun d => by
  obtain ⟨x, hx⟩ := h d
  refine ⟨Φ x, ?_⟩
  rw [← image_singleton, ← hx]
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hy⟩
    exact ⟨z, ⟨hz, (hγ z).1 hy⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, (hγ z).2 hz.2⟩

/-- The image of a graph clasper has the same `A`-degree. -/
theorem aDegree_mapDiffeomorph : (G.mapDiffeomorph Φ hor hγ).aDegree = G.aDegree := by
  have key : ∀ x ∈ G.carrier,
      componentADegree (G.mapDiffeomorph Φ hor hγ).carrier (G.mapDiffeomorph Φ hor hγ).diskLeaf
        (G.mapDiffeomorph Φ hor hγ).node (Φ x) =
        componentADegree G.carrier G.diskLeaf G.node x := fun x hx => by
    unfold componentADegree
    congr 2 <;> ext d <;> exact G.image_subset_connectedComponentIn_iff Φ hor hγ hx _
  unfold aDegree minComponentADegree
  conv_lhs => arg 1; arg 2; rw [carrier_mapDiffeomorph]
  rw [image_image]
  exact congrArg sInf (image_congr key)

/-- The solid tori of the framed link are carried along. -/
theorem IsSurgeryTube.mapDiffeomorph {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsSurgeryTube (Φ '' N) (fun x => Φ ∘ κ x) := by
  obtain ⟨ends, twist, χ, hχ, hN, hκ⟩ := h
  refine ⟨ends, twist, fun c => Φ ∘ χ c, hχ.mapDiffeomorph Φ hor hγ, ?_, fun x t w hw => ?_⟩
  · rw [hN, image_iUnion]
    exact iUnion_congr fun c => (image_comp Φ (χ c) _).symm
  · exact congrArg Φ (hκ x t w hw)

end GraphClasper

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Surgery along solid tori is carried along an orientation-preserving diffeomorphism. -/
theorem IsFramedSurgery.mapDiffeomorph [IsManifold I 1 M] [IsManifold I' 1 M'] [T2Space M]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsFramedSurgery o κ o f ν) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ)
    (hor' : o'.Preserves o Φ.symm) :
    IsFramedSurgery o' (fun x => Φ ∘ κ x) o' (Φ ∘ f ∘ Φ.symm) (fun x => Φ ∘ ν x) := by
  obtain ⟨⟨hfin, hκs, hκo, hκi⟩, hfs, hfi, hfo, hνs, hνo, hνi, hνc, hcov, hglue⟩ := h
  have hcores : GraphClasper.tubeCores (fun x => Φ ∘ κ x) = Φ '' GraphClasper.tubeCores κ := by
    simp only [GraphClasper.tubeCores, image_iUnion]
    exact iUnion_congr fun x => range_comp Φ _
  have hcompl : (GraphClasper.tubeCores fun x => Φ ∘ κ x)ᶜ =
      Φ.symm ⁻¹' (GraphClasper.tubeCores κ)ᶜ := by
    rw [hcores, preimage_compl]
    congr 1
    exact Φ.toEquiv.image_eq_preimage_symm _
  have himg : (Φ ∘ f ∘ Φ.symm) '' (GraphClasper.tubeCores fun x => Φ ∘ κ x)ᶜ =
      Φ '' (f '' (GraphClasper.tubeCores κ)ᶜ) := by
    rw [hcompl, image_comp, image_comp]
    congr 2
    exact Φ.symm.toEquiv.surjective.image_preimage _
  have hopen : ∀ {x : ι}, ∀ q ∈ univ ×ˢ Metric.ball (0 : ℂ) 1,
      univ ×ˢ Metric.closedBall (0 : ℂ) 1 ∈ nhds (q : ℝ × ℂ) := fun q hq =>
    Filter.mem_of_superset ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq)
      (prod_mono subset_rfl Metric.ball_subset_closedBall)
  refine ⟨⟨hfin, fun x => Φ.contMDiff.comp_contMDiffOn (hκs x), fun x q hq => ?_,
    fun x x' q hq q' hq' => Φ.injective.eq_iff.trans (hκi x x' q hq q' hq')⟩,
    ?_, ?_, fun p hp => ?_, fun x => Φ.contMDiff.comp_contMDiffOn (hνs x), fun x q hq => ?_,
    fun x x' q hq q' hq' => Φ.injective.eq_iff.trans (hνi x x' q hq q' hq'),
    fun x s hm => ?_, ?_, fun x t φ r hr => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (hκo x q hq)
      (Φ.mdifferentiable (by simp) _)
      (((hκs x).contMDiffAt (hopen (x := x) q hq)).mdifferentiableAt (by simp))
  · rw [hcompl]
    exact Φ.contMDiff.comp_contMDiffOn (hfs.comp Φ.symm.contMDiff.contMDiffOn fun p hp => hp)
  · rw [hcompl]
    exact Φ.injective.comp_injOn (hfi.comp Φ.symm.injective.injOn fun p hp => hp)
  · rw [hcompl] at hp
    have hcl : IsOpen (GraphClasper.tubeCores κ)ᶜ := by
      have hc : ∀ x, IsCompact (range fun t : ℝ => κ x (t, 0)) := fun x => by
        have hper : Function.Periodic (fun t : ℝ => κ x (t, 0)) (2 * Real.pi) := fun t =>
          (hκi x x (t + 2 * Real.pi, 0) (by simp) (t, 0) (by simp)).2
            ⟨rfl, rfl, by push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I,
                mul_one]⟩
        rw [← hper.image_Icc Real.two_pi_pos 0]
        refine isCompact_Icc.image_of_continuousOn ?_
        exact (hκs x).continuousOn.comp (by fun_prop) fun t _ => by simp
      have := hfin
      exact (isCompact_iUnion hc).isClosed.isOpen_compl
    have hmd : MDifferentiableAt I I f (Φ.symm p) :=
      (hfs.contMDiffAt (hcl.mem_nhds hp)).mdifferentiableAt (by simp)
    exact (hor _).comp ((hfo _ hp).comp (hor' p) hmd (Φ.symm.mdifferentiable (by simp) _))
      (Φ.mdifferentiable (by simp) _)
      (hmd.comp p (Φ.symm.mdifferentiable (by simp) _))
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (hνo x q hq)
      (Φ.mdifferentiable (by simp) _)
      (((hνs x).contMDiffAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq)).mdifferentiableAt (by simp))
  · rw [himg] at hm
    exact hνc x s (Φ.injective.mem_set_image.1 hm)
  · rw [himg]
    simp only [image_comp]
    rw [← image_iUnion, ← image_union, hcov, image_univ]
    exact Φ.toEquiv.surjective.range_eq
  · simp only [Function.comp_apply, Diffeomorph.symm_apply_apply, hglue x t φ r hr]

/-- Surgery maps are carried along an orientation-preserving diffeomorphism. -/
theorem GraphClasper.IsSurgeryMap.mapDiffeomorph [T2Space M] {G : GraphClasper o γ} {f : M → M}
    (h : G.IsSurgeryMap f) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hor : o.Preserves o' Φ)
    (hor' : o'.Preserves o Φ.symm) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsSurgeryMap (Φ ∘ f ∘ Φ.symm) := by
  obtain ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hfix⟩, hs⟩ := h
  refine ⟨Φ '' N, _, _, hκ.mapDiffeomorph Φ hor hγ,
    ⟨Φ '' K, hK.image Φ.continuous, image_mono hKN, fun p hp => ?_⟩,
    hs.mapDiffeomorph Φ hor hor'⟩
  have hp' : Φ.symm p ∉ K := fun h => hp ⟨_, h, Φ.apply_symm_apply p⟩
  simp [hfix _ hp']

end Clasper

namespace Link

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {γ γ' : Link I M P c} {k : ℕ}

/-- An orientation-preserving diffeomorphism carries `A_k`-moves to `A_k`-moves. -/
theorem IsAMove.mapDiffeomorph [T2Space M] (h : γ.IsAMove o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).IsAMove o' k (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨G, γ₁, hadm, hdeg, ⟨f, hf, harc, hcirc⟩, he⟩ := h
  have hγ : ∀ x, Φ x ∈ (γ.mapDiffeomorph Φ hP).carrier ↔ x ∈ γ.carrier :=
    γ.apply_mem_carrier_mapDiffeomorph_iff Φ hP
  refine ⟨G.mapDiffeomorph Φ hor hγ, γ₁.mapDiffeomorph Φ hP, hadm.mapDiffeomorph Φ hor hγ,
    (G.aDegree_mapDiffeomorph Φ hor hγ).trans hdeg,
    ⟨_, hf.mapDiffeomorph Φ hor hor' hγ, fun i t => ?_, fun j s => ?_⟩,
    he.mapDiffeomorph Φ hP⟩
  · simp [harc]
  · simp [hcirc]

/-- An orientation-preserving diffeomorphism carries `A_k`-equivalent links to `A_k`-equivalent
links. -/
theorem AEquivalent.mapDiffeomorph [T2Space M] (h : γ.AEquivalent o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).AEquivalent o' k (γ'.mapDiffeomorph Φ hP) := by
  induction h with
  | rel A B hAB =>
    exact .rel _ _ (hAB.imp (fun h => h.mapDiffeomorph Φ hP hor hor')
      (fun h => h.mapDiffeomorph Φ hP))
  | refl A => exact .refl _
  | symm A B _ ih => exact ih.symm _ _
  | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Links are `A_k`-equivalent exactly when their images under an orientation-preserving
diffeomorphism are. -/
theorem aEquivalent_mapDiffeomorph_iff [T2Space M] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).AEquivalent o' k (γ'.mapDiffeomorph Φ hP) ↔ γ.AEquivalent o k γ' := by
  refine ⟨fun h => ?_, fun h => h.mapDiffeomorph Φ hP hor hor'⟩
  have hP' : ∀ e, Φ.symm (P' e) = P e := fun e => by rw [← hP e]; exact Φ.symm_apply_apply _
  have hor'' : o.Preserves o' Φ.symm.symm := hor
  have h' := h.mapDiffeomorph Φ.symm hP' hor' hor''
  rwa [mapDiffeomorph_symm_mapDiffeomorph, mapDiffeomorph_symm_mapDiffeomorph] at h'

end Link

end Clasper
