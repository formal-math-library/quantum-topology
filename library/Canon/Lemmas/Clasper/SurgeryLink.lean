/-
The image of a link under a map realising surgery on a graph clasper.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.Link

/-!
# The result of surgery on a link along a tame graph clasper

A map `f` that realises surgery on a graph clasper `G` for a link
(`Clasper.GraphClasper.IsSurgeryMap`) is smooth, injective and a local diffeomorphism off the
components of the framed link associated with `G`, and these components do not meet the link.
It moves only points of a compact subset of the interior of the manifold, so that in a Hausdorff
manifold it is the identity near the boundary.  So the image of the link under `f` is a link
again, with the same end points.

## Main results

* `Clasper.GraphClasper.IsSurgeryTube.apply_notMem`: the solid tori of the associated framed link
  do not meet the set for which the clasper is a clasper.
* `Clasper.GraphClasper.IsSurgeryMap.exists_knotLink`: the image under a surgery map of a closed
  link that lies in that set is a closed link.
* `Clasper.GraphClasper.IsSurgeryMap.eventually_apply_eq_of_mem_boundary`: a surgery map is the
  identity near the boundary.
* `Clasper.Link.exists_isSurgery_of_isSurgeryMap`: in a Hausdorff manifold, with or without
  boundary, surgery on a tame graph clasper for a link has a result.
-/

open scoped Manifold ContDiff Topology

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- The solid tori of the framed link associated with a graph clasper for `γ` do not meet
`γ`. -/
theorem IsSurgeryTube.apply_notMem {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : κ x (t, w) ∉ γ := by
  obtain ⟨ends, twist, χ, ⟨-, -, -, -, -, -, -, hγl, hγn, hγd⟩, -, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t w hw]
  have hw2 : ‖w‖ ≤ 2 := hw.trans (by norm_num)
  have hmem := slotRot_stdTube_mem_chartDomain_of_norm_le_two y t hw2
  rcases y with l | d | ⟨v, k⟩
  · exact hγl l _ hmem
  · obtain ⟨F, hF, hγ⟩ := hγd d
    intro hx
    have h1 := (hγ _ hmem).1 hx
    have h2 := hF _ h1
    have h3 : slotRot (endSlot (Sum.inr (Sum.inl d) :
        Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)) (stdTube (t, w)) =
        stdTube (t, w) := by
      show slotRot 0 (stdTube (t, w)) = stdTube (t, w)
      simp [slotRot, slotDir]
    rw [h3] at h2
    exact absurd h2 (not_lt.2 (stdTube_mem_leafDomain_of_norm_le_two t hw2).2.le)
  · exact hγn v _ hmem

/-- The set for which a graph clasper is a clasper does not meet the components of the
associated framed link. -/
theorem IsSurgeryTube.subset_compl_tubeCores {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    γ ⊆ (tubeCores κ)ᶜ := by
  intro p hp hcore
  obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = p := by
    simpa [tubeCores] using hcore
  exact h.apply_notMem x t (w := 0) (by simp) hp

/-- A map that preserves orientation at a point where the tangent space is not zero is
differentiable there. -/
private theorem mdifferentiableAt_of_preservesAt {f : M → M} {p : M} (h : o.PreservesAt o f p)
    {v : TangentSpace I p} (hv : v ≠ 0) : MDifferentiableAt I I f p := by
  by_contra hnot
  obtain ⟨A, hA, -⟩ := h
  have h0 : A v = 0 := by
    rw [hA, mfderiv_zero_of_not_mdifferentiableAt hnot]
    rfl
  exact hv (A.injective (h0.trans (map_zero A).symm))

/-- A map that preserves orientation at a point carries a curve with non-zero velocity through
that point to a curve with non-zero velocity. -/
private theorem mfderiv_comp_ne_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H' N'] {f : M → M} {g : N' → M} {t : N'}
    (hpres : o.PreservesAt o f (g t)) (hg : MDifferentiableAt J I g t)
    (h0 : mfderiv J I g t ≠ 0) : mfderiv J I (fun s => f (g s)) t ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, mfderiv J I g t v ≠ 0 := by
    by_contra hall
    exact h0 (ContinuousLinearMap.ext fun v => not_not.1 fun hv => hall ⟨v, hv⟩)
  have hfd : MDifferentiableAt I I f (g t) := mdifferentiableAt_of_preservesAt hpres hv
  intro h
  have hcomp : mfderiv J I (f ∘ g) t = (mfderiv I I f (g t)).comp (mfderiv J I g t) :=
    mfderiv_comp t hfd hg
  obtain ⟨A, hA, -⟩ := hpres
  have h1 : mfderiv I I f (g t) (mfderiv J I g t v) = 0 := by
    have := DFunLike.congr_fun hcomp v
    rw [show (f ∘ g) = fun s => f (g s) from rfl, h] at this
    exact this.symm
  rw [← hA] at h1
  exact hv (A.injective (h1.trans (map_zero A).symm))

/-- The image under a map realising surgery on a graph clasper for `γ` of a closed link that
lies in `γ` is a closed link. -/
theorem IsSurgeryMap.exists_knotLink {G : GraphClasper o γ} {f : M → M} (hf : G.IsSurgeryMap f)
    {c : ℕ} (L : Knot.Link I M c) (hL : ∀ j s, L j s ∈ γ) :
    ∃ L' : Knot.Link I M c, ∀ j s, L' j s = f (L j s) := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨N, κ, ν, hκ, -, -, hsm, hinj, hpres, -⟩ := hf
  have hmem : ∀ j s, L j s ∈ (tubeCores κ)ᶜ := fun j s => hκ.subset_compl_tubeCores (hL j s)
  exact ⟨{
    toFun := fun j s => f (L j s)
    contMDiff' := fun j => hsm.comp_contMDiff (L.contMDiff j) (hmem j)
    periodic' := fun j s => by
      show f (L j (s + 2 * Real.pi)) = f (L j s)
      rw [L.periodic j s]
    mfderiv_ne_zero' := fun j s => mfderiv_comp_ne_zero (hpres _ (hmem j s))
      ((L.contMDiff j).mdifferentiableAt (by simp)) (L.mfderiv_ne_zero j s)
    injective' := fun i j s t h => L.injective (hinj (hmem i s) (hmem j t) h) }, fun j s => rfl⟩

/-- The components of the framed link associated with a graph clasper lie in the interior of the
manifold. -/
theorem IsSurgeryTube.tubeCores_subset_interior {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    tubeCores κ ⊆ I.interior M := by
  obtain ⟨ends, twist, χ, ⟨-, hint, -⟩, -, hκ⟩ := h
  intro p hp
  obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = p := by
    simpa [tubeCores] using hp
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t 0 (by simp)]
  exact (hint _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (by simp))).1

/-- In a Hausdorff manifold a map that realises surgery on a graph clasper is the identity near
every point of the boundary: it moves only points of a compact subset of the interior. -/
theorem IsSurgeryMap.eventually_apply_eq_of_mem_boundary [T2Space M] {G : GraphClasper o γ}
    {f : M → M} (hf : G.IsSurgeryMap f) {p : M} (hp : p ∈ I.boundary M) :
    ∀ᶠ q in 𝓝 p, f q = q := by
  obtain ⟨N, κ, ν, ⟨ends, twist, χ, ⟨-, hint, -⟩, rfl, -⟩, ⟨K, hK, hKN, hout⟩, -⟩ := hf
  have hpK : p ∉ K := fun h => by
    obtain ⟨c, q, hq, rfl⟩ := Set.mem_iUnion.1 (hKN h)
    have h1 := (hint c q hq).1
    rw [← ModelWithCorners.compl_boundary] at h1
    exact h1 hp
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq using hout q hq

/-- A map that realises surgery on a graph clasper for `γ` carries no interior point of `γ` to
the boundary of the manifold. -/
theorem IsSurgeryMap.mem_boundary_of_apply_mem_boundary {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) {x : M} (hx : x ∈ γ) (h : f x ∈ I.boundary M) :
    x ∈ I.boundary M := by
  have hfix := hf.apply_of_mem_boundary h
  obtain ⟨N, κ, ν, hκ, -, -, -, hinj, -⟩ := hf
  have h1 : f x ∈ (tubeCores κ)ᶜ := fun hc => by
    have h2 := hκ.tubeCores_subset_interior hc
    rw [← ModelWithCorners.compl_boundary] at h2
    exact h2 h
  have h3 : f x = x := hinj h1 (hκ.subset_compl_tubeCores hx) hfix
  rwa [h3] at h

end GraphClasper

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- Surgery on a graph clasper without constituents does not change the link. -/
theorem IsSurgery.eq_of_isEmpty {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier}
    (h : γ.IsSurgery G γ')
    (hG : IsEmpty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)) : γ' = γ := by
  obtain ⟨f, hf, harc, hcirc⟩ := h
  apply Link.ext
  · intro i t
    rw [harc, hf.apply_of_isEmpty hG]
  · intro j s
    rw [hcirc, hf.apply_of_isEmpty hG]

/-- In a Hausdorff manifold, with or without boundary, surgery on a tame graph clasper for a link
has a result: the image of the link under a map that realises the surgery is a link with the
same end points.  The map is the identity near the boundary, so that the arcs keep their end
points and meet the boundary as before; off the framed link it is an injective local
diffeomorphism, so that the images of the components are embedded and disjoint. -/
theorem exists_isSurgery_of_isSurgeryMap [T2Space M] {γ : Link I M P c}
    {G : GraphClasper o γ.carrier} {f : M → M} (hf : G.IsSurgeryMap f) :
    ∃ γ' : Link I M P c, γ.IsSurgery G γ' ∧ (∀ i t, γ'.arc i t = f (γ.arc i t)) ∧
      ∀ j s, γ'.toFun j s = f (γ.toFun j s) := by
  obtain ⟨L', hL'⟩ := hf.exists_knotLink γ.toLink fun j s => γ.circle_mem_carrier j s
  have hfix : ∀ p ∈ I.boundary M, f p = p := fun p hp => hf.apply_of_mem_boundary hp
  have hnear : ∀ p ∈ I.boundary M, ∀ᶠ q in 𝓝 p, f q = q := fun p hp =>
    hf.eventually_apply_eq_of_mem_boundary hp
  have hbd : ∀ x ∈ γ.carrier, f x ∈ I.boundary M → x ∈ I.boundary M := fun x hx h =>
    hf.mem_boundary_of_apply_mem_boundary hx h
  have hf' := hf
  obtain ⟨N, κ, ν, hκ, -, -, hsm, hinj, hpres, -⟩ := hf
  have hmemA : ∀ i t, γ.arc i t ∈ (GraphClasper.tubeCores κ)ᶜ := fun i t =>
    hκ.subset_compl_tubeCores (γ.arc_mem_carrier i t)
  have hmemC : ∀ j s, γ.toFun j s ∈ (GraphClasper.tubeCores κ)ᶜ := fun j s =>
    hκ.subset_compl_tubeCores (γ.circle_mem_carrier j s)
  have hend : ∀ i (t : Set.Icc (0 : ℝ) 1), (t : ℝ) = 0 ∨ (t : ℝ) = 1 →
      f (γ.arc i t) = γ.arc i t := fun i t ht => hfix _ ((γ.arc_mem_boundary_iff i t).2 ht)
  refine ⟨{
    toLink := L'
    arc := fun i t => f (γ.arc i t)
    arc_zero' := fun i => (hend i 0 (Or.inl rfl)).trans (γ.arc_zero i)
    arc_one' := fun i => (hend i 1 (Or.inr rfl)).trans (γ.arc_one i)
    arc_contMDiff' := fun i => hsm.comp_contMDiff (γ.arc_contMDiff i) (hmemA i)
    arc_mfderiv_ne_zero' := fun i t => GraphClasper.mfderiv_comp_ne_zero (hpres _ (hmemA i t))
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp)) (γ.arc_mfderiv_ne_zero i t)
    arc_injective' := fun i i' t t' h => γ.arc_injective (hinj (hmemA i t) (hmemA i' t') h)
    arc_ne_circle' := fun i t j s h =>
      γ.arc_ne_circle i t j s (hinj (hmemA i t) (hmemC j s) (h.trans (hL' j s)))
    arc_mem_boundary_iff' := fun i t =>
      ⟨fun h => (γ.arc_mem_boundary_iff i t).1 (hbd _ (γ.arc_mem_carrier i t) h), fun h => by
        rw [hend i t h]
        exact (γ.arc_mem_boundary_iff i t).2 h⟩
    arc_transverse' := fun i t ht => by
      obtain ⟨g, hg, hg0, hgd⟩ := γ.arc_transverse' i t ht
      refine ⟨g, hg, hg0, ?_⟩
      have hcont : ContinuousAt (γ.arc i) t := (γ.arc_contMDiff i).continuous.continuousAt
      have hev : (fun s => g (f (γ.arc i s))) =ᶠ[𝓝 t] fun s => g (γ.arc i s) := by
        filter_upwards [hcont.eventually (hnear _ ((γ.arc_mem_boundary_iff i t).2 ht))] with s hs
        rw [hs]
      rw [hev.mfderiv_eq]
      exact hgd
    circle_mem_interior' := fun j s => by
      show L' j s ∈ I.interior M
      rw [hL' j s]
      by_contra hnot
      have h1 : f (γ.toFun j s) ∈ I.boundary M := by
        rw [← ModelWithCorners.compl_interior]
        exact hnot
      have h2 := hbd _ (γ.circle_mem_carrier j s) h1
      rw [← ModelWithCorners.compl_interior] at h2
      exact h2 (γ.circle_mem_interior j s) }, ⟨f, hf', fun i t => rfl, hL'⟩, fun i t => rfl, hL'⟩

end Link

end Clasper
