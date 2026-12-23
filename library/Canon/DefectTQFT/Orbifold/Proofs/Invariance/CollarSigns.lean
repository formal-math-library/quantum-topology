/-
Fundamental signs of a triangulation and of its enlargement by a collar.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollaredUniqueness
import Canon.DefectTQFT.Proofs.PL.Degree
import Canon.DefectTQFT.Proofs.PL.Chains.AwayFinsupp
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# Fundamental signs and collars

The boundary of the chain of fundamental signs lies over the boundary of the manifold. So a
renumbering of the vertices carries this chain to the one of the renumbered triangulation. If a
triangulation is enlarged by an amalgamation along an orientation preserving push and the added
simplices collapse in the projection back, then the projection carries the chain of the enlarged
triangulation to the old one.

* `DefectTQFT.mem_boundary_of_mapDomain_tail_ne_zero`: the boundary of the chain.
* `DefectTQFT.push_reindex_signedTuples`: renumbering.
* `DefectTQFT.signedTuples_piece`: the values on a piece.
* `DefectTQFT.push_eq_signedTuples_of_piece`: the projection.
-/

open Finset Function Module AlgebraicTopology AbstractSimplicialComplex
open Canon.Stellar (baseFaces push push_swap exists_of_mem_support_push exists_vertex_comp_eq
  apply_eq_zero_of_swap)
open scoped Manifold

noncomputable section

namespace DefectTQFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T U : TriangulationB W} {d : ℕ}
  {ε : T.Simplex (d + 1) → ℤˣ}

omit [FiniteDimensional ℝ E] in
/-- The boundary of the chain of fundamental signs lies over the boundary of the manifold. -/
theorem mem_boundary_of_mapDomain_tail_ne_zero
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) {r : Fin (d + 1) → Fin T.numVertices}
    (hr : (signedTuples T ε).mapDomain Fin.tail r ≠ 0) {y : T.complex.stdRealization}
    (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace (univ.image r)) :
    T.toHomeomorph y ∈ I.boundary W := by
  classical
  let B : Set (Finset (Fin T.numVertices)) :=
    {b | ∀ z : T.complex.stdRealization, (z : Fin T.numVertices → ℝ) ∈ closedFace b →
      T.toHomeomorph z ∈ I.boundary W}
  have h := isOrientation_push_signedTuples (φ := Embedding.refl _) (B := B) (ε := ε) fun t ht => by
    obtain ⟨z, hz, hint⟩ : ∃ z : T.complex.stdRealization,
        (z : Fin T.numVertices → ℝ) ∈ closedFace t.1 ∧ T.toHomeomorph z ∉ I.boundary W := by
      simp only [B, Embedding.coe_refl, image_id, Set.mem_ofPred_eq, not_forall] at ht
      obtain ⟨z, hz, h⟩ := ht
      exact ⟨z, hz, h⟩
    have hvert : ∀ v ∈ t.1, ∃ k, t.vertex k = v := fun v hv => by
      have := (range_orderEmbOfFin t.1 t.2.2).symm ▸ (mem_coe.2 hv)
      exact this
    have hsum : ∑ k, (z : Fin T.numVertices → ℝ) (t.vertex k) = 1 := by
      rw [← hz.1.2, ← sum_image t.vertex.injective.injOn]
      refine sum_subset (subset_univ _) fun v _ hv => hz.2 v fun hvt => hv ?_
      obtain ⟨k, rfl⟩ := hvert v hvt
      exact mem_image_of_mem _ (mem_univ k)
    refine sum_face_sign_eq_zero hε t
      (b := ⟨fun k => (z : Fin T.numVertices → ℝ) (t.vertex k), fun k => hz.1.1 _, hsum⟩)
      ((I.isInteriorPoint_or_isBoundaryPoint _).resolve_right ?_)
    refine fun hb => hint ?_
    refine (?_ : t.toSingular _ = T.toHomeomorph z) ▸ hb
    refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
    by_cases hv : v ∈ t.1
    · obtain ⟨k, rfl⟩ := hvert v hv
      exact t.map_vertex_apply _ k
    · rw [hz.2 v hv]
      exact (AbstractSimplicialComplex.map_mem_closedFace t.vertex
        (orderEmbOfFin_mem _ _) _).2 v hv
  by_contra hy'
  refine hr ?_
  rw [Away.tailSum]
  have := h.boundary r fun hb => hy' (hb y hy)
  rwa [show push (Embedding.refl (Fin T.numVertices)) (signedTuples T ε) = signedTuples T ε from
    Finsupp.mapDomain_id] at this

/-- Renumbering the vertices carries the chain of fundamental signs to the one of the renumbered
triangulation. -/
theorem push_reindex_signedTuples (π : Equiv.Perm (Fin T.numVertices))
    {ε' : (T.reindex π).Simplex (d + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o ((T.reindex π).signedChain ε')) :
    push π (signedTuples T ε) = signedTuples (T.reindex π) ε' := by
  classical
  let c : C(T.complex.stdRealization, (T.reindex π).complex.stdRealization) :=
    ⟨(TriangulationB.reindexHomeomorph T.faces π).symm,
      (TriangulationB.reindexHomeomorph T.faces π).symm.continuous⟩
  have hmem : ∀ {M : Finset (Fin T.numVertices)} {v}, v ∈ M →
      (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedFace M := fun hv =>
    ⟨single_mem_stdSimplex ℝ _, fun j hj =>
      Pi.single_eq_of_ne (by rintro rfl; exact hj hv) _⟩
  have hrel : (T.toHomeomorph : C(T.complex.stdRealization, W)) =
      ((T.reindex π).toHomeomorph : C((T.reindex π).complex.stdRealization, W)).comp c :=
    ContinuousMap.ext fun y => (congrArg T.toHomeomorph
      ((TriangulationB.reindexHomeomorph T.faces π).apply_symm_apply y)).symm
  refine push_eq_signedTuples_of_homotopicRel hε hε'
    (fun i j hij => mapDomain_swap_signedTuples ε hij) (φ := id) (ψ := π)
    (p := fun v => Pi.single v 1) (q := fun v => Pi.single (π v) 1)
    (fun s hs => ⟨univ.image s, (mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hs)).2,
      fun i => ⟨mem_image_of_mem s (mem_univ i), hmem (mem_image_of_mem s (mem_univ i))⟩⟩)
    (fun s hs => ⟨(univ.image s).image π,
      image_mem_reindex π (mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hs)).2,
      fun i => ⟨mem_image_of_mem π (mem_image_of_mem s (mem_univ i)),
        hmem (mem_image_of_mem π (mem_image_of_mem s (mem_univ i)))⟩⟩)
    (fun r hr => ⟨univ.image r, fun y hy =>
        mem_boundary_of_mapDomain_tail_ne_zero hε (Finsupp.mem_support_iff.1 hr) hy,
      fun i => ⟨mem_image_of_mem r (mem_univ i), hmem (mem_image_of_mem r (mem_univ i))⟩⟩)
    (fun r hr => ⟨(univ.image r).image π, fun y hy => ?_,
      fun i => ⟨mem_image_of_mem π (mem_image_of_mem r (mem_univ i)),
        hmem (mem_image_of_mem π (mem_image_of_mem r (mem_univ i)))⟩⟩)
    c (fun s _ x y hy => ?_) ?_ Finsupp.mapDomain_id
  · refine mem_boundary_of_mapDomain_tail_ne_zero hε (Finsupp.mem_support_iff.1 hr)
      (y := TriangulationB.reindexHomeomorph T.faces π y) ⟨⟨fun v => hy.1.1 _, ?_⟩, fun v hv => ?_⟩
    · exact (Equiv.sum_comp π y.1).trans hy.1.2
    · exact hy.2 _ fun h => hv ((π.injective.mem_finset_image).1 h)
  · show (y : Fin T.numVertices → ℝ) ∘ π.symm =
      ∑ i, x i • (Pi.single (π (s i)) 1 : Fin T.numVertices → ℝ)
    rw [hy]
    funext w
    simp [Finset.sum_apply, Pi.single_apply, Equiv.symm_apply_eq]
  · rw [← hrel]
    exact ContinuousMap.HomotopicRel.refl _

variable {N : ℕ}

/-- The values of the chain of fundamental signs on a piece placed by an orientation preserving
injection. -/
theorem signedTuples_piece (hT : T.IsOfClass I 1) (hU : U.IsOfClass I 1)
    (hd : finrank ℝ E = d + 1) (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : U.Simplex (d + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (U.signedChain ε'))
    (π : Equiv.Perm (Fin T.numVertices)) {g : Fin T.numVertices → Fin U.numVertices}
    (hg : StrictMono g) (hmem : ∀ s ∈ (T.reindex π).faces, s.image g ∈ U.faces) {j : W → W}
    (happly : ∀ (y : (T.reindex π).complex.stdRealization) (y' : U.complex.stdRealization),
      (∀ v, (y' : Fin U.numVertices → ℝ) (g v) =
        (y : Fin (T.reindex π).numVertices → ℝ) v) →
        U.toHomeomorph y' = j ((T.reindex π).toHomeomorph y))
    (hj : ContMDiff I I 1 j) (hjinj : Injective j)
    (ho : ∀ x, I.IsInteriorPoint x → o.PreservesAt o j x)
    {f : Fin (d + 2) → Fin T.numVertices} (hf : Injective f)
    (hfm : univ.image f ∈ T.faces) :
    signedTuples U ε' (g ∘ π ∘ f) = signedTuples T ε f := by
  classical
  have hπ : (T.reindex π).IsOfClass I 1 := isOfClass_reindex hT π
  obtain ⟨επ, hεπ⟩ := hπ.exists_signedChain_isFundamentalCycle o hd
  have e : signedTuples (T.reindex π) επ (π ∘ f) = signedTuples T ε f := by
    rw [← push_reindex_signedTuples π hε hεπ]
    exact Finsupp.mapDomain_apply π.injective.comp_left _ f
  obtain ⟨s, ρ, hs⟩ := exists_vertex_comp_eq (T := T.reindex π) (s := π ∘ f)
    (π.injective.comp hf) ((image_image (s := univ) (f := f) (g := ⇑π)) ▸ image_mem_reindex π hfm)
  rw [← e, ← hs]
  let s' : U.Simplex (d + 1) :=
    ⟨s.1.image g, hmem _ s.2.1, (card_image_of_injective _ hg.injective).trans s.2.2⟩
  have hv : g ∘ s.vertex = s'.vertex := orderEmbOfFin_unique s'.2.2
    (fun a => mem_image_of_mem g (orderEmbOfFin_mem _ _ a)) (hg.comp s.vertex.strictMono)
  rw [signedTuples_vertex_comp, show g ∘ π ∘ f = s'.vertex ∘ ρ from funext fun i =>
      (congrArg g (congrFun hs i).symm).trans (congrFun hv (ρ i)), signedTuples_vertex_comp,
    hπ.sign_eq_of_injective hU hεπ hε' hj hjinj ho
      (TriangulationB.toSingular_eq_comp (T := T.reindex π) hg happly s s' rfl)]

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] [ChartedSpace H W] in
/-- A map of vertices under which a top simplex stays a top simplex only on a piece carries the
chain of signs to the one of that piece. -/
theorem push_eq_signedTuples_of_piece {ε' : U.Simplex (d + 1) → ℤˣ}
    {g : Fin T.numVertices → Fin U.numVertices} {ρ : Fin U.numVertices → Fin T.numVertices}
    (hρg : ∀ a, ρ (g a) = a)
    (hval : ∀ f : Fin (d + 2) → Fin T.numVertices, Injective f → univ.image f ∈ T.faces →
      signedTuples U ε' (g ∘ f) = signedTuples T ε f)
    (hcollapse : ∀ s ∈ U.faces, d + 2 ≤ (s.image ρ).card → ∃ t ∈ T.faces, t.image g = s) :
    push ρ (signedTuples U ε') = signedTuples T ε := by
  classical
  refine Finsupp.ext fun f => ?_
  by_cases hf : Injective f
  swap
  · rw [apply_eq_zero_of_swap (push_swap (fun i j hij => mapDomain_swap_signedTuples ε' hij) ρ) hf,
      apply_eq_zero_of_swap (fun i j hij => mapDomain_swap_signedTuples ε hij) hf]
  have hpre : ∀ h ∈ (signedTuples U ε').support, ρ ∘ h = f →
      h = g ∘ f ∧ univ.image f ∈ T.faces := by
    intro h hh e
    obtain ⟨hi, hm⟩ := mem_of_signedTuples_ne_zero (Finsupp.mem_support_iff.1 hh)
    obtain ⟨t, ht, he⟩ := hcollapse _ hm (by
      rw [image_image, e, card_image_of_injective _ hf, card_univ, Fintype.card_fin])
    have hfix : g ∘ f = h := funext fun i => by
      obtain ⟨a, -, ha⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem h (mem_univ i))
      rw [comp_apply, ← congrFun e i, comp_apply, ← ha, hρg]
    refine ⟨hfix.symm, ?_⟩
    have hgi : Injective g := fun a b hab => by rw [← hρg a, ← hρg b, hab]
    rw [← hfix, ← image_image] at he
    rwa [← image_injective hgi he]
  by_cases hfm : univ.image f ∈ T.faces
  · rw [← hval f hf hfm, push, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
      sum_eq_single (g ∘ f) (fun h hh hne => Finsupp.single_eq_of_ne fun e =>
          hne (hpre h hh e.symm).1)
        fun ht => by rw [Finsupp.notMem_support_iff.1 ht]; simp]
    rw [show ρ ∘ g ∘ f = f from funext fun i => hρg (f i), Finsupp.single_eq_same]
  · rw [show signedTuples T ε f = 0 from
      by_contra fun e => hfm (mem_of_signedTuples_ne_zero e).2]
    by_contra e
    obtain ⟨h, hh, he⟩ := exists_of_mem_support_push (Finsupp.mem_support_iff.2 e)
    exact hfm (hpre h hh he).2

end DefectTQFT
