/-
The solvable filtration for solutions given by surfaces.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceBordism
import Canon.Lemmas.Knot.ConcordanceGroup
import Canon.Lemmas.Knot.Solvable.Cobordism
import Canon.Lemmas.Knot.Solvable.HomologyCobordism
import Canon.Lemmas.Knot.Solvable.SumSplice
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian
import Canon.Lemmas.Knot.Solvable.Transfer
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Knot.SphereReflection

/-!
# The solvable filtration by surfaces

A solution of a knot may also be described by embedded surfaces: the second homology of the bordism
`W` has a basis represented by framed surfaces `L_i` and `D_i` of `W` that are disjoint, except that
`L_i` and `D_i` meet transversely in one point, and whose loops lie deep in the derived series of
`π₁(W)`.  Such a surface solution is a solution in the sense of classes in the derived coverings.
The knots with a surface solution of each level are closed under concordance, and their classes form
subgroups of the concordance group, each contained in the one before: this is the solvable
filtration for solutions by surfaces.

## Main definitions

* `TopManifold.IsSurfaceSolution m i`: the map `i : M → W` exhibits `W` as an `(m/2)`-solution given
  by surfaces.
* `Knot.IsSurfaceSolvable m K`: the zero surgery on the knot `K` has an `(m/2)`-solution given by
  surfaces.

## Main results

* `Knot.IsSurfaceSolvable.isSolvable`: such a knot is `(m/2)`-solvable.
* `Knot.exists_surfaceSolvable_filtration`: the filtration.
-/

open AlgebraicTopology CategoryTheory Function Supplements Metric Set MixedLemmas.HalfSolvable
  Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

/-- The map `i : M → W` exhibits the space `W` as an **`(m/2)`-solution given by surfaces** for the
space `M`.  It is the inclusion of the boundary of a compact connected spin 4-manifold that induces
an isomorphism on the first homology, and `H₂(W; ℤ)` has a basis represented by closed connected
orientable surfaces `L_1, …, L_k, D_1, …, D_k` that are locally flatly embedded in `W` with trivial
normal bundles.  They are pairwise disjoint, except that `L_i` and `D_i` meet transversely in exactly
one point.  The loops of each `D_i` lie in `π₁(W)^(n)` for `n = ⌊m/2⌋`, and those of each `L_i` in
`π₁(W)^(n)` for even `m` and in `π₁(W)^(n+1)` for odd `m`.

The common point of `L_i` and `D_i` is positive for one of the two orientations of `L_i`, and a
change of the orientation changes the sign of an element of the basis. -/
def IsSurfaceSolution (m : ℕ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    (i : C(M, W)) : Prop :=
  IsH1Bordism i ∧ ∃ (k : ℕ) (S : Fin k ⊕ Fin k → Set W) (B : Module.Basis (Fin k ⊕ Fin k) ℤ (H₂ W)),
    (∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s)) ∧ (∀ s, IsSurfaceClass (S s) (B s)) ∧
      MeetInPairs S

variable {m : ℕ} {M M₀ M₁ M₂ M' W W₁ W₂ V : Type} [TopologicalSpace M] [TopologicalSpace M₀]
  [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M'] [TopologicalSpace W]
  [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace V]

/-- Bases of two modules, put together in a module that is their sum. -/
theorem exists_basis_of_bijective {R A B C ι κ : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] (a : Module.Basis ι R A)
    (b : Module.Basis κ R B) {f : A →ₗ[R] C} {g : B →ₗ[R] C}
    (h : Bijective fun p : A × B => f p.1 + g p.2) :
    ∃ c : Module.Basis (ι ⊕ κ) R C, (∀ i, c (.inl i) = f (a i)) ∧ ∀ j, c (.inr j) = g (b j) :=
  ⟨(a.prod b).map (.ofBijective (f.coprod g) h),
    fun i => (congrArg (f.coprod g) (show a.prod b (.inl i) = (a i, 0) by simp)).trans (by simp),
    fun j => (congrArg (f.coprod g) (show a.prod b (.inr j) = (0, b j) by simp)).trans (by simp)⟩

/-- The two families of surfaces may be indexed by any finite type. -/
theorem IsH1Bordism.isSurfaceSolution {i : C(M, W)} (hi : IsH1Bordism i) {ι : Type} [Finite ι]
    {S : ι ⊕ ι → Set W} (B : Module.Basis (ι ⊕ ι) ℤ (H₂ W))
    (hS : ∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s))
    (hB : ∀ s, IsSurfaceClass (S s) (B s)) (hm : MeetInPairs S) : IsSurfaceSolution m i := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨hi, k, fun s => S (s.map e.symm e.symm), B.reindex (e.sumCongr e), ?_, fun s => ?_,
    fun j => hm.1 _, fun s t hst hsw => hm.2 _ _ (fun h => hst ?_) fun h => hsw ?_⟩
  · rintro (s | s)
    exacts [hS (.inl (e.symm s)), hS (.inr (e.symm s))]
  · rw [Module.Basis.reindex_apply]
    exact hB _
  · exact (e.symm.injective.sumMap e.symm.injective) h
  · refine (e.symm.injective.sumMap e.symm.injective) (Eq.trans ?_ h)
    cases s <;> rfl

namespace IsSurfaceSolution

/-- A solution given by surfaces is a solution: the surfaces lift to a Lagrangian with duals. -/
theorem isSolution {i : C(M, W)} (h : IsSurfaceSolution m i) : IsSolution m i := by
  obtain ⟨hi, k, S, B, hS, hB, hm⟩ := h
  exact .of_surfaces hi B hS hB hm

/-- A solution of level `(m + 1)/2` given by surfaces is one of level `m/2`. -/
theorem of_succ {i : C(M, W)} (h : IsSurfaceSolution (m + 1) i) : IsSurfaceSolution m i := by
  obtain ⟨hi, k, S, B, hS, hB, hm⟩ := h
  refine ⟨hi, k, S, B, fun s => ?_, hB, hm⟩
  obtain ⟨hg, hν, hN⟩ := hS s
  refine ⟨hg, hν, fun x => (hN x).trans (derivedSeries_antitone _ ?_)⟩
  rcases s with s | s <;> simp only [surfaceDepth, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- A solution given by surfaces for a space is one for every space homeomorphic to it. -/
theorem comp_homeomorph {i : C(M, W)} (h : IsSurfaceSolution m i) (e : M' ≃ₜ M) :
    IsSurfaceSolution m (i.comp (e : C(M', M))) :=
  ⟨h.1.comp_homeomorph e, h.2⟩

/-- The surfaces of a solution, seen in a larger manifold. -/
theorem image_surfaces {k : ℕ} {S : Fin k ⊕ Fin k → Set W}
    (hS : ∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s)) {f : C(W, V)}
    (hW : IsOpen (boundary 4 W)ᶜ) (hf : IsOpenEmbedding ((boundary 4 W)ᶜ.domRestrict f))
    (s : Fin k ⊕ Fin k) :
    IsFramedDerivedSurface (surfaceDepth m s) (f '' S s) ∧
      IsEmbedding ((S s).domRestrict f) :=
  ⟨(hS s).image f hW (hS s).subset_compl_boundary hf,
    hf.isEmbedding.comp (.inclusion (hS s).subset_compl_boundary)⟩

/-- **A homology cobordism glued onto a solution given by surfaces** gives one for its other end:
the surfaces stay where they are. -/
theorem exists_of_cobordism {i : C(M₀, W)} (h : IsSurfaceSolution m i)
    {j₀ : C(M₀, V)} {j₁ : C(M₁, V)} (hV : IsTopologicalManifold 4 V)
    [CompactSpace V] [ConnectedSpace V] (h₀ : IsEmbedding j₀) (h₁ : IsEmbedding j₁)
    (hdisj : Disjoint (range j₀) (range j₁)) (hb : range j₀ ∪ range j₁ = boundary 4 V)
    (hH₀ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₀)))
    (hH₁ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₁))) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (i' : C(M₁, W')), IsSurfaceSolution m i' := by
  obtain ⟨hi, k, S, B, hS, hB, hm⟩ := h
  obtain ⟨W', _, i', f, h', hf, hH⟩ := hi.exists_of_cobordism hV h₀ h₁ hdisj hb hH₀ hH₁
  rw [show manifoldInterior 4 W = (boundary 4 W)ᶜ from Set.ext fun x => ⟨fun h => h, fun h _ => h⟩]
    at hf
  have hW := hi.1.1.isClosed_boundary.isOpen_compl
  refine ⟨W', _, i', h', k, fun s => f '' S s, B.map (.ofBijective _ hH),
    fun s => (image_surfaces hS hW hf s).1, fun s => ?_,
    hm.image f hW (fun s => (hS s).subset_compl_boundary) hf⟩
  rw [Module.Basis.map_apply]
  exact (hB s).image f (image_surfaces hS hW hf s).2

/-- **Solutions given by surfaces splice**: two of them, glued along solid tori of their boundaries,
give one for the splice. -/
theorem exists_of_splice {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (h₁ : IsSurfaceSolution m i₁)
    (h₂ : IsSurfaceSolution m i₂) {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)}
    (hz₁ : IsOpenEmbedding z₁) (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)))
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)} {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)}
    (hc₁ : ∀ u, (c₁ u : M₁) = z₁ (u, 1)) (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₁)))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), IsSurfaceSolution m i := by
  obtain ⟨h₁, k₁, S₁, B₁, hS₁, hB₁, hm₁⟩ := h₁
  obtain ⟨h₂, k₂, S₂, B₂, hS₂, hB₂, hm₂⟩ := h₂
  obtain ⟨W, _, i, e₁, e₂, hi, he₁, he₂, -, hemeet, hf₁, hf₂, -, -, -, -, hH, -⟩ :=
    h₁.exists_splice h₂ hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov hmeet
  have hW₁ := h₁.1.1.isClosed_boundary.isOpen_compl
  have hW₂ := h₂.1.1.isClosed_boundary.isOpen_compl
  -- the surfaces of the two pieces are disjoint
  have hd : ∀ s t, Disjoint (e₁ '' S₁ s) (e₂ '' S₂ t) := fun s t => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, -, h⟩
    obtain ⟨u, -, rfl, -⟩ := (hemeet x y).1 h.symm
    exact (hS₁ s).subset_compl_boundary hx (h₁.2.2.2.1 ▸ mem_range_self _)
  let p := Equiv.sumSumSumComm (Fin k₁) (Fin k₂) (Fin k₁) (Fin k₂)
  let S : (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₁ ⊕ Fin k₂) → Set W := fun s =>
    Sum.elim (fun s => e₁ '' S₁ s) (fun s => e₂ '' S₂ s) (p s)
  obtain ⟨B, hBl, hBr⟩ := exists_basis_of_bijective B₁ B₂ hH
  refine ⟨W, _, i, hi.isSurfaceSolution (S := S) (B.reindex p.symm) ?_ ?_ ?_⟩
  · rintro ((s | s) | (s | s))
    exacts [(image_surfaces hS₁ hW₁ hf₁ (.inl s)).1, (image_surfaces hS₂ hW₂ hf₂ (.inl s)).1,
      (image_surfaces hS₁ hW₁ hf₁ (.inr s)).1, (image_surfaces hS₂ hW₂ hf₂ (.inr s)).1]
  · intro s
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    show IsSurfaceClass (Sum.elim _ _ (p s)) _
    rcases p s with t | t
    · exact hBl t ▸ (hB₁ t).image e₁ (image_surfaces hS₁ hW₁ hf₁ t).2
    · exact hBr t ▸ (hB₂ t).image e₂ (image_surfaces hS₂ hW₂ hf₂ t).2
  · have hm₁' := hm₁.image e₁ hW₁ (fun s => (hS₁ s).subset_compl_boundary) hf₁
    have hm₂' := hm₂.image e₂ hW₂ (fun s => (hS₂ s).subset_compl_boundary) hf₂
    refine ⟨?_, ?_⟩
    · rintro (s | s)
      exacts [hm₁'.1 s, hm₂'.1 s]
    · have key : ∀ a b : (Fin k₁ ⊕ Fin k₁) ⊕ (Fin k₂ ⊕ Fin k₂), a ≠ b →
          a.map Sum.swap Sum.swap ≠ b →
          Disjoint (Sum.elim (fun s => e₁ '' S₁ s) (fun s => e₂ '' S₂ s) a)
            (Sum.elim (fun s => e₁ '' S₁ s) (fun s => e₂ '' S₂ s) b) := by
        rintro (a | a) (b | b) hab hsw
        · exact hm₁'.2 a b (fun h => hab (congrArg _ h)) fun h => hsw (congrArg _ h)
        · exact hd a b
        · exact (hd b a).symm
        · exact hm₂'.2 a b (fun h => hab (congrArg _ h)) fun h => hsw (congrArg _ h)
      intro s t hst hsw
      refine key (p s) (p t) (fun h => hst (p.injective h)) fun h => hsw (p.injective ?_)
      rw [← h]
      rcases s with (s | s) | (s | s) <;> rfl

end IsSurfaceSolution

/-- The thickened circle `S¹ × D³` is a solution of every level for its boundary `S¹ × S²`, with no
surfaces. -/
theorem isSurfaceSolution_circle_prod_closedBall (m : ℕ) :
    IsSurfaceSolution m ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall)) := by
  have : Subsingleton (H₂ (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    have := SingularHomology.subsingleton_singularHomology_circle (n := 2) le_rfl
    have ⟨hC, _⟩ := exists_homotopyEquiv_circle_prod_closedBall
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      hC).toEquiv.subsingleton
  exact isH1Bordism_circle_prod_closedBall.isSurfaceSolution (ι := Fin 0) (S := fun _ => ∅)
    (Module.Basis.empty _) (fun s => isEmptyElim s) (fun s => isEmptyElim s)
    ⟨fun s => s.elim0, fun s => isEmptyElim s⟩

end TopManifold

namespace Knot

/-- The knot `K` of the 3-sphere is **`(m/2)`-solvable by surfaces**: the zero surgery on `K` has an
`(m/2)`-solution given by surfaces. -/
def IsSurfaceSolvable (m : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (T : Tube K) (M : Type) (_ : TopologicalSpace M) (W : Type) (_ : TopologicalSpace W)
    (i : C(M, W)),
    T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
      TopManifold.IsSurfaceSolution m i

variable {m : ℕ} {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

namespace IsSurfaceSolvable

/-- A knot solvable by surfaces is solvable at the same level. -/
theorem isSolvable (h : IsSurfaceSolvable m K) : IsSolvable m K := by
  obtain ⟨T, M, tM, W, tW, i, hT, hM, hi⟩ := h
  exact ⟨T, M, tM, W, tW, i, hT, hM, hi.isSolution⟩

/-- A knot solvable by surfaces at a level is so at the level below. -/
theorem of_succ (h : IsSurfaceSolvable (m + 1) K) : IsSurfaceSolvable m K := by
  obtain ⟨T, M, tM, W, tW, i, hT, hM, hi⟩ := h
  exact ⟨T, M, tM, W, tW, i, hT, hM, hi.of_succ⟩

/-- A knot solvable by surfaces has such a solution for the zero surgery along any zero-framed
tube. -/
theorem exists_isSurfaceSolution (h : IsSurfaceSolvable m K) {T : Tube K} (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), TopManifold.IsSurfaceSolution m i := by
  obtain ⟨T', M', _, W, tW, i, hT', hM', hi⟩ := h
  obtain ⟨e⟩ := Tube.nonempty_homeomorph_of_isZeroFramed hT hT' hM hM'
  exact ⟨W, tW, _, hi.comp_homeomorph e⟩

/-- Solvability by surfaces is preserved by concordance. -/
theorem of_concordant (h : IsSurfaceSolvable m K) (hc : Concordant K J) :
    IsSurfaceSolvable m J := by
  obtain ⟨T, M, tM, W, tW, i, hT, hM, hi⟩ := h
  obtain ⟨T', M₁, tM₁, hT', hM₁, V, _, j₀, j₁, hV, _, _, h₀, h₁, hd, hb, hH₀, hH₁⟩ :=
    hc.exists_homologyCobordism hT hM
  obtain ⟨W', tW', i', hi'⟩ := hi.exists_of_cobordism hV h₀ h₁ hd hb hH₀ hH₁
  exact ⟨T', M₁, tM₁, W', tW', i', hT', hM₁, hi'⟩

/-- The reversed mirror image of a knot of `ℝ³` solvable by surfaces is so. -/
theorem mirror_reverse {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSurfaceSolvable m k.toSphere) : IsSurfaceSolvable m k.mirror.reverse.toSphere := by
  obtain ⟨T, M, _, W, _, i, hT, hM, hi⟩ := h
  have hM' : Manifold3.IsDehnSurgery (T.mapDiffeo Braid.reflectDiffeomorph) (fun _ => 0)
      (fun _ => 1) M :=
    (Manifold3.isDehnSurgery_iff_of_homeomorph Braid.reflectDiffeomorph.toHomeomorph
      (fun _ _ => rfl) _ _ M).2 hM
  rw [Link.toSphere_reverse, Braid.mirror_toSphere_eq_mapDiffeo]
  exact ⟨(T.mapDiffeo Braid.reflectDiffeomorph).rev, M, _, W, _, i,
    (Tube.isZeroFramed_rev_iff _).2 ((T.isZeroFramed_mapDiffeo_iff Braid.reflectDiffeomorph).2 hT),
    (Manifold3.isDehnSurgery_iff_of_reverse (fun _ _ _ => rfl) _ _ M).2 hM', hi⟩

/-- Two knots solvable by surfaces at a level have a connected sum that is so. -/
theorem exists_connectedSum (hK : IsSurfaceSolvable m K) (hJ : IsSurfaceSolvable m J) :
    ∃ L, IsSphereConnectedSum K J L ∧ IsSurfaceSolvable m L := by
  obtain ⟨L, L₁, L₂, i₁, i₂, hs, T, T₁, T₂, M, M₁, M₂, tM, _, _, hT, hT₁, hT₂, hM, hM₁, hM₂,
    z₁, z₂, c₁, c₂, a₁, a₂, hc₁, hc₂, hC₁, hC₂, hz₁, hz₂, hH₁, hH₂, ha₁, ha₂, hcov, hmeet⟩ :=
    exists_sum_splice K J
  obtain ⟨W₁, _, f₁, hf₁⟩ := (hK.of_concordant i₁.concordant).exists_isSurfaceSolution hT₁ hM₁
  obtain ⟨W₂, _, f₂, hf₂⟩ := (hJ.of_concordant i₂.concordant).exists_isSurfaceSolution hT₂ hM₂
  obtain ⟨W, tW, i, hi⟩ :=
    hf₁.exists_of_splice hf₂ hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov hmeet
  exact ⟨L, hs, T, M, tM, W, tW, i, hT, hM, hi⟩

end IsSurfaceSolvable

/-- The unknot is solvable by surfaces at every level. -/
theorem isSurfaceSolvable_unknot_toSphere (m : ℕ) : IsSurfaceSolvable m unknot.toSphere := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact ⟨SphereTube.tube 0, _, _, _, _, _, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    Surgery.Unknot.isDehnSurgery_tube_zero, TopManifold.isSurfaceSolution_circle_prod_closedBall m⟩

/-- **The solvable filtration for solutions given by surfaces.**  Solvability by surfaces of each
level, integral or half-integral, is preserved by concordance.  The classes of the knots that are
`(m/2)`-solvable by surfaces form a subgroup `F m` of the concordance group for every `m`, and these
subgroups are nested, the next one contained in the one before. -/
theorem exists_surfaceSolvable_filtration :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsSurfaceSolvable m K → Concordant K J → IsSurfaceSolvable m J) ∧
    ∀ (G : Type) [AddCommGroup G] (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c → ∃ F : ℕ → AddSubgroup G,
      (∀ m, (F m : Set G) = c '' {K | IsSurfaceSolvable m K}) ∧ ∀ m, F (m + 1) ≤ F m := by
  refine ⟨fun m K J h => h.of_concordant, fun G _ c hc => ⟨fun m =>
    { carrier := c '' {K | IsSurfaceSolvable m K}
      zero_mem' := ⟨_, isSurfaceSolvable_unknot_toSphere m, hc.map_unknot⟩
      add_mem' := ?_
      neg_mem' := ?_ }, fun m => rfl, fun m x hx => ?_⟩⟩
  · rintro _ _ ⟨K, hK, rfl⟩ ⟨J, hJ, rfl⟩
    obtain ⟨L, hs, hL⟩ := IsSurfaceSolvable.exists_connectedSum hK hJ
    exact ⟨L, hL, hc.map_connectedSum _ _ _ hs⟩
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
    exact ⟨_, (IsSurfaceSolvable.of_concordant hK hk.concordant).mirror_reverse,
      (hc.map_mirror_reverse k).trans (congrArg _ (hc.map_eq_of_isotopic hk).symm)⟩
  · obtain ⟨K, hK, rfl⟩ := hx
    exact ⟨K, IsSurfaceSolvable.of_succ hK, rfl⟩

end Knot

end
