import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.Lemmas.Quasicategory.NerveLimit

/-!
# Tests for colimits of a given shape, their preservation, and `Cat_∞(𝒦)`

The finite chains `Δ[n]` are the examples: a colimit there is a supremum, so every diagram has
one, a map of chains preserves the colimits of non-empty shape, and it preserves the colimit of
the empty diagram exactly when it preserves the least vertex.  The nerve of a preorder has the
colimits of a shape exactly when the vertices of every diagram of that shape have a least upper
bound: without least element it has no colimit of the empty diagram, and the nerve of `ℕ` has the
colimits of shape `Δ[m]` but not those of its own shape.  The vertices of the function complex are
the maps, and the colimit-preserving functors form the full subcomplex on the maps that preserve.
The map of a vertex is Mathlib's bijection between maps and vertices of the mapping object, and a
monotone map that breaks the supremum of `0 → 1 → 2 → ⋯` does not preserve the colimits of the
shape of that diagram.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace ColimitShapeSanity

/-! ### Colimits of a given shape -/

/-- Example: the finite chain `Δ[n]` has the colimits of every shape (the colimit of a diagram is
the supremum of its vertices). -/
theorem admitsColimitsOfShape_stdSimplex (n : ℕ) (K : SSet.{u}) :
    AdmitsColimitsOfShape (Δ[n] : SSet.{u}) K :=
  fun q ↦ ChainColimit.exists_isColimitCocone q

/-- Characterisation: the colimits of empty shape are the initial objects. -/
theorem admitsColimitsOfShape_iff_exists_isHomInitial {K : SSet.{u}} (hK : IsInitial K)
    (X : SSet.{u}) : AdmitsColimitsOfShape X K ↔ ∃ x : X _⦋0⦌, IsHomInitial X x := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h (hK.to X)
    have := ChainColimit.isIso_coconeSpace_snd_of_isInitial hK (hK.to X)
    exact ⟨_, (isHomInitial_iff_of_iso
      (asIso (pullback.snd _ _ : coconeSpace (hK.to X) ⟶ X)) c).2 hc⟩
  · rintro ⟨x, hx⟩ q
    have := ChainColimit.isIso_coconeSpace_snd_of_isInitial hK q
    obtain ⟨c, hc⟩ := ChainColimit.exists_coconeApex_eq_of_isInitial hK q x
    refine ⟨c, (isHomInitial_iff_of_iso (asIso (pullback.snd _ _ : coconeSpace q ⟶ X)) c).1 ?_⟩
    have e : (asIso (pullback.snd _ _ : coconeSpace q ⟶ X)).hom.app _ c = x := hc
    rw [e]
    exact hx

/-- Example: the nerve of `ℕ` has the colimit of the empty diagram, its least element `0`. -/
theorem admitsColimitsOfShape_nerve_nat {K : SSet.{0}} (hK : IsInitial K) :
    AdmitsColimitsOfShape (nerve ℕ) K :=
  (admitsColimitsOfShape_iff_exists_isHomInitial hK _).2 ⟨nerveEquiv.symm 0, fun w ↦ by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff 0 b).2 (Nat.zero_le b)⟩

/-- Non-example: the nerve of a preorder without least element has no initial object, so it does
not have the colimit of the empty diagram. -/
theorem not_admitsColimitsOfShape_nerve_of_noMinOrder {P : Type u} [Preorder P] [NoMinOrder P]
    {K : SSet.{u}} (hK : IsInitial K) : ¬ AdmitsColimitsOfShape (nerve P) K := fun h ↦ by
  obtain ⟨c, hc⟩ := h (hK.to _)
  obtain ⟨b, hb⟩ := exists_lt (nerveEquiv (coconeApex c))
  exact hb.not_ge (ChainColimit.le_of_isColimitCocone_of_isInitial hK hc b)

/-- Non-example: the nerve of `ℤ` does not have the colimit of the empty diagram, although every
diagram there has a cocone. -/
theorem not_admitsColimitsOfShape_nerve_int {K : SSet.{0}} (hK : IsInitial K) :
    ¬ AdmitsColimitsOfShape (nerve ℤ) K :=
  not_admitsColimitsOfShape_nerve_of_noMinOrder hK

/-- Characterisation: the nerve of a preorder has the colimits of shape `K` exactly when the
vertices of every diagram of shape `K` have a least upper bound (the apex of the colimit). -/
theorem admitsColimitsOfShape_nerve_iff {P : Type u} [Preorder P] (K : SSet.{u}) :
    AdmitsColimitsOfShape (nerve P) K ↔ ∀ q : K ⟶ nerve P,
      ∃ a : P, IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k)) a := by
  constructor
  · intro h q
    obtain ⟨c, hc⟩ := h q
    exact ⟨_, (NerveLimit.isColimitCocone_iff_isLUB q c).1 hc⟩
  · intro h q
    obtain ⟨a, ha⟩ := h q
    obtain ⟨c, hc⟩ := (NerveLimit.exists_coconeApex_eq_iff q (nerveEquiv.symm a)).2 fun k ↦ by
      rw [Equiv.apply_symm_apply]
      exact ha.1 ⟨k, rfl⟩
    refine ⟨c, (NerveLimit.isColimitCocone_iff_isLUB q c).2 ?_⟩
    rw [hc, Equiv.apply_symm_apply]
    exact ha

/-- Example with a non-empty shape: the nerve of `ℕ` has the colimits of shape `Δ[m]`, the
greatest of the `m + 1` vertices of the diagram. -/
theorem admitsColimitsOfShape_nerve_nat_stdSimplex (m : ℕ) :
    AdmitsColimitsOfShape (nerve ℕ) (Δ[m] : SSet.{0}) :=
  (admitsColimitsOfShape_nerve_iff _).2 fun _ ↦
    have : Finite ((Δ[m] : SSet.{0}) _⦋0⦌) := Finite.of_equiv _ stdSimplex.obj₀Equiv.symm
    have : Nonempty ((Δ[m] : SSet.{0}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
    ⟨_, isLUB_csSup (Set.range_nonempty _) (Set.finite_range _).bddAbove⟩

/-- Example: the nerve of `ℤ` has the colimits of the non-empty shape `Δ[m]`, although not the
colimit of the empty diagram. -/
theorem admitsColimitsOfShape_nerve_int_stdSimplex (m : ℕ) :
    AdmitsColimitsOfShape (nerve ℤ) (Δ[m] : SSet.{0}) :=
  (admitsColimitsOfShape_nerve_iff _).2 fun _ ↦
    have : Finite ((Δ[m] : SSet.{0}) _⦋0⦌) := Finite.of_equiv _ stdSimplex.obj₀Equiv.symm
    have : Nonempty ((Δ[m] : SSet.{0}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
    ⟨_, isLUB_csSup (Set.range_nonempty _) (Set.finite_range _).bddAbove⟩

/-- Non-example with a non-empty shape: the nerve of `ℕ` has an initial object and the colimits
of every shape `Δ[m]`, but the diagram `0 ⟶ 1 ⟶ 2 ⟶ ⋯` (the identity of the nerve of `ℕ`) has no
colimit: its vertices have no upper bound. -/
theorem not_admitsColimitsOfShape_nerve_nat_nerve_nat :
    ¬ AdmitsColimitsOfShape (nerve ℕ) (nerve ℕ) := fun h ↦ by
  obtain ⟨a, ha⟩ := (admitsColimitsOfShape_nerve_iff _).1 h (𝟙 _)
  exact (Nat.lt_succ_self a).not_ge (ha.1 ⟨nerveEquiv.symm (a + 1), nerveEquiv.apply_symm_apply _⟩)

/-! ### Preservation of the colimits of a given shape -/

/-- Example: a map of chains preserves the colimits of every non-empty shape. -/
theorem preservesColimitCoconesOfShape_stdSimplex_of_nonempty {n m : ℕ}
    (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (K : SSet.{u}) [Nonempty (K _⦋0⦌)] :
    PreservesColimitCoconesOfShape F K :=
  fun _ _ hc ↦ ChainColimit.mapsToColimit_of_nonempty F hc

/-- Characterisation: a map of chains preserves the colimit of the empty diagram exactly when it
preserves the least vertex. -/
theorem preservesColimitCoconesOfShape_stdSimplex_iff_of_isEmpty {n m : ℕ}
    (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    PreservesColimitCoconesOfShape F K ↔
      F.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ChainColimit.exists_isColimitCocone
      (stdSimplex.isTerminalObj₀.from K ≫ (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n]))
    exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).1 (h _ c hc)
  · intro h q c hc
    exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).2 h

/-- Example: the inclusion of the least vertex of `Δ[1]` preserves the colimits of every shape. -/
theorem preservesColimitCoconesOfShape_vertex_zero (K : SSet.{u}) :
    PreservesColimitCoconesOfShape
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) K := by
  rcases isEmpty_or_nonempty (K _⦋0⦌) with hK | hK
  · exact (preservesColimitCoconesOfShape_stdSimplex_iff_of_isEmpty _ K).2
      (InitialVertex.const_app_zero _ _)
  · exact preservesColimitCoconesOfShape_stdSimplex_of_nonempty _ K

/-- Non-example: the inclusion of the greatest vertex of `Δ[1]` does not preserve the colimit of
the empty diagram: the vertex `1` is not initial in `Δ[1]`. -/
theorem not_preservesColimitCoconesOfShape_vertex_one (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    ¬ PreservesColimitCoconesOfShape
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) K := fun h ↦ by
  have h1 := (preservesColimitCoconesOfShape_stdSimplex_iff_of_isEmpty _ K).1 h
  rw [InitialVertex.const_app_zero] at h1
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h1) (by decide)

/-! ### The objects of `Cat_∞(𝒦)` -/

/-- Example: the chain `Δ[n]` is an object of `Cat_∞(𝒦)` for every collection `𝒦` of shapes. -/
theorem colimitComplete_stdSimplex (𝒦 : Set SSet.{u}) (n : ℕ) :
    QCat.colimitComplete 𝒦 ⟨Δ[n], ChainColimit.quasicategory_stdSimplex n⟩ :=
  fun K _ ↦ admitsColimitsOfShape_stdSimplex n K

/-- With no shape, `Cat_∞(∅)` has all quasicategories as objects. -/
theorem colimitComplete_empty (X : QCat.{u}) : QCat.colimitComplete ∅ X :=
  fun _ hK ↦ absurd hK (Set.notMem_empty _)

/-- With one shape `K`, the objects are the quasicategories with the colimits of shape `K`. -/
theorem colimitComplete_singleton_iff (K : SSet.{u}) (X : QCat.{u}) :
    QCat.colimitComplete {K} X ↔ AdmitsColimitsOfShape X.obj K :=
  ⟨fun h ↦ h K rfl, fun h _ hL ↦ Set.mem_singleton_iff.1 hL ▸ h⟩

/-- More shapes give fewer objects. -/
theorem colimitComplete_anti {𝒦 𝒦' : Set SSet.{u}} (h : 𝒦 ⊆ 𝒦') :
    QCat.colimitComplete 𝒦' ≤ QCat.colimitComplete 𝒦 :=
  fun _ hX K hK ↦ hX K (h hK)

/-- Non-example: the nerve of `ℤ` is not an object of `Cat_∞(𝒦)` when `𝒦` has the empty shape. -/
theorem not_colimitComplete_nerve_int {K : SSet.{0}} (hK : IsInitial K) :
    ¬ QCat.colimitComplete {K} ⟨nerve ℤ, inferInstance⟩ :=
  fun h ↦ not_admitsColimitsOfShape_nerve_int hK (h K rfl)

/-! ### The internal hom of `Cat_∞(𝒦)` -/

section InternalHom

variable {C D : SSet.{u}}

/-- Value: the map of a vertex `v` of the function complex takes a vertex `x` to the value of
`v` at `x`. -/
theorem mapOfVertex_app (v : ((ihom C).obj D) _⦋0⦌) (x : C _⦋0⦌) :
    (mapOfVertex v).app _ x = ((ihom.ev C).app D).app _ (x, v) := by
  have h : (uncurry (yonedaEquiv.symm v)).app (op ⦋0⦌)
      ((x, (stdSimplex.isTerminalObj₀.from C).app _ x) : C _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev C).app D).app _ (x, (yonedaEquiv.symm v).app _
          ((stdSimplex.isTerminalObj₀.from C).app _ x)) := by
    rw [uncurry_eq]
    rfl
  exact h.trans (congrArg (fun t ↦ ((ihom.ev C).app D).app (op ⦋0⦌) (x, t))
    (InitialVertex.yonedaEquiv_symm_app v _))

/-- The map of the vertex of a map `F` is `F`. -/
theorem mapOfVertex_diagramVertex (F : C ⟶ D) : mapOfVertex (diagramVertex F) = F := by
  rw [mapOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- The vertex of the map of a vertex `v` is `v`: the vertices of the function complex are the
maps. -/
theorem diagramVertex_mapOfVertex (v : ((ihom C).obj D) _⦋0⦌) :
    diagramVertex (mapOfVertex v) = v := by
  have h : fst C Δ[0] ≫ lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) = 𝟙 (C ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [diagramVertex, mapOfVertex, ← Category.assoc, h, Category.id_comp, curry_uncurry,
    Equiv.apply_symm_apply]

/-- The vertices of the function complex correspond to the maps. -/
theorem mapOfVertex_bijective :
    Function.Bijective (mapOfVertex : ((ihom C).obj D) _⦋0⦌ → (C ⟶ D)) :=
  ⟨fun v v' h ↦ (diagramVertex_mapOfVertex v).symm.trans
    ((congrArg diagramVertex h).trans (diagramVertex_mapOfVertex v')),
    fun F ↦ ⟨diagramVertex F, mapOfVertex_diagramVertex F⟩⟩

/-- The vertices of the internal hom are the maps that preserve the colimits of the shapes in
`𝒦`. -/
theorem mem_colimitPreservingFun_iff (𝒦 : Set SSet.{u}) (v : ((ihom C).obj D) _⦋0⦌) :
    v ∈ (colimitPreservingFun 𝒦 C D).obj (op ⦋0⦌) ↔
      ∀ K ∈ 𝒦, PreservesColimitCoconesOfShape (mapOfVertex v) K :=
  ChainColimit.mem_sSup_vertices_zero_iff _ v

/-- The internal hom is a full subcomplex of the function complex: a simplex lies in it exactly
when its vertices do. -/
theorem mem_colimitPreservingFun_iff_vertices (𝒦 : Set SSet.{u}) {d : ℕ}
    (s : ((ihom C).obj D) _⦋d⦌) :
    s ∈ (colimitPreservingFun 𝒦 C D).obj (op ⦋d⦌) ↔
      ∀ f : ⦋0⦌ ⟶ ⦋d⦌, ((ihom C).obj D).map f.op s ∈ (colimitPreservingFun 𝒦 C D).obj (op ⦋0⦌) :=
  (ChainColimit.mem_sSup_vertices_iff _ s).trans
    (forall_congr' fun _ ↦ (mem_colimitPreservingFun_iff 𝒦 _).symm)

/-- With no shape, the internal hom is the whole function complex. -/
theorem colimitPreservingFun_empty (C D : SSet.{u}) : colimitPreservingFun ∅ C D = ⊤ := by
  refine top_unique fun n s _ ↦ ?_
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ d => ?_
  exact (mem_colimitPreservingFun_iff_vertices ∅ s).2 fun f ↦
    (mem_colimitPreservingFun_iff ∅ _).2 fun _ hK ↦ absurd hK (Set.notMem_empty _)

end InternalHom

/-- Example: the inclusion of the least vertex of `Δ[1]` is a vertex of the internal hom from
`Δ[0]` to `Δ[1]`, for every collection of shapes. -/
theorem diagramVertex_vertex_zero_mem_colimitPreservingFun (𝒦 : Set SSet.{u}) :
    diagramVertex (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∈
      (colimitPreservingFun 𝒦 Δ[0] Δ[1]).obj (op ⦋0⦌) :=
  (mem_colimitPreservingFun_iff 𝒦 _).2 fun K _ ↦ by
    rw [mapOfVertex_diagramVertex]
    exact preservesColimitCoconesOfShape_vertex_zero K

/-- Non-example: the inclusion of the greatest vertex of `Δ[1]` is not a vertex of the internal
hom from `Δ[0]` to `Δ[1]` when `𝒦` has an empty shape: the internal hom is a proper subcomplex of
the function complex. -/
theorem diagramVertex_vertex_one_notMem_colimitPreservingFun (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    diagramVertex (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∉
      (colimitPreservingFun {K} Δ[0] Δ[1]).obj (op ⦋0⦌) := fun h ↦ by
  have h1 := (mem_colimitPreservingFun_iff {K} _).1 h K rfl
  rw [mapOfVertex_diagramVertex] at h1
  exact not_preservesColimitCoconesOfShape_vertex_one K h1

/-! ### The map of a vertex and Mathlib's bijection -/

section Mathlib

variable {C D : SSet.{u}}

/-- Link with Mathlib: the map of a vertex of the function complex is the map that Mathlib's
bijection between the maps `C ⟶ D` and the vertices of the simplicial mapping object of the
simplicial category of simplicial sets assigns to it. -/
theorem mapOfVertex_eq_homEquiv'_symm (v : ((ihom C).obj D) _⦋0⦌) :
    mapOfVertex v = (SimplicialCategory.homEquiv' C D).symm v :=
  rfl

/-- Link with `SSet.homOfVertex`, the same map under another name. -/
theorem mapOfVertex_eq_homOfVertex (v : ((ihom C).obj D) _⦋0⦌) :
    mapOfVertex v = homOfVertex v :=
  rfl

end Mathlib

/-! ### A map that does not preserve the colimits of a non-empty shape -/

/-- The monotone map from the extended natural numbers to `{0 < 1}` sending the finite numbers
to `0` and `∞` to `1`, as a map of nerves. -/
noncomputable def topIndicator : nerve ℕ∞ ⟶ nerve (Fin 2) :=
  nerveMap (Monotone.functor (f := fun x : ℕ∞ => if x = ⊤ then (1 : Fin 2) else 0) fun a b h => by
    dsimp only
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (top_le_iff.1 (ha ▸ h)) hb
    · exact Fin.zero_le _
    · exact le_rfl)

/-- Value of `topIndicator` on vertices. -/
theorem nerveEquiv_topIndicator_app (x : (nerve ℕ∞) _⦋0⦌) :
    nerveEquiv (topIndicator.app _ x) = if nerveEquiv x = (⊤ : ℕ∞) then (1 : Fin 2) else 0 :=
  rfl

/-- The sequence `0 → 1 → 2 → ⋯` in the extended natural numbers, a diagram of shape `N(ℤ≥0)`. -/
noncomputable def natSequence : nerve ℕ ⟶ nerve ℕ∞ :=
  nerveMap (Monotone.functor (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)))

/-- Value of `natSequence` on vertices. -/
theorem nerveEquiv_natSequence_app (k : (nerve ℕ) _⦋0⦌) :
    nerveEquiv (natSequence.app _ k) = ((nerveEquiv k : ℕ) : ℕ∞) :=
  rfl

/-- Non-example with a non-empty shape: the map of the monotone map `ℤ≥0 ∪ {∞} → {0 < 1}` that
sends the finite numbers to `0` and `∞` to `1` does not preserve the colimits of shape `N(ℤ≥0)`:
the colimit of `0 → 1 → 2 → ⋯` is `∞`, which goes to `1`, while the image diagram is constant
at `0`, with colimit `0`. -/
theorem not_preservesColimitCoconesOfShape_topIndicator :
    ¬ PreservesColimitCoconesOfShape topIndicator (nerve ℕ) := by
  intro h
  obtain ⟨c, hc⟩ := (NerveLimit.exists_coconeApex_eq_iff natSequence (nerveEquiv.symm ⊤)).2
    fun k => by rw [Equiv.apply_symm_apply]; exact le_top
  have hcol : IsColimitCocone c := by
    rw [NerveLimit.isColimitCocone_iff_isLUB, hc, Equiv.apply_symm_apply]
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    refine top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun n => ?_)
    exact hb ⟨nerveEquiv.symm n, (nerveEquiv_natSequence_app _).trans
      (congrArg (fun m : ℕ => (m : ℕ∞)) (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨c', hc'apex, -, hc'⟩ := h natSequence c hcol
  have hlub := (NerveLimit.isColimitCocone_iff_isLUB (natSequence ≫ topIndicator) c').1 hc'
  have h1 : nerveEquiv (coconeApex c') = (1 : Fin 2) := by
    rw [hc'apex, nerveEquiv_topIndicator_app, hc, Equiv.apply_symm_apply, if_pos rfl]
  have h0 : (0 : Fin 2) ∈ upperBounds
      (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv ((natSequence ≫ topIndicator).app _ k)) := by
    rintro _ ⟨k, rfl⟩
    change nerveEquiv (topIndicator.app _ (natSequence.app _ k)) ≤ 0
    rw [nerveEquiv_topIndicator_app, nerveEquiv_natSequence_app, if_neg (ENat.natCast_ne_top _)]
  exact absurd (h1 ▸ hlub.2 h0) (by decide)

end ColimitShapeSanity

end SSet
