import Canon.Lemmas.ComplementaryLemmas.Isotopy.Lifting

/-!
# Sizes of the vertices of a cofibrant smooth simplicial set

Let a sequence of smooth functions be given on the vertices of a cofibrant smooth simplicial set.
Then every smooth map into the parameter space of a vertex has a size, a natural number such that

* the sizes of the maps into the parameter space of one vertex are bounded, and
* the size of a map is at least `k` if the first `k` functions have independent differentials
  somewhere on it, and so is the size of every other map that reaches a certain finite set of points
  of its image.

In a cell complex this is the dimension of the smallest cell that contains the family of vertices.
The sizes are constructed by a lifting argument: the sequences of functions with such a size form a
smooth set, and forgetting the size is a map with the right lifting property against the inclusions
of the boundaries of the extended simplices (`hasLiftingProperty_forgetSize`).
-/

open CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.SmoothCell

/-! ### Sequences of smooth functions -/

/-- The smooth set of the sequences of smooth functions. -/
def sequences : SmoothSet.{0} where
  obj L := ℕ → C^∞⟮𝓡 L.unop.dim, L.unop.carrier; 𝓘(ℝ), ℝ⟯
  map a := ↾fun s i => (s i).comp a.unop

/-- The first `k` functions of a sequence have independent differentials at some point. -/
def HasRank {M : CartesianSpace} (k : ℕ) (s : ℕ → C^∞⟮𝓡 M.dim, M.carrier; 𝓘(ℝ), ℝ⟯) : Prop :=
  ∃ p : M.carrier, Function.Surjective
    (mfderiv (𝓡 M.dim) 𝓘(ℝ, Fin k → ℝ) (fun q (i : Fin k) => s i q) p)

/-- Functions pulled back from an `n`-dimensional space have at most `n` independent
differentials. -/
theorem HasRank.le {M L : CartesianSpace} {k : ℕ} {s : ℕ → C^∞⟮𝓡 L.dim, L.carrier; 𝓘(ℝ), ℝ⟯}
    {h : M ⟶ L} (hr : HasRank k fun i => (s i).comp h) : k ≤ L.dim := by
  obtain ⟨p, hp⟩ := hr
  have hs : ContMDiff (𝓡 L.dim) 𝓘(ℝ, Fin k → ℝ) ∞ fun q (i : Fin k) => s i q :=
    contMDiff_pi_space.2 fun i => (s i).contMDiff
  have e := mfderiv_comp p ((hs (h p)).mdifferentiableAt (by simp))
    ((ContMDiffMap.contMDiff h p).mdifferentiableAt (by simp))
  have hp' : Function.Surjective (mfderiv (𝓡 L.dim) 𝓘(ℝ, Fin k → ℝ)
      (fun q (i : Fin k) => s i q) (h p)) := fun v => by
    obtain ⟨w, hw⟩ := hp v
    exact ⟨mfderiv (𝓡 M.dim) (𝓡 L.dim) h p w, (DFunLike.congr_fun e w).symm.trans hw⟩
  have := LinearMap.finrank_le_finrank_of_surjective (R := ℝ) (M := EuclideanSpace ℝ (Fin L.dim))
    (M' := Fin k → ℝ) (f := (mfderiv (𝓡 L.dim) 𝓘(ℝ, Fin k → ℝ)
      (fun q (i : Fin k) => s i q) (h p)).toLinearMap) hp'
  simpa using this

/-! ### Sequences with sizes -/

/-- A sequence of smooth functions on a cartesian space, with a size of every smooth map into that
space. -/
@[ext] structure SizedSequence (L : CartesianSpace) where
  /-- The sequence of functions. -/
  seq : ℕ → C^∞⟮𝓡 L.dim, L.carrier; 𝓘(ℝ), ℝ⟯
  /-- The size of a map. -/
  size (M : CartesianSpace) : (M ⟶ L) → ℕ
  /-- The sizes are bounded. -/
  exists_size_le : ∃ N, ∀ (M : CartesianSpace) (h : M ⟶ L), size M h ≤ N
  /-- If the first `k` functions have independent differentials somewhere on a map, then every map
  that reaches a certain finite set of points of its image has at least the size `k`. -/
  exists_finite (M : CartesianSpace) (h : M ⟶ L) (k : ℕ) : HasRank k (fun i => (seq i).comp h) →
    ∃ T : Set M.carrier, T.Finite ∧ ∀ (M' : CartesianSpace) (h' : M' ⟶ L),
      h '' T ⊆ Set.range h' → k ≤ size M' h'

/-- The functions pulled back along a smooth map, with the sizes of the composites. -/
def SizedSequence.pullback {L L' : CartesianSpace} (a : L' ⟶ L) (x : SizedSequence L) :
    SizedSequence L' where
  seq i := (x.seq i).comp a
  size M h := x.size M (h ≫ a)
  exists_size_le := x.exists_size_le.imp fun _ hN M h => hN M (h ≫ a)
  exists_finite M h k hk := by
    obtain ⟨T, hT, hT'⟩ := x.exists_finite M (h ≫ a) k hk
    refine ⟨T, hT, fun M' h' hh => hT' M' (h' ≫ a) ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu⟩ := hh ⟨t, ht, rfl⟩
    exact ⟨u, congrArg a hu⟩

/-- The smooth set of the sequences of smooth functions with sizes. -/
def sizedSequences : SmoothSet.{0} where
  obj L := SizedSequence L.unop
  map a := ↾SizedSequence.pullback a.unop

/-- The map that forgets the sizes. -/
def forgetSize : sizedSequences ⟶ sequences where
  app _ := ↾SizedSequence.seq

/-! ### Faces of the extended simplex -/

/-- For every nonempty set of vertices of `[n]` there is a monotone map of `[n]` to itself with
values in this set that fixes it. -/
theorem exists_retraction {n : ℕ} (F : Set (Fin (n + 1))) (hF : F.Nonempty) :
    ∃ r : ⦋n⦌ ⟶ ⦋n⦌, (∀ i, r.toOrderHom i ∈ F) ∧ ∀ i ∈ F, r.toOrderHom i = i := by
  classical
  obtain ⟨a, ha, hmin⟩ := F.exists_min_image id (Set.toFinite F) hF
  let S (i : Fin (n + 1)) : Finset (Fin (n + 1)) := {f | f ∈ F ∧ f ≤ max i a}
  have hS (i : Fin (n + 1)) : (S i).Nonempty := ⟨a, by simp [S, ha]⟩
  let r : Fin (n + 1) →o Fin (n + 1) :=
    ⟨fun i => (S i).max' (hS i), fun i j hij => Finset.max'_subset _ fun f hf => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨hf.1, hf.2.trans (max_le_max_right a hij)⟩⟩
  refine ⟨SimplexCategory.mkHom r, fun i => ?_, fun i hi => ?_⟩
  · have := (S i).max'_mem (hS i)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · refine le_antisymm (Finset.max'_le _ (hS i) _ fun f hf => ?_) (Finset.le_max' _ _ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf.2.trans (max_le le_rfl (hmin i hi))
    · simp [S, hi]

/-- The barycentric coordinates of a point of the extended simplex. -/
def coord {n : ℕ} (x : (ExtendedSimplex.cartesianSpace n).carrier) : Fin (n + 1) → ℝ :=
  ((ExtendedSimplex.chart n).symm x.1).1

/-- The barycentric coordinates have the sum `1`. -/
theorem sum_coord {n : ℕ} (x : (ExtendedSimplex.cartesianSpace n).carrier) :
    ∑ i, coord x i = 1 :=
  ((ExtendedSimplex.chart n).symm x.1).2

/-- A point is determined by its barycentric coordinates. -/
theorem coord_injective {n : ℕ} :
    Function.Injective (coord : (ExtendedSimplex.cartesianSpace n).carrier → Fin (n + 1) → ℝ) :=
  fun _ _ h => Subtype.ext ((ExtendedSimplex.chart n).symm.injective (Subtype.ext h))

/-- The affine map given by a monotone map adds up the barycentric coordinates of the vertices with
the same image. -/
theorem coord_map {m : SimplexCategory} {n : ℕ} (f : m ⟶ ⦋n⦌)
    (x : (ExtendedSimplex.cosimplicial.obj m).carrier) (j : Fin (n + 1)) :
    coord (n := n) (ExtendedSimplex.cosimplicial.map f x) j =
      ∑ i with f.toOrderHom i = j, coord (n := m.len) x i := by
  have h : (ExtendedSimplex.chart n).symm (ExtendedSimplex.cosimplicial.map f x).1 =
      ExtendedSimplex.map f.toOrderHom ((ExtendedSimplex.chart m.len).symm x.1) :=
    (ExtendedSimplex.chart n).symm_apply_apply _
  change ((ExtendedSimplex.chart n).symm (ExtendedSimplex.cosimplicial.map f x).1).1 j = _
  rw [h]
  simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
  rfl

/-- The support of a map into the extended simplex: the vertices whose barycentric coordinate is not
zero everywhere on it. -/
def support {M : CartesianSpace} {n : ℕ} (h : M ⟶ ExtendedSimplex.cartesianSpace n) :
    Set (Fin (n + 1)) :=
  {i | ∃ p : M.carrier, coord (h p) i ≠ 0}

/-- The support is not empty. -/
theorem support_nonempty {M : CartesianSpace} {n : ℕ}
    (h : M ⟶ ExtendedSimplex.cartesianSpace n) : (support h).Nonempty := by
  obtain ⟨e⟩ := M.diffeomorphic
  by_contra hs
  have := sum_coord (h (e.symm 0))
  rw [Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact hs ⟨i, _, hi⟩] at this
  exact zero_ne_one this

/-- A map into the extended simplex does not change under the affine maps that fix its support. -/
theorem comp_map_of_fixes {M : CartesianSpace} {n : ℕ}
    (h : M ⟶ ExtendedSimplex.cosimplicial.obj ⦋n⦌) (r : ⦋n⦌ ⟶ ⦋n⦌)
    (hr : ∀ i ∈ support (n := n) h, r.toOrderHom i = i) :
    h ≫ ExtendedSimplex.cosimplicial.map r = h := by
  refine ContMDiffMap.ext fun p => coord_injective (funext fun j => ?_)
  have hz (i : Fin (n + 1)) (hi : r.toOrderHom i ≠ i) : coord (n := n) (h p) i = 0 := by
    by_contra hc
    exact hi (hr i ⟨p, hc⟩)
  refine (coord_map r (h p) j).trans (Finset.sum_eq_single j (fun i hi hij => hz i ?_)
    fun hj => hz j ?_)
  · rw [(Finset.mem_filter.1 hi).2]
    exact hij.symm
  · simpa using hj

/-- The support of the composite with the affine map of a monotone map lies in the image of the
latter. -/
theorem notMem_support_comp_map {M : CartesianSpace} {m : SimplexCategory} {n : ℕ}
    (h : M ⟶ ExtendedSimplex.cosimplicial.obj m) (f : m ⟶ ⦋n⦌) {j : Fin (n + 1)}
    (hj : ∀ i, f.toOrderHom i ≠ j) :
    j ∉ support (n := n) (h ≫ ExtendedSimplex.cosimplicial.map f) := by
  rintro ⟨p, hp⟩
  refine hp ((coord_map f (h p) j).trans (Finset.sum_eq_zero fun i hi => ?_))
  exact (hj i (Finset.mem_filter.1 hi).2).elim

/-- Every map that reaches a certain finite set of points of the image of `h` has at least the
support of `h`. -/
theorem exists_finite_support_subset {M : CartesianSpace} {n : ℕ}
    (h : M ⟶ ExtendedSimplex.cartesianSpace n) : ∃ T : Set M.carrier, T.Finite ∧
      ∀ (M' : CartesianSpace) (h' : M' ⟶ ExtendedSimplex.cartesianSpace n),
        h '' T ⊆ Set.range h' → support h ⊆ support h' := by
  choose p hp using fun i : support h => i.2
  refine ⟨Set.range p, Set.finite_range p, fun M' h' hh i hi => ?_⟩
  obtain ⟨q, hq⟩ := hh ⟨p ⟨i, hi⟩, ⟨_, rfl⟩, rfl⟩
  exact ⟨q, by rw [hq]; exact hp ⟨i, hi⟩⟩

/-! ### The lifting property -/

/-- The map that forgets the sizes has the right lifting property against the inclusions of the
boundaries of the extended simplices: a map into the simplex that lies in a face has the size given
there, and all the others get the dimension of the simplex. -/
theorem hasLiftingProperty_forgetSize (n : ℕ) :
    HasLiftingProperty (ExtendedSimplex.boundaryInclusion.{0} n) forgetSize := by
  refine hasLiftingProperty_boundaryInclusion _ n fun s τ hτ hs => ?_
  replace hs (m f hf) : (τ m f hf).seq = fun i =>
      (s i).comp (ExtendedSimplex.cosimplicial.map f) := hs m f hf
  replace hτ {m m' : SimplexCategory} (φ : m' ⟶ m) {f : m ⟶ ⦋n⦌} {g : m' ⟶ ⦋n⦌} (e : φ ≫ f = g)
      (hf hg) : τ m' g hg = (τ m f hf).pullback (ExtendedSimplex.cosimplicial.map φ) := by
    subst e
    exact hτ m m' φ f hf hg
  classical
  have : Nonempty (⦋n⦌ ⟶ ⦋n⦌) := ⟨𝟙 _⟩
  choose! R hR hR' using fun F hF => exists_retraction (n := n) F hF
  let size (M : CartesianSpace) (h : M ⟶ ExtendedSimplex.cosimplicial.obj ⦋n⦌) : ℕ :=
    if hF : Function.Surjective (R (support h)).toOrderHom then n
    else (τ ⦋n⦌ (R (support h)) hF).size M h
  have hpos (M : CartesianSpace) (h : M ⟶ ExtendedSimplex.cosimplicial.obj ⦋n⦌)
      (hF : Function.Surjective (R (support (n := n) h)).toOrderHom) : size M h = n := dif_pos hF
  have hneg (M : CartesianSpace) (h : M ⟶ ExtendedSimplex.cosimplicial.obj ⦋n⦌)
      (hF : ¬ Function.Surjective (R (support (n := n) h)).toOrderHom) :
      size M h = (τ ⦋n⦌ (R (support (n := n) h)) hF).size M h := dif_neg hF
  -- the size does not depend on the face in which the map is seen
  have hsize (M : CartesianSpace) (h : M ⟶ ExtendedSimplex.cosimplicial.obj ⦋n⦌) (r : ⦋n⦌ ⟶ ⦋n⦌)
      (hr : ¬ Function.Surjective r.toOrderHom)
      (hrF : ∀ i ∈ support (n := n) h, r.toOrderHom i = i) :
      size M h = (τ ⦋n⦌ r hr).size M h := by
    have hF := support_nonempty (n := n) h
    have e : R (support (n := n) h) ≫ r = R (support (n := n) h) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => hrF _ (hR _ hF i)))
    have hF' : ¬ Function.Surjective (R (support (n := n) h)).toOrderHom :=
      fun hs => hr fun j => by
        obtain ⟨i, rfl⟩ := hs j
        exact ⟨_, hrF _ (hR _ hF i)⟩
    have e' : (τ ⦋n⦌ (R (support (n := n) h)) hF').size M h = (τ ⦋n⦌ r hr).size M
        (h ≫ ExtendedSimplex.cosimplicial.map (R (support (n := n) h))) := by
      rw [hτ _ e hr hF']
      rfl
    rw [comp_map_of_fixes h _ (hR' _ hF)] at e'
    exact (hneg M h hF').trans e'
  have hrestrict (m : SimplexCategory) (f : m ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom)
      (M : CartesianSpace) (h : M ⟶ ExtendedSimplex.cosimplicial.obj m) :
      size M (h ≫ ExtendedSimplex.cosimplicial.map f) = (τ m f hf).size M h := by
    have hG : (Set.range f.toOrderHom).Nonempty := Set.range_nonempty _
    have e : f ≫ R (Set.range f.toOrderHom) = f :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => hR' _ hG _ ⟨i, rfl⟩))
    have hr : ¬ Function.Surjective (R (Set.range f.toOrderHom)).toOrderHom :=
      fun hs => hf fun j => by
        obtain ⟨i, rfl⟩ := hs j
        exact hR _ hG i
    rw [hsize M _ _ hr fun i hi => hR' _ hG i ?_, hτ f e hr hf]
    · rfl
    · by_contra hi'
      exact notMem_support_comp_map h f (fun a ha => hi' ⟨a, ha⟩) hi
  refine ⟨⟨s, size, ?_, ?_⟩, rfl, fun m f hf => ?_⟩
  · have hb (F : Set (Fin (n + 1))) : ∃ N, n ≤ N ∧ ∀ (hF : ¬ Function.Surjective (R F).toOrderHom)
        (M : CartesianSpace) (h : M ⟶ _), (τ ⦋n⦌ (R F) hF).size M h ≤ N := by
      by_cases hF : Function.Surjective (R F).toOrderHom
      · exact ⟨n, le_rfl, fun h => (h hF).elim⟩
      · obtain ⟨N, hN⟩ := (τ ⦋n⦌ (R F) hF).exists_size_le
        exact ⟨max n N, le_max_left _ _, fun _ M h => (hN M h).trans (le_max_right _ _)⟩
    choose b hnb hb using hb
    obtain ⟨N, hN⟩ := (Set.finite_range b).bddAbove
    refine ⟨N, fun M h => ?_⟩
    by_cases hF : Function.Surjective (R (support (n := n) h)).toOrderHom
    · exact (hpos M h hF).trans_le ((hnb ∅).trans (hN ⟨∅, rfl⟩))
    · exact (hneg M h hF).trans_le ((hb _ hF M h).trans (hN ⟨_, rfl⟩))
  · intro M h k hk
    obtain ⟨T₀, hT₀, hT₀'⟩ := exists_finite_support_subset (n := n) h
    have hT (F : Set (Fin (n + 1))) : ∃ T : Set M.carrier, T.Finite ∧
        ∀ (hF : ¬ Function.Surjective (R F).toOrderHom), support (n := n) h ⊆ F →
          ∀ (M' : CartesianSpace) (h' : M' ⟶ _), h '' T ⊆ Set.range h' →
            k ≤ (τ ⦋n⦌ (R F) hF).size M' h' := by
      by_cases hF : ¬ Function.Surjective (R F).toOrderHom ∧ support (n := n) h ⊆ F
      · obtain ⟨T, hT, hT'⟩ := (τ ⦋n⦌ (R F) hF.1).exists_finite M h k (by
          have e := comp_map_of_fixes h (R F) fun i hi => hR' F
            ((support_nonempty (n := n) h).mono hF.2) i (hF.2 hi)
          rw [hs]
          exact (funext fun i => congrArg (ContMDiffMap.comp (s i)) e :
            (fun i => ((s i).comp (ExtendedSimplex.cosimplicial.map (R F))).comp h) =
              fun i => (s i).comp h) ▸ hk)
        exact ⟨T, hT, fun _ _ => hT'⟩
      · exact ⟨∅, Set.finite_empty, fun h₁ h₂ => (hF ⟨h₁, h₂⟩).elim⟩
    choose T hT hT' using hT
    refine ⟨T₀ ∪ ⋃ F, T F, hT₀.union (Set.finite_iUnion hT), fun M' h' hh => ?_⟩
    have hsub := hT₀' M' h' ((Set.image_mono Set.subset_union_left).trans hh)
    by_cases hF : Function.Surjective (R (support (n := n) h')).toOrderHom
    · exact hk.le.trans_eq (hpos M' h' hF).symm
    · refine (hT' _ hF hsub M' h' ?_).trans_eq (hneg M' h' hF).symm
      exact (Set.image_mono ((Set.subset_iUnion _ _).trans Set.subset_union_right)).trans hh
  · refine SizedSequence.ext (hs m f hf).symm ?_
    funext M h
    exact hrestrict m f hf M h

end ComplementaryLemmas.SmoothCell
