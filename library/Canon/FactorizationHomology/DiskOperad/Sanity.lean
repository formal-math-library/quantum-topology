import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.FactorizationHomology.Models.Segal
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.FactorizationHomology.DiskIsotopy
import Canon.Lemmas.FactorizationHomology.PuncturedSpace
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Tests for the symmetric monoidal ∞-category of disks

* a vertex of `MfldOp n` lies in `DiskOp n` exactly when every member of its family is a disjoint
  union of finitely many copies of `ℝ^n` (`mem_diskOp_vertex_iff`, `pt_mem_diskOp_iff`), and a
  simplex lies in it exactly when its vertices do (`mem_diskOp_iff_forall_vertex`);
* examples: `ℝ^n`, the empty manifold, the empty family, and every vertex in dimension `0`;
* `DiskOp n` is closed under tensor products, the disjoint unions of the members of a family
  along a map of pointed sets (`mem_diskOp_of_family_eq_push`);
* the multiplication of discs, given by two disjoint open balls in `ℝ^(n+1)`, is an edge of
  `DiskOp (n + 1)` over the map `⟨2⟩ → ⟨1⟩` (`exists_edge_mem_diskOp`);
* every edge of the nerve of pointed finite sets that starts at the image of a vertex of
  `DiskOp n` has a coCartesian lift in `DiskOp n` that starts at this vertex, the edge to the
  family of disjoint unions (`mem_diskOp_ofNerve_app_mk₁_pushHom`,
  `exists_isCoCartesianEdge_diskOp_of_δ_eq`);
* `DiskOp n` with its structure map is a symmetric monoidal ∞-category
  (`isSymmetricMonoidal_diskOp_ι_comp_proj`): it is a coCartesian fibration
  (`isCoCartesianFibration_diskOp_ι_comp_proj`) and satisfies the Segal condition, by the
  functors that take the members of a family of disjoint unions of disks;
* the inclusion of `DiskOp n` in `MfldOp n` is a symmetric monoidal functor
  (`isSymMonFunctor_diskOp_ι`): an edge that is coCartesian in `DiskOp n` is coCartesian in
  `MfldOp n` (`isCoCartesianEdge_proj_of_isCoCartesianEdge_diskOp`);
* the values of the maximal ∞-groupoid (Lemma 2.12 of the source): a disjoint union of disks is
  determined by the number of its components (`nonempty_homeomorph_fin_prod_euclidean_iff`),
  and an edge of disks is invertible exactly when it is bijective on components
  (`isInvertibleEdge_diskOp_iff`), so that the functor of components is conservative;
* composites in `DiskOp n` are composites of embeddings up to isotopy
  (`exists_two_simplex_diskOp_iff_joined`), and the translations of `ℝ^(n+1)` give simplices of
  `DiskOp (n + 1)` that do not come from the ordinary category of manifolds and embeddings
  (`exists_mem_diskOp_not_mem_range_ofNerve`);
* non-examples: the compact manifolds of positive dimension with a point
  (`pt_not_mem_diskOp_of_compactSpace`), such as the circle (`pt_addCircle_not_mem_diskOp`), and
  the non-compact `ℝ^n ∖ {0}` for `n ≥ 2` (`pt_punctured_not_mem_diskOp`), an open subset of
  `ℝ^n`.
-/

namespace FactorizationHomology

universe u

open CategoryTheory Simplicial Opposite

variable {n : ℕ}

/-- A vertex of `MfldOp n` lies in `DiskOp n` exactly when each member of the family it stands
for is a disjoint union of finitely many copies of `ℝ^n`. -/
theorem mem_diskOp_vertex_iff (S : (MfldOp.{u} n) _⦋0⦌) :
    S ∈ (DiskOp n).obj (op ⦋0⦌) ↔
      ∀ i, ∃ m : ℕ, Nonempty ((MfldOp.family S).2 i ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro h
    have h1 := h (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id] at h1
    exact h1
  · intro h v
    have hv : v = 𝟙 _ := Subsingleton.elim _ _
    rw [hv, op_id, CategoryTheory.Functor.map_id]
    exact h

/-- The vertex of a manifold that is a disjoint union of `m` copies of `ℝ^n` lies in
`DiskOp n`. -/
theorem pt_mem_diskOp {M : Mfld.{u} n} {m : ℕ} (e : M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :
    MfldOp.pt M ∈ (DiskOp n).obj (op ⦋0⦌) :=
  (mem_diskOp_vertex_iff _).2 fun _ => ⟨m, ⟨e⟩⟩

/-- A vertex that stands for the empty family lies in `DiskOp n`. -/
theorem mem_diskOp_of_family_eq_zero (S : (MfldOp.{u} n) _⦋0⦌) (h : (MfldOp.family S).1 = 0) :
    S ∈ (DiskOp n).obj (op ⦋0⦌) :=
  (mem_diskOp_vertex_iff S).2 fun i => (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 h)).elim

/-- The vertex of a manifold `M` lies in `DiskOp n` exactly when `M` is a disjoint union of
finitely many copies of `ℝ^n`. -/
theorem pt_mem_diskOp_iff (M : Mfld.{u} n) :
    MfldOp.pt M ∈ (DiskOp n).obj (op ⦋0⦌) ↔
      ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :=
  (mem_diskOp_vertex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The vertex of `ℝ^n` lies in `DiskOp n`. -/
theorem pt_euclidean_mem_diskOp :
    MfldOp.pt (⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))),
      isFinitaryManifold_ulift_euclidean n⟩ : Mfld.{u} n) ∈ (DiskOp n).obj (op ⦋0⦌) :=
  pt_mem_diskOp (m := 1) (M := Mfld.euclidean n)
    (Homeomorph.ulift.trans (Homeomorph.uniqueProd _ _).symm)

/-- The vertex of the empty manifold lies in `DiskOp n`. -/
theorem pt_empty_mem_diskOp :
    MfldOp.pt (⟨TopCat.of PEmpty.{u + 1}, isFinitaryManifold_pempty n⟩ : Mfld.{u} n) ∈
      (DiskOp n).obj (op ⦋0⦌) :=
  pt_mem_diskOp (m := 0) (M := Mfld.empty n)
    (@Homeomorph.empty PEmpty.{u + 1} (Fin 0 × EuclideanSpace ℝ (Fin n)) _ _ _ _)

/-- `DiskOp n` is a full simplicial subset of `MfldOp n`: a simplex lies in it as soon as all of
its vertices do. -/
theorem mem_diskOp_iff_forall_vertex {Δ : SimplexCategoryᵒᵖ} (x : (MfldOp.{u} n).obj Δ) :
    x ∈ (DiskOp n).obj Δ ↔
      ∀ v : ⦋0⦌ ⟶ Δ.unop, (MfldOp.{u} n).map v.op x ∈ (DiskOp n).obj (op ⦋0⦌) :=
  forall_congr' fun _ => (InfinityCat.vertex_mem_fullSubcomplex_iff _).symm

/-- The vertex of a compact manifold of positive dimension with a point does not lie in
`DiskOp n`: a disjoint union of copies of `ℝ^n` is empty or not compact. -/
theorem pt_not_mem_diskOp_of_compactSpace (hn : 0 < n) (M : Mfld.{u} n) [CompactSpace M]
    [Nonempty M] : MfldOp.pt M ∉ (DiskOp n).obj (op ⦋0⦌) := by
  rw [pt_mem_diskOp_iff]
  rintro ⟨m, ⟨e⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : CompactSpace (Fin m × EuclideanSpace ℝ (Fin n)) := e.compactSpace
  have hE : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    have h := (isCompact_univ (X := Fin m × EuclideanSpace ℝ (Fin n))).image continuous_snd
    rwa [Set.image_univ, Set.range_eq_univ.2 fun v => ⟨((e x).1, v), rfl⟩] at h
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin n))).noncompact_univ hE

/-- The vertex of the circle `ℝ/ℤ` does not lie in `DiskOp 1`: the circle is compact, and a
disjoint union of copies of the line is empty or not compact. -/
theorem pt_addCircle_not_mem_diskOp :
    MfldOp.pt (⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ : Mfld.{0} 1) ∉
      (DiskOp 1).obj (op ⦋0⦌) :=
  have : CompactSpace ((⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ :
      Mfld.{0} 1) : Type) := inferInstanceAs (CompactSpace (AddCircle (1 : ℝ)))
  have : Nonempty ((⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ :
      Mfld.{0} 1) : Type) := inferInstanceAs (Nonempty (AddCircle (1 : ℝ)))
  pt_not_mem_diskOp_of_compactSpace one_pos _

/-- In dimension `0` every finitary manifold is a disjoint union of finitely many points, so
that every vertex of `MfldOp 0` lies in `DiskOp 0`. -/
theorem mem_diskOp_zero (S : (MfldOp.{u} 0) _⦋0⦌) : S ∈ (DiskOp 0).obj (op ⦋0⦌) := by
  refine (mem_diskOp_vertex_iff S).2 fun i => ?_
  obtain ⟨hfin, hdisc⟩ := isFinitaryManifold_zero_iff.1 ((MfldOp.family S).2 i).2
  have : Unique (EuclideanSpace ℝ (Fin 0)) := Unique.mk' _
  exact ⟨Nat.card ((MfldOp.family S).2 i),
    ⟨((Finite.equivFin _).trans (Equiv.prodUnique _ _).symm).toHomeomorphOfDiscrete⟩⟩

/-- A finite disjoint union of spaces that are disjoint unions of finitely many copies of `ℝ^n`
is a disjoint union of finitely many copies of `ℝ^n`. -/
theorem exists_homeomorph_sigma_fin_prod {ι : Type*} [Finite ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] {E : Type*} [TopologicalSpace E]
    (h : ∀ i, ∃ m : ℕ, Nonempty (X i ≃ₜ Fin m × E)) :
    ∃ m : ℕ, Nonempty ((Σ i, X i) ≃ₜ Fin m × E) := by
  choose m hm using h
  have e : ∀ i, X i ≃ₜ Fin (m i) × E := fun i => (hm i).some
  have : Finite (Σ i, Fin (m i)) := inferInstance
  have he : IsHomeomorph (@Sigma.map ι ι X (fun i => Fin (m i) × E) id fun i x => e i x) :=
    IsHomeomorph.sigmaMap (X := X) (Y := fun i => Fin (m i) × E) (f := id)
      (g := fun i x => e i x) Function.bijective_id fun i => (e i).isHomeomorph
  exact ⟨Nat.card (Σ i, Fin (m i)),
    ⟨(he.homeomorph _).trans
      ((Homeomorph.sigmaProdDistrib (X := fun i => Fin (m i)) (Y := E)).symm.trans
        (Homeomorph.prodCongr (Finite.equivFin _).toHomeomorphOfDiscrete (Homeomorph.refl E)))⟩⟩

/-- `DiskOp n` is closed under tensor products: if a vertex lies in `DiskOp n`, then so does
every vertex whose family is the family of the disjoint unions of its members along a map of
pointed sets `α`. -/
theorem mem_diskOp_of_family_eq_push {S S' : (MfldOp.{u} n) _⦋0⦌} {l : ℕ}
    (α : Fin (MfldOp.family S).1 → Option (Fin l))
    (h' : MfldOp.family S' = MfldOp.Fam.push (MfldOp.family S) α)
    (h : S ∈ (DiskOp n).obj (op ⦋0⦌)) : S' ∈ (DiskOp n).obj (op ⦋0⦌) := by
  rw [mem_diskOp_vertex_iff] at h ⊢
  rw [h']
  intro j
  exact exists_homeomorph_sigma_fin_prod fun i => h i.1

/-- The multiplication of discs is an edge of `DiskOp (n + 1)`: there is an edge of
`DiskOp (n + 1)` from the family of two copies of Euclidean space to the one-member family of
Euclidean space that lies over the map of pointed sets `⟨2⟩ → ⟨1⟩` sending both indices to
the one index. -/
theorem exists_edge_mem_diskOp (n : ℕ) :
    ∃ e : (MfldOp.{0} (n + 1)) _⦋1⦌, e ∈ (DiskOp (n + 1)).obj (op ⦋1⦌) ∧
      MfldOp.family ((MfldOp.{0} (n + 1)).δ 1 e) =
        ⟨2, fun _ => ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))),
          isFinitaryManifold_euclidean (n + 1)⟩⟩ ∧
      MfldOp.family ((MfldOp.{0} (n + 1)).δ 0 e) =
        ⟨1, fun _ => ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))),
          isFinitaryManifold_euclidean (n + 1)⟩⟩ ∧
      (MfldOp.proj (n + 1)).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of 2) (X₁ := InfinityCat.FinPtd.of 1)
          fun _ => some (0 : Fin 1) := by
  obtain ⟨f, hf⟩ := MfldOp.Fam.exists_hom_pair_euclidean n
  refine ⟨(CoherentNerve.ofNerve (MfldOp.Fam.{0} (n + 1))).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f), ?_, rfl, rfl, ?_⟩
  · refine (mem_diskOp_iff_forall_vertex _).2 fun v => (mem_diskOp_vertex_iff _).2 ?_
    have key : MfldOp.family ((MfldOp.{0} (n + 1)).map v.op
        ((CoherentNerve.ofNerve (MfldOp.Fam.{0} (n + 1))).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f))) = (ComposableArrows.mk₁ f).obj (v.toOrderHom 0) := rfl
    rw [key]
    have hE : ∃ m : ℕ, Nonempty (EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ
        Fin m × EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨1, ⟨(Homeomorph.uniqueProd _ _).symm⟩⟩
    rcases Fin.exists_fin_two.1 ⟨v.toOrderHom 0, rfl⟩ with h | h
    · rw [h]
      exact fun _ => hE
    · rw [h]
      exact fun _ => hE
  · exact (MfldOp.proj_app_edge f).trans
      (congrArg (ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of 2)
        (X₁ := InfinityCat.FinPtd.of 1)) (funext hf))

/-- The edge of the morphism from a family of disks to the family of the disjoint unions of
its members along a map of pointed sets lies in `DiskOp n`: a disjoint union of disjoint unions
of disks is a disjoint union of disks. -/
theorem mem_diskOp_ofNerve_app_mk₁_pushHom (x : (MfldOp.{u} n) _⦋0⦌)
    (hx : x ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) {l : ℕ}
    (α : Fin (MfldOp.family x).1 → Option (Fin l)) :
    ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (MfldOp.Fam.pushHom (MfldOp.family x) α)) :
      (MfldOp.{u} n) _⦋1⦌) ∈ (DiskOp.{u} n).obj (op ⦋1⦌) := by
  refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
  obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
    have h := SimplexCategory.eq_const_of_zero v
    have h1 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))
    have h0 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))
    generalize v.toOrderHom 0 = i at h
    subst h
    rw [h1, h0]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 : (MfldOp.{u} n).map (SimplexCategory.δ 1).op _ = _ :=
      MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom (MfldOp.family x) α)
    rw [h1, MfldOp.ofNerve_app_family]
    exact hx
  · have h0 : (MfldOp.{u} n).map (SimplexCategory.δ 0).op _ = _ :=
      MfldOp.δ_zero_ofNerve_app_mk₁ (MfldOp.Fam.pushHom (MfldOp.family x) α)
    rw [h0]
    exact mem_diskOp_of_family_eq_push (S := x) α rfl hx

/-- Every edge of the nerve of pointed finite sets whose source is the image of a vertex of
`DiskOp n` lifts to an edge of `DiskOp n` that starts at this vertex and is coCartesian for the
structure map of `DiskOp n`: the coCartesian lift in `MfldOp n` ends at a family of disjoint
unions of disks. -/
theorem exists_isCoCartesianEdge_diskOp_of_δ_eq (x : (DiskOp.{u} n : SSet.{u + 1}) _⦋0⦌)
    (f : InfinityCat.NFin.{u + 1} _⦋1⦌)
    (hf : InfinityCat.NFin.{u + 1}.δ 1 f = ((DiskOp.{u} n).ι ≫ MfldOp.proj n).app _ x) :
    ∃ e : (DiskOp.{u} n : SSet.{u + 1}) _⦋1⦌, (DiskOp.{u} n : SSet.{u + 1}).δ 1 e = x ∧
      ((DiskOp.{u} n).ι ≫ MfldOp.proj n).app _ e = f ∧
      InfinityCat.IsCoCartesianEdge ((DiskOp.{u} n).ι ≫ MfldOp.proj n) e := by
  obtain ⟨Y, hY⟩ := nerveEquiv.symm.surjective (InfinityCat.NFin.{u + 1}.δ 0 f)
  have hf' : InfinityCat.NFin.{u + 1}.δ 1 f = (MfldOp.proj n).app _ x.1 := hf
  rw [MfldOp.proj_app_vertex] at hf'
  obtain ⟨α, rfl⟩ := InfinityCat.exists_eq_mk₁ f
    (a := InfinityCat.FinPtd.of (MfldOp.family x.1).1) (b := Y) hf' hY.symm
  refine ⟨⟨_, mem_diskOp_ofNerve_app_mk₁_pushHom x.1 x.2 (l := Y.card) α⟩, Subtype.ext ?_,
    MfldOp.proj_app_edge_pushHom (MfldOp.family x.1) (l := Y.card) α,
    InfinityCat.CoCartesianSanity.isCoCartesianEdge_comp
      (InfinityCat.isCoCartesianEdge_fullSubcomplex_ι _ _) ?_⟩
  · exact (MfldOp.δ_one_ofNerve_app_mk₁ _).trans (MfldOp.ofNerve_app_family x.1)
  · exact MfldOp.isCoCartesianEdge_pushHom (MfldOp.family x.1) (l := Y.card) α

/-- The structure map of `DiskOp n` is an inner fibration: `DiskOp n` is a quasicategory, as a
full simplicial subset of the quasicategory `MfldOp n`. -/
theorem innerFibration_diskOp_ι_comp_proj (n : ℕ) :
    SSet.InnerFibration ((DiskOp.{u} n).ι ≫ MfldOp.proj n) :=
  InfinityCat.innerFibration_of_quasicategory_nerve (D := InfinityCat.FinPtd.{u + 1}) _

/-- The structure map of `DiskOp n` is a coCartesian fibration over the nerve of pointed finite
sets. -/
theorem isCoCartesianFibration_diskOp_ι_comp_proj (n : ℕ) :
    InfinityCat.IsCoCartesianFibration ((DiskOp.{u} n).ι ≫ MfldOp.proj n) :=
  ⟨innerFibration_diskOp_ι_comp_proj n, exists_isCoCartesianEdge_diskOp_of_δ_eq⟩

/-- The simplicial set of disks, with its structure map, is a symmetric monoidal ∞-category:
the structure map is a coCartesian fibration, and the functors that take the members of a
family of disjoint unions of disks, which are associated to the edges `ρ^i`, identify the fibre
over `⟨m⟩` with the `m`-fold product of the fibre over `⟨1⟩`. -/
instance isSymmetricMonoidal_diskOp_ι_comp_proj (n : ℕ) :
    InfinityCat.IsSymmetricMonoidal ((DiskOp.{u} n).ι ≫ MfldOp.proj n) where
  isCoCartesianFibration := isCoCartesianFibration_diskOp_ι_comp_proj n
  segal := MfldOp.segal_memberSubcomplex
    fun M => ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))

/-- The inclusion of disks in manifolds preserves coCartesian edges: an edge of `DiskOp n` that
is coCartesian for the structure map of `DiskOp n` is coCartesian for the structure map of
`MfldOp n`.  Such an edge is the morphism to the family of disjoint unions followed by a
homotopy equivalence of families of disks, which is a homotopy equivalence of families of
manifolds. -/
theorem isCoCartesianEdge_proj_of_isCoCartesianEdge_diskOp
    (ε : (DiskOp.{u} n : SSet.{u + 1}) _⦋1⦌)
    (hε : InfinityCat.IsCoCartesianEdge ((DiskOp.{u} n).ι ≫ MfldOp.proj n) ε) :
    InfinityCat.IsCoCartesianEdge (MfldOp.proj.{u} n) ε.1 := by
  obtain ⟨ε, hεA⟩ := ε
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : MfldOp.Fam.{u} n) (f : X ⟶ Y), ε =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ ε⟩
  have hX : (MfldOp.{u} n).δ 1 ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) ∈ (DiskOp.{u} n).obj (op ⦋0⦌) :=
    (DiskOp.{u} n).map (SimplexCategory.δ 1).op hεA
  have heA := mem_diskOp_ofNerve_app_mk₁_pushHom _ hX (l := Y.1) (MfldOp.Fam.Hom.index f)
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (MfldOp.Fam.indexFunctor n) (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (MfldOp.proj n)
      (fun _ _ => rfl) _ (MfldOp.Fam.pushHom X (MfldOp.Fam.Hom.index f))
      (MfldOp.Fam.isStrictlyCoCartesian_pushHom X _) f (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) (Category.comp_id _) heA hεA hε
  have key := (MfldOp.Fam.isStrictlyCoCartesian_pushHom X
    (MfldOp.Fam.Hom.index f)).isHomotopyCoCartesian_comp (MfldOp.Fam.indexFunctor n)
    (MfldOp.Fam.isConstantOnEdges_indexFunctor n) g g' γ₁ h₁ h₁' γ₂ h₂ h₂'
  rw [hg] at key
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian
    (MfldOp.Fam.indexFunctor n) (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (MfldOp.proj n)
    (fun _ _ => rfl) f key

/-- The inclusion of disks in manifolds is a symmetric monoidal functor: it commutes with the
structure maps and preserves coCartesian edges. -/
theorem isSymMonFunctor_diskOp_ι (n : ℕ) :
    InfinityCat.IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) (MfldOp.proj n)
      (DiskOp.{u} n).ι :=
  ⟨rfl, isCoCartesianEdge_proj_of_isCoCartesianEdge_diskOp⟩

/-- Two disjoint unions of copies of `ℝ^n` are homeomorphic exactly when they have the same
number of copies: the objects of `DiskOp n` over `⟨1⟩` are classified by the number of their
components. -/
theorem nonempty_homeomorph_fin_prod_euclidean_iff {m l : ℕ} :
    Nonempty (Fin m × EuclideanSpace ℝ (Fin n) ≃ₜ Fin l × EuclideanSpace ℝ (Fin n)) ↔ m = l := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Homeomorph.refl _⟩⟩
  have key : ∀ {m l : ℕ} (e : Fin m × EuclideanSpace ℝ (Fin n) ≃ₜ
      Fin l × EuclideanSpace ℝ (Fin n)), l ≤ m := by
    intro m l e
    refine Fintype.card_fin l ▸ Fintype.card_fin m ▸ Fintype.card_le_of_injective
      (fun j => (e.symm (j, 0)).1) fun i j hij => ?_
    have h := (isPreconnected_range (f := fun v => (e ((e.symm (i, 0)).1, v)).1)
      (by fun_prop)).subsingleton ⟨(e.symm (i, 0)).2, rfl⟩ ⟨(e.symm (j, 0)).2, rfl⟩
    simp only at hij h
    have h2 : (e ((e.symm (i, 0)).1, (e.symm (j, 0)).2)).1 = j := by
      rw [hij]
      simp
    rw [h2] at h
    simpa using h
  exact le_antisymm (key e.symm) (key e)

/-- A 2-simplex of `MfldOp n` with given edges exists exactly when the composite of the first
two is isotopic to the third. -/
theorem exists_two_simplex_mfldOp_iff_joined {X Y Z : MfldOp.Fam.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : X ⟶ Z) :
    (∃ σ : (MfldOp.{u} n) _⦋2⦌,
        (MfldOp.{u} n).δ 2 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f) ∧
        (MfldOp.{u} n).δ 0 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g) ∧
        (MfldOp.{u} n).δ 1 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ k)) ↔
      Joined (f ≫ g) k := by
  constructor
  · have conj : ∀ {A B D : MfldOp.Fam.{u} n} (a : A = X) (b : Y = B) (a' : B = Y) (b' : Z = D)
        (c : A = X) (c' : Z = D), (eqToHom a ≫ f ≫ eqToHom b) ≫ eqToHom a' ≫ g ≫ eqToHom b' =
          eqToHom c ≫ (f ≫ g) ≫ eqToHom c' := by
      intros; subst_vars; simp
    rintro ⟨S, h2, h0, h1⟩
    obtain ⟨e, he1, he0⟩ := CoherentNerve.exists_edge_of_two_simplex S
    obtain ⟨a0, b0, k0⟩ := CoherentNerve.underlying_map_edgePath_of_eq _ _ h0
    obtain ⟨a1, b1, k1⟩ := CoherentNerve.underlying_map_edgePath_of_eq _ _ h1
    obtain ⟨a2, b2, k2⟩ := CoherentNerve.underlying_map_edgePath_of_eq _ _ h2
    have k0' := (CoherentNerve.underlying_face_map S 0).symm.trans k0
    have k1' := (CoherentNerve.underlying_face_map S 1).symm.trans k1
    have k2' := (CoherentNerve.underlying_face_map S 2).symm.trans k2
    obtain ⟨e', h⟩ := CoherentNerve.exists_edge_of_eqToHom a1 b1 k (f ≫ g) e (he1.trans k1')
      (he0.trans ((congrArg₂ (· ≫ ·) k2' k0').trans (conj a2 b2 a0 b0 a1 b1)))
    exact ((MfldOp.Fam.exists_edge_iff_joined _ _).1 ⟨e', h⟩).symm
  · intro h
    obtain ⟨e, he1, he0⟩ := (MfldOp.Fam.exists_edge_iff_joined _ _).2 h.symm
    refine ⟨CoherentNerve.triangle f g e he0, CoherentNerve.δ_two_triangle f g e he0,
      CoherentNerve.δ_zero_triangle f g e he0, ?_⟩
    exact (CoherentNerve.δ_one_triangle f g e he0).trans (by rw [he1, Equiv.symm_apply_apply])

/-- An edge of `MfldOp n` between two vertices of `DiskOp n` lies in `DiskOp n`. -/
theorem mem_diskOp_edge (e : (MfldOp.{u} n) _⦋1⦌)
    (h₁ : (MfldOp.{u} n).δ 1 e ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (h₀ : (MfldOp.{u} n).δ 0 e ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    e ∈ (DiskOp.{u} n).obj (op ⦋1⦌) := by
  refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
  obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
    rw [SimplexCategory.eq_const_of_zero v,
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2)),
      SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))]
    generalize v.toOrderHom 0 = i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact h₁
  · exact h₀

/-- A 2-simplex of `MfldOp n` two of whose faces lie in `DiskOp n` lies in `DiskOp n`. -/
theorem mem_diskOp_two_simplex (σ : (MfldOp.{u} n) _⦋2⦌)
    (h₂ : (MfldOp.{u} n).δ 2 σ ∈ (DiskOp.{u} n).obj (op ⦋1⦌))
    (h₀ : (MfldOp.{u} n).δ 0 σ ∈ (DiskOp.{u} n).obj (op ⦋1⦌)) :
    σ ∈ (DiskOp.{u} n).obj (op ⦋2⦌) := by
  refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
  obtain ⟨w, rfl | rfl⟩ : ∃ w : ⦋0⦌ ⟶ ⦋1⦌,
      v = w ≫ SimplexCategory.δ 2 ∨ v = w ≫ SimplexCategory.δ 0 := by
    rw [SimplexCategory.eq_const_of_zero v]
    generalize v.toOrderHom 0 = i
    fin_cases i
    · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, Or.inl (by ext j; fin_cases j; rfl)⟩
    · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, Or.inl (by ext j; fin_cases j; rfl)⟩
    · exact ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, Or.inr (by ext j; fin_cases j; rfl)⟩
  · rw [op_comp, Functor.map_comp_apply]
    exact (mem_diskOp_iff_forall_vertex _).1 h₂ w
  · rw [op_comp, Functor.map_comp_apply]
    exact (mem_diskOp_iff_forall_vertex _).1 h₀ w

/-- The edge of an embedding between two objects of `DiskOp n` lies in `DiskOp n`. -/
theorem mem_diskOp_ofNerve_app_mk₁ {D N : Mfld.{u} n} (g : D ⟶ N)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hN : MfldOp.pt N ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∈ (DiskOp.{u} n).obj (op ⦋1⦌) := by
  have h₁ : (MfldOp.{u} n).δ 1 ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      MfldOp.pt D :=
    (SSet.δ_naturality_apply (MfldOp.ofNerve n) (1 : Fin 2) (ComposableArrows.mk₁ g)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h₀ : (MfldOp.{u} n).δ 0 ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      MfldOp.pt N :=
    (SSet.δ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 2) (ComposableArrows.mk₁ g)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  exact mem_diskOp_edge _ (h₁ ▸ hD) (h₀ ▸ hN)

/-- Composition in `DiskOp n`: for embeddings `g`, `h`, `k` between disjoint unions of disks
there is a 2-simplex of `DiskOp n` with edges `g`, `h` and third edge `k` if and only if `g`
followed by `h` is isotopic to `k`. -/
theorem exists_two_simplex_diskOp_iff_joined {D N P : Mfld.{u} n}
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hN : MfldOp.pt N ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hP : MfldOp.pt P ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) (g : D ⟶ N) (h : N ⟶ P) (k : D ⟶ P) :
    (∃ σ ∈ (DiskOp.{u} n).obj (op ⦋2⦌),
        (MfldOp.{u} n).δ 2 σ = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
        (MfldOp.{u} n).δ 0 σ = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ h) ∧
        (MfldOp.{u} n).δ 1 σ = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ k)) ↔
      Joined (X := Emb D P) (g ≫ h) k := by
  have key := exists_two_simplex_mfldOp_iff_joined ((MfldOp.Fam.single n).map g)
    ((MfldOp.Fam.single n).map h) ((MfldOp.Fam.single n).map k)
  rw [← MfldOp.ofNerve_app_edge g, ← MfldOp.ofNerve_app_edge h, ← MfldOp.ofNerve_app_edge k,
    ← Functor.map_comp, MfldOp.Fam.joined_single_map_iff] at key
  refine ⟨fun ⟨σ, _, hσ⟩ => key.1 ⟨σ, hσ⟩, fun hj => ?_⟩
  obtain ⟨σ, h₂, h₀, h₁⟩ := key.2 hj
  refine ⟨σ, mem_diskOp_two_simplex σ ?_ ?_, h₂, h₀, h₁⟩
  · rw [h₂]
    exact mem_diskOp_ofNerve_app_mk₁ g hD hN
  · rw [h₀]
    exact mem_diskOp_ofNerve_app_mk₁ h hN hP

/-- The underlying edge of the identity of a vertex of `DiskOp n` is the edge of the identity
embedding. -/
theorem id_edge_val {D : Mfld.{u} n} (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    (SSet.Edge.id (X := (DiskOp.{u} n : SSet.{u + 1})) ⟨MfldOp.pt D, hD⟩).edge.1 =
      (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 D)) := by
  change (MfldOp.{u} n).σ 0 ((MfldOp.ofNerve n).app _ (nerveEquiv.symm D)) = _
  exact (SSet.σ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 1) (nerveEquiv.symm D)).symm.trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

/-- **Conservativity of the components** (Lemma 2.12 of the source).  The edge of an embedding
between two finite disjoint unions of copies of `ℝ^n` is invertible in `DiskOp n` exactly when
the embedding is bijective on connected components.  Thus disks with different numbers of
components are not equivalent, and every self-embedding of `ℝ^n` is an equivalence. -/
theorem isInvertibleEdge_diskOp_iff {D N : Mfld.{u} n}
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hN : MfldOp.pt N ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) (g : D ⟶ N) :
    (∃ E : SSet.Edge (X := (DiskOp.{u} n : SSet.{u + 1})) ⟨MfldOp.pt D, hD⟩ ⟨MfldOp.pt N, hN⟩,
        E.edge.1 = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
          InfinityCat.IsInvertibleEdge E) ↔
      Function.Bijective ((Mfld.components n).map g) := by
  obtain ⟨k, ⟨eD⟩⟩ := (pt_mem_diskOp_iff D).1 hD
  obtain ⟨m, ⟨eN⟩⟩ := (pt_mem_diskOp_iff N).1 hN
  rw [Mfld.bijective_components_iff eD eN g]
  -- an edge of `DiskOp n` from `N` to `D` of which a composite with `g` is an identity comes
  -- from an embedding of `N` in `D`
  constructor
  · rintro ⟨E, hE, G, L, ⟨cG⟩, ⟨cL⟩⟩
    obtain ⟨X, Y, φ, hφ⟩ : ∃ (X Y : MfldOp.Fam.{u} n) (φ : X ⟶ Y), G.edge.1 =
        (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
      ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ G.edge.1⟩
    obtain ⟨X', Y', ψ, hψ⟩ : ∃ (X Y : MfldOp.Fam.{u} n) (φ : X ⟶ Y), L.edge.1 =
        (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
      ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ L.edge.1⟩
    obtain rfl : X = MfldOp.Fam.singleObj N := by
      have h := congrArg (fun v => MfldOp.family v.1) G.src_eq
      change MfldOp.family ((MfldOp.{u} n).δ 1 G.edge.1) = _ at h
      rw [hφ] at h
      exact h
    obtain rfl : Y = MfldOp.Fam.singleObj D := by
      have h := congrArg (fun v => MfldOp.family v.1) G.tgt_eq
      change MfldOp.family ((MfldOp.{u} n).δ 0 G.edge.1) = _ at h
      rw [hφ] at h
      exact h
    obtain rfl : X' = MfldOp.Fam.singleObj N := by
      have h := congrArg (fun v => MfldOp.family v.1) L.src_eq
      change MfldOp.family ((MfldOp.{u} n).δ 1 L.edge.1) = _ at h
      rw [hψ] at h
      exact h
    obtain rfl : Y' = MfldOp.Fam.singleObj D := by
      have h := congrArg (fun v => MfldOp.family v.1) L.tgt_eq
      change MfldOp.family ((MfldOp.{u} n).δ 0 L.edge.1) = _ at h
      rw [hψ] at h
      exact h
    have jG : Joined ((MfldOp.Fam.single n).map g ≫ φ) (𝟙 _) :=
      (exists_two_simplex_mfldOp_iff_joined _ _ _).1 ⟨cG.simplex.1,
        ((congrArg Subtype.val cG.d₂).trans hE).trans (MfldOp.ofNerve_app_edge g),
        (congrArg Subtype.val cG.d₀).trans hφ,
        ((congrArg Subtype.val cG.d₁).trans (id_edge_val hD)).trans
          ((MfldOp.ofNerve_app_edge _).trans (by rw [CategoryTheory.Functor.map_id]; rfl))⟩
    have jL : Joined (ψ ≫ (MfldOp.Fam.single n).map g) (𝟙 _) :=
      (exists_two_simplex_mfldOp_iff_joined _ _ _).1 ⟨cL.simplex.1,
        (congrArg Subtype.val cL.d₂).trans hψ,
        ((congrArg Subtype.val cL.d₀).trans hE).trans (MfldOp.ofNerve_app_edge g),
        ((congrArg Subtype.val cL.d₁).trans (id_edge_val hN)).trans
          ((MfldOp.ofNerve_app_edge _).trans (by rw [CategoryTheory.Functor.map_id]; rfl))⟩
    -- neither backward edge sends its member to the base point
    have hindex : ∀ {A B : MfldOp.Fam.{u} n} {a b : A ⟶ B}, Joined a b →
        MfldOp.Fam.Hom.index a = MfldOp.Fam.Hom.index b := fun ⟨γ⟩ => by
      have h := ((MfldOp.Fam.isLocallyConstant_hom_index _ _).comp_continuous
        γ.continuous).apply_eq_of_preconnectedSpace 0 1
      simpa [MfldOp.Fam.Hom.index] using h
    obtain ⟨h, hh, -⟩ := MfldOp.Fam.existsUnique_single_map_eq φ
      (congrFun (hindex jG) (0 : Fin 1))
    obtain ⟨l, hl, -⟩ := MfldOp.Fam.existsUnique_single_map_eq ψ (by
      have h1 := congrFun (hindex jL) (0 : Fin 1)
      cases h2 : MfldOp.Fam.Hom.index ψ (0 : Fin 1) with
      | none =>
        change (MfldOp.Fam.Hom.index ψ (0 : Fin 1)).bind _ = _ at h1
        rw [h2] at h1
        exact absurd h1 (Option.some_ne_none _).symm
      | some i => exact congrArg some (Subsingleton.elim (α := Fin 1) i 0))
    have eG : (MfldOp.Fam.single n).map g ≫ φ = (MfldOp.Fam.single n).map (g ≫ (h : N ⟶ D)) :=
      ((MfldOp.Fam.single n).map_comp g h).trans (congrArg _ hh) |>.symm
    have eL : ψ ≫ (MfldOp.Fam.single n).map g = (MfldOp.Fam.single n).map ((l : N ⟶ D) ≫ g) :=
      (((MfldOp.Fam.single n).map_comp l g).trans
        (congrArg (· ≫ (MfldOp.Fam.single n).map g) hl)).symm
    have jG' : Joined ((MfldOp.Fam.single n).map (g ≫ (h : N ⟶ D)))
        ((MfldOp.Fam.single n).map (𝟙 D)) :=
      eG ▸ ((MfldOp.Fam.single n).map_id D).symm ▸ jG
    have jL' : Joined ((MfldOp.Fam.single n).map ((l : N ⟶ D) ≫ g))
        ((MfldOp.Fam.single n).map (𝟙 N)) :=
      eL ▸ ((MfldOp.Fam.single n).map_id N).symm ▸ jL
    exact ⟨h, l, (MfldOp.Fam.joined_single_map_iff _ _).1 jG',
      (MfldOp.Fam.joined_single_map_iff _ _).1 jL'⟩
  · rintro ⟨h, l, hh, hl⟩
    have edgeOf : ∀ {A B : Mfld.{u} n} (hA : MfldOp.pt A ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
        (hB : MfldOp.pt B ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) (a : A ⟶ B),
        ∃ E : SSet.Edge (X := (DiskOp.{u} n : SSet.{u + 1})) ⟨MfldOp.pt A, hA⟩
            ⟨MfldOp.pt B, hB⟩,
          E.edge.1 = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ a) :=
      fun hA hB a => ⟨SSet.Edge.mk ⟨_, mem_diskOp_ofNerve_app_mk₁ a hA hB⟩
        (Subtype.ext ((SSet.δ_naturality_apply (MfldOp.ofNerve n) (1 : Fin 2)
          (ComposableArrows.mk₁ a)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))))
        (Subtype.ext ((SSet.δ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 2)
          (ComposableArrows.mk₁ a)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))), rfl⟩
    obtain ⟨E, hE⟩ := edgeOf hD hN g
    obtain ⟨G, hG⟩ := edgeOf hN hD h
    obtain ⟨L, hL⟩ := edgeOf hN hD l
    obtain ⟨σ, hσ, h₂, h₀, h₁⟩ :=
      (exists_two_simplex_diskOp_iff_joined hD hN hD g h (𝟙 D)).2 hh
    obtain ⟨τ, hτ, t₂, t₀, t₁⟩ :=
      (exists_two_simplex_diskOp_iff_joined hN hD hN l g (𝟙 N)).2 hl
    exact ⟨E, hE, G, L,
      ⟨SSet.Edge.CompStruct.mk ⟨σ, hσ⟩ (Subtype.ext (h₂.trans hE.symm))
        (Subtype.ext (h₀.trans hG.symm)) (Subtype.ext (h₁.trans (id_edge_val hD).symm))⟩,
      ⟨SSet.Edge.CompStruct.mk ⟨τ, hτ⟩ (Subtype.ext (t₂.trans hL.symm))
        (Subtype.ext (t₀.trans hE.symm)) (Subtype.ext (t₁.trans (id_edge_val hN).symm))⟩⟩

/-- `DiskOp (n + 1)` is not the nerve of the ordinary category of disks and embeddings: the
translations of `ℝ^(n+1)` give a 2-simplex of disks that comes from no pair of composable
morphisms. -/
theorem exists_mem_diskOp_not_mem_range_ofNerve (n : ℕ) :
    ∃ σ ∈ (DiskOp.{u} (n + 1)).obj (op ⦋2⦌),
      σ ∉ Set.range ((CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋2⦌)) := by
  obtain ⟨τ, σ, hτ, h₀, h₁, h₂⟩ :=
    MfldOp.exists_two_simplex_translation.{u} (n + 1) (EuclideanSpace.single 0 1)
  have hE : MfldOp.pt (Mfld.euclidean.{u} (n + 1)) ∈ (DiskOp.{u} (n + 1)).obj (op ⦋0⦌) :=
    pt_euclidean_mem_diskOp
  refine ⟨σ, mem_diskOp_two_simplex σ (h₂.symm ▸ mem_diskOp_ofNerve_app_mk₁ τ hE hE)
    (h₀.symm ▸ mem_diskOp_ofNerve_app_mk₁ (𝟙 _) hE hE), ?_⟩
  rintro ⟨x, rfl⟩
  rw [MfldOp.ofNerve_app_edge, CategoryTheory.Functor.map_id] at h₀ h₁
  rw [MfldOp.ofNerve_app_edge] at h₂
  have nat : ∀ k : Fin 3, (MfldOp.{u} (n + 1)).δ k
      ((CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋2⦌) x) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋1⦌)
        ((nerve (MfldOp.Fam.{u} (n + 1))).δ k x) := fun k =>
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))) k x).symm
  rw [nat] at h₀ h₁ h₂
  have inj := CoherentNerve.ofNerve_app_injective (MfldOp.Fam.{u} (n + 1)) (op ⦋1⦌)
  have h₃ : (MfldOp.Fam.single (n + 1)).map τ = 𝟙 _ :=
    CoherentNerve.eq_id_of_δ_eq _ x (inj h₀) (inj h₁) (inj h₂)
  rw [← CategoryTheory.Functor.map_id] at h₃
  have h₄ := (MfldOp.Fam.isEmbedding_single_map _ _).injective h₃
  have h₅ := congrArg (fun f : Mfld.euclidean.{u} (n + 1) ⟶ Mfld.euclidean.{u} (n + 1) =>
    (f.1 (ULift.up 0)).down 0) h₄
  change (τ ⟨0⟩).down 0 = (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 at h₅
  have h₆ := (congrArg (fun q : ULift.{u} (EuclideanSpace ℝ (Fin (n + 1))) => q.down 0)
    (hτ ⟨0⟩)).symm.trans h₅
  simp at h₆

/-- From dimension `2` on, Euclidean space without its origin is a non-compact connected
manifold, open in `ℝ^n`, whose vertex does not lie in `DiskOp n`. -/
theorem pt_punctured_not_mem_diskOp {n : ℕ} (hn : 2 ≤ n) :
    MfldOp.pt (Mfld.punctured n) ∉ (DiskOp n).obj (op ⦋0⦌) := by
  rw [pt_mem_diskOp_iff]
  rintro ⟨m, ⟨e⟩⟩
  exact (Mfld.isEmpty_homeomorph_punctured hn m).false e

end FactorizationHomology
