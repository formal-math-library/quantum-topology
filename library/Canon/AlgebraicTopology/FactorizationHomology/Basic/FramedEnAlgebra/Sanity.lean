import Canon.AlgebraicTopology.FactorizationHomology.Basic.FramedEnAlgebra
import Canon.AlgebraicTopology.FactorizationHomology.DiscNerve.Sanity
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.FactorizationHomology.Models.OrientedAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Tests for oriented manifolds, framed `E_n`-algebras and factorization homology

* `mfldOp n`: its objects over `⟨1⟩` are the oriented manifolds, once each, the morphisms are
  the orientation-preserving embeddings, those of one operation have disjoint images, and two
  embeddings bound a 2-simplex with an identity exactly when they are isotopic; it is symmetric monoidal, with the empty manifold as unit
  and the disjoint union as product.
* `discOp n`: the disjoint unions of discs; it has the same objects, morphisms and isotopies as
  the category of discs `discNerve n`; examples and non-examples.
* framed `E_n`-algebras: the discs themselves, the terminal algebra, a commutative monoid `A`
  (which has the value `A` at a disc, `A × A` at two discs and adds along an embedding of two
  discs in one) and "non-empty"; a constant map and "true" are not algebras.
* factorization homology: the unit algebra and the algebra "non-empty" have one; its values on
  discs and on their embeddings are those of the algebra; it is unique up to equivalence.
-/

namespace OrientedMfld

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Topology

noncomputable section

variable {n : ℕ}

/-! ### The ∞-category of oriented manifolds -/

/-- Different oriented manifolds are different objects. -/
theorem mfldVertex_injective : Function.Injective (mfldVertex (n := n)) := fun M N h => by
  have h1 := OperadicNerve.vertex_injective
    (((OperadicNerve.pt_eq_vertex (U := points n) (hC := continuous_comp) M).symm.trans
      (congrArg Subtype.val h)).trans (OperadicNerve.pt_eq_vertex N))
  exact congrFun (eq_of_heq (Sigma.mk.inj h1).2) 0

/-- Every object over `⟨1⟩` is an oriented manifold. -/
theorem exists_mfldVertex_eq (m : (underlying (mfldOp n).2 : SSet.{1}) _⦋0⦌) :
    ∃ M : OrientedMfld n, mfldVertex M = m :=
  (exists_eq_mfldVertex m).imp fun _ h => h.symm

/-- The edge of an embedding. -/
def mfldEdge {M N : OrientedMfld n} (g : M ⟶ N) : Edge (mfldVertex M) (mfldVertex N) :=
  ⟨(OperadicNerve.ofNerveUnderlying (U := points n) (hC := continuous_comp) hinj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g),
    OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ _ g,
    OperadicNerve.δ_zero_ofNerveUnderlying_app_mk₁ _ g⟩

theorem val_mfldEdge {M N : OrientedMfld n} (g : M ⟶ N) :
    (mfldEdge g).edge.1 = OperadicNerve.edge
      ((OperadicNerve.Fam.single (U := points n) (hC := continuous_comp) hinj).map g) :=
  OperadicNerve.ofNerveUnderlying_app_mk₁ _ g

/-- The morphisms of the ∞-category of oriented manifolds are the orientation-preserving
embeddings. -/
theorem bijective_mfldEdge (M N : OrientedMfld n) :
    Function.Bijective fun g : M ⟶ N => mfldEdge g := by
  refine ⟨fun g g' h => ?_, fun e => ?_⟩
  · have h1 := congrArg (fun e : Edge (mfldVertex M) (mfldVertex N) => e.edge.1) h
    simp only [val_mfldEdge] at h1
    have h2 := congrArg (fun F => F.1 (0 : Fin 1)) (OperadicNerve.edge_injective h1)
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h2)).2
  · obtain ⟨N', g, hg⟩ := OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁
      (U := points n) (hC := continuous_comp) hinj e.edge N (congrArg Subtype.val e.tgt_eq)
    have h1 : mfldVertex N' = mfldVertex M :=
      (OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ (U := points n) (hC := continuous_comp)
        hinj g).symm.trans ((congrArg _ hg.symm).trans e.src_eq)
    obtain rfl := mfldVertex_injective h1
    exact ⟨g, Edge.ext hg.symm⟩

/-- The homotopies between embeddings are the isotopies. -/
theorem exists_two_simplex_mfldEdge_iff {M N : OrientedMfld n} (f g : M ⟶ N) :
    (∃ σ : (mfldOp n).1 _⦋2⦌,
      (mfldOp n).1.δ 0 σ = (mfldEdge (𝟙 N)).edge.1 ∧
      (mfldOp n).1.δ 1 σ = (mfldEdge f).edge.1 ∧
      (mfldOp n).1.δ 2 σ = (mfldEdge g).edge.1) ↔ Joined f g := by
  let S := OperadicNerve.Fam.single (U := points n) (hC := continuous_comp) hinj
  have hfam : (∃ σ : (mfldOp n).1 _⦋2⦌,
      (mfldOp n).1.δ 0 σ = OperadicNerve.edge (𝟙 (S.obj N)) ∧
      (mfldOp n).1.δ 1 σ = OperadicNerve.edge (S.map f) ∧
      (mfldOp n).1.δ 2 σ = OperadicNerve.edge (S.map g)) ↔ Joined (S.map f) (S.map g) := by
    refine (CoherentNerve.exists_two_simplex_iff (S.map f) (S.map g)).trans ⟨?_, ?_⟩
    · rintro ⟨e, h1, h0⟩
      rw [OperadicNerve.Fam.homEquiv'_eq] at h1 h0
      exact ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv
        (X := TopCat.of (S.obj M ⟶ S.obj N)) ⟨e, h1, h0⟩)⟩
    · rintro ⟨γ⟩
      exact ⟨OperadicNerve.Fam.pathEdge γ, OperadicNerve.Fam.δ_one_pathEdge γ,
        OperadicNerve.Fam.δ_zero_pathEdge γ⟩
  rw [val_mfldEdge, val_mfldEdge, val_mfldEdge, S.map_id]
  refine hfam.trans ⟨?_, ?_⟩
  · rintro ⟨γ⟩
    let r : OperadicNerve.Fam.Component (S.obj M) (S.obj N) (0 : Fin 1) → (M ⟶ N) :=
      Sum.elim (fun _ => f) fun p => p.2
    have hr : Continuous r := Continuous.sumElim continuous_const
      (continuous_sigma fun _ => continuous_id)
    exact ⟨γ.map (f := fun F : S.obj M ⟶ S.obj N => r (F.1 (0 : Fin 1)))
      (hr.comp ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val))⟩
  · rintro ⟨γ⟩
    exact ⟨γ.map (f := fun g : M ⟶ N => S.map g) (Continuous.subtype_mk
      (continuous_pi fun i : Fin 1 => show Continuous fun g : M ⟶ N =>
        (Sum.inr ⟨i, g⟩ : OperadicNerve.Fam.Component (S.obj M) (S.obj N) i) from
          continuous_inr.comp continuous_sigmaMk) _)⟩

/-- A family of two manifolds is not an object over `⟨1⟩`. -/
theorem vertex_pair_not_mem_underlying (M N : OrientedMfld n) :
    (OperadicNerve.vertex (OperadicNerve.Fam.pair (points n) continuous_comp M N) :
      (mfldOp n).1 _⦋0⦌) ∉ (underlying (mfldOp n).2).obj (op ⦋0⦌) := by
  intro h
  have h1 := ((vertex_mem_fibre_iff _ _ _).1 h).symm.trans (OperadicNerve.proj_app_vertex
    (OperadicNerve.Fam.pair (points n) continuous_comp M N))
  have h2 : (1 : ℕ) = 2 := NFin.pt_injective h1
  exact absurd h2 (by decide)

/-- The embeddings that one morphism sends to the same member have disjoint images: in
dimension zero no two non-empty members go together into the point. -/
theorem not_exists_fold_two_points :
    ¬ ∃ (v : (mfldOp 0).1 _⦋0⦌) (e₀ e₁ e : (mfldOp 0).1 _⦋1⦌),
      (mfldOp 0).1.δ 1 e₀ = (mfldVertex (euclidean 0)).1 ∧ (mfldOp 0).1.δ 0 e₀ = v ∧
      (mfldOp 0).2.app _ e₀ = ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} 1)
        (X₁ := FinPtd.of.{1} 2) (fun _ => some 0) ∧
      (mfldOp 0).1.δ 1 e₁ = (mfldVertex (euclidean 0)).1 ∧ (mfldOp 0).1.δ 0 e₁ = v ∧
      (mfldOp 0).2.app _ e₁ = ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} 1)
        (X₁ := FinPtd.of.{1} 2) (fun _ => some 1) ∧
      (mfldOp 0).1.δ 1 e = v ∧ (mfldOp 0).1.δ 0 e = (mfldVertex (euclidean 0)).1 ∧
      (mfldOp 0).2.app _ e = ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} 2)
        (X₁ := FinPtd.of.{1} 1) (fun _ => some 0) := by
  rintro ⟨v, e₀, e₁, e, s₀, t₀, p₀, s₁, t₁, p₁, s, t, p⟩
  obtain ⟨A, ⟨k, Y⟩, F, rfl⟩ := OperadicNerve.exists_edge_eq e₀
  obtain ⟨B, Y₁, G, rfl⟩ := OperadicNerve.exists_edge_eq e₁
  obtain ⟨X, C, H, rfl⟩ := OperadicNerve.exists_edge_eq e
  obtain rfl := OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge F).symm.trans s₀)
  obtain rfl := OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge G).symm.trans s₁)
  obtain rfl := OperadicNerve.vertex_injective ((OperadicNerve.δ_zero_edge H).symm.trans t)
  have hv : OperadicNerve.vertex (⟨k, Y⟩ : MfldFam 0) = v :=
    (OperadicNerve.δ_zero_edge F).symm.trans t₀
  obtain rfl := OperadicNerve.vertex_injective
    (((OperadicNerve.δ_zero_edge G).symm.trans t₁).trans hv.symm)
  obtain rfl := OperadicNerve.vertex_injective
    (((OperadicNerve.δ_one_edge H).symm.trans s).trans hv.symm)
  have q₀ := (OperadicNerve.proj_app_edge F).symm.trans p₀
  obtain rfl : k = 2 := congrArg (fun c : ComposableArrows FinPtd.{1} 1 => (c.obj 1).card) q₀
  have inj : ∀ {m l : ℕ} {f g : FinPtd.of.{1} m ⟶ FinPtd.of.{1} l},
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ g → f = g := fun {m l f g} hfg =>
    eq_of_heq (congr_arg_heq (fun c : ComposableArrows FinPtd.{1} 1 => c.hom) hfg :
      HEq (ComposableArrows.mk₁ f).hom (ComposableArrows.mk₁ g).hom)
  have h₀ := congrFun (inj q₀) (0 : Fin 1)
  have h₁ := congrFun (inj ((OperadicNerve.proj_app_edge G).symm.trans p₁)) (0 : Fin 1)
  have h := congrFun (inj ((OperadicNerve.proj_app_edge H).symm.trans p))
  have key : ∀ {P Q : MfldFam 0} (K : P ⟶ Q) (i : Fin P.1) (j : Fin Q.1),
      OperadicNerve.Fam.Hom.index K i = some j → ∃ f, K.1 i = Sum.inr ⟨j, f⟩ := by
    intro P Q K i j hK
    unfold OperadicNerve.Fam.Hom.index at hK
    rcases hK' : K.1 i with c | ⟨j', f⟩
    · simp [hK'] at hK
    · simp [hK'] at hK
      subst hK
      exact ⟨f, rfl⟩
  obtain ⟨f, -⟩ := key F _ _ h₀
  obtain ⟨g, -⟩ := key G _ _ h₁
  obtain ⟨a, ha⟩ := key H _ _ (h (0 : Fin 2))
  obtain ⟨b, hb⟩ := key H _ _ (h (1 : Fin 2))
  refine Set.disjoint_left.1 (H.2.2 _ _ _ a b Fin.zero_ne_one ha hb)
    ⟨f.1 (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩ ⟨g.1 (0 : EuclideanSpace ℝ (Fin 0)), ?_⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- Disjoint union makes the oriented manifolds a symmetric monoidal ∞-category. -/
theorem mfldOp_isSymmetricMonoidal : IsSymmetricMonoidal (mfldOp n).2 :=
  isSymmetricMonoidal_mfldOp n

/-- The product is the disjoint union. -/
theorem isCoCartesianEdge_mfldOp_inl_inr (M N : OrientedMfld n) :
    IsCoCartesianEdge (mfldOp n).2 (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofPair
      (U := points n) (hC := continuous_comp) (inl M N) (inr M N)
      (isBinaryDisjointUnion M N).1.1 (isBinaryDisjointUnion M N).1.2
      (isBinaryDisjointUnion M N).2.1)) :=
  OperadicNerve.isCoCartesianEdge_edge_ofPair (isBinaryDisjointUnion M N)

/-- The unit is the empty manifold. -/
theorem isCoCartesianEdge_mfldOp_empty (E : OrientedMfld n) [hE : IsEmpty E.carrier] :
    IsCoCartesianEdge (mfldOp n).2 (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
      (OperadicNerve.Fam.singleObj (points n) continuous_comp E))) :=
  OperadicNerve.isCoCartesianEdge_edge_of_isEmpty hE
    (fun Z => nonempty_unique_hom_of_isEmpty E Z) _

/-! ### The discs -/

/-- The discs are the disjoint unions of copies of `ℝⁿ`: the same objects as those of
`discNerve n`. -/
theorem mfldVertex_mem_discOp_iff_discNerve (M : OrientedMfld n) :
    (mfldVertex M).1 ∈ (discOp n).obj (op ⦋0⦌) ↔
      DiscNerveSanity.vertex M ∈ (discNerve n).obj (op ⦋0⦌) :=
  (mfldVertex_mem_discOp_iff M).trans (DiscNerveSanity.vertex_mem_discNerve_iff M).symm

/-- An embedding is a morphism of discs exactly when it is one of `discNerve n`. -/
theorem mfldEdge_mem_discOp_iff_discNerve {M N : OrientedMfld n} (g : M ⟶ N) :
    (mfldEdge g).edge.1 ∈ (discOp n).obj (op ⦋1⦌) ↔
      DiscNerveSanity.edge g ∈ (discNerve n).obj (op ⦋1⦌) := by
  rw [DiscNerveSanity.edge_mem_discNerve_iff]
  constructor
  · intro h
    refine ⟨(mfldVertex_mem_discOp_iff M).1 ?_, (mfldVertex_mem_discOp_iff N).1 ?_⟩
    · exact (congrArg Subtype.val (mfldEdge g).src_eq) ▸
        ((discOp n).map (SimplexCategory.δ 1).op h)
    · exact (congrArg Subtype.val (mfldEdge g).tgt_eq) ▸
        ((discOp n).map (SimplexCategory.δ 0).op h)
  · rintro ⟨hM, hN⟩
    rw [val_mfldEdge]
    exact edge_mem_discOp _ (fun _ => hM) fun _ => hN

/-- Two embeddings of discs are homotopic among the manifolds exactly when they are in
`discNerve n`. -/
theorem exists_two_simplex_iff_discNerve {M N : OrientedMfld n} (hM : IsDiscUnion M)
    (hN : IsDiscUnion N) (f g : M ⟶ N) :
    (∃ σ : (mfldOp n).1 _⦋2⦌,
      (mfldOp n).1.δ 0 σ = (mfldEdge (𝟙 N)).edge.1 ∧
      (mfldOp n).1.δ 1 σ = (mfldEdge f).edge.1 ∧
      (mfldOp n).1.δ 2 σ = (mfldEdge g).edge.1) ↔
    ∃ S ∈ (discNerve n).obj (op ⦋2⦌),
      (nerve n).δ 0 S = DiscNerveSanity.edge (𝟙 N) ∧
      (nerve n).δ 1 S = DiscNerveSanity.edge f ∧ (nerve n).δ 2 S = DiscNerveSanity.edge g :=
  (exists_two_simplex_mfldEdge_iff f g).trans
    (DiscNerveSanity.exists_triangle_iff_joined hM hN f g).symm

/-- The empty manifold is a disc union. -/
theorem mfldVertex_empty_mem (E : OrientedMfld n) [IsEmpty E.carrier] :
    (mfldVertex E).1 ∈ (discOp n).obj (op ⦋0⦌) :=
  (mfldVertex_mem_discOp_iff E).2 (isDiscUnion_of_isEmpty E)

/-- The example `ℝⁿ ⊔ ℝⁿ`. -/
theorem mfldVertex_two_mem (n : ℕ) :
    (mfldVertex (euclidean n ⊗ euclidean n)).1 ∈ (discOp n).obj (op ⦋0⦌) :=
  (mfldVertex_mem_discOp_iff_discNerve _).2 (DiscNerveSanity.vertex_euclidean_tensor_mem n)

/-- A family of two discs is a family of discs. -/
theorem vertex_pair_euclidean_mem (n : ℕ) :
    (OperadicNerve.vertex (OperadicNerve.Fam.pair (points n) continuous_comp (euclidean n)
      (euclidean n)) : (mfldOp n).1 _⦋0⦌) ∈ (discOp n).obj (op ⦋0⦌) :=
  (vertex_mem_discOp_iff _).2 fun i => by
    have h := (mfldVertex_mem_discOp_iff (euclidean n)).1 (mfldVertex_euclidean_mem n)
    fin_cases i <;> exact h

/-- A closed manifold of positive dimension is not a disc union. -/
theorem mfldVertex_not_mem_of_compactSpace [NeZero n] (M : OrientedMfld n)
    [CompactSpace M.carrier] [Nonempty M.carrier] :
    (mfldVertex M).1 ∉ (discOp n).obj (op ⦋0⦌) := fun h =>
  DiscNerveSanity.vertex_not_mem_of_compactSpace M ((mfldVertex_mem_discOp_iff_discNerve M).1 h)

/-- The point with the opposite orientation is not a disc. -/
theorem mfldVertex_negPoint_not_mem :
    (mfldVertex DiscNerveSanity.negPoint).1 ∉ (discOp 0).obj (op ⦋0⦌) := fun h =>
  DiscNerveSanity.vertex_negPoint_not_mem ((mfldVertex_mem_discOp_iff_discNerve _).1 h)

/-- A family with a member that is not a disc union is not a family of discs. -/
theorem vertex_pair_negPoint_not_mem :
    (OperadicNerve.vertex (OperadicNerve.Fam.pair (points 0) continuous_comp (euclidean 0)
      DiscNerveSanity.negPoint) : (mfldOp 0).1 _⦋0⦌) ∉ (discOp 0).obj (op ⦋0⦌) := fun h =>
  mfldVertex_negPoint_not_mem
    ((mfldVertex_mem_discOp_iff _).2 ((vertex_mem_discOp_iff _).1 h 1))

/-- The family with no member is a family of discs. -/
theorem vertex_emptyFamily_mem (n : ℕ) :
    (OperadicNerve.vertex (⟨0, Fin.elim0⟩ : OperadicNerve.Fam (points n) continuous_comp) :
      (mfldOp n).1 _⦋0⦌) ∈ (discOp n).obj (op ⦋0⦌) :=
  (vertex_mem_discOp_iff _).2 fun i => i.elim0

/-- The discs have an empty object. -/
theorem exists_empty_mem (n : ℕ) :
    ∃ E : OrientedMfld n, IsEmpty E.carrier ∧ (mfldVertex E).1 ∈ (discOp n).obj (op ⦋0⦌) :=
  have hE : IsEmpty (𝟙_ (OrientedMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
  ⟨_, hE, mfldVertex_empty_mem _⟩

/-- Not every oriented manifold is a disc union. -/
theorem exists_mfldVertex_not_mem :
    ∃ M : OrientedMfld 0, (mfldVertex M).1 ∉ (discOp 0).obj (op ⦋0⦌) :=
  ⟨_, mfldVertex_negPoint_not_mem⟩

/-- The discs, with disjoint union, are symmetric monoidal. -/
theorem discOp_isSymmetricMonoidal : IsSymmetricMonoidal ((discOp n).ι ≫ (mfldOp n).2) :=
  isSymmetricMonoidal_discOp n

/-! ### Framed `E_n`-algebras -/

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} {A : (discOp n : SSet.{1}) ⟶ V}

/-- An algebra sends the empty manifold to a unit. -/
theorem IsFramedEnAlgebra.exists_unit_edge (h : IsFramedEnAlgebra n q A) (E : OrientedMfld n)
    [IsEmpty E.carrier] :
    ∃ e : V _⦋1⦌, q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧
      V.δ 0 e = A.app _ ⟨(mfldVertex E).1, mfldVertex_empty_mem E⟩ := by
  have hm : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (U := points n)
      (hC := continuous_comp) (OperadicNerve.Fam.singleObj (points n) continuous_comp E)) ∈
        (discOp n).obj (op ⦋1⦌) :=
    edge_mem_discOp _ (fun i => i.elim0) fun _ => isDiscUnion_of_isEmpty E
  refine ⟨A.app _ ⟨_, hm⟩, ?_, h.2.2 _ (isCoCartesianEdge_discOp_ofEmpty E hm), ?_⟩
  · have h1 := congrArg (fun φ : (discOp n : SSet.{1}) ⟶ NFin.{1} => φ.app (op ⦋1⦌) ⟨_, hm⟩) h.2.1
    exact h1.trans (OperadicNerve.proj_app_edge_ofEmpty E)
  · refine (SSet.δ_naturality_apply A 0 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_zero_edge _

/-- An algebra sends a disjoint union to a tensor product, so it is fixed on objects by its
value at one disc. -/
theorem IsFramedEnAlgebra.exists_tensor_edge (h : IsFramedEnAlgebra n q A) (M N : OrientedMfld n)
    (hD : OperadicNerve.vertex (OperadicNerve.Fam.pair (points n) continuous_comp M N) ∈
      (discOp n).obj (op ⦋0⦌)) :
    ∃ (hS : (mfldVertex (M ⊗ N)).1 ∈ (discOp n).obj (op ⦋0⦌)) (e : V _⦋1⦌),
      q.app _ e = (NFin.fold 2).edge ∧ IsCoCartesianEdge q e ∧
        V.δ 1 e = A.app _ ⟨_, hD⟩ ∧ V.δ 0 e = A.app _ ⟨(mfldVertex (M ⊗ N)).1, hS⟩ := by
  have hD' := (vertex_mem_discOp_iff _).1 hD
  obtain ⟨he, hcc⟩ := exists_isCoCartesianEdge_discOp_ofPair M N (hD' 0) (hD' 1)
  refine ⟨(mfldVertex_mem_discOp_iff _).2 (isDiscUnion_tensor (hD' 0) (hD' 1)),
    A.app _ ⟨_, he⟩, ?_, h.2.2 _ hcc, ?_, ?_⟩
  · have h1 := congrArg (fun φ : (discOp n : SSet.{1}) ⟶ NFin.{1} => φ.app (op ⦋1⦌) ⟨_, he⟩) h.2.1
    exact h1.trans (OperadicNerve.proj_app_edge_ofPair _ _ _ _ _)
  · refine (SSet.δ_naturality_apply A 1 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_one_edge _
  · refine (SSet.δ_naturality_apply A 0 _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact OperadicNerve.δ_zero_edge _

/-- The object that names an algebra is its value at `ℝⁿ`. -/
theorem IsFramedEnAlgebra.underlying_val (h : IsFramedEnAlgebra n q A) :
    h.underlying.1 = A.app _ ⟨(mfldVertex (euclidean n)).1, mfldVertex_euclidean_mem n⟩ :=
  rfl

/-- The discs are an algebra in themselves. -/
theorem isFramedEnAlgebra_id (n : ℕ) :
    IsFramedEnAlgebra n ((discOp n).ι ≫ (mfldOp n).2) (𝟙 _) :=
  ⟨isSymmetricMonoidal_discOp n, Category.id_comp _, fun _ he => he⟩

/-- The disc is the object that names the algebra of discs. -/
theorem underlying_id (n : ℕ) :
    (isFramedEnAlgebra_id n).underlying.1.1 = (mfldVertex (euclidean n)).1 :=
  rfl

/-- Whatever makes the identity of the discs an algebra, the object that names it is the
disc. -/
theorem underlying_eq_disc (n : ℕ)
    (h : IsFramedEnAlgebra n ((discOp n).ι ≫ (mfldOp n).2) (𝟙 _)) :
    h.underlying.1.1 = (mfldVertex (euclidean n)).1 :=
  rfl

/-- A symmetric monoidal functor carries algebras to algebras. -/
theorem IsFramedEnAlgebra.comp {W : SSet.{1}} {q' : W ⟶ NFin.{1}} {G : V ⟶ W}
    (h : IsFramedEnAlgebra n q A) (hq' : IsSymmetricMonoidal q')
    (hG : IsSymMonFunctor q q' G) : IsFramedEnAlgebra n q' (A ≫ G) :=
  ⟨hq', by rw [Category.assoc, hG.1, h.2.1], fun e he => hG.2 _ (h.2.2 e he)⟩

/-- The terminal algebra. -/
theorem isFramedEnAlgebra_proj (n : ℕ) :
    IsFramedEnAlgebra n (𝟙 NFin.{1}) ((discOp n).ι ≫ (mfldOp n).2) :=
  ⟨isSymmetricMonoidal_id, Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩

/-- A constant map is not an algebra. -/
theorem not_isFramedEnAlgebra_const (n k : ℕ) :
    ¬ IsFramedEnAlgebra n (𝟙 NFin.{1})
      (SSet.const (NFin.pt k) : (discOp n : SSet.{1}) ⟶ NFin.{1}) := by
  intro h
  let D := (discOp n : SSet.{1})
  have key : ∀ v : D _⦋0⦌, NFin.pt.{1} k = (mfldOp n).2.app _ v.1 := fun v =>
    ((const_app_zero (X := D) (NFin.pt k) v).symm.trans
      (congrArg (fun φ : D ⟶ NFin.{1} => φ.app (op ⦋0⦌) v) h.2.1))
  have h1 : NFin.pt.{1} k = NFin.pt 1 := (key ⟨_, mfldVertex_euclidean_mem n⟩).trans
    (OperadicNerve.proj_pt _ _ _)
  let X : MfldFam n := ⟨0, Fin.elim0⟩
  have h0 : NFin.pt.{1} k = NFin.pt 0 :=
    (key ⟨OperadicNerve.vertex X, (vertex_mem_discOp_iff X).2 fun i => i.elim0⟩).trans
      (OperadicNerve.proj_app_vertex X)
  exact absurd (NFin.pt_injective (h1.symm.trans h0)) (by decide)

/-- The algebra "non-empty" in truth values. -/
theorem isFramedEnAlgebra_nonempty (n : ℕ) :
    IsFramedEnAlgebra n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun M : OrientedMfld n => Nonempty M.carrier)
        fun _ _ f h => h.map f.1) :=
  isFramedEnAlgebra_ofInvariant _ _ fun F hF he j hj =>
    exists_nonempty_of_isCoCartesianEdge_discOp F hF he j hj

/-- The algebra "false". -/
theorem isFramedEnAlgebra_false (n : ℕ) :
    IsFramedEnAlgebra n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun _ : OrientedMfld n => False) fun _ _ _ h => h) :=
  isFramedEnAlgebra_ofInvariant _ _ fun _ _ _ _ hj => hj.elim

/-- The invariant "true" is a map over pointed finite sets and no algebra: the unit of truth
values is "false". -/
theorem not_isFramedEnAlgebra_true (n : ℕ) :
    ¬ IsFramedEnAlgebra n PropFam.proj.{1}
      ((discOp n).ι ≫ OperadicNerve.ofInvariant (U := points n) (hC := continuous_comp)
        (fun _ : OrientedMfld n => True) fun _ _ _ h => h) := by
  intro h
  have hE : IsEmpty (𝟙_ (OrientedMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
  have hm : OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (U := points n)
      (hC := continuous_comp)
        (OperadicNerve.Fam.singleObj (points n) continuous_comp (𝟙_ (OrientedMfld n)))) ∈
        (discOp n).obj (op ⦋1⦌) :=
    edge_mem_discOp _ (fun i => i.elim0) fun _ => isDiscUnion_of_isEmpty _
  have h1 := h.2.2 _ (isCoCartesianEdge_discOp_ofEmpty (𝟙_ (OrientedMfld n)) hm)
  have h2 : IsCoCartesianEdge PropFam.proj ((invariantMap (fun _ : OrientedMfld n => True)
      fun _ _ _ h => h).app _ (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (U := points n)
      (hC := continuous_comp)
        (OperadicNerve.Fam.singleObj (points n) continuous_comp (𝟙_ (OrientedMfld n)))))) := h1
  erw [OperadicNerve.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h2
  obtain ⟨i, -⟩ := (h2 (0 : Fin 1)).1 trivial
  exact i.elim0

instance : ConnectedSpace (euclidean n).carrier :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin n)))

/-- The component of a disc. -/
def discComponent (n : ℕ) : ConnectedComponents (euclidean n).carrier :=
  ConnectedComponents.mk (0 : EuclideanSpace ℝ (Fin n))

theorem eq_discComponent (t : ConnectedComponents (euclidean n).carrier) : t = discComponent n :=
  Subsingleton.elim _ _

/-- The algebra of a commutative monoid `A` is called by `A`: its value at a disc is `A`. -/
theorem exists_equiv_underlying_monoid (n : ℕ) (A : Type) [AddCommMonoid A] :
    ∃ T : Type, (isFramedEnAlgebra_monoidMap n A).underlying.1 =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) :=
  ⟨_, monoidMap_app_mfldVertex A (euclidean n),
    ⟨Finsupp.uniqueEquiv (discComponent n)⟩⟩

/-- The two components of two discs. -/
theorem bijective_discComponents_two (n : ℕ) :
    Function.Bijective ![(components n).map (inl (euclidean n) (euclidean n)) (discComponent n),
      (components n).map (inr (euclidean n) (euclidean n)) (discComponent n)] := by
  refine ⟨fun i j h => ?_, fun c => ?_⟩
  · have hc : Continuous (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) :
        (euclidean n ⊗ euclidean n).carrier → Fin 2) :=
      Continuous.sumElim continuous_const continuous_const
    have h' := congrArg hc.connectedComponentsLift h
    have key : ∀ i : Fin 2, hc.connectedComponentsLift
        (![(components n).map (inl (euclidean n) (euclidean n)) (discComponent n),
          (components n).map (inr (euclidean n) (euclidean n)) (discComponent n)] i) = i := by
      intro i
      fin_cases i <;> rfl
    exact (key i).symm.trans (h'.trans (key j))
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases z with x | x
    · exact ⟨0, congrArg (fun t => (components n).map (inl (euclidean n) (euclidean n)) t)
        (eq_discComponent (ConnectedComponents.mk x)).symm⟩
    · exact ⟨1, congrArg (fun t => (components n).map (inr (euclidean n) (euclidean n)) t)
        (eq_discComponent (ConnectedComponents.mk x)).symm⟩

/-- Two discs go to `A × A`. -/
theorem exists_equiv_two_monoid (n : ℕ) (A : Type) [AddCommMonoid A] :
    ∃ T : Type, ((discOp n).ι ≫ monoidMap n A).app _
        ⟨(mfldVertex (euclidean n ⊗ euclidean n)).1, mfldVertex_two_mem n⟩ =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A × A) :=
  ⟨_, monoidMap_app_mfldVertex A _,
    ⟨((Finsupp.domCongr (Equiv.ofBijective _ (bijective_discComponents_two n)).symm).toEquiv.trans
      Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => A)⟩⟩

/-- The pushforward of a function on two points to a point adds the two values. -/
theorem mapDomain_apply_of_bijective_two {X Y A : Type*} [AddCommMonoid A] [Subsingleton Y]
    {a : Fin 2 → X} (ha : Function.Bijective a) (f : X → Y) (c : X →₀ A) (t : Y) :
    Finsupp.mapDomain f c t = c (a 0) + c (a 1) := by
  classical
  have hc : c = Finsupp.single (a 0) (c (a 0)) + Finsupp.single (a 1) (c (a 1)) := by
    refine Finsupp.ext fun x => ?_
    obtain ⟨i, rfl⟩ := ha.2 x
    fin_cases i <;> simp [ha.1.eq_iff]
  conv_lhs => rw [hc]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Subsingleton.elim (f (a 0)) t, Subsingleton.elim (f (a 1)) t,
    Finsupp.single_eq_same, Finsupp.single_eq_same]

/-- An embedding of two discs in a disc goes to the addition. -/
theorem exists_app_edge_eq_add (A : Type) [AddCommMonoid A]
    (g : euclidean n ⊗ euclidean n ⟶ euclidean n) :
    ∃ (e : (ConnectedComponents (euclidean n ⊗ euclidean n).carrier →₀ A) ≃ A × A)
      (e' : (ConnectedComponents (euclidean n).carrier →₀ A) ≃ A)
      (f : (ConnectedComponents (euclidean n ⊗ euclidean n).carrier →₀ A) →
        ConnectedComponents (euclidean n).carrier →₀ A),
      (∀ c, e' (f c) = (e c).1 + (e c).2) ∧
      (monoidMap n A).app _ (mfldEdge g).edge.1 =
        ComposableArrows.mk₁ (TypeProd.single.map (↾f)) := by
  classical
  have ha := bijective_discComponents_two n
  refine ⟨((Finsupp.domCongr (Equiv.ofBijective _ ha).symm).toEquiv.trans
      Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => A),
    Finsupp.uniqueEquiv (discComponent n),
    Finsupp.mapDomain ((components n).map g), fun c => ?_, ?_⟩
  · exact mapDomain_apply_of_bijective_two ha _ c (discComponent n)
  · refine (congrArg ((monoidMap n A).app (op ⦋1⦌)) (val_mfldEdge g)).trans ?_
    refine (congrArg ((nerveMap (TypeProd.free A)).app (op ⦋1⦌))
      (OperadicNerve.toNerve_app_edge (isConstantOnEdges_components n) _)).trans ?_
    refine (nerveMap_app_mk₁ _ _).trans ?_
    refine congrArg ComposableArrows.mk₁ ((congrArg (TypeProd.free A).map
      (?_ : _ = TypeFam.single.map ((components n).map g))).trans
        (TypeProd.free_map_single_map A _))
    refine TypeFam.hom_ext ?_ ?_ <;> rfl

/-! ### Factorization homology -/

variable {F G : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
  (InfinityCat.underlying q : SSet.{1})}

/-- The value on a disc union is that of the algebra. -/
theorem IsFactorizationHomology.app_vertex (h : IsFactorizationHomology n q A F)
    (D : OrientedMfld n) (hD : (mfldVertex D).1 ∈ (discOp n).obj (op ⦋0⦌)) :
    (F.app _ (mfldVertex D)).1 = A.app _ ⟨(mfldVertex D).1, hD⟩ :=
  congrArg (fun φ : ((discOp n).preimage (InfinityCat.underlying (mfldOp n).2).ι : SSet.{1}) ⟶ V =>
    φ.app (op ⦋0⦌) ⟨mfldVertex D, hD⟩) h.2.1

/-- The value on a morphism of discs is that of the algebra. -/
theorem IsFactorizationHomology.app_edge (h : IsFactorizationHomology n q A F)
    (ε : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) _⦋1⦌)
    (hε : ε.1 ∈ (discOp n).obj (op ⦋1⦌)) : (F.app _ ε).1 = A.app _ ⟨ε.1, hε⟩ :=
  congrArg (fun φ : ((discOp n).preimage (InfinityCat.underlying (mfldOp n).2).ι : SSet.{1}) ⟶ V =>
    φ.app (op ⦋1⦌) ⟨ε, hε⟩) h.2.1

/-- The factorization homology of a disc is the object that names the algebra. -/
theorem IsFactorizationHomology.app_euclidean (h : IsFactorizationHomology n q A F) :
    F.app _ (mfldVertex (euclidean n)) = h.1.underlying :=
  Subtype.ext (h.app_vertex (euclidean n) (mfldVertex_euclidean_mem n))

/-- It is unique up to equivalence. -/
theorem IsFactorizationHomology.exists_isInvertibleEdge (hF : IsFactorizationHomology n q A F)
    (hG : IsFactorizationHomology n q A G) (M : OrientedMfld n) :
    ∃ e : Edge (F.app _ (mfldVertex M)) (G.app _ (mfldVertex M)), IsInvertibleEdge e :=
  exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone (mfldVertex M)
    hF.2.1 hG.2.1 (hF.2.2 M) (hG.2.2 M)

/-- The unit algebra has a factorization homology, constant at the one-point set. -/
theorem isFactorizationHomology_unit_example (n : ℕ) :
    IsFactorizationHomology n TypeProd.proj ((discOp n).ι ≫ unitMapMfld n)
      (underlyingMap (unitMapMfld n) (unitMapMfld_comp_proj n)) :=
  isFactorizationHomology_unit n

/-- The algebra "non-empty" has a factorization homology. -/
theorem isFactorizationHomology_nonempty (n : ℕ) :
    IsFactorizationHomology n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun M : OrientedMfld n => Nonempty M.carrier)
        fun _ _ f h => h.map f.1)
      (invariantFunctor
        (fun M : OrientedMfld n => ∃ N, IsDiscUnion N ∧ Nonempty (N ⟶ M) ∧ Nonempty N.carrier)
        fun _ _ g ⟨N, hN, ⟨f⟩, h⟩ => ⟨N, hN, ⟨f ≫ g⟩, h⟩) :=
  (isFactorizationHomology_ofInvariant_iff _ _ _).2
    ⟨isFramedEnAlgebra_nonempty n, fun M => val_invariantFunctor_app _ _ M⟩

/-- With coefficients in "non-empty" a disc is true and an empty manifold false, and every
manifold in which a disc embeds is true. -/
theorem val_of_isFactorizationHomology_nonempty
    {F : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
      (InfinityCat.underlying PropFam.proj.{1} : SSet.{1})}
    (hF : IsFactorizationHomology n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun M : OrientedMfld n => Nonempty M.carrier)
        fun _ _ f h => h.map f.1) F) :
    PropFam.val (F.app _ (mfldVertex (euclidean n))) ∧
      (∀ E : OrientedMfld n, IsEmpty E.carrier → ¬ PropFam.val (F.app _ (mfldVertex E))) ∧
      ∀ M : OrientedMfld n, (euclidean n ⟶ M) → PropFam.val (F.app _ (mfldVertex M)) := by
  have hv := ((isFactorizationHomology_ofInvariant_iff _ _ F).1 hF).2
  have hE : IsDiscUnion (euclidean n) :=
    (mfldVertex_mem_discOp_iff _).1 (mfldVertex_euclidean_mem n)
  have h0 : Nonempty (euclidean n).carrier := ⟨(0 : EuclideanSpace ℝ (Fin n))⟩
  refine ⟨(hv _).2 ⟨_, hE, ⟨𝟙 _⟩, h0⟩, fun E _ hv' => ?_,
    fun M g => (hv M).2 ⟨_, hE, ⟨g⟩, h0⟩⟩
  obtain ⟨N, -, ⟨g⟩, ⟨x⟩⟩ := (hv E).1 hv'
  exact isEmptyElim (g.1 x)

/-- The object that names the algebra "non-empty" is "true", its value at a disc, and not the
value "false" at the empty manifold. -/
theorem val_underlying_nonempty (n : ℕ) :
    PropFam.val (isFramedEnAlgebra_nonempty n).underlying :=
  (isFactorizationHomology_nonempty n).app_euclidean ▸
    (val_of_isFactorizationHomology_nonempty (isFactorizationHomology_nonempty n)).1

/-- The functor "true" agrees with "non-empty" on a disc and is not its factorization
homology. -/
theorem not_isFactorizationHomology_nonempty_true (n : ℕ) :
    ¬ IsFactorizationHomology n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun M : OrientedMfld n => Nonempty M.carrier)
        fun _ _ f h => h.map f.1)
      (invariantFunctor (fun _ : OrientedMfld n => True) fun _ _ _ h => h) := fun h =>
  (val_of_isFactorizationHomology_nonempty h).2.1 (𝟙_ (OrientedMfld n))
    (inferInstanceAs (IsEmpty Empty)) ((val_invariantFunctor_app _ _ _).2 trivial)

/-- With coefficients in "false" a functor is the factorization homology exactly when it is
false everywhere. -/
theorem isFactorizationHomology_false_iff
    (F : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
      (InfinityCat.underlying PropFam.proj.{1} : SSet.{1})) :
    IsFactorizationHomology n PropFam.proj.{1}
        ((discOp n).ι ≫ invariantMap (fun _ : OrientedMfld n => False) fun _ _ _ h => h) F ↔
      ∀ M, ¬ PropFam.val (F.app _ (mfldVertex M)) := by
  rw [isFactorizationHomology_ofInvariant_iff, and_iff_right (isFramedEnAlgebra_false n)]
  exact forall_congr' fun M => ⟨fun h hv => ((h.1 hv).elim fun _ h' => h'.2.2),
    fun h => ⟨fun hv => (h hv).elim, fun ⟨_, _, _, h'⟩ => h'.elim⟩⟩

/-- A functor that is false on every disc union and true on some other manifold is not a left
Kan extension of the algebra "false", though it agrees with it on the discs. -/
theorem not_isFactorizationHomology_false_of_val
    {F : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
      (InfinityCat.underlying PropFam.proj.{1} : SSet.{1})} {M : OrientedMfld n}
    (hM : PropFam.val (F.app _ (mfldVertex M))) :
    ¬ IsFactorizationHomology n PropFam.proj.{1}
      ((discOp n).ι ≫ invariantMap (fun _ : OrientedMfld n => False) fun _ _ _ h => h) F :=
  fun h => (isFactorizationHomology_false_iff F).1 h M hM

/-- The functor "embeds in no disc union" is false on the disc unions and true on the point
with the opposite orientation, so it is not the factorization homology of "false". -/
theorem not_isFactorizationHomology_false_noEmbedding :
    ¬ IsFactorizationHomology 0 PropFam.proj.{1}
      ((discOp 0).ι ≫ OperadicNerve.ofInvariant (U := points 0) (hC := continuous_comp)
        (fun _ : OrientedMfld 0 => False) fun _ _ _ h => h)
      (underlyingMap (OperadicNerve.ofInvariant (U := points 0) (hC := continuous_comp)
        (fun M : OrientedMfld 0 => ∀ D, IsDiscUnion D → IsEmpty (M ⟶ D))
        fun _ _ g h D hD => ⟨fun f => (h D hD).false (g ≫ f)⟩)
        (OperadicNerve.ofInvariant_comp_proj _ _)) := by
  refine not_isFactorizationHomology_false_of_val (M := DiscNerveSanity.negPoint)
    ((val_invariantFunctor_app _ _ _).2 fun D hD => ⟨fun f => ?_⟩)
  obtain ⟨k, ι, -, hc⟩ := hD
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1
    (hc ▸ Set.mem_univ (f.1 (0 : EuclideanSpace ℝ (Fin 0))) :
      f.1 (0 : EuclideanSpace ℝ (Fin 0)) ∈ ⋃ i, Set.range (ι i).1)
  have hj : ∀ (N : OrientedMfld 0) (φ : EuclideanSpace ℝ (Fin 0) → N.carrier)
      (y : EuclideanSpace ℝ (Fin 0)), SmoothMfld.jacobianSign (M := SmoothMfld.euclidean 0)
        (N := N.toSmoothMfld) φ y = 1 := fun N φ y => by
    unfold SmoothMfld.jacobianSign
    exact (congrArg _ (LinearMap.det_eq_one_of_subsingleton
      (M := EuclideanSpace ℝ (Fin 0)) _)).trans sign_one
  have e1 : D.orientation.sign (f.1 (0 : EuclideanSpace ℝ (Fin 0))) = (-1 : SignType) :=
    (f.2 (0 : EuclideanSpace ℝ (Fin 0))).trans
      ((congrArg ((-1 : SignType) * ·) (hj D _ _)).trans (mul_one _))
  have e2 : D.orientation.sign ((ι i).1 x) = (1 : SignType) :=
    ((ι i).2 x).trans ((congrArg ((1 : SignType) * ·) (hj D _ _)).trans (mul_one _))
  exact absurd (e1.symm.trans ((congrArg D.orientation.sign hx.symm).trans e2)) (by decide)

/-- A map that is not an algebra has no factorization homology. -/
theorem not_isFactorizationHomology_const (n k : ℕ)
    (F : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
      (InfinityCat.underlying (𝟙 NFin.{1}) : SSet.{1})) :
    ¬ IsFactorizationHomology n (𝟙 NFin.{1})
      (SSet.const (NFin.pt k) : (discOp n : SSet.{1}) ⟶ NFin.{1}) F :=
  fun h => not_isFramedEnAlgebra_const n k h.1

end

end OrientedMfld
