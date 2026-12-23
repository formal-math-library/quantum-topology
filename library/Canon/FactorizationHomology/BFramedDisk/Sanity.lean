import Canon.FactorizationHomology.BFramedDisk
import Canon.Lemmas.FactorizationHomology.BFramedLine
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNervePair
import Canon.Lemmas.Manifold.TotalSpaceHomeomorph

/-!
# Tests for manifolds and disks with a tangential structure

* `BFrMfld`: `ℝ^n` with any map to `B` and any constant frame; over an empty base only empty
  manifolds; over a point a framing is a trivialisation of the tangent bundle, both ways.
* Morphisms: the paths of framings see the path components of `B` and the sign of the
  differential in dimension one, and allow an embedding that does not keep the framing.
* `mfldOp`: its vertices are all families, its edges carry the morphisms, its 2-simplices see
  the paths in the spaces of morphisms, and it is symmetric monoidal with disjoint union.
* `diskOp`: it contains the empty family, the empty manifold, `ℝ^n` with every framing, sums
  of these and all edges between members; it does not contain the punctured space; it is
  symmetric monoidal.
* `framedDiskOp`: all framed copies of `ℝ^n` are members and are isomorphic, two of them embed
  disjointly in one in dimension one, and the punctured space is not a member.
-/

noncomputable section

namespace FactorizationHomology.BFrMfld

open CategoryTheory Bundle Manifold Topology Simplicial Opposite Set
open InfinityCat
open scoped ContDiff NNReal

variable {n : ℕ} {B : Type} [TopologicalSpace B]

/-! ### Framed manifolds -/

/-- Euclidean space carries every map to `B` with every constant frame. -/
theorem exists_framing (f : C(EuclideanSpace ℝ (Fin n), B))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (line f A).toSmoothMfld = SmoothMfld.euclidean n ∧ (line f A).framing.toContinuousMap = f ∧
      ∀ (x w : EuclideanSpace ℝ (Fin n)), (line f A).framing.triv x (w, 0) = A w :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- The map of a framed manifold to `B` need not be constant. -/
theorem exists_framing_injective :
    ∃ M : BFrMfld 1 (Bundle.Trivial (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
      Function.Injective M.framing.toContinuousMap ∧
        ∃ x y : M.carrier, M.framing.toContinuousMap x ≠ M.framing.toContinuousMap y := by
  refine ⟨line (ContinuousMap.id _) (ContinuousLinearEquiv.refl ℝ _), Function.injective_id,
    (0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single 0 1, fun h => ?_⟩
  have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
    (show (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 from h)
  simp at h'

/-- Over the empty space only empty manifolds are framed. -/
theorem isEmpty_of_isEmpty_base {E : B → Type} [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsEmpty B] (M : BFrMfld n E) : IsEmpty M.carrier :=
  ⟨fun x => isEmptyElim (M.framing.toContinuousMap x)⟩

/-- A framing over a point trivialises the tangent bundle. -/
theorem exists_trivialisation
    (M : BFrMfld n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) :
    ∃ e : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier ≃ₜ
        M.carrier × EuclideanSpace ℝ (Fin n),
      ∀ x, ∃ L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ v, e ⟨x, v⟩ = (x, L v) :=
  ⟨((prodTrivialHomeomorph (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M.carrier → Type _) _
        (EuclideanSpace.subsingleton_fin_sub le_rfl)).symm.trans
      (M.framing.isHomeomorph_triv.homeomorph _)).trans
      (pullbackTrivialHomeomorph (EuclideanSpace ℝ (Fin n)) M.framing.toContinuousMap
        M.framing.toContinuousMap.continuous),
    fun x => ⟨tanEquiv M x, fun _ => rfl⟩⟩

/-- A trivialisation of the tangent bundle is a framing over a point. -/
theorem exists_framing_of_trivialisation (M : SmoothMfld n)
    (L : ∀ x : M.carrier,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hc : Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier =>
      L v.proj v.2) :
    ∃ θ, ∀ v, ((⟨M, θ⟩ : BFrMfld n
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))).lift v).2 = L v.proj v.2 :=
  ⟨framingOfLift M (ContinuousMap.const _ PUnit.unit) L
    (continuous_trivial_mk continuous_const hc), fun _ => rfl⟩

/-! ### Morphisms -/

/-- The embedding and the value of the path depend continuously on a morphism. -/
theorem continuous_eval_hom {E : B → Type} [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (M N : BFrMfld n E) (x : M.carrier) (t : ℝ≥0)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    (Continuous fun f : M ⟶ N => f.emb x) ∧ (Continuous fun f : M ⟶ N => f.length x) ∧
      Continuous fun f : M ⟶ N => f.path (t, v) :=
  ⟨(FiberBundle.continuous_proj _ _).comp ((continuous_eval_const
      (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier)).comp
        (continuous_data M N).fst),
    (continuous_eval_const x).comp (continuous_data M N).snd.fst,
    (continuous_eval_const (t, v)).comp (continuous_data M N).snd.snd⟩

/-- The lengths of composed paths add, and the embeddings are composed. -/
theorem comp_emb_length {E : B → Type} [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    {M N P : BFrMfld n E} (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g).emb x = g.emb (f.emb x) ∧ (f ≫ g).length x = f.length x + g.length (f.emb x) :=
  ⟨rfl, rfl⟩

/-- A morphism between two constant framings joins their points of `B` by a path. -/
theorem joined_of_hom {b b' : B}
    {A A' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (f : pointLine b A ⟶ pointLine b' A') : Joined b b' := by
  let x : EuclideanSpace ℝ (Fin n) := 0
  let v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := ⟨x, 0⟩
  refine ⟨{ toFun := fun s => (f.path (Real.toNNReal (s : ℝ) * f.length x, v)).proj
            continuous_toFun := (FiberBundle.continuous_proj _ _).comp (f.path.continuous.comp
              (((continuous_real_toNNReal.comp continuous_subtype_val).mul continuous_const).prodMk
                continuous_const))
            source' := ?_
            target' := ?_ }⟩
  · simp only [Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul, f.path_zero]
    rfl
  · simp only [Set.Icc.coe_one, Real.toNNReal_one, one_mul]
    rw [f.path_of_le _ v le_rfl]
    rfl

/-- Between constant framings with one frame there are morphisms exactly along paths of `B`. -/
theorem nonempty_hom_pointLine_iff (b b' : B)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Nonempty (pointLine b A ⟶ pointLine b' A) ↔ Joined b b' :=
  ⟨fun ⟨f⟩ => joined_of_hom f, fun ⟨γ⟩ => ⟨constHom A γ⟩⟩

/-- The two framings over the two points of a discrete space have no morphism between them. -/
theorem isEmpty_hom_bool (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEmpty (pointLine true A ⟶ pointLine false A) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨γ⟩ := joined_of_hom f
  have h := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [γ.source, γ.target] at h
  exact Bool.noConfusion h

/-- The reflection of the line is not the embedding of a morphism of a framing to itself: a
path of isomorphisms cannot change its sign. -/
theorem emb_ne_neg (f : pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin 1))) ⟶ pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) :
    f.emb ≠ SmoothMfld.linearHom (ContinuousLinearEquiv.neg ℝ) := by
  intro h
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) := ⟨0, e⟩
  let g : ℝ≥0 → ℝ := fun t => (show EuclideanSpace ℝ (Fin 1) from (f.path (t, v)).2) 0
  have hg : Continuous g :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (((Bundle.Trivial.homeomorphProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))).continuous.comp
        (f.path.continuous.comp (continuous_id.prodMk continuous_const))).snd)
  have h0 : g 0 = 1 := by
    change (show EuclideanSpace ℝ (Fin 1) from (f.path (0, v)).2) 0 = 1
    rw [f.path_zero]
    change e 0 = 1
    simp [e]
  have h1 : g (f.length (0 : EuclideanSpace ℝ (Fin 1))) = -1 := by
    simp only [g]
    rw [f.path_of_le _ v le_rfl, h]
    change (show EuclideanSpace ℝ (Fin 1) from
      ((pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))).lift
        (tangentMap _ _ (ContinuousLinearEquiv.neg ℝ) v)).2) 0 = -1
    rw [SmoothMfld.tangentMap_eq_fderiv, lift_line, ContinuousLinearEquiv.fderiv]
    simp [v, e]
  obtain ⟨t, ht⟩ := intermediate_value_univ (f.length (0 : EuclideanSpace ℝ (Fin 1))) 0 hg
    (show (0 : ℝ) ∈ Icc _ _ by rw [h1, h0]; norm_num)
  obtain ⟨b, L, hL⟩ := f.isFibrewiseIso t (0 : EuclideanSpace ℝ (Fin 1))
  have hz : (show EuclideanSpace ℝ (Fin 1) from L e) = 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    have := congrArg (fun p : TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) =>
        (show EuclideanSpace ℝ (Fin 1) from p.2) 0) (hL e)
    exact this.symm.trans ht
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (show e = 0 from L.map_eq_zero_iff.1 hz)
  simp [e] at this

/-- The embedding of the line onto a half line does not keep the framing and is the embedding
of a morphism all the same. -/
theorem exists_hom_halfLine (b : B) (σ : ℝ) (hσ : σ * σ = 1) :
    ∃ f : pointLine b (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) ⟶
        pointLine b (ContinuousLinearEquiv.refl ℝ _),
      f.emb = SmoothMfld.halfLine σ hσ :=
  ⟨halfLineHom b σ hσ, rfl⟩

/-! ### The ∞-category of manifolds -/

section

variable {E : B → Type} [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The vertices are the finite families of framed manifolds. -/
theorem exists_vertex_mfldOp (k : ℕ) (M : Fin k → BFrMfld n E) :
    ∃ S : (mfldOp n E).1 _⦋0⦌, OperadicNerve.family S = ⟨k, M⟩ :=
  ⟨OperadicNerve.vertex (U := points n E) (hC := continuous_comp) ⟨k, M⟩, rfl⟩

/-- A manifold is an object over `⟨1⟩`. -/
theorem proj_pt_mfldOp (M : BFrMfld n E) :
    (mfldOp n E).2.app _ (OperadicNerve.pt (points n E) continuous_comp M) = NFin.pt 1 :=
  OperadicNerve.proj_pt _ _ M

/-- The morphism of one-member families of a morphism. -/
def familyHom {M N : BFrMfld n E} (f : M ⟶ N) :
    OperadicNerve.Fam.singleObj (points n E) continuous_comp M ⟶
      OperadicNerve.Fam.singleObj (points n E) continuous_comp N :=
  OperadicNerve.Fam.Hom.ofIndexed id (fun _ => f) (fun _ => injective_points_map f)
    fun i i' h => absurd (Subsingleton.elim (α := Fin 1) i i') h.ne

/-- A morphism is an edge between the two manifolds over the identity of `⟨1⟩`, and different
morphisms give different edges. -/
theorem edge_familyHom {M N : BFrMfld n E} (f : M ⟶ N) :
    (mfldOp n E).1.δ 1 (OperadicNerve.edge (familyHom f)) = OperadicNerve.pt _ _ M ∧
      (mfldOp n E).1.δ 0 (OperadicNerve.edge (familyHom f)) = OperadicNerve.pt _ _ N ∧
      (mfldOp n E).2.app _ (OperadicNerve.edge (familyHom f)) =
        ComposableArrows.mk₁ (X₀ := FinPtd.of 1) (X₁ := FinPtd.of 1) some :=
  ⟨OperadicNerve.δ_one_edge _, OperadicNerve.δ_zero_edge _, OperadicNerve.proj_app_edge _⟩

/-- Different morphisms are different edges. -/
theorem edge_familyHom_injective {M N : BFrMfld n E} :
    Function.Injective fun f : M ⟶ N => OperadicNerve.edge (familyHom f) := fun f g h => by
  have h' := congrFun (congrArg Subtype.val (OperadicNerve.edge_injective h)) (0 : Fin 1)
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2

/-- Two morphisms are homotopic edges exactly when a path joins them in the space of
morphisms. -/
theorem exists_two_simplex_iff_joined {M N : BFrMfld n E} (f g : M ⟶ N) :
    (∃ σ : (mfldOp n E).1 _⦋2⦌, (mfldOp n E).1.δ 0 σ = OperadicNerve.edge (𝟙 (OperadicNerve.Fam.singleObj (points n E) continuous_comp N)) ∧
        (mfldOp n E).1.δ 1 σ = OperadicNerve.edge (familyHom f) ∧
        (mfldOp n E).1.δ 2 σ = OperadicNerve.edge (familyHom g)) ↔ Joined f g := by
  refine (CoherentNerve.exists_two_simplex_iff (familyHom f) (familyHom g)).trans ⟨?_, ?_⟩
  · rintro ⟨e, h1, h0⟩
    rw [OperadicNerve.Fam.homEquiv'_eq] at h1 h0
    let γ := TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv
      (X := TopCat.of (OperadicNerve.Fam.singleObj (points n E) continuous_comp M ⟶
        OperadicNerve.Fam.singleObj (points n E) continuous_comp N)) ⟨e, h1, h0⟩)
    have hidx : ∀ t, OperadicNerve.Fam.Hom.index (γ t) 0 = some 0 := fun t => by
      refine (congrFun (((OperadicNerve.Fam.isLocallyConstant_hom_index _ _).comp_continuous
        γ.continuous).apply_eq_of_preconnectedSpace t 0) 0).trans ?_
      exact congrArg (fun F => OperadicNerve.Fam.Hom.index F 0) γ.source
    have hex : ∀ t, ∃ h : M ⟶ N, (γ t).1 0 = Sum.inr ⟨0, h⟩ := fun t => by
      rcases hc : (γ t).1 0 with c | ⟨j, h⟩
      · have := hidx t
        simp [OperadicNerve.Fam.Hom.index, hc] at this
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨h, rfl⟩
    choose h hh using hex
    have hi : IsEmbedding fun k : M ⟶ N =>
        (Sum.inr ⟨0, k⟩ : OperadicNerve.Fam.Component
          (OperadicNerve.Fam.singleObj (points n E) continuous_comp M)
          (OperadicNerve.Fam.singleObj (points n E) continuous_comp N) 0) :=
      IsEmbedding.inr.comp (IsEmbedding.sigmaMk (σ := fun _ : Fin 1 => (M ⟶ N)) (i := 0))
    refine ⟨⟨⟨h, hi.continuous_iff.2 ?_⟩, hi.injective ?_, hi.injective ?_⟩⟩
    · exact ((continuous_apply (0 : Fin 1)).comp
        (continuous_subtype_val.comp γ.continuous)).congr hh
    · exact (hh 0).symm.trans (congrArg (fun F => F.1 (0 : Fin 1)) γ.source)
    · exact (hh 1).symm.trans (congrArg (fun F => F.1 (0 : Fin 1)) γ.target)
  · rintro ⟨γ⟩
    have hc : Continuous (familyHom (M := M) (N := N)) :=
      OperadicNerve.Fam.Hom.continuous_ofIndexed
        (X := OperadicNerve.Fam.singleObj (points n E) continuous_comp M)
        (Y := OperadicNerve.Fam.singleObj (points n E) continuous_comp N) id
        (fun (k : M ⟶ N) _ => k) (fun k _ => injective_points_map k)
        (fun _ i i' h => absurd (Subsingleton.elim (α := Fin 1) i i') h.ne)
        fun _ => continuous_id
    let δ := γ.map hc
    exact ⟨OperadicNerve.Fam.pathEdge δ, OperadicNerve.Fam.δ_one_pathEdge δ,
      OperadicNerve.Fam.δ_zero_pathEdge δ⟩

/-- Two copies of a manifold with a point cannot both be sent by the identity to the one
member of a family: their images would meet. -/
theorem not_exists_overlapping (M : BFrMfld n E) (h : Nonempty M.carrier) :
    ¬ ∃ F : OperadicNerve.Fam.pair (points n E) continuous_comp M M ⟶
        OperadicNerve.Fam.singleObj (points n E) continuous_comp M,
      F.1 (0 : Fin 2) = Sum.inr ⟨(0 : Fin 1), 𝟙 M⟩ ∧
        F.1 (1 : Fin 2) = Sum.inr ⟨(0 : Fin 1), 𝟙 M⟩ := by
  rintro ⟨F, h₀, h₁⟩
  obtain ⟨x⟩ := h
  exact (Set.disjoint_left.1 (F.2.2 (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) (𝟙 M) (𝟙 M)
    (by decide : (0 : Fin 2) ≠ 1) h₀ h₁)) ⟨x, rfl⟩ ⟨x, rfl⟩

/-- With disjoint union the framed manifolds are symmetric monoidal. -/
theorem isSymmetricMonoidal_mfld : IsSymmetricMonoidal (mfldOp n E).2 :=
  isSymmetricMonoidal_mfldOp n E

/-- The two inclusions in a disjoint union are a coCartesian edge from the pair: disjoint union
is the tensor product. -/
theorem isCoCartesianEdge_inclusions (M N : BFrMfld n E) :
    IsCoCartesianEdge (mfldOp n E).2
      (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofPair (U := points n E)
        (hC := continuous_comp) (inl M N) (inr M N) (isBinaryDisjointUnion M N).1.1
        (isBinaryDisjointUnion M N).1.2 (isBinaryDisjointUnion M N).2.1)) :=
  OperadicNerve.isCoCartesianEdge_edge_ofPair (isBinaryDisjointUnion M N)

/-- The two inclusions in a disjoint union of manifolds with points are not homotopic. -/
theorem not_joined_inl_inr (M : BFrMfld n E) (x : M.carrier) :
    ¬ Joined (inl M M) (inr M M) := by
  rintro ⟨γ⟩
  have hc : Continuous fun t => Sum.elim (fun _ : M.carrier => true) (fun _ : M.carrier => false)
      ((γ t).emb x) :=
    (continuous_const.sumElim continuous_const).comp
      ((continuous_eval_hom M (sum M M) x 0 ⟨x, 0⟩).1.comp γ.continuous)
  have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [γ.source, γ.target] at h
  exact Bool.noConfusion h

/-! ### The ∞-category of disks -/

/-- A vertex is a family of disks when each member is a disjoint union of copies of `ℝ^n`. -/
theorem mem_diskOp_vertex_iff (S : (mfldOp n E).1 _⦋0⦌) :
    S ∈ (diskSubcomplex n E).obj (op ⦋0⦌) ↔ ∀ i, IsDiskUnion ((OperadicNerve.family S).2 i) :=
  vertex_mem_fullSubcomplex_iff S

/-- The vertex of a union of disks is a member. -/
theorem pt_mem_diskOp {M : BFrMfld n E} (h : IsDiskUnion M) :
    OperadicNerve.pt (points n E) continuous_comp M ∈ (diskSubcomplex n E).obj (op ⦋0⦌) :=
  (mem_diskOp_vertex_iff _).2 fun _ => h

/-- The empty manifold is a disk. -/
theorem pt_empty_mem_diskOp :
    OperadicNerve.pt (points n E) continuous_comp (empty n E) ∈ (diskSubcomplex n E).obj (op ⦋0⦌) :=
  have := isEmpty_empty (n := n) (E := E)
  pt_mem_diskOp (isDiskUnion_of_isEmpty _)

/-- A manifold without points is a disk, being the disjoint union of no copy of `ℝ^n`. -/
theorem pt_mem_diskOp_of_isEmpty (M : BFrMfld n E) (h : IsEmpty M.carrier) :
    OperadicNerve.pt (points n E) continuous_comp M ∈ (diskSubcomplex n E).obj (op ⦋0⦌) :=
  pt_mem_diskOp (isDiskUnion_of_isEmpty M)

/-- The empty family is a family of disks. -/
theorem empty_family_mem_diskOp :
    OperadicNerve.vertex (OperadicNerve.Fam.empty (points n E) continuous_comp) ∈
      (diskSubcomplex n E).obj (op ⦋0⦌) :=
  (mem_diskOp_vertex_iff _).2 fun i => i.elim0

/-- Every morphism of families of disks is an edge of the disks. -/
theorem edge_mem_diskOp {X Y : OperadicNerve.Fam (points n E) continuous_comp} (F : X ⟶ Y)
    (hX : ∀ i, IsDiskUnion (X.2 i)) (hY : ∀ i, IsDiskUnion (Y.2 i)) :
    OperadicNerve.edge F ∈ (diskSubcomplex n E).obj (op ⦋1⦌) := by
  have key : ∀ Z, Z = X ∨ Z = Y → ∀ i, IsDiskUnion (Z.2 i) := by
    rintro Z (rfl | rfl)
    · exact hX
    · exact hY
  exact (mem_fullSubcomplex_iff _).2 fun v => key _ (OperadicNerve.family_map_edge F v)

/-- With disjoint union the disks are symmetric monoidal. -/
theorem isSymmetricMonoidal_disk : IsSymmetricMonoidal (diskOp n E).2 :=
  isSymmetricMonoidal_diskOp n E

end

/-- Euclidean space is one copy of itself. -/
theorem isDiskUnion_line (f : C(EuclideanSpace ℝ (Fin n), B))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : IsDiskUnion (line f A) :=
  ⟨1, fun _ => 𝟙 (SmoothMfld.euclidean n),
    fun a b h => absurd (Subsingleton.elim a b) h,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, x, rfl⟩⟩

/-- Euclidean space with any framing is a disk. -/
theorem pt_line_mem_diskOp (f : C(EuclideanSpace ℝ (Fin n), B))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    OperadicNerve.pt _ continuous_comp (line f A) ∈
      (diskSubcomplex n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).obj (op ⦋0⦌) :=
  pt_mem_diskOp (isDiskUnion_line f A)

/-- Two copies, each with a framing of its own, are disks. -/
theorem pt_sum_mem_diskOp (f g : C(EuclideanSpace ℝ (Fin n), B))
    (A A' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    OperadicNerve.pt _ continuous_comp (sum (line f A) (line g A')) ∈
      (diskSubcomplex n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).obj (op ⦋0⦌) :=
  pt_mem_diskOp (isDiskUnion_sum (isDiskUnion_line f A) (isDiskUnion_line g A'))

/-- From dimension two on the punctured space is not a disk, although it is an object. -/
theorem pt_punctured_notMem_diskOp (b : B) (hn : 2 ≤ n) :
    OperadicNerve.pt _ continuous_comp (puncturedLine b n) ∉
      (diskSubcomplex n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).obj (op ⦋0⦌) := fun h =>
  SmoothMfld.not_exists_disjoint_cover_punctured hn
    ((mem_diskOp_vertex_iff _).1 h (0 : Fin 1))

/-- So the disks are not all the manifolds. -/
theorem diskOp_ne_top (b : B) (hn : 2 ≤ n) :
    diskSubcomplex n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := fun h =>
  pt_punctured_notMem_diskOp b hn (by rw [h]; trivial)

/-- A translation is homotopic to the identity. -/
theorem joined_id_translateHom (b : B)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) : Joined (𝟙 (pointLine b A)) (translateHom b A c) := by
  have h0 : translateHom b A 0 = 𝟙 _ :=
    Hom.ext (SmoothMfld.hom_ext fun x => add_zero x) rfl rfl
  refine ⟨⟨⟨fun t => translateHom b A ((t : ℝ) • c), (continuous_translateHom b A).comp
    (continuous_subtype_val.smul continuous_const)⟩, ?_, ?_⟩⟩
  · simp [h0]
  · simp

/-! ### Framed disks -/

/-- The two half lines with their homotopies of framings. -/
def halfLines : OperadicNerve.Fam.pair (points 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))) continuous_comp
      (pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ _))
      (pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) ⟶
    OperadicNerve.Fam.singleObj _ _ (pointLine PUnit.unit (ContinuousLinearEquiv.refl ℝ _)) :=
  OperadicNerve.Fam.Hom.ofPair (halfLineHom PUnit.unit 1 (by norm_num))
    (halfLineHom PUnit.unit (-1) (by norm_num)) (injective_points_map _) (injective_points_map _)
    SmoothMfld.disjoint_range_halfLine

/-- Euclidean space with any frame is a framed disk, whatever the sign of the frame. -/
theorem exists_pt_framedDiskOp (f : C(EuclideanSpace ℝ (Fin n), PUnit.{1}))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ S : (framedDiskOp n).1 _⦋0⦌, S.1 = OperadicNerve.pt
      (points n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) continuous_comp
        (line f A) :=
  ⟨⟨_, pt_line_mem_diskOp f A⟩, rfl⟩

/-- The empty manifold is a framed disk. -/
theorem exists_pt_empty_framedDiskOp :
    ∃ S : (framedDiskOp n).1 _⦋0⦌, S.1 = OperadicNerve.pt _ continuous_comp
        (empty n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) :=
  ⟨⟨_, pt_empty_mem_diskOp⟩, rfl⟩

/-- Two framed copies of `ℝ^n`, with their own frames, make a framed disk. -/
theorem exists_pt_sum_framedDiskOp
    (A A' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ S : (framedDiskOp n).1 _⦋0⦌, S.1 = OperadicNerve.pt _ continuous_comp
        (sum (pointLine PUnit.unit A) (pointLine PUnit.unit A')) :=
  ⟨⟨_, pt_sum_mem_diskOp _ _ A A'⟩, rfl⟩

/-- A framed manifold without points is a framed disk. -/
theorem exists_pt_framedDiskOp_of_isEmpty
    (M : BFrMfld n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) (h : IsEmpty M.carrier) :
    ∃ S : (framedDiskOp n).1 _⦋0⦌, S.1 = OperadicNerve.pt
      (points n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) continuous_comp M :=
  ⟨⟨_, pt_mem_diskOp_of_isEmpty M h⟩, rfl⟩

/-- The empty manifold is the unit of the framed disks: a framed disk over `⟨1⟩` that has only
one edge to itself over each map of `⟨1⟩` to itself. -/
theorem exists_rigid_vertex_framedDiskOp (n : ℕ) :
    ∃ S : (framedDiskOp n).1 _⦋0⦌, (framedDiskOp n).2.app _ S = NFin.pt 1 ∧
      ∀ e e' : (framedDiskOp n).1 _⦋1⦌,
        (framedDiskOp n).1.δ 1 e = S → (framedDiskOp n).1.δ 0 e = S →
        (framedDiskOp n).1.δ 1 e' = S → (framedDiskOp n).1.δ 0 e' = S →
        (framedDiskOp n).2.app _ e = (framedDiskOp n).2.app _ e' → e = e' := by
  refine ⟨⟨_, pt_empty_mem_diskOp⟩, OperadicNerve.proj_pt _ _ _, fun e e' h1 h0 h1' h0' hp => ?_⟩
  have hend : ∀ c : (framedDiskOp n).1 _⦋1⦌,
      (framedDiskOp n).1.δ 1 c = ⟨_, pt_empty_mem_diskOp⟩ →
      (framedDiskOp n).1.δ 0 c = ⟨_, pt_empty_mem_diskOp⟩ →
      ∃ F : OperadicNerve.Fam.singleObj (points n (Bundle.Trivial PUnit.{1}
          (EuclideanSpace ℝ (Fin n)))) continuous_comp (empty n _) ⟶
          OperadicNerve.Fam.singleObj _ _ (empty n _), c.1 = OperadicNerve.edge F := by
    intro c hc1 hc0
    obtain ⟨X, Y, F, hF⟩ := OperadicNerve.exists_edge_eq c.1
    obtain rfl : X = _ := OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge F).symm.trans
      ((congrArg _ hF.symm).trans ((congrArg Subtype.val hc1).trans (OperadicNerve.pt_eq_vertex _))))
    obtain rfl : Y = _ := OperadicNerve.vertex_injective ((OperadicNerve.δ_zero_edge F).symm.trans
      ((congrArg _ hF.symm).trans ((congrArg Subtype.val hc0).trans (OperadicNerve.pt_eq_vertex _))))
    exact ⟨F, hF⟩
  obtain ⟨F, hF⟩ := hend e h1 h0
  obtain ⟨G, hG⟩ := hend e' h1' h0'
  refine Subtype.ext (hF.trans (.trans ?_ hG.symm))
  change (mfldOp n _).2.app _ e.1 = (mfldOp n _).2.app _ e'.1 at hp
  rw [hF, hG] at hp
  replace hp := (OperadicNerve.proj_app_edge F).symm.trans (hp.trans (OperadicNerve.proj_app_edge G))
  have hs := congrArg
    (fun a : ComposableArrows FinPtd.{1} 1 =>
      (⟨a.obj 0, a.obj 1, a.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
        Σ A B : FinPtd.{1}, A ⟶ B)) hp
  have hm : OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G :=
    CoherentNerve.hom_eq_of_sigma_mk_eq hs
  have hi := congrFun hm (0 : Fin 1)
  have := isEmpty_empty (n := n) (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))
  refine congrArg OperadicNerve.edge (Subtype.ext (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  unfold OperadicNerve.Fam.Hom.index at hi
  rcases hFi : F.1 0 with c | ⟨j, f⟩ <;> rcases hGi : G.1 0 with c' | ⟨j', g⟩
  · rfl
  · simp [hFi, hGi] at hi
  · simp [hFi, hGi] at hi
  · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : f = g := Hom.ext (SmoothMfld.hom_ext fun x => isEmptyElim x)
      (ContinuousMap.ext fun x => isEmptyElim x)
      (ContinuousMap.ext fun x => isEmptyElim x.2.proj)
    rfl

/-- Copies with constant frames are all isomorphic. -/
theorem nonempty_iso_pointLine (b : B)
    (A A' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Nonempty (pointLine b A ≅ pointLine b A') := by
  have key : ∀ C C' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ v,
      (pointLine b C').lift (tangent (SmoothMfld.linearHom (C.trans C'.symm)) v) =
        (pointLine b C).lift v := by
    intro C C' v
    change (pointLine b C').lift (tangentMap _ _ (C.trans C'.symm) v) = _
    rw [SmoothMfld.tangentMap_eq_fderiv, lift_line, lift_line, ContinuousLinearEquiv.fderiv]
    exact congrArg (TotalSpace.mk b) (C'.apply_symm_apply _)
  have inverse : ∀ C C' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      CategoryStruct.comp (obj := BFrMfld n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))))
          (X := pointLine b C) (Y := pointLine b C') (Z := pointLine b C)
          (strictHom (SmoothMfld.linearHom (C.trans C'.symm)) (key C C'))
          (strictHom (SmoothMfld.linearHom (C'.trans C.symm)) (key C' C)) =
        𝟙 (pointLine b C) := by
    intro C C'
    refine Hom.ext (SmoothMfld.hom_ext fun x => ?_) (ContinuousMap.ext fun x => ?_)
      (ContinuousMap.ext fun ⟨t, v⟩ => ?_)
    · change C.symm (C' (C'.symm (C x))) = x
      simp
    · exact strictHom_comp_length _ _ _ x
    · refine (strictHom_comp_path _ _ _ t v).trans ?_
      exact key C C' v
  exact ⟨⟨_, _, inverse A A', inverse A' A⟩⟩

/-- Two framed lines embed disjointly in one: an edge of the framed disks over `⟨2⟩ → ⟨1⟩`. -/
theorem exists_halfLines_framedDiskOp :
    ∃ e : (framedDiskOp 1).1 _⦋1⦌, e.1 = OperadicNerve.edge halfLines ∧
      (framedDiskOp 1).2.app _ e = (NFin.fold 2).edge :=
  have h : OperadicNerve.edge halfLines ∈ (diskSubcomplex 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))).obj (op ⦋1⦌) :=
    edge_mem_diskOp halfLines (fun i => match i with
      | 0 => isDiskUnion_line _ _
      | 1 => isDiskUnion_line _ _) fun _ => isDiskUnion_line _ _
  ⟨⟨_, h⟩, rfl, OperadicNerve.proj_app_edge_ofPair _ _ _ _ _⟩

/-- The punctured plane with its framing from the plane is not a framed disk. -/
theorem not_exists_pt_punctured_framedDiskOp :
    ¬ ∃ S : (framedDiskOp 2).1 _⦋0⦌, S.1 = OperadicNerve.pt
      (points 2 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))) continuous_comp
        (puncturedLine PUnit.unit 2) :=
  fun ⟨S, hS⟩ => pt_punctured_notMem_diskOp PUnit.unit le_rfl (hS ▸ S.2)

/-- With disjoint union the framed disks are symmetric monoidal. -/
theorem isSymmetricMonoidal_framedDiskOp :
    IsSymmetricMonoidal (framedDiskOp n).2 :=
  isSymmetricMonoidal_diskOp n _

end FactorizationHomology.BFrMfld

end
