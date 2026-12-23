import Canon.FactorizationHomology.CubeFamilies
import Canon.FactorizationHomology.FramedOperad.Sanity
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FactorizationHomology.CubeFamiliesFold
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.FurtherNotions.LittleCubes.EnvelopeObjects
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Tests for the families of disjoint unions of cubes

Their objects, an embedding of a cube in a cube that is left out, their underlying ∞-category,
the structure map, the empty union of cubes as the unit of the disjoint union, and disjoint
union as the tensor product: the folds and the discards have coCartesian edges, and edges that
are not coCartesian.  The pair `cubeEnvelope n` is a symmetric monoidal ∞-category, its
underlying ∞-category is that of unions of cubes, and it is compared with the little cubes
operad: a family is an object with an active map, and its morphisms are those of little cubes, so
that the envelope as it is constructed from the little cubes is equivalent to it.
-/

namespace FactorizationHomology

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat Topology
open scoped unitInterval

variable {n : ℕ}

/-- Two unions of cubes form an object. -/
theorem vertex_two_mem_cubeFamilies (k l : ℕ) :
    FrOp.vertex (FrFam.of.{w} fun i : Fin 2 => (Sum.inl (![k, l] i) : Piece n)) ∈
      (cubeFamilies.{w} n).obj (op ⦋0⦌) :=
  (vertex_mem_cubeFamilies_iff _).2 fun _ => ⟨_, rfl⟩

/-- A framed manifold is not an object. -/
theorem vertex_inr_notMem_cubeFamilies (G : FramedManifold n) :
    FrOp.vertex (FrFam.single.{w} (Sum.inr G : Piece n)) ∉ (cubeFamilies.{w} n).obj (op ⦋0⦌) :=
  fun h => by
    obtain ⟨k, hk⟩ := (vertex_mem_cubeFamilies_iff _).1 h (0 : Fin 1)
    exact Sum.inr_ne_inl hk

/-- The structure map sends a family to the set that indexes it. -/
theorem cubeFamilies_proj_vertex (X : FrFam.{w} n)
    (hX : FrOp.vertex X ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌)) :
    (cubeFamilies.proj n).app _ ⟨FrOp.vertex X, hX⟩ = NFin.pt X.card :=
  FrOp.proj_vertex X

/-- The underlying ∞-category is the one of unions of cubes and rectilinear embeddings. -/
theorem cubeFamilies_inf_underlying :
    cubeFamilies.{w} n ⊓ underlying (FrOp.proj n) = CubeUnions n :=
  inf_comm _ _

/-- A framed embedding of the cube in itself whose map is the identity and whose path of
matrices is not constant is not a morphism of families of unions of cubes. -/
theorem exists_edge_notMem_cubeFamilies :
    ∃ ε : Emb1 (Sum.inl 1 : Piece (n + 1)) (Sum.inl 1), ε.map = ContinuousMap.id _ ∧
      (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∉
        (cubeFamilies.{w} (n + 1)).obj (op ⦋1⦌) := by
  obtain ⟨ε, hε, h⟩ := exists_edge_not_mem_cubeUnions.{w} (n := n)
  exact ⟨ε, hε, fun hc => h ⟨(FrOp.ofNerve_app_mk₁_mem_underlying_iff _).2 ⟨ε, rfl⟩, hc⟩⟩

/-- A rectilinear embedding of cubes in cubes, with its path of diagonal matrices, is a
morphism of families of unions of cubes. -/
theorem edge_singleHom_mem_cubeFamilies {k l : ℕ} {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l)}
    (h : ε.IsRect) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
  (edge_singleHom_mem_cubeUnions h).2

/-- Two cubes in the two halves of one cube, each shrunk by the factor one half with the
differential one half at the end of its path, form a morphism over the fold. -/
theorem exists_edge_halves_mem_cubeFamilies :
    ∃ f : FrFam.of.{w} (fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1))) ⟶
        FrFam.single (Sum.inl 1 : Piece (n + 1)),
      (∀ i : Fin 2, ∃ ε : Emb1 (Sum.inl 1 : Piece (n + 1)) (Sum.inl 1),
        f.1 i = Sum.inr ⟨(0 : Fin 1), ε⟩ ∧
          (∀ p, (ε.map p).2.1 0 = p.2.1 0 / 2 + ![-1 / 2, 1 / 2] i) ∧
          ∀ p, ε.path (p, 1) ≠ 1) ∧
      (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} (n + 1)).obj (op ⦋1⦌) := by
  let ρ : Fin 2 → RectMap (n + 1) := ![RectMap.lower, RectMap.upper]
  have hscale : ∀ i, (ρ i).scale 0 = 1 / 2 := fun i => by fin_cases i <;> rfl
  have hmap : ∀ i (p : Fin 1 × Cube (n + 1)),
      ((Emb1.ofRect (ρ i)).map p).2.1 0 = p.2.1 0 / 2 + ![-1 / 2, 1 / 2] i := fun i p => by
    rw [Emb1.ofRect_map_apply]
    fin_cases i <;>
      simp [ρ, RectMap.lower, RectMap.upper, RectMap.apply_homothety] <;> ring
  let f : FrFam.Hom (FrFam.of.{w} fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1)))
      (FrFam.single (Sum.inl 1)) :=
    ⟨fun i => Sum.inr ⟨(0 : Fin 1), Emb1.ofRect (ρ i)⟩, by
      intro i i' j e e' hii' he he'
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : Emb1.ofRect (ρ i) = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
      obtain rfl : Emb1.ofRect (ρ i') = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he')).2
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have h0 := congrArg (fun x : Fin 1 × Cube (n + 1) => x.2.1 0) hq
      simp only [hmap] at h0
      have hp := abs_lt.1 (p.2.2 0)
      have hq' := abs_lt.1 (q.2.2 0)
      fin_cases i <;> fin_cases i' <;> simp at hii' h0 <;> linarith⟩
  refine ⟨f, fun i => ⟨_, rfl, hmap i, fun p h => ?_⟩,
    edge_mem_cubeFamilies f (fun _ => ⟨1, rfl⟩) (fun _ => ⟨1, rfl⟩) fun i => ?_⟩
  · have h1 := congrArg (fun u : GLn (n + 1) =>
      (u : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (fun _ => 1) 0) h
    change (((ρ i).twist 1 : GLn (n + 1)) :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) _ 0 = (1 : ℝ) at h1
    rw [RectMap.twist_apply_one] at h1
    rw [hscale i] at h1
    norm_num at h1
  · exact isRectPair_iff.2 ⟨(Emb1.ofRect (ρ i)).injective_map,
      fun c => ⟨c, ρ i, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

/-- A framed embedding of the interval in itself that is not affine is not a morphism. -/
theorem exists_edge_curved_notMem_cubeFamilies :
    ∃ ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1), ¬ IsRectilinear ε.map ∧
      (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∉
        (cubeFamilies.{w} 1).obj (op ⦋1⦌) := by
  obtain ⟨ε, hε⟩ := exists_emb1_not_isRectilinear
  refine ⟨ε, hε, fun h => hε ?_⟩
  have hr : ε.IsRect := (pieces_of_edge_mem_cubeFamilies _ h).2.2 (0 : Fin 1)
  exact hr.1

/-- A loop of framed embeddings at the identity of the cube that leaves the rectilinear ones gives
a 2-simplex whose three faces are edges of the families of unions of cubes and that is not a
simplex of them: rectilinearity is asked along the paths, not only at their ends. -/
theorem exists_two_simplex_faces_mem_notMem_cubeFamilies :
    ∃ S : (FrOp.{w} (n + 1)) _⦋2⦌,
      (∀ k : Fin 3, (FrOp.{w} (n + 1)).δ k S ∈ (cubeFamilies.{w} (n + 1)).obj (op ⦋1⦌)) ∧
        S ∉ (cubeFamilies.{w} (n + 1)).obj (op ⦋2⦌) := by
  let a : I → C((Fin 1 × Cube (n + 1)) × I, GLn (n + 1)) := fun s =>
    ⟨fun p => (RectMap.half : RectMap (n + 1)).twist
        (((s : ℝ) * (1 - s)) * ((p.2 : ℝ) * (1 - p.2))),
      RectMap.continuous_twist.comp (continuous_const.prodMk (continuous_const.mul
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))))⟩
  have ha0 : ∀ s p, a s (p, 0) = 1 := fun s p => by
    change (RectMap.half : RectMap (n + 1)).twist ((s : ℝ) * (1 - s) * ((0 : ℝ) * (1 - 0))) = 1
    rw [zero_mul, mul_zero, RectMap.twist_zero]
  have ha1 : ∀ s p, a s (p, 1) = 1 := fun s p => by
    change (RectMap.half : RectMap (n + 1)).twist ((s : ℝ) * (1 - s) * ((1 : ℝ) * (1 - 1))) = 1
    rw [sub_self, mul_zero, mul_zero, RectMap.twist_zero]
  let H : I → Emb1 (Sum.inl 1 : Piece (n + 1)) (Sum.inl 1) := fun s =>
    ⟨(ContinuousMap.id _, a s), IsOpenEmbedding.id, ha0 s, fun r _ f g _ hf hg =>
      ⟨r, f, hf, fun y => ⟨hg y, fun v w hw => by rw [ha1]; exact hw⟩⟩⟩
  have hc : Continuous fun q : I × ((Fin 1 × Cube (n + 1)) × I) =>
      (RectMap.half : RectMap (n + 1)).twist
        (((q.1 : ℝ) * (1 - q.1)) * ((q.2.2 : ℝ) * (1 - q.2.2))) :=
    RectMap.continuous_twist.comp (continuous_const.prodMk (by fun_prop))
  have hH : Continuous H := Continuous.subtype_mk (continuous_const.prodMk
    (ContinuousMap.continuous_of_continuous_uncurry a hc)) _
  have hid : ∀ s : I, (s : ℝ) * (1 - s) = 0 → H s = Emb1.id _ := fun s hs =>
    Emb1.ext rfl (ContinuousMap.ext fun p => by
      change (RectMap.half : RectMap (n + 1)).twist ((s : ℝ) * (1 - s) * _) = 1
      rw [hs, zero_mul, RectMap.twist_zero])
  let X : FrFam.{w} (n + 1) := FrFam.single (Sum.inl 1)
  have h1 : ∀ s : I, (s : ℝ) * (1 - s) = 0 → FrFam.singleHom.{w} (H s) = 𝟙 X := fun s hs => by
    rw [hid s hs]
    exact Subtype.ext (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)
  let p : Path (𝟙 X) (𝟙 X) :=
    { toFun := fun s => FrFam.singleHom (H s)
      continuous_toFun := FrFam.continuous_singleHom.comp hH
      source' := h1 0 (by norm_num)
      target' := h1 1 (by norm_num) }
  let E := TopCat.toSSetObjEdgeEquiv.symm
    ((TopCat.pathEquiv (X := TopCat.of (X ⟶ X))).symm p)
  have he : (SimplicialCategory.sHom X X).δ 0 E.edge =
      SimplicialCategory.homEquiv' X X (𝟙 X ≫ 𝟙 X) := by
    rw [FrFam.homEquiv'_eq, Category.comp_id]
    exact E.tgt_eq
  let S : (FrOp.{w} (n + 1)) _⦋2⦌ := CoherentNerve.triangle (𝟙 X) (𝟙 X) E.edge he
  refine ⟨S, fun k => ?_, fun h => ?_⟩
  · have hX : (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 X)) ∈
        (cubeFamilies.{w} (n + 1)).obj (op ⦋1⦌) :=
      (FrOp.ofNerve_app_mem_rectilinearPart_iff _).2 fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact fun _ => IsRectPair.id 1
        · exact fun _ => IsRectPair.id 1
        · exact absurd hab (by decide)
        · exact fun _ => IsRectPair.id 1
    fin_cases k
    · exact (CoherentNerve.δ_zero_triangle (𝟙 X) (𝟙 X) E.edge he).symm ▸ hX
    · have h0 : (SimplicialCategory.homEquiv' X X).symm
          ((SimplicialCategory.sHom X X).δ 1 E.edge) = 𝟙 X :=
        (FrFam.homEquiv'_symm_eq _).trans
          ((congrArg TopCat.toSSetObj₀Equiv E.src_eq).trans (Equiv.apply_symm_apply _ _))
      have h' := CoherentNerve.δ_one_triangle (𝟙 X) (𝟙 X) E.edge he
      rw [h0] at h'
      exact h'.symm ▸ hX
    · exact (CoherentNerve.δ_two_triangle (𝟙 X) (𝟙 X) E.edge he).symm ▸ hX
  · let s : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let t : stdSimplex ℝ (Fin 2) := (stdSimplexHomeomorphUnitInterval).symm s
    have h2 := h ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ (op ⦋1⦌) (ComposableArrows.mk₁ CoherentNerve.shortToLong) t
    change FrFam.Hom.IsRectilinear (FrFam.simplexMap (CoherentNerve.twoCell
      (CoherentNerve.triangle (𝟙 X) (𝟙 X) E.edge he)) t) at h2
    replace h2 : FrFam.Hom.IsRectilinear (FrFam.simplexMap E.edge t) :=
      (CoherentNerve.twoCell_triangle (𝟙 X) (𝟙 X) E.edge he) ▸ h2
    have h3 : FrFam.simplexMap E.edge t = FrFam.singleHom.{w} (H s) := by
      change (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ X)) (op ⦋1⦌) E.edge) t = _
      change (p ((stdSimplexHomeomorphUnitInterval) t)) = _
      exact congrArg p (Homeomorph.apply_symm_apply _ s)
    have h4 : FrFam.Hom.IsRectilinear (FrFam.singleHom.{w} (H s)) := h3 ▸ h2
    have hr : IsRectPair (H s).map (H s).path := h4 0
    have ht := hr.2 0 0 RectMap.one (fun y => by rw [RectMap.apply_one]; rfl)
      (Cube.const 0 (by norm_num)) s
    have hv := congrArg (fun u : GLn (n + 1) =>
      (u : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (fun _ => 1) 0) ht
    change (((RectMap.half : RectMap (n + 1)).twist
        ((1 / 2 : ℝ) * (1 - 1 / 2) * ((1 / 2 : ℝ) * (1 - 1 / 2))) : GLn (n + 1)) :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) _ 0 = _ at hv
    rw [RectMap.twist_one, RectMap.twist_val] at hv
    simp [RectMap.half, RectMap.scale_homothety] at hv
    linarith [Real.rpow_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
      (show (0 : ℝ) < 2⁻¹ * (1 - 2⁻¹) * (2⁻¹ * (1 - 2⁻¹)) by norm_num)]

/-- The empty union of cubes is the unit: the edge to it from the empty family is coCartesian. -/
theorem isCoCartesianEdge_cubeFamilies_unit :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n)
      ⟨_, edge_mem_cubeFamilies (unitHom n) (fun i => i.elim0) (fun _ => ⟨0, rfl⟩)
        fun i => i.elim0⟩ :=
  isCoCartesianEdge_unitHom

/-- Every map of pointed sets out of a family of unions of cubes has a coCartesian edge, to the
family whose members have as many cubes as the members sent to them have together. -/
theorem exists_isCoCartesianEdge_cubeFamilies_over {m l : ℕ} (k : Fin m → ℕ)
    (α : Fin m → Option (Fin l)) :
    ∃ (N : Fin l → ℕ)
      (f : FrFam.of.{w} (fun i => (Sum.inl (k i) : Piece n)) ⟶ FrFam.of fun j => Sum.inl (N j))
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      (∀ j, N j = ∑ i with α i = some j, k i) ∧ FrFam.Hom.index f = α ∧
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hf⟩ :=
  exists_isCoCartesianEdge_cubeFamilies k α

/-- The tensor product of two unions of cubes is their disjoint union: the fold has a
coCartesian edge to the union of all their cubes. -/
theorem exists_isCoCartesianEdge_cubeFamilies_fold (k l : ℕ) :
    ∃ (f : FrFam.of.{w} (fun i : Fin 2 => (Sum.inl (![k, l] i) : Piece n)) ⟶
        FrFam.of fun _ : Fin 1 => Sum.inl (k + l))
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      FrFam.Hom.index f = (fun _ => some 0) ∧
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hf⟩ := by
  obtain ⟨N, f, hf, hN, hi, hc⟩ :=
    exists_isCoCartesianEdge_cubeFamilies.{w} (n := n) ![k, l] fun _ => some (0 : Fin 1)
  obtain rfl : N = fun _ => k + l := funext fun j => by
    rw [hN j, Subsingleton.elim j 0]
    simp
  exact ⟨f, hf, hi, hc⟩

/-- Discarding a union of cubes has a coCartesian edge to the empty family. -/
theorem exists_isCoCartesianEdge_cubeFamilies_discard (k : ℕ) :
    ∃ (Y : FrFam.{w} n) (f : FrFam.of.{w} (fun _ : Fin 1 => (Sum.inl k : Piece n)) ⟶ Y)
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      Y.card = 0 ∧ FrFam.Hom.index f = (fun _ => none) ∧
        IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hf⟩ := by
  obtain ⟨N, f, hf, -, hi, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{w} (n := n)
    (fun _ : Fin 1 => k) fun _ => (none : Option (Fin 0))
  exact ⟨_, f, hf, rfl, hi, hc⟩

/-! ### The structure map -/

/-- An edge lies over its map of pointed sets. -/
theorem cubeFamilies_proj_edge {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    (cubeFamilies.proj n).app _ ⟨_, hf⟩ =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} X.card) (X₁ := FinPtd.of Y.card)
        (FrFam.Hom.index f) :=
  FrOp.proj_app_edge f

/-- The structure map is the only map to pointed sets with these values on edges: a simplex of
the nerve of pointed sets is determined by its edges, and every edge of the families is that of
a morphism, so the maps of pointed sets of morphisms leave no choice in higher dimensions. -/
theorem cubeFamilies_proj_unique (q : (cubeFamilies.{w} n : SSet.{w}) ⟶ NFin.{w})
    (hq : ∀ {X Y : FrFam.{w} n} (f : X ⟶ Y)
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      q.app _ ⟨_, hf⟩ = ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} X.card)
        (X₁ := FinPtd.of Y.card) (FrFam.Hom.index f)) :
    q = cubeFamilies.proj n :=
  SSet.nerve_hom_ext_of_edges fun ⟨e, he⟩ => by
    obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
    exact (hq f he).trans (cubeFamilies_proj_edge f he).symm

/-- Two cubes in the two halves of one cube give an edge over the fold that is not coCartesian. -/
theorem exists_edge_halves_not_isCoCartesianEdge :
    ∃ (f : FrFam.of.{w} (fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1))) ⟶
        FrFam.single (Sum.inl 1 : Piece (n + 1)))
      (hf : (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} (n + 1)).obj (op ⦋1⦌)),
      FrFam.Hom.index f = (fun _ => some (0 : Fin 1)) ∧
        ¬ IsCoCartesianEdge (cubeFamilies.proj (n + 1)) ⟨_, hf⟩ := by
  obtain ⟨f, hi, hf⟩ := exists_edge_halves_mem_cubeFamilies.{w} (n := n)
  have hidx : FrFam.Hom.index f = fun _ => some (0 : Fin 1) := funext fun i => by
    obtain ⟨ε, hε, -⟩ := hi i
    change (f.1 i).index = _
    rw [hε]
    rfl
  exact ⟨f, hf, hidx,
    RectFam.not_isCoCartesianEdge_fold ⟨f, (pieces_of_edge_mem_cubeFamilies f hf).2.2⟩ hidx hf⟩

/-- The empty union inside one cube is an edge over the identity that is not coCartesian. -/
theorem exists_edge_emptyUnion_not_isCoCartesianEdge :
    ∃ (f : FrFam.of.{w} (fun _ : Fin 1 => (Sum.inl 0 : Piece n)) ⟶
        FrFam.of fun _ : Fin 1 => Sum.inl 1)
      (hf : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (cubeFamilies.{w} n).obj (op ⦋1⦌)),
      FrFam.Hom.index f = some ∧ ¬ IsCoCartesianEdge (cubeFamilies.proj n) ⟨_, hf⟩ := by
  obtain ⟨ε⟩ := nonempty_emb1_zero (Sum.inl 1 : Piece n)
  let g : RectFam.cubes.{w} (n := n) (fun _ : Fin 1 => 0) ⟶ RectFam.cubes fun _ : Fin 1 => 1 :=
    ⟨⟨fun _ => Sum.inr ⟨(0 : Fin 1), ε⟩,
      fun i i' _ _ _ h => (h (Subsingleton.elim (α := Fin 1) i i')).elim⟩,
      fun _ => isRect_of_zero ⟨1, rfl⟩ ε⟩
  have hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies g.1 (fun _ => ⟨0, rfl⟩) (fun _ => ⟨1, rfl⟩) g.2
  exact ⟨g.1, hm, funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ i),
    RectFam.not_isCoCartesianEdge_emptyUnion g hm⟩

/-! ### The envelope -/

/-- The map of the envelope sends a family to the set that indexes it. -/
theorem cubeEnvelope_vertex (X : FrFam.{w} n)
    (hX : FrOp.vertex X ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌)) :
    (cubeEnvelope n).2.app _ ⟨FrOp.vertex X, hX⟩ = NFin.pt X.card :=
  cubeFamilies_proj_vertex X hX

/-- The map of the envelope is a coCartesian fibration, in every universe. -/
theorem isCoCartesianFibration_cubeEnvelope :
    IsCoCartesianFibration (cubeEnvelope.{w} n).2 :=
  isCoCartesianFibration_cubeFamilies n

/-- The envelope is a symmetric monoidal ∞-category: the families over `⟨m⟩` are the `m`-tuples
of unions of cubes. -/
theorem isSymmetricMonoidal_cubeEnvelope : IsSymmetricMonoidal (cubeEnvelope.{1} n).2 :=
  isSymmetricMonoidal_cubeFamilies n

/-- So its structure map is an ∞-operad. -/
theorem isInfinityOperad_cubeFamilies_proj : IsInfinityOperad (cubeFamilies.proj.{1} n) :=
  have := isSymmetricMonoidal_cubeFamilies n
  Checks.SymmetricMonoidalOperad.isInfinityOperad

/-- The underlying ∞-category of the envelope is that of unions of cubes. -/
theorem mem_underlying_cubeEnvelope_iff {d : SimplexCategoryᵒᵖ}
    (x : (cubeFamilies.{w} n : SSet.{w}).obj d) :
    x ∈ (underlying (cubeEnvelope.{w} n).2).obj d ↔ x.1 ∈ (CubeUnions.{w} n).obj d :=
  ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩

/-- The envelope is the nerve of the topological category of families of unions of cubes. -/
theorem exists_iso_cubeEnvelope :
    ∃ φ : SimplicialNerve (RectFam.{w} n) ≅ (cubeEnvelope.{w} n).1,
      φ.hom ≫ (cubeEnvelope n).2 = RectFam.proj :=
  ⟨RectFam.nerveIso, RectFam.nerveIso_hom_comp_proj⟩

/-- An object of the little cubes with an active map to `⟨m⟩` is a family of `m` unions of
cubes: the cubes over each point make a member. -/
theorem exists_family_of_active {l m : ℕ} (α : Fin l → Fin m) :
    ∃ (k : Fin m → ℕ) (e : (Σ i, Fin (k i)) ≃ Fin l), ∀ z, α (e z) = z.1 := by
  classical
  refine ⟨fun i => Fintype.card {c // α c = i},
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {c // α c = i}).symm).trans
      (Equiv.sigmaFiberEquiv α), fun z => ?_⟩
  exact ((Fintype.equivFin {c // α c = z.1}).symm z.2).2

/-- Over every map `β` of pointed sets the morphisms of the envelope between two families are
the morphisms of little cubes between their cubes that lie over `β`. -/
theorem exists_homeomorph_littleCubes {m m' l l' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (β : Fin m → Option (Fin m')) :
    ∃ φ : {g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k' // FrFam.Hom.index g.1 = β} ≃ₜ
        {f : CubeFam.Hom n l l' //
          ∀ c, (f.index c).map (fun c' => (e'.symm c').1) = β (e.symm c).1},
      ∀ g, (φ g).1 = CubeObj.forgetRect e e' g.1 :=
  CubeObj.exists_forgetRect_homeomorph e e' β

/-- This comparison sends a cube to the cube in which it lands, by the same rectilinear map. -/
theorem littleCubes_apply {m m' l l' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k') (i : Fin m) (a : Fin (k i))
    {j : Fin m'} {ε : Emb1 (Sum.inl (k i) : Piece n) (Sum.inl (k' j))}
    (hg : g.1.1 i = Sum.inr ⟨j, ε⟩) {a' : Fin (k' j)} {ρ : RectMap n}
    (hε : ∀ y : Cube n, ε.map (a, y) = (a', ρ.apply y)) :
    (CubeObj.forgetRect e e' g).1 (e ⟨i, a⟩) = Sum.inr ⟨e' ⟨j, a'⟩, rectHomeomorph n ρ⟩ :=
  CubeObj.forgetRect_apply e e' g i a hg hε

/-- This comparison sends identities to identities. -/
theorem littleCubes_id {m l : ℕ} {k : Fin m → ℕ} (e : (Σ i, Fin (k i)) ≃ Fin l) :
    CubeObj.forgetRect e e (𝟙 (RectFam.cubes.{1} (n := n) k)) = CubeFam.Hom.id n l :=
  CubeObj.forgetRect_id e

/-- This comparison sends composites to composites. -/
theorem littleCubes_comp {m m' m'' l l' l'' : ℕ} {k : Fin m → ℕ} {k' : Fin m' → ℕ}
    {k'' : Fin m'' → ℕ} (e : (Σ i, Fin (k i)) ≃ Fin l) (e' : (Σ j, Fin (k' j)) ≃ Fin l')
    (e'' : (Σ j, Fin (k'' j)) ≃ Fin l'') (g : RectFam.cubes.{1} (n := n) k ⟶ RectFam.cubes k')
    (h : RectFam.cubes.{1} (n := n) k' ⟶ RectFam.cubes k'') :
    CubeObj.forgetRect e e'' (g ≫ h) =
      (CubeObj.forgetRect e e' g).comp (CubeObj.forgetRect e' e'' h) :=
  CubeObj.forgetRect_comp e e' e'' g h

/-- The symmetric monoidal envelope as it is constructed from an ∞-operad, its objects with an
active map out of the pointed set below them: for the little cubes it is equivalent, over pointed
finite sets, to `cubeEnvelope n`.  An object with the active map `α` goes to the family whose member
`j` has the cubes that `α` sends to `j`. -/
theorem exists_isEquivalence_symmetricMonoidalEnvelope (n : ℕ) :
    let p : LittleCubesOperad.lift.{1} n ⟶ finPointedNerve.{1} :=
      LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom
    ∃ Φ : symmetricMonoidalEnvelope p ⟶ (cubeEnvelope.{1} n).1,
      IsEquivalence Φ ∧
        Φ ≫ (cubeEnvelope n).2 ≫ nfinIso.hom = symmetricMonoidalEnvelope.proj p ∧
        ∀ (v : (symmetricMonoidalEnvelope p) _⦋0⦌) {l m : ℕ} (α : Fin l → Fin m),
          edgeOfArrowVertex ((Limits.pullback.snd p _ ≫ Subcomplex.ι _).app _ v) =
              nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} l)
                (X₁ := FinPtd.of.{1} m) fun c => some (α c)) →
            (Φ.app _ v).1 = FrOp.vertex (FrFam.of.{1} fun j =>
              (Sum.inl (Fintype.card {c // α c = j}) : Piece n)) :=
  ⟨Checks.CubeEnvelope.comparison n, Checks.CubeEnvelope.isEquivalence_comparison n,
    Checks.CubeEnvelope.comparison_proj n, fun _ _ _ α h =>
      (congrArg Subtype.val (FurtherNotions.comparison_app_of_arrow α h)).trans rfl⟩

end FactorizationHomology
