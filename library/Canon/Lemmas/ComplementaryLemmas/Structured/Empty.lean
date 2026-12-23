import Canon.Geometry.Manifold.Bordism.Haloed

/-!
# Haloed bordisms of the empty manifold

For every `n` the empty haloed `n`-manifold, the cylinder over it, two of which glue to a third, and
the empty haloed 2-bordism. These are the smallest bordisms that can carry a structure.
-/

open Set Manifold SmoothManifoldCat TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Structured

/-- The empty manifold of dimension `d`. -/
abbrev emptyManifold (d : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin d)
  H := EuclideanSpace ℝ (Fin d)
  I := 𝓡 d
  M := Empty
  chartedSpace := ChartedSpace.empty _ _

section

variable {X : SmoothManifoldCat} [IsEmpty X.M]

theorem isSmoothEmbedding_empty {Y : SmoothManifoldCat} (f : X.M → Y.M) :
    IsSmoothEmbedding X.I Y.I ∞ f :=
  ⟨⟨Unit, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
    ⟨⟨Subsingleton.elim _ _⟩, fun x => isEmptyElim x⟩⟩

theorem isSmoothClosedEmbedding_empty {Y : SmoothManifoldCat} (f : X.M → Y.M) :
    Bordism.IsSmoothClosedEmbedding X.I Y.I f :=
  ⟨fun x => isEmptyElim x, ⟨(isSmoothEmbedding_empty f).isEmbedding,
    by rw [range_eq_empty f]; exact isClosed_empty⟩, fun x => isEmptyElim x⟩

/-- A map out of an empty manifold is an embedding in the interior. -/
def emptyEmbedding {Y : SmoothManifoldCat} (f : X.M → Y.M) : InteriorEmbedding X Y :=
  ⟨f, isSmoothEmbedding_empty f, fun _ ⟨x, _⟩ => isEmptyElim x⟩

/-- The empty halation of an empty manifold. -/
def emptyHalation (X : SmoothManifoldCat) [IsEmpty X.M] (k : ℕ) : X.CoorientedHalation k where
  Y := emptyManifold k
  emb := emptyEmbedding isEmptyElim
  dim_eq := finrank_euclideanSpace_fin
  coorientation := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- The germ of a map out of an empty manifold. -/
def emptyGerm {k : ℕ} {h : X.CoorientedHalation k} {Y : SmoothManifoldCat} {f : X.M → Y.M} :
    h.Germ Y f where
  nbhd := ⟨⊥, fun _ ⟨x, _⟩ => isEmptyElim x, fun _ h => h.elim⟩
  toEmb := @emptyEmbedding _ ⟨fun (y : (⊥ : Opens h.Y.M)) => y.2.elim⟩ _ fun y => y.2.elim
  apply_emb x := isEmptyElim x

/-- The empty halo. -/
def emptyHaloPair (X : SmoothManifoldCat) [IsEmpty X.M] (n : ℕ) : X.HaloPair n :=
  ⟨emptyHalation X (n + 1), emptyHalation X (n + 2), emptyGerm⟩

/-- A map out of an empty haloed manifold. -/
def emptyHom {Y : SmoothManifoldCat} {n : ℕ} {hX : X.HaloPair n} {hY : Y.HaloPair n}
    {φ : X.M → Y.M} : hX.Hom hY φ :=
  ⟨emptyGerm, emptyGerm, fun _ _ h => h.elim⟩

end

variable (n : ℕ)

/-- The empty haloed `n`-manifold. -/
def emptyObject : HaloedObject n where
  X := emptyManifold n
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  boundaryless := inferInstance
  halo := emptyHaloPair _ n

/-- The empty haloed 1-bordism. -/
def emptyBordism : HaloedBordism (emptyObject n) (emptyObject n) where
  W := emptyManifold (n + 1)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHaloPair _ n
  inclIn x := Empty.elim x
  inclOut x := Empty.elim x
  injective := ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => Empty.elim x
  range_union := Set.ext fun x => Empty.elim x
  idIn := emptyHom (X := emptyManifold n)
  idIn_normal x := Empty.elim x
  idIn_top_normal x := Empty.elim x
  idOut := emptyHom (X := emptyManifold n)
  idOut_normal x := Empty.elim x
  idOut_top_normal x := Empty.elim x

/-- The product of the empty manifold with the interval is the empty manifold. -/
def emptyCylinder : Diffeomorph ((emptyObject n).X.I.prod (𝓡∂ 1)) (emptyBordism n).W.I
    ((emptyObject n).X.M × unitInterval) (emptyBordism n).W.M ∞ where
  toFun p := Empty.elim p.1
  invFun x := Empty.elim x
  left_inv p := Empty.elim p.1
  right_inv x := Empty.elim x
  contMDiff_toFun p := Empty.elim p.1
  contMDiff_invFun x := Empty.elim x

/-- The germ of a map out of the product of the empty manifold with the interval. -/
def emptyVerticalGerm {Y : SmoothManifoldCat} {f : (emptyObject n).X.M × unitInterval → Y.M}
    {R : Set Y.M} {s : ℝ} : (emptyObject n).VerticalGerm Y f R s where
  nbhd := ⊤
  mem_nbhd a := Empty.elim a
  toEmb := @emptyEmbedding _ ⟨fun (p : (⊤ : Opens ((emptyObject n).X.M × (ℝ × ℝ)))) =>
    Empty.elim p.1.1⟩ _ fun p => Empty.elim p.1.1
  apply_zero a := Empty.elim a
  mem a := Empty.elim a

/-- The empty bordism is the cylinder over the empty manifold. -/
theorem isCylinderAlong_empty : (emptyBordism n).IsCylinderAlong (.refl _) (emptyCylinder n) :=
  ⟨fun a => Empty.elim a, fun a => Empty.elim a, emptyVerticalGerm n,
    emptyGerm (X := emptyManifold n), ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩,
    ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩

/-- Two empty bordisms glue to an empty bordism. -/
theorem isHaloGluing_empty : (emptyBordism n).IsHaloGluing (emptyBordism n) (emptyBordism n)
    (emptyHom (X := emptyManifold (n + 1)) (φ := id))
    (emptyHom (X := emptyManifold (n + 1)) (φ := id)) := by
  have h (Y : SmoothManifoldCat) (S : Set Y.M) (f : Empty → Y.M) : S ∈ 𝓝ˢ (range f) := by
    rw [range_eq_empty, nhdsSet_empty]
    exact Filter.mem_bot
  exact ⟨isSmoothClosedEmbedding_empty (X := emptyManifold (n + 1)) _,
    isSmoothClosedEmbedding_empty (X := emptyManifold (n + 1)) _,
    eq_univ_of_forall fun x => Empty.elim x, Set.ext fun x => Empty.elim x,
    ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩, ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩,
    ⟨funext fun x => Empty.elim x, ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩,
      ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩,
    ⟨funext fun x => Empty.elim x, ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩,
      ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩,
    ⟨funext fun x => Empty.elim x, ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩,
      ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩, h _ _ _, h _ _ _⟩

/-- The empty haloed 2-bordism. -/
def emptySquare : (emptyBordism n).TwoBordism (emptyBordism n) (.refl _) (.refl _) where
  S := emptyManifold (n + 2)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHalation _ (n + 2)
  gV x := Empty.elim x
  gW x := Empty.elim x
  fA p := Empty.elim p.1
  fB p := Empty.elim p.1
  isEmbedding := ⟨isSmoothClosedEmbedding_empty (X := emptyManifold (n + 1)) _,
    isSmoothClosedEmbedding_empty (X := emptyManifold (n + 1)) _,
    @isSmoothClosedEmbedding_empty
      ⟨_, _, (emptyObject n).X.I.prod (𝓡∂ 1), (emptyObject n).X.M × unitInterval⟩
      ⟨fun p => Empty.elim p.1⟩ _ _,
    @isSmoothClosedEmbedding_empty
      ⟨_, _, (emptyObject n).X.I.prod (𝓡∂ 1), (emptyObject n).X.M × unitInterval⟩
      ⟨fun p => Empty.elim p.1⟩ _ _⟩
  disjoint := ⟨Set.disjoint_left.2 fun _ ⟨x, _⟩ => Empty.elim x,
    Set.disjoint_left.2 fun _ ⟨p, _⟩ => Empty.elim p.1⟩
  union_eq := Set.ext fun x => Empty.elim x
  inter_eq := Set.ext fun x => Empty.elim x
  corner := ⟨fun a => Empty.elim a, fun b => Empty.elim b⟩
  germV := emptyGerm (X := emptyManifold (n + 1))
  germV_normal x := Empty.elim x
  germW := emptyGerm (X := emptyManifold (n + 1))
  germW_normal x := Empty.elim x
  germA := emptyVerticalGerm n
  germB := emptyVerticalGerm n
  germ_corner_A := ⟨emptyGerm (X := emptyManifold n),
    ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩, ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩
  germ_corner_B := ⟨emptyGerm (X := emptyManifold n),
    ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩, ⟨univ, Filter.univ_mem, fun _ _ h => h.elim⟩⟩

end ComplementaryLemmas.Structured
