import Canon.Lemmas.Bordism.HaloedMaps
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel

/-!
# Disjoint unions of haloed manifolds

## Main definitions

* `sumObj`: the disjoint union of two haloed manifolds.
* `HaloMap.inl`, `HaloMap.inr`: the inclusions of the summands.
* `HaloMap.desc`: the map out of a disjoint union with given restrictions to the summands.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

variable {k k' n : ℕ}

namespace OpenManifold

variable {Z Z' : OpenManifold k} {T : Type*}

/-- The map out of a disjoint union with given restrictions to the summands. -/
def elim (f : Z.toCat.M → T) (f' : Z'.toCat.M → T) : (Z.sum Z').M → T :=
  Sum.elim (f ∘ Z.toEuclidean.symm) (f' ∘ Z'.toEuclidean.symm)

instance [CompactSpace Z.toCat.M] [CompactSpace Z'.toCat.M] : CompactSpace (Z.sum Z').M := by
  have := Z.toEuclidean.toHomeomorph.compactSpace
  have := Z'.toEuclidean.toHomeomorph.compactSpace
  exact inferInstanceAs (CompactSpace (Z.Euclidean ⊕ Z'.Euclidean))

/-- An embedding of a disjoint union, on all of it as an open set. -/
def onTop {W W' : OpenManifold k'} (e : (Z.sum Z').InteriorEmbedding (W.sum W')) :
    ((Z.sum Z').ofOpens ⊤).InteriorEmbedding (W.sum W') where
  toFun := e.toFun ∘ (Subtype.val : (⊤ : Opens (Z.sum Z').M) → (Z.sum Z').M)
  isSmoothEmbedding := by
    have hc := e.isSmoothEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : (⊤ : Opens (Z.sum Z').M) → (Z.sum Z').M))
    have hi : IsSmoothEmbedding (𝓡 k) (𝓡 k') ∞
        (e.toFun ∘ (Subtype.val : (⊤ : Opens (Z.sum Z').M) → _)) :=
      ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin (k' - k))) fun p =>
        isImmersionAtOfComplement_euclidean (X := Z.sum Z') (Y := W.sum W') (b := id)
          (e.isSmoothEmbedding.isImmersion.isImmersionAt p.1)
          (Manifold.isLocalDiffeomorph_subtype_val _ p)
          ((Diffeomorph.refl _ _ _).isLocalDiffeomorph _) hc.continuous.continuousAt
          (.of_forall fun _ => rfl), hc⟩
    exact hi
  range_subset_interior := (range_comp_subset_range _ _).trans e.range_subset_interior

end OpenManifold

/-- The haloed manifold `A` without its halations. -/
def openObj (A : HaloedObject n) : OpenManifold n :=
  ⟨A.X, A.finrank_eq, A.boundaryless.isInteriorPoint'⟩

/-- The interior of the target of an embedding. -/
def interiorNbhd {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) : e.NbhdIndex :=
  ⟨⟨Y.I.interior Y.M, Y.I.isOpen_interior (n := ∞) (by simp)⟩, e.range_subset_interior, subset_rfl⟩

section

variable {X Y : SmoothManifoldCat}

/-- An injective local diffeomorphism of a neighbourhood is a germ. -/
def germOfPiece {h : X.CoorientedHalation k} (U : h.emb.NbhdIndex) {κ : U.1 → Y.M}
    (hκ : IsLocalDiffeomorph h.Y.I Y.I ∞ κ) (hi : Function.Injective κ)
    (hY : finrank ℝ Y.E = k) (hκ' : ∀ y, Y.I.IsInteriorPoint (κ y)) {f : X.M → Y.M}
    (hf : ∀ x, κ ⟨h.emb.toFun x, U.2.1 ⟨x, rfl⟩⟩ = f x) : h.Germ Y f where
  nbhd := U
  toEmb :=
    { toFun := κ
      isSmoothEmbedding := isSmoothEmbedding_of_isLocalDiffeomorph (I := h.Y.I) (M := U.1)
        (h.dim_eq.trans hY.symm) hκ hi (haloPart h U).isInteriorPoint hκ'
      range_subset_interior := range_subset_iff.2 hκ' }
  apply_emb := hf

end

section

variable {Z Z' : OpenManifold k} (h : Z.toCat.CoorientedHalation k')
  (h' : Z'.toCat.CoorientedHalation k') (U : h.emb.NbhdIndex) (U' : h'.emb.NbhdIndex)

/-- The disjoint union of two halations, on neighbourhoods `U` and `U'`. -/
def sumHalation : (Z.sum Z').CoorientedHalation k' :=
  sumHalationOf h h' U U' (exists_coorientation_sum h h' U U').choose

/-- The first summand, with its halation near it. -/
def germInl : h.Germ (sumHalation h h' U U').Y ((sumHalation h h' U U').emb.toFun ∘ Z.inl Z') :=
  germOfPiece U (isLocalDiffeomorph_ambientInl h h' U U')
    ((haloPart h U).isOpenEmbedding_inl (haloPart h' U')).injective finrank_euclideanSpace_fin
    (fun _ => OpenManifold.isInteriorPoint_sum _ _ _) fun _ => rfl

/-- The second summand, with its halation near it. -/
def germInr : h'.Germ (sumHalation h h' U U').Y ((sumHalation h h' U U').emb.toFun ∘ Z.inr Z') :=
  germOfPiece U' (isLocalDiffeomorph_ambientInr h h' U U')
    ((haloPart h U).isOpenEmbedding_inr (haloPart h' U')).injective finrank_euclideanSpace_fin
    (fun _ => OpenManifold.isInteriorPoint_sum _ _ _) fun _ => rfl

/-- The first summand of a disjoint union carries the halation that it had. -/
theorem isHaloMapAt_inl (z : Z.toCat.M) :
    IsHaloMapAt h (sumHalation h h' U U') (germMap (germInl h h' U U')) z (Z.inl Z' z) :=
  isHaloMapAt_germMap (germInl h h' U U') ((exists_coorientation_sum h h' U U').choose_spec.1 z)

/-- The second summand of a disjoint union carries the halation that it had. -/
theorem isHaloMapAt_inr (z : Z'.toCat.M) :
    IsHaloMapAt h' (sumHalation h h' U U') (germMap (germInr h h' U U')) z (Z.inr Z' z) :=
  isHaloMapAt_germMap (germInr h h' U U') ((exists_coorientation_sum h h' U U').choose_spec.2 z)

variable {h h'} {k'' : ℕ} {t : Z.toCat.CoorientedHalation k''}
  {t' : Z'.toCat.CoorientedHalation k''}

/-- The disjoint union of two inclusions of halations. -/
def sumIncl (i : h.Germ t.Y t.emb.toFun) (i' : h'.Germ t'.Y t'.emb.toFun) :
    (sumHalation h h' i.nbhd i'.nbhd).Germ
      (sumHalation t t' (interiorNbhd t.emb) (interiorNbhd t'.emb)).Y
      (sumHalation t t' (interiorNbhd t.emb) (interiorNbhd t'.emb)).emb.toFun where
  nbhd := ⟨⊤, fun _ _ => trivial, fun _ _ => OpenManifold.isInteriorPoint_sum _ _ _⟩
  toEmb := OpenManifold.onTop (OpenManifold.sumEmb (Z := haloPart h i.nbhd)
    (Z' := haloPart h' i'.nbhd) t.dim_eq t'.dim_eq i.toEmb i'.toEmb (interiorNbhd i.toEmb)
    (interiorNbhd i'.toEmb))
  apply_emb p := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
    · exact congrArg ((haloPart t (interiorNbhd t.emb)).inl (haloPart t' (interiorNbhd t'.emb)))
        (Subtype.ext (i.apply_emb z))
    · exact congrArg ((haloPart t (interiorNbhd t.emb)).inr (haloPart t' (interiorNbhd t'.emb)))
        (Subtype.ext (i'.apply_emb z))

/-- The inclusion of halations of a disjoint union extends that of the first summand. -/
theorem germMap_inl_incl (i : h.Germ t.Y t.emb.toFun) (i' : h'.Germ t'.Y t'.emb.toFun) {y : h.Y.M}
    (hy : y ∈ i.nbhd.1) :
    germMap (germInl t t' (interiorNbhd t.emb) (interiorNbhd t'.emb)) (germMap i (some y)) =
      germMap (sumIncl i i') (germMap (germInl h h' i.nbhd i'.nbhd) (some y)) := by
  rw [germMap_some i hy, germMap_some (germInl h h' i.nbhd i'.nbhd) hy,
    germMap_some (germInl t t' (interiorNbhd t.emb) (interiorNbhd t'.emb))
      (i.toEmb.range_subset_interior ⟨_, rfl⟩), germMap_some (sumIncl i i') trivial]
  rfl

/-- The inclusion of halations of a disjoint union extends that of the second summand. -/
theorem germMap_inr_incl (i : h.Germ t.Y t.emb.toFun) (i' : h'.Germ t'.Y t'.emb.toFun) {y : h'.Y.M}
    (hy : y ∈ i'.nbhd.1) :
    germMap (germInr t t' (interiorNbhd t.emb) (interiorNbhd t'.emb)) (germMap i' (some y)) =
      germMap (sumIncl i i') (germMap (germInr h h' i.nbhd i'.nbhd) (some y)) := by
  rw [germMap_some i' hy, germMap_some (germInr h h' i.nbhd i'.nbhd) hy,
    germMap_some (germInr t t' (interiorNbhd t.emb) (interiorNbhd t'.emb))
      (i'.toEmb.range_subset_interior ⟨_, rfl⟩), germMap_some (sumIncl i i') trivial]
  rfl

/-- The partial map out of a disjoint union of halations with given restrictions. -/
def elimHalo {T : Type*} (F : Option h.Y.M → Option T) (F' : Option h'.Y.M → Option T)
    (p : Option (sumHalation h h' U U').Y.M) : Option T :=
  p.bind (OpenManifold.elim (Z := haloPart h U) (Z' := haloPart h' U')
    (fun y : U.1 => F (some y)) fun y : U'.1 => F' (some y))

/-- A partial map out of a disjoint union of halations, on the first summand. -/
theorem elimHalo_inl {T : Type*} (F : Option h.Y.M → Option T) (F' : Option h'.Y.M → Option T)
    {y : h.Y.M} (hy : y ∈ U.1) :
    elimHalo U U' F F' (germMap (germInl h h' U U') (some y)) = F (some y) := by
  rw [germMap_some (germInl h h' U U') hy]
  rfl

/-- A partial map out of a disjoint union of halations, on the second summand. -/
theorem elimHalo_inr {T : Type*} (F : Option h.Y.M → Option T) (F' : Option h'.Y.M → Option T)
    {y : h'.Y.M} (hy : y ∈ U'.1) :
    elimHalo U U' F F' (germMap (germInr h h' U U') (some y)) = F' (some y) := by
  rw [germMap_some (germInr h h' U U') hy]
  rfl

end

section

variable {Z Z' : OpenManifold k} {h : Z.toCat.CoorientedHalation k'}
  {h' : Z'.toCat.CoorientedHalation k'} {k'' : ℕ} {t : Z.toCat.CoorientedHalation k''}
  {t' : Z'.toCat.CoorientedHalation k''} {T : Type*} (i : h.Germ t.Y t.emb.toFun)
  (i' : h'.Germ t'.Y t'.emb.toFun) (F : Option t.Y.M → Option T) (F' : Option t'.Y.M → Option T)

/-- A partial map on the larger halations, on the first summand of the smaller ones. -/
theorem elimHalo_incl_inl {y : h.Y.M} (hy : y ∈ i.nbhd.1) :
    elimHalo (interiorNbhd t.emb) (interiorNbhd t'.emb) F F'
      (germMap (sumIncl i i') (germMap (germInl h h' i.nbhd i'.nbhd) (some y))) =
      F (germMap i (some y)) := by
  rw [← germMap_inl_incl i i' hy, germMap_some i hy,
    elimHalo_inl _ _ _ _ (i.toEmb.range_subset_interior ⟨_, rfl⟩)]

/-- A partial map on the larger halations, on the second summand of the smaller ones. -/
theorem elimHalo_incl_inr {y : h'.Y.M} (hy : y ∈ i'.nbhd.1) :
    elimHalo (interiorNbhd t.emb) (interiorNbhd t'.emb) F F'
      (germMap (sumIncl i i') (germMap (germInr h h' i.nbhd i'.nbhd) (some y))) =
      F' (germMap i' (some y)) := by
  rw [← germMap_inr_incl i i' hy, germMap_some i' hy,
    elimHalo_inr _ _ _ _ (i'.toEmb.range_subset_interior ⟨_, rfl⟩)]

end

/-- Points near the embedded manifold lie in a given neighbourhood. -/
theorem eventually_mem_nbhd {X : SmoothManifoldCat} {h : X.CoorientedHalation k}
    (U : h.emb.NbhdIndex) (x : X.M) : ∀ᶠ y in 𝓝 (h.emb.toFun x), y ∈ U.1 :=
  U.1.isOpen.mem_nhds (U.2.1 ⟨x, rfl⟩)

/-- The disjoint union of two haloed manifolds. -/
def sumObj (A B : HaloedObject n) : HaloedObject n where
  X := (openObj A).sum (openObj B)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := by
    have : CompactSpace (openObj A).toCat.M := A.compactSpace
    have : CompactSpace (openObj B).toCat.M := B.compactSpace
    exact inferInstanceAs (CompactSpace ((openObj A).sum (openObj B)).M)
  boundaryless := ⟨OpenManifold.isInteriorPoint_sum _ _⟩
  halo :=
    { low := sumHalation (Z := openObj A) (Z' := openObj B) A.halo.low B.halo.low A.halo.incl.nbhd
        B.halo.incl.nbhd
      top := sumHalation (Z := openObj A) (Z' := openObj B) A.halo.top B.halo.top
        (interiorNbhd A.halo.top.emb) (interiorNbhd B.halo.top.emb)
      incl := sumIncl (Z := openObj A) (Z' := openObj B) A.halo.incl B.halo.incl }

section

variable {X X' X'' : SmoothManifoldCat} {h : X.CoorientedHalation k} {h' : X'.CoorientedHalation k}
  {h'' : X''.CoorientedHalation k} {x : X.M} {x' : X'.M} {x'' : X''.M}
  {i : Option h.Y.M → Option h'.Y.M}

/-- What holds at the values of a local diffeomorphism of halations near the image of `x` holds near
that of `x'`. -/
theorem IsHaloMapAt.eventually_of_forall (hi : IsHaloMapAt h h' i x x') {P : h'.Y.M → Prop}
    (hP : ∀ᶠ y in 𝓝 (h.emb.toFun x), ∀ z, i (some y) = some z → P z) :
    ∀ᶠ z in 𝓝 (h'.emb.toFun x'), P z := by
  obtain ⟨g, hg, hx, hig, -⟩ := hi
  rw [← hx]
  exact eventually_of_isLocalDiffeomorphAt hg ((hP.and hig).mono fun y hy => hy.1 _ hy.2)

/-- A partial map that extends one of `h` along a local diffeomorphism of halations is one near the
image. -/
theorem IsHaloMapAt.of_comp (hi : IsHaloMapAt h h' i x x') {F : Option h.Y.M → Option h''.Y.M}
    (hF : IsHaloMapAt h h'' F x x'') {G : Option h'.Y.M → Option h''.Y.M}
    (hG : ∀ᶠ y in 𝓝 (h.emb.toFun x), G (i (some y)) = F (some y)) :
    IsHaloMapAt h' h'' G x' x'' := by
  obtain ⟨g, hg, hx, hig, -⟩ := id hi
  have hK : ∀ᶠ y in 𝓝 (h.emb.toFun x), (i (some y)).map hg.localInverse = some y := by
    filter_upwards [hig, hg.localInverse_eventuallyEq_left] with y hy hy'
    rw [hy]
    exact congrArg some hy'
  refine ((hi.symm hK).comp hF).congr (hi.eventually_of_forall ?_)
  filter_upwards [hG, hK] with y hy hy' z hz
  rw [← hz, Function.comp_apply, hy', hy]

end

namespace HaloMap

variable {A B C : HaloedObject n}

/-- The inclusion of the first summand. -/
def inl (A B : HaloedObject n) : HaloMap A (sumObj A B) where
  base := (openObj A).inl (openObj B)
  low := germMap (germInl (Z := openObj A) (Z' := openObj B) _ _ _ _)
  top := germMap (germInl (Z := openObj A) (Z' := openObj B) _ _ _ _)
  contMDiff := ((openObj A).isLocalDiffeomorph_inl (openObj B)).contMDiff
  isHaloMapAt_low := isHaloMapAt_inl (Z := openObj A) (Z' := openObj B) _ _ _ _
  isHaloMapAt_top := isHaloMapAt_inl (Z := openObj A) (Z' := openObj B) _ _ _ _
  incl_comm x := by
    filter_upwards [A.halo.incl.nbhd.1.isOpen.mem_nhds (A.halo.incl.nbhd.2.1 ⟨x, rfl⟩)] with y hy
    exact germMap_inl_incl (Z := openObj A) (Z' := openObj B) A.halo.incl B.halo.incl hy

/-- The inclusion of the second summand. -/
def inr (A B : HaloedObject n) : HaloMap B (sumObj A B) where
  base := (openObj A).inr (openObj B)
  low := germMap (germInr (Z := openObj A) (Z' := openObj B) _ _ _ _)
  top := germMap (germInr (Z := openObj A) (Z' := openObj B) _ _ _ _)
  contMDiff := ((openObj A).isLocalDiffeomorph_inr (openObj B)).contMDiff
  isHaloMapAt_low := isHaloMapAt_inr (Z := openObj A) (Z' := openObj B) _ _ _ _
  isHaloMapAt_top := isHaloMapAt_inr (Z := openObj A) (Z' := openObj B) _ _ _ _
  incl_comm x := by
    filter_upwards [B.halo.incl.nbhd.1.isOpen.mem_nhds (B.halo.incl.nbhd.2.1 ⟨x, rfl⟩)] with y hy
    exact germMap_inr_incl (Z := openObj A) (Z' := openObj B) A.halo.incl B.halo.incl hy

/-- The map out of a disjoint union with given restrictions to the summands. -/
def desc (f : HaloMap A C) (g : HaloMap B C) : HaloMap (sumObj A B) C where
  base := OpenManifold.elim (Z := openObj A) (Z' := openObj B) f.base g.base
  low := elimHalo (Z := openObj A) (Z' := openObj B) _ _ f.low g.low
  top := elimHalo (Z := openObj A) (Z' := openObj B) _ _ f.top g.top
  contMDiff p := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
    · exact ((openObj A).isLocalDiffeomorph_inl (openObj B) z).contMDiffAt_of_comp (f.contMDiff z)
    · exact ((openObj A).isLocalDiffeomorph_inr (openObj B) z).contMDiffAt_of_comp (g.contMDiff z)
  isHaloMapAt_low p := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
    · exact ((inl A B).isHaloMapAt_low z).of_comp (f.isHaloMapAt_low z)
        ((eventually_mem_nbhd _ z).mono fun y hy => elimHalo_inl (Z := openObj A) _ _ _ _ hy)
    · exact ((inr A B).isHaloMapAt_low z).of_comp (g.isHaloMapAt_low z)
        ((eventually_mem_nbhd _ z).mono fun y hy => elimHalo_inr (Z' := openObj B) _ _ _ _ hy)
  isHaloMapAt_top p := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
    · exact ((inl A B).isHaloMapAt_top z).of_comp (f.isHaloMapAt_top z)
        ((eventually_mem_nbhd _ z).mono fun y hy => elimHalo_inl (Z := openObj A) _ _ _ _ hy)
    · exact ((inr A B).isHaloMapAt_top z).of_comp (g.isHaloMapAt_top z)
        ((eventually_mem_nbhd _ z).mono fun y hy => elimHalo_inr (Z' := openObj B) _ _ _ _ hy)
  incl_comm p := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq p
    · refine ((inl A B).isHaloMapAt_low z).eventually_of_forall ?_
      filter_upwards [f.incl_comm z, eventually_mem_nbhd A.halo.incl.nbhd z] with y hy hU w hw
      exact hw ▸ (elimHalo_incl_inl (Z := openObj A) (Z' := openObj B) _ _ _ _ hU).trans
        (hy.trans (congrArg _ (elimHalo_inl (Z := openObj A) _ _ _ _ hU).symm))
    · refine ((inr A B).isHaloMapAt_low z).eventually_of_forall ?_
      filter_upwards [g.incl_comm z, eventually_mem_nbhd B.halo.incl.nbhd z] with y hy hU w hw
      exact hw ▸ (elimHalo_incl_inr (Z := openObj A) (Z' := openObj B) _ _ _ _ hU).trans
        (hy.trans (congrArg _ (elimHalo_inr (Z' := openObj B) _ _ _ _ hU).symm))

end HaloMap

end AdditionalLemmas
