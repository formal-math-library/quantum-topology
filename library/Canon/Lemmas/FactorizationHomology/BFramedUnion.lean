import Mathlib.Topology.ContinuousMap.Algebra
import Canon.FactorizationHomology.BFramedDisk
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.OrientedUnion
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.Manifold.TotalSpaceHomeomorph
import Canon.Lemmas.Topology.VectorBundleHomeomorph

/-!
# Disjoint unions of manifolds with a tangential structure

* `FactorizationHomology.BFrMfld.framingOfLift`: a continuous family of isomorphisms from the
  tangent spaces to the fibres of `E` over a map to `B` is a `B`-framing.
* `FactorizationHomology.BFrMfld.sum`, `inl`, `inr`, `desc`: disjoint unions.
* `FactorizationHomology.BFrMfld.isSymmetricMonoidal_mfldOp`, `isSymmetricMonoidal_diskOp`: the
  manifolds and the disks are symmetric monoidal ∞-categories.
-/

open CategoryTheory Bundle Manifold Topology Set
open scoped ContDiff NNReal

noncomputable section

namespace SmoothMfld

variable {n : ℕ}

/-- The first summand of a disjoint union as an embedding. -/
def sumInl (M N : SmoothMfld n) : M ⟶ M.sum N :=
  homMk Sum.inl IsOpenEmbedding.inl fun x =>
    ⟨inlPartialDiffeomorph M N x, mem_univ x, fun _ _ => rfl⟩

/-- The second summand of a disjoint union as an embedding. -/
def sumInr (M N : SmoothMfld n) : N ⟶ M.sum N :=
  homMk Sum.inr IsOpenEmbedding.inr fun x =>
    ⟨inrPartialDiffeomorph M N x, mem_univ x, fun _ _ => rfl⟩

/-- The tangent map of the first summand keeps the coordinates of a vector. -/
theorem tangentMap_inl (M N : SmoothMfld n)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Sum.inl : M.carrier → (M.sum N).carrier) v = ⟨Sum.inl v.proj, v.2⟩ := by
  refine congrArg (TotalSpace.mk (Sum.inl v.proj)) ?_
  erw [mfderiv_sumInl (p := Sum.inl v.proj)]
  rfl

/-- The tangent map of the second summand keeps the coordinates of a vector. -/
theorem tangentMap_inr (M N : SmoothMfld n)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) :
    tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (Sum.inr : N.carrier → (M.sum N).carrier) v = ⟨Sum.inr v.proj, v.2⟩ := by
  refine congrArg (TotalSpace.mk (Sum.inr v.proj)) ?_
  erw [mfderiv_sumInr]
  rfl

/-- The tangent bundle of a disjoint union is the disjoint union of the tangent bundles. -/
def sumTangentHomeomorph (M N : SmoothMfld n) :
    TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier ⊕
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier ≃ₜ
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (M.sum N).carrier where
  toFun := Sum.elim (fun v => ⟨Sum.inl v.proj, v.2⟩) fun v => ⟨Sum.inr v.proj, v.2⟩
  invFun w := Sum.map (fun x => ⟨x, w.2⟩) (fun y => ⟨y, w.2⟩) w.proj
  left_inv v := by rcases v with v | v <;> rfl
  right_inv w := by rcases w with ⟨x | y, v⟩ <;> rfl
  continuous_toFun := by
    refine Continuous.sumElim ?_ ?_
    · exact ((ContMDiff.inl (n := ∞)).continuous_tangentMap (by simp)).congr (tangentMap_inl M N)
    · exact ((ContMDiff.inr (n := ∞)).continuous_tangentMap (by simp)).congr (tangentMap_inr M N)
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have hp := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : (M.sum N).carrier → Type _)
    have key : ∀ {K : SmoothMfld n} (ι : K.carrier → (M.sum N).carrier)
        (g : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) K.carrier →
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier ⊕
            TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier)
        (r : (M.sum N).carrier → K.carrier), Continuous g →
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ r →
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι →
        IsOpen (range ι) → w.proj ∈ range ι → r ∘ ι = id →
        (∀ v, tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι v =
          ⟨ι v.proj, v.2⟩) →
        (∀ x v, g ⟨x, v⟩ = Sum.map (fun a => ⟨a, v⟩) (fun b => ⟨b, v⟩) (ι x)) →
        ContinuousAt (fun u : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (M.sum N).carrier =>
          Sum.map (fun a => (⟨a, u.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier))
            (fun b => (⟨b, u.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier))
              u.proj) w := by
      intro K ι g r hg hr hι ho hw hri hT hgι
      refine ((hg.comp (hr.continuous_tangentMap (by simp))).continuousAt).congr ?_
      filter_upwards [(ho.preimage hp).mem_nhds hw] with u hu
      obtain ⟨y, v⟩ := u
      obtain ⟨x, rfl⟩ : y ∈ range ι := hu
      have h1 : tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
          ⟨ι x, v⟩ = ⟨x, v⟩ := by
        rw [← hT ⟨x, v⟩, ← tangentMap_comp_at _ (hr.mdifferentiableAt (by simp))
          (hι.mdifferentiableAt (by simp)), hri]
        exact congrFun tangentMap_id _
      simp only [Function.comp_apply, h1]
      exact hgι x v
    rcases hw : w.proj with x | x
    · exact key Sum.inl Sum.inl (Sum.elim id fun _ => x) continuous_inl
        (contMDiff_id.sumElim contMDiff_const) ContMDiff.inl isOpen_range_inl ⟨x, hw.symm⟩ rfl
        (tangentMap_inl M N) fun _ _ => rfl
    · exact key Sum.inr Sum.inr (Sum.elim (fun _ => x) id) continuous_inr
        (contMDiff_const.sumElim contMDiff_id) ContMDiff.inr isOpen_range_inr ⟨x, hw.symm⟩ rfl
        (tangentMap_inr M N) fun _ _ => rfl

end SmoothMfld

namespace FactorizationHomology

/-- Two maps glued along a decomposition `X ⊕ Y ≃ₜ W`, as a function of the two maps, are
continuous for the compact-open topologies. -/
theorem continuous_glue {X Y W Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (e : X ⊕ Y ≃ₜ W) :
    Continuous fun p : C(X, Z) × C(Y, Z) =>
      (⟨Sum.elim p.1 p.2 ∘ e.symm,
        (p.1.continuous.sumElim p.2.continuous).comp e.symm.continuous⟩ : C(W, Z)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : (C(X, Z) × C(Y, Z)) × (X ⊕ Y) => Sum.elim q.1.1 q.1.2 q.2 :=
    ProdSumDom.continuous_prod_sum
      (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd))
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
  exact h.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))

namespace BFrMfld

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A map `f` to `B` and linear isomorphisms of the tangent spaces with the fibres over it that
make a continuous map of total spaces are a `B`-framing. -/
def framingOfLift (M : SmoothMfld n) (f : C(M.carrier, B))
    (L : ∀ x : M.carrier, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] E (f x))
    (hc : Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier =>
      (⟨f v.proj, L v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :
    VectorBundle.TangentialStructure n n 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier E where
  toContinuousMap := f
  triv x := (ContinuousLinearEquiv.prodOfSubsingleton _ _
    (EuclideanSpace.subsingleton_fin_sub le_rfl)).trans (L x)
  isHomeomorph_triv := by
    let φ : ∀ x : M.carrier, (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ×
        EuclideanSpace ℝ (Fin (n - n))) ≃L[ℝ] E (f x) := fun x =>
      (ContinuousLinearEquiv.prodOfSubsingleton _ _
        (EuclideanSpace.subsingleton_fin_sub le_rfl)).trans (L x)
    refine Bundle.isHomeomorph_of_bijective_linear (E₂ := (f : M.carrier → B) *ᵖ E)
      (fun x => (φ x).toLinearEquiv.toLinearMap) (fun x => (φ x).bijective) ?_
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n)) E f).continuous_iff.2
      (Continuous.prodMk (FiberBundle.continuous_proj _ _) ?_)
    exact hc.comp (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous.fst

/-- The isomorphism from a tangent space to the fibre over its image in `B`. -/
def tanEquiv (M : BFrMfld n E) (x : M.carrier) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] E (M.framing.toContinuousMap x) :=
  (ContinuousLinearEquiv.prodOfSubsingleton _ _
    (EuclideanSpace.subsingleton_fin_sub le_rfl)).symm.trans (M.framing.triv x)

/-- The disjoint union of two `B`-framed manifolds. -/
@[reducible] def sum (M N : BFrMfld n E) : BFrMfld n E where
  toSmoothMfld := M.toSmoothMfld.sum N.toSmoothMfld
  framing := framingOfLift _
    ⟨Sum.elim M.framing.toContinuousMap N.framing.toContinuousMap,
      M.framing.toContinuousMap.continuous.sumElim N.framing.toContinuousMap.continuous⟩
    (fun p => match p with
      | Sum.inl x => tanEquiv M x
      | Sum.inr y => tanEquiv N y)
    (((M.lift.continuous.sumElim N.lift.continuous).comp
      (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld).symm.continuous).congr
        fun v => by rcases v with ⟨x | y, v⟩ <;> rfl)

variable (M N : BFrMfld n E)

/-- The framing of a disjoint union restricts to that of the first summand. -/
theorem lift_sum_inl (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    (sum M N).lift (tangent (SmoothMfld.sumInl M.toSmoothMfld N.toSmoothMfld) v) = M.lift v := by
  change (sum M N).lift (tangentMap _ _ Sum.inl v) = _
  erw [SmoothMfld.tangentMap_inl]
  rfl

/-- The framing of a disjoint union restricts to that of the second summand. -/
theorem lift_sum_inr (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) :
    (sum M N).lift (tangent (SmoothMfld.sumInr M.toSmoothMfld N.toSmoothMfld) v) = N.lift v := by
  change (sum M N).lift (tangentMap _ _ Sum.inr v) = _
  erw [SmoothMfld.tangentMap_inr]
  rfl

/-- A morphism from its embedding, length and path. -/
abbrev Hom.mk {M N : BFrMfld n E} (emb : M.toSmoothMfld ⟶ N.toSmoothMfld) (length : C(M.carrier, ℝ≥0))
    (path : C(ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
      TotalSpace (EuclideanSpace ℝ (Fin n)) E))
    (isFibrewiseIso : ∀ t, IsFibrewiseIso (E := E) fun v => path (t, v))
    (path_zero : ∀ v, path (0, v) = M.lift v)
    (path_of_le : ∀ t v, length v.proj ≤ t → path (t, v) = N.lift (tangent emb v)) : Hom M N :=
  ⟨(emb, length, path), isFibrewiseIso, path_zero, path_of_le⟩

/-- An embedding that keeps the framing gives a morphism with the path of length zero. -/
def strictHom {M N : BFrMfld n E} (j : M.toSmoothMfld ⟶ N.toSmoothMfld)
    (h : ∀ v, N.lift (tangent j v) = M.lift v) : M ⟶ N :=
  Hom.mk
    (emb := j)
    (length := 0)
    (path := M.lift.comp ⟨Prod.snd, continuous_snd⟩)
    (isFibrewiseIso := fun _ => isFibrewiseIso_lift M)
    (path_zero := fun _ => rfl)
    (path_of_le := fun _ v _ => (h v).symm)

/-- A morphism after a strict one has the pulled back path. -/
theorem strictHom_comp_path {M N P : BFrMfld n E} (j : M.toSmoothMfld ⟶ N.toSmoothMfld)
    (h : ∀ v, N.lift (tangent j v) = M.lift v) (g : N ⟶ P) (t : ℝ≥0)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    (strictHom j h ≫ g).path (t, v) = g.path (t, tangent j v) :=
  (Hom.compFun_of_le (strictHom j h) g (t := t) (v := v) zero_le).trans
    (congrArg (fun s => g.path (s, tangent j v)) (tsub_zero t))

/-- A morphism after a strict one has the pulled back length. -/
theorem strictHom_comp_length {M N P : BFrMfld n E} (j : M.toSmoothMfld ⟶ N.toSmoothMfld)
    (h : ∀ v, N.lift (tangent j v) = M.lift v) (g : N ⟶ P) (x : M.carrier) :
    (strictHom j h ≫ g).length x = g.length (j x) :=
  zero_add _

/-- The inclusion of the first summand. -/
def inl : M ⟶ sum M N :=
  strictHom (SmoothMfld.sumInl _ _) (lift_sum_inl M N)

/-- The inclusion of the second summand. -/
def inr : N ⟶ sum M N :=
  strictHom (SmoothMfld.sumInr _ _) (lift_sum_inr M N)

/-- The map of tangent bundles of the first summand. -/
theorem tangent_sumInl (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    tangent (SmoothMfld.sumInl M.toSmoothMfld N.toSmoothMfld) v =
      SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld (Sum.inl v) :=
  SmoothMfld.tangentMap_inl _ _ v

/-- The map of tangent bundles of the second summand. -/
theorem tangent_sumInr (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) :
    tangent (SmoothMfld.sumInr M.toSmoothMfld N.toSmoothMfld) v =
      SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld (Sum.inr v) :=
  SmoothMfld.tangentMap_inr _ _ v

variable {M N}

/-- The times and the tangent vectors of a disjoint union. -/
def sumTimeHomeomorph (M N : BFrMfld n E) :
    (ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) ⊕
        (ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) ≃ₜ
      ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sum M N).carrier :=
  Homeomorph.prodSumDistrib.symm.trans
    ((Homeomorph.refl ℝ≥0).prodCongr
      (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld))

/-- Two morphisms with disjoint images are the restrictions of one out of the disjoint
union. -/
theorem exists_desc {Z : BFrMfld n E} (f : M ⟶ Z) (g : N ⟶ Z)
    (h : Disjoint (range f.emb) (range g.emb)) :
    ∃ k : sum M N ⟶ Z, inl M N ≫ k = f ∧ inr M N ≫ k = g := by
  have hd := SmoothMfld.isLocalDiffeomorph_sumElim f.emb g.emb
  have he : IsOpenEmbedding
      (Sum.elim f.emb g.emb : (M.toSmoothMfld.sum N.toSmoothMfld).carrier → Z.carrier) :=
    .of_continuous_injective_isOpenMap hd.contMDiff.continuous
      (Function.Injective.sumElim f.emb.2.1.injective g.emb.2.1.injective fun a b hab =>
        disjoint_left.1 h ⟨a, rfl⟩ ⟨b, hab.symm⟩) hd.isOpenMap
  let j : (sum M N).toSmoothMfld ⟶ Z.toSmoothMfld := SmoothMfld.homMk _ he hd
  have hl : ∀ v, tangent j (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld
      (Sum.inl v)) = tangent f.emb v := fun v =>
    (congrArg (tangent j) (tangent_sumInl M N v).symm).trans
      (tangent_comp (SmoothMfld.sumInl _ _) j v).symm
  have hr : ∀ v, tangent j (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld
      (Sum.inr v)) = tangent g.emb v := fun v =>
    (congrArg (tangent j) (tangent_sumInr M N v).symm).trans
      (tangent_comp (SmoothMfld.sumInr _ _) j v).symm
  let k : sum M N ⟶ Z :=
    Hom.mk (emb := j)
      (length := ⟨Sum.elim f.length g.length, f.length.continuous.sumElim g.length.continuous⟩)
      (path := ⟨Sum.elim f.path g.path ∘ (sumTimeHomeomorph M N).symm,
        (f.path.continuous.sumElim g.path.continuous).comp
          (sumTimeHomeomorph M N).symm.continuous⟩)
      (isFibrewiseIso := fun t p => by
        rcases p with x | y
        · exact f.isFibrewiseIso t x
        · exact g.isFibrewiseIso t y)
      (path_zero := fun v => by
        rcases v with ⟨x | y, v⟩
        · exact f.path_zero ⟨x, v⟩
        · exact g.path_zero ⟨y, v⟩)
      (path_of_le := fun t v ht => by
        rcases v with ⟨x | y, v⟩
        · exact (f.path_of_le t ⟨x, v⟩ ht).trans (congrArg Z.lift (hl ⟨x, v⟩).symm)
        · exact (g.path_of_le t ⟨y, v⟩ ht).trans (congrArg Z.lift (hr ⟨y, v⟩).symm))
  refine ⟨k, Hom.ext rfl (ContinuousMap.ext fun x => strictHom_comp_length _ _ k x)
    (ContinuousMap.ext fun ⟨t, v⟩ => ?_), Hom.ext rfl
      (ContinuousMap.ext fun x => strictHom_comp_length _ _ k x)
        (ContinuousMap.ext fun ⟨t, v⟩ => ?_)⟩
  · exact (strictHom_comp_path _ _ k t v).trans
      (congrArg (fun w => k.path (t, w)) (tangent_sumInl M N v))
  · exact (strictHom_comp_path _ _ k t v).trans
      (congrArg (fun w => k.path (t, w)) (tangent_sumInr M N v))

/-- A morphism out of a disjoint union is determined by its restrictions. -/
theorem ext_inl_inr {Z : BFrMfld n E} {k k' : sum M N ⟶ Z}
    (h : inl M N ≫ k = inl M N ≫ k') (h' : inr M N ≫ k = inr M N ≫ k') : k = k' := by
  refine Hom.ext (SmoothMfld.hom_ext ?_) (ContinuousMap.ext ?_) (ContinuousMap.ext ?_)
  · rintro (x | y)
    · exact congrArg (fun a : M ⟶ Z => a.emb x) h
    · exact congrArg (fun a : N ⟶ Z => a.emb y) h'
  · rintro (x | y)
    · exact (strictHom_comp_length _ _ k x).symm.trans
        ((congrArg (fun a : M ⟶ Z => a.length x) h).trans (strictHom_comp_length _ _ k' x))
    · exact (strictHom_comp_length _ _ k y).symm.trans
        ((congrArg (fun a : N ⟶ Z => a.length y) h').trans (strictHom_comp_length _ _ k' y))
  · rintro ⟨t, v⟩
    obtain ⟨v | v, rfl⟩ :=
      (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld).surjective v
    · rw [← tangent_sumInl]
      exact (strictHom_comp_path _ _ k t v).symm.trans
        ((congrArg (fun a : M ⟶ Z => a.path (t, v)) h).trans (strictHom_comp_path _ _ k' t v))
    · rw [← tangent_sumInr]
      exact (strictHom_comp_path _ _ k t v).symm.trans
        ((congrArg (fun a : N ⟶ Z => a.path (t, v)) h').trans (strictHom_comp_path _ _ k' t v))

/-- Restriction to the two summands is a topological embedding of the spaces of morphisms. -/
theorem isEmbedding_inl_inr (M N Z : BFrMfld n E) :
    IsEmbedding fun k : sum M N ⟶ Z => (inl M N ≫ k, inr M N ≫ k) := by
  have hc : Continuous fun k : sum M N ⟶ Z => (inl M N ≫ k, inr M N ≫ k) :=
    ((continuous_comp M (sum M N) Z).comp (continuous_const.prodMk continuous_id)).prodMk
      ((continuous_comp N (sum M N) Z).comp (continuous_const.prodMk continuous_id))
  refine ⟨⟨le_antisymm hc.le_induced ?_⟩, fun k k' h =>
    ext_inl_inr (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have := locallyCompactSpace_tangentBundle M
  have := locallyCompactSpace_tangentBundle N
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M.carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N.carrier
  let G : (M ⟶ Z) × (N ⟶ Z) → _ := fun p =>
    ((⟨Sum.elim (Hom.data p.1).1 (Hom.data p.2).1 ∘
          (SmoothMfld.sumTangentHomeomorph M.toSmoothMfld N.toSmoothMfld).symm,
        ((Hom.data p.1).1.continuous.sumElim (Hom.data p.2).1.continuous).comp
          (Homeomorph.continuous _)⟩ :
      C(TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sum M N).carrier,
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Z.carrier)),
      (⟨Sum.elim p.1.length p.2.length ∘ (Homeomorph.refl _).symm,
        (p.1.length.continuous.sumElim p.2.length.continuous).comp (Homeomorph.continuous _)⟩ :
          C((sum M N).carrier, ℝ≥0)),
      (⟨Sum.elim p.1.path p.2.path ∘ (sumTimeHomeomorph M N).symm,
        (p.1.path.continuous.sumElim p.2.path.continuous).comp (Homeomorph.continuous _)⟩ :
          C(ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sum M N).carrier,
            TotalSpace (EuclideanSpace ℝ (Fin n)) E)))
  have h1 := (continuous_data M Z).comp (continuous_fst (Y := N ⟶ Z))
  have h2 := (continuous_data N Z).comp (continuous_snd (X := M ⟶ Z))
  have hG : Continuous G :=
    ((continuous_glue _).comp (h1.fst.prodMk h2.fst)).prodMk
      (((continuous_glue (Homeomorph.refl (M.carrier ⊕ N.carrier))).comp
          (h1.snd.fst.prodMk h2.snd.fst)).prodMk
        ((continuous_glue _).comp (h1.snd.snd.prodMk h2.snd.snd)))
  refine continuous_iff_le_induced.1 ?_
  have hk : (fun k : sum M N ⟶ Z => Hom.data k) =
      G ∘ fun k : sum M N ⟶ Z => (inl M N ≫ k, inr M N ≫ k) := by
    funext k
    refine Prod.ext (ContinuousMap.ext fun v => ?_)
      (Prod.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨t, v⟩ => ?_))
    · rcases v with ⟨x | y, v⟩
      · exact ((tangent_comp (SmoothMfld.sumInl _ _) k.emb ⟨x, v⟩).trans
          (congrArg (tangent k.emb) (tangent_sumInl M N ⟨x, v⟩))).symm
      · exact ((tangent_comp (SmoothMfld.sumInr _ _) k.emb ⟨y, v⟩).trans
          (congrArg (tangent k.emb) (tangent_sumInr M N ⟨y, v⟩))).symm
    · rcases p with x | y
      · exact (strictHom_comp_length (SmoothMfld.sumInl _ _) (lift_sum_inl M N) k x).symm
      · exact (strictHom_comp_length (SmoothMfld.sumInr _ _) (lift_sum_inr M N) k y).symm
    · rcases v with ⟨x | y, v⟩
      · exact ((strictHom_comp_path _ _ k t ⟨x, v⟩).trans
          (congrArg (fun w => k.path (t, w)) (tangent_sumInl M N ⟨x, v⟩))).symm
      · exact ((strictHom_comp_path _ _ k t ⟨y, v⟩).trans
          (congrArg (fun w => k.path (t, w)) (tangent_sumInr M N ⟨y, v⟩))).symm
  change @Continuous _ _ (.induced (fun k : sum M N ⟶ Z => (inl M N ≫ k, inr M N ≫ k))
    inferInstance) _ fun k : sum M N ⟶ Z => Hom.data k
  rw [hk]
  exact continuous_def.2 fun S hS => ⟨_, hS.preimage hG, rfl⟩

/-- The underlying map of a morphism is injective. -/
theorem injective_points_map {M N : BFrMfld n E} (f : M ⟶ N) :
    Function.Injective ((points n E).map f) :=
  f.emb.2.1.injective

/-- The disjoint union of two manifolds is one in the topological category. -/
theorem isBinaryDisjointUnion (M N : BFrMfld n E) :
    InfinityCat.IsBinaryDisjointUnion (points n E) M N (sum M N) (inl M N) (inr M N) := by
  refine ⟨⟨injective_points_map _, injective_points_map _⟩, disjoint_left.2 ?_,
    eq_univ_of_forall ?_, fun Z => isEmbedding_inl_inr M N Z,
    fun Z f g _ _ h => exists_desc f g h⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · rintro (x | y)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

variable (n E) in
/-- The empty manifold with its only framing. -/
def empty : BFrMfld n E where
  toSmoothMfld := SmoothMfld.empty n
  framing :=
    have : IsEmpty (SmoothMfld.empty n).carrier := inferInstanceAs (IsEmpty Empty)
    framingOfLift _ ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun x => isEmptyElim x)
      (continuous_iff_continuousAt.2 fun v => isEmptyElim v.proj)

/-- The empty manifold has no point. -/
theorem isEmpty_empty : IsEmpty (empty n E).carrier := inferInstanceAs (IsEmpty Empty)

/-- A manifold without points has exactly one morphism to every manifold. -/
theorem nonempty_unique_hom_of_isEmpty (M Z : BFrMfld n E) [IsEmpty M.carrier] :
    Nonempty (Unique (M ⟶ Z)) := by
  refine ⟨{ default :=
      (Hom.mk
        (emb := SmoothMfld.homMk isEmptyElim
          (.of_continuous_injective_isOpenMap continuous_of_discreteTopology
            (fun x => isEmptyElim x) fun U _ => by
              rw [U.eq_empty_of_isEmpty, image_empty]; exact isOpen_empty)
          fun x => isEmptyElim x)
        (length := 0)
        (path := M.lift.comp ⟨Prod.snd, continuous_snd⟩)
        (isFibrewiseIso := fun _ x => isEmptyElim x)
        (path_zero := fun v => isEmptyElim v.proj)
        (path_of_le := fun _ v _ => isEmptyElim v.proj))
            uniq := fun f => Hom.ext (SmoothMfld.hom_ext fun x => isEmptyElim x)
              (ContinuousMap.ext fun x => isEmptyElim x)
              (ContinuousMap.ext fun p => isEmptyElim p.2.proj) }⟩

/-- A manifold without points is a union of no disks. -/
theorem isDiskUnion_of_isEmpty (M : BFrMfld n E) [IsEmpty M.carrier] : IsDiskUnion M :=
  ⟨0, Fin.elim0, fun a => a.elim0, eq_univ_of_forall fun x => isEmptyElim x⟩

/-- The disjoint union of two unions of disks is a union of disks. -/
theorem isDiskUnion_sum {M N : BFrMfld n E} (hM : IsDiskUnion M) (hN : IsDiskUnion N) :
    IsDiskUnion (sum M N) := by
  obtain ⟨k, ι, hd, hc⟩ := hM
  obtain ⟨l, κ, hd', hc'⟩ := hN
  let e : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
  let j : Fin k ⊕ Fin l → (SmoothMfld.euclidean n ⟶ (sum M N).toSmoothMfld) :=
    Sum.elim (fun a => ι a ≫ SmoothMfld.sumInl M.toSmoothMfld N.toSmoothMfld)
      fun b => κ b ≫ SmoothMfld.sumInr M.toSmoothMfld N.toSmoothMfld
  refine ⟨k + l, j ∘ e.symm, fun a b hab => ?_, eq_univ_of_forall fun p => ?_⟩
  · have : Pairwise fun a b => Disjoint (range (j a)) (range (j b)) := by
      rintro (a | a) (b | b) hab <;> refine disjoint_left.2 ?_ <;>
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      · exact disjoint_left.1 (hd fun h => hab (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inl_injective hy⟩
      · exact Sum.inr_ne_inl hy
      · exact Sum.inl_ne_inr hy
      · exact disjoint_left.1 (hd' fun h => hab (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inr_injective hy⟩
    exact this fun h => hab (e.symm.injective h)
  · rcases p with x | x
    · obtain ⟨a, y, hy⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ a, range (ι a))
      refine mem_iUnion.2 ⟨e (Sum.inl a), y, ?_⟩
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact congrArg Sum.inl hy
    · obtain ⟨a, y, hy⟩ := mem_iUnion.1 (hc' ▸ mem_univ x : x ∈ ⋃ a, range (κ a))
      refine mem_iUnion.2 ⟨e (Sum.inr a), y, ?_⟩
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact congrArg Sum.inr hy

variable (n E)

/-- The `B`-framed manifolds, with disjoint union, are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_mfldOp : InfinityCat.IsSymmetricMonoidal (mfldOp n E).2 :=
  InfinityCat.OperadicNerve.isSymmetricMonoidal_proj (points n E) continuous_comp
    ⟨empty n E, isEmpty_empty (n := n) (E := E),
      fun Z => have := isEmpty_empty (n := n) (E := E)
        nonempty_unique_hom_of_isEmpty (empty n E) Z⟩
    fun A C => ⟨sum A C, inl A C, inr A C, isBinaryDisjointUnion A C⟩

/-- The `B`-framed disks, with disjoint union, are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_diskOp :
    InfinityCat.IsSymmetricMonoidal (diskOp n E).2 :=
  have := isEmpty_empty (n := n) (E := E)
  InfinityCat.OperadicNerve.isSymmetricMonoidal_memberSubcomplex (points n E) continuous_comp
    IsDiskUnion
    ⟨empty n E, isDiskUnion_of_isEmpty _, isEmpty_empty (n := n) (E := E),
      fun Z => nonempty_unique_hom_of_isEmpty (empty n E) Z⟩
    fun A C hA hC => ⟨sum A C, inl A C, inr A C, isDiskUnion_sum hA hC, isBinaryDisjointUnion A C⟩

end BFrMfld

end FactorizationHomology
