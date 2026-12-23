import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.NNReal.Lemmas
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Geometry.Manifold.VectorBundle.TangentialStructure
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.FullSubcomplex

/-!
# Manifolds and disks with a tangential structure

A tangential structure is given by a space `B` with a vector bundle `E` of rank `n` on it, the
pullback of the universal bundle along a map from `B` to the classifying space of `O(n)`.  A
manifold of dimension `n` has a `B`-framing when it comes with a map to `B` and an isomorphism
of its tangent bundle with the pullback of `E`.

A morphism of `B`-framed manifolds is an open smooth embedding `j` with a homotopy of
`B`-framings from that of the source to the one pulled back along `j`.  The homotopy is a path
that carries its length at each point of the source, so that composition, which puts one path
after the other, is strictly associative and unital, and embeddings of disjoint manifolds are
glued without change.  Read as a family of bundle maps `TM → E`, a `B`-framing at time `t` is a
continuous map of total spaces that is a linear isomorphism on every tangent space.

## Main definitions

* `FactorizationHomology.BFrMfld n E`: manifolds of dimension `n` with a `B`-framing.
* `FactorizationHomology.BFrMfld.Hom`: their embeddings with homotopies of `B`-framings, a
  topological category.
* `FactorizationHomology.BFrMfld.mfldOp n E`: the symmetric monoidal ∞-category of `B`-framed
  manifolds, as an operadic nerve over pointed finite sets.
* `FactorizationHomology.BFrMfld.diskOp n E`: its full subcategory of disjoint unions of
  Euclidean spaces.
* `FactorizationHomology.BFrMfld.framedDiskOp n`: the case of a point with the trivial bundle.
-/

open CategoryTheory Bundle Manifold Topology Simplicial
open scoped ContDiff NNReal

noncomputable section

namespace FactorizationHomology

variable (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A `B`-framed manifold of dimension `n`, where the tangential structure is the rank `n`
vector bundle `E` on the space `B`: a smooth manifold without boundary with a finite good cover,
and on it a continuous map `f` to `B` with an isomorphism of vector bundles from the tangent
bundle onto the pullback of `E` along `f`.

See more: ayala-francis-primer p.7
Convention: a map B → BO(n) is given by the vector bundle of rank n that it classifies; manifolds are finitary and Hausdorff, as in the source's terminology. -/
structure BFrMfld extends SmoothMfld n where
  /-- The map to `B` and the isomorphism of the tangent bundle with the pullback of `E`. -/
  framing : VectorBundle.TangentialStructure n n 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    toSmoothMfld.carrier E

namespace BFrMfld

variable {n E}

theorem continuous_lift (M : BFrMfld n E) :
    Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier =>
      (⟨M.framing.toContinuousMap v.proj, M.framing.triv v.proj (v.2, 0)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
  have h0 : Continuous fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier =>
      (⟨v.proj, (v.2, 0)⟩ : TotalSpace
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)))
        ((TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M.carrier → Type _) ×ᵇ
          Bundle.Trivial M.carrier (EuclideanSpace ℝ (Fin (n - n))))) := by
    refine (FiberBundle.Prod.isInducing_diag _ _ _ _).continuous_iff.2
      (Continuous.prodMk continuous_id ?_)
    exact (Bundle.Trivial.homeomorphProd M.carrier _).symm.continuous.comp
      ((FiberBundle.continuous_proj _ _).prodMk continuous_const)
  exact (Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E M.framing.toContinuousMap).comp
    (M.framing.isHomeomorph_triv.continuous.comp h0)

/-- The bundle map `TM → E` of a `B`-framed manifold, over its map to `B`. -/
def lift (M : BFrMfld n E) :
    C(TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  ⟨_, continuous_lift M⟩

/-- A map from the tangent bundle of `M` to `E` is *fibrewise an isomorphism* if it sends every
tangent space linearly and bijectively onto a fibre of `E`. -/
def IsFibrewiseIso {M : SmoothMfld n}
    (Φ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier →
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) : Prop :=
  ∀ x : M.carrier, ∃ (b : B) (L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ] E b),
    ∀ v, Φ ⟨x, v⟩ = ⟨b, L v⟩

theorem isFibrewiseIso_lift (M : BFrMfld n E) : IsFibrewiseIso (E := E) M.lift := by
  have hR : Subsingleton (EuclideanSpace ℝ (Fin (n - n))) := by
    rw [Nat.sub_self]; infer_instance
  let p (x : M.carrier) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x ≃L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x × EuclideanSpace ℝ (Fin (n - n)) :=
    { toFun := fun v => (v, 0)
      invFun := Prod.fst
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_smul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  exact fun x => ⟨_, (p x).trans (M.framing.triv x), fun _ => rfl⟩

/-- The map of tangent bundles of a smooth embedding. -/
def tangent {M N : SmoothMfld n} (j : M ⟶ N) :
    C(TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) :=
  ⟨tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) j,
    j.2.2.contMDiff.continuous_tangentMap (by simp)⟩

theorem mdifferentiable_hom {M N : SmoothMfld n} (j : M ⟶ N) :
    MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) j :=
  j.2.2.contMDiff.mdifferentiable (by simp)

theorem tangent_id (M : SmoothMfld n) (v) : tangent (𝟙 M) v = v :=
  congrFun tangentMap_id v

theorem tangent_comp {M N P : SmoothMfld n} (j : M ⟶ N) (k : N ⟶ P) (v) :
    tangent (j ≫ k) v = tangent k (tangent j v) :=
  tangentMap_comp_at _ (mdifferentiable_hom k _) (mdifferentiable_hom j _)

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
theorem IsFibrewiseIso.comp_tangent {M N : SmoothMfld n} (j : M ⟶ N)
    {Φ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier →
      TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (h : IsFibrewiseIso Φ) : IsFibrewiseIso (E := E) (M := M) fun v => Φ (tangent j v) := by
  intro x
  obtain ⟨b, L, hL⟩ := h (j x)
  refine ⟨b, (j.2.2.mfderivToContinuousLinearEquiv (by simp) x).trans L, fun v => ?_⟩
  exact (hL _).trans (congrArg (fun w => (⟨b, L w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))
    (DFunLike.congr_fun (j.2.2.mfderivToContinuousLinearEquiv_coe (by simp) x) v).symm)

/-- An embedding of `B`-framed manifolds: an open smooth embedding with a path of `B`-framings
of the source, from the one it has to the one pulled back along the embedding, and with a length
that depends continuously on the point.  From the length on the path stays at its end.  These
are the points of the space of morphisms, which is `BFrMfld.instTopologicalSpaceHom`. -/
def Hom (M N : BFrMfld n E) : Type :=
  {p : (M.toSmoothMfld ⟶ N.toSmoothMfld) × C(M.carrier, ℝ≥0) ×
      C(ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) //
    (∀ t, IsFibrewiseIso (E := E) fun v => p.2.2 (t, v)) ∧ (∀ v, p.2.2 (0, v) = M.lift v) ∧
      ∀ t v, p.2.1 v.proj ≤ t → p.2.2 (t, v) = N.lift (tangent p.1 v)}

namespace Hom

variable {M N P Q : BFrMfld n E}

/-- The embedding. -/
abbrev emb (f : Hom M N) : M.toSmoothMfld ⟶ N.toSmoothMfld := f.1.1

/-- The length of the path at each point; it is constant afterwards. -/
abbrev length (f : Hom M N) : C(M.carrier, ℝ≥0) := f.1.2.1

/-- The framings at the times `t`, as maps of total spaces. -/
abbrev path (f : Hom M N) : C(ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
    TotalSpace (EuclideanSpace ℝ (Fin n)) E) := f.1.2.2

/-- At every time the path is an isomorphism on each tangent space. -/
theorem isFibrewiseIso (f : Hom M N) : ∀ t, IsFibrewiseIso (E := E) fun v => f.path (t, v) :=
  f.2.1

/-- The path starts at the framing of the source. -/
theorem path_zero (f : Hom M N) : ∀ v, f.path (0, v) = M.lift v :=
  f.2.2.1

/-- From the end of the path on it is the framing pulled back along the embedding. -/
theorem path_of_le (f : Hom M N) :
    ∀ t v, f.length v.proj ≤ t → f.path (t, v) = N.lift (tangent f.emb v) :=
  f.2.2.2

/-- Morphisms with the same embedding, length and path are equal. -/
@[ext]
theorem ext {f g : Hom M N} (h₁ : f.emb = g.emb) (h₂ : f.length = g.length)
    (h₃ : f.path = g.path) : f = g :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- The identity, with the path of length zero. -/
protected def id (M : BFrMfld n E) : Hom M M :=
  ⟨(𝟙 _, 0, M.lift.comp ⟨Prod.snd, continuous_snd⟩), fun _ => isFibrewiseIso_lift M,
    fun _ => rfl, fun _ v _ => (congrArg M.lift (tangent_id _ v)).symm⟩

/-- The value at `(t, v)` of the first path followed by the second, pulled back along the first
embedding. -/
def compFun (f : Hom M N) (g : Hom N P)
    (p : ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  if p.1 ≤ f.length p.2.proj then f.path p
  else g.path (p.1 - f.length p.2.proj, tangent f.emb p.2)

theorem compFun_of_le (f : Hom M N) (g : Hom N P) {t : ℝ≥0}
    {v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier} (h : f.length v.proj ≤ t) :
    compFun f g (t, v) = g.path (t - f.length v.proj, tangent f.emb v) := by
  rcases h.eq_or_lt with h' | h'
  · simp [compFun, ← h', f.path_of_le _ v le_rfl, g.path_zero]
  · exact if_neg h'.not_ge

theorem continuous_compFun (f : Hom M N) (g : Hom N P) : Continuous (compFun f g) := by
  refine Continuous.if_le f.path.continuous
    (g.path.continuous.comp ((continuous_fst.sub ?_).prodMk
      ((tangent f.emb).continuous.comp continuous_snd))) continuous_fst ?_ ?_
  · exact f.length.continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  · exact f.length.continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  intro p hp
  change f.path p = g.path (p.1 - f.length p.2.proj, tangent f.emb p.2)
  rw [hp, tsub_self, g.path_zero, ← f.path_of_le p.1 p.2 hp.ge]

theorem isFibrewiseIso_compFun (f : Hom M N) (g : Hom N P) (t : ℝ≥0) :
    IsFibrewiseIso (E := E) fun v => compFun f g (t, v) := fun x => by
  by_cases h : t ≤ f.length x
  · simpa [compFun, h] using f.isFibrewiseIso t x
  · simpa [compFun, h] using (g.isFibrewiseIso (t - f.length x)).comp_tangent f.emb x

theorem compFun_zero (f : Hom M N) (g : Hom N P) (v) : compFun f g (0, v) = M.lift v :=
  (if_pos zero_le).trans (f.path_zero v)

theorem compFun_end (f : Hom M N) (g : Hom N P) (t : ℝ≥0)
    (v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier)
    (h : f.length v.proj + g.length (f.emb v.proj) ≤ t) :
    compFun f g (t, v) = P.lift (tangent (f.emb ≫ g.emb) v) := by
  rw [compFun_of_le f g ((le_self_add).trans h),
    g.path_of_le _ (tangent f.emb v) (le_tsub_of_add_le_left h), tangent_comp]

/-- The composite: the embeddings are composed and the lengths added. -/
protected def comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  ⟨(f.emb ≫ g.emb, f.length + g.length.comp ⟨f.emb, f.emb.2.1.continuous⟩,
      ⟨compFun f g, continuous_compFun f g⟩),
    isFibrewiseIso_compFun f g, compFun_zero f g, compFun_end f g⟩

theorem comp_path_apply (f : Hom M N) (g : Hom N P) (p) :
    (f.comp g).path p = compFun f g p := rfl

theorem id_comp (f : Hom M N) : (Hom.id M).comp f = f := by
  refine Hom.ext (Category.id_comp _) (zero_add _) (ContinuousMap.ext fun ⟨t, v⟩ => ?_)
  change compFun (Hom.id M) f (t, v) = _
  rw [compFun_of_le _ _ zero_le]
  change f.path (t - 0, tangent (𝟙 _) v) = _
  rw [tsub_zero, tangent_id]

theorem comp_id (f : Hom M N) : f.comp (Hom.id N) = f := by
  refine Hom.ext (Category.comp_id _) (add_zero _) (ContinuousMap.ext fun ⟨t, v⟩ => ?_)
  by_cases h : t ≤ f.length v.proj
  · exact if_pos h
  · exact (if_neg h).trans (f.path_of_le t v (le_of_not_ge h)).symm

theorem comp_assoc (f : Hom M N) (g : Hom N P) (h : Hom P Q) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext (Category.assoc _ _ _) (add_assoc _ _ _) (ContinuousMap.ext fun ⟨t, v⟩ => ?_)
  change compFun (f.comp g) h (t, v) = compFun f (g.comp h) (t, v)
  rcases le_total t (f.length v.proj) with h₁ | h₁
  · have h₂ : t ≤ (f.comp g).length v.proj := h₁.trans le_self_add
    simp [compFun, h₁, h₂, comp_path_apply]
  rw [compFun_of_le f _ h₁, comp_path_apply]
  rcases le_total t ((f.comp g).length v.proj) with h₂ | h₂
  · rw [compFun, if_pos h₂, comp_path_apply, compFun_of_le f g h₁]
    exact (if_pos (tsub_le_iff_left.2 h₂)).symm
  · rw [compFun_of_le (f.comp g) h h₂,
      compFun_of_le g h (v := tangent f.emb v) (le_tsub_of_add_le_left h₂)]
    change h.path (t - (f.length v.proj + g.length (f.emb v.proj)), tangent (f.emb ≫ g.emb) v) = _
    rw [tangent_comp, tsub_add_eq_tsub_tsub]
    rfl

/-- What the topology of the space of embeddings sees: the map of tangent bundles, the length
and the path. -/
def data (f : Hom M N) :
    C(TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier) × C(M.carrier, ℝ≥0) ×
      C(ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier,
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  (tangent f.emb, f.length, f.path)

end Hom

/-- The category of `B`-framed manifolds. -/
instance instCategory : Category.{0} (BFrMfld n E) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

/-- The topology on the space of embeddings of `B`-framed manifolds: the compact-open one on the
maps of tangent bundles, on the lengths and on the paths. -/
instance instTopologicalSpaceHom (M N : BFrMfld n E) : TopologicalSpace (M ⟶ N) :=
  .induced Hom.data inferInstance

theorem continuous_data (M N : BFrMfld n E) : Continuous fun f : M ⟶ N => Hom.data f :=
  continuous_induced_dom

theorem locallyCompactSpace_tangentBundle (M : BFrMfld n E) :
    LocallyCompactSpace (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) :=
  have : LocallyCompactSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
    inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
  ChartedSpace.locallyCompactSpace
    (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) _

theorem continuous_comp (M N P : BFrMfld n E) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 := by
  have := locallyCompactSpace_tangentBundle M
  have := locallyCompactSpace_tangentBundle N
  have hf := (continuous_data M N).comp (continuous_fst (Y := N ⟶ P))
  have hg := (continuous_data N P).comp (continuous_snd (X := M ⟶ N))
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M.carrier
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · refine (ContinuousMap.continuous_comp'.comp (hf.fst.prodMk hg.fst)).congr fun p => ?_
    exact ContinuousMap.ext fun v => (tangent_comp p.1.emb p.2.emb v).symm
  · have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M.carrier
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N.carrier
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine (continuous_eval.comp ((hf.snd.fst.comp continuous_fst).prodMk continuous_snd)).add
      (continuous_eval.comp ((hg.snd.fst.comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj _ _).comp (continuous_eval.comp
          ((hf.fst.comp continuous_fst).prodMk
            ((Bundle.contMDiff_zeroSection ℝ
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M.carrier → Type _)
              (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := 0)).continuous.comp
                continuous_snd))))))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hl : Continuous fun q : ((M ⟶ N) × (N ⟶ P)) ×
        (ℝ≥0 × TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier) =>
        q.1.1.length q.2.2.proj :=
      continuous_eval.comp ((hf.snd.fst.comp continuous_fst).prodMk
        ((FiberBundle.continuous_proj _ _).comp continuous_snd.snd))
    refine Continuous.if_le (continuous_eval.comp
        ((hf.snd.snd.comp continuous_fst).prodMk continuous_snd))
      (continuous_eval.comp ((hg.snd.snd.comp continuous_fst).prodMk
        ((continuous_snd.fst.sub hl).prodMk
          (continuous_eval.comp ((hf.fst.comp continuous_fst).prodMk continuous_snd.snd)))))
      continuous_snd.fst hl ?_
    intro q hq
    change q.1.1.path q.2 =
      q.1.2.path (q.2.1 - q.1.1.length q.2.2.proj, tangent q.1.1.emb q.2.2)
    rw [hq, tsub_self, q.1.2.path_zero, ← q.1.1.path_of_le q.2.1 q.2.2 hq.ge]

variable (n E)

/-- The underlying sets and maps, with the framings and the paths forgotten. -/
def points : BFrMfld n E ⥤ Type where
  obj M := M.carrier
  map f := ↾⇑f.emb

/-- The symmetric monoidal ∞-category `Mfld_n^B` of `B`-framed manifolds, the tensor product
being disjoint union: a simplicial set with its map to the nerve of pointed finite sets.  An
object over `⟨1⟩` is a `B`-framed manifold; a morphism is an open embedding with a homotopy from
the framing of the source to the one pulled back, and the higher simplices record the homotopies
in these spaces of embeddings.  A vertex over `⟨k⟩` is a family of `k` manifolds, and a morphism
out of it sends members by embeddings with disjoint images.

See more: ayala-francis-primer p.7
See more: ayala-francis-primer p.6; ayala-francis-primer p.7
Convention: the operadic nerve of the topological category whose embeddings carry paths with a length, so composition is strict; the spaces of embeddings have the compact-open topology on differentials and on paths, so are of class C¹. -/
def mfldOp : Σ X : SSet.{1}, X ⟶ InfinityCat.NFin.{1} :=
  ⟨InfinityCat.OperadicNerve (points n E) continuous_comp,
    InfinityCat.OperadicNerve.proj (points n E) continuous_comp⟩

variable {n E}

/-- A manifold is a *union of disks* if finitely many, possibly no, open embeddings of `ℝ^n`
cover it with pairwise disjoint images. -/
def IsDiskUnion (M : BFrMfld n E) : Prop :=
  ∃ (k : ℕ) (j : Fin k → (SmoothMfld.euclidean n ⟶ M.toSmoothMfld)),
    Pairwise (fun a b => Disjoint (Set.range (j a)) (Set.range (j b))) ∧
      ⋃ a, Set.range (j a) = Set.univ

variable (n E)

/-- The full simplicial subset of `Mfld_n^B` spanned by the families each of whose members is,
as a manifold, a disjoint union of finitely many copies of `ℝ^n`. -/
def diskSubcomplex : (mfldOp n E).1.Subcomplex :=
  InfinityCat.fullSubcomplex (mfldOp n E).1
    {S | ∀ i, IsDiskUnion ((InfinityCat.OperadicNerve.family S).2 i)}

/-- The symmetric monoidal ∞-category `Disk_n^B` of `B`-framed disks: the full simplicial subset
of `Mfld_n^B` spanned by the families each of whose members is, as a manifold, a disjoint union
of finitely many copies of `ℝ^n`, the empty one included, with its map to the nerve of pointed
finite sets, the restriction of that of `Mfld_n^B`.  Each copy carries the `B`-framing that the
member gives it, and any framing occurs.

See more: ayala-francis-primer p.11
See more: ayala-francis-factorization-homology p.9; ayala-francis-primer p.11 ; ayala-francis-factorization-homology p.9
Convention: B is a space with the rank n vector bundle E that the map B → BO(n) classifies; only finite disjoint unions count. -/
def diskOp : Σ X : SSet.{1}, X ⟶ InfinityCat.NFin.{1} :=
  ⟨(diskSubcomplex n E : SSet.{1}), (diskSubcomplex n E).ι ≫ (mfldOp n E).2⟩

/-- The symmetric monoidal ∞-category `Disk_n^fr` of framed disks: the `B`-framed disks for `B`
a point with its trivial bundle of rank `n`, so that a framing is a trivialisation of the
tangent bundle and each copy of `ℝ^n` may carry any of them.

See more: ayala-francis-primer p.11; ayala-francis-primer p.11
Convention: the base point of BO(n) is given by the bundle that it classifies, the trivial bundle on a point. -/
def framedDiskOp : Σ X : SSet.{1}, X ⟶ InfinityCat.NFin.{1} :=
  diskOp n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))

end BFrMfld

end FactorizationHomology
