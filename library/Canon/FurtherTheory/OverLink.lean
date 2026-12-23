/-
Framed manifolds over the link of a linear subspace.
-/
import Canon.FactorizationHomology.FramedOperad
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Framed manifolds over the link of `ℝ^d`

The link of `ℝ^d` in `ℝ^n` is the sphere `S^(n-d-1)` of the unit vectors normal to `ℝ^d`.  A framed
manifold over the link is a framed manifold with a map to this sphere, and an embedding over the
link is a framed embedding with a homotopy between the maps to the link.

## Main definitions

* `FurtherTheory.LinkManifold d n`: the topological category of framed manifolds over the link.
* `FurtherTheory.overLink d n`: its ∞-operad, over that of framed manifolds.
* `FurtherTheory.overLink.proj d n`: its structure map to the finite pointed sets.
-/

open CategoryTheory Topology Simplicial InfinityCat FactorizationHomology
open scoped NNReal

noncomputable section

namespace FurtherTheory

variable {d n : ℕ}

/-- The link `S^(n-d-1)` of `ℝ^d` in `ℝ^n`: the unit vectors whose first `d` coordinates vanish. -/
def Link (d n : ℕ) : Type :=
  {v : Fin n → ℝ // (∀ i : Fin n, (i : ℕ) < d → v i = 0) ∧ ∑ i, v i ^ 2 = 1}

/-- The link has the topology of `ℝ^n`. -/
instance Link.instTopologicalSpace : TopologicalSpace (Link d n) := instTopologicalSpaceSubtype

/-- A framed manifold over the link: a framed manifold, or a union of cubes, with a map to the link
of `ℝ^d`. -/
def LinkManifold (d n : ℕ) : Type 1 :=
  ULift.{1} (Σ P : Piece n, C(P.pts, Link d n))

namespace LinkManifold

/-- The framed manifold `P` with the map `g` to the link. -/
def of (P : Piece n) (g : C(P.pts, Link d n)) : LinkManifold d n := ⟨⟨P, g⟩⟩

/-- The framed manifold. -/
abbrev piece (M : LinkManifold d n) : Piece n := M.down.1

/-- The map to the link. -/
abbrev toLink (M : LinkManifold d n) : C(M.piece.pts, Link d n) := M.down.2

/-- The condition that `γ` is a homotopy from the map of `M` to the link to that of `N`, followed
along the embedding `e`.  At the point `p` it has the length `ℓ p`, and it is constant from then on,
so that homotopies can be joined. -/
def IsHomotopy {M N : LinkManifold d n} (e : Emb1 M.piece N.piece) (ℓ : C(M.piece.pts, ℝ≥0))
    (γ : C(ℝ≥0 × M.piece.pts, Link d n)) : Prop :=
  (∀ p, γ (0, p) = M.toLink p) ∧ ∀ t p, ℓ p ≤ t → γ (t, p) = N.toLink (e.map p)

/-- An embedding over the link: a framed embedding with a homotopy from the map of the source to
that of the target, followed along the embedding. -/
def Hom (M N : LinkManifold d n) : Type :=
  {f : Emb1 M.piece N.piece × C(M.piece.pts, ℝ≥0) × C(ℝ≥0 × M.piece.pts, Link d n) //
    IsHomotopy f.1 f.2.1 f.2.2}

namespace Hom

variable {M N P Q : LinkManifold d n}

/-- The embedding. -/
abbrev emb (f : Hom M N) : Emb1 M.piece N.piece := f.1.1

/-- The length of the homotopy at each point. -/
abbrev length (f : Hom M N) : C(M.piece.pts, ℝ≥0) := f.1.2.1

/-- The homotopy. -/
abbrev path (f : Hom M N) : C(ℝ≥0 × M.piece.pts, Link d n) := f.1.2.2

/-- The homotopy begins at the map of the source. -/
theorem path_zero (f : Hom M N) : ∀ p, f.path (0, p) = M.toLink p := f.2.1

/-- From its length on, the homotopy is the map of the target, followed along the embedding. -/
theorem path_of_le (f : Hom M N) : ∀ t p, f.length p ≤ t → f.path (t, p) = N.toLink (f.emb.map p) :=
  f.2.2

/-- Two morphisms with the same embedding, the same length and the same homotopy are equal. -/
@[ext]
theorem ext {f g : Hom M N} (h₁ : f.emb = g.emb) (h₂ : f.length = g.length)
    (h₃ : f.path = g.path) : f = g :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- If an embedding commutes with the maps to the link, the constant homotopy leads from one to the
other. -/
theorem isHomotopy_const {e : Emb1 M.piece N.piece} (h : ∀ p, N.toLink (e.map p) = M.toLink p) :
    IsHomotopy e 0 (M.toLink.comp ⟨Prod.snd, continuous_snd⟩) :=
  ⟨fun _ => rfl, fun _ p _ => (h p).symm⟩

/-- An embedding that commutes with the maps to the link, with the constant homotopy. -/
def ofStrict (e : Emb1 M.piece N.piece) (h : ∀ p, N.toLink (e.map p) = M.toLink p) : Hom M N :=
  ⟨(e, 0, M.toLink.comp ⟨Prod.snd, continuous_snd⟩), isHomotopy_const h⟩

/-- The first homotopy followed by the second, taken along the first embedding. -/
def compFun (f : Hom M N) (g : Hom N P) (q : ℝ≥0 × M.piece.pts) : Link d n :=
  if q.1 ≤ f.length q.2 then f.path q else g.path (q.1 - f.length q.2, f.emb.map q.2)

/-- Once the first homotopy has ended, the composite homotopy is the second one, taken along the
first embedding. -/
theorem compFun_of_le (f : Hom M N) (g : Hom N P) {t : ℝ≥0} {p : M.piece.pts} (h : f.length p ≤ t) :
    compFun f g (t, p) = g.path (t - f.length p, f.emb.map p) := by
  rcases h.eq_or_lt with h' | h'
  · simp [compFun, ← h', f.path_of_le _ p le_rfl, g.path_zero]
  · exact if_neg h'.not_ge

/-- The composite homotopy is continuous. -/
theorem continuous_compFun (f : Hom M N) (g : Hom N P) : Continuous (compFun f g) := by
  have hl : Continuous fun q : ℝ≥0 × M.piece.pts => f.length q.2 :=
    f.length.continuous.comp continuous_snd
  refine Continuous.if_le f.path.continuous (g.path.continuous.comp ((continuous_fst.sub hl).prodMk
    (f.emb.map.continuous.comp continuous_snd))) continuous_fst hl fun q hq => ?_
  rw [hq, tsub_self, g.path_zero, ← f.path_of_le q.1 q.2 hq.ge]

/-- The composite homotopy leads from the map of the first manifold to that of the last one. -/
theorem isHomotopy_compFun (f : Hom M N) (g : Hom N P) :
    IsHomotopy (g.emb.comp f.emb) (f.length + g.length.comp f.emb.map)
      ⟨compFun f g, continuous_compFun f g⟩ :=
  ⟨fun p => (if_pos zero_le).trans (f.path_zero p), fun _ p h =>
    (compFun_of_le f g (le_self_add.trans h)).trans
      (g.path_of_le _ (f.emb.map p) (le_tsub_of_add_le_left h))⟩

/-- The composite: the embeddings are composed, the homotopies joined and the lengths added. -/
protected def comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  ⟨(g.emb.comp f.emb, f.length + g.length.comp f.emb.map, ⟨compFun f g, continuous_compFun f g⟩),
    isHomotopy_compFun f g⟩

/-- The homotopy of a composite is the first homotopy followed by the second. -/
theorem comp_path_apply (f : Hom M N) (g : Hom N P) (q) : (f.comp g).path q = compFun f g q := rfl

/-- The identity with the constant homotopy is neutral on the left. -/
theorem id_comp (f : Hom M N) : (ofStrict (Emb1.id M.piece) fun _ => rfl).comp f = f := by
  refine Hom.ext (Emb1.comp_id _) (zero_add _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  exact (compFun_of_le _ _ zero_le).trans (congrArg (fun s => f.path (s, p)) (tsub_zero t))

/-- The identity with the constant homotopy is neutral on the right. -/
theorem comp_id (f : Hom M N) : f.comp (ofStrict (Emb1.id N.piece) fun _ => rfl) = f := by
  refine Hom.ext (Emb1.id_comp _) (add_zero _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  by_cases h : t ≤ f.length p
  · exact if_pos h
  · exact (if_neg h).trans (f.path_of_le t p (le_of_not_ge h)).symm

/-- The composition of embeddings with homotopies is associative. -/
theorem comp_assoc (f : Hom M N) (g : Hom N P) (h : Hom P Q) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext (Emb1.comp_assoc _ _ _).symm (add_assoc _ _ _) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  change compFun (f.comp g) h (t, p) = compFun f (g.comp h) (t, p)
  rcases le_total t (f.length p) with h₁ | h₁
  · have h₂ : t ≤ (f.comp g).length p := h₁.trans le_self_add
    simp [compFun, h₁, h₂, comp_path_apply]
  rw [compFun_of_le f _ h₁, comp_path_apply]
  rcases le_total t ((f.comp g).length p) with h₂ | h₂
  · rw [compFun, if_pos h₂, comp_path_apply, compFun_of_le f g h₁]
    exact (if_pos (tsub_le_iff_left.2 h₂)).symm
  · rw [compFun_of_le (f.comp g) h h₂,
      compFun_of_le g h (p := f.emb.map p) (le_tsub_of_add_le_left h₂)]
    exact congrArg (fun s => h.path (s, _)) (tsub_add_eq_tsub_tsub _ _ _)

end Hom

/-- The category of framed manifolds over the link and their embeddings over the link. -/
instance instCategory : Category.{0} (LinkManifold d n) where
  Hom := Hom
  id M := .ofStrict (Emb1.id M.piece) fun _ => rfl
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

/-- Embeddings over the link form a part of the space of embeddings, lengths and homotopies. -/
instance instTopologicalSpaceHom (M N : LinkManifold d n) : TopologicalSpace (M ⟶ N) :=
  instTopologicalSpaceSubtype

/-- Composition is continuous in both morphisms. -/
theorem continuous_comp (M N P : LinkManifold d n) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 := by
  have hf : Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have he := (Emb1.continuous_map _ _).comp hf.fst
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · exact (Emb1.continuous_comp _ _ _).comp (hg.fst.prodMk hf.fst)
  · exact hf.snd.fst.add (ContinuousMap.continuous_comp'.comp (he.prodMk hg.snd.fst))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hl : Continuous fun q : ((M ⟶ N) × (N ⟶ P)) × (ℝ≥0 × M.piece.pts) => q.1.1.length q.2.2 :=
      continuous_eval.comp ((hf.snd.fst.comp continuous_fst).prodMk continuous_snd.snd)
    refine Continuous.if_le (continuous_eval.comp ((hf.snd.snd.comp continuous_fst).prodMk
      continuous_snd)) (continuous_eval.comp ((hg.snd.snd.comp continuous_fst).prodMk
        ((continuous_snd.fst.sub hl).prodMk (continuous_eval.comp
          ((he.comp continuous_fst).prodMk continuous_snd.snd))))) continuous_snd.fst hl
            fun q hq => ?_
    rw [hq, tsub_self, q.1.2.path_zero, ← q.1.1.path_of_le q.2.1 q.2.2 hq.ge]

/-- The points of a framed manifold over the link, and the maps of points of the embeddings. -/
def points (d n : ℕ) : LinkManifold d n ⥤ Type where
  obj M := M.piece.pts
  map f := ↾⇑f.emb.map

/-- The finite families of framed manifolds over the link. -/
abbrev Families (d n : ℕ) : Type 1 := OperadicNerve.Fam (points d n) continuous_comp

/-- The family of framed manifolds, without the maps to the link. -/
def forgetObj (X : Families d n) : FrFam.{1} n := FrFam.of fun i => (X.2 i).piece

/-- What a morphism of families does with a member, without the homotopy. -/
def forgetSlot {X Y : Families d n} {i : Fin X.1} (c : OperadicNerve.Fam.Component X Y i) :
    FrFam.Slot (X.2 i).piece (forgetObj Y) :=
  Sum.map id (Sigma.map id fun _ f => Hom.emb f) c

/-- A member that is embedded in another after the homotopies are forgotten is so before, by a
morphism with the same embedding. -/
theorem exists_of_forgetSlot_eq {X Y : Families d n} {i : Fin X.1}
    {c : OperadicNerve.Fam.Component X Y i} {j : Fin Y.1} {e : Emb1 (X.2 i).piece (Y.2 j).piece}
    (h : forgetSlot c = Sum.inr ⟨j, e⟩) : ∃ f, c = Sum.inr ⟨j, f⟩ ∧ Hom.emb f = e := by
  rcases c with c | ⟨j', f⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, eq_of_heq hf⟩

/-- A morphism of families without the homotopies. -/
def forgetMap {X Y : Families d n} (F : X ⟶ Y) : forgetObj X ⟶ forgetObj Y :=
  ⟨fun i => forgetSlot (F.1 i), fun i i' j e e' hi h h' => by
    obtain ⟨f, hf, rfl⟩ := exists_of_forgetSlot_eq h
    obtain ⟨f', hf', rfl⟩ := exists_of_forgetSlot_eq h'
    exact F.2.2 i i' j f f' hi hf hf'⟩

/-- To forget the homotopies respects composition. -/
theorem forgetMap_comp {X Y Z : Families d n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    forgetMap (F ≫ G) = forgetMap F ≫ forgetMap G := Subtype.ext <| funext fun i => by
  change forgetSlot (OperadicNerve.Fam.compComponent (F.1 i) G.1) =
    FrFam.Slot.comp (fun j => forgetSlot (G.1 j)) (forgetSlot (F.1 i))
  rcases F.1 i with c | ⟨j, f⟩
  · rfl
  · change forgetSlot (Sum.map id (Sigma.map id fun _ g => f ≫ g) (G.1 j)) =
      Sum.map id (fun s => ⟨s.1, s.2.comp (Hom.emb f)⟩) (forgetSlot (G.1 j))
    rcases G.1 j with c | ⟨m, g⟩ <;> rfl

/-- To forget the homotopies is continuous. -/
theorem continuous_forgetMap (X Y : Families d n) :
    Continuous fun F : X ⟶ Y => forgetMap F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp (g := forgetSlot) ?_ ((continuous_apply i).comp continuous_subtype_val)
  exact continuous_id.sumMap (Continuous.sigma_map (σ := fun j => (X.2 i ⟶ Y.2 j)) fun j =>
    continuous_fst.comp continuous_subtype_val)

/-- The simplicial functor that forgets the maps to the link and the homotopies. -/
def forgetFunctor (d n : ℕ) : EnrichedFunctor SSet.{0} (Families d n) (FrFam.{1} n) where
  obj := forgetObj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨forgetMap, continuous_forgetMap X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact forgetMap_comp p.1 p.2

end LinkManifold

/-- The ∞-operad of framed `n`-manifolds over the link `S^(n-d-1)` of `ℝ^d`, with disjoint unions,
and its map to the ∞-operad of framed `n`-manifolds, which forgets the maps to the link.

It is `Mfld(D_{>U})` for the basic singular manifold `U = ℝ^d × C(S^(n-d-1))`, that is, `ℝ^n` with
`ℝ^d` as a stratum.  A structure `D_{>U}` on a manifold is a lift of its tangent classifier to that
of `ℝ^n ∖ ℝ^d`, which exists only if the tangent bundle is trivial.  Three theorems prove this:
`Supplements.OverLink.exists_isEquivalence_overLink_basics` for the part on the basics,
`Supplements.TangentLift.exists_isEquivalence_overLink` for the ∞-category of Definition 8.18 and
`Supplements.OverLink.exists_isEquivalence_operad_over` for the ∞-operad, over that of all smooth
manifolds.

A colour is a framed manifold with a map to the link.  An operation is a tuple of framed embeddings
with disjoint images, each with a homotopy from the map of its source to that of the target.  An
object of the category of operators is a finite family of colours.

See more: ayala-francis-primer p.45
See more: ayala-francis-primer p.44
Convention: the target `Mfld(D_{>U})` of (19) for `U = ℝ^d × C(S^(n-d-1))`, as framings with a map to the link (empty if `d ≥ n`); framed manifolds, unions of cubes, embeddings and disjoint union are as in `FrOp n`; homotopies have a length at each point, which changes spaces of maps only up to homotopy. -/
def overLink (d n : ℕ) : Over (FrOp.{1} n) :=
  .mk (Y := OperadicNerve (LinkManifold.points d n) LinkManifold.continuous_comp)
    (CoherentNerve.mapOfEnriched (LinkManifold.forgetFunctor d n))

/-- The structure map of the ∞-operad of framed manifolds over the link, which sends a family to its
pointed index set. -/
def overLink.proj (d n : ℕ) : (overLink d n).left ⟶ NFin.{1} :=
  (overLink d n).hom ≫ FrOp.proj.{1} n

end FurtherTheory
