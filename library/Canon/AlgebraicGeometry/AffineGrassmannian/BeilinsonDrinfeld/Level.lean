import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Canon.AlgebraicGeometry.RanSpace.FactorizationSpace

/-!
# The affine Grassmannian with level structure over the Ran space

Let `𝒢` be a group scheme over a scheme `X` that is separated over `B`. A point of the Ran space of
`X` over a test scheme `S` is a finite set of maps `S_red → X`. The points of the affine
Grassmannian with level structure over it are bundles on `S ×_B X` with a trivialisation off the
graphs of these maps and a trivialisation on the formal disc of some of them.

## Main definitions

* `AlgebraicGeometry.ranClosedGraph`: the closed subset of `S ×_B X` given by a point of the Ran
  space.
* `AlgebraicGeometry.DeRhamLevelGrassmannian`: the affine Grassmannian with level structure.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry.Prestack
open AlgebraicGeometry.AffineScheme

namespace AlgebraicGeometry

variable {X B : Scheme.{u}} (p : X ⟶ B) (𝒢 : Over X) [GrpObj 𝒢]

variable {p} in
/-- The graph `S_red → S ×_B X` of a map `a : S_red → X` over `B`. -/
def redGraph {S : AffineOver B} (a : (redPointsOver p).obj (op S)) :
    forgetToScheme.obj (reduction.obj S.left) ⟶ pullback S.hom p :=
  pullback.lift (forgetToScheme.map (fromReduction.app S.left)) a.1 a.2.symm

variable {p} in
/-- The closed subset `Graph_x ⊆ S ×_B X` of a point `x` of the Ran space: the union of the graphs
of the maps `S_red → X` in `x`. For `p` separated the union is closed.
See more: glc-ii-kac-moody-fle, B.1.2. -/
def ranClosedGraph {S : AffineOver B} (x : (ran p).obj (op S)) : Closeds ↥(pullback S.hom p) :=
  .closure (⋃ a ∈ x.1, Set.range (redGraph a))

variable {p} in
theorem redGraph_map {S S' : AffineOver B} (g : S' ⟶ S) (a : (redPointsOver p).obj (op S)) :
    redGraph ((redPointsOver p).map g.op a) ≫ ranBaseChange p g =
      forgetToScheme.map (reduction.map g.left) ≫ redGraph a := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, redGraph, redGraph, pullback.lift_fst, ranBaseChange,
      pullback.lift_fst, pullback.lift_fst_assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (fromReduction.naturality g.left).symm
  · rw [Category.assoc, Category.assoc, redGraph, redGraph, pullback.lift_snd, ranBaseChange,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
    rfl

variable {p} in
/-- The map `g ×_B id` carries the graph of `g^* x` into the graph of `x`. -/
theorem ranBaseChange_mem_ranClosedGraph {S S' : AffineOver B} (g : S' ⟶ S)
    (x : (ran p).obj (op S)) {y : ↥(pullback S'.hom p)}
    (hy : y ∈ ranClosedGraph ((ran p).map g.op x)) : ranBaseChange p g y ∈ ranClosedGraph x := by
  refine map_mem_closure (ranBaseChange p g).continuous hy fun z hz => ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, t, rfl⟩ := Set.mem_iUnion₂.1 hz
  refine Set.mem_iUnion₂.2 ⟨a, ha, forgetToScheme.map (reduction.map g.left) t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← redGraph_map, Scheme.Hom.comp_apply]

variable {p} in
/-- The open subset `S ×_B X − Graph_x`. -/
abbrev ranOpenComplement {S : AffineOver B} (x : (ran p).obj (op S)) : (pullback S.hom p).Opens :=
  (ranClosedGraph x).compl

variable {𝒢} in
/-- A trivialisation of the torsor `P` on the formal completion of its base `W` along the closed
subset `K`: compatible sections of `P` over all maps from affine schemes to `W` with image in `K`.
See more: glc-ii-kac-moody-fle, B.3.1. -/
structure Scheme.Torsor.FormalTrivialization {W : Over X} (P : Scheme.Torsor 𝒢 W)
    (K : Closeds ↥W.left) where
  /-- The section over `v : V ⟶ W`. -/
  triv (V : Scheme.{u}) [IsAffine V] (v : V ⟶ W.left) : Set.range v ⊆ K → (V ⟶ P.tot.left)
  triv_proj (V : Scheme.{u}) [IsAffine V] (v : V ⟶ W.left) (hv) : triv V v hv ≫ P.proj.left = v
  comp_triv {V V' : Scheme.{u}} [IsAffine V] [IsAffine V'] (w : V' ⟶ V) (v : V ⟶ W.left) (hv hw) :
    w ≫ triv V v hv = triv V' (w ≫ v) hw

/-- A point over `S` of the affine Grassmannian `Gr_𝒢^{level_Z}` with level structure, for a map
`f : Z → Ran` and `p` separated: a point `(z, x)` of `Z^⊆`, that is `f z ⊆ x`, a `𝒢`-bundle on
`S ×_B X`, a trivialisation of it off `Graph_x`, and a trivialisation of it on the formal disc `D̂_z`
of `f z`.

The source prints the formal disc of `x` in place of that of `z`. The disc of `z` is meant: only
then does a point over `(z, x ⊔ y)` consist of one over `(z, x)` and one of `Gr_{𝒢,Ran}` over `y`.
See more: glc-ii-kac-moody-fle, B.2.7.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
structure DeRhamLevelGrassmannian [IsSeparated p] {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p)
    (S : AffineOver B) where
  /-- The point `(z, x)` of `Z^⊆`. -/
  pt : (ranSubsetPairOver p f).toFunctor.obj (op S)
  /-- The `𝒢`-bundle on `S ×_B X`. -/
  torsor : Scheme.Torsor 𝒢 (Over.mk (pullback.snd S.hom p))
  /-- The trivialisation of the bundle off `Graph_x`. -/
  triv : (ranOpenComplement pt.1.2).toScheme ⟶ torsor.tot.left
  triv_proj : triv ≫ torsor.proj.left = (ranOpenComplement pt.1.2).ι
  /-- The trivialisation of the bundle on `D̂_z`. -/
  level : torsor.FormalTrivialization (ranClosedGraph (f.app (op S) pt.1.1))

namespace DeRhamLevelGrassmannian

variable [IsSeparated p] {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p)

/-- A morphism of `Gr_𝒢^{level_Z}` over a map `g : S' ⟶ S` of test schemes: an equivariant map of
bundles that makes the square over `g ×_B id` cartesian and carries the trivialisations into each
other, with `(z', x') = g^* (z, x)`.
See more: glc-ii-kac-moody-fle, B.2.7. -/
@[ext]
structure Hom {S S' : AffineOver B} (a : DeRhamLevelGrassmannian p 𝒢 f S')
    (b : DeRhamLevelGrassmannian p 𝒢 f S) where
  /-- The map `g : S' ⟶ S` of test schemes. -/
  base : S' ⟶ S
  /-- The map of total spaces of the bundles. -/
  tot : a.torsor.tot ⟶ b.torsor.tot
  isModHom : IsModHom 𝒢 tot
  isPullback : IsPullback tot a.torsor.proj b.torsor.proj (ranBaseChangeOver p base)
  pt_eq : (ranSubsetPairOver p f).toFunctor.map base.op b.pt = a.pt
  triv_comp : ∃ h : (ranOpenComplement a.pt.1.2).toScheme ⟶ (ranOpenComplement b.pt.1.2).toScheme,
    h ≫ (ranOpenComplement b.pt.1.2).ι = (ranOpenComplement a.pt.1.2).ι ≫ ranBaseChange p base ∧
      a.triv ≫ tot.left = h ≫ b.triv
  level_comp (V : Scheme.{u}) [IsAffine V] (v : V ⟶ pullback S'.hom p) (hv hv') :
    a.level.triv V v hv ≫ tot.left = b.level.triv V (v ≫ ranBaseChange p base) hv'

variable {p 𝒢 f}

/-- The map `g ×_B id` carries the formal disc of `z'` into that of `z`. -/
theorem Hom.range_subset {S S' : AffineOver B} {a : DeRhamLevelGrassmannian p 𝒢 f S'}
    {b : DeRhamLevelGrassmannian p 𝒢 f S} (φ : Hom p 𝒢 f a b) {V : Scheme.{u}}
    {v : V ⟶ pullback S'.hom p} (hv : Set.range v ⊆ ranClosedGraph (f.app (op S') a.pt.1.1)) :
    Set.range (v ≫ ranBaseChange p φ.base) ⊆ ranClosedGraph (f.app (op S) b.pt.1.1) := by
  rintro _ ⟨t, rfl⟩
  rw [Scheme.Hom.comp_apply]
  refine ranBaseChange_mem_ranClosedGraph φ.base _ ?_
  have h : (ran p).map φ.base.op (f.app (op S) b.pt.1.1) = f.app (op S') a.pt.1.1 := by
    rw [← φ.pt_eq, ← NatTrans.naturality_apply]
    rfl
  rw [h]
  exact hv ⟨t, rfl⟩

/-- The identity morphism. -/
def Hom.id {S : AffineOver B} (a : DeRhamLevelGrassmannian p 𝒢 f S) : Hom p 𝒢 f a a where
  base := 𝟙 S
  tot := 𝟙 _
  isModHom := inferInstance
  isPullback := by rw [ranBaseChangeOver_id]; exact IsPullback.id_horiz _
  pt_eq := by rw [op_id, CategoryTheory.Functor.map_id]; rfl
  triv_comp := ⟨𝟙 _, by rw [ranBaseChange_id, Category.id_comp, Category.comp_id],
    by rw [Over.id_left, Category.comp_id, Category.id_comp]⟩
  level_comp V _ v hv hv' := by
    simp only [Over.id_left, Category.comp_id, ranBaseChange_id]

/-- The composite of two morphisms, over the composite of the maps of test schemes. -/
def Hom.comp {S S' S'' : AffineOver B} {a : DeRhamLevelGrassmannian p 𝒢 f S''}
    {b : DeRhamLevelGrassmannian p 𝒢 f S'} {c : DeRhamLevelGrassmannian p 𝒢 f S}
    (φ : Hom p 𝒢 f a b) (ψ : Hom p 𝒢 f b c) : Hom p 𝒢 f a c where
  base := φ.base ≫ ψ.base
  tot := φ.tot ≫ ψ.tot
  isModHom :=
    have := φ.isModHom
    have := ψ.isModHom
    inferInstance
  isPullback := by rw [ranBaseChangeOver_comp]; exact φ.isPullback.paste_horiz ψ.isPullback
  pt_eq := by rw [op_comp, Functor.map_comp_apply, ψ.pt_eq, φ.pt_eq]
  triv_comp := by
    obtain ⟨h₁, e₁, e₁'⟩ := φ.triv_comp
    obtain ⟨h₂, e₂, e₂'⟩ := ψ.triv_comp
    refine ⟨h₁ ≫ h₂, ?_, ?_⟩
    · rw [Category.assoc, e₂, reassoc_of% e₁, ranBaseChange_comp]
    · rw [Over.comp_left, reassoc_of% e₁', e₂', Category.assoc]
  level_comp V _ v hv hv' := by
    have h := φ.range_subset hv
    rw [Over.comp_left, ← Category.assoc, φ.level_comp V v hv h,
      ψ.level_comp V _ h (ψ.range_subset h)]
    simp only [Category.assoc, ranBaseChange_comp]

variable (p 𝒢 f)

/-- The prestack `Gr_𝒢^{level_Z}` as a category over the test schemes: its objects are the pairs of
a test scheme and a point over it. -/
structure Total where
  /-- The test scheme. -/
  base : AffineOver B
  /-- The point over it. -/
  pt : DeRhamLevelGrassmannian p 𝒢 f base

instance : Category (Total p 𝒢 f) where
  Hom a b := Hom p 𝒢 f a.pt b.pt
  id a := Hom.id a.pt
  comp φ ψ := Hom.comp φ ψ
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end DeRhamLevelGrassmannian

end AlgebraicGeometry
