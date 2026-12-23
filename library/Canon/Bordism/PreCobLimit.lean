/-
The simplicial space of non-compact bordisms embedded in an infinite-dimensional space.
-/
import Canon.Bordism.PreCob
import Canon.Lemmas.Bordism.Higher.SubmanifoldPush
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Non-compact bordisms with unbounded ambient dimension

The simplicial spaces of non-compact bordisms embedded in `V × ℝ`, for the finite-dimensional
subspaces `V` of a real vector space `W`, form a directed system along the inclusions of the
subspaces. For `W = ℝ^∞`, the vector space of finitely supported sequences, its colimit allows the
ambient dimension to grow without bound.

## Main definitions

* `HigherBord.preCobMap n ι hι`: the map of simplicial spaces along an inclusion `ι : V → W`.
* `HigherBord.preCobFunctor W n`: the directed system.
* `HigherBord.RInfty`: the space `ℝ^∞` of finitely supported sequences.
* `HigherBord.preCobLimit n`: the colimit of the directed system of `ℝ^∞`, a simplicial space.
* `HigherBord.preCobLimit.incl V`: the map from the stage of a subspace `V`.
-/

universe u v

open Set CategoryTheory Limits Function
open scoped Topology

noncomputable section

namespace HigherBord

/-! ### The map along an inclusion -/

section Map

variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem injective_prodMap_id {ι : V →L[ℝ] W} (hι : Injective ι) :
    Injective (ι.prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
  hι.prodMap injective_id

/-- The simplex in `W × ℝ` with the same levels and the image of the submanifold. -/
def PreCobPoint.push (ι : V →L[ℝ] W) (hι : Injective ι) {k : ℕ} (x : PreCobPoint V n k) :
    PreCobPoint W n k :=
  ⟨(x.1.1, ClosedSubmanifold.push _ (injective_prodMap_id hι) x.1.2), by
    obtain ⟨⟨t, M⟩, hmono, hprop, hreg⟩ := x
    refine ⟨hmono, ?_, ?_⟩
    · have he : Topology.IsClosedEmbedding (ι.prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
        LinearMap.isClosedEmbedding_of_injective
          (LinearMap.ker_eq_bot.2 (injective_prodMap_id hι))
      have h : (fun y : ι.prodMap (ContinuousLinearMap.id ℝ ℝ) '' M.1 => (y : W × ℝ).2) =
          (fun z : M.1 => (z : V × ℝ).2) ∘ (he.isEmbedding.homeomorphImage M.1).symm := by
        funext y
        obtain ⟨z, rfl⟩ := (he.isEmbedding.homeomorphImage M.1).surjective y
        simp only [comp_apply, Homeomorph.symm_apply_apply]
        rfl
      show IsProperMap fun y : ι.prodMap (ContinuousLinearMap.id ℝ ℝ) '' M.1 => (y : W × ℝ).2
      rw [h]
      exact hprop.comp (he.isEmbedding.homeomorphImage M.1).symm.isProperMap
    · rintro i _ ⟨z, hz, rfl⟩ hi
      obtain ⟨v, hv, hv2⟩ := hreg i z hz hi
      refine ⟨ι.prodMap (ContinuousLinearMap.id ℝ ℝ) v, ?_, hv2⟩
      show _ ∈ tangentSpace (ι.prodMap (ContinuousLinearMap.id ℝ ℝ) '' M.1) _
      rw [tangentSpace_image M.2.2.2 _ (injective_prodMap_id hι) hz]
      exact Submodule.mem_map_of_mem hv⟩

theorem continuous_push_slab (ι : V →L[ℝ] W) (hι : Injective ι) :
    Continuous (X := slabSubmanifoldSpace V n) (Y := slabSubmanifoldSpace W n)
      (ClosedSubmanifold.push _ (injective_prodMap_id hι)) := by
  refine continuous_def.2 fun s hs M hM => ?_
  obtain ⟨R, k, ε, hεc, hε, hsub⟩ := hs _ hM
  obtain ⟨ε', hεc', hε', hpush⟩ := ClosedSubmanifold.exists_push_mem_basicNhd _
    (injective_prodMap_id hι) M (Prod.snd ⁻¹' Icc (-R) R) k hεc hε
  exact ⟨R, k, ε', hεc', hε', fun N hN => hsub (hpush N hN)⟩

theorem PreCobPoint.continuous_push (ι : V →L[ℝ] W) (hι : Injective ι) {k : ℕ} :
    Continuous (PreCobPoint.push ι hι : PreCobPoint V n k → PreCobPoint W n k) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_push_slab ι hι).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

end Map

/-- The map of simplicial spaces along an inclusion of finite-dimensional spaces. -/
def preCobMap (n : ℕ) {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (ι : V →L[ℝ] W)
    (hι : Injective ι) : preCob V n ⟶ preCob W n where
  app _ := TopCat.ofHom ⟨_, PreCobPoint.continuous_push ι hι⟩
  naturality _ _ _ := rfl

/-! ### The directed system and its colimit -/

variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ)

/-- The finite-dimensional subspaces of a real vector space, ordered by inclusion. -/
abbrev FiniteSubspace : Type u :=
  {V : Submodule ℝ W // FiniteDimensional ℝ V}

variable {W} in
/-- A finite-dimensional subspace as a submodule. -/
abbrev FiniteSubspace.space (V : FiniteSubspace W) : Submodule ℝ W :=
  V.1

instance (V : FiniteSubspace W) : FiniteDimensional ℝ V.space := V.2

variable {W} in
/-- The inclusion of a finite-dimensional subspace in a larger one. -/
def FiniteSubspace.incl {V V' : FiniteSubspace W} (h : V ≤ V') : V.space →L[ℝ] V'.space :=
  LinearMap.toContinuousLinearMap (Submodule.inclusion h)

variable {W} in
theorem FiniteSubspace.injective_incl {V V' : FiniteSubspace W} (h : V ≤ V') :
    Injective (FiniteSubspace.incl h) :=
  Submodule.inclusion_injective h

/-- The simplicial spaces of non-compact bordisms in `V × ℝ` for the finite-dimensional subspaces
`V` of `W`, with the maps along the inclusions. -/
def preCobFunctor : FiniteSubspace W ⥤ SimplicialObject TopCat.{u} where
  obj V := preCob V.space n
  map h := preCobMap n (FiniteSubspace.incl h.le) (FiniteSubspace.injective_incl h.le)
  map_id V := NatTrans.ext <| funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact (Set.image_congr fun z _ => rfl).trans (Set.image_id _)
  map_comp {U V X} f g := NatTrans.ext <| funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact (Set.image_image (FiniteSubspace.incl g.le |>.prodMap (ContinuousLinearMap.id ℝ ℝ))
      (FiniteSubspace.incl f.le |>.prodMap (ContinuousLinearMap.id ℝ ℝ)) x.1.2.1).symm

/-- The space `ℝ^∞` of finitely supported real sequences: the span of the unit sequences, whose
`ℓ²` norm gives each finite-dimensional subspace its one vector space topology. -/
def RInfty : Type :=
  Submodule.span ℝ (Set.range fun i : ℕ => (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2))

instance : NormedAddCommGroup RInfty :=
  inferInstanceAs (NormedAddCommGroup (Submodule.span ℝ _))

instance : NormedSpace ℝ RInfty :=
  inferInstanceAs (NormedSpace ℝ (Submodule.span ℝ _))

/-- The simplicial space `PreCob(n)_•` of non-compact `n`-dimensional bordisms: the colimit of
the simplicial spaces of those embedded in `V × ℝ` over the finite-dimensional subspaces `V` of
`ℝ^∞`, directed by inclusion.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: `ℝ^∞` is the vector space of finitely supported sequences, the span of the unit sequences of `ℓ²`; the norm serves only to give each finite-dimensional subspace its one vector space topology. -/
def preCobLimit : SimplicialObject TopCat.{0} :=
  colimit (preCobFunctor RInfty n)

/-- The map from the stage of a finite-dimensional subspace to the colimit. -/
def preCobLimit.incl (V : FiniteSubspace RInfty) : preCob V.space n ⟶ preCobLimit n :=
  colimit.ι (preCobFunctor RInfty n) V

end HigherBord
