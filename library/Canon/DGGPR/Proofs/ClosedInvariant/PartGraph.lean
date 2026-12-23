/-
The graph of a closed decorated cobordism in its open parts: uniqueness and open embeddings.
-/
import Canon.Bridge.Proofs.CGP.State.ValueRestrict
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.PartGraph
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict

/-!
# Graphs of closed decorated cobordisms in open parts

The ribbon graph of an open part of a closed decorated cobordism that has the figure of the
cobordism there is unique and follows open embeddings of cobordisms.

## Main results

* `DGGPR.DecoratedCobordism.IsPartGraph.unique`: there is only one.
* `DGGPR.DecoratedCobordism.IsPartGraph.mapDiffeomorph`: it follows open embeddings.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function TopologicalSpace

noncomputable section

universe v u

namespace DGGPR

namespace DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}

/-- There is one graph of the cobordism in a part. -/
theorem IsPartGraph.unique {U : Opens X.toBordismB.carrier}
    {T T' : InManifold C (X.toBordismB.orientation.restrictOpens U)}
    (h : X.IsPartGraph U T) (h' : X.IsPartGraph U T') : T = T' := by
  have e := h.trans h'.symm
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · refine Function.Injective.image_injective ?_ (congrArg Prod.fst e :)
    rintro ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ hxy
    obtain rfl : x = y := Subtype.ext (congrArg Sigma.fst hxy)
    have hxy' := eq_of_heq (Sigma.mk.inj hxy).2
    rw [Manifold.mfderiv_opens_subtype_val] at hxy'
    exact congrArg (Sigma.mk x) hxy'
  · refine Function.Injective.image_injective ?_ (congrArg Prod.snd e :)
    rintro ⟨w, a⟩ ⟨w', a'⟩ hww
    exact Prod.ext (Subtype.val_injective.comp_left (congrArg Prod.fst hww))
      (congrArg Prod.snd hww :)

/-- The graph in a part goes onto the graph in its image under an open embedding that carries
the graphs onto one another. -/
theorem IsPartGraph.mapDiffeomorph {M : DecoratedCobordism (DecoratedSurface.empty :
      DecoratedSurface C) DecoratedSurface.empty}
    {U : Opens M.toBordismB.carrier} {V : Opens X.toBordismB.carrier}
    {T : InManifold C (M.toBordismB.orientation.restrictOpens U)} (hT : M.IsPartGraph U T)
    {j : M.toBordismB.carrier → X.toBordismB.carrier}
    (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j) (hinj : Injective j)
    (hfig : X.graph.figure.part (range j) = M.graph.figure.map j)
    (hV : (V : Set X.toBordismB.carrier) = j '' U)
    (g : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V) (hg : ∀ x, (g x : X.toBordismB.carrier) = j x)
    (hgo : (M.toBordismB.orientation.restrictOpens U).Preserves
      (X.toBordismB.orientation.restrictOpens V) g) :
    X.IsPartGraph V (T.mapDiffeomorph g hgo) := by
  show BordismFigure.map _ (BordismFigure.map g T.figure) = _
  rw [BordismFigure.map_map_of_mem g _ T.figure (fun z _ => g.mdifferentiable (by simp) _)
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
    show (Subtype.val ∘ g : U → X.toBordismB.carrier) = j ∘ Subtype.val from funext hg,
    ← BordismFigure.map_map_of_mem (Subtype.val : U → M.toBordismB.carrier) j T.figure
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (fun z _ => hj _), hT, hV]
  exact (BordismFigure.part_image hinj hfig U).symm

/-- An injective orientation-preserving local diffeomorphism restricts to a diffeomorphism from
an open part onto its image. -/
theorem exists_diffeomorph_part {M : DecoratedCobordism (DecoratedSurface.empty :
      DecoratedSurface C) DecoratedSurface.empty}
    {U : Opens M.toBordismB.carrier} {V : Opens X.toBordismB.carrier}
    {j : M.toBordismB.carrier → X.toBordismB.carrier}
    (hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hinj : Injective j)
    (hor : M.toBordismB.orientation.Preserves X.toBordismB.orientation j)
    (hV : (V : Set X.toBordismB.carrier) = j '' U) :
    ∃ g : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V, (∀ x, (g x : X.toBordismB.carrier) = j x) ∧
      (M.toBordismB.orientation.restrictOpens U).Preserves
        (X.toBordismB.orientation.restrictOpens V) g := by
  have hmem : ∀ x : U, j x ∈ V := fun x => hV.superset (mem_image_of_mem j x.2)
  have hlU : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ fun x : U => j x := fun x =>
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ (2 + 1)) (n := ∞) U x).comp _ _ (hl x)
  have hg := Manifold.isLocalDiffeomorph_codRestrict_opens hlU V hmem
  have hb : Bijective fun x : U => (⟨j x, hmem x⟩ : V) := by
    refine ⟨fun a b e => Subtype.ext (hinj (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x, hx, he⟩ := hV.subset y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective hg hb, fun _ => rfl, fun x => ?_⟩
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (x : M.toBordismB.carrier) :=
    (hl x).mdifferentiableAt (by simp)
  obtain ⟨A, hA, hAo⟩ := (hor x).comp (M.toBordismB.orientation.restrictOpens_preserves U x) hd
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have e := mfderiv_comp x
    ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ (2 + 1)) (U := V)).mdifferentiableAt one_ne_zero)
    ((hg x).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at e
  exact DFunLike.congr_fun e v

end DecoratedCobordism

end DGGPR

end
