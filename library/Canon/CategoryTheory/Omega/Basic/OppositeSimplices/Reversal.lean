import Canon.CategoryTheory.Omega.Basic
import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject

/-!
# Reversal of ordinals and monoidal structures

The reversal of finite ordinals on the nerve of the opposite simplex category is an involution that
respects inert edges and cocartesian edges.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

theorem deltaOpRev_comp_self : deltaOpRev.{u} ≫ deltaOpRev.{u} = 𝟙 deltaOpNerve.{u} := by
  ext n ⟨x⟩
  change ULift.up ((x ⋙ SimplexCategory.rev.op) ⋙ SimplexCategory.rev.op) = ULift.up x
  congr 1
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
  change (SimplexCategory.rev.map (SimplexCategory.rev.map (x.map f).unop)).op = _
  rw [SimplexCategory.rev_map_rev_map]
  simp

theorem deltaOpOver.revFunctor_proj (S : Type u) :
    nerveMap (deltaOpOver.revFunctor S) ≫ deltaOpOver.proj S =
      deltaOpOver.proj S ≫ deltaOpRev := by
  ext n x
  apply ULift.ext
  rfl

theorem isInert_rev_map {a b : SimplexCategory} {f : a ⟶ b} (hf : SimplexCategory.IsInert f) :
    SimplexCategory.IsInert (SimplexCategory.rev.map f) := by
  obtain ⟨j, h, rfl⟩ := hf
  refine ⟨b.len - (j + a.len), by simp; omega, ?_⟩
  ext i
  rw [SimplexCategory.rev_map_apply, Fin.val_rev]
  change b.len + 1 - (((a.len + 1 - ((i : ℕ) + 1)) + j) + 1) = (i : ℕ) + (b.len - (j + a.len))
  have : (i : ℕ) < a.len + 1 := i.2
  omega

theorem isInertDeltaOpEdge_deltaOpRev_iff (e : deltaOpNerve.{u} _⦋1⦌) :
    IsInertDeltaOpEdge (deltaOpRev.app _ e) ↔ IsInertDeltaOpEdge e := by
  constructor
  · intro h
    have h2 := isInert_rev_map h
    change SimplexCategory.IsInert (SimplexCategory.rev.map
      (SimplexCategory.rev.map e.down.hom.unop)) at h2
    rwa [SimplexCategory.rev_map_rev_map] at h2
  · exact isInert_rev_map

theorem isCocartesianEdge_of_comp {V X : SSet.{u}} {p : V ⟶ X} {r s : X ⟶ X}
    (hrs : r ≫ s = 𝟙 X) {e : V _⦋1⦌} (h : IsCocartesianEdge (p ≫ r) e) :
    IsCocartesianEdge p e := by
  intro n σ τ he sq
  have sq' : CommSq σ Λ[n + 2, 0].ι (p ≫ r) (τ ≫ r) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ r) he sq'
  refine ⟨⟨⟨l.l, l.fac_left, ?_⟩⟩⟩
  have := l.fac_right =≫ s
  simpa [Category.assoc, hrs] using this

theorem isCocartesianEdge_monoidalRev_iff {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u})
    (e : V _⦋1⦌) : IsCocartesianEdge (monoidalRev p) e ↔ IsCocartesianEdge p e := by
  refine ⟨isCocartesianEdge_of_comp deltaOpRev_comp_self, fun h => ?_⟩
  apply isCocartesianEdge_of_comp (r := deltaOpRev) (s := deltaOpRev) deltaOpRev_comp_self
  unfold monoidalRev
  rwa [Category.assoc, deltaOpRev_comp_self, Category.comp_id]

theorem homOfVertex_precomp {A A' X : SSet.{u}} (g : A' ⟶ A) (w : ((ihom A).obj X) _⦋0⦌) :
    homOfVertex (((pre g).app X).app _ w) = g ≫ homOfVertex w := by
  have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
      yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  simp only [homOfVertex, hy]
  rw [uncurry_pre_app, ← Category.assoc,
    show lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ g ▷ Δ[0] =
      g ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) from
      CartesianMonoidalCategory.hom_ext _ _ (by
        simp only [lift_whiskerRight, Category.id_comp, lift_fst, comp_lift,
          Category.comp_id, IsTerminal.comp_from])
        (stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.assoc]

theorem curry_proj_pre_revFunctor (S : Type u) :
    curry (fst (deltaOpOver S) Δ[0] ≫ deltaOpOver.proj S) ≫
        (pre (nerveMap (deltaOpOver.revFunctor S))).app deltaOpNerve.{u} ≫
          (ihom (deltaOpOver S)).map deltaOpRev =
      curry (fst (deltaOpOver S) Δ[0] ≫ deltaOpOver.proj S) := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_right, uncurry_pre_app, uncurry_curry,
    whiskerRight_fst_assoc, Category.assoc, Category.assoc, ← Category.assoc (nerveMap _),
    deltaOpOver.revFunctor_proj, Category.assoc, deltaOpRev_comp_self, Category.comp_id]

theorem deltaOpOver.isInert_revFunctor_edge (S : Type u) (e : (deltaOpOver S) _⦋1⦌)
    (he : IsInertDeltaOpEdge ((deltaOpOver.proj S).app _ e)) :
    IsInertDeltaOpEdge ((deltaOpOver.proj S).app _
      ((nerveMap (deltaOpOver.revFunctor S)).app _ e)) := by
  have h := congrArg (fun f => f.app (op ⦋1⦌) e) (deltaOpOver.revFunctor_proj S)
  simp only [NatTrans.comp_app, types_comp_apply] at h
  rw [h]
  exact (isInertDeltaOpEdge_deltaOpRev_iff _).2 he

theorem categoricalAlgebras.toHom_of_fst {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (F : relativeFunctorSpace (deltaOpOver.proj S) p ⟶
      relativeFunctorSpace (deltaOpOver.proj S) (monoidalRev p))
    (hF : F ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre (nerveMap (deltaOpOver.revFunctor S))).app V)
    (v : (relativeFunctorSpace (deltaOpOver.proj S) p) _⦋0⦌) :
    relativeFunctorSpace.toHom (F.app _ v) =
      nerveMap (deltaOpOver.revFunctor S) ≫ relativeFunctorSpace.toHom v := by
  unfold relativeFunctorSpace.toHom
  rw [← homOfVertex_precomp, ← NatTrans.comp_app_apply, hF, NatTrans.comp_app_apply]

theorem categoricalAlgebras.range_le_of_fst {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}}
    {S : Type u} (F : relativeFunctorSpace (deltaOpOver.proj S) p ⟶
      relativeFunctorSpace (deltaOpOver.proj S) (monoidalRev p))
    (hF : F ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pre (nerveMap (deltaOpOver.revFunctor S))).app V) :
    Subcomplex.range ((categoricalAlgebras p S).ι ≫ F) ≤
      categoricalAlgebras (monoidalRev p) S := by
  refine le_sSup ?_
  simp only [Set.mem_ofPred_eq]
  rintro _ ⟨v, rfl⟩ e he
  have hv := v.2
  simp only [categoricalAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  change IsCocartesianEdge (monoidalRev p)
    ((relativeFunctorSpace.toHom (F.app _ v.1)).app _ e)
  rw [toHom_of_fst F hF]
  exact (isCocartesianEdge_monoidalRev_iff p _).2
    (hB _ hvB _ (deltaOpOver.isInert_revFunctor_edge S e he))

end SSet
