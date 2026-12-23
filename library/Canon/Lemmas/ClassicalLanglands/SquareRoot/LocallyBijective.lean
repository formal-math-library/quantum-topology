import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Maps of modules that are bijective on small opens

A map of sheaves of modules on a scheme that is bijective on the sections over all sufficiently
small opens around each point is an isomorphism.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- A map of modules bijective on all small enough opens is an isomorphism. -/
theorem isIso_of_locally_bijective {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V ≤ U, Function.Bijective (φ.app V).hom) :
    IsIso φ := by
  choose U hxU hU using h
  let F : TopCat.Sheaf Ab.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let G : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  have nat : ∀ {V W : X.Opens} (i : W ⟶ V) (s : Γ(M, V)),
      (φ.app W).hom ((M.presheaf.map i.op).hom s) = (N.presheaf.map i.op).hom ((φ.app V).hom s) :=
    fun i s => ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) s
  refine Hom.isIso_iff_isIso_app.2 fun V => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have hcov : V ≤ ⨆ x : X, V ⊓ U x := fun x hx => Opens.mem_iSup.2 ⟨x, hx, hxU x⟩
  have inj : ∀ W, Function.Injective (φ.app W).hom := fun W s t hst => by
    refine F.eq_of_locally_eq' (fun x => W ⊓ U x) W (fun x => homOfLE inf_le_left)
      (fun x hx => Opens.mem_iSup.2 ⟨x, hx, hxU x⟩) s t fun x => (hU x _ inf_le_right).1 ?_
    exact (nat _ s).trans ((congrArg _ hst).trans (nat _ t).symm)
  refine ⟨inj V, fun t => ?_⟩
  choose s hs using fun x : X => (hU x (V ⊓ U x) inf_le_right).2
    ((N.presheaf.map (homOfLE inf_le_left).op).hom t)
  obtain ⟨g, hg, -⟩ := F.existsUnique_gluing' (fun x => V ⊓ U x) V
    (fun x => homOfLE inf_le_left) hcov s (fun x y => inj _ <| by
      refine (nat _ (s x)).trans (Eq.trans ?_ (nat _ (s y)).symm)
      rw [hs, hs, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl)
  refine ⟨g, G.eq_of_locally_eq' (fun x => V ⊓ U x) V (fun x => homOfLE inf_le_left) hcov _ _
    fun x => ?_⟩
  exact (nat _ g).symm.trans ((congrArg (φ.app _).hom (hg x)).trans (hs x))

end AlgebraicGeometry.Scheme.Modules
