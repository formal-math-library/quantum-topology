import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame

/-!
# Maps of sheaves of modules which send frames to frames

A map of modules on a scheme which sends a frame to a frame is bijective on the sections over every
smaller open, and a map which is bijective near every point of an open is bijective over it.

## Main results

* `ClassicalLanglands.CurveBridge.IsFrame.bijective_app`
* `ClassicalLanglands.CurveBridge.bijective_app_of_nhds`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)

/-- A map of modules which sends a frame to a frame is bijective over every smaller open. -/
theorem IsFrame.bijective_app {ι : Type*} [Fintype ι] {U : X.Opens} {e : ι → Γ(M, U)}
    (he : IsFrame M e) (hφ : IsFrame N fun i => φ.app U (e i)) {V : X.Opens} (hV : V ≤ U) :
    Function.Bijective (φ.app V) := by
  refine (Function.Bijective.of_comp_iff _ (he V hV)).1 ((congrArg Function.Bijective
    (funext fun a => ?_)).mp (hφ V hV))
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (map_sum (φ.app V).hom _ _).symm
  exact ((Scheme.Modules.Hom.app_smul φ (a i) _).trans (congrArg (a i • ·)
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op) (e i)))).symm

/-- A map of modules which is bijective near every point of an open is bijective over it. -/
theorem bijective_app_of_nhds {U : X.Opens}
    (h : ∀ x ∈ U, ∃ W : X.Opens, x ∈ W ∧ ∀ V ≤ W, Function.Bijective (φ.app V)) :
    Function.Bijective (φ.app U) := by
  choose W hxW hW using fun x : U => h x.1 x.2
  let F : TopCat.Sheaf Ab.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let G : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  have nat {V V' : X.Opens} (i : V' ⟶ V) (s : Γ(M, V)) :
      φ.app V' (M.presheaf.map i.op s) = N.presheaf.map i.op (φ.app V s) :=
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) s
  have cover {V : X.Opens} (hV : V ≤ U) : V ≤ ⨆ x, V ⊓ W x := fun x hx =>
    Opens.mem_iSup.2 ⟨⟨x, hV hx⟩, hx, hxW _⟩
  have inj {V : X.Opens} (hV : V ≤ U) : Function.Injective (φ.app V) := fun s t hst =>
    F.eq_of_locally_eq' (fun x => V ⊓ W x) V (fun x => homOfLE inf_le_left) (cover hV) s t
      fun x => (hW x _ inf_le_right).1 ((nat _ s).trans ((congrArg _ hst).trans (nat _ t).symm))
  refine ⟨inj le_rfl, fun t => ?_⟩
  choose s hs using fun x => (hW x (U ⊓ W x) inf_le_right).2
    (N.presheaf.map (homOfLE inf_le_left).op t)
  obtain ⟨g, hg, -⟩ := F.existsUnique_gluing' (fun x => U ⊓ W x) U
    (fun x => homOfLE inf_le_left) (cover le_rfl) s fun x y => by
      refine inj (inf_le_left.trans inf_le_left) ?_
      refine (nat _ (s x)).trans (Eq.trans ?_ (nat _ (s y)).symm)
      rw [hs, hs, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
  exact ⟨g, G.eq_of_locally_eq' (fun x => U ⊓ W x) U (fun x => homOfLE inf_le_left) (cover le_rfl)
    _ _ fun x => (nat _ g).symm.trans ((congrArg _ (hg x)).trans (hs x))⟩

end ClassicalLanglands.CurveBridge
