import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocallyConstantKernel
import Canon.Lemmas.Topology.Sheaves.LocalSystem.Representation
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportMap

/-!
# Simple locally constant sheaves

On a path-connected and locally path-connected space a locally constant sheaf of modules is simple
among the locally constant sheaves if its stalk at one point is a simple module under the
monodromy. No finiteness of the stalk is asked.

## Main results

* `ComplementaryLemmas.simple_of_monodromy`: from the monodromy of a sheaf.
* `ComplementaryLemmas.simple_localSystemSheaf`: from a representation of the fundamental group.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf TopCat.Sheaf.Microlocal
  MicrolocalSheaf

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {X : TopCat.{u}} [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]

/-- A locally constant sheaf is simple among the locally constant sheaves if the only submodules of
a stalk that are stable under the monodromy are zero and the whole stalk. -/
theorem simple_of_monodromy {F : X.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant)
    (T : F.Transport) (x : X) [Nontrivial (F.presheaf.stalk x)]
    (h : ∀ N : Submodule k (F.presheaf.stalk x),
      (∀ g, ∀ a ∈ N, T.monodromy x g a ∈ N) → N = ⊥ ∨ N = ⊤) :
    Simple (C := ObjectProperty.FullSubcategory
      fun G : X.Sheaf (ModuleCat.{u} k) ↦ G.IsLocallyConstant) ⟨F, hF⟩ where
  mono_isIso_iff_nonzero {Y} f hf := by
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro hi rfl
      have h₀ := IsIso.inv_hom_id (0 : Y ⟶ (⟨F, hF⟩ : ObjectProperty.FullSubcategory _))
      have hz : IsZero F := (IsZero.iff_id_eq_zero F).2
        (congrArg (fun g ↦ g.hom) (h₀.symm.trans comp_zero))
      have := ModuleCat.subsingleton_of_isZero ((moduleStalk k x).map_isZero hz)
      exact not_subsingleton (F.presheaf.stalk x) this
    · obtain ⟨S⟩ := Y.property.nonempty_transport
      have hmap {y z : X} (p : Path.Homotopic.Quotient y z) (a : Y.obj.presheaf.stalk y) :
          T.map p (stalkLinearMap f.hom y a) = stalkLinearMap f.hom z (S.map p a) :=
        S.map_stalkMap T Y.property f.hom p a
      -- the image of the stalk map is stable under the monodromy and not zero
      have htop : LinearMap.range (stalkLinearMap f.hom x) = ⊤ := by
        refine (h _ ?_).resolve_left fun h₀ ↦ ?_
        · rintro g _ ⟨a, rfl⟩
          exact ⟨S.monodromy x g a, (hmap _ a).symm⟩
        · refine hne (ObjectProperty.hom_ext _ (eq_zero_of_stalkLinearMap fun y ↦
            LinearMap.ext fun a ↦ ?_))
          let p : Path.Homotopic.Quotient y x := .mk (PathConnectedSpace.somePath y x)
          refine T.injective_map p ?_
          rw [hmap, LinearMap.range_eq_bot.1 h₀]
          exact (map_zero (T.map p)).symm
      have : IsIso f.hom := isIso_of_moduleStalk _ fun y ↦ by
        refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨injective_stalkLinearMap f y, fun b ↦ ?_⟩
        let p : Path.Homotopic.Quotient y x := .mk (PathConnectedSpace.somePath y x)
        obtain ⟨a, ha⟩ : T.map p b ∈ LinearMap.range (stalkLinearMap f.hom x) := htop ▸ trivial
        refine ⟨S.map p.symm a, T.injective_map p ?_⟩
        refine (hmap p _).trans (Eq.trans (congrArg _ ?_) ha)
        rw [← LinearMap.comp_apply, ← S.map_trans, Path.Homotopic.Quotient.symm_trans, S.map_refl,
          LinearMap.id_apply]
      have : IsIso ((ObjectProperty.ι _).map f) := this
      exact isIso_of_reflects_iso f (ObjectProperty.ι _)

/-- The sheaf of a representation of the fundamental group is simple among the locally constant
sheaves if the representation is irreducible. -/
theorem simple_localSystemSheaf (hX : SemilocallySimplyConnected X) {x : X} {V : Type u}
    [AddCommGroup V] [Module k V] [Nontrivial V] (σ : Representation k (FundamentalGroup X x) V)
    (h : ∀ N : Submodule k V, (∀ g, ∀ v ∈ N, σ g v ∈ N) → N = ⊥ ∨ N = ⊤) :
    Simple (C := ObjectProperty.FullSubcategory
      fun G : X.Sheaf (ModuleCat.{u} k) ↦ G.IsLocallyConstant)
        ⟨σ.localSystemSheaf, σ.isLocallyConstant_localSystemSheaf hX⟩ := by
  obtain ⟨T⟩ := (σ.isLocallyConstant_localSystemSheaf hX).nonempty_transport
  obtain ⟨e, he⟩ := σ.exists_localSystemSheaf_equiv hX T
  have := e.toEquiv.nontrivial
  refine simple_of_monodromy _ T x fun N hN ↦ ?_
  refine (h (N.map e.toLinearMap) ?_).imp (fun h₀ ↦ ?_) fun h₁ ↦ ?_
  · rintro g _ ⟨a, ha, rfl⟩
    exact ⟨_, hN g a ha, he g a⟩
  · exact (Submodule.map_eq_bot_iff (e := e)).1 h₀
  · exact (Submodule.map_eq_top_iff (e := e)).1 h₁

end ComplementaryLemmas
