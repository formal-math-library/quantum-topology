import Canon.Lemmas.ClassicalLanglands.CurveBridge.FibreMap

/-!
# Modules with frames are determined by their stalks in the generic fibre

On an integral scheme an isomorphism of generic fibres carrying stalks onto stalks comes from an
isomorphism of modules with frames.

## Main results

* `CurveBridge.nonempty_iso_of_stalks`.
* `CurveBridge.fibreEquiv`, `CurveBridge.mem_stalkSubgroup_fibreEquiv_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}}

variable [AlgebraicGeometry.IsIntegral X] {M N : X.Modules}

/-- The isomorphism of generic fibres of an isomorphism of modules. -/
def fibreEquiv (φ : M ≅ N) : GenericFibre M ≃ₗ[X.functionField] GenericFibre N :=
  LinearEquiv.ofLinearMap (fibreMap φ.hom) (fibreMap φ.inv)
    (by rw [← fibreMap_comp, φ.inv_hom_id, fibreMap_id])
    (by rw [← fibreMap_comp, φ.hom_inv_id, fibreMap_id])

/-- An isomorphism of modules carries stalks onto stalks. -/
theorem mem_stalkSubgroup_fibreEquiv_iff (φ : M ≅ N) {x : X} {v : GenericFibre M} :
    fibreEquiv φ v ∈ stalkSubgroup N x ↔ v ∈ stalkSubgroup M x :=
  ⟨fun h ↦ (fibreEquiv φ).symm_apply_apply v ▸ fibreMap_mem_stalkSubgroup φ.inv h,
    fibreMap_mem_stalkSubgroup φ.hom⟩

/-- A map of generic fibres carrying stalks into stalks comes from a map of modules. -/
theorem exists_hom_of_stalks (hN : HasFrames N)
    (φ : GenericFibre M →ₗ[X.functionField] GenericFibre N)
    (hφ : ∀ (x : X), ∀ v ∈ stalkSubgroup M x, φ v ∈ stalkSubgroup N x) :
    ∃ g : M ⟶ N, fibreMap g = φ := by
  have hex (U : X.Opens) (s : Γ(M, U)) :
      ∃ t : Γ(N, U), ∀ [Nonempty U], toFibre N U t = φ (toFibre M U s) := by
    by_cases hU : Nonempty U
    · obtain ⟨t, ht⟩ := exists_toFibre_eq hN U
        fun x hx ↦ hφ x _ (toFibre_mem_stalkSubgroup s hx)
      exact ⟨t, ht⟩
    · exact ⟨0, fun {h} ↦ absurd h hU⟩
  choose a ha using hex
  have hext {U : X.Opens} {s t : Γ(N, U)} (h : ∀ [Nonempty U], toFibre N U s = toFibre N U t) :
      s = t := by
    by_cases hU : Nonempty U
    · exact toFibre_injective hN U h
    · exact TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ U s t
        fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ hU
  let g : M ⟶ N :=
    ⟨{ app U := ModuleCat.ofHom (R := Γ(X, U.unop)) (X := Γ(M, U.unop)) (Y := Γ(N, U.unop))
        { toFun := a U.unop
          map_add' s t := hext fun {_} ↦ by simp only [map_add, ha]
          map_smul' r s := hext fun {_} ↦ by
            simp only [RingHom.id_apply, toFibre_smul, ha, map_smul] }
       naturality {U V} i := ModuleCat.hom_ext <| LinearMap.ext fun (s : Γ(M, U.unop)) ↦ by
        change a V.unop (M.presheaf.map (homOfLE i.unop.le).op s) =
          N.presheaf.map (homOfLE i.unop.le).op (a U.unop s)
        refine hext fun {hV} ↦ ?_
        have : Nonempty U.unop := hV.map fun x ↦ ⟨x.1, i.unop.le x.2⟩
        rw [ha, toFibre_res, toFibre_res, ha] }⟩
  refine ⟨g, LinearMap.ext fun v ↦ fibreMap_eq g (g := φ.toAddMonoidHom) (fun U _ s ↦ ?_) v⟩
  exact (ha U s).symm

/-- A map of modules with frames is determined by its map of generic fibres. -/
theorem hom_ext_fibreMap (hN : HasFrames N) {g h : M ⟶ N} (H : fibreMap g = fibreMap h) : g = h :=
  Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
    by_cases hU : Nonempty U
    · apply toFibre_injective hN U
      rw [← fibreMap_toFibre, ← fibreMap_toFibre, H]
    · exact TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ U _ _
        fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ hU

/-- **Modules with frames are isomorphic when their generic fibres are, stalk by stalk.** -/
theorem nonempty_iso_of_stalks (hM : HasFrames M) (hN : HasFrames N)
    (φ : GenericFibre M ≃ₗ[X.functionField] GenericFibre N)
    (hφ : ∀ (x : X) (v : GenericFibre M), φ v ∈ stalkSubgroup N x ↔ v ∈ stalkSubgroup M x) :
    Nonempty (M ≅ N) := by
  obtain ⟨g, hg⟩ := exists_hom_of_stalks hN φ.toLinearMap fun x v hv ↦ (hφ x v).2 hv
  obtain ⟨h, hh⟩ := exists_hom_of_stalks hM φ.symm.toLinearMap fun x v hv ↦
    (hφ x _).1 (by rwa [LinearEquiv.coe_coe, φ.apply_symm_apply])
  refine ⟨⟨g, h, hom_ext_fibreMap hM ?_, hom_ext_fibreMap hN ?_⟩⟩
  · rw [fibreMap_comp, fibreMap_id, hg, hh]
    exact LinearMap.ext φ.symm_apply_apply
  · rw [fibreMap_comp, fibreMap_id, hg, hh]
    exact LinearMap.ext φ.apply_symm_apply

end ClassicalLanglands.CurveBridge
