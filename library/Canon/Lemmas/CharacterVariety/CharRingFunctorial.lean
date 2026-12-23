import Canon.Lemmas.CharacterVariety.CharRing

/-!
# The universal representation and character rings are functorial in the group

A homomorphism of groups `f : Γ → Γ'` gives a `k`-algebra map from the universal representation
ring of `Γ` to that of `Γ'`, carrying the universal matrix of `γ` to the universal matrix of
`f γ`.  It commutes with the conjugation endomorphisms, so it maps the universal character ring
of `Γ` into that of `Γ'`; an isomorphism of groups gives an isomorphism of the universal
character rings.

## Main definitions

* `CharacterVariety.RepRing.map k f`: the map of universal representation rings.
* `CharacterVariety.CharRing.map k f`: the map of universal character rings.
* `CharacterVariety.CharRing.mapEquiv k e`: the isomorphism given by an isomorphism of groups.
-/

namespace CharacterVariety

variable (k : Type*) [CommRing k] {Γ Γ' Γ'' : Type*} [Group Γ] [Group Γ'] [Group Γ'']

namespace RepRing

/-- The `k`-algebra map of universal representation rings given by a homomorphism of groups
`f : Γ →* Γ'`: it carries the universal matrix of `γ` to the universal matrix of `f γ`. -/
noncomputable def map (f : Γ →* Γ') : RepRing k Γ →ₐ[k] RepRing k Γ' :=
  liftHom ((univRep k Γ').comp f)

theorem map_map_univMatrix (f : Γ →* Γ') (γ : Γ) :
    (univMatrix k Γ γ).map (map k f) = univMatrix k Γ' (f γ) :=
  map_liftHom_univMatrix ((univRep k Γ').comp f) γ

theorem map_id : map k (MonoidHom.id Γ) = AlgHom.id k (RepRing k Γ) := by
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  rw [map_map_univMatrix]
  ext i j
  rfl

theorem map_comp (g : Γ' →* Γ'') (f : Γ →* Γ') :
    map k (g.comp f) = (map k g).comp (map k f) := by
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  have h : (univMatrix k Γ γ).map ((map k g).comp (map k f))
      = ((univMatrix k Γ γ).map (map k f)).map (map k g) := by
    ext i j
    rfl
  rw [h, map_map_univMatrix, map_map_univMatrix, map_map_univMatrix]
  rfl

/-- The map given by a homomorphism of groups commutes with the conjugation endomorphisms. -/
theorem map_comp_conjHom (f : Γ →* Γ') (P : Matrix.GeneralLinearGroup (Fin 2) k) :
    (map k f).comp (conjHom k Γ P) = (conjHom k Γ' P).comp (map k f) := by
  refine algHom_ext_univMatrix k Γ fun γ => ?_
  have h : (univMatrix k Γ γ).map ((conjHom k Γ' P).comp (map k f))
      = ((univMatrix k Γ γ).map (map k f)).map (conjHom k Γ' P) := by
    ext i j
    rfl
  rw [map_comp_conjHom_univMatrix, h, map_map_univMatrix, map_conjHom_univMatrix]

end RepRing

namespace CharRing

theorem map_mem (f : Γ →* Γ') {x : RepRing k Γ} (hx : x ∈ CharRing k Γ) :
    RepRing.map k f x ∈ CharRing k Γ' := fun P => by
  have h := congrArg (fun g : RepRing k Γ →ₐ[k] RepRing k Γ' => g x)
    (RepRing.map_comp_conjHom k f P)
  simp only [AlgHom.comp_apply] at h
  rw [← h, hx P]

/-- The `k`-algebra map of universal character rings given by a homomorphism of groups. -/
noncomputable def map (f : Γ →* Γ') : CharRing k Γ →ₐ[k] CharRing k Γ' :=
  ((RepRing.map k f).comp (CharRing k Γ).val).codRestrict (CharRing k Γ')
    fun x => map_mem k f x.2

theorem coe_map (f : Γ →* Γ') (x : CharRing k Γ) :
    (map k f x : RepRing k Γ') = RepRing.map k f (x : RepRing k Γ) :=
  rfl

/-- The isomorphism of universal character rings given by an isomorphism of groups. -/
noncomputable def mapEquiv (e : Γ ≃* Γ') : CharRing k Γ ≃ₐ[k] CharRing k Γ' :=
  AlgEquiv.ofAlgHom (map k e.toMonoidHom) (map k e.symm.toMonoidHom)
    (by
      ext x
      rw [AlgHom.comp_apply, coe_map, coe_map, ← AlgHom.comp_apply, ← RepRing.map_comp]
      have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id Γ' := by
        ext y
        simp
      rw [h, RepRing.map_id]
      rfl)
    (by
      ext x
      rw [AlgHom.comp_apply, coe_map, coe_map, ← AlgHom.comp_apply, ← RepRing.map_comp]
      have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id Γ := by
        ext y
        simp
      rw [h, RepRing.map_id]
      rfl)

end CharRing

end CharacterVariety
