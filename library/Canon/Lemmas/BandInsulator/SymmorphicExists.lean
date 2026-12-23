import Canon.Lemmas.BandInsulator.SymmorphicExt
import Mathlib.GroupTheory.Complement

/-!
# Lattice symmetries that are symmorphic

A crystallographic group is symmorphic if it is the semidirect product of its translations and a
subgroup.  The signs and the extension then come from the point group, since both are trivial on
the translations, and the section is the only choice in a symmorphic structure.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.exists_symmorphic_range_iff`,
  `AltlandZirnbauer.LatticeSymmetry.nonempty_symmorphic_iff`: the sections of the symmorphic
  structures are the complements of the translations.
* `AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_equiv`: the rest of the structure is
  unique up to a unique isomorphism.
-/

noncomputable section

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The group of the lifted translations is normal in the extended group. -/
theorem normal_range_splitting (σ : LatticeSymmetry d) : σ.splitting.range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨n, rfl⟩ e
  exact ⟨_, (σ.conj_splitting e n).symm⟩

/-- Only the identity of the circle is a lifted translation. -/
theorem inl_mem_range_splitting {z : Circle}
    (h : σ.extension.ext.inl z ∈ σ.splitting.range) : z = 1 := by
  obtain ⟨n, hn⟩ := h
  have h1 : (n : σ.sym) = 1 := by
    rw [← σ.rightHom_splitting, hn, GroupExtension.rightHom_inl]
  have h2 : n = 1 := Subtype.ext h1
  rw [h2, map_one] at hn
  exact σ.extension.ext.inl_injective (hn.symm.trans (map_one _).symm)

/-- A complement of the translations is the image of the section of a symmorphic structure. -/
theorem exists_symmorphic_of_isComplement {P : Subgroup σ.sym}
    (hP : P.IsComplement' σ.translations) : ∃ s : σ.Symmorphic, s.sec.range = P := by
  have := σ.normal
  have := σ.normal_range_splitting
  let e : σ.sym ⧸ σ.translations ≃* P := hP.QuotientMulEquiv
  let p : σ.sym →* P := e.toMonoidHom.comp (QuotientGroup.mk' σ.translations)
  have hp1 (g : P) : p g = g := e.eq_symm_apply.1 rfl
  have hp2 (g : σ.sym) : p g = 1 ↔ g ∈ σ.translations :=
    (map_eq_one_iff e e.injective).trans (QuotientGroup.eq_one_iff g)
  have hsign (φ : σ.sym →* ℤˣ) (hφ : ∀ n ∈ σ.translations, φ n = 1) (g : σ.sym) :
      φ g = φ (p g) := by
    have h : p (g * (p g : σ.sym)⁻¹) = 1 := by rw [map_mul, map_inv, hp1, mul_inv_cancel]
    have h' := hφ _ ((hp2 _).1 h)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h'
  let r : σ.extension.carrier ⧸ σ.splitting.range →* P :=
    QuotientGroup.lift _ (p.comp σ.extension.ext.rightHom) (by
      rintro _ ⟨n, rfl⟩
      exact (hp2 _).2 (by rw [σ.rightHom_splitting]; exact n.2))
  refine ⟨{
    point := P
    proj := p
    sec := P.subtype
    proj_sec := hp1
    ker_proj := Subgroup.ext hp2
    antiunitary := σ.antiunitary.comp P.subtype
    hamiltonian := σ.hamiltonian.comp P.subtype
    antiunitary_proj := hsign _ σ.antiunitary_translation
    hamiltonian_proj := hsign _ σ.hamiltonian_translation
    extension := {
      carrier := σ.extension.carrier ⧸ σ.splitting.range
      ext := {
        inl := (QuotientGroup.mk' _).comp σ.extension.ext.inl
        rightHom := r
        inl_injective := (injective_iff_map_eq_one _).2 fun z hz =>
          inl_mem_range_splitting ((QuotientGroup.eq_one_iff _).1 hz)
        range_inl_eq_ker_rightHom := ?_
        rightHom_surjective := ?_ }
      conj_inl := ?_ }
    map := QuotientGroup.mk' _
    map_inl := fun _ => rfl
    rightHom_map := fun _ => rfl
    map_splitting := fun n => (QuotientGroup.eq_one_iff _).2 ⟨n, rfl⟩ }, P.range_subtype⟩
  · ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      show p (σ.extension.ext.rightHom (σ.extension.ext.inl z)) = 1
      rw [GroupExtension.rightHom_inl, map_one]
    · intro ha
      have hn := (hp2 _).1 (show p (σ.extension.ext.rightHom a) = 1 from ha)
      have hk : a * (σ.splitting ⟨_, hn⟩)⁻¹ ∈ σ.extension.ext.inl.range := by
        rw [σ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
          σ.rightHom_splitting, mul_inv_cancel]
      obtain ⟨z, hz⟩ := hk
      refine ⟨z, (QuotientGroup.eq.2 ?_ : (_ : σ.extension.carrier ⧸ σ.splitting.range) = _)⟩
      rw [hz]
      simp
  · intro g
    obtain ⟨a, ha⟩ := σ.extension.ext.rightHom_surjective g
    exact ⟨(a : σ.extension.carrier ⧸ σ.splitting.range), by
      show p (σ.extension.ext.rightHom a) = g
      rw [ha, hp1]⟩
  · intro x z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have h := congrArg (QuotientGroup.mk' σ.splitting.range) (σ.extension.conj_inl a z)
    rw [hsign _ σ.antiunitary_translation] at h
    exact h

/-- **When a lattice symmetry is symmorphic.**  The images of the sections of its symmorphic
structures are the subgroups that complement the translations. -/
theorem exists_symmorphic_range_iff (P : Subgroup σ.sym) :
    (∃ s : σ.Symmorphic, s.sec.range = P) ↔ P.IsComplement' σ.translations := by
  refine ⟨?_, exists_symmorphic_of_isComplement⟩
  rintro ⟨s, rfl⟩
  have hN (g : σ.sym) : g ∈ σ.translations ↔ s.proj g = 1 := by rw [← s.ker_proj, MonoidHom.mem_ker]
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (Subgroup.disjoint_def.2 ?_)
    (Set.eq_univ_of_forall fun g => ?_)
  · rintro _ ⟨g, rfl⟩ hg
    rw [hN, s.proj_sec] at hg
    rw [hg, map_one]
  · refine Set.mem_mul.2 ⟨s.sec (s.proj g), ⟨_, rfl⟩, (s.sec (s.proj g))⁻¹ * g, (hN _).2 ?_,
      mul_inv_cancel_left _ _⟩
    rw [map_mul, map_inv, s.proj_sec, inv_mul_cancel]

/-- A lattice symmetry has a symmorphic structure if and only if its group is the semidirect
product of the translations and a subgroup. -/
theorem nonempty_symmorphic_iff (σ : LatticeSymmetry d) :
    Nonempty σ.Symmorphic ↔ ∃ P : Subgroup σ.sym, P.IsComplement' σ.translations :=
  ⟨fun ⟨s⟩ => ⟨_, (exists_symmorphic_range_iff _).1 ⟨s, rfl⟩⟩, fun ⟨_, hP⟩ =>
    have ⟨s, _⟩ := exists_symmorphic_of_isComplement hP
    ⟨s⟩⟩

/-- Two surjective homomorphisms with the same kernel have isomorphic images, in one way. -/
theorem existsUnique_mulEquiv_of_ker_eq {G H H' : Type*} [Group G] [Group H] [Group H']
    {f : G →* H} {f' : G →* H'} (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (h : f.ker = f'.ker) : ∃! e : H ≃* H', ∀ g, e (f g) = f' g := by
  refine ⟨((QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h)).trans
      (QuotientGroup.quotientKerEquivOfSurjective f' hf'), fun g => ?_, fun e he => ?_⟩
  · have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f g) = (g : G ⧸ f.ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1]
    rfl
  · refine MulEquiv.ext fun x => ?_
    obtain ⟨g, rfl⟩ := hf x
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f g) = (g : G ⧸ f.ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1, he]
    rfl

namespace Symmorphic

/-- The kernel of the map to the extension of the point group is the group of the lifted
translations. -/
theorem ker_map (s : σ.Symmorphic) : s.map.ker = σ.splitting.range := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · have hn : σ.extension.ext.rightHom x ∈ σ.translations := by
      rw [← s.ker_proj, MonoidHom.mem_ker, ← s.rightHom_map, MonoidHom.mem_ker.1 hx, map_one]
    exact ⟨⟨_, hn⟩, s.eq_of_map (σ.rightHom_splitting _) ((s.map_splitting _).trans hx.symm)⟩
  · rintro ⟨n, rfl⟩
    exact s.map_splitting n

/-- **The section is the only choice in a symmorphic structure.**  The point groups of two
structures are isomorphic, and so are their extensions, in exactly one way over the given group and
its extension, and the signs agree. -/
theorem existsUnique_equiv (s s' : σ.Symmorphic) :
    (∃! e : s.point ≃* s'.point, ∀ g, e (s.proj g) = s'.proj g) ∧
    (∃! F : s.extension.carrier ≃* s'.extension.carrier, ∀ x, F (s.map x) = s'.map x) ∧
    ∀ g, s.antiunitary (s.proj g) = s'.antiunitary (s'.proj g) ∧
      s.hamiltonian (s.proj g) = s'.hamiltonian (s'.proj g) := by
  refine ⟨existsUnique_mulEquiv_of_ker_eq (fun g => ⟨_, s.proj_sec g⟩) (fun g => ⟨_, s'.proj_sec g⟩)
      (s.ker_proj.trans s'.ker_proj.symm),
    existsUnique_mulEquiv_of_ker_eq (fun e => ⟨_, s.map_sectionLift e⟩)
      (fun e => ⟨_, s'.map_sectionLift e⟩) (s.ker_map.trans s'.ker_map.symm), fun g =>
    ⟨(s.antiunitary_proj g).symm.trans (s'.antiunitary_proj g),
      (s.hamiltonian_proj g).symm.trans (s'.hamiltonian_proj g)⟩⟩

end Symmorphic

end AltlandZirnbauer.LatticeSymmetry

end
