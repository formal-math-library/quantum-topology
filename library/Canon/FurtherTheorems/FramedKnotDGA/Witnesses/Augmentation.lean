/-
Augmentations of semifree algebras with isomorphic homology.
-/
import Canon.KnotContact.StableTameIsomorphism

/-!
# Augmentations and homology

An augmentation of a semifree differential graded algebra vanishes in positive degrees, so it is a
homomorphism from the homology in degree `0`.  It carries over along isomorphisms of homology.

* `FurtherTheorems.FramedKnotDGA.exists_augmentation_of_homologyEquiv`.
-/

noncomputable section

namespace FurtherTheorems.FramedKnotDGA

open FreeAlgebra KnotContact NgDGA

variable {R : Type*} [CommRing R] {X Y : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
  {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}

/-- An algebra map that vanishes on the generators of positive degree vanishes in positive
degrees. -/
theorem map_eq_zero_of_mem_homog {ε : FreeAlgebra R X →ₐ[R] R}
    (hε : ∀ x, deg x ≠ 0 → ε (ι R x) = 0) {k : ℕ} (hk : k ≠ 0) {z : FreeAlgebra R X}
    (hz : z ∈ homog R deg k) : ε z = 0 := by
  refine Submodule.span_induction (p := fun z _ => ε z = 0) ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hz
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ w, deg x ≠ 0 := by
    by_contra! h
    exact hk (hw.symm.trans (List.sum_eq_zero fun n hn => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      exact h x hx))
  rw [map_list_prod]
  exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, hε x hx0⟩)

/-- An augmentation carries over along a graded isomorphism of homology. -/
theorem exists_augmentation_of_homologyEquiv (hd : ∀ x, d x ∈ homog R deg (deg x - 1))
    (hd0 : ∀ x, deg x = 0 → d x = 0) (φ : Homology deg d ≃ₐ[R] Homology deg' d')
    {ε' : FreeAlgebra R Y →ₐ[R] R} (hε' : ∀ y, ε' (signedDer deg' d' y) = 0) :
    ∃ ε : FreeAlgebra R X →ₐ[R] R, (∀ x, deg x ≠ 0 → ε (ι R x) = 0) ∧
      ∀ x, ε (signedDer deg d x) = 0 := by
  let ψ : Homology deg' d' →ₐ[R] R := RingQuot.liftAlgHom R ⟨ε'.comp (cycles deg' d').val,
    fun a b ⟨p, hp⟩ => by
      have h := hε' p
      rw [hp, map_sub, sub_eq_zero] at h
      exact h⟩
  have hc : ∀ x : {x // deg x = 0}, ι R x.1 ∈ cycles deg d := fun x => by
    change signedDer deg d (ι R x.1) = 0
    rw [signedDer_ι, hd0 _ x.2]
  let J : FreeAlgebra R {x // deg x = 0} →ₐ[R] cycles deg d := lift R fun x => ⟨ι R x.1, hc x⟩
  classical
  let ε : FreeAlgebra R X →ₐ[R] R := lift R fun x =>
    if h : deg x = 0 then ψ (φ (Homology.mk deg d ⟨ι R x, hc ⟨x, h⟩⟩)) else 0
  have hε : ∀ x, deg x ≠ 0 → ε (ι R x) = 0 := fun x hx => by simp [ε, hx]
  have hJ : ε.comp ((cycles deg d).val.comp J) =
      ψ.comp ((φ : Homology deg d →ₐ[R] Homology deg' d').comp ((Homology.mk deg d).comp J)) := by
    ext x
    simp [ε, J, x.2]
  have h0 : ∀ z ∈ homog R deg 0, ∃ y, (J y : FreeAlgebra R X) = z := fun z hz => by
    refine Submodule.span_induction (p := fun z _ => ∃ y, (J y : FreeAlgebra R X) = z) ?_
      ⟨0, by simp⟩ (fun a b _ _ ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by simp [hy, hy']⟩)
      (fun r a _ ⟨y, hy⟩ => ⟨r • y, by simp [hy]⟩) hz
    rintro _ ⟨w, hw, rfl⟩
    have h : ∀ x ∈ w, deg x = 0 := fun x hx =>
      Nat.eq_zero_of_le_zero (hw ▸ List.single_le_sum (by simp) _ (List.mem_map_of_mem hx))
    refine ⟨((w.attach.map fun x => (⟨x.1, h x.1 x.2⟩ : {x // deg x = 0})).map (ι R)).prod, ?_⟩
    rw [← Subalgebra.coe_val, ← AlgHom.comp_apply, map_list_prod, List.map_map, List.map_map]
    congr 1
    conv_rhs => rw [← w.attach_map_subtype_val, List.map_map]
    exact List.map_congr_left fun x _ => by simp [J]
  have hg : ∀ x, ε (d x) = 0 := fun x => by
    rcases eq_or_ne (deg x - 1) 0 with h | h
    · obtain ⟨y, hy⟩ := h0 _ (h ▸ hd x)
      have hm : Homology.mk deg d (J y) = 0 := (RingQuot.mkAlgHom_rel R
        (show Homologous deg d (J y) 0 from ⟨ι R x, by simp [hy]⟩)).trans (map_zero _)
      have := DFunLike.congr_fun hJ y
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, hy, hm, map_zero] at this
      exact this
    · exact map_eq_zero_of_mem_homog hε h (hd x)
  refine ⟨ε, hε, fun x => ?_⟩
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => rw [signedDer_ι, hg]
  | mul a b ha hb =>
    rw [signedDer_mul, map_add, map_mul, map_mul, ha, hb, zero_mul, mul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

end FurtherTheorems.FramedKnotDGA
