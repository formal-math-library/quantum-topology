import Canon.LanglandsStatement.SquareRootGerbe

/-!
# The maps between base changes of invertible modules

Semilinear maps with spanning image between invertible modules are base changes, so a linear map
between two sources gives exactly one between the targets, and these span the maps between them.

## Main definitions

* `LanglandsStatement.transfer`: the map of the targets of a map of the sources.
-/

noncomputable section

universe u

namespace LanglandsStatement

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S} {τ : S →+* T}
  {M M' N N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- The composite of semilinear maps, along a map equal to the composite of their maps of rings. -/
def compSemilinear {P : Type u} [AddCommGroup P] [Module T P] {ν : R →+* T}
    (hν : ∀ r, ν r = τ (σ r)) (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) : M →ₛₗ[ν] P where
  toFun x := g (f x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by rw [map_smulₛₗ, map_smulₛₗ, hν]

@[simp]
theorem compSemilinear_apply {P : Type u} [AddCommGroup P] [Module T P] {ν : R →+* T}
    (hν : ∀ r, ν r = τ (σ r)) (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (x : M) :
    compSemilinear hν g f x = g (f x) :=
  rfl

/-- Composites of semilinear maps with spanning images have spanning images. -/
theorem span_range_compSemilinear {P : Type u} [AddCommGroup P] [Module T P] {ν : R →+* T}
    (hν : ∀ r, ν r = τ (σ r)) (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N)
    (hg : Submodule.span T (Set.range g) = ⊤) (hf : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span T (Set.range (compSemilinear hν g f)) = ⊤ :=
  span_range_comp (f := f.toAddMonoidHom) hf (g := g.toAddMonoidHom) (fun a y => g.map_smulₛₗ a y)
    hg

variable [Module.Invertible R M] [Module.Invertible S N] {φ : M →ₛₗ[σ] N}

/-- A map of the sources gives exactly one of the targets. -/
theorem existsUnique_transfer (hφ : Submodule.span S (Set.range φ) = ⊤) (φ' : M' →ₛₗ[σ] N')
    (u : M →ₗ[R] M') : ∃! v : N →ₗ[S] N', ∀ x, v (φ x) = φ' (u x) := by
  obtain ⟨h, ⟨hs, hh⟩, huniq⟩ := existsUnique_semilinear_factor (σ := σ) (τ := RingHom.id S)
    φ.toAddMonoidHom φ.map_smulₛₗ hφ (φ'.toAddMonoidHom.comp u.toAddMonoidHom)
    fun r x => by simp
  exact ⟨{ toFun := h, map_add' := h.map_add, map_smul' := hs }, hh, fun v hv =>
    LinearMap.ext fun y => DFunLike.congr_fun (huniq v.toAddMonoidHom ⟨v.map_smul, hv⟩) y⟩

/-- The map of the targets of a map of the sources, semilinearly in it. -/
def transfer (hφ : Submodule.span S (Set.range φ) = ⊤) (φ' : M' →ₛₗ[σ] N') :
    (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N') where
  toFun u := (existsUnique_transfer hφ φ' u).choose
  map_add' u v := ((existsUnique_transfer hφ φ' (u + v)).choose_spec.2 _ fun x => by
    simp [(existsUnique_transfer hφ φ' u).choose_spec.1,
      (existsUnique_transfer hφ φ' v).choose_spec.1]).symm
  map_smul' r u := ((existsUnique_transfer hφ φ' (r • u)).choose_spec.2 _ fun x => by
    simp [(existsUnique_transfer hφ φ' u).choose_spec.1]).symm

theorem transfer_apply (hφ : Submodule.span S (Set.range φ) = ⊤) (φ' : M' →ₛₗ[σ] N')
    (u : M →ₗ[R] M') (x : M) : transfer hφ φ' u (φ x) = φ' (u x) :=
  (existsUnique_transfer hφ φ' u).choose_spec.1 x

/-- A map that agrees on the image is the transfer. -/
theorem transfer_eq (hφ : Submodule.span S (Set.range φ) = ⊤) (φ' : M' →ₛₗ[σ] N')
    {u : M →ₗ[R] M'} {v : N →ₗ[S] N'} (h : ∀ x, v (φ x) = φ' (u x)) : transfer hφ φ' u = v :=
  ((existsUnique_transfer hφ φ' u).choose_spec.2 v h).symm

/-- The maps of the targets are spanned by those from the sources. -/
theorem span_range_transfer (hφ : Submodule.span S (Set.range φ) = ⊤) {φ' : M' →ₛₗ[σ] N'}
    (hφ' : Submodule.span S (Set.range φ') = ⊤) :
    Submodule.span S (Set.range (transfer hφ φ')) = ⊤ := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have key : ∀ (ξ : M →ₗ[R] R) (z : N'), ∃ w ∈ Submodule.span S (Set.range (transfer hφ φ')),
      ∀ m, w (φ m) = σ (ξ m) • z := by
    intro ξ z
    induction (hφ'.ge (Submodule.mem_top (x := z))) using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x', rfl⟩ := hz
      exact ⟨_, Submodule.subset_span ⟨ξ.smulRight x', rfl⟩, fun m => by
        simp [transfer_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun m => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨w, hw, hwa⟩ := ha
      obtain ⟨w', hw', hwb⟩ := hb
      exact ⟨w + w', add_mem hw hw', fun m => by simp [hwa, hwb]⟩
    | smul c a _ ha =>
      obtain ⟨w, hw, hwa⟩ := ha
      exact ⟨c • w, Submodule.smul_mem _ c hw, fun m => by
        rw [LinearMap.smul_apply, hwa, smul_comm]⟩
  choose w hw hwv using fun i => key ((LinearMap.proj i).comp g) (v (φ (f (Pi.single i 1))))
  suffices v = ∑ i, w i by
    rw [this]
    exact Submodule.sum_mem _ fun i _ => hw i
  refine LinearMap.ext_on hφ ?_
  rintro _ ⟨m, rfl⟩
  rw [LinearMap.sum_apply]
  simp only [hwv]
  have hm : ∑ i, g m i • f (Pi.single i 1) = m := by
    conv_rhs => rw [← LinearMap.id_apply (R := R) m, ← hfg]
    simp only [← map_smul, ← map_sum]
    refine congrArg f ?_
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hm]
  simp

end LanglandsStatement

end
