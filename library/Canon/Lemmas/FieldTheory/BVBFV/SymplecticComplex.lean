/-
Odd symplectic complexes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Mathlib.LinearAlgebra.Projection

/-!
# Odd symplectic complexes

A quadratic form on an odd symplectic space gives a differential.  When this squares to zero and
a map `Φ` that preserves the forms lifts its cohomology, the orthogonal of the image of `Φ` is an
acyclic complex, which has a Lagrangian subspace on which the quadratic form is nondegenerate.
This is the linear algebra of the fibre of a BV pushforward along a quasi-isomorphism.

## Main results

* `BVBFV.IsOddSymplectic.exists_unique_differential`: the differential of a bilinear form.
* `BVBFV.IsOddSymplectic.isCompl_orthogonal_range`, `orthogonal_inf_ker`: the complement is acyclic.
* `BVBFV.IsOddSymplectic.exists_lagrangian`: a Lagrangian with nondegenerate quadratic form.
-/

open Module

universe u

namespace BVBFV.IsOddSymplectic

variable {V V₀ : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {D : ∀ g k, V g →ₗ[ℝ] V k} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {W : ∀ g, Submodule ℝ (V g)}

/-- A vector which pairs to zero with every vector is zero. -/
theorem eq_zero_of_forall (hb : IsOddSymplectic b) {g : ℤ} {v : V g}
    (hv : ∀ h w, b g h v w = 0) : v = 0 :=
  hb.2.2.2.2 g v hv

/-- A bilinear form of degree zero is `b (D ·, ·)` for a unique `D` of degree `-1`. -/
theorem exists_unique_differential (hb : IsOddSymplectic b)
    (Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (hQ : ∀ g h, g + h ≠ 0 → Q g h = 0) :
    ∃! D : ∀ g k, V g →ₗ[ℝ] V k, (∀ g k, k ≠ g - 1 → D g k = 0) ∧
      ∀ g h v w, b (g - 1) h (D g (g - 1) v) w = Q g h v w := by
  have hbij : ∀ k, Function.Bijective (b k (-1 - k)) := by
    refine fun k => ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun φ => ?_⟩
    · refine hb.eq_zero_of_pairing (g := -1 - k) (by ring) fun w => ?_
      rw [hb.2.2.2.1]
      exact LinearMap.congr_fun hv w
    · obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -1 - k) (h := k) (by ring) φ
      exact ⟨w, LinearMap.ext fun v => (hb.2.2.2.1 _ _ _ _).trans (hw v)⟩
  refine ⟨fun g k => if k = g - 1 then
      (LinearEquiv.ofBijective (b k (-1 - k)) (hbij k)).symm.toLinearMap.comp (Q g (-1 - k))
    else 0, ⟨fun g k hk => if_neg hk, fun g h v w => ?_⟩, ?_⟩
  · by_cases hgh : g + h = 0
    · obtain rfl : h = -1 - (g - 1) := by omega
      simp only [if_true, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact LinearMap.congr_fun ((LinearEquiv.ofBijective _ (hbij (g - 1))).apply_symm_apply _) w
    · rw [hb.2.2.1 _ _ (by omega), hQ g h hgh]
      rfl
  · rintro D ⟨hD0, hD⟩
    funext g k
    by_cases hk : k = g - 1
    · subst hk
      simp only [if_true]
      refine LinearMap.ext fun v => (hbij (g - 1)).1 ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine LinearMap.ext fun w => (hD g _ v w).trans ?_
      exact (LinearMap.congr_fun
        ((LinearEquiv.ofBijective _ (hbij (g - 1))).apply_symm_apply _) w).symm
    · rw [hD0 g k hk, if_neg hk]

/-- The image of a map preserving the forms meets its orthogonal in zero, and the map is
injective. -/
theorem eq_zero_of_map_mem_orthogonal (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) {g : ℤ} {x : V₀ g}
    (hx : ∀ h y, b g h (Φ g x) (Φ h y) = 0) : x = 0 :=
  hb₀.eq_zero_of_forall fun h y => (hΦ g h x y).symm.trans (hx h y)

/-- The form pulled back by a map preserving the forms is symplectic. -/
theorem pullback (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) :
    IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h) :=
  (funext fun g => funext fun h => LinearMap.ext₂ (hΦ g h) :
    (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) = b₀) ▸ hb₀

/-- A map preserving the forms is injective. -/
theorem injective_of_preserves (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y) (g : ℤ) :
    Function.Injective (Φ g) :=
  (injective_iff_map_eq_zero _).2 fun x hx =>
    eq_zero_of_map_mem_orthogonal hb₀ hΦ fun h y => by rw [hx, map_zero, LinearMap.zero_apply]

/-- The orthogonal of the image of a map preserving the forms is a complement of it. -/
theorem isCompl_orthogonal_range (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hW : ∀ g v, v ∈ W g ↔ ∀ h y, b g h v (Φ h y) = 0) (g : ℤ) :
    IsCompl (LinearMap.range (Φ g)) (W g) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · rintro _ ⟨x, rfl⟩ hx
    rw [eq_zero_of_map_mem_orthogonal hb₀ hΦ ((hW g _).1 hx), map_zero]
  · obtain ⟨u, hu⟩ := hb₀.exists_pairing_eq (g := -1 - g) (h := g) (by ring)
      ((b g (-1 - g) v).comp (Φ (-1 - g)))
    refine Submodule.mem_sup.2 ⟨Φ g u, ⟨u, rfl⟩, v - Φ g u, (hW g _).2 fun h y => ?_, by abel⟩
    by_cases hh : g + h = -1
    · obtain rfl : h = -1 - g := by omega
      rw [map_sub, LinearMap.sub_apply, hΦ, hb₀.2.2.2.1, hu, LinearMap.comp_apply, sub_self]
    · rw [hb.2.2.1 g h hh]
      rfl

section complex

variable (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hsym : ∀ g h v w, b (g - 1) h (D g (g - 1) v) w = 0 → b (h - 1) g (D h (h - 1) w) v = 0)
  (hsq : ∀ g k l v, D k l (D g k v) = 0)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hΦD : ∀ g x, D g (g - 1) (Φ g x) = 0)
  (hW : ∀ g v, v ∈ W g ↔ ∀ h y, b g h v (Φ h y) = 0)

include hsym in
/-- Boundaries are orthogonal to cycles. -/
theorem pairing_range_ker {g h : ℤ} (y : V (g + 1)) {v : V h} (hv : D h (h - 1) v = 0) :
    b g h (D (g + 1) g y) v = 0 := by
  have h0 := hsym h (g + 1) v y (by rw [hv, map_zero, LinearMap.zero_apply])
  rw [add_sub_cancel_right] at h0
  exact h0

include hsym hΦD hW in
/-- Boundaries lie in the orthogonal of the image. -/
theorem range_le_orthogonal (g : ℤ) : LinearMap.range (D (g + 1) g) ≤ W g := by
  rintro _ ⟨y, rfl⟩
  exact (hW g _).2 fun h x => pairing_range_ker hsym y (hΦD h x)

variable (hker : ∀ g, LinearMap.ker (D g (g - 1)) ≤
    LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g))

include hb₀ hsym hΦ hΦD hW hker hsq in
/-- The cycles in the orthogonal of the image are the boundaries. -/
theorem orthogonal_inf_ker (g : ℤ) :
    W g ⊓ LinearMap.ker (D g (g - 1)) = LinearMap.range (D (g + 1) g) := by
  refine le_antisymm ?_ (le_inf (range_le_orthogonal hsym hΦD hW g) ?_)
  · rintro v ⟨hvW, hvD⟩
    obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (hker g hvD)
    have hzW := range_le_orthogonal hsym hΦD hW g hz
    have hx : x = 0 := eq_zero_of_map_mem_orthogonal hb₀ hΦ
      ((hW g _).1 (by simpa using (W g).sub_mem hvW hzW))
    rwa [hx, map_zero, zero_add]
  · rintro _ ⟨y, rfl⟩
    exact hsq _ _ _ y

include hb hb₀ hΦ hΦD hW in
/-- The boundaries are those of the orthogonal of the image. -/
theorem map_orthogonal_eq_range (g : ℤ) :
    (W (g + 1)).map (D (g + 1) g) = LinearMap.range (D (g + 1) g) := by
  refine le_antisymm (fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩) ?_
  rintro _ ⟨y, rfl⟩
  have hy := (isCompl_orthogonal_range hb hb₀ hΦ hW (g + 1)).sup_eq_top.symm ▸
    Submodule.mem_top (x := y)
  obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
  refine ⟨w, hw, ?_⟩
  have h0 := hΦD (g + 1) x
  rw [add_sub_cancel_right] at h0
  rw [map_add, h0, zero_add]

include hb hb₀ hsym hΦ hΦD hW hker hsq in
/-- The orthogonal of the image has a Lagrangian on which the quadratic form is nondegenerate. -/
theorem exists_lagrangian :
    ∃ L : ∀ g, Submodule ℝ (V g), (∀ g, L g ≤ W g) ∧
      (∀ g, ∀ v ∈ W g, ((∀ h, ∀ w ∈ L h, b g h v w = 0) ↔ v ∈ L g)) ∧
      ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, b (g - 1) h (D g (g - 1) v) w = 0) → v = 0 := by
  classical
  have hZW := range_le_orthogonal hsym hΦD hW
  have hZker := orthogonal_inf_ker hb₀ hsym hsq hΦ hΦD hW hker
  have hZZ : ∀ g h z z', z ∈ LinearMap.range (D (g + 1) g) → z' ∈ LinearMap.range (D (h + 1) h) →
      b g h z z' = 0 := by
    rintro g h _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact pairing_range_ker hsym y (hsq _ _ _ y')
  have hnd : ∀ g, ∀ v ∈ W g, (∀ h, ∀ w ∈ W h, b g h v w = 0) → v = 0 := by
    intro g v hv h0
    refine hb.eq_zero_of_forall fun h w => ?_
    have hw := (isCompl_orthogonal_range hb hb₀ hΦ hW h).sup_eq_top.symm ▸
      Submodule.mem_top (x := w)
    obtain ⟨_, ⟨x, rfl⟩, w', hw', rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, (hW g v).1 hv, h0 h w' hw', add_zero]
  choose K hK using fun g => (LinearMap.range (D (g + 1) g)).exists_isCompl
  let C := fun g => W g ⊓ K g
  let L := fun g => if 0 ≤ g then C g else
    W g ⊓ LinearMap.ker (((b g (-1 - g)).compl₂ (C (-1 - g)).subtype))
  have hLneg : ∀ g, ¬0 ≤ g → ∀ v, v ∈ L g ↔
      v ∈ W g ∧ ∀ w ∈ C (-1 - g), b g (-1 - g) v w = 0 := by
    intro g hg v
    simp only [L, if_neg hg, Submodule.mem_inf, LinearMap.mem_ker]
    exact and_congr_right fun _ => ⟨fun h w hw => LinearMap.congr_fun h ⟨w, hw⟩,
      fun h => LinearMap.ext fun w => h w.1 w.2⟩
  have hLpos : ∀ g, 0 ≤ g → L g = C g := fun g hg => if_pos hg
  have hLW : ∀ g, L g ≤ W g := by
    intro g
    by_cases hg : 0 ≤ g
    · rw [hLpos g hg]; exact inf_le_left
    · exact fun v hv => ((hLneg g hg v).1 hv).1
  have hCdec : ∀ g, ∀ v ∈ W g, ∃ z ∈ LinearMap.range (D (g + 1) g), ∃ c ∈ C g, z + c = v := by
    intro g v hv
    have hv' := (hK g).sup_eq_top.symm ▸ Submodule.mem_top (x := v)
    obtain ⟨z, hz, c, hc, rfl⟩ := Submodule.mem_sup.1 hv'
    exact ⟨z, hz, c, ⟨by simpa using (W g).sub_mem hv (hZW g hz), hc⟩, rfl⟩
  have hdec : ∀ g, ∀ v ∈ W g, ∃ z ∈ LinearMap.range (D (g + 1) g), ∃ l ∈ L g, z + l = v := by
    intro g v hv
    by_cases hg : 0 ≤ g
    · rw [hLpos g hg]; exact hCdec g v hv
    -- the functional `b (v, ·)` on the complement is that of a boundary
    have hdis : Disjoint (C (-1 - g)) (LinearMap.range (D (-1 - g + 1) (-1 - g)) ⊔
        LinearMap.range (Φ (-1 - g))) := by
      refine Submodule.disjoint_def.2 fun c hc hc' => ?_
      obtain ⟨z, hz, _, ⟨x, rfl⟩, hzx⟩ := Submodule.mem_sup.1 hc'
      have hx : x = 0 := eq_zero_of_map_mem_orthogonal hb₀ hΦ ((hW _ _).1 (by
        have := (W (-1 - g)).sub_mem hc.1 (hZW _ hz)
        rwa [← hzx, add_sub_cancel_left] at this))
      rw [hx, map_zero, add_zero] at hzx
      exact Submodule.disjoint_def.1 (hK (-1 - g)).disjoint c (hzx ▸ hz) hc.2
    obtain ⟨φ, hφ, hφ0⟩ : ∃ φ : V (-1 - g) →ₗ[ℝ] ℝ, (∀ c ∈ C (-1 - g), φ c = b g (-1 - g) v c) ∧
        ∀ x ∈ LinearMap.range (D (-1 - g + 1) (-1 - g)) ⊔ LinearMap.range (Φ (-1 - g)),
          φ x = 0 := by
      set S := LinearMap.range (D (-1 - g + 1) (-1 - g)) ⊔ LinearMap.range (Φ (-1 - g))
      obtain ⟨T, hST, hCT⟩ : ∃ T, IsCompl S T ∧ C (-1 - g) ≤ T := by
        obtain ⟨R, hR⟩ := (S ⊔ C (-1 - g)).exists_isCompl
        refine ⟨C (-1 - g) ⊔ R, ⟨?_, ?_⟩, le_sup_left⟩
        · exact Disjoint.disjoint_sup_right_of_disjoint_sup_left hdis.symm hR.disjoint
        · rw [codisjoint_iff, ← sup_assoc, hR.sup_eq_top]
      refine ⟨(b g (-1 - g) v).comp (T.subtype.comp (T.projectionOnto S hST.symm)),
        fun c hc => ?_, fun x hx => ?_⟩
      · simp only [LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.projectionOnto_apply_of_mem_left hST.symm (hCT hc)]
      · simp only [LinearMap.comp_apply,
          Submodule.projectionOnto_apply_of_mem_right hST.symm hx, map_zero]
    obtain ⟨z, hz⟩ := hb.exists_pairing_eq (g := -1 - g) (h := g) (by ring) φ
    have hzW : z ∈ W g := (hW g z).2 fun h x => by
      by_cases hh : g + h = -1
      · obtain rfl : h = -1 - g := by omega
        rw [hb.2.2.2.1, hz]
        exact hφ0 _ (Submodule.mem_sup_right ⟨x, rfl⟩)
      · rw [hb.2.2.1 g h hh]; rfl
    have hzker : D g (g - 1) z = 0 := by
      refine hb.eq_zero_of_forall fun h w => hsym h g w z ?_
      by_cases hh : g + (h - 1) = -1
      · obtain rfl : h = -1 - g + 1 := by omega
        rw [hb.2.2.2.1]
        have e : -1 - g + 1 - 1 = -1 - g := by ring
        have h1 : ∀ k, k = -1 - g → ∀ x : V k, x ∈ LinearMap.range (D (-1 - g + 1) k) →
            b g k z x = 0 := by
          rintro k rfl x hx
          rw [hb.2.2.2.1, hz]
          exact hφ0 _ (Submodule.mem_sup_left hx)
        exact h1 _ e _ ⟨w, rfl⟩
      · rw [hb.2.2.1 _ _ (by omega)]; rfl
    refine ⟨z, hZker g ▸ ⟨hzW, hzker⟩, v - z, (hLneg g hg _).2
      ⟨(W g).sub_mem hv hzW, fun c hc => ?_⟩, add_sub_cancel _ _⟩
    rw [map_sub, LinearMap.sub_apply, hb.2.2.2.1 g _ z, hz, hφ c hc, sub_self]
  have hiso : ∀ g h, ∀ v ∈ L g, ∀ w ∈ L h, b g h v w = 0 := by
    intro g h v hv w hw
    by_cases hh : g + h = -1
    · obtain rfl : h = -1 - g := by omega
      by_cases hg : 0 ≤ g
      · rw [hLpos g hg] at hv
        have hw' := ((hLneg (-1 - g) (by omega) w).1 hw).2
        rw [hb.2.2.2.1]
        have h1 : ∀ k, k = -1 - (-1 - g) → ∀ x : V k, x ∈ C k → b (-1 - g) k w x = 0 := by
          rintro k rfl x hx
          exact hw' x hx
        exact h1 g (by ring) v hv
      · rw [hLpos (-1 - g) (by omega)] at hw
        exact ((hLneg g hg v).1 hv).2 w hw
    · rw [hb.2.2.1 g h hh]; rfl
  refine ⟨L, hLW, fun g v hv => ⟨fun h0 => ?_, fun hvL h w hw => hiso g h v hvL w hw⟩,
    fun g v hv h0 => ?_⟩
  · obtain ⟨z, hz, l, hl, rfl⟩ := hdec g v hv
    have hz0 : z = 0 := hnd g z (hZW g hz) fun h w hw => by
      obtain ⟨z', hz', l', hl', rfl⟩ := hdec h w hw
      have e := h0 h l' hl'
      rw [map_add, LinearMap.add_apply, hiso g h l hl l' hl', add_zero] at e
      rw [map_add, hZZ g h z z' hz hz', e, zero_add]
    rwa [hz0, zero_add]
  · have hDv : D g (g - 1) v = 0 := by
      have hmem : D g (g - 1) v ∈ LinearMap.range (D (g - 1 + 1) (g - 1)) := by
        rw [sub_add_cancel]; exact ⟨v, rfl⟩
      refine hnd _ _ (hZW _ hmem) fun h w hw => ?_
      obtain ⟨z, hz, l, hl, rfl⟩ := hdec h w hw
      rw [map_add, hZZ _ _ _ z hmem hz, h0 h l hl, add_zero]
    obtain ⟨z', hz', hzv⟩ : ∃ z', z' ∈ LinearMap.range (D (g + 1) g) ∧ z' = v :=
      ⟨v, hZker g ▸ ⟨hLW g hv, hDv⟩, rfl⟩
    refine hnd g v (hLW g hv) fun h w hw => ?_
    obtain ⟨z, hz, l, hl, rfl⟩ := hdec h w hw
    rw [map_add, hiso g h v hv l hl, add_zero, ← hzv]
    exact hZZ g h z' z hz' hz

end complex

end BVBFV.IsOddSymplectic
