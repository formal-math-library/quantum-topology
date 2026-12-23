import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.CobordismProgram.LongManifold.Projection

/-!
# Moving the last coordinate of a family of long manifolds

A family `M ⊆ ℝ^r × ℝ × |Δ^l|_e` is pulled back along a map `(v, u, s) ↦ (v, φ u s, s)`.  Where
the derivative of `φ` in `u` vanishes, the value must be a regular value of the height on the
member of the family; then the pullback is again a family of manifolds, regular values pull back
to regular values, and the orthogonal projection carries its vertical tangent spaces
isomorphically onto those of `M`.  This is the pullback `W_φ = φ^* W` of Galatius, Madsen,
Tillmann and Weiss, Proposition 4.7, with the identification of tangent bundles that carries
tangential structures.

## Main definitions

* `CobordismProgram.LongManifold.IsCutAt n M x`: the height is regular at `x` on the member of
  the family through `x`.
* `CobordismProgram.LongManifold.move φ`: the map along which families are pulled back.
* `CobordismProgram.LongManifold.IsReparam φ φ'`: `φ` is smooth with derivative `φ'` in `u`.
* `CobordismProgram.LongManifold.moveVertical`: the isomorphism of vertical tangent spaces.

## Main results

* `CobordismProgram.LongManifold.isSubmersed_preimage_move`,
  `CobordismProgram.LongManifold.isCutAt_preimage_move`,
  `CobordismProgram.LongManifold.mem_verticalSpace_preimage_move`,
  `CobordismProgram.LongManifold.isCompact_preimage_move`.
-/

open HigherBord Module Set

open scoped ContDiff Topology

namespace CobordismProgram.LongManifold

variable {r n l : ℕ} {M : Set (Total r 1 l)}

/-- The height is regular at `x` on the member of the family through `x`: the family submerses
onto the height and the simplex coordinates. -/
def IsCutAt (n : ℕ) (M : Set (Total r 1 l)) (x : Total r 1 l) : Prop :=
  IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r 1 l 0)
    (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

/-- The map `(v, u, s) ↦ (v, φ u s, s)`. -/
def move (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (x : Total r 1 l) : Total r 1 l :=
  (x.1, fun _ => φ (x.2.1 0) x.2.2.1, x.2.2)

/-- The map `(v, u, s) ↦ (v, φ u s, s)` of the ambient vector spaces. -/
def ambientMove (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (e : Ambient r 1 l) : Ambient r 1 l :=
  (e.1, fun _ => φ (e.2.1 0) e.2.2, e.2.2)

/-- `φ` is smooth and `φ'` is its derivative in the first variable. -/
def IsReparam (φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × (Fin (l + 1) → ℝ) => φ p.1 p.2) ∧
    ∀ u s, HasDerivAt (fun u => φ u s) (φ' u s) u

variable {φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ}

/-- The move of the ambient space is smooth. -/
theorem contDiff_ambientMove (hφ : IsReparam φ φ') :
    ContDiff ℝ ∞ (ambientMove (r := r) φ) :=
  contDiff_fst.prodMk ((contDiff_pi.2 fun _ => hφ.1.comp
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))

/-- The move is continuous. -/
theorem continuous_move (hφ : IsReparam φ φ') : Continuous (move (r := r) φ) := by
  have h : Continuous fun x : Total r 1 l =>
      (fun p : ℝ × (Fin (l + 1) → ℝ) => φ p.1 p.2) (x.2.1 0, x.2.2.1) :=
    hφ.1.continuous.comp
      (((continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact continuous_fst.prodMk
    ((continuous_pi fun _ => h).prodMk (continuous_snd.comp continuous_snd))

/-- The move is that of the ambient space. -/
theorem toAmbient_move (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (x : Total r 1 l) :
    (move φ x).toAmbient = ambientMove φ x.toAmbient := rfl

/-- Preimages under the move of the ambient space. -/
theorem preimage_ambientMove_image (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (M : Set (Total r 1 l)) :
    ambientMove φ ⁻¹' (Total.toAmbient '' M) = Total.toAmbient '' (move φ ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hs : x.2.2.1 = e.2.2 := congrArg (fun y : Ambient r 1 l => y.2.2) hxe
    have hsum : ∑ i, e.2.2 i = 1 := hs ▸ x.2.2.2
    refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), ?_, rfl⟩
    have h : move φ (e.1, e.2.1, ⟨e.2.2, hsum⟩) = x := Total.toAmbient_injective hxe.symm
    simpa [h] using hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨move φ x, hx, rfl⟩

/-- The derivative of `ambientMove φ`: the identity on `ℝ^r` and on the simplex coordinates, and
on the height `φ'` times the height plus a function of the simplex coordinates. -/
theorem exists_fderiv_ambientMove (hφ : IsReparam φ φ') (x : Ambient r 1 l) :
    ∃ D : (Fin (l + 1) → ℝ) →L[ℝ] ℝ, ∀ e : Ambient r 1 l,
      fderiv ℝ (ambientMove φ) x e =
        (e.1, fun _ => φ' (x.2.1 0) x.2.2 * e.2.1 0 + D e.2.2, e.2.2) := by
  set g : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun p => φ p.1 p.2 with hg
  have hgd : HasFDerivAt g (fderiv ℝ g (x.2.1 0, x.2.2)) (x.2.1 0, x.2.2) :=
    ((hφ.1.differentiable (by simp)) _).hasFDerivAt
  let L : ℝ × (Fin (l + 1) → ℝ) →L[ℝ] ℝ := fderiv ℝ g (x.2.1 0, x.2.2)
  have hL1 : L (1, 0) = φ' (x.2.1 0) x.2.2 := by
    have h1 : HasDerivAt (fun u => g (u, x.2.2)) (L (1, 0)) (x.2.1 0) :=
      hgd.comp_hasDerivAt (f := fun u => (u, x.2.2)) (x.2.1 0)
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact h1.unique (hφ.2 _ _)
  refine ⟨L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin (l + 1) → ℝ)), fun e => ?_⟩
  let π : Ambient r 1 l →L[ℝ] ℝ × (Fin (l + 1) → ℝ) :=
    (((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)
  have h3 : HasFDerivAt (fun z : Ambient r 1 l => g (π z)) (L.comp π) x :=
    HasFDerivAt.comp (g := g) (g' := L) x hgd π.hasFDerivAt
  let s : Ambient r 1 l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h : HasFDerivAt (ambientMove φ)
      ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) _).prod
        ((ContinuousLinearMap.pi fun _ : Fin 1 => L.comp π).prod s)) x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_pi.2 fun _ => h3).prodMk s.hasFDerivAt)
  rw [h.fderiv]
  have hsplit : L (e.2.1 0, e.2.2) = φ' (x.2.1 0) x.2.2 * e.2.1 0 + L (0, e.2.2) := by
    have h2 : ((e.2.1 0, e.2.2) : ℝ × (Fin (l + 1) → ℝ)) =
        e.2.1 0 • ((1, 0) : ℝ × (Fin (l + 1) → ℝ)) + (0, e.2.2) := by
      simp
    rw [h2, map_add, map_smul, hL1, smul_eq_mul, mul_comm]
  refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) rfl)
  exact hsplit

/-- Where the derivative of `φ` is non-zero or the height is regular, the derivative of
`ambientMove φ` is transverse to the family. -/
theorem exists_fderiv_ambientMove_add (hφ : IsReparam φ φ') {x : Total r 1 l}
    (h : φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x)) (hM : move φ x ∈ M)
    (y : Ambient r 1 l) :
    ∃ e' : Ambient r 1 l, ∃ k ∈ tangentSpace (Total.toAmbient '' M) (move φ x).toAmbient,
      y = fderiv ℝ (ambientMove φ) x.toAmbient e' + k := by
  obtain ⟨D, hD⟩ := exists_fderiv_ambientMove hφ x.toAmbient
  rcases h with h | h
  · refine ⟨(y.1, fun _ => (y.2.1 0 - D y.2.2) / φ' (x.2.1 0) x.2.2.1, y.2.2), 0,
      Submodule.zero_mem _, ?_⟩
    rw [hD, add_zero]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    rw [Subsingleton.elim i 0]
    change y.2.1 0 = φ' (x.2.1 0) x.2.2.1 * ((y.2.1 0 - D y.2.2) / φ' (x.2.1 0) x.2.2.1) + D y.2.2
    rw [mul_div_cancel₀ _ h, sub_add_cancel]
  · have hT := ((isSubmersiveOnAt_iff_map_tangentSpace
      (M := Total.toAmbient '' M) ⟨_, hM, rfl⟩).1 h).2
    have hw : ((fun _ => y.2.1 0 - D y.2.2, 0) :
        ({j : Fin 1 // 0 ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) ∈
          Submodule.prod ⊤ (simplexDirection l) := ⟨trivial, Submodule.zero_mem _⟩
    rw [← hT] at hw
    obtain ⟨k, hk, hke⟩ := hw
    have hk1 : k.2.1 0 = y.2.1 0 - D y.2.2 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = 0 := congrArg Prod.snd hke
    refine ⟨(y.1 - k.1, 0, y.2.2), k, hk, ?_⟩
    rw [hD]
    refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp [hk2]))
    rw [Subsingleton.elim i 0]
    simp [hk1]

/-- At a submersion the tangent space is that of local equations. -/
theorem eq_tangentSpace_of_isSubmersiveOnAt {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r 1 l →ₗ[ℝ] G} {T : Submodule ℝ G} {y : Total r 1 l}
    (h : IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) p T y.toAmbient) :
    ∃ (c : ℕ) (F : Ambient r 1 l → Fin c → ℝ),
      IsLocalEquation (Total.toAmbient '' M) y.toAmbient F ∧
        tangentSpace (Total.toAmbient '' M) y.toAmbient =
          LinearMap.ker (fderiv ℝ F y.toAmbient : Ambient r 1 l →ₗ[ℝ] Fin c → ℝ) := by
  obtain ⟨hy, c, F, -, hF, -, -⟩ := h
  exact ⟨c, F, hF, tangentSpace_eq_ker hF hy⟩

/-- The pullback of a family of manifolds along `move φ` is a family of manifolds, when at each
of its points the derivative of `φ` is non-zero or the height is regular. -/
theorem isSubmersed_preimage_move (hφ : IsReparam φ φ') (hM : IsSubmersed n M)
    (hreg : ∀ x ∈ move φ ⁻¹' M, φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x)) :
    IsSubmersed n (move φ ⁻¹' M) := by
  intro x hx
  rw [← preimage_ambientMove_image]
  obtain ⟨D, hD⟩ := exists_fderiv_ambientMove hφ x.toAmbient
  by_cases h0 : φ' (x.2.1 0) x.2.2.1 = 0
  · have hcut : IsCutAt n M (move φ x) := (hreg x hx).resolve_left (fun h => h h0)
    rw [IsCutAt, toAmbient_move] at hcut
    refine hcut.preimage_contDiff (contDiff_ambientMove hφ) (by omega) ?_ ?_ fun e he => ?_
    · intro K hK y
      obtain ⟨k, hk, hke⟩ := hK (fun _ => y.2.1 0 - D y.2.2, 0)
        ⟨trivial, Submodule.zero_mem _⟩
      have hk1 : k.2.1 0 = y.2.1 0 - D y.2.2 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
      have hk2 : k.2.2 = 0 := congrArg Prod.snd hke
      refine ⟨(y.1 - k.1, 0, y.2.2), k, hk, ?_⟩
      rw [hD]
      refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp [hk2]))
      rw [Subsingleton.elim i 0]
      simp [hk1]
    · intro K hK w hw
      obtain ⟨k, hk, hke⟩ := hK (fun _ => D w, w) ⟨trivial, hw⟩
      have hk1 : k.2.1 0 = D w := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
      have hk2 : k.2.2 = w := congrArg Prod.snd hke
      refine ⟨(k.1, 0, w), ?_, rfl⟩
      rw [hD]
      convert hk using 1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) hk2.symm)
      rw [Subsingleton.elim i 0]
      simp [hk1]
    · rw [hD] at he
      exact he.2
  · have h := hM (move φ x) hx
    rw [toAmbient_move] at h
    refine h.preimage_contDiff (contDiff_ambientMove hφ) (by omega) ?_ ?_ fun e he => ?_
    · intro K _ y
      refine ⟨(y.1, fun _ => (y.2.1 0 - D y.2.2) / φ' (x.2.1 0) x.2.2.1, y.2.2), 0,
        K.zero_mem, ?_⟩
      rw [hD, add_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      rw [Subsingleton.elim i 0]
      change y.2.1 0 =
        φ' (x.2.1 0) x.2.2.1 * ((y.2.1 0 - D y.2.2) / φ' (x.2.1 0) x.2.2.1) + D y.2.2
      rw [mul_div_cancel₀ _ h0, sub_add_cancel]
    · intro K hK w hw
      obtain ⟨k, hk, hke⟩ := hK w hw
      have hk2 : k.2.2 = w := hke
      refine ⟨(k.1, fun _ => (k.2.1 0 - D w) / φ' (x.2.1 0) x.2.2.1, w), ?_, rfl⟩
      rw [hD]
      convert hk using 1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) hk2.symm)
      rw [Subsingleton.elim i 0]
      change φ' (x.2.1 0) x.2.2.1 * ((k.2.1 0 - D w) / φ' (x.2.1 0) x.2.2.1) + D w = k.2.1 0
      rw [mul_div_cancel₀ _ h0, sub_add_cancel]
    · rw [hD] at he
      exact he

/-- A regular value of the height pulls back to regular values along `move φ`. -/
theorem isCutAt_preimage_move (hφ : IsReparam φ φ') {x : Total r 1 l}
    (hcut : IsCutAt n M (move φ x)) : IsCutAt n (move φ ⁻¹' M) x := by
  rw [IsCutAt, ← preimage_ambientMove_image]
  obtain ⟨D, hD⟩ := exists_fderiv_ambientMove hφ x.toAmbient
  rw [IsCutAt, toAmbient_move] at hcut
  refine hcut.preimage_contDiff (contDiff_ambientMove hφ) (by omega) ?_ ?_ fun e he => ?_
  · intro K hK y
    obtain ⟨k, hk, hke⟩ := hK (fun _ => y.2.1 0 - D y.2.2, 0) ⟨trivial, Submodule.zero_mem _⟩
    have hk1 : k.2.1 0 = y.2.1 0 - D y.2.2 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = 0 := congrArg Prod.snd hke
    refine ⟨(y.1 - k.1, 0, y.2.2), k, hk, ?_⟩
    rw [hD]
    refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (by simp [hk2]))
    rw [Subsingleton.elim i 0]
    simp [hk1]
  · rintro K hK ⟨u, w⟩ ⟨-, hw⟩
    obtain ⟨k, hk, hke⟩ := hK
      (fun _ => φ' (x.2.1 0) x.2.2.1 * u ⟨0, le_rfl⟩ + D w, w) ⟨trivial, hw⟩
    have hk1 : k.2.1 0 = φ' (x.2.1 0) x.2.2.1 * u ⟨0, le_rfl⟩ + D w :=
      congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = w := congrArg Prod.snd hke
    refine ⟨(k.1, fun _ => u ⟨0, le_rfl⟩, w), ?_, ?_⟩
    · rw [hD]
      convert hk using 1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) hk2.symm)
      rw [Subsingleton.elim i 0]
      exact hk1.symm
    · exact Prod.ext (funext fun j => congrArg u (Subsingleton.elim _ _)) rfl
  · rw [hD] at he
    exact ⟨trivial, he.2⟩

/-- The vertical tangent spaces of the pullback: `(v, t)` is vertical at `x` exactly when
`(v, φ' t)` is vertical at the image of `x`. -/
theorem mem_verticalSpace_preimage_move (hφ : IsReparam φ φ') (hM : IsSubmersed n M)
    {x : Total r 1 l} (hx : move φ x ∈ M)
    (hreg : φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x))
    {v : (Fin r → ℝ) × (Fin 1 → ℝ)} :
    v ∈ verticalSpace (move φ ⁻¹' M) x ↔
      (v.1, φ' (x.2.1 0) x.2.2.1 • v.2) ∈ verticalSpace M (move φ x) := by
  obtain ⟨c, F, hF, hker⟩ := eq_tangentSpace_of_isSubmersiveOnAt (hM _ hx)
  obtain ⟨D, hD⟩ := exists_fderiv_ambientMove hφ x.toAmbient
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
  have hcomp : fderiv ℝ (F ∘ ambientMove φ) x.toAmbient =
      (fderiv ℝ F (move φ x).toAmbient).comp (fderiv ℝ (ambientMove φ) x.toAmbient) :=
    fderiv_comp x.toAmbient (hFs.differentiable (by simp) _)
      ((contDiff_ambientMove hφ).differentiable (by simp) _)
  have hF' : IsLocalEquation (Total.toAmbient '' (move φ ⁻¹' M)) x.toAmbient
      (F ∘ ambientMove φ) := by
    refine ⟨hFs.comp (contDiff_ambientMove hφ), fun y => ?_, ambientMove φ ⁻¹' U,
      hU.preimage (contDiff_ambientMove hφ).continuous, hxU, ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj y
      obtain ⟨e', k, hk, rfl⟩ := exists_fderiv_ambientMove_add hφ hreg hx e
      rw [hker] at hk
      refine ⟨e', ?_⟩
      have hk' : fderiv ℝ F (move φ x).toAmbient k = 0 := hk
      rw [hcomp, map_add, hk', add_zero]
      rfl
    · rw [← preimage_ambientMove_image, ← preimage_inter, hMU, preimage_inter]
      rfl
  rw [mem_verticalSpace_iff, mem_verticalSpace_iff, tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩, hker,
    LinearMap.mem_ker, LinearMap.mem_ker]
  change fderiv ℝ (F ∘ ambientMove φ) x.toAmbient (v.1, v.2, 0) = 0 ↔
    fderiv ℝ F (move φ x).toAmbient (v.1, φ' (x.2.1 0) x.2.2.1 • v.2, 0) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply, hD, map_zero]
  have he : (fun _ : Fin 1 => φ' (x.2.1 0) x.2.2.1 * v.2 0 + 0) =
      φ' (x.2.1 0) x.2.2.1 • v.2 := funext fun i => by
    simp [Subsingleton.elim i 0]
  exact Iff.of_eq (congrArg (fun t : Fin 1 → ℝ => fderiv ℝ F (move φ x).toAmbient (v.1, t, 0) = 0)
    he)

/-- The projection of a vertical vector of the pullback is zero only for the zero vector, when
the derivative of `φ` is non-negative. -/
theorem eq_zero_of_verticalProjection_eq_zero (hφ : IsReparam φ φ') (hM : IsSubmersed n M)
    {x : Total r 1 l} (hx : move φ x ∈ M) (hnonneg : 0 ≤ φ' (x.2.1 0) x.2.2.1)
    (hreg : φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x))
    {v : (Fin r → ℝ) × (Fin 1 → ℝ)} (hv : v ∈ verticalSpace (move φ ⁻¹' M) x)
    (h0 : verticalProjection M (move φ x) v = 0) : v = 0 := by
  set t := φ' (x.2.1 0) x.2.2.1 with ht
  have hw := (mem_verticalSpace_preimage_move hφ hM hx hreg).1 hv
  have h := sum_mul_eq_zero_of_verticalProjection_eq_zero h0 hw
  simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h
  have h1 : 0 ≤ ∑ i, v.1 i * v.1 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ v.2 0 * (t * v.2 0) := by
    have := mul_nonneg hnonneg (mul_self_nonneg (v.2 0))
    linarith
  have hv1 : v.1 = 0 := funext fun i =>
    mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1
      (le_antisymm (by linarith) h1) i (Finset.mem_univ i))
  have hv2 : v.2 0 = 0 := by
    by_cases htz : t = 0
    · have hcut : IsCutAt n M (move φ x) := hreg.resolve_left fun h => h htz
      have hT := ((isSubmersiveOnAt_iff_map_tangentSpace
        (M := Total.toAmbient '' M) ⟨_, hx, rfl⟩).1 hcut).2
      have hw' : ((fun _ => 1, 0) : ({j : Fin 1 // 0 ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) ∈
          Submodule.prod ⊤ (simplexDirection l) := ⟨trivial, Submodule.zero_mem _⟩
      rw [← hT] at hw'
      obtain ⟨k, hk, hke⟩ := hw'
      have hk1 : k.2.1 0 = 1 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
      have hk2 : k.2.2 = 0 := congrArg Prod.snd hke
      have hkv : (k.1, k.2.1) ∈ verticalSpace M (move φ x) := by
        rw [mem_verticalSpace_iff]
        have he : ((k.1, k.2.1, 0) : Ambient r 1 l) = k :=
          Prod.ext rfl (Prod.ext rfl hk2.symm)
        rw [he]
        exact hk
      have h' := sum_mul_eq_zero_of_verticalProjection_eq_zero h0 hkv
      simpa [hv1, hk1] using h'
    · have h3 : v.2 0 * (t * v.2 0) = 0 := le_antisymm (by linarith) h2
      simpa [htz] using h3
  refine Prod.ext hv1 (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact hv2

/-- The orthogonal projection, from the vertical tangent space of the pullback at a point onto
that of the family at the image of the point: a linear isomorphism. -/
noncomputable def moveVertical (hφ : IsReparam φ φ') (hM : IsSubmersed n M)
    (hnonneg : ∀ u s, 0 ≤ φ' u s)
    (hreg : ∀ x ∈ move φ ⁻¹' M, φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x))
    {x : Total r 1 l} (hx : x ∈ move φ ⁻¹' M) :
    verticalSpace (move φ ⁻¹' M) x ≃ₗ[ℝ] verticalSpace M (move φ x) :=
  LinearMap.linearEquivOfInjective
    (((verticalProjection M (move φ x) : _ →ₗ[ℝ] _).comp (Submodule.subtype _)).codRestrict _
      fun v => verticalProjection_mem _ _)
    (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun v hv => Subtype.ext (eq_zero_of_verticalProjection_eq_zero hφ hM hx
        (hnonneg _ _) (hreg x hx) v.2 (congrArg Subtype.val hv)))
    ((finrank_verticalSpace (isSubmersed_preimage_move hφ hM hreg) hx).trans
      (finrank_verticalSpace hM (x := move φ x) hx).symm)

/-- The map induced on vertical tangent bundles is continuous. -/
theorem continuous_verticalProjection_move (hφ : IsReparam φ φ') (hM : IsSubmersed n M) :
    Continuous fun p : verticalBundle (move φ ⁻¹' M) =>
      (⟨(move φ p.1.1, verticalProjection M (move φ p.1.1) p.1.2), p.2.1,
        verticalProjection_mem _ _⟩ : verticalBundle M) := by
  have h1 : Continuous fun p : verticalBundle (move φ ⁻¹' M) =>
      (⟨move φ p.1.1, p.2.1⟩ : M) :=
    ((continuous_move hφ).comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have h2 : Continuous fun p : verticalBundle (move φ ⁻¹' M) =>
      verticalProjection M (move φ p.1.1) p.1.2 :=
    ((continuous_verticalProjection hM).comp h1).clm_apply
      (continuous_snd.comp continuous_subtype_val)
  exact (((continuous_move hφ).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    h2).subtype_mk _

/-- The pullback is compact over compact sets of heights and parameters when the family is. -/
theorem isCompact_preimage_move (hφ : IsReparam φ φ')
    {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)}
    (hM : ∀ K ⊆ Ω, IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K))
    {K : Set ((Fin 1 → ℝ) × ExtSimplex l)}
    (hKΩ : ∀ p ∈ K, ((fun _ => φ (p.1 0) p.2.1, p.2) : (Fin 1 → ℝ) × ExtSimplex l) ∈ Ω)
    (hK : IsCompact K) : IsCompact (move φ ⁻¹' M ∩ Prod.snd ⁻¹' K) := by
  let q : (Fin 1 → ℝ) × ExtSimplex l → (Fin 1 → ℝ) × ExtSimplex l :=
    fun p => (fun _ => φ (p.1 0) p.2.1, p.2)
  have hφc : Continuous fun p : (Fin 1 → ℝ) × ExtSimplex l =>
      (fun p : ℝ × (Fin (l + 1) → ℝ) => φ p.1 p.2) (p.1 0, p.2.1) :=
    hφ.1.continuous.comp (((continuous_apply (0 : Fin 1)).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hq : Continuous q := (continuous_pi fun _ => hφc).prodMk continuous_snd
  have hC := hM _ (Set.image_subset_iff.2 hKΩ) (hK.image hq)
  have heq : move φ ⁻¹' M ∩ Prod.snd ⁻¹' K =
      move φ ⁻¹' (M ∩ Prod.snd ⁻¹' (q '' K)) ∩ Prod.snd ⁻¹' K := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, x.2, h.2, rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  refine ((hC.image continuous_fst).prod hK).of_isClosed_subset ?_ ?_
  · rw [heq]
    exact (hC.isClosed.preimage (continuous_move hφ)).inter
      (hK.isClosed.preimage continuous_snd)
  · rintro x ⟨hx, hxK⟩
    exact ⟨⟨move φ x, ⟨hx, x.2, hxK, rfl⟩, rfl⟩, hxK⟩

end CobordismProgram.LongManifold
