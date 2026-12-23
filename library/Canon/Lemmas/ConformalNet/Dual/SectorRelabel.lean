import Canon.Lemmas.ConformalNet.Dual.GluingUnique
import Canon.Lemmas.ConformalNet.Dual.VacuumUnique
import Canon.Lemmas.ConformalNet.FusedHalves
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.IdentitySectorUnique
import Canon.Lemmas.VonNeumann.AdjunctionReverse
import Canon.Lemmas.VonNeumann.AdjunctionPullback
import Canon.Lemmas.VonNeumann.AdjunctionTransport
import Canon.Lemmas.VonNeumann.ConnesFusion.Relabel

/-!
# Sectors relabelled along isomorphisms of defects

Relabelled sectors stay dualisable. Horizontal and vertical fusions of sectors that agree up to
unitaries and isomorphisms of the defects agree in the same way.

## Main results

* `ConformalNet.Sector.IsDualizable.congrUpper`, `ConformalNet.Sector.IsDualizable.congrLower`.
* `ConformalNet.Sector.IsHorizontalFusion.exists_unitary_relabel`,
  `ConformalNet.Sector.IsVerticalFusion.exists_unitary_relabel`.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net}

/-- The right action of a sector relabelled below. -/
theorem congrLower_toBimodule_right {D E E' : BicolouredNet A B} (α : DefectIso E E')
    (H : Sector D E') (y : (E.alg standard).Elements) :
    ((H.congrLower α).toBimodule.right y).unop = (H.toBimodule.right (α.hom _ y)).unop :=
  congrArg (H.lower _ isLower_standard_reverse) (α.natural standard.flip y)

section Adjunction

variable {D E E' : BicolouredNet A B}

/-- Adjoint sectors relabelled along an isomorphism of their common defect are adjoint. -/
theorem exists_adjunction_congr {H : Sector D E'} {K : Sector E' D}
    {S : StandardForm (D.alg standard).alg} {T : StandardForm (E'.alg standard).alg}
    (a : Bimodule.Adjunction S T H.toBimodule K.toBimodule) (α : DefectIso E E') :
    ∃ T' : StandardForm (E.alg standard).alg,
      Nonempty (Bimodule.Adjunction S T' (H.congrLower α).toBimodule
        (K.congrUpper α).toBimodule) := by
  refine ⟨T.pullback (α.hom _) (α.bijective _), ?_⟩
  obtain ⟨b⟩ := a.nonempty_pullback (T.pullback (α.hom _) (α.bijective _)) (α.hom standard)
    (α.bijective standard).2
  obtain ⟨c⟩ := b.nonempty_congr (Y' := (K.congrUpper α).toBimodule)
    (LinearIsometryEquiv.refl ℂ K.space) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨c'⟩ := c.nonempty_symm
  obtain ⟨d⟩ := c'.nonempty_congr (Y' := (H.congrLower α).toBimodule)
    (LinearIsometryEquiv.refl ℂ H.space) (fun _ _ => rfl) fun n v =>
      congrArg (fun z => H.lower _ isLower_standard_reverse z v) (α.natural standard.flip n).symm
  exact d.nonempty_symm

/-- A dualisable sector relabelled below is dualisable. -/
theorem IsDualizable.congrLower {H : Sector D E'} (h : H.IsDualizable)
    (α : DefectIso E E') : (H.congrLower α).IsDualizable := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  obtain ⟨T', hT⟩ := exists_adjunction_congr a α
  exact ⟨K.congrUpper α, S, T', hT⟩

/-- A dualisable sector relabelled above is dualisable. -/
theorem IsDualizable.congrUpper {H : Sector E' D} (h : H.IsDualizable)
    (α : DefectIso E E') : (H.congrUpper α).IsDualizable := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  obtain ⟨b⟩ := a.nonempty_symm
  obtain ⟨T', ⟨c⟩⟩ := exists_adjunction_congr b α
  exact ⟨K.congrLower α, T', T, c.nonempty_symm⟩

end Adjunction

section Halves

variable {D E : BicolouredNet A B} {H H' : Sector D E} (U : H'.space ≃ₗᵢ[ℂ] H.space)

/-- An intertwiner of the upper halves intertwines every interval inside. -/
theorem intertwine_upper_of_standard
    (hu : ∀ x v, U (H'.upper _ isUpper_standard x v) = H.upper _ isUpper_standard x (U v))
    {I : BiInterval} (hI : I.IsUpper) (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1)
    (x : (D.alg I).Elements) (v : H'.space) :
    U (H'.upper I hI x v) = H.upper I hI x (U v) := by
  rw [← H.upper_incl hI isUpper_standard h₁ h₂, ← H'.upper_incl hI isUpper_standard h₁ h₂]
  exact hu _ v

/-- An intertwiner of the lower halves intertwines every interval inside. -/
theorem intertwine_lower_of_standard
    (hl : ∀ x v, U (H'.lower _ isLower_standard_reverse x v) =
      H.lower _ isLower_standard_reverse x (U v))
    {I : BiInterval} (hI : I.IsLower) (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1)
    (x : (E.alg I).Elements) (v : H'.space) :
    U (H'.lower I hI x v) = H.lower I hI x (U v) := by
  rw [← H.lower_incl hI isLower_standard_reverse h₁ h₂,
    ← H'.lower_incl hI isLower_standard_reverse h₁ h₂]
  exact hl _ v

end Halves

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ F₁' F₂' : BicolouredNet A C}

/-- **Horizontal fusions along isomorphisms.** Horizontal fusions of sectors equivalent on the
halves, for fusions of defects matched by two isomorphisms, are equivalent along these. -/
theorem IsHorizontalFusion.exists_unitary_relabel (hB : B.IsConformal)
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {φ' : BicolouredNet.Fusion D₁ D₂ F₁'}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {ψ' : BicolouredNet.Fusion E₁ E₂ F₂'}
    {H H' : Sector D₁ E₁} {K K' : Sector D₂ E₂} {L : Sector F₁ F₂} {L' : Sector F₁' F₂'}
    (h : IsHorizontalFusion φ ψ H K L) (h' : IsHorizontalFusion φ' ψ' H' K' L')
    (π₁ : DefectIso F₁ F₁') (hπ₁ : ∀ x, π₁.hom standard (φ.left _ x) = φ'.left _ x)
    (hπ₁' : ∀ y, π₁.hom standard (φ.right _ y) = φ'.right _ y)
    (π₂ : DefectIso F₂ F₂')
    (hπ₂ : ∀ x, π₂.hom standard.reverse (ψ.left _ x) = ψ'.left _ x)
    (hπ₂' : ∀ y, π₂.hom standard.reverse (ψ.right _ y) = ψ'.right _ y)
    (U : H.space ≃ₗᵢ[ℂ] H'.space)
    (hUu : ∀ x v, U (H.upper _ isUpper_standard x v) = H'.upper _ isUpper_standard x (U v))
    (hUl : ∀ x v, U (H.lower _ isLower_standard_reverse x v) =
      H'.lower _ isLower_standard_reverse x (U v))
    (V : K.space ≃ₗᵢ[ℂ] K'.space)
    (hVu : ∀ x v, V (K.upper _ isUpper_standard x v) = K'.upper _ isUpper_standard x (V v))
    (hVl : ∀ x v, V (K.lower _ isLower_standard_reverse x v) =
      K'.lower _ isLower_standard_reverse x (V v)) :
    ∃ W : L.space ≃ₗᵢ[ℂ] L'.space,
      (∀ x v, W (L.toBimodule.left x v) = L'.toBimodule.left (π₁.hom standard x) (W v)) ∧
      ∀ y v, W ((L.toBimodule.right y).unop v) =
        (L'.toBimodule.right (π₂.hom standard y)).unop (W v) := by
  obtain ⟨G, u, h₁, h₂, h₃, h₄⟩ := h.hasFusedHalves
  obtain ⟨G', u', h₁', h₂', h₃', h₄'⟩ := h'.hasFusedHalves
  obtain ⟨e, hef, hes⟩ := G.exists_transport_both G' U (map_black_gluing U hUu hUl hB) V
    (map_white_gluing V hVu hVl hB)
  let W : L.space ≃ₗᵢ[ℂ] L'.space := (u.symm.trans e).trans u'
  let WL : L.space →L[ℂ] L'.space := W.toContinuousLinearEquiv
  -- operators with the same transport correspond
  have key : ∀ (T : L.space →L[ℂ] L.space) (T' : L'.space →L[ℂ] L'.space),
      e.conjStarAlgEquiv ((u.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L T ∘L
          (u.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) =
        (u'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] G'.space) ∘L T' ∘L
          (u'.toContinuousLinearEquiv : G'.space →L[ℂ] L'.space) →
      WL ∘L T = T' ∘L WL := fun T T' hT => ContinuousLinearMap.ext fun v => by
    have hv : e (u.symm (T (u (e.symm (e (u.symm v)))))) = u'.symm (T' (u' (e (u.symm v)))) :=
      DFunLike.congr_fun hT (e (u.symm v))
    rw [e.symm_apply_apply, u.apply_symm_apply] at hv
    show u' (e (u.symm (T v))) = T' (u' (e (u.symm v)))
    rw [hv, u'.apply_symm_apply]
  obtain ⟨Z, hZ, hgen, hmem⟩ := generators_fusion φ standard
  obtain ⟨Z', hZ', hgen', hmem'⟩ := generators_fusion ψ standard.reverse
  have onZ : ∀ z ∈ Z, WL ∘L L.upper _ isUpper_standard z =
      L'.upper _ isUpper_standard (π₁.hom standard z) ∘L WL := fun z hz => key _ _ <| by
    rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hπ₁]
      exact G'.actsOnFirst_unique (upper_comp_mem_boundedVectors G' x)
        (hef _ _ _ (intertwine_upper_of_standard U hUu _
          (by norm_num [standard, leftPart]) (by norm_num [standard, leftPart]) x) (h₁ x)) (h₁' x)
    · rw [hπ₁']
      exact G'.actsOnSecond_unique
        (hes _ _ _ (intertwine_upper_of_standard V hVu _
          (by norm_num [standard, rightPart]) (by norm_num [standard, rightPart]) y) (h₂ y)) (h₂' y)
  have onZ' : ∀ z ∈ Z', WL ∘L L.lower _ isLower_standard_reverse z =
      L'.lower _ isLower_standard_reverse (π₂.hom standard.reverse z) ∘L WL := fun z hz =>
    key _ _ <| by
    rcases hmem' z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hπ₂]
      exact G'.actsOnFirst_unique
        (fun ξ => (G'.std.boundedVectorsComp (X := H'.firstBimodule) (X' := H'.firstBimodule)
          (H'.lower _ isLower_leftPart x) (fun z => (H'.black_lower_comm isBlack_gluingBlack
            isLower_leftPart (by norm_num [standard, leftPart, BiInterval.reverse, gluingBlack])
            _ x).symm) ξ).2)
        (hef _ _ _ (intertwine_lower_of_standard U hUl _
          (by norm_num [standard, leftPart, BiInterval.reverse])
          (by norm_num [standard, leftPart, BiInterval.reverse]) x) (h₃ x)) (h₃' x)
    · rw [hπ₂']
      exact G'.actsOnSecond_unique
        (hes _ _ _ (intertwine_lower_of_standard V hVl _
          (by norm_num [standard, rightPart, BiInterval.reverse])
          (by norm_num [standard, rightPart, BiInterval.reverse]) y) (h₄ y)) (h₄' y)
  have hu : ∀ z v, W (L.upper _ isUpper_standard z v) =
      L'.upper _ isUpper_standard (π₁.hom standard z) (W v) := fun z =>
    DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (Q := (F₁.alg standard).alg) hgen
      (L.upper _ isUpper_standard)
      ((L'.upper _ isUpper_standard).comp (π₁.hom standard).toStarAlgHom) (L.upper_normal _ _)
      (isNormalMap_comp (φ := fun x => (π₁.hom standard).toStarAlgHom x) (π₁.hom standard).isNormal
        (L'.upper_normal _ _)) WL
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, onZ z hz, onZ _ (hZ z hz)⟩) z)
  have hl : ∀ z v, W (L.lower _ isLower_standard_reverse z v) =
      L'.lower _ isLower_standard_reverse (π₂.hom standard.reverse z) (W v) := fun z =>
    DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators
      (Q := (F₂.alg standard.reverse).alg) hgen' (L.lower _ isLower_standard_reverse)
      ((L'.lower _ isLower_standard_reverse).comp (π₂.hom standard.reverse).toStarAlgHom)
      (L.lower_normal _ _)
      (isNormalMap_comp (φ := fun x => (π₂.hom standard.reverse).toStarAlgHom x)
        (π₂.hom standard.reverse).isNormal (L'.lower_normal _ _)) WL
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, onZ' z hz, onZ' _ (hZ' z hz)⟩) z)
  exact ⟨W, hu, fun y v => (hl (F₂.map standard.flip y) v).trans
    (congrArg (fun z => L'.lower _ isLower_standard_reverse z (W v)) (π₂.natural standard.flip y))⟩

variable {D E F D' E' F' : BicolouredNet A B}

/-- **Vertical fusions along isomorphisms.** -/
theorem IsVerticalFusion.exists_unitary_relabel {H : Sector D E} {K : Sector E F} {L : Sector D F}
    {H' : Sector D' E'} {K' : Sector E' F'} {L' : Sector D' F'} (h : IsVerticalFusion H K L)
    (h' : IsVerticalFusion H' K' L')
    (σD : NormalStarAlgHom (D.alg standard).alg (D'.alg standard).alg)
    (σE : NormalStarAlgHom (E.alg standard).alg (E'.alg standard).alg)
    (hσE : Function.Bijective σE.toStarAlgHom)
    (σF : NormalStarAlgHom (F.alg standard).alg (F'.alg standard).alg)
    (U : H.space ≃ₗᵢ[ℂ] H'.space)
    (hUl : ∀ x v, U (H.toBimodule.left x v) = H'.toBimodule.left (σD x) (U v))
    (hUr : ∀ y v, U ((H.toBimodule.right y).unop v) = (H'.toBimodule.right (σE y)).unop (U v))
    (V : K.space ≃ₗᵢ[ℂ] K'.space)
    (hVl : ∀ x v, V (K.toBimodule.left x v) = K'.toBimodule.left (σE x) (V v))
    (hVr : ∀ y v, V ((K.toBimodule.right y).unop v) = (K'.toBimodule.right (σF y)).unop (V v)) :
    ∃ W : L.space ≃ₗᵢ[ℂ] L'.space,
      (∀ x v, W (L.toBimodule.left x v) = L'.toBimodule.left (σD x) (W v)) ∧
      ∀ y v, W ((L.toBimodule.right y).unop v) = (L'.toBimodule.right (σF y)).unop (W v) := by
  obtain ⟨S, R, a, hal, har⟩ := h
  obtain ⟨S', R', b, hbl, hbr⟩ := h'
  obtain ⟨e, hel, her⟩ := R.exists_unitary_relabel R' σE hσE U hUr V hVl
  refine ⟨(a.symm.trans e).trans b, fun x w => ?_, fun y w => ?_⟩
  · obtain ⟨v, rfl⟩ := a.surjective w
    show b (e (a.symm (L.toBimodule.left x (a v)))) =
      L'.toBimodule.left (σD x) (b (e (a.symm (a v))))
    rw [← hal, a.symm_apply_apply, a.symm_apply_apply, hel x (σD x) (hUl x), hbl]
  · obtain ⟨v, rfl⟩ := a.surjective w
    show b (e (a.symm ((L.toBimodule.right y).unop (a v)))) =
      (L'.toBimodule.right (σF y)).unop (b (e (a.symm (a v))))
    rw [← har, a.symm_apply_apply, a.symm_apply_apply, her y (σF y) (hVr y), hbr]

end ConformalNet.Sector
