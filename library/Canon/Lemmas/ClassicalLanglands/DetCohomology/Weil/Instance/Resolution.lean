import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxKernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Product
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.BoxMap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit

/-!
# Resolutions as resolutions of the complexes of the two charts

A resolution of a vector bundle on `X × S` over an affine open gives one of the complex of its
sections on the two charts, with the same transition scalars. A map of sections on boxes carries
the one to the other by change of base.

## Main definitions

* `AlgebraicGeometry.DetCohomology.chartRes`, `AlgebraicGeometry.DetCohomology.BoxMap.frame`.

## Main statements

* `AlgebraicGeometry.DetCohomology.eq_transition_chartRes`.
* `AlgebraicGeometry.DetCohomology.BoxMap.chartRes_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace DetCohomology

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R N₀] [Module R N₁] [Module S N₀] [Module S N₁]
  [IsScalarTower R S N₀] [IsScalarTower R S N₁] {j₀ : M₀ →ₗ[R] N₀} {j₁ : M₁ →ₗ[R] N₁}
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[S] N₁}

omit [IsScalarTower R S N₀] in
/-- An approximation with the changed complex and generators is the change of base. -/
theorem Approx.eq_baseChange (hj : ∀ m, d' (j₀ m) = j₁ (d m)) {a : Approx d} (b : Approx d')
    (hcx : b.cx = a.cx.map (algebraMap R S))
    (h₀ : ∀ i : Fin a.cx.rk₀, b.ψ₀ (Pi.single (Fin.cast (congrArg TwoTerm.rk₀ hcx).symm i) 1) =
      j₀ (a.ψ₀ (Pi.single i 1)))
    (h₁ : ∀ i : Fin a.cx.rk₁, b.ψ₁ (Pi.single (Fin.cast (congrArg TwoTerm.rk₁ hcx).symm i) 1) =
      j₁ (a.ψ₁ (Pi.single i 1))) :
    b = a.baseChange hj := by
  obtain ⟨cx, ψ₀, ψ₁, comm⟩ := b
  change cx = _ at hcx
  subst hcx
  congr 1
  · exact ext_single fun i => by rw [ofColumns_single]; exact h₀ i
  · exact ext_single fun i => by rw [ofColumns_single]; exact h₁ i

end DetCohomology

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsIntegral X]
  (C : TwoChartCover f) {S : Over (Spec (.of k))} {M : (Total f S).Modules}

variable [IsSeparated f] {V : S.left.affineOpens}

omit [IsIntegral X] in
theorem isQuis_toPair_curve (hM : M.IsVectorBundle) :
    (toPair M V.1 (⟨C.U₀, C.isAffineOpen₀⟩ : X.affineOpens) ⟨C.U₁, C.isAffineOpen₁⟩).IsQuis :=
  haveI := hM.isQuasicoherent
  isQuis_toPair V.2 _ _ C.sup_eq_top

variable (hM : M.IsVectorBundle)
  {S₀ S₁ : Submodule Γ(S.left, V.1) (boxObj M (C.U₀ ⊓ C.U₁) V.1).carrier}
  (e₀ : (chartSections V.1 M (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).restrictScalars Γ(S.left, V.1) =
    S₀)
  (e₁ : (chartSections V.1 M (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).restrictScalars Γ(S.left, V.1) =
    S₁)

/-- The resolution of the complex of the charts given by a resolution. -/
abbrev chartRes (a : Resolution M V) : Res (Weil.cech S₀ S₁) :=
  (a.res.push (isQuis_toPair_curve C hM)).push (isQuis_chartSquareTo C V.2 hM e₀ e₁)

/-- Transitions of resolutions are those of the resolutions of the charts. -/
theorem eq_transition_chartRes {a b : Resolution M V} {δ : Γ(S.left, V.1)}
    (hd : IsTransition a.toFrame b.toFrame δ) :
    δ = transition (chartRes C hM e₀ e₁ a) (chartRes C hM e₀ e₁ b) := by
  rw [transition_push, transition_push]
  exact eq_transition_of_isTransition _ _ hd

/-- The generators in degree `0` of the resolution of the charts. -/
theorem chartRes_ψ₀ (a : Resolution M V) (i : Fin a.rank₀) :
    (chartRes C hM e₀ e₁ a).1.ψ₀ (Pi.single i 1) =
      (chartSquareTo V.1 M C.U₀ C.U₁ e₀ e₁).φ₀
        (a.gen₀ i ⟨C.U₀, C.isAffineOpen₀⟩, a.gen₀ i ⟨C.U₁, C.isAffineOpen₁⟩) := by
  show (chartSquareTo V.1 M C.U₀ C.U₁ e₀ e₁).φ₀
    ((toPair M V.1 (⟨C.U₀, C.isAffineOpen₀⟩ : X.affineOpens)
      ⟨C.U₁, C.isAffineOpen₁⟩).φ₀ (ofColumns a.gen₀ (Pi.single i 1))) = _
  rw [ofColumns_single]
  rfl

/-- The generators in degree `1` of the resolution of the charts. -/
theorem chartRes_ψ₁ (a : Resolution M V) (i : Fin a.rank₁) :
    (chartRes C hM e₀ e₁ a).1.ψ₁ (Pi.single i 1) =
      a.gen₁ i ⟨C.U₀, C.isAffineOpen₀⟩ ⟨C.U₁, C.isAffineOpen₁⟩ := by
  show (toPair M V.1 (⟨C.U₀, C.isAffineOpen₀⟩ : X.affineOpens) ⟨C.U₁, C.isAffineOpen₁⟩).φ₁
    (ofColumns (fun j => (⟨a.gen₁ j, _⟩ : cocycles M V.1)) (Pi.single i 1)) = _
  rw [ofColumns_single]
  rfl

variable {S' : Over (Spec (.of k))} {φ : S' ⟶ S} {M' : (Total f S').Modules}
  {V' : S'.left.affineOpens} {h : V'.1 ≤ φ.left ⁻¹ᵁ V.1}

/-- The image of a frame under a map of sections on boxes. -/
def BoxMap.frame (j : BoxMap φ h M M') (a : Frame M V.1) : Frame M' V'.1 :=
  ⟨a.rank₀, a.rank₁, a.d.map (φ.left.appLE V.1 V'.1 h).hom,
    fun i U => j.toHom U.1 (a.gen₀ i U), fun i U U' => j.toHom (U.1 ⊓ U'.1) (a.gen₁ i U U')⟩

omit [IsIntegral X] [IsSeparated f] in
theorem BoxMap.ofPullback_frame [M.IsQuasicoherent]
    (e : (Scheme.Modules.pullback (totalMap f φ)).obj M ⟶ M') [IsIso e] (a : Frame M V.1) :
    (BoxMap.ofPullback e V.2 V'.2 h).frame a = (a.pullback φ h).map e :=
  rfl

omit [IsIntegral X] [IsSeparated f] in
theorem BoxMap.ofHom_frame [M.IsQuasicoherent] {M₁ : (Total f S).Modules} (e : M ⟶ M₁) [IsIso e]
    {W : S.left.affineOpens} (hW : W.1 ≤ V.1) (a : Frame M V.1) :
    (BoxMap.ofHom e V.2 W.2 hW).frame a = (a.restrict hW).map e := by
  unfold BoxMap.frame
  simp only [Frame.map, Frame.restrict, Over.id_left, Scheme.Modules.id_appLE]
  rfl

/-- The resolution of the charts of the image of a frame is the change of base of that of the
frame. -/
theorem BoxMap.chartRes_eq (j : BoxMap φ h M M') (hM' : M'.IsVectorBundle)
    {S₀' S₁' : Submodule Γ(S'.left, V'.1) (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier}
    (e₀' : (chartSections V'.1 M' (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).restrictScalars
      Γ(S'.left, V'.1) = S₀')
    (e₁' : (chartSections V'.1 M' (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).restrictScalars
      Γ(S'.left, V'.1) = S₁')
    {a : Resolution M V} {b : Resolution M' V'} (hb : b.toFrame = j.frame a.toFrame) :
    letI := baseAlgebra φ h
    letI := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
    haveI := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
    letI : Module Γ(S.left, V.1) (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier :=
      Weil.Obj.moduleBase (boxObj M' (C.U₀ ⊓ C.U₁) V'.1)
    haveI : IsScalarTower Γ(S.left, V.1) Γ(S'.left, V'.1)
        (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier :=
      Weil.Obj.isScalarTower_base (boxObj M' (C.U₀ ⊓ C.U₁) V'.1)
    ∀ (l : (boxObj M (C.U₀ ⊓ C.U₁) V.1).carrier →ₗ[Γ(S.left, V.1)]
        (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier)
      (_ : ∀ x, l x = j.toHom (C.U₀ ⊓ C.U₁) x)
      (s₀ : Weil.Spans Γ(S'.left, V'.1) l (S₀ : Set (boxObj M (C.U₀ ⊓ C.U₁) V.1).carrier) S₀')
      (s₁ : Weil.Spans Γ(S'.left, V'.1) l (S₁ : Set (boxObj M (C.U₀ ⊓ C.U₁) V.1).carrier) S₁'),
      (chartRes C hM' e₀' e₁' b).1 = (chartRes C hM e₀ e₁ a).1.baseChange
        (d' := Weil.cech S₀' S₁') (j₀ := Weil.cechMap s₀ s₁) (j₁ := l)
        (Weil.cech_cechMap _ _) := by
  obtain ⟨b, hb'⟩ := b
  subst hb
  let := baseAlgebra φ h
  let := boxBaseAlgebra (f := f) φ h (C.U₀ ⊓ C.U₁)
  have := boxBase_isScalarTower (f := f) φ h (C.U₀ ⊓ C.U₁)
  let : Module Γ(S.left, V.1) (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier :=
    Weil.Obj.moduleBase (boxObj M' (C.U₀ ⊓ C.U₁) V'.1)
  have : IsScalarTower Γ(S.left, V.1) Γ(S'.left, V'.1)
      (boxObj M' (C.U₀ ⊓ C.U₁) V'.1).carrier :=
    Weil.Obj.isScalarTower_base (boxObj M' (C.U₀ ⊓ C.U₁) V'.1)
  intro l hl s₀ s₁
  refine Approx.eq_baseChange _ _ rfl (fun i => ?_) fun i => ?_
  · refine (chartRes_ψ₀ C hM' e₀' e₁' ⟨j.frame a.toFrame, hb'⟩ i).trans
      ((congrArg _ (chartRes_ψ₀ C hM e₀ e₁ a i)).trans ?_).symm
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show l (-_) = -_
      rw [map_neg, hl]
      exact congrArg Neg.neg (j.res inf_le_left _)
    · show l _ = _
      rw [hl]
      exact j.res inf_le_right _
  · exact (chartRes_ψ₁ C hM' e₀' e₁' ⟨j.frame a.toFrame, hb'⟩ i).trans
      ((congrArg l (chartRes_ψ₁ C hM e₀ e₁ a i)).trans (hl _)).symm

end AlgebraicGeometry.DetCohomology
