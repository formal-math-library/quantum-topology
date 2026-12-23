/-
Diffeomorphisms of the sphere that move a row of punctures like a braid.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HoledSphere
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Move

/-!
# Diffeomorphisms that move punctures like a braid

A diffeomorphism moves a row of punctures like a braid if it represents a product of half twists on
the standard sphere with holes.  Diffeomorphisms that represent one product have one operator in a
graph functor.  So if single half twists act on the states by the braiding, then every
diffeomorphism acts like its braid.

## Main results

* `DefectTQFT.RTDefect.exists_movesLike`: every braid that fits the colours has a diffeomorphism.
* `DefectTQFT.RTDefect.map_rowState_of_movesLike`: the action on the states.
-/

open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor DGGPR Set Metric
open CategoryTheory MonoidalCategory
open Braid (BraidGroup)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- Products of half twists translate small discs around the punctures. -/
theorem exchangeWord_add (w : FreeGroup (Fin (N - 1))) (j : Fin N) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    exchangeWord N w (j + z) = BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w) j + z := by
  obtain ⟨V, hV⟩ := exists_isPathValue (N := N) (by have := j.2; omega)
  exact OnePoint.coe_injective ((isBraidMap_exchangeWord hV w).translate j hz)

/-- They fix the points far above the punctures. -/
theorem exchangeWord_of_im (w : FreeGroup (Fin (N - 1))) {z : ℂ} (hz : 1 ≤ |z.im|) :
    exchangeWord N w z = z := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; rfl
  | of i =>
    rw [exchangeWord, FreeGroup.lift_apply_of]
    exact exchange_of_im hz
  | inv_of i h =>
    rw [map_inv]
    conv_lhs => rw [← h]
    exact (exchangeWord N (.of i)).symm_apply_apply z
  | mul v w hv hw =>
    rw [map_mul]
    exact (congrArg _ hw).trans hv

variable {S : ParametrizedSurface} (P : StandardSphere S N)

/-- The doubling of the plane. -/
def doubling : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ 2 two_ne_zero

theorem doubling_apply (z : ℂ) : doubling z = 2 * z :=
  rfl

theorem doubling_symm_apply (z : ℂ) : doubling.symm z = 2⁻¹ * z :=
  rfl

/-- A map of the plane on the standard sphere, whose punctures are at `0, 2, …`. -/
def onStandard (b : ℂ ≃ₜ ℂ) : S.surface.carrier ≃ₜ S.surface.carrier :=
  P.model.symm.trans ((((doubling.symm.trans b).trans doubling).onePointCongr).trans P.model)

theorem onStandard_model (b : ℂ ≃ₜ ℂ) (z : ℂ) :
    onStandard P b (P.model (2 * z : ℂ)) = P.model (2 * b z : ℂ) := by
  rw [onStandard, Homeomorph.trans_apply, P.model.symm_apply_apply]
  refine congrArg (fun z : ℂ => P.model z) ?_
  show doubling (b (doubling.symm (2 * z))) = _
  rw [doubling_apply, doubling_symm_apply, inv_mul_cancel_left₀ two_ne_zero]

theorem onStandard_infty (b : ℂ ≃ₜ ℂ) : onStandard P b (P.model .infty) = P.model .infty := by
  rw [onStandard, Homeomorph.trans_apply, P.model.symm_apply_apply]
  rfl

theorem onStandard_one : onStandard P 1 = Homeomorph.refl _ := by
  ext x
  obtain ⟨x, rfl⟩ := P.model.surjective x
  induction x using OnePoint.rec with
  | infty => exact onStandard_infty P 1
  | coe z =>
    obtain ⟨z, rfl⟩ := doubling.surjective z
    exact onStandard_model P 1 z

theorem onStandard_mul (b c : ℂ ≃ₜ ℂ) :
    onStandard P (b * c) = (onStandard P c).trans (onStandard P b) := by
  ext x
  obtain ⟨x, rfl⟩ := P.model.surjective x
  rw [Homeomorph.trans_apply]
  induction x using OnePoint.rec with
  | infty => rw [onStandard_infty, onStandard_infty, onStandard_infty]
  | coe z =>
    obtain ⟨z, rfl⟩ := doubling.surjective z
    rw [doubling_apply, onStandard_model, onStandard_model, onStandard_model]
    rfl

/-- The permutation of the circles. -/
def circlePerm (w : FreeGroup (Fin (N - 1))) : S.index ≃ S.index :=
  P.order.symm.trans ((BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w)).trans P.order)

theorem isDiscHomeo_exchangeWord (w : FreeGroup (Fin (N - 1))) :
    IsDiscHomeo (circlePerm P w) (onStandard P (exchangeWord N w)) := by
  refine ⟨?_, fun i z hz => ?_⟩
  · have : ConnectedSpace S.surface.carrier :=
      P.model.surjective.connectedSpace P.model.continuous
    refine homeomorphPreserves_of_preservesOrientationAt
      (φ := fun w : ℂ => P.model (w : OnePoint ℂ)) (z := (4 * Complex.I : ℂ))
      (P.model.continuous.comp OnePoint.continuous_coe).continuousAt (P.preserves _)
      ((P.preserves _).congr ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show (2 : ℝ) < (4 * Complex.I : ℂ).im by norm_num)] with z hz
    have hz' : (1 : ℝ) ≤ |(2⁻¹ * z).im| := by
      have : (2⁻¹ * z : ℂ).im = z.im / 2 := by
        simp [Complex.mul_im]
        ring
      rw [this]
      exact le_trans (by linarith [show (2 : ℝ) < z.im from hz]) (le_abs_self _)
    have e : z = 2 * (2⁻¹ * z) := by ring
    show P.model z = onStandard P _ (P.model z)
    rw [e, onStandard_model, exchangeWord_of_im w hz']
  · obtain ⟨j, rfl⟩ := P.order.surjective i
    have hz' : ‖z / 4‖ ≤ 1 / 4 := by
      rw [norm_div]
      have := mem_closedBall_zero_iff.1 hz
      norm_num
      linarith
    rw [P.disc_eq j z hz, show (2 * (j : ℕ) + z / 2 : ℂ) = 2 * ((j : ℕ) + z / 4) by ring,
      onStandard_model, exchangeWord_add w j hz']
    simp only [circlePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [P.disc_eq _ z hz]
    congr 2
    ring

/-- The product of half twists on the standard sphere. -/
def twistDisc (w : FreeGroup (Fin (N - 1))) : DiscHomeo (circlePerm P w) :=
  ⟨_, isDiscHomeo_exchangeWord P w⟩

theorem rowChart_eq (z : OnePoint ℂ) :
    rowChart N z = (wordModel P).homeo (P.model (doubling.onePointCongr z)) := by
  induction z using OnePoint.rec with
  | infty => exact ((wordPlacement N).homeo_model_infty P).symm
  | coe z => exact ((wordPlacement N).homeo_model P (2 * z)).symm

theorem disc_eq_rowChart (j : Fin N) : (wordModel P).disc (P.order j) 0 = rowChart N (j : ℂ) := by
  rw [rowChart_eq P]
  show (wordModel P).homeo (S.disc (P.order j) 0) = (wordModel P).homeo (P.model (2 * (j : ℂ) : ℂ))
  rw [P.disc_eq j 0 (mem_closedBall_self zero_le_one), zero_div, add_zero]

variable {P} in
/-- A diffeomorphism that represents a product of half twists is isotopic to it, and near the
punctures the isotopy is constant. -/
theorem represents_iff {w : FreeGroup (Fin (N - 1))}
    {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} :
    (wordModel P).Represents (wordModel P) (twistDisc P w) g ↔
      ∃ H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier),
      (∀ t, Function.Bijective fun x => H (t, x)) ∧
      (∀ z, H (0, rowChart N z) = rowChart N ((exchangeWord N w).onePointCongr z)) ∧
      (∀ x, H (1, x) = g x) ∧
      ∀ j : Fin N, ∀ᶠ x in 𝓝 (rowChart N (j : ℂ)), ∀ t, H (t, x) = H (0, x) := by
  refine (exists_congr fun H => and_congr_right fun _ => and_congr ?_
    (and_congr_right fun _ => ?_)).symm
  · refine Iff.trans (forall_congr' fun z => ?_) ((rowChart N).surjective.forall
      (p := fun x => H (0, x) = (wordModel P).homeo
        ((twistDisc P w).1 ((wordModel P).homeo.symm x)))).symm
    refine Eq.congr_right ?_
    rw [rowChart_eq P, rowChart_eq P]
    refine congrArg (wordModel P).homeo (Eq.trans ?_ (congrArg (twistDisc P w).1
      ((wordModel P).homeo.symm_apply_apply _).symm))
    induction z using OnePoint.rec with
    | infty =>
      show _ = P.model (OnePoint.map _ (P.model.symm (P.model OnePoint.infty)))
      rw [P.model.symm_apply_apply]
      rfl
    | coe z => exact (onStandard_model P _ z).symm
  · refine Iff.trans (forall_congr' fun j => ?_) P.order.surjective.forall.symm
    rw [disc_eq_rowChart]
    rfl

variable {P} in
/-- A diffeomorphism moves the punctures like `β` if it represents a product of half twists. -/
theorem movesLike_iff {β : BraidGroup N}
    {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier} :
    MovesLike β g ↔ ∃ w, FreeGroup.lift BraidGroup.σ w = β ∧
      (wordModel P).Represents (wordModel P) (twistDisc P w) g :=
  exists_congr fun _ => and_congr_right fun _ => represents_iff.symm

section Iso

variable {C : Type u} {w : FreeGroup (Fin (N - 1))}
  {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier}

/-- The sphere with a row of punctures is a standard sphere with holes. -/
def rowPlace (V : Fin N → C) :
    SurfaceIso (rowSphere V) ((wordModel P).decorate fun i => V (P.order.symm i)) :=
  (wordPlacement N).placeIso P _ _ (by
    simpa using boundary_wordRow_ofFn P fun i => V (P.order.symm i))

variable {P}

/-- A diffeomorphism that represents a product of half twists carries punctures to punctures. -/
theorem exists_surfaceIso (hg : (wordModel P).Represents (wordModel P) (twistDisc P w) g)
    {V V' : Fin N → C}
    (hV : ∀ i, V' (BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w) i) = V i) :
    ∃ G : SurfaceIso (rowSphere V) (rowSphere V'), G.toDiffeomorph = g :=
  exists_surfaceIso_of_represents (wordPlacement N) (wordPlacement N) P P _ _
    (fun i => V' (P.order.symm i)) hg
    (by simpa [circlePerm, hV] using boundary_wordRow_ofFn P fun i => V (P.order.symm i))
    (by simpa using boundary_wordRow_ofFn P fun i => V' (P.order.symm i))

theorem exists_represents (P : StandardSphere S N) (w : FreeGroup (Fin (N - 1))) :
    ∃ g, (wordModel P).Represents (wordModel P) (twistDisc P w) g :=
  let ⟨g, hg, _⟩ := (wordModel P).exists_discDiffeomorph (wordModel P) (twistDisc P w) (r := 0)
    (by norm_num)
  ⟨g, hg⟩

/-- Representatives depend on the homeomorphism alone. -/
theorem _root_.BordismPresentation.ModularFunctor.SmoothModel.Represents.of_eq
    {S T : ParametrizedSurface} {X : SmoothModel S} {Y : SmoothModel T} {σ τ : S.index ≃ T.index}
    {h : DiscHomeo σ} {h' : DiscHomeo τ} {d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier}
    (hd : X.Represents Y h d) (e : h.1 = h'.1) : X.Represents Y h' d := by
  obtain ⟨H, h₀, h₁, h₂, h₃⟩ := hd
  exact ⟨H, h₀, fun x => by rw [h₁, e], h₂, h₃⟩

theorem represents_refl (P : StandardSphere S N) : (wordModel P).Represents (wordModel P)
    (twistDisc P 1) (Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞) := by
  refine (SmoothModel.Represents.refl (wordModel P)).of_eq ?_
  show _ = onStandard P (exchangeWord N 1)
  rw [map_one, onStandard_one]

/-- Representatives of products. -/
theorem represents_mul {v w : FreeGroup (Fin (N - 1))}
    {f g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hf : (wordModel P).Represents (wordModel P) (twistDisc P v) f)
    (hg : (wordModel P).Represents (wordModel P) (twistDisc P w) g) :
    (wordModel P).Represents (wordModel P) (twistDisc P (v * w)) (g.trans f) := by
  refine (hg.trans hf).of_eq ?_
  simp only [twistDisc, map_mul, onStandard_mul]

end Iso

section Operator

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} (hZ : IsGraphFunctor obj map μ ε)
  {w : FreeGroup (Fin (N - 1))}

variable {P} in
open _root_.DefectTQFT.MappingCylinder in
/-- Diffeomorphisms that represent one product of half twists have one operator. -/
theorem operator_eq_of_represents {V V' : Fin N → C}
    {G G' : SurfaceIso (rowSphere V) (rowSphere V')}
    (hG : (wordModel P).Represents (wordModel P) (twistDisc P w) G.toDiffeomorph)
    (hG' : (wordModel P).Represents (wordModel P) (twistDisc P w) G'.toDiffeomorph) :
    operator hZ G = operator hZ G' := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder G
  obtain ⟨A', -, hA'⟩ := DecoratedCobordism.exists_isMappingCylinder G'
  obtain ⟨H, hb, h₀, h₁, U, hU, hm, hf⟩ := hG.exists_isotopy hG'
    ⟨⟨fun p => (twistDisc P w).1 p.2, (twistDisc P w).1.continuous.comp continuous_snd⟩,
      fun _ => rfl, fun _ => rfl, fun _ => ⟨twistDisc P w, fun _ => rfl⟩⟩
  refine Iso.ext ?_
  rw [← map_eq_operator hZ hA, ← map_eq_operator hZ hA']
  refine hZ.map_congr _ _ (isDiffeomorphic_of_isotopy hA hA' H hb h₀ h₁ hU ?_ hf)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := (rowPlace P V').image_marks.subset ⟨p, hp, rfl⟩
  have e : (wordModel P).disc i 0 = p.pt := congrArg MarkedPoint.pt hi
  exact e ▸ hm i

variable [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D) (M : CGP.UnitBall.Model)

open _root_.DefectTQFT.MappingCylinder in
/-- The diffeomorphisms that represent the product `w` of half twists act on the states like the
braid of `w`. -/
def Acts (P : StandardSphere S N) (w : FreeGroup (Fin (N - 1))) : Prop :=
  ∀ (V V' : Fin N → C)
    (hV : ∀ i, V' (BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w) i) = V i),
    ∃ G : SurfaceIso (rowSphere V) (rowSphere V'),
      (wordModel P).Represents (wordModel P) (twistDisc P w) G.toDiffeomorph ∧
      ∀ u, (operator Z.isGraphTQFT.1 G).hom.hom (rowState Z M V u) =
        rowState Z M V' (u ≫ Anyon.braidMor (FreeGroup.lift BraidGroup.σ w) V V' hV)

variable {Z M} {P : StandardSphere S N}

open _root_.DefectTQFT.MappingCylinder

theorem acts_one : Acts Z M P 1 := fun V V' hV => by
  obtain rfl : V' = V := funext fun i => by simpa using hV i
  refine ⟨SurfaceIso.refl _, represents_refl P, fun u => ?_⟩
  rw [operator_refl, Anyon.braidMor_congr (map_one _), Anyon.braidMor_one, Category.comp_id]
  rfl

theorem Acts.mul {v w : FreeGroup (Fin (N - 1))} (hv : Acts Z M P v) (hw : Acts Z M P w) :
    Acts Z M P (v * w) := fun V V' hV => by
  let V₁ (i : Fin N) : C := V' (BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ v) i)
  have h₁ (i) : V₁ (BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w) i) = V i := by
    rw [← hV, map_mul, map_mul]
    rfl
  obtain ⟨F, hF, hF'⟩ := hv V₁ V' fun i => rfl
  obtain ⟨G, hG, hG'⟩ := hw V V₁ h₁
  refine ⟨G.trans F, represents_mul hF hG, fun u => ?_⟩
  rw [operator_trans, Anyon.braidMor_congr (map_mul _ v w), Anyon.braidMor_mul _ _ V V₁ V' h₁
    fun i => rfl, ← Category.assoc, ← hF', ← hG']
  rfl

theorem Acts.inv {w : FreeGroup (Fin (N - 1))} (hw : Acts Z M P w) : Acts Z M P w⁻¹ :=
    fun V V' hV => by
  have h₁ (i) : V (BraidGroup.toPerm N (FreeGroup.lift BraidGroup.σ w) i) = V' i := by
    rw [← hV, map_inv, map_inv]
    exact congrArg V' (Equiv.symm_apply_apply _ _)
  obtain ⟨G, hG, hG'⟩ := hw V' V h₁
  obtain ⟨g, hg⟩ := exists_represents P w⁻¹
  obtain ⟨F, rfl⟩ := exists_surfaceIso hg hV
  refine ⟨F, hg, fun u => ?_⟩
  have h₂ : operator Z.isGraphTQFT.1 (G.trans F) = Iso.refl _ := by
    rw [← operator_refl]
    refine operator_eq_of_represents (w := 1) _ ?_ (represents_refl P)
    have := represents_mul hg hG
    rwa [inv_mul_cancel] at this
  have h₃ : u = (u ≫ Anyon.braidMor (FreeGroup.lift BraidGroup.σ w⁻¹) V V' hV) ≫
      Anyon.braidMor (FreeGroup.lift BraidGroup.σ w) V' V h₁ := by
    rw [Anyon.braidMor_congr (map_inv _ w), Category.assoc, Anyon.braidMor_inv_comp,
      Category.comp_id]
  conv_lhs => rw [h₃, ← hG']
  rw [operator_trans] at h₂
  exact congr($(congrArg Iso.hom h₂).hom (rowState Z M V' _))

/-- If the half twists act like the generators of the braid group, then every product of half twists
acts like its braid. -/
theorem acts_of_half_twists (h : ∀ i, Acts Z M P (.of i)) (w : FreeGroup (Fin (N - 1))) :
    Acts Z M P w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact acts_one
  | of i => exact h i
  | inv_of i h => exact h.inv
  | mul v w hv hw => exact hv.mul hw

theorem exists_word (β : BraidGroup N) : ∃ w, FreeGroup.lift BraidGroup.σ w = β := by
  rw [← BraidGroup.mk_eq_lift]
  exact PresentedGroup.mk_surjective _ β

/-- Every braid that fits the colours is that of a diffeomorphism with a mapping cylinder. -/
theorem exists_movesLike {β : BraidGroup N} {V : Fin N → C}
    (hV : ∀ i, V (BraidGroup.toPerm N β i) = V i) :
    ∃ (g : (rowSphere V).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (rowSphere V).surface.carrier)
      (ψ : Z.obj (rowSphere V) ⟶ Z.obj (rowSphere V)),
        MovesLike β g ∧ IsCylinderOperator Z.map g ψ := by
  obtain ⟨w, rfl⟩ := exists_word β
  obtain ⟨S, ⟨P⟩⟩ := BordismPresentation.GenusZero.exists_standardSphere N
  obtain ⟨g, hg⟩ := exists_represents P w
  obtain ⟨G, rfl⟩ := exists_surfaceIso hg hV
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder G
  exact ⟨G.toDiffeomorph, Z.map A, movesLike_iff.2 ⟨w, rfl, hg⟩, A, hA, rfl⟩

/-- The mapping cylinder of a diffeomorphism that moves the punctures like `β` acts like `β`. -/
theorem map_rowState_of_movesLike (h : ∀ i, Acts Z M P (.of i)) {β : BraidGroup N} {V : Fin N → C}
    (hV : ∀ i, V (BraidGroup.toPerm N β i) = V i)
    {g : (rowSphere V).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (rowSphere V).surface.carrier}
    (hg : MovesLike β g) {ψ : Z.obj (rowSphere V) ⟶ Z.obj (rowSphere V)}
    (hψ : IsCylinderOperator Z.map g ψ) (u : 𝟙_ C ⟶ Anyon.chargeObj V) :
    ψ.hom (rowState Z M V u) = rowState Z M V (u ≫ Anyon.braidMor β V V hV) := by
  obtain ⟨w, rfl, hw⟩ := (movesLike_iff (P := P)).1 hg
  obtain ⟨A, hA, rfl⟩ := hψ
  obtain ⟨G, rfl⟩ := exists_surfaceIso hw hV
  obtain ⟨F, hF, hF'⟩ := acts_of_half_twists h w V V hV
  rw [← hF', ← operator_eq_of_represents Z.isGraphTQFT.1 hw hF,
    ← map_eq_operator Z.isGraphTQFT.1 hA]

end Operator

end DefectTQFT.RTDefect

end
