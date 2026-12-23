/-
Trivialisations of split first-order lifts as sections of the adjoint bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Automorphisms
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps

/-!
# Trivialisations of split lifts

The automorphisms of a split lift over `k ⊕ M`, which are `M ⊗` the sections of the adjoint
bundle, commute with the scalings of `M`, and composed with the inclusion they are exactly the
trivialisations of the lift.

* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.maps_comp_autSections_smul`: scalars.
* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.exists_trivialisations`: the trivialisations.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- Maps over the same map of parameters agree if they agree on the charts. -/
theorem Hom.maps_ext {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {f f' : R →ₐ[k] R'} (hf : f = f')
    {h : Hom f T T'} {h' : Hom f' T T'} (e₀ : ∀ a, h.map₀ a = h'.map₀ a)
    (e₁ : ∀ a, h.map₁ a = h'.map₁ a) : h.maps = h'.maps := by
  subst hf
  have e : h.homOverlap = h'.homOverlap := T.ι₀.ext_of_apply fun a ↦
    (h.map_ι₀ a).trans ((congrArg T'.ι₀.toAlgHom (e₀ a)).trans (h'.map_ι₀ a).symm)
  exact Prod.ext (AlgHom.ext e₀)
    (Prod.ext (AlgHom.ext e₁) (congrArg AffineTorsor.Hom.toAlgHom e))

variable {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  {T : TwoChartTorsor H C k} {S : SplitLift M T}

namespace SplitLift

/-- The inclusion is over the inclusion of the constants. -/
theorem ofId_eq_inlAlgHom :
    Algebra.ofId k (TrivSqZeroExt k M) = TrivSqZeroExt.inlAlgHom k k M :=
  AlgHom.ext fun _ ↦ rfl

variable [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))
  {a : Fin n → Fin n → H} (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)
  [Module.Finite k M]

/-- A scaling of the split lift fixing the inclusion scales the automorphisms of sections. -/
theorem maps_comp_autSections_smul (t : k)
    (μ : Hom (TrivSqZeroExt.map (t • LinearMap.id : M →ₗ[k] M)) S.obj S.obj)
    (hμ : (μ.comp S.incl).maps = S.incl.maps)
    (u : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0) :
    (μ.comp ((S.autSections b ha u).1.comp S.incl)).maps =
      ((S.autSections b ha (t • u)).1.comp S.incl).maps := by
  have hf : (TrivSqZeroExt.map (t • LinearMap.id : M →ₗ[k] M)).comp
      ((AlgHom.id k _).comp (Algebra.ofId k (TrivSqZeroExt k M))) =
      (AlgHom.id k _).comp (Algebra.ofId k (TrivSqZeroExt k M)) :=
    AlgHom.ext fun r ↦ (TrivSqZeroExt.map _).commutes r
  simp only [Hom.maps, Hom.comp, Prod.mk.injEq] at hμ
  have hid : ∀ (P : Type u) [AddCommMonoid P] [Module k P] (z : M ⊗[k] P),
      (t • LinearMap.id : M →ₗ[k] M).rTensor P z = t • z := fun P _ _ z ↦ by
    rw [LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply, LinearMap.id_apply]
  obtain ⟨h₀, h₁⟩ := map_comp_autSections (t • LinearMap.id) b ha S S μ
    (DFunLike.congr_fun hμ.1) (DFunLike.congr_fun hμ.2.1) u
  refine Hom.maps_ext hf (fun x ↦ (h₀ _).trans ?_) fun x ↦ (h₁ _).trans ?_
  · exact (congrArg (fun v ↦ (S.autSections b ha v).1.map₀ _) (hid _ u)).trans
      (congrArg (S.autSections b ha (t • u)).1.map₀ (DFunLike.congr_fun hμ.1 x))
  · exact (congrArg (fun v ↦ (S.autSections b ha v).1.map₁ _) (hid _ u)).trans
      (congrArg (S.autSections b ha (t • u)).1.map₁ (DFunLike.congr_fun hμ.2.1 x))

/-- The automorphism of the zero section is the identity. -/
theorem maps_autSections_zero (S : SplitLift M T) :
    (S.autSections b ha 0).1.maps = (Hom.id S.obj).maps := by
  have hs := S.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)
  refine Hom.maps_ext rfl (fun x ↦ ?_) fun x ↦ ?_
  · show ((AffineTorsor.Hom.id S.obj.P₀).twist hs.sq₀ (S.sectionPair b ha 0).1).toAlgHom x = x
    rw [map_zero, Prod.fst_zero, AffineTorsor.Hom.twist_zero]
    rfl
  · show ((AffineTorsor.Hom.id S.obj.P₁).twist hs.sq₁ (S.sectionPair b ha 0).2).toAlgHom x = x
    rw [map_zero, Prod.snd_zero, AffineTorsor.Hom.twist_zero]
    rfl

include b ha in
/-- The trivialisations of a split lift are, compatibly with sums and scalings, `M ⊗` the sections
of the adjoint bundle. -/
theorem exists_trivialisations (S : SplitLift M T) :
    ∃ e : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0 →
        Hom (TrivSqZeroExt.inlAlgHom k k M) T S.obj,
      (∀ σ, (S.proj.comp (e σ)).maps = (Hom.id T).maps) ∧
      (∀ s : Hom (TrivSqZeroExt.inlAlgHom k k M) T S.obj,
        (S.proj.comp s).maps = (Hom.id T).maps → ∃ σ, (e σ).maps = s.maps) ∧
      (∀ σ σ', (e σ).maps = (e σ').maps → σ = σ') ∧
      (∀ σ σ' (g : Hom (AlgHom.id k (TrivSqZeroExt k M)) S.obj S.obj),
        (g.comp (e 0)).maps = (e σ).maps → (g.comp (e σ')).maps = (e (σ + σ')).maps) ∧
      ∀ (t : k) σ (μ : Hom (TrivSqZeroExt.map (t • LinearMap.id : M →ₗ[k] M)) S.obj S.obj),
        (μ.comp (e 0)).maps = (e 0).maps → (μ.comp (e σ)).maps = (e (t • σ)).maps := by
  let d := fun σ ↦ (S.autSections b ha σ).1
  let e := fun σ ↦ ((d σ).comp S.incl).copy
    ((AlgHom.id_comp _).trans (ofId_eq_inlAlgHom (k := k) (M := M))).symm
  have he : ∀ σ, (e σ).maps = ((d σ).comp S.incl).maps := fun _ ↦ rfl
  have h0 : (e 0).maps = S.incl.maps :=
    (he 0).trans (Hom.maps_comp_congr (h₁ := S.incl) (e₂ := Hom.id S.obj) rfl
      (maps_autSections_zero b ha S))
  refine ⟨e, fun σ ↦ ?_, fun s hs ↦ ?_, fun σ σ' h ↦ ?_, fun σ σ' g hg ↦ ?_, fun t σ μ hμ ↦ ?_⟩
  · have hd := (S.autSections b ha σ).2
    exact Hom.maps_ext (AlgHom.ext fun x ↦ by simp)
      (fun x ↦ (hd.1 _).trans (S.proj_incl₀ x)) fun x ↦ (hd.2 _).trans (S.proj_incl₁ x)
  · obtain ⟨g, hg⟩ := S.incl.exists_factor (χ := AlgHom.id k (TrivSqZeroExt k M))
      (ofId_eq_inlAlgHom (k := k) (M := M)).symm s
    have hproj : (S.proj.comp g).maps = S.proj.maps := by
      refine S.incl.maps_eq_of_comp (e₁ := S.proj.comp g) (e₂ := S.proj)
        (AlgHom.comp_id _).symm ?_
      refine ((Hom.maps_comp_congr (h₁ := g.comp S.incl) (e₁ := S.proj) hg rfl).trans hs).trans ?_
      exact (Hom.maps_ext (AlgHom.ext fun x ↦ by simp) S.proj_incl₀ S.proj_incl₁).symm
    simp only [Hom.maps, Hom.comp, Prod.mk.injEq] at hproj
    refine ⟨(S.autSections b ha).symm
      ⟨g, DFunLike.congr_fun hproj.1, DFunLike.congr_fun hproj.2.1⟩, ?_⟩
    rw [he, ← hg]
    simp [d]
  · refine (S.autSections b ha).injective (Subtype.ext ?_)
    have := S.incl.maps_eq_of_comp (e₁ := d σ) (e₂ := d σ') rfl h
    simp only [Hom.maps, Prod.mk.injEq] at this
    exact Hom.ext this.1 this.2.1 this.2.2
  · have hgd : g.maps = (d σ).maps := S.incl.maps_eq_of_comp (e₁ := g) (e₂ := d σ) rfl
      ((Hom.maps_comp_congr (e₁ := g) h0.symm rfl).trans hg)
    have hadd : (d (σ + σ')).maps = ((d σ).comp (d σ')).maps := by
      obtain ⟨e₀, e₁, e₂⟩ := S.autSections_add b ha σ σ'
      exact Prod.ext e₀ (Prod.ext e₁ e₂)
    exact (Hom.maps_comp_congr (h₁ := e σ') (h₂ := (d σ').comp S.incl) rfl hgd).trans
      (Hom.maps_comp_congr (h₁ := S.incl) rfl hadd).symm
  · have hμ' : (μ.comp S.incl).maps = S.incl.maps :=
      ((Hom.maps_comp_congr (e₁ := μ) h0.symm rfl).trans hμ).trans h0
    exact (Hom.maps_comp_congr (h₁ := e σ) (h₂ := (d σ).comp S.incl) (e₁ := μ) rfl rfl).trans
      (maps_comp_autSections_smul b ha t μ hμ' σ)

end SplitLift

end ClassicalLanglands.BunG.TwoChartTorsor
