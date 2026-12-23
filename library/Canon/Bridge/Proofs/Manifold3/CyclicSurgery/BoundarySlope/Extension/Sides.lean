/-
Homomorphisms of subgroups of the two sides of a split on the subgroup they generate.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Canon.Lemmas.GroupTheory.Amalgam.SubAmalgam
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Subgroups of the two sides

Groups injected into those of the two pieces of a flat split, both through the group of the
surface, generate in the group of the manifold their amalgam over the surface.  So homomorphisms
of the two that agree on the surface extend to that subgroup, and a subgroup of it that is
conjugate into one of the two sides is seen, up to conjugacy, inside one of the two groups: inside
that of the second side only if that one is proper.

## Main results

* `CyclicSurgery.Split.exists_sideHom`: the extension and what it does to such subgroups.
-/

open Set
open Monoid (PushoutI)

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

omit [PathConnectedSpace S.surface] in
/-- The surface seen from the two pieces. -/
theorem pieceHomOne_surfaceHomOne (d : FundamentalGroup S.surface x₀) :
    S.pieceHomOne x₀ (S.surfaceHomOne x₀ d) = S.pieceHomTwo x₀ (S.surfaceHomTwo x₀ d) := by
  induction d using Quotient.ind with | _ p => ?_
  rfl

/-- **The sides as an amalgam.** -/
theorem exists_sideHom (hM : TopManifold.IsTopologicalManifold 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hD₁ : Function.Injective (S.surfaceHomOne x₀))
    (hD₂ : Function.Injective (S.surfaceHomTwo x₀)) {Ip Im G : Type} [Group Ip] [Group Im]
    [Group G] (h : Ip →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Function.Injective h) (ip : FundamentalGroup S.surface x₀ →* Ip)
    (hip : ∀ d, h (ip d) = S.surfaceHomOne x₀ d)
    (h' : Im →* FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀))
    (hh' : Function.Injective h') (im : FundamentalGroup S.surface x₀ →* Im)
    (him : ∀ d, h' (im d) = S.surfaceHomTwo x₀ d) (fp : Ip →* G) (fm : Im →* G)
    (hagree : ∀ d, fp (ip d) = fm (im d)) {H : Subgroup (FundamentalGroup M (x₀ : M))}
    (hH : H = ((S.pieceHomOne x₀).comp h).range ⊔ ((S.pieceHomTwo x₀).comp h').range) :
    ∃ f : H →* G,
      (∀ (x : Ip) (hx : S.pieceHomOne x₀ (h x) ∈ H), f ⟨_, hx⟩ = fp x) ∧
      (∀ (x : Im) (hx : S.pieceHomTwo x₀ (h' x) ∈ H), f ⟨_, hx⟩ = fm x) ∧
      ∀ {Γ : Type} [Group Γ] (κ : Γ →* H), Function.Injective κ →
        ∀ e : FundamentalGroup M (x₀ : M),
        ((∀ γ, e⁻¹ * κ γ * e ∈ ((S.pieceHomOne x₀).comp h).range) ∨
          (¬ Function.Surjective h' ∧
            ∀ γ, e⁻¹ * κ γ * e ∈ ((S.pieceHomTwo x₀).comp h').range)) →
        ∃ c : G, (∃ ω : Γ →* Ip, Function.Injective ω ∧ ∀ γ, f (κ γ) = c * fp (ω γ) * c⁻¹) ∨
          (¬ Function.Surjective h' ∧
            ∃ ω : Γ →* Im, Function.Injective ω ∧ ∀ γ, f (κ γ) = c * fm (ω γ) * c⁻¹) := by
  let Γp := FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)
  let Γm := FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀)
  let F : Bool → GrpCat.{0} := fun i => bif i then GrpCat.of Γp else GrpCat.of Γm
  let F' : Bool → GrpCat.{0} := fun i => bif i then GrpCat.of Ip else GrpCat.of Im
  let φ : ∀ i, FundamentalGroup S.surface x₀ →* F i := fun i => match i with
    | true => S.surfaceHomOne x₀
    | false => S.surfaceHomTwo x₀
  let φ' : ∀ i, FundamentalGroup S.surface x₀ →* F' i := fun i => match i with
    | true => ip
    | false => im
  let η : ∀ i, F' i →* F i := fun i => match i with
    | true => h
    | false => h'
  have hη : ∀ i, (η i).comp (φ' i) = φ i := fun i => by
    cases i
    exacts [MonoidHom.ext him, MonoidHom.ext hip]
  have hinj : ∀ i, Function.Injective (η i) := fun i => by cases i; exacts [hh', hh]
  have hφ : ∀ i, Function.Injective (φ i) := fun i => by cases i; exacts [hD₂, hD₁]
  have hφ' := PushoutI.injective_of_subMap hη hφ
  obtain ⟨θ, hθp, hθm⟩ := S.exists_hom_manifold x₀ hM h₁ h₂ hflat
    (PushoutI.of (φ := φ) true) (PushoutI.of (φ := φ) false) fun d =>
      (PushoutI.of_apply_eq_base φ true d).trans (PushoutI.of_apply_eq_base φ false d).symm
  let toM : ∀ i, F i →* FundamentalGroup M (x₀ : M) := fun i => match i with
    | true => S.pieceHomOne x₀
    | false => S.pieceHomTwo x₀
  let Λ : PushoutI φ →* FundamentalGroup M (x₀ : M) :=
    PushoutI.lift toM ((S.pieceHomOne x₀).comp (S.surfaceHomOne x₀)) fun i => by
      cases i
      exacts [MonoidHom.ext fun d => (S.pieceHomOne_surfaceHomOne x₀ d).symm, rfl]
  have hθΛ : θ.comp Λ = MonoidHom.id _ := by
    refine PushoutI.hom_ext (fun i => ?_) ?_
    · refine MonoidHom.ext fun g => ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Λ, PushoutI.lift_of]
      cases i
      exacts [DFunLike.congr_fun hθm g, DFunLike.congr_fun hθp g]
    · refine MonoidHom.ext fun d => ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Λ, PushoutI.lift_base]
      exact (DFunLike.congr_fun hθp _).trans (PushoutI.of_apply_eq_base φ true d)
  have hθ : ∀ z, θ (Λ z) = z := DFunLike.congr_fun hθΛ
  set Θ := Λ.comp (PushoutI.subMap hη)
  have hΘ : Function.Injective Θ := fun z w hzw =>
    PushoutI.subMap_injective hη hinj hφ (by
      rw [← hθ (PushoutI.subMap hη z), ← hθ (PushoutI.subMap hη w)]
      exact congrArg θ hzw)
  have hΘp : ∀ x : Ip, Θ (PushoutI.of (φ := φ') true x) = S.pieceHomOne x₀ (h x) := fun x => by
    simp [Θ, Λ, toM, η]
  have hΘm : ∀ x : Im, Θ (PushoutI.of (φ := φ') false x) = S.pieceHomTwo x₀ (h' x) := fun x => by
    simp [Θ, Λ, toM, η]
  have hrange : Θ.range = H := by
    rw [hH]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      induction z using PushoutI.induction_on with
      | of i g =>
        cases i
        exacts [Subgroup.mem_sup_right ⟨g, (hΘm g).symm⟩, Subgroup.mem_sup_left ⟨g, (hΘp g).symm⟩]
      | base d =>
        refine Subgroup.mem_sup_left ⟨ip d, ?_⟩
        rw [← PushoutI.of_apply_eq_base φ' true d]
        exact (hΘp (ip d)).symm
      | mul z w hz hw => rw [map_mul]; exact mul_mem hz hw
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hΘp x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hΘm x⟩
  let toG : ∀ i, F' i →* G := fun i => match i with
    | true => fp
    | false => fm
  let L : PushoutI φ' →* G := PushoutI.lift toG (fp.comp ip) fun i => by
    cases i
    exacts [MonoidHom.ext fun d => (hagree d).symm, rfl]
  let E : PushoutI φ' ≃* H := (MonoidHom.ofInjective hΘ).trans (MulEquiv.subgroupCongr hrange)
  have hE : ∀ (z : PushoutI φ') (u : H), Θ z = u → L (E.symm u) = L z := fun z u hzu => by
    rw [show u = E z from Subtype.ext hzu.symm, E.symm_apply_apply]
  refine ⟨L.comp E.symm.toMonoidHom, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · show L (E.symm _) = _
    rw [hE _ _ (hΘp x)]
    simp [L, toG]
  · show L (E.symm _) = _
    rw [hE _ _ (hΘm x)]
    simp [L, toG]
  intro Γ _ κ hκ e hcase
  set Z : Γ →* PushoutI φ' := E.symm.toMonoidHom.comp κ
  have hZ : ∀ γ, Θ (Z γ) = κ γ := fun γ => congrArg Subtype.val (E.apply_symm_apply (κ γ))
  have hZinj : Function.Injective Z := E.symm.injective.comp hκ
  obtain ⟨i₀, hi₀, hconj⟩ : ∃ i₀ : Bool, (i₀ = false → ¬ Function.Surjective h') ∧
      ∀ x ∈ range fun γ => PushoutI.subMap hη (Z γ),
        (θ e)⁻¹ * x * θ e ∈ (PushoutI.of (φ := φ) i₀).range := by
    have key : ∀ γ, (θ e)⁻¹ * PushoutI.subMap hη (Z γ) * θ e = θ (e⁻¹ * κ γ * e) := fun γ => by
      rw [← hZ, map_mul, map_mul, map_inv, show θ (Θ (Z γ)) = PushoutI.subMap hη (Z γ) from hθ _]
    rcases hcase with hc | ⟨hns, hc⟩
    · refine ⟨true, fun h => absurd h (by decide), ?_⟩
      rintro _ ⟨γ, rfl⟩
      obtain ⟨x, hx⟩ := hc γ
      rw [key, ← hx]
      exact ⟨h x, (DFunLike.congr_fun hθp (h x)).symm⟩
    · refine ⟨false, fun _ => hns, ?_⟩
      rintro _ ⟨γ, rfl⟩
      obtain ⟨x, hx⟩ := hc γ
      rw [key, ← hx]
      exact ⟨h' x, (DFunLike.congr_fun hθm (h' x)).symm⟩
  obtain ⟨k, i, hi, hk⟩ := PushoutI.exists_conj_mem_range_subMap hη hinj hφ i₀
    (X := range fun γ => PushoutI.subMap hη (Z γ))
    (by rintro _ ⟨γ, rfl⟩; exact ⟨_, rfl⟩) (θ e) hconj
  have hmem : ∀ γ, k⁻¹ * Z γ * k ∈ (PushoutI.of (φ := φ') i).range := fun γ => by
    obtain ⟨w, hw⟩ := hk _ ⟨γ, rfl⟩
    refine ⟨w, PushoutI.subMap_injective hη hinj hφ ?_⟩
    rw [PushoutI.subMap_of, map_mul, map_mul, map_inv]
    exact hw
  let ω : Γ →* F' i := (MonoidHom.ofInjective (PushoutI.of_injective hφ' i)).symm.toMonoidHom.comp
    (((MulAut.conj k⁻¹).toMonoidHom.comp Z).codRestrict _ fun γ => by simpa using hmem γ)
  have hω : ∀ γ, PushoutI.of (φ := φ') i (ω γ) = k⁻¹ * Z γ * k := fun γ => by
    refine (congrArg Subtype.val ((MonoidHom.ofInjective (PushoutI.of_injective hφ' i)).apply_symm_apply
      ⟨_, by simpa using hmem γ⟩)).trans ?_
    simp
  have hωinj : Function.Injective ω := fun γ δ hγδ => hZinj (by
    have := (hω γ).symm.trans ((congrArg _ hγδ).trans (hω δ))
    exact mul_left_cancel (mul_right_cancel this))
  refine ⟨L k, ?_⟩
  have hf : ∀ γ, L (E.symm (κ γ)) = L k * L (PushoutI.of (φ := φ') i (ω γ)) * (L k)⁻¹ := fun γ => by
    rw [hω, map_mul, map_mul, map_inv]
    show L (Z γ) = _
    group
  cases i
  · refine Or.inr ⟨hi.elim (fun he => hi₀ he.symm) fun hns => hns, ω, hωinj, fun γ => ?_⟩
    exact (hf γ).trans (by simp [L, toG])
  · refine Or.inl ⟨ω, hωinj, fun γ => ?_⟩
    exact (hf γ).trans (by simp [L, toG])

end CyclicSurgery.Split

end
