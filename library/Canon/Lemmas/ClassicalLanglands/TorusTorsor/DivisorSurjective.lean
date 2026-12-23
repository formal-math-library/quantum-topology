import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Divisor
import Mathlib.RingTheory.FiniteType

/-!
# Torsors with prescribed orders

On an integral locally Noetherian scheme with finitely many closed points whose local rings are
discrete valuation rings, every assignment of linear forms on the characters to these points is
the family of orders of a torsor of the split torus with a section away from them.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_torsorOrder_eq`: the torsor.
* `AlgebraicGeometry.SplitTorus.flat_scheme_hom`: the split torus is flat.
* `AlgebraicGeometry.SplitTorus.locallyOfFinitePresentation_scheme_hom`: it is of finite
  presentation over a Noetherian ring.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]

/-- A split torus is flat over the base. -/
instance flat_scheme_hom : Flat (scheme k M).hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

/-- A split torus over a Noetherian ring is of finite presentation. -/
instance locallyOfFinitePresentation_scheme_hom [IsNoetherianRing k] [Module.Finite ℤ M] :
    LocallyOfFinitePresentation (scheme k M).hom := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  change LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.FinitePresentation.of_finiteType.1 (RingHom.finiteType_algebraMap.2 inferInstance)

variable {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsLocallyNoetherian X.left]

/-- **Torsors with prescribed orders** at finitely many closed points with discrete valuation
rings as local rings, trivialised away from them. -/
theorem exists_torsorOrder_eq [Module.Free ℤ M] [Flat (scheme k M).hom]
    [LocallyOfFinitePresentation (scheme k M).hom] (s : Finset X.left)
    (hcl : ∀ x ∈ s, IsClosed ({x} : Set X.left))
    (hdvr : ∀ x ∈ s, IsDiscreteValuationRing (X.left.presheaf.stalk x))
    (U : X.left.Opens) [Nonempty U] (hU : ∀ y, y ∈ U ↔ y ∉ s) (D : X.left → (M →+ ℤ)) :
    ∃ (P : Over (Spec (CommRingCat.of k))) (π : P ⟶ X) (_ : RightActObj (scheme k M) P)
      (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
      (_ : Flat π.left) (_ : Surjective π.left) (_ : LocallyOfFinitePresentation π.left)
      (β : openOver U ⟶ P) (hβ : β ≫ π = openι U),
      ∀ x ∈ s, ∀ [IsDiscreteValuationRing (X.left.presheaf.stalk x)],
        torsorOrder hP hβ x = D x := by
  classical
  choose f W₀ hxW₀ hf hunit using fun x : s ↦
    haveI := hdvr x.1 x.2
    exists_uniformiser_nhds (hcl x.1 x.2)
  -- neighbourhoods meeting the finite set in one point
  have hO : ∀ x : s, IsClosed ((s.erase x.1 : Finset X.left) : Set X.left) := fun x ↦ by
    rw [← Set.biUnion_of_singleton ((s.erase x.1 : Finset X.left) : Set X.left)]
    exact (Finset.finite_toSet _).isClosed_biUnion fun y hy ↦ hcl y (Finset.mem_of_mem_erase hy)
  let W : s → X.left.Opens := fun x ↦ W₀ x ⊓ ⟨_, (hO x).isOpen_compl⟩
  have hxW : ∀ x : s, x.1 ∈ W x := fun x ↦ ⟨hxW₀ x, by simp⟩
  have hW : ∀ (x y : s), x.1 ∈ W y → x = y := fun x y h ↦ by
    by_contra hne
    exact h.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e ↦ hne (Subtype.ext e), x.2⟩))
  let S : X.left.Opens → Prop := fun V ↦ V ≤ U ∨ ∃ x, V ≤ W x
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h hV ↦
    hV.imp h.trans (Exists.imp fun _ ↦ h.trans)
  have hcov : ∀ x, ∃ V, x ∈ V ∧ S V := fun x ↦ by
    by_cases hx : x ∈ s
    · exact ⟨_, hxW ⟨x, hx⟩, .inr ⟨_, le_rfl⟩⟩
    · exact ⟨U, (hU x).2 hx, .inl le_rfl⟩
  -- the rational characters of the frames
  let χ : s → (Multiplicative M →* X.left.functionFieldˣ) := fun x ↦
    (zpowersHom _ (f x)).comp (AddMonoidHom.toMultiplicative (D x.1))
  let e : X.left.Opens → (Multiplicative M →* X.left.functionFieldˣ) := fun V ↦
    ∏ x ∈ Finset.univ.filter (fun x : s ↦ x.1 ∈ V), χ x
  have he : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → Nonempty V' → ∀ m,
      IsRationalUnit V' ((e V * (e V')⁻¹) m) := by
    intro V' V h hV hne m
    have hsub : (Finset.univ.filter fun x : s ↦ x.1 ∈ V') ⊆
        Finset.univ.filter fun x : s ↦ x.1 ∈ V := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h hx
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, ← div_eq_mul_inv, MonoidHom.finsetProd_apply,
      MonoidHom.finsetProd_apply, ← Finset.prod_sdiff_eq_div hsub, isRationalUnit_iff_mem_range]
    refine Subgroup.prod_mem _ fun x hx ↦ Subgroup.zpow_mem _ (isRationalUnit_iff_mem_range.1 ?_) _
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain hVU | ⟨y, hy⟩ := hV
    · exact absurd x.2 ((hU x.1).1 (hVU hx.1))
    obtain rfl := hW x y (hy hx.1)
    exact hunit x V' (h.trans (hy.trans inf_le_left)) hx.2
  let c : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ scheme k M) :=
    fun {V' V} h hV ↦ if hne : Nonempty V' then
      (exists_genericChar_eq (M := M) V' _ (he h hV hne)).choose else 1
  have hc : ∀ {V' V : X.left.Opens} (h : V' ≤ V) (hV : S V) [Nonempty V'],
      genericChar V' (c h hV) = e V * (e V')⁻¹ := by
    intro V' V h hV hne
    simp only [c, dif_pos hne]
    exact (exists_genericChar_eq (M := M) V' _ (he h hV hne)).choose_spec
  have hcc : ∀ {V'' V' V : X.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV) := by
    intro V'' V' V h' h hV
    by_cases hne : Nonempty V''
    · have : Nonempty V' := hne.map fun z ↦ ⟨z.1, h' z.2⟩
      refine genericChar_injective V'' ?_
      rw [map_mul, genericChar_comp _ (openIncl_ι h'), hc (h'.trans h) hV, hc h hV,
        hc h' (hS _ _ h hV)]
      exact MonoidHom.ext fun m ↦ by simp [mul_assoc]
    · have : IsEmpty (openOver V'').left := ⟨fun z ↦ hne ⟨z⟩⟩
      exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, σ, hσ, hσc⟩ :=
    exists_torsor_of_cocycle S hS hcov c hcc
  refine ⟨P, π, inst, hP, hflat, hsurj, hlfp, σ (.inl le_rfl), hσ _, fun x hx _ ↦ ?_⟩
  have hV : S (W ⟨x, hx⟩) := .inr ⟨_, le_rfl⟩
  have : Nonempty (W ⟨x, hx⟩) := ⟨⟨x, hxW ⟨x, hx⟩⟩⟩
  have := nonempty_inf (W ⟨x, hx⟩) U
  have step : ∀ {V' V : X.left.Opens} [Nonempty V'] [Nonempty V] (h : V' ≤ V) (hV : S V)
      (hσV : σ hV ≫ π = openι V) (hσV' : σ (hS _ _ h hV) ≫ π = openι V'),
      ratTranslation hP hσV hσV' = e V * (e V')⁻¹ := by
    intro V' V _ _ h hV hσV hσV'
    have hid : openIncl (le_refl V') = 𝟙 (openOver V') :=
      openι_cancel (by rw [openIncl_ι, Category.id_comp])
    rw [← hc h hV]
    refine ratTranslation_eq hP hσV hσV' h le_rfl _ ?_
    rw [hσc, hid, Category.id_comp]
  refine AddMonoidHom.toMultiplicative.injective ?_
  rw [← torsorOrder_eq hP _ (hσ hV) (hxW ⟨x, hx⟩),
    ← ratTranslation_mul hP (hσ hV) (hσ (hS _ _ (inf_le_left : W ⟨x, hx⟩ ⊓ U ≤ _) hV)) (hσ _),
    ← ratTranslation_inv hP (hσ (Or.inl le_rfl : S U)),
    step inf_le_left hV, step inf_le_right (Or.inl le_rfl : S U)]
  have e₁ : e U = 1 := Finset.prod_eq_one fun y hy ↦
    absurd y.2 ((hU y.1).1 (Finset.mem_filter.1 hy).2)
  have e₂ : e (W ⟨x, hx⟩) = χ ⟨x, hx⟩ := by
    refine Finset.prod_eq_single_of_mem _ (by simp [hxW ⟨x, hx⟩]) fun y hy hne ↦ ?_
    exact absurd (hW y _ (Finset.mem_filter.1 hy).2) hne
  rw [e₁, e₂]
  refine MonoidHom.ext fun m ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
    one_mul, inv_inv, inv_mul_cancel_right, χ, zpowersHom_apply, map_zpow]
  rw [show pointOrder x (f ⟨x, hx⟩) = Multiplicative.ofAdd 1 from hf ⟨x, hx⟩, ← ofAdd_zsmul,
    smul_eq_mul, mul_one]
  rfl

end AlgebraicGeometry.SplitTorus
