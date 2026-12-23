/-
Flat lifts from retractions of the first maps of presentations.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Thickening

/-!
# Flat lifts from retractions

If the first map `T N ⟶ red K` of a flat presentation `0 → K → W → i N → 0` has a retraction, the
quotient of `W` by the part of `K` that the retraction kills is a flat object with special fibre
`N`.

## Main results

* `CategoryTheory.SquareZeroThickening.Presentation.exists_flatLift_of_retraction`
-/

universe v v' u u'

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  (𝔗 : SquareZeroThickening B B')

/-- A flat lift of an object of the special fibre. -/
def HasFlatLift (N : B) : Prop :=
  ∃ (X : B') (π : X ⟶ 𝔗.i.obj N) (h : 𝔗.ε.app X ≫ π = 0),
    Epi π ∧ (ShortComplex.mk _ π h).Exact ∧ 𝔗.IsFlat X

variable {𝔗}

/-- Having a flat lift is invariant under isomorphism. -/
theorem HasFlatLift.of_iso {N N' : B} (hN : 𝔗.HasFlatLift N) (e : N ≅ N') : 𝔗.HasFlatLift N' := by
  obtain ⟨X, π, h, hπ, hex, hX⟩ := hN
  have h' : 𝔗.ε.app X ≫ π ≫ 𝔗.i.map e.hom = 0 := by rw [reassoc_of% h, zero_comp]
  let φ : ShortComplex.mk _ π h ≅ ShortComplex.mk _ (π ≫ 𝔗.i.map e.hom) h' :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (𝔗.i.mapIso e) (by simp) (by simp)
  exact ⟨X, _, h', epi_comp _ _, (ShortComplex.exact_iff_of_iso φ).1 hex, hX⟩

variable {N : B} (P : 𝔗.Presentation N)

/-- **A retraction of the first map of a presentation gives a flat lift.** -/
theorem Presentation.exists_flatLift_of_retraction (r : 𝔗.red.obj P.K ⟶ 𝔗.T.obj N)
    (hr : P.left ≫ r = 𝟙 _) : 𝔗.HasFlatLift N := by
  let a : P.K ⟶ 𝔗.i.obj (𝔗.T.obj N) := 𝔗.unit.app P.K ≫ 𝔗.i.map r
  have ha : P.actK ≫ a = 𝔗.T'.map P.π ≫ 𝔗.twistIso.hom.app N := by
    show P.actK ≫ 𝔗.unit.app P.K ≫ 𝔗.i.map r = _
    rw [← P.map_π_left'_assoc, ← Iso.hom_inv_id_app_assoc 𝔗.twistIso N P.left', ← P.map_left,
      assoc, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
    exact congrArg (𝔗.T'.map P.π ≫ ·) (comp_id _)
  have : Mono (kernel.ι a ≫ P.ι) := mono_comp _ _
  let q := cokernel.π (kernel.ι a ≫ P.ι)
  let π : cokernel (kernel.ι a ≫ P.ι) ⟶ 𝔗.i.obj N :=
    cokernel.desc _ P.π (by rw [assoc, P.zero, comp_zero])
  have hq : q ≫ π = P.π := cokernel.π_desc _ _ _
  have hε : ∀ {A : B'} (y : A ⟶ 𝔗.T'.obj P.W),
      y ≫ 𝔗.T'.map q ≫ 𝔗.ε.app _ = y ≫ 𝔗.ε.app P.W ≫ q := fun y =>
    congrArg (y ≫ ·) (𝔗.ε.naturality q)
  have hqex := ShortComplex.exact_cokernel (kernel.ι a ≫ P.ι)
  have h : 𝔗.ε.app _ ≫ π = 0 := by
    rw [← cancel_epi (𝔗.T'.map q), comp_zero]
    exact ((assoc _ _ _).symm.trans (congrArg (· ≫ π) (𝔗.ε.naturality q))).trans
      ((assoc _ _ _).trans ((congrArg (𝔗.ε.app P.W ≫ ·) hq).trans P.ε_comp_π))
  have hπ : Epi π := by
    have : Epi (q ≫ π) := by rw [hq]; infer_instance
    exact epi_of_epi q π
  have hex : (ShortComplex.mk _ π h).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A (x : A ⟶ cokernel (kernel.ι a ≫ P.ι)) (hx : x ≫ π = 0)
    obtain ⟨A₁, p₁, _, w, hw⟩ := surjective_up_to_refinements_of_epi q x
    have hw' : w ≫ P.π = 0 := by rw [← hq, ← reassoc_of% hw, hx, comp_zero]
    obtain ⟨A₂, p₂, _, k, hk⟩ := P.shortExact.exact.exact_up_to_refinements w hw'
    obtain ⟨A₃, p₃, _, z, hz⟩ := surjective_up_to_refinements_of_epi
      (𝔗.T'.map P.π ≫ 𝔗.twistIso.hom.app N) (k ≫ a)
    refine ⟨A₃, p₃ ≫ p₂ ≫ p₁, inferInstance, z ≫ 𝔗.T'.map q, ?_⟩
    show (p₃ ≫ p₂ ≫ p₁) ≫ x = (z ≫ 𝔗.T'.map q) ≫ 𝔗.ε.app _
    obtain ⟨u, hu⟩ := kernel.lift' a (p₃ ≫ k - z ≫ P.actK) (by
      rw [Preadditive.sub_comp, assoc, assoc, ha, ← hz, sub_self])
    have hu' : (p₃ ≫ k - z ≫ P.actK) ≫ P.ι ≫ q = 0 := by
      rw [← hu, assoc]
      refine (congrArg (u ≫ ·) ((assoc _ _ _).symm.trans (cokernel.condition _))).trans comp_zero
    rw [Preadditive.sub_comp, sub_eq_zero, assoc, assoc, P.actK_ι_assoc] at hu'
    rw [assoc, assoc, assoc, hw, reassoc_of% hk, hu', hε]
  refine ⟨_, π, h, hπ, hex, fun A z hz => ?_⟩
  obtain ⟨A₁, p₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (𝔗.T'.map q) z
  have hy' : (y ≫ 𝔗.ε.app P.W) ≫ q = 0 := by
    rw [assoc]
    refine (hε y).symm.trans ?_
    rw [← reassoc_of% hy, hz, comp_zero]
  obtain ⟨A₂, p₂, _, u, hu⟩ := hqex.exact_up_to_refinements (y ≫ 𝔗.ε.app P.W) hy'
  have hu' : p₂ ≫ y ≫ P.actK = u ≫ kernel.ι a := by
    rw [← cancel_mono P.ι]
    simpa using hu
  have hyπ : p₂ ≫ y ≫ 𝔗.T'.map P.π = 0 := by
    rw [← cancel_mono (𝔗.twistIso.hom.app N), assoc, assoc, ← ha, reassoc_of% hu',
      kernel.condition, comp_zero, zero_comp]
  obtain ⟨f, hf⟩ : ∃ f, π ≫ f = 𝔗.unit.app _ :=
    ⟨hex.desc _ (𝔗.zero _), hex.g_desc _ _⟩
  rw [← cancel_epi p₁, ← cancel_epi p₂, comp_zero, comp_zero, ← assoc p₁, hy, assoc,
    ← Functor.map_comp]
  refine (congrArg (fun t => p₂ ≫ y ≫ 𝔗.T'.map (q ≫ t)) hf.symm).trans ?_
  rw [reassoc_of% hq, Functor.map_comp, reassoc_of% hyπ, zero_comp]

end CategoryTheory.SquareZeroThickening

end
