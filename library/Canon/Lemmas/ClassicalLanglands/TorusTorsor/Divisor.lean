import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Frames
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.LocallyTrivial
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.RationalTranslation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The divisor of a torus torsor with a section on an open subset

At a point of an integral scheme whose local ring is a discrete valuation ring, a torsor of a
split torus with a section `β` on a non-empty open subset has an order: a linear form on the
characters, the order of the rational translation from any section near the point to `β`.  When
the points outside the open subset all have such local rings, the torsor with its section is
determined by these orders, up to a unique isomorphism.

## Main results

* `AlgebraicGeometry.SplitTorus.torsorOrder`: the order at a point.
* `AlgebraicGeometry.SplitTorus.torsorOrder_eq`: it can be computed from any section there.
* `AlgebraicGeometry.SplitTorus.exists_iso_of_torsorOrder_eq`: orders determine the torsor.
* `AlgebraicGeometry.SplitTorus.hom_ext_of_section`: the isomorphism is unique.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

section Units

variable {X : Scheme.{u}} [IsIntegral X]

/-- The units on a non-empty open subset are the image of the units of its sections. -/
theorem isRationalUnit_iff_mem_range {V : X.Opens} [hV : Nonempty V] {f : X.functionFieldˣ} :
    IsRationalUnit V f ↔ f ∈ (Units.map (X.germToFunctionField V).hom.toMonoidHom).range :=
  ⟨fun h ↦ (@h hV).imp fun _ hu ↦ Units.ext hu, fun ⟨u, hu⟩ ↦ ⟨u, congrArg Units.val hu⟩⟩

/-- Units stay units on smaller open subsets. -/
theorem IsRationalUnit.mono {V W : X.Opens} (h : W ≤ V) {f : X.functionFieldˣ}
    (hf : IsRationalUnit V f) : IsRationalUnit W f := @fun hW ↦ by
  have : Nonempty V := hW.map fun w ↦ ⟨w.1, h w.2⟩
  obtain ⟨u, hu⟩ := hf
  refine ⟨Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom u, ?_⟩
  exact (germToFunctionField_res h (u : Γ(X, V))).trans hu

/-- Rational functions of order zero at a point, for a finitely generated group of them, are
units near it. -/
theorem exists_forall_isRationalUnit {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] {x : X}
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (χ : Multiplicative A →* X.functionFieldˣ)
    (h : (pointOrder x).comp χ = 1) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ m, IsRationalUnit W (χ m) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  choose O hxO hO using fun a : A ↦
    exists_isRationalUnit_of_pointOrder_eq_one (DFunLike.congr_fun h (Multiplicative.ofAdd a))
  let W : X.Opens := s.inf O
  have hxW : x ∈ W := Finset.inf_induction (p := fun V : X.Opens ↦ x ∈ V)
    (show x ∈ (⊤ : X.Opens) from trivial) (fun _ h₁ _ h₂ ↦ ⟨h₁, h₂⟩) fun a _ ↦ hxO a
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  refine ⟨W, hxW, fun m ↦ isRationalUnit_iff_mem_range.2 ?_⟩
  let G := ((Units.map (X.germToFunctionField W).hom.toMonoidHom).range.comap χ).toAddSubgroup'
  have : (s : Set A) ⊆ G := fun a ha ↦
    isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono (Finset.inf_le ha) (@hO a))
  exact (Submodule.span_le (p := G.toIntSubmodule)).2 this
    (hs.symm ▸ Submodule.mem_top : Multiplicative.toAdd m ∈ Submodule.span ℤ (s : Set A))

end Units

namespace SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {P P' X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
  [RightActObj (scheme k M) P] [RightActObj (scheme k M) P'] {π : P ⟶ X} {π' : P' ⟶ X}
  (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
  {U V V' : X.left.Opens} [Nonempty U] [Nonempty V] [Nonempty V']
  {β : openOver U ⟶ P} (hβ : β ≫ π = openι U)

/-- Rational translations to `β` from sections near a point have one order there. -/
theorem pointOrder_comp_ratTranslation_eq {σ : openOver V ⟶ P} {σ' : openOver V' ⟶ P}
    (hσ : σ ≫ π = openι V) (hσ' : σ' ≫ π = openι V') {x : X.left}
    [IsDiscreteValuationRing (X.left.presheaf.stalk x)] (hx : x ∈ V) (hx' : x ∈ V') :
    (pointOrder x).comp (ratTranslation hP hσ hβ) =
      (pointOrder x).comp (ratTranslation hP hσ' hβ) := by
  rw [← ratTranslation_mul hP hσ hσ' hβ, MonoidHom.comp_mul]
  convert one_mul _
  exact MonoidHom.ext fun m ↦ pointOrder_eq_one_of_isRationalUnit (V := V ⊓ V') ⟨hx, hx'⟩
    (isRationalUnit_ratTranslation hP hσ hσ' m)

variable [Module.Free ℤ M] [IsLocallyNoetherian X.left] [Flat π.left] [Surjective π.left]
  [LocallyOfFinitePresentation π.left] (x : X.left)
  [IsDiscreteValuationRing (X.left.presheaf.stalk x)]

/-- **The order at a point** of a torsor with a section `β` on an open subset: on a character,
the order there of the rational translation from a section near the point to `β`. -/
def torsorOrder : M →+ ℤ :=
  let h := exists_section_nhds π hP x
  haveI : Nonempty h.choose := ⟨⟨x, h.choose_spec.choose⟩⟩
  AddMonoidHom.toMultiplicative.symm
    ((pointOrder x).comp (ratTranslation hP h.choose_spec.choose_spec.choose_spec hβ))

variable {x}

/-- The order at a point can be computed from any section near it. -/
theorem torsorOrder_eq {σ : openOver V ⟶ P} (hσ : σ ≫ π = openι V) (hx : x ∈ V) :
    (pointOrder x).comp (ratTranslation hP hσ hβ) =
      AddMonoidHom.toMultiplicative (torsorOrder hP hβ x) := by
  have h := exists_section_nhds π hP x
  have : Nonempty h.choose := ⟨⟨x, h.choose_spec.choose⟩⟩
  rw [torsorOrder, Equiv.apply_symm_apply]
  exact pointOrder_comp_ratTranslation_eq hP hβ hσ _ hx h.choose_spec.choose

/-- The order vanishes where the section is defined. -/
theorem torsorOrder_eq_zero (hx : x ∈ U) : torsorOrder hP hβ x = 0 := by
  refine AddMonoidHom.toMultiplicative.injective ?_
  rw [← torsorOrder_eq hP hβ hβ hx, ratTranslation_self]
  exact MonoidHom.comp_one _

variable [Flat π'.left] [Surjective π'.left] [LocallyOfFinitePresentation π'.left]
  (hP' : IsPullback (RightActObj.act (M := scheme k M) (X := P')) (fst P' (scheme k M)) π' π')
  {β' : openOver U ⟶ P'} (hβ' : β' ≫ π' = openι U)

/-- The order is invariant under equivariant morphisms matching the sections. -/
theorem torsorOrder_map (f : P ⟶ P')
    (hf : RightActObj.act ≫ f = lift (fst P (scheme k M) ≫ f) (snd P _) ≫ RightActObj.act)
    (hfπ : f ≫ π' = π) (e : β ≫ f = β') :
    torsorOrder hP' hβ' x = torsorOrder hP hβ x := by
  obtain ⟨V, hx, σ, hσ⟩ := exists_section_nhds π hP x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  refine AddMonoidHom.toMultiplicative.injective ?_
  have hσf : (σ ≫ f) ≫ π' = openι V := by rw [Category.assoc, hfπ, hσ]
  rw [← torsorOrder_eq hP hβ hσ hx, ← torsorOrder_eq hP' hβ' hσf hx,
    ratTranslation_map hP hσ hβ hP' f hf hσf hβ' rfl e]

omit x [IsDiscreteValuationRing (X.left.presheaf.stalk x)]
  [Flat π'.left] [Surjective π'.left] [LocallyOfFinitePresentation π'.left] in
include hP hP' hβ hβ' in
/-- Equivariant morphisms of torsors that agree with the sections on the open subset are equal. -/
theorem hom_ext_of_section {f f' : P ⟶ P'}
    (hf : RightActObj.act ≫ f = lift (fst P (scheme k M) ≫ f) (snd P _) ≫ RightActObj.act)
    (hf' : RightActObj.act ≫ f' = lift (fst P (scheme k M) ≫ f') (snd P _) ≫ RightActObj.act)
    (hfπ : f ≫ π' = π) (hf'π : f' ≫ π' = π) (e : β ≫ f = β') (e' : β ≫ f' = β') : f = f' := by
  choose V hV σ hσ using exists_section_nhds π hP
  have hcov : IsOpenCover V := eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hV y⟩
  refine hom_ext_of_frames hP hcov hσ hf hf' fun y ↦ ?_
  have : Nonempty (V y) := ⟨⟨y, hV y⟩⟩
  have h₁ : (σ y ≫ f) ≫ π' = openι (V y) := by rw [Category.assoc, hfπ, hσ]
  have h₂ : (σ y ≫ f') ≫ π' = openι (V y) := by rw [Category.assoc, hf'π, hσ]
  obtain ⟨g, hg, hgc⟩ := exists_ratTranslation_eq hP' h₁ h₂ le_rfl le_rfl
  have hone : ratTranslation hP' h₁ h₂ = 1 := by
    rw [← ratTranslation_mul hP' h₁ hβ' h₂, ratTranslation_map hP (hσ y) hβ hP' f hf h₁ hβ' rfl e,
      ratTranslation_map hP hβ (hσ y) hP' f' hf' hβ' h₂ e' rfl,
      ratTranslation_mul hP (hσ y) hβ (hσ y), ratTranslation_self]
  have : g = 1 := genericChar_injective _ (by rw [hgc, hone, map_one])
  rw [this, RightActObj.act_one] at hg
  have hid : openIncl (le_refl (V y)) = 𝟙 (openOver (V y)) :=
    openι_cancel (by rw [openIncl_ι, Category.id_comp])
  simpa [hid] using hg

omit x [IsDiscreteValuationRing (X.left.presheaf.stalk x)] in
include hP hP' hβ hβ' in
/-- **The orders determine the torsor**: two torsors with sections on the same open subset and
equal orders at the points outside it are isomorphic by an isomorphism matching the sections. -/
theorem exists_iso_of_torsorOrder_eq [Module.Finite ℤ M]
    (hdvr : ∀ y ∉ U, IsDiscreteValuationRing (X.left.presheaf.stalk y))
    (h : ∀ y ∉ U, ∀ [IsDiscreteValuationRing (X.left.presheaf.stalk y)],
      torsorOrder hP hβ y = torsorOrder hP' hβ' y) :
    ∃ e : P ≅ P', e.hom ≫ π' = π ∧
      RightActObj.act ≫ e.hom = lift (fst P (scheme k M) ≫ e.hom) (snd P _) ≫ RightActObj.act ∧
      β ≫ e.hom = β' := by
  have key : ∀ y : {y : X.left // y ∉ U}, ∃ (W : X.left.Opens) (hW : Nonempty W)
      (σ : openOver W ⟶ P) (σ' : openOver W ⟶ P') (hσ : σ ≫ π = openι W)
      (hσ' : σ' ≫ π' = openι W), y.1 ∈ W ∧
        ratTranslation hP hσ hβ = ratTranslation hP' hσ' hβ' := by
    rintro ⟨y, hy⟩
    have := hdvr y hy
    obtain ⟨A, hyA, σ, hσ⟩ := exists_section_nhds π hP y
    obtain ⟨A', hyA', σ', hσ'⟩ := exists_section_nhds π' hP' y
    have : Nonempty A := ⟨⟨y, hyA⟩⟩
    have : Nonempty A' := ⟨⟨y, hyA'⟩⟩
    let χ := ratTranslation hP' hσ' hβ' * (ratTranslation hP hσ hβ)⁻¹
    have hχ : (pointOrder y).comp χ = 1 := by
      refine MonoidHom.ext fun m ↦ ?_
      have e₁ := DFunLike.congr_fun (torsorOrder_eq hP hβ hσ hyA) m
      have e₂ := DFunLike.congr_fun (torsorOrder_eq hP' hβ' hσ' hyA') m
      rw [← h y hy] at e₂
      rw [← e₁] at e₂
      rw [MonoidHom.comp_apply] at e₂
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, e₂,
        MonoidHom.comp_apply, mul_inv_cancel, MonoidHom.one_apply]
    obtain ⟨O, hyO, hO⟩ := exists_forall_isRationalUnit χ hχ
    let W : X.left.Opens := O ⊓ (A ⊓ A')
    have : Nonempty W := ⟨⟨y, hyO, hyA, hyA'⟩⟩
    obtain ⟨g, hg⟩ := exists_genericChar_eq (M := M) W χ
      fun m ↦ IsRationalUnit.mono inf_le_left (@hO m)
    let τ := openIncl (inf_le_right.trans inf_le_left : W ≤ A) ≫ σ
    let τ₀ := openIncl (inf_le_right.trans inf_le_right : W ≤ A') ≫ σ'
    have hτ : τ ≫ π = openι W := by rw [Category.assoc, hσ, openIncl_ι]
    have hτ₀ : τ₀ ≫ π' = openι W := by rw [Category.assoc, hσ', openIncl_ι]
    have hτ' : (lift τ₀ g ≫ RightActObj.act) ≫ π' = openι W := by
      rw [Category.assoc, hP'.w, lift_fst_assoc, hτ₀]
    have r₁ : ratTranslation hP hτ hσ = 1 := by
      rw [ratTranslation_eq hP hτ hσ le_rfl (inf_le_right.trans inf_le_left) 1, map_one]
      rw [RightActObj.act_one, ← Category.assoc, openIncl_comp]
    have r₂ : ratTranslation hP' hτ₀ hσ' = 1 := by
      rw [ratTranslation_eq hP' hτ₀ hσ' le_rfl (inf_le_right.trans inf_le_right) 1, map_one]
      rw [RightActObj.act_one, ← Category.assoc, openIncl_comp]
    refine ⟨W, inferInstance, τ, _, hτ, hτ', ⟨hyO, hyA, hyA'⟩, ?_⟩
    rw [← ratTranslation_mul hP' hτ' hτ₀ hβ', ← ratTranslation_inv hP' hτ₀ hτ',
      ratTranslation_act hP' hτ₀ g hτ', hg, ← ratTranslation_mul hP' hτ₀ hσ' hβ', r₂,
      ← ratTranslation_mul hP hτ hσ hβ, r₁]
    refine MonoidHom.ext fun m ↦ ?_
    simp [χ, mul_comm, mul_left_comm]
  choose W hW σ σ' hσ hσ' hmem hr using key
  let I := Option {y : X.left // y ∉ U}
  let A : I → X.left.Opens := fun i ↦ i.elim U W
  have hA : ∀ i, Nonempty (A i) := fun i ↦ by cases i; exacts [‹Nonempty U›, hW _]
  let s : ∀ i, openOver (A i) ⟶ P := fun | none => β | some y => σ y
  let s' : ∀ i, openOver (A i) ⟶ P' := fun | none => β' | some y => σ' y
  have hs : ∀ i, s i ≫ π = openι (A i) := fun | none => hβ | some y => hσ y
  have hs' : ∀ i, s' i ≫ π' = openι (A i) := fun | none => hβ' | some y => hσ' y
  have hall : ∀ i, ratTranslation hP (hs i) hβ = ratTranslation hP' (hs' i) hβ' := fun
    | none => (ratTranslation_self hP hβ).trans (ratTranslation_self hP' hβ').symm
    | some y => hr y
  have hcov : IsOpenCover A := eq_top_iff.2 fun y _ ↦ by
    by_cases hy : y ∈ U
    · exact Opens.mem_iSup.2 ⟨none, hy⟩
    · exact Opens.mem_iSup.2 ⟨some ⟨y, hy⟩, hmem _⟩
  have hagree : FramesAgree (G := scheme k M) s s' := by
    intro i j Z a b hab g hg
    have := hA i
    have := hA j
    have := nonempty_inf (A i) (A j)
    obtain ⟨c, hc, hcg⟩ := exists_ratTranslation_eq hP (hs i) (hs j)
      (inf_le_left : A i ⊓ A j ≤ A i) inf_le_right
    obtain ⟨c', hc', hcg'⟩ := exists_ratTranslation_eq hP' (hs' i) (hs' j)
      (inf_le_left : A i ⊓ A j ≤ A i) inf_le_right
    have hcc : c = c' := genericChar_injective _ (by
      rw [hcg, hcg', ← ratTranslation_mul hP (hs i) hβ (hs j),
        ← ratTranslation_mul hP' (hs' i) hβ' (hs' j), hall i, ← ratTranslation_inv hP (hs j) hβ,
        hall j, ratTranslation_inv hP' (hs' j) hβ'])
    obtain ⟨q, hq, -⟩ := openOver_lift (A i ⊓ A j) (a ≫ openι (A i)) (by
      rintro _ ⟨z, rfl⟩
      exact ⟨(a.left z).2, hab ▸ (b.left z).2⟩)
    have ha : q ≫ openIncl inf_le_left = a := openι_cancel (by rw [Category.assoc, openIncl_ι, hq])
    have hb : q ≫ openIncl inf_le_right = b :=
      openι_cancel (by rw [Category.assoc, openIncl_ι, hq, hab])
    have hgq : g = q ≫ c := by
      refine (RightActObj.existsUnique_translation hP (a ≫ s i) (b ≫ s j) ?_).unique hg ?_
      · rw [Category.assoc, hs, Category.assoc, hs, hab]
      · have := congrArg (q ≫ ·) hc
        simpa [comp_lift_assoc, reassoc_of% ha, reassoc_of% hb] using this
    have := congrArg (q ≫ ·) hc'
    rw [hgq, hcc]
    simpa [comp_lift_assoc, reassoc_of% ha, reassoc_of% hb] using this
  obtain ⟨e, he, hact, hes⟩ := exists_iso_of_frames hP hP' hcov hs hs' hagree
  exact ⟨e, he, hact, hes none⟩

end SplitTorus

end AlgebraicGeometry
