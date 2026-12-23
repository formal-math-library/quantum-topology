import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RingHom.Flat

/-!
# Powers of the plane and the subspaces where some second coordinates vanish

For finite subsets `B ⊆ A` of a set, `planes A B` is the ring of functions on the points of the
`A`-th power of the plane whose second coordinates vanish outside `B`: the polynomials with integral
coefficients in the first coordinates at the elements of `A` and the second coordinates at those of
`B`.  For `A ⊆ A'` the ring `planes A' A` is that of a correspondence between the two powers of the
plane, and these are composed by fibre products.

## Main results

* `ComplementaryLemmas.PlaneCorrespondence.isPushout_restrict`: the composition of correspondences.
* `ComplementaryLemmas.PlaneCorrespondence.isLimitRestrict`: the spaces of disjoint configurations are
  products.
* `ComplementaryLemmas.PlaneCorrespondence.flat_restrict`: projections that forget coordinates are flat.
-/

open CategoryTheory Limits MvPolynomial

universe u

namespace ComplementaryLemmas.PlaneCorrespondence

variable {P : Type u}

/-- The polynomials in first coordinates at the elements of `A` and second coordinates at those of
`B`. -/
noncomputable abbrev planes (A B : Finset P) : CommRingCat.{u} :=
  .of (MvPolynomial (A ⊕ B) ℤ)

/-- The map of rings with the given values at the coordinates. -/
noncomputable def desc {A B : Finset P} {D : CommRingCat.{u}} (a : A ⊕ B → D) : planes A B ⟶ D :=
  CommRingCat.ofHom (eval₂Hom (Int.castRingHom D) a)

@[simp]
theorem desc_X {A B : Finset P} {D : CommRingCat.{u}} (a : A ⊕ B → D) (i : A ⊕ B) :
    (desc a).hom (X i) = a i :=
  eval₂_X _ _ i

/-- Maps are determined by their values at the coordinates. -/
theorem hom_ext {A B : Finset P} {D : CommRingCat.{u}} {f g : planes A B ⟶ D}
    (h : ∀ p, f.hom (X (.inl p)) = g.hom (X (.inl p)))
    (h' : ∀ p, f.hom (X (.inr p)) = g.hom (X (.inr p))) : f = g := by
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) ?_)
  rintro (p | p)
  exacts [h p, h' p]

variable [DecidableEq P]

/-- The map that keeps the common coordinates and sends the others to zero. -/
noncomputable def restrict (A B A' B' : Finset P) : planes A B ⟶ planes A' B' :=
  desc (Sum.elim (fun p => if h : p.1 ∈ A' then X (.inl ⟨p, h⟩) else 0)
    fun p => if h : p.1 ∈ B' then X (.inr ⟨p, h⟩) else 0)

variable {A B A' B' A'' B'' : Finset P}

theorem restrict_inl (p : A) : (restrict A B A' B').hom (X (.inl p)) =
    if h : p.1 ∈ A' then X (.inl ⟨p, h⟩) else 0 :=
  desc_X _ _

theorem restrict_inr (p : B) : (restrict A B A' B').hom (X (.inr p)) =
    if h : p.1 ∈ B' then X (.inr ⟨p, h⟩) else 0 :=
  desc_X _ _

/-- The maps compose, as long as no coordinate is lost on the way. -/
theorem restrict_comp (h : ∀ p ∈ A, p ∈ A'' → p ∈ A') (h' : ∀ p ∈ B, p ∈ B'' → p ∈ B') :
    restrict A B A' B' ≫ restrict A' B' A'' B'' = restrict A B A'' B'' := by
  refine hom_ext (fun p => ?_) fun p => ?_
  · rw [CommRingCat.comp_apply, restrict_inl, restrict_inl]
    by_cases h1 : p.1 ∈ A''
    · rw [dif_pos (h p p.2 h1), restrict_inl]
    · rw [dif_neg h1]
      split_ifs
      · rw [restrict_inl, dif_neg h1]
      · exact map_zero _
  · rw [CommRingCat.comp_apply, restrict_inr, restrict_inr]
    by_cases h1 : p.1 ∈ B''
    · rw [dif_pos (h' p p.2 h1), restrict_inr]
    · rw [dif_neg h1]
      split_ifs
      · rw [restrict_inr, dif_neg h1]
      · exact map_zero _

/-- Nothing changes if the coordinates stay. -/
theorem restrict_self : restrict A B A B = 𝟙 _ :=
  hom_ext (fun p => (restrict_inl p).trans (dif_pos p.2)) fun p =>
    (restrict_inr p).trans (dif_pos p.2)

/-- **Composition:** for `A ⊆ A' ⊆ A''` the correspondence from `A` to `A''` is the fibre product of
those from `A` to `A'` and from `A'` to `A''` over the power of the plane at `A'`. -/
theorem isPushout_restrict (A : Finset P) (h' : A' ⊆ A'') :
    IsPushout (restrict A' A' A' A) (restrict A' A' A'' A') (restrict A' A A'' A)
      (restrict A'' A' A'' A) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => desc (Sum.elim (fun p => s.inr.hom (X (.inl p))) fun p => s.inl.hom (X (.inr p))))
    (fun s => hom_ext (fun p => ?_) fun p => ?_) (fun s => hom_ext (fun p => ?_) fun p => ?_)
    fun s m h1 h2 => hom_ext (fun p => ?_) fun p => ?_⟩⟩
  · rw [restrict_comp (fun _ h _ => h) fun _ _ h => h,
      restrict_comp (fun _ _ h => h) fun _ h _ => h]
  · have h3 := ConcreteCategory.congr_hom s.condition (X (.inl p))
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, restrict_inl, restrict_inl, dif_pos p.2,
      dif_pos (h' p.2)] at h3
    rw [CommRingCat.comp_apply, restrict_inl, dif_pos (h' p.2), desc_X]
    exact h3.symm
  · rw [CommRingCat.comp_apply, restrict_inr, dif_pos p.2, desc_X]
    rfl
  · rw [CommRingCat.comp_apply, restrict_inl, dif_pos p.2, desc_X]
    rfl
  · have h3 := ConcreteCategory.congr_hom s.condition (X (.inr p))
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, restrict_inr, restrict_inr, dif_pos p.2]
      at h3
    rw [CommRingCat.comp_apply, restrict_inr, ← h3]
    split_ifs
    · exact desc_X _ _
    · exact (map_zero _).trans (map_zero _).symm
  · have h3 := ConcreteCategory.congr_hom h2 (X (.inl p))
    rw [CommRingCat.comp_apply, restrict_inl, dif_pos p.2] at h3
    rw [desc_X]
    exact h3
  · have h3 := ConcreteCategory.congr_hom h1 (X (.inr p))
    rw [CommRingCat.comp_apply, restrict_inr, dif_pos p.2] at h3
    rw [desc_X]
    exact h3

section Products

variable {D : CommRingCat.{u}}

/-- A map on the functions of a union from maps on the functions of the two parts. -/
noncomputable def glue (f : planes A B ⟶ D) (g : planes A' B' ⟶ D) :
    planes (A ∪ A') (B ∪ B') ⟶ D :=
  desc (Sum.elim
    (fun p => if h : p.1 ∈ A then f.hom (X (.inl ⟨p, h⟩)) else
      g.hom (X (.inl ⟨p, (Finset.mem_union.1 p.2).resolve_left h⟩)))
    fun p => if h : p.1 ∈ B then f.hom (X (.inr ⟨p, h⟩)) else
      g.hom (X (.inr ⟨p, (Finset.mem_union.1 p.2).resolve_left h⟩)))

variable (f : planes A B ⟶ D) (g : planes A' B' ⟶ D)

theorem restrict_glue_left : restrict A B (A ∪ A') (B ∪ B') ≫ glue f g = f := by
  refine hom_ext (fun p => ?_) fun p => ?_
  · rw [CommRingCat.comp_apply, restrict_inl, dif_pos (Finset.mem_union_left _ p.2), glue, desc_X]
    exact dif_pos p.2
  · rw [CommRingCat.comp_apply, restrict_inr, dif_pos (Finset.mem_union_left _ p.2), glue, desc_X]
    exact dif_pos p.2

theorem restrict_glue_right (hA : Disjoint A A') (hB : Disjoint B B') :
    restrict A' B' (A ∪ A') (B ∪ B') ≫ glue f g = g := by
  refine hom_ext (fun p => ?_) fun p => ?_
  · rw [CommRingCat.comp_apply, restrict_inl, dif_pos (Finset.mem_union_right _ p.2), glue, desc_X]
    exact dif_neg (Finset.disjoint_right.1 hA p.2)
  · rw [CommRingCat.comp_apply, restrict_inr, dif_pos (Finset.mem_union_right _ p.2), glue, desc_X]
    exact dif_neg (Finset.disjoint_right.1 hB p.2)

theorem eq_glue (m : planes (A ∪ A') (B ∪ B') ⟶ D) :
    m = glue (restrict A B (A ∪ A') (B ∪ B') ≫ m) (restrict A' B' (A ∪ A') (B ∪ B') ≫ m) := by
  refine hom_ext (fun p => ?_) fun p => ?_
  · rw [glue, desc_X, Sum.elim_inl]
    split_ifs <;> rw [CommRingCat.hom_comp, RingHom.comp_apply, restrict_inl, dif_pos p.2]
  · rw [glue, desc_X, Sum.elim_inr]
    split_ifs <;> rw [CommRingCat.hom_comp, RingHom.comp_apply, restrict_inr, dif_pos p.2]

/-- **Products:** for disjoint configurations the projections exhibit the correspondence between the
unions as the product of the correspondences. -/
noncomputable def isLimitRestrict (hA : Disjoint A A') (hB : Disjoint B B') :
    IsLimit (BinaryFan.mk (restrict A B (A ∪ A') (B ∪ B')).op
      (restrict A' B' (A ∪ A') (B ∪ B')).op) :=
  BinaryFan.IsLimit.mk _ (fun f g => (glue f.unop g.unop).op)
    (fun f g => Quiver.Hom.unop_inj (restrict_glue_left f.unop g.unop))
    (fun f g => Quiver.Hom.unop_inj (restrict_glue_right f.unop g.unop hA hB))
    fun f g m h1 h2 => Quiver.Hom.unop_inj (by subst h1 h2; exact eq_glue m.unop)

end Products

/-- Polynomials in more variables are flat over those in fewer variables. -/
theorem flat_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) :
    (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom.Flat := by
  classical
  let e : ((Set.range f)ᶜ : Set τ) ⊕ σ ≃ τ := ((Equiv.refl _).sumCongr
    (Equiv.ofInjective f hf)).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl _))
  let e' := (sumAlgEquiv ℤ ((Set.range f)ᶜ : Set τ) σ).symm.trans (renameEquiv ℤ e)
  have h1 : (C : MvPolynomial σ ℤ →+* MvPolynomial ((Set.range f)ᶜ : Set τ)
    (MvPolynomial σ ℤ)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have h2 := h1.comp (RingHom.Flat.of_bijective (f := e'.toRingEquiv.toRingHom) e'.bijective)
  convert h2 using 1
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
  simp [e', e]

/-- **Projections that forget coordinates are flat.** -/
theorem flat_restrict (h : A ⊆ A') (h' : B ⊆ B') : (restrict A B A' B').hom.Flat := by
  have h1 := flat_rename (f := Sum.map (fun p : A => (⟨p, h p.2⟩ : A')) fun p : B =>
    (⟨p, h' p.2⟩ : B')) (Sum.map_injective.2 ⟨fun p q hpq => Subtype.ext (congrArg (·.1) hpq),
      fun p q hpq => Subtype.ext (congrArg (·.1) hpq)⟩)
  convert h1 using 1
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
  rintro (p | p)
  · simpa using (restrict_inl p).trans (dif_pos (h p.2))
  · simpa using (restrict_inr p).trans (dif_pos (h' p.2))

end ComplementaryLemmas.PlaneCorrespondence
