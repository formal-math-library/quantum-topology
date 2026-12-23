import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Localization

/-!
# Derived schemes with one distinguished open subset

An affine derived scheme `Spec A` with an open subscheme `Spec A[q⁻¹]`, given on these two open sets
alone: its space has two points, a closed one and an open one.
-/

open CategoryTheory Opposite TopologicalSpace FurtherNotions AlgebraicGeometry
open AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme.Sierpinski

section SectionMap

variable {A B : CommRingCat.{0}} (θ : A ⟶ B) [IsOpenImmersion (Spec.map θ)]
  (V : (Spec A).Opens)

/-- The map `B → O(V)` for an open set `V` in the open subscheme `Spec B` of `Spec A`. -/
def sectionMap (hV : V ≤ (Spec.map θ).opensRange) : B ⟶ (Spec A).presheaf.obj (op V) :=
  haveI := (Spec.map θ).isIso_app V hV
  (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE le_top).op ≫ inv ((Spec.map θ).app V)

theorem comp_sectionMap (hV : V ≤ (Spec.map θ).opensRange) :
    θ ≫ sectionMap θ V hV =
      (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op := by
  have := (Spec.map θ).isIso_app V hV
  rw [sectionMap, Scheme.ΓSpecIso_inv_naturality_assoc]
  refine congrArg (_ ≫ ·) ((cancel_mono ((Spec.map θ).app V)).1 ?_)
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ((Spec.map θ).naturality (homOfLE le_top : V ⟶ ⊤).op).symm

theorem isIso_sectionMap (hV : V = (Spec.map θ).opensRange) :
    IsIso (sectionMap θ V hV.le) := by
  have := (Spec.map θ).isIso_app V hV.le
  have h : IsIso (homOfLE le_top : Spec.map θ ⁻¹ᵁ V ⟶ ⊤) :=
    ⟨homOfLE fun x _ => hV.ge ⟨x, rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [sectionMap]
  infer_instance

theorem epi_of_isOpenImmersion : Epi θ :=
  have : Mono (Scheme.Spec.map θ.op) := inferInstanceAs (Mono (Spec.map θ))
  have : Mono θ.op := Scheme.Spec.mono_of_mono_map this
  inferInstanceAs (Epi θ.op.unop)

end SectionMap

/-- Whether an open set of the space `Prop` contains the closed point `False`. -/
def closedPoint : Opens Prop ⥤ Prop :=
  Monotone.functor (f := fun W => False ∈ W) fun _ _ h h' => h h'

variable (K : Propᵒᵖ ⥤ CommutativeRingSpectrum)

/-- The space `Prop` with the ring `K(True)` on the whole space and `K(False)` on the open point. -/
abbrev pairSpace : PresheafedSpace.{_, _, 0} CommutativeRingSpectrum where
  carrier := .of Prop
  presheaf := closedPoint.op ⋙ K

/-- The homomorphism from `π₀K(True)` to `π₀K(c)`. -/
abbrev restriction (c : Prop) :
    homotopyRing.obj (K.obj (op True)) ⟶ homotopyRing.obj (K.obj (op c)) :=
  homotopyRing.map (K.map (homOfLE (le_top : c ≤ True)).op)

variable [∀ c, IsOpenImmersion (Spec.map (restriction K c))]

/-- The map from `Spec π₀K(True)` to the space `Prop` that sends the points of the open subscheme
`Spec π₀K(False)` to the open point. -/
def toProp : TopCat.of (Spec (homotopyRing.obj (K.obj (op True)))) ⟶ TopCat.of Prop :=
  TopCat.ofHom ⟨fun x => x ∈ (Spec.map (restriction K False)).opensRange,
    isOpen_iff_continuous_mem.1 (Spec.map (restriction K False)).opensRange.2⟩

theorem opensRange_true : (Spec.map (restriction K True)).opensRange = ⊤ := by
  have : IsIso (homOfLE (le_top : True ≤ True)) :=
    ⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact Scheme.Hom.opensRange_of_isIso _

theorem map_toProp_le (W : Opens Prop) : (Opens.map (toProp K)).obj W ≤
    (Spec.map (restriction K (closedPoint.obj W))).opensRange := by
  intro x hx
  obtain h | h := Classical.propComplete (closedPoint.obj W)
  · rw [h, opensRange_true]
    trivial
  · rw [h]
    by_contra hx'
    exact h.mp ((congrArg (· ∈ W) (eq_false hx')).mp hx)

/-- The open subschemes over the open sets of the space `Prop`. -/
theorem map_toProp_eq {W : Opens Prop} (hW : (W : Set Prop).Nonempty) :
    (Opens.map (toProp K)).obj W = (Spec.map (restriction K (closedPoint.obj W))).opensRange := by
  refine le_antisymm (map_toProp_le K W) fun x hx => ?_
  obtain h | h := Classical.propComplete (closedPoint.obj W)
  · have h' := W.2.mem_nhds (of_eq_true h)
    rw [nhds_false, Filter.mem_top] at h'
    exact h'.ge trivial
  · rw [h] at hx
    obtain ⟨p, hp⟩ := hW
    obtain rfl | rfl := Classical.propComplete p
    · exact (congrArg (· ∈ W) (eq_true hx)).mpr hp
    · exact (h.mp hp).elim

/-- The map of ringed spaces over `toProp`. -/
def toPairSpace : ringedSpace.obj (Spec (homotopyRing.obj (K.obj (op True)))) ⟶
    homotopyRing.mapPresheaf.obj (pairSpace K) where
  base := toProp K
  c :=
    { app W := sectionMap (restriction K (closedPoint.obj W.unop)) _ (map_toProp_le K W.unop)
      naturality V W i := by
        have := epi_of_isOpenImmersion (restriction K (closedPoint.obj V.unop))
        refine (cancel_epi (restriction K (closedPoint.obj V.unop))).1 ?_
        have h : restriction K (closedPoint.obj V.unop) ≫
            homotopyRing.map (K.map (closedPoint.op.map i)) =
              restriction K (closedPoint.obj W.unop) :=
          (homotopyRing.map_comp _ _).symm.trans (congrArg _ (K.map_comp _ _).symm)
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          (comp_sectionMap _ _ _))).trans (Eq.symm ?_)
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (comp_sectionMap _ _ _)).trans (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
        exact ((Spec _).presheaf.map_comp _ _).symm }

theorem isAffineFor_toPairSpace {W : Opens Prop} (hW : (W : Set Prop).Nonempty) :
    IsAffineFor (toPairSpace K) W :=
  ⟨hW, (map_toProp_eq K hW).symm ▸ isAffineOpen_opensRange _⟩

/-- The derived scheme with the functions `K(True)` and an open subscheme with the functions
`K(False)`. -/
def specPair (hK : ∀ {V W : Prop} (i : V ⟶ W), IsFlatMap (K.map i.op)) : SpectralScheme where
  space := pairSpace K
  shadow :=
    { scheme := Spec (homotopyRing.obj (K.obj (op True)))
      comparison := toPairSpace K
      isBasis := Opens.isBasis_iff_nbhd.2 fun {V t} ht =>
        ⟨V, isAffineFor_toPairSpace K ⟨t, ht⟩, ht, le_rfl⟩
      isIso_app _ hW := isIso_sectionMap _ _ (map_toProp_eq K hW.1)
      isFlatMap_map _ _ _ := hK _ }

end ComplementaryLemmas.SpectralScheme.Sierpinski
