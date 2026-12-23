/-
The disjoint union of classes of spin bordisms.
-/
import Canon.Lemmas.Bordism.P1.CylinderSum
import Canon.Lemmas.Bordism.SpinTheory.DisjointUnion

/-!
# The monoidal product of spin bordisms

Disjoint union is an operation on the classes of spin bordisms.  It respects composition and
identities, and the mapping cylinders of the canonical diffeomorphisms of disjoint unions are
natural.

## Main definitions

* `BordismB.SpinBordism.Hom.tensor`: the disjoint union of two classes.

## Main results

* `BordismB.SpinBordism.Hom.tensor_comp_tensor`: the interchange law.
* `BordismB.SpinBordism.Hom.ofDiffeo_tensor_ofDiffeo`: disjoint unions of mapping cylinders.
-/

open Set Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinBordism

variable {S T U S' T' U' : SpinSurface}

/-- Disjoint unions of equivalent spin bordisms are equivalent. -/
theorem IsEquivalent.union {W V : SpinBordism S T} {W' V' : SpinBordism S' T'}
    (h : W.IsEquivalent V) (h' : W'.IsEquivalent V') : (W.union W').IsEquivalent (V.union V') := by
  obtain ⟨φ, hφ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, t⟩ := h
  obtain ⟨φ', hφ', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩, t'⟩ := h'
  let ψ : (W.union W').toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (V.union V').toBordismB.carrier :=
    Diffeomorph.sumCongr φ φ'
  refine ⟨ψ, hφ.sumMap hφ', ⟨min ε ε', lt_min hε hε', ?_⟩, ⟨min δ δ', lt_min hδ hδ', ?_⟩,
    isPullback_sumMap W W' hφ hφ' (φ.contMDiff.of_le (by simp)) (φ'.contMDiff.of_le (by simp)) t t'⟩
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))

/-- The disjoint union of two gluings is a gluing of the disjoint unions. -/
theorem IsGluing.union {W₁ : SpinBordism S T} {W₂ : SpinBordism T U} {X : SpinBordism S U} {j₁ j₂}
    {V₁ : SpinBordism S' T'} {V₂ : SpinBordism T' U'} {Y : SpinBordism S' U'} {i₁ i₂}
    (h : W₁.IsGluing W₂ X j₁ j₂) (h' : V₁.IsGluing V₂ Y i₁ i₂) :
    (W₁.union V₁).IsGluing (W₂.union V₂) (X.union Y) (Sum.map j₁ i₁) (Sum.map j₂ i₂) :=
  ⟨h.1.sum h'.1,
    isPullback_sumMap W₁ V₁ h.1.preserves_left h'.1.preserves_left
      (h.1.contMDiff_left.of_le (by simp)) (h'.1.contMDiff_left.of_le (by simp)) h.2.1 h'.2.1,
    isPullback_sumMap W₂ V₂ h.1.preserves_right h'.1.preserves_right
      (h.1.contMDiff_right.of_le (by simp)) (h'.1.contMDiff_right.of_le (by simp)) h.2.2 h'.2.2⟩

/-- The disjoint union of two product cylinders is a product cylinder. -/
theorem isEquivalent_union_cylinder (S S' : SpinSurface) :
    ((cylinder S).union (cylinder S')).IsEquivalent (cylinder (S.union S')) := by
  let e : ((cylinder S).union (cylinder S')).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × (S.union S').surface.carrier) :=
    (Diffeomorph.sumCongrModel (cylinderDiffeomorph S.surface)
      (cylinderDiffeomorph S'.surface)).trans
      (Diffeomorph.prodSumDistrib (𝓡 2) (𝓡∂ 1) S.surface.carrier S'.surface.carrier
        (Icc (0 : ℝ) 1) ∞).symm
  let ψ := e.trans (cylinderDiffeomorph (S.union S').surface).symm
  have hin : ∀ p, e (((cylinder S).union (cylinder S')).toBordismB.inCollar p) =
      cylinderInCollar (S.union S').surface.carrier p := by
    rintro ⟨t, x | x⟩ <;> rfl
  have hout : ∀ p, e (((cylinder S).union (cylinder S')).toBordismB.outCollar p) =
      cylinderOutCollar (S.union S').surface.carrier p := by
    rintro ⟨t, x | x⟩ <;> rfl
  have hψ : ((cylinder S).union (cylinder S')).toBordismB.orientation.Preserves
      (cylinder (S.union S')).toBordismB.orientation ψ :=
    (preserves_of_cylinderInCollar _ e hin).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm (S.union S').surface)
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hl := Orientation.preserves_inl (cylinder S).toBordismB.orientation
    (cylinder S').toBordismB.orientation
  have hr := Orientation.preserves_inr (cylinder S).toBordismB.orientation
    (cylinder S').toBordismB.orientation
  have h : ∀ w, cylinderDiffeomorph (S.union S').surface (ψ w) = e w := fun w =>
    (cylinderDiffeomorph (S.union S').surface).apply_symm_apply (e w)
  refine ⟨ψ, hψ, ⟨1, one_pos, fun p _ => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩,
    isPullback_union (cylinder S) (cylinder S') hψ hc ?_ ?_⟩
  · exact congrArg (cylinderDiffeomorph (S.union S').surface).symm (hin p)
  · exact congrArg (cylinderDiffeomorph (S.union S').surface).symm (hout p)
  · exact IsProductSpin.isPullback (N := (S.union S').surface) (f := Sum.inl)
      (Orientation.preserves_inl _ _) ContMDiff.inl (hψ.comp hl (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inl.mdifferentiable one_ne_zero)) (hc.comp ContMDiff.inl) (fun w => h (.inl w))
      (SpinSurface.isPullback_inl S S') (exists_isProductSpin S.spin).choose_spec
      (exists_isProductSpin (S.union S').spin).choose_spec
  · exact IsProductSpin.isPullback (N := (S.union S').surface) (f := Sum.inr)
      (Orientation.preserves_inr _ _) ContMDiff.inr (hψ.comp hr (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inr.mdifferentiable one_ne_zero)) (hc.comp ContMDiff.inr) (fun w => h (.inr w))
      (SpinSurface.isPullback_inr S S') (exists_isProductSpin S'.spin).choose_spec
      (exists_isProductSpin (S.union S').spin).choose_spec

namespace Hom

/-- The **disjoint union of two classes** of spin bordisms. -/
def tensor (f : Hom S T) (g : Hom S' T') : Hom (S.union S') (T.union T') :=
  Quot.map₂ SpinBordism.union (fun W _ _ h => (IsEquivalent.refl W).union h)
    (fun _ _ W h => h.union (IsEquivalent.refl W)) f g

/-- The disjoint union is that of the bordism category underneath. -/
theorem toBordism_tensor (f : Hom S T) (g : Hom S' T') :
    (f.tensor g).toBordism = f.toBordism.tensor g.toBordism := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  rfl

/-- **The interchange law.** -/
theorem tensor_comp_tensor (f₁ : Hom S T) (f₂ : Hom T U) (g₁ : Hom S' T') (g₂ : Hom T' U') :
    (f₁.tensor g₁).comp (f₂.tensor g₂) = (f₁.comp f₂).tensor (g₁.comp g₂) := by
  obtain ⟨W₁, rfl⟩ := f₁.exists_rep
  obtain ⟨W₂, rfl⟩ := f₂.exists_rep
  obtain ⟨V₁, rfl⟩ := g₁.exists_rep
  obtain ⟨V₂, rfl⟩ := g₂.exists_rep
  obtain ⟨_, _, h⟩ := exists_isGluing_comp W₁ W₂
  obtain ⟨_, _, h'⟩ := exists_isGluing_comp V₁ V₂
  rw [h.mk_comp_mk, h'.mk_comp_mk]
  exact (h.union h').mk_comp_mk

/-- **Disjoint unions of mapping cylinders** are the mapping cylinders of the disjoint unions. -/
theorem ofDiffeo_tensor_ofDiffeo (f : S.Diffeo T) (g : S'.Diffeo T') :
    (ofDiffeo f).tensor (ofDiffeo g) = ofDiffeo (f.sumCongr g) := by
  refine Eq.trans (mk_eq_mk ?_)
    (mk_eq_mk ((isEquivalent_union_cylinder T T').relabelIn (f.sumCongr g)))
  let ψ := Diffeomorph.refl (𝓡∂ 3) ((cylinder T).union (cylinder T')).toBordismB.carrier ∞
  refine ⟨ψ, Orientation.Preserves.id _, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, fun _ _ => rfl⟩,
    isPullback_union ((cylinder T).relabelIn f) ((cylinder T').relabelIn g)
      (Orientation.Preserves.id _) contMDiff_id
      (((cylinder T).isPullback_inl (cylinder T')).mono (subset_univ _))
      (((cylinder T).isPullback_inr (cylinder T')).mono (subset_univ _))⟩
  rintro ⟨t, x | x⟩ _ <;> rfl

/-- **The exchange of the parts of a disjoint union is natural.** -/
theorem tensor_comp_sumComm (f : Hom S T) (g : Hom S' T') :
    (f.tensor g).comp (ofDiffeo (.sumComm T T')) =
      (ofDiffeo (.sumComm S S')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨V, rfl⟩ := g.exists_rep
  let ψ : (W.union V).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ (V.union W).toBordismB.carrier :=
    Diffeomorph.sumComm (𝓡∂ 3) W.toBordismB.carrier ∞ V.toBordismB.carrier
  have hψ : (W.union V).toBordismB.orientation.Preserves (V.union W).toBordismB.orientation ψ :=
    Orientation.preserves_sumSwap _ _
  refine mk_comp_ofDiffeo_eq (W := W.union V) (W' := V.union W) (.sumComm S S') (.sumComm T T') ψ hψ
    ?_ ?_ (isPullback_union W V hψ (ψ.contMDiff.of_le (by simp))
      ((V.isPullback_inr W).mono (subset_univ _)) ((V.isPullback_inl W).mono (subset_univ _)))
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, x | x⟩ <;> rfl

/-- **The change of brackets in a disjoint union is natural.** -/
theorem tensor_comp_sumAssoc {S'' T'' : SpinSurface} (f : Hom S T) (g : Hom S' T')
    (h : Hom S'' T'') : ((f.tensor g).tensor h).comp (ofDiffeo (.sumAssoc T T' T'')) =
      (ofDiffeo (.sumAssoc S S' S'')).comp (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨V, rfl⟩ := g.exists_rep
  obtain ⟨X, rfl⟩ := h.exists_rep
  let ψ : ((W.union V).union X).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯
      (W.union (V.union X)).toBordismB.carrier :=
    Diffeomorph.sumAssoc (𝓡∂ 3) W.toBordismB.carrier ∞ V.toBordismB.carrier X.toBordismB.carrier
  have hψ : ((W.union V).union X).toBordismB.orientation.Preserves
    (W.union (V.union X)).toBordismB.orientation ψ := Orientation.preserves_sumAssoc _ _ _
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hr := Orientation.preserves_inr W.toBordismB.orientation (V.union X).toBordismB.orientation
  refine mk_comp_ofDiffeo_eq (W := (W.union V).union X) (W' := W.union (V.union X))
    (.sumAssoc S S' S'') (.sumAssoc T T' T'') ψ hψ ?_ ?_ (isPullback_union (W.union V) X hψ hc
      (isPullback_union W V (Y := (W.union (V.union X)).toBordismB)
        (hψ.comp (Orientation.preserves_inl _ _) (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inl.mdifferentiable one_ne_zero)) (hc.comp ContMDiff.inl)
        ((W.isPullback_inl (V.union X)).mono (subset_univ _)) ?_) ?_)
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · rintro ⟨t, (x | x) | x⟩ <;> rfl
  · exact (RigidSpinStructure.IsPullback.comp_univ (Orientation.preserves_inl _ _) hr ContMDiff.inl
      ContMDiff.inr (V.isPullback_inl X) (W.isPullback_inr (V.union X))).mono (subset_univ _)
  · exact (RigidSpinStructure.IsPullback.comp_univ (Orientation.preserves_inr _ _) hr ContMDiff.inr
      ContMDiff.inr (V.isPullback_inr X) (W.isPullback_inr (V.union X))).mono (subset_univ _)

/-- The product cylinder over the empty spin surface has no points. -/
theorem isEmpty_cylinder_empty : IsEmpty (cylinder SpinSurface.empty).toBordismB.carrier :=
  ⟨fun x => isEmptyElim (cylinderDiffeomorph SpinSurface.empty.surface x).2⟩

/-- **The left unit is natural.** -/
theorem tensor_comp_emptySum (f : Hom S T) :
    ((ofDiffeo (.refl SpinSurface.empty)).tensor f).comp (ofDiffeo (.emptySum T)) =
      (ofDiffeo (.emptySum S)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  let E : SpinBordism SpinSurface.empty SpinSurface.empty :=
    (cylinder SpinSurface.empty).relabelIn (.refl _)
  have hE : IsEmpty E.toBordismB.carrier := isEmpty_cylinder_empty
  let ψ : (E.union W).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.toBordismB.carrier :=
    Diffeomorph.emptySum (𝓡∂ 3) W.toBordismB.carrier E.toBordismB.carrier ∞
  have hψ : (E.union W).toBordismB.orientation.Preserves W.toBordismB.orientation ψ :=
    Orientation.preserves_emptySum _ _
  refine mk_comp_ofDiffeo_eq (W := E.union W) (.emptySum S) (.emptySum T) ψ hψ ?_ ?_
    (isPullback_union E W hψ (ψ.contMDiff.of_le (by simp))
      ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩
      (RigidSpinStructure.isPullback_id _ _))
  · rintro ⟨t, x | x⟩
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, x | x⟩
    · exact isEmptyElim x
    · rfl

/-- **The right unit is natural.** -/
theorem tensor_comp_sumEmpty (f : Hom S T) :
    (f.tensor (ofDiffeo (.refl SpinSurface.empty))).comp (ofDiffeo (.sumEmpty T)) =
      (ofDiffeo (.sumEmpty S)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  let E : SpinBordism SpinSurface.empty SpinSurface.empty :=
    (cylinder SpinSurface.empty).relabelIn (.refl _)
  have hE : IsEmpty E.toBordismB.carrier := isEmpty_cylinder_empty
  let ψ : (W.union E).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W.toBordismB.carrier :=
    Diffeomorph.sumEmpty (𝓡∂ 3) W.toBordismB.carrier ∞
  have hψ : (W.union E).toBordismB.orientation.Preserves W.toBordismB.orientation ψ :=
    Orientation.preserves_sumEmpty _ _
  refine mk_comp_ofDiffeo_eq (W := W.union E) (.sumEmpty S) (.sumEmpty T) ψ hψ ?_ ?_
    (isPullback_union W E hψ (ψ.contMDiff.of_le (by simp)) (RigidSpinStructure.isPullback_id _ _)
      ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩)
  · rintro ⟨t, x | x⟩
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, x | x⟩
    · rfl
    · exact isEmptyElim x

end Hom

end BordismB.SpinBordism
