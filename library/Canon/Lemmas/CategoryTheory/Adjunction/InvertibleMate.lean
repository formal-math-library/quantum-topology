import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Invertible mates

For `L ⊣ R`, `L' ⊣ R'` and an isomorphism `e : U ⋙ L' ≅ L ⋙ U'` the mate is a natural map
`R ⋙ U ⟶ U' ⋙ R'`. Its invertibility does not depend on the adjunctions chosen, is inherited by
pasted squares, and holds for fully faithful `R, R'` when `U` carries the values of `R` to those of
`R'`.

## Main results

* `CategoryTheory.Adjunction.isIso_mate_of_essImage`
* `CategoryTheory.Adjunction.isIso_mate_comp`
* `CategoryTheory.Adjunction.exists_isIso_mate_of_iso`
* `CategoryTheory.Adjunction.exists_isIso_mate_paste`
* `CategoryTheory.Adjunction.exists_isIso_mate_of_equivalence`
-/

namespace CategoryTheory.Adjunction

open scoped CategoryTheory.TwoSquare

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'} {U : A ⥤ A'} {U' : B ⥤ B'}

/-- For fully faithful right adjoints, any isomorphism has an invertible mate once `U` carries the
values of `R` to values of `R'`. -/
theorem isIso_mate_of_essImage (adj : L ⊣ R) (adj' : L' ⊣ R') [R.Full] [R.Faithful] [R'.Full]
    [R'.Faithful] (e : U ⋙ L' ≅ L ⋙ U') (h : ∀ M, R'.essImage (U.obj (R.obj M))) :
    IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  suffices ∀ M, IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans.app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  have : IsIso (adj'.unit.app (U.obj (R.obj M))) :=
    adj'.isIso_unit_app_iff_mem_essImage.2 (h M)
  simp only [mateEquiv_apply]
  dsimp
  simp only [Category.id_comp, Category.comp_id]
  infer_instance

/-- Squares with invertible mates paste to a square with invertible mate. -/
theorem isIso_mate_comp {C C' : Type*} [Category* C] [Category* C'] {M : B ⥤ C} {S : C ⥤ B}
    {M' : B' ⥤ C'} {S' : C' ⥤ B'} {U'' : C ⥤ C'} (adj : L ⊣ R) (adj' : L' ⊣ R') (adjM : M ⊣ S)
    (adjM' : M' ⊣ S') (α : TwoSquare U L L' U') (β : TwoSquare U' M M' U'')
    [IsIso (mateEquiv adj adj' α).natTrans] [IsIso (mateEquiv adjM adjM' β).natTrans] :
    IsIso (mateEquiv (adj.comp adjM) (adj'.comp adjM') (α ≫ᵥ β)).natTrans := by
  rw [mateEquiv_hcomp]
  suffices ∀ X, IsIso (((mateEquiv adjM adjM' β) ≫ₕ (mateEquiv adj adj' α)).natTrans.app X) from
    NatIso.isIso_of_isIso_app _
  intro X
  dsimp [TwoSquare.hComp]
  infer_instance

/-- An invertible mate for one pair of adjunctions gives one for any isomorphic left adjoints. -/
theorem exists_isIso_mate_of_iso {M : A ⥤ B} {S : B ⥤ A} {M' : A' ⥤ B'} {S' : B' ⥤ A'}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (b : M ⊣ S) (b' : M' ⊣ S') (l : M ≅ L) (l' : M' ≅ L')
    (e : U ⋙ L' ≅ L ⋙ U') [IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans] :
    ∃ e' : U ⋙ M' ≅ M ⋙ U',
      IsIso (mateEquiv b b' (TwoSquare.mk _ _ _ _ e'.hom)).natTrans := by
  refine ⟨Functor.isoWhiskerLeft U l' ≪≫ e ≪≫ Functor.isoWhiskerRight l.symm U', ?_⟩
  have h : TwoSquare.mk _ _ _ _ (Functor.isoWhiskerLeft U l' ≪≫ e ≪≫
      Functor.isoWhiskerRight l.symm U').hom =
      ((TwoSquare.mk _ _ _ _ e.hom).whiskerRight l'.hom).whiskerLeft l.inv := by
    ext X
    simp [TwoSquare.whiskerLeft, TwoSquare.whiskerRight]
  rw [h, conjugateEquiv_mateEquiv_vcomp b adj b', mateEquiv_conjugateEquiv_vcomp adj adj' b']
  suffices ∀ X, IsIso ((((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).whiskerBottom
      (conjugateEquiv adj' b' l'.hom)).whiskerTop (conjugateEquiv b adj l.inv)).natTrans.app X) from
    NatIso.isIso_of_isIso_app _
  intro X
  dsimp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom]
  infer_instance

/-- Two squares with invertible mates give one for adjunctions of their composites. -/
theorem exists_isIso_mate_paste {C C' : Type*} [Category* C] [Category* C'] {M : B ⥤ C}
    {S : C ⥤ B} {M' : B' ⥤ C'} {S' : C' ⥤ B'} {U'' : C ⥤ C'} {K : A ⥤ C} {K' : A' ⥤ C'}
    {T : C ⥤ A} {T' : C' ⥤ A'} (adj : L ⊣ R) (adj' : L' ⊣ R') (adjM : M ⊣ S) (adjM' : M' ⊣ S')
    (b : K ⊣ T) (b' : K' ⊣ T') (l : K ≅ L ⋙ M) (l' : K' ≅ L' ⋙ M')
    (e₁ : U ⋙ L' ≅ L ⋙ U') (e₂ : U' ⋙ M' ≅ M ⋙ U'')
    [IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e₁.hom)).natTrans]
    [IsIso (mateEquiv adjM adjM' (TwoSquare.mk _ _ _ _ e₂.hom)).natTrans] :
    ∃ e : U ⋙ K' ≅ K ⋙ U'', IsIso (mateEquiv b b' (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  let e₀ : U ⋙ (L' ⋙ M') ≅ (L ⋙ M) ⋙ U'' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e₂ ≪≫ (Functor.associator _ _ _).symm
  have : IsIso (mateEquiv (adj.comp adjM) (adj'.comp adjM')
      (TwoSquare.mk _ _ _ _ e₀.hom)).natTrans := by
    have h : TwoSquare.mk _ _ _ _ e₀.hom =
        TwoSquare.mk _ _ _ _ e₁.hom ≫ᵥ TwoSquare.mk _ _ _ _ e₂.hom := by
      ext X
      simp [e₀, TwoSquare.vComp]
    rw [h]
    exact isIso_mate_comp adj adj' adjM adjM' _ _
  exact exists_isIso_mate_of_iso (adj.comp adjM) (adj'.comp adjM') b b' l l' e₀

/-- An invertible mate for adjunctions `L ⊣ T ⋙ R`, `L' ⊣ T' ⋙ R'` with `T, T'` equivalences
commuting with `U'` gives one for the left adjoints of `R` and `R'`. -/
theorem exists_isIso_mate_of_equivalence {T : B ⥤ B} {T' : B' ⥤ B'} [T.IsEquivalence]
    [T'.IsEquivalence] {M : A ⥤ B} {M' : A' ⥤ B'} (adj : L ⊣ T ⋙ R) (adj' : L' ⊣ T' ⋙ R')
    (b : M ⊣ R) (b' : M' ⊣ R') (e₁ : U ⋙ L' ≅ L ⋙ U') (e₂ : T ⋙ U' ≅ U' ⋙ T')
    [IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e₁.hom)).natTrans] :
    ∃ e : U ⋙ M' ≅ M ⋙ U', IsIso (mateEquiv b b' (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  let t := T.asEquivalence.toAdjunction
  let t' := T'.asEquivalence.toAdjunction
  have : IsIso (mateEquiv t t' (TwoSquare.mk _ _ _ _ e₂.symm.hom)).natTrans :=
    isIso_mate_of_essImage t t' _ fun _ => Functor.EssSurj.mem_essImage (F := T'.asEquivalence.inverse) _
  exact exists_isIso_mate_paste adj adj' t t' b b'
    (b.leftAdjointUniq ((adj.comp t).ofNatIsoRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight T.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)))
    (b'.leftAdjointUniq ((adj'.comp t').ofNatIsoRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight T'.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)))
    e₁ e₂.symm

/-- Between equivalences every isomorphism has an invertible mate. -/
theorem isIso_mate_of_isEquivalence [U.IsEquivalence] [U'.IsEquivalence] (adj : L ⊣ R)
    (adj' : L' ⊣ R') (e : U ⋙ L' ≅ L ⋙ U') :
    IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  let u : U ⊣ U.asEquivalence.inverse := U.asEquivalence.toAdjunction
  let u' : U' ⊣ U'.asEquivalence.inverse := U'.asEquivalence.toAdjunction
  let φ := mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)
  have : IsIso (mateEquiv u' u φ).natTrans := by
    rw [iterated_mateEquiv_conjugateEquiv]
    exact inferInstanceAs (IsIso (conjugateEquiv _ _ e.hom))
  have hv : ∀ N, IsIso (φ.natTrans.app (U'.asEquivalence.inverse.obj N)) := fun N => by
    have h : IsIso ((mateEquiv u' u φ).natTrans.app N) := inferInstance
    simp only [mateEquiv_apply] at h
    dsimp at h
    simp only [Category.id_comp, Category.comp_id] at h
    have := IsIso.of_isIso_comp_left (u.unit.app _)
      (U.asEquivalence.inverse.map (φ.natTrans.app _) ≫
        U.asEquivalence.inverse.map (R'.map (u'.counit.app N)))
    have := IsIso.of_isIso_comp_right (U.asEquivalence.inverse.map (φ.natTrans.app _))
      (U.asEquivalence.inverse.map (R'.map (u'.counit.app N)))
    exact isIso_of_reflects_iso _ U.asEquivalence.inverse
  suffices ∀ M, IsIso (φ.natTrans.app M) from NatIso.isIso_of_isIso_app _
  intro M
  exact (NatTrans.isIso_app_iff_of_iso φ.natTrans (U'.asEquivalence.unitIso.app M)).2 (hv _)

/-- An invertible mate pasted with isomorphisms `W ⋙ V ≅ U₂`, `W' ⋙ V' ≅ U₂'` and equivalences
`V, V'` gives one. -/
theorem exists_isIso_mate_hpaste {A'' B'' : Type*} [Category* A''] [Category* B'']
    {L'' : A'' ⥤ B''} {R'' : B'' ⥤ A''} {V : A' ⥤ A''} {V' : B' ⥤ B''} {U₂ : A ⥤ A''}
    {U₂' : B ⥤ B''} [V.IsEquivalence] [V'.IsEquivalence] (adj : L ⊣ R) (adj' : L' ⊣ R')
    (adj'' : L'' ⊣ R'') (e : U ⋙ L' ≅ L ⋙ U')
    [IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).natTrans] (f : V ⋙ L'' ≅ L' ⋙ V')
    (a : U ⋙ V ≅ U₂) (a' : U' ⋙ V' ≅ U₂') :
    ∃ g : U₂ ⋙ L'' ≅ L ⋙ U₂',
      IsIso (mateEquiv adj adj'' (TwoSquare.mk _ _ _ _ g.hom)).natTrans := by
  refine ⟨Functor.isoWhiskerRight a.symm L'' ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft U f ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e V' ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L a', ?_⟩
  have := isIso_mate_of_isEquivalence adj' adj'' f
  suffices ∀ M, IsIso ((mateEquiv adj adj'' (TwoSquare.mk _ _ _ _
      (Functor.isoWhiskerRight a.symm L'' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft U f ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e V' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft L a').hom)).natTrans.app M) from NatIso.isIso_of_isIso_app _
  intro M
  have h : (mateEquiv adj adj'' (TwoSquare.mk _ _ _ _
      (Functor.isoWhiskerRight a.symm L'' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft U f ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e V' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft L a').hom)).natTrans.app M =
      a.inv.app (R.obj M) ≫ ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)) ≫ᵥ
        (mateEquiv adj' adj'' (TwoSquare.mk _ _ _ _ f.hom))).natTrans.app M ≫
        R''.map (a'.hom.app M) := by
    rw [← mateEquiv_vcomp]
    apply (adj''.homEquiv _ _).symm.injective
    simp [homEquiv_counit, TwoSquare.hComp]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (a'.hom.naturality _).symm))
  rw [h]
  have : IsIso (((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)) ≫ᵥ
      (mateEquiv adj' adj'' (TwoSquare.mk _ _ _ _ f.hom))).natTrans.app M) := by
    dsimp [TwoSquare.vComp]
    infer_instance
  infer_instance

end CategoryTheory.Adjunction
