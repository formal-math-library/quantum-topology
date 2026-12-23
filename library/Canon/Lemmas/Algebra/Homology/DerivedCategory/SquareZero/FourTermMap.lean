/-
Functors carrying connecting maps and classes of exact sequences with four terms.
-/
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTerm

/-!
# Functors and the classes of exact sequences with four terms

A functor on complexes that respects the comparison of a cone with the quotient carries connecting
maps, hence the classes of exact sequences with four terms, to those of the images, through any
transformation to it of a functor on derived categories that commutes with shifts.

## Main definitions and results

* `CochainComplex.MapsConnectingMaps`, closed under composition and true for functors applied
  degreewise
* `DerivedCategory.map_triangleOfSESδ`, `CochainComplex.FourTerm.map_cls`
-/

universe w₁ w₂ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Category Limits

noncomputable section

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- A functor of complexes respects the comparison of a cone with the quotient of a sequence and
the connecting map of a cone. -/
def MapsConnectingMaps (G : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [G.PreservesZeroMorphisms]
    [G.CommShift ℤ] : Prop :=
  ∀ S : ShortComplex (CochainComplex C ℤ), ∃ c : G.obj (mappingCone S.f) ⟶
      mappingCone (S.map G).f,
    G.map (mappingCone.descShortComplex S) = c ≫ mappingCone.descShortComplex (S.map G) ∧
      G.map (mappingCone.triangle S.f).mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app S.X₁ =
        c ≫ (mappingCone.triangle (S.map G).f).mor₃

theorem MapsConnectingMaps.comp {G : CochainComplex C ℤ ⥤ CochainComplex D ℤ}
    {G' : CochainComplex D ℤ ⥤ CochainComplex E ℤ} [G.PreservesZeroMorphisms] [G.CommShift ℤ]
    [G'.PreservesZeroMorphisms] [G'.CommShift ℤ] (hG : MapsConnectingMaps G)
    (hG' : MapsConnectingMaps G') : MapsConnectingMaps (G ⋙ G') := fun S => by
  obtain ⟨c, hc₁, hc₂⟩ := hG S
  obtain ⟨c', hc₁', hc₂'⟩ := hG' (S.map G)
  refine ⟨G'.map c ≫ c', ?_, ?_⟩
  · refine ((congrArg G'.map hc₁).trans (G'.map_comp _ _)).trans ?_
    exact (congrArg (G'.map c ≫ ·) hc₁').trans (assoc _ _ _).symm
  · rw [Functor.commShiftIso_comp_hom_app]
    refine ((assoc _ _ _).symm.trans (congrArg (· ≫ _) ((G'.map_comp _ _).symm.trans
      ((congrArg G'.map hc₂).trans (G'.map_comp _ _))))).trans ?_
    exact (assoc _ _ _).trans ((congrArg (G'.map c ≫ ·) hc₂').trans (assoc _ _ _).symm)

/-- Being compatible with connecting maps passes along isomorphisms commuting with shifts. -/
theorem MapsConnectingMaps.of_iso {G G' : CochainComplex C ℤ ⥤ CochainComplex D ℤ}
    [G.PreservesZeroMorphisms] [G.CommShift ℤ] [G'.PreservesZeroMorphisms] [G'.CommShift ℤ]
    (hG : MapsConnectingMaps G) (e : G ≅ G') [NatTrans.CommShift e.hom ℤ] :
    MapsConnectingMaps G' := fun S => by
  obtain ⟨c, hc₁, hc₂⟩ := hG S
  let σ := S.mapNatTrans e.hom
  let m := mappingCone.map (S.map G).f (S.map G').f σ.τ₁ σ.τ₂ σ.comm₁₂.symm
  have hd : m ≫ mappingCone.descShortComplex (S.map G') =
      mappingCone.descShortComplex (S.map G) ≫ e.hom.app S.X₃ :=
    mappingCone.map_descShortComplex _ _ σ
  refine ⟨e.inv.app _ ≫ c ≫ m, (cancel_epi (e.hom.app _)).1 ?_, (cancel_epi (e.hom.app _)).1 ?_⟩
  · refine (e.hom.naturality _).symm.trans ((congrArg (· ≫ e.hom.app _) hc₁).trans
      ((assoc _ _ _).trans ((congrArg (c ≫ ·) hd.symm).trans ?_)))
    exact (e.hom_inv_id_app_assoc _ _).symm.trans (congrArg (e.hom.app _ ≫ ·)
      ((assoc _ _ _).trans (congrArg (e.inv.app _ ≫ ·) (assoc _ _ _))).symm)
  · have h₃ := (mappingCone.triangleMap (S.map G).f (S.map G').f σ.τ₁ σ.τ₂ σ.comm₁₂.symm).comm₃
    have hs := NatTrans.shift_app_comm e.hom (1 : ℤ) S.X₁
    refine ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e.hom.naturality _).symm).trans
      ((assoc _ _ _).trans ((congrArg (G.map _ ≫ ·) hs.symm).trans ((assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hc₂).trans ((assoc _ _ _).trans ((congrArg (c ≫ ·) h₃).trans ?_))))))))
    exact (e.hom_inv_id_app_assoc _ _).symm.trans (congrArg (e.hom.app _ ≫ ·)
      ((assoc _ _ _).trans (congrArg (e.inv.app _ ≫ ·) (assoc _ _ _))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A functor applied degreewise carries the map out of a cone given by a quotient to that of the
image. -/
theorem map_desc_zero (H : C ⥤ D) [H.Additive] {K L M : CochainComplex C ℤ} (φ : K ⟶ L)
    (g : L ⟶ M) (w : HomComplex.δ (-1) 0 (0 : HomComplex.Cochain K M (-1)) =
      HomComplex.Cochain.ofHom (φ ≫ g))
    (w' : HomComplex.δ (-1) 0 (0 : HomComplex.Cochain
        ((H.mapHomologicalComplex _).obj K) ((H.mapHomologicalComplex _).obj M) (-1)) =
      HomComplex.Cochain.ofHom
        ((H.mapHomologicalComplex _).map φ ≫ (H.mapHomologicalComplex _).map g)) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.desc φ 0 g w) =
      (mappingCone.mapHomologicalComplexIso φ H).hom ≫
        mappingCone.desc ((H.mapHomologicalComplex _).map φ) 0
          ((H.mapHomologicalComplex _).map g) w' := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_v, comp_zero, zero_add,
    Functor.map_comp]
  simp only [mappingCone.mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq φ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp only [Preadditive.add_comp, assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero, zero_add]

/-- A functor applied degreewise respects connecting maps. -/
theorem mapsConnectingMaps_mapHomologicalComplex (H : C ⥤ D) [H.Additive] :
    MapsConnectingMaps (H.mapHomologicalComplex (ComplexShape.up ℤ)) := fun S =>
  ⟨(mappingCone.mapHomologicalComplexIso S.f H).hom, map_desc_zero H S.f S.g _ _,
    mappingCone.map_δ S.f H⟩

end CochainComplex

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {F : DerivedCategory C ⥤ DerivedCategory D} [F.CommShift ℤ]
  {G : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [G.PreservesZeroMorphisms] [G.CommShift ℤ]
  (hG : CochainComplex.MapsConnectingMaps G) (β : Q ⋙ F ⟶ G ⋙ Q) [NatTrans.CommShift β ℤ]

include hG in
/-- **Connecting maps go to connecting maps.** -/
@[reassoc]
theorem map_triangleOfSESδ {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
    (hGS : (S.map G).ShortExact) :
    F.map (triangleOfSESδ hS) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫ (β.app S.X₁)⟦(1 : ℤ)⟧' =
      β.app S.X₃ ≫ triangleOfSESδ hGS := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  obtain ⟨c, hc₁, hc₂⟩ := hG S
  let p := CochainComplex.mappingCone.descShortComplex S
  let q := (CochainComplex.mappingCone.triangle S.f).mor₃
  have hβ : F.map ((Q.commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
      (F.commShiftIso (1 : ℤ)).hom.app _ ≫ (β.app S.X₁)⟦(1 : ℤ)⟧' =
      β.app (S.X₁⟦(1 : ℤ)⟧) ≫ Q.map ((G.commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (G.obj S.X₁) := by
    have h := NatTrans.shift_app_comm β (1 : ℤ) S.X₁
    rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, assoc] at h
    exact h
  have h₁ : F.map (Q.map p) ≫ F.map (triangleOfSESδ hS) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
      (β.app S.X₁)⟦(1 : ℤ)⟧' = β.app (CochainComplex.mappingCone S.f) ≫ Q.map (G.map q) ≫
        Q.map ((G.commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
          (Q.commShiftIso (1 : ℤ)).hom.app (G.obj S.X₁) :=
    ((F.map_comp_assoc _ _ _).symm.trans ((congrArg (fun t => F.map t ≫ _)
      (descShortComplex_triangleOfSESδ hS)).trans (F.map_comp_assoc _ _ _))).trans
        ((congrArg (F.map (Q.map q) ≫ ·) hβ).trans (β.naturality_assoc q _))
  have h₂ : Q.map (G.map q) ≫ Q.map ((G.commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
      (Q.commShiftIso (1 : ℤ)).hom.app (G.obj S.X₁) = Q.map (G.map p) ≫ triangleOfSESδ hGS :=
    (Q.map_comp_assoc _ _ _).symm.trans ((congrArg (fun t => Q.map t ≫ _) hc₂).trans
      ((Q.map_comp_assoc _ _ _).trans ((congrArg (Q.map c ≫ ·)
        (descShortComplex_triangleOfSESδ hGS).symm).trans
          ((Q.map_comp_assoc _ _ _).symm.trans
            (congrArg (fun t => Q.map t ≫ _) hc₁.symm)))))
  exact (cancel_epi (F.map (Q.map p))).1 ((h₁.trans
    (congrArg (β.app (CochainComplex.mappingCone S.f) ≫ ·) h₂)).trans
      (β.naturality_assoc p _).symm)

end DerivedCategory

namespace CochainComplex.FourTerm

open DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {Y X : CochainComplex C ℤ}

/-- The image of an exact sequence with four terms, when both short sequences stay exact. -/
@[simps]
def map (S : FourTerm Y X) (Φ : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [Φ.PreservesZeroMorphisms]
    (h₁ : ((ShortComplex.mk S.f S.p S.zero₁).map Φ).ShortExact)
    (h₂ : ((ShortComplex.mk S.j S.g S.zero₂).map Φ).ShortExact) :
    FourTerm (Φ.obj Y) (Φ.obj X) where
  G := Φ.obj S.G
  P := Φ.obj S.P
  F := Φ.obj S.F
  f := Φ.map S.f
  p := Φ.map S.p
  j := Φ.map S.j
  g := Φ.map S.g
  zero₁ := by rw [← Φ.map_comp, S.zero₁, Φ.map_zero]
  zero₂ := by rw [← Φ.map_comp, S.zero₂, Φ.map_zero]
  shortExact₁ := h₁
  shortExact₂ := h₂

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  {F : DerivedCategory C ⥤ DerivedCategory D} [F.CommShift ℤ]
  {Φ : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [Φ.PreservesZeroMorphisms] [Φ.CommShift ℤ]

/-- **Classes of exact sequences with four terms go to those of the images.** -/
theorem map_cls (hΦ : MapsConnectingMaps Φ) (β : Q ⋙ F ⟶ Φ ⋙ Q) [NatTrans.CommShift β ℤ]
    (S : FourTerm Y X) (h₁ : ((ShortComplex.mk S.f S.p S.zero₁).map Φ).ShortExact)
    (h₂ : ((ShortComplex.mk S.j S.g S.zero₂).map Φ).ShortExact) :
    F.map S.cls ≫ (F.commShiftIso (2 : ℤ)).hom.app _ ≫ (β.app Y)⟦(2 : ℤ)⟧' =
      β.app X ≫ (S.map Φ h₁ h₂).cls := by
  let u := triangleOfSESδ S.shortExact₁
  let f₁ := F.commShiftIso (1 : ℤ)
  have hu : F.map u ≫ f₁.hom.app _ ≫ (β.app Y)⟦(1 : ℤ)⟧' = β.app S.P ≫ triangleOfSESδ h₁ :=
    map_triangleOfSESδ hΦ β S.shortExact₁ h₁
  have ht := map_triangleOfSESδ hΦ β S.shortExact₂ h₂
  have hn :=
    (CategoryTheory.shiftFunctorAdd' (DerivedCategory D) (1 : ℤ) 1 2 (by norm_num)).inv.naturality
    (β.app Y)
  have hc := f₁.hom.naturality u
  rw [F.commShiftIso_add' (show (1 : ℤ) + 1 = 2 by norm_num)]
  let k := (CategoryTheory.shiftFunctorAdd' (DerivedCategory D) (1 : ℤ) 1 2 (by norm_num)).inv.app
    (Q.obj (Φ.obj Y))
  have h₁ : F.map (u⟦(1 : ℤ)⟧' ) ≫ f₁.hom.app _ ≫ (f₁.hom.app _)⟦(1 : ℤ)⟧' ≫
      (CategoryTheory.shiftFunctorAdd' (DerivedCategory D) (1 : ℤ) 1 2 (by norm_num)).inv.app _ ≫
        (β.app Y)⟦(2 : ℤ)⟧' =
      f₁.hom.app _ ≫ (β.app S.P ≫ triangleOfSESδ h₁)⟦(1 : ℤ)⟧' ≫ k := by
    refine ((congrArg (fun t => F.map (u⟦(1 : ℤ)⟧' ) ≫ f₁.hom.app _ ≫
      (f₁.hom.app _)⟦(1 : ℤ)⟧' ≫ t) hn.symm).trans (((assoc _ _ _).symm.trans
        (congrArg (· ≫ _) hc)).trans (assoc _ _ _))).trans ?_
    refine congrArg (f₁.hom.app _ ≫ ·) ?_
    let sh := CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)
    exact ((congrArg (sh.map (F.map u) ≫ ·) (sh.map_comp_assoc _ _ k).symm).trans
      (sh.map_comp_assoc _ _ k).symm).trans (congrArg (fun t => sh.map t ≫ k) hu)
  refine Eq.trans (b := F.map (triangleOfSESδ S.shortExact₂) ≫ F.map (u⟦(1 : ℤ)⟧' ) ≫ f₁.hom.app _ ≫
      (f₁.hom.app _)⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' (DerivedCategory D) (1 : ℤ) 1 2 (by norm_num)).inv.app _ ≫
          (β.app Y)⟦(2 : ℤ)⟧' ) (by
    have hk {X Y : DerivedCategory C} (i : X ≅ Y) {W : DerivedCategory D} (z : F.obj X ⟶ W) :
        F.map i.hom ≫ F.map i.inv ≫ z = z := by
      rw [← F.map_comp_assoc, i.hom_inv_id, F.map_id, id_comp]
    simp only [cls, u, f₁, F.map_comp, assoc, Functor.CommShift.isoAdd'_hom_app]
    erw [hk ((CategoryTheory.shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2
      (by norm_num)).app _).symm]) ?_
  refine (congrArg (F.map (triangleOfSESδ S.shortExact₂) ≫ ·) (h₁.trans (congrArg (f₁.hom.app _ ≫ ·)
    ((CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)).map_comp_assoc _ _ k)))).trans ?_
  exact (((congrArg (F.map (triangleOfSESδ S.shortExact₂) ≫ ·) (assoc _ _ _).symm).trans
    ((assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)))).trans (assoc _ _ _)

end CochainComplex.FourTerm

end
