import Canon.Lemmas.ComplementaryLemmas.Koszul.Cylinder

/-!
# Homotopic morphisms and the localization at the quasi-isomorphisms

`K_V`-homotopic morphisms of complexes with a `K_V`-action become equal in every category in which
the quasi-isomorphisms are inverted: the projection of the cylinder is a homotopy equivalence, and
homotopic morphisms differ by two of its sections.
-/

open CategoryTheory Limits CochainComplex

namespace ComplementaryLemmas.Koszul

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
  {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)}

/-- The projection of the cylinder of a complex is a homotopy equivalence of complexes. -/
noncomputable def cylinderEquiv (F : KoszulModule ρ) :
    HomotopyEquiv (cylinder F).complex F.complex where
  hom := (cylinderFst F).1
  inv := biprod.inl
  homotopyHomInvId :=
    let h := (((mappingCone.homotopyToZeroOfId F.complex).compLeft biprod.snd).compRight
      biprod.inr).add (Homotopy.refl (biprod.fst ≫ biprod.inl))
    (Homotopy.ofEq (by rw [comp_zero, zero_comp, zero_add]; rfl)).trans (h.symm.trans
      (Homotopy.ofEq (by rw [Category.comp_id, add_comm]; exact biprod.total)))
  homotopyInvHomId := Homotopy.ofEq biprod.inl_fst

/-- An object of the cylinder of a complex is zero when two consecutive objects of the complex
are. -/
theorem isZero_cylinder_X (F : KoszulModule ρ) (i : ℤ) (h : IsZero (F.complex.X i))
    (h' : IsZero (F.complex.X (i + 1))) : IsZero ((cylinder F).complex.X i) := by
  refine IsZero.of_iso ?_ ((HomologicalComplex.eval C (ComplexShape.up ℤ) i).mapBiprod _ _)
  rw [biprod_isZero_iff]
  exact ⟨h, (mappingCone.isZero_X_iff (𝟙 F.complex) i).2 ⟨h', h⟩⟩

/-- The cylinder of a finite complex is finite. -/
theorem isFinite_cylinder {F : KoszulModule ρ} (h : KoszulModule.isFinite F) :
    KoszulModule.isFinite (cylinder F) := by
  obtain ⟨a, b, ha, hb⟩ := h
  rw [isStrictlyGE_iff] at ha
  rw [isStrictlyLE_iff] at hb
  refine ⟨a - 1, b, (isStrictlyGE_iff _ _).2 fun i hi => ?_,
    (isStrictlyLE_iff _ _).2 fun i hi => ?_⟩
  · exact isZero_cylinder_X F i (ha i (by lia)) (ha (i + 1) (by lia))
  · exact isZero_cylinder_X F i (hb i hi) (hb (i + 1) (by lia))

variable {B : Type*} [Category B] [Abelian B] (ι : C ⥤ B) [ι.Additive]

/-- The projection of the cylinder is a quasi-isomorphism, after every additive functor to an
abelian category. -/
theorem quasiIso_cylinderFst (F : KoszulModule ρ) :
    QuasiIso ((ι.mapHomologicalComplex _).map (cylinderFst F).1) :=
  (ι.mapHomotopyEquiv (cylinderEquiv F)).quasiIso_hom

variable {D : Type*} [Category D]

/-- A functor that inverts the quasi-isomorphisms of complexes with an action takes the same value
on homotopic morphisms. -/
theorem map_eq_map_of_homotopic (L : KoszulModule ρ ⥤ D)
    (hL : ∀ ⦃F G : KoszulModule ρ⦄ (f : F ⟶ G),
      QuasiIso ((ι.mapHomologicalComplex _).map f.1) → IsIso (L.map f))
    {F G : KoszulModule ρ} {f g : F ⟶ G} (h : KoszulModule.homotopic f g) :
    L.map f = L.map g := by
  obtain ⟨i₀, i₁, q, h₀, h₁, rfl, rfl⟩ := exists_cylinder h
  have := hL _ (quasiIso_cylinderFst ι F)
  have : L.map i₀ = L.map i₁ := by
    rw [← cancel_mono (L.map (cylinderFst F)), ← L.map_comp, ← L.map_comp, h₀, h₁]
  rw [L.map_comp, L.map_comp, this]

/-- A functor that inverts the quasi-isomorphisms of finite complexes with an action takes the same
value on homotopic morphisms. -/
theorem map_eq_map_of_homotopic_of_isFinite
    (L : (KoszulModule.isFinite (ρ := ρ)).FullSubcategory ⥤ D)
    (hL : ∀ ⦃F G : (KoszulModule.isFinite (ρ := ρ)).FullSubcategory⦄ (f : F ⟶ G),
      QuasiIso ((ι.mapHomologicalComplex _).map f.hom.1) → IsIso (L.map f))
    {F G : (KoszulModule.isFinite (ρ := ρ)).FullSubcategory} {f g : F ⟶ G}
    (h : KoszulModule.homotopic f.hom g.hom) : L.map f = L.map g := by
  obtain ⟨i₀, i₁, q, h₀, h₁, hf, hg⟩ := exists_cylinder h
  let Z : (KoszulModule.isFinite (ρ := ρ)).FullSubcategory :=
    ⟨cylinder F.obj, isFinite_cylinder F.property⟩
  let p : Z ⟶ F := ObjectProperty.homMk (cylinderFst F.obj)
  let j₀ : F ⟶ Z := ObjectProperty.homMk i₀
  let j₁ : F ⟶ Z := ObjectProperty.homMk i₁
  let r : Z ⟶ G := ObjectProperty.homMk q
  have := hL p (quasiIso_cylinderFst ι F.obj)
  have e₀ : j₀ ≫ p = 𝟙 F := ObjectProperty.hom_ext _ h₀
  have e₁ : j₁ ≫ p = 𝟙 F := ObjectProperty.hom_ext _ h₁
  have e : L.map j₀ = L.map j₁ := by
    rw [← cancel_mono (L.map p), ← L.map_comp, ← L.map_comp, e₀, e₁]
  have ef : j₀ ≫ r = f := ObjectProperty.hom_ext _ hf
  have eg : j₁ ≫ r = g := ObjectProperty.hom_ext _ hg
  rw [← ef, ← eg, L.map_comp, L.map_comp, e]

end ComplementaryLemmas.Koszul
