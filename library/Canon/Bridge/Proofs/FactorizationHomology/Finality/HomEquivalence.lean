import Canon.Bridge.Proofs.FactorizationHomology.Finality.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceAlong
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderVertex

/-!
# Maps of quasicategories which are equivalences on spaces of maps

The fibre over `x` of the slice over `y` is the space of maps from `x` to `y`.  A map of
quasicategories which is a weak equivalence on these fibres also is one on the fibres of the
cocones under each vertex, as the slice over `y` contracts onto its identity and the cocones
under `x` onto the constant one.

## Main definitions

* `SSet.IsHomEquivalence`, `SSet.IsEssentiallySurjective`
* `SSet.coconeSpace_o.underMap`, `SSet.baseChange.assoc`

## Main results

* `SSet.coconeSpace_o.isWeakEquivalence_mapAlong_underMap`
* `SSet.baseChange.PreservesRightAnodyne.pullback`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {Sb S : SSet.{u}}

namespace overVertex

/-- The map of slices given by a map of simplicial sets. -/
noncomputable def mapTo (f : Sb ⟶ S) (y : Sb _⦋0⦌) : overVertex y ⟶ overVertex (f.app _ y) where
  app _ := ↾fun σ ↦ ⟨f.app _ σ.1,
    (NatTrans.naturality_apply f _ σ.1).symm.trans (congrArg (f.app _) σ.2)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (NatTrans.naturality_apply f _ σ.1)

theorem mapTo_forget (f : Sb ⟶ S) (y : Sb _⦋0⦌) :
    mapTo f y ≫ forget (f.app _ y) = forget y ≫ f :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    (NatTrans.naturality_apply f _ σ.1).symm

/-- The identity of a vertex, as a point of the slice over it. -/
noncomputable def idAt (y : Sb _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ overVertex y :=
  yonedaEquiv.symm (idVertex y)

theorem idAt_forget (y : Sb _⦋0⦌) : idAt y ≫ forget y = yonedaEquiv.symm y := by
  rw [idAt, yonedaEquiv_symm_comp, forget_idVertex]

theorem idAt_mapTo (f : Sb ⟶ S) (y : Sb _⦋0⦌) : idAt y ≫ mapTo f y = idAt (f.app _ y) := by
  rw [idAt, yonedaEquiv_symm_comp]
  refine congrArg yonedaEquiv.symm (Subtype.ext ?_)
  exact NatTrans.naturality_apply f (SimplexCategory.σ 0).op y

/-- The identity is right anodyne in the slice. -/
theorem rightAnodyne_idAt (y : Sb _⦋0⦌) : rightAnodyne (idAt y) := by
  let Q : Sb _⦋0⦌ → Prop := fun _ ↦ True
  have htop : fullSlice y Q = ⊤ := top_unique fun _ _ _ _ ↦ trivial
  have : IsIso (fullSlice y Q).ι := by
    rw [htop]
    exact (Subcomplex.topIso _).isIso_hom
  have e : idPoint (Q := Q) (x := y) trivial ≫ (fullSlice y Q).ι = idAt y :=
    (yonedaEquiv_symm_comp _ _).trans rfl
  rw [← e]
  refine (rightAnodyne.cancel_right_of_respectsIso _ _).2 ?_
  rw [← Subfunctor.toRange_ι (idPoint (Q := Q) (x := y) trivial)]
  have : Mono (idPoint (Q := Q) (x := y) trivial) := stdSimplex.isTerminalObj₀.mono_from _
  exact (rightAnodyne.cancel_left_of_respectsIso _ _).2 (rightAnodyne_idPoint trivial)

end overVertex

/-- The map of the spaces of maps from `x` to `y` given by a map of simplicial sets. -/
noncomputable def fibreMap (f : Sb ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ Sb) (y : Sb _⦋0⦌) :
    (vertexFibre (overVertex.forget y) x : SSet.{u}) ⟶
      (vertexFibre (overVertex.forget (f.app _ y)) (x ≫ f) : SSet.{u}) :=
  Subcomplex.lift ((vertexFibre (overVertex.forget y) x).ι ≫ overVertex.mapTo f y) (by
    rintro m - ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := z.2
    exact ⟨p, (congrArg (f.app m) hp).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (overVertex.mapTo_forget f y) m) z.1).symm⟩)

/-- A map which is a weak equivalence on all spaces of maps. -/
def IsHomEquivalence (f : Sb ⟶ S) : Prop :=
  ∀ x y, Canon.IsWeakEquivalence (fibreMap f x y)

/-- A map whose image meets every class of equivalent vertices. -/
def IsEssentiallySurjective (f : Sb ⟶ S) : Prop :=
  ∀ s : S _⦋0⦌, ∃ (b : Sb _⦋0⦌) (e : Edge s (f.app _ b)), IsEquivalenceEdge_o e

namespace baseChange

variable {W B : SSet.{u}}

/-- A base change along a pullback of a map is a base change along the map. -/
noncomputable def assoc (ω : W ⟶ S) (f : Sb ⟶ S) (ρ : B ⟶ Sb) :
    (complex ((complex ω f).ι ≫ fst _ _) ρ : SSet.{u}) ⟶ (complex ω (ρ ≫ f) : SSet.{u}) :=
  Subcomplex.lift ((complex ((complex ω f).ι ≫ fst _ _) ρ).ι ≫
      B ◁ ((complex ω f).ι ≫ snd _ _)) (by
    rintro m - ⟨⟨⟨c, w⟩, hc⟩, rfl⟩
    exact (congrArg (f.app m) hc).trans w.2)

instance isIso_assoc (ω : W ⟶ S) (f : Sb ⟶ S) (ρ : B ⟶ Sb) : IsIso (assoc ω f ρ) :=
  have : ∀ m, IsIso ((assoc ω f ρ).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun ⟨⟨c, ⟨⟨b, w⟩, hw⟩⟩, hc⟩ ⟨⟨c', ⟨⟨b', w'⟩, hw'⟩⟩, hc'⟩ hab ↦ by
      obtain ⟨rfl, rfl⟩ : c = c' ∧ w = w' := Prod.ext_iff.1 (congrArg Subtype.val hab :)
      obtain rfl : b = b' := hc.symm.trans hc'
      rfl, fun ⟨⟨c, w⟩, hw⟩ ↦ ⟨⟨(c, ⟨(ρ.app m c, w), hw⟩), rfl⟩, rfl⟩⟩
  NatIso.isIso_of_isIso_app _

/-- Base change along a pullback of a map preserves right anodyne maps if it does along the
map. -/
theorem PreservesRightAnodyne.pullback {ω : W ⟶ S} (h : PreservesRightAnodyne ω)
    (f : Sb ⟶ S) : PreservesRightAnodyne ((complex ω f).ι ≫ fst _ _) := by
  intro C C' i π π' hi hr
  have hwa : i ≫ π' ≫ f = π ≫ f := by rw [reassoc_of% hi]
  refine (rightAnodyne.arrow_mk_iso_iff
    (Arrow.isoMk (@asIso _ _ _ _ (assoc ω f π) (isIso_assoc ω f π))
      (@asIso _ _ _ _ (assoc ω f π') (isIso_assoc ω f π')) ?_)).2
      (h i (π ≫ f) (π' ≫ f) hwa hr)
  rfl

end baseChange

namespace coconeSpace_o

variable (f : Sb ⟶ S) (b : (Δ[0] : SSet.{u}) ⟶ Sb)

theorem constantCocone_map :
    constantCocone b ≫ map b f = constantCocone (b ≫ f) := by
  refine hom_ext_cylinderOf rfl ?_
  have e : ∀ φ : (Δ[0] : SSet.{u}) ⟶ coconeSpace_o b,
      cylinderOf (φ ≫ map b f) = cylinderOf φ ≫ f := fun _ ↦ rfl
  rw [e, constantCocone, constantCocone, cylinderOf_ofCylinder, cylinderOf_ofCylinder]
  simp only [Category.assoc]

/-- The cocones under a vertex map to the cocones under its image which end in the image. -/
noncomputable def underMap :
    coconeSpace_o b ⟶ (baseChange.complex (apex (b ≫ f)) f : SSet.{u}) :=
  Subcomplex.lift (lift (apex b) (map b f)) (by
    rintro m - ⟨z, rfl⟩
    rfl)

theorem underMap_fst :
    underMap f b ≫ (baseChange.complex (apex (b ≫ f)) f).ι ≫ fst _ _ = apex b :=
  rfl

variable {f} in
/-- An equivalence on spaces of maps is one on the fibres of the cocones under a vertex. -/
theorem isWeakEquivalence_mapAlong_underMap [Quasicategory Sb] [Quasicategory S]
    (hf : IsHomEquivalence f) (t : (Δ[0] : SSet.{u}) ⟶ Sb) :
    Canon.IsWeakEquivalence (baseChange.mapAlong (underMap f b) (underMap_fst f b) t) := by
  obtain ⟨y, rfl⟩ : ∃ y, yonedaEquiv.symm y = t := ⟨_, yonedaEquiv.symm_apply_apply t⟩
  let ω := apex b
  let ω₁ := apex (b ≫ f)
  let P := overVertex.forget y
  let P₁ := overVertex.forget (f.app _ y)
  let t : (Δ[0] : SSet.{u}) ⟶ Sb := yonedaEquiv.symm y
  let C := baseChange.complex ω₁ f
  let e := baseChange.assoc ω₁ f t
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e)).1 ?_
  have hidy : overVertex.idAt y ≫ P = t := overVertex.idAt_forget y
  have hid₁ : overVertex.idAt (f.app _ y) ≫ P₁ = t ≫ f := by
    rw [overVertex.idAt_forget, yonedaEquiv_symm_comp]
  let m₀ := baseChange.map ω (π := t) (π' := P) (overVertex.idAt y) hidy
  let m₁ := baseChange.map ω₁ (π := t ≫ f) (π' := P₁) (overVertex.idAt (f.app _ y)) hid₁
  have hm₀ : Canon.IsWeakEquivalence m₀ := .of_anodyne (anodyneExtensions_of_rightAnodyne
    (baseChange.preservesRightAnodyne_apex b _ _ _ _ (overVertex.rightAnodyne_idAt y)))
  have hm₁ : Canon.IsWeakEquivalence m₁ := .of_anodyne (anodyneExtensions_of_rightAnodyne
    (baseChange.preservesRightAnodyne_apex (b ≫ f) _ _ _ _
      (overVertex.rightAnodyne_idAt (f.app _ y))))
  let F : (baseChange.complex ω P : SSet.{u}) ⟶ (baseChange.complex ω₁ P₁ : SSet.{u}) :=
    Subcomplex.lift ((baseChange.complex ω P).ι ≫ (overVertex.mapTo f y ⊗ₘ map b f)) (by
      rintro m - ⟨⟨⟨σ, w⟩, hz⟩, rfl⟩
      have hz' : P.app m σ = ω.app m w := hz
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overVertex.mapTo_forget f y) m) σ).trans (congrArg (f.app m) hz'))
  have hF : Canon.IsWeakEquivalence F := by
    refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_fibreInclusion b
      (isRightFibration_overVertex_forget y))).1 ?_
    have w : baseChange.fibreInclusion ω (constantCocone_apex b) P ≫ F =
        fibreMap f b y ≫ baseChange.fibreInclusion ω₁ (constantCocone_apex (b ≫ f)) P₁ :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (constantCocone_map f b) m) _))
    rw [w]
    exact (hf b y).comp (isWeakEquivalence_fibreInclusion (b ≫ f)
      (isRightFibration_overVertex_forget _))
  refine (Canon.IsWeakEquivalence.comp_iff_left hm₁).1 ?_
  have w : (baseChange.mapAlong (underMap f b) (underMap_fst f b) t ≫ e) ≫ m₁ = m₀ ≫ F := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨c, v⟩, hv⟩ ↦ Subtype.ext ?_
    have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app (overVertex.idAt_mapTo f y) m) c)
    change ((overVertex.idAt (f.app _ y)).app m c, (map b f).app m v) =
      ((overVertex.mapTo f y).app m ((overVertex.idAt y).app m c), (map b f).app m v)
    exact Prod.ext h₁.symm rfl
  rw [w]
  exact hm₀.comp hF

end coconeSpace_o

end SSet
