import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CylinderFamily
import Canon.Lemmas.InfinityCat.DerivedRectification.SmallHomNerve
import Canon.Lemmas.InfinityCat.FamilyTensor.SectionPostcomposition
import Canon.Lemmas.InfinityCat.FreeSections.Evaluation

/-!
# The modules over the end of a cylinder along reindexed indices

The modules over the algebras at the end of a homotopy, pulled back along a functor from another
index with small homs, map to the modules over the cylinder by a pullback, so their fibres are
those of the cylinder, and squares over one arrow that agree over the cylinder agree.

## Main definitions and results

* `DerivedGeometry.toCylinderEnd`, `DerivedGeometry.isPullback_toCylinderEnd`: the comparison.
* `DerivedGeometry.endFibre`, `DerivedGeometry.isIso_endFibre`: the fibres.
* `DerivedGeometry.square_of_map_toCylinderEnd`: squares are reflected.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.FreeSections (fibreι isFibreModel_fibreι)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]
  {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k} {B : Type (u + 1)} [Category.{0} B] (e : B ⥤ J)

/-- The index at the end of the interval. -/
abbrev endBase : nerve B ⟶ nerve (J × ULift.{u + 1} (Fin 2)) :=
  nerveMapOfSmallHom.{u + 1, u + 1} (e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1))

/-- An index goes to the end. -/
theorem endBase_app_vertex (b : B) :
    (endBase e).app (op ⦋0⦌) (nerveEquiv.symm b) =
      nerveEquiv.symm ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2)) :=
  ComposableArrows.ext₀ rfl

omit [CharZero k] in
/-- The algebras at the end. -/
theorem endBase_cylinderBase {g₁ : nerve J ⟶ DGAlgebra k} (h₁ : ι₁ ≫ H = g₁) :
    endBase e ≫ cylinderBase H = nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁ := by
  rw [← h₁, ← nerveMap_sectL_one_nerveCylinderIso J]
  rfl

variable {e} {g : nerve B ⟶ DGAlgebra k} (hg : endBase e ≫ cylinderBase H = g)

/-- The objects over one point of the family along `g`. -/
abbrev levelFamily (g : nerve B ⟶ DGAlgebra k) : SSet.{u + 1} :=
  familyOver (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)

/-- Their indices. -/
abbrev levelProj (g : nerve B ⟶ DGAlgebra k) : levelFamily g ⟶ nerve B :=
  familyOver.proj (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)

omit [CharZero k] in
/-- They are single modules. -/
theorem range_le_toTotal :
    Subcomplex.range (familyOver.toTotal (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)) ≤
      InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) := by
  refine range_le_fibre _ _ _ ?_
  have h := familyOver.toTotal_comp (q := moduleFamilyProj k) (f := g)
    (v := NFin.pt.{u + 1} 1) =≫ snd _ _
  simpa [moduleFamilyProj] using h

/-- The modules at the end, in those over the cylinder. -/
def toCylinderEnd : levelFamily g ⟶ cylinderFamily H :=
  pullback.lift (Subcomplex.lift _ (range_le_toTotal (g := g))) (levelProj g ≫ endBase e) (by
    have h := familyOver.toTotal_comp (q := moduleFamilyProj k) (f := g)
      (v := NFin.pt.{u + 1} 1) =≫ fst _ _
    simp only [Category.assoc, moduleFamilyProj, lift_fst] at h
    rw [Subcomplex.lift_ι_assoc, Category.assoc, hg]
    exact h)

omit [CharZero k] in
/-- Its values. -/
theorem toCylinderEnd_fst :
    toCylinderEnd hg ≫ pullback.fst _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      familyOver.toTotal (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) := by
  rw [toCylinderEnd, pullback.lift_fst_assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- Its indices. -/
theorem toCylinderEnd_proj : toCylinderEnd hg ≫ cylinderProj H = levelProj g ≫ endBase e :=
  pullback.lift_snd _ _ _

omit [CharZero k] in
/-- The modules at the end are those over the algebras. -/
theorem isPullback_toCylinderEnd_fst :
    IsPullback (toCylinderEnd hg ≫ pullback.fst _ _) (levelProj g) (moduleOneProj k) g := by
  refine IsPullback.of_right ?_ ?_ isPullback_moduleOneProj
  · rw [Category.assoc, toCylinderEnd_fst, comp_lift, Category.comp_id, comp_const]
    exact familyOver.isPullback
  · rw [Category.assoc, pullback.condition, reassoc_of% (toCylinderEnd_proj hg), hg]

omit [CharZero k] in
/-- **The modules at the end are a base change of those over the cylinder.** -/
theorem isPullback_toCylinderEnd :
    IsPullback (toCylinderEnd hg) (levelProj g) (cylinderProj H) (endBase e) := by
  refine IsPullback.of_right ?_ (toCylinderEnd_proj hg) (IsPullback.of_hasPullback _ _)
  rw [hg]
  exact isPullback_toCylinderEnd_fst hg

omit [CharZero k] in
include hg in
/-- The vertex of the algebra at an index. -/
theorem app_vertex_eq_cylinderBase (b : B) :
    g.app (op ⦋0⦌) (nerveEquiv.symm b) = (cylinderBase H).app (op ⦋0⦌)
      (nerveEquiv.symm ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) := by
  rw [← hg]
  exact congrArg ((cylinderBase H).app (op ⦋0⦌)) (endBase_app_vertex e b)

/-- The fibre at an index, in that of the cylinder at the end. -/
def endFibre (b : B) :
    (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (moduleOneProj k) ((cylinderBase H).app (op ⦋0⦌)
        (nerveEquiv.symm ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2)))) : SSet.{u + 1}) :=
  (fibreIsoOfIsPullback (isPullback_toCylinderEnd_fst hg) (nerveEquiv.symm b)).hom ≫
    eqToHom (congrArg (fun v => (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1}))
      (app_vertex_eq_cylinderBase hg b))

omit [CharZero k] in
/-- **The fibres are isomorphic.** -/
theorem isIso_endFibre (b : B) : IsIso (endFibre hg b) := by
  rw [endFibre]
  infer_instance

omit [CharZero k] in
/-- The fibres include compatibly. -/
theorem endFibre_fibreTo (b : B) :
    endFibre hg b ≫ fibreTo (moduleOneProj k) (cylinderBase H)
        ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2)) =
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b)).ι ≫ toCylinderEnd hg := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, fibreTo_fst, Category.assoc, endFibre, Category.assoc]
    have : ∀ {v w : (DGAlgebra k) _⦋0⦌} (h : v = w),
        eqToHom (congrArg (fun v => (InfinityCat.fibre (moduleOneProj k) v : SSet.{u + 1})) h) ≫
          (InfinityCat.fibre (moduleOneProj k) w).ι =
            (InfinityCat.fibre (moduleOneProj k) v).ι := by
      intro v w h
      subst h
      simp
    rw [this (app_vertex_eq_cylinderBase hg b)]
    exact fibreIsoOfIsPullback_hom_ι (isPullback_toCylinderEnd_fst hg) (nerveEquiv.symm b)
  · refine (Category.assoc _ _ _).trans ((congrArg (endFibre hg b ≫ ·) (fibreTo_snd _ _ _)).trans
      ((SSet.comp_const _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [toCylinderEnd_proj]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans rfl)
    refine Eq.trans ?_ (congrArg (· ≫ endBase e) (fibre_ι_comp (levelProj g) _)).symm
    exact (congrArg SSet.const (endBase_app_vertex e b).symm).trans (SSet.const_comp _ _).symm

include hg in
/-- The family at the end is a quasicategory. -/
theorem quasicategory_levelFamily : Quasicategory (levelFamily g) :=
  have := (isCoCartesianFibration_cylinderProj H).of_isPullback (isPullback_toCylinderEnd hg)
  have := this.1
  quasicategory_of_innerFibration (levelProj g)

omit [CharZero k] in
/-- The fibres give the same functors to the cylinder. -/
theorem mapHo_endFibre_comp (b : B) :
    mapHo (endFibre hg b) ⋙ cylinderFibre H ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2)) =
      fibreι (levelProj g) b ⋙ mapHo (toCylinderEnd hg) := by
  rw [fibreι, cylinderFibre, ← mapHo_comp, ← mapHo_comp, endFibre_fibreTo]

include hg in
/-- The fibres at the end are fibre models in the family over the cylinder. -/
theorem isFibreModel_toCylinderEnd (b : B) :
    (indexFunctor (cylinderProj H)).IsFibreModel
      ((e.obj b, ULift.up 1) : J × ULift.{u + 1} (Fin 2))
      (fibreι (levelProj g) b ⋙ mapHo (toCylinderEnd hg)) := by
  have := isIso_endFibre hg b
  have hid : ∀ {X Y : SSet.{u + 1}} (a : X ⟶ Y) (a' : Y ⟶ X), a ≫ a' = 𝟙 X →
      mapHo a ⋙ mapHo a' = 𝟭 _ := fun a a' h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← mapHo_endFibre_comp]
  exact (isFibreModel_cylinderFibre (H := H) (e.obj b, ULift.up 1)).comp_iso _ _
    (hid _ _ (IsIso.hom_inv_id (endFibre hg b))) (hid _ _ (IsIso.inv_hom_id (endFibre hg b)))

/-- **Squares on a coCartesian edge that agree over the cylinder agree.** -/
theorem square_of_map_toCylinderEnd {b b' : B} (θ : b ⟶ b') {x y : (levelFamily g) _⦋0⦌}
    (E : Edge x y) (hE : IsCoCartesianEdge (levelProj g) E.edge)
    (hEθ : (levelProj g).app _ E.edge = ComposableArrows.mk₁ θ)
    {z : ((truncation 2).obj (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b') :
      SSet.{u + 1})).HomotopyCategory}
    (hy : HomotopyCategory.mk (V := (truncation 2).obj (levelFamily g)) y =
      (fibreι (levelProj g) b').obj z)
    {w : ((truncation 2).obj (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b') :
      SSet.{u + 1})).HomotopyCategory}
    (ψ : HomotopyCategory.mk (V := (truncation 2).obj (levelFamily g)) x ⟶
      (fibreι (levelProj g) b').obj w)
    (hψ : (indexFunctor (levelProj g)).IsHomLift θ ψ) (v : z ⟶ w)
    (h : (mapHo (toCylinderEnd hg)).map ψ = (mapHo (toCylinderEnd hg)).map
      (HomotopyCategory.homMk E.toTruncated ≫ eqToHom hy ≫ (fibreι (levelProj g) b').map v)) :
    ψ = HomotopyCategory.homMk E.toTruncated ≫ eqToHom hy ≫ (fibreι (levelProj g) b').map v := by
  have := quasicategory_levelFamily hg
  have := quasicategory_cylinderFamily H
  have hcart := (isCoCartesianFibration_cylinderProj H).of_isPullback (isPullback_toCylinderEnd hg)
  have := hcart.1
  have := isCoCartesianFibration_cylinderProj H
  have := this.1
  let p := levelProj g
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk (p := p) (e := E) hE θ hEθ
  let φ := HomotopyCategory.homMk E.toTruncated ≫ eqToHom hy
  have hι := isFibreModel_fibreι p b'
  have hz : (indexFunctor p).obj ((fibreι p b').obj z) = b' :=
    have := hι.isHomLift (𝟙 z)
    IsHomLift.domain_eq (indexFunctor p) (𝟙 b') ((fibreι p b').map (𝟙 z))
  have hφ : (indexFunctor p).IsStronglyCocartesian θ φ := by
    have : (indexFunctor p).IsHomLift (𝟙 b') (eqToIso hy).hom :=
      IsHomLift.eqToHom_codomain_lift_id hy hz
    have : (indexFunctor p).IsStronglyCocartesian (𝟙 b') (eqToHom hy) :=
      Functor.IsStronglyCocartesian.of_iso (indexFunctor p) (𝟙 b') (eqToIso hy)
    exact (Category.comp_id θ) ▸ (inferInstance :
      (indexFunctor p).IsStronglyCocartesian (θ ≫ 𝟙 b') φ)
  -- the factor of `ψ`
  obtain ⟨v', hv'⟩ : ∃ v', φ ≫ (fibreι p b').map v' = ψ := by
    let χ := Functor.IsStronglyCocartesian.map (indexFunctor p) θ φ
      (Category.comp_id θ).symm ψ
    obtain ⟨v', hv'⟩ := hι.exists_map_eq χ inferInstance
    exact ⟨v', by rw [hv']; exact Functor.IsStronglyCocartesian.fac _ _ _ _ _⟩
  suffices hv : v' = v by rw [← hv', hv]; exact Category.assoc _ _ _
  -- over the cylinder
  let b₁ : J × ULift.{u + 1} (Fin 2) := (e.obj b', ULift.up 1)
  have hΘ : (cylinderProj H).app _ ((toCylinderEnd hg).app _ E.edge) =
      ComposableArrows.mk₁ ((e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1)).map θ) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toCylinderEnd_proj hg) (op ⦋1⦌))
      E.edge).trans ((congrArg ((endBase e).app (op ⦋1⦌)) hEθ).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk (p := cylinderProj H)
    (e := E.map (toCylinderEnd hg))
    ((isCoCartesianFibration_cylinderProj H).isCoCartesianEdge_app_of_isPullback
      (isPullback_toCylinderEnd hg) hE) _ hΘ
  have hZ := isFibreModel_cylinderFibre (H := H) b₁
  have key : ∀ u : z ⟶ w, (mapHo (toCylinderEnd hg)).map (φ ≫ (fibreι p b').map u) =
      HomotopyCategory.homMk (E.map (toCylinderEnd hg)).toTruncated ≫
        eqToHom ((congrArg (mapHo (toCylinderEnd hg)).obj hy).trans
          (Functor.congr_obj (mapHo_endFibre_comp hg b') z).symm) ≫
          (cylinderFibre H b₁).map ((mapHo (endFibre hg b')).map u) ≫
            eqToHom (Functor.congr_obj (mapHo_endFibre_comp hg b') w) := fun u => by
    have hu := Functor.congr_hom (mapHo_endFibre_comp hg b') u
    rw [Functor.comp_map, Functor.comp_map] at hu
    simp only [φ, Functor.map_comp, eqToHom_map, Category.assoc]
    have gen : ∀ {a b c d c' d' : ((truncation 2).obj (cylinderFamily H)).HomotopyCategory}
        (m m' : a ⟶ b) (h₁ : b = c) (f : c ⟶ d) (h₂ : c' = c) (f' : c' ⟶ d') (h₃ : d = d'),
        m = m' → f' = eqToHom h₂ ≫ f ≫ eqToHom h₃ →
          m ≫ eqToHom h₁ ≫ f = m' ≫ eqToHom (h₁.trans h₂.symm) ≫ f' ≫ eqToHom h₃.symm := by
      intros
      subst_vars
      simp
    exact gen _ _ _ _ _ _ _ (Truncated.mapHomotopyCategory_homMk _ _) hu
  have h' : (mapHo (toCylinderEnd hg)).map (φ ≫ (fibreι p b').map v') =
      (mapHo (toCylinderEnd hg)).map (φ ≫ (fibreι p b').map v) := by
    rw [hv']
    exact h.trans (congrArg _ (Category.assoc _ _ _).symm)
  rw [key, key] at h'
  have hinj : Function.Injective ((mapHo (endFibre hg b')).map : (z ⟶ w) → _) := by
    have := isIso_endFibre hg b'
    intro a a' ha
    have hid : mapHo (endFibre hg b') ⋙ mapHo (inv (endFibre hg b')) = 𝟭 _ := by
      rw [← mapHo_comp, IsIso.hom_inv_id]
      exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    have ha' := congrArg (mapHo (inv (endFibre hg b'))).map ha
    rw [← Functor.comp_map, ← Functor.comp_map, Functor.congr_hom hid a,
      Functor.congr_hom hid a'] at ha'
    simp only [Functor.id_map] at ha'
    exact (cancel_mono _).1 ((cancel_epi _).1 ha')
  refine hinj (hZ.map_injective ?_)
  have cancel : ∀ {s t t' r r' : ((truncation 2).obj (cylinderFamily H)).HomotopyCategory}
      (a : s ⟶ t) [(indexFunctor (cylinderProj H)).IsStronglyCocartesian
        ((e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1)).map θ) a] (i : t = t') (i' : r = r')
      (c c' : t' ⟶ r) [(indexFunctor (cylinderProj H)).IsHomLift (𝟙 b₁) c]
      [(indexFunctor (cylinderProj H)).IsHomLift (𝟙 b₁) c'],
      a ≫ eqToHom i ≫ c ≫ eqToHom i' = a ≫ eqToHom i ≫ c' ≫ eqToHom i' → c = c' := by
    intro s t t' r r' a _ i i' c c' hl hl' hc
    subst i i'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
    exact @Functor.IsStronglyCocartesian.ext _ _ _ _ (indexFunctor (cylinderProj H)) _ _ _ _
      ((e ⋙ CategoryTheory.Prod.sectL J (ULift.up 1)).map θ) a _ _ _ (𝟙 b₁) c c' hl hl' hc
  have := hZ.isHomLift ((mapHo (endFibre hg b')).map v)
  have := hZ.isHomLift ((mapHo (endFibre hg b')).map v')
  exact cancel _ _ _ _ _ h'

end DerivedGeometry
