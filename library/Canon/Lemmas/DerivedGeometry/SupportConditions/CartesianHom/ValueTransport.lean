import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SectionHom
import Canon.Lemmas.InfinityCat.FreeSections.Evaluation
import Canon.Lemmas.InfinityCat.NerveDiscreteCofan
import Canon.Lemmas.InfinityCat.StableSections.Values

/-!
# Transport between the values of pulled back sections

Let `q` be an inner fibration, `j` a diagram in its base on a category `D` and `φ : N(B) ⟶ N(D)`
the map of nerves of a functor `e`.  Two sections of `q` along `j` give sections of the family
pulled back to `B`; the maps between their values there are the maps between the values over `D`,
and the transport along an arrow of `B` is the map completing the squares along its image.

## Main results

* `InfinityCat.exists_addEquiv_transportMap`
* `InfinityCat.exists_nerveModule_transportMap`: the maps between the values along simplices as
  a cartesian module over the nerve.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.FreeSections
open DerivedGeometry.SupportConditions (sectionMap InjectiveSystem NerveModule)
open DerivedGeometry.SupportConditions.NerveModule (IsCartesian)

namespace InfinityCat

/-- Classes of edges with the same simplex differ by the identifications of their ends. -/
theorem homMk_eq_eqToHom_conj {C : SSet.{u}} {a a' b b' : C _⦋0⦌} (ha : a = a') (hb : b = b')
    (f : Edge a b) (f' : Edge a' b') (h : f.edge = f'.edge) :
    HomotopyCategory.homMk f.toTruncated =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk f'.toTruncated ≫
        eqToHom (congrArg HomotopyCategory.mk hb).symm := by
  subst hb
  exact (homMk_eq_eqToHom_comp ha f f' h).trans (by simp)

variable {D : Type (u + 1)} [Category.{u + 1} D] {B : Type (u + 1)} [Category.{0} B]
  {φ : (nerve B : SSet.{u + 1}) ⟶ nerve D} {e : B ⥤ D}
  (hφ₀ : ∀ b, φ.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))
  {Z S : SSet.{u + 1}} {q : Z ⟶ S} {j : nerve D ⟶ S}

include hφ₀ in
/-- The vertex of the image, in the two bases. -/
theorem const_comp_eq_of_vertices (b : B) {X : SSet.{u + 1}} :
    (SSet.const (nerveEquiv.symm b) ≫ φ ≫ j : X ⟶ S) =
      SSet.const (j.app _ (nerveEquiv.symm (e.obj b))) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg (j.app _) (hφ₀ b)

include hφ₀ in
/-- The fibre of the pulled back family lies over the vertex of the image. -/
theorem fibre_ι_comp_fst_comp (b : B) :
    ((fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b)).ι ≫ pullback.fst q (φ ≫ j)) ≫ q =
      SSet.const (j.app _ (nerveEquiv.symm (e.obj b))) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ ≫ j) (fibre_ι_comp _ _)).trans
      (const_comp_eq_of_vertices hφ₀ b))))

/-- The pullback to `B`, over the pullback to `D`. -/
noncomputable def pullbackToLevels (φ : (nerve B : SSet.{u + 1}) ⟶ nerve D) (q : Z ⟶ S)
    (j : nerve D ⟶ S) : pullback q (φ ≫ j) ⟶ pullback q j :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The fibre of the family pulled back to `B`, as a fibre of `q`. -/
noncomputable def levelFibreIso (b : B) :
    (fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b) : SSet.{u + 1}) ≅
      (fibre q (j.app _ (nerveEquiv.symm (e.obj b))) : SSet.{u + 1}) where
  hom := Subcomplex.lift
    ((fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b)).ι ≫ pullback.fst q (φ ≫ j))
    (range_le_fibre _ _ _ (fibre_ι_comp_fst_comp hφ₀ b))
  inv := Subcomplex.lift
    (pullback.lift (fibre q (j.app _ (nerveEquiv.symm (e.obj b)))).ι
      (SSet.const (nerveEquiv.symm b))
      ((fibre_ι_comp q _).trans (const_comp_eq_of_vertices hφ₀ b).symm))
    (range_le_fibre _ _ _ (pullback.lift_snd _ _ _))
  hom_inv_id := by
    refine (cancel_mono (fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b)).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine pullback.hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans (Subcomplex.lift_ι _ _)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans
          ((SSet.comp_const _ _).trans (fibre_ι_comp _ _).symm)
  inv_hom_id := by
    refine (cancel_mono (fibre q (j.app _ (nerveEquiv.symm (e.obj b)))).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Subcomplex.lift_ι _ _))).trans ?_
    exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm

/-- The isomorphism of fibres commutes with the maps into the pullbacks. -/
theorem fibre_ι_comp_pullbackToLevels (b : B) :
    (fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b)).ι ≫ pullbackToLevels φ q j =
      (levelFibreIso hφ₀ b).hom ≫ fibreTo q j (e.obj b) := by
  have hl : (levelFibreIso (q := q) (j := j) hφ₀ b).hom ≫
      (fibre q (j.app _ (nerveEquiv.symm (e.obj b)))).ι =
        (fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b)).ι ≫ pullback.fst q (φ ≫ j) := by
    ext d a
    rfl
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans hl.symm ?_
    exact (congrArg ((levelFibreIso hφ₀ b).hom ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ ((congrArg ((levelFibreIso hφ₀ b).hom ≫ ·) (pullback.lift_snd _ _ _)).trans
      (SSet.comp_const _ _)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) (fibre_ι_comp _ _)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (hφ₀ b))))

variable [InnerFibration q] [InnerFibration (pullback.snd q (φ ≫ j))]

section Sections

variable {σ : nerve D ⟶ Z} (hσ : σ ≫ q = j)
  {x : (sectionsIn (pullback.snd q (φ ≫ j)) Set.univ : SSet.{u + 1}) _⦋0⦌}
  (hxσ : (homVertexEquiv (nerve B) (pullback q (φ ≫ j))).symm x.1 ≫ pullback.fst q (φ ≫ j) =
    φ ≫ σ)

omit [InnerFibration q] [InnerFibration (pullback.snd q (φ ≫ j))] in
include hxσ in
/-- The value of a pulled back section. -/
theorem levelFibreIso_value (b : B) :
    (levelFibreIso hφ₀ b).hom.app _ ((value (pullback.snd q (φ ≫ j)) Set.univ b).app _ x) =
      nerveSectionVertex σ hσ (e.obj b) := by
  have hval : ((value (pullback.snd q (φ ≫ j)) Set.univ b).app (op ⦋0⦌) x).1 =
      ((homVertexEquiv (nerve B) (pullback q (φ ≫ j))).symm x.1).app (op ⦋0⦌)
        (nerveEquiv.symm b) :=
    fullSectionsValue_app_val (q := pullback.snd q (φ ≫ j)) (u := 𝟙 (nerve B)) (P := Set.univ)
      (nerveEquiv.symm b) x
  have h₁ : ((levelFibreIso (q := q) (j := j) hφ₀ b).hom.app (op ⦋0⦌)
      ((value (pullback.snd q (φ ≫ j)) Set.univ b).app (op ⦋0⦌) x)).1 =
      (pullback.fst q (φ ≫ j)).app (op ⦋0⦌)
        ((value (pullback.snd q (φ ≫ j)) Set.univ b).app (op ⦋0⦌) x).1 := rfl
  refine Subtype.ext (h₁.trans ?_)
  rw [hval]
  refine (congrArg (fun ψ : nerve B ⟶ Z => ψ.app (op ⦋0⦌) (nerveEquiv.symm b)) hxσ).trans ?_
  exact congrArg (σ.app _) (hφ₀ b)

variable (hφ₁ : ∀ {c d : B} (θ : c ⟶ d),
  φ.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)

omit [InnerFibration q] in
include hφ₀ hxσ hφ₁ in
/-- The arrow of a pulled back section is that of the section along the image. -/
theorem map_pullbackToLevels_arrow {c d : B} (θ : c ⟶ d) :
    ∃ (h₁ : (mapHo (pullbackToLevels φ q j)).obj
          ((mapHo (value (pullback.snd q (φ ≫ j)) Set.univ c) ⋙
            fibreι _ c).obj (HomotopyCategory.mk x)) =
        (mapHo (fibreTo q j (e.obj c))).obj (nerveSectionObj σ hσ (e.obj c)))
      (h₂ : (mapHo (pullbackToLevels φ q j)).obj
          ((mapHo (value (pullback.snd q (φ ≫ j)) Set.univ d) ⋙
            fibreι _ d).obj (HomotopyCategory.mk x)) =
        (mapHo (fibreTo q j (e.obj d))).obj (nerveSectionObj σ hσ (e.obj d))),
      (mapHo (pullbackToLevels φ q j)).map
          (((valueArrows _ Set.univ).arrow θ).app (HomotopyCategory.mk x)) =
        eqToHom h₁ ≫ nerveSectionArrow σ hσ (e.map θ) ≫ eqToHom h₂.symm := by
  let p := pullback.snd q (φ ≫ j)
  have hv : ∀ b, (pullbackToLevels φ q j).app _ ((value p Set.univ b).app _ x).1 =
      (fibreTo q j (e.obj b)).app _ (nerveSectionVertex σ hσ (e.obj b)) := fun b =>
    (congrArg (fun ψ : (fibre p (nerveEquiv.symm b) : SSet.{u + 1}) ⟶ pullback q j =>
      ψ.app (op ⦋0⦌) ((value p Set.univ b).app _ x))
        (fibre_ι_comp_pullbackToLevels hφ₀ b)).trans
      (congrArg ((fibreTo q j (e.obj b)).app _) (levelFibreIso_value hφ₀ hσ hxσ b))
  refine ⟨congrArg HomotopyCategory.mk (hv c), congrArg HomotopyCategory.mk (hv d), ?_⟩
  refine (congrArg (mapHo (pullbackToLevels φ q j)).map (arrow_app p Set.univ θ x)).trans ?_
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  refine homMk_eq_eqToHom_conj (hv c) (hv d)
    ((MapEdge.component (valueHomotopy p Set.univ θ) (ι₀_valueHomotopy p Set.univ θ)
      (ι₁_valueHomotopy p Set.univ θ) x).map (pullbackToLevels φ q j))
    (liftEdge ((nerve.edgeMk (e.map θ)).map σ) (app_section σ hσ _)) ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback q j) ?_ ?_
  · refine Eq.trans ?_ (fst_liftEdge _ _).symm
    refine (congrArg (fun ψ : pullback q (φ ≫ j) ⟶ Z => ψ.app (op ⦋1⦌) _)
      (pullback.lift_fst _ _ _)).trans ?_
    refine (congrArg ((pullback.fst q (φ ≫ j)).app _)
      (component_valueHomotopy p Set.univ θ x)).trans ?_
    refine (congrArg (fun ψ : nerve B ⟶ Z => ψ.app (op ⦋1⦌) (nerve.edgeMk θ).edge) hxσ).trans ?_
    exact congrArg (σ.app _) (hφ₁ θ)
  · refine Eq.trans ?_ (snd_liftEdge _ _).symm
    refine (congrArg (fun ψ : pullback q (φ ≫ j) ⟶ nerve D => ψ.app (op ⦋1⦌) _)
      (pullback.lift_snd _ _ _)).trans ?_
    refine (congrArg (fun z => φ.app _ (p.app _ z))
      (component_valueHomotopy p Set.univ θ x)).trans ?_
    refine (congrArg (φ.app _) ?_).trans (hφ₁ θ)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ x)) (op ⦋1⦌))
      (nerve.edgeMk θ).edge

end Sections

variable [∀ d : D, Preadditive ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory]
  [∀ b : B, Preadditive ((truncation 2).obj (fibre (pullback.snd q (φ ≫ j))
    (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory]
  (hadd : ∀ b : B, (mapHo (levelFibreIso (q := q) (j := j) hφ₀ b).hom).Additive)
  (hφ₁ : ∀ {c d : B} (θ : c ⟶ d),
    φ.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)
  {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j) (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  {x y : (sectionsIn (pullback.snd q (φ ≫ j)) Set.univ : SSet.{u + 1}) _⦋0⦌}
  (hxσ : (homVertexEquiv (nerve B) (pullback q (φ ≫ j))).symm x.1 ≫ pullback.fst q (φ ≫ j) =
    φ ≫ σx)
  (hyσ : (homVertexEquiv (nerve B) (pullback q (φ ≫ j))).symm y.1 ≫ pullback.fst q (φ ≫ j) =
    φ ≫ σF)
  (hxp : ∀ {c d : B} (θ : c ⟶ d), (indexFunctor (pullback.snd q (φ ≫ j))).IsStronglyCocartesian
    θ (((valueArrows _ Set.univ).arrow θ).app (HomotopyCategory.mk x)))

include hφ₀ hadd hφ₁ hxσ hyσ in
/-- **The transport of pulled back sections is the completion of the squares**, in the
coordinates of the isomorphisms of fibres. -/
theorem exists_addEquiv_transportMap :
    ∃ Φ : ∀ b, ((mapHo (value (pullback.snd q (φ ≫ j)) Set.univ b)).obj
            (HomotopyCategory.mk x) ⟶
          (mapHo (value (pullback.snd q (φ ≫ j)) Set.univ b)).obj
            (HomotopyCategory.mk y)) ≃+
        (nerveSectionObj σx hσx (e.obj b) ⟶ nerveSectionObj σF hσF (e.obj b)),
      (∀ b a, Φ b a =
        eqToHom (congrArg hoObj (levelFibreIso_value hφ₀ hσx hxσ b)).symm ≫
          (mapHo (levelFibreIso (q := q) (j := j) hφ₀ b).hom).map a ≫
            eqToHom (congrArg hoObj (levelFibreIso_value hφ₀ hσF hyσ b))) ∧
      ∀ {c d : B} (θ : c ⟶ d) a, Φ d
          ((valueArrows _ Set.univ).transportMap (isFibreModel_fibreι _) hxp θ
            (HomotopyCategory.mk y) a) =
        sectionMap hσx hσF hxc (e.map θ) (Φ c a) := by
  let p := pullback.snd q (φ ≫ j)
  let J := fun b => mapHo (levelFibreIso (q := q) (j := j) hφ₀ b).hom
  have hid : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      mapHo f ⋙ mapHo g = 𝟭 _ := fun f g h => by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hJ : ∀ b, (J b).FullyFaithful := fun b =>
    (CategoryTheory.Equivalence.mk (J b) (mapHo (levelFibreIso hφ₀ b).inv)
      (eqToIso (hid _ _ (levelFibreIso hφ₀ b).hom_inv_id).symm)
      (eqToIso (hid _ _ (levelFibreIso hφ₀ b).inv_hom_id))).fullyFaithfulFunctor
  have hox : ∀ b, (J b).obj ((mapHo (value p Set.univ b)).obj (HomotopyCategory.mk x)) =
      nerveSectionObj σx hσx (e.obj b) := fun b =>
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj
      (fibre q (j.app _ (nerveEquiv.symm (e.obj b))) : SSet.{u + 1})))
      (levelFibreIso_value hφ₀ hσx hxσ b)
  have hoy : ∀ b, (J b).obj ((mapHo (value p Set.univ b)).obj (HomotopyCategory.mk y)) =
      nerveSectionObj σF hσF (e.obj b) := fun b =>
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj
      (fibre q (j.app _ (nerveEquiv.symm (e.obj b))) : SSet.{u + 1})))
      (levelFibreIso_value hφ₀ hσF hyσ b)
  have := hadd
  let Φ := fun b => AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun a => eqToHom (hox b).symm ≫ (J b).map a ≫ eqToHom (hoy b))
    fun a a' => by rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add])
    ⟨fun a a' h => (hJ b).map_injective ((cancel_mono _).1 ((cancel_epi _).1 h)),
      fun z => ⟨(hJ b).preimage (eqToHom (hox b) ≫ z ≫ eqToHom (hoy b).symm), by
        simp only [AddMonoidHom.mk'_apply, Functor.FullyFaithful.map_preimage]
        simp⟩⟩
  refine ⟨Φ, fun b a => rfl, fun {c d} θ a => ?_⟩
  have := isStronglyCocartesian_nerveSectionArrow σx hσx (e.map θ) (hxc _)
  have := isHomLift_nerveSectionArrow σF hσF (e.map θ)
  symm
  refine (isFibreModel_fibreTo q j (e.obj c)).squareMap_eq_of_square
    (isFibreModel_fibreTo q j (e.obj d)) (nerveSectionArrow σx hσx (e.map θ))
    (nerveSectionArrow σF hσF (e.map θ)) (e.map θ) ?_
  let a' := (valueArrows p Set.univ).transportMap (isFibreModel_fibreι _) hxp θ
    (HomotopyCategory.mk y) a
  have hsq := congrArg (mapHo (pullbackToLevels φ q j)).map
    ((valueArrows p Set.univ).map_comp_arrow (isFibreModel_fibreι _) hxp θ
      (HomotopyCategory.mk y) a)
  obtain ⟨h₁, h₂, hx'⟩ := map_pullbackToLevels_arrow hφ₀ hσx hxσ hφ₁ θ
  obtain ⟨k₁, k₂, hy'⟩ := map_pullbackToLevels_arrow hφ₀ hσF hyσ hφ₁ θ
  have hκ : ∀ b, fibreι p b ⋙ mapHo (pullbackToLevels φ q j) =
      J b ⋙ mapHo (fibreTo q j (e.obj b)) := fun b =>
    (mapHo_comp _ _).symm.trans
      ((congrArg mapHo (fibre_ι_comp_pullbackToLevels hφ₀ b)).trans (mapHo_comp _ _))
  have hc := Functor.congr_hom (hκ c) a
  have hd := Functor.congr_hom (hκ d) a'
  simp only [Functor.comp_map] at hc hd
  rw [Functor.map_comp, Functor.map_comp, hc, hd, hx', hy'] at hsq
  change (mapHo (fibreTo q j (e.obj c))).map (eqToHom (hox c).symm ≫ (J c).map a ≫
      eqToHom (hoy c)) ≫ nerveSectionArrow σF hσF (e.map θ) =
    nerveSectionArrow σx hσx (e.map θ) ≫
      (mapHo (fibreTo q j (e.obj d))).map (eqToHom (hox d).symm ≫ (J d).map a' ≫ eqToHom (hoy d))
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  rw [← cancel_epi (eqToHom h₁), ← cancel_mono (eqToHom k₂.symm)]
  simpa using hsq

omit [InnerFibration (pullback.snd q (φ ≫ j))] [∀ b : B, Preadditive ((truncation 2).obj
  (fibre (pullback.snd q (φ ≫ j)) (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory] in
/-- The maps between the values at equal objects, and the maps completing squares along equal
arrows. -/
theorem exists_addEquiv_sectionMap_of_eq {d₁ d₁' d₂ d₂' : D} (h₁ : d₁ = d₁') (h₂ : d₂ = d₂') :
    ∃ (α : (nerveSectionObj σx hσx d₁' ⟶ nerveSectionObj σF hσF d₁') ≃+
        (nerveSectionObj σx hσx d₁ ⟶ nerveSectionObj σF hσF d₁))
      (β : (nerveSectionObj σx hσx d₂' ⟶ nerveSectionObj σF hσF d₂') ≃+
        (nerveSectionObj σx hσx d₂ ⟶ nerveSectionObj σF hσF d₂)),
      (∀ g, HEq (α g) g) ∧ (∀ g, HEq (β g) g) ∧
      ∀ (l : d₁' ⟶ d₂') (g : nerveSectionObj σx hσx d₁' ⟶ nerveSectionObj σF hσF d₁'),
        sectionMap hσx hσF hxc (eqToHom h₁ ≫ l ≫ eqToHom h₂.symm) (α g) =
          β (sectionMap hσx hσF hxc l g) := by
  subst h₁ h₂
  refine ⟨AddEquiv.refl _, AddEquiv.refl _, fun _ => HEq.rfl, fun _ => HEq.rfl, fun l g => ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {pt : ∀ (S : FintypeCat.{0}) [Nonempty S], D}
  {arr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
    Function.Injective g → (pt S ⟶ pt T)}

/-- The cofaces are injective on vertices. -/
theorem injective_ofSimplex_δ {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) :=
  Fin.succAbove_right_injective

include hφ₀ hadd hφ₁ hxσ hyσ in
/-- **The maps between the values along the simplices as a cartesian module over the nerve**, for
an injective system of the maps between the values over `D`. -/
theorem exists_nerveModule_transportMap (H : InjectiveSystem U)
    (eH : ∀ (S : FintypeCat.{0}) [Nonempty S],
      H.obj S ≃+ (nerveSectionObj σx hσx (pt S) ⟶ nerveSectionObj σF hσF (pt S)))
    (heH : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g) z,
      eH T (H.map g hg z) = sectionMap hσx hσF hxc (arr g hg) (eH S z))
    (b : ℕ → B) (hb : ∀ n : ℕ, e.obj (b n) = pt (FintypeCat.ofSimplex.obj ⦋n⦌))
    (coface : ∀ n : ℕ, Fin (n + 2) → (b n ⟶ b (n + 1)))
    (hcoface : ∀ n i, e.map (coface n i) = eqToHom (hb n) ≫
      arr (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) (injective_ofSimplex_δ i) ≫
        eqToHom (hb (n + 1)).symm) :
    ∃ M : NerveModule U, IsCartesian M ∧
      ∃ E : ∀ n : ℕ, ((NerveModule.underlying U).obj M).obj (FintypeCat.ofSimplex.obj ⦋n⦌) ≃+
          ((mapHo (value (pullback.snd q (φ ≫ j)) Set.univ (b n))).obj (HomotopyCategory.mk x) ⟶
            (mapHo (value (pullback.snd q (φ ≫ j)) Set.univ (b n))).obj (HomotopyCategory.mk y)),
        ∀ (n : ℕ) (i : Fin (n + 2)) z,
          E (n + 1) (((NerveModule.underlying U).obj M).map
              (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) z) =
            (valueArrows _ Set.univ).transportMap (isFibreModel_fibreι _) hxp (coface n i)
              (HomotopyCategory.mk y) (E n z) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_addEquiv_transportMap hφ₀ hadd hφ₁ hσx hσF hxc hxσ hyσ hxp
  choose α hα using fun n => (exists_addEquiv_sectionMap_of_eq hσx hσF hxc (hb n) (hb n)).imp
    fun _ h => h.choose_spec.1
  refine ⟨H.nerveModule, H.isCartesian_nerveModule, fun n =>
    (((H.valueEquiv (FintypeCat.ofSimplex.obj ⦋n⦌)).toAddEquiv.trans
      (eH (FintypeCat.ofSimplex.obj ⦋n⦌))).trans (α n)).trans (Φ (b n)).symm, fun n i z => ?_⟩
  refine (Φ (b (n + 1))).symm_apply_eq.2 ?_
  refine Eq.trans ?_ (hΦ _ _).symm
  change α (n + 1) (eH _ (H.valueEquiv (FintypeCat.ofSimplex.obj ⦋n + 1⦌)
      (((NerveModule.underlying U).obj H.nerveModule).map
        (FintypeCat.ofSimplex.map (SimplexCategory.δ i)) z))) =
    sectionMap hσx hσF hxc (e.map (coface n i))
      (Φ (b n) ((Φ (b n)).symm (α n (eH _ (H.valueEquiv (FintypeCat.ofSimplex.obj ⦋n⦌) z)))))
  rw [AddEquiv.apply_symm_apply, hcoface]
  obtain ⟨α', β, hα', hβ, h⟩ := exists_addEquiv_sectionMap_of_eq hσx hσF hxc (hb n) (hb (n + 1))
  have e₁ : ∀ g, α n g = α' g := fun g => eq_of_heq ((hα n g).trans (hα' g).symm)
  have e₂ : ∀ g, α (n + 1) g = β g := fun g => eq_of_heq ((hα (n + 1) g).trans (hβ g).symm)
  refine (e₂ _).trans (Eq.trans ?_ (congrArg _ (e₁ _)).symm)
  refine Eq.trans ?_ (h _ _).symm
  refine congrArg β (Eq.trans ?_ (heH _ (injective_ofSimplex_δ i) _))
  exact congrArg (eH _) (H.valueEquiv_transition _ (injective_ofSimplex_δ i) z)

end InfinityCat
