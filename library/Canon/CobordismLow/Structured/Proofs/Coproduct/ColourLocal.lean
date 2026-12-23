import Canon.CobordismLow.Structured.Proofs.Coproduct.Restriction
import Canon.CobordismLow.Structured.Proofs.Coproduct.Split
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.CollapsingPrism

/-!
# Bordisms of finitely many colours are local over those of one colour

For a coloured kind of field in any dimension, the disjoint union of the bordisms of one colour
maps locally to all bordisms: splitting by colour is a levelwise weak equivalence onto the
product of the colours, and maps out of such a product into a symmetric monoidal target are the
families of maps out of the factors.

## Main definitions

* `CobordismLow.Coproduct.Colouring.colourSub χ t`: its part of one colour.

## Main results

* `CobordismLow.Coproduct.Colouring.isLocal_sigmaDesc_colourSub`: the locality.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat Set
open CartesianMonoidalCategory (toUnit toUnit_unique fst snd lift)
open Canon.Bordism

namespace CobordismLow.Coproduct

open Local

variable {n c : ℕ}

/-- Maps into the factors give a map into a finite product of diagrams. -/
noncomputable def prodLift {c : ℕ} (X : Fin c → Diagram n) {W : Diagram n}
    (f : ∀ t, W ⟶ X t) : W ⟶ Semiadditive.prodDiagram X where
  app U := Pi.lift fun t => (f t).app U
  naturality _ _ g := Pi.hom_ext _ _ fun t =>
    (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (Pi.lift_π _ t)).trans
      ((f t).naturality g)).trans ((congrArg (· ≫ _) (Pi.lift_π _ t).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Semiadditive.boxProd_map_π X ((Semiadditive.diag _ _).map g) t).symm).trans
          (Category.assoc _ _ _).symm))))

/-- The factors of a map into a product. -/
theorem prodLift_prodProj {c : ℕ} (X : Fin c → Diagram n) {W : Diagram n} (f : ∀ t, W ⟶ X t)
    (t : Fin c) : prodLift X f ≫ Semiadditive.prodProj X t = f t :=
  NatTrans.ext (funext fun U => Pi.lift_π (fun t => (f t).app U) t)

/-- The standard grid with one interval in each direction, over a point. -/
noncomputable abbrev standardGrid (n : ℕ) : IntervalGrid (fun _ : Fin n => 0) 0 :=
  fun _ => IntervalFamily.standard 0 0

/-- The empty bordism with no label on the standard grid. -/
noncomputable def emptyPoint (D : FieldType n) :
    StructuredFamily (fieldStructure D) 0 (fun _ : Fin n => 0) ⦋0⦌ :=
  have : IsEmpty (BordismFamily.empty 0 (standardGrid n)).total :=
    ⟨fun p => (mem_iUnion.1 p.2).choose.elim0⟩
  ⟨BordismFamily.empty 0 (standardGrid n),
    ({ value := fun p => isEmptyElim p
       continuous_value := continuous_of_const fun p => isEmptyElim p
       isAdmissible := fun p => isEmptyElim p } :
      TangentField D (BordismFamily.empty 0 (standardGrid n)).total)⟩

/-- The index of no label and one interval in each direction. -/
abbrev initialIndex (n : ℕ) : Index n := (Semiadditive.origin, op (zeroIndex n))

/-- The map from the initial index. -/
def fromInitial (U : Index n) : initialIndex n ⟶ U :=
  (Semiadditive.zeroMap _ _, (toZero U.2.unop).op)

/-- The map from the initial index is the only one. -/
theorem fromInitial_comp {U V : Index n} (f : U ⟶ V) : fromInitial U ≫ f = fromInitial V :=
  Prod.ext (Subsingleton.elim _ _)
    (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))

/-- A vertex at the initial index gives a base point of a diagram. -/
noncomputable def basePoint {F : Diagram n} (v : (F.obj (initialIndex n)) _⦋0⦌) :
    (Functor.const (Index n)).obj (𝟙_ SSet.{0}) ⟶ F where
  app U := SSet.const v ≫ F.map (fromInitial U)
  naturality U V f := by
    show 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.assoc, ← F.map_comp, fromInitial_comp]

/-- A diagram read with no label, at every index. -/
abbrev atOrigin (F : Diagram n) : Diagram n :=
  ((((Functor.const SegalGamma).obj Semiadditive.origin).prod
    (𝟭 (Fin n → SimplexCategory)ᵒᵖ)) ⋙ F)

/-- Forgetting all labels. -/
def dropLabels (F : Diagram n) : F ⟶ atOrigin F where
  app U := F.map ((Semiadditive.zeroMap U.1 Semiadditive.origin, 𝟙 U.2) :
    U ⟶ (Semiadditive.origin, U.2))
  naturality U V f := by
    show F.map f ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Prod.ext ((Semiadditive.comp_zeroMap _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The empty labelling of bordisms without labels. -/
def noLabels (F : Diagram n) : atOrigin F ⟶ F where
  app U := F.map ((Semiadditive.zeroMap Semiadditive.origin U.1, 𝟙 U.2) :
    (Semiadditive.origin, U.2) ⟶ U)
  naturality U V f := by
    show F.map _ ≫ F.map _ = F.map _ ≫ F.map f
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Prod.ext ((Category.id_comp _).trans (Semiadditive.zeroMap_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

namespace Colouring

variable {D : FieldType n} (χ : Colouring D c)

/-- The bordisms of one colour, as a subdiagram. -/
noncomputable def colourSub (t : Fin c) : Sub (Opens.fieldBord D) :=
  Sub.ofMem (fun {_ _} σ => χ.HasColour t σ) (fun _ _ h => HasColour.reindex χ t h _ _ _)
    fun _ _ _ h => HasColour.reindex χ t (HasColour.reindex χ t h _ _ _) _ _ _

/-- Keeping one colour, on the diagram of bordisms. -/
noncomputable def keepDiagram (t : Fin c) : Opens.fieldBord D ⟶ Opens.fieldBord D :=
  Functor.uncurry.map (Functor.whiskerLeft HigherCat.Bridge.toCanonGamma
    (Functor.curry.map (χ.keep t)))

/-- Keeping one colour, onto the bordisms of that colour. -/
noncomputable def toColour (t : Fin c) : Opens.fieldBord D ⟶ (χ.colourSub t).toDiagram :=
  Sub.lift (χ.keepDiagram t) (χ.colourSub t) fun z => χ.hasColour_keep t z

/-- Keeping a colour fixes the bordisms of that colour. -/
theorem ι_toColour (t : Fin c) : (χ.colourSub t).ι ≫ χ.toColour t = 𝟙 _ :=
  NatTrans.ext (funext fun U => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext ((χ.relabel_congr σ.1 _ _ _ fun β p hp => by
      rw [keepLabel, if_pos (σ.2 _)]).trans (χ.relabel_id σ.1)))

/-- Dropping all labels and labelling again by nothing leaves no point. -/
theorem map_zero_part (U : Index n) {L : SimplexCategoryᵒᵖ}
    (σ : ((Opens.fieldBord D).obj U).obj L) (γ : Fin (Semiadditive.rank U.1))
    (p : Point n L.unop.len) :
    p ∉ ((((dropLabels (Opens.fieldBord D)).app U ≫ (noLabels (Opens.fieldBord D)).app U).app L σ :
      StructuredFamily (fieldStructure D) _ _ _)).family.part γ := by
  rintro ⟨-, δ, -, -, β, -, -, δ', -, -⟩
  exact δ'.elim0

/-- Keeping another colour of a bordism of colour `t` leaves no point. -/
theorem ι_toColour_of_ne {t t' : Fin c} (h : t' ≠ t) :
    (χ.colourSub t).ι ≫ χ.toColour t' =
      (χ.colourSub t).ι ≫ dropLabels (Opens.fieldBord D) ≫ noLabels (Opens.fieldBord D) ≫
        χ.toColour t' := by
  refine NatTrans.ext (funext fun U => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun σ => Subtype.ext ?_)
  refine Colouring.eq_of_mem_iff ?_ (fun γ p => iff_of_false ?_ ?_) fun p hp => ?_
  · simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, dropLabels, noLabels]
    erw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
    show IntervalGrid.reindex σ.1.family.intervals (fun _ => OrderHom.id) (𝟙 _) =
      IntervalGrid.reindex (IntervalGrid.reindex (IntervalGrid.reindex σ.1.family.intervals
        (fun _ => OrderHom.id) (𝟙 _)) (fun _ => OrderHom.id) (𝟙 _)) (fun _ => OrderHom.id) (𝟙 _)
    simp [IntervalGrid.reindex_id]
  · intro hp
    obtain ⟨-, β, hq, hβ⟩ := (χ.mem_part_relabel σ.1 _ _ _).1 hp
    simp [keepLabel, σ.2 _, h.symm] at hβ
  · intro hp
    obtain ⟨-, β, hq, -⟩ := (χ.mem_part_relabel _ _ _ _).1 hp
    exact map_zero_part U σ.1 β _ hq
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    obtain ⟨-, β, hq, hβ⟩ := (χ.mem_part_relabel σ.1 _ _ _).1 hγ
    simp [keepLabel, σ.2 _, h.symm] at hβ

/-- The base point of the bordisms of one colour: the empty bordism. -/
noncomputable def colourBase (t : Fin c) :
    (Functor.const (Index n)).obj (𝟙_ SSet.{0}) ⟶ (χ.colourSub t).toDiagram :=
  basePoint (F := Opens.fieldBord D) (emptyPoint D) ≫ χ.toColour t

/-- The levels without labels of all bordisms are weakly contractible. -/
theorem isWeakEquivalence_toUnit_origin (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((Opens.fieldBord D).obj (Semiadditive.origin, k))) := by
  have h0 := (HigherCat.Bridge.isSymmetricMonoidal_ofGammaSpace
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure D)).2 0 k
  let F := fun _ : Fin 0 =>
    ((HigherCat.Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure D))).obj
      (1 : ℕ)).obj k
  have : IsIso (toUnit (∏ᶜ F)) := ⟨⟨Pi.lift fun i => i.elim0,
    Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩⟩
  exact (h0.comp (isWeakEquivalence_of_isIso (toUnit (∏ᶜ F)))).of_homotopyClass_eq
    (congrArg HomotopyClass.mk (toUnit_unique _ _))

/-- A bordism of colour `t` beside the bordisms without labels. -/
noncomputable abbrev withEmpty (t : Fin c) : Diagram n :=
  (χ.colourSub t).toDiagram ⊗ atOrigin (Opens.fieldBord D)

/-- Forgetting bordisms without labels is a levelwise weak equivalence. -/
theorem isWeakEquivalence_fst_withEmpty (t : Fin c) (U : Index n) :
    IsWeakEquivalence ((fst (χ.colourSub t).toDiagram (atOrigin (Opens.fieldBord D))).app U) := by
  have h : Canon.IsWeakEquivalence
      (toUnit ((Opens.fieldBord D).obj (Semiadditive.origin, U.2))) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toUnit_origin U.2)
  have e : (fst (χ.colourSub t).toDiagram (atOrigin (Opens.fieldBord D))).app U =
      ((χ.colourSub t).toDiagram.obj U) ◁
        toUnit ((Opens.fieldBord D).obj (Semiadditive.origin, U.2)) ≫ (ρ_ _).hom := by
    rw [CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst]
    rfl
  rw [e]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (h.whiskerLeft _)).comp
    (isWeakEquivalence_of_isIso _)

/-- A bordism of colour `t` beside one without labels, in the product of the colours. -/
noncomputable def withEmptyToProd (t : Fin c) :
    χ.withEmpty t ⟶ Semiadditive.prodDiagram fun t' => (χ.colourSub t').toDiagram :=
  prodLift _ fun t' => if h : t' = t then fst _ _ ≫ eqToHom (h ▸ rfl)
    else snd _ _ ≫ noLabels (Opens.fieldBord D) ≫ χ.toColour t'

/-- Keeping each colour, into the product of the colours. -/
noncomputable def toColours :
    Opens.fieldBord D ⟶ Semiadditive.prodDiagram fun t => (χ.colourSub t).toDiagram :=
  prodLift _ χ.toColour

/-- Keeping each colour is a weak equivalence at every index. -/
theorem isWeakEquivalence_toColours (U : Index n) : IsWeakEquivalence (χ.toColours.app U) :=
  χ.isWeakEquivalence_pi_lift_toPart (HigherCat.Bridge.toCanonGamma.obj U.1, U.2)

/-- The bordisms of one colour have weakly contractible levels without labels. -/
theorem isWeakEquivalence_toUnit_colourSub_origin (t : Fin c)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((χ.colourSub t).toDiagram.obj (Semiadditive.origin, k))) :=
  χ.isWeakEquivalence_toUnit_colourPart_zero t k

/-- The empty bordisms beside those of colour `t` compare the inclusion with the axis. -/
theorem exists_lifts (t : Fin c) : ∃ f g : (χ.colourSub t).toDiagram ⟶ χ.withEmpty t,
    f ≫ fst _ _ = 𝟙 _ ∧ g ≫ fst _ _ = 𝟙 _ ∧
      f ≫ χ.withEmptyToProd t = (χ.colourSub t).ι ≫ χ.toColours ∧
      g ≫ χ.withEmptyToProd t =
        Semiadditive.axisIncl (fun t' => (χ.colourSub t').toDiagram) χ.colourBase t := by
  let b : (χ.colourSub t).toDiagram ⟶ atOrigin (Opens.fieldBord D) :=
    toUnit _ ≫ basePoint (F := Opens.fieldBord D) (emptyPoint D) ≫ dropLabels (Opens.fieldBord D)
  refine ⟨lift (𝟙 _) ((χ.colourSub t).ι ≫ dropLabels _), lift (𝟙 _) b,
    CartesianMonoidalCategory.lift_fst _ _, CartesianMonoidalCategory.lift_fst _ _,
    Semiadditive.prodDiagram_hom_ext _ fun t' => ?_,
    Semiadditive.prodDiagram_hom_ext _ fun t' => ?_⟩
  · rw [Category.assoc, Category.assoc, withEmptyToProd, toColours, prodLift_prodProj,
      prodLift_prodProj]
    by_cases h : t' = t
    · subst h
      rw [dif_pos rfl, eqToHom_refl, Category.comp_id, CartesianMonoidalCategory.lift_fst,
        χ.ι_toColour]
    · rw [dif_neg h, CartesianMonoidalCategory.lift_snd_assoc, Category.assoc,
        χ.ι_toColour_of_ne h]
  · rw [Category.assoc, withEmptyToProd, prodLift_prodProj]
    by_cases h : t' = t
    · subst h
      rw [dif_pos rfl, eqToHom_refl, Category.comp_id, CartesianMonoidalCategory.lift_fst,
        Semiadditive.axisIncl_prodProj]
    · rw [dif_neg h, CartesianMonoidalCategory.lift_snd_assoc]
      refine NatTrans.ext (funext fun U => ?_)
      rw [Semiadditive.axisIncl_prodProj_of_ne _ _ h U]
      show (toUnit _ ≫ (SSet.const (emptyPoint D) ≫ (Opens.fieldBord D).map (fromInitial U)) ≫
        (Opens.fieldBord D).map _) ≫ (Opens.fieldBord D).map _ ≫ (χ.toColour t').app U =
          toUnit _ ≫ (SSet.const (emptyPoint D) ≫ (Opens.fieldBord D).map (fromInitial U)) ≫
            (χ.toColour t').app U
      simp only [Category.assoc, ← Functor.map_comp_assoc, fromInitial_comp]

/-- **Finitely many colours.** The disjoint union of the bordisms of one colour maps locally to
all bordisms. -/
theorem isLocal_sigmaDesc_colourSub : IsLocal (sigmaDesc fun t => (χ.colourSub t).ι) := by
  refine isLocal_sigmaDesc_of_axes χ.colourBase
    (fun t k => χ.isWeakEquivalence_toUnit_colourSub_origin t k) _ χ.toColours
    χ.isWeakEquivalence_toColours fun C hC t => ?_
  obtain ⟨f, g, hf, hg, hf', hg'⟩ := χ.exists_lifts t
  rw [← hf', ← hg', Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
  exact HomotopyClass.mk_comp_congr_right _
    (mk_precomp_eq_of_sections hC hf hg (χ.isWeakEquivalence_fst_withEmpty t))

end Colouring

end CobordismLow.Coproduct
