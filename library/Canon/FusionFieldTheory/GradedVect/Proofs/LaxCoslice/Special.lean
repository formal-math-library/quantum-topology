import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Segal

/-!
# The total simplicial space is symmetric monoidal

The copies of the triangle at one label map locally to the triangle at `r` labels: they cover its
faces with at most one label, and every other face has a local boundary. So for a target the
Segal maps of `Γ` of the total simplicial space are weak equivalences, and for a cartesian target
it is a symmetric monoidal Segal space.

## Main results

* `FusionFieldTheory.Codiagonal.isLocal_sigmaDesc_shapeMap`.
* `FusionFieldTheory.Codiagonal.isSymmetricMonoidal_obj`.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits
open CobordismLow.Local (Face Index part part_mono faceMap face IsTarget IsLocal model Sub
  sigmaDiagram sigmaDesc sigmaMap sigmaι allVertices singleLabel)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {r : ℕ} {n : SimplexCategory}

/-- The map of indices which keeps one label. -/
abbrev labelHom (r : ℕ) (n : SimplexCategory) (β : Fin r) :
    simplexIndex r n ⟶ simplexIndex 1 n :=
  (SegalGamma.segalMorphism r β, 𝟙 _)

/-- The value of the inclusion of the triangle at one label. -/
theorem shapeMap_labelHom_app_val (β : Fin r) (d : Index 2) (l : SimplexCategoryᵒᵖ)
    (y : (((part (triangle 1 n)).toDiagram).obj d).obj l) :
    (((shapeMap (labelHom r n β)).app d).app l y).1 =
      ((faceMap (allVertices (plane n)) (singleLabel β)).app d).app l y.1 :=
  congrArg (fun g : Index.mk r (plane n) ⟶ Index.mk 1 (plane n) ↦ g ≫ y.1)
    (CobordismLow.Local.faceHom_singleLabel β).symm

/-- The face of the inclusion of a simplex of the triangle at one label. -/
theorem face_shapeMap_labelHom (β : Fin r) (d : Index 2) (l : SimplexCategoryᵒᵖ)
    (y : (((part (triangle 1 n)).toDiagram).obj d).obj l) :
    face (d := d) (((shapeMap (labelHom r n β)).app d).app l y).1 =
      ((face (d := d) y.1).1, (face (d := d) y.1).2.map (singleLabel β)) :=
  ((congrArg (face (d := d)) (shapeMap_labelHom_app_val β d l y)).trans
    (CobordismLow.Local.face_faceHom_comp (d := d) _ _ y.1)).trans
      (Prod.ext (funext fun _ ↦ Finset.map_refl) rfl)

/-- The faces of the triangle without labels. -/
def unlabelled (r : ℕ) (n : SimplexCategory) : LowerSet (Face r (plane n)) :=
  triangle r n ⊓ CobordismLow.Local.noLabels r (plane n)

/-- The faces of the triangle with at most one label. -/
def thinTriangle (r : ℕ) (n : SimplexCategory) : LowerSet (Face r (plane n)) :=
  triangle r n ⊓ CobordismLow.Local.thin r (plane n)

/-- The empty diagram is local in the unlabelled part of the triangle. -/
theorem isLocal_bot_unlabelled (r : ℕ) (n : SimplexCategory) :
    IsLocal (Sub.homOfLE (part_mono (bot_le : (⊥ : LowerSet (Face r (plane n))) ≤
      unlabelled r n))) :=
  CobordismLow.Local.isLocal_part_of_boundary bot_le fun G hG _ _ ↦
    CobordismLow.Local.isLocal_boundary
      (by simp [show G.2 = ∅ from hG.2]) _

/-- The triangles at single labels map locally to the part of the triangle with at most one
label. -/
theorem isLocal_sigmaDesc_shapeMap (r : ℕ) (n : SimplexCategory) :
    IsLocal (sigmaDesc fun β : Fin r ↦ shapeMap (labelHom r n β)) := by
  let φ := sigmaDesc fun β : Fin r ↦ shapeMap (labelHom r n β) ≫ (part (triangle r n)).ι
  let V := part (unlabelled r n)
  let W := part (thinTriangle r n)
  have hface : ∀ {d : Index 2} {l} (β : Fin r)
      (y : (((part (triangle 1 n)).toDiagram).obj d).obj l),
      face (d := d) ((φ.app d).app l ⟨β, y⟩) =
        ((face (d := d) y.1).1, (face (d := d) y.1).2.map (singleLabel β)) :=
    fun {d l} β y ↦ face_shapeMap_labelHom β d l y
  have hφ : ∀ {d : Index 2} {l}
      (z : ((sigmaDiagram fun _ : Fin r ↦ (part (triangle 1 n)).toDiagram).obj d).obj l),
      W.Mem ((φ.app d).app l z) := by
    rintro d l ⟨β, y⟩
    refine (congrArg (· ∈ thinTriangle r n) (hface β y)).mpr ⟨y.2, ?_⟩
    exact (Finset.card_map _).trans_le (Finset.card_le_univ _)
  have hVW : unlabelled r n ≤ thinTriangle r n := inf_le_inf le_rfl fun G hG ↦ by
    change G.2.card ≤ 1
    simp [show G.2 = ∅ from hG]
  have hWT : thinTriangle r n ≤ triangle r n := inf_le_left
  have hpre : ∀ {d : Index 2} {l} (β : Fin r)
      (y : (((part (triangle 1 n)).toDiagram).obj d).obj l),
      V.Mem ((φ.app d).app l ⟨β, y⟩) ↔ (face (d := d) y.1).2 = ∅ := fun {d l} β y ↦
    (iff_of_eq (congrArg (· ∈ unlabelled r n) (hface β y))).trans
      ⟨fun h ↦ Finset.map_eq_empty.1 h.2, fun h ↦ ⟨y.2, Finset.map_eq_empty.2 h⟩⟩
  have sq := Sub.isPushout_attach φ (part_mono hVW) hφ (fun {d l} z hz ↦ by
      rcases (face (d := d) z).2.eq_empty_or_nonempty with h | ⟨β, hβ⟩
      · exact Or.inl ⟨hz.1, h⟩
      · obtain ⟨g, hg⟩ := CobordismLow.Local.exists_faceHom_comp (d := d) (allVertices (plane n))
          (singleLabel β) (f := z) ⟨fun i x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩,
            fun γ hγ ↦ Finset.mem_map.2
              ⟨0, Finset.mem_univ _, (Finset.card_le_one.1 hz.2 γ hγ β hβ).symm⟩⟩
        have hgmem : face (d := d) g ∈ triangle 1 n := by
          intro a ha b hb
          refine hz.1 a ?_ b ?_ <;>
          · rw [← hg, CobordismLow.Local.face_faceHom_comp]
            exact Finset.mem_map.2 ⟨_, ‹_›, rfl⟩
        exact Or.inr ⟨⟨β, g, hgmem⟩, (shapeMap_labelHom_app_val β d l ⟨g, hgmem⟩).trans hg⟩)
    (fun {d l} y y' hy hy' e ↦ by
      obtain ⟨β, x⟩ := y
      obtain ⟨β', x'⟩ := y'
      have h := congrArg Prod.snd
        ((hface β x).symm.trans ((congrArg (face (d := d)) e).trans (hface β' x')))
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 fun h0 ↦ hy ((hpre β x).2 h0)
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1
        ((Finset.ext_iff.1 h (singleLabel β i)).1 (Finset.mem_map_of_mem _ hi))
      obtain rfl : β' = β := hj
      exact congrArg (Sigma.mk β') (Subtype.ext (CobordismLow.Local.faceHom_comp_injective
        (d := d) _ _ (((shapeMap_labelHom_app_val β' d l x).symm.trans e).trans
          (shapeMap_labelHom_app_val β' d l x')))))
  let E := part (unlabelled 1 n)
  let e := Sub.lift (sigmaMap fun _ : Fin r ↦
      Sub.homOfLE (part_mono (inf_le_left : unlabelled 1 n ≤ triangle 1 n))) (Sub.preimage φ V)
    fun {d l} z ↦ (hpre z.1 ⟨z.2.1, z.2.2.1⟩).2 z.2.2.2
  have : IsIso e := by
    refine Sub.isIso_lift _ _ _ (fun {d l} ↦ ?_) fun {d l} z hz ↦
      ⟨⟨z.1, z.2.1, z.2.2, (hpre z.1 z.2).1 hz⟩, rfl⟩
    rintro ⟨β, x⟩ ⟨β', x'⟩ h
    obtain rfl : β = β' := congrArg Sigma.fst h
    exact congrArg (Sigma.mk β)
      (Subtype.ext (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2) :))
  let a := Sub.lift ((Sub.preimage φ V).ι ≫ φ) V fun z ↦ z.2
  have ha : IsLocal a := by
    refine (CobordismLow.Local.isLocal_of_isIso e).of_comp_left ?_
    let B := part (⊥ : LowerSet (Face 1 (plane n)))
    have hB : IsLocal (sigmaMap fun _ : Fin r ↦
        Sub.homOfLE (part_mono (bot_le : (⊥ : LowerSet (Face 1 (plane n))) ≤ unlabelled 1 n))) :=
      CobordismLow.Local.isLocal_sigmaMap _ fun _ ↦ isLocal_bot_unlabelled 1 n
    refine hB.of_comp_left ?_
    let j : (sigmaDiagram fun _ : Fin r ↦ B.toDiagram) ⟶
        (part (⊥ : LowerSet (Face r (plane n)))).toDiagram :=
      { app := fun d ↦
          { app := fun l ↦ ↾fun z ↦ z.2.2.elim
            naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim }
        naturality := fun _ _ _ ↦ SSet.hom_ext fun _ ↦
          ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim }
    have : IsIso j := Sub.isIso_of_isEmpty j (fun _ _ ↦ ⟨fun z ↦ z.2.2⟩) fun _ _ ↦ ⟨fun z ↦ z.2⟩
    refine (congrArg IsLocal ?_).mp
      ((CobordismLow.Local.isLocal_of_isIso j).comp (isLocal_bot_unlabelled r n))
    exact NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ z.2.2.elim)
  have hd : IsLocal (Sub.lift φ W hφ) :=
    IsLocal.pushout_map (IsPushout.of_horiz_isIso ⟨by simp⟩ :
        IsPushout (𝟙 _) (Sub.preimage φ V).ι (Sub.preimage φ V).ι (𝟙 _)) sq
      (p := 𝟙 _) (q := a) (r := 𝟙 _) ((Category.id_comp _).trans rfl) (by simp; rfl) (sq.w.symm)
      (by simp; rfl)
      (CobordismLow.Local.isLocal_of_isIso _) ha (CobordismLow.Local.isLocal_of_isIso _)
  have hrest : IsLocal (Sub.homOfLE (part_mono hWT)) :=
    CobordismLow.Local.isLocal_part_of_boundary hWT fun G hG hGs _ ↦
      CobordismLow.Local.isLocal_boundary (fun h ↦ hGs ⟨hG, h.le⟩) _
  refine (congrArg IsLocal ?_).mp (hd.comp hrest)
  exact (cancel_mono (part (triangle r n)).ι).1 (CobordismLow.Local.sigma_hom_ext fun β ↦ rfl)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The Segal maps of `Γ` of the total simplicial space of a target are weak equivalences. -/
theorem isWeakEquivalence_segalMap_obj (hC : IsTarget C) (m : ℕ)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ ((obj C).map (SegalGamma.segalMorphism m β)).app k) := by
  obtain ⟨k, rfl⟩ : ∃ n, k = op fun _ ↦ n :=
    ⟨k.unop 0, Opposite.unop_injective (funext fun j ↦ congrArg k.unop (Subsingleton.elim j 0))⟩
  let F := sigmaDesc fun β : Fin m ↦ shapeMap (labelHom m k β)
  let X := fun _ : Fin m ↦ shapeObj (simplexIndex 1 k)
  have := CobordismLow.Local.isIso_mapSpace_sigma X (model C)
  have h := ((Bridge.isWeakEquivalence_iff _).1
    ((isLocal_sigmaDesc_shapeMap m k).isWeakEquivalence hC)).comp (isWeakEquivalence_of_isIso
      (Pi.lift fun β ↦ Canon.mapSpace.precomp (sigmaι (X := X) β) (model C)))
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp h
  refine Pi.hom_ext _ _ fun β ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ β)).trans ?_)
  refine Eq.trans ?_ (Pi.lift_π (fun β : Fin m ↦
    ((obj C).map (SegalGamma.segalMorphism m β)).app (op fun _ ↦ k)) β).symm
  rw [← Canon.mapSpace.precomp_comp]
  rfl

/-- The total simplicial space of a cartesian target is a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_obj (hC : IsTarget C) (hcart : IsCartesian C) :
    IsSymmetricMonoidal (obj C) := by
  refine ⟨fun m ↦ ⟨fun i k ↦ Subsingleton.elim (0 : Fin 1) i ▸
    isSegalSpace_slice_obj hC hcart m k, fun i k l ↦ ?_⟩, isWeakEquivalence_segalMap_obj hC⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hF : ∀ (a : Fin 1 → SimplexCategory),
      (freezeFunctor 0 k).obj a = zeroIndex 1 := fun a ↦ funext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have : IsIso ((freezeFunctor 0 k).map (toZero l)) :=
    (isIso_pi_iff _).2 fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩
  change HigherCat.IsWeakEquivalence (((obj C).obj m).map ((freezeFunctor 0 k).map (toZero l)).op)
  exact isWeakEquivalence_of_isIso _

end FusionFieldTheory.Codiagonal
