import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo
import Canon.CobordismGeneral.Values.Proofs.Targets.Retraction

/-!
# Extension relative to the ends of a first direction

An extension property which holds in every target in `m` directions, for classes kept by maps of
targets, holds in `m + 1` directions for the product with an edge relative to its two ends.  For
the classes over the edge give those over each end, so the ends are filled first, and extension
over the whole product then passes to what is left.

## Main definitions

* `CobordismGeneral.Values.IsNaturalClass T`: classes kept by maps of complete targets.
* `CobordismGeneral.Values.edgeClasses T`: the classes read at the edge.
* `CobordismGeneral.Values.edgeCorner s`, `edgeToCorner s`: a subdiagram with the ends added.

## Main results

* `CobordismGeneral.Values.extendsOver_extrude`: extension read at a simplex.
* `CobordismGeneral.Values.extendsOver_edgeCorner`: **extension relative to the ends.**
-/

open CategoryTheory MonoidalCategory Opposite Limits HigherCat CobordismLow
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {m : ℕ}

/-- A family of classes of maps out of `X` kept by maps of fibrant complete targets. -/
def IsNaturalClass {X : Local.Diagram m}
    (T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace X Z))) : Prop :=
  ∀ ⦃Z Z' : Local.Diagram m⦄ (φ : Z ⟶ Z'), Canon.IsInjectivelyFibrant Z →
    IsSymmetricMonoidalComplete (Functor.curry.obj Z) → Canon.IsInjectivelyFibrant Z' →
      IsSymmetricMonoidalComplete (Functor.curry.obj Z') →
        ∀ c ∈ T Z, SSet.mapπ₀ (mapSpace.postcomp X φ) c ∈ T Z'

/-- The model read at a simplex of the first direction is a fibrant complete target. -/
theorem isInjectivelyFibrant_and_complete_fixIndex {Z : Local.Diagram (m + 1)}
    (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (q : SimplexCategory) : Canon.IsInjectivelyFibrant (fixIndex q m ⋙ Z) ∧
      IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex q m ⋙ Z)) :=
  ⟨isInjectivelyFibrant_fixIndex hF q,
    curry_fixIndex q Z ▸ isSymmetricMonoidalComplete_fixFirst hZ q⟩

/-- The classes read at a simplex of the first direction. -/
def extrudeClasses (q : SimplexCategory) {X : Local.Diagram m}
    (T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace X Z))) (Z : Local.Diagram (m + 1)) :
    Set (SSet.π₀ (mapSpace ((extrude q m).obj X) Z)) :=
  SSet.mapπ₀ (extrudeMaps q X Z).hom ⁻¹' T (fixIndex q m ⋙ Z)

/-- **An extension in every target gives one read at a simplex of the first direction.** -/
theorem extendsOver_extrude {X W : Local.Diagram m} {α : X ⟶ W}
    {T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace X Z))} (hT : IsNaturalClass T)
    (h : ∀ C, IsSymmetricMonoidalComplete C → Local.ExtendsOver C (T (Local.model C)) α)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)} (hC : IsSymmetricMonoidalComplete C)
    (q : SimplexCategory) :
    Local.ExtendsOver C (extrudeClasses q T (Local.model C)) ((extrude q m).map α) := by
  intro A B i _ u v e hv
  obtain ⟨hF, hc⟩ := isInjectivelyFibrant_and_complete_fixIndex (Local.isInjectivelyFibrant_model
    (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      (Local.isSymmetricMonoidalComplete_curry_model hC) q
  obtain ⟨w, hw, hw'⟩ := exists_lift_of_extendsOver hF (h _ hc) i
    (u ≫ (extrudeMaps q W _).hom) (v ≫ (extrudeMaps q X _).hom)
    (by rw [Category.assoc, extrudeMaps_precomp, ← Category.assoc, e, Category.assoc])
    fun b ↦ by
      have hb := hT (unitModel _) hF hc
        (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hc))
        (Local.isSymmetricMonoidalComplete_curry_model hc) _ (hv b)
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hb
      exact hb
  refine ⟨w ≫ (extrudeMaps q W _).inv, ?_, ?_⟩
  · rw [← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · refine (cancel_mono (extrudeMaps q X _).hom).1 ?_
    rw [Category.assoc, Category.assoc, ← extrudeMaps_precomp, Iso.inv_hom_id_assoc, hw']

/-- An extension after another is one when the composite is. -/
theorem extendsOver_of_comp {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : Local.IsTarget C) {X Y W : Local.Diagram N} {α : X ⟶ Y} {β : Y ⟶ W} [Mono α] [Mono β]
    {T : Set (SSet.π₀ (mapSpace X (Local.model C)))} (hα : Local.ExtendsOver C T α)
    (h : Local.ExtendsOver C T (α ≫ β)) :
    Local.ExtendsOver C (Local.classesOver α T) β := by
  refine (Local.extendsOver_iff hC β _).2 ((Canon.IsWeakEquivalence.comp_iff_left
    ((Local.extendsOver_iff hC α T).1 hα)).1 ?_)
  have hS : Local.classesOver β (Local.classesOver α T) =
      Local.classesOver (C := C) (α ≫ β) T := Set.ext fun c ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver, Local.mk_mem_classesOver, Local.mk_mem_classesOver,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
  have key : ∀ (S : Set (SSet.π₀ (mapSpace W (Local.model C))))
      (hS : S = Local.classesOver (α ≫ β) T)
      (f : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0})),
      f ≫ (componentsSubcomplex _ T).ι =
        (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (α ≫ β) (Local.model C) →
      Canon.IsWeakEquivalence f := by
    rintro S rfl f hf
    rw [show f = Local.restrictOver (α ≫ β) T from
      (cancel_mono (componentsSubcomplex _ T).ι).1 (hf.trans (Local.restrictOver_ι _ _).symm)]
    exact (Local.extendsOver_iff hC _ T).1 h
  exact key _ hS _ (by
    rw [Category.assoc, Local.restrictOver_ι, ← Category.assoc, Local.restrictOver_ι,
      Category.assoc, ← Canon.mapSpace.precomp_comp])

variable {W : Local.Diagram m}

/-- The subdiagram of the product with an edge of the simplices at an end or in `s`. -/
def edgeCorner (s : Local.Sub W) : Local.Sub ((extrude (.mk 1) m).obj W) :=
  Local.Sub.ofMem (fun z ↦
    (∃ x, ∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) ∨ s.Mem z.2)
    (fun f _ h ↦ h.imp id fun h ↦ s.mem_map f h)
    fun a _ _ h ↦ h.imp (fun ⟨x, hx⟩ ↦ ⟨x, fun _ ↦ hx _⟩) fun h ↦
      s.mem_app ((tailIndex m).map a) h

/-- The subdiagram of the product with an edge of the simplices in `s` or at the first end. -/
def edgeFirst (s : Local.Sub W) : Local.Sub ((extrude (.mk 1) m).obj W) :=
  Local.Sub.ofMem (fun z ↦
    (∀ k, SimplexCategory.Hom.toOrderHom z.1 k = (0 : Fin 2)) ∨ s.Mem z.2)
    (fun f _ h ↦ h.imp id fun h ↦ s.mem_map f h)
    fun a _ _ h ↦ h.imp (fun hx _ ↦ hx _) fun h ↦ s.mem_app ((tailIndex m).map a) h

/-- The subdiagram of the product with an edge of the simplices in `s`. -/
def edgeSide (s : Local.Sub W) : Local.Sub ((extrude (.mk 1) m).obj W) :=
  Local.Sub.ofMem (fun z ↦ s.Mem z.2)
    (fun f _ h ↦ s.mem_map f h)
    fun a _ _ h ↦ s.mem_app ((tailIndex m).map a) h

/-- The product of the edge with `s`, in the subdiagram on its simplices. -/
def edgeToSide (s : Local.Sub W) :
    (extrude (.mk 1) m).obj s.toDiagram ⟶ (edgeSide s).toDiagram :=
  Local.Sub.lift ((extrude (.mk 1) m).map s.ι) (edgeSide s) fun z ↦ z.2.2

/-- The side lies in the corner. -/
theorem edgeSide_le_edgeCorner (s : Local.Sub W) : edgeSide s ≤ edgeCorner s :=
  fun _ _ _ h ↦ Or.inr h

/-- The product of the edge with `s`, in the corner. -/
def edgeToCorner (s : Local.Sub W) :
    (extrude (.mk 1) m).obj s.toDiagram ⟶ (edgeCorner s).toDiagram :=
  edgeToSide s ≫ Local.Sub.homOfLE (edgeSide_le_edgeCorner s)

instance isIso_edgeToSide (s : Local.Sub W) : IsIso (edgeToSide s) :=
  Local.Sub.isIso_lift ((extrude (.mk 1) m).map s.ι) (edgeSide s) (fun z ↦ z.2.2)
    (fun {_ _} _ _ e ↦ Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg Prod.snd e :)))
    fun z hz ↦ ⟨(z.1, ⟨z.2, hz⟩), rfl⟩

instance mono_edgeToCorner (s : Local.Sub W) : Mono (edgeToCorner s) :=
  mono_comp _ _

/-- The classes on the edge, on the whole of what it is glued to. -/
def cornerClasses (s : Local.Sub W)
    (T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace s.toDiagram Z)))
    (Z : Local.Diagram (m + 1)) : Set (SSet.π₀ (mapSpace (edgeCorner s).toDiagram Z)) :=
  SSet.mapπ₀ (mapSpace.precomp (edgeToCorner s) Z) ⁻¹' extrudeClasses (.mk 1) T Z

/-- Adding an end which meets what is there in `s` is a cobase change of `s` in the target's
space at that end. -/
theorem exists_isPushout_addEnd {s : Local.Sub W} (x : Fin 2)
    {V V' : Local.Sub ((extrude (.mk 1) m).obj W)} (hle : V ≤ V') (hV : edgeSide s ≤ V)
    (hend : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      (∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) → V'.Mem z)
    (hmeet : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      (∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) → V.Mem z → s.Mem z.2)
    (hcover : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      V'.Mem z → V.Mem z ∨ ∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) :
    ∃ b : (extrude (.mk 0) m).obj W ⟶ V'.toDiagram,
      Mono (headMap (SimplexCategory.const (.mk 0) (.mk 1) x) s.toDiagram ≫ edgeToSide s ≫
        Local.Sub.homOfLE hV) ∧
      IsPushout (headMap (SimplexCategory.const (.mk 0) (.mk 1) x) s.toDiagram ≫ edgeToSide s ≫
          Local.Sub.homOfLE hV)
        ((extrude (.mk 0) m).map s.ι) (Local.Sub.homOfLE hle) b := by
  let g : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.const _ _ x
  let φ := headMap g W
  have hφ : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 0) m).obj W).obj d).obj l) k,
      SimplexCategory.Hom.toOrderHom ((φ.app d).app l z).1 k = x := fun _ _ ↦ rfl
  have sq := Local.Sub.isPushout_attach φ hle (fun z ↦ hend _ (hφ z))
    (fun z hz ↦ (hcover z hz).imp id fun hk ↦
      ⟨(SimplexCategory.const _ _ 0, z.2), Prod.ext
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ (hk k).symm))) rfl⟩)
    fun {_ _} _ _ _ _ e ↦
      Prod.ext (SimplexCategory.isTerminalZero.hom_ext _ _) (congrArg Prod.snd e :)
  let e : (extrude (.mk 0) m).obj s.toDiagram ⟶ (Local.Sub.preimage φ V).toDiagram :=
    Local.Sub.lift ((extrude (.mk 0) m).map s.ι) _ fun z ↦ hV _ z.2.2
  have : IsIso e := Local.Sub.isIso_lift _ _ _
    (fun {_ _} _ _ h ↦ Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :)))
    fun z hz ↦ ⟨(z.1, ⟨z.2, hmeet _ (hφ z) hz⟩), rfl⟩
  have sq' := (IsPushout.of_horiz_isIso ⟨(Category.comp_id _).symm⟩ :
    IsPushout e ((extrude (.mk 0) m).map s.ι) (Local.Sub.preimage φ V).ι (𝟙 _)).paste_horiz sq
  let a := headMap g s.toDiagram ≫ edgeToSide s ≫ Local.Sub.homOfLE hV
  have ea : e ≫ Local.Sub.lift ((Local.Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2) = a :=
    (cancel_mono V.ι).1 rfl
  rw [ea] at sq'
  have : ∀ d, Mono (a.app d) := fun d ↦
    have : ∀ l, Mono ((a.app d).app l) := fun l ↦ (mono_iff_injective _).2 fun z z' h ↦
      Prod.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
        (Subtype.ext (congrArg (fun w ↦ w.1.2) h :))
    NatTrans.mono_of_mono_app _
  exact ⟨_, NatTrans.mono_of_mono_app a, sq'⟩

/-- Adding an end: what is there meets the end in `s`, so it extends over the classes that
restrict to those of the edge. -/
theorem extendsOver_addEnd {s : Local.Sub W}
    {T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace s.toDiagram Z))} (hT : IsNaturalClass T)
    (h : ∀ C, IsSymmetricMonoidalComplete C → Local.ExtendsOver C (T (Local.model C)) s.ι)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)} (hC : IsSymmetricMonoidalComplete C)
    (x : Fin 2) {V V' : Local.Sub ((extrude (.mk 1) m).obj W)} (hle : V ≤ V')
    (hV : edgeSide s ≤ V)
    (hend : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      (∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) → V'.Mem z)
    (hmeet : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      (∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) → V.Mem z → s.Mem z.2)
    (hcover : ∀ {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
      (z : (((extrude (.mk 1) m).obj W).obj d).obj l),
      V'.Mem z → V.Mem z ∨ ∀ k, SimplexCategory.Hom.toOrderHom z.1 k = x) :
    Local.ExtendsOver C
      (Local.classesOver (edgeToSide s ≫ Local.Sub.homOfLE hV)
        (extrudeClasses (.mk 1) T (Local.model C)))
      (Local.Sub.homOfLE hle) := by
  let g : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.const _ _ x
  obtain ⟨b, -, sq'⟩ := exists_isPushout_addEnd x hle hV hend hmeet hcover
  refine Local.ExtendsOver.of_isPushout sq' (extendsOver_extrude hT h hC _) fun c hc ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have hy := Local.mk_mem_classesOver.1 hc
  obtain ⟨hF, hc₁⟩ := isInjectivelyFibrant_and_complete_fixIndex (Local.isInjectivelyFibrant_model
    (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      (Local.isSymmetricMonoidalComplete_curry_model hC) (.mk 1)
  obtain ⟨hF₀, hc₀⟩ := isInjectivelyFibrant_and_complete_fixIndex
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
      (Local.isSymmetricMonoidalComplete_curry_model hC) (.mk 0)
  have key := hT (Functor.whiskerRight (fixIndexMap g m) (Local.model C)) hF hc₁ hF₀ hc₀ _ hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← extrudeMaps_headMap,
    ← NatTrans.comp_app_apply, ← Category.assoc, ← Canon.mapSpace.precomp_comp] at key
  rw [Local.mk_mem_classesOver, extrudeClasses, Set.mem_preimage, SSet.mapπ₀_mk]
  exact key

/-- **Extension relative to the ends.**  An extension of `s` to `W` in every target, for natural
classes, gives one of the edge times `s` with the ends to the edge times `W`. -/
theorem extendsOver_edgeCorner {s : Local.Sub W}
    {T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace s.toDiagram Z))} (hT : IsNaturalClass T)
    (h : ∀ C, IsSymmetricMonoidalComplete C → Local.ExtendsOver C (T (Local.model C)) s.ι)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1)} (hC : IsSymmetricMonoidalComplete C) :
    Local.ExtendsOver C (cornerClasses s T (Local.model C)) (edgeCorner s).ι := by
  have hC' := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let T₁ := extrudeClasses (.mk 1) T (Local.model C)
  have h₁ : edgeSide s ≤ edgeFirst s := fun _ _ _ h ↦ Or.inr h
  have h₂ : edgeFirst s ≤ edgeCorner s := fun _ _ _ h ↦ h.imp (fun hk ↦ ⟨0, hk⟩) id
  have ha := extendsOver_addEnd hT h hC 0 h₁ le_rfl (fun _ hk ↦ Or.inl hk) (fun _ _ hs ↦ hs)
    fun _ hz ↦ hz.symm
  have hb := extendsOver_addEnd hT h hC 1 h₂ h₁
    (fun _ hk ↦ Or.inl ⟨_, hk⟩)
    (fun z hk hz ↦ hz.resolve_left fun h0 ↦ absurd ((hk 0).symm.trans (h0 0)) (by decide))
    fun z hz ↦ by
      rcases hz with ⟨x, hx⟩ | hs
      · match x, hx with
        | (0 : Fin 2), hx => exact Or.inl (Or.inl hx)
        | (1 : Fin 2), hx => exact Or.inr hx
      · exact Or.inl (Or.inr hs)
  have hside : edgeToSide s ≫ Local.Sub.homOfLE (le_refl (edgeSide s)) = edgeToSide s := rfl
  rw [hside] at ha
  have hiso : Local.ExtendsOver C T₁ (edgeToSide s) :=
    Local.ExtendsOver.of_isLocal hC' (Local.isLocal_of_isIso _)
  have hfirst : Local.ExtendsOver C T₁ (edgeToSide s ≫ Local.Sub.homOfLE h₁) := hiso.comp ha
  have hcorner : Local.ExtendsOver C T₁
      ((edgeToSide s ≫ Local.Sub.homOfLE h₁) ≫ Local.Sub.homOfLE h₂) := hfirst.comp hb
  exact extendsOver_of_comp hC' (α := edgeToCorner s) hcorner (extendsOver_extrude hT h hC _)

end CobordismGeneral.Values
