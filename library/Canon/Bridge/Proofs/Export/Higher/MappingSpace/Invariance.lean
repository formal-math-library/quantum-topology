import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Correspondence
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Mapping spaces into injectively fibrant diagrams

Over the mapping space of diagrams, in every universe: restriction along a monomorphism
into an injectively fibrant diagram is a Kan fibration, restriction along a levelwise weak
equivalence and composition with one between injectively fibrant diagrams are weak equivalences.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SimplicialPresheaf
open SSet.modelCategoryQuillen

noncomputable section

universe u

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace Export.Higher.MapSpace

variable {J : Type u} [SmallCategory J] {X X' Y Y' Z : J ⥤ SSet.{u}} {B L : SSet.{u}}

/-- The two readings of weak equivalences of simplicial sets agree. -/
theorem weakEquivalences_iff {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.weakEquivalences f ↔ Canon.IsWeakEquivalence f :=
  (HigherCat.SpecialGammaSanity.weakEquivalences_iff_isWeakEquivalence f).trans
    (HigherCat.Bridge.isWeakEquivalence_iff f).symm

/-- An injectively fibrant diagram receives extensions along acyclic monomorphisms. -/
theorem exists_extension (hZ : injectiveFibrations J (terminal.from Z)) {A B : J ⥤ SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : ∀ j, Canon.IsWeakEquivalence (i.app j)) (g : A ⟶ Z) :
    ∃ h : B ⟶ Z, i ≫ h = g := by
  have := hZ i ⟨fun j ↦ (inferInstance : Mono (i.app j)),
    fun j ↦ (weakEquivalences_iff _).2 (hi j)⟩
  have sq : CommSq g i (terminal.from Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- The source of the pushout-product of a map of diagrams and a map of simplicial sets. -/
abbrev boxObj (f : X ⟶ X') (i : B ⟶ L) : J ⥤ SSet.{u} :=
  pushout (Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i))
    (Functor.whiskerRight f (tensorRight B))

/-- The pushout-product of a map of diagrams and a map of simplicial sets. -/
def box (f : X ⟶ X') (i : B ⟶ L) : boxObj f i ⟶ X' ⋙ tensorRight L :=
  pushout.desc (Functor.whiskerRight f (tensorRight L))
    (Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i))
    (by ext j : 2; exact (whisker_exchange (f.app j) i).symm)

/-- If a map to a diagram extends along the pushout-product, restriction lifts against the second
factor. -/
theorem hasLiftingProperty_of_box (f : X ⟶ X') (i : B ⟶ L)
    (h : ∀ u : boxObj f i ⟶ Z, ∃ v, box f i ≫ v = u) :
    HasLiftingProperty i (mappingSpacePrecomp f Z) := by
  refine ⟨fun {u v} w ↦ ?_⟩
  obtain ⟨l, hl⟩ := h (pushout.desc (homEquiv v) (homEquiv u)
    (by rw [← homEquiv_comp, ← w.w, homEquiv_precomp]))
  refine CommSq.HasLift.mk' ⟨homEquiv.symm l, homEquiv.injective ?_, homEquiv.injective ?_⟩
  · rw [homEquiv_comp, Equiv.apply_symm_apply]
    have := pushout.inr _ _ ≫= hl
    rwa [box, pushout.inr_desc_assoc, pushout.inr_desc] at this
  · rw [homEquiv_precomp, Equiv.apply_symm_apply]
    have := pushout.inl _ _ ≫= hl
    rwa [box, pushout.inl_desc_assoc, pushout.inl_desc] at this

/-- The pushout-product of a monomorphism of diagrams with a horn inclusion is a levelwise
anodyne extension. -/
theorem anodyneExtensions_box_app (f : X ⟶ X') [Mono f] {i : B ⟶ L}
    (hi : SSet.modelCategoryQuillen.J i) (j : J) :
    SSet.anodyneExtensions ((box f i).app j) := by
  let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
  let b := Functor.whiskerRight f (tensorRight B)
  let sq : (curriedTensor SSet.{u}).PushoutObjObj (f.app j) i :=
    { pt := (boxObj f i).obj j
      inl := (pushout.inr a b).app j
      inr := (pushout.inl a b).app j
      isPushout := ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)).flip
      ι := (box f i).app j
      inl_ι := by
        rw [← NatTrans.comp_app, box, pushout.inr_desc]
        rfl
      inr_ι := by
        rw [← NatTrans.comp_app, box, pushout.inl_desc]
        rfl }
  exact SSet.anodyneExtensions_pushoutObjObjι sq (by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hi)

/-- Restriction along a monomorphism into an injectively fibrant diagram is a Kan fibration. -/
theorem fibration_precomp (f : X ⟶ X') [Mono f]
    (hZ : injectiveFibrations J (terminal.from Z)) : Fibration (mappingSpacePrecomp f Z) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  have := fun j ↦ Canon.mono_of_anodyneExtensions (anodyneExtensions_box_app f hi j)
  have : Mono (box f i) := NatTrans.mono_of_mono_app _
  exact hasLiftingProperty_of_box f i fun u ↦
    exists_extension hZ _ (fun j ↦ .of_anodyne (anodyneExtensions_box_app f hi j)) u

/-- The pushout-product of monomorphisms is a monomorphism. -/
theorem mono_box (f : X ⟶ X') [Mono f] (i : B ⟶ L) [Mono i] : Mono (box f i) := by
  have hf : ∀ j, Mono (f.app j) := fun j ↦ inferInstance
  have : ∀ j, Mono ((box f i).app j) := fun j ↦ by
    have : ∀ l, Mono (((box f i).app j).app l) := fun l ↦ by
      let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
      let b := Functor.whiskerRight f (tensorRight B)
      have hp := ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)).map
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l)
      have hi : Function.Injective (i.app l) := (mono_iff_injective _).1 inferInstance
      have hfl : Function.Injective ((f.app j).app l) := (mono_iff_injective _).1 inferInstance
      have : Mono ((Functor.whiskerRight f (tensorRight L)).app j |>.app l) := by
        refine (mono_iff_injective _).2 ?_
        rintro ⟨x, t⟩ ⟨x', t'⟩ h
        change ((f.app j).app l x, t) = ((f.app j).app l x', t') at h
        exact Prod.ext (hfl (congrArg Prod.fst h)) (congrArg Prod.snd h :)
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((Functor.whiskerRight f (tensorRight L)).app j).app l)
        (b' := ((Functor.whiskerLeft X' ((tensoringRight SSet.{u}).map i)).app j).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · ext ⟨x, t⟩; rfl
        · rintro ⟨x, t⟩ ⟨x', t'⟩ ⟨h, h'⟩
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h'
          exact Prod.ext h₁ h₂
        · rintro ⟨x, t⟩ ⟨x', t'⟩ h
          change ((f.app j).app l x, t) = (x', i.app l t') at h
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          exact ⟨(x, t'), Prod.ext rfl h₂.symm, Prod.ext h₁ rfl⟩
      · change (((pushout.inl a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inl_desc]
      · change (((pushout.inr a b) ≫ box f i).app j).app l = _
        rw [box, pushout.inr_desc]
      · rintro ⟨x, t⟩ ⟨x', t'⟩ _ _ h
        change (x, i.app l t) = (x', i.app l t') at h
        have h₁ := congrArg Prod.fst h
        have h₂ := hi (congrArg Prod.snd h)
        exact Prod.ext h₁ h₂
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The pushout-product of a monomorphism which is a levelwise weak equivalence with any map is a
levelwise weak equivalence. -/
theorem isWeakEquivalence_box_app {f : X ⟶ X'} [Mono f]
    (hf : ∀ j, Canon.IsWeakEquivalence (f.app j)) (i : B ⟶ L) (j : J) :
    Canon.IsWeakEquivalence ((box f i).app j) := by
  let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
  let b := Functor.whiskerRight f (tensorRight B)
  have : Mono (b.app j) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (f.app j)).1 (by simpa [b] using w =≫ CartesianMonoidalCategory.fst _ _))
    (by simpa [b] using w =≫ CartesianMonoidalCategory.snd _ _)⟩
  have : Mono (((evaluation J SSet.{u}).obj j).map b) := inferInstanceAs (Mono (b.app j))
  have h₁ := Canon.IsWeakEquivalence.of_isPushout
    ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j))
    ((hf j).whiskerRight B)
  refine (Canon.IsWeakEquivalence.comp_iff_right h₁).1 ?_
  change Canon.IsWeakEquivalence ((pushout.inl a b ≫ box f i).app j)
  rw [box, pushout.inl_desc]
  exact (hf j).whiskerRight L

/-- Restriction along an acyclic monomorphism into an injectively fibrant diagram is a trivial
fibration. -/
theorem rlp_precomp (f : X ⟶ X') [Mono f] (hf : ∀ j, Canon.IsWeakEquivalence (f.app j))
    (hZ : injectiveFibrations J (terminal.from Z)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingSpacePrecomp f Z) := fun _ _ i hi ↦ by
  have : Mono i := hi
  have := mono_box f i
  exact hasLiftingProperty_of_box f i fun u ↦
    exists_extension hZ _ (isWeakEquivalence_box_app hf i) u

/-- Restriction along a levelwise weak equivalence is a weak equivalence of mapping spaces into
an injectively fibrant diagram. -/
theorem isWeakEquivalence_precomp {f : X ⟶ X'} (hf : ∀ j, Canon.IsWeakEquivalence (f.app j))
    (hZ : injectiveFibrations J (terminal.from Z)) :
    Canon.IsWeakEquivalence (mappingSpacePrecomp f Z) := by
  -- the two ends of the cylinder
  let e : Fin 2 → (X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{u})) := fun v ↦
    { app := fun j ↦ CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
      naturality := fun _ _ a ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have he₁ : ∀ j, (e 1).app j = SSet.ι₁ := fun j ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (by simp [e])
  let c : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X :=
    { app := fun j ↦ CartesianMonoidalCategory.fst _ _
      naturality := fun _ _ a ↦ by simp }
  have hec : ∀ v, e v ≫ c = 𝟙 X := fun v ↦ by ext j : 2; simp [e, c]
  have : ∀ v, Mono (e v) := fun v ↦ mono_of_mono_fac (hec v)
  -- the mapping cylinder
  let inl := pushout.inl (e 1) f
  let inr := pushout.inr (e 1) f
  let r : pushout (e 1) f ⟶ X' := pushout.desc (c ≫ f) (𝟙 X')
    (by rw [← Category.assoc, hec, Category.id_comp, Category.comp_id])
  have hr : inr ≫ r = 𝟙 _ := pushout.inr_desc _ _ _
  have : Mono inr := mono_of_mono_fac hr
  have hinr : ∀ j, Canon.IsWeakEquivalence (inr.app j) := fun j ↦
    have : Mono (((evaluation J SSet.{u}).obj j).map (e 1)) :=
      inferInstanceAs (Mono ((e 1).app j))
    Canon.IsWeakEquivalence.of_isPushout
      ((IsPushout.of_hasPushout (e 1) f).map ((evaluation J SSet.{u}).obj j)).flip
      (show Canon.IsWeakEquivalence ((e 1).app j) from he₁ j ▸ (Canon.isWeakEquivalence_ι _).2)
  have hr' : ∀ j, Canon.IsWeakEquivalence (r.app j) := fun j ↦
    (Canon.IsWeakEquivalence.comp_iff_right (hinr j)).1
      (by rw [← NatTrans.comp_app, hr]; exact Canon.IsWeakEquivalence.id _)
  have hir : (e 0 ≫ inl) ≫ r = f := by
    rw [Category.assoc, pushout.inl_desc, ← Category.assoc, hec, Category.id_comp]
  have : Mono (e 0 ≫ inl) := by
    have : ∀ j, Mono ((e 0 ≫ inl).app j) := fun j ↦ by
      have : ∀ l, Mono (((e 0 ≫ inl).app j).app l) := fun l ↦
          (mono_iff_injective _).2 fun x y h ↦ by
        classical
        have hp := (((IsPushout.of_hasPushout (e 1) f).map ((evaluation J SSet.{u}).obj j)).map
          ((evaluation SimplexCategoryᵒᵖ (Type u)).obj l))
        -- separate the far end of the cylinder from the rest
        let s : ((X ⋙ tensorRight (Δ[1] : SSet.{u})).obj j).obj l ⟶ Option ((X.obj j).obj l) :=
          ↾fun p ↦ if ∀ k, SSet.stdSimplex.asOrderHom p.2 k = 0 then some p.1 else none
        let t : (X'.obj j).obj l ⟶ Option ((X.obj j).obj l) := ↾fun _ ↦ none
        have hst : ((e 1).app j).app l ≫ s = (f.app j).app l ≫ t := by
          refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
          refine (if_neg fun h' ↦ ?_).trans rfl
          exact Fin.succ_ne_zero (0 : Fin 1) (h' 0)
        have hd := hp.inl_desc s t hst
        have := congrArg (hp.desc s t hst) h
        have hs : ∀ z, s (((e 0).app j).app l z) = some z := fun z ↦ if_pos fun _ ↦ rfl
        refine Option.some_injective _ ((hs x).symm.trans (Eq.trans ?_ (hs y)))
        exact (ConcreteCategory.congr_hom hd _).symm.trans
          (this.trans (ConcreteCategory.congr_hom hd _))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hi : ∀ j, Canon.IsWeakEquivalence ((e 0 ≫ inl).app j) := fun j ↦
    (Canon.IsWeakEquivalence.comp_iff_left (hr' j)).1 (by rw [← NatTrans.comp_app, hir]; exact hf j)
  have hpr : Canon.IsWeakEquivalence (mappingSpacePrecomp r Z) :=
    (Canon.IsWeakEquivalence.comp_iff_left
      (.of_rlp (rlp_precomp inr hinr hZ))).1
      (by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, hr,
        SSet.KanHomotopy.mappingSpacePrecomp_id]; exact Canon.IsWeakEquivalence.id _)
  rw [← hir, SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact hpr.comp (.of_rlp (rlp_precomp _ hi hZ))

/-- The mapping space into an injectively fibrant diagram is a Kan complex. -/
theorem kanComplex_mappingSpace (hY : injectiveFibrations J (terminal.from Y)) :
    SSet.KanComplex (mappingSpace X Y) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let h := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map Λ[n + 1, i].ι)
  have (j : J) : Mono (h.app j) :=
    ⟨fun g h' w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa [h] using w =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono Λ[n + 1, i].ι).1
        (by simpa [h] using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have : Mono h := NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := exists_extension hY h
    (fun j ↦ Canon.IsWeakEquivalence.of_anodyne
      ((SSet.anodyneExtensions.horn_ι i).whiskerLeft (X.obj j)))
    (homEquiv hf.desc)
  refine ⟨homEquiv.symm v, fun j hj ↦ ?_⟩
  have : Λ[n + 1, i].ι ≫ homEquiv.symm v = hf.desc :=
    homEquiv.injective (by rw [homEquiv_comp, Equiv.apply_symm_apply, hv])
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, this]
  simp

/-- The map `X ⊗ Δ[0] ⟶ X`. -/
abbrev forgetPoint (X : J ⥤ SSet.{u}) : X ⋙ tensorRight (Δ[0] : SSet.{u}) ⟶ X where
  app _ := CartesianMonoidalCategory.fst _ _
  naturality _ _ a := by simp

/-- The map `X ⟶ X ⊗ Δ[0]`. -/
abbrev addPoint (X : J ⥤ SSet.{u}) : X ⟶ X ⋙ tensorRight (Δ[0] : SSet.{u}) where
  app j := CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from (X.obj j))
  naturality _ _ a := CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map of diagrams as a vertex of the mapping space. -/
def point (f : X ⟶ Y) : (mappingSpace X Y) _⦋0⦌ :=
  SSet.yonedaEquiv (homEquiv.symm (forgetPoint X ≫ f))

/-- A vertex of a mapping space, read as a map out of the point. -/
theorem yonedaEquiv_symm_point (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm (point f) = homEquiv.symm (forgetPoint X ≫ f) :=
  SSet.yonedaEquiv.symm_apply_apply _

/-- Every vertex of a mapping space is a map. -/
theorem point_surjective (x : (mappingSpace X Y) _⦋0⦌) : ∃ f : X ⟶ Y, point f = x := by
  refine ⟨addPoint X ≫ homEquiv (SSet.yonedaEquiv.symm x), ?_⟩
  have h : forgetPoint X ≫ addPoint X = 𝟙 _ := by
    ext j : 2
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [point, ← Category.assoc, h, Category.id_comp, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

/-- Restriction of a map, as a vertex, is composition. -/
theorem precomp_point (f : X ⟶ X') (g : X' ⟶ Y) :
    (mappingSpacePrecomp f Y).app _ (point g) = point (f ≫ g) := by
  rw [point, ← SSet.yonedaEquiv_comp, point]
  congr 1
  refine homEquiv.injective ?_
  rw [homEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext j : 2
  exact CartesianMonoidalCategory.whiskerRight_fst_assoc (f.app j) _ (g.app j)

/-- Composition of a map, as a vertex, is composition. -/
theorem postcomp_point (f : X ⟶ Y) (g : Y ⟶ Y') :
    (postcomp X g).app _ (point f) = point (f ≫ g) := by
  rw [point, ← SSet.yonedaEquiv_comp, point]
  congr 1
  refine homEquiv.injective ?_
  rw [homEquiv_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]

/-- Maps in one component of the mapping space into an injectively fibrant diagram are joined by a
homotopy of maps of diagrams. -/
theorem exists_homotopy_of_π₀_eq (hZ : injectiveFibrations J (terminal.from Z)) {u v : X ⟶ Z}
    (h : SSet.π₀.mk (point u) = SSet.π₀.mk (point v)) :
    ∃ H : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z,
      (∀ j, SSet.ι₀ ≫ H.app j = u.app j) ∧ ∀ j, SSet.ι₁ ≫ H.app j = v.app j := by
  have := kanComplex_mappingSpace (X := X) hZ
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  have key : ∀ (w : X ⟶ Z) (i : Fin 2) (j : J),
      SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm E.edge = SSet.yonedaEquiv.symm (point w) →
      X.obj j ◁ SSet.stdSimplex.δ i ≫ (homEquiv (SSet.yonedaEquiv.symm E.edge)).app j =
        CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u}) ≫ w.app j := fun w i j hs ↦ by
    have := congrArg homEquiv hs
    rw [homEquiv_comp, yonedaEquiv_symm_point, Equiv.apply_symm_apply] at this
    exact NatTrans.congr_app this j
  have hsplit : ∀ j, IsSplitEpi (CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u})) :=
    fun j ↦ ⟨⟨⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩⟩
  refine ⟨homEquiv (SSet.yonedaEquiv.symm E.edge), fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    have := hsplit j <;>
    refine (cancel_epi (CartesianMonoidalCategory.fst (X.obj j) (Δ[0] : SSet.{u}))).1 ?_
  · rw [← Category.assoc, (Canon.fst_comp_ι _).1]
    exact key u 1 j (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq])
  · rw [← Category.assoc, (Canon.fst_comp_ι _).2]
    exact key v 0 j (by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq])

/-- A homotopy of maps of diagrams gives homotopic maps of mapping spaces. -/
theorem isHomotopic_postcomp (P : J ⥤ SSet.{u}) {f g : Y ⟶ Y'}
    (G : Y ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y')
    (h₀ : ∀ j, SSet.ι₀ ≫ G.app j = f.app j) (h₁ : ∀ j, SSet.ι₁ ≫ G.app j = g.app j) :
    Canon.IsHomotopic (postcomp P f) (postcomp P g) := by
  let M := mappingSpace P Y
  let Φ : P ⋙ tensorRight (M ⊗ (Δ[1] : SSet.{u})) ⟶ Y' :=
    { app := fun j ↦ (α_ (P.obj j) M Δ[1]).inv ≫
        (homEquiv (𝟙 M)).app j ▷ (Δ[1] : SSet.{u}) ≫ G.app j
      naturality := fun i j a ↦ by
        change P.map a ▷ _ ≫ _ = _
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
        erw [(homEquiv (𝟙 M)).naturality a]
        rw [comp_whiskerRight_assoc]
        erw [G.naturality a]
        simp only [Category.assoc] }
  refine Canon.IsHomotopic.of_homotopy (homEquiv.symm Φ) ?_ ?_ <;>
    refine homEquiv.injective ?_ <;>
    rw [homEquiv_comp, Equiv.apply_symm_apply, ← Category.id_comp (postcomp P _),
      homEquiv_postcomp] <;>
    ext j : 2 <;>
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  · have e₀ : P.obj j ◁ (SSet.ι₀ : M ⟶ M ⊗ Δ[1]) ≫ (α_ (P.obj j) M Δ[1]).inv ≫
        (homEquiv (𝟙 M)).app j ▷ (Δ[1] : SSet.{u}) = (homEquiv (𝟙 M)).app j ≫ SSet.ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp; congr 1) (by simp)
    exact (reassoc_of% e₀) (G.app j) |>.trans (congrArg (_ ≫ ·) (h₀ j))
  · have e₁ : P.obj j ◁ (SSet.ι₁ : M ⟶ M ⊗ Δ[1]) ≫ (α_ (P.obj j) M Δ[1]).inv ≫
        (homEquiv (𝟙 M)).app j ▷ (Δ[1] : SSet.{u}) = (homEquiv (𝟙 M)).app j ≫ SSet.ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp; congr 1) (by simp)
    exact (reassoc_of% e₁) (G.app j) |>.trans (congrArg (_ ≫ ·) (h₁ j))

/-- Composition with a levelwise weak equivalence of injectively fibrant diagrams is a weak
equivalence of mapping spaces. -/
theorem isWeakEquivalence_postcomp {g : Y ⟶ Y'} (hg : ∀ j, Canon.IsWeakEquivalence (g.app j))
    (hY : injectiveFibrations J (terminal.from Y))
    (hY' : injectiveFibrations J (terminal.from Y')) (W : J ⥤ SSet.{u}) :
    Canon.IsWeakEquivalence (postcomp W g) := by
  have hgY := isWeakEquivalence_precomp hg hY
  have hgY' := isWeakEquivalence_precomp hg hY'
  have := kanComplex_mappingSpace (X := Y) hY
  have := kanComplex_mappingSpace (X := Y') hY
  have := kanComplex_mappingSpace (X := Y) hY'
  have := kanComplex_mappingSpace (X := Y') hY'
  -- the homotopy inverse
  obtain ⟨c, hc⟩ := hgY.bijective_mapπ₀.2 (SSet.π₀.mk (point (𝟙 Y)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨h, rfl⟩ := point_surjective φ
  rw [SSet.mapπ₀_mk, precomp_point] at hc
  have hhg : SSet.π₀.mk (point (h ≫ g)) = SSet.π₀.mk (point (𝟙 Y')) := by
    refine hgY'.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_point, precomp_point, Category.comp_id]
    simpa only [SSet.mapπ₀_mk, postcomp_point, Category.id_comp, Category.assoc]
      using congrArg (SSet.mapπ₀ (postcomp Y g)) hc
  have key : ∀ {Y₁ Y₂ : J ⥤ SSet.{u}} {a b : Y₁ ⟶ Y₂},
      injectiveFibrations J (terminal.from Y₂) →
      SSet.π₀.mk (point a) = SSet.π₀.mk (point b) →
      Canon.IsHomotopic (postcomp W a) (postcomp W b) := fun hf he ↦ by
    obtain ⟨G, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hf he
    exact isHomotopic_postcomp W G h₀ h₁
  refine .of_isHomotopic (g := postcomp W h) ?_ ?_
  · rw [← postcomp_comp, ← postcomp_id]
    exact key hY hc
  · rw [← postcomp_comp, ← postcomp_id]
    exact key hY' hhg

end Export.Higher.MapSpace
