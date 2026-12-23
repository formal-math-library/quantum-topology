/-
Simplices with one further point, their other objects changed.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PairsOverPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Vertexwise

/-!
# Simplices seen from a point

For a vertexwise map `p : U ⟶ W`, the ring `markedNerve p` has at a finite set `T` the functions
on simplices of `U` on `T` and one further point whose part on `T` lies in `W`. It is an algebra
over the objects through the further point, flat when the components of `p` are, and adding a
point to `T` is a tensor product over the objects.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {U W : FintypeCat.{0} ⥤ CommRingCat.{u}} (p : U ⟶ W)

/-- The square defining the marked nerve is natural. -/
theorem map_inrHom_appendMap {S T : FintypeCat.{0}} (f : S ⟶ T) :
    U.map (inrHom point S) ≫ U.map (appendMap f point) = U.map f ≫ U.map (inrHom point T) := by
  rw [← U.map_comp, ← U.map_comp]
  exact congrArg U.map (FintypeCat.hom_ext _ _ fun _ ↦ rfl)

/-- The value of the marked nerve. -/
noncomputable abbrev markedObj (T : FintypeCat.{0}) : CommRingCat.{u} :=
  pushout (U.map (inrHom point T)) (p.app T)

/-- The simplices with one further point map to the marked nerve. -/
noncomputable def markedLeft (T : FintypeCat.{0}) :
    U.obj ((appendRight T).obj point) ⟶ markedObj p T :=
  pushout.inl _ _

/-- The part on the given set maps to the marked nerve. -/
noncomputable def markedRight (T : FintypeCat.{0}) : W.obj T ⟶ markedObj p T :=
  pushout.inr _ _

/-- The defining square. -/
theorem isPushout_marked (T : FintypeCat.{0}) :
    IsPushout (U.map (inrHom point T)) (p.app T) (markedLeft p T) (markedRight p T) :=
  IsPushout.of_hasPushout _ _

/-- The transition map of the marked nerve. -/
noncomputable def markedMap {S T : FintypeCat.{0}} (f : S ⟶ T) : markedObj p S ⟶ markedObj p T :=
  (isPushout_marked p S).desc (U.map (appendMap f point) ≫ markedLeft p T)
    (W.map f ≫ markedRight p T) (by
      rw [reassoc_of% map_inrHom_appendMap f, (isPushout_marked p T).w, p.naturality_assoc])

/-- The transition map on the simplices. -/
theorem markedLeft_markedMap {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedLeft p S ≫ markedMap p f = U.map (appendMap f point) ≫ markedLeft p T :=
  (isPushout_marked p S).inl_desc _ _ _

/-- The transition map on the given set. -/
theorem markedRight_markedMap {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedRight p S ≫ markedMap p f = W.map f ≫ markedRight p T :=
  (isPushout_marked p S).inr_desc _ _ _

/-- Simplices with one further point whose part on the given set lies in `W`. -/
noncomputable def markedNerve : FintypeCat.{0} ⥤ CommRingCat.{u} where
  obj T := markedObj p T
  map f := markedMap p f
  map_id T := by
    refine (isPushout_marked p T).hom_ext ?_ ?_
    · rw [markedLeft_markedMap,
        show appendMap (𝟙 T) point = 𝟙 _ from FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl]
      simp
    · rw [markedRight_markedMap]
      simp
  map_comp f g := by
    refine (isPushout_marked p _).hom_ext ?_ ?_
    · rw [markedLeft_markedMap, reassoc_of% markedLeft_markedMap p f, markedLeft_markedMap,
        ← Category.assoc, ← U.map_comp,
        show appendMap (f ≫ g) point = appendMap f point ≫ appendMap g point from
          FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl]
    · rw [markedRight_markedMap, reassoc_of% markedRight_markedMap p f, markedRight_markedMap,
        W.map_comp, Category.assoc]

/-- The map from the simplices is natural. -/
theorem markedLeft_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedLeft p S ≫ (markedNerve p).map f = U.map (appendMap f point) ≫ markedLeft p T :=
  markedLeft_markedMap p f

/-- The map from the part on the given set is natural. -/
theorem markedRight_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedRight p S ≫ (markedNerve p).map f = W.map f ≫ markedRight p T :=
  markedRight_markedMap p f

/-- The objects, through the further point. -/
noncomputable def markedBase (T : FintypeCat.{0}) : U.obj point ⟶ markedObj p T :=
  U.map (inlHom point T) ≫ markedLeft p T

/-- The map from the objects is natural. -/
theorem markedBase_map {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedBase p S ≫ (markedNerve p).map f = markedBase p T := by
  refine (Category.assoc _ _ _).trans ((congrArg (U.map (inlHom point S) ≫ ·)
    (markedLeft_map p f)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact congrArg (· ≫ markedLeft p T) (U.map_comp _ _).symm

/-- The marked nerve is flat over the objects. -/
theorem flat_markedBase (hU : IsGroupoidNerve U) (hflat : ∀ T, (p.app T).hom.Flat)
    (T : FintypeCat.{0}) : (markedBase p T).hom.Flat := by
  have h : (markedLeft p T).hom.Flat := (CommRingCat.flat_iff _).1
    (MorphismProperty.of_isPushout (isPushout_marked p T) ((CommRingCat.flat_iff _).2 (hflat T)))
  have hv : vertex (S := (appendRight T).obj point) (Sum.inl PUnit.unit) = inlHom point T :=
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
  exact RingHom.Flat.comp (hv ▸ hU.flat _ _) h

variable {p}

/-- Adding a point to the marked part is a tensor product over the objects. -/
theorem IsVertexwise.isPushout_markedNerve (hp : IsVertexwise p) (hU : IsGroupoidNerve U)
    (T : FintypeCat.{0}) :
    IsPushout (markedBase p T) (markedBase p point) ((markedNerve p).map (inlHom T point))
      ((markedNerve p).map (inrHom T point)) := by
  have hP := hU.isPushout_appendMap T
  refine ⟨⟨by rw [markedBase_map, markedBase_map]⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m hl hr ↦ ?_)⟩⟩
  all_goals
    have hc : U.map (inlHom point T) ≫ markedLeft p T ≫ c.inl =
        U.map (inlHom point point) ≫ markedLeft p point ≫ c.inr := by
      simpa only [markedBase, Category.assoc] using c.condition
    let d := hP.desc (markedLeft p T ≫ c.inl) (markedLeft p point ≫ c.inr) hc
    have hdl : U.map (appendMap (inlHom T point) point) ≫ d = markedLeft p T ≫ c.inl :=
      hP.inl_desc _ _ hc
    have hdr : U.map (appendMap (inrHom T point) point) ≫ d = markedLeft p point ≫ c.inr :=
      hP.inr_desc _ _ hc
    have key : ∀ z : (appendRight point).obj T,
        ∃ g, U.map (vertex z) ≫ U.map (inrHom point _) ≫ d = p.app point ≫ g := by
      rintro (t | t)
      · refine ⟨W.map (vertex t) ≫ markedRight p T ≫ c.inl, ?_⟩
        rw [← p.naturality_assoc, ← (isPushout_marked p T).w_assoc, ← hdl,
          ← U.map_comp_assoc, ← U.map_comp_assoc, ← U.map_comp_assoc]
        rfl
      · refine ⟨W.map (vertex t) ≫ markedRight p point ≫ c.inr, ?_⟩
        rw [← p.naturality_assoc, ← (isPushout_marked p point).w_assoc, ← hdr,
          ← U.map_comp_assoc, ← U.map_comp_assoc, ← U.map_comp_assoc]
        rfl
    let g := (hp.exists_desc _ key).choose
    have hg : U.map (inrHom point _) ≫ d = p.app ((appendRight point).obj T) ≫ g :=
      (hp.exists_desc _ key).choose_spec.symm
    have := hp.epi T
    have := hp.epi point
    have := hp.epi ((appendRight point).obj T)
    have : Epi (markedLeft p T) := pushout.inl_of_epi
    have : Epi (markedLeft p point) := pushout.inl_of_epi
    have : Epi (markedLeft p ((appendRight point).obj T)) := pushout.inl_of_epi
    have hD := (isPushout_marked p ((appendRight point).obj T)).inl_desc d g hg
  · exact (isPushout_marked p ((appendRight point).obj T)).desc d g hg
  · refine (cancel_epi (markedLeft p T)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (markedLeft_map p _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (U.map _ ≫ ·) hD).trans hdl)
  · refine (cancel_epi (markedLeft p point)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (markedLeft_map p _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (U.map _ ≫ ·) hD).trans hdr)
  · refine (cancel_epi (markedLeft p ((appendRight point).obj T))).1 (Eq.trans ?_ hD.symm)
    refine hP.hom_ext (Eq.trans ?_ hdl.symm) (Eq.trans ?_ hdr.symm)
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m) (markedLeft_map p (inlHom T point)).symm).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (markedLeft p T ≫ ·) hl)
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m) (markedLeft_map p (inrHom T point)).symm).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (markedLeft p point ≫ ·) hr)

end DerivedGeometry.SupportConditions
