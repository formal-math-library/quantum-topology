import Canon.Lemmas.ComplementaryLemmas.EtalePush.Correspondence
import Canon.Lemmas.ComplementaryLemmas.EtalePush.DegreeOne
import Canon.Lemmas.ComplementaryLemmas.EtalePush.StalkMap

/-!
# Sheaves that vanish outside a closed subscheme

Let `i : Z → C` be a closed immersion. An étale sheaf on `C` that vanishes outside `Z` comes from a
sheaf on `Z`. So its higher direct images along `a : C → B` are zero if `Z` is finite over `B`.

## Main results

* `ComplementaryLemmas.VanishesOutside.isIso_unit`: the isomorphism `Q ≅ i_* i^* Q`.
* `ComplementaryLemmas.VanishesOutside.isZero_etaleHigherDirectImage`: the vanishing.
* `ComplementaryLemmas.epi_etaleHigherDirectImage_one_map`: a subsheaf `K` of `L` that agrees with `L`
  outside `Z` has `R¹a_* K → R¹a_* L` surjective. For the boundary `Z` of an open subscheme
  `j : U → C` this applies to `j_! F → j_* F`.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {C Z : Scheme.{u}}

/-- The range of a base change. -/
lemma mem_range_etaleBaseChange_map (q : Z ⟶ C) {W V : C.Etale} (g : W ⟶ V)
    (y : (q.etaleBaseChange.obj V).left) : y ∈ Set.range (q.etaleBaseChange.map g).left ↔
      (pullback.fst V.hom q : (q.etaleBaseChange.obj V).left ⟶ V.left) y ∈ Set.range g.left := by
  have e : (q.etaleBaseChange.map g).left =
      pullback.map W.hom q V.hom q g.left (𝟙 Z) (𝟙 C)
        (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
        (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp]) := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
  rw [e]
  have : Mono (𝟙 C) := inferInstance
  have h := Pullback.range_map W.hom q V.hom q g.left (𝟙 Z) (𝟙 C)
    (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
    (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])
  refine (Set.ext_iff.1 h y).trans ⟨fun h => h.1, fun h => ⟨h, pullback.snd V.hom q y, ?_⟩⟩
  simp only [Hom.id_base, TopCat.hom_id, Functor.id_obj, Functor.const_obj_obj,
    ContinuousMap.id_apply]

variable (i : Z ⟶ C) [IsClosedImmersion i]

/-- A section of a sheaf on `Z` that vanishes on an étale `W → V ×_C Z` vanishes on `V' ×_C Z`
for an open `V' ⊆ V` that contains the image of `W`. -/
theorem exists_map_eq_zero (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) {V : C.Etale}
    {W : Z.Etale} (m : W ⟶ i.etaleBaseChange.obj V)
    (t : G.obj.obj (op (i.etaleBaseChange.obj V))) (ht : G.obj.map m.op t = 0) :
    ∃ (V' : C.Etale) (c : V' ⟶ V), Set.range m.left ⊆ Set.range (i.etaleBaseChange.map c).left ∧
      G.obj.map (i.etaleBaseChange.map c).op t = 0 := by
  have hO : IsOpen (Set.range m.left) := m.left.isOpenMap.isOpen_range
  let r : (i.etaleBaseChange.obj V).left ⟶ V.left := pullback.fst V.hom i
  have hr : IsClosedImmersion r := MorphismProperty.pullback_fst V.hom i ‹_›
  obtain ⟨O, hO', hO''⟩ := r.isClosedEmbedding.isInducing.isOpen_iff.1 hO
  let O : V.left.Opens := ⟨O, hO'⟩
  let V' : C.Etale := Etale.mk (O.ι ≫ V.hom)
  let c : V' ⟶ V := MorphismProperty.Over.homMk O.ι
  have hrange (y : (i.etaleBaseChange.obj V).left) :
      y ∈ Set.range (i.etaleBaseChange.map c).left ↔ y ∈ Set.range m.left := by
    rw [mem_range_etaleBaseChange_map, ← hO'']
    exact (Set.ext_iff.1 O.range_ι (r y))
  refine ⟨V', c, fun y hy => (hrange y).2 hy, ?_⟩
  have hR : Presheaf.equalizerSieve (G.obj.map (i.etaleBaseChange.map c).op t) 0 ∈
      Z.smallEtaleTopology (i.etaleBaseChange.obj V') := by
    refine (mem_smallEtaleTopology_iff _).2 fun x => ?_
    obtain ⟨w, hw⟩ := (hrange _).1 ⟨x, rfl⟩
    obtain ⟨y, hy, hy'⟩ := Pullback.exists_preimage_pullback w x hw
    let Y : Z.Etale := Etale.mk (pullback.fst m.left (i.etaleBaseChange.map c).left ≫ W.hom)
    let k : Y ⟶ W := MorphismProperty.Over.homMk (pullback.fst _ _)
    let f : Y ⟶ i.etaleBaseChange.obj V' := MorphismProperty.Over.homMk (pullback.snd _ _) (by
      change _ = pullback.fst _ _ ≫ W.hom
      rw [← MorphismProperty.Over.w m, ← MorphismProperty.Over.w (i.etaleBaseChange.map c),
        pullback.condition_assoc]
      rfl)
    have hk : k ≫ m = f ≫ i.etaleBaseChange.map c :=
      MorphismProperty.Over.Hom.ext pullback.condition
    refine ⟨Y, f, ?_, y, hy'⟩
    rw [Presheaf.equalizerSieve_apply, map_zero, ← Functor.map_comp_apply, ← op_comp, ← hk, op_comp,
      Functor.map_comp_apply, ht, map_zero]
  exact (isSheafFor_forget G hR).isSeparatedFor.ext fun Y f hf => hf

/-- The map from the stalks of `i_* G` at the points of `Z` to the stalks of `G` is injective. -/
instance mono_stalkMap {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z)
    [InitiallySmall.{u} (i.etaleBaseChange ⋙ (pointSmallEtale s).fiber).Elements]
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) : Mono (stalkMap (pointSmallEtale s)
      i.etaleBaseChange (coverPreserving_etaleBaseChange i) G) := by
  let Φ := pointSmallEtale s
  let Φ' := Φ.comap i.etaleBaseChange (coverPreserving_etaleBaseChange i)
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨V, v, t, rfl⟩ := Φ'.toPresheafFiber_jointly_surjective p
  have h1 : Φ.toPresheafFiber (i.etaleBaseChange.obj V) v G.obj t =
      Φ.toPresheafFiber (i.etaleBaseChange.obj V) v G.obj 0 := by
    rw [map_zero,
      ← toPresheafFiber_stalkMap Φ i.etaleBaseChange (coverPreserving_etaleBaseChange i)]
    exact hp
  obtain ⟨W, m, w, hw, ht⟩ := (Φ.toPresheafFiber_eq_iff' _ v t 0).1 h1
  rw [map_zero] at ht
  obtain ⟨V', c, hm, ht'⟩ := exists_map_eq_zero i G m t ht
  obtain ⟨x, hx⟩ := hm ⟨w.left (default : Spec (.of Ω)), rfl⟩
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed (i.etaleBaseChange.map c).left v.left x
    (hx.trans (by rw [← hw]; rfl))
  let v' : Φ'.fiber.obj V' := Over.homMk l (by
    change l ≫ (i.etaleBaseChange.obj V').hom = s
    rw [← MorphismProperty.Over.w (i.etaleBaseChange.map c), reassoc_of% hl]
    exact Over.w v)
  have hv : Φ'.fiber.map c v' = v := Over.OverMorphism.ext hl
  rw [← hv, ← Φ'.toPresheafFiber_w_apply]
  exact (congrArg _ ht').trans (map_zero _)

/-- The geometric point at a point of a scheme. -/
def geometricPoint {X : Scheme.{u}} (x : X) :
    Spec (.of (SeparableClosure (X.residueField x))) ⟶ X :=
  (SpecToEquivOfField (SeparableClosure (X.residueField x)) _).2
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

/-- The image of the geometric point. -/
lemma geometricPoint_default {X : Scheme.{u}} (x : X) : geometricPoint x default = x := by
  simp [geometricPoint, SpecToEquivOfField]

/-- The points of the étale site of `C` at the points of `Z` and at the other points of `C`. -/
def pointOfClosed : Z ⊕ {c : C // c ∉ Set.range i} → C.smallEtaleTopology.Point
  | .inl z =>
    have := initiallySmall_elements_fiber i (geometricPoint z)
    (pointSmallEtale (geometricPoint z)).comap i.etaleBaseChange (coverPreserving_etaleBaseChange i)
  | .inr c => pointSmallEtale (geometricPoint c.1)

omit [IsClosedImmersion i] in
/-- These points form a conservative family. -/
theorem isConservativeFamilyOfPoints_pointOfClosed :
    (ObjectProperty.ofObj (pointOfClosed i)).IsConservativeFamilyOfPoints :=
  .mk' fun X R hR => by
    refine (mem_smallEtaleTopology_iff _).2 fun x => ?_
    by_cases hx : X.hom x ∈ Set.range i
    · obtain ⟨z, hz⟩ := hx
      obtain ⟨y, hy, hy'⟩ := Pullback.exists_preimage_pullback x z hz.symm
      obtain ⟨v, hv⟩ := pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint z)
        (geometricPoint_default z) (i.etaleBaseChange.obj X) ⟨y, hy'⟩
      obtain ⟨W, g, hg, w, hw⟩ := hR ⟨pointOfClosed i (.inl z), .mk (Sum.inl z)⟩ v
      have h1 : (i.etaleBaseChange.map g).left (w.left (default : Spec (.of _))) = y :=
        (congrArg (fun f => f.left (default : Spec (.of _))) hw).trans (congrArg Subtype.val hv)
      refine ⟨W, g, hg, ?_⟩
      rw [← hy]
      exact (mem_range_etaleBaseChange_map i g y).1 ⟨_, h1⟩
    · obtain ⟨c, hc⟩ : ∃ c : {c : C // c ∉ Set.range i}, c.1 = X.hom x := ⟨⟨_, hx⟩, rfl⟩
      obtain ⟨v, hv⟩ := pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint c.1)
        ((geometricPoint_default _).trans hc) X ⟨x, rfl⟩
      obtain ⟨W, g, hg, w, hw⟩ := hR ⟨pointOfClosed i (.inr c), .mk (Sum.inr c)⟩ v
      exact ⟨W, g, hg, w.left (default : Spec (.of _)),
        (congrArg (fun f => f.left (default : Spec (.of _))) hw).trans (congrArg Subtype.val hv)⟩

/-- A sheaf vanishes outside `Z` if it has no sections over the étale schemes that do not meet
`Z`. -/
def VanishesOutside (Q : Sheaf C.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∀ V : C.Etale, Disjoint (Set.range V.hom) (Set.range i) → Subsingleton (Q.obj.obj (op V))

omit [IsClosedImmersion i] in
/-- Direct images from `Z` vanish outside `Z`. -/
theorem vanishesOutside_etalePush (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    VanishesOutside i ((etalePush i).obj G) := fun V hV =>
  ⟨eq_of_isEmpty G (i.etaleBaseChange.obj V) ⟨fun y => Set.disjoint_left.1 hV
    ⟨pullback.fst V.hom i y, rfl⟩ ⟨pullback.snd V.hom i y,
      congrArg (fun f => f y) (pullback.condition (f := V.hom) (g := i)).symm⟩⟩⟩

variable {i} in
/-- The stalks of a sheaf that vanishes outside `Z`. -/
theorem VanishesOutside.subsingleton_stalk {Q : Sheaf C.smallEtaleTopology AddCommGrpCat.{u}}
    (hQ : VanishesOutside i Q) {c : C} (hc : c ∉ Set.range i) : Subsingleton
      ((pointSmallEtale (geometricPoint c)).sheafFiber (A := AddCommGrpCat.{u}) |>.obj Q) := by
  let Φ := pointSmallEtale (geometricPoint c)
  refine subsingleton_of_forall_eq 0 fun p => ?_
  obtain ⟨V, v, t, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
  let O : V.left.Opens := ⟨V.hom ⁻¹' (Set.range i)ᶜ,
    i.isClosedEmbedding.isClosed_range.isOpen_compl.preimage V.hom.continuous⟩
  let V' : C.Etale := Etale.mk (O.ι ≫ V.hom)
  let a : V' ⟶ V := MorphismProperty.Over.homMk O.ι
  have hv : v.left (default : Spec (.of _)) ∈ O := by
    have h := (congrArg (fun f => f (default : Spec (.of _))) (Over.w v)).trans
      (geometricPoint_default c)
    exact (congrArg (· ∉ Set.range i) h).mpr hc
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed a.left v.left
    ⟨v.left (default : Spec (.of _)), hv⟩ rfl
  let v' : Φ.fiber.obj V' := Over.homMk l (by
    change l ≫ O.ι ≫ V.hom = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hl).trans (Over.w v)))
  have hv' : Φ.fiber.map a v' = v := Over.OverMorphism.ext hl
  have := hQ V' (Set.disjoint_left.2 (by
    rintro _ ⟨y, rfl⟩
    exact y.2))
  rw [← hv', ← Φ.toPresheafFiber_w_apply]
  exact (congrArg _ (Subsingleton.elim (Q.obj.map a.op t) 0)).trans (map_zero _)

variable {i} {Q : Sheaf C.smallEtaleTopology AddCommGrpCat.{u}}

/-- **A sheaf that vanishes outside `Z` comes from `Z`**: the map `Q → i_* i^* Q` is an
isomorphism. -/
theorem VanishesOutside.isIso_unit (hQ : VanishesOutside i Q) :
    IsIso ((i.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} C.smallEtaleTopology
      Z.smallEtaleTopology).unit.app Q) := by
  rw [((isConservativeFamilyOfPoints_pointOfClosed i).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨_, ⟨z | c⟩⟩
  · have := initiallySmall_elements_fiber i (geometricPoint z)
    exact isIso_map_unit (pointSmallEtale (geometricPoint z)) i.etaleBaseChange
      (coverPreserving_etaleBaseChange i) Q
  · have h1 := hQ.subsingleton_stalk c.2
    have h2 := (vanishesOutside_etalePush i ((i.etaleBaseChange.sheafPullback AddCommGrpCat.{u}
      C.smallEtaleTopology Z.smallEtaleTopology).obj Q)).subsingleton_stalk c.2
    exact (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun a b _ => h1.elim a b, fun b => ⟨0, h2.elim _ b⟩⟩

/-- The higher direct images along a finite morphism vanish. -/
theorem isZero_etaleHigherDirectImage (q : Z ⟶ C) [IsFinite q] (n : ℕ)
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    IsZero ((q.etaleHigherDirectImage (n + 1)).obj G) := by
  refine IsZero.of_iso ?_ ((etalePushDerivedIso q (n + 1)).app G).symm
  let I := injectiveResolution G
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj (etalePush q) (n + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    ((HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).2 ?_)
  exact (I.exact_succ n).map (etalePush q)

/-- The higher direct images of a sheaf that vanishes outside `Z` are zero if `Z` is finite over the
base. -/
theorem VanishesOutside.isZero_etaleHigherDirectImage (hQ : VanishesOutside i Q) {B : Scheme.{u}}
    (a : C ⟶ B) [IsFinite (i ≫ a)] (n : ℕ) : IsZero ((a.etaleHigherDirectImage (n + 1)).obj Q) := by
  have := hQ.isIso_unit
  let η := (i.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} C.smallEtaleTopology
      Z.smallEtaleTopology).unit.app Q
  exact (ComplementaryLemmas.isZero_etaleHigherDirectImage (i ≫ a) n _).of_iso
    ((a.etaleHigherDirectImage (n + 1)).mapIso (asIso η) ≪≫
      (higherDirectImagePushIso i a _ rfl (n + 1)).app _)

/-- Let `f : K → L` be a monomorphism of sheaves on `C` that is an isomorphism outside a closed
subscheme `Z`. If `Z` is finite over `B`, then `R¹a_* K → R¹a_* L` is an epimorphism. -/
theorem epi_etaleHigherDirectImage_one_map {B : Scheme.{u}} (a : C ⟶ B) [IsFinite (i ≫ a)]
    {K L : Sheaf C.smallEtaleTopology AddCommGrpCat.{u}} (f : K ⟶ L) [Mono f]
    (hf : ∀ V : C.Etale, Disjoint (Set.range V.hom) (Set.range i) →
      Function.Surjective (f.hom.app (op V))) : Epi ((a.etaleHigherDirectImage 1).map f) := by
  have hQ : VanishesOutside i (cokernel f) := fun V hV => by
    refine subsingleton_of_forall_eq 0 fun s => ?_
    have : Sheaf.IsLocallySurjective (cokernel.π f) :=
      (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
    refine (isSheafFor_forget (cokernel f) (Presheaf.imageSieve_mem C.smallEtaleTopology
      (cokernel.π f).hom s)).isSeparatedFor.ext fun W g ⟨l, hl⟩ => ?_
    obtain ⟨k, rfl⟩ := hf W (hV.mono_left (by
      rintro _ ⟨w, rfl⟩
      exact ⟨g.left w, congrArg (fun f => f w) (MorphismProperty.Over.w g)⟩)) l
    refine hl.symm.trans (Eq.trans ?_ (map_zero ((cokernel f).obj.map g.op).hom).symm)
    exact congrArg (fun f => f.hom.app (op W) k) (cokernel.condition f)
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  exact epi_rightDerived_one_map _ hS (hQ.isZero_etaleHigherDirectImage a 0)

end ComplementaryLemmas
