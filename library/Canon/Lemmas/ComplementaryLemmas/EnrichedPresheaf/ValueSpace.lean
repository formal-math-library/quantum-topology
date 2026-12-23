import Canon.Lemmas.ComplementaryLemmas.DualFibration.Transport
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.ArrowsBetween
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.FurtherNotions.RanFactorisation.ValueFibre
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# The fibres of the arrows between two families of objects

Let `F` be a diagram of infinity-categories, `V` a coCartesian fibration equivalent to its relative
nerve and `T` a Cartesian fibration equivalent to its dual. An object of `T` over `v` belongs to an
object `x` of the fibre of `V` over `v`. The arrows in the fibres from it to the values of a map `t`
to `V` are the arrows from `x` to the values of `t` over `v`.

## Main results

* `ComplementaryLemmas.isPullback_fibreArrows`: the arrows of a value of the diagram.
* `ComplementaryLemmas.exists_isEquivalence_arrowsBetween`: the fibres.
* `ComplementaryLemmas.exists_isEquivalence_mapSpace`: the fibres of a classified left fibration.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  InfinityCat
open InfinityCat.Monadicity (valueIncl objVertex)
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S T : SSet.{u}}

/-- An arrow of a value has its source and its target in the value. -/
theorem valueIncl_fibreArrows (i : I) :
    valueIncl (F ⋙ edgewiseSubdivision) i ≫ fibreArrows F =
      twistedDiagonal (F.obj i) ≫ (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, tensorHom_fst]
    refine (congrArg (valueIncl (F ⋙ edgewiseSubdivision) i ≫ ·) (lift_fst _ _)).trans ?_
    exact Monadicity.valueIncl_nerveMapNat (Functor.whiskerLeft F arrowSource) i
  · rw [Category.assoc, Category.assoc, tensorHom_snd]
    refine (congrArg (valueIncl (F ⋙ edgewiseSubdivision) i ≫ ·) (lift_snd _ _)).trans ?_
    exact Monadicity.valueIncl_nerveMapNat (Functor.whiskerLeft F arrowTarget) i

/-- The source of an arrow in a fibre lies in the same fibre. -/
theorem fibreArrows_fst_proj :
    fibreArrows F ≫ fst _ _ ≫ relativeNerve.proj (F ⋙ opFunctor) =
      relativeNerve.proj (F ⋙ edgewiseSubdivision) := by
  rw [← Category.assoc]
  exact (congrArg (· ≫ relativeNerve.proj (F ⋙ opFunctor)) (lift_fst _ _)).trans
    (Monadicity.nerveMapNat_proj (Functor.whiskerLeft F arrowSource))

/-- The target of an arrow in a fibre lies in the same fibre. -/
theorem fibreArrows_snd_proj :
    fibreArrows F ≫ snd _ _ ≫ relativeNerve.proj F =
      relativeNerve.proj (F ⋙ edgewiseSubdivision) := by
  rw [← Category.assoc]
  exact (congrArg (· ≫ relativeNerve.proj F) (lift_snd _ _)).trans
    (Monadicity.nerveMapNat_proj (Functor.whiskerLeft F arrowTarget))

/-- The arrows of a value are the arrows in the fibres between objects of the value. -/
theorem isPullback_fibreArrows (i : I) :
    IsPullback (valueIncl (F ⋙ edgewiseSubdivision) i) (twistedDiagonal (F.obj i)) (fibreArrows F)
      (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i) := by
  have h₁ := FurtherNotions.mono_valueIncl (F ⋙ edgewiseSubdivision) i
  have h₂ := FurtherNotions.mono_valueIncl (F ⋙ opFunctor) i
  have h₃ := FurtherNotions.mono_valueIncl F i
  have h₄ : Mono (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i) := ⟨fun a b h => by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (valueIncl (F ⋙ opFunctor) i)).1 ?_)
      ((cancel_mono (valueIncl F i)).1 ?_)
    · simpa using h =≫ fst _ _
    · simpa using h =≫ snd _ _⟩
  have key {Z : SSet.{u}} (m : Z ⟶ relativeNerve (F ⋙ edgewiseSubdivision))
      (n : Z ⟶ (F.obj i).op ⊗ F.obj i)
      (h : m ≫ fibreArrows F = n ≫ (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i)) :
      ∃ v : Z ⟶ edgewiseSubdivision.obj (F.obj i),
        v ≫ valueIncl (F ⋙ edgewiseSubdivision) i = m := by
    refine Monadicity.exists_eq_comp_valueIncl m ?_
    rw [← fibreArrows_snd_proj, reassoc_of% h, tensorHom_snd_assoc]
    exact (congrArg (fun g => n ≫ snd _ _ ≫ g) (Monadicity.valueIncl_proj i)).trans
      ((congrArg (n ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  refine ⟨⟨valueIncl_fibreArrows i⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec) (fun s => ?_)
    fun s m h _ => (cancel_mono (valueIncl (F ⋙ edgewiseSubdivision) i)).1
      (h.trans (key s.fst s.snd s.condition).choose_spec.symm)⟩⟩
  rw [← cancel_mono (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i), Category.assoc,
    ← valueIncl_fibreArrows]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreArrows F)
    (key s.fst s.snd s.condition).choose_spec)).trans s.condition

/-- A fibre of a base change along a product of maps, for the projection to the first factor. -/
theorem isPullback_fibre_tensorHom {X M N : SSet.{u}} (A : X ⟶ M ⊗ N) (s : S ⟶ M) (t : T ⟶ N)
    (y : S _⦋0⦌) :
    IsPullback ((fibre (pullback.snd A (s ⊗ₘ t) ≫ fst S T) y).ι ≫ pullback.fst A (s ⊗ₘ t))
      ((fibre (pullback.snd A (s ⊗ₘ t) ≫ fst S T) y).ι ≫ pullback.snd A (s ⊗ₘ t) ≫ snd S T)
      A (lift (SSet.const (s.app _ y)) t) := by
  have h₁ := SatakeTheory.isPullback_lift_id stdSimplex.isTerminalObj₀ (SSet.const y) T
  have h₂ := isPullback_fibre_const (pullback.snd A (s ⊗ₘ t) ≫ fst S T) y
  have hy : stdSimplex.isTerminalObj₀.from T ≫ SSet.const y = SSet.const y := SSet.comp_const _ _
  have h₃ := IsPullback.of_right (h₁₁ := (fibre (pullback.snd A (s ⊗ₘ t) ≫ fst S T) y).ι ≫
      pullback.snd A (s ⊗ₘ t) ≫ snd S T)
    (v₁₁ := (fibre (pullback.snd A (s ⊗ₘ t) ≫ fst S T) y).ι) (h₂₁ := pullback.snd A (s ⊗ₘ t))
    ((congrArg (fun m => IsPullback m _ _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)).mp h₂.flip)
    (by
      rw [hy]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc]
        exact (fibre_ι_comp _ y).symm
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc]) h₁.flip
  have h₄ := h₃.flip.paste_horiz (IsPullback.of_hasPullback A (s ⊗ₘ t))
  rwa [hy, lift_map, Category.id_comp, SSet.const_comp] at h₄

/-- A base change along a monomorphism `j` is one along all of the target if everything in it comes
from `j`. -/
theorem isPullback_of_mono {X A B W T : SSet.{u}} {f : X ⟶ A} {n : X ⟶ W} {g : A ⟶ B} {j : W ⟶ T}
    {k : T ⟶ B} [Mono j] (h : IsPullback f n g (j ≫ k))
    (hj : ∀ {Y : SSet.{u}} (p : Y ⟶ A) (r : Y ⟶ T), p ≫ g = r ≫ k → ∃ w, w ≫ j = r) :
    IsPullback f (n ≫ j) g k := by
  refine ⟨⟨h.w.trans (Category.assoc _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => h.lift c.fst (hj c.fst c.snd c.condition).choose (by
      rw [c.condition, ← Category.assoc, (hj c.fst c.snd c.condition).choose_spec]))
    (fun c => h.lift_fst _ _ _) (fun c => ?_) fun c m h₁ h₂ => h.hom_ext ?_ ?_⟩⟩
  · rw [h.lift_snd_assoc, (hj c.fst c.snd c.condition).choose_spec]
  · rw [h.lift_fst, h₁]
  · rw [← cancel_mono j, h.lift_snd, (hj c.fst c.snd c.condition).choose_spec, Category.assoc, h₂]

/-- The arrows from the object `a` of a value to the values of `t` are the twisted arrows out of
`a`, over the part of `T` over the value. -/
theorem isPullback_value {i : I} (a : (F.obj i) _⦋0⦌) {t : T ⟶ relativeNerve F} {W Z : SSet.{u}}
    {j : W ⟶ T} {φ : W ⟶ F.obj i} (hW : IsPullback j φ t (valueIncl F i))
    {m : Z ⟶ edgewiseSubdivision.obj (F.obj i)} {n : Z ⟶ W}
    (hZ : IsPullback m n (twistedDiagonal (F.obj i))
      (lift (SSet.const (opObjEquiv.symm a)) φ)) :
    IsPullback (m ≫ valueIncl (F ⋙ edgewiseSubdivision) i) (n ≫ j) (fibreArrows F)
      (lift (SSet.const ((valueIncl (F ⋙ opFunctor) i).app _ (opObjEquiv.symm a))) t) := by
  have h₁ := FurtherNotions.mono_valueIncl F i
  have : Mono j := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _) hW.flip h₁
  have h := hZ.paste_horiz (isPullback_fibreArrows i)
  have hk : lift (SSet.const (opObjEquiv.symm a)) φ ≫
      (valueIncl (F ⋙ opFunctor) i ⊗ₘ valueIncl F i) =
        j ≫ lift (SSet.const ((valueIncl (F ⋙ opFunctor) i).app _ (opObjEquiv.symm a))) t := by
    rw [lift_map, comp_lift, SSet.comp_const, hW.w]
    exact congrArg (lift · _) (SSet.const_comp _ _)
  rw [hk] at h
  refine isPullback_of_mono h fun {Y} p r hpr => ?_
  have hi : p ≫ relativeNerve.proj (F ⋙ edgewiseSubdivision) = SSet.const (objVertex i) := by
    rw [← fibreArrows_fst_proj, reassoc_of% hpr, lift_fst_assoc, SSet.const_comp, SSet.comp_const]
    rfl
  obtain ⟨v, hv⟩ := Monadicity.exists_eq_comp_valueIncl p hi
  refine ⟨hW.lift r (v ≫ twistedDiagonal (F.obj i) ≫ snd _ _) ?_, hW.lift_fst _ _ _⟩
  have h₂ : valueIncl (F ⋙ edgewiseSubdivision) i ≫ fibreArrows F ≫ snd _ _ =
      twistedDiagonal (F.obj i) ≫ snd _ _ ≫ valueIncl F i := by
    rw [← Category.assoc, valueIncl_fibreArrows]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_snd _ _))
  calc r ≫ t = (p ≫ fibreArrows F) ≫ snd _ _ := by rw [hpr, Category.assoc, lift_snd]
    _ = v ≫ valueIncl (F ⋙ edgewiseSubdivision) i ≫ fibreArrows F ≫ snd _ _ := by
      rw [← hv, Category.assoc, Category.assoc]
    _ = _ := by
      rw [h₂]
      exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

/-- The twisted arrows out of `a`, over an infinity-category `M` equivalent to that of `a`, are the
slice of `M` under an object `x` that belongs to `a`. -/
theorem exists_isEquivalenceOver_slice {A M L : SSet.{u}} {φ : M ⟶ A} (hφ : IsEquivalence φ)
    {a : A _⦋0⦌} {x : M _⦋0⦌} {ε : Edge a (φ.app _ x)} (hε : ε.InvStruct)
    {m : L ⟶ edgewiseSubdivision.obj A} {n : L ⟶ M}
    (h : IsPullback m n (twistedDiagonal A) (lift (SSet.const (opObjEquiv.symm a)) φ)) :
    ∃ k, IsEquivalenceOver (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) n k := by
  obtain ⟨_, _, φ', -, hφ'⟩ := id hφ
  have hO := IsPullback.of_hasPullback (twistedDiagonal A)
    (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))
  have ht : leftFibrations (pullback.snd (twistedDiagonal A)
      (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hO
      (SatakeTheory.leftFibrations_twistedDiagonal A)
  have hn : leftFibrations n := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h
    (SatakeTheory.leftFibrations_twistedDiagonal A)
  -- the arrows out of `a` have an initial object over `a`, so also one over the image of `x`
  obtain ⟨f, hf, hf', -⟩ := SatakeTheory.exists_isEquivalence_sourceFibre hO
    (altSlice.leftFibrations_forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A))
    (SatakeTheory.ClassifiedFibration.isStronglyInitial_id a).2
    (SatakeTheory.ClassifiedFibration.isStronglyInitial_id a).1
  have := ht.innerFibration
  have := quasicategory_of_innerFibration (pullback.snd (twistedDiagonal A)
    (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)))
  obtain ⟨w, hw, e, he⟩ := LeftClass.exists_edge_from ht (t := f.app _ (altSliceUnder.id a))
    ((congrArg (fun g => g.app _ (altSliceUnder.id a)) hf).trans
      (SatakeTheory.ClassifiedFibration.isStronglyInitial_id a).1) ε
  have hw' : IsStronglyInitial w := by
    have h₀ : A.IsInvertibleEdge ((pullback.snd (twistedDiagonal A)
        (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A))).app _ e.edge) :=
      SSet.JoyalHorn.nonempty_invStruct_of_edge_eq he.symm ⟨hε⟩
    obtain ⟨J⟩ := SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := Edge.mk' e.edge) (e' := e)
      rfl (ht.isInvertibleEdge_of_map h₀)
    exact (hf'.isStronglyInitial_app
      (SatakeTheory.ClassifiedFibration.isStronglyInitial_id a).2).of_invStruct J
  -- the equivalence reflects it
  have hφa : lift (SSet.const (opObjEquiv.symm a)) φ =
      φ ≫ lift (SSet.const (opObjEquiv.symm a)) (𝟙 A) := by
    rw [comp_lift, SSet.comp_const, Category.comp_id]
  rw [hφa] at h
  let g := hO.lift m (n ≫ φ) (by rw [h.w, Category.assoc])
  have hg : IsPullback g n (pullback.snd _ _) φ := by
    refine IsPullback.of_right ?_ (hO.lift_snd _ _ _) hO
    rwa [hO.lift_fst]
  have hg' : IsEquivalence g :=
    (ht.isCoCartesianFibration.exists_isEquivalence_lift_of_isPullback hg hφ hφ'.symm).1
  obtain ⟨l, hl, hlx⟩ := exists_app_of_isPullback hg w x hw
  refine (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff
    (altSlice.leftFibrations_forget _) hn
    (SatakeTheory.ClassifiedFibration.isStronglyInitial_id x).2).2
      ⟨l, ?_, hg'.isStronglyInitial_of_app (hl ▸ hw')⟩
  rw [hlx, (SatakeTheory.ClassifiedFibration.isStronglyInitial_id x).1]

/-- The map of fibres of a map over the base is a base change of it. -/
theorem isPullback_fibreMap {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {t : X ⟶ Y}
    (h : t ≫ q = p) (v : B _⦋0⦌) :
    IsPullback (fibre p v).ι (fibreMap t h v) t (fibre q v).ι := by
  refine ⟨⟨(Straightening.fibreMap_ι _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
    Subcomplex.lift s.fst (range_le_fibre _ _ _ ?_)) (fun s => rfl) (fun s => ?_) fun s m h₁ _ =>
      (cancel_mono (fibre p v).ι).1 h₁⟩⟩
  · rw [← h, reassoc_of% s.condition, fibre_ι_comp, SSet.comp_const]
  · rw [← cancel_mono (fibre q v).ι, Category.assoc, Straightening.fibreMap_ι]
    exact s.condition

variable {e : nerve I ⟶ S} [IsIso e] {V U : SSet.{u}} {q : V ⟶ S} {α : V ⟶ relativeNerve F}

/-- The fibres of a map that is equivalent to a relative nerve are equivalent to the values. -/
theorem exists_isEquivalence_value (hα : IsEquivalenceOver q (relativeNerve.proj F ≫ e) α)
    (i : I) : ∃ φ : (fibre q (e.app _ (objVertex i)) : SSet.{u}) ⟶ F.obj i, IsEquivalence φ ∧
      IsPullback (fibre q (e.app _ (objVertex i))).ι φ α (valueIncl F i) := by
  have := innerFibration_left hα
  have := innerFibration_right hα
  have := quasicategory_fibre (relativeNerve.proj F ≫ e) (e.app _ (objVertex i))
  have hi : (fibre _ _).ι = (Monadicity.fibreValueIso F e i).inv ≫ valueIncl F i :=
    (Iso.eq_inv_comp _).2 rfl
  refine ⟨fibreMap α hα.1 _ ≫ (Monadicity.fibreValueIso F e i).inv,
    (hα.isEquivalence_fibreMap _).comp (isEquivalence_of_isIso _), ?_⟩
  refine (isPullback_fibreMap hα.1 _).of_iso (Iso.refl _) (Iso.refl _)
    (Monadicity.fibreValueIso F e i).symm (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [hi]

/-- The fibre over `y` of the arrows from the values of `s` to those of `t` is the space of arrows
from `x` to the values of `t` in the fibre over `v`. -/
theorem exists_isEquivalence_fibre_fst (hα : IsEquivalenceOver q (relativeNerve.proj F ≫ e) α)
    {p : T ⟶ S} [InnerFibration p] {t : T ⟶ V} (ht : t ≫ q = p)
    (s : U ⟶ relativeNerve (F ⋙ opFunctor)) (y : U _⦋0⦌)
    {i : I} {a b : (F.obj i) _⦋0⦌} (ha : s.app _ y =
      (valueIncl (F ⋙ opFunctor) i).app _ (opObjEquiv.symm a)) {ε : Edge a b} (hε : ε.InvStruct)
    {v : S _⦋0⦌} (x : (fibre q v : SSet.{u}) _⦋0⦌) (hx : α.app _ x.1 = (valueIncl F i).app _ b) :
    ∃ k : pullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ fibre q v))
        (fibreMap t ht v) ⟶ (fibre (arrowsBetween.fst s (t ≫ α)) y : SSet.{u}),
      IsEquivalence k := by
  obtain rfl : e.app _ (objVertex i) = v := by
    refine Eq.trans ?_ ((vertex_mem_fibre_iff q v x.1).1 x.2)
    exact (congrArg (fun z => e.app _ ((relativeNerve.proj F).app _ z)) hx).symm.trans
      (congrArg (fun m => m.app _ x.1) hα.1)
  obtain ⟨φ, hφ, hφ'⟩ := exists_isEquivalence_value hα i
  have hxb : φ.app _ x = b := by
    have h : (valueIncl F i).app _ (φ.app _ x) = (valueIncl F i).app _ b :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ'.w _) x).symm.trans hx
    exact (Monadicity.lastValue_valueIncl i _).symm.trans
      ((Monadicity.lastValue_congr h _ _).trans (Monadicity.lastValue_valueIncl i _))
  have hL := IsPullback.of_hasPullback (twistedDiagonal (F.obj i))
    (lift (SSet.const (opObjEquiv.symm a)) φ)
  obtain ⟨k, hk⟩ := exists_isEquivalenceOver_slice hφ (x := x) (ε := ε.ofEq rfl hxb.symm)
    (hε.ofEq rfl) hL
  have := innerFibration_left hk
  have := innerFibration_right hk
  have hZ := IsPullback.of_hasPullback (pullback.snd (twistedDiagonal (F.obj i))
    (lift (SSet.const (opObjEquiv.symm a)) φ)) (fibreMap t ht (e.app _ (objVertex i)))
  have hP := IsPullback.of_hasPullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _))
    (fibreMap t ht (e.app _ (objVertex i)))
  have := quasicategory_fibre p (e.app _ (objVertex i))
  let k' := hZ.lift (pullback.fst _ _ ≫ k) (pullback.snd _ _) (by rw [Category.assoc, hk.1, hP.w])
  have hk' : IsEquivalence k' :=
    hk.isEquivalence_baseChange hP hZ (hZ.lift_fst _ _ _) (hZ.lift_snd _ _ _)
  have hW := (isPullback_fibreMap ht (e.app _ (objVertex i))).paste_vert hφ'
  have h₁ := isPullback_value a hW (hZ.paste_horiz hL)
  have h₂ := isPullback_fibre_tensorHom (fibreArrows F) s (t ≫ α) y
  rw [← ha] at h₁
  have := hk'.2.1
  let κ := h₁.isoIsPullback _ _ h₂
  exact ⟨k' ≫ κ.hom, hk'.comp (isEquivalence_of_isIso κ.hom)⟩

variable {W : SSet.{u}} {r : W ⟶ S.op} {β : W ⟶ (relativeNerve (F ⋙ opFunctor)).op}

/-- **A fibration and its dual have the same fibres, the same transport and the same arrows.**  The
arrows in the fibres from an object of the dual to the values of `t` are the arrows from the object
`x` of the fibration that it belongs to. -/
theorem exists_isEquivalence_arrowsBetween
    (hα : IsEquivalenceOver q (relativeNerve.proj F ≫ e) α)
    (hβ : IsEquivalenceOver r (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) β) :
    ∃ f : ∀ v : S _⦋0⦌, (fibre q v : SSet.{u}) ⟶ (fibre r (opObjEquiv.symm v) : SSet.{u}),
      (∀ v, IsEquivalence (f v)) ∧ (∀ {v w : S _⦋0⦌} (x : (fibre q v : SSet.{u}) _⦋0⦌)
        (y : (fibre q w : SSet.{u}) _⦋0⦌) (d : Edge x.1 y.1), IsCoCartesianEdge q d.edge →
        ∃ d' : Edge ((f w).app _ y).1 ((f v).app _ x).1, SSet.IsCartesianEdge r d'.edge ∧
          r.app _ d'.edge = opObjEquiv.symm (q.app _ d.edge)) ∧
      ∀ {T : SSet.{u}} {p : T ⟶ S} [InnerFibration p] {t : T ⟶ V} (ht : t ≫ q = p) (v : S _⦋0⦌)
        (x : (fibre q v : SSet.{u}) _⦋0⦌),
        ∃ k : pullback (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ fibre q v))
            (fibreMap t ht v) ⟶ (fibre (arrowsBetween.fst
              (opFunctor.map β ≫ opFunctorCompOpFunctorIso.hom.app _) (t ≫ α))
                (opObjEquiv.symm ((f v).app _ x).1) : SSet.{u}), IsEquivalence k := by
  obtain ⟨f, hf, h, h'⟩ := exists_transport_dual hα hβ
  refine ⟨f, hf, h, fun {T p} _ {t} ht v x => ?_⟩
  obtain ⟨i, a, b, ε, ⟨hε⟩, ha, hb⟩ := h' x
  exact exists_isEquivalence_fibre_fst hα ht (opFunctor.map β ≫ opFunctorCompOpFunctorIso.hom.app _)
    (opObjEquiv.symm ((f v).app _ x).1) ha hε x hb

/-- The fibre of a left fibration that a functor to spaces classifies is a value of the functor. -/
theorem exists_isEquivalence_mapSpace {X B : SSet.{w + 1}} {p : X ⟶ B} {Φ : B ⟶ kanComplexNerve.{w}}
    (h : InfinityFoundations.IsClassifiedBySpaces p Φ) (b : B _⦋0⦌) :
    ∃ k : (fibre p b : SSet.{w + 1}) ⟶
      mapSpace kanComplexNerve.{w} kanComplexNerve.point (Φ.app _ b), IsEquivalence k := by
  obtain ⟨-, χ, hχ⟩ := h
  have := innerFibration_left hχ
  have := innerFibration_right hχ
  obtain ⟨κ⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre Φ b
  let κ' := (isPullback_fibre_const (InfinityFoundations.classifiedFibration.proj Φ) b).isoPullback
  have := quasicategory_fibre (InfinityFoundations.classifiedFibration.proj Φ) b
  exact ⟨fibreMap χ hχ.1 b ≫ κ'.hom ≫ κ.hom,
    (hχ.isEquivalence_fibreMap b).comp (isEquivalence_of_isIso (κ' ≪≫ κ).hom)⟩

end ComplementaryLemmas

end
