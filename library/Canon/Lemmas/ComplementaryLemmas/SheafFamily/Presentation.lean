import Canon.Lemmas.ComplementaryLemmas.SectionsOnSieve
import Canon.Lemmas.ComplementaryLemmas.SheafFamily.Zero
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DescendsSmallModel

/-!
# Sheaves on a stack do not depend on the presentation

A weak equivalence between two presentations of an algebraic stack induces an equivalence between
the categories of sheaves.

## Main results

* `ComplementaryLemmas.isEquivalence_pullback_of_isWeakEquivalence`
-/

universe w v u

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial SSet InfinityCat SatakeTheory
  MicrolocalSheafTheory SheavesOnStack MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {𝒳 𝒴 : ArtinStack (Spec (.of k))}

namespace StackPoint

variable (𝒳) {T : Scheme.{u}}

/-- An inverse in the groupoid, composed on the left. -/
theorem lift_inv_comp (r : T ⟶ 𝒳.arr) (h : (r ≫ 𝒳.inv) ≫ 𝒳.src = r ≫ 𝒳.tgt) :
    pullback.lift (r ≫ 𝒳.inv) r h ≫ 𝒳.comp = r ≫ 𝒳.src ≫ 𝒳.unit := by
  have e : pullback.lift (r ≫ 𝒳.inv) r h = r ≫ pullback.lift 𝒳.inv (𝟙 𝒳.arr)
      (by rw [𝒳.inv_src, Category.id_comp]) :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id])
  rw [e, Category.assoc, 𝒳.inv_comp]

/-- An inverse in the groupoid, composed on the right. -/
theorem lift_comp_inv (r : T ⟶ 𝒳.arr) (h : r ≫ 𝒳.src = (r ≫ 𝒳.inv) ≫ 𝒳.tgt) :
    pullback.lift r (r ≫ 𝒳.inv) h ≫ 𝒳.comp = r ≫ 𝒳.tgt ≫ 𝒳.unit := by
  have e : pullback.lift r (r ≫ 𝒳.inv) h = r ≫ pullback.lift (𝟙 𝒳.arr) 𝒳.inv
      (by rw [𝒳.inv_tgt, Category.id_comp]) :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
        Category.comp_id])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd])
  rw [e, Category.assoc, 𝒳.comp_inv]

/-- In the groupoid, `r⁻¹ (r s) = s`. -/
theorem lift_inv_lift (r s : T ⟶ 𝒳.arr) (h : r ≫ 𝒳.src = s ≫ 𝒳.tgt)
    (h' : (r ≫ 𝒳.inv) ≫ 𝒳.src = (pullback.lift r s h ≫ 𝒳.comp) ≫ 𝒳.tgt) :
    pullback.lift (r ≫ 𝒳.inv) (pullback.lift r s h ≫ 𝒳.comp) h' ≫ 𝒳.comp = s := by
  rw [← lift_comp_assoc 𝒳 (r ≫ 𝒳.inv) r s (by rw [Category.assoc, 𝒳.inv_src]) h]
  exact lift_unit_comp 𝒳 _ _ ((lift_inv_comp 𝒳 r _).trans (by
    rw [← Category.assoc, h, Category.assoc])) _

/-- In the groupoid, `r (r⁻¹ s) = s`. -/
theorem lift_lift_inv (r s : T ⟶ 𝒳.arr) (h : (r ≫ 𝒳.inv) ≫ 𝒳.src = s ≫ 𝒳.tgt)
    (h' : r ≫ 𝒳.src = (pullback.lift (r ≫ 𝒳.inv) s h ≫ 𝒳.comp) ≫ 𝒳.tgt) :
    pullback.lift r (pullback.lift (r ≫ 𝒳.inv) s h ≫ 𝒳.comp) h' ≫ 𝒳.comp = s := by
  have h₁ : r ≫ 𝒳.tgt = s ≫ 𝒳.tgt := by rw [← h, Category.assoc, 𝒳.inv_src]
  rw [← lift_comp_assoc 𝒳 r (r ≫ 𝒳.inv) s (by rw [Category.assoc, 𝒳.inv_tgt]) h]
  exact lift_unit_comp 𝒳 _ _ ((lift_comp_inv 𝒳 r _).trans (by
    rw [← Category.assoc, h₁, Category.assoc])) _

end StackPoint

namespace AffineChart

/-- The affine schemes over an affine chart map to it, as affine charts. -/
def overHom (c : AffineChart 𝒳) {a : AffineOver k} (f : a ⟶ c.scheme) :
    c.over.obj (Over.mk f) ⟶ c :=
  ⟨f, (f.hom ≫ c.map).left ≫ 𝒳.unit,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) 𝒳.unit_src).trans (Category.comp_id _)),
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) 𝒳.unit_tgt).trans (Category.comp_id _))⟩

/-- Maps of affine charts are cartesian: a map to the target factors uniquely if the map of affine
schemes does. -/
theorem existsUnique_factor {a b c : AffineChart 𝒳} (φ : b ⟶ c) (g : a ⟶ c)
    (w : a.scheme ⟶ b.scheme) (hw : w ≫ φ.base = g.base) :
    ∃! χ : a ⟶ b, χ.base = w ∧ χ ≫ φ = g := by
  have h₁ : (w.hom.left ≫ φ.arrow) ≫ 𝒳.tgt = g.arrow ≫ 𝒳.tgt := by
    rw [Category.assoc, φ.target, g.target, ← hw]
    exact (Category.assoc _ _ _).symm
  have h₂ : ((w.hom.left ≫ φ.arrow) ≫ 𝒳.inv) ≫ 𝒳.src = g.arrow ≫ 𝒳.tgt := by
    rw [Category.assoc, 𝒳.inv_src, h₁]
  let r := pullback.lift ((w.hom.left ≫ φ.arrow) ≫ 𝒳.inv) g.arrow h₂ ≫ 𝒳.comp
  have hr : r ≫ 𝒳.tgt = w.hom.left ≫ b.map.left := by
    simp only [r, Category.assoc, 𝒳.comp_tgt, pullback.lift_fst_assoc, 𝒳.inv_tgt, φ.source]
  refine ⟨⟨w, r, ?_, hr⟩, ⟨rfl, Hom.ext hw ?_⟩, fun χ hχ => ?_⟩
  · simp only [r, Category.assoc, 𝒳.comp_src, pullback.lift_snd_assoc, g.source]
  · exact StackPoint.lift_lift_inv 𝒳 _ _ h₂ _
  · obtain ⟨rfl, rfl⟩ := hχ
    exact Hom.ext rfl (StackPoint.lift_inv_lift 𝒳 (χ.base.hom.left ≫ φ.arrow) χ.arrow _ _).symm

variable (φ : 𝒳.Hom 𝒴)

/-- The affine charts of a stack that lift to another presentation, up to isomorphism. -/
def liftsAlong : ObjectProperty (AffineChart 𝒴) :=
  fun c => ∃ d : AffineChart 𝒳, Nonempty (c ⟶ (functor φ).obj d)

/-- The affine charts along a map of presentations, as charts that lift. -/
abbrev toLiftsAlong : AffineChart 𝒳 ⥤ (liftsAlong φ).FullSubcategory :=
  (liftsAlong φ).lift (functor φ) fun d => ⟨d, ⟨𝟙 _⟩⟩

variable {φ} (hφ : φ.IsWeakEquivalence)
include hφ

/-- A map between the images of two affine charts under a weak equivalence is the image of one. -/
theorem exists_hom_of_isWeakEquivalence {S T : AffineChart 𝒳} (b : S.scheme ⟶ T.scheme)
    (a : S.scheme.obj.left ⟶ 𝒴.arr) (hs : a ≫ 𝒴.src = S.map.left ≫ φ.obj)
    (ht : a ≫ 𝒴.tgt = b.hom.left ≫ T.map.left ≫ φ.obj) :
    ∃ f : S ⟶ T, f.base = b ∧ f.arrow ≫ φ.arr = a := by
  have hb : (b.hom.left ≫ T.map.left) ≫ 𝒳.toBase = S.map.left ≫ 𝒳.toBase := by
    have h₁ : T.map.left ≫ 𝒳.toBase = T.scheme.obj.hom := Over.w T.map
    have h₂ : S.map.left ≫ 𝒳.toBase = S.scheme.obj.hom := Over.w S.map
    rw [Category.assoc, h₁, h₂]
    exact Over.w b.hom
  have h : a ≫ pullback.lift 𝒴.tgt 𝒴.src 𝒴.src_toBase.symm = pullback.lift _ _ hb ≫
      pullback.map 𝒳.toBase 𝒳.toBase 𝒴.toBase 𝒴.toBase φ.obj φ.obj (𝟙 _)
        (by rw [Category.comp_id, φ.obj_toBase]) (by rw [Category.comp_id, φ.obj_toBase]) := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ht]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hs]
  have hr := hφ.isPullback.lift_snd _ _ h
  have hr₁ := congrArg (· ≫ pullback.fst _ _) hr
  have hr₂ := congrArg (· ≫ pullback.snd _ _) hr
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at hr₁ hr₂
  exact ⟨⟨b, hφ.isPullback.lift _ _ h, hr₂, hr₁⟩, rfl, hφ.isPullback.lift_fst _ _ _⟩

/-- The affine charts of a presentation are those that lift to it along a weak equivalence. -/
theorem isEquivalence_toLiftsAlong : (toLiftsAlong φ).IsEquivalence where
  faithful := ⟨fun {S T} f g h => by
    have h' : (functor φ).map f = (functor φ).map g := congrArg (·.hom) h
    have hb : f.base = g.base :=
      congrArg (fun m : (functor φ).obj S ⟶ (functor φ).obj T => Hom.base m) h'
    have ha : f.arrow ≫ φ.arr = g.arrow ≫ φ.arr :=
      congrArg (fun m : (functor φ).obj S ⟶ (functor φ).obj T => Hom.arrow m) h'
    refine Hom.ext hb (hφ.isPullback.hom_ext ha (pullback.hom_ext ?_ ?_))
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, f.target, g.target, hb]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, f.source, g.source]⟩
  full := ⟨fun {S T} g => by
    let m : (functor φ).obj S ⟶ (functor φ).obj T := g.hom
    obtain ⟨f, hb, ha⟩ := exists_hom_of_isWeakEquivalence hφ m.base m.arrow m.source m.target
    exact ⟨f, ObjectProperty.hom_ext _ (Hom.ext hb ha)⟩⟩
  essSurj := ⟨fun ⟨c, d, ⟨m⟩⟩ => by
    let d' : AffineChart 𝒳 := ⟨c.scheme, m.base.hom ≫ d.map⟩
    let n : c ⟶ (functor φ).obj d' := ⟨𝟙 _, m.arrow, m.source, m.target.trans (by
      change _ = 𝟙 _ ≫ (m.base.hom.left ≫ d.map.left) ≫ φ.obj
      rw [Category.id_comp]
      exact (Category.assoc _ _ _).symm)⟩
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_factor n (𝟙 _) (𝟙 _) (Category.comp_id _)
    have h₃ : n ≫ χ = 𝟙 c := (existsUnique_factor n n (𝟙 _) (Category.comp_id _)).unique
      ⟨(congrArg (𝟙 _ ≫ ·) h₁).trans (Category.comp_id _), by
        rw [Category.assoc, h₂, Category.comp_id]⟩ ⟨rfl, Category.id_comp _⟩
    exact ⟨d', ⟨ObjectProperty.isoMk _ ⟨χ, n, h₂, h₃⟩⟩⟩⟩

/-- Every affine chart is covered by charts that lift along a weak equivalence. -/
theorem exists_smooth_liftsAlong (c : AffineChart 𝒴) (s : c.scheme.obj.left) :
    ∃ (V : AffineOver k) (f : V ⟶ c.scheme), liftsAlong φ (c.over.obj (Over.mk f)) ∧
      Smooth f.hom.left ∧ s ∈ Set.range f.hom.left := by
  have := hφ.smooth
  obtain ⟨w, hw⟩ := hφ.surjective.surj (c.map.left s)
  obtain ⟨q, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback s w hw.symm
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := q) trivial
  let e : pullback φ.obj 𝒴.src ⟶ 𝒴.obj := pullback.snd φ.obj 𝒴.src ≫ 𝒴.tgt
  let f : U.toScheme ⟶ c.scheme.obj.left := U.ι ≫ pullback.fst c.map.left e
  let g : U.toScheme ⟶ pullback φ.obj 𝒴.src := U.ι ≫ pullback.snd c.map.left e
  have hf : Smooth f := inferInstance
  have hfg : g ≫ pullback.snd φ.obj 𝒴.src ≫ 𝒴.tgt = f ≫ c.map.left := by
    simp only [f, g, Category.assoc, pullback.condition, e]
  have hg : (g ≫ pullback.fst φ.obj 𝒴.src) ≫ 𝒳.toBase = f ≫ c.scheme.obj.hom := by
    have hc : c.map.left ≫ 𝒴.toBase = c.scheme.obj.hom := Over.w c.map
    rw [← hc, ← reassoc_of% hfg, ← φ.obj_toBase, Category.assoc, pullback.condition_assoc,
      𝒴.src_toBase]
  have h₁ : ((g ≫ pullback.snd φ.obj 𝒴.src) ≫ 𝒴.inv) ≫ 𝒴.src = f ≫ c.map.left := by
    rw [Category.assoc, 𝒴.inv_src, Category.assoc, hfg]
  have h₂ : ((g ≫ pullback.snd φ.obj 𝒴.src) ≫ 𝒴.inv) ≫ 𝒴.tgt =
      (g ≫ pullback.fst φ.obj 𝒴.src) ≫ φ.obj := by
    rw [Category.assoc, 𝒴.inv_tgt, Category.assoc, ← pullback.condition]
    exact (Category.assoc _ _ _).symm
  let V : AffineOver k := ⟨Over.mk (f ≫ c.scheme.obj.hom), hU⟩
  exact ⟨V, ObjectProperty.homMk (Over.homMk f), ⟨⟨V, Over.homMk _ hg⟩,
    ⟨𝟙 V, _, h₁, h₂.trans (Category.id_comp _).symm⟩⟩, hf, ⟨⟨q, hqU⟩, rfl⟩⟩

end AffineChart

variable (P : MicrolocalSheafTheory.{w, v, u} k) [E : SheafFamily P] {φ : 𝒳.Hom 𝒴}
  (hφ : φ.IsWeakEquivalence)
include hφ

open InfinityCat.MarkedPair AffineChart

/-- Sheaves on the affine charts of a stack are determined on those that lift to another
presentation. -/
theorem descends_liftsAlong :
    Descends E.proj (nerveMap (AffineChart.toAffine 𝒴).op) (nerveMap (liftsAlong φ).ι.op) := by
  refine descends_ι_of_forall_over E.isCoCartesianFibration (fun c a f => ⟨_, overHom c f,
    inferInstanceAs ((toAffine 𝒴).IsHomLift ((toAffine 𝒴).map (overHom c f)) _)⟩)
    (fun φ a g w hw => existsUnique_factor φ g w hw) _
    (fun c f => liftsAlong φ (c.over.obj f)) (fun {b c} m => ?_) fun c => ?_
  · obtain ⟨χ, -⟩ := existsUnique_factor (overHom c m.base) m (𝟙 _) (Category.id_comp _)
    obtain ⟨χ', -⟩ := existsUnique_factor m (overHom c m.base) (𝟙 _) (Category.id_comp _)
    exact ⟨fun ⟨d, ⟨n⟩⟩ => ⟨d, ⟨χ ≫ n⟩⟩, fun ⟨d, ⟨n⟩⟩ => ⟨d, ⟨χ' ≫ n⟩⟩⟩
  · have := HomInitial.quasicategory_point.{u + 1}
    have := E.isCoCartesianFibration.1
    let R : Sieve c.scheme :=
      { arrows := fun T f => liftsAlong φ (c.over.obj (Over.mk f))
        downward_closed := fun {T T'} f ⟨d, ⟨n⟩⟩ g =>
          ⟨d, ⟨c.over.map (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f) ≫ n⟩⟩ }
    exact (descends_iff_isEquivalence_coCartesianSectionsRestrict E.isCoCartesianFibration _ _).2
      (IsEquivalence.of_comp_right
        (isEquivalence_homOfLE_of_eq (by rw [whiskerRight_fst_assoc]; rfl) _)
        (E.descent R fun s => exists_smooth_liftsAlong hφ c s))

/-- **Sheaves on a stack do not depend on the presentation.** The pullback along a weak equivalence
of presentations is an equivalence. -/
theorem isEquivalence_pullback_of_isWeakEquivalence :
    (SheavesOnStack.pullback (P := P) φ).IsEquivalence := by
  have := HomInitial.quasicategory_point.{u + 1}
  have := E.isCoCartesianFibration.1
  have := isEquivalence_toLiftsAlong hφ
  have h := (descends_liftsAlong P hφ).comp (descends_of_isEquivalence E.isCoCartesianFibration _
    (CoherentNerve.isEquivalence_nerveMap (toLiftsAlong φ).asEquivalence.op))
  exact StableHomotopy.isEquivalence_map (IsEquivalence.comp
    ((descends_iff_isEquivalence_coCartesianSectionsRestrict E.isCoCartesianFibration _ _).1 h)
      (isEquivalence_homOfLE_of_eq (by rw [whiskerRight_fst_assoc]; rfl) _))

end ComplementaryLemmas
