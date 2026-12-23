import Canon.InfinityCat.BeckChevalleyDescent
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.OrderedElementsVertices
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Tests for the totalisation of an augmented cosimplicial infinity-category

* Ordinal sum with `[0]` on the left raises the dimension by one, fixes the new least element and
  shifts a map above it; the coface at `[n]` misses that element, also for `n = -1`.
* A point of the totalisation is a coCartesian section over the simplex category.
* Coaugmentations and comparison maps exist; a right inverse of evaluation at `[-1]` gives the
  comparison map by restriction, and two comparison maps are naturally equivalent.
* For the constant family on a Kan complex `K` the coaugmentation is the identity of `K` and the
  comparison map sends a point to its constant section; for `K` two points the map to the
  constant section of one of them is not a comparison map.
* For a family of partial orders the points of the totalisation are the compatible families, the
  comparison map sends an element to the family of its images, and examples show an empty
  totalisation and a comparison map that is not injective.
-/

namespace InfinityCat.BeckChevalleyDescentSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AugmentedSimplexCategory AugDelta

section Combinatorics

/-- Ordinal sum with `[0]` sends the augmentation to `[0]`. -/
theorem bottomShift_point : bottomShift.{u}.obj point = zero :=
  rfl

/-- Ordinal sum with `[0]` sends `[n]` to `[n + 1]`. -/
theorem bottomShift_obj (n : ℕ) :
    bottomShift.{u}.obj (AsSmall.up.obj (WithInitial.of ⦋n⦌)) =
      AsSmall.up.obj (WithInitial.of ⦋0 + n + 1⦌) :=
  rfl

/-- The shift of a map of the simplex category, as a map of the simplex category. -/
abbrev shiftMap {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ⦋0 + m + 1⦌ ⟶ ⦋0 + n + 1⦌ :=
  WithInitial.down (AsSmall.down.map
    (bottomShift.{u}.map (AsSmall.up.map (AugmentedSimplexCategory.inclusion.map α))))

/-- The shift fixes the new least element and is the map above it. -/
theorem shiftMap_val {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (0 + m + 1 + 1)) :
    ((shiftMap.{u} α).toOrderHom i).val =
      if h : i.val = 0 then 0
      else (α.toOrderHom ⟨i.val - 1, by have := i.isLt; show _ < m + 1; omega⟩).val + 1 := by
  have hl : inl' ⦋0⦌ ⦋m⦌ ≫ shiftMap.{u} α = inl' ⦋0⦌ ⦋n⦌ :=
    congrArg WithInitial.down ((inl_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory))
      (AugmentedSimplexCategory.inclusion.map α)).trans (Category.id_comp _))
  have hr : inr' ⦋0⦌ ⦋m⦌ ≫ shiftMap.{u} α = α ≫ inr' ⦋0⦌ ⦋n⦌ :=
    congrArg WithInitial.down (inr_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory))
      (AugmentedSimplexCategory.inclusion.map α))
  have hl' := congrArg (fun f => SimplexCategory.Hom.toOrderHom f 0) hl
  split_ifs with h
  · have e : (inl' ⦋0⦌ ⦋m⦌).toOrderHom 0 = i := Fin.ext (by rw [inl'_eval]; simp [h])
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at hl'
    rw [e] at hl'
    rw [hl', inl'_eval]
    simp
  · let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
    have e : (inr' ⦋0⦌ ⦋m⦌).toOrderHom j = i := Fin.ext (by rw [inr'_eval]; simp [j]; omega)
    have hr' := congrArg (fun f => SimplexCategory.Hom.toOrderHom f j) hr
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at hr'
    rw [e] at hr'
    rw [hr', inr'_eval]
    simp [j]
    omega

/-- The shift of the map `[-1] ⟶ [n]` sends the point to the new least element. -/
theorem bottomShift_from_point (n : ℕ) :
    ((WithInitial.down (AsSmall.down.map (bottomShift.{u}.map
      (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)))))
        : ⦋0⦌ ⟶ ⦋0 + n + 1⦌).toOrderHom 0).val = 0 := by
  show ((inl' ⦋0⦌ ⦋n⦌).toOrderHom 0).val = 0
  rw [inl'_eval]
  simp

/-- The coface at `[n]` omits the new least element. -/
theorem bottomCoface_val (n : ℕ) (i : Fin (n + 1)) :
    ((WithInitial.down (AsSmall.down.map
      (bottomCoface.{u} (AsSmall.up.obj (WithInitial.of ⦋n⦌)))) : ⦋n⦌ ⟶ ⦋0 + n + 1⦌).toOrderHom
        i).val = i.val + 1 := by
  show ((inr' ⦋0⦌ ⦋n⦌).toOrderHom i).val = _
  rw [inr'_eval]
  simp
  omega

/-- The cofaces are natural: the squares of the cofaces commute. -/
theorem bottomCoface_naturality {x y : AsSmall.{u} AugmentedSimplexCategory} (f : x ⟶ y) :
    f ≫ bottomCoface y = bottomCoface x ≫ bottomShift.map f :=
  ULift.ext _ _ (inr_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory))
    (AsSmall.down.map f)).symm

/-- The coface at the augmentation is the only map `[-1] ⟶ [0]`. -/
theorem bottomCoface_point (f : point.{u} ⟶ zero) : bottomCoface point = f :=
  ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

end Combinatorics

section General

variable {X : SSet.{u}} (p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)) [InnerFibration p]

omit [InnerFibration p] in
/-- A point of the totalisation is a map from the nerve of the simplex category over the
inclusion that sends all morphisms to coCartesian edges. -/
theorem vertex_mem_totalization_iff (s : nerve (AsSmall.{u} SimplexCategory) ⟶ X) :
    ((homVertexEquiv _ X s, stdSimplex.obj₀Equiv.symm 0) :
        ((ihom (nerve (AsSmall.{u} SimplexCategory))).obj X ⊗ (Δ[0] : SSet.{u})) _⦋0⦌) ∈
          (coCartesianSections p (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _)).obj (op ⦋0⦌) ↔
      s ≫ p = AugDelta.inclusion ∧ ∀ e, IsCoCartesianEdge p (s.app _ e) := by
  rw [CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff, IsCoCartesianSection,
    whiskerRight_fst, lift_fst_assoc, Category.id_comp]

/-- The totalisation consists of these coCartesian sections. -/
theorem totalization_obj :
    (totalization p).obj =
      (coCartesianSections p (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) : SSet.{u}) :=
  rfl

/-- A coaugmentation exists. -/
theorem exists_isCoaugmentation (hp : IsCoCartesianFibration p) :
    ∃ G, IsCoaugmentation p G := by
  obtain ⟨G, hG⟩ := hp.exists_isAssociatedFunctor
    (nerve.edgeMk (bottomCoface AugDelta.point))
  exact ⟨ObjectProperty.homMk G, hG⟩

/-- Two coaugmentations are naturally equivalent. -/
theorem isCoaugmentation_unique {Y : SSet.{u}}
    (q : Y ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)) [InnerFibration q]
    (hq : IsCoCartesianFibration q) {G G' : augmentationCategory q ⟶ zerothCategory q}
    (hG : IsCoaugmentation q G) (hG' : IsCoaugmentation q G') :
    AreNaturallyEquivalent G.hom G'.hom := by
  obtain ⟨h, hc, h₀, h₁⟩ := hG
  obtain ⟨h', hc', h₀', h₁'⟩ := hG'
  exact hq.areNaturallyEquivalent_transport (D := AsSmall.{u} AugmentedSimplexCategory)
    (nerve.edgeMk (bottomCoface AugDelta.point)) hc hc' (h₀.trans h₀'.symm) h₁ h₁'

/-- A comparison map exists and two of them are naturally equivalent. -/
theorem exists_comparison_unique (hp : IsCoCartesianFibration p) :
    (∃ θ, IsTotalizationComparison p θ) ∧ ∀ θ θ', IsTotalizationComparison p θ →
      IsTotalizationComparison p θ' → AreNaturallyEquivalent θ.hom θ'.hom :=
  ⟨exists_isTotalizationComparison p hp, fun _ _ h h' => h.areNaturallyEquivalent hp h'⟩

/-- A right inverse of evaluation at `[-1]`, restricted to the simplex category, is the
comparison map. -/
theorem isTotalizationComparison_of_section (hp : IsCoCartesianFibration p)
    (s : augmentationCategory p ⟶ augmentedSections p) (hs : s ≫ evalPoint p = 𝟙 _) :
    IsTotalizationComparison p (s ≫ restrictToTotalization p) := by
  obtain ⟨hA, -, g, h₁, -⟩ := isEquivalence_evalPoint p hp
  have : Quasicategory (augmentedSections p).obj := hA
  have : Quasicategory (totalization p).obj := (totalization p).property
  have hs' : s.hom ≫ (evalPoint p).hom = 𝟙 _ := congrArg (fun f => f.hom) hs
  have a := AreNaturallyEquivalent.comp_left h₁ ((evalPoint p).hom ≫ s.hom)
  rw [Category.comp_id, Category.assoc, reassoc_of% hs'] at a
  have b := AreNaturallyEquivalent.comp_right
    (AreNaturallyEquivalent.trans a (AreNaturallyEquivalent.symm h₁))
    (restrictToTotalization p).hom
  rw [Category.id_comp, Category.assoc] at b
  exact b

end General

/-- The base of the constant families. -/
abbrev base : SSet.{0} := nerve (AsSmall.{0} AugmentedSimplexCategory)

section Constant

variable (K : SSet.{0}) [KanComplex K]

local instance innerFibration_constant : InnerFibration (fst base K) :=
  (isCoCartesianFibration_fst base K).1

/-- The coaugmentation of the constant family on `K` is the identity of `K`. -/
theorem isCoaugmentation_constant :
    IsCoaugmentation (fst base K) (ObjectProperty.homMk
      ((fibreFstIso base K _).hom ≫ (fibreFstIso base K _).inv)) :=
  isAssociatedFunctor_fst (K := K) (nerve.edgeMk (bottomCoface AugDelta.point))

/-- The terms at `[-1]` and at `[0]` of the constant family on `K` are copies of `K`. -/
theorem nonempty_iso_constant :
    Nonempty ((augmentationCategory (fst base K)).obj ≅ K) ∧
      Nonempty ((zerothCategory (fst base K)).obj ≅ K) :=
  ⟨⟨fibreFstIso base K _⟩, ⟨fibreFstIso base K _⟩⟩

/-- The constant sections form a map from `K`, with family the identity. -/
theorem exists_constantSections :
    ∃ s : K ⟶ (coCartesianSections (fst base K) (fst base Δ[0]) : SSet.{0}),
      MonoidalClosed.uncurry (s ≫ (coCartesianSections (fst base K) (fst base Δ[0])).ι ≫ fst _ _) =
        𝟙 (base ⊗ K) :=
  let ⟨s, hs, _⟩ := exists_hom_coCartesianFamilies (q := fst base K) (g := fst base Δ[0])
    (𝟙 (base ⊗ K)) (stdSimplex.isTerminalObj₀.from K)
    (by rw [Category.id_comp, whiskerLeft_fst]) fun e y => isCoCartesianEdge_fst base K _
  ⟨s, hs⟩

/-- There is a comparison map of the constant family that sends each point to its constant
section. -/
theorem exists_diagonal :
    ∃ θ : augmentationCategory (fst base K) ⟶ totalization (fst base K),
      IsTotalizationComparison (fst base K) θ ∧
        ∀ (k : (augmentationCategory (fst base K)).obj _⦋0⦌) n,
          ((coCartesianSectionsEval (fst base K) (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) n).app _
            (θ.hom.app _ k)).2 = k.1.2 := by
  obtain ⟨s, hs⟩ := exists_constantSections K
  let σ : augmentationCategory (fst base K) ⟶ augmentedSections (fst base K) :=
    ObjectProperty.homMk ((fibreFstIso base K _).hom ≫ s)
  refine ⟨σ ≫ restrictToTotalization _, isTotalizationComparison_of_section _
    (isCoCartesianFibration_fst base K) σ ?_, fun k n => ?_⟩
  · let v : base _⦋0⦌ := nerveEquiv.symm AugDelta.point
    have hev : s ≫ coCartesianSectionsEval (fst base K) (fst base Δ[0]) v =
        lift (SSet.const v) (𝟙 K) := by
      refine (comp_lift_const_assoc v s _).trans
        ((congrArg (lift (SSet.const v) (𝟙 K) ≫ ·) ?_).trans (Category.comp_id _))
      exact (MonoidalClosed.uncurry_natural_left s _).symm.trans hs
    have hfin : (fibreFstIso base K v).hom ≫ lift (SSet.const v) (𝟙 K) =
        (fibre (fst base K) v).ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, comp_const]
        exact (fibre_ι_comp (fst base K) v).symm
      · rw [Category.assoc, lift_snd, Category.comp_id]
        rfl
    refine ObjectProperty.hom_ext _ ((cancel_mono (fibre (fst base K) v).ι).1 ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (σ.hom ≫ ·) (Subcomplex.lift_ι _
      (range_le_fibre (fst base K) v _
        ((coCartesianSectionsEval_comp (fst base K) _ _).trans (lift_fst _ _)))))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg ((fibreFstIso base K v).hom ≫ ·) hev).trans hfin)
  · refine (congrArg Prod.snd
      (CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ n _)).trans ?_
    have h := CoCartesianSectionsSanity.coCartesianSectionsRestrict_vertex (fst base K)
      (fst base Δ[0]) AugDelta.inclusion (σ.hom.app _ k)
    have h₁ := congrArg (fun x => (homVertexEquiv _ (base ⊗ K)).symm x.1) h
    refine (congrArg (fun f => (f.app _ n).2) (h₁.trans (Equiv.symm_apply_apply _ _))).trans ?_
    have h₂ := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (s ≫ (coCartesianSections (fst base K) (fst base Δ[0])).ι ≫ fst _ _)
      ((fibreFstIso base K _).hom.app _ k)
    rw [hs, Category.comp_id] at h₂
    refine (congrArg (fun f => (f.app _ (AugDelta.inclusion.app _ n)).2) h₂).trans ?_
    exact const_app_vertex k.1.2 (AugDelta.inclusion.app _ n)

end Constant

section TwoPoints

/-- The nerve of the discrete category on two objects. -/
abbrev twoPoints : SSet.{0} := nerve (Discrete Bool)

local instance kanComplex_twoPoints : KanComplex twoPoints :=
  @HigherCat.kanComplex_nerve_of_groupoid (Discrete Bool) (Groupoid.ofIsIso fun _ => inferInstance)

local instance innerFibration_twoPoints : InnerFibration (fst base twoPoints) :=
  (isCoCartesianFibration_fst base twoPoints).1

/-- For the constant family on two points, a map that sends everything to the constant section
of one point is not a comparison map. -/
theorem not_isTotalizationComparison_const :
    ¬ ∀ c : (totalization (fst base twoPoints)).obj _⦋0⦌,
      IsTotalizationComparison (fst base twoPoints) (ObjectProperty.homMk (SSet.const c)) := by
  intro h
  obtain ⟨θ₀, hθ₀, hev⟩ := exists_diagonal twoPoints
  let pt : Bool → (augmentationCategory (fst base twoPoints)).obj _⦋0⦌ := fun b =>
    (fibreFstIso base twoPoints _).inv.app _ (nerveEquiv.symm (Discrete.mk b))
  let θ : augmentationCategory (fst base twoPoints) ⟶ totalization (fst base twoPoints) :=
    ObjectProperty.homMk (SSet.const (θ₀.hom.app _ (pt false)))
  obtain ⟨H, h₀, h₁, -⟩ :=
    (h (θ₀.hom.app _ (pt false))).areNaturallyEquivalent (isCoCartesianFibration_fst _ _) hθ₀
  let n : (nerve (AsSmall.{0} SimplexCategory)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)
  let e := (TwoCells.componentEdge (f := θ) (g := θ₀) H h₀ h₁ (pt true)).map
    (coCartesianSectionsEval (fst base twoPoints) (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) n ≫
      snd base twoPoints)
  have ha : (coCartesianSectionsEval (fst base twoPoints)
      (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) n ≫ snd base twoPoints).app _ (θ.hom.app _ (pt true)) =
        nerveEquiv.symm (Discrete.mk false) :=
    (congrArg _ (const_app_vertex _ _)).trans (hev (pt false) n)
  have hb : (coCartesianSectionsEval (fst base twoPoints)
      (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) n ≫ snd base twoPoints).app _ (θ₀.hom.app _ (pt true)) =
        nerveEquiv.symm (Discrete.mk true) :=
    hev (pt true) n
  have q := Discrete.eq_of_hom (nerve.homEquiv (e.ofEq ha hb))
  simp at q

/-- For the constant family on two points, a map that sends everything to one point is not a
coaugmentation. -/
theorem not_isCoaugmentation_const :
    ¬ ∀ c : (zerothCategory (fst base twoPoints)).obj _⦋0⦌,
      IsCoaugmentation (fst base twoPoints) (ObjectProperty.homMk (SSet.const c)) := by
  intro h
  let pt : Bool → (augmentationCategory (fst base twoPoints)).obj _⦋0⦌ := fun b =>
    (fibreFstIso base twoPoints _).inv.app _ (nerveEquiv.symm (Discrete.mk b))
  let x : (zerothCategory (fst base twoPoints)).obj _⦋0⦌ :=
    (fibreFstIso base twoPoints _).inv.app _ (nerveEquiv.symm (Discrete.mk false))
  let G : augmentationCategory (fst base twoPoints) ⟶ zerothCategory (fst base twoPoints) :=
    ObjectProperty.homMk (SSet.const x)
  obtain ⟨H, -, h₀, h₁⟩ := h x
  let e := (TwoCells.componentEdge (f := fibreInclusion (fst base twoPoints) AugDelta.point)
    (g := G ≫ fibreInclusion (fst base twoPoints) AugDelta.zero) H h₀ h₁ (pt true)).map
    (snd base twoPoints)
  have hb : (snd base twoPoints).app _
      ((G ≫ fibreInclusion (fst base twoPoints) AugDelta.zero).hom.app _ (pt true)) =
        nerveEquiv.symm (Discrete.mk false) :=
    congrArg (fun y => y.1.2) (const_app_vertex x (pt true))
  have ha : (snd base twoPoints).app _
      ((fibreInclusion (fst base twoPoints) AugDelta.point).hom.app _ (pt true)) =
        nerveEquiv.symm (Discrete.mk true) :=
    rfl
  have q := Discrete.eq_of_hom (nerve.homEquiv (e.ofEq ha hb))
  simp at q

end TwoPoints

section OrderedFamilies

open OrderedElements

/-- An object of the simplex category in the augmented simplex category. -/
abbrev cosimplicialObj (n : SimplexCategory) : AugDelta.{0} := AsSmall.up.obj (WithInitial.of n)

/-- The object `[n]` of the augmented simplex category. -/
abbrev obj (n : ℕ) : AugDelta.{0} := cosimplicialObj ⦋n⦌

/-- A map of the simplex category in the augmented simplex category. -/
abbrev cosimplicialMap {m n : SimplexCategory} (f : m ⟶ n) : cosimplicialObj m ⟶ cosimplicialObj
    n :=
  AsSmall.up.map (WithInitial.incl.map f)

/-- The value of a map `[m] ⟶ [n]` of the augmented simplex category. -/
abbrev value {m n : ℕ} (f : obj m ⟶ obj n) (i : Fin (m + 1)) : ℕ :=
  ((WithInitial.down (AsSmall.down.map f :
    (WithInitial.of ⦋m⦌ : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌)).toOrderHom i : ℕ)

/-- The coface at `[0]` has value `1`, not `0`. -/
theorem value_bottomCoface_zero :
    value (m := 0) (n := 1) (AugDelta.bottomCoface (obj 0)) 0 = 1 := by
  decide

/-- The coface at `[-1]` is the only map to `[0]`. -/
theorem eq_bottomCoface_of_point (f : AugDelta.point.{0} ⟶ AugDelta.zero) :
    f = AugDelta.bottomCoface AugDelta.point := by
  apply ULift.down_injective
  exact WithInitial.starInitial.hom_ext _ _

local instance innerFibration_π {G : AugDelta.{0} ⥤ PartOrd.{0}} :
    InnerFibration (nerveMap (π G)) :=
  (OrderedElements.isCoCartesianFibration_nerveMap_π G).1

section Families

variable (F : AugDelta.{0} ⥤ PartOrd.{0})

/-- For a family of partial orders the coaugmentation is the map of `[-1] ⟶ [0]` on elements. -/
theorem isCoaugmentation_iff
    (G : augmentationCategory (nerveMap (π F)) ⟶ zerothCategory (nerveMap (π F))) :
    IsCoaugmentation (nerveMap (π F)) G ↔ ∀ x, G.hom.app _ (fibrePoint (F := F) AugDelta.point x) =
      fibrePoint (F := F) AugDelta.zero (F.map (AugDelta.bottomCoface AugDelta.point) x) := by
  refine ⟨fun h x => app_fibrePoint_of_isAssociatedFunctor F h x, fun h => ?_⟩
  have : Quiver.IsThin (Fibre F AugDelta.zero.{0}) := fun _ _ => inferInstance
  have e : G.hom = pushMap F (AugDelta.bottomCoface AugDelta.point) := by
    refine (cancel_mono (fibreIso F AugDelta.zero).inv).1 (nerve_hom_ext_of_isThin fun k => ?_)
    obtain ⟨x, rfl⟩ := (fibrePoint_bijective F AugDelta.point).2 k
    exact congrArg ((fibreIso F AugDelta.zero).inv.app _)
      ((h x).trans (app_fibrePoint_of_isAssociatedFunctor F (isAssociatedFunctor_pushMap F _)
        x).symm)
  unfold IsCoaugmentation
  rw [e]
  exact isAssociatedFunctor_pushMap F _

/-- Evaluation at `[n]` of a point of the totalisation, as a point of the fibre over `[n]`. -/
noncomputable def evalAt (n : SimplexCategory) :
    (totalization (nerveMap (π F))).obj ⟶
      (fibre (nerveMap (π F)) (nerveEquiv.symm (cosimplicialObj n)) : SSet.{0}) :=
  Subcomplex.lift (coCartesianSectionsEval (nerveMap (π F)) _ (nerveEquiv.symm (AsSmall.up.obj n)))
    (range_le_fibre _ _ _ ((coCartesianSectionsEval_comp _ _ _).trans
      (by rw [whiskerRight_fst, lift_fst_assoc]; exact const_comp _ _)))

/-- Two maps into the nerve of the ordered elements with the same composite to the
cosimplicialObj and the
same vertices are equal. -/
theorem hom_ext_nerve_over {K : SSet.{0}} {f g : K ⟶ nerve (OrderedElements F)}
    (h : f ≫ nerveMap (π F) = g ≫ nerveMap (π F)) (h₀ : ∀ k, f.app (op ⦋0⦌) k = g.app _ k) :
    f = g := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  have hobj : ∀ i, (f.app Δ σ).obj i = (g.app Δ σ).obj i := fun i => by
    let v : ⦋0⦌ ⟶ Δ.unop := SimplexCategory.const ⦋0⦌ Δ.unop i
    have hv := h₀ (K.map v.op σ)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
    exact congrArg (fun x : ComposableArrows (OrderedElements F) 0 => x.obj 0) hv
  refine CategoryTheory.Functor.ext hobj fun i j φ => (π F).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom (ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) σ :) φ

/-- The points of the totalisation with their values, as one map of two variables. -/
noncomputable abbrev family :
    nerve (AsSmall.{0} SimplexCategory) ⊗ (coCartesianSections (nerveMap (π F))
      (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) : SSet.{0}) ⟶ nerve (OrderedElements F) :=
  MonoidalClosed.uncurry ((coCartesianSections (nerveMap (π F))
    (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _)).ι ≫ fst _ _)

/-- The value at `[n]` of a point of the totalisation. -/
theorem evalAt_val (n : SimplexCategory)
    (v : (coCartesianSections (nerveMap (π F))
      (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) : SSet.{0}) _⦋0⦌) :
    ((evalAt F n).app _ v).1 =
      (family F).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj n), v) :=
  congrArg (fun a => (family F).app (op ⦋0⦌) (a, v))
    ((congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (nerve (AsSmall.{0} SimplexCategory)).map r.op
      (nerveEquiv.symm (AsSmall.up.obj n))) (Subsingleton.elim _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom ((nerve (AsSmall.{0} SimplexCategory)).map_id _) _))

/-- A point of the totalisation is a compatible family of elements over the simplex category. -/
theorem exists_family (v : (coCartesianSections (nerveMap (π F))
      (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) : SSet.{0}) _⦋0⦌) :
    ∃ x : ∀ n, F.obj (cosimplicialObj n), (∀ n, (evalAt F n).app _ v = fibrePoint (F := F)
      (cosimplicialObj n) (x n)) ∧
      ∀ {m n : SimplexCategory} (f : m ⟶ n), x n = F.map (cosimplicialMap f) (x m) := by
  choose x hx using fun n => (fibrePoint_bijective F (cosimplicialObj n)).2 ((evalAt F n).app _ v)
  refine ⟨x, fun n => (hx n).symm, fun {m n} f => ?_⟩
  let S := (coCartesianSections (nerveMap (π F))
    (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) : SSet.{0})
  let e : (nerve (AsSmall.{0} SimplexCategory)) _⦋1⦌ :=
    ComposableArrows.mk₁ (AsSmall.up.map f)
  let d : (nerve (AsSmall.{0} SimplexCategory) ⊗ S) _⦋1⦌ := (e, S.σ 0 v)
  refine eq_map_of_isCoCartesianEdge F (a := cosimplicialObj m) (b := cosimplicialObj n)
    (e := (family F).app _ d) ?_ ?_ ?_ ?_
  · rw [← fibrePoint_val, hx, evalAt_val, ← δ_naturality_apply]
    exact congrArg ((family F).app _)
      (Prod.ext (nerveEquiv.injective rfl) (SSet.δ_comp_σ_succ_apply (S := S) 0 v))
  · rw [← fibrePoint_val, hx, evalAt_val, ← δ_naturality_apply]
    exact congrArg ((family F).app _)
      (Prod.ext (nerveEquiv.injective rfl) (SSet.δ_comp_σ_self_apply (S := S) 0 v))
  · have h := uncurry_coCartesianSections_comp (q := nerveMap (π F))
      (g := AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) (𝟙 _)
    rw [Category.id_comp, Category.id_comp] at h
    rw [← NatTrans.comp_app_apply, family, h, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply]
    change AugDelta.inclusion.{0}.app (op ⦋1⦌) e = ComposableArrows.mk₁ (cosimplicialMap f)
    exact nerveMap_app_mk₁ (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)
      (AsSmall.up.map f)
  · have h := isCoCartesianEdge_uncurry_coCartesianSections (q := nerveMap (π F))
      (g := AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) (𝟙 _) e v
    rwa [Category.id_comp] at h

/-- Every compatible family is the family of exactly one point of the totalisation. -/
theorem existsUnique_vertex (x : ∀ n, F.obj (cosimplicialObj n))
    (hx : ∀ {m n : SimplexCategory} (f : m ⟶ n), x n = F.map (cosimplicialMap f) (x m)) :
    ∃! v : (coCartesianSections (nerveMap (π F))
      (AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) : SSet.{0}) _⦋0⦌,
      ∀ n, (evalAt F n).app _ v = fibrePoint (F := F) (cosimplicialObj n) (x n) := by
  let S : AsSmall.{0} SimplexCategory ⥤ OrderedElements F :=
    { obj := fun a => ⟨cosimplicialObj (AsSmall.down.obj a), x (AsSmall.down.obj a)⟩
      map := fun {a b} f => ⟨cosimplicialMap (AsSmall.down.map f), (hx (AsSmall.down.map f)).ge⟩
      map_id := fun _ => Subtype.ext (by simp [cosimplicialMap]; rfl)
      map_comp := fun _ _ => Subtype.ext (by simp [cosimplicialMap]; rfl) }
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianSections (q := nerveMap (π F))
    (g := AugDelta.inclusion.{0} ▷ Δ[0] ≫ fst _ _) (fst _ Δ[0] ≫ nerveMap S) (𝟙 _)
    (by
      rw [Category.assoc, ← nerveMap_comp', MonoidalCategory.whiskerLeft_id, Category.id_comp,
        whiskerRight_fst]
      rfl)
    (fun e y => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      show IsCoCartesianEdge _ ((nerveMap S).app _ (ComposableArrows.mk₁ f))
      rw [nerveMap_app_mk₁]
      exact (isCoCartesianEdge_iff F _).2 (hx (AsSmall.down.map f)).symm)
  let z : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  have h₀ : ∀ n, (evalAt F n).app _ (h.app _ z) = fibrePoint (F := F) (cosimplicialObj n) (x n)
    := by
    refine fun n => Subtype.ext ?_
    rw [fibrePoint_val]
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
      (hh.symm.trans (MonoidalClosed.uncurry_natural_left _ _)) (op ⦋0⦌))
      ((nerveEquiv.symm (AsSmall.up.obj n), z) :
        (nerve (AsSmall.{0} SimplexCategory) ⊗ Δ[0] : SSet.{0}) _⦋0⦌)
    refine Eq.trans ?_ (hn.symm.trans (nerveEquiv.injective rfl))
    exact evalAt_val F n (h.app _ z)
  refine ⟨h.app _ z, h₀, fun v hv => ?_⟩
  refine SSet.yonedaEquiv.symm.injective (coCartesianSections_hom_ext ?_ ?_)
  · refine hom_ext_nerve_over F ?_ ?_
    · refine (uncurry_coCartesianSections_comp _).trans (Eq.trans ?_
        (uncurry_coCartesianSections_comp _).symm)
      exact congrArg (fun c => nerve (AsSmall.{0} SimplexCategory) ◁ c ≫ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rintro ⟨a, y⟩
      obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective a
      obtain rfl : y = z := stdSimplex.obj₀Equiv.injective ((Fin.fin_one_eq_zero _).trans
        (Fin.fin_one_eq_zero _).symm)
      simp only [MonoidalClosed.uncurry_natural_left]
      change (family F).app _ (_, (SSet.yonedaEquiv.symm v).app _ z) =
        (family F).app _ (_, (SSet.yonedaEquiv.symm (h.app _ z)).app _ z)
      rw [yonedaEquiv_symm_app_id, yonedaEquiv_symm_app_id]
      exact (evalAt_val F n v).symm.trans ((congrArg Subtype.val ((hv n).trans (h₀ n).symm)).trans
        (evalAt_val F n _))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Families

section Values

variable (F : AugDelta.{0} ⥤ PartOrd.{0})

/-- The map from `[-1]` to an object of the augmented simplex category. -/
abbrev fromPoint (b : AugDelta.{0}) : AugDelta.point ⟶ b :=
  AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj b))

/-- The points of the coCartesian sections over the augmented simplex category with their values,
as one map of two variables. -/
noncomputable abbrev augmentedFamily :
    nerve AugDelta.{0} ⊗ (coCartesianSections (nerveMap (π F))
      (fst (nerve AugDelta.{0}) Δ[0]) : SSet.{0}) ⟶ nerve (OrderedElements F) :=
  MonoidalClosed.uncurry ((coCartesianSections (nerveMap (π F))
    (fst (nerve AugDelta.{0}) Δ[0])).ι ≫ fst _ _)

/-- An element over `[-1]` is the value of a coCartesian section over the augmented simplex
category with values its images. -/
theorem exists_augmented_vertex (x : F.obj AugDelta.point) :
    ∃ w : (coCartesianSections (nerveMap (π F)) (fst (nerve AugDelta.{0}) Δ[0]) : SSet.{0}) _⦋0⦌,
      ∀ b, (augmentedFamily F).app (op ⦋0⦌) (nerveEquiv.symm b, w) =
        nerveEquiv.symm (⟨b, F.map (fromPoint b) x⟩ : OrderedElements F) := by
  have hx : ∀ {a b : AugDelta.{0}} (f : a ⟶ b),
      F.map f (F.map (fromPoint a) x) = F.map (fromPoint b) x := fun f => by
    rw [map_map_apply]
    exact congrArg (fun φ => F.map φ x) (ULift.down_injective (WithInitial.starInitial.hom_ext _ _))
  let S : AugDelta.{0} ⥤ OrderedElements F :=
    { obj := fun b => ⟨b, F.map (fromPoint b) x⟩
      map := fun f => ⟨f, (hx f).le⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianSections (q := nerveMap (π F))
    (g := fst (nerve AugDelta.{0}) Δ[0]) (fst _ Δ[0] ≫ nerveMap S) (𝟙 _)
    (by
      rw [Category.assoc, ← nerveMap_comp', MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl)
    (fun e y => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      show IsCoCartesianEdge _ ((nerveMap S).app _ (ComposableArrows.mk₁ f))
      rw [nerveMap_app_mk₁]
      exact (isCoCartesianEdge_iff F _).2 (hx f))
  let z : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  refine ⟨h.app _ z, fun b => ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hh.symm.trans (MonoidalClosed.uncurry_natural_left _ _)) (op ⦋0⦌))
    ((nerveEquiv.symm b, z) : (nerve AugDelta.{0} ⊗ Δ[0] : SSet.{0}) _⦋0⦌)).symm.trans
      (nerveEquiv.injective rfl)

/-- An equality of maps of two variables on elements. -/
theorem app_eq_of_whisker_eq {A A' B B' C : SSet.{0}} {r : B ⟶ B'} {φ : A ⊗ B' ⟶ C} {i : A ⟶ A'}
    {ψ : A' ⊗ B ⟶ C} (h : A ◁ r ≫ φ = i ▷ B ≫ ψ) (Δ : SimplexCategoryᵒᵖ) (a : A.obj Δ)
    (b : B.obj Δ) : φ.app Δ (a, r.app Δ b) = ψ.app Δ (i.app Δ a, b) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) ((a, b) : (A ⊗ B).obj Δ)

/-- The values of the restriction of a coCartesian section over the augmented simplex category
are its values. -/
theorem whiskerLeft_restrict_family :
    nerve (AsSmall.{0} SimplexCategory) ◁ coCartesianSectionsRestrict (nerveMap (π F))
      (fst (nerve AugDelta.{0}) Δ[0]) AugDelta.inclusion ≫ family F =
        AugDelta.inclusion.{0} ▷ _ ≫ augmentedFamily F := by
  rw [family, augmentedFamily, ← MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.uncurry_pre_app]
  exact congrArg MonoidalClosed.uncurry ((Subcomplex.lift_ι_assoc _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg _ (whiskerRight_fst _ _)).trans
      (Category.assoc _ _ _).symm)))

/-- The value at `[-1]` of a coCartesian section over the augmented simplex category. -/
theorem evalPoint_val (w : (coCartesianSections (nerveMap (π F))
      (fst (nerve AugDelta.{0}) Δ[0]) : SSet.{0}) _⦋0⦌) :
    ((evalPoint (nerveMap (π F))).hom.app _ w).1 =
      (augmentedFamily F).app (op ⦋0⦌) (nerveEquiv.symm AugDelta.point.{0}, w) :=
  congrArg (fun a => (augmentedFamily F).app (op ⦋0⦌) (a, w))
    ((congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (nerve AugDelta.{0}).map r.op
      (nerveEquiv.symm AugDelta.point.{0})) (Subsingleton.elim _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom ((nerve AugDelta.{0}).map_id _) _))

/-- The value at `[n]` of the restriction of a coCartesian section over the augmented simplex
category. -/
theorem evalAt_restrict_val (n : SimplexCategory) (w : (coCartesianSections (nerveMap (π F))
      (fst (nerve AugDelta.{0}) Δ[0]) : SSet.{0}) _⦋0⦌) :
    ((evalAt F n).app _ ((coCartesianSectionsRestrict (nerveMap (π F))
      (fst (nerve AugDelta.{0}) Δ[0]) AugDelta.inclusion).app _ w)).1 =
        (augmentedFamily F).app (op ⦋0⦌) (nerveEquiv.symm (cosimplicialObj n), w) :=
  (evalAt_val F n _).trans ((app_eq_of_whisker_eq (whiskerLeft_restrict_family F) (op ⦋0⦌)
    (nerveEquiv.symm (AsSmall.up.obj n)) w).trans
      (congrArg (fun a => (augmentedFamily F).app (op ⦋0⦌) (a, w)) (nerveEquiv.injective rfl)))

/-- The comparison map sends an element over `[-1]` to the family of its images. -/
theorem evalAt_isTotalizationComparison
    {θ : augmentationCategory (nerveMap (π F)) ⟶ totalization (nerveMap (π F))}
    (hθ : IsTotalizationComparison (nerveMap (π F)) θ) (n : SimplexCategory)
    (x : F.obj AugDelta.point) :
    (evalAt F n).app _ (θ.hom.app _ (fibrePoint (F := F) AugDelta.point x)) =
      fibrePoint (F := F) (cosimplicialObj n) (F.map (fromPoint (cosimplicialObj n)) x) := by
  obtain ⟨w, hw⟩ := exists_augmented_vertex F x
  have h₁ : (evalPoint (nerveMap (π F))).hom.app _ w = fibrePoint (F := F) AugDelta.point x := by
    refine Subtype.ext (((evalPoint_val F w).trans (hw AugDelta.point)).trans ?_)
    rw [fibrePoint_val, show fromPoint AugDelta.point.{0} = 𝟙 _ from
      ULift.down_injective (WithInitial.starInitial.hom_ext _ _), F.map_id]
    rfl
  have h₂ := app_eq_of_areNaturallyEquivalent F
    (AreNaturallyEquivalent.comp_right hθ (evalAt F n)) w
  refine (congrArg (fun a => (evalAt F n).app _ (θ.hom.app _ a)) h₁).symm.trans (h₂.trans ?_)
  exact Subtype.ext ((evalAt_restrict_val F n w).trans
    ((hw (cosimplicialObj n)).trans (fibrePoint_val F _ _).symm))

/-- The comparison map followed by evaluation at `[0]` is the coaugmentation on elements. -/
theorem evalAt_zero_isTotalizationComparison
    {θ : augmentationCategory (nerveMap (π F)) ⟶ totalization (nerveMap (π F))}
    (hθ : IsTotalizationComparison (nerveMap (π F)) θ)
    {G : augmentationCategory (nerveMap (π F)) ⟶ zerothCategory (nerveMap (π F))}
    (hG : IsCoaugmentation (nerveMap (π F)) G)
    (v : (augmentationCategory (nerveMap (π F))).obj _⦋0⦌) :
    (evalAt F ⦋0⦌).app _ (θ.hom.app _ v) = G.hom.app _ v := by
  obtain ⟨x, rfl⟩ := (fibrePoint_bijective F AugDelta.point).2 v
  rw [evalAt_isTotalizationComparison F hθ, (isCoaugmentation_iff F G).1 hG,
    eq_bottomCoface_of_point (fromPoint (cosimplicialObj ⦋0⦌))]
  rfl

end Values

section Examples

/-- The family `[n] ↦ {0 < ⋯ < n}`, empty at `[-1]`. -/
def finFamily : AugDelta.{0} ⥤ PartOrd.{0} :=
  AsSmall.down ⋙ WithInitial.lift (C := SimplexCategory)
    { obj := fun n => PartOrd.of (Fin (n.len + 1))
      map := fun f => PartOrd.ofHom f.toOrderHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
    (Z := PartOrd.of (Fin 0)) (fun _ => PartOrd.ofHom ⟨fun x => x.elim0, fun x => x.elim0⟩)
    fun _ _ _ => PartOrd.hom_ext (OrderHom.ext _ _ (funext fun x => x.elim0))

/-- The constant family of `{0 < 1}`. -/
abbrev twoFamily : AugDelta.{0} ⥤ PartOrd.{0} := (Functor.const _).obj (PartOrd.of (Fin 2))

/-- The family with `{0 < 1}` at `[-1]` and a point elsewhere. -/
def collapseFamily : AugDelta.{0} ⥤ PartOrd.{0} :=
  AsSmall.down ⋙ WithInitial.lift (C := SimplexCategory)
    ((Functor.const SimplexCategory).obj (PartOrd.of PUnit.{1}))
    (Z := PartOrd.of (Fin 2)) (fun _ => PartOrd.ofHom ⟨fun _ => PUnit.unit, fun _ _ _ => le_rfl⟩)
    fun _ _ _ => rfl

/-- The augmentation of `[n] ↦ {0 < ⋯ < n}` is empty. -/
theorem isEmpty_augmentationCategory_finFamily :
    IsEmpty ((augmentationCategory (nerveMap (π finFamily))).obj _⦋0⦌) :=
  ⟨fun v => Fin.elim0 ((fibrePoint_bijective finFamily AugDelta.point).2 v).choose⟩

/-- Its zeroth term has exactly one point. -/
theorem exists_eq_zerothCategory_finFamily :
    ∃ v : (zerothCategory (nerveMap (π finFamily))).obj _⦋0⦌, ∀ w, w = v := by
  refine ⟨fibrePoint (F := finFamily) AugDelta.zero (0 : Fin 1), fun v => ?_⟩
  obtain ⟨x, rfl⟩ := (fibrePoint_bijective finFamily AugDelta.zero).2 v
  exact congrArg _ ((Fin.fin_one_eq_zero x).trans rfl)

/-- The totalisation of `[n] ↦ {0 < ⋯ < n}` is empty, although the greatest elements form a
family with `α xₘ ≤ xₙ`. -/
theorem isEmpty_totalization_finFamily :
    IsEmpty ((totalization (nerveMap (π finFamily))).obj _⦋0⦌) := ⟨fun v => by
  obtain ⟨x, -, hx⟩ := exists_family finFamily v
  have h : ∀ i : Fin 2, x ⦋1⦌ = (SimplexCategory.δ i).toOrderHom (0 : Fin 1) := fun i =>
    (hx (SimplexCategory.δ i)).trans (congrArg ((SimplexCategory.δ i).toOrderHom)
      (Fin.fin_one_eq_zero (x ⦋0⦌)))
  exact absurd (show (1 : Fin 2) = 0 from (h 0).symm.trans (h 1)) (by decide)⟩

/-- The totalisation of the collapsing family has exactly one point. -/
theorem exists_eq_totalization_collapseFamily :
    ∃ v : (totalization (nerveMap (π collapseFamily))).obj _⦋0⦌, ∀ w, w = v := by
  obtain ⟨v, -, h⟩ := existsUnique_vertex collapseFamily (fun _ => PUnit.unit) fun _ => rfl
  refine ⟨v, fun w => h w fun n => ?_⟩
  obtain ⟨x, hx, -⟩ := exists_family collapseFamily w
  exact hx n

/-- The constant map to the greatest element is a map of fibres of the constant family. -/
noncomputable def topMap :
    augmentationCategory (nerveMap (π twoFamily)) ⟶ zerothCategory (nerveMap (π twoFamily)) :=
  ObjectProperty.homMk (SSet.const (fibrePoint (F := twoFamily) AugDelta.zero (1 : Fin 2)))

/-- For the constant family the greatest element is not the coaugmentation, although every
element is below it. -/
theorem not_isCoaugmentation_topMap : ¬ IsCoaugmentation (nerveMap (π twoFamily)) topMap := by
  intro h
  have h₀ := (isCoaugmentation_iff twoFamily topMap).1 h (0 : Fin 2)
  have h₁ : fibrePoint (F := twoFamily) AugDelta.zero (1 : Fin 2) =
      fibrePoint (F := twoFamily) AugDelta.zero (0 : Fin 2) :=
    (ConcreteCategory.congr_hom ((zerothCategory (nerveMap (π twoFamily))).obj.map_id _)
      _).symm.trans
      ((congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (zerothCategory (nerveMap (π twoFamily))).obj.map r.op
        (fibrePoint (F := twoFamily) AugDelta.zero (1 : Fin 2))) (Subsingleton.elim (𝟙 _)
          _)).trans h₀)
  exact absurd (show (1 : Fin 2) = 0 from (fibrePoint_bijective twoFamily AugDelta.zero).1 h₁)
    (by decide)

/-- For the constant family a comparison map keeps the two elements apart, so no constant map is
one. -/
theorem injective_isTotalizationComparison_twoFamily
    {θ : augmentationCategory (nerveMap (π twoFamily)) ⟶ totalization (nerveMap (π twoFamily))}
    (hθ : IsTotalizationComparison (nerveMap (π twoFamily)) θ) :
    Function.Injective (θ.hom.app (op ⦋0⦌)) := by
  intro a b h
  obtain ⟨x, rfl⟩ := (fibrePoint_bijective twoFamily AugDelta.point).2 a
  obtain ⟨y, rfl⟩ := (fibrePoint_bijective twoFamily AugDelta.point).2 b
  exact congrArg _ ((fibrePoint_bijective twoFamily (cosimplicialObj ⦋0⦌)).1
    ((evalAt_isTotalizationComparison twoFamily hθ ⦋0⦌ x).symm.trans
      ((congrArg ((evalAt twoFamily ⦋0⦌).app _) h).trans
        (evalAt_isTotalizationComparison twoFamily hθ ⦋0⦌ y))))

/-- For the collapsing family a comparison map is not injective. -/
theorem not_injective_isTotalizationComparison_collapseFamily
    {θ : augmentationCategory (nerveMap (π collapseFamily)) ⟶
      totalization (nerveMap (π collapseFamily))}
    (_ : IsTotalizationComparison (nerveMap (π collapseFamily)) θ) :
    ¬ Function.Injective (θ.hom.app (op ⦋0⦌)) := fun h => by
  obtain ⟨v, hv⟩ := exists_eq_totalization_collapseFamily
  exact absurd (show (0 : Fin 2) = 1 from (fibrePoint_bijective collapseFamily AugDelta.point).1
    (h ((hv _).trans (hv _).symm))) (by decide)

end Examples

end OrderedFamilies

end InfinityCat.BeckChevalleyDescentSanity
