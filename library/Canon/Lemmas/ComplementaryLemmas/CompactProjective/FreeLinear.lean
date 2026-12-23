import Canon.Lemmas.ComplementaryLemmas.CompactProjective.Linear
import Canon.PrTensor.CompactProjective
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.InducedCategory

/-!
# Compact projective objects of a linear category

A colimit in a linear category is a weighted colimit over the free linear category on the index
category, with a line at each object. So in a cocomplete linear category the enriched hom-functor
out of an object preserves small weighted colimits exactly if the linear hom-functor preserves small
colimits.
-/

universe u v

open CategoryTheory MonoidalCategory Limits Opposite TensorProduct

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance 10] linearEnrichment

variable {k : Type u} [CommRing k] {J : Type u} [Category.{u} J]

section Lift

variable {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C]

/-- A functor to the full subcategory on its values. -/
def toInduced (K : J ⥤ C) : J ⥤ InducedCategory C K.obj where
  obj j := j
  map f := InducedCategory.homMk (K.map f)
  map_id j := InducedCategory.hom_ext (K.map_id j)
  map_comp f g := InducedCategory.hom_ext (K.map_comp f g)

variable (k) in
/-- The linear extension of a functor to a linear category. -/
noncomputable def freeLift (K : J ⥤ C) : Free k J ⥤ C :=
  Free.lift k (toInduced K) ⋙ inducedFunctor K.obj

instance (K : J ⥤ C) : (freeLift k K).Additive := by
  unfold freeLift
  infer_instance

instance (K : J ⥤ C) : (freeLift k K).Linear k := by
  unfold freeLift
  infer_instance

theorem freeLift_map (K : J ⥤ C) {j j' : J} (f : j ⟶ j') :
    (freeLift k K).map ((Free.embedding k J).map f) = K.map f :=
  (congrArg InducedCategory.Hom.hom (Free.lift_map_single k (toInduced K) f 1)).trans
    (congrArg InducedCategory.Hom.hom (one_smul k ((toInduced K).map f)))

/-- A linear functor is an enriched functor. -/
def linearFunctor {B : Type u} [Category.{u} B] [Preadditive B] [Linear k B] (G : B ⥤ C)
    [G.Additive] [G.Linear k] : EnrichedFunctor (ModuleCat.{u} k) B C where
  obj := G.obj
  map a b := ModuleCat.ofHom (G.mapLinearMap k)
  map_id a := by
    ext
    exact (congrArg G.map (one_smul k (𝟙 a))).trans ((G.map_id a).trans (one_smul k _).symm)
  map_comp a b c := ModuleCat.MonoidalCategory.tensor_ext fun f g => G.map_comp f g

end Lift

section Weight

theorem line_comm (a b : ModuleCat.of k k ⟶ ModuleCat.of k k) : a ≫ b = b ≫ a := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have h (c d : k →ₗ[k] k) : c (d 1) = c 1 * d 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact (h b.hom a.hom).trans ((mul_comm _ _).trans (h a.hom b.hom).symm)

variable (k J) in
/-- The weight with one line at each object. -/
noncomputable def lineWeight :
    EnrichedFunctor (ModuleCat.{u} k) (Free k J)ᵒᵖ (ModuleCat.{u} k) where
  obj _ := ModuleCat.of k k
  map a b := ModuleCat.ofHom ((freeLift k ((Functor.const J).obj (ModuleCat.of k k))).mapLinearMap k
    (X := b.unop) (Y := a.unop))
  map_id a := by
    let L := freeLift k ((Functor.const J).obj (ModuleCat.of k k))
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg L.map (one_smul k (𝟙 a.unop))).trans ((L.map_id a.unop).trans ?_)
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (one_smul k x).symm)
  map_comp a b c := ModuleCat.MonoidalCategory.tensor_ext fun f g =>
    ((freeLift k ((Functor.const J).obj (ModuleCat.of k k))).map_comp g f).trans (line_comm _ _)

/-- On a map of the original category the weight acts as the identity. -/
theorem act_lineWeight {j j' : J} (f : j ⟶ j') (r : k) :
    act (lineWeight k J) (d := j) (d' := j') ((Free.embedding k J).map f) r = r :=
  congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k => g.hom r)
    (freeLift_map ((Functor.const J).obj (ModuleCat.of k k)) f)

/-- A family of maps is natural if it is so for the maps of the original category. -/
theorem isNatural_of_embedding {E : Type v} [EnrichedCategory (ModuleCat.{u} k) E]
    {T : EnrichedFunctor (ModuleCat.{u} k) (Free k J) E} {n : E}
    (φ : ∀ j : J, k →ₗ[k] (T.obj j ⟶[ModuleCat.{u} k] n))
    (h : ∀ (j j' : J) (f : j ⟶ j'),
      φ j 1 = comp ((T.map j j').hom ((Free.embedding k J).map f)) (φ j' 1)) :
    IsNatural (W := lineWeight k J) (F := T) φ := by
  refine ⟨fun j j' f (w : k) => ?_⟩
  let e (f : (show J from j) ⟶ (show J from j')) : j ⟶[ModuleCat.{u} k] j' :=
    (Free.embedding k J).map f
  have h₁ (j : J) : φ j w = w • φ j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have key (f : (show J from j) ⟶ (show J from j')) (r : k) :
      φ j (act (lineWeight k J) (r • e f) w) = comp ((T.map j j').hom (r • e f)) (φ j' w) := by
    have h₂ : act (lineWeight k J) (r • e f) w = r • w :=
      (act_smul (W := lineWeight k J) r (e f) w).trans (congrArg (r • ·) (act_lineWeight f w))
    have h₃ : comp ((T.map j j').hom (r • e f)) (φ j' w) = r • w • φ j 1 := by
      rw [map_smul, h₁ j', h j j' f]
      exact (smul_comp r _ _).trans (congrArg (r • ·) (comp_smul _ w _))
    exact (congrArg (φ j) h₂).trans ((map_smul (φ j) r w).trans
      ((congrArg (r • ·) (h₁ j)).trans h₃.symm))
  have hz (f : j ⟶[ModuleCat.{u} k] j') : φ j (act (lineWeight k J) ((0 : k) • f) w) =
      comp ((T.map j j').hom ((0 : k) • f)) (φ j' w) := by
    rw [map_smul]
    refine (congrArg (φ j) (act_smul (W := lineWeight k J) 0 f w)).trans ?_
    refine Eq.trans ?_ (smul_comp (0 : k) _ _).symm
    exact (congrArg (φ j) (zero_smul k _)).trans ((map_zero (φ j)).trans (zero_smul k _).symm)
  induction f using Finsupp.induction_linear with
  | zero =>
    have := hz 0
    rwa [smul_zero] at this
  | add f f' hf hf' =>
    refine (congrArg (φ j) (act_add (W := lineWeight k J) f f' w)).trans
      ((map_add (φ j) _ _).trans ?_)
    exact (congrArg₂ (· + ·) hf hf').trans ((add_comp _ _ _).symm.trans
      (congrArg (comp · (φ j' w)) (map_add (T.map j j').hom f f').symm))
  | single f r =>
    have := key f r
    rwa [show r • e f = Finsupp.single f r from Finsupp.smul_single_one f r] at this

end Weight

section Cocone

variable {C : Type v} [Category.{u} C] [Preadditive C] [Linear k C] {K : J ⥤ C}

theorem isNatural_cocone (c : Cocone K) :
    IsNatural (W := lineWeight k J) (F := linearFunctor (k := k) (freeLift k K)) (n := c.pt)
      fun j => LinearMap.toSpanSingleton k (K.obj j ⟶ c.pt) (c.ι.app j) := by
  refine isNatural_of_embedding _ fun j j' f => ?_
  have h : (freeLift k K).map ((Free.embedding k J).map f) ≫ ((1 : k) • c.ι.app j') =
      (1 : k) • c.ι.app j := by
    rw [freeLift_map, one_smul, one_smul]
    exact c.w f
  exact h.symm

variable (k) in
/-- A cocone in a linear category as a weighted cocone. -/
noncomputable def lineCocone (c : Cocone K) :
    Enriched.WeightedCocone (lineWeight k J) (linearFunctor (k := k) (freeLift k K)) where
  pt := c.pt
  ι j := ModuleCat.ofHom (LinearMap.toSpanSingleton k (K.obj j ⟶ c.pt) (c.ι.app j))
  naturality j j' := ModuleCat.MonoidalCategory.tensor_ext fun f w =>
    (isNatural_cocone c).act j j' f w

/-- A colimit in a linear category is a weighted colimit. -/
theorem isColimit_lineCocone {c : Cocone K} (hc : IsColimit c) : (lineCocone k c).IsColimit := by
  rw [isColimit_iff]
  intro n φ hφ
  let ψ (j : J) : K.obj j ⟶ n := φ j (1 : k)
  have h₁ (j : J) (w : k) : φ j w = w • ψ j :=
    (congrArg (φ j) (mul_one w).symm).trans (map_smul (φ j) w (1 : k))
  let s : Cocone K := {
    pt := n
    ι := {
      app := ψ
      naturality j j' f := by
        have h := hφ.act j j' ((Free.embedding k J).map f) (1 : k)
        exact ((freeLift_map K f =≫ ψ j').symm.trans (h.symm.trans
          (congrArg (φ j) (act_lineWeight f 1)))).trans (Category.comp_id _).symm } }
  refine ⟨hc.desc s, fun (j : J) (w : k) => ?_, fun g hg => hc.uniq s g fun j => ?_⟩
  · have h : (w • c.ι.app j) ≫ hc.desc s = w • ψ j := by rw [Linear.smul_comp, hc.fac]
    exact h.trans (h₁ j w).symm
  · exact ((one_smul k (c.ι.app j)).symm =≫ g).trans (hg j (1 : k))

/-- If the enriched hom-functor keeps a colimit, so does the linear hom-functor. -/
theorem nonempty_isColimit_linearCoyoneda {c : Cocone K} {x : C}
    (hc : ((lineCocone k c).map (closedEnrichedCoyoneda (ModuleCat.{u} k) x)).IsColimit) :
    Nonempty (IsColimit (((linearCoyoneda k C).obj (op x)).mapCocone c)) := by
  rw [isColimit_iff] at hc
  refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
  let H := (linearCoyoneda k C).obj (op x)
  obtain ⟨g, hg, hu⟩ := hc s.pt
    (fun j => LinearMap.toSpanSingleton k (H.obj (K.obj j) ⟶ s.pt) (s.ι.app j)) <|
      isNatural_of_embedding _ fun j j' f => by
        have h : H.map ((freeLift k K).map ((Free.embedding k J).map f)) ≫ ((1 : k) • s.ι.app j') =
            (1 : k) • s.ι.app j := by
          rw [freeLift_map, one_smul, one_smul]
          exact s.w f
        exact h.symm
  refine ⟨g, fun j => ?_, fun g' hg' => hu g' fun (j : J) (w : k) => ?_⟩
  · exact ((congrArg H.map (one_smul k (c.ι.app j))).symm =≫ g).trans
      ((hg j (1 : k)).trans (one_smul k _))
  · have h : H.map (w • c.ι.app j) = w • H.map (c.ι.app j) :=
      ModuleCat.hom_ext (LinearMap.ext fun p => Linear.comp_smul _ _ _ p w (c.ι.app j))
    exact (h =≫ g').trans ((Linear.smul_comp _ _ _ w _ g').trans (congrArg (w • ·) (hg' j)))

end Cocone

/-- Let `x` be an object of a cocomplete linear category, enriched in modules by its linear
hom-functors. The enriched hom-functor out of `x` preserves small weighted colimits exactly if the
linear hom-functor out of `x` preserves small colimits. -/
theorem preservesWeightedColimits_iff_linearCoyoneda {C : Type v} [Category.{u} C] [Preadditive C]
    [Linear k C] [HasColimitsOfSize.{u, u} C] (x : C) :
    PreservesWeightedColimits (closedEnrichedCoyoneda (ModuleCat.{u} k) x) ↔
      PreservesColimitsOfSize.{u, u} ((linearCoyoneda k C).obj (op x)) :=
  ⟨fun h => ⟨⟨⟨fun hc => nonempty_isColimit_linearCoyoneda
    (h _ _ _ _ (isColimit_lineCocone (k := k) hc))⟩⟩⟩,
    fun _ _ _ _ _ _ hc => isColimit_map_of_preservesColimits hc x⟩

/-- An object of a cocomplete linear category over a field is compact projective exactly if the
enriched hom-functor out of it preserves small weighted colimits. -/
theorem preservesWeightedColimits_iff_isCompactProjective {k : Type u} [Field k] {C : Type (u + 1)}
    [Category.{u} C] [Preadditive C] [Linear k C] [HasColimitsOfSize.{u, u} C] (x : C) :
    PreservesWeightedColimits (closedEnrichedCoyoneda (ModuleCat.{u} k) x) ↔
      PrTensor.IsCompactProjective k x :=
  preservesWeightedColimits_iff_linearCoyoneda x

end ComplementaryLemmas.CompactProjective
