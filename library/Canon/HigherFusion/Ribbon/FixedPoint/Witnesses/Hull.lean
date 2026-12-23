import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Hulls of diagrams of simplicial sets

Every diagram of simplicial sets embeds in one to which all maps extend along monomorphisms.  So
levelwise weak equivalences of diagrams factor through embeddings, and those out of injectively
fibrant diagrams have inverses up to homotopy.

## Main definition

* `Supplements.hull G`: the partial families of simplices of the values of `G`.

## Main results

* `Supplements.exists_mono_mono`: two weakly equivalent diagrams embed in a third.
* `Supplements.exists_inverse`: a weak equivalence back.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {D : Type} [SmallCategory D]

/-- The diagram of all partial families of simplices of the values of a diagram. Every map to it
extends along every monomorphism. -/
def hull (G : D ⥤ SSet.{0}) : D ⥤ SSet.{0} where
  obj d :=
    { obj := fun m => ∀ (d' : D) (_ : d ⟶ d') (m' : SimplexCategoryᵒᵖ) (_ : m ⟶ m'),
        Option ((G.obj d').obj m')
      map := fun φ => ↾fun s d' f m' θ => s d' f m' (φ ≫ θ)
      map_id := fun m => ConcreteCategory.hom_ext _ _ fun s => funext fun d' => funext fun f =>
        funext fun m' => funext fun θ => congrArg (s d' f m') (Category.id_comp θ)
      map_comp := fun φ ψ => ConcreteCategory.hom_ext _ _ fun s => funext fun d' => funext fun f =>
        funext fun m' => funext fun θ => congrArg (s d' f m') (Category.assoc φ ψ θ) }
  map u := { app := fun m => ↾fun s d' f m' θ => s d' (u ≫ f) m' θ }
  map_id d := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    funext fun d' => funext fun f => congrArg (s d') (Category.id_comp f)
  map_comp u v := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    funext fun d' => funext fun f => congrArg (s d') (Category.assoc u v f)

namespace hull

variable (G : D ⥤ SSet.{0})

/-- A simplex is the family of its images. -/
def unit : G ⟶ hull G where
  app d :=
    { app := fun m => ↾fun s d' f m' θ => some ((G.obj d').map θ ((G.map f).app m s))
      naturality := fun m m' φ => ConcreteCategory.hom_ext _ _ fun s => funext fun d' =>
        funext fun f => funext fun m'' => funext fun θ => congrArg some <| by
          refine (congrArg _ (NatTrans.naturality_apply (G.map f) φ s)).trans ?_
          exact ((G.obj d').map_comp_apply φ θ _).symm }
  naturality d d' u := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    funext fun d' => funext fun f => funext fun m' => funext fun θ => congrArg some <|
      congrArg _ (congrArg (fun t => t.app m s) (G.map_comp u f)).symm

/-- The family that is nowhere defined, a global point. -/
def none {F : D ⥤ SSet.{0}} : F ⟶ hull G where
  app d := { app := fun m => ↾fun _ _ _ _ _ => Option.none }

instance : Mono (unit G) := by
  have h (d : D) (m : SimplexCategoryᵒᵖ) : Mono (((unit G).app d).app m) := by
    refine (mono_iff_injective _).2 fun s s' h => ?_
    have h' := Option.some.inj (congrFun (congrFun (congrFun (congrFun h d) (𝟙 d)) m) (𝟙 m))
    rw [G.map_id] at h'
    simpa using h'
  have (d : D) : Mono ((unit G).app d) := NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

open Classical in
/-- Every map to the hull extends along every monomorphism. -/
theorem exists_extension {A B : D ⥤ SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ hull G) :
    ∃ g : B ⟶ hull G, i ≫ g = f := by
  have hi (d : D) (m : SimplexCategoryᵒᵖ) : Function.Injective ((i.app d).app m) :=
    (mono_iff_injective _).1 inferInstance
  let v (d : D) (m : SimplexCategoryᵒᵖ) (b : (B.obj d).obj m) : Option ((G.obj d).obj m) :=
    if h : ∃ a, (i.app d).app m a = b then (f.app d).app m h.choose d (𝟙 d) m (𝟙 m) else Option.none
  have hv (d : D) (m : SimplexCategoryᵒᵖ) (a : (A.obj d).obj m) :
      v d m ((i.app d).app m a) = (f.app d).app m a d (𝟙 d) m (𝟙 m) := by
    have h : ∃ a', (i.app d).app m a' = (i.app d).app m a := ⟨a, rfl⟩
    exact (dif_pos h).trans (by rw [hi d m h.choose_spec])
  refine ⟨{ app := fun d =>
              { app := fun m => ↾fun b d' u m' θ => v d' m' ((B.obj d').map θ ((B.map u).app m b))
                naturality := ?_ }
            naturality := ?_ }, ?_⟩
  · intro m m' φ
    refine ConcreteCategory.hom_ext _ _ fun b => funext fun d' => funext fun u => funext fun m'' =>
      funext fun θ => congrArg (v d' m'') ?_
    refine (congrArg _ (NatTrans.naturality_apply (B.map u) φ b)).trans ?_
    exact ((B.obj d').map_comp_apply φ θ _).symm
  · intro d d' w
    refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun b => funext fun d'' =>
      funext fun u => funext fun m'' => funext fun θ => congrArg (v d'' m'') <| congrArg _ ?_
    exact (congrArg (fun t => t.app m b) (B.map_comp w u)).symm
  · refine NatTrans.ext <| funext fun d => NatTrans.ext <| funext fun m =>
      ConcreteCategory.hom_ext _ _ fun a => funext fun d' => funext fun u => funext fun m' =>
        funext fun θ => ?_
    change v d' m' ((B.obj d').map θ ((B.map u).app m ((i.app d).app m a))) = _
    have h₁ : (B.obj d').map θ ((B.map u).app m ((i.app d).app m a)) =
        (i.app d').app m' ((A.obj d').map θ ((A.map u).app m a)) := by
      rw [NatTrans.naturality_apply (i.app d') θ]
      exact congrArg _ (congrArg (fun t => t.app m a) (i.naturality u)).symm
    rw [h₁, hv]
    have h₂ : (f.app d').app m' ((A.obj d').map θ ((A.map u).app m a)) =
        ((hull G).obj d').map θ (((hull G).map u).app m ((f.app d).app m a)) := by
      rw [NatTrans.naturality_apply (f.app d') θ]
      exact congrArg _ (congrArg (fun t => t.app m a) (f.naturality u))
    rw [h₂]
    change (f.app d).app m a d' (u ≫ 𝟙 d') m' (θ ≫ 𝟙 m') = _
    rw [Category.comp_id, Category.comp_id]

open Classical in
/-- The values of the hull extend maps along monomorphisms of simplicial sets. -/
theorem exists_extension_app {d : D} {K L : SSet.{0}} (i : K ⟶ L) [Mono i]
    (f : K ⟶ (hull G).obj d) : ∃ g : L ⟶ (hull G).obj d, i ≫ g = f := by
  have hi (m : SimplexCategoryᵒᵖ) : Function.Injective (i.app m) :=
    (mono_iff_injective _).1 inferInstance
  let v (d' : D) (u : d ⟶ d') (m : SimplexCategoryᵒᵖ) (b : L.obj m) : Option ((G.obj d').obj m) :=
    if h : ∃ a, i.app m a = b then f.app m h.choose d' u m (𝟙 m) else Option.none
  refine ⟨{ app := fun m => ↾fun b d' u m' θ => v d' u m' (L.map θ b)
            naturality := fun m m' φ => ConcreteCategory.hom_ext _ _ fun b => funext fun d' =>
              funext fun u => funext fun m'' => funext fun θ =>
                congrArg (v d' u m'') (L.map_comp_apply φ θ b).symm }, ?_⟩
  refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun a => funext fun d' =>
    funext fun u => funext fun m' => funext fun θ => ?_
  change v d' u m' (L.map θ (i.app m a)) = _
  have h : ∃ a', i.app m' a' = i.app m' (K.map θ a) := ⟨_, rfl⟩
  rw [← NatTrans.naturality_apply i θ a]
  refine (dif_pos h).trans ?_
  rw [hi m' h.choose_spec, NatTrans.naturality_apply f θ a]
  exact congrArg ((f.app m a) d' u m') (Category.comp_id θ)

/-- The projection from the product with a hull is a weak equivalence. -/
theorem isWeakEquivalence_fst (F : D ⥤ SSet.{0}) (d : D) :
    IsWeakEquivalence ((fst F (hull G)).app d) := by
  refine isWeakEquivalence_of_rlp_monomorphisms fun K L i hi => ⟨fun {f g} sq => ?_⟩
  have := MorphismProperty.monomorphisms.iff i |>.1 hi
  obtain ⟨h, hh⟩ := exists_extension_app G i (f ≫ (snd F (hull G)).app d)
  refine ⟨⟨⟨lift g h, ?_, lift_fst g h⟩⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc i (lift g h) (fst _ _)).trans
      ((congrArg (i ≫ ·) (lift_fst g h)).trans sq.w.symm)
  · exact (Category.assoc i (lift g h) (snd _ _)).trans ((congrArg (i ≫ ·) (lift_snd g h)).trans hh)

/-- The product of an injectively fibrant diagram with a hull is injectively fibrant. -/
theorem isInjectivelyFibrant_tensor {F : D ⥤ SSet.{0}} (hF : IsInjectivelyFibrant F) :
    IsInjectivelyFibrant (F ⊗ hull G) := fun A B i _ hi f => by
  obtain ⟨g, hg⟩ := hF i hi (f ≫ fst _ _)
  obtain ⟨h, hh⟩ := exists_extension G i (f ≫ snd _ _)
  refine ⟨lift g h, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, lift_fst, hg]
  · rw [Category.assoc, lift_snd, hh]

end hull

variable {F F' : D ⥤ SSet.{0}}

/-- Two diagrams joined by a levelwise weak equivalence embed, by levelwise weak equivalences, in a
third one, which is injectively fibrant if the second is. -/
theorem exists_mono_mono (w : F ⟶ F') (hw : ∀ d, IsWeakEquivalence (w.app d)) :
    ∃ (M : D ⥤ SSet.{0}) (i : F ⟶ M) (j : F' ⟶ M), Mono i ∧ Mono j ∧
      (∀ d, IsWeakEquivalence (i.app d)) ∧ (∀ d, IsWeakEquivalence (j.app d)) ∧
      (IsInjectivelyFibrant F' → IsInjectivelyFibrant M) := by
  have hi : lift w (hull.unit F) ≫ snd _ _ = hull.unit F := lift_snd _ _
  have hj : lift (𝟙 F') (hull.none F) ≫ fst _ _ = 𝟙 F' := lift_fst _ _
  refine ⟨F' ⊗ hull F, lift w (hull.unit F), lift (𝟙 F') (hull.none F), ?_, ?_, fun d => ?_,
    fun d => ?_, hull.isInjectivelyFibrant_tensor F⟩
  · exact mono_of_mono_fac hi
  · exact mono_of_mono_fac hj
  · refine (hull.isWeakEquivalence_fst F F' d).of_comp_right ?_
    exact (congrArg (fun t => IsWeakEquivalence (t.app d)) (lift_fst w (hull.unit F))).mpr (hw d)
  · refine (hull.isWeakEquivalence_fst F F' d).of_comp_right ?_
    exact (congrArg (fun t => IsWeakEquivalence (t.app d)) hj).mpr (isWeakEquivalence_id _)

/-- A levelwise weak equivalence out of an injectively fibrant diagram has one back. -/
theorem exists_inverse (hF : IsInjectivelyFibrant F) (w : F ⟶ F')
    (hw : ∀ d, IsWeakEquivalence (w.app d)) :
    ∃ v : F' ⟶ F, ∀ d, IsWeakEquivalence (v.app d) := by
  obtain ⟨M, i, j, _, _, hi, hj, -⟩ := exists_mono_mono w hw
  obtain ⟨r, hr⟩ := hF i hi (𝟙 F)
  refine ⟨j ≫ r, fun d => (hj d).comp ((hi d).of_comp_left ?_)⟩
  exact (congrArg (fun t => IsWeakEquivalence (t.app d)) hr).mpr (isWeakEquivalence_id _)

end Supplements
