import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Duals

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace SimplicialCategory

variable {C : Type} [SmallCategory C] [SimplicialCategory C]
  (P : ∀ (a b : C) (n : ℕ), Set (NArrow a b n)) (hP : ∀ (a b : C) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (x : NArrow a b n), x ∈ P a b n → (sHom a b).map α.op x ∈ P a b m)

theorem levelwiseSubnerveι_mono : Mono (levelwiseSubnerveι P hP) := by
  rw [NatTrans.mono_iff_mono_app]; intro n
  rw [NatTrans.mono_iff_mono_app]; intro q
  rw [mono_iff_injective]
  exact fun _ _ h => Subtype.ext h

end SimplicialCategory

namespace Multisimplex

theorem adjointEmbedding_map_mono {d : ℕ} (k : ℕ) (hk : 0 < k ∧ k < d)
    (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory)
    {X Y : (Multisimplex 2)ᵒᵖ ⥤ SSet.{0}} (f : X ⟶ Y) [Mono f] :
    Mono ((adjointEmbedding k hk m).map f) := by
  have hf : ∀ n q, Function.Injective ((f.app n).app q) := fun n q => by
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app (f.app n)).1
      ((NatTrans.mono_iff_mono_app f).1 inferInstance n) q
  rw [NatTrans.mono_iff_mono_app]; intro n
  rw [NatTrans.mono_iff_mono_app]; intro q
  rw [mono_iff_injective]
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h₁ := congrArg (·.1) h
  have h₂ := congrArg (·.2) h
  exact Prod.ext h₁ (hf _ _ h₂)

end Multisimplex

namespace FreeAdjunction

variable {B : Type} [EnrichedCategory Cat.{0, 0} B] (A : FreeAdjunction B) {d : ℕ} (k : ℕ)
  (hk : 0 < k ∧ k < d) (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory)

theorem adjMultisimplicial_obj_equiv (n : Multisimplex d) (q : SimplexCategoryᵒᵖ) :
    Nonempty ((((A.adjMultisimplicial k hk m).obj (op n)).obj q) ≃
      (∀ i : {i | ((i : Fin d) : ℕ) + 1 < k}, n i ⟶ m i) ×
        ((SimplicialCategory.levelwiseNerve (HomNerve B)).obj
          (op ![n ⟨k - 1, by omega⟩, n ⟨k, hk.2⟩])).obj q) := by
  have e : (Pi.comap (fun _ => SimplexCategory)
      ![(⟨k - 1, by omega⟩ : Fin d), ⟨k, hk.2⟩]).obj n = ![n ⟨k - 1, by omega⟩, n ⟨k, hk.2⟩] := by
    funext j
    fin_cases j <;> rfl
  exact ⟨(opEquiv _ _).prodCongr (Equiv.cast (congrArg (fun v : Multisimplex 2 =>
    ((SimplicialCategory.levelwiseNerve (HomNerve B)).obj (op v)).obj q) e))⟩

theorem unitMultisimplicial_eq_and_unitArrow_mem : ∃ h,
    A.unitMultisimplicial k hk m = (Multisimplex.adjointEmbedding k hk m).obj
      ((SimplicialCategory.levelwiseSubnerve A.unitSubcomputad h).toFunctor ⋙ Functor.const _) ∧
    (ComposableArrows.mk₁ (C := SimplicialCategory.Level (HomNerve B) 1) A.unitArrow) ∈
      (SimplicialCategory.levelwiseSubnerve A.unitSubcomputad h).obj (op fun _ => ⦋1⦌) := by
  refine ⟨fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS), rfl, ?_⟩
  intro i j h
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
  · exact fun Q hQ _ => hQ.id_mem _ _
  · exact fun Q _ hS => hS _ (Or.inr (Or.inr rfl))
  · exact absurd hj (by change ¬ (_ + 1 + 1 < 2); omega)
  · exact absurd (show 1 ≤ 0 from h) (by omega)
  · exact fun Q hQ _ => hQ.id_mem _ _
  · exact absurd hj (by change ¬ (_ + 1 + 1 < 2); omega)
  all_goals exact absurd hi (by change ¬ (_ + 1 + 1 < 2); omega)

theorem leftMultisimplicial_eq_and_leftArrow_mem : ∃ h,
    A.leftMultisimplicial k hk m = (Multisimplex.adjointEmbedding k hk m).obj
      ((SimplicialCategory.levelwiseSubnerve A.leftSubcomputad h).toFunctor ⋙ Functor.const _) ∧
    (ComposableArrows.mk₁ (C := SimplicialCategory.Level (HomNerve B) 0) A.leftArrow) ∈
      (SimplicialCategory.levelwiseSubnerve A.leftSubcomputad h).obj (op ![⦋1⦌, ⦋0⦌]) := by
  refine ⟨fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS), rfl, ?_⟩
  intro i j h
  rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
  · exact fun Q hQ _ => hQ.id_mem _ _
  · exact fun Q _ hS => hS _ rfl
  · exact absurd hj (by change ¬ (_ + 1 + 1 < 2); omega)
  · exact absurd (show 1 ≤ 0 from h) (by omega)
  · exact fun Q hQ _ => hQ.id_mem _ _
  · exact absurd hj (by change ¬ (_ + 1 + 1 < 2); omega)
  all_goals exact absurd hi (by change ¬ (_ + 1 + 1 < 2); omega)

theorem counitToAdj_mono : Mono (A.counitToAdj k hk m) :=
  @Multisimplex.adjointEmbedding_map_mono _ k hk m _ _ _
    (SimplicialCategory.levelwiseSubnerveι_mono _ _)

theorem exists_comp_counitToAdj_eq_leftToAdj :
    ∃ i : A.leftMultisimplicial k hk m ⟶ A.counitMultisimplicial k hk m,
      i ≫ A.counitToAdj k hk m = A.leftToAdj k hk m := by
  have h : SimplicialCategory.levelwiseSubnerve A.leftSubcomputad
      (fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS)) ≤
      SimplicialCategory.levelwiseSubnerve A.counitSubcomputad
        (fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS)) :=
    fun _ _ hs i j hij Q hQ hS => hs i j hij Q hQ fun s hs' => hS s (by
      rw [Set.mem_singleton_iff.1 hs']; exact Or.inl rfl)
  exact ⟨(Multisimplex.adjointEmbedding k hk m).map
    (Functor.whiskerRight (Subfunctor.homOfLe h) _),
    ((Multisimplex.adjointEmbedding k hk m).map_comp _ _).symm.trans (congrArg _
      ((Functor.whiskerRight_comp _ _ _).symm.trans
        (congrArg (Functor.whiskerRight · _) (Subfunctor.homOfLe_ι h))))⟩

theorem leftToAdj_mono : Mono (A.leftToAdj k hk m) :=
  @Multisimplex.adjointEmbedding_map_mono _ k hk m _ _ _
    (SimplicialCategory.levelwiseSubnerveι_mono _ _)

theorem exists_comp_unitToAdj_eq_leftToAdj :
    ∃ i : A.leftMultisimplicial k hk m ⟶ A.unitMultisimplicial k hk m,
      i ≫ A.unitToAdj k hk m = A.leftToAdj k hk m := by
  have h : SimplicialCategory.levelwiseSubnerve A.leftSubcomputad
      (fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS)) ≤
      SimplicialCategory.levelwiseSubnerve A.unitSubcomputad
        (fun _ _ _ _ α _ hx Q hQ hS => hQ.map_mem α (hx Q hQ hS)) :=
    fun _ _ hs i j hij Q hQ hS => hs i j hij Q hQ fun s hs' => hS s (by
      rw [Set.mem_singleton_iff.1 hs']; exact Or.inl rfl)
  exact ⟨(Multisimplex.adjointEmbedding k hk m).map
    (Functor.whiskerRight (Subfunctor.homOfLe h) _),
    ((Multisimplex.adjointEmbedding k hk m).map_comp _ _).symm.trans (congrArg _
      ((Functor.whiskerRight_comp _ _ _).symm.trans
        (congrArg (Functor.whiskerRight · _) (Subfunctor.homOfLe_ι h))))⟩

end FreeAdjunction

namespace FreeDualsGammaCategory

variable (D : FreeDualsGammaCategory) (d : ℕ) [NeZero d]

theorem fold_map {x y : D.gamma.obj (FinPointed.of 2)} (f : x ⟶ y) :
    (D.gamma.map (FinPointed.fold 2)).toFunctor.map f ≫ (D.fold.app y).hom =
      (D.fold.app x).hom ≫ ((D.gamma.map (FinPointed.proj 2 0)).toFunctor.map f ⊗ₘ
        (D.gamma.map (FinPointed.proj 2 1)).toFunctor.map f) :=
  D.fold.hom.naturality f

theorem star_mem_generators :
    (ComposableArrows.mk₀ D.star : (D.dualNerve d).obj (FinPointed.of 1, op fun _ => ⦋0⦌)) ∈
      (D.generators d).obj (FinPointed.of 1, op fun _ => ⦋0⦌) := by
  rintro _ ⟨G, hG, rfl⟩
  exact hG

theorem exists_map_star_of_mem_generators (a : FinPointed × (Multisimplex d)ᵒᵖ)
    (x : (D.dualNerve d).obj a) (hx : x ∈ (D.generators d).obj a) :
    ∃ f : (FinPointed.of 1, op fun _ => ⦋0⦌) ⟶ a,
      (D.dualNerve d).map f (ComposableArrows.mk₀ D.star) = x := by
  let G : Subfunctor (D.dualNerve d) :=
    { obj a := {x | ∃ f : (FinPointed.of 1, op fun _ => ⦋0⦌) ⟶ a,
        (D.dualNerve d).map f (ComposableArrows.mk₀ D.star) = x}
      map g := by
        rintro _ ⟨f, rfl⟩
        exact ⟨f ≫ g, Functor.map_comp_apply _ _ _ _⟩ }
  exact hx _ ⟨G, ⟨𝟙 _, Functor.map_id_apply _ _ _⟩, rfl⟩

theorem const_star_mem_generators (n : Multisimplex d) :
    ((Functor.const (Fin ((n 0).len + 1))).obj D.star :
      (D.dualNerve d).obj (FinPointed.of 1, op n)) ∈
      (D.generators d).obj (FinPointed.of 1, op n) := by
  let φ : n ⟶ (fun _ => ⦋0⦌ : Multisimplex d) := fun _ => SimplexCategory.const _ _ 0
  have h := (D.generators d).map (Prod.mkHom (𝟙 (FinPointed.of 1)) φ.op)
    (star_mem_generators D d)
  have e : (D.dualNerve d).map (Prod.mkHom (𝟙 (FinPointed.of 1)) φ.op)
      (ComposableArrows.mk₀ D.star) = (Functor.const (Fin ((n 0).len + 1))).obj D.star := by
    simp only [dualNerve, Functor.comp_map, Functor.prod'_map, evaluationUncurried_map]
    rw [show (Prod.fst FinPointed (Multisimplex d)ᵒᵖ).map (Prod.mkHom (𝟙 (FinPointed.of 1)) φ.op) =
      𝟙 _ from rfl, D.gamma.map_id, nerveFunctor.map_id, NatTrans.id_app]
    rfl
  exact e ▸ h

theorem localizer_mono : Mono (D.localizer d) := by
  rw [NatTrans.mono_iff_mono_app]; intro n
  rw [NatTrans.mono_iff_mono_app]; intro q
  rw [mono_iff_injective]
  exact fun _ _ h => Subtype.ext h

end FreeDualsGammaCategory

namespace SmoothMultisimplicialPresheaf

variable {B : Type} [EnrichedCategory Cat.{0, 0} B] (A : FreeAdjunction B)
  (D : FreeDualsGammaCategory) (d : ℕ) [NeZero d]

theorem globularLocalizingSet_le_dualsLocalizingSet :
    globularLocalizingSet d ≤ dualsLocalizingSet A D d :=
  le_sup_left.trans le_sup_left

theorem leftToAdj_localizers_le_dualsLocalizingSet :
    MorphismProperty.externalProducts (Prod.fst _ _) (Prod.snd _ _) discreteCorepr
      (MorphismProperty.ofHoms fun p : Σ k : {k : ℕ // 0 < k ∧ k < d},
        ({i | ((i : Fin d) : ℕ) + 1 < k.1} → SimplexCategory) => A.leftToAdj p.1.1 p.1.2 p.2) ≤
      dualsLocalizingSet A D d :=
  le_sup_right.trans le_sup_left

theorem localizer_mem_dualsLocalizingSet (V : CartesianSpaceᵒᵖ) :
    dualsLocalizingSet A D d
      (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' ((Prod.fst _ _ ⋙ Prod.snd _ _).prod'
        (Prod.snd _ _))).whiskerLeft ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr V)) (D.localizer d)))) := by
  have h := MorphismProperty.ofHoms.mk (f := fun p : CartesianSpaceᵒᵖ ×
      {f : Arrow (FinPointed × (Multisimplex d)ᵒᵖ ⥤ SSet.{0}) //
        MorphismProperty.ofHoms (fun _ : Unit => D.localizer d) f.hom} =>
      ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' ((Prod.fst _ _ ⋙ Prod.snd _ _).prod'
        (Prod.snd _ _))).whiskerLeft ((externalProductBifunctor _ _ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr p.1)) p.2.1.hom)))
    (V, ⟨Arrow.mk (D.localizer d), MorphismProperty.ofHoms.mk ()⟩)
  exact (le_sup_right : _ ≤ dualsLocalizingSet A D d) _ h

theorem globularWeakEquivalences_le_dualsWeakEquivalences :
    globularWeakEquivalences d ≤ dualsWeakEquivalences A D d := by
  unfold dualsWeakEquivalences globularWeakEquivalences SimplicialPresheaf.localWeakEquivalences
    SimplicialPresheaf.IsLocal
  exact fun _ _ _ hf Z hZ =>
    hf Z ⟨hZ.1, fun _ _ s hs => hZ.2 s (globularLocalizingSet_le_dualsLocalizingSet A D d _ hs)⟩

theorem dualsFibrations_le_globularFibrations :
    dualsFibrations A D d ≤ globularFibrations d := by
  unfold dualsFibrations globularFibrations SimplicialPresheaf.localFibrations
  exact MorphismProperty.antitone_rlp
    (inf_le_inf_left _ (globularWeakEquivalences_le_dualsWeakEquivalences A D d))

theorem dualsFibrations_terminal :
    dualsFibrations A D d (terminal.from (⊤_ SmoothMultisimplicialPresheaf (Fin d))) := by
  have : IsIso (terminal.from (⊤_ SmoothMultisimplicialPresheaf (Fin d))) :=
    ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

variable {A D} {d} (k : ℕ) (hk : 0 < k ∧ k < d)
  (m : {i | ((i : Fin d) : ℕ) + 1 < k} → SimplexCategory) (C : SmoothDualsCategory A D d)

theorem unitSubobject_eq_top (H : ∀ (c : CartesianSpaceᵒᵖ × FinPointed)
    (v : (((cotensor C.1).obj (op (A.unitMultisimplicial k hk m))).obj (c, op fun _ => ⦋0⦌)) _⦋0⦌),
    ∃ w, SSet.π₀.mk v = SSet.π₀.mk ((((cotensor C.1).map (A.unitToAdj k hk m).op).app
      (c, op fun _ => ⦋0⦌)).app (op ⦋0⦌) w)) :
    unitSubobject k hk m C = ⊤ :=
  eq_top_iff.2 (le_sSup fun a _ _ _ _ _ => H a.1 _)

theorem not_mem_unitSubobject (H : ∀ c : CartesianSpaceᵒᵖ × FinPointed,
    IsEmpty ((((cotensor C.1).obj (op (A.adjMultisimplicial k hk m))).obj
      (c, op fun _ => ⦋0⦌)) _⦋0⦌))
    (a : SmoothMultisimplicialIndex (Fin d)) (q : SimplexCategoryᵒᵖ)
    (σ : (((cotensor C.1).obj (op (A.unitMultisimplicial k hk m))).obj a).obj q) :
    σ ∉ (unitSubobject k hk m C).obj (a, q) := by
  rintro ⟨_, ⟨G, hG, rfl⟩, hσ⟩
  obtain ⟨w, -⟩ := hG a q σ hσ (fun _ => SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0)
  exact (H a.1).false w

end SmoothMultisimplicialPresheaf

end CategoryTheory

namespace StructuredManifoldSite

open SmoothMultisimplicialPresheaf

variable {S : StructuredManifoldSite} {d : ℕ} [NeZero d]
  (R : GlobularFibrantReplacement CartesianSpace.goodOpenCover d) {B : Type} [EnrichedCategory Cat.{0, 0} B]
  {A : FreeAdjunction B} {D : FreeDualsGammaCategory}
  {j₀ : S.CartesianEmbedding} (Bord : S.SmoothBordismCategory d j₀)
  (C : SmoothDualsCategory A D d)

theorem dualsCorePresheaf_eq_corePresheaf :
    dualsCorePresheaf R Bord C = corePresheaf R Bord C.1 :=
  rfl

theorem nonempty_dualsCorePresheaf_iso {j₁ : S.CartesianEmbedding}
    (Bord' : S.SmoothBordismCategory d j₁) (e : Bord.toFunctor ≅ Bord'.toFunctor) :
    Nonempty (dualsCorePresheaf R Bord C ≅ dualsCorePresheaf R Bord' C) :=
  ⟨Functor.isoWhiskerLeft (representableStructure S d).op
    (Functor.isoWhiskerRight (NatIso.op e.symm) (globularFunctorObjectFunctor R C.1 ⋙
      R.obj ⋙ Multisimplex.evalZero (A := CartesianSpaceᵒᵖ × FinPointed) Set.univ ⋙
        (Functor.whiskeringLeft _ _ _).obj (Prod.sectL _
          (op fun i : ↥(Set.univ : Set (Fin d))ᶜ => (i.2 (Set.mem_univ i.1)).elim))))⟩

end StructuredManifoldSite

namespace CategoryTheory

namespace FreeDualsGammaCategory

section DiscreteCommGroup

variable (G : Type) [CommGroup G]

@[instance_reducible]
def discreteExactPairing (X Y : Discrete G) (h : X.as * Y.as = 1) : ExactPairing X Y where
  coevaluation' := Discrete.eqToHom (by simp [h])
  evaluation' := Discrete.eqToHom (by simp [mul_comm Y.as X.as, h])
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

local instance discreteRightRigid : RightRigidCategory (Discrete G) where
  rightDual X :=
    { rightDual := Discrete.mk X.as⁻¹, exact := discreteExactPairing G X _ (mul_inv_cancel X.as) }

local instance discreteLeftRigid : LeftRigidCategory (Discrete G) where
  leftDual X :=
    { leftDual := Discrete.mk X.as⁻¹, exact := discreteExactPairing G _ X (inv_mul_cancel X.as) }

local instance discreteRigid : RigidCategory (Discrete G) where

local instance discreteSymmetric : SymmetricCategory (Discrete G) where
  symmetry _ _ := Subsingleton.elim _ _

end DiscreteCommGroup

attribute [local instance] discreteRightRigid discreteLeftRigid discreteRigid discreteSymmetric in
theorem isEmpty_star_iso_unit (D : FreeDualsGammaCategory) :
    IsEmpty (D.star ≅ 𝟙_ (D.gamma.obj (FinPointed.of 1))) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨F, hF, ⟨e⟩⟩ := D.exists_braided (Discrete (Multiplicative ℤ))
    (Discrete.mk (Multiplicative.ofAdd 1))
  let _ : F.Braided := hF
  have h1 := Discrete.eq_of_hom (e.symm ≪≫ F.mapIso h ≪≫ (Functor.Monoidal.εIso F).symm).hom
  simp at h1

end FreeDualsGammaCategory

end CategoryTheory
