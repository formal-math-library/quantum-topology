import Canon.InfinityCat.Collage.Proofs.Filtered
import Canon.InfinityCat.Collage.Proofs.Homotopy
import Canon.InfinityCat.Collage.Proofs.Interval
import Canon.HigherCat.ArrowSpace
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.SSet.FilteredContractible
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Contractible cone spaces

Let `M` be a presheaf of Kan complexes on a category `E`, let `T_m` be functors of `E` to itself
with natural maps `z ⟶ T_m z ⟵ u_m` for a tower of objects `u_m`, and suppose that the colimit of
a sequence of presheaves over the `M (T_m z)` maps by homotopy equivalences to the product of
`M z` with the colimit of the `M u_m`, compatibly with these maps.  If some `M u_m` has a vertex,
the cone space of `M` is contractible: a finite diagram of cones lifts to the colimit, hence to a
stage, where it is joined by the two natural maps to itself and to a diagram of cones constant at
some `u_m`, which becomes constant at a later stage.

## Main result

* `CoherentNerve.Collage.isContractible_coneSpace`.
-/

universe w v u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace CoherentNerve.Collage

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Two maps from a finite simplicial set to stages of a sequence that agree in the colimit agree
at every late stage. -/
private theorem exists_eq_later {D : ℕ ⥤ SSet.{w}} {C : Cocone D} (hC : IsColimit C) {S : SSet.{w}}
    [S.Finite] {i j : ℕ} (a : S ⟶ D.obj i) (b : S ⟶ D.obj j)
    (h : a ≫ C.ι.app i = b ≫ C.ι.app j) :
    ∃ N, ∀ n (hi : i ≤ n) (hj : j ≤ n), N ≤ n → a ≫ D.map (homOfLE hi) = b ≫ D.map (homOfLE hj) := by
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  obtain ⟨N, v, v', hv⟩ := IsCardinalPresentable.exists_eq_of_isColimit.{w} Cardinal.aleph0 hC
    (a ≫ D.map (homOfLE (le_max_left i j))) (b ≫ D.map (homOfLE (le_max_right i j)))
    (by rw [Category.assoc, Category.assoc, C.w, C.w, h])
  refine ⟨N, fun n hi hj hn => ?_⟩
  have e := congrArg (· ≫ D.map (homOfLE hn)) hv
  simp only [Category.assoc, ← D.map_comp] at e
  exact e

section replacement

variable {X Z : SSet.{v}} [SSet.KanComplex X] [SSet.KanComplex Z]

/-- The end of the mapping path space of a homotopy equivalence of Kan complexes is a trivial
fibration. -/
theorem rlp_monomorphisms_hoPullback_snd {f : X ⟶ Z} (hf : InfinityCat.IsHomotopyEquivalence f) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp (HigherCat.hoPullback.snd f (𝟙 Z)) := by
  have := HigherCat.fibration_hoPullback_snd f (𝟙 Z)
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ?_
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  have hw : HigherCat.IsWeakEquivalence f := HigherCat.isWeakEquivalence_of_homotopyInverse f g
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (HigherCat.HomotopyClass.mk_eq_of_homotopy K)
  refine (HigherCat.isWeakEquivalence_hoPullback_lift_id f).of_comp_left ?_
  rw [HigherCat.hoPullback.lift_snd]
  exact hw

end replacement

variable {E : Type u} [Category.{v} E] {M : Eᵒᵖ ⥤ SSet.{v}}

variable (M) in
/-- The projection of the product with a simplicial set to the presheaf. -/
noncomputable def tensorFst (K : SSet.{v}) : tensorConst M K ⟶ M where
  app a := fst (M.obj a) K
  naturality _ _ f := whiskerRight_fst (M.map f) K

variable (M) in
/-- The projection of the product with a simplicial set to that simplicial set. -/
noncomputable def tensorSnd (K : SSet.{v}) : tensorConst M K ⟶ (Functor.const Eᵒᵖ).obj K where
  app a := snd (M.obj a) K
  naturality _ _ f := (whiskerRight_snd (M.map f) K).trans (Category.comp_id _).symm

variable (M) in
/-- The constant presheaf at the value at an object, over the constant functor. -/
def constToValue (u : E) :
    (Functor.const Eᵒᵖ).obj (M.obj (op u)) ⟶ ((Functor.const E).obj u).op ⋙ M where
  app _ := 𝟙 (M.obj (op u))
  naturality _ _ _ :=
    congrArg (fun h : M.obj (op u) ⟶ M.obj (op u) => 𝟙 (M.obj (op u)) ≫ h) (M.map_id (op u)).symm

section paths

variable {N : Eᵒᵖ ⥤ SSet.{v}} (φ : N ⟶ M)

/-- The mapping path spaces of a map of presheaves. -/
noncomputable abbrev pathPresheaf : Eᵒᵖ ⥤ SSet.{v} :=
  HigherCat.hoPullbackFunctor φ (𝟙 M)

/-- The start of a path. -/
noncomputable def pathSource : pathPresheaf φ ⟶ N where
  app a := HigherCat.hoPullback.fst (φ.app a) ((𝟙 M : M ⟶ M).app a)
  naturality _ _ f := HigherCat.hoPullback.map_fst (N.map f) (M.map f) (M.map f)
    (φ.naturality f).symm ((𝟙 M : M ⟶ M).naturality f).symm

/-- The end of a path. -/
noncomputable def pathTarget : pathPresheaf φ ⟶ M where
  app a := HigherCat.hoPullback.snd (φ.app a) ((𝟙 M : M ⟶ M).app a)
  naturality _ _ f := HigherCat.hoPullback.map_snd (N.map f) (M.map f) (M.map f)
    (φ.naturality f).symm ((𝟙 M : M ⟶ M).naturality f).symm

/-- The paths, as a homotopy of maps of presheaves. -/
noncomputable def pathHomotopyNatTrans : tensorConst (pathPresheaf φ) Δ[1] ⟶ M where
  app a := (β_ _ _).hom ≫
    MonoidalClosed.uncurry (HigherCat.hoPullback.path (φ.app a) ((𝟙 M : M ⟶ M).app a))
  naturality a b f := by
    show (pathPresheaf φ).map f ▷ Δ[1] ≫ (β_ _ _).hom ≫ _ = _
    refine (BraidedCategory.braiding_naturality_left_assoc _ _ _).trans
      ((congrArg ((β_ _ _).hom ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry (HigherCat.hoPullback.map_path (N.map f) (M.map f)
        (M.map f) (φ.naturality f).symm ((𝟙 M : M ⟶ M).naturality f).symm)).trans
          (MonoidalClosed.uncurry_natural_right _ _))

theorem ι₀_pathHomotopyNatTrans (a : Eᵒᵖ) :
    SSet.ι₀ ≫ (pathHomotopyNatTrans φ).app a = (pathSource φ).app a ≫ φ.app a := by
  show _ = HigherCat.hoPullback.fst (φ.app a) ((𝟙 M : M ⟶ M).app a) ≫ φ.app a
  refine Eq.trans ?_ (HigherCat.hoPullback.condition₀ (φ.app a) ((𝟙 M : M ⟶ M).app a)).symm
  refine Eq.trans ?_ (HigherCat.pathSpace.comp_ev _ 0).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (by
    ext : 1 <;> simp [HigherCat.pathSpace.incl] <;> rfl))

theorem ι₁_pathHomotopyNatTrans (a : Eᵒᵖ) :
    SSet.ι₁ ≫ (pathHomotopyNatTrans φ).app a = (pathTarget φ).app a := by
  show _ = HigherCat.hoPullback.snd (φ.app a) ((𝟙 M : M ⟶ M).app a)
  refine Eq.trans ?_ ((HigherCat.hoPullback.condition₁ (φ.app a) ((𝟙 M : M ⟶ M).app a)).symm.trans
    (Category.comp_id _))
  refine Eq.trans ?_ (HigherCat.pathSpace.comp_ev _ 1).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (by
    ext : 1 <;> simp [HigherCat.pathSpace.incl] <;> rfl))

end paths

/-- Homotopies give related maps after restriction. -/
private theorem eqvGen_of_cylinder {S A B : SSet.{w}} (H : A ⊗ Δ[1] ⟶ B) {f₀ f₁ : A ⟶ B}
    (h₀ : SSet.ι₀ ≫ H = f₀) (h₁ : SSet.ι₁ ≫ H = f₁) (t : S ⟶ A) :
    Relation.EqvGen (fun a b : S ⟶ B => Nonempty (Homotopy a b)) (t ≫ f₀) (t ≫ f₁) :=
  .rel _ _ ⟨RelativeMorphism.Homotopy.mk (t ▷ Δ[1] ≫ H)
    (by rw [← h₀, ← Category.assoc, SSet.ι₀_comp, Category.assoc]; rfl)
    (by rw [← h₁, ← Category.assoc, SSet.ι₁_comp, Category.assoc]; rfl)
    (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩

variable {T : ℕ → E ⥤ E} (ν : ∀ m, 𝟭 E ⟶ T m) {u : ℕᵒᵖ ⥤ E}
  (μ : ∀ m, (Functor.const E).obj (u.obj (op m)) ⟶ T m) {F : ℕ ⥤ Eᵒᵖ ⥤ SSet.{v}} {c : Cocone F}
  (g : ∀ m, F.obj m ⟶ (T m).op ⋙ M) {d : Cocone (u.rightOp ⋙ M)}
  (φ : c.pt ⟶ tensorConst M d.pt)

/-- The map of a stage to the constant presheaf at the value at the object of the tower. -/
noncomputable def toTowerValue (m : ℕ) :
    F.obj m ⟶ (Functor.const Eᵒᵖ).obj (M.obj (op (u.obj (op m)))) where
  app a := (g m).app a ≫ M.map ((μ m).app a.unop).op
  naturality a b f := by
    show (F.obj m).map f ≫ _ ≫ _ = (_ ≫ _) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, (g m).naturality, Category.assoc]
    refine congrArg ((g m).app a ≫ ·) ?_
    refine (M.map_comp _ _).symm.trans (congrArg M.map ?_)
    exact congrArg Quiver.Hom.op
      (((μ m).naturality f.unop).symm.trans (Category.id_comp _))

/-- **Contractibility of cone spaces.**  If the colimit of presheaves over the `M (T_m z)` maps by
homotopy equivalences to the product of `M z` with the colimit of the `M u_m`, compatibly with the
natural maps `z ⟶ T_m z ⟵ u_m`, and some `M u_m` has a vertex, then the cone space of `M` is
contractible. -/
theorem isContractible_coneSpace [∀ a, SSet.KanComplex (M.obj a)]
    [∀ a, SSet.KanComplex (c.pt.obj a)] [SSet.KanComplex d.pt] (hc : IsColimit c)
    (hd : IsColimit d) (hφ : ∀ a, InfinityCat.IsHomotopyEquivalence (φ.app a))
    (hν : ∀ m a, (c.ι.app m).app (op a) ≫ φ.app (op a) ≫ fst _ _ =
      (g m).app (op a) ≫ M.map ((ν m).app a).op)
    (hμ : ∀ m a, (c.ι.app m).app (op a) ≫ φ.app (op a) ≫ snd _ _ =
      (g m).app (op a) ≫ M.map ((μ m).app a).op ≫ d.ι.app m)
    {m₀ : ℕ} (x : (M.obj (op (u.obj (op m₀)))) _⦋0⦌) :
    IsContractible (coneSpace M : SSet.{max u v}) := by
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ?_
  let K := d.pt
  let x' : K _⦋0⦌ := (d.ι.app m₀).app _ x
  let P := pathPresheaf φ
  -- the sequence of constant presheaves
  let L : ℕ ⥤ Eᵒᵖ ⥤ SSet.{v} := (u.rightOp ⋙ M) ⋙ Functor.const Eᵒᵖ
  let cL : Cocone L := (Functor.const Eᵒᵖ).mapCocone d
  have hcL : IsColimit cL := evaluationJointlyReflectsColimits _ fun _ => hd
  -- the diagram with the chosen vertex, lifted to the path spaces
  let jx : M ⟶ (𝟭 E).op ⋙ tensorConst M K :=
    { app := fun a => lift (𝟙 (M.obj a)) (SSet.const x')
      naturality := fun a b f => by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · refine (Category.assoc _ _ _).trans ?_
          rw [lift_fst, Category.comp_id]
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          exact ((congrArg (lift _ _ ≫ ·) (whiskerRight_fst (M.map f) K)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.map f) (lift_fst _ _)).trans
              (Category.id_comp _)))).symm
        · refine (Category.assoc _ _ _).trans ?_
          rw [lift_snd, SSet.comp_const]
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          exact ((congrArg (lift _ _ ≫ ·) (whiskerRight_snd (M.map f) K)).trans
            (lift_snd _ _)).symm }
  let φ' : c.pt ⟶ (𝟭 E).op ⋙ tensorConst M K := φ
  have htriv : ∀ a, (MorphismProperty.monomorphisms SSet.{v}).rlp ((pathTarget φ).app a) :=
    fun a => by
      have : SSet.KanComplex ((tensorConst M K).obj a) :=
        HigherCat.kanComplex_tensor (M.obj a) d.pt
      exact rlp_monomorphisms_hoPullback_snd (hφ a)
  have hlift := rlp_monomorphisms_coneMap (𝟭 E)
    (show pathPresheaf φ ⟶ (𝟭 E).op ⋙ tensorConst M K from pathTarget φ)
    (fun a => ⟨a, rfl⟩) (Functor.FullyFaithful.id E) htriv
  have := hlift _ (MorphismProperty.monomorphisms.infer_property (⊥ : S.Subcomplex).ι)
  have sq : CommSq (Subcomplex.isInitialBot.to (coneSpace P : SSet.{max u v}))
      (⊥ : S.Subcomplex).ι (coneMap (𝟭 E)
        (show pathPresheaf φ ⟶ (𝟭 E).op ⋙ tensorConst M K from pathTarget φ))
      (s ≫ coneMap (𝟭 E) jx) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨m, t, ht⟩ := exists_lift_stage hc
    (sq.lift ≫ coneMap (𝟭 E) (show pathPresheaf φ ⟶ (𝟭 E).op ⋙ c.pt from pathSource φ))
  obtain ⟨H, hH₀, hH₁⟩ := exists_coneHomotopy_of_presheafHomotopy (M := pathPresheaf φ)
    (M' := tensorConst M K) (𝟭 E) (H := pathHomotopyNatTrans φ) (β₀ := pathSource φ ≫ φ)
    (β₁ := pathTarget φ) (ι₀_pathHomotopyNatTrans φ) (ι₁_pathHomotopyNatTrans φ)
  let p₁ := coneMap (M := tensorConst M K) (M' := M) (𝟭 E) (tensorFst M K)
  let sndK : tensorConst M K ⟶ (𝟭 E).op ⋙ cL.pt := tensorSnd M K
  let p₂ := coneMap (M := tensorConst M K) (M' := cL.pt) (𝟭 E) sndK
  let ι (m : ℕ) : (coneSpace (L.obj m) : SSet.{max u v}) ⟶ coneSpace cL.pt :=
    (coneCocone cL).ι.app m
  let tr {m m' : ℕ} (f : m ⟶ m') :
      (coneSpace (L.obj m) : SSet.{max u v}) ⟶ coneSpace (L.obj m') := (coneDiagram L).map f
  -- the diagram at the stage, seen in the colimit
  have hend : sq.lift ≫ coneMap (𝟭 E)
      (show pathPresheaf φ ⟶ (𝟭 E).op ⋙ tensorConst M K from pathSource φ ≫ φ) =
      t ≫ coneMap (𝟭 E) (c.ι.app m) ≫ coneMap (𝟭 E) φ' := by
    rw [← Category.assoc t, ht, Category.assoc]
    refine congrArg (sq.lift ≫ ·) ?_
    exact (coneMap_comp (M' := c.pt) (𝟭 E) (pathSource φ) (𝟭 E) φ' (𝟭 E) rfl _
      fun a => HEq.rfl).symm
  have h₁ : coneMap (𝟭 E) (c.ι.app m) ≫ coneMap (𝟭 E) φ' ≫ p₁ =
      coneMap (𝟭 E) (restrictNatTrans (ν m) (g m)) := by
    rw [← Category.assoc, coneMap_comp (M' := c.pt) (𝟭 E) (c.ι.app m) (𝟭 E) φ' (𝟭 E) rfl
      (show F.obj m ⟶ (𝟭 E).op ⋙ tensorConst M K from c.ι.app m ≫ φ) fun a => HEq.rfl]
    exact coneMap_comp (M' := tensorConst M K) (𝟭 E) _ (𝟭 E) (tensorFst M K) (𝟭 E) rfl _
      fun a => heq_of_eq ((Category.assoc _ _ _).trans (hν m a))
  let α : F.obj m ⟶ (𝟭 E).op ⋙ L.obj m := toTowerValue μ g m
  have h₂ : coneMap (𝟭 E) (c.ι.app m) ≫ coneMap (𝟭 E) φ' ≫ p₂ =
      coneMap (𝟭 E) α ≫ ι m := by
    rw [← Category.assoc, coneMap_comp (M' := c.pt) (𝟭 E) (c.ι.app m) (𝟭 E) φ' (𝟭 E) rfl
      (show F.obj m ⟶ (𝟭 E).op ⋙ tensorConst M K from c.ι.app m ≫ φ) fun a => HEq.rfl]
    refine (coneMap_comp (M' := tensorConst M K) (𝟭 E) _ (𝟭 E) sndK (𝟭 E) rfl
      (show F.obj m ⟶ (𝟭 E).op ⋙ cL.pt from α ≫ cL.ι.app m)
      fun a => heq_of_eq ((Category.assoc _ _ _).trans
        ((hμ m a).trans (Category.assoc _ _ _).symm))).trans ?_
    exact (coneMap_comp (M' := L.obj m) (𝟭 E) α (𝟭 E)
      (show L.obj m ⟶ (𝟭 E).op ⋙ cL.pt from cL.ι.app m) (𝟭 E) rfl _
      fun a => HEq.rfl).symm
  -- the two projections of the diagram with the chosen vertex
  have h₃ : s ≫ coneMap (𝟭 E) jx ≫ p₁ = s := by
    have hid : coneMap (𝟭 E) (show M ⟶ (𝟭 E).op ⋙ M from 𝟙 M) = 𝟙 (coneSpace M : SSet.{max u v}) :=
      ((coneDiagram ((Functor.const ℕ).obj M)).map_id 0)
    rw [coneMap_comp (M' := tensorConst M K) (𝟭 E) jx (𝟭 E) (tensorFst M K) (𝟭 E) rfl
      (show M ⟶ (𝟭 E).op ⋙ M from 𝟙 M) fun a => heq_of_eq (lift_fst _ _), hid, Category.comp_id]
  let β₀ : M ⟶ (𝟭 E).op ⋙ L.obj m₀ :=
    { app := fun a => SSet.const x
      naturality := fun _ _ _ => (SSet.comp_const _ _).trans (Category.comp_id _).symm }
  have h₄ : s ≫ coneMap (𝟭 E) jx ≫ p₂ = s ≫ coneMap (𝟭 E) β₀ ≫ ι m₀ := by
    refine congrArg (s ≫ ·) ((coneMap_comp (M' := tensorConst M K) (𝟭 E) jx (𝟭 E)
      sndK (𝟭 E) rfl (show M ⟶ (𝟭 E).op ⋙ cL.pt from β₀ ≫ cL.ι.app m₀)
      fun a => heq_of_eq ((lift_snd _ _).trans (SSet.const_comp x (d.ι.app m₀)).symm)).trans ?_)
    exact (coneMap_comp (M' := L.obj m₀) (𝟭 E) β₀ (𝟭 E)
      (show L.obj m₀ ⟶ (𝟭 E).op ⋙ cL.pt from cL.ι.app m₀) (𝟭 E) rfl _
      fun a => HEq.rfl).symm
  -- the homotopy in the colimit of the constant presheaves, at a stage
  obtain ⟨m₁, G, hG⟩ := exists_lift_stage hcL (sq.lift ▷ Δ[1] ≫ H ≫ p₂)
  replace hG : G ≫ ι m₁ = sq.lift ▷ Δ[1] ≫ H ≫ p₂ := hG
  have hG₀ : (SSet.ι₀ ≫ G) ≫ ι m₁ = (t ≫ coneMap (𝟭 E) α) ≫ ι m := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) hG).trans ?_)
    rw [SSet.ι₀_comp_assoc, ← Category.assoc (SSet.ι₀), hH₀, ← Category.assoc sq.lift, hend,
      Category.assoc, Category.assoc, h₂, Category.assoc]
  have hG₁ : (SSet.ι₁ ≫ G) ≫ ι m₁ = (s ≫ coneMap (𝟭 E) β₀) ≫ ι m₀ := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) hG).trans ?_)
    rw [SSet.ι₁_comp_assoc, ← Category.assoc (SSet.ι₁), hH₁, ← Category.assoc sq.lift,
      sq.fac_right, Category.assoc, h₄, Category.assoc]
  obtain ⟨N₁, hN₁⟩ := exists_eq_later (isColimitConeCocone hcL) (SSet.ι₀ ≫ G)
    (t ≫ coneMap (𝟭 E) α) hG₀
  obtain ⟨N₂, hN₂⟩ := exists_eq_later (isColimitConeCocone hcL) (SSet.ι₁ ≫ G)
    (s ≫ coneMap (𝟭 E) β₀) hG₁
  obtain ⟨n, hm, hm₀, a, e₀, e₁⟩ : ∃ (n : ℕ) (hm : m ≤ n) (hm₀ : m₀ ≤ n)
      (a : S ⊗ Δ[1] ⟶ coneSpace (L.obj n)),
      SSet.ι₀ ≫ a = (t ≫ coneMap (𝟭 E) α) ≫ tr (homOfLE hm) ∧
        SSet.ι₁ ≫ a = (s ≫ coneMap (𝟭 E) β₀) ≫ tr (homOfLE hm₀) := by
    refine ⟨(m ⊔ m₁ ⊔ m₀) ⊔ (N₁ ⊔ N₂), by omega, by omega,
      G ≫ tr (homOfLE (by omega : m₁ ≤ _)), ?_, ?_⟩
    · exact (Category.assoc _ _ _).symm.trans (hN₁ _ (by omega) (by omega) (by omega))
    · exact (Category.assoc _ _ _).symm.trans (hN₂ _ (by omega) (by omega) (by omega))
  let i : m ⟶ n := homOfLE hm
  let l : m₀ ⟶ n := homOfLE hm₀
  -- at that stage the constant diagram is a diagram of cones at the object of the tower
  let uN := u.obj (op n)
  let p := coneMap (M := L.obj n) (M' := M) ((Functor.const E).obj uN) (constToValue M uN)
  have hp : ∀ {m' : ℕ} {M₀ : Eᵒᵖ ⥤ SSet.{v}} (γ : M₀ ⟶ (𝟭 E).op ⋙ L.obj m') (f : m' ⟶ n)
      (β : M₀ ⟶ ((Functor.const E).obj uN).op ⋙ M),
      (∀ a, γ.app (op a) ≫ M.map (u.map f.op).op = β.app (op a)) →
      coneMap (𝟭 E) γ ≫ tr f ≫ p = coneMap ((Functor.const E).obj uN) β := by
    intro m' M₀ γ f β hβ
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ p) (coneMap_comp (M' := L.obj m') (𝟭 E) γ (𝟭 E)
      (show L.obj m' ⟶ (𝟭 E).op ⋙ L.obj n from L.map f) (𝟭 E) rfl
      (show M₀ ⟶ (𝟭 E).op ⋙ L.obj n from γ ≫ L.map f) fun a => HEq.rfl)).trans ?_
    exact coneMap_comp (M' := L.obj n) (𝟭 E) _ ((Functor.const E).obj uN) (constToValue M uN)
      ((Functor.const E).obj uN) rfl β
      fun a => heq_of_eq ((Category.comp_id _).trans (hβ a))
  let μ' : (Functor.const E).obj uN ⟶ T m := (Functor.const E).map (u.map i.op) ≫ μ m
  have h₅ : coneMap (𝟭 E) α ≫ tr i ≫ p =
      coneMap ((Functor.const E).obj uN) (restrictNatTrans μ' (g m)) :=
    hp α i _ fun a => (Category.assoc _ _ _).trans
      (congrArg ((g m).app (op a) ≫ ·) (M.map_comp _ _).symm)
  let β : M ⟶ ((Functor.const E).obj uN).op ⋙ M :=
    { app := fun _ => SSet.const ((M.map (u.map l.op).op).app _ x)
      naturality := fun _ _ _ => (SSet.comp_const _ _).trans
        ((congrArg (SSet.const _ ≫ ·) (M.map_id (op uN))).trans (Category.comp_id _)).symm }
  obtain ⟨z, hz⟩ := exists_coneMap_eq_const (M' := M) ((Functor.const E).obj uN) β
    ((M.map (u.map l.op).op).app _ x) rfl fun _ => HEq.rfl
  have h₆ : coneMap (𝟭 E) β₀ ≫ tr l ≫ p = SSet.const z :=
    (hp β₀ l β fun _ => SSet.const_comp x _).trans hz
  refine ⟨z, ?_⟩
  conv in s => rw [← h₃]
  have hcone : Relation.EqvGen
      (fun a b : S ⟶ (coneSpace M : SSet.{max u v}) => Nonempty (Homotopy a b))
        (t ≫ coneMap (𝟭 E) (c.ι.app m) ≫ coneMap (𝟭 E) φ' ≫ p₁) (s ≫ coneMap (𝟭 E) jx ≫ p₁) := by
    have e := eqvGen_of_cylinder (H ≫ p₁) (by rw [← Category.assoc, hH₀])
      (by rw [← Category.assoc, hH₁]) sq.lift
    rwa [← Category.assoc sq.lift, hend, Category.assoc, Category.assoc,
      ← Category.assoc sq.lift (coneMap (𝟭 E) _) p₁, sq.fac_right, Category.assoc] at e
  have hlast : Relation.EqvGen
      (fun a b : S ⟶ (coneSpace M : SSet.{max u v}) => Nonempty (Homotopy a b))
        (t ≫ coneMap ((Functor.const E).obj uN) (restrictNatTrans μ' (g m))) (SSet.const z) := by
    have e := eqvGen_of_cylinder (a ≫ p) (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm (𝟙 S)
    rwa [Category.id_comp, Category.id_comp, e₀, e₁, Category.assoc, Category.assoc, h₅,
      Category.assoc, Category.assoc, h₆, SSet.comp_const] at e
  refine .trans _ _ _ (.symm _ _ hcone) (.trans _ _ _ ?_ hlast)
  rw [h₁]
  exact .trans _ _ _
    (eqvGen_of_cylinder _ (ι₀_coneHomotopy (ν m) (g m)) (ι₁_coneHomotopy (ν m) (g m)) t)
    (.symm _ _ (eqvGen_of_cylinder _ (ι₀_coneHomotopy μ' (g m))
      (ι₁_coneHomotopy μ' (g m)) t))

end CoherentNerve.Collage
