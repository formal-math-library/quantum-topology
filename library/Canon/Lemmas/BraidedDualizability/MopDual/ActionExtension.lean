/-
Actions extended along dense monoidal functors.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.PrTensor.Tensor

/-!
# Actions extended along dense monoidal functors

Let `U : X ⥤ P` be a monoidal functor, dense for cocontinuous functors, and let a functor of two
variables `T : P ⥤ M ⥤ M`, cocontinuous linear in each variable, restrict along `U` to an action
of `X` on `M`. Then `T` is an action of `P`, compatibly with the restriction.

* `BraidedDualizability.TensDual.exists_leftAction`: the statement.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open scoped MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v₁ u₁

variable {k : Type u} [Field k]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]

section

variable {X : Type u₁} [Category.{v₁} X] {U : X ⥤ P}

/-- Two natural families between cocontinuous linear functors that agree on a dense functor
agree. -/
theorem IsCocontDense.app_eq (hU : IsCocontDense k U) {F G : P ⥤ M}
    (hF : PrTensor.IsCocontinuousLinear k F) (hG : PrTensor.IsCocontinuousLinear k G)
    (f g : ∀ p, F.obj p ⟶ G.obj p) (hf : ∀ {p q} (v : p ⟶ q), F.map v ≫ f q = f p ≫ G.map v)
    (hg : ∀ {p q} (v : p ⟶ q), F.map v ≫ g q = g p ≫ G.map v)
    (h : ∀ x, f (U.obj x) = g (U.obj x)) (p : P) : f p = g p :=
  congrArg (fun t => t.app p) (hU.natTrans_ext hF hG (γ := ⟨f, fun _ _ v => hf v⟩)
    (γ' := ⟨g, fun _ _ v => hg v⟩) h)

end

variable {X : Type (u + 1)} [Category.{u} X] {U : X ⥤ P}

variable [MonoidalCategory X] [MonoidalCategory P] [MonoidalLeftAction X M] [U.Monoidal]

/-- A functor of two variables that restricts to an action along a dense monoidal functor is an
action, compatibly with the restriction. -/
theorem exists_leftAction (hU : IsCocontDense k U)
    (hP : IsCocontinuousBilinear k (curriedTensor P))
    (T : P ⥤ M ⥤ M) (hT : IsCocontinuousBilinear k T)
    (e : U ⋙ T ≅ MonoidalLeftAction.curriedAction X M) :
    ∃ _ : MonoidalLeftAction P M,
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction P M) ∧
        Nonempty (TensorCat.LeftLinearOver U (𝟭 M)) := by
  let eI : ∀ (x : X) (m : M), (T.obj (U.obj x)).obj m ≅ x ⊙ₗ m := fun x m => (e.app x).app m
  have he₁ : ∀ {x y : X} (f : x ⟶ y) (m : M),
      (T.map (U.map f)).app m ≫ (eI y m).hom = (eI x m).hom ≫ f ⊵ₗ m := fun f m =>
    congrArg (fun t => t.app m) (e.hom.naturality f)
  have he₂ : ∀ (x : X) {m n : M} (g : m ⟶ n),
      (T.obj (U.obj x)).map g ≫ (eI x n).hom = (eI x m).hom ≫ x ⊴ₗ g := fun x _ _ g =>
    (e.hom.app x).naturality g
  let θ : ∀ (x y : X) (m : M), (T.obj (U.obj x ⊗ U.obj y)).obj m ≅
      (T.obj (U.obj x)).obj ((T.obj (U.obj y)).obj m) := fun x y m =>
    (T.mapIso (Functor.Monoidal.μIso U x y)).app m ≪≫ eI (x ⊗ y) m ≪≫ αₗ x y m ≪≫
      asIso (x ⊴ₗ (eI y m).inv) ≪≫ (eI x _).symm
  have hθ : ∀ (x y : X) (m : M), (θ x y m).hom ≫ (eI x _).hom ≫ x ⊴ₗ (eI y m).hom =
      (T.map (μ U x y)).app m ≫ (eI (x ⊗ y) m).hom ≫ (αₗ x y m).hom := fun x y m => by
    simp [θ, ← MonoidalLeftAction.actionHomRight_comp]
  have hmono : ∀ (x y : X) (m : M), Mono ((eI x _).hom ≫ x ⊴ₗ (eI y m).hom) := fun _ _ _ =>
    inferInstance
  have hF := isCocontinuousTrilinear_bifunctorComp₁₂ (P₃ := M) hP hT
  have hG := isCocontinuousTrilinear_bifunctorComp₂₃ (k := k) hT hT
  obtain ⟨γ, hγ⟩ := hU.exists_natIso₃ hU isCocontDense_id hF hG θ
    (fun {x x'} f y m => by
      change (T.map (U.map f ▷ U.obj y)).app m ≫ (θ x' y m).hom =
        (θ x y m).hom ≫ (T.map (U.map f)).app ((T.obj (U.obj y)).obj m)
      apply (hmono x' y m).right_cancellation
      rw [Category.assoc, Category.assoc, hθ, reassoc_of% (he₁ f ((T.obj (U.obj y)).obj m)),
        ← MonoidalLeftAction.action_exchange, reassoc_of% (hθ x y m),
        ← NatTrans.comp_app_assoc, ← T.map_comp, μ_natural_left, T.map_comp,
        NatTrans.comp_app_assoc, reassoc_of% (he₁ (f ▷ y) m)]
      simp)
    (fun x {y y'} g m => by
      change (T.map (U.obj x ◁ U.map g)).app m ≫ (θ x y' m).hom =
        (θ x y m).hom ≫ (T.obj (U.obj x)).map ((T.map (U.map g)).app m)
      apply (hmono x y' m).right_cancellation
      rw [Category.assoc, Category.assoc, hθ, reassoc_of% (he₂ x ((T.map (U.map g)).app m)),
        ← MonoidalLeftAction.actionHomRight_comp, he₁, MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% (hθ x y m),
        ← NatTrans.comp_app_assoc, ← T.map_comp, μ_natural_right, T.map_comp,
        NatTrans.comp_app_assoc, reassoc_of% (he₁ (x ◁ g) m)]
      simp)
    (fun x y {m n} g => by
      change (T.obj (U.obj x ⊗ U.obj y)).map g ≫ (θ x y n).hom =
        (θ x y m).hom ≫ (T.obj (U.obj x)).map ((T.obj (U.obj y)).map g)
      apply (hmono x y n).right_cancellation
      rw [Category.assoc, Category.assoc, hθ, reassoc_of% (he₂ x ((T.obj (U.obj y)).map g)),
        ← MonoidalLeftAction.actionHomRight_comp, he₂, MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% (hθ x y m), NatTrans.naturality_assoc, reassoc_of% (he₂ (x ⊗ y) g)]
      simp)
  let a : ∀ (p q : P) (m : M), (T.obj (p ⊗ q)).obj m ≅ (T.obj p).obj ((T.obj q).obj m) :=
    fun p q m => ((γ.app p).app q).app m
  have ha : ∀ x y m, (a (U.obj x) (U.obj y) m).hom = (θ x y m).hom := hγ
  have ha₁ : ∀ {p p' : P} (f : p ⟶ p') (q : P) (m : M),
      (T.map (f ▷ q)).app m ≫ (a p' q m).hom =
        (a p q m).hom ≫ (T.map f).app ((T.obj q).obj m) := fun f q m =>
    congrArg (fun t => (t.app q).app m) (γ.hom.naturality f)
  have ha₂ : ∀ (p : P) {q q' : P} (g : q ⟶ q') (m : M),
      (T.map (p ◁ g)).app m ≫ (a p q' m).hom =
        (a p q m).hom ≫ (T.obj p).map ((T.map g).app m) := fun p _ _ g m =>
    congrArg (fun t => t.app m) ((γ.hom.app p).naturality g)
  have ha₃ : ∀ (p q : P) {m n : M} (g : m ⟶ n), (T.obj (p ⊗ q)).map g ≫ (a p q n).hom =
      (a p q m).hom ≫ (T.obj p).map ((T.obj q).map g) := fun p q _ _ g =>
    ((γ.hom.app p).app q).naturality g
  let u : ∀ m : M, (T.obj (𝟙_ P)).obj m ≅ m := fun m =>
    (T.mapIso (Functor.Monoidal.εIso U)).app m ≪≫ eI (𝟙_ X) m ≪≫ λₗ m
  have hu : ∀ {m n : M} (g : m ⟶ n), (T.obj (𝟙_ P)).map g ≫ (u n).hom = (u m).hom ≫ g :=
    fun {m n} g => by
      change (T.obj (𝟙_ P)).map g ≫ (T.map (ε U)).app n ≫ (eI (𝟙_ X) n).hom ≫ (λₗ n).hom =
        ((T.map (ε U)).app m ≫ (eI (𝟙_ X) m).hom ≫ (λₗ m).hom) ≫ g
      rw [NatTrans.naturality_assoc, reassoc_of% (he₂ (𝟙_ X) g),
        ← MonoidalLeftAction.actionUnitIso_hom_naturality]
      simp only [Category.assoc]
  have hflip : ∀ m, PrTensor.IsCocontinuousLinear k (T.flip.obj m) := hT.2
  have hpent : ∀ (p q r : P) (m : M),
      (T.map (α_ p q r).hom).app m ≫ (a p (q ⊗ r) m).hom ≫ (T.obj p).map (a q r m).hom =
        (a (p ⊗ q) r m).hom ≫ (a p q ((T.obj r).obj m)).hom := by
    have h₀ : ∀ (x y z : X) (m : M),
        (T.map (α_ (U.obj x) (U.obj y) (U.obj z)).hom).app m ≫
            (a (U.obj x) (U.obj y ⊗ U.obj z) m).hom ≫
              (T.obj (U.obj x)).map (a (U.obj y) (U.obj z) m).hom =
          (a (U.obj x ⊗ U.obj y) (U.obj z) m).hom ≫
            (a (U.obj x) (U.obj y) ((T.obj (U.obj z)).obj m)).hom := by
      intro x y z m
      rw [← cancel_mono (eI x _).hom]
      have : Mono (x ⊴ₗ ((eI y _).hom ≫ y ⊴ₗ (eI z m).hom)) :=
        inferInstanceAs (Mono (((MonoidalLeftAction.curriedAction X M).obj x).mapIso
          (eI y _ ≪≫ ((MonoidalLeftAction.curriedAction X M).obj y).mapIso (eI z m))).hom)
      rw [← cancel_mono (x ⊴ₗ ((eI y _).hom ≫ y ⊴ₗ (eI z m).hom))]
      simp only [Category.assoc, ha]
      rw [reassoc_of% (he₂ x (θ y z m).hom), ← MonoidalLeftAction.actionHomRight_comp, hθ,
        MonoidalLeftAction.actionHomRight_comp,
        ← reassoc_of% (he₂ x ((T.map (μ U y z)).app m)),
        ← reassoc_of% (ha₂ (U.obj x) (μ U y z) m), ha,
        MonoidalLeftAction.actionHomRight_comp, reassoc_of% (hθ x (y ⊗ z) m)]
      rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% (hθ x y ((T.obj (U.obj z)).obj m)),
        ← reassoc_of% (ha₁ (μ U x y) (U.obj z) m), ha]
      have hn : (αₗ x y ((T.obj (U.obj z)).obj m)).hom ≫ x ⊴ₗ y ⊴ₗ (eI z m).hom =
          (x ⊗ y) ⊴ₗ (eI z m).hom ≫ (αₗ x y (z ⊙ₗ m)).hom := by simp
      rw [hn, reassoc_of% (hθ (x ⊗ y) z m)]
      rw [← MonoidalLeftAction.associator_actionHom x y z m,
        ← reassoc_of% (he₁ (α_ x y z).hom m)]
      simp only [← NatTrans.comp_app_assoc, ← T.map_comp]
      rw [Functor.LaxMonoidal.associativity]
    have h₁ : ∀ (x y : X) (r : P) (m : M),
        (T.map (α_ (U.obj x) (U.obj y) r).hom).app m ≫ (a (U.obj x) (U.obj y ⊗ r) m).hom ≫
            (T.obj (U.obj x)).map (a (U.obj y) r m).hom =
          (a (U.obj x ⊗ U.obj y) r m).hom ≫ (a (U.obj x) (U.obj y) ((T.obj r).obj m)).hom :=
      fun x y r m => IsCocontDense.app_eq hU
        (F := tensorLeft (U.obj x ⊗ U.obj y) ⋙ T.flip.obj m)
        (G := T.flip.obj m ⋙ T.obj (U.obj y) ⋙ T.obj (U.obj x))
        ((hP.1 _).comp k (hflip m)) ((hflip m).comp k ((hT.1 _).comp k (hT.1 _))) _ _
        (fun {r r'} v => by
          change (T.map ((U.obj x ⊗ U.obj y) ◁ v)).app m ≫ _ =
            _ ≫ (T.obj (U.obj x)).map ((T.obj (U.obj y)).map ((T.map v).app m))
          rw [← NatTrans.comp_app_assoc, ← T.map_comp, associator_naturality_right, T.map_comp,
            NatTrans.comp_app_assoc, reassoc_of% (ha₂ (U.obj x) (U.obj y ◁ v) m),
            ← Functor.map_comp, ha₂]
          simp)
        (fun {r r'} v => by
          change (T.map ((U.obj x ⊗ U.obj y) ◁ v)).app m ≫ _ =
            _ ≫ (T.obj (U.obj x)).map ((T.obj (U.obj y)).map ((T.map v).app m))
          rw [reassoc_of% (ha₂ (U.obj x ⊗ U.obj y) v m), ha₃, Category.assoc])
        (fun z => h₀ x y z m) r
    have h₂ : ∀ (x : X) (q r : P) (m : M),
        (T.map (α_ (U.obj x) q r).hom).app m ≫ (a (U.obj x) (q ⊗ r) m).hom ≫
            (T.obj (U.obj x)).map (a q r m).hom =
          (a (U.obj x ⊗ q) r m).hom ≫ (a (U.obj x) q ((T.obj r).obj m)).hom :=
      fun x q r m => IsCocontDense.app_eq hU
        (F := tensorLeft (U.obj x) ⋙ tensorRight r ⋙ T.flip.obj m)
        (G := T.flip.obj ((T.obj r).obj m) ⋙ T.obj (U.obj x))
        ((hP.1 _).comp k ((hP.2 r).comp k (hflip m))) ((hflip _).comp k (hT.1 _)) _ _
        (fun {q q'} v => by
          change (T.map ((U.obj x ◁ v) ▷ r)).app m ≫ _ =
            _ ≫ (T.obj (U.obj x)).map ((T.map v).app ((T.obj r).obj m))
          rw [← NatTrans.comp_app_assoc, ← T.map_comp, associator_naturality_middle, T.map_comp,
            NatTrans.comp_app_assoc, reassoc_of% (ha₂ (U.obj x) (v ▷ r) m),
            ← Functor.map_comp, ha₁]
          simp)
        (fun {q q'} v => by
          change (T.map ((U.obj x ◁ v) ▷ r)).app m ≫ _ =
            _ ≫ (T.obj (U.obj x)).map ((T.map v).app ((T.obj r).obj m))
          rw [reassoc_of% (ha₁ (U.obj x ◁ v) r m), ha₂, Category.assoc])
        (fun y => h₁ x y r m) q
    exact fun p q r m => IsCocontDense.app_eq hU
      (F := tensorRight q ⋙ tensorRight r ⋙ T.flip.obj m)
      (G := T.flip.obj ((T.obj q).obj ((T.obj r).obj m)))
      ((hP.2 q).comp k ((hP.2 r).comp k (hflip m))) (hflip _) _ _
      (fun {p p'} v => by
        change (T.map ((v ▷ q) ▷ r)).app m ≫ _ = _ ≫ (T.map v).app _
        rw [← NatTrans.comp_app_assoc, ← T.map_comp, associator_naturality_left, T.map_comp,
          NatTrans.comp_app_assoc, reassoc_of% (ha₁ v (q ⊗ r) m), ← (T.map v).naturality (a q r m).hom]
        simp only [Category.assoc])
      (fun {p p'} v => by
        change (T.map ((v ▷ q) ▷ r)).app m ≫ _ = _ ≫ (T.map v).app _
        rw [reassoc_of% (ha₁ (v ▷ q) r m), ha₁, Category.assoc])
      (fun x => h₂ x q r m) p
  have hleft : ∀ (p : P) (m : M),
      (T.map (λ_ p).hom).app m = (a (𝟙_ P) p m).hom ≫ (u ((T.obj p).obj m)).hom :=
    fun p m => IsCocontDense.app_eq hU (F := tensorLeft (𝟙_ P) ⋙ T.flip.obj m)
      (G := T.flip.obj m) ((hP.1 _).comp k (hflip m)) (hflip m) _ _
      (fun {p q} v => by
        change (T.map (𝟙_ P ◁ v)).app m ≫ _ = _ ≫ (T.map v).app m
        rw [← NatTrans.comp_app, ← T.map_comp, leftUnitor_naturality, T.map_comp,
          NatTrans.comp_app])
      (fun {p q} v => by
        change (T.map (𝟙_ P ◁ v)).app m ≫ _ = _ ≫ (T.map v).app m
        rw [reassoc_of% (ha₂ (𝟙_ P) v m), hu, Category.assoc])
      (fun x => by
        have hε : (T.map (ε U ▷ U.obj x)).app m ≫ (θ (𝟙_ X) x m).hom =
            (a (𝟙_ P) (U.obj x) m).hom ≫ (T.map (ε U)).app _ := by
          rw [← ha]
          exact ha₁ (ε U) (U.obj x) m
        rw [← cancel_mono (eI x m).hom]
        change _ = ((a (𝟙_ P) (U.obj x) m).hom ≫ (T.map (ε U)).app _ ≫
          (eI (𝟙_ X) _).hom ≫ (λₗ _).hom) ≫ _
        simp only [Category.assoc]
        rw [← reassoc_of% hε, MonoidalLeftAction.actionUnitIso_hom_naturality,
          reassoc_of% (hθ (𝟙_ X) x m), ← MonoidalLeftAction.leftUnitor_actionHom, ← he₁,
          Functor.LaxMonoidal.left_unitality U x]
        simp) p
  have hright : ∀ (p : P) (m : M),
      (T.map (ρ_ p).hom).app m = (a p (𝟙_ P) m).hom ≫ (T.obj p).map (u m).hom :=
    fun p m => IsCocontDense.app_eq hU (F := tensorRight (𝟙_ P) ⋙ T.flip.obj m)
      (G := T.flip.obj m) ((hP.2 _).comp k (hflip m)) (hflip m) _ _
      (fun {p q} v => by
        change (T.map (v ▷ 𝟙_ P)).app m ≫ _ = _ ≫ (T.map v).app m
        rw [← NatTrans.comp_app, ← T.map_comp, rightUnitor_naturality, T.map_comp,
          NatTrans.comp_app])
      (fun {p q} v => by
        change (T.map (v ▷ 𝟙_ P)).app m ≫ _ = _ ≫ (T.map v).app m
        rw [reassoc_of% (ha₁ v (𝟙_ P) m), Category.assoc, NatTrans.naturality])
      (fun x => by
        have hε : (T.map (U.obj x ◁ ε U)).app m ≫ (θ x (𝟙_ X) m).hom =
            (a (U.obj x) (𝟙_ P) m).hom ≫ (T.obj (U.obj x)).map ((T.map (ε U)).app m) := by
          rw [← ha]
          exact ha₂ (U.obj x) (ε U) m
        rw [← cancel_mono (eI x m).hom]
        rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% hε, he₂,
          MonoidalLeftAction.actionHomRight_comp, reassoc_of% (hθ x (𝟙_ X) m),
          ← MonoidalLeftAction.rightUnitor_actionHom, ← he₁,
          Functor.LaxMonoidal.right_unitality U x]
        simp) p
  let act : MonoidalLeftAction P M :=
    { actionObj := fun p m => (T.obj p).obj m
      actionHomLeft := fun f m => (T.map f).app m
      actionHomRight := fun p _ _ g => (T.obj p).map g
      actionHom := fun {p p' m m'} f g => (T.map f).app m ≫ (T.obj p').map g
      actionAssocIso := a
      actionUnitIso := u
      actionHom_def := fun _ _ => rfl
      actionHomRight_id := fun p m => (T.obj p).map_id m
      id_actionHomLeft := fun p m => by simp
      actionHom_comp := fun f₁ f₂ g₁ g₂ => by simp
      actionAssocIso_hom_naturality := fun {p₁ p₂ p₃ p₄ m m'} f g h => by
        rw [Category.assoc, ha₃, MonoidalCategory.tensorHom_def, T.map_comp, NatTrans.comp_app, Category.assoc,
          reassoc_of% (ha₂ p₂ g m), reassoc_of% (ha₁ f p₃ m)]
        simp
      actionUnitIso_hom_naturality := fun g => (hu g).symm
      whiskerLeft_actionHomLeft := fun p {q q'} f m => by
        rw [← reassoc_of% (ha₂ p f m), Iso.hom_inv_id, Category.comp_id]
      whiskerRight_actionHomLeft := fun {p p'} q f m => by
        rw [← reassoc_of% (ha₁ f q m), Iso.hom_inv_id, Category.comp_id]
      associator_actionHom := hpent
      leftUnitor_actionHom := hleft
      rightUnitor_actionHom := hright }
  refine ⟨act, ⟨fun p => (hT.1 p).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    fun m => (hflip m).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩, ⟨?_⟩⟩
  exact
    { iso := fun x m => (eI x m).symm
      naturality_left := fun {x x'} f m => by
        change f ⊵ₗ m ≫ (eI x' m).inv = (eI x m).inv ≫ (T.map (U.map f)).app m
        rw [Iso.comp_inv_eq, Category.assoc, he₁, Iso.inv_hom_id_assoc]
      naturality_right := fun x {m n} g => by
        change x ⊴ₗ g ≫ (eI x n).inv = (eI x m).inv ≫ (T.obj (U.obj x)).map g
        rw [Iso.comp_inv_eq, Category.assoc, he₂, Iso.inv_hom_id_assoc]
      associativity := fun x y m => by
        change (eI (x ⊗ y) m).inv ≫ (T.map (δ U x y)).app m ≫ (a (U.obj x) (U.obj y) m).hom =
          (αₗ x y m).hom ≫ (eI x (y ⊙ₗ m)).inv ≫ (T.obj (U.obj x)).map (eI y m).inv
        apply (hmono x y m).right_cancellation
        simp only [Category.assoc, ha, hθ]
        rw [reassoc_of% (he₂ x (eI y m).inv), ← MonoidalLeftAction.actionHomRight_comp]
        simp [← NatTrans.comp_app_assoc, ← T.map_comp]
      unitality := fun m => by
        change (eI (𝟙_ X) m).inv ≫ (T.map (η U)).app m ≫ (T.map (ε U)).app m ≫
          (eI (𝟙_ X) m).hom ≫ (λₗ m).hom = (λₗ m).hom
        simp [← NatTrans.comp_app_assoc, ← T.map_comp] }

end BraidedDualizability.TensDual
