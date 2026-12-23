/-
Associativity at a site modelled by a right action, up to a twist of the two discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteModel

/-!
# Associativity up to a twist

At a site modelled by a right action, the comparison of associativity is the associator up to
automorphisms of the first disc attached and of the second disc, each independent of the other
disc.

* `DiskFunctor.AttachSite.Model.exists_assoc_twist`: the statement.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

/-- Morphisms with one base and invertible fibres differ by a unique isomorphism. -/
theorem Elements.exists_lift_iso {W : F.Elements} {X : {D : C // P D}} {x y : F.obj X}
    (n : W ⟶ ⟨X, x⟩) [IsIso (Hom.fibre (Y := ⟨X, x⟩) n)] (n' : W ⟶ ⟨X, y⟩)
    [IsIso (Hom.fibre (Y := ⟨X, y⟩) n')]
    (h : Hom.base (Y := ⟨X, y⟩) n' = Hom.base (Y := ⟨X, x⟩) n) :
    ∃ φ : x ≅ y, n ≫ lift φ.hom = n' := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_comp_lift n n' h
  obtain ⟨ψ, hψ, -⟩ := existsUnique_comp_lift n' n h.symm
  refine ⟨⟨φ, ψ, lift_injective_comp n ?_, lift_injective_comp n' ?_⟩, hφ⟩
  · rw [← lift_comp_lift, ← Category.assoc, hφ, hψ, lift_id]
    exact (Category.comp_id _).symm
  · rw [← lift_comp_lift, ← Category.assoc, hψ, hφ, lift_id]
    exact (Category.comp_id _).symm

/-- Two natural families differ by a natural family. -/
theorem Elements.lift_comm_of_comm {W W' : F.Elements} {X : {D : C // P D}} {x y x' y' : F.obj X}
    (t : W ⟶ W') {n : W ⟶ ⟨X, x⟩} [IsIso (Hom.fibre (Y := ⟨X, x⟩) n)] {n' : W ⟶ ⟨X, y⟩}
    {m : W' ⟶ ⟨X, x'⟩} {m' : W' ⟶ ⟨X, y'⟩} {g : x ⟶ x'} {g' : y ⟶ y'} {φ : x ⟶ y}
    {ψ : x' ⟶ y'} (hn : t ≫ m = n ≫ lift g) (hn' : t ≫ m' = n' ≫ lift g')
    (hφ : n ≫ lift φ = n') (hψ : m ≫ lift ψ = m') : φ ≫ g' = g ≫ ψ := by
  refine lift_injective_comp n ?_
  rw [← lift_comp_lift, ← lift_comp_lift, ← Category.assoc, ← Category.assoc, hφ, ← hn',
    ← hn, Category.assoc, hψ]

variable {D : F.DiscOperations} {A : Type*} [Category A] [MonoidalCategory A] {M : Type*}
  [Category M] [MonoidalRightAction A M]

namespace AttachSite.Model

variable {N : AttachSite D} {eA : A ⥤ F.obj D.disc} {eM : M ⥤ F.obj N.base}
  (W : N.Model eA eM)

section Natural

variable {m m' : M} {a a' b b' : A} (f : m ⟶ m') (k : a ⟶ a') (h : b ⟶ b')

/-- A map at the object beside two discs, on values. -/
abbrev tripleMap : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨N.withTwo, W.tripleModel.obj ((m', a'), b')⟩ :=
  lift (W.tripleModel.map (show ((m, a), b) ⟶ ((m', a'), b') from ((f, k), h)))

/-- A map at the object beside a disc, on values. -/
abbrev pairMap : (⟨N.withDisc, W.pairModel.obj (m, a)⟩ : F.Elements) ⟶
    ⟨N.withDisc, W.pairModel.obj (m', a')⟩ :=
  lift (W.pairModel.map (show (m, a) ⟶ (m', a') from (f, k)))

theorem pairMap_toPt :
    W.pairMap f k ≫ W.toPt m' a' = W.toPt m a ≫ N.pair.liftMap (eM.map f) (eA.map k) := by
  rw [lift_comp_lift, lift_comp_lift]
  exact congrArg lift (W.coord.inv.naturality _)

theorem tripleMap_firstF :
    W.tripleMap f k h ≫ W.firstF m' a' b' =
      W.firstF m a b ≫ W.pairMap (f ⊵ᵣ a ≫ m' ⊴ᵣ k) h :=
  lift_familyMor W.firstIso (show ((m, a), b) ⟶ ((m', a'), b') from ((f, k), h))

theorem tripleMap_productF :
    W.tripleMap f k h ≫ W.productF m' a' b' = W.productF m a b ≫ W.pairMap f (k ⊗ₘ h) :=
  lift_familyMor W.productIso (show ((m, a), b) ⟶ ((m', a'), b') from ((f, k), h))

theorem tripleMap_discsF_toDiscs :
    W.tripleMap f k h ≫ W.discsF m' a' b' ≫ W.toDiscs a' b' =
      W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.liftMap (eA.map k) (eA.map h) := by
  rw [← Category.assoc, show W.tripleMap f k h ≫ W.discsF m' a' b' = W.discsF m a b ≫
      lift (W.discsModel.map (show (a, b) ⟶ (a', b') from (k, h))) from
    lift_familyMor W.discsIso (show ((m, a), b) ⟶ ((m', a'), b') from ((f, k), h)),
    Category.assoc, lift_comp_lift, lift_comp_lift]
  exact congrArg (fun x => W.discsF m a b ≫ lift x) (W.discCoord.inv.naturality _)

theorem tripleMap_toInit :
    W.tripleMap f k h ≫ W.toInit m' a' b' =
      W.toInit m a b ≫ N.pair.liftMap (eM.map f) (eA.map k) := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toInit_proj₁, Pairing.liftMap_proj₁,
      toInit_proj₁_assoc, ← Category.assoc, W.tripleMap_productF f k h]
    simp only [Category.assoc]
    rw [← Category.assoc (W.pairMap f (k ⊗ₘ h)), W.pairMap_toPt f (k ⊗ₘ h), Category.assoc,
      Pairing.liftMap_proj₁]
  · rw [Category.assoc, Category.assoc, toInit_proj₂, Pairing.liftMap_proj₂,
      toInit_proj₂_assoc, ← Category.assoc (W.discsF m' a' b'),
      ← Category.assoc (W.tripleMap f k h), W.tripleMap_discsF_toDiscs f k h]
    simp only [Category.assoc]
    rw [Pairing.liftMap_proj₁]

end Natural

section Twist

variable (m : M) (a b : A)

/-- The first disc attached to the pairs of pairs. -/
abbrev firstR : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨N.base, eM.obj (m ⊙ᵣ a)⟩ :=
  W.toInit m a b ≫ lift (W.coord.hom.app (m, a)) ≫ W.attachF m a

/-- The first of the values after attaching the first. -/
abbrev firstS : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨N.base, eM.obj (m ⊙ᵣ a)⟩ :=
  W.firstF m a b ≫ W.toPt (m ⊙ᵣ a) b ≫ N.pair.proj₁ _ _

/-- The second disc of the pairs of pairs. -/
abbrev secondR : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨D.disc, eA.obj b⟩ :=
  W.discsF m a b ≫ W.toDiscs a b ≫ D.pair.proj₂ _ _

/-- The second of the values after attaching the first. -/
abbrev secondS : (⟨N.withTwo, W.tripleModel.obj ((m, a), b)⟩ : F.Elements) ⟶
    ⟨D.disc, eA.obj b⟩ :=
  W.firstF m a b ≫ W.toPt (m ⊙ᵣ a) b ≫ N.pair.proj₂ _ _

theorem exists_first : ∃ φ : eM.obj (m ⊙ᵣ a) ≅ eM.obj (m ⊙ᵣ a),
    W.firstR m a b ≫ lift φ.hom = W.firstS m a b := by
  have : IsIso (Hom.fibre (W.toPt (m ⊙ᵣ a) b ≫ N.pair.proj₁ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.firstS m a b)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (lift (W.coord.hom.app (m, a)) ≫ W.attachF m a)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toInit m a b)) := by
    have := isIso_fibre_comp' (W.toTwice m a b) (N.initPart (eM.obj m) (eA.obj a) (eA.obj b))
    rwa [W.toTwice_initPart m a b] at this
  have : IsIso (Hom.fibre (W.firstR m a b)) := isIso_fibre_comp' _ _
  refine Elements.exists_lift_iso _ _ ?_
  change N.first ≫ 𝟙 _ ≫ N.pair.fst = N.twice.fst ≫ 𝟙 _ ≫ N.attach
  rw [Category.id_comp, Category.id_comp, N.first_fst]

theorem exists_second : ∃ φ : eA.obj b ≅ eA.obj b,
    W.secondR m a b ≫ lift φ.hom = W.secondS m a b := by
  have : IsIso (Hom.fibre (W.toPt (m ⊙ᵣ a) b ≫ N.pair.proj₂ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.secondS m a b)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toDiscs a b ≫ D.pair.proj₂ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.secondR m a b)) := isIso_fibre_comp' _ _
  refine Elements.exists_lift_iso _ _ ?_
  change N.first ≫ 𝟙 _ ≫ N.pair.snd = N.discs ≫ 𝟙 _ ≫ D.pair.snd
  rw [Category.id_comp, Category.id_comp, N.first_snd, N.discs_snd]

/-- The automorphism of the first disc attached does not depend on the second disc. -/
theorem first_indep [HasZeroMorphisms A] {b' : A} {φ ψ : eM.obj (m ⊙ᵣ a) ⟶ eM.obj (m ⊙ᵣ a)}
    (hφ : W.firstR m a b ≫ lift φ = W.firstS m a b)
    (hψ : W.firstR m a b' ≫ lift ψ = W.firstS m a b') : φ = ψ := by
  have : IsIso (Hom.fibre (lift (W.coord.hom.app (m, a)) ≫ W.attachF m a)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.toInit m a b)) := by
    have := isIso_fibre_comp' (W.toTwice m a b) (N.initPart (eM.obj m) (eA.obj a) (eA.obj b))
    rwa [W.toTwice_initPart m a b] at this
  have : IsIso (Hom.fibre (W.firstR m a b)) := isIso_fibre_comp' _ _
  have h₁ : W.tripleMap (𝟙 m) (𝟙 a) (0 : b ⟶ b') ≫ W.toInit m a b' = W.toInit m a b := by
    rw [W.tripleMap_toInit (𝟙 m) (𝟙 a) (0 : b ⟶ b'), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    refine (congrArg (W.toInit m a b ≫ lift ·) (N.pair.value.map_id _)).trans ?_
    rw [lift_id]
    exact Category.comp_id _
  have h₂ : W.tripleMap (𝟙 m) (𝟙 a) (0 : b ⟶ b') ≫ W.firstS m a b' = W.firstS m a b := by
    rw [firstS, ← Category.assoc, W.tripleMap_firstF (𝟙 m) (𝟙 a) (0 : b ⟶ b'), Category.assoc,
      ← Category.assoc (W.pairMap _ _), W.pairMap_toPt, Category.assoc, Pairing.liftMap_proj₁,
      id_actionHomLeft, actionHomRight_id, Category.id_comp, CategoryTheory.Functor.map_id, lift_id]
    exact congrArg (W.firstF m a b ≫ W.toPt (m ⊙ᵣ a) b ≫ ·) (Category.comp_id _)
  have := Elements.lift_comm_of_comm (W.tripleMap (𝟙 m) (𝟙 a) (0 : b ⟶ b'))
    (g := 𝟙 (eM.obj (m ⊙ᵣ a))) (g' := 𝟙 (eM.obj (m ⊙ᵣ a)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (lift_id _).symm))))
    (h₂.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (lift_id _).symm))) hφ hψ
  rwa [Category.comp_id, Category.id_comp] at this

/-- The automorphism of the second disc does not depend on the object and the first. -/
theorem second_indep [HasZeroMorphisms A] [HasZeroMorphisms M] {m' : M} {a' : A}
    {φ ψ : eA.obj b ⟶ eA.obj b} (hφ : W.secondR m a b ≫ lift φ = W.secondS m a b)
    (hψ : W.secondR m' a' b ≫ lift ψ = W.secondS m' a' b) : φ = ψ := by
  have : IsIso (Hom.fibre (W.toDiscs a b ≫ D.pair.proj₂ _ _)) := isIso_fibre_comp' _ _
  have : IsIso (Hom.fibre (W.secondR m a b)) := isIso_fibre_comp' _ _
  have h₁ : W.tripleMap (0 : m ⟶ m') (0 : a ⟶ a') (𝟙 b) ≫ W.secondR m' a' b =
      W.secondR m a b ≫ lift (eA.map (𝟙 b)) := by
    rw [secondR, ← Category.assoc (W.discsF m' a' b), ← Category.assoc (W.tripleMap _ _ _),
      W.tripleMap_discsF_toDiscs]
    simp only [Category.assoc]
    rw [Pairing.liftMap_proj₂]
  have h₂ : W.tripleMap (0 : m ⟶ m') (0 : a ⟶ a') (𝟙 b) ≫ W.secondS m' a' b =
      W.secondS m a b ≫ lift (eA.map (𝟙 b)) := by
    rw [secondS, ← Category.assoc, W.tripleMap_firstF, Category.assoc,
      ← Category.assoc (W.pairMap _ _), W.pairMap_toPt]
    simp only [Category.assoc]
    rw [Pairing.liftMap_proj₂]
  have := Elements.lift_comm_of_comm (W.tripleMap (0 : m ⟶ m') (0 : a ⟶ a') (𝟙 b)) h₁ h₂ hφ hψ
  rwa [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at this

/-- Associativity with given automorphisms of the two. -/
theorem assoc_twist {ζ : eM.obj (m ⊙ᵣ a) ⟶ eM.obj (m ⊙ᵣ a)} {ε : eA.obj b ⟶ eA.obj b}
    (hζ : W.firstR m a b ≫ lift ζ = W.firstS m a b)
    (hε : W.secondR m a b ≫ lift ε = W.secondS m a b) :
    (N.assoc (eM.obj m) (eA.obj a) (eA.obj b)).hom ≫
        (N.act.map (W.mulIso a b).hom).app (eM.obj m) ≫ (W.intoIso m (a ⊗ b)).hom =
      (N.act.obj (eA.obj b)).map (W.intoIso m a).hom ≫
        ((N.act.obj (eA.obj b)).map ζ ≫ (N.act.map ε).app (eM.obj (m ⊙ᵣ a))) ≫
          (W.intoIso (m ⊙ᵣ a) b).hom ≫ eM.map (αᵣ m a b).inv := by
  have hn : (W.toTwice m a b ≫ N.firstMor (eM.obj m) (eA.obj a) (eA.obj b) ≫ N.toAct _ _) ≫
      lift ((N.act.obj (eA.obj b)).map (W.intoIso m a).hom) ≫
        lift ((N.act.obj (eA.obj b)).map ζ ≫ (N.act.map ε).app (eM.obj (m ⊙ᵣ a))) ≫
          lift (W.intoIso (m ⊙ᵣ a) b).hom = W.firstF m a b ≫ W.attachF (m ⊙ᵣ a) b := by
    have hp : W.toTwice m a b ≫ N.firstMor (eM.obj m) (eA.obj a) (eA.obj b) ≫
        N.pair.liftMap (W.intoIso m a).hom (𝟙 (eA.obj b)) ≫ N.pair.liftMap ζ ε =
          W.firstF m a b ≫ W.toPt (m ⊙ᵣ a) b := by
      refine (N.pair.isPairing _ _).hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
          Pairing.liftMap_proj₁_assoc, firstMor_proj₁_assoc, toTwice_initPart_assoc,
          ← Category.assoc (N.toAct _ _), W.toAct_intoIso m a, Category.assoc]
        simp only [← Category.assoc]
        simp only [Category.assoc] at hζ ⊢
        exact hζ
      · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
          Pairing.liftMap_proj₂_assoc, lift_id, firstMor_proj₂_assoc]
        refine (congrArg (fun x => W.toTwice m a b ≫ N.twice.proj₂ _ _ ≫ x)
          (Category.id_comp _)).trans ?_
        rw [toTwice_proj₂_assoc]
        simp only [Category.assoc] at hε ⊢
        exact hε
    have hK : N.pair.liftMap ζ ε ≫ N.toAct _ (eA.obj b) = N.toAct _ (eA.obj b) ≫
        lift ((N.act.obj (eA.obj b)).map ζ ≫ (N.act.map ε).app (eM.obj (m ⊙ᵣ a))) :=
      (N.pair.liftMap_toAlong N.attach ζ ε).trans
        (congrArg (fun x => N.toAct _ (eA.obj b) ≫ lift x) (N.pair.map_value_eq N.attach ζ ε))
    have h2 := congrArg (fun x => x ≫ N.toAct (eM.obj (m ⊙ᵣ a)) (eA.obj b) ≫
      lift (W.intoIso (m ⊙ᵣ a) b).hom) hp
    simp only [Category.assoc] at h2 ⊢
    rw [← Category.assoc (N.pair.liftMap ζ ε), hK, Category.assoc,
      ← Category.assoc (N.pair.liftMap (W.intoIso m a).hom _),
      show N.pair.liftMap (W.intoIso m a).hom (𝟙 (eA.obj b)) ≫ N.toAct _ (eA.obj b) =
        N.toAct _ (eA.obj b) ≫ lift ((N.act.obj (eA.obj b)).map (W.intoIso m a).hom) from
        N.liftMap_toAct (W.intoIso m a).hom (eA.obj b), Category.assoc] at h2
    refine h2.trans ?_
    rw [W.toAct_intoIso (m ⊙ᵣ a) b, ← Category.assoc (W.toPt (m ⊙ᵣ a) b), lift_comp_lift,
      Iso.inv_hom_id_app, lift_id]
    exact congrArg (W.firstF m a b ≫ ·) (Category.id_comp _)
  have hn' : (W.toTwice m a b ≫ N.productMor (eM.obj m) (eA.obj a) (eA.obj b) ≫ N.toAct _ _) ≫
      lift ((N.act.map (W.mulIso a b).hom).app (eM.obj m)) ≫
        lift (W.intoIso m (a ⊗ b)).hom = W.productF m a b ≫ W.attachF m (a ⊗ b) := by
    have h2 := congrArg (fun x => x ≫ N.toAct (eM.obj m) (eA.obj (a ⊗ b)) ≫
      lift (W.intoIso m (a ⊗ b)).hom) (W.toTwice_productMor m a b)
    simp only [Category.assoc] at h2 ⊢
    rw [← Category.assoc (N.pair.liftMap _ _),
      show N.pair.liftMap (𝟙 (eM.obj m)) (W.mulIso a b).hom ≫ N.toAct _ _ =
        N.toAct _ _ ≫ lift ((N.act.map (W.mulIso a b).hom).app (eM.obj m)) from
        N.pair.liftMap_id_toAlong N.attach (W.mulIso a b).hom, Category.assoc] at h2
    refine h2.trans ?_
    rw [W.toAct_intoIso m (a ⊗ b), ← Category.assoc (W.toPt m (a ⊗ b)), lift_comp_lift,
      Iso.inv_hom_id_app, lift_id]
    exact congrArg (W.productF m a b ≫ ·) (Category.id_comp _)
  have := isIso_fibre_comp' (W.toTwice m a b)
    (N.firstMor (eM.obj m) (eA.obj a) (eA.obj b) ≫ N.toAct _ (eA.obj b))
  have := isIso_fibre_comp' (W.toTwice m a b)
    (N.productMor (eM.obj m) (eA.obj a) (eA.obj b) ≫ N.toAct (eM.obj m) _)
  let γ := pathPrecomp hC (Hom.base (W.toTwice m a b)) N.assocPath rfl rfl
  rw [← N.assoc_hom_eq (eM.obj m) (eA.obj a) (eA.obj b) (W.toTwice m a b)
    (n := W.toTwice m a b ≫ N.firstMor _ _ _ ≫ N.toAct _ _)
    (n' := W.toTwice m a b ≫ N.productMor _ _ _ ≫ N.toAct _ _) γ rfl rfl
    fun t => pathPrecomp_apply hC _ _ _ _ t]
  have := isIso_move (W.toTwice m a b ≫ N.firstMor _ _ _ ≫ N.toAct _ _) γ
  refine lift_injective_comp (move (W.toTwice m a b ≫ N.firstMor _ _ _ ≫ N.toAct _ _) γ) ?_
  rw [← lift_comp_lift, ← lift_comp_lift, ← Category.assoc]
  refine (congrArg (· ≫ _) (move_comp_lift_pathCompare
    (n := W.toTwice m a b ≫ N.firstMor _ _ _ ≫ N.toAct _ _)
    (n' := W.toTwice m a b ≫ N.productMor _ _ _ ≫ N.toAct _ _) γ)).trans ?_
  refine (hn'.trans (W.assoc_eq m a b).symm).trans ?_
  simp only [← lift_comp_lift, ← Category.assoc]
  refine congrArg (· ≫ lift (eM.map (αᵣ m a b).inv)) ?_
  simp only [Category.assoc]
  refine Eq.trans ?_ (move_comp (W.toTwice m a b ≫ N.firstMor _ _ _ ≫ N.toAct _ _) _ γ).symm
  refine move_ext ?_ _ _ fun t => ?_
  · simp only [lift_comp_lift] at hn ⊢
    simp only [Category.assoc] at hn ⊢
    exact hn.symm
  · refine Eq.symm ((pathPostcomp_apply hC _ _ _ _ t).trans
      ((congrArg (· ≫ _) (pathPrecomp_apply hC _ _ _ _ t)).trans ?_))
    change (𝟙 _ ≫ N.assocPath t) ≫ 𝟙 N.base.1 ≫ 𝟙 N.base.1 ≫ 𝟙 N.base.1 ≫ 𝟙 N.base.1 = _
    exact (congrArg₂ (· ≫ ·) (Category.id_comp _) ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.id_comp _)))).trans (Category.comp_id _)

end Twist

variable [HasZeroMorphisms A] [HasZeroMorphisms M]

/-- **Associativity is the associator up to automorphisms of the two discs.** -/
theorem exists_assoc_twist :
    ∃ (ζ : ∀ (m : M) (a : A), eM.obj (m ⊙ᵣ a) ≅ eM.obj (m ⊙ᵣ a))
      (ε : ∀ b : A, eA.obj b ≅ eA.obj b), ∀ (m : M) (a b : A),
      (N.assoc (eM.obj m) (eA.obj a) (eA.obj b)).hom ≫
          (N.act.map (W.mulIso a b).hom).app (eM.obj m) ≫ (W.intoIso m (a ⊗ b)).hom =
        (N.act.obj (eA.obj b)).map (W.intoIso m a).hom ≫
          ((N.act.obj (eA.obj b)).map (ζ m a).hom ≫
              (N.act.map (ε b).hom).app (eM.obj (m ⊙ᵣ a))) ≫
            (W.intoIso (m ⊙ᵣ a) b).hom ≫ eM.map (αᵣ m a b).inv := by
  rcases isEmpty_or_nonempty M with h | ⟨⟨m₀⟩⟩
  · exact ⟨fun m => h.elim m, fun _ => Iso.refl _, fun m => h.elim m⟩
  choose z hz using W.exists_first
  choose e he using W.exists_second
  refine ⟨fun m a => z m a a, fun b => e m₀ b b, fun m a b => W.assoc_twist m a b ?_ ?_⟩
  · rw [← W.first_indep m a b (hz m a b) (hz m a a)]
    exact hz m a b
  · rw [← W.second_indep m a b (he m a b) (he m₀ b b)]
    exact he m a b

end AttachSite.Model

end FactorizationHomology.Bridge.DiskFunctor

end
