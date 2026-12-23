/-
Universal functors of several variables between categories of linear presheaves.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.FreeCocone
import Canon.Bridge.Proofs.FactorizationHomology.Products.Finite
import Canon.Lemmas.CategoryTheory.Linear.MultilinearFunctor
import Canon.Lemmas.CategoryTheory.WhiskerLeftBijective

/-!
# Products of free cocompletions

Let `C j`, for `j` in a finite set, and `A` be small linear categories, and let `P` be a functor
from the product of the `C j` to `A`, linear in each variable, through which the functors linear
in each variable factor uniquely: `A` is a tensor product of the `C j`.  Then a functor of
several variables on the categories of linear presheaves, cocontinuous and linear in each, is
determined by its values on tuples of representables, and the extension of `P` is universal among
these functors.

## Main results

* `FactorizationHomology.Bridge.bijective_whiskerLeft_pi_yonedaModule`,
  `FactorizationHomology.Bridge.exists_factor_pi_yonedaModule`: functors of several variables on
  linear presheaves are functors of several variables on representables.
* `FactorizationHomology.Bridge.isUniversal_of_pi_yonedaModule`,
  `FactorizationHomology.Bridge.exists_isUniversal_leftModule`: the free cocompletion of a tensor
  product is the product of the free cocompletions.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory CategoryTheory.Limits PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

/-- The category of linear presheaves on a small linear category, as an object of `Pr k`. -/
abbrev leftModulePr (k : Type w) [CommRing k] (A : Type w) [SmallCategory A] [Preadditive A]
    [Linear k A] : Pr.{w, w, w+1} k :=
  haveI := Linear.isLocallyPresentable_leftModule k A
  { carrier := Linear.LeftModule k A }

section Multilinear

variable {J : Type} [DecidableEq J] {C : J → Type u} [∀ j, Category.{v} (C j)]

/-- A morphism of a family along one axis, at that index. -/
theorem single_map_self (x : ∀ j, C j) (j : J) {y y' : C j} (g : y ⟶ y') :
    (single x j).map g j =
      eqToHom (single_obj_self x j y) ≫ g ≫ eqToHom (single_obj_self x j y').symm :=
  Functor.congr_hom (single_comp_eval_self x j) g

/-- A morphism of a family along one axis, at the other indices. -/
theorem single_map_of_ne (x : ∀ j, C j) {j i : J} (h : j ≠ i) {y y' : C j} (g : y ⟶ y') :
    (single x j).map g i =
      eqToHom ((single_obj_of_ne x h y).trans (single_obj_of_ne x h y').symm) := by
  refine (Functor.congr_hom (single_comp_eval_of_ne x h) g).trans ?_
  simp
  rfl

variable [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E]

/-- A functor of several variables is multilinear exactly when it is linear along every axis. -/
theorem isMultilinear_iff_single {G : (∀ j, C j) ⥤ E} :
    G.IsSlotwiseLinear k ↔ ∀ j x, (single x j ⋙ G).Additive ∧ (single x j ⋙ G).Linear k := by
  constructor
  · intro h j x
    have key : ∀ {y y' : C j} (g g' : y ⟶ y'), (single x j).map g' =
        Function.update ((single x j).map g) j
          (eqToHom (single_obj_self x j y) ≫ g' ≫ eqToHom (single_obj_self x j y').symm) := by
      intro y y' g g'
      funext i
      by_cases hi : j = i
      · subst hi
        rw [Function.update_self, single_map_self]
      · rw [Function.update_of_ne (Ne.symm hi), single_map_of_ne x hi, single_map_of_ne x hi]
    refine ⟨⟨fun {y y' g g'} => ?_⟩, ⟨fun {y y'} g r => ?_⟩⟩
    · change G.map _ = G.map _ + G.map _
      rw [key g (g + g'), Preadditive.add_comp, Preadditive.comp_add, h.map_update_add, ← key g g,
        ← key g g']
    · change G.map _ = r • G.map _
      rw [key g (r • g), Linear.smul_comp, Linear.comp_smul, h.map_update_smul, ← key g g]
  · intro h
    have key : ∀ {P Q : ∀ j, C j} (f : P ⟶ Q) (j : J), ∃ a : P ⟶ (single Q j).obj (P j),
        ∀ g : P j ⟶ Q j, Function.update f j g =
          a ≫ (single Q j).map g ≫ eqToHom (single_obj_apply_self Q j) := by
      intro P Q f j
      refine ⟨fun i => if hi : j = i then eqToHom (by subst hi; exact (single_obj_self Q j _).symm)
        else f i ≫ eqToHom (single_obj_of_ne Q hi _).symm, fun g => funext fun i => ?_⟩
      by_cases hi : j = i
      · subst hi
        simp [single_map_self]
      · simp [Function.update_of_ne (Ne.symm hi), single_map_of_ne Q hi, hi]
    refine ⟨fun {P Q} f j g g' => ?_, fun {P Q} f j r g => ?_⟩
    · obtain ⟨a, ha⟩ := key f j
      have := (h j Q).1
      simp only [ha, G.map_comp, ← Functor.comp_map (single Q j) G, Functor.map_add,
        Preadditive.add_comp, Preadditive.comp_add]
    · obtain ⟨a, ha⟩ := key f j
      have := (h j Q).2
      simp only [ha, G.map_comp, ← Functor.comp_map (single Q j) G, Functor.map_smul,
        Linear.smul_comp, Linear.comp_smul]

end Multilinear

/-- Composition with an equivalence is bijective on transformations. -/
theorem bijective_whiskerLeft_functor {𝔸 : Type u} {𝔸' : Type u₁} {E : Type u₂} [Category.{v} 𝔸]
    [Category.{v₁} 𝔸'] [Category.{v₂} E] (e : 𝔸 ≌ 𝔸') (G G' : 𝔸' ⥤ E) :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft e.functor η :=
  ⟨fun _ _ h => ((Functor.whiskeringLeft 𝔸 𝔸' E).obj e.functor).map_injective h,
    fun θ => ((Functor.whiskeringLeft 𝔸 𝔸' E).obj e.functor).map_surjective θ⟩

section One

variable {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A] {D : Pr.{w, w, w+1} k}

/-- Transformations of tested functors on linear presheaves are transformations on
representables. -/
theorem bijective_whiskerLeft_yonedaModule {G G' : (leftModulePr k A).carrier ⥤ D.carrier}
    (hG : IsTested (idTests (leftModulePr k A)) G)
    (hG' : IsTested (idTests (leftModulePr k A)) G') :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier) η := by
  obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG
  obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG'
  have : (Canon.linearNerve k (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier)).Full :=
    full_linearNerve_yonedaModule k A
  have :
      (Canon.linearNerve k (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier)).Faithful :=
    faithful_linearNerve_yonedaModule k A
  have : IsLocallyPresentable.{w} (Linear.LeftModule k A) :=
    Linear.isLocallyPresentable_leftModule k A
  have := isLeftAdjoint_of_preservesColimits G
  exact Canon.whiskerLeft_bijective_of_linearNerve (k := k) G'

/-- A linear functor extends to linear presheaves by a tested functor. -/
theorem exists_factor_yonedaModule (F : A ⥤ D.carrier) [F.Additive] [F.Linear k] :
    ∃ G : (leftModulePr k A).carrier ⥤ D.carrier, IsTested (idTests (leftModulePr k A)) G ∧
      Nonempty ((Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier) ⋙ G ≅ F) := by
  have := hasColimitsOfSize_carrier D
  obtain ⟨G, hG, e⟩ := exists_extension_yonedaModule k A F
  exact ⟨G, isTested_id_iff.2 hG, e⟩

variable {𝔹₀ : Type u₂} [Category.{v₂} 𝔹₀] {𝔹 : Type u₁} [Category.{v₁} 𝔹] {s : Tests k 𝔹}
  {T : 𝔹₀ ⥤ 𝔹}
  (hT : ∀ {G G' : 𝔹 ⥤ D.carrier}, IsTested s G → IsTested s G' →
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η)

include hT

/-- Two variables, the first on linear presheaves: transformations. -/
theorem bijective_whiskerLeft_yonedaModule_prod
    {G G' : (leftModulePr k A).carrier × 𝔹 ⥤ D.carrier}
    (hG : IsTested (prodTests (idTests (leftModulePr k A)) s) G)
    (hG' : IsTested (prodTests (idTests (leftModulePr k A)) s) G') :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft
        ((Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier).prod T) η := by
  let Y : A ⥤ (leftModulePr k A).carrier := Linear.yonedaModule k A
  let S := CategoryTheory.Prod.swap 𝔹 A
  have hH : ∀ {H : (leftModulePr k A).carrier × 𝔹 ⥤ D.carrier},
      IsTested (prodTests (idTests (leftModulePr k A)) s) H →
        IsTested (prodTests s (∅ : Tests k A)) (S ⋙ Y.prod (𝟭 𝔹) ⋙ H) := fun {H} hH =>
    isTested_prod_iff.2 ⟨fun a => ((isTested_prod_iff.1 hH).2 (Y.obj a)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact congrArg H.map (Prod.ext (Y.map_id a).symm rfl)) :
        Prod.sectR (Y.obj a) 𝔹 ⋙ H ≅ Prod.sectL 𝔹 a ⋙ S ⋙ Y.prod (𝟭 𝔹) ⋙ H),
      fun _ _ h => h.elim⟩
  have h₁ := (bijective_whiskerLeft_prod_id (𝔹 := A) hT (hH hG) (hH hG')).comp
    ((bijective_whiskerLeft_functor (Prod.braiding 𝔹 A) (Y.prod (𝟭 𝔹) ⋙ G)
      (Y.prod (𝟭 𝔹) ⋙ G')).comp
      (bijective_whiskerLeft_prod_id (fun h h' => bijective_whiskerLeft_yonedaModule h h') hG hG'))
  have h₂ := bijective_whiskerLeft_of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      T.prod (𝟭 A) ⋙ S ⋙ Y.prod (𝟭 𝔹) ≅ (Prod.braiding 𝔹₀ A).functor ⋙ Y.prod T) h₁
  exact (Function.Bijective.of_comp_iff' (bijective_whiskerLeft_functor (Prod.braiding 𝔹₀ A)
    (Y.prod T ⋙ G) (Y.prod T ⋙ G')) _).1 h₂

/-- Two variables, the first on linear presheaves: extension. -/
theorem exists_factor_yonedaModule_prod {F : A × 𝔹₀ ⥤ D.carrier}
    (hF₁ : ∀ b, (Prod.sectL A b ⋙ F).Additive ∧ (Prod.sectL A b ⋙ F).Linear k)
    (hF₂ : ∀ a, ∃ G : 𝔹 ⥤ D.carrier, IsTested s G ∧ Nonempty (T ⋙ G ≅ Prod.sectR a 𝔹₀ ⋙ F)) :
    ∃ H : (leftModulePr k A).carrier × 𝔹 ⥤ D.carrier,
      IsTested (prodTests (idTests (leftModulePr k A)) s) H ∧
        Nonempty ((Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier).prod T ⋙ H ≅ F) := by
  let Y : A ⥤ (leftModulePr k A).carrier := Linear.yonedaModule k A
  obtain ⟨H₁, hH₁, ⟨e₁⟩⟩ := exists_factor_prod_id (s := (∅ : Tests k A)) hT
    (F := CategoryTheory.Prod.swap 𝔹₀ A ⋙ F)
    (fun a => by
      obtain ⟨G, hG, ⟨e⟩⟩ := hF₂ a
      exact ⟨G, hG, ⟨e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩)
    fun _ _ h => h.elim
  have hL := (isTested_prod_iff.1 hH₁).1
  let K : A ⥤ 𝔹 ⥤ D.carrier := Functor.curry.obj (CategoryTheory.Prod.swap A 𝔹 ⋙ H₁)
  have hK : ∀ a, IsTested s (K.obj a) := fun a =>
    (hL a).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  have e₂ : ∀ b : 𝔹₀, Prod.sectL A b ⋙ F ≅ K.flip.obj (T.obj b) := fun b =>
    NatIso.ofComponents (fun a => (e₁.app (b, a)).symm) fun {a a'} f => by
      have h := e₁.inv.naturality ((Prod.sectR b A).map f)
      refine h.trans (congrArg (_ ≫ ·) ?_)
      exact congrArg H₁.map (Prod.ext (T.map_id b) rfl)
  have ha : ∀ p, (K.flip.obj p).Additive := additive_flip_of_bijective_whiskerLeft hT K hK
    fun b => have := (hF₁ b).1; Functor.additive_of_iso (e₂ b)
  have hl : ∀ p, (K.flip.obj p).Linear k := linear_flip_of_bijective_whiskerLeft hT K hK
    fun b => have := (hF₁ b).2; Functor.linear_of_iso k (e₂ b)
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_factor_prod_id (s := s) (T := Y)
    (fun h h' => bijective_whiskerLeft_yonedaModule h h')
    (F := CategoryTheory.Prod.swap A 𝔹 ⋙ H₁)
    (fun p => by
      have := ha p
      have := hl p
      obtain ⟨G, hG, ⟨i⟩⟩ := exists_factor_yonedaModule (K.flip.obj p)
      exact ⟨G, hG, ⟨i ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩)
    fun a => (hL a).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨H, hH, ⟨?_⟩⟩
  exact (Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      Y.prod T ≅ (𝟭 A).prod T ⋙ Y.prod (𝟭 𝔹)) H) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ e ≪≫ (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      (𝟭 A).prod T ⋙ CategoryTheory.Prod.swap A 𝔹 ⋙ H₁ ≅
        CategoryTheory.Prod.swap A 𝔹₀ ⋙ T.prod (𝟭 A) ⋙ H₁) ≪≫
    Functor.isoWhiskerLeft _ e₁ ≪≫ (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      CategoryTheory.Prod.swap A 𝔹₀ ⋙ CategoryTheory.Prod.swap 𝔹₀ A ⋙ F ≅ F)

end One

section Several

variable {J : Type} [DecidableEq J] [Finite J] (C : J → Type w) [∀ j, SmallCategory (C j)]
  [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)]

variable (k) in
/-- The tests of a family of categories of linear presheaves. -/
abbrev freeTests : Tests k (∀ j, (leftModulePr k (C j)).carrier) :=
  piTests fun j => idTests (leftModulePr k (C j))

variable (k) in
/-- The tuples of representables. -/
abbrev piYoneda : (∀ j, C j) ⥤ ∀ j, (leftModulePr k (C j)).carrier :=
  Functor.pi fun j => (Linear.yonedaModule k (C j) : C j ⥤ (leftModulePr k (C j)).carrier)

/-- Functors of several variables on linear presheaves are those on representables. -/
theorem piYoneda_spec (D : Pr.{w, w, w+1} k) :
    (∀ G G' : (∀ j, (leftModulePr k (C j)).carrier) ⥤ D.carrier, IsTested (freeTests k C) G →
        IsTested (freeTests k C) G' →
        Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (piYoneda k C) η) ∧
      ∀ F : (∀ j, C j) ⥤ D.carrier, F.IsSlotwiseLinear k →
        ∃ G, IsTested (freeTests k C) G ∧ Nonempty (piYoneda k C ⋙ G ≅ F) := by
  suffices key : ∀ (J : Type) [Finite J] [DecidableEq J] (C : J → Type w)
      [∀ j, SmallCategory (C j)] [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)],
      (∀ G G' : (∀ j, (leftModulePr k (C j)).carrier) ⥤ D.carrier, IsTested (freeTests k C) G →
          IsTested (freeTests k C) G' →
          Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (piYoneda k C) η) ∧
        ∀ F : (∀ j, C j) ⥤ D.carrier, F.IsSlotwiseLinear k →
          ∃ G, IsTested (freeTests k C) G ∧ Nonempty (piYoneda k C ⋙ G ≅ F) from key J C
  intro J _
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ C _ _ _
    classical
    obtain ⟨hb, hf⟩ := ih fun a => C (e a)
    let E₀ := Pi.equivalenceOfEquiv C e
    let E₁ := Pi.equivalenceOfEquiv (fun b => (leftModulePr k (C b)).carrier) e
    let sq : piYoneda k (fun a => C (e a)) ⋙ E₁.functor ≅ E₀.functor ⋙ piYoneda k C :=
      (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E₀.unitIso _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E₀.functor
          ((Functor.associator (piYoneda k C) E₁.inverse E₁.functor) ≪≫
            Functor.isoWhiskerLeft _ E₁.counitIso ≪≫ Functor.rightUnitor _)
    have hG₁ : ∀ {G : (∀ b, (leftModulePr k (C b)).carrier) ⥤ D.carrier},
        IsTested (freeTests k C) G →
          IsTested (freeTests k fun a => C (e a)) (E₁.functor ⋙ G) := fun {G} hG =>
      (isTested_comap_iff e fun b => idTests (leftModulePr k (C b))).2
        (hG.of_iso (E₁.invFunIdAssoc G).symm)
    refine ⟨fun G G' hG hG' => ?_, fun F hF₀ => ?_⟩
    · have h := bijective_whiskerLeft_of_iso sq ((hb _ _ (hG₁ hG) (hG₁ hG')).comp
        (bijective_whiskerLeft_functor E₁ G G'))
      exact (Function.Bijective.of_comp_iff'
        (bijective_whiskerLeft_functor E₀ (piYoneda k C ⋙ G) (piYoneda k C ⋙ G')) _).1 h
    · have hF := isMultilinear_iff_single.1 hF₀
      obtain ⟨G, hG, ⟨i⟩⟩ := hf (E₀.functor ⋙ F) <| isMultilinear_iff_single.2 fun a y => by
        let x := E₀.functor.obj y
        have hx : (fun a => x (e a)) = y := by
          funext a
          have key : ∀ {a' a : α} (h : a' = a), (Pi.eqToEquivalence C (congrArg e h)).functor.obj
              (y a') = y a := by
            rintro a' a rfl
            rfl
          exact key (e.symm_apply_apply a)
        have key : single x (e a) ⋙ Pi.comap C e = single (fun a => x (e a)) a :=
          single_comp_comap x e.injective a
        rw [hx] at key
        rw [← key]
        have := (hF (e a) x).1
        have := (hF (e a) x).2
        let i : single x (e a) ⋙ F ≅ (single x (e a) ⋙ Pi.comap C e) ⋙ E₀.functor ⋙ F :=
          Functor.isoWhiskerLeft _ (E₀.invFunIdAssoc F).symm
        exact ⟨Functor.additive_of_iso i, Functor.linear_of_iso k i⟩
      exact ⟨_, (isTested_comap_iff e fun b => idTests (leftModulePr k (C b))).1 hG,
        ⟨(Functor.isoWhiskerLeft (Pi.comap C e) i) ≪≫ E₀.invFunIdAssoc F⟩⟩
  | h_empty =>
    intro _ C _ _ _
    let E : (∀ j, C j) ≌ ∀ j, (leftModulePr k (C j)).carrier :=
      CategoryTheory.Equivalence.mk (piYoneda k C) (Functor.pi' fun j => j.elim)
        (NatIso.pi' fun j => j.elim) (NatIso.pi' fun j => j.elim)
    exact ⟨fun G G' _ _ => bijective_whiskerLeft_functor E G G', fun F _ =>
      ⟨E.inverse ⋙ F, isTested_pi_iff.2 fun j => j.elim, ⟨E.funInvIdAssoc F⟩⟩⟩
  | @h_option α _ ih =>
    intro hdec C _ _ _
    classical
    obtain rfl : hdec = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    obtain ⟨hb, hf⟩ := ih fun i => C (some i)
    let E₀ := Pi.optionEquivalence C
    let E₁ := Pi.optionEquivalence fun o => (leftModulePr k (C o)).carrier
    let Y₂ := (Linear.yonedaModule k (C none) : C none ⥤ (leftModulePr k (C none)).carrier).prod
      (piYoneda k fun i => C (some i))
    let sq : piYoneda k C ⋙ E₁.functor ≅ E₀.functor ⋙ Y₂ :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    refine ⟨fun G G' hG hG' => ?_, fun F hF₀ => ?_⟩
    · have hG₂ : ∀ {G : (∀ o, (leftModulePr k (C o)).carrier) ⥤ D.carrier},
          IsTested (freeTests k C) G → IsTested (prodTests (idTests (leftModulePr k (C none)))
            (freeTests k fun i => C (some i))) (E₁.inverse ⋙ G) := fun {G} hG =>
        (isTested_option_iff fun o => idTests (leftModulePr k (C o))).2
          (hG.of_iso (E₁.funInvIdAssoc G).symm)
      have h := bijective_whiskerLeft_of_iso
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight sq.symm E₁.inverse ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E₁.unitIso.symm ≪≫
          Functor.rightUnitor _)
        ((bijective_whiskerLeft_functor E₀ _ _).comp
          ((bijective_whiskerLeft_yonedaModule_prod (fun h h' => hb _ _ h h') (hG₂ hG)
            (hG₂ hG')).comp (bijective_whiskerLeft_functor E₁.symm G G')))
      exact h
    · have hF := isMultilinear_iff_single.1 hF₀
      let F₂ := E₀.inverse ⋙ F
      have hsect : ∀ x : ∀ o, C o, single x none ⋙ F ≅
          Prod.sectL (C none) (fun i => x (some i)) ⋙ F₂ := fun x =>
        Functor.isoWhiskerLeft (single x none) (E₀.funInvIdAssoc F).symm ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (eqToIso (single_none_comp_optionEquivalence x)) F₂
      obtain ⟨H, hH, ⟨i⟩⟩ := exists_factor_yonedaModule_prod (fun h h' => hb _ _ h h')
        (F := F₂)
        (fun b => by
          refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩⟩ <;>
            let x : ∀ o, C o := E₀.inverse.obj (X, b) <;>
            have := (hF none x).1
          · have : (Prod.sectL (C none) b ⋙ F₂).Additive := Functor.additive_of_iso (hsect x)
            exact (Prod.sectL (C none) b ⋙ F₂).map_add
          · have := (hF none x).2
            have : (Prod.sectL (C none) b ⋙ F₂).Linear k := Functor.linear_of_iso k (hsect x)
            exact (Prod.sectL (C none) b ⋙ F₂).map_smul r f)
        fun a => hf _ <| isMultilinear_iff_single.2 fun i y => by
          let x : ∀ o, C o := E₀.inverse.obj (a, y)
          have := (hF (some i) x).1
          have := (hF (some i) x).2
          let j : single x (some i) ⋙ F ≅ single y i ⋙ Prod.sectR a _ ⋙ F₂ :=
            Functor.isoWhiskerLeft (single x (some i)) (E₀.funInvIdAssoc F).symm ≪≫
              (Functor.associator _ _ _).symm ≪≫
                Functor.isoWhiskerRight (eqToIso (single_some_comp_optionEquivalence x i)) F₂
          exact ⟨Functor.additive_of_iso j, Functor.linear_of_iso k j⟩
      exact ⟨_, (isTested_option_iff fun o => idTests (leftModulePr k (C o))).1 hH,
        ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight sq H ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ E₀.funInvIdAssoc F⟩⟩

variable {C}

/-- Transformations of functors of several variables on linear presheaves are transformations on
tuples of representables. -/
theorem bijective_whiskerLeft_pi_yonedaModule {D : Pr.{w, w, w+1} k}
    {G G' : (∀ j, (leftModulePr k (C j)).carrier) ⥤ D.carrier} (hG : IsTested (freeTests k C) G)
    (hG' : IsTested (freeTests k C) G') :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (piYoneda k C) η :=
  (piYoneda_spec C D).1 G G' hG hG'

/-- A functor linear in each variable extends to tuples of linear presheaves. -/
theorem exists_factor_pi_yonedaModule {D : Pr.{w, w, w+1} k} {F : (∀ j, C j) ⥤ D.carrier}
    (hF : F.IsSlotwiseLinear k) :
    ∃ G, IsTested (freeTests k C) G ∧ Nonempty (piYoneda k C ⋙ G ≅ F) :=
  (piYoneda_spec C D).2 F hF

omit [Finite J] in
/-- A tested functor restricts to a functor linear in each variable. -/
theorem isMultilinear_pi_yonedaModule {D : Pr.{w, w, w+1} k}
    {G : (∀ j, (leftModulePr k (C j)).carrier) ⥤ D.carrier} (hG : IsTested (freeTests k C) G) :
    (piYoneda k C ⋙ G).IsSlotwiseLinear k := isMultilinear_iff_single.2 fun j x => by
  obtain ⟨h₁, h₂, -⟩ := isTested_id_iff.1
    (isTested_pi_iff.1 hG j fun i => (piYoneda k C).obj x i)
  have : (single (fun i => (Linear.yonedaModule k (C i)).obj (x i)) j ⋙ G).Additive := h₁
  have : (single (fun i => (Linear.yonedaModule k (C i)).obj (x i)) j ⋙ G).Linear k := h₂
  have := additive_yonedaModule k (C j)
  have := linear_yonedaModule k (C j)
  rw [← Functor.assoc, single_comp_pi, Functor.assoc]
  exact ⟨inferInstance, inferInstance⟩

variable {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A] (P : (∀ j, C j) ⥤ A)
  (hbij : ∀ {D : Pr.{w, w, w+1} k} (G G' : A ⥤ D.carrier) [G.Additive] [G.Linear k] [G'.Additive]
    [G'.Linear k], Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft P η)
  (hfac : ∀ {D : Pr.{w, w, w+1} k} (F : (∀ j, C j) ⥤ D.carrier), F.IsSlotwiseLinear k →
    ∃ G : A ⥤ D.carrier, G.Additive ∧ G.Linear k ∧ Nonempty (P ⋙ G ≅ F))

include hbij hfac

/-- **The free cocompletion of a tensor product.**  If `P` exhibits `A` as a tensor product of
the `C j`, a functor cocontinuous and linear in each variable that extends `P` is universal. -/
theorem isUniversal_of_pi_yonedaModule
    {T : (∀ j, (leftModulePr k (C j)).carrier) ⥤ (leftModulePr k A).carrier}
    (hT : IsTested (freeTests k C) T)
    (e : piYoneda k C ⋙ T ≅ P ⋙ (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier)) :
    IsUniversal (freeTests k C) (idTests (leftModulePr k A)) T := by
  let Y : A ⥤ (leftModulePr k A).carrier := Linear.yonedaModule k A
  have : Y.Additive := additive_yonedaModule k A
  have : Y.Linear k := linear_yonedaModule k A
  have htested : ∀ {D : Pr.{w, w, w+1} k} {G : (leftModulePr k A).carrier ⥤ D.carrier},
      IsTested (idTests (leftModulePr k A)) G → IsTested (freeTests k C) (T ⋙ G) :=
    fun {D G} hG => by
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG
    refine isTested_pi_iff.2 fun j x => isTested_id_iff.2 ?_
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 (isTested_pi_iff.1 hT j x)
    exact ⟨inferInstanceAs ((single x j ⋙ T) ⋙ G).Additive,
      inferInstanceAs (((single x j ⋙ T) ⋙ G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w} ((single x j ⋙ T) ⋙ G))⟩
  refine ⟨htested, fun {D G G'} hG hG' => ?_, fun {D F} hF => ?_⟩
  · obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG'
    exact (Function.Bijective.of_comp_iff'
      (bijective_whiskerLeft_pi_yonedaModule (htested hG) (htested hG')) _).1
      (bijective_whiskerLeft_of_iso e.symm
        ((hbij (Y ⋙ G) (Y ⋙ G')).comp (bijective_whiskerLeft_yonedaModule hG hG')))
  · obtain ⟨Φ, _, _, ⟨i⟩⟩ := hfac _ (isMultilinear_pi_yonedaModule hF)
    obtain ⟨G, hG, ⟨g⟩⟩ := exists_factor_yonedaModule Φ
    let i' : piYoneda k C ⋙ T ⋙ G ≅ piYoneda k C ⋙ F :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P g ≪≫ i
    obtain ⟨η, hη⟩ := (bijective_whiskerLeft_pi_yonedaModule (htested hG) hF).2 i'.hom
    simp only at hη
    have : IsIso (Functor.whiskerLeft (piYoneda k C) η) := hη ▸ inferInstance
    have := isIso_of_bijective_whiskerLeft
      (fun h h' => bijective_whiskerLeft_pi_yonedaModule h h') (htested hG) hF η
    exact ⟨G, hG, ⟨asIso η⟩⟩

/-- The free cocompletion of a tensor product is the universal target of functors of several
variables on the free cocompletions. -/
theorem exists_isUniversal_leftModule (hP : P.IsSlotwiseLinear k) :
    ∃ T : (∀ j, (leftModulePr k (C j)).carrier) ⥤ (leftModulePr k A).carrier,
      IsUniversal (freeTests k C) (idTests (leftModulePr k A)) T ∧
        Nonempty (piYoneda k C ⋙ T ≅
          P ⋙ (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier)) := by
  let Y : A ⥤ (leftModulePr k A).carrier := Linear.yonedaModule k A
  have : Y.Additive := additive_yonedaModule k A
  have : Y.Linear k := linear_yonedaModule k A
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_factor_pi_yonedaModule (F := P ⋙ Y) (hP.comp Y)
  exact ⟨T, isUniversal_of_pi_yonedaModule P hbij hfac hT e, ⟨e⟩⟩

end Several

end FactorizationHomology.Bridge
