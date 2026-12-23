/-
Products of universal functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Tests
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Products of universal functors

The axes of a product of two categories with tests give it tests, so that a tested functor of two
variables is one that is tested in each variable.  Universal functors compose, and the product of
two universal functors is universal: this is the substitution of universal functors of several
variables into one another.

## Main results

* `FactorizationHomology.Bridge.IsUniversal.comp`, `IsUniversal.of_equivalence`.
* `FactorizationHomology.Bridge.bijective_whiskerLeft_prod_id`,
  `FactorizationHomology.Bridge.exists_factor_prod_id`: the step of one variable.
* `FactorizationHomology.Bridge.IsUniversal.prod`: the product of universal functors.
-/

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {𝔸 : Type u} {𝔸' : Type u₁} {𝔸'' : Type u₂} {𝔹 : Type u₃}
  {𝔹' : Type u₄}
  [Category.{v} 𝔸] [Category.{v₁} 𝔸'] [Category.{v₂} 𝔸''] [Category.{v₃} 𝔹] [Category.{v₄} 𝔹']

/-- The tests of a product: those of either factor, the other variable being fixed. -/
def prodTests (t : Tests k 𝔸) (s : Tests k 𝔹) : Tests k (𝔸 × 𝔹) :=
  {ψ | (∃ φ ∈ t, ∃ b, ψ = ⟨φ.1, φ.2 ⋙ Prod.sectL 𝔸 b⟩) ∨
    ∃ φ ∈ s, ∃ a, ψ = ⟨φ.1, φ.2 ⋙ Prod.sectR a 𝔹⟩}

/-- A functor of two variables is tested exactly when it is tested in each of them. -/
theorem isTested_prod_iff {t : Tests k 𝔸} {s : Tests k 𝔹} {D : Pr.{w, w, w+1} k}
    {F : 𝔸 × 𝔹 ⥤ D.carrier} :
    IsTested (prodTests t s) F ↔ (∀ b, IsTested t (Prod.sectL 𝔸 b ⋙ F)) ∧
      ∀ a, IsTested s (Prod.sectR a 𝔹 ⋙ F) := by
  constructor
  · exact fun h => ⟨fun b φ hφ => h ⟨φ.1, φ.2 ⋙ Prod.sectL 𝔸 b⟩ (.inl ⟨φ, hφ, b, rfl⟩),
      fun a φ hφ => h ⟨φ.1, φ.2 ⋙ Prod.sectR a 𝔹⟩ (.inr ⟨φ, hφ, a, rfl⟩)⟩
  · rintro ⟨hl, hr⟩ ψ (⟨φ, hφ, b, rfl⟩ | ⟨φ, hφ, a, rfl⟩)
    exacts [hl b φ hφ, hr a φ hφ]

/-- The maps along the two axes of a product commute. -/
theorem map_sectL_comp_map_sectR {C : Type*} [Category C] (F : 𝔸 × 𝔹 ⥤ C) {a a' : 𝔸} {b b' : 𝔹}
    (f : a ⟶ a') (g : b ⟶ b') :
    (Prod.sectL 𝔸 b ⋙ F).map f ≫ (Prod.sectR a' 𝔹 ⋙ F).map g =
      (Prod.sectR a 𝔹 ⋙ F).map g ≫ (Prod.sectL 𝔸 b' ⋙ F).map f := by
  exact ((F.map_comp _ _).symm.trans (congrArg F.map (Prod.ext
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.id_comp g).trans (Category.comp_id g).symm)))).trans (F.map_comp _ _)

/-- A map of a product is a map along the first axis followed by one along the second. -/
theorem map_eq_map_sectL_comp_map_sectR {C : Type*} [Category C] (F : 𝔸 × 𝔹 ⥤ C)
    {x y : 𝔸 × 𝔹} (f : x ⟶ y) :
    F.map f = (Prod.sectL 𝔸 x.2 ⋙ F).map f.1 ≫ (Prod.sectR y.1 𝔹 ⋙ F).map f.2 := by
  exact (congrArg F.map (Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm)).trans
    (F.map_comp _ _)

section Bijective

variable {t' : Tests k 𝔸'} {s : Tests k 𝔹} {T : 𝔸 ⥤ 𝔸'} {D : Pr.{w, w, w+1} k}
  (hT : ∀ {G G' : 𝔸' ⥤ D.carrier}, IsTested t' G → IsTested t' G' →
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft T η)

include hT

/-- If composition with `T` is bijective on transformations of tested functors, so is composition
with `T` in the first of two variables. -/
theorem bijective_whiskerLeft_prod_id {G G' : 𝔸' × 𝔹 ⥤ D.carrier}
    (hG : IsTested (prodTests t' s) G) (hG' : IsTested (prodTests t' s) G') :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft (T.prod (𝟭 𝔹)) η := by
  have hG₁ := (isTested_prod_iff.1 hG).1
  have hG₁' := (isTested_prod_iff.1 hG').1
  refine ⟨fun η η' h => ?_, fun θ => ?_⟩
  · ext ⟨p, b⟩
    have hb : Functor.whiskerLeft (Prod.sectL 𝔸' b) η = Functor.whiskerLeft _ η' :=
      (hT (hG₁ b) (hG₁' b)).1
        (NatTrans.ext (funext fun a => congr_app h (a, b)))
    exact congr_app hb p
  · let θb (b : 𝔹) : T ⋙ Prod.sectL 𝔸' b ⋙ G ⟶ T ⋙ Prod.sectL 𝔸' b ⋙ G' :=
      { app := fun a => θ.app (a, b)
        naturality := fun a a' f => θ.naturality ((Prod.sectL 𝔸 b).map f) }
    choose η hη using fun b => (hT (hG₁ b) (hG₁' b)).2 (θb b)
    have hv : ∀ {b b' : 𝔹} (g : b ⟶ b') (p : 𝔸'),
        (Prod.sectR p 𝔹 ⋙ G).map g ≫ (η b').app p =
          (η b).app p ≫ (Prod.sectR p 𝔹 ⋙ G').map g := by
      intro b b' g p
      let L : Prod.sectL 𝔸' b ⋙ G ⟶ Prod.sectL 𝔸' b' ⋙ G :=
        { app := fun p => (Prod.sectR p 𝔹 ⋙ G).map g
          naturality := fun p p' f => map_sectL_comp_map_sectR G f g }
      let L' : Prod.sectL 𝔸' b ⋙ G' ⟶ Prod.sectL 𝔸' b' ⋙ G' :=
        { app := fun p => (Prod.sectR p 𝔹 ⋙ G').map g
          naturality := fun p p' f => map_sectL_comp_map_sectR G' f g }
      have key : L ≫ η b' = η b ≫ L' :=
        (hT (hG₁ b) (hG₁' b')).1 (NatTrans.ext (funext fun a => by
          have hT' : (T.prod (𝟭 𝔹)).map ((Prod.sectR a 𝔹).map g) =
              (Prod.sectR (T.obj a) 𝔹).map g := Prod.ext (T.map_id a) rfl
          have e₁ : (η b').app (T.obj a) = θ.app (a, b') := congr_app (hη b') a
          have e₂ : (η b).app (T.obj a) = θ.app (a, b) := congr_app (hη b) a
          refine ((congrArg₂ (· ≫ ·) (congrArg G.map hT'.symm) e₁).trans
            (θ.naturality ((Prod.sectR a 𝔹).map g))).trans ?_
          exact congrArg₂ (· ≫ ·) e₂.symm (congrArg G'.map hT')))
      exact congr_app key p
    refine ⟨{ app := fun x => (η x.2).app x.1, naturality := fun x y f => ?_ },
      NatTrans.ext (funext fun x => congr_app (hη x.2) x.1)⟩
    rw [map_eq_map_sectL_comp_map_sectR G f, map_eq_map_sectL_comp_map_sectR G' f]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hv f.2 y.1)).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((η x.2).naturality f.1))).trans (Category.assoc _ _ _)))

/-- Let composition with `T` be bijective on transformations of tested functors.  A functor of two
variables that is tested in the second and factors through `T` in the first for each value of
the second factors through `T` in the first variable by a tested functor. -/
theorem exists_factor_prod_id {F : 𝔸 × 𝔹 ⥤ D.carrier}
    (hF₁ : ∀ b, ∃ G : 𝔸' ⥤ D.carrier, IsTested t' G ∧ Nonempty (T ⋙ G ≅ Prod.sectL 𝔸 b ⋙ F))
    (hF₂ : ∀ a, IsTested s (Prod.sectR a 𝔹 ⋙ F)) :
    ∃ H : 𝔸' × 𝔹 ⥤ D.carrier,
      IsTested (prodTests t' s) H ∧ Nonempty (T.prod (𝟭 𝔹) ⋙ H ≅ F) := by
  choose G hG e using hF₁
  have e := fun b => Classical.choice (e b)
  let Fg {b b' : 𝔹} (g : b ⟶ b') : Prod.sectL 𝔸 b ⋙ F ⟶ Prod.sectL 𝔸 b' ⋙ F :=
    { app := fun a => (Prod.sectR a 𝔹 ⋙ F).map g
      naturality := fun a a' f => map_sectL_comp_map_sectR F f g }
  have hFid : ∀ b, Fg (𝟙 b) = 𝟙 _ := fun b =>
    NatTrans.ext (funext fun a => (Prod.sectR a 𝔹 ⋙ F).map_id b)
  have hFcomp : ∀ {b b' b'' : 𝔹} (g : b ⟶ b') (g' : b' ⟶ b''), Fg (g ≫ g') = Fg g ≫ Fg g' :=
    fun g g' => NatTrans.ext (funext fun a => (Prod.sectR a 𝔹 ⋙ F).map_comp g g')
  choose m hm using fun (b b' : 𝔹) (g : b ⟶ b') =>
    (hT (hG b) (hG b')).2 ((e b).hom ≫ Fg g ≫ (e b').inv)
  simp only at hm
  let G₀ : 𝔹 ⥤ 𝔸' ⥤ D.carrier :=
    { obj := G
      map := fun {b b'} g => m b b' g
      map_id := fun b => (hT (hG b) (hG b)).1 <| (hm b b (𝟙 b)).trans (by
        rw [hFid, Category.id_comp, Iso.hom_inv_id]
        rfl)
      map_comp := fun {b b' b''} g g' => (hT (hG b) (hG b'')).1 <|
        (hm b b'' (g ≫ g')).trans (by
          simp only [Functor.whiskerLeft_comp, hm, hFcomp, Category.assoc,
            Iso.inv_hom_id_assoc]) }
  let H : 𝔸' × 𝔹 ⥤ D.carrier := Functor.uncurry.obj G₀.flip
  refine ⟨H, isTested_prod_iff.2 ⟨fun b => (hG b).of_iso ?_, fun p => ?_⟩, ⟨?_⟩⟩
  · refine NatIso.ofComponents (fun _ => Iso.refl _) fun {p p'} f => ?_
    change (G b).map f ≫ 𝟙 _ = 𝟙 _ ≫ (G b).map f ≫ (G₀.map (𝟙 b)).app p'
    rw [G₀.map_id, Category.comp_id, Category.id_comp]
    exact (Category.comp_id _).symm
  · intro φ hφ
    have key := IsTested.of_bijective_whiskerLeft hT (φ.2 ⋙ G₀) (fun x => hG (φ.2.obj x))
      (fun a => isCocontinuousLinear_of_iso
        (NatIso.ofComponents (fun x => ((e (φ.2.obj x)).app a).symm) fun {x y} u => by
          have h := congr_app (hm _ _ (φ.2.map u)) a
          simp only [Functor.whiskerLeft_app, NatTrans.comp_app] at h
          change (Fg (φ.2.map u)).app a ≫ (e _).inv.app a =
            (e _).inv.app a ≫ (m _ _ _).app (T.obj a)
          rw [h, Iso.inv_hom_id_app_assoc]) (hF₂ a φ hφ)) p
    refine isCocontinuousLinear_of_iso ?_ key
    refine NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} u => ?_
    change (G₀.map (φ.2.map u)).app p ≫ 𝟙 _ =
      𝟙 _ ≫ (G (φ.2.obj x)).map (𝟙 p) ≫ (G₀.map (φ.2.map u)).app p
    simp
  · refine NatIso.ofComponents (fun _ => (e _).app _) fun {x y} f => ?_
    have h := congr_app (hm x.2 y.2 f.2) y.1
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app] at h
    change ((G x.2).map (T.map f.1) ≫ (m x.2 y.2 f.2).app (T.obj y.1)) ≫ (e y.2).hom.app y.1 =
      (e x.2).hom.app x.1 ≫ F.map f
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (map_eq_map_sectL_comp_map_sectR F f).symm)
    rw [h, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (reassoc_of% ((e x.2).hom.naturality f.1)) _

end Bijective

namespace IsUniversal

variable {t : Tests k 𝔸} {t' : Tests k 𝔸'} {t'' : Tests k 𝔸''} {s : Tests k 𝔹}
  {s' : Tests k 𝔹'} {T : 𝔸 ⥤ 𝔸'}

/-- The identity is universal. -/
protected theorem id (t : Tests k 𝔸) : IsUniversal t t (𝟭 𝔸) where
  tested h := h.of_iso (Functor.leftUnitor _).symm
  bijective _ _ := ⟨fun _ _ h => NatTrans.ext (funext fun a => congr_app h a),
    fun θ => ⟨{ app := θ.app, naturality := fun _ _ f => θ.naturality f }, rfl⟩⟩
  exists_factor {_ F} hF := ⟨F, hF, ⟨Functor.leftUnitor F⟩⟩

/-- A functor isomorphic to a universal one is universal. -/
theorem of_iso (hT : IsUniversal t t' T) {T' : 𝔸 ⥤ 𝔸'} (e : T ≅ T') : IsUniversal t t' T' where
  tested {D G} h := (hT.tested h).of_iso (Functor.isoWhiskerRight e G)
  bijective {D G G'} hG hG' := by
    have hc : (fun η : G ⟶ G' => Functor.whiskerLeft T' η) = (fun θ =>
        (Functor.isoWhiskerRight e G).inv ≫ θ ≫ (Functor.isoWhiskerRight e G').hom) ∘
          fun η : G ⟶ G' => Functor.whiskerLeft T η := by
      funext η
      ext a
      simp
    rw [hc]
    exact (((Functor.isoWhiskerRight e G).homCongr
      (Functor.isoWhiskerRight e G')).bijective).comp (hT.bijective hG hG')
  exists_factor {D F} hF := by
    obtain ⟨G, hG, ⟨f⟩⟩ := hT.exists_factor hF
    exact ⟨G, hG, ⟨(Functor.isoWhiskerRight e G).symm ≪≫ f⟩⟩

/-- Universal functors compose. -/
theorem comp (hT : IsUniversal t t' T) {T' : 𝔸' ⥤ 𝔸''} (hT' : IsUniversal t' t'' T') :
    IsUniversal t t'' (T ⋙ T') where
  tested {D G} h := hT.tested (hT'.tested h)
  bijective {D G G'} hG hG' :=
    (hT.bijective (hT'.tested hG) (hT'.tested hG')).comp (hT'.bijective hG hG')
  exists_factor {D F} hF := by
    obtain ⟨G, hG, ⟨f⟩⟩ := hT.exists_factor hF
    obtain ⟨H, hH, ⟨g⟩⟩ := hT'.exists_factor hG
    exact ⟨H, hH, ⟨Functor.associator T T' H ≪≫ Functor.isoWhiskerLeft T g ≪≫ f⟩⟩

/-- An equivalence which respects tested functors both ways is universal. -/
theorem of_equivalence (e : 𝔸 ≌ 𝔸')
    (h : ∀ (D : Pr.{w, w, w+1} k) (G : 𝔸' ⥤ D.carrier),
      IsTested t' G ↔ IsTested t (e.functor ⋙ G)) : IsUniversal t t' e.functor where
  tested {D G} := (h D G).1
  bijective {D _ _} _ _ :=
    ⟨fun _ _ hηθ => ((Functor.whiskeringLeft 𝔸 𝔸' D.carrier).obj e.functor).map_injective hηθ,
      fun θ => ((Functor.whiskeringLeft 𝔸 𝔸' D.carrier).obj e.functor).map_surjective θ⟩
  exists_factor {D F} hF :=
    ⟨e.inverse ⋙ F, (h D _).2 (hF.of_iso (e.funInvIdAssoc F).symm), ⟨e.funInvIdAssoc F⟩⟩

/-- The swap of two variables is universal. -/
theorem swap (t : Tests k 𝔸) (s : Tests k 𝔹) :
    IsUniversal (prodTests t s) (prodTests s t) (CategoryTheory.Prod.swap 𝔸 𝔹) :=
  of_equivalence (Prod.braiding 𝔸 𝔹) fun D G => by
    simp only [isTested_prod_iff]
    exact and_comm

/-- A universal functor in the first of two variables is universal. -/
theorem prod_id (hT : IsUniversal t t' T) (s : Tests k 𝔹) :
    IsUniversal (prodTests t s) (prodTests t' s) (T.prod (𝟭 𝔹)) where
  tested {D G} h := by
    obtain ⟨hl, hr⟩ := isTested_prod_iff.1 h
    refine isTested_prod_iff.2 ⟨fun b => (hT.tested (hl b)).of_iso ?_,
      fun a => (hr (T.obj a)).of_iso ?_⟩
    · exact NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    · refine NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} g =>
        (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg G.map (Prod.ext (T.map_id a).symm rfl)
  bijective {D _ _} hG hG' := bijective_whiskerLeft_prod_id hT.bijective hG hG'
  exists_factor {D F} hF := by
    obtain ⟨hF₁, hF₂⟩ := isTested_prod_iff.1 hF
    exact exists_factor_prod_id hT.bijective (fun b => hT.exists_factor (hF₁ b)) hF₂

/-- The product of two universal functors is universal. -/
theorem prod (hT : IsUniversal t t' T) {S : 𝔹 ⥤ 𝔹'} (hS : IsUniversal s s' S) :
    IsUniversal (prodTests t s) (prodTests t' s') (T.prod S) :=
  ((hT.prod_id s).comp (((swap t' s).comp (hS.prod_id t')).comp (swap s' t'))).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

end IsUniversal

end FactorizationHomology.Bridge
