import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos

namespace YonedaSanity

section Cosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

theorem eq_of_eHomWhiskerLeft_eq {E A : C} {u u' : E ⟶ A}
    (h : eHomWhiskerLeft SSet E u = eHomWhiskerLeft SSet E u') : u = u' := by
  apply (eHomEquiv SSet).injective
  have := congrArg (eHomEquiv SSet (𝟙 E) ≫ ·) h
  simpa only [eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp] using this

theorem isComma_whisker_legs {A B D E : C} {P : ArrowObject A} {f : B ⟶ A} {g : D ⟶ A}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B} (h : IsComma P f g φ q₁ q₀) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.cod) = eHomWhiskerLeft SSet X (q₁ ≫ g) ∧
      eHomWhiskerLeft SSet X (φ ≫ P.dom) = eHomWhiskerLeft SSet X (q₀ ≫ f) := by
  have hw := (h X).w
  exact ⟨by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_fst, lift_map] using
      congrArg (· ≫ fst _ _) hw,
    by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_snd, lift_map] using
      congrArg (· ≫ snd _ _) hw⟩

theorem hoWhisker_obj_hoHom {X A B : C} (f : X ⟶ A) (p : A ⟶ B) :
    (hoWhisker X p).obj (hoHom f) = hoHom (f ≫ p) :=
  InfinityCosmos.hoWhisker_obj_hoHom f p

theorem hoPrewhisker_obj_hoHom {X Y A : C} (f : X ⟶ Y) (g : Y ⟶ A) :
    (hoPrewhisker f A).obj (hoHom g) = hoHom (f ≫ g) :=
  InfinityCosmos.hoPrewhisker_obj_hoHom f g

theorem RepresentedComma.φ_dom {X B : C} {b : X ⟶ B} (R : RepresentedComma b) :
    R.φ ≫ R.arr.dom = R.proj := by
  have := (isComma_whisker_legs R.isRightRepresentation R.obj).2
  rw [Category.comp_id] at this
  exact eq_of_eHomWhiskerLeft_eq this

theorem RepresentedComma.φ_cod {X B : C} {b : X ⟶ B} (R : RepresentedComma b) :
    R.φ ≫ R.arr.cod = R.leg ≫ b :=
  eq_of_eHomWhiskerLeft_eq (isComma_whisker_legs R.isRightRepresentation R.obj).1

theorem RepresentedComma.hom_ext {X B Y : C} {b : X ⟶ B} (R : RepresentedComma b)
    {u v : Y ⟶ R.obj} (hφ : u ≫ R.φ = v ≫ R.φ) (hl : u ≫ R.leg = v ≫ R.leg) : u = v := by
  have hp : u ≫ R.proj = v ≫ R.proj := by rw [← RepresentedComma.φ_dom R, reassoc_of% hφ]
  apply (eHomEquiv SSet).injective
  refine (R.isRightRepresentation Y).hom_ext ?_ ?_
  · rw [InfinityCosmos.eHomEquiv_comp_eHomWhiskerLeft,
      InfinityCosmos.eHomEquiv_comp_eHomWhiskerLeft, hφ]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, lift_fst, lift_snd, InfinityCosmos.eHomEquiv_comp_eHomWhiskerLeft,
        hl, hp]

theorem RepresentedComma.exists_id {B : C} (P : ArrowObject B) :
    ∃ R : RepresentedComma (𝟙 B), R.arr = P ∧ R.obj = P.obj ∧ HEq R.φ (𝟙 P.obj) ∧
      HEq R.leg P.cod ∧ HEq R.proj P.dom :=
  ⟨⟨P, P.obj, 𝟙 _, P.cod, P.dom, fun X => by
      simp only [eHomWhiskerLeft_id, MonoidalCategory.id_tensorHom_id]
      exact IsPullback.id_horiz _⟩,
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

variable [CategoryWithFibrations C]

theorem RepresentedComma.isPrecomposition_iff {X B one Hx Hy : C} {b : X ⟶ B}
    (R : RepresentedComma b) (L : RightComma R.proj) (hone : IsTerminal one)
    (f : one ⟶ L.arrB.obj) (ℓx : Hx ⟶ R.obj) (ℓy : Hy ⟶ R.obj) (fstar : Hy ⟶ Hx) :
    R.IsPrecomposition L hone f ℓx ℓy fstar ↔
      IsActionOnFibers L f ℓx (hone.from Hx) ℓy (hone.from Hy) fstar :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, hone.hom_ext _ _, h₃⟩, fun ⟨h₁, h₂, _, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

theorem RepresentedComma.IsPrecomposition.lies_over {X B one Hx Hy : C} {b : X ⟶ B}
    {R : RepresentedComma b} {L : RightComma R.proj} {hone : IsTerminal one}
    {f : one ⟶ L.arrB.obj} {ℓx : Hx ⟶ R.obj} {ℓy : Hy ⟶ R.obj} {fstar : Hy ⟶ Hx}
    (h : R.IsPrecomposition L hone f ℓx ℓy fstar) :
    fstar ≫ ℓx ≫ R.proj = hone.from Hy ≫ f ≫ L.arrB.dom := by
  rw [h.1.w, ← Category.assoc, hone.hom_ext (fstar ≫ hone.from Hx) (hone.from Hy)]

theorem CartesianCospan.exists_cartesianLift (X : CartesianCospan C) (R : RightComma X.p)
    (Y : C) (β : Y ⟶ R.obj) : ∃ ψ : Y ⟶ R.arrE.obj, IsCartesianLift R ψ β :=
  X.isCartesianFibration.2 R Y β

theorem CartesianCospan.nonempty_hom₂_self {X' X : CartesianCospan C} (F : X'.Hom X) :
    Nonempty (CartesianCospan.Hom₂ F F) :=
  ⟨{ α := 𝟙 _, β := 𝟙 _, ε := 𝟙 _
     comm_ε := by
       simp only [CategoryTheory.Functor.map_id]
       rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, F.comm]
     comm_φ := by
       simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }⟩

theorem CartesianCospan.exists_hom_self (X : CartesianCospan C) :
    ∃ F : X.Hom X, F.a = 𝟙 X.A ∧ F.b = 𝟙 X.B ∧ F.e = 𝟙 X.E ∧
      Arrow.mk F.φ = Arrow.mk (𝟙 (hoHom X.k)) := by
  refine ⟨⟨𝟙 X.A, 𝟙 X.B, 𝟙 X.E, by rw [Category.id_comp, Category.comp_id],
      eqToHom (by rw [InfinityCosmos.hoWhisker_obj_hoHom, InfinityCosmos.hoPrewhisker_obj_hoHom,
        Category.id_comp, Category.comp_id])⟩, rfl, rfl, rfl, ?_⟩
  dsimp only
  rw [arrow_mk_eqToHom, InfinityCosmos.hoWhisker_obj_hoHom, Category.id_comp]

theorem CartesianCospan.Hom₂.whiskerLeft_id {X'' X' X : CartesianCospan C} (H : X'' ⟶ X')
    (F : X' ⟶ X) :
    CartesianCospan.Hom₂.whiskerLeft H (CartesianCospan.Hom₂.id F) =
      CartesianCospan.Hom₂.id (X' := X'') (X := X) (H ≫ F) := by
  ext <;> simp only [CartesianCospan.Hom₂.whiskerLeft, CartesianCospan.Hom₂.id,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem CartesianCospan.Hom₂.id_whiskerRight {X' X X₀ : CartesianCospan C} (F : X' ⟶ X)
    (K : X ⟶ X₀) :
    CartesianCospan.Hom₂.whiskerRight (CartesianCospan.Hom₂.id F) K =
      CartesianCospan.Hom₂.id (X' := X') (X := X₀) (F ≫ K) := by
  ext <;> simp only [CartesianCospan.Hom₂.whiskerRight, CartesianCospan.Hom₂.id,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem CartesianCospan.Hom₂.whisker_exchange {X' X X₀ : CartesianCospan C} {F F' : X' ⟶ X}
    {G G' : X ⟶ X₀} (θ : CartesianCospan.Hom₂ F F') (θ' : CartesianCospan.Hom₂ G G') :
    (CartesianCospan.Hom₂.whiskerLeft F θ').comp (CartesianCospan.Hom₂.whiskerRight θ G') =
      (CartesianCospan.Hom₂.whiskerRight θ G).comp (CartesianCospan.Hom₂.whiskerLeft F' θ') := by
  ext <;>
  · simp only [CartesianCospan.Hom₂.comp, CartesianCospan.Hom₂.whiskerLeft,
      CartesianCospan.Hom₂.whiskerRight, Category.assoc, eqToHom_trans_assoc]
    rw [hoWhisker_map_comp_hoPrewhisker_map_assoc]
    simp only [eqToHom_trans, eqToHom_trans_assoc]

theorem CartesianCospan.whiskerLeft_id {X'' X' X : CartesianCospan C} (H : X'' ⟶ X')
    (F : X' ⟶ X) :
    @Eq (H ≫ F ⟶ H ≫ F) (CartesianCospan.Hom₂.whiskerLeft H (𝟙 F)) (𝟙 (H ≫ F)) := by
  apply CartesianCospan.Hom₂.ext <;>
    simp only [CartesianCospan.Hom₂.whiskerLeft, CategoryStruct.id, CartesianCospan.Hom₂.id,
      CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem CartesianCospan.whiskerLeft_comp {X'' X' X : CartesianCospan C} (H : X'' ⟶ X')
    {F G K : X' ⟶ X} (θ : F ⟶ G) (θ' : G ⟶ K) :
    @Eq (H ≫ F ⟶ H ≫ K) (CartesianCospan.Hom₂.whiskerLeft H (θ ≫ θ'))
      (CartesianCospan.Hom₂.whiskerLeft H θ ≫ CartesianCospan.Hom₂.whiskerLeft H θ') := by
  apply CartesianCospan.Hom₂.ext <;>
    simp only [CartesianCospan.Hom₂.whiskerLeft, CategoryStruct.comp, CartesianCospan.Hom₂.comp,
      Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [CategoryWithFibrations C] in
theorem hoPrewhisker_id_eq (X A : C) : hoPrewhisker (𝟙 X) A = 𝟭 _ := by
  rw [hoPrewhisker, eHomWhiskerRight_id, CategoryTheory.Functor.map_id]
  rfl

omit [CategoryWithFibrations C] in
theorem hoWhisker_id_eq (X A : C) : hoWhisker X (𝟙 A) = 𝟭 _ := by
  rw [hoWhisker, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id]
  rfl

theorem CartesianCospan.Hom.ext_arrow {X' X : CartesianCospan C} {F G : X'.Hom X}
    (ha : F.a = G.a) (hb : F.b = G.b) (he : F.e = G.e)
    (hφ : Arrow.mk F.φ = Arrow.mk G.φ) : F = G := by
  obtain ⟨a, b, e, comm, φ⟩ := F
  obtain ⟨a', b', e', comm', φ'⟩ := G
  dsimp only at ha hb he hφ
  subst ha hb he
  rw [Arrow.mk_inj] at hφ
  subst hφ
  rfl

theorem CartesianCospan.id_comp_hom {X' X : CartesianCospan C} (F : X' ⟶ X) : 𝟙 X' ≫ F = F := by
  refine CartesianCospan.Hom.ext_arrow (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) ?_
  show Arrow.mk (CartesianCospan.Hom.compφ (𝟙 X') F) = _
  simp only [CartesianCospan.Hom.compφ, CategoryStruct.id, eqToHom_map, eqToHom_trans,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact arrow_mk_functor_congr (YonedaSanity.hoPrewhisker_id_eq X'.A X.B) F.φ

theorem CartesianCospan.comp_id_hom {X' X : CartesianCospan C} (F : X' ⟶ X) : F ≫ 𝟙 X = F := by
  refine CartesianCospan.Hom.ext_arrow (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) ?_
  show Arrow.mk (CartesianCospan.Hom.compφ F (𝟙 X)) = _
  simp only [CartesianCospan.Hom.compφ, CategoryStruct.id, eqToHom_map,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom, eqToHom_trans_assoc]
  exact arrow_mk_functor_congr (YonedaSanity.hoWhisker_id_eq X'.A X.B) F.φ

theorem CartesianCospan.assoc_hom {X₀ X₁ X₂ X₃ : CartesianCospan C} (F : X₀ ⟶ X₁) (G : X₁ ⟶ X₂)
    (H : X₂ ⟶ X₃) : (F ≫ G) ≫ H = F ≫ G ≫ H := by
  refine CartesianCospan.Hom.ext_arrow (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) ?_
  show Arrow.mk (CartesianCospan.Hom.compφ (F ≫ G) H) =
    Arrow.mk (CartesianCospan.Hom.compφ F (G ≫ H))
  have h₁ := Functor.congr_hom (hoPrewhisker_comp F.a G.a X₃.B) H.φ
  have h₂ := Functor.congr_hom (hoWhisker_comp X₀.A G.b H.b) F.φ
  have h₃ := Functor.congr_hom (hoPrewhisker_comp_hoWhisker F.a H.b) G.φ
  simp only [Functor.comp_map] at h₁ h₂ h₃
  simp only [CartesianCospan.Hom.compφ, CategoryStruct.comp, Functor.map_comp, eqToHom_map,
    h₁, h₂, h₃, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    Arrow.arrow_mk_eqToHom_comp]
  simp only [← Category.assoc, Arrow.arrow_mk_comp_eqToHom]

theorem CartesianCospan.exists_category :
    ∃ I : Category (CartesianCospan C),
      I.toCategoryStruct = InfinityCosmos.CartesianCospan.categoryStruct :=
  ⟨{ InfinityCosmos.CartesianCospan.categoryStruct with
      id_comp := YonedaSanity.CartesianCospan.id_comp_hom
      comp_id := YonedaSanity.CartesianCospan.comp_id_hom
      assoc := YonedaSanity.CartesianCospan.assoc_hom }, rfl⟩

theorem CartesianCospan.id_whiskerRight {X' X X₀ : CartesianCospan C} (F : X' ⟶ X)
    (K : X ⟶ X₀) :
    @Eq (F ≫ K ⟶ F ≫ K) (CartesianCospan.Hom₂.whiskerRight (𝟙 F) K) (𝟙 (F ≫ K)) := by
  apply CartesianCospan.Hom₂.ext <;>
    simp only [CartesianCospan.Hom₂.whiskerRight, CategoryStruct.id, CartesianCospan.Hom₂.id,
      CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem CartesianCospan.comp_whiskerRight {X' X X₀ : CartesianCospan C} {F G H : X' ⟶ X}
    (θ : F ⟶ G) (θ' : G ⟶ H) (K : X ⟶ X₀) :
    @Eq (F ≫ K ⟶ H ≫ K) (CartesianCospan.Hom₂.whiskerRight (θ ≫ θ') K)
      (CartesianCospan.Hom₂.whiskerRight θ K ≫ CartesianCospan.Hom₂.whiskerRight θ' K) := by
  apply CartesianCospan.Hom₂.ext <;>
    simp only [CartesianCospan.Hom₂.whiskerRight, CategoryStruct.comp, CartesianCospan.Hom₂.comp,
      Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem CartesianPullbackSquare.isEnrichedLimit_of_isPullback [CategoryTheory.InfinityCosmos C]
    {F E A B : C} {h : F ⟶ E} {q : F ⟶ A} {p : E ⟶ B} {k : A ⟶ B} (hp : Fibration p)
    (hpb : IsPullback h q p k) : IsEnrichedLimit (PullbackCone.mk h q hpb.w) := by
  obtain ⟨c, hc⟩ := CategoryTheory.InfinityCosmos.exists_pullback (cospan p k) hp
  obtain ⟨l⟩ := hc.isLimit
  refine ⟨⟨hpb.isLimit⟩, fun x => ?_⟩
  obtain ⟨lx⟩ := hc.isLimit_eCoyoneda x
  exact ⟨lx.ofIsoLimit
    ((Cone.functoriality _ (eCoyoneda SSet x)).mapIso (hpb.isLimit.uniqueUpToIso l).symm)⟩

omit [CategoryWithFibrations C] in
theorem hoComp_eq_eComp (X Y Z : C) :
    hoComp X Y Z = (eComp Cat (C := TransportEnrichment SSet.hoFunctor C) X Y Z).toFunctor :=
  rfl

theorem CartesianPullbackSquare.isCartesianFibration_verticals (X : CartesianPullbackSquare C) :
    IsCartesianFibration X.q ∧ IsCartesianFibration X.p :=
  ⟨X.isCartesianFibration_q, X.isCartesianFibration⟩

theorem CartesianPullbackSquare.Hom.isCartesianArrow_of_twoCell {X' X : CartesianPullbackSquare C}
    (F : X'.Hom X) (P : ArrowObject X.E) (ψ : X'.F ⟶ P.obj) (h : P.twoCell ψ = Arrow.mk F.χ) :
    IsCartesianArrow X.p P ψ :=
  F.isCartesian P ψ h

theorem CartesianPullbackSquare.nonempty_hom₂_self {X' X : CartesianPullbackSquare C}
    (F : X'.Hom X) : Nonempty (CartesianPullbackSquare.Hom₂ F F) :=
  ⟨{ α := 𝟙 _, β := 𝟙 _, ε := 𝟙 _, lam := 𝟙 _
     comm_ε := by
       simp only [CategoryTheory.Functor.map_id]
       rw [InfinityCosmos.hoWhisker_obj_hoHom, InfinityCosmos.hoPrewhisker_obj_hoHom, F.comm]
     comm_φ := by
       simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
     lift_lam := by
       simp only [CategoryTheory.Functor.map_id]
       rw [InfinityCosmos.hoWhisker_obj_hoHom, InfinityCosmos.hoPrewhisker_obj_hoHom, F.comm_q]
     comm_χ := by
       simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }⟩

theorem CartesianPullbackSquare.Hom.dom_χ_lies_over {X' X : CartesianPullbackSquare C}
    (F : X'.Hom X) :
    (hoWhisker X'.F X.p).obj ((hoWhisker X'.F X.h).obj (hoHom F.ℓ)) =
      hoHom (X'.q ≫ F.a ≫ X.k) := by
  rw [InfinityCosmos.hoWhisker_obj_hoHom, InfinityCosmos.hoWhisker_obj_hoHom, Category.assoc,
    X.w, reassoc_of% F.comm_q]

theorem CartesianPullbackSquare.Hom.id_toHom (X : CartesianPullbackSquare C)
    (hX : ∀ (P : ArrowObject X.E) (ψ : X.F ⟶ P.obj),
      P.twoCell ψ = Arrow.mk (𝟙 (hoHom X.h)) → IsCartesianArrow X.p P ψ) :
    (CartesianPullbackSquare.Hom.id X hX).toHom = 𝟙 X.toCartesianCospan :=
  rfl

theorem CartesianPullbackSquare.Hom.comp_toHom {X'' X' X : CartesianPullbackSquare C}
    (F : X''.Hom X') (G : X'.Hom X)
    (hFG : ∀ (P : ArrowObject X.E) (ψ : X''.F ⟶ P.obj),
      P.twoCell ψ = Arrow.mk (CartesianPullbackSquare.Hom.compχ F G) →
        IsCartesianArrow X.p P ψ) :
    @Eq (X''.toCartesianCospan ⟶ X.toCartesianCospan)
      (CartesianPullbackSquare.Hom.comp F G hFG).toHom (F.toHom ≫ G.toHom) :=
  rfl

end Cosmos

section LaxSlice

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

theorem LaxSlice.exists_hom_of_adjunction {a b : B} {f : a ⟶ b} {u : b ⟶ a}
    (adj : Bicategory.Adjunction f u) :
    ∃ F : (⟨a, 𝟙 a⟩ : LaxSlice a) ⟶ ⟨b, u⟩, F.map = f :=
  ⟨LaxSlice.Hom.mk f adj.unit, rfl⟩

theorem LaxSlice.exists_hom₂_id_iff {a : B} {x y : LaxSlice a} (s : x.dom ⟶ y.dom)
    (σ σ' : x.hom ⟶ s ≫ y.hom) :
    (∃ θ : @Quiver.Hom (x ⟶ y) _ (LaxSlice.Hom.mk s σ) (LaxSlice.Hom.mk s σ'),
      LaxSlice.Hom₂.cell θ = 𝟙 s) ↔ σ = σ' := by
  constructor
  · rintro ⟨θ, hθ⟩
    simpa only [hθ, Bicategory.id_whiskerRight, Category.comp_id] using LaxSlice.Hom₂.w θ
  · rintro rfl
    exact ⟨𝟙 _, rfl⟩

theorem LaxSlice.comp_cell_eqToHom [Bicategory.Strict B] {a : B} {x y z : LaxSlice a}
    (s : x.dom ⟶ y.dom) (t : y.dom ⟶ z.dom) (hs : x.hom = s ≫ y.hom) (ht : y.hom = t ≫ z.hom) :
    LaxSlice.Hom.cell (CategoryStruct.comp (obj := LaxSlice a) (LaxSlice.Hom.mk s (eqToHom hs))
      (LaxSlice.Hom.mk t (eqToHom ht))) =
      eqToHom (hs.trans ((congrArg (s ≫ ·) ht).trans (Strict.assoc s t z.hom).symm)) := by
  show eqToHom hs ≫ s ◁ eqToHom ht ≫ (α_ s t z.hom).inv = _
  simp only [Strict.associator_eqToIso, eqToIso.inv, Bicategory.whiskerLeft_eqToHom, eqToHom_trans]

end LaxSlice

end YonedaSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Yoneda

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

theorem eHomEquiv_comp_cotensorComparison {U : SSet.{v}} {A X : C} (T : Cotensor U A)
    (δ : X ⟶ T.obj) :
    eHomEquiv SSet δ ≫ cotensorComparison SSet T.counit X =
      MonoidalClosed.curry ((ρ_ U).hom ≫ T.counit ≫ eHomWhiskerRight SSet δ A) := by
  rw [cotensorComparison, ← MonoidalClosed.curry_natural_left, eHomWhiskerRight,
    ← braiding_leftUnitor, Category.assoc]
  congr 1

theorem cotensor_hom_ext {U : SSet.{v}} {A X : C} (T : Cotensor U A) {δ δ' : X ⟶ T.obj}
    (h : T.counit ≫ eHomWhiskerRight SSet δ A = T.counit ≫ eHomWhiskerRight SSet δ' A) :
    δ = δ' := by
  have := T.isIso_comparison X
  apply (eHomEquiv SSet).injective
  rw [← cancel_mono (cotensorComparison SSet T.counit X), eHomEquiv_comp_cotensorComparison,
    eHomEquiv_comp_cotensorComparison, h]

theorem cotensor_exists_lift {U : SSet.{v}} {A X : C} (T : Cotensor U A)
    (c : U ⟶ sHom X A) : ∃ δ : X ⟶ T.obj, T.counit ≫ eHomWhiskerRight SSet δ A = c := by
  have := T.isIso_comparison X
  refine ⟨(eHomEquiv SSet).symm (MonoidalClosed.curry ((ρ_ U).hom ≫ c) ≫
    inv (cotensorComparison SSet T.counit X)), ?_⟩
  refine (cancel_epi (ρ_ U).hom).1 (MonoidalClosed.curry_injective ?_)
  rw [← eHomEquiv_comp_cotensorComparison, Equiv.apply_symm_apply, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

theorem isIso_of_isCotensorMap_id {U : SSet.{v}} {A : C} (T₁ T₂ : Cotensor U A)
    (g : T₁.obj ⟶ T₂.obj) (hg : IsCotensorMap (𝟙 A) T₁ T₂ g) : IsIso g := by
  have hg' : T₁.counit = T₂.counit ≫ eHomWhiskerRight SSet g A := by
    rw [← hg, eHomWhiskerLeft_id, Category.comp_id]
  obtain ⟨g', hg''⟩ := cotensor_exists_lift T₁ T₂.counit
  refine ⟨g', cotensor_hom_ext T₁ ?_, cotensor_hom_ext T₂ ?_⟩
  · rw [eHomWhiskerRight_comp, ← Category.assoc, hg'', ← hg', eHomWhiskerRight_id]
    exact (Category.comp_id _).symm
  · rw [eHomWhiskerRight_comp, ← Category.assoc, ← hg', hg'', eHomWhiskerRight_id]
    exact (Category.comp_id _).symm

theorem isEquivalence_of_isIso {Q₁ Q₂ : C} (m : Q₁ ⟶ Q₂) [IsIso m] : IsEquivalence m := by
  intro X
  refine ⟨eHomWhiskerLeft SSet X (inv m), ?_, ?_⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩

theorem isEnrichedLimit_pullbackCone_id {A B : C} (k : A ⟶ B) (w : k ≫ 𝟙 B = 𝟙 A ≫ k) :
    IsEnrichedLimit (PullbackCone.mk k (𝟙 A) w) where
  isLimit := ⟨(IsPullback.of_vert_isIso ⟨w⟩).isLimit⟩
  isLimit_eCoyoneda X := ⟨(isLimitMapConePullbackConeEquiv _ w).symm
    (IsPullback.of_vert_isIso ⟨by rw [← Functor.map_comp, w, Functor.map_comp]⟩).isLimit⟩

theorem hoWhisker_id (X A : C) : hoWhisker X (𝟙 A) = 𝟭 _ := by
  rw [hoWhisker, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id]
  rfl

theorem hoPrewhisker_id (X A : C) : hoPrewhisker (𝟙 X) A = 𝟭 _ := by
  rw [hoPrewhisker, eHomWhiskerRight_id, CategoryTheory.Functor.map_id]
  rfl

variable [CategoryWithFibrations C]
  (hfib : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso f → Fibration f)
include hfib

theorem isCartesianArrow_id {E X : C} (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCartesianArrow (𝟙 E) P ψ := by
  refine ⟨hfib _ inferInstance, fun D Q₁ Q₂ u₁ v₁ u₂ v₂ m h₁ h₂ hu hv => ?_⟩
  have : IsIso D.q := isIso_of_isCotensorMap_id _ _ _ D.hq
  have : IsIso D.t := isIso_of_isCotensorMap_id _ _ _ D.ht
  have : IsIso D.b := D.isPullback.isIso_snd_of_isIso
  have hℓ : D.ℓ = D.t ≫ inv D.b := by rw [← D.ℓ_b, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]
  have : IsIso D.ℓ := by rw [hℓ]; infer_instance
  have h₁' : IsPullback u₁ (v₁ ≫ D.ℓ) ψ (D.a ≫ D.e) :=
    h₁.of_iso (Iso.refl _) (Iso.refl _) (asIso D.ℓ) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← D.ℓ_a])
  have hm : m = (h₁'.isoIsPullback _ _ h₂).hom :=
    h₂.hom_ext (by rw [hu, IsPullback.isoIsPullback_hom_fst])
      (by rw [hv, IsPullback.isoIsPullback_hom_snd])
  have : IsIso m := by rw [hm]; infer_instance
  exact ⟨hfib m inferInstance, isEquivalence_of_isIso m⟩

theorem isCartesianFibration_id (E : C) : IsCartesianFibration (𝟙 E) := by
  refine ⟨hfib _ inferInstance, fun R X β => ?_⟩
  have : IsIso R.arrMap := isIso_of_isCotensorMap_id _ _ _ R.isCotensorMap
  have hφ : R.φ ≫ R.arrB.cod = R.q₁ ≫ 𝟙 E :=
    YonedaSanity.eq_of_eHomWhiskerLeft_eq
      (YonedaSanity.isComma_whisker_legs R.isRightRepresentation R.obj).1
  refine ⟨β ≫ R.φ ≫ inv R.arrMap, isCartesianArrow_id hfib _ _, by simp, ?_⟩
  have hc : R.arrE.cod = R.arrMap ≫ R.arrB.cod := by rw [← R.cod_comm, Category.comp_id]
  rw [hc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hφ, Category.comp_id]

end General

section Quasicategories

instance joyalFibrationsInst : CategoryWithFibrations SSet.{0} := ⟨SSet.joyalFibrations⟩

theorem fibration_of_isIso ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y) (_ : IsIso f) : Fibration f :=
  ⟨fun _ _ _ _ => inferInstance⟩

noncomputable def vert (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.δ (1 - i))

noncomputable def edge01 : (sHom (Δ[0] : SSet.{0}) Δ[1]) _⦋1⦌ where
  app _ g := ↾fun _ => (Δ[1] : SSet.{0}).map g (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  naturality f g := by
    ext
    exact Functor.map_comp_apply (Δ[1] : SSet.{0}) g f _

theorem map_edge01 (i : Fin 2) :
    (sHom (Δ[0] : SSet.{0}) Δ[1]).map (SimplexCategory.δ (1 - i)).op edge01 =
      homEquiv' _ _ (vert i) := by
  apply Functor.functorHom_ext
  intro Y g
  ext x
  change (Δ[1] : SSet.{0}).map ((SimplexCategory.δ (1 - i)).op ≫ g)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (vert i).app Y x
  rw [SSet.stdSimplex.map_objEquiv_symm, ← SSet.stdSimplex.objEquiv.symm_apply_apply x, vert,
    ← SSet.stdSimplex.objEquiv_symm_comp]
  congr 1
  change g.unop ≫ SimplexCategory.δ (1 - i) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  congr 1
  ext j
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

noncomputable def hoEdge : hoHom (vert 0) ⟶ hoHom (vert 1) :=
  SSet.Truncated.HomotopyCategory.homMk
    (V := (SSet.truncation 2).obj (sHom (Δ[0] : SSet.{0}) Δ[1]))
    ⟨edge01, map_edge01 0, map_edge01 1⟩

theorem isCartesianFibration_id_Δ1 : IsCartesianFibration (𝟙 (Δ[1] : SSet.{0})) :=
  isCartesianFibration_id fibration_of_isIso _

theorem isCartesianFibration_id_Δ0 : IsCartesianFibration (𝟙 (Δ[0] : SSet.{0})) :=
  isCartesianFibration_id fibration_of_isIso _

noncomputable def ptCospan : CartesianCospan SSet.{0} where
  A := Δ[0]
  B := Δ[0]
  E := Δ[0]
  k := 𝟙 _
  p := 𝟙 _
  isCartesianFibration := isCartesianFibration_id_Δ0

noncomputable def vertexCospan : CartesianCospan SSet.{0} where
  A := Δ[0]
  B := Δ[1]
  E := Δ[1]
  k := vert 0
  p := 𝟙 _
  isCartesianFibration := isCartesianFibration_id_Δ1

theorem hoWhisker_vert0 :
    (hoWhisker (Δ[0] : SSet.{0}) (vert 0)).obj (hoHom (𝟙 _)) = hoHom (vert 0) := by
  rw [YonedaSanity.hoWhisker_obj_hoHom, Category.id_comp]

theorem hoPrewhisker_vert (i : Fin 2) :
    (hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[1]).obj (hoHom (vert i)) = hoHom (vert i) := by
  rw [YonedaSanity.hoPrewhisker_obj_hoHom, Category.id_comp]

noncomputable def vertexCospanHom₀ : ptCospan.Hom vertexCospan where
  a := 𝟙 _
  b := vert 0
  e := vert 0
  comm := rfl
  φ := eqToHom (hoWhisker_vert0.trans (hoPrewhisker_vert 0).symm)

noncomputable def edgeCospanHom : ptCospan.Hom vertexCospan where
  a := 𝟙 _
  b := vert 1
  e := vert 1
  comm := rfl
  φ := eqToHom hoWhisker_vert0 ≫ hoEdge ≫ eqToHom (hoPrewhisker_vert 1).symm

noncomputable def edgeCospanHom₂ : CartesianCospan.Hom₂ vertexCospanHom₀ edgeCospanHom where
  α := 𝟙 _
  β := hoEdge
  ε := hoEdge
  comm_ε := by
    change Arrow.mk ((hoWhisker (Δ[0] : SSet.{0}) (𝟙 Δ[1])).map hoEdge) =
      Arrow.mk ((hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[1]).map hoEdge)
    rw [hoWhisker_id, hoPrewhisker_id]
  comm_φ := by
    change (hoWhisker (Δ[0] : SSet.{0}) (vert 0)).map (𝟙 _) ≫
        (eqToHom hoWhisker_vert0 ≫ hoEdge ≫ eqToHom (hoPrewhisker_vert 1).symm) =
      eqToHom (hoWhisker_vert0.trans (hoPrewhisker_vert 0).symm) ≫
        (hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[1]).map hoEdge
    rw [CategoryTheory.Functor.map_id, Category.id_comp,
      CategoryTheory.Functor.congr_hom (hoPrewhisker_id _ _) hoEdge]
    simp

section Comma

open Functor

theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Cotensor

variable (K Y : SSet.{v})

def cotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

theorem cotensorComparison_apply (X : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d f a).app e g x) =
      (φ.app e (f ≫ g) x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
theorem cotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

theorem isIso_cotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

variable {E B : SSet.{v}} (p : E ⟶ B)

noncomputable abbrev commaObj : SSet.{v} :=
  pullback (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
    (p ⊗ₘ 𝟙 B)

theorem isPullback_comma :
    IsPullback (pullback.fst _ _ : commaObj p ⟶ _)
      (lift (pullback.snd _ _ ≫ fst E B) (pullback.snd _ _ ≫ snd E B))
      (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
      (p ⊗ₘ 𝟙 B) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

theorem ihom_map_lift_comp_prodComparison (X : SSet.{v}) {Z A₁ A₂ : SSet.{v}} (f : Z ⟶ A₁)
    (g : Z ⟶ A₂) :
    (ihom X).map (lift f g) ≫ prodComparison (ihom X) A₁ A₂ =
      lift ((ihom X).map f) ((ihom X).map g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      lift_snd, lift_snd]

end Comma

noncomputable def sliceOverVertexOne : RepresentedComma (vert 1) where
  arr := cotensor Δ[1] Δ[1]
  obj := commaObj (vert 1)
  φ := pullback.fst _ _
  leg := pullback.snd _ _ ≫ fst _ _
  proj := pullback.snd _ _ ≫ snd _ _
  isRightRepresentation X := by
    have h := (isPullback_comma (vert 1)).map (ihom X)
    refine h.of_iso (Iso.refl _) (Iso.refl _) (prodComparisonIso (ihom X) _ _)
      (prodComparisonIso (ihom X) _ _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact prodComparison_natural (ihom X) (vert 1) (𝟙 _)

noncomputable def vertexSquare : CartesianPullbackSquare SSet.{0} where
  toCartesianCospan := vertexCospan
  F := Δ[0]
  h := vert 0
  q := 𝟙 _
  w := (Category.comp_id _).trans (Category.id_comp _).symm
  isPullback := isEnrichedLimit_pullbackCone_id _ _
  isCartesianFibration_q := isCartesianFibration_id_Δ0

noncomputable def ptSquare : CartesianPullbackSquare SSet.{0} where
  toCartesianCospan := ptCospan
  F := Δ[0]
  h := 𝟙 _
  q := 𝟙 _
  w := rfl
  isPullback := isEnrichedLimit_pullbackCone_id _ _
  isCartesianFibration_q := isCartesianFibration_id_Δ0

noncomputable def vertexSquareHom₀ : ptSquare.Hom vertexSquare where
  toHom := vertexCospanHom₀
  ℓ := 𝟙 _
  comm_q := rfl
  χ := vertexCospanHom₀.φ
  isLift := by
    change Arrow.mk ((hoWhisker (Δ[0] : SSet.{0}) (𝟙 Δ[1])).map vertexCospanHom₀.φ) =
      Arrow.mk ((hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[1]).map vertexCospanHom₀.φ)
    rw [hoWhisker_id, hoPrewhisker_id]
  isCartesian _ _ _ := isCartesianArrow_id fibration_of_isIso _ _

noncomputable def edgeSquareHom : ptSquare.Hom vertexSquare where
  toHom := edgeCospanHom
  ℓ := 𝟙 _
  comm_q := rfl
  χ := edgeCospanHom.φ
  isLift := by
    change Arrow.mk ((hoWhisker (Δ[0] : SSet.{0}) (𝟙 Δ[1])).map edgeCospanHom.φ) =
      Arrow.mk ((hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[1]).map edgeCospanHom.φ)
    rw [hoWhisker_id, hoPrewhisker_id]
  isCartesian _ _ _ := isCartesianArrow_id fibration_of_isIso _ _

noncomputable def edgeSquareHom₂ :
    CartesianPullbackSquare.Hom₂ vertexSquareHom₀ edgeSquareHom where
  toHom₂ := edgeCospanHom₂
  lam := 𝟙 _
  lift_lam := by
    change Arrow.mk ((hoWhisker (Δ[0] : SSet.{0}) (𝟙 Δ[0])).map (𝟙 (hoHom (𝟙 Δ[0])))) =
      Arrow.mk ((hoPrewhisker (𝟙 (Δ[0] : SSet.{0})) Δ[0]).map (𝟙 (hoHom (𝟙 Δ[0]))))
    rw [hoWhisker_id, hoPrewhisker_id]
  comm_χ := edgeCospanHom₂.comm_φ

end Quasicategories

section LaxSlice

open Bicategory

abbrev walkingArrow : Cat.{0, 0} := Cat.of (Fin 2)

def constAt (i : Fin 2) : walkingArrow ⟶ walkingArrow :=
  ((Functor.const (Fin 2)).obj i).toCatHom

def leCell {X : Cat.{0, 0}} (F G : X ⟶ walkingArrow)
    (h : ∀ x, @LE.le (Fin 2) _ (F.toFunctor.obj x) (G.toFunctor.obj x)) : F ⟶ G :=
  NatTrans.toCatHom₂ { app x := homOfLE (h x) }

theorem cell_ext {X : Cat.{0, 0}} {F G : X ⟶ walkingArrow} (η θ : F ⟶ G) : η = θ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun x =>
    @Subsingleton.elim (@Quiver.Hom (Fin 2) _ (F.toFunctor.obj x) (G.toFunctor.obj x)) _ _ _))

def zeroObj : LaxSlice walkingArrow := ⟨walkingArrow, constAt 0⟩

def idObj : LaxSlice walkingArrow := ⟨walkingArrow, 𝟙 _⟩

def zeroHom : LaxSlice.Hom zeroObj idObj := ⟨constAt 0, leCell _ _ fun _ => le_rfl⟩

def oneHom : LaxSlice.Hom zeroObj idObj := ⟨constAt 1, leCell _ _ fun _ => Fin.zero_le _⟩

def zeroOneHom₂ : LaxSlice.Hom₂ zeroHom oneHom :=
  ⟨leCell _ _ fun _ => Fin.zero_le _, cell_ext _ _⟩

end LaxSlice

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Yoneda
