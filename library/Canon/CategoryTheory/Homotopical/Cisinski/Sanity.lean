import Canon.CategoryTheory.Homotopical.Cisinski
import Canon.Lemmas.ComplementaryLemmas.ExactCylinder
import Canon.Lemmas.ComplementaryLemmas.KanCylinder
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe v u

namespace CategoryTheory.HomotopicalStructure

open Limits ComplementaryLemmas MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] (H : HomotopicalStructure C)

/-- The projection splits the end `∂₀`. -/
@[reassoc]
theorem ι₀_app_σ_app (X : C) : H.ι₀.app X ≫ H.σ.app X = 𝟙 X :=
  NatTrans.congr_app H.ι₀_σ X

/-- The projection splits the end `∂₁`. -/
@[reassoc]
theorem ι₁_app_σ_app (X : C) : H.ι₁.app X ≫ H.σ.app X = 𝟙 X :=
  NatTrans.congr_app H.ι₁_σ X

variable {H} {K W : C}

/-- Elementary homotopy is reflexive. -/
theorem ElementaryHomotopic.refl (f : K ⟶ W) : H.ElementaryHomotopic f f :=
  ⟨H.σ.app K ≫ f, ι₀_app_σ_app_assoc _ _ f, ι₁_app_σ_app_assoc _ _ f⟩

/-- Two maps that are homotopic to a third one into a fibrant object are homotopic to one
another. -/
theorem ElementaryHomotopic.euclidean (hW : H.IsFibrant W) {f g k : K ⟶ W}
    (hg : H.ElementaryHomotopic f g) (hk : H.ElementaryHomotopic f k) :
    H.ElementaryHomotopic g k := by
  obtain ⟨a, ha₀, ha₁⟩ := hg
  obtain ⟨b, hb₀, hb₁⟩ := hk
  have := H.hasColimits
  have := H.isAnodyneClass
  have := H.preservesColimits
  have := H.mono_ends K
  let d : K ⨿ K ⟶ H.cyl.obj K := coprod.desc (H.ι₀.app K) (H.ι₁.app K)
  let hc := isColimitOfHasBinaryCoproductOfPreservesColimit H.cyl K K
  obtain ⟨x, hl, hr⟩ : ∃ x : H.cyl.obj (K ⨿ K) ⟶ W,
      H.cyl.map coprod.inl ≫ x = a ∧ H.cyl.map coprod.inr ≫ x = b :=
    ⟨(BinaryCofan.IsColimit.desc' hc a b).1, (BinaryCofan.IsColimit.desc' hc a b).2⟩
  have hx : H.ι₀.app (K ⨿ K) ≫ x = d ≫ H.σ.app K ≫ f := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc_assoc, ι₀_app_σ_app_assoc, ← ha₀, ← hl]
      exact H.ι₀.naturality_assoc coprod.inl x
    · rw [coprod.inr_desc_assoc, ι₁_app_σ_app_assoc, ← hb₀, ← hr]
      exact H.ι₀.naturality_assoc coprod.inr x
  obtain ⟨G, hG⟩ := hW (endUnion H.ι₀ d) (IsAnodyneClass.endUnion₀ (i₁ := H.ι₁) d ‹_›)
    (pushout.desc x (H.σ.app K ≫ f) hx)
  have hG' : H.cyl.map d ≫ G = x := by
    exact (pushout.inl_desc_assoc _ _ _ G).symm.trans
      ((pushout.inl _ _ ≫= hG).trans (pushout.inl_desc _ _ _))
  refine ⟨H.ι₁.app _ ≫ G, ?_, ?_⟩
  · have e := H.ι₁.naturality_assoc (H.ι₀.app K) G
    refine e.trans ?_
    rw [← ha₁, ← hl, ← hG', ← H.cyl.map_comp_assoc, coprod.inl_desc]
    rfl
  · have e := H.ι₁.naturality_assoc (H.ι₁.app K) G
    refine e.trans ?_
    rw [← hb₁, ← hr, ← hG', ← H.cyl.map_comp_assoc, coprod.inr_desc]
    rfl

/-- Elementary homotopy of maps into a fibrant object is an equivalence relation. -/
theorem elementaryHomotopic_equivalence (hW : H.IsFibrant W) :
    _root_.Equivalence (H.ElementaryHomotopic (K := K) (X := W)) where
  refl := .refl
  symm h := h.euclidean hW (.refl _)
  trans h h' := (h.euclidean hW (.refl _)).euclidean hW h'

/-- An anodyne extension is a weak equivalence. -/
theorem isWeakEquivalence_of_anodyne {L : C} {j : K ⟶ L} (hj : H.anodyne j) :
    H.IsWeakEquivalence j := by
  intro W hW
  have := H.hasColimits
  have := H.isAnodyneClass
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨h, h₀, h₁⟩ := (elementaryHomotopic_equivalence hW).eqvGen_iff.1 (Quot.eqvGen_exact h)
    obtain ⟨G, hG⟩ := hW _ (IsAnodyneClass.boundaryUnion (i₀ := H.ι₀) (i₁ := H.ι₁) j hj)
      (pushout.desc h (coprod.desc a b) (by
        refine coprod.hom_ext ?_ ?_
        · rw [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc, h₀]
        · rw [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, h₁]))
    have e : (coprod.desc (H.ι₀.app L) (H.ι₁.app L) : L ⨿ L ⟶ _) ≫ G = coprod.desc a b :=
      (pushout.inr_desc_assoc _ _ _ G).symm.trans
        ((pushout.inr _ _ ≫= hG).trans (pushout.inr_desc _ _ _))
    exact Quot.sound ⟨G, (coprod.inl_desc_assoc _ _ G).symm.trans ((coprod.inl ≫= e).trans
      (coprod.inl_desc _ _)), (coprod.inr_desc_assoc _ _ G).symm.trans ((coprod.inr ≫= e).trans
      (coprod.inr_desc _ _))⟩
  · rintro ⟨x⟩
    obtain ⟨y, rfl⟩ := hW j hj x
    exact ⟨Quot.mk _ y, rfl⟩

end General

section Presheaf

variable {A : Type v} [SmallCategory A]

/-- For presheaves the ends of a homotopical structure have disjoint images. -/
theorem ends_ne (H : HomotopicalStructure (Aᵒᵖ ⥤ Type (max v u))) (X : Aᵒᵖ ⥤ Type (max v u))
    (a : Aᵒᵖ) (x y : X.obj a) : (H.ι₀.app X).app a x ≠ (H.ι₁.app X).app a y := by
  intro h
  have := H.hasColimits
  have := H.mono_ends X
  have hi : Function.Injective ((coprod.desc (H.ι₀.app X) (H.ι₁.app X)).app a) :=
    (mono_iff_injective _).1 inferInstance
  have e : (coprod.inl : X ⟶ X ⨿ X).app a x = (coprod.inr : X ⟶ X ⨿ X).app a y :=
    hi ((congrArg (fun f : X ⟶ _ => f.app a x) (coprod.inl_desc _ _)).trans
      (h.trans (congrArg (fun f : X ⟶ _ => f.app a y) (coprod.inr_desc _ _)).symm))
  let t (c : Bool) : X ⟶ (Functor.const _).obj (ULift Bool) := { app _ := ↾fun _ => ⟨c⟩ }
  have e' := congrArg ((coprod.desc (t true) (t false)).app a) e
  exact Bool.noConfusion (congrArg ULift.down
    ((congrArg (fun f : X ⟶ _ => f.app a x) (coprod.inl_desc (t true) (t false))).symm.trans
      (e'.trans (congrArg (fun f : X ⟶ _ => f.app a y) (coprod.inr_desc (t true) (t false))))))

/-- For presheaves a homotopical structure is an exact cylinder with a class of anodyne extensions:
the ends are then disjoint, and anodyne extensions are a saturated class of monomorphisms. -/
def ofPresheaf {I : (Aᵒᵖ ⥤ Type (max v u)) ⥤ Aᵒᵖ ⥤ Type (max v u)} {i₀ i₁ : 𝟭 _ ⟶ I} {s : I ⟶ 𝟭 _}
    (h₀ : i₀ ≫ s = 𝟙 _) (h₁ : i₁ ≫ s = 𝟙 _) (hm : ∀ X, Mono (coprod.desc (i₀.app X) (i₁.app X)))
    (hc : PreservesColimits I) (hI : ∀ {K L} (j : K ⟶ L), Mono j → Mono (I.map j))
    {An : MorphismProperty (Aᵒᵖ ⥤ Type (max v u))} (hAn : IsAnodyneClass i₀ i₁ An) :
    HomotopicalStructure (Aᵒᵖ ⥤ Type (max v u)) where
  cyl := I
  ι₀ := i₀
  ι₁ := i₁
  σ := s
  ι₀_σ := h₀
  ι₁_σ := h₁
  map_mono := hI
  disjoint a b h _ := disjoint_of_mono_ends a b h
  anodyne := An
  anodyne_le := by
    obtain ⟨Λ, -, hΛ, rfl⟩ := hAn.exists_generators
    exact llp_rlp_le_monomorphisms hΛ
  llp_rlp := by
    obtain ⟨Λ, -, -, rfl⟩ := hAn.exists_generators
    exact MorphismProperty.llp_rlp_llp _

end Presheaf

section Discrete

/-- The cylinder `X × {0, 1}` on types. -/
abbrev boolCyl : Type u ⥤ Type u where
  obj X := X × Bool
  map f := ↾fun p => (f p.1, p.2)

/-- The cylinder `X × {0, 1}` preserves colimits. -/
lemma preservesColimits_boolCyl : PreservesColimits boolCyl.{u} :=
  preservesColimits_of_natIso (F := tensorRight (ULift.{u} Bool))
    (NatIso.ofComponents fun X =>
      { hom := ↾fun p : X × ULift.{u} Bool => (p.1, p.2.down), inv := ↾fun p => (p.1, ⟨p.2⟩) })

/-- A map out of a pushout of types is injective if its two parts are, and if they meet only in the
common part. -/
theorem mono_pushout_desc {X Y Z T : Type u} {f : X ⟶ Y} {g : X ⟶ Z} {a : Y ⟶ T} {b : Z ⟶ T}
    (h : f ≫ a = g ≫ b) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ y z, a y = b z → ∃ x, f x = y ∧ g x = z) : Mono (pushout.desc a b h) := by
  have hl (y) : pushout.desc a b h (pushout.inl f g y) = a y :=
    ConcreteCategory.congr_hom (pushout.inl_desc a b h) y
  have hr (z) : pushout.desc a b h (pushout.inr f g z) = b z :=
    ConcreteCategory.congr_hom (pushout.inr_desc a b h) z
  have hs (w : ↑(pushout f g)) : (∃ y, w = pushout.inl f g y) ∨ ∃ z, w = pushout.inr f g z := by
    obtain ⟨_ | _ | _, y, hy⟩ := Types.jointly_surjective' w
    · exact .inl ⟨f y, hy.symm.trans (ConcreteCategory.congr_hom
        (colimit.w (span f g) WalkingSpan.Hom.fst).symm y)⟩
    · exact .inl ⟨y, hy.symm⟩
    · exact .inr ⟨y, hy.symm⟩
  have hc (x) : pushout.inl f g (f x) = pushout.inr f g (g x) :=
    ConcreteCategory.congr_hom (pushout.condition (f := f) (g := g)) x
  refine (mono_iff_injective _).2 fun v w hvw => ?_
  obtain ⟨y, rfl⟩ | ⟨z, rfl⟩ := hs v <;> obtain ⟨y', rfl⟩ | ⟨z', rfl⟩ := hs w
  · rw [hl, hl] at hvw
    rw [ha hvw]
  · rw [hl, hr] at hvw
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hvw
    exact hc x
  · rw [hl, hr] at hvw
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hvw.symm
    exact (hc x).symm
  · rw [hr, hr] at hvw
    rw [hb hvw]

/-- The injective maps whose source is nonempty if their target is. -/
def nonemptyMono : MorphismProperty (Type u) := fun K L f =>
  Function.Injective f ∧ (Nonempty L → Nonempty K)

/-- The inclusion of a point in two points. -/
abbrev pointIncl : MorphismProperty (Type u) :=
  MorphismProperty.ofHoms fun _ : Unit => (↾fun _ => ⟨false⟩ : PUnit.{u + 1} ⟶ ULift.{u} Bool)

/-- The inclusion of a point in two points generates the injective maps whose source is nonempty if
their target is. -/
theorem llp_rlp_pointIncl : pointIncl.{u}.rlp.llp = nonemptyMono := by
  ext K L f
  constructor
  · intro hf
    refine ⟨fun a b hab => ?_, fun ⟨l⟩ => ?_⟩
    · have hp : pointIncl.rlp (↾fun _ => .unit : K ⟶ PUnit) := by
        rintro _ _ _ ⟨⟨⟩⟩
        exact ⟨fun {t _} _ => ⟨⟨{ l := ↾fun _ => t .unit }⟩⟩⟩
      have := hf _ hp
      have sq : CommSq (𝟙 K) f (↾fun _ => .unit : K ⟶ PUnit) (↾fun _ => .unit) := ⟨rfl⟩
      exact (ConcreteCategory.congr_hom sq.fac_left a).symm.trans
        ((congrArg sq.lift hab).trans (ConcreteCategory.congr_hom sq.fac_left b))
    · by_contra hK
      rw [not_nonempty_iff] at hK
      have hp : pointIncl.rlp f := by
        rintro _ _ _ ⟨⟨⟩⟩
        exact ⟨fun {t _} _ => (hK.false (t .unit)).elim⟩
      have := hf _ hp
      have sq : CommSq (𝟙 K) f f (𝟙 L) := ⟨rfl⟩
      exact hK.false (sq.lift l)
  · rintro ⟨hf, hne⟩ X Y p hp
    refine ⟨fun {t b} sq => ?_⟩
    have key (l : L) : ∃ x, p x = b l ∧ ∀ k, f k = l → x = t k := by
      by_cases hl : ∃ k, f k = l
      · obtain ⟨k, rfl⟩ := hl
        exact ⟨t k, ConcreteCategory.congr_hom sq.w k, fun k' h => by rw [hf h]⟩
      · obtain ⟨k⟩ := hne ⟨l⟩
        have := hp _ ⟨()⟩
        have sq' : CommSq (↾fun _ => t k : PUnit.{u + 1} ⟶ X) (↾fun _ => ⟨false⟩) p
            (↾fun c : ULift.{u} Bool => cond c.down (b l) (p (t k))) := ⟨rfl⟩
        exact ⟨sq'.lift ⟨true⟩, ConcreteCategory.congr_hom sq'.fac_right ⟨true⟩,
          fun k' h => (hl ⟨k', h⟩).elim⟩
    choose g hg hg' using key
    exact ⟨⟨{ l := ↾g, fac_left := by ext k; exact hg' _ k rfl
              fac_right := by ext l; exact hg l }⟩⟩

/-- The end `c` of the cylinder `X × {0, 1}`. -/
abbrev discreteEnd (c : Bool) : 𝟭 (Type u) ⟶ boolCyl where
  app X := ↾fun x => (x, c)

/-- The projection of the cylinder `X × {0, 1}`. -/
abbrev discreteProjection : boolCyl ⟶ 𝟭 (Type u) where
  app _ := ↾fun p => p.1

/-- The cylinder `X × {0, 1}` preserves injective maps. -/
theorem boolCyl_map_injective {K L : Type u} {j : K ⟶ L} (hj : Function.Injective j) :
    Function.Injective (boolCyl.map j) := by
  rintro ⟨a, c₁⟩ ⟨b, c₂⟩ h
  obtain ⟨h₁, h₂⟩ := _root_.Prod.mk.inj (h : (j a, c₁) = (j b, c₂))
  exact _root_.Prod.ext (hj h₁) h₂

instance {K L : Type u} (j : K ⟶ L) [Mono j] : Mono (boolCyl.map j) :=
  (mono_iff_injective _).2 (boolCyl_map_injective ((mono_iff_injective _).1 inferInstance))

/-- The map `{0, 1} × K ∪ {ε} × L ⟶ {0, 1} × L` of an injective map `K ⟶ L`. -/
theorem nonemptyMono_endUnion (c : Bool) {K L : Type u} (j : K ⟶ L) [Mono j] :
    nonemptyMono (endUnion (discreteEnd c) j) := by
  have hj : Function.Injective j := (mono_iff_injective _).1 inferInstance
  refine ⟨(mono_iff_injective _).1 (mono_pushout_desc _ (boolCyl_map_injective hj) ?_ ?_),
    fun ⟨l, _⟩ => ⟨pushout.inr ((discreteEnd c).app K) j l⟩⟩
  · exact fun a b h => (_root_.Prod.mk.inj (h : (a, _) = (b, _))).1
  · rintro ⟨k, c'⟩ l h
    obtain ⟨h₁, rfl⟩ := _root_.Prod.mk.inj (h : (j k, c') = (l, _))
    exact ⟨k, rfl, h₁⟩

/-- An element of a coproduct of types lies in one of the two parts. -/
theorem exists_coprod {X Y : Type u} (z : ↑(X ⨿ Y)) :
    (∃ x, (coprod.inl : X ⟶ X ⨿ Y) x = z) ∨ ∃ y, (coprod.inr : Y ⟶ X ⨿ Y) y = z := by
  obtain ⟨⟨_ | _⟩, y, hy⟩ := Types.jointly_surjective' z
  · exact .inl ⟨y, hy⟩
  · exact .inr ⟨y, hy⟩

/-- The map `X ⨿ X ⟶ X × {0, 1}`. -/
noncomputable abbrev discreteEnds (X : Type u) : X ⨿ X ⟶ boolCyl.obj X :=
  coprod.desc ((discreteEnd false).app X) ((discreteEnd true).app X)

/-- The value of `X ⨿ X ⟶ X × {0, 1}` on the first part. -/
theorem ends_inl {X : Type u} (x : X) :
    discreteEnds X ((coprod.inl : X ⟶ X ⨿ X) x) = (x, false) :=
  ConcreteCategory.congr_hom
    (coprod.inl_desc ((discreteEnd false).app X) ((discreteEnd true).app X)) x

/-- The value of `X ⨿ X ⟶ X × {0, 1}` on the second part. -/
theorem ends_inr {X : Type u} (x : X) :
    discreteEnds X ((coprod.inr : X ⟶ X ⨿ X) x) = (x, true) :=
  ConcreteCategory.congr_hom
    (coprod.inr_desc ((discreteEnd false).app X) ((discreteEnd true).app X)) x

/-- `X ⨿ X ⟶ X × {0, 1}` is bijective. -/
theorem bijective_ends (X : Type u) : Function.Bijective (discreteEnds X) := by
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_coprod a <;> obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := exists_coprod b
    · rw [(_root_.Prod.mk.inj ((ends_inl a).symm.trans (h.trans (ends_inl b)))).1]
    · exact Bool.noConfusion (_root_.Prod.mk.inj ((ends_inl a).symm.trans (h.trans (ends_inr b)))).2
    · exact Bool.noConfusion (_root_.Prod.mk.inj ((ends_inr a).symm.trans (h.trans (ends_inl b)))).2
    · rw [(_root_.Prod.mk.inj ((ends_inr a).symm.trans (h.trans (ends_inr b)))).1]
  · rintro ⟨x, _ | _⟩
    · exact ⟨_, ends_inl x⟩
    · exact ⟨_, ends_inr x⟩

/-- The map `X ⨿ X ⟶ X × {0, 1}` is natural. -/
theorem discreteEnds_naturality {K L : Type u} (j : K ⟶ L) :
    discreteEnds K ≫ boolCyl.map j = coprod.map j j ≫ discreteEnds L := by
  rw [coprod.desc_comp, coprod.map_desc]
  rfl

/-- The map `{0, 1} × K ∪ {0, 1} × L ⟶ {0, 1} × L` of an injective map `K ⟶ L` whose source is
nonempty if its target is. -/
theorem nonemptyMono_boundaryUnion {K L : Type u} (j : K ⟶ L) (hj : nonemptyMono j) :
    nonemptyMono (boundaryUnion (discreteEnd false) (discreteEnd true) j) := by
  refine ⟨(mono_iff_injective _).1 (mono_pushout_desc _ (boolCyl_map_injective hj.1)
    (bijective_ends L).1 fun y z h => ?_), fun ⟨l, _⟩ =>
    ⟨pushout.inr (discreteEnds K) (coprod.map j j) ((coprod.inl : L ⟶ L ⨿ L) l)⟩⟩
  obtain ⟨x, rfl⟩ := (bijective_ends K).2 y
  exact ⟨x, rfl, (bijective_ends L).1
    ((ConcreteCategory.congr_hom (discreteEnds_naturality j) x).symm.trans h)⟩

/-- The injective maps whose source is nonempty if their target is are a class of anodyne extensions
for the cylinder `X × {0, 1}`. -/
theorem isAnodyneClass_nonemptyMono :
    IsAnodyneClass (discreteEnd.{u} false) (discreteEnd true) nonemptyMono where
  exists_generators := ⟨_, MorphismProperty.isSmall_ofHoms _, by
    rintro _ _ _ ⟨⟨⟩⟩
    exact (mono_iff_injective _).2 fun _ _ _ => rfl, llp_rlp_pointIncl⟩
  endUnion₀ j _ := nonemptyMono_endUnion false j
  endUnion₁ j _ := nonemptyMono_endUnion true j
  boundaryUnion j hj := nonemptyMono_boundaryUnion j hj

/-- Types, the presheaves on a point, with the cylinder `X ↦ X × {0, 1}`. The anodyne extensions are
the injective maps whose source is nonempty if their target is. -/
def discreteCyl : HomotopicalStructure (Type u) where
  cyl := boolCyl
  ι₀ := discreteEnd false
  ι₁ := discreteEnd true
  σ := discreteProjection
  ι₀_σ := rfl
  ι₁_σ := rfl
  preservesColimits := preservesColimits_boolCyl
  map_mono j _ := inferInstanceAs (Mono (boolCyl.map j))
  mono_ends X := (mono_iff_injective _).2 (bijective_ends X).1
  disjoint a b h _ g g' := ConcreteCategory.hom_ext _ _ fun z =>
    absurd (congrArg _root_.Prod.snd (ConcreteCategory.congr_hom h z) : false = true)
      Bool.false_ne_true
  anodyne := nonemptyMono
  anodyne_le _ _ _ h := (mono_iff_injective _).2 h.1
  llp_rlp := by rw [← llp_rlp_pointIncl]; exact MorphismProperty.llp_rlp_llp _
  isAnodyneClass := isAnodyneClass_nonemptyMono

/-- Every type is fibrant for the discrete cylinder. -/
lemma discreteCyl_isFibrant (W : Type u) : discreteCyl.{u}.IsFibrant W := by
  intro K L j hj x
  by_cases hL : Nonempty L
  · obtain ⟨k⟩ := hj.2 hL
    exact ⟨↾Function.extend j x fun _ => x k,
      ConcreteCategory.hom_ext _ _ fun k' =>
        show Function.extend j x (fun _ => x k) (j k') = x k' from hj.1.extend_apply _ _ _⟩
  · exact ⟨↾fun l => (hL ⟨l⟩).elim, ConcreteCategory.hom_ext _ _ fun k => (hL ⟨j k⟩).elim⟩

/-- For the cylinder `X × {0, 1}` every two maps are homotopic, so the fold map `{0, 1} ⟶ ∗` is a
weak equivalence although it is not a bijection on hom-sets. -/
theorem fold_isWeakEquivalence :
    discreteCyl.{u}.IsWeakEquivalence (TypeCat.ofHom fun _ : ULift.{u} Bool => PUnit.unit) := by
  intro W _
  constructor
  · rintro ⟨c⟩ ⟨c'⟩ _
    exact Quot.sound ⟨TypeCat.ofHom fun p => cond p.2 (c' p.1) (c p.1),
      ConcreteCategory.hom_ext _ _ fun _ => rfl, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
  · rintro ⟨g⟩
    refine ⟨Quot.mk _ (TypeCat.ofHom fun _ => g ⟨false⟩), Quot.sound ⟨TypeCat.ofHom fun p =>
      cond p.2 (g p.1) (g ⟨false⟩), ConcreteCategory.hom_ext _ _ fun _ => rfl,
      ConcreteCategory.hom_ext _ _ fun _ => rfl⟩⟩

/-- The map `∅ ⟶ ∗` is not a weak equivalence: `[∗, ∅]` is empty, and `[∅, ∅]` is not. -/
theorem empty_not_isWeakEquivalence :
    ¬ discreteCyl.{u}.IsWeakEquivalence (TypeCat.ofHom fun x : PEmpty.{u + 1} => x.elim :
      PEmpty ⟶ PUnit.{u + 1}) := by
  intro h
  obtain ⟨c, _⟩ := (h PEmpty (discreteCyl_isFibrant _)).2 (Quot.mk _ (𝟙 _))
  rcases c with ⟨c⟩
  exact (c PUnit.unit).elim

end Discrete

section HomotopyEquivalence

variable {C : Type u} [Category.{v} C] (H : HomotopicalStructure C)

/-- Postcomposition is well defined on `[K, X]`: `[u] = [v]` gives `[u ≫ k] = [v ≫ k]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.5.4(iv); Remark 4.5.2, Lemma 4.5.3, Remark 4.5.5.
Catalogue: ht-def-weak-equivalence. -/
lemma mk_comp_eq_mk_comp {K X W : C} {u v : K ⟶ X} (k : X ⟶ W)
    (h : (Quot.mk H.ElementaryHomotopic u : H.HomotopyClasses K X) = Quot.mk _ v) :
    (Quot.mk H.ElementaryHomotopic (u ≫ k) : H.HomotopyClasses K W) = Quot.mk _ (v ≫ k) :=
  congrArg (Quot.lift (fun u : K ⟶ X => (Quot.mk H.ElementaryHomotopic (u ≫ k) :
    H.HomotopyClasses K W)) fun _ _ ⟨h', h₀, h₁⟩ =>
      Quot.sound ⟨h' ≫ k, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁]⟩) h

/-- An `I`-homotopy equivalence is a weak equivalence: if `[f ≫ g] = [1]` and `[g ≫ f] = [1]`,
then `g^*` is inverse to `f^*` on `[−, W]` for every `W`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.5.4(iv); Remark 4.5.2, Lemma 4.5.3, Remark 4.5.5.
Catalogue: ht-def-weak-equivalence. -/
theorem isWeakEquivalence_of_homotopyEquiv {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : (Quot.mk H.ElementaryHomotopic (f ≫ g) : H.HomotopyClasses X X) = Quot.mk _ (𝟙 X))
    (hgf : (Quot.mk H.ElementaryHomotopic (g ≫ f) : H.HomotopyClasses Y Y) = Quot.mk _ (𝟙 Y)) :
    H.IsWeakEquivalence f := by
  intro W _
  refine Function.bijective_iff_has_inverse.2 ⟨H.precomp g W, ?_, ?_⟩ <;> rintro ⟨a⟩
  · rw [precomp_mk, precomp_mk]
    have := H.mk_comp_eq_mk_comp a hgf
    rw [Category.assoc, Category.id_comp] at this
    exact this
  · rw [precomp_mk, precomp_mk]
    have := H.mk_comp_eq_mk_comp a hfg
    rw [Category.assoc, Category.id_comp] at this
    exact this

/-- The projection `σ_X : I ⊗ X ⟶ X` is a weak equivalence as soon as `∂₀ σ_X` is elementarily
`I`-homotopic to the identity (`σ ∂₀ = 1` is the field `ι₀_σ`): `∂₀` is a homotopy inverse.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
4.5.4(iv); Remark 4.5.2, Lemma 4.5.3, Remark 4.5.5.
Catalogue: ht-def-weak-equivalence. -/
theorem isWeakEquivalence_σ_app {X : C}
    (h : H.ElementaryHomotopic (H.σ.app X ≫ H.ι₀.app X) (𝟙 _)) :
    H.IsWeakEquivalence (H.σ.app X) :=
  H.isWeakEquivalence_of_homotopyEquiv _ (H.ι₀.app X) (Quot.sound h)
    (by rw [← NatTrans.comp_app, H.ι₀_σ]; rfl)

end HomotopyEquivalence

section KanQuillen

open MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

/-- Simplicial sets with the cylinder `X ↦ X ⊗ Δ[1]` and with Kan's anodyne extensions. -/
noncomputable def kanQuillen : HomotopicalStructure SSet.{u} :=
  ofPresheaf end₀_projection end₁_projection inferInstance inferInstance
    (fun _ _ => inferInstance) (An := SSet.anodyneExtensions) inferInstance

/-- Elementary homotopy is directed: in the 1-simplex there is an elementary homotopy from the
vertex 0 to the vertex 1, and none from the vertex 1 to the vertex 0. -/
theorem kanQuillen_elementaryHomotopic_vertexMap :
    kanQuillen.{u}.ElementaryHomotopic (vertexMap 0) (vertexMap 1) ∧
      ¬ kanQuillen.{u}.ElementaryHomotopic (vertexMap 1) (vertexMap 0) := by
  refine ⟨⟨snd _ _, rfl, rfl⟩, ?_⟩
  rintro ⟨h, h₀, h₁⟩
  change (Δ[0] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] at h
  let k : (Δ[1] : SSet.{u}) ⟶ Δ[1] := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h
  have hl (i : Fin 2) (j : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) (hj : j ≫ snd _ _ = vertexMap i) :
      vertexMap i ≫ k = j ≫ h := by
    rw [show j = vertexMap i ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) from
      CartesianMonoidalCategory.hom_ext _ _ SSet.stdSimplex.ext₀ (by rw [hj]; rfl), Category.assoc]
  have k₀ : vertexMap 0 ≫ k = vertexMap 1 := (hl 0 SSet.ι₀ rfl).trans h₀
  have k₁ : vertexMap 1 ≫ k = vertexMap 0 := (hl 1 SSet.ι₁ rfl).trans h₁
  have e (i : Fin 2) : k.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) i =
      (vertexMap.{u} i ≫ k).app (.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) 0 :=
    (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => z 0) (ConcreteCategory.congr_hom
      (k.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).symm
  have := SSet.stdSimplex.monotone_apply (k.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    (show (0 : Fin 2) ≤ 1 by simp)
  dsimp only at this
  rw [e, e, k₀, k₁] at this
  exact absurd this (by decide)

/-- The isomorphisms are no class of anodyne extensions for the cylinder `X ↦ X ⊗ Δ[1]`. -/
theorem not_isAnodyneClass_isomorphisms :
    ¬ IsAnodyneClass end₀.{u} end₁ (MorphismProperty.isomorphisms SSet) := by
  intro h
  have hi : IsIso (endUnion end₀.{u} (initial.to (Δ[0] : SSet.{u}))) := h.endUnion₀ _ inferInstance
  have e : snd (Δ[0] : SSet.{u}) Δ[1] = fst _ _ ≫ vertexMap 0 := by
    rw [← cancel_epi (endUnion end₀.{u} (initial.to (Δ[0] : SSet.{u})))]
    refine pushout.hom_ext
      ((initialIsInitial.isInitialObj (tensorRight (Δ[1] : SSet.{u})) _).hom_ext _ _) ?_
    rw [endUnion, pushout.inr_desc_assoc, pushout.inr_desc_assoc]
    rfl
  have e₁ : end₁.{u}.app Δ[0] ≫ snd (Δ[0] : SSet.{u}) Δ[1] =
      end₁.{u}.app Δ[0] ≫ fst _ _ ≫ vertexMap 0 := end₁.{u}.app Δ[0] ≫= e
  have := congrArg (fun f => f.app (.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) 0) e₁
  exact absurd this (by decide)

end KanQuillen

end CategoryTheory.HomotopicalStructure
