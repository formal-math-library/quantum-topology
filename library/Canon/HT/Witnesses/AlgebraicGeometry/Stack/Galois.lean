import Canon.AlgebraicGeometry.Stack.Galois
import Canon.AlgebraicGeometry.Stack.Galois.Sanity

universe u

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

namespace HT.Witnesses.AlgebraicGeometry.Stack.Galois

/-- The map `Bool → PUnit`, a 1-morphism of the locally discrete bicategory of types. -/
def boolToPt : (LocallyDiscrete.mk (Bool : Type) : LocallyDiscrete (Type)) ⟶
    LocallyDiscrete.mk (PUnit.{1} : Type) :=
  Quiver.Hom.toLoc (C := Type) (TypeCat.ofHom fun _ => PUnit.unit)

/-- The swap `not : Bool → Bool` over the point, with its (identity) 2-isomorphism
`q ≅ not ≫ q`: the non-trivial element of `Aut_pt(Bool)` (the trivial double cover). -/
def swapEndOver : Bicategory.EndOver boolToPt where
  hom := Quiver.Hom.toLoc (C := Type) (TypeCat.ofHom fun b => !b)
  iso := eqToIso rfl

/-- The swap is not equivalent to the unit pair `(id, λ⁻¹)`: its class in `Aut_pt(Bool)` is
non-trivial. -/
theorem swapEndOver_not_equiv_one : ¬ swapEndOver ≈ Bicategory.EndOver.one := by
  rintro ⟨φ, -⟩
  have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom φ.hom)
  have := ConcreteCategory.congr_hom h true
  simp [swapEndOver, Bicategory.EndOver.one] at this

section DoubleCover

variable {S : Scheme.{u}}

/-- The fold map `S ⨿ S → S`: the trivial double cover of `S`. -/
noncomputable def fold (S : Scheme.{u}) : S ⨿ S ⟶ S := coprod.desc (𝟙 S) (𝟙 S)

/-- The deck transformation of `S ⨿ S` over `S` exchanging the two sheets. -/
noncomputable def sheetSwap (S : Scheme.{u}) : S ⨿ S ⟶ S ⨿ S :=
  coprod.desc coprod.inr coprod.inl

@[reassoc (attr := simp)]
theorem inl_fold : coprod.inl ≫ fold S = 𝟙 S := coprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_fold : coprod.inr ≫ fold S = 𝟙 S := coprod.inr_desc _ _

@[reassoc (attr := simp)]
theorem inl_sheetSwap : coprod.inl ≫ sheetSwap S = coprod.inr := coprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_sheetSwap : coprod.inr ≫ sheetSwap S = coprod.inl := coprod.inr_desc _ _

@[reassoc (attr := simp)]
theorem sheetSwap_fold : sheetSwap S ≫ fold S = fold S := by
  ext <;> simp

instance : IsFinite (fold S) := by
  unfold fold; infer_instance

instance : Etale (fold S) :=
  haveI : IsZariskiLocalAtSource @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{_, 0} S S) (by
    rintro (_ | _) <;> simp [coprodOpenCover] <;> infer_instance)

/-- The deck transformation moves every point to the other sheet. -/
theorem sheetSwap_ne (p : ↥(S ⨿ S)) : sheetSwap S p ≠ p := by
  have hp : p ∈ (Set.range (coprod.inl : S ⟶ S ⨿ S) ⊔ Set.range (coprod.inr : S ⟶ S ⨿ S)) := by
    rw [(isCompl_range_inl_inr S S).sup_eq_top]; trivial
  rcases hp with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [← Scheme.Hom.comp_apply, inl_sheetSwap]; exact inr_ne_inl _ _ y y
  · rw [← Scheme.Hom.comp_apply, inr_sheetSwap]; exact inl_ne_inr _ _ y y

/-- An isomorphism of schemes is injective on points. -/
theorem schemeIso_injective {X Y : Scheme.{u}} (e : X ≅ Y) : Function.Injective e.hom :=
  fun a b h => by simpa using congrArg e.inv h

/-- Pulling a binary coproduct of schemes back along any map gives a binary coproduct
(schemes form an extensive category). -/
theorem isColimit_pullback_mk {X Y P T : Scheme.{u}} {a : X ⟶ P} {b : Y ⟶ P}
    (hc : IsColimit (BinaryCofan.mk a b)) (w : T ⟶ P) :
    Nonempty (IsColimit (BinaryCofan.mk (pullback.fst w a) (pullback.fst w b))) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ hc)
    (BinaryCofan.mk (pullback.fst w a) (pullback.fst w b)) (pullback.snd _ _)
    (pullback.snd _ _) w pullback.condition.symm pullback.condition.symm).mpr
    ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩

/-- A cofan glued from two cofans along a decomposition `T = T₁ ⨿ T₂` is a coproduct. -/
theorem isColimit_of_pieces {C : Type*} [Category C] {T P T₁ T₂ : C} {j₁ : T₁ ⟶ T}
    {j₂ : T₂ ⟶ T} (hj : IsColimit (BinaryCofan.mk j₁ j₂)) {s₁ s₂ : T ⟶ P}
    (hs : IsColimit (BinaryCofan.mk s₁ s₂)) {z z' : T ⟶ P} (h₁ : j₁ ≫ z = j₁ ≫ s₁)
    (h₂ : j₂ ≫ z = j₂ ≫ s₂) (h₁' : j₁ ≫ z' = j₁ ≫ s₂) (h₂' : j₂ ≫ z' = j₂ ≫ s₁) :
    Nonempty (IsColimit (BinaryCofan.mk z z')) := by
  refine ⟨BinaryCofan.IsColimit.mk _
    (fun f g => (BinaryCofan.IsColimit.desc' hs (BinaryCofan.IsColimit.desc' hj
      (j₁ ≫ f) (j₂ ≫ g)).1 (BinaryCofan.IsColimit.desc' hj (j₁ ≫ g) (j₂ ≫ f)).1).1)
    (fun f g => ?_) (fun f g => ?_) (fun f g m hf hg => ?_)⟩
  all_goals
    set A := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ f) (j₂ ≫ g)).1
    set B := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ g) (j₂ ≫ f)).1
    set H := (BinaryCofan.IsColimit.desc' hs A B).1
    have hA₁ : j₁ ≫ A = j₁ ≫ f := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ f) (j₂ ≫ g)).2.1
    have hA₂ : j₂ ≫ A = j₂ ≫ g := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ f) (j₂ ≫ g)).2.2
    have hB₁ : j₁ ≫ B = j₁ ≫ g := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ g) (j₂ ≫ f)).2.1
    have hB₂ : j₂ ≫ B = j₂ ≫ f := (BinaryCofan.IsColimit.desc' hj (j₁ ≫ g) (j₂ ≫ f)).2.2
    have hH₁ : s₁ ≫ H = A := (BinaryCofan.IsColimit.desc' hs A B).2.1
    have hH₂ : s₂ ≫ H = B := (BinaryCofan.IsColimit.desc' hs A B).2.2
    clear_value A B H
    change T ⟶ _ at A B
    change P ⟶ _ at H
  · change z ≫ H = f
    apply BinaryCofan.IsColimit.hom_ext hj
    · change j₁ ≫ z ≫ H = j₁ ≫ f
      rw [← Category.assoc, h₁, Category.assoc, hH₁, hA₁]
    · change j₂ ≫ z ≫ H = j₂ ≫ f
      rw [← Category.assoc, h₂, Category.assoc, hH₂, hB₂]
  · change z' ≫ H = g
    apply BinaryCofan.IsColimit.hom_ext hj
    · change j₁ ≫ z' ≫ H = j₁ ≫ g
      rw [← Category.assoc, h₁', Category.assoc, hH₂, hB₁]
    · change j₂ ≫ z' ≫ H = j₂ ≫ g
      rw [← Category.assoc, h₂', Category.assoc, hH₁, hA₂]
  · change P ⟶ _ at m
    change z ≫ m = f at hf
    change z' ≫ m = g at hg
    change m = H
    apply BinaryCofan.IsColimit.hom_ext hs
    · change s₁ ≫ m = s₁ ≫ H
      rw [hH₁]
      apply BinaryCofan.IsColimit.hom_ext hj
      · change j₁ ≫ s₁ ≫ m = j₁ ≫ A
        rw [hA₁, ← Category.assoc, ← h₁, Category.assoc, hf]
      · change j₂ ≫ s₁ ≫ m = j₂ ≫ A
        rw [hA₂, ← Category.assoc, ← h₂', Category.assoc, hg]
    · change s₂ ≫ m = s₂ ≫ H
      rw [hH₂]
      apply BinaryCofan.IsColimit.hom_ext hj
      · change j₁ ≫ s₂ ≫ m = j₁ ≫ B
        rw [hB₁, ← Category.assoc, ← h₁', Category.assoc, hg]
      · change j₂ ≫ s₂ ≫ m = j₂ ≫ B
        rw [hB₂, ← Category.assoc, ← h₂, Category.assoc, hf]

section Sections

variable {T : Scheme.{u}} (t : T ⟶ S)

/-- The section `T → (S ⨿ S) ×_S T` of the sheet `c : S ⟶ S ⨿ S`. -/
noncomputable def sheetSection (c : S ⟶ S ⨿ S) (hc : c ≫ fold S = 𝟙 S) :
    T ⟶ pullback (fold S) t :=
  pullback.lift (t ≫ c) (𝟙 T) (by rw [Category.assoc, hc, Category.comp_id, Category.id_comp])

/-- The section on the other sheet from a section `z` of `(S ⨿ S) ×_S T → T`. -/
noncomputable def otherSection (z : T ⟶ pullback (fold S) t)
    (hz : z ≫ pullback.snd _ _ = 𝟙 T) : T ⟶ pullback (fold S) t :=
  pullback.lift (z ≫ pullback.fst _ _ ≫ sheetSwap S) (𝟙 T) (by
    rw [Category.assoc, Category.assoc, sheetSwap_fold, pullback.condition, reassoc_of% hz,
      Category.id_comp])

theorem otherSection_snd (z : T ⟶ pullback (fold S) t) (hz : z ≫ pullback.snd _ _ = 𝟙 T) :
    otherSection t z hz ≫ pullback.snd _ _ = 𝟙 T :=
  pullback.lift_snd _ _ _

theorem otherSection_congr {z z' : T ⟶ pullback (fold S) t} (h : z = z')
    (hz : z ≫ pullback.snd _ _ = 𝟙 T) (hz' : z' ≫ pullback.snd _ _ = 𝟙 T) :
    otherSection t z hz = otherSection t z' hz' := by
  subst h; rfl

theorem isPullback_sheetSection (c : S ⟶ S ⨿ S) (hc : c ≫ fold S = 𝟙 S) :
    IsPullback (sheetSection t c hc) t (pullback.fst (fold S) t) c :=
  IsPullback.of_right (h₁₂ := pullback.snd (fold S) t) (h₂₂ := fold S) (v₁₃ := t)
    (by
      rw [sheetSection, pullback.lift_snd, hc]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩)
    (by rw [sheetSection, pullback.lift_fst]) (IsPullback.of_hasPullback (fold S) t).flip

/-- The two sheets are a coproduct decomposition of `(S ⨿ S) ×_S T`. -/
theorem isColimit_sheets : Nonempty (IsColimit (BinaryCofan.mk
    (sheetSection t coprod.inl inl_fold) (sheetSection t coprod.inr inr_fold))) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod S S))
    (BinaryCofan.mk _ _) t t (pullback.fst _ _) (pullback.lift_fst _ _ _).symm
    (pullback.lift_fst _ _ _).symm).mpr
    ⟨isPullback_sheetSection t coprod.inl inl_fold, isPullback_sheetSection t coprod.inr inr_fold⟩

theorem comp_eq_sheetSection {W : Scheme.{u}} (v : W ⟶ T) (z : T ⟶ pullback (fold S) t)
    (hz : z ≫ pullback.snd _ _ = 𝟙 T) (c : S ⟶ S ⨿ S) (hc : c ≫ fold S = 𝟙 S)
    (h : v ≫ z ≫ pullback.fst _ _ = v ≫ t ≫ c) : v ≫ z = v ≫ sheetSection t c hc := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [sheetSection, pullback.lift_fst, h]
  · simp only [Category.assoc]
    rw [hz, sheetSection, pullback.lift_snd]

/-- Every section `z`, together with the section on the other sheet, is a coproduct
decomposition of `(S ⨿ S) ×_S T`. -/
theorem isColimit_section_other (z : T ⟶ pullback (fold S) t)
    (hz : z ≫ pullback.snd _ _ = 𝟙 T) :
    Nonempty (IsColimit (BinaryCofan.mk z (otherSection t z hz))) := by
  obtain ⟨hs⟩ := isColimit_sheets t
  set x := z ≫ pullback.fst (fold S) t with hxdef
  obtain ⟨hj⟩ := isColimit_pullback_mk (coprodIsCoprod S S) x
  have hx : x ≫ fold S = t := by
    rw [hxdef, Category.assoc, pullback.condition, reassoc_of% hz]
  have hu₁ : pullback.snd x (coprod.inl : S ⟶ S ⨿ S) = pullback.fst x coprod.inl ≫ t := by
    rw [← hx, ← Category.comp_id (pullback.snd x coprod.inl), ← inl_fold (S := S),
      ← Category.assoc, ← pullback.condition, Category.assoc]
  have hu₂ : pullback.snd x (coprod.inr : S ⟶ S ⨿ S) = pullback.fst x coprod.inr ≫ t := by
    rw [← hx, ← Category.comp_id (pullback.snd x coprod.inr), ← inr_fold (S := S),
      ← Category.assoc, ← pullback.condition, Category.assoc]
  have c₁ : pullback.fst x coprod.inl ≫ x = pullback.fst x coprod.inl ≫ t ≫ coprod.inl := by
    rw [pullback.condition, hu₁, Category.assoc]
  have c₂ : pullback.fst x coprod.inr ≫ x = pullback.fst x coprod.inr ≫ t ≫ coprod.inr := by
    rw [pullback.condition, hu₂, Category.assoc]
  refine isColimit_of_pieces hj hs ?_ ?_ ?_ ?_
  · exact comp_eq_sheetSection t _ z hz _ _ c₁
  · exact comp_eq_sheetSection t _ z hz _ _ c₂
  · refine comp_eq_sheetSection t _ _ (otherSection_snd t z hz) _ _ ?_
    simp only [otherSection, pullback.lift_fst]
    rw [← Category.assoc z, ← hxdef, reassoc_of% c₁, inl_sheetSwap]
  · refine comp_eq_sheetSection t _ _ (otherSection_snd t z hz) _ _ ?_
    simp only [otherSection, pullback.lift_fst]
    rw [← Category.assoc z, ← hxdef, reassoc_of% c₂, inr_sheetSwap]

/-- A section whose image misses that of `z` is the section on the other sheet. -/
theorem eq_otherSection_of_disjoint (z w : T ⟶ pullback (fold S) t)
    (hz : z ≫ pullback.snd _ _ = 𝟙 T) (hw : w ≫ pullback.snd _ _ = 𝟙 T)
    (hdisj : ∀ a b, w a ≠ z b) : w = otherSection t z hz := by
  obtain ⟨hc⟩ := isColimit_section_other t z hz
  obtain ⟨hp⟩ := isColimit_pullback_mk hc w
  have : IsEmpty ↥(pullback w z) := ⟨fun a => hdisj (pullback.fst w z a) (pullback.snd w z a)
    (by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply])⟩
  have hiso : IsIso (pullback.fst w (otherSection t z hz)) :=
    (BinaryCofan.isColimit_iff_isIso_inr isInitialOfIsEmpty _).mp ⟨hp⟩
  have h2 : pullback.fst w (otherSection t z hz) = pullback.snd w (otherSection t z hz) := by
    have := pullback.condition (f := w) (g := otherSection t z hz) =≫ pullback.snd (fold S) t
    simpa only [Category.assoc, hw, otherSection_snd, Category.comp_id] using this
  calc w = inv (pullback.fst w (otherSection t z hz)) ≫ pullback.fst w _ ≫ w := by simp
    _ = inv (pullback.fst w (otherSection t z hz)) ≫ pullback.snd w _ ≫ otherSection t z hz := by
      rw [pullback.condition]
    _ = otherSection t z hz := by rw [← h2, IsIso.inv_hom_id_assoc]

/-- Sections on different sheets have disjoint images. -/
theorem otherSection_ne (z : T ⟶ pullback (fold S) t) (hz : z ≫ pullback.snd _ _ = 𝟙 T)
    (a b : T) : otherSection t z hz a ≠ z b := by
  intro h
  have hab : a = b := by
    have := congrArg (pullback.snd (fold S) t) h
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, otherSection_snd, hz] at this
  subst hab
  have := congrArg (pullback.fst (fold S) t) h
  rw [← Scheme.Hom.comp_apply, otherSection, pullback.lift_fst, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply z] at this
  exact sheetSwap_ne _ this

end Sections

section Shear

/-- The `T`-points of the automorphism group scheme `Aut_S(X)` for `t : T ⟶ S`: the
automorphisms of `X ×_S T` over `T`. -/
private abbrev autPoints {X S T : Scheme.{u}} (p : X ⟶ S) (t : T ⟶ S) : Type u :=
  Aut (Over.mk (pullback.snd p t))

/-- The action `φ(x)` of `φ ∈ Aut_S(X)(T)` on a `T`-point `x` of `X` over `S`. -/
private noncomputable def autPointsApply {X S T : Scheme.{u}} {p : X ⟶ S} {t : T ⟶ S}
    (φ : autPoints p t) (x : {x : T ⟶ X // x ≫ p = t}) : {y : T ⟶ X // y ≫ p = t} :=
  ⟨pullback.lift x.1 (𝟙 T) (by rw [x.2, Category.id_comp]) ≫ φ.hom.left ≫ pullback.fst p t, by
    have h : φ.hom.left ≫ pullback.snd p t = pullback.snd p t := Over.w φ.hom
    simp only [Category.assoc, pullback.condition, reassoc_of% h, pullback.lift_snd_assoc,
      Category.id_comp]⟩

variable {T : Scheme.{u}} (t : T ⟶ S)

/-- The shear `(φ, x) ↦ (x, φ(x))` of the trivial double cover is injective: the action of
`Aut_S(S ⨿ S)(T)` on `T`-points is free. -/
theorem shear_injective : Function.Injective
    fun φx : autPoints (fold S) t × {x : T ⟶ S ⨿ S // x ≫ fold S = t} =>
      (φx.2, autPointsApply φx.1 φx.2) := by
  rintro ⟨φ, x⟩ ⟨ψ, x'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hφψ⟩ := h
  refine Prod.ext ?_ rfl
  have hv := congrArg Subtype.val hφψ
  simp only [autPointsApply] at hv
  set z := pullback.lift x.1 (𝟙 T) (by rw [x.2, Category.id_comp]) with hzdef
  have hz : z ≫ pullback.snd (fold S) t = 𝟙 T := pullback.lift_snd _ _ _
  have hφ : φ.hom.left ≫ pullback.snd (fold S) t = pullback.snd (fold S) t := Over.w φ.hom
  have hψ : ψ.hom.left ≫ pullback.snd (fold S) t = pullback.snd (fold S) t := Over.w ψ.hom
  have hzφ : (z ≫ φ.hom.left) ≫ pullback.snd (fold S) t = 𝟙 T := by
    rw [Category.assoc, hφ, hz]
  have hzψ : (z ≫ ψ.hom.left) ≫ pullback.snd (fold S) t = 𝟙 T := by
    rw [Category.assoc, hψ, hz]
  have heq : z ≫ φ.hom.left = z ≫ ψ.hom.left := by
    apply pullback.hom_ext
    · simpa only [Category.assoc] using hv
    · rw [hzφ, hzψ]
  have hoφ := eq_otherSection_of_disjoint t (z ≫ φ.hom.left)
    (otherSection t z hz ≫ φ.hom.left) hzφ
    (by rw [Category.assoc, hφ, otherSection_snd]) (fun a b h => otherSection_ne t z hz a b
      (schemeIso_injective ((Over.forget _).mapIso φ) (by
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h; exact h)))
  have hoψ := eq_otherSection_of_disjoint t (z ≫ ψ.hom.left)
    (otherSection t z hz ≫ ψ.hom.left) hzψ
    (by rw [Category.assoc, hψ, otherSection_snd]) (fun a b h => otherSection_ne t z hz a b
      (schemeIso_injective ((Over.forget _).mapIso ψ) (by
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h; exact h)))
  obtain ⟨hc⟩ := isColimit_section_other t z hz
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply BinaryCofan.IsColimit.hom_ext hc
  · exact heq
  · change otherSection t z hz ≫ φ.hom.left = otherSection t z hz ≫ ψ.hom.left
    rw [hoφ, hoψ]
    exact otherSection_congr t heq _ _

/-- The shear of the trivial double cover is surjective: `Aut_S(S ⨿ S)(T)` acts transitively on
`T`-points. -/
theorem shear_surjective : Function.Surjective
    fun φx : autPoints (fold S) t × {x : T ⟶ S ⨿ S // x ≫ fold S = t} =>
      (φx.2, autPointsApply φx.1 φx.2) := by
  rintro ⟨x, y⟩
  set z := pullback.lift x.1 (𝟙 T) (by rw [x.2, Category.id_comp]) with hzdef
  set w := pullback.lift y.1 (𝟙 T) (by rw [y.2, Category.id_comp]) with hwdef
  have hz : z ≫ pullback.snd (fold S) t = 𝟙 T := pullback.lift_snd _ _ _
  have hw : w ≫ pullback.snd (fold S) t = 𝟙 T := pullback.lift_snd _ _ _
  obtain ⟨hzc⟩ := isColimit_section_other t z hz
  obtain ⟨hwc⟩ := isColimit_section_other t w hw
  obtain ⟨F, hF₁, hF₂⟩ := BinaryCofan.IsColimit.desc' hzc w (otherSection t w hw)
  obtain ⟨G, hG₁, hG₂⟩ := BinaryCofan.IsColimit.desc' hwc z (otherSection t z hz)
  change pullback (fold S) t ⟶ pullback (fold S) t at F G
  change z ≫ F = w at hF₁
  change otherSection t z hz ≫ F = otherSection t w hw at hF₂
  change w ≫ G = z at hG₁
  change otherSection t w hw ≫ G = otherSection t z hz at hG₂
  have hFG : F ≫ G = 𝟙 _ := by
    apply BinaryCofan.IsColimit.hom_ext hzc
    · change z ≫ F ≫ G = z ≫ 𝟙 _
      rw [reassoc_of% hF₁, hG₁, Category.comp_id]
    · change otherSection t z hz ≫ F ≫ G = otherSection t z hz ≫ 𝟙 _
      rw [reassoc_of% hF₂, hG₂, Category.comp_id]
  have hGF : G ≫ F = 𝟙 _ := by
    apply BinaryCofan.IsColimit.hom_ext hwc
    · change w ≫ G ≫ F = w ≫ 𝟙 _
      rw [reassoc_of% hG₁, hF₁, Category.comp_id]
    · change otherSection t w hw ≫ G ≫ F = otherSection t w hw ≫ 𝟙 _
      rw [reassoc_of% hG₂, hF₂, Category.comp_id]
  have hFs : F ≫ pullback.snd (fold S) t = pullback.snd (fold S) t := by
    apply BinaryCofan.IsColimit.hom_ext hzc
    · change z ≫ F ≫ _ = z ≫ _
      rw [reassoc_of% hF₁, hw, hz]
    · change otherSection t z hz ≫ F ≫ _ = otherSection t z hz ≫ _
      rw [reassoc_of% hF₂, otherSection_snd, otherSection_snd]
  let φ : autPoints (fold S) t := Over.isoMk ⟨F, G, hFG, hGF⟩ hFs
  refine ⟨(φ, x), Prod.ext rfl (Subtype.ext ?_)⟩
  change z ≫ F ≫ pullback.fst (fold S) t = y.1
  rw [reassoc_of% hF₁, hwdef, pullback.lift_fst]

/-- Over a connected `S`, a section of the trivial double cover is one of the two sheets. -/
private theorem eq_inl_or_eq_inr [PreconnectedSpace S] (c : S ⟶ S ⨿ S)
    (hc : c ≫ fold S = 𝟙 S) : c = coprod.inl ∨ c = coprod.inr := by
  have key : ∀ (i : S ⟶ S ⨿ S) [IsOpenImmersion i], i ≫ fold S = 𝟙 S →
      Set.range c ⊆ Set.range i → c = i := by
    intro i _ hi h
    obtain ⟨l, hl⟩ : ∃ l : S ⟶ S, l ≫ i = c := ⟨_, IsOpenImmersion.lift_fac i c h⟩
    have hl1 : l = 𝟙 S := by
      rw [← hc, ← hl, Category.assoc, hi, Category.comp_id]
    rw [← hl, hl1, Category.id_comp]
  have hcompl := isCompl_range_inl_inr S S
  have ho : IsOpen (Set.range (coprod.inl : S ⟶ S ⨿ S)) :=
    (Scheme.Hom.isOpenEmbedding (coprod.inl : S ⟶ S ⨿ S)).isOpen_range
  have ho' : IsOpen (Set.range (coprod.inr : S ⟶ S ⨿ S)) :=
    (Scheme.Hom.isOpenEmbedding (coprod.inr : S ⟶ S ⨿ S)).isOpen_range
  have hcl : IsClopen (Set.range (coprod.inl : S ⟶ S ⨿ S)) :=
    ⟨isOpen_compl_iff.mp (by rw [hcompl.compl_eq]; exact ho'), ho⟩
  rcases isClopen_iff.mp (hcl.preimage (Scheme.Hom.continuous c)) with h | h
  · refine Or.inr (key coprod.inr inr_fold ?_)
    rintro _ ⟨s, rfl⟩
    have hs : c s ∉ Set.range (coprod.inl : S ⟶ S ⨿ S) := by
      intro hs
      have hs' : s ∈ c ⁻¹' Set.range (coprod.inl : S ⟶ S ⨿ S) := hs
      rw [h] at hs'
      simp at hs'
    exact hcompl.compl_eq.subset hs
  · refine Or.inl (key coprod.inl inl_fold ?_)
    rintro _ ⟨s, rfl⟩
    have hs' : s ∈ c ⁻¹' Set.range (coprod.inl : S ⟶ S ⨿ S) := by
      rw [h]; exact Set.mem_univ s
    exact hs'

/-- Over a connected `S`, the trivial double cover has only the two deck transformations. -/
private theorem eq_id_or_eq_sheetSwap [PreconnectedSpace S] (e : S ⨿ S ≅ S ⨿ S)
    (he : e.hom ≫ fold S = fold S) : e.hom = 𝟙 _ ∨ e.hom = sheetSwap S := by
  have hinj (h : (coprod.inl : S ⟶ S ⨿ S) ≫ e.hom = coprod.inr ≫ e.hom) :
      (coprod.inl : S ⟶ S ⨿ S) = coprod.inr := (cancel_mono e.hom).mp h
  have hl := eq_inl_or_eq_inr ((coprod.inl : S ⟶ S ⨿ S) ≫ e.hom)
    (by rw [Category.assoc, he, inl_fold])
  have hr := eq_inl_or_eq_inr ((coprod.inr : S ⟶ S ⨿ S) ≫ e.hom)
    (by rw [Category.assoc, he, inr_fold])
  rcases hl with h₁ | h₁ <;> rcases hr with h₂ | h₂
  · have h := hinj (h₁.trans h₂.symm)
    exact Or.inl (coprod.hom_ext (by rw [h₁, Category.comp_id])
      (by rw [h₂, Category.comp_id, h]))
  · exact Or.inl (coprod.hom_ext (by rw [h₁, Category.comp_id]) (by rw [h₂, Category.comp_id]))
  · exact Or.inr (coprod.hom_ext (by rw [h₁, inl_sheetSwap]) (by rw [h₂, inr_sheetSwap]))
  · have h := hinj (h₁.trans h₂.symm)
    exact Or.inr (coprod.hom_ext (by rw [h₁, inl_sheetSwap]) (by rw [h₂, inr_sheetSwap, h]))

/-- Over a connected `S`, the shear of the trivial double cover is an isomorphism. -/
private theorem isIso_autShear_fold (S : Scheme.{u}) [PreconnectedSpace S] :
    IsIso (ComplementaryLemmas.autShear (fold S)) := by
  have hss : sheetSwap S ≫ sheetSwap S = 𝟙 _ := coprod.hom_ext (by simp) (by simp)
  let τ : Aut (Over.mk (fold S)) := Iso.refl _
  let σ : Aut (Over.mk (fold S)) :=
    Over.isoMk ⟨sheetSwap S, sheetSwap S, hss, hss⟩ sheetSwap_fold
  let ι (φ : Aut (Over.mk (fold S))) :
      S ⨿ S ⟶ (∐ fun _ : Aut (Over.mk (fold S)) => S ⨿ S) :=
    Limits.Sigma.ι (fun _ : Aut (Over.mk (fold S)) => S ⨿ S) φ
  have hs (φ : Aut (Over.mk (fold S))) : ι φ ≫ ComplementaryLemmas.autShear (fold S) =
      pullback.lift (𝟙 (S ⨿ S)) φ.hom.left
        ((Category.id_comp _).trans (Over.w φ.hom).symm) := by
    first
    | exact Limits.Sigma.ι_desc _ _
    | simp [ι, ComplementaryLemmas.autShear]
  obtain ⟨z, hz₁, hz⟩ : ∃ z : S ⨿ S ⟶ pullback (fold S) (fold S),
      z ≫ pullback.fst (fold S) (fold S) = 𝟙 _ ∧ z ≫ pullback.snd (fold S) (fold S) = 𝟙 _ :=
    ⟨pullback.lift (𝟙 _) (𝟙 _) rfl, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨hc⟩ := isColimit_section_other (fold S) z hz
  have hτ : ι τ ≫ ComplementaryLemmas.autShear (fold S) = z := by
    rw [hs]
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hz₁.symm
    · exact (pullback.lift_snd _ _ _).trans hz.symm
  have hσ₁ : (ι σ ≫ ComplementaryLemmas.autShear (fold S)) ≫ pullback.fst (fold S) (fold S) =
      𝟙 (S ⨿ S) := by
    rw [hs]
    exact pullback.lift_fst _ _ _
  have hσ₂ : (ι σ ≫ ComplementaryLemmas.autShear (fold S)) ≫ pullback.snd (fold S) (fold S) =
      sheetSwap S := by
    rw [hs]
    exact pullback.lift_snd _ _ _
  have ho : otherSection (fold S) z hz =
      sheetSwap S ≫ ι σ ≫ ComplementaryLemmas.autShear (fold S) := by
    apply pullback.hom_ext
    · rw [otherSection, pullback.lift_fst, reassoc_of% hz₁, Category.assoc, hσ₁,
        Category.comp_id]
    · rw [otherSection, pullback.lift_snd, Category.assoc, hσ₂, hss]
  have hσ : ι σ ≫ ComplementaryLemmas.autShear (fold S) =
      sheetSwap S ≫ otherSection (fold S) z hz := by
    rw [ho, ← Category.assoc (sheetSwap S) (sheetSwap S), hss, Category.id_comp]
  obtain ⟨G, hG₁, hG₂⟩ := BinaryCofan.IsColimit.desc' hc (ι τ) (sheetSwap S ≫ ι σ)
  change pullback (fold S) (fold S) ⟶ _ at G
  change z ≫ G = ι τ at hG₁
  change otherSection (fold S) z hz ≫ G = sheetSwap S ≫ ι σ at hG₂
  refine ⟨⟨G, ?_, ?_⟩⟩
  · refine Limits.Sigma.hom_ext _ _ fun φ => ?_
    change ι φ ≫ ComplementaryLemmas.autShear (fold S) ≫ G = ι φ ≫ 𝟙 _
    rw [Category.comp_id]
    rcases eq_id_or_eq_sheetSwap ((Over.forget S).mapIso φ) (Over.w φ.hom) with h | h
    · have h' : φ = τ := Iso.ext (Over.OverMorphism.ext h)
      rw [h', ← Category.assoc, hτ, hG₁]
    · have h' : φ = σ := Iso.ext (Over.OverMorphism.ext h)
      rw [h', ← Category.assoc, hσ, Category.assoc, hG₂, ← Category.assoc, hss,
        Category.id_comp]
  · apply BinaryCofan.IsColimit.hom_ext hc
    · change z ≫ G ≫ ComplementaryLemmas.autShear (fold S) = z ≫ 𝟙 _
      rw [← Category.assoc, hG₁, hτ, Category.comp_id]
    · change otherSection (fold S) z hz ≫ G ≫ ComplementaryLemmas.autShear (fold S) =
        otherSection (fold S) z hz ≫ 𝟙 _
      rw [← Category.assoc, hG₂, Category.assoc, ← ho, Category.comp_id]

/-- The trivial double cover `S ⨿ S → S` is a finite étale Galois covering with group `ℤ/2`:
`Aut_S(S ⨿ S) ×_S (S ⨿ S) → (S ⨿ S) ×_S (S ⨿ S)` is bijective on `T`-points for every
`T → S`. -/
theorem isGaloisFiniteEtale_fold (S : Scheme.{u}) [PreconnectedSpace S] :
    IsGaloisFiniteEtale (fold S) where
  isFinite := inferInstance
  etale := inferInstance
  isIso_shear := isIso_autShear_fold S

end Shear

private instance preconnectedSpace_specInt :
    PreconnectedSpace (Spec (CommRingCat.of ℤ)) := by
  first
  | infer_instance
  | exact inferInstanceAs (PreconnectedSpace (PrimeSpectrum ℤ))

/-- The trivial double cover `Spec ℤ ⨿ Spec ℤ → Spec ℤ` is a Galois covering (group `ℤ/2`). -/
theorem galZ2 :
    IsGaloisFiniteEtale (fold (Spec (CommRingCat.of ℤ))) :=
  isGaloisFiniteEtale_fold _

/-- The trivial double cover as an object of `Over S`. -/
noncomputable def foldOver (S : Scheme.{u}) : Over S := Over.mk (fold S)

/-- The base change `A ×_S T → A' ×_S T` of a morphism `A → A'` over `S`. -/
private noncomputable def baseChangeOver {S T : Scheme.{u}} {A A' : Over S} (g : A ⟶ A')
    (t : T ⟶ S) : pullback A.hom t ⟶ pullback A'.hom t :=
  pullback.map _ _ _ _ g.left (𝟙 T) (𝟙 S) (by simp) (by simp)

theorem baseChangeOver_id {T : Scheme.{u}} (A : Over S) (t : T ⟶ S) :
    baseChangeOver (𝟙 A) t = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [baseChangeOver]

/-- The constant tower `… → S ⨿ S → S ⨿ S` over `S`, with its constant limit cone, is
pro-Galois: every stage is the trivial double cover and `Aut_S(X) = lim Aut_S(X_k) = ℤ/2`. -/
theorem isProGalois_constFold (S : Scheme.{u}) [PreconnectedSpace S] :
    IsProGalois ((Functor.const ℕᵒᵖ).obj (foldOver S)) (constCone ℕᵒᵖ (foldOver S)) where
  isLimit := by
    have : IsConnected ℕᵒᵖ := IsCofiltered.isConnected (C := ℕᵒᵖ)
    exact ⟨isLimitConstCone ℕᵒᵖ _⟩
  galois _ := isGaloisFiniteEtale_fold S
  aut := by
    refine ⟨fun _ => MonoidHom.id (Aut (foldOver S)), fun _ => MonoidHom.id (Aut (foldOver S)),
      ?_, ?_, ?_, ?_⟩
    · intro k (φ : Aut (foldOver S))
      change φ.hom ≫ 𝟙 (foldOver S) = 𝟙 (foldOver S) ≫ φ.hom
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · intro k l h (φ : Aut (foldOver S))
      change φ.hom ≫ 𝟙 (foldOver S) = 𝟙 (foldOver S) ≫ φ.hom
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · intro k l h φ
      rfl
    · intro ψ hψ
      refine ⟨ψ (op 0), fun k => ?_, fun φ hφ => hφ (op 0)⟩
      induction k with | op n => exact (hψ (homOfLE (Nat.zero_le n)).op).symm

/-- `Spec ℤ`-instance of the constant pro-Galois tower. -/
theorem towerFold2 :
    IsProGalois ((Functor.const ℕᵒᵖ).obj (foldOver (Spec (CommRingCat.of ℤ))))
      (constCone ℕᵒᵖ (foldOver (Spec (CommRingCat.of ℤ)))) :=
  isProGalois_constFold _

end DoubleCover

section ConstDoubleCover

open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

/-- The base `Spec ℤ`. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- Two 2-cells of `Cat` into a discrete category are equal. -/
theorem catHom₂_eq {A : Cat.{0, 0}} {β : Type} {f g : A ⟶ Cat.of (Discrete β)} (a b : f ⟶ g) :
    a = b :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    (Discrete.instSubsingletonDiscreteHom (α := β) _ _).elim _ _))

/-- The constant prestack over `Spec ℤ` with fibre the discrete category on `β`. -/
noncomputable def constStack (β : Type) : LocallyDiscrete (Over specZ)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Over specZ)ᵒᵖ).obj (Cat.of (Discrete β))).toPseudofunctor'

/-- The strong transformation of constant discrete prestacks induced by a map `β → γ`. -/
noncomputable def constTrans {β γ : Type} (φ : β → γ) : constStack β ⟶ constStack γ where
  app _ := (Discrete.functor fun b => (⟨φ b⟩ : Discrete γ)).toCatHom
  naturality _ := λ_ _ ≪≫ (ρ_ _).symm
  naturality_naturality _ := catHom₂_eq _ _
  naturality_id _ := catHom₂_eq _ _
  naturality_comp _ _ := catHom₂_eq _ _

/-- Two parallel 1-morphisms of `Cat` into `Discrete β` agreeing on objects are isomorphic. -/
def catDiscIso {A : Cat.{0, 0}} {β : Type} (f g : A ⟶ Cat.of (Discrete β))
    (h : ∀ x, (f.toFunctor.obj x).as = (g.toFunctor.obj x).as) : f ≅ g where
  hom := NatTrans.toCatHom₂ { app := fun x => Discrete.eqToHom (h x) }
  inv := NatTrans.toCatHom₂ { app := fun x => Discrete.eqToHom (h x).symm }
  hom_inv_id := catHom₂_eq _ _
  inv_hom_id := catHom₂_eq _ _

/-- Two strong transformations into a constant discrete prestack that agree on objects of every
fibre are isomorphic. -/
noncomputable def transIso {β γ : Type} {η θ : constStack β ⟶ constStack γ}
    (h : ∀ T x, ((η.app T).toFunctor.obj x).as = ((θ.app T).toFunctor.obj x).as) : η ≅ θ :=
  isoMk (fun T => catDiscIso _ _ (h T)) fun _ => catHom₂_eq _ _

/-- The double cover `pt ⨿ pt → pt` of constant prestacks over `Spec ℤ`. -/
noncomputable def boolToPtStack : constStack Bool ⟶ constStack PUnit :=
  constTrans fun _ => PUnit.unit

/-- The sheet swap of `pt ⨿ pt` over `pt`. -/
noncomputable def swapStackEndOver : EndOver boolToPtStack :=
  ⟨constTrans (fun b => !b), transIso fun _ _ => rfl⟩

/-- The sheet swap is an involution in `Aut_pt(pt ⨿ pt)`. -/
theorem swapStack_mul_self :
    (⟦swapStackEndOver⟧ : EndOverClass boolToPtStack) * ⟦swapStackEndOver⟧ = 1 :=
  _root_.Quotient.sound ⟨transIso fun _ x => Bool.not_not x.as,
    homCategory.ext fun _ => catHom₂_eq _ _⟩

/-- The sheet swap as a unit of `Aut_pt(pt ⨿ pt)`. -/
noncomputable def swapStackAut : AutOver boolToPtStack :=
  ⟨⟦swapStackEndOver⟧, ⟦swapStackEndOver⟧, swapStack_mul_self, swapStack_mul_self⟩

/-- The sheet swap is not the identity of `Aut_pt(pt ⨿ pt)`. -/
theorem swapStackAut_ne_one : swapStackAut ≠ 1 := by
  intro h
  obtain ⟨φ, -⟩ := _root_.Quotient.exact (s := EndOver.setoid boolToPtStack)
    (congrArg Units.val h)
  have := Discrete.eq_of_hom
    ((φ.hom.as.app (.mk (op (Over.mk (𝟙 specZ))))).toNatTrans.app ⟨true⟩)
  exact Bool.false_ne_true this

/-- `Aut_pt(pt ⨿ pt)` is non-trivial. -/
theorem nontrivial_autOver_boolToPtStack : Nontrivial (AutOver boolToPtStack) :=
  ⟨⟨swapStackAut, 1, swapStackAut_ne_one⟩⟩

/-- REFUTATION: the double cover `pt ⨿ pt → pt` (group `ℤ/2`) of constant prestacks is not
`IsGalois`. Over the empty scheme there is only one map to `Aut_Y(X)`, but the constant prestack
`pt ⨿ pt` still has two different objects there.
Catalogue: ht-def-galois-morphism-of-stacks-sheaves-of-groupoids. -/
theorem notGaloisDoubleCover : IsEmpty (IsGalois boolToPtStack) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨_, _, _, _, _, d, hd⟩ := h.isEquivalence_shear
  let T : LocallyDiscrete (Over specZ)ᵒᵖ := .mk (op (Over.mk (Scheme.emptyTo specZ)))
  let F := (Comma.fst (boolToPtStack.app T).toFunctor (boolToPtStack.app T).toFunctor).prod'
    (d.translation T)
  have : F.IsEquivalence := hd T
  let A : Comma (boolToPtStack.app T).toFunctor (boolToPtStack.app T).toFunctor :=
    ⟨(⟨true⟩ : Discrete Bool), (⟨true⟩ : Discrete Bool),
      𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{1})⟩
  let B : Comma (boolToPtStack.app T).toFunctor (boolToPtStack.app T).toFunctor :=
    ⟨(⟨true⟩ : Discrete Bool), (⟨false⟩ : Discrete Bool),
      𝟙 (⟨PUnit.unit⟩ : Discrete PUnit.{1})⟩
  have hAB : (d.translation T).obj A = (d.translation T).obj B :=
    Discrete.ext (ContinuousMap.ext fun s =>
      (IsEmpty.false (α := (∅ : Scheme.{0})) s).elim)
  let j : F.obj A ≅ F.obj B := Iso.prod (Iso.refl A.left) (eqToIso hAB)
  have hj := Discrete.eq_of_hom (α := Bool) (X := ⟨true⟩) (Y := ⟨false⟩)
    (F.preimageIso j).hom.right
  exact Bool.false_ne_true hj.symm

end ConstDoubleCover

end HT.Witnesses.AlgebraicGeometry.Stack.Galois
