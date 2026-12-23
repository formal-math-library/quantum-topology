import Canon.DGGPR.StateSpace.Proofs.GraphValue.Summand

/-!
# The morphism of an opened cycle is dinatural in its label

A word is given for all labels `Y` of one colour, by coupons that are dinatural in `Y`. If that
colour has one pair of ends below the word, and the choices of a summand carried along from this
pair are constant, the morphisms of the word are dinatural in `Y` at the pair.

The proof compares the labels `A`, `B` and `A ⊞ B`. The morphisms for `A` and `B` are those for
`A ⊞ B` on the lines of the summands, and an automorphism of `A ⊞ B` passes the word.

## Main definitions

* `DGGPR.biLine`, `DGGPR.biMap`: lines with a label for the ends directed down and one for those
  directed up.

## Main results

* `DGGPR.biMap_comp_biWord`: dinaturality at the pair.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.ColourSplit

noncomputable section

universe w w' v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}

/-- The object of an end, with the colours `Z` for ends directed up and `Y` for ends directed
down. -/
def biObject (Y Z : κ → C) (a : TangleEnd κ) : C :=
  bif a.2 then Z a.1 else (Y a.1)ᘁ

/-- A line of ends for colours that depend on a label, with the label `Z` for the ends directed up
and `Y` for those directed down. -/
abbrev biLine (S : C ⥤ (κ → C)) (Y Z : C) (s : List (TangleEnd κ)) : C :=
  tensorList (biObject (S.obj Y) (S.obj Z)) s

variable (S : C ⥤ (κ → C)) {Y Y' Y'' Z Z' Z'' : C}

/-- Morphisms of the labels give a morphism on an end. -/
def biEnd (f : Y' ⟶ Y) (g : Z ⟶ Z') : ∀ a : TangleEnd κ,
    biObject (S.obj Y) (S.obj Z) a ⟶ biObject (S.obj Y') (S.obj Z') a
  | (c, true) => S.map g c
  | (c, false) => (S.map f c : S.obj Y' c ⟶ S.obj Y c)ᘁ

/-- Morphisms of the labels give a morphism on a line of ends. -/
def biMap (f : Y' ⟶ Y) (g : Z ⟶ Z') (s : List (TangleEnd κ)) : biLine S Y Z s ⟶ biLine S Y' Z' s :=
  tensorListMap (biEnd S f g) s

theorem biEnd_comp (f : Y' ⟶ Y) (g : Z ⟶ Z') (f' : Y'' ⟶ Y') (g' : Z' ⟶ Z'') :
    ∀ a : TangleEnd κ, biEnd S f g a ≫ biEnd S f' g' a = biEnd S (f' ≫ f) (g ≫ g') a
  | (c, true) => (congrFun (S.map_comp g g') c).symm
  | (c, false) => by
    refine comp_rightAdjointMate.symm.trans ?_
    exact congrArg (fun h : S.obj Y'' c ⟶ S.obj Y c => hᘁ) (congrFun (S.map_comp f' f) c).symm

@[reassoc]
theorem biMap_comp (f : Y' ⟶ Y) (g : Z ⟶ Z') (f' : Y'' ⟶ Y') (g' : Z' ⟶ Z'')
    (s : List (TangleEnd κ)) :
    biMap S f g s ≫ biMap S f' g' s = biMap S (f' ≫ f) (g ≫ g') s := by
  rw [biMap, biMap, ← tensorListMap_comp]
  exact congrArg (fun η => tensorListMap η s) (funext fun a => biEnd_comp S f g f' g' a)

theorem biMap_id (s : List (TangleEnd κ)) : biMap S (𝟙 Y) (𝟙 Z) s = 𝟙 _ := by
  rw [← tensorListMap_id]
  refine congrArg (fun η => tensorListMap η s) (funext fun a => ?_)
  obtain ⟨c, _ | _⟩ := a
  · exact (congrArg (fun h : S.obj Y c ⟶ S.obj Y c => hᘁ) (congrFun (S.map_id Y) c)).trans
      rightAdjointMate_id
  · exact congrFun (S.map_id Z) c

section Add

variable [Preadditive C] [MonoidalPreadditive C]

omit [RightRigidCategory C] in
/-- Morphisms on a line are additive in those on an end that occurs once. -/
theorem tensorListMap_add {α : Type*} {f g : α → C} {a : α} {φ ψ χ : ∀ b, f b ⟶ g b}
    (ha : χ a = φ a + ψ a) (hφ : ∀ b ≠ a, χ b = φ b) (hψ : ∀ b ≠ a, χ b = ψ b) :
    ∀ (l r : List α), a ∉ l → a ∉ r →
      tensorListMap χ (l ++ a :: r) = tensorListMap φ (l ++ a :: r) + tensorListMap ψ (l ++ a :: r)
  | [], r, _, hr => by
    have h : ∀ {η η' : ∀ b, f b ⟶ g b}, (∀ b ≠ a, η b = η' b) → ∀ {r : List α}, a ∉ r →
        tensorListMap η r = tensorListMap η' r := by
      intro η η' h r
      induction r with
      | nil => exact fun _ => rfl
      | cons b r ih =>
        intro hr
        rw [tensorListMap_cons, tensorListMap_cons, h b (fun e => hr (e ▸ List.mem_cons_self)),
          ih fun hr' => hr (List.mem_cons_of_mem _ hr')]
    rw [List.nil_append, tensorListMap_cons, tensorListMap_cons, tensorListMap_cons, ha,
      MonoidalPreadditive.add_tensor,
      h hφ hr]
    rw [← h hφ hr, ← h hψ hr]
    rfl
  | b :: l, r, hl, hr => by
    have hb : b ≠ a := fun e => hl (e ▸ List.mem_cons_self)
    rw [List.cons_append, tensorListMap_cons, tensorListMap_cons, tensorListMap_cons,
      tensorListMap_add ha hφ hψ l r (fun h => hl (List.mem_cons_of_mem _ h)) hr,
      MonoidalPreadditive.tensor_add,
      ← hφ b hb, ← hψ b hb]
    rfl

/-- Morphisms on a line with one pair of ends of the colour `δ` are additive in the label of the
end directed up. -/
theorem biMap_add_right {δ : κ}
    (hadd : ∀ {Y Z : C} (f g : Y ⟶ Z), S.map (f + g) δ = S.map f δ + S.map g δ)
    (hne : ∀ {Y Z : C} (f g : Y ⟶ Z) (c : κ), c ≠ δ → S.map f c = S.map g c)
    {l r : List (TangleEnd κ)} (hl : ∀ a ∈ l, a.1 ≠ δ) (hr : ∀ a ∈ r, a.1 ≠ δ)
    (f : Y' ⟶ Y) (g g' : Z ⟶ Z') :
    biMap S f (g + g') (l ++ (δ, false) :: (δ, true) :: r) =
      biMap S f g (l ++ (δ, false) :: (δ, true) :: r) +
        biMap S f g' (l ++ (δ, false) :: (δ, true) :: r) := by
  have h : ∀ (g₁ g₂ : Z ⟶ Z') (a : TangleEnd κ), a ≠ (δ, true) →
      biEnd S f g₁ a = biEnd S f g₂ a := by
    rintro g₁ g₂ ⟨c, _ | _⟩ ha
    · rfl
    · exact hne _ _ _ fun e => ha (by rw [e])
  have e : l ++ (δ, false) :: (δ, true) :: r = (l ++ [(δ, false)]) ++ (δ, true) :: r := by simp
  rw [e]
  refine tensorListMap_add (a := (δ, true)) (hadd g g') (h _ _) (h _ _) _ _ (fun h => ?_)
    fun h => hr _ h rfl
  rcases List.mem_append.1 h with h | h
  · exact hl _ h rfl
  · simp at h

/-- Morphisms on a line with one pair of ends of the colour `δ` are additive in the label of the
end directed down. -/
theorem biMap_add_left {δ : κ}
    (hadd : ∀ {Y Z : C} (f g : Y ⟶ Z), S.map (f + g) δ = S.map f δ + S.map g δ)
    (hne : ∀ {Y Z : C} (f g : Y ⟶ Z) (c : κ), c ≠ δ → S.map f c = S.map g c)
    {l r : List (TangleEnd κ)} (hl : ∀ a ∈ l, a.1 ≠ δ) (hr : ∀ a ∈ r, a.1 ≠ δ)
    (f f' : Y' ⟶ Y) (g : Z ⟶ Z') :
    biMap S (f + f') g (l ++ (δ, false) :: (δ, true) :: r) =
      biMap S f g (l ++ (δ, false) :: (δ, true) :: r) +
        biMap S f' g (l ++ (δ, false) :: (δ, true) :: r) := by
  have h : ∀ (f₁ f₂ : Y' ⟶ Y) (a : TangleEnd κ), a ≠ (δ, false) →
      biEnd S f₁ g a = biEnd S f₂ g a := by
    rintro f₁ f₂ ⟨c, _ | _⟩ ha
    · exact congrArg (fun h : S.obj Y' c ⟶ S.obj Y c => hᘁ) (hne f₁ f₂ c fun e => ha (by rw [e]))
    · rfl
  refine tensorListMap_add (a := (δ, false)) ?_ (h _ _) (h _ _) _ _ (fun h => hl _ h rfl)
    fun h => ?_
  · exact (congrArg (fun h : S.obj Y' δ ⟶ S.obj Y δ => hᘁ) (hadd f f')).trans
      (rightAdjointMate_add _ _)
  · rcases List.mem_cons.1 h with h | h
    · simp at h
    · exact hr _ h rfl

variable [HasBinaryBiproducts C] {δ : κ}
  (hadd : ∀ {Y Z : C} (f g : Y ⟶ Z), S.map (f + g) δ = S.map f δ + S.map g δ)
  (hne : ∀ {Y Z : C} (f g : Y ⟶ Z) (c : κ), c ≠ δ → S.map f c = S.map g c)

/-- The inclusion of a summand. -/
def summandIncl (A B : C) : ∀ b : Bool, (bif b then A else B) ⟶ A ⊞ B
  | true => biprod.inl
  | false => biprod.inr

/-- The projection to a summand. -/
def summandProj (A B : C) : ∀ b : Bool, A ⊞ B ⟶ (bif b then A else B)
  | true => biprod.fst
  | false => biprod.snd

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] in
theorem summandIncl_proj (A B : C) : ∀ b, summandIncl A B b ≫ summandProj A B b = 𝟙 _
  | true => biprod.inl_fst
  | false => biprod.inr_snd

include hadd hne in
/-- The colours for the label `A ⊞ B` are those for `A` and `B` put together. -/
def labelSplit (A B : C) :
    ColourSplit δ (S.obj (A ⊞ B)) fun b => S.obj (bif b then A else B) where
  incl b c := S.map (summandIncl A B b) c
  proj b c := S.map (summandProj A B b) c
  incl_proj b c := by
    have h := congrFun (S.map_comp (summandIncl A B b) (summandProj A B b)) c
    rw [summandIncl_proj, S.map_id] at h
    exact h.symm
  incl_proj_ne := by
    have h0 : ∀ {Y Z : C}, S.map (0 : Y ⟶ Z) δ = 0 := fun {Y Z} => by
      have h := hadd (0 : Y ⟶ Z) 0
      rwa [add_zero, left_eq_add] at h
    constructor
    · exact (congrFun (S.map_comp _ _) δ).symm.trans ((congrArg (fun f => S.map f δ)
        (biprod.inl_snd : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0)).trans h0)
    · exact (congrFun (S.map_comp _ _) δ).symm.trans ((congrArg (fun f => S.map f δ)
        (biprod.inr_fst : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0)).trans h0)
  total := by
    refine (congrArg₂ (· + ·) (congrFun (S.map_comp _ _) δ).symm
      (congrFun (S.map_comp _ _) δ).symm).trans ?_
    refine (hadd _ _).symm.trans ?_
    refine (congrArg (fun f => S.map f δ) (biprod.total (X := A) (Y := B))).trans ?_
    exact congrFun (S.map_id _) δ
  proj_incl_away b c hc := by
    refine (congrFun (S.map_comp _ _) c).symm.trans ((hne _ (𝟙 _) c hc).trans ?_)
    exact congrFun (S.map_id _) c

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] in
theorem endsHom_eq_tensorListMap {F F' : κ → C} (φ : ∀ a, endObject F a ⟶ endObject F' a) :
    ∀ s, endsHom φ s = tensorListMap φ s
  | [] => rfl
  | a :: s => congrArg (φ a ⊗ₘ ·) (endsHom_eq_tensorListMap φ s)

omit [MonoidalPreadditive C] in
theorem lineIncl_labelSplit (A B : C) (b : Bool) (s : List (TangleEnd κ)) :
    (labelSplit S hadd hne A B).lineIncl b s =
      biMap S (summandProj A B b) (summandIncl A B b) s := by
  refine (endsHom_eq_tensorListMap _ s).trans
    (congrArg (fun η => tensorListMap η s) (funext fun a => ?_))
  obtain ⟨c, _ | _⟩ := a <;> rfl

omit [MonoidalPreadditive C] in
theorem lineProj_labelSplit (A B : C) (b : Bool) (s : List (TangleEnd κ)) :
    (labelSplit S hadd hne A B).lineProj b s =
      biMap S (summandIncl A B b) (summandProj A B b) s := by
  refine (endsHom_eq_tensorListMap _ s).trans
    (congrArg (fun η => tensorListMap η s) (funext fun a => ?_))
  obtain ⟨c, _ | _⟩ := a <;> rfl

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ Y : C, ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
    (endsObject (S.obj Y) s ⟶ endsObject (S.obj Y) t))

/-- A coupon for the label `Y` on lines with two labels. -/
def biBox (Y : C) {s t : List (TangleEnd κ)} (x : Coupon s t) : biLine S Y Y s ⟶ biLine S Y Y t :=
  G Y x

/-- The coupons are dinatural in the label. -/
def IsDinaturalCoupon : Prop :=
  ∀ {Y Z : C} (f : Y ⟶ Z) ⦃s t : List (TangleEnd κ)⦄ (x : Coupon s t),
    biMap S f (𝟙 Y) s ≫ biBox S G Y x ≫ biMap S (𝟙 Y) f t =
      biMap S (𝟙 Z) f s ≫ biBox S G Z x ≫ biMap S f (𝟙 Z) t

variable {S G} (hG : IsDinaturalCoupon S G)

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
include hG in
/-- A dinatural coupon between the two sides of a summand is that of the summand. -/
theorem IsDinaturalCoupon.retract {Y Z : C} {f : Y ⟶ Z} {g : Z ⟶ Y} (hfg : f ≫ g = 𝟙 Y)
    ⦃s t : List (TangleEnd κ)⦄ (x : Coupon s t) :
    biMap S g f s ≫ biBox S G Z x ≫ biMap S f g t = biBox S G Y x := by
  have h := congrArg (fun m => biMap S g (𝟙 Y) s ≫ m ≫ biMap S (𝟙 Y) g t) (hG f x)
  simpa only [Category.assoc, biMap_comp, biMap_comp_assoc, hfg, Category.id_comp, Category.comp_id,
    biMap_id] using h.symm

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
include hG in
/-- An isomorphism of the label passes a dinatural coupon. -/
theorem IsDinaturalCoupon.natural {Y Z : C} (u : Y ≅ Z) ⦃s t : List (TangleEnd κ)⦄
    (x : Coupon s t) :
    biBox S G Y x ≫ biMap S u.inv u.hom t = biMap S u.inv u.hom s ≫ biBox S G Z x := by
  have h := congrArg (fun m => biMap S u.inv (𝟙 Y) s ≫ m ≫ biMap S u.inv (𝟙 Z) t) (hG u.hom x)
  simpa only [Category.assoc, biMap_comp, biMap_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id, biMap_id] using h

variable (S G) in
/-- The morphism of a word for the label `Y` on lines with two labels. -/
def biWord (Y : C) {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)} (h : IsPath s w t) :
    biLine S Y Y s ⟶ biLine S Y Y t :=
  evalPath (S.obj Y) (G Y) w h

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] in
include hG in
/-- An isomorphism of the label passes a word. -/
theorem biMap_biWord {Y Z : C} (u : Y ≅ Z) {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (h : IsPath s w t) :
    biWord S G Y h ≫ biMap S u.inv u.hom t = biMap S u.inv u.hom s ≫ biWord S G Z h := by
  let e : ∀ c, S.obj Y c ≅ S.obj Z c := fun c =>
    ⟨S.map u.hom c, S.map u.inv c, congrFun (S.mapIso u).hom_inv_id c,
      congrFun (S.mapIso u).inv_hom_id c⟩
  have he : ∀ r, (endsObjectMapIso e r).hom = biMap S u.inv u.hom r := fun r => by
    refine (tensorListMapIso_hom _ r).trans
      (congrArg (fun η => tensorListMap η r) (funext fun a => ?_))
    obtain ⟨c, _ | _⟩ := a <;> rfl
  have h' := evalPath_natural (G := G Y) (G' := G Z) e (fun s t x => by
    rw [he, he]
    exact hG.natural u x) w h
  rwa [he, he] at h'

include hG in
/-- The morphism of a word for a summand of the label. -/
theorem biMap_biWord_summand (A B : C) (b : Bool) {s t : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)} (h : IsPath s w t)
    (hG₀ : ∀ ⦃s t : List (TangleEnd κ)⦄ (f : Coupon s t), ∀ M ∈ patterns δ s,
      ∀ N ∈ patterns δ t, (¬ ∃ b, M = constPattern δ b s ∧ N = constPattern δ b t) →
        (labelSplit S hadd hne A B).lineIdem s M ≫ G (A ⊞ B) f ≫
          (labelSplit S hadd hne A B).lineIdem t N = 0)
    (hconst : ∀ Us ∈ chains δ w, IsChain (constPattern δ b s) w Us →
      AgreeAtCoupons δ (constPattern δ b s) w Us → Us = constChain δ b w) :
    biMap S (summandProj A B b) (summandIncl A B b) s ≫ biWord S G (A ⊞ B) h =
      biWord S G (bif b then A else B) h ≫ biMap S (summandProj A B b) (summandIncl A B b) t := by
  have e := lineIncl_evalPath (labelSplit S hadd hne A B) (G (A ⊞ B)) hG₀
    (Gb := fun b => G (bif b then A else B)) (fun b s t x => by
      rw [lineIncl_labelSplit, lineProj_labelSplit]
      exact hG.retract (summandIncl_proj A B b) x) b w h hconst
  rwa [lineIncl_labelSplit, lineIncl_labelSplit] at e

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [BraidedCategory C]
  [Canon.RibbonCategory C] in
include hne in
/-- On a line without ends of the colour `δ` the morphisms of the label do not matter. -/
theorem biMap_congr {t : List (TangleEnd κ)} (ht : ∀ a ∈ t, a.1 ≠ δ) (f f' : Y' ⟶ Y)
    (g g' : Z ⟶ Z') : biMap S f g t = biMap S f' g' t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    refine congrArg₂ (· ⊗ₘ ·) ?_ (ih fun b hb => ht b (List.mem_cons_of_mem _ hb))
    have ha := ht a List.mem_cons_self
    obtain ⟨c, _ | _⟩ := a
    · exact congrArg (fun h : S.obj Y' c ⟶ S.obj Y c => hᘁ) (hne f f' c ha)
    · exact hne g g' c ha

include hadd hne hG in
/-- **The morphism of an opened cycle is dinatural in its label**, at the one pair of ends below
the word. -/
theorem biMap_comp_biWord {A B : C} (g : A ⟶ B) {l r t : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)} (h : IsPath (l ++ (δ, false) :: (δ, true) :: r) w t)
    (hl : ∀ a ∈ l, a.1 ≠ δ) (hr : ∀ a ∈ r, a.1 ≠ δ) (ht : ∀ a ∈ t, a.1 ≠ δ)
    (hG₀ : ∀ ⦃s t : List (TangleEnd κ)⦄ (f : Coupon s t), ∀ M ∈ patterns δ s,
      ∀ N ∈ patterns δ t, (¬ ∃ b, M = constPattern δ b s ∧ N = constPattern δ b t) →
        (labelSplit S hadd hne A B).lineIdem s M ≫ G (A ⊞ B) f ≫
          (labelSplit S hadd hne A B).lineIdem t N = 0)
    (hconst : ∀ b, ∀ Us ∈ chains δ w,
      IsChain (constPattern δ b (l ++ (δ, false) :: (δ, true) :: r)) w Us →
      AgreeAtCoupons δ (constPattern δ b (l ++ (δ, false) :: (δ, true) :: r)) w Us →
        Us = constChain δ b w) :
    biMap S g (𝟙 A) _ ≫ biWord S G A h ≫ biMap S (𝟙 A) g t =
      biMap S (𝟙 B) g _ ≫ biWord S G B h ≫ biMap S g (𝟙 B) t := by
  set s := l ++ (δ, false) :: (δ, true) :: r
  set E := biWord S G (A ⊞ B) h
  -- an endomorphism of square zero, at the two ends of the pair
  let e : A ⊞ B ⟶ A ⊞ B := biprod.fst ≫ g ≫ biprod.inr
  have he : e ≫ e = 0 := by simp [e]
  let u : A ⊞ B ≅ A ⊞ B :=
    ⟨𝟙 _ + e, 𝟙 _ + -e, by simp [he], by simp [he]⟩
  have hu : biMap S (𝟙 _) (𝟙 _ + e) s ≫ E = biMap S (𝟙 _ + e) (𝟙 _) s ≫ E := by
    have h₁ := biMap_biWord hG u h
    rw [biMap_congr (S := S) hne ht u.inv (𝟙 _) u.hom (𝟙 _), biMap_id, Category.comp_id] at h₁
    have h₂ := congrArg (biMap S u.hom (𝟙 _) s ≫ ·) h₁
    simp only [biMap_comp_assoc, Iso.inv_hom_id, Category.id_comp] at h₂
    exact h₂.symm
  have hee : biMap S (𝟙 _) e s ≫ E = biMap S e (𝟙 _) s ≫ E := by
    have h₁ : biMap S (𝟙 (A ⊞ B)) (𝟙 _ + e) s = biMap S (𝟙 _) (𝟙 _) s + biMap S (𝟙 _) e s :=
      biMap_add_right S hadd hne hl hr _ _ _
    have h₂ : biMap S (𝟙 _ + e) (𝟙 (A ⊞ B)) s = biMap S (𝟙 _) (𝟙 _) s + biMap S e (𝟙 _) s :=
      biMap_add_left S hadd hne hl hr _ _ _
    rwa [h₁, h₂, Preadditive.add_comp, Preadditive.add_comp, add_right_inj] at hu
  -- the summands
  have hA : biMap S biprod.fst biprod.inl s ≫ E =
      biWord S G A h ≫ biMap S biprod.fst biprod.inl t :=
    biMap_biWord_summand hadd hne hG A B true h hG₀ (hconst true)
  have hB : biMap S biprod.snd biprod.inr s ≫ E =
      biWord S G B h ≫ biMap S biprod.snd biprod.inr t :=
    biMap_biWord_summand hadd hne hG A B false h hG₀ (hconst false)
  have key : biMap S g (𝟙 A) s ≫ biWord S G A h ≫ biMap S biprod.fst biprod.inl t =
      biMap S (𝟙 B) g s ≫ biWord S G B h ≫ biMap S biprod.snd biprod.inr t := by
    rw [← hA, ← hB, biMap_comp_assoc, biMap_comp_assoc, Category.id_comp, Category.comp_id,
      show biprod.fst ≫ g = e ≫ biprod.snd by simp [e], show g ≫ biprod.inr = biprod.inl ≫ e by
        simp [e]]
    have h₁ := congrArg (biMap S biprod.snd biprod.inl s ≫ ·) hee
    simpa only [biMap_comp_assoc, Category.id_comp, Category.comp_id] using h₁.symm
  have h₁ := congrArg (· ≫ biMap S biprod.inl biprod.snd t) key
  simp only [Category.assoc, biMap_comp] at h₁
  rwa [biMap_congr (S := S) hne ht _ (𝟙 A) _ g, biMap_congr (S := S) hne ht _ g _ (𝟙 B)] at h₁

end Add

end DGGPR

end
