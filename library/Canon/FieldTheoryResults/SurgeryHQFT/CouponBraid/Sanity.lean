import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Tests for closed braids with coupons in a crossed category

* Without coupons the invariant is the trace of the coloured closed braid of
  `DefectTQFT.colouredBraidTrace`.
* A coupon alone has the trace of its morphism moved by the element of its detour, in any
  crossed category.
* On the lines of a crossed module: a coupon with the unit morphism inserted into a strand
  changes nothing, a moved coupon on a crossing moves the whole picture, a strand that passes
  keeps its own label, and of two coupons the left one has the left slots.
-/

namespace FieldTheoryResults.SurgeryHQFT.CouponBraidSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB DefectTQFT
open ReshetikhinTuraev (Component)

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

/-- Putting one strand to the left of a morphism of rows is whiskering by its object. -/
theorem strand_hom (a : G × ι) {r r' : List (G × ι)} (φ : rowObj S V r ⟶ rowObj S V r') :
    (rowAppendIso S V [a] r).hom ≫ (𝟙 _ ⊗ₘ φ) ≫ (rowAppendIso S V [a] r').inv =
      (S.action.F a.1).obj (V a.2) ◁ φ := by
  let Y := (S.action.F a.1).obj (V a.2)
  change (Y ◁ (λ_ _).inv ≫ (α_ Y (𝟙_ C) _).inv) ≫ (𝟙 (Y ⊗ 𝟙_ C) ⊗ₘ φ) ≫
    ((α_ Y (𝟙_ C) _).hom ≫ Y ◁ (λ_ _).hom) = Y ◁ φ
  monoidal

/-- A level of strands alone has the same row above and below. -/
theorem layerTop_strands {m : ℕ} (i : Fin m → List (G × ι)) (g : Fin m → G) :
    ∀ r : List (G × ι), layerTop i g (r.map Sum.inr) = r
  | [] => rfl
  | a :: r => congrArg (a :: ·) (layerTop_strands i g r)

/-- The same for the row below. -/
theorem layerBottom_strands {m : ℕ} (o : Fin m → List (G × ι)) (g : Fin m → G) :
    ∀ r : List (G × ι), layerBottom o g (r.map Sum.inr) = r
  | [] => rfl
  | a :: r => congrArg (a :: ·) (layerBottom_strands o g r)

/-- A level of strands alone is an identity. -/
theorem layerHom_strands {m : ℕ} (i o : Fin m → List (G × ι)) (g : Fin m → G)
    (f : ∀ c, rowObj S V (i c) ⟶ rowObj S V (o c)) : ∀ r : List (G × ι),
    layerHom S V i o g f (r.map Sum.inr) = eqToHom (congrArg (rowObj S V)
      ((layerTop_strands i g r).trans (layerBottom_strands o g r).symm))
  | [] => (eqToHom_refl _ rfl).symm
  | a :: r => by
    change (rowAppendIso S V [a] _).hom ≫ (𝟙 _ ⊗ₘ layerHom S V i o g f (r.map Sum.inr)) ≫
      (rowAppendIso S V [a] _).inv = _
    rw [layerHom_strands i o g f r]
    refine (strand_hom S V a _).trans ?_
    exact MonoidalCategory.whiskerLeft_eqToHom _ _

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **No coupon.**  When only strands pass the level, the invariant is that of the coloured
closed braid. -/
theorem couponBraidTrace_strands {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
    (d : Component w → G) (U : Component w → C) (hU : ∀ c, S.grading.component (d c) (U c))
    (i o : Fin 0 → List (G × Component w)) (g : Fin 0 → G)
    (f : ∀ c, rowObj S U (i c) ⟶ rowObj S U (o c)) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (h : wordRow d w (layerBottom o g ((slotRow w t).map Sum.inr)) =
      layerTop i g ((slotRow w t).map Sum.inr)) :
    couponBraidTrace S U i o g f d hU w ((slotRow w t).map Sum.inr) h =
      colouredBraidTrace S w t d U hU ht := by
  unfold couponBraidTrace colouredBraidTrace
  rw [layerHom_strands, eqToHom_trans]
  have key : ∀ (r : List (G × Component w)) (e : r = slotRow w t) (hr : wordRow d w r = r),
      scalarTrace k (wordHom S d U hU w r ≫ eqToHom (congrArg (rowObj S U) hr)) =
        scalarTrace k (wordHom S d U hU w (slotRow w t) ≫ eqToHom (congrArg (rowObj S U) ht)) := by
    rintro _ rfl hr
    rfl
  exact key _ (layerBottom_strands o g _) (by rw [layerBottom_strands, ht])

/-- **One coupon, no crossing.**  The invariant is the trace of the morphism of the coupon moved
by the element of its detour. -/
theorem couponBraidTrace_single (d : ι → G) (hV : ∀ c, S.grading.component (d c) (V c)) {n : ℕ}
    (r : List (G × ι)) (g : G) (f : rowObj S V r ⟶ rowObj S V r)
    (h : wordRow d ([] : List (Fin (n - 1) × Bool))
        (layerBottom (fun _ : Fin 1 => r) (fun _ => g) [Sum.inl 0]) =
      layerTop (fun _ : Fin 1 => r) (fun _ => g) [Sum.inl 0]) :
    couponBraidTrace S V (fun _ : Fin 1 => r) (fun _ => r) (fun _ => g) (fun _ => f) d hV
        ([] : List (Fin (n - 1) × Bool)) [Sum.inl 0] h =
      scalarTrace k ((S.action.F g).map f) := by
  let s := r.map (moveLabel g)
  let e : rowObj S V (s ++ []) ≅ (S.action.F g).obj (rowObj S V r) :=
    rowAppendIso S V s [] ≪≫ ρ_ _ ≪≫ rowMoveIso S V g r
  have he : layerHom S V (fun _ : Fin 1 => r) (fun _ => r) (fun _ => g) (fun _ => f) [Sum.inl 0] =
      e.hom ≫ (S.action.F g).map f ≫ e.inv := by
    change (rowAppendIso S V s []).hom ≫ (((rowMoveIso S V g r).hom ≫ (S.action.F g).map f ≫
        (rowMoveIso S V g r).inv) ⊗ₘ 𝟙 _) ≫ (rowAppendIso S V s []).inv = _
    simp [e, s, rowObj, Iso.trans]
  unfold couponBraidTrace
  change scalarTrace k (𝟙 _ ≫ eqToHom rfl ≫ layerHom S V (fun _ : Fin 1 => r) (fun _ => r)
    (fun _ => g) (fun _ => f) [Sum.inl 0]) = _
  rw [eqToHom_refl, Category.id_comp]
  erw [Category.id_comp]
  rw [he]
  refine (scalarTrace_comp_comm k e.hom _).trans ?_
  simp

end General

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (deg : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), deg (Φ g a) = g * deg a * g⁻¹)
  (hP : ∀ a b : A, Φ (deg a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (deg a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)
  {ι : Type} (col : ι → A)

/-- The label of the line of a row of lines. -/
theorem rowObj_as : ∀ r : List (G × ι),
    (rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) r).as = (r.map fun a => Φ a.1 (col a.2)).prod
  | [] => rfl
  | a :: r => (congrArg (Φ a.1 (col a.2) * ·) (rowObj_as r)).trans List.prod_cons.symm

/-- Cutting a row in two has the scalar `1`. -/
theorem rowAppendIso_val : ∀ r r' : List (G × ι),
    (rowAppendIso (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) r r').hom.1 = 1 ∧
      (rowAppendIso (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun i => ⟨col i⟩) r r').inv.1 = 1
  | [], _ => ⟨PointedSkel.leftUnitor_inv_val _, PointedSkel.leftUnitor_hom_val _⟩
  | _ :: r, r' =>
    ⟨((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        ((PointedSkel.whiskerLeft_val _ _).trans (rowAppendIso_val r r').1)
        (PointedSkel.associator_inv_val _ _ _))).trans (one_mul 1),
      ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        (PointedSkel.associator_hom_val _ _ _)
        ((PointedSkel.whiskerLeft_val _ _).trans (rowAppendIso_val r r').2))).trans (one_mul 1)⟩

/-- Moving a row has the scalar `1`. -/
theorem rowMoveIso_val (g : G) : ∀ r : List (G × ι),
    (rowMoveIso (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => ⟨col i⟩) g r).hom.1 = 1 ∧
      (rowMoveIso (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃) (fun i => ⟨col i⟩) g r).inv.1 = 1
  | [] => ⟨PointedSkel.action_ε_val Φ g, PointedSkel.action_η_val Φ g⟩
  | _ :: r =>
    ⟨((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        (((PointedSkel.tensorHom_val _ _).trans (congrArg₂ (· * ·)
          (PointedSkel.action_γ_inv_app_val Φ _ _ _) (rowMoveIso_val g r).1)).trans (one_mul 1))
        (PointedSkel.action_μ_val Φ _ _ _))).trans (one_mul 1),
      ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        (PointedSkel.action_δ_val Φ _ _ _)
        (((PointedSkel.tensorHom_val _ _).trans (congrArg₂ (· * ·)
          (PointedSkel.action_γ_hom_app_val Φ _ _ _) (rowMoveIso_val g r).2)).trans
            (one_mul 1)))).trans (one_mul 1)⟩

/-- A level of coupons multiplies their scalars. -/
theorem layerHom_val {m : ℕ} (i o : Fin m → List (G × ι)) (sh : Fin m → G)
    (f : ∀ q, rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) (i q) ⟶ rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) (o q)) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      (layerHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun i => ⟨col i⟩) i o sh f segs).1 =
        ((segs.filterMap Sum.getLeft?).map fun q => (f q).1).prod
  | [] => rfl
  | .inl q :: r => by
    refine ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
      (rowAppendIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col _ _).1
      ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        ((PointedSkel.tensorHom_val _ _).trans (congrArg₂ (· * ·)
          ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
            (rowMoveIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col (sh q) (i q)).1
            ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
              (PointedSkel.action_F_map_val Φ (sh q) (f q))
              (rowMoveIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col (sh q) (o q)).2))))
          (layerHom_val i o sh f r)))
        (rowAppendIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col _ _).2)))).trans ?_
    simp
  | .inr a :: r => by
    refine ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
      (rowAppendIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col _ _).1
      ((PointedSkel.comp_val _ _).trans (congrArg₂ (· * ·)
        ((PointedSkel.tensorHom_val _ _).trans (congrArg₂ (· * ·)
          (PointedSkel.id_val _) (layerHom_val i o sh f r)))
        (rowAppendIso_val deg Φ c hd hP hc₁ hc₂ hc₃ col _ _).2)))).trans ?_
    simp only [one_mul, mul_one]
    rfl

/-- The invariant on lines: the dimension of the row times the scalars of the crossings and of
the coupons. -/
theorem couponBraidTrace_val {m n : ℕ} (i o : Fin m → List (G × ι)) (sh : Fin m → G)
    (f : ∀ q, rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) (i q) ⟶ rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) (o q))
    (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow (fun j => deg (col j)) w (layerBottom o sh segs) = layerTop i sh segs) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun i => ⟨col i⟩) i o sh f (fun j => deg (col j)) (fun _ => rfl) w segs h =
      ((χ ((layerBottom o sh segs).map fun a => Φ a.1 (col a.2)).prod)⁻¹ : kˣ) *
        ((wordHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
            (fun j => deg (col j)) (fun i => ⟨col i⟩) (fun _ => rfl) w
            (layerBottom o sh segs)).1 *
          ((segs.filterMap Sum.getLeft?).map fun q => (f q).1).prod) := by
  let := PointedSkel.charPivotal χ
  have htr : ∀ {X : PointedSkel k A} (φ : X ⟶ X),
      scalarTrace k φ = ((χ X.as)⁻¹ : kˣ) * φ.1 := fun {X} φ => by
    have e : leftTrace φ = ((((χ X.as)⁻¹ : kˣ) : k) * φ.1) • 𝟙 (𝟙_ (PointedSkel k A)) :=
      PointedSkel.hom_ext (by
        rw [PointedSkel.leftTrace_val]; simp [PointedSkel.charPivotal_inv_val])
    unfold scalarTrace
    rw [e]
    exact endScalar_smul_id k (PointedSkel.id_ne_zero _) _
  unfold couponBraidTrace
  rw [htr, rowObj_as, PointedSkel.comp_val, PointedSkel.comp_val, PointedSkel.eqToHom_val,
    one_mul, layerHom_val]

/-- A coupon on one strand: its scalar times the dimension of the colour moved by its detour. -/
theorem couponBraidTrace_moved (g : G) (a : A)
    (f : rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun _ : Unit => ⟨a⟩) [(1, ())] ⟶ rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun _ : Unit => ⟨a⟩) [(1, ())])
    (h : wordRow (fun _ : Unit => deg a) ([] : List (Fin (1 - 1) × Bool))
        (layerBottom (fun _ : Fin 1 => [((1 : G), ())]) (fun _ => g) [Sum.inl 0]) =
      layerTop (fun _ : Fin 1 => [((1 : G), ())]) (fun _ => g) [Sum.inl 0]) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun _ : Unit => ⟨a⟩) (fun _ : Fin 1 => [(1, ())]) (fun _ => [(1, ())])
        (fun _ => g) (fun _ => f) (fun _ => deg a) (fun _ => rfl)
        ([] : List (Fin (1 - 1) × Bool)) [Sum.inl 0] h =
      ((χ (Φ g a))⁻¹ : kˣ) * f.1 := by
  refine (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ (fun _ : Unit => a) _ _ _ _ _ _
    _).trans ?_
  simp [layerBottom, moveLabel, wordHom]

/-- A strand passing to the left of a moved coupon keeps its own label. -/
theorem couponBraidTrace_passing (g t : G) (a b : A)
    (f : rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) [(1, false)] ⟶
      rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun j : Bool => ⟨bif j then a else b⟩) [(1, false)])
    (h : wordRow (fun j : Bool => deg (bif j then a else b)) ([] : List (Fin (2 - 1) × Bool))
        (layerBottom (fun _ : Fin 1 => [((1 : G), false)]) (fun _ => g)
          [Sum.inr (t, true), Sum.inl 0]) =
      layerTop (fun _ : Fin 1 => [((1 : G), false)]) (fun _ => g)
        [Sum.inr (t, true), Sum.inl 0]) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) (fun _ : Fin 1 => [(1, false)])
        (fun _ => [(1, false)]) (fun _ => g) (fun _ => f)
        (fun j => deg (bif j then a else b)) (fun _ => rfl)
        ([] : List (Fin (2 - 1) × Bool)) [Sum.inr (t, true), Sum.inl 0] h =
      ((χ (Φ t a))⁻¹ : kˣ) * ((χ (Φ g b))⁻¹ : kˣ) * f.1 := by
  refine (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ (fun j : Bool => bif j then a else b)
    _ _ _ _ _ _ _).trans ?_
  change ((χ (Φ t a * (Φ (g * 1) b * 1)))⁻¹ : kˣ) * ((1 : k) * (f.1 * 1)) = _
  simp [mul_comm]

/-- The scalar of a positive crossing at the left of a row. -/
theorem crossing_val (p q : G × ι) (r : List (G × ι)) :
    (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j => deg (col j)) (fun i => ⟨col i⟩) (fun _ => rfl) 0 true
      (p :: q :: r)).1 = (c (Φ p.1 (col p.2)) (Φ q.1 (col q.2)) : k) := by
  have assoc : ∀ {X Y X' Y' R : PointedSkel k A} (φ : X ⊗ Y ⟶ X' ⊗ Y'),
      ((α_ X Y R).inv ≫ φ ▷ R ≫ (α_ X' Y' R).hom).1 = φ.1 := fun φ => by simp
  refine (assoc _).trans ((PointedSkel.comp_val _ _).trans ?_)
  exact (congrArg (_ * ·) ((PointedSkel.whiskerRight_val _ _).trans rfl)).trans (mul_one _)

/-- A coupon with two inputs over a crossing: moved by `g`, it moves both colours, and the
crossing keeps the scalar of the unmoved colours. -/
theorem couponBraidTrace_crossing (g : G) (a b : A)
    (f : rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) [(deg a, false), (1, true)] ⟶
      rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun j : Bool => ⟨bif j then a else b⟩) [(1, true), (1, false)])
    (h : wordRow (fun j : Bool => deg (bif j then a else b))
        ([(0, true)] : List (Fin (2 - 1) × Bool))
        (layerBottom (fun _ : Fin 1 => [((1 : G), true), (1, false)]) (fun _ => g) [Sum.inl 0]) =
      layerTop (fun _ : Fin 1 => [(deg a, false), ((1 : G), true)]) (fun _ => g) [Sum.inl 0]) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩)
        (fun _ : Fin 1 => [(deg a, false), (1, true)]) (fun _ => [(1, true), (1, false)])
        (fun _ => g) (fun _ => f) (fun j => deg (bif j then a else b)) (fun _ => rfl)
        ([(0, true)] : List (Fin (2 - 1) × Bool)) [Sum.inl 0] h =
      ((χ (Φ g (a * b)))⁻¹ : kˣ) * ((c a b : k) * f.1) := by
  refine (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ (fun j : Bool => bif j then a else b)
    _ _ _ _ _ _ _).trans ?_
  change ((χ (Φ (g * 1) a * (Φ (g * 1) b * 1)))⁻¹ : kˣ) *
    (((1 : k) * (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => deg (bif j then a else b))
      (fun j : Bool => ⟨bif j then a else b⟩) (fun _ => rfl) 0 true
      ((g * 1, true) :: (g * 1, false) :: [])).1) * (f.1 * 1)) = _
  rw [one_mul, mul_one f.1]
  refine (congrArg (_ * ·) (congrArg (· * _)
    (crossing_val deg Φ c hd hP hc₁ hc₂ hc₃ (fun j : Bool => bif j then a else b) _ _ _))).trans ?_
  simp [hc₃]

/-- Two coupons of two strands each, with a crossing on the left: it is a crossing of the strands
of the first coupon along the page, and carries the scalar of their colour. -/
theorem couponBraidTrace_twoCoupons (a b : A)
    (f₀ : rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) [(1, true), (1, true)] ⟶
      rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun j : Bool => ⟨bif j then a else b⟩) [(1, true), (1, true)])
    (f₁ : rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) [(1, false), (1, false)] ⟶
      rowObj (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun j : Bool => ⟨bif j then a else b⟩) [(1, false), (1, false)])
    (h : wordRow (fun j : Bool => deg (bif j then a else b))
        ([(0, true)] : List (Fin (4 - 1) × Bool))
        (layerBottom ![[((1 : G), true), (1, true)], [(1, false), (1, false)]] (fun _ => 1)
          [Sum.inl 0, Sum.inl 1]) =
      layerTop ![[((1 : G), true), (1, true)], [(1, false), (1, false)]] (fun _ => 1)
        [Sum.inl 0, Sum.inl 1]) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩)
        ![[((1 : G), true), (1, true)], [(1, false), (1, false)]]
        ![[((1 : G), true), (1, true)], [(1, false), (1, false)]] (fun _ => 1)
        (Fin.cons f₀ (Fin.cons f₁ finZeroElim))
        (fun j => deg (bif j then a else b)) (fun _ => rfl)
        ([(0, true)] : List (Fin (4 - 1) × Bool)) [Sum.inl 0, Sum.inl 1] h =
      ((χ (a * a * (b * b)))⁻¹ : kˣ) * ((c a a : k) * (f₀.1 * f₁.1)) := by
  refine (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ (fun j : Bool => bif j then a else b)
    _ _ _ _ _ _ _).trans ?_
  change ((χ (Φ (1 * 1) a * (Φ (1 * 1) a * (Φ (1 * 1) b * (Φ (1 * 1) b * 1)))))⁻¹ : kˣ) *
    (((1 : k) * (crossHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => deg (bif j then a else b))
      (fun j : Bool => ⟨bif j then a else b⟩) (fun _ => rfl) 0 true
      ((1 * 1, true) :: (1 * 1, true) :: [(1 * 1, false), (1 * 1, false)])).1) *
        (f₀.1 * (f₁.1 * 1))) = _
  rw [mul_one (1 : G), one_mul, mul_one f₁.1]
  refine (congrArg (_ * ·) (congrArg (· * _)
    (crossing_val deg Φ c hd hP hc₁ hc₂ hc₃ (fun j : Bool => bif j then a else b) _ _ _))).trans ?_
  simp [mul_assoc]

/-- **Stabilisation.**  A coupon with the unit morphism inserted into the first strand of a
full twist of two strands does not change the invariant. -/
theorem couponBraidTrace_stabilise (a b : A)
    (h : wordRow (fun j : Bool => deg (bif j then a else b))
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (layerBottom (fun _ : Fin 1 => [((1 : G), true)]) (fun _ => 1)
          [Sum.inl 0, Sum.inr (1, false)]) =
      layerTop (fun _ : Fin 1 => [((1 : G), true)]) (fun _ => 1)
        [Sum.inl 0, Sum.inr (1, false)])
    (h' : wordRow (fun j : Bool => deg (bif j then a else b))
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (layerBottom Fin.elim0 Fin.elim0 [Sum.inr ((1 : G), true), Sum.inr (1, false)]) =
      layerTop Fin.elim0 Fin.elim0 [Sum.inr ((1 : G), true), Sum.inr (1, false)]) :
    letI := PointedSkel.charPivotal χ
    couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
        (fun j : Bool => ⟨bif j then a else b⟩) (fun _ : Fin 1 => [(1, true)])
        (fun _ => [(1, true)]) (fun _ => 1) (fun _ => 𝟙 _)
        (fun j => deg (bif j then a else b)) (fun _ => rfl)
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        [Sum.inl 0, Sum.inr (1, false)] h =
      couponBraidTrace (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
          (fun j : Bool => ⟨bif j then a else b⟩) Fin.elim0 Fin.elim0 Fin.elim0
        (fun q => q.elim0) (fun j => deg (bif j then a else b)) (fun _ => rfl)
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        [Sum.inr (1, true), Sum.inr (1, false)] h' := by
  refine (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ (fun j : Bool => bif j then a else b)
    _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (couponBraidTrace_val deg Φ c hd hP hc₁ hc₂ hc₃ χ
    (fun j : Bool => bif j then a else b) Fin.elim0 Fin.elim0 Fin.elim0 (fun q => q.elim0)
    ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
    [Sum.inr (1, true), Sum.inr (1, false)] h').symm
  have key : ∀ r : List (G × Bool), r = [(1, true), (1, false)] →
      ((χ (r.map fun p => Φ p.1 (bif p.2 then a else b)).prod)⁻¹ : kˣ) *
        ((wordHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
            (fun j : Bool => deg (bif j then a else b))
          (fun j : Bool => ⟨bif j then a else b⟩) (fun _ => rfl)
          ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) r).1 * (1 * 1)) =
      ((χ ([((1 : G), true), (1, false)].map fun p => Φ p.1 (bif p.2 then a else b)).prod)⁻¹ : kˣ) *
        ((wordHom (PointedSkel.crossed deg Φ c hd hP hc₁ hc₂ hc₃)
            (fun j : Bool => deg (bif j then a else b))
          (fun j : Bool => ⟨bif j then a else b⟩) (fun _ => rfl)
          ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) [(1, true), (1, false)]).1 * 1) := by
    rintro _ rfl
    rw [mul_one (1 : k)]
  exact key [(1 * 1, true), (1, false)] (by rw [mul_one])

end Pointed

section Examples

/-- The pair of the lines `ℤ` in degree `1` of the group with two elements, which inverts them,
with the pivotal character `2 ^ ·`: a coupon moved by the non-trivial element has the dimension
`2` of the inverse line, where the unmoved line has `1 / 2`. -/
theorem couponBraidTrace_moved_example :
    ∃ (Φ : ℤˣ →* MulAut (Multiplicative ℤ))
      (hd : ∀ (g : ℤˣ) (a : Multiplicative ℤ), (1 : Multiplicative ℤ →* ℤˣ) (Φ g a) =
        g * (1 : Multiplicative ℤ →* ℤˣ) a * g⁻¹)
      (hP : ∀ a b : Multiplicative ℤ, Φ ((1 : Multiplicative ℤ →* ℤˣ) a) b * a = a * b)
      (χ : Multiplicative ℤ →* ℚˣ)
      (f : rowObj (PointedSkel.crossed 1 Φ (fun _ _ => (1 : ℚˣ)) hd hP
            (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl))
          (fun _ : Unit => ⟨Multiplicative.ofAdd 1⟩) [(1, ())] ⟶
        rowObj (PointedSkel.crossed 1 Φ (fun _ _ => (1 : ℚˣ)) hd hP
            (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl))
          (fun _ : Unit => ⟨Multiplicative.ofAdd 1⟩) [(1, ())])
      (h : wordRow (fun _ : Unit => (1 : Multiplicative ℤ →* ℤˣ) (Multiplicative.ofAdd 1))
          ([] : List (Fin (1 - 1) × Bool))
          (layerBottom (fun _ : Fin 1 => [((1 : ℤˣ), ())]) (fun _ => -1) [Sum.inl 0]) =
        layerTop (fun _ : Fin 1 => [((1 : ℤˣ), ())]) (fun _ => -1) [Sum.inl 0]),
      letI := PointedSkel.charPivotal χ
      couponBraidTrace (PointedSkel.crossed 1 Φ (fun _ _ => (1 : ℚˣ)) hd hP
            (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl))
          (fun _ : Unit => ⟨Multiplicative.ofAdd 1⟩) (fun _ : Fin 1 => [(1, ())])
          (fun _ => [(1, ())]) (fun _ => -1) (fun _ => f)
          (fun _ => (1 : Multiplicative ℤ →* ℤˣ) (Multiplicative.ofAdd 1)) (fun _ => rfl)
          ([] : List (Fin (1 - 1) × Bool)) [Sum.inl 0] h = 2 := by
  let inv : MulAut (Multiplicative ℤ) := MulEquiv.inv (Multiplicative ℤ)
  let Φ : ℤˣ →* MulAut (Multiplicative ℤ) :=
    { toFun := fun g => if g = 1 then 1 else inv
      map_one' := by simp
      map_mul' := fun g h => by
        rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
        · simp
        · simp
        · simp
        · ext a
          simp [inv] }
  refine ⟨Φ, fun g a => by simp, fun a b => by simp [mul_comm],
    zpowersHom ℚˣ (Units.mk0 2 two_ne_zero), 𝟙 _, rfl, ?_⟩
  refine (couponBraidTrace_moved 1 Φ _ _ _ _ _ _ _ (-1) (Multiplicative.ofAdd 1) _ _).trans ?_
  simp [Φ, inv, zpowersHom_apply]

end Examples

end FieldTheoryResults.SurgeryHQFT.CouponBraidSanity
