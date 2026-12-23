/-
Coupons of planar networks of a Frobenius object that read as paths of pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponReads

/-!
# Coupons that read as pieces

The morphism of a coupon with all legs coloured by a Frobenius object may read, at the start of any
row, as a path of pieces that gives all its legs one colour.  Then it does so between passive
strands.  Products and coproducts are such morphisms, and so are the vertices and edges of the
network of a Frobenius object.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.ReadsAsPieces`: coupons that read as paths of pieces.

## Main results

* `DefectTQFT.FrobeniusNetwork.readsAsPieces_mul`,
  `DefectTQFT.FrobeniusNetwork.readsAsPieces_comul`: products and coproducts.
* `DefectTQFT.FrobeniusNetwork.IsNetworkCoupon.readsAsPieces`: vertices and edges.
* `DefectTQFT.FrobeniusNetwork.ReadsAsPieces.exists_path_of_eq`: the path between passive strands.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of two factors into one, beside a row, carried to tensor powers. -/
theorem merge_tensorHom {A R R' : C} (m : A ⊗ A ⟶ A) (r : R ⟶ R') :
    ((A ◁ (A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ C) R).inv) ≫ (α_ A (A ⊗ 𝟙_ C) R).inv) ≫
        (A ◁ (ρ_ A).hom ≫ m ≫ (ρ_ A).inv) ▷ R ≫ (α_ A (𝟙_ C) R).hom ≫ A ◁ (λ_ R).hom) ≫ A ◁ r =
      A ◁ (A ◁ r) ≫ (α_ A A R').inv ≫ m ▷ R' := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [← Category.assoc]
  congr 1
  monoidal

/-- A morphism of one factor into two, beside a row, carried to tensor powers. -/
theorem split_tensorHom {A R R' : C} (d : A ⟶ A ⊗ A) (r : R ⟶ R') :
    ((A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ C) R).inv) ≫ ((ρ_ A).hom ≫ d ≫ A ◁ (ρ_ A).inv) ▷ R ≫
        (α_ A (A ⊗ 𝟙_ C) R).hom ≫ A ◁ ((α_ A (𝟙_ C) R).hom ≫ A ◁ (λ_ R).hom)) ≫ A ◁ (A ◁ r) =
      A ◁ r ≫ d ▷ R' ≫ (α_ A A R').hom := by
  rw [whisker_exchange_assoc, associator_naturality_right]
  simp only [← Category.assoc]
  congr 1
  monoidal

variable [RightRigidCategory C] (A : C) [FrobeniusObj A]

/-- The product at the start of a row reads as a product there. -/
theorem reads_mul (r : List Bool)
    {g : tensorList ((row A [true, true]).map signedObj) ⟶
      tensorList ((row A [true]).map signedObj)} (hg : g = μ[A]) :
    Reads A (v := row A (true :: true :: r)) (w := row A (true :: r))
      (couponSlab A (couponHom A g) [] r)
        ((Path.snoc (.nil : Path (r.length + 1 + 1) _) (.merge r.length)).eval A) := by
  subst hg
  refine reads_of_comp_eq A (l := true :: true :: r) (m := true :: r) ?_
  refine Eq.trans ?_ ((merge_tensorHom μ[A] (rowIso A r).hom).trans ?_)
  · show ((A ◁ (A ◁ (λ_ _).inv ≫ (α_ A (𝟙_ C) _).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
      ((A ◁ ((A ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ A).hom) ≫ 𝟙 _) ≫ μ[A] ≫ (ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C)) ▷ _ ≫
        ((α_ A (𝟙_ C) _).hom ≫ A ◁ (λ_ _).hom)) ≫ (𝟙 A ⊗ₘ (rowIso A r).hom) = _
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id, id_tensorHom,
      Category.assoc]
  · show _ = (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (rowIso A r).hom)) ≫ 𝟙 _ ≫ (α_ A A (pow A r.length)).inv ≫ μ[A] ▷ _
    simp only [id_tensorHom, Category.id_comp]

/-- The coproduct at the start of a row reads as a coproduct there. -/
theorem reads_comul (r : List Bool)
    {g : tensorList ((row A [true]).map signedObj) ⟶
      tensorList ((row A [true, true]).map signedObj)} (hg : g = Δ[A]) :
    Reads A (v := row A (true :: r)) (w := row A (true :: true :: r))
      (couponSlab A (couponHom A g) [] r)
        ((Path.snoc (.nil : Path (r.length + 1) _) (.split r.length)).eval A) := by
  subst hg
  refine reads_of_comp_eq A (l := true :: r) (m := true :: true :: r) ?_
  refine Eq.trans ?_ ((split_tensorHom Δ[A] (rowIso A r).hom).trans ?_)
  · show ((A ◁ (λ_ _).inv ≫ (α_ A (𝟙_ C) _).inv) ≫
      ((A ◁ 𝟙 (𝟙_ C) ≫ (ρ_ A).hom) ≫ Δ[A] ≫ 𝟙 _ ≫ A ◁ ((ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C))) ▷ _ ≫
        (α_ A (A ⊗ 𝟙_ C) _).hom ≫ A ◁ ((α_ A (𝟙_ C) _).hom ≫ A ◁ (λ_ _).hom)) ≫
          (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (rowIso A r).hom)) = _
    simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id, id_tensorHom,
      Category.assoc]
  · show _ = (𝟙 A ⊗ₘ (rowIso A r).hom) ≫ 𝟙 _ ≫ Δ[A] ▷ _ ≫ (α_ A A (pow A r.length)).hom
    simp only [id_tensorHom, Category.id_comp]

open Classical in
/-- The morphism `f` of a coupon with `p` legs at the bottom and `q` on top reads, at the start of
any row, as a path of pieces that gives all its legs one colour. -/
def ReadsAsPieces (p q : ℕ) (f : Arrow C) : Prop :=
  ∀ (r : List Bool) (g : tensorList ((row A (List.replicate p true)).map signedObj) ⟶
      tensorList ((row A (List.replicate q true)).map signedObj)), Arrow.mk g = f →
    ∃ π : Path (List.replicate p true ++ r).length (List.replicate q true ++ r).length,
      Reads A (couponSlab A (couponHom A g) [] r) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits 0 p q (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0

/-- The product reads as pieces. -/
theorem readsAsPieces_mul : ReadsAsPieces A 2 1 (Arrow.mk μ[A]) := by
  intro r g e
  refine ⟨.snoc .nil (.merge r.length), reads_mul A r ((Arrow.mk_inj _ _).1 e), fun H T => ?_⟩
  obtain ⟨a, H₁, rfl⟩ := exists_eq_col H
  obtain ⟨b, h, rfl⟩ := exists_eq_col H₁
  obtain ⟨c, t, rfl⟩ := exists_eq_col T
  have eH : List.ofFn (ofCol (n := r.length + 1 + 1) (a, b, h)) = a :: b :: List.ofFn (ofCol h) :=
    (ofFn_ofCol_cons _ _).trans (congrArg _ (ofFn_ofCol_cons _ _))
  have eT : List.ofFn (ofCol (n := r.length + 1) (c, t)) = c :: List.ofFn (ofCol t) :=
    ofFn_ofCol_cons _ _
  show (if @Eq (Bool × Bool × Col r.length) (c, c, t) (a, b, h) then 1 else 0) = _
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro e
    obtain ⟨rfl, rfl, rfl⟩ : c = a ∧ c = b ∧ t = h := by simpa using e
    exact ⟨[], List.ofFn (ofCol t), c, rfl, eH, eT⟩
  · rintro ⟨L, R, x, hL, hα, hβ⟩
    obtain rfl := List.length_eq_zero_iff.1 hL
    have h1 := eH.symm.trans hα
    have h2 := eT.symm.trans hβ
    simp only [List.nil_append, List.replicate, List.cons_append, List.cons.injEq] at h1 h2
    obtain ⟨rfl, rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    rw [ofFn_ofCol_injective (h2.trans h1.symm)]

/-- The coproduct reads as pieces. -/
theorem readsAsPieces_comul : ReadsAsPieces A 1 2 (Arrow.mk Δ[A]) := by
  intro r g e
  refine ⟨.snoc .nil (.split r.length), reads_comul A r ((Arrow.mk_inj _ _).1 e), fun H T => ?_⟩
  obtain ⟨c, t, rfl⟩ := exists_eq_col H
  obtain ⟨a, T₁, rfl⟩ := exists_eq_col T
  obtain ⟨b, h, rfl⟩ := exists_eq_col T₁
  have eT : List.ofFn (ofCol (n := r.length + 1 + 1) (a, b, h)) = a :: b :: List.ofFn (ofCol h) :=
    (ofFn_ofCol_cons _ _).trans (congrArg _ (ofFn_ofCol_cons _ _))
  have eH : List.ofFn (ofCol (n := r.length + 1) (c, t)) = c :: List.ofFn (ofCol t) :=
    ofFn_ofCol_cons _ _
  show (if a = b then (if @Eq (Bool × Col r.length) (a, h) (c, t) then 1 else 0) else 0) = _
  rw [← ite_and]
  congr 1
  rw [eq_iff_iff]
  constructor
  · rintro ⟨rfl, e⟩
    obtain ⟨rfl, rfl⟩ : a = c ∧ h = t := by simpa using e
    exact ⟨[], List.ofFn (ofCol h), a, rfl, eH, eT⟩
  · rintro ⟨L, R, x, hL, hα, hβ⟩
    obtain rfl := List.length_eq_zero_iff.1 hL
    have h1 := eH.symm.trans hα
    have h2 := eT.symm.trans hβ
    simp only [List.nil_append, List.replicate, List.cons_append, List.cons.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, rfl, h2⟩ := h2
    rw [ofFn_ofCol_injective (h1.trans h2.symm)]
    exact ⟨rfl, rfl⟩

open Classical in
/-- A coupon that reads as pieces, between passive strands. -/
theorem ReadsAsPieces.exists_path {p q : ℕ} {f : Arrow C} (hf : ReadsAsPieces A p q f)
    (g : tensorList ((row A (List.replicate p true)).map signedObj) ⟶
      tensorList ((row A (List.replicate q true)).map signedObj)) (hg : Arrow.mk g = f)
    (r : List Bool) : ∀ l : List Bool,
    ∃ π : Path (l ++ (List.replicate p true ++ r)).length
        (l ++ (List.replicate q true ++ r)).length,
      Reads A (couponSlab A (couponHom A g) l r) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits l.length p q (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0
  | [] => hf r g hg
  | c :: l => by
    obtain ⟨π, hπ, hk⟩ := hf.exists_path g hg r l
    refine ⟨π.cons, ?_, fun H T => ?_⟩
    · rw [Path.eval_cons]
      exact hπ.cons A c
    · obtain ⟨a', H, rfl⟩ := exists_eq_col H
      obtain ⟨b', T, rfl⟩ := exists_eq_col T
      refine (Path.kernel_cons π a' b' H T).trans ?_
      erw [hk H T, ofFn_ofCol_cons a' H, ofFn_ofCol_cons b' T]
      simp only [List.length_cons, couponAdmits_cons, ite_and]

open Classical in
/-- A coupon that reads as pieces, between passive strands, for words given up to equality. -/
theorem ReadsAsPieces.exists_path_of_eq {p q : ℕ} {f : Arrow C} (hf : ReadsAsPieces A p q f)
    {VX VY wl wa wb wr : List (C × Bool)} {l r : List Bool} (el : wl = row A l)
    (ea : wa = row A (List.replicate p true)) (eb : wb = row A (List.replicate q true))
    (er : wr = row A r) (eX : VX = wl ++ (wa ++ wr)) (eY : VY = wl ++ (wb ++ wr))
    (g : tensorList (wa.map signedObj) ⟶ tensorList (wb.map signedObj)) (hg : Arrow.mk g = f) :
    ∃ π : Path VX.length VY.length,
      Reads A ((castIso signedObj eX).hom ≫
        listWhiskerLeft signedObj wl ((appIso signedObj wa wr).hom ≫
          ((tensorListIso signedObj wa).inv ≫ g ≫ (tensorListIso signedObj wb).hom) ▷
            listObj signedObj wr ≫ (appIso signedObj wb wr).inv) ≫
        (castIso signedObj eY).inv) (π.eval A) ∧
      ∀ H T, π.kernel H T = if CouponAdmits l.length p q (List.ofFn (ofCol H))
        (List.ofFn (ofCol T)) then 1 else 0 := by
  subst el ea eb er eX eY
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  exact exists_path_cast A (by simp [row]) (by simp [row]) (CouponAdmits l.length p q)
    (hf.exists_path A g hg r l)

/-- The vertices of the network read as pieces. -/
theorem readsAsPieces_fan (n : ℕ) : ReadsAsPieces A 0 (n + 1) (Arrow.mk (fan A n)) := by
  intro r g hg
  obtain ⟨π, hπ, hk⟩ := exists_path_coupon_start A [] _ g (Or.inl ⟨n, rfl, rfl, hg⟩) r
  exact ⟨π, hπ, fun H T => by rw [hk, List.length_nil, List.length_replicate]⟩

/-- The edges of the network read as pieces. -/
theorem readsAsPieces_pairing : ReadsAsPieces A 2 0 (Arrow.mk (pairing A)) :=
  fun r g hg => exists_path_coupon_start A [true, true] [] g (Or.inr ⟨rfl, rfl, hg⟩) r

variable {A}

/-- Vertices and edges read as pieces. -/
theorem IsNetworkCoupon.readsAsPieces {X Y : Boundary C} {D : Diagram X Y}
    {c : Fin D.graph.coupons} (h : IsNetworkCoupon A D c) :
    ReadsAsPieces A (D.graph.legs c false).length (D.graph.legs c true).length
      (Arrow.mk (D.colouring.coupon c)) := by
  rcases h with ⟨n, rs, hn, h₁, h₂, h₃⟩ | ⟨a, b, h₁, h₂, h₃⟩
  · rw [h₁, h₂, h₃, List.length_map, hn]
    exact readsAsPieces_fan A n
  · rw [h₁, h₂, h₃]
    exact readsAsPieces_pairing A

end DefectTQFT.FrobeniusNetwork
