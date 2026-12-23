/-
The rows of a symmetric monoidal bicategory are symmetric monoidal ∞-categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.SymmetricMonoidal
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The rows of a symmetric monoidal bicategory

A 1-cell of a bicategory over a category is universal if composition with it is an equivalence
between the 1-cells over an arrow and those over its composite, with all 2-cells between them.  The
constant chains on a universal 1-cell are universal, and so are the constant chains on the 1-cells
of a product.  So the rows of a bicategory over the category of pointed finite sets with enough
universal 1-cells and products are symmetric monoidal.

* `ComparisonTheorems.TCPresentation.IsUniversalCell`: universal 1-cells.
* `ComparisonTheorems.TCPresentation.Chains.isUniversalCell_const`, `Chains.isProductCone_const`: constant
  chains.
* `ComparisonTheorems.TCPresentation.isSymmetricMonoidal_rowsProj`: the rows are symmetric monoidal.
-/

open CategoryTheory Bicategory Published.HigherCategory.ChainCategory

universe u v w w'

namespace ComparisonTheorems.TCPresentation

section Lift

variable {A : Type*} [Category A] {C : Type*} [Category C] {J : Type*} [Category J] (T : A ⥤ C)
  {P : A → Prop} (hT : ∀ {a a' : A}, P a → P a' → Function.Bijective (T.map : (a ⟶ a') → _))

include hT in
/-- A functor whose values come from a full subcategory on which `T` is fully faithful comes from
there. -/
theorem exists_functor_comp_iso (H : J ⥤ C) (hH : ∀ j, ∃ a, P a ∧ Nonempty (T.obj a ≅ H.obj j)) :
    ∃ G : J ⥤ A, (∀ j, P (G.obj j)) ∧ Nonempty (G ⋙ T ≅ H) := by
  choose a ha k using hH
  let k' := fun j => (k j).some
  choose m hm using fun {i j : J} (f : i ⟶ j) =>
    (hT (ha i) (ha j)).2 ((k' i).hom ≫ H.map f ≫ (k' j).inv)
  let G : J ⥤ A :=
    { obj := a
      map := m
      map_id := fun j => (hT (ha j) (ha j)).1 (by simp [hm])
      map_comp := fun f g => (hT (ha _) (ha _)).1 (by simp [hm]) }
  exact ⟨G, ha, ⟨NatIso.ofComponents k' fun f => by simp [G, hm]⟩⟩

end Lift

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D] {π₀ : B → D}
  (π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)) {x y : B}

/-- A 1-cell `e` is *universal* for a functor `π` to a category if composition with `e` is an
equivalence between the category of the 1-cells over an arrow `b` and the category of the 1-cells
over `π e ≫ b`. -/
structure IsUniversalCell (e : x ⟶ y) : Prop where
  exists_comp_iso {z : B} (h : x ⟶ z) (b : π₀ y ⟶ π₀ z) :
    π e ≫ b = π h → ∃ g : y ⟶ z, π g = b ∧ Nonempty (e ≫ g ≅ h)
  bijective {z : B} (g g' : y ⟶ z) :
    π g = π g' → Function.Bijective fun θ : g ⟶ g' => e ◁ θ

variable {π}

/-- Universal 1-cells are coCartesian. -/
theorem IsUniversalCell.isCoCartesianCell {e : x ⟶ y} (he : IsUniversalCell π e) :
    IsCoCartesianCell π e where
  exists_comp_iso := he.exists_comp_iso
  bijective {z} g g' h := by
    refine ⟨fun θ θ' h' => Iso.ext ((he.bijective g g' h).1 (congrArg Iso.hom h')), fun κ => ?_⟩
    obtain ⟨θ, hθ⟩ := (he.bijective g g' h).2 κ.hom
    obtain ⟨θ', hθ'⟩ := (he.bijective g' g h.symm).2 κ.inv
    simp only at hθ hθ'
    exact ⟨⟨θ, θ', (he.bijective g g rfl).1 (by simp [hθ, hθ']),
      (he.bijective g' g' rfl).1 (by simp [hθ, hθ'])⟩, Iso.ext hθ⟩

namespace Chains

variable {l : SimplexCategory}

/-- The constant chain on a 1-cell. -/
def const (l : SimplexCategory) {x y : B} (e : x ⟶ y) :
    (show Chains B l from x) ⟶ (show Chains B l from y) :=
  (Functor.const (Fin (l.len + 1))).obj e

variable (hπ : ∀ {x y : B} {f g : x ⟶ y}, (f ⟶ g) → π f = π g)

include hπ

/-- The constant chain on a universal 1-cell is universal. -/
theorem isUniversalCell_const {e : x ⟶ y} (he : IsUniversalCell π e) (l : SimplexCategory) :
    IsUniversalCell (B := Chains B l) (π₀ := π₀)
      (fun {x y} (F : Fin (l.len + 1) ⥤ (x.as ⟶ y.as)) => π (F.obj 0)) (const l e) where
  exists_comp_iso {z} H b hb := by
    let H : Fin (l.len + 1) ⥤ (x ⟶ z.as) := H
    obtain ⟨G, hG, ⟨k⟩⟩ := exists_functor_comp_iso (precomp z.as e) (P := fun g => π g = b)
      (fun {g g'} h h' => he.bijective g g' (h.trans h'.symm)) H fun j =>
        he.exists_comp_iso (H.obj j) b (hb.trans (hπ (H.map (homOfLE (Fin.zero_le j)))))
    refine ⟨G, hG 0, ⟨NatIso.ofComponents (fun j => k.app j) fun {i j} f => ?_⟩⟩
    change (𝟙 e ▷ G.obj i ≫ e ◁ G.map f) ≫ k.hom.app j = k.hom.app i ≫ H.map f
    rw [id_whiskerRight, Category.id_comp]
    exact k.hom.naturality f
  bijective {z} G G' h := by
    let G : Fin (l.len + 1) ⥤ (y ⟶ z.as) := G
    let G' : Fin (l.len + 1) ⥤ (y ⟶ z.as) := G'
    have hG : ∀ i j, π (G.obj i) = π (G'.obj j) := fun i j =>
      (hπ (G.map (homOfLE (Fin.zero_le i)))).symm.trans
        (h.trans (hπ (G'.map (homOfLE (Fin.zero_le j)))))
    refine ⟨fun θ θ' h => NatTrans.ext (funext fun j =>
      (he.bijective _ _ (hG j j)).1 (NatTrans.congr_app h j)), fun κ => ?_⟩
    choose m hm using fun j => (he.bijective _ _ (hG j j)).2 (NatTrans.app κ j)
    simp only at hm
    refine ⟨(⟨m, fun i j f => (he.bijective _ _ (hG i j)).1 ?_⟩ : G ⟶ G'), NatTrans.ext (funext hm)⟩
    have h : (𝟙 e ▷ G.obj i ≫ e ◁ G.map f) ≫ e ◁ m j = e ◁ m i ≫ 𝟙 e ▷ G'.obj i ≫ e ◁ G'.map f := by
      rw [hm, hm]
      exact NatTrans.naturality κ f
    simpa using h

/-- The constant chains on the 1-cells of a product are those of a product. -/
theorem isProductCone_const {n : ℕ} {z : Fin n → B} {e : ∀ i, x ⟶ z i} (he : IsProductCone π e)
    (l : SimplexCategory) :
    IsProductCone (B := Chains B l) (π₀ := π₀)
      (fun {x y} (F : Fin (l.len + 1) ⥤ (x.as ⟶ y.as)) => π (F.obj 0)) fun i => const l (e i) where
  exists_comp_iso {y} b H hb := by
    let H (i : Fin n) : Fin (l.len + 1) ⥤ (y.as ⟶ z i) := H i
    obtain ⟨G, hG, ⟨k⟩⟩ := exists_functor_comp_iso
      (Functor.pi' fun i => (postcomposing y.as x (z i)).obj (e i)) (P := fun g => π g = b)
      (fun {g g'} h h' => he.bijective g g' (h.trans h'.symm)) (Functor.pi' H) fun j => by
        obtain ⟨g, hg, k⟩ := he.exists_comp_iso b (fun i => (H i).obj j)
          fun i => (hb i).trans (hπ ((H i).map (homOfLE (Fin.zero_le j))))
        exact ⟨g, hg, ⟨Pi.isoMk fun i => (k i).some⟩⟩
    refine ⟨G, hG 0, fun i => ⟨NatIso.ofComponents (fun j => (Pi.eval _ i).mapIso (k.app j))
      fun {j j'} f => ?_⟩⟩
    change (G.map f ▷ e i ≫ G.obj j' ◁ 𝟙 (e i)) ≫ k.hom.app j' i = k.hom.app j i ≫ (H i).map f
    rw [whiskerLeft_id, Category.comp_id]
    exact congrFun (k.hom.naturality f) i
  bijective {y} G G' h := by
    let G : Fin (l.len + 1) ⥤ (y.as ⟶ x) := G
    let G' : Fin (l.len + 1) ⥤ (y.as ⟶ x) := G'
    have hG : ∀ i j, π (G.obj i) = π (G'.obj j) := fun i j =>
      (hπ (G.map (homOfLE (Fin.zero_le i)))).symm.trans
        (h.trans (hπ (G'.map (homOfLE (Fin.zero_le j)))))
    refine ⟨fun θ θ' h => NatTrans.ext (funext fun j => (he.bijective _ _ (hG j j)).1
      (funext fun i => NatTrans.congr_app (congrFun h i) j)), fun κ => ?_⟩
    choose m hm using fun j => (he.bijective _ _ (hG j j)).2 fun i => NatTrans.app (κ i) j
    have hm := fun j => congrFun (hm j)
    simp only at hm
    refine ⟨(⟨m, fun i j f => (he.bijective _ _ (hG i j)).1 (funext fun q => ?_)⟩ : G ⟶ G'),
      funext fun i => NatTrans.ext (funext fun j => hm j i)⟩
    have h : (G.map f ▷ e q ≫ G.obj j ◁ 𝟙 (e q)) ≫ m j ▷ e q =
        m i ▷ e q ≫ G'.map f ▷ e q ≫ G'.obj j ◁ 𝟙 (e q) := by
      rw [hm, hm]
      exact NatTrans.naturality (κ q) f
    simpa using h

end Chains

open Simplicial SSet InfinityCat Published2.DuskinNerve

section Rows

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  (P : Pseudofunctor B (LocallyDiscrete D))

/-- The arrow below the edge of a chain. -/
theorem rowsProj_app_cellEdge (l : (Fin 1 → SimplexCategory)ᵒᵖ) {x y : Chains B (l.unop 0)}
    (F : x ⟶ y) :
    ((rowsProj P).app l : duskinNerve (Chains B (l.unop 0)) ⟶ nerve D).app _ (cellEdge F) =
      ComposableArrows.mk₁ (baseMap P (Functor.obj F 0)) :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end Rows

/-- **The rows of a symmetric monoidal bicategory are symmetric monoidal ∞-categories.** -/
theorem isSymmetricMonoidal_rowsProj {B : Type v} [Bicategory.{w, w'} B]
    (P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'}))
    (h : ∀ (x : B) {m : FinPtd.{max v w w'}} (φ : (P.obj x).as ⟶ m), ∃ (y : B) (e : x ⟶ y),
      ComposableArrows.mk₁ (baseMap P e) = ComposableArrows.mk₁ φ ∧ IsUniversalCell (baseMap P) e)
    (h' : ∀ (n : ℕ) (x : B), (P.obj x).as = FinPtd.of n → ∃ (z : Fin n → B) (e : ∀ i, x ⟶ z i),
      (∀ i, ComposableArrows.mk₁ (baseMap P (e i)) = ComposableArrows.mk₁ (FinPtd.rho n i)) ∧
        (∀ i, IsUniversalCell (baseMap P) (e i)) ∧ IsProductCone (baseMap P) e)
    (h'' : ∀ (n : ℕ) (z : Fin n → B), (∀ i, (P.obj (z i)).as = FinPtd.of 1) →
      ∃ (x : B) (e : ∀ i, x ⟶ z i), (P.obj x).as = FinPtd.of n ∧
        ∀ i, ComposableArrows.mk₁ (baseMap P (e i)) = ComposableArrows.mk₁ (FinPtd.rho n i) ∧
          IsUniversalCell (baseMap P) (e i)) (l : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsSymmetricMonoidal ((rowsProj P).app l : duskinNerve (Chains B (l.unop 0)) ⟶ NFin) := by
  have hc {x y : B} {e : x ⟶ y} (he : IsUniversalCell (baseMap P) e) :=
    (Chains.isUniversalCell_const (D := FinPtd.{max v w w'})
      (π := fun {x y : B} (f : x ⟶ y) => baseMap P f) (fun θ => baseMap_eq P θ) he
        (l.unop 0)).isCoCartesianCell
  refine isSymmetricMonoidal_of_cells (B := Chains B (l.unop 0)) (rowsProj_app_cellEdge P l)
    (fun x m φ => ?_) (fun n x hx => ?_) fun n z hz => ?_
  · obtain ⟨y, e, he, he'⟩ := h x φ
    exact ⟨y, Chains.const (B := B) (l.unop 0) e, he, hc he'⟩
  · obtain ⟨z, e, he, he', he''⟩ := h' n x hx
    exact ⟨z, fun i => Chains.const (B := B) (l.unop 0) (e i), he, fun i => hc (he' i),
      Chains.isProductCone_const (D := FinPtd.{max v w w'})
        (π := fun {x y : B} (f : x ⟶ y) => baseMap P f) (fun θ => baseMap_eq P θ) he'' (l.unop 0)⟩
  · obtain ⟨x, e, hx, he⟩ := h'' n z hz
    exact ⟨x, fun i => Chains.const (B := B) (l.unop 0) (e i), hx, fun i => ⟨(he i).1, hc (he i).2⟩⟩

end ComparisonTheorems.TCPresentation
