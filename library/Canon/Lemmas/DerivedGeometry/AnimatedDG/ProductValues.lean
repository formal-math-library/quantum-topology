import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Products of animated algebras are formed value by value

Finite products in the homotopy category of animated algebras are products of the spaces of
values, as the product of product-preserving functors to spaces preserves products.

## Main results

* `InfinityCat.homotopyHom_eq_of_map_ι`: classes of edges of a full simplicial subset are
  detected in the ambient quasicategory.
* `DerivedGeometry.isProductPreservingAlgebra_lift_map`: products of product-preserving functors.
* `DerivedGeometry.animatedAlgebras.nonempty_isLimit_fan_values`: products are formed value by
  value.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Limits Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}} {P : Set (X _⦋0⦌)}

/-- An edge between vertices of a full simplicial subset, as an edge of that subset. -/
def edgeOfFullSubcomplex {a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (e : SSet.Edge a.1 b.1) : SSet.Edge a b :=
  SSet.Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 a.2)
      ((vertex_mem_fullSubcomplex_iff _).1 b.2)⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

/-- Classes of edges of a full simplicial subset are detected in the ambient quasicategory. -/
theorem homotopyHom_eq_of_map_ι [Quasicategory X] {a b : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    (e e' : SSet.Edge a b)
    (h : homotopyHom (e.map (fullSubcomplex X P).ι) =
      homotopyHom (e'.map (fullSubcomplex X P).ι)) :
    homotopyHom e = homotopyHom e' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fullSubcomplex X P).ι)
    (SSet.Edge.id _) (e'.map (fullSubcomplex X P).ι)).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  have hs : s.simplex ∈ (fullSubcomplex X P).obj (op ⦋2⦌) := by
    intro v
    obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    have face : ∀ (i : Fin 2) (l : Fin 3), l.succAbove (i.succAbove 0) = j →
        X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op s.simplex = X.δ i (X.δ l s.simplex) := by
      intro i l hil
      rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ j =
          SimplexCategory.δ i ≫ SimplexCategory.δ l from by
        ext m; fin_cases m; exact (congrArg Fin.val hil).symm]
      exact Functor.map_comp_apply X (SimplexCategory.δ l).op (SimplexCategory.δ i).op _
    fin_cases j
    · rw [face 1 2 rfl, s.d₂, (e.map (fullSubcomplex X P).ι).src_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 a.2
    · rw [face 0 2 rfl, s.d₂, (e.map (fullSubcomplex X P).ι).tgt_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 b.2
    · rw [face 0 0 rfl, s.d₀, (SSet.Edge.id _).tgt_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 b.2
  have r : SSet.Edge.CompStruct e (SSet.Edge.id b) e' :=
    SSet.Edge.CompStruct.mk ⟨s.simplex, hs⟩ (Subtype.ext s.d₂)
      (Subtype.ext (s.d₀.trans rfl)) (Subtype.ext s.d₁)
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk r.toTruncated))

/-- The product of two homotopy equivalences is one. -/
theorem IsHomotopyEquivalence.tensorHom {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : IsHomotopyEquivalence f) (hg : IsHomotopyEquivalence g) :
    IsHomotopyEquivalence (f ⊗ₘ g) := by
  have key : ∀ {A B A' B' : SSet.{u}} {f f' : A ⟶ B} {g g' : A' ⟶ B'} (_ : SSet.Homotopy f f')
      (_ : SSet.Homotopy g g'), Nonempty (SSet.Homotopy (f ⊗ₘ g) (f' ⊗ₘ g')) := by
    intro A B A' B' f f' g g' H H'
    refine ⟨{ h := lift ((fst A A' ▷ _) ≫ H.h) ((snd A A' ▷ _) ≫ H'.h)
              h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · rw [comp_lift, ι₀_comp_assoc, ι₀_comp_assoc, H.h₀, H'.h₀]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · rw [comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, H.h₁, H'.h₁]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim
  obtain ⟨r, ⟨h₁⟩, ⟨h₂⟩⟩ := hf
  obtain ⟨r', ⟨h₁'⟩, ⟨h₂'⟩⟩ := hg
  refine ⟨r ⊗ₘ r', ?_, ?_⟩
  · have := key h₁ h₁'
    rwa [← tensorHom_comp_tensorHom, id_tensorHom_id] at this
  · have := key h₂ h₂'
    rwa [← tensorHom_comp_tensorHom, id_tensorHom_id] at this

/-- Pairs of maps that are homotopy equivalences to products have products that are one. -/
theorem IsHomotopyEquivalence.lift_tensorHom {Z Z' A A' B B' : SSet.{u}} {a : Z ⟶ A} {b : Z ⟶ B}
    {a' : Z' ⟶ A'} {b' : Z' ⟶ B'} (h : IsHomotopyEquivalence (lift a b))
    (h' : IsHomotopyEquivalence (lift a' b')) :
    IsHomotopyEquivalence (lift (a ⊗ₘ a') (b ⊗ₘ b')) := by
  let mid : (A ⊗ B) ⊗ (A' ⊗ B') ≅ (A ⊗ A') ⊗ (B ⊗ B') :=
    { hom := lift (fst _ _ ⊗ₘ fst _ _) (snd _ _ ⊗ₘ snd _ _)
      inv := lift (fst _ _ ⊗ₘ fst _ _) (snd _ _ ⊗ₘ snd _ _) }
  exact (h.tensorHom h').of_arrow_iso (Iso.refl _) mid (by
    apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [mid])

end InfinityCat

namespace DerivedGeometry

section values

variable {C : Type} [Category.{u} C] (g h : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- A product of conjugates is the conjugate of the product. -/
theorem tensorHom_eqToHom_conj {X X' Y Y' Z Z' W W' : SSet.{u}} (m : X ⟶ Y) (n : Z ⟶ W)
    (p : X' = X) (q : Y = Y') (r : Z' = Z) (t : W = W') :
    (eqToHom p ≫ m ≫ eqToHom q) ⊗ₘ (eqToHom r ≫ n ≫ eqToHom t) =
      eqToHom (congrArg₂ (· ⊗ ·) p r) ≫ (m ⊗ₘ n) ≫ eqToHom (congrArg₂ (· ⊗ ·) q t) := by
  subst p q r t
  simp

/-- The maps of spaces of a product of functors are products of maps. -/
theorem spaceMap_lift_map {a b : C} (f : a ⟶ b) :
    spaceMap (lift g h ≫ SpacesProduct.map) f = (spaceMap g f ⊗ₘ spaceMap h f) := by
  simp only [spaceMap, tensorHom_eqToHom_conj]
  rfl

end values

variable (k : Type u) [CommRing k]

/-- A product of product-preserving functors preserves products. -/
theorem isProductPreservingAlgebra_lift_map
    {g h : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hg : IsProductPreservingAlgebra k g) (hh : IsProductPreservingAlgebra k h) :
    IsProductPreservingAlgebra k (lift g h ≫ SpacesProduct.map) := by
  refine ⟨?_, fun R S => ?_⟩
  · have := (hg.1.tensorHom hh.1)
    have e : toUnit (spaceAt (lift g h ≫ SpacesProduct.map) (⟨0⟩ : PolynomialAlgebraCat k)) =
        (toUnit (spaceAt g ⟨0⟩) ⊗ₘ toUnit (spaceAt h ⟨0⟩)) ≫ (λ_ (𝟙_ SSet.{u})).hom :=
      toUnit_unique _ _
    rw [TakesToPoint, e]
    exact IsHomotopyEquivalence.of_arrow_iso this (Iso.refl _) (λ_ (𝟙_ SSet.{u}))
      (Category.id_comp _).symm
  · rw [TakesToProduct, spaceMap_lift_map, spaceMap_lift_map]
    exact (hg.2 R S).lift_tensorHom (hh.2 R S)

/-- The constant functor at the point preserves products. -/
theorem isProductPreservingAlgebra_const_pointKan :
    IsProductPreservingAlgebra k
      (SSet.const (CoherentNerve.vertexOf SpacesProduct.pointKan.{u})) := by
  have key : ∀ {X Y : SSet.{u}} (f : X ⟶ Y), (∀ d, Subsingleton (X.obj d)) →
      (∀ d, Subsingleton (Y.obj d)) → (∀ d, Nonempty (X.obj d)) → IsHomotopyEquivalence f := by
    intro X Y f hX hY hne
    have : IsIso f := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun a b _ => (hX d).elim a b, fun y => ⟨(hne d).some, (hY d).elim _ _⟩⟩
    exact isHomotopyEquivalence_of_isIso f
  have hs : ∀ (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ), Subsingleton
      ((spaceAt (SSet.const (CoherentNerve.vertexOf SpacesProduct.pointKan.{u}) :
        opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) a).obj d) :=
    fun a d => ⟨fun x y => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have hn : ∀ (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ), Nonempty
      ((spaceAt (SSet.const (CoherentNerve.vertexOf SpacesProduct.pointKan.{u}) :
        opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) a).obj d) :=
    fun a d => ⟨stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)⟩
  refine ⟨key _ (hs _) (fun _ => inferInstanceAs (Subsingleton PUnit)) (hn _), fun R S => ?_⟩
  refine key _ (hs _) (fun d => ⟨fun x y => Prod.ext ((hs R d).elim _ _) ((hs S d).elim _ _)⟩)
    (hn _)

namespace animatedAlgebras

variable {k}

/-- The functor to spaces of an animated algebra. -/
abbrev valuesMap (A : (animatedAlgebras k) _⦋0⦌) :
    opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  SSet.homOfVertex A.1

/-- The vertex of the functor to spaces of an animated algebra is that algebra. -/
theorem mapVertex_valuesMap (A : (animatedAlgebras k) _⦋0⦌) :
    MapEdge.mapVertex (valuesMap A) = A.1 := by
  refine Eq.trans ?_ (diagramVertex_homOfVertex_eq A.1)
  apply Functor.functorHom_ext
  intro d p
  rfl

/-- An edge of animated algebras as a morphism of the homotopy category of functors to spaces. -/
def valuesHom {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    homotopyObj (X := sHom (opIndex (PolynomialAlgebraCat k))
        SSet.infinityCategoryOfSpaces.{u}) (MapEdge.mapVertex (valuesMap A)) ⟶
      homotopyObj (MapEdge.mapVertex (valuesMap B)) :=
  homotopyHom ((e.map (animatedAlgebras.ι k)).ofEq (mapVertex_valuesMap A).symm
    (mapVertex_valuesMap B).symm)

/-- Composites of edges give composites of morphisms of functors. -/
theorem valuesHom_comp {A B D : (animatedAlgebras k) _⦋0⦌} {a : SSet.Edge A B}
    {b : SSet.Edge B D} {c : SSet.Edge A D}
    (h : homotopyHom a ≫ homotopyHom b = homotopyHom c) :
    valuesHom a ≫ valuesHom b = valuesHom c := by
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  have s' := (s.map (animatedAlgebras.ι k)).ofEq (f₀₁ := (a.map (animatedAlgebras.ι k)).ofEq
      (mapVertex_valuesMap A).symm (mapVertex_valuesMap B).symm)
    (f₁₂ := (b.map (animatedAlgebras.ι k)).ofEq (mapVertex_valuesMap B).symm
      (mapVertex_valuesMap D).symm)
    (f₀₂ := (c.map (animatedAlgebras.ι k)).ofEq (mapVertex_valuesMap A).symm
      (mapVertex_valuesMap D).symm) rfl rfl rfl
  exact Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated

/-- Edges with equal morphisms of functors have equal classes. -/
theorem homotopyHom_eq_of_valuesHom_eq {A B : (animatedAlgebras k) _⦋0⦌} {a b : SSet.Edge A B}
    (h : valuesHom a = valuesHom b) : homotopyHom a = homotopyHom b := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine homotopyHom_eq_of_map_ι a b ?_
  have key : ∀ {x y x' y' : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌} (p : x = x') (q : y = y') (a b : SSet.Edge x y),
      homotopyHom (a.ofEq p q) = homotopyHom (b.ofEq p q) → homotopyHom a = homotopyHom b := by
    rintro x y _ _ rfl rfl a b h
    exact h
  exact key _ _ _ _ h

/-- Every morphism of functors between animated algebras is that of an edge. -/
theorem exists_valuesHom_eq {A B : (animatedAlgebras k) _⦋0⦌}
    (m : homotopyObj (X := sHom (opIndex (PolynomialAlgebraCat k))
        SSet.infinityCategoryOfSpaces.{u}) (MapEdge.mapVertex (valuesMap A)) ⟶
      homotopyObj (MapEdge.mapVertex (valuesMap B))) :
    ∃ e : SSet.Edge A B, valuesHom e = m := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq m
  refine ⟨edgeOfFullSubcomplex (e.ofEq (mapVertex_valuesMap A) (mapVertex_valuesMap B)), ?_⟩
  rw [← he]
  exact congrArg homotopyHom (SSet.Edge.ext rfl)

open MapEdge (cls component) in
/-- **Products of animated algebras are formed value by value.** Edges that exhibit a finite
product in the homotopy category have, at every polynomial algebra, components that exhibit a
product of spaces. -/
theorem nonempty_isLimit_fan_values {n : ℕ} {A : (animatedAlgebras k) _⦋0⦌}
    {x : Fin n → (animatedAlgebras k) _⦋0⦌} (e : ∀ i, SSet.Edge A (x i))
    (he : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i))))
    (α : Fin n → (opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}))
    (α₀ : ∀ i, ι₀ ≫ α i = valuesMap A) (α₁ : ∀ i, ι₁ ≫ α i = valuesMap (x i))
    (hα : ∀ i, cls (α i) (α₀ i) (α₁ i) = valuesHom (e i))
    (t : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌) :
    Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (component (α i) (α₀ i) (α₁ i) t))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨G, hG, π, π₀, π₁, hlim, hfac⟩ := SpacesProduct.exists_pointwiseProduct
    (IsProductPreservingAlgebra k) (isProductPreservingAlgebra_const_pointKan k)
    (fun _ _ => isProductPreservingAlgebra_lift_map k) n (fun i => valuesMap (x i))
    fun i => (vertex_mem_fullSubcomplex_iff _).1 (x i).2
  obtain ⟨vG, rfl⟩ : ∃ vG, valuesMap vG = G :=
    ⟨⟨SSet.diagramVertex G, (vertex_mem_fullSubcomplex_iff _).2
      ((SSet.homOfVertex_diagramVertex_eq G).symm ▸ hG)⟩, SSet.homOfVertex_diagramVertex_eq G⟩
  choose p hp using fun i => exists_valuesHom_eq (cls (π i) (π₀ i) (π₁ i))
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := hfac (valuesMap A) α α₀ α₁
  obtain ⟨th, hth⟩ := exists_valuesHom_eq (cls θ θ₀ θ₁)
  obtain ⟨L⟩ := he
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq (L.lift (Fan.mk _ fun i => homotopyHom (p i)))
  have hvi : ∀ i, homotopyHom v ≫ homotopyHom (e i) = homotopyHom (p i) := fun i =>
    (congrArg (· ≫ _) hv).trans (L.fac _ ⟨i⟩)
  have hθi : ∀ i, homotopyHom th ≫ homotopyHom (p i) = homotopyHom (e i) := fun i => by
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom th ≫ homotopyHom (p i))
    refine hc.symm.trans (homotopyHom_eq_of_valuesHom_eq ?_)
    exact (valuesHom_comp hc.symm).symm.trans
      ((congrArg₂ (· ≫ ·) hth (hp i)).trans ((hθ i).trans (hα i)))
  have h₁ : homotopyHom th ≫ homotopyHom v = homotopyHom (SSet.Edge.id A) := by
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _).symm
    refine L.hom_ext fun ⟨i⟩ => ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hvi i)).trans
      ((hθi i).trans (Category.id_comp _).symm))
  obtain ⟨σ, σ₀, σ₁, hσ⟩ := MapEdge.exists_cls_eq (valuesHom v)
  have hid : valuesHom (SSet.Edge.id A) = cls (fst (opIndex (PolynomialAlgebraCat k)) Δ[1] ≫
      valuesMap A) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
    rw [MapEdge.cls_fst]
    refine Eq.trans (congrArg homotopyHom (SSet.Edge.ext ?_))
      (Truncated.HomotopyCategory.homMk_id _)
    exact ((SSet.σ_naturality_apply (animatedAlgebras.ι k) 0 A).trans
      (congrArg _ (mapVertex_valuesMap A).symm))
  have hθσ := MapEdge.homotopyHom_component_of_cls_comp (a₀ := θ₀) (a₁ := θ₁) (b₀ := σ₀)
    (b₁ := σ₁) ((congrArg₂ (· ≫ ·) hth.symm hσ).trans ((valuesHom_comp h₁).trans hid)) t
  replace hθσ := hθσ.trans (congrArg homotopyHom (MapEdge.component_fst (valuesMap A) t _ _))
  have hσπ : ∀ i, homotopyHom (component σ σ₀ σ₁ t) ≫
      homotopyHom (component (α i) (α₀ i) (α₁ i) t) =
        homotopyHom (component (π i) (π₀ i) (π₁ i) t) := fun i =>
    MapEdge.homotopyHom_component_of_cls_comp
      ((congrArg₂ (· ≫ ·) hσ (hα i)).trans ((valuesHom_comp (hvi i)).trans (hp i))) t
  have hθπ : ∀ i, homotopyHom (component θ θ₀ θ₁ t) ≫
      homotopyHom (component (π i) (π₀ i) (π₁ i) t) =
        homotopyHom (component (α i) (α₀ i) (α₁ i) t) := fun i =>
    MapEdge.homotopyHom_component_of_cls_comp (hθ i) t
  obtain ⟨M⟩ := hlim t
  let φ : homotopyObj ((valuesMap A).app (op ⦋0⦌) t) ≅
      homotopyObj ((valuesMap vG).app (op ⦋0⦌) t) :=
    { hom := homotopyHom (component θ θ₀ θ₁ t)
      inv := homotopyHom (component σ σ₀ σ₁ t)
      hom_inv_id := hθσ.trans (Truncated.HomotopyCategory.homMk_id _)
      inv_hom_id := M.hom_ext fun ⟨i⟩ => (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hθπ i)).trans ((hσπ i).trans (Category.id_comp _).symm)) }
  exact ⟨M.ofIsoLimit (Cone.ext φ fun ⟨i⟩ => (hθπ i).symm).symm⟩

end animatedAlgebras

end DerivedGeometry

end
