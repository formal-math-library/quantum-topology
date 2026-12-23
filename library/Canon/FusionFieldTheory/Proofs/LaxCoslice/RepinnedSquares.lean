/-
Two composable rows with other pins.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BoxSquares
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorReading

/-!
# Composable rows with other pins

Two composable rows and the same two rows with other pins of the cuts differ by isomorphisms at the
three cuts, one for each, the middle one shared. Read through the edge between two pins of the
head, they do so for other pins of the head too.

## Main definitions and results

* `FusionFieldTheory.BicatCoslice.precomp`: objects under one end read under the other.
* `FusionFieldTheory.Extension.IsRowValue.exists_repins_pair`: other pins of the cuts.
* `FusionFieldTheory.Extension.IsRowValue.exists_headSquares`: other pins of the head.
* `FusionFieldTheory.Extension.exists_repinnedSquares`: **the squares of two rows with prescribed
  pins**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace BicatCoslice

/-- Objects under the second end of a 1-morphism, read under its first end. -/
def precomp {B : Type*} [Bicategory B] {o' o : B} (H : o' ⟶ o) :
    BicatCoslice o ⥤ BicatCoslice o' where
  obj X := ⟨X.obj, H ≫ X.hom⟩
  map {X Y} := Quot.map (fun p ↦ ⟨p.map, (α_ H X.hom p.map).hom ≫ H ◁ p.cell⟩)
    fun p q ⟨θ, hθ⟩ ↦ ⟨θ, by simp [← hθ]⟩
  map_id X := Quot.sound ⟨Iso.refl _, by simp⟩
  map_comp := by
    rintro X Y Z ⟨p⟩ ⟨q⟩
    exact Quot.sound ⟨Iso.refl _, by simp⟩

/-- An invertible cell as an isomorphism under the base. -/
def adjustIso {B : Type*} [Bicategory B] {o x : B} {f f' : o ⟶ x} (i : f ≅ f') :
    (⟨x, f⟩ : BicatCoslice o) ≅ ⟨x, f'⟩ where
  hom := adjustHom i.hom
  inv := adjustHom i.inv
  hom_inv_id := by rw [adjustHom_comp, Iso.hom_inv_id, adjustHom_id]
  inv_hom_id := by rw [adjustHom_comp, Iso.inv_hom_id, adjustHom_id]

end BicatCoslice

namespace Extension

open BicatCoslice
open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e e' a b c : LabelBicat hM m}
  {u u' : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}

/-- **Two composable rows with other pins of the cuts** differ by isomorphisms at the three
cuts. -/
theorem IsRowValue.exists_repins_pair (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {a' b' c' : LabelBicat hM m}
    {F₀ : e ⟶ a} {F₁ : e ⟶ b} {F₂ : e ⟶ c} {F₀' : e ⟶ a'} {F₁' : e ⟶ b'} {F₂' : e ⟶ c'}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hf' : mapPoint (pinnedι _) f'.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg' : mapPoint (pinnedι _) g'.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hfg : endOf f.edge = startOf g.edge) (hfg' : endOf f'.edge = startOf g'.edge)
    {Vf : F₀ ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ F₂} {Vf' : F₀' ≫ f' ⟶ F₁'} {Vg' : F₁' ≫ g' ⟶ F₂'}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (hVf' : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf')
    (hVg' : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg') :
    ∃ (i₀ : (⟨a, F₀⟩ : BicatCoslice e) ≅ ⟨a', F₀'⟩) (i₁ : (⟨b, F₁⟩ : BicatCoslice e) ≅ ⟨b', F₁'⟩)
      (i₂ : (⟨c, F₂⟩ : BicatCoslice e) ≅ ⟨c', F₂'⟩),
      homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨b, F₁⟩) f Vf ≫ i₁.hom =
          i₀.hom ≫ homMk (X := (⟨a', F₀'⟩ : BicatCoslice e)) (Y := ⟨b', F₁'⟩) f' Vf' ∧
        homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) g Vg ≫ i₂.hom =
          i₁.hom ≫ homMk (X := (⟨b', F₁'⟩ : BicatCoslice e)) (Y := ⟨c', F₂'⟩) g' Vg' := by
  have hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) κ) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ) :=
    (cutsAt_cutsAt _ _ κ).trans ((congrArg (cutsAt · κ) (by decide :
      const ⦋0⦌ ⦋1⦌ 1 ≫ δ (2 : Fin 3) = const ⦋0⦌ ⦋1⦌ 0 ≫ δ 0)).trans (cutsAt_cutsAt _ _ κ).symm)
  obtain ⟨P₀, V₀, hP₀, ⟨P₀', ⟨η₀⟩, ⟨η₀'⟩⟩, hV₀, hI₀⟩ := exists_pinChangeRow hW hu
    (imageAt_ends_of_row hf').1 (imageAt_ends_of_row hf).1 f'.start_eq f.start_eq
    hVf'.isBoundary.1 hVf.isBoundary.1
  obtain ⟨P₁, V₁, hP₁, ⟨P₁', ⟨η₁⟩, ⟨η₁'⟩⟩, hV₁, hI₁⟩ := exists_pinChangeRow hW hu
    (imageAt_ends_of_row hf').2 (imageAt_ends_of_row hf).2 f'.end_eq f.end_eq
    hVf'.isBoundary.2 hVf.isBoundary.2
  obtain ⟨P₂, V₂, hP₂, ⟨P₂', ⟨η₂⟩, ⟨η₂'⟩⟩, hV₂, hI₂⟩ := exists_pinChangeRow hW hu
    (imageAt_ends_of_row hg').2 (imageAt_ends_of_row hg).2 g'.end_eq g.end_eq
    hVg'.isBoundary.2 hVg.isBoundary.2
  have := isIso_homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨a', F₀'⟩) P₀ P₀' η₀.symm η₀' V₀
  have := isIso_homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨b', F₁'⟩) P₁ P₁' η₁.symm η₁' V₁
  have := isIso_homMk (X := (⟨c, F₂⟩ : BicatCoslice e)) (Y := ⟨c', F₂'⟩) P₂ P₂' η₂.symm η₂' V₂
  exact ⟨asIso (homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨a', F₀'⟩) P₀ V₀),
    asIso (homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨b', F₁'⟩) P₁ V₁),
    asIso (homMk (X := (⟨c, F₂⟩ : BicatCoslice e)) (Y := ⟨c', F₂'⟩) P₂ V₂),
    hVf'.pinChange hW hu hf' hf hP₀ hP₁ hVf hV₀ hV₁,
    hVg'.pinChange hW hu hg' hg (hfg ▸ hfg' ▸ hP₁) hP₂ hVg (by rwa [← hcut]) hV₂⟩

/-- **Two composable rows with other pins of the head**: read through a 1-morphism with an inverse
between the marks of the pins, their values differ by isomorphisms at the three cuts. -/
theorem IsRowValue.exists_headSquares (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (hu' : imageAt (pinnedι _) u' = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    (hue' : markOf (pinnedMark _) u' = e'.mark) {F₀ : e ⟶ a} {F₁ : e ⟶ b} {F₂ : e ⟶ c}
    {F₀' : e' ⟶ a} {F₁' : e' ⟶ b} {F₂' : e' ⟶ c} {f : a ⟶ b} {g : b ⟶ c}
    (hfg : endOf f.edge = startOf g.edge) {Vf : F₀ ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ F₂}
    {Vf' : F₀' ≫ f ⟶ F₁'} {Vg' : F₁' ≫ g ⟶ F₂'}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (hVf' : IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) Vf')
    (hVg' : IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ) Vg') :
    ∃ (H : e' ⟶ e) (_ : IsInvertible H) (i₀ : (precomp H).obj ⟨a, F₀⟩ ≅ ⟨a, F₀'⟩)
      (i₁ : (precomp H).obj ⟨b, F₁⟩ ≅ ⟨b, F₁'⟩) (i₂ : (precomp H).obj ⟨c, F₂⟩ ≅ ⟨c, F₂'⟩),
      (precomp H).map (homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨b, F₁⟩) f Vf) ≫ i₁.hom =
          i₀.hom ≫ homMk (X := (⟨a, F₀'⟩ : BicatCoslice e')) (Y := ⟨b, F₁'⟩) f Vf' ∧
        (precomp H).map (homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) g Vg) ≫ i₂.hom =
          i₁.hom ≫ homMk (X := (⟨b, F₁'⟩ : BicatCoslice e')) (Y := ⟨c, F₂'⟩) g Vg' := by
  obtain ⟨H, H', η, η', hH, -⟩ :=
    exists_equivalence_of_pins (hrows := isSegalSpace_cells_row hM _)
      (hcols := isSegalSpace_cells_column hM _) (y := u') (y' := u) (hu'.trans hu.symm)
      (a := e') (a' := e) hue' hue
  obtain ⟨s, hs⟩ := exists_headChange (W := W) hH
  have hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) κ) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ) :=
    (cutsAt_cutsAt _ _ κ).trans ((congrArg (cutsAt · κ) (by decide :
      const ⦋0⦌ ⦋1⦌ 1 ≫ δ (2 : Fin 3) = const ⦋0⦌ ⦋1⦌ 0 ≫ δ 0)).trans (cutsAt_cutsAt _ _ κ).symm)
  have hmid : ∀ {κ₀ κ₁ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x₀ x₁ : levelPoint (pinned (labelCells M m)) 0} (_ : κ₀ = κ₁) (_ : x₀ = x₁)
      (h : IsBoundary W u κ₀ x₀ F₁.edge) (h' : IsBoundary W u' κ₀ x₀ F₁'.edge)
      (k : IsBoundary W u κ₁ x₁ F₁.edge) (k' : IsBoundary W u' κ₁ x₁ F₁'.edge),
      (s h h').hom = (s k k').hom := by
    rintro _ _ _ _ rfl rfl h h' k k'
    rfl
  have sq : ∀ {x y : LabelBicat hM m} {R : x ⟶ y} {Fx : e ⟶ x} {Fy : e ⟶ y} {Fx' : e' ⟶ x}
      {Fy' : e' ⟶ y} {κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {V : Fx ≫ R ⟶ Fy}
      {V' : Fx' ≫ R ⟶ Fy'} (hV : IsRowValue W u κ' V) (hV' : IsRowValue W u' κ' V'),
      (precomp H).map (homMk (X := (⟨x, Fx⟩ : BicatCoslice e)) (Y := ⟨y, Fy⟩) R V) ≫
          adjustHom (s hV.isBoundary.2 hV'.isBoundary.2).hom =
        adjustHom (s hV.isBoundary.1 hV'.isBoundary.1).hom ≫
          homMk (X := (⟨x, Fx'⟩ : BicatCoslice e')) (Y := ⟨y, Fy'⟩) R V' := by
    intro x y R Fx Fy Fx' Fy' κ' V V' hV hV'
    refine (homMk_comp_adjustHom (X := (⟨x, H ≫ Fx⟩ : BicatCoslice e')) R
      ((α_ H Fx R).hom ≫ H ◁ V) _).trans ?_
    refine Eq.trans ?_ (adjustHom_comp_homMk (f := H ≫ Fx) (Y := (⟨y, Fy'⟩ : BicatCoslice e')) R
      _ _).symm
    refine congrArg (homMk (X := (⟨x, H ≫ Fx⟩ : BicatCoslice e'))
      (Y := (⟨y, Fy'⟩ : BicatCoslice e')) R) ?_
    rw [Category.assoc, hs hV hV', Iso.hom_inv_id_assoc]
  refine ⟨H, ⟨H', η, η'⟩, adjustIso (s hVf.isBoundary.1 hVf'.isBoundary.1),
    adjustIso (s hVf.isBoundary.2 hVf'.isBoundary.2),
    adjustIso (s hVg.isBoundary.2 hVg'.isBoundary.2), sq hVf hVf', ?_⟩
  dsimp only [adjustIso]
  rw [hmid hcut hfg hVf.isBoundary.2 hVf'.isBoundary.2 hVg.isBoundary.1 hVg'.isBoundary.1]
  exact sq hVg hVg'

/-- A square of isomorphisms reversed. -/
theorem comp_inv_eq_inv_comp {C : Type*} [Category C] {A A' B B' : C} {p : A ⟶ B} {p' : A' ⟶ B'}
    {i : A ≅ A'} {j : B ≅ B'} (h : p ≫ j.hom = i.hom ≫ p') : p' ≫ j.inv = i.inv ≫ p := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open LaxSpan (pairs half triangle square cutRow) in
/-- **The squares of two rows with prescribed pins.** Where a pair read at a curve cut at three
times is in the component of that of two named lax triangles, the values on two composable rows
over the curve, with any pins, are these triangles read through an invertible 1-morphism of the
marks of the heads, up to isomorphisms at the three cuts. -/
theorem exists_repinnedSquares (hF : Canon.IsInjectivelyFibrant M) (hW : IsStrictBoundary φ W m h₀)
    {o : LabelBicat hM m} {G₀ : o ⟶ a} {g₁ : a ⟶ b} {G₁ : o ⟶ b} {g₂ : b ⟶ c} {G₂ : o ⟶ c}
    (x y : (pairs (labelCells M m)) _⦋0⦌) (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hxt : ∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) x =
      (boxValue W m 1 0).app (op ⦋0⦌) (cutsAt (σ (0 : Fin 2)) (cutRow κ j)))
    (hxs : ∀ j, (half _ j ≫ square _).app (op ⦋0⦌) x =
      (boxValue W m 0 1).app (op ⦋0⦌) (cutsAt (σ (1 : Fin 2)) (cutRow κ j)))
    {θ : Fin 2 → levelPoint (pinned (labelCells M m)) 2}
    {k : Fin 2 → ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hyt : ∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) y = mapPoint (pinnedι _) (θ j))
    (hys : ∀ j, (half _ j ≫ square _).app (op ⦋0⦌) y = imageAt (pinnedι _) (k j))
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 1) = G₂.edge)
    (hu' : imageAt (pinnedι _) u' = headValue h₀ 0) (hue' : markOf (pinnedMark _) u' = e'.mark)
    {a' b' c' : LabelBicat hM m} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf' : mapPoint (pinnedι _) f'.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg' : mapPoint (pinnedι _) g'.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hfg' : endOf f'.edge = startOf g'.edge) {F₀' : e' ⟶ a'} {F₁' : e' ⟶ b'} {F₂' : e' ⟶ c'}
    {Vf' : F₀' ≫ f' ⟶ F₁'} {Vg' : F₁' ≫ g' ⟶ F₂'}
    (hVf' : IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) Vf')
    (hVg' : IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ) Vg') :
    ∃ (H : e' ⟶ o) (_ : IsInvertible H) (k₀ : ⟨a', F₀'⟩ ≅ (precomp H).obj ⟨a, G₀⟩)
      (k₁ : ⟨b', F₁'⟩ ≅ (precomp H).obj ⟨b, G₁⟩) (k₂ : ⟨c', F₂'⟩ ≅ (precomp H).obj ⟨c, G₂⟩),
      homMk (X := (⟨a', F₀'⟩ : BicatCoslice e')) (Y := ⟨b', F₁'⟩) f' Vf' ≫ k₁.hom =
          k₀.hom ≫ (precomp H).map (homMk (X := ⟨a, G₀⟩) (Y := ⟨b, G₁⟩) g₁
            (triangleValue (h := isMarked_label hM m) (ω := θ 0) (i := 0) (j := 1) (k := 2)
              (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
              (eqToHom (congrArg HoPoint.mk e₀₁))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀))) ∧
        homMk (X := (⟨b', F₁'⟩ : BicatCoslice e')) (Y := ⟨c', F₂'⟩) g' Vg' ≫ k₂.hom =
          k₁.hom ≫ (precomp H).map (homMk (X := ⟨b, G₁⟩) (Y := ⟨c, G₂⟩) g₂
            (triangleValue (h := isMarked_label hM m) (ω := θ 1) (i := 0) (j := 1) (k := 2)
              (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
              (eqToHom (congrArg HoPoint.mk e₁₁))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁))) := by
  obtain ⟨u, F₀, f, F₁, g, F₂, Vf, Vg, φ₀, φ₁, φ₂, hu, hue, hf, hg, hfg, hVf, hVg, s₁, s₂⟩ :=
    LaxSpan.exists_boxSquares hF hW x y h hxt hxs hyt hys e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁
  have hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) κ) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ) :=
    (cutsAt_cutsAt _ _ κ).trans ((congrArg (cutsAt · κ) (by decide :
      const ⦋0⦌ ⦋1⦌ 1 ≫ δ (2 : Fin 3) = const ⦋0⦌ ⦋1⦌ 0 ≫ δ 0)).trans (cutsAt_cutsAt _ _ κ).symm)
  obtain ⟨E₀, hE₀⟩ := exists_isBoundary (a := a') (e := o) hW hu hue (imageAt_ends_of_row hf').1
    f'.start_eq
  obtain ⟨E₁, hE₁⟩ := exists_isBoundary (a := b') (e := o) hW hu hue (imageAt_ends_of_row hf').2
    f'.end_eq
  obtain ⟨E₂, hE₂⟩ := exists_isBoundary (a := c') (e := o) hW hu hue (imageAt_ends_of_row hg').2
    g'.end_eq
  obtain ⟨Uf, hUf⟩ := exists_isRowValue hW hu hf' hE₀ hE₁
  obtain ⟨Ug, hUg⟩ := exists_isRowValue (R := g') (Fb := E₂) hW hu hg'
    (by rw [← hcut, ← hfg']; exact hE₁) hE₂
  obtain ⟨i₀, i₁, i₂, hr₁, hr₂⟩ :=
    IsRowValue.exists_repins_pair hW hu hf hg hf' hg' hfg hfg' hVf hVg hUf hUg
  obtain ⟨H, hH, t₀, t₁, t₂, ht₁', ht₂'⟩ :=
    IsRowValue.exists_headSquares hu hu' hue hue' hfg' hUf hUg hVf' hVg'
  refine ⟨H, hH, t₀.symm ≪≫ (precomp H).mapIso (i₀.symm ≪≫ adjustIso φ₀),
    t₁.symm ≪≫ (precomp H).mapIso (i₁.symm ≪≫ adjustIso φ₁),
    t₂.symm ≪≫ (precomp H).mapIso (i₂.symm ≪≫ adjustIso φ₂), ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [reassoc_of% comp_inv_eq_inv_comp ht₁', ← Functor.map_comp,
      reassoc_of% comp_inv_eq_inv_comp hr₁]
    simp only [adjustIso, s₁, Functor.map_comp, Category.assoc]
  · simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [reassoc_of% comp_inv_eq_inv_comp ht₂', ← Functor.map_comp,
      reassoc_of% comp_inv_eq_inv_comp hr₂]
    simp only [adjustIso, s₂, Functor.map_comp, Category.assoc]

end Extension

end FusionFieldTheory
