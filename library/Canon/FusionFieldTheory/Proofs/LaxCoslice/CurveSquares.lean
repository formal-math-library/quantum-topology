/-
Strong squares at a curve cut in two.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ImageSquares

/-!
# Strong squares at a curve cut in two

Let a row cut in two have the value `V` between two copies of one boundary, and let the pair read
at its curve be in the component of two named lax triangles, which a pseudofunctor carries up to
strong arrows to two composable triangles with the composite over a cell `K`. Then the values on
the two parts are carried up to strong arrows to two such triangles, with the same `K` and the
same factorisations.

## Main results

* `FusionFieldTheory.Extension.exists_curveSquares`: **strong squares at a curve cut in two.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.LaxSpan (pairs half triangle square)
open scoped Bicategory

universe w₂ v₂ u₂

noncomputable section

namespace FusionFieldTheory.Extension

open BicatCoslice
open SimplexCategory (δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e o a b a₁ b₁ c₁ : LabelBicat hM m}
  {u' : levelPoint (pinned (labelCells M m)) 0}

/-- **The values on the parts of a row cut in two** with a given value on the whole row. -/
theorem exists_cutValues (hW : IsStrictBoundary φ W m h₀) {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {c : LabelBicat hM m} {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge)
    (hu' : imageAt (pinnedι _) u' = headValue h₀ 0) (hue' : markOf (pinnedMark _) u' = e.mark)
    {Fa : e ⟶ a} {Fc : e ⟶ c} {V : Fa ≫ l ⟶ Fc}
    (hV : IsRowValue W u' (cutsAt (δ (1 : Fin 3)) κ) V) :
    mapPoint (pinnedι _) f.edge =
        (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g.edge =
        (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      endOf f.edge = startOf g.edge ∧
      ∃ (F₁ : e ⟶ b) (Vf : Fa ≫ f ⟶ F₁) (Vg : F₁ ≫ g ⟶ Fc),
        IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) Vf ∧
        IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ) Vg := by
  have side : ∀ {r : levelPoint (pinned (labelCells M m)) 1} {i j : Fin 3} (ψ : ⦋1⦌ ⟶ ⦋2⦌),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = ψ → edgeOf _ P i j = r →
      mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt ψ κ) := by
    rintro r i j ψ rfl rfl
    exact (levelMap_mapPoint (pinnedι _) _ P).symm.trans ((congrArg (levelMap _) hP).trans
      (congrArg (fun t : F.obj (lineIndex m ⦋2⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ)
        (curveCells_map φ _ (𝟙 ⦋0⦌))))
  have hf' := side (δ (2 : Fin 3)) (by decide) hf
  have hg' := side (δ (0 : Fin 3)) (by decide) hg
  have ends : ∀ {r : levelPoint (pinned (labelCells M m)) 1} {i j : Fin 3}, i ≤ j →
      edgeOf _ P i j = r → startOf r = levelMap (const ⦋0⦌ ⦋2⦌ i) P ∧
        endOf r = levelMap (const ⦋0⦌ ⦋2⦌ j) P := by
    rintro r i j hij rfl
    exact IsPinned.levelMap_edge_vertex P hij
  obtain ⟨hf₀, hf₁⟩ := ends (by decide) hf
  obtain ⟨hg₁, hg₂⟩ := ends (by decide) hg
  obtain ⟨hls, hle⟩ := ends (by decide) hl
  have hfg : endOf f.edge = startOf g.edge := hf₁.trans hg₁.symm
  have cut : ∀ (ψ ψ' : ⦋1⦌ ⟶ ⦋2⦌) (v v' : Fin 2),
      const ⦋0⦌ ⦋1⦌ v ≫ ψ = const ⦋0⦌ ⦋1⦌ v' ≫ ψ' →
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt ψ κ) = cutsAt (const ⦋0⦌ ⦋1⦌ v') (cutsAt ψ' κ) :=
    fun ψ ψ' v v' e ↦ (cutsAt_cutsAt _ _ κ).trans ((congrArg (cutsAt · κ) e).trans
      (cutsAt_cutsAt _ _ κ).symm)
  obtain ⟨F₁, hF₁⟩ := exists_isBoundary (a := b) (e := e) hW hu' hue' (imageAt_ends_of_row hf').2
    f.end_eq
  obtain ⟨Vf, hVf⟩ := exists_isRowValue (R := f) (Fa := Fa) (Fb := F₁) hW hu' hf'
    (by rw [cut (δ 2) (δ 1) 0 0 (by decide), hf₀, ← hls]; exact hV.isBoundary.1) hF₁
  obtain ⟨Vg, hVg⟩ := exists_isRowValue (R := g) (Fa := F₁) (Fb := Fc) hW hu' hg'
    (by rw [← cut (δ 2) (δ 0) 1 0 (by decide), ← hfg]; exact hF₁)
    (by rw [cut (δ 0) (δ 1) 1 1 (by decide), hg₂, ← hle]; exact hV.isBoundary.2)
  exact ⟨hf', hg', hfg, F₁, Vf, Vg, hVf, hVg⟩

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] (Φ : LabelBicat hM m ⥤ᵖ B)

/-- **Strong squares at a curve cut in two.** -/
theorem exists_curveSquares (hF : Canon.IsInjectivelyFibrant M) (hW : IsStrictBoundary φ W m h₀)
    {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌} {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {f : a ⟶ b} {g : b ⟶ a} {l : a ⟶ a} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge)
    (hu' : imageAt (pinnedι _) u' = headValue h₀ 0) (hue' : markOf (pinnedMark _) u' = e.mark)
    {Fa : e ⟶ a} {V : Fa ≫ l ⟶ Fa} (hV : IsRowValue W u' (cutsAt (δ (1 : Fin 3)) κ) V)
    (y : (pairs (labelCells M m)) _⦋0⦌)
    (h : SSet.π₀.mk ((EdgePairs.read W m).app (op ⦋0⦌) κ) = SSet.π₀.mk y)
    {θ : Fin 2 → levelPoint (pinned (labelCells M m)) 2}
    {k : Fin 2 → ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hyt : ∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) y = mapPoint (pinnedι _) (θ j))
    (hys : ∀ j, (half _ j ≫ square _).app (op ⦋0⦌) y = imageAt (pinnedι _) (k j))
    {G₀ : o ⟶ a₁} {g₁ : a₁ ⟶ b₁} {G₁ : o ⟶ b₁} {g₂ : b₁ ⟶ c₁} {G₂ : o ⟶ c₁}
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 1) = G₂.edge)
    {p q : B} {G : Φ.obj o ⟶ p} {G' : Φ.obj o ⟶ q} {c : p ⟶ q} {c' : q ⟶ p} {β : G ≫ c ⟶ G'}
    {ε : G' ≫ c' ⟶ G} {l₀ : (BicatCoslice.map Φ rfl).obj ⟨a₁, G₀⟩ ⟶ ⟨p, G⟩} (hl₀ : IsStrong l₀)
    {l₁ : (BicatCoslice.map Φ rfl).obj ⟨b₁, G₁⟩ ⟶ ⟨q, G'⟩} (hl₁ : IsStrong l₁)
    {l₂ : (BicatCoslice.map Φ rfl).obj ⟨c₁, G₂⟩ ⟶ ⟨p, G⟩} (hl₂ : IsStrong l₂)
    (hsq₁ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a₁, G₀⟩) (Y := ⟨b₁, G₁⟩) g₁
        (triangleValue (h := isMarked_label hM m) (ω := θ 0) (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
          (eqToHom (congrArg HoPoint.mk e₀₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀))) ≫ l₁ =
      l₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G'⟩) c β)
    (hsq₂ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b₁, G₁⟩) (Y := ⟨c₁, G₂⟩) g₂
        (triangleValue (h := isMarked_label hM m) (ω := θ 1) (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
          (eqToHom (congrArg HoPoint.mk e₁₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁))) ≫ l₂ =
      l₁ ≫ homMk (X := ⟨q, G'⟩) (Y := ⟨p, G⟩) c' ε)
    (K : c ≫ c' ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ ε) :
    ∃ (F₁ : e ⟶ b) (Vf : Fa ≫ f ⟶ F₁) (Vg : F₁ ≫ g ⟶ Fa) (Q : Φ.obj e ⟶ p)
      (Q₁ : Φ.obj e ⟶ q) (β' : Q ≫ c ⟶ Q₁) (ε' : Q₁ ≫ c' ⟶ Q)
      (k₀ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, Q⟩)
      (k₁ : (BicatCoslice.map Φ rfl).obj ⟨b, F₁⟩ ⟶ ⟨q, Q₁⟩)
      (k₂ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, Q⟩),
      IsRowValue W u' (cutsAt (δ (2 : Fin 3)) κ) Vf ∧
      IsRowValue W u' (cutsAt (δ (0 : Fin 3)) κ) Vg ∧
      IsStrong k₀ ∧ IsStrong k₁ ∧ IsStrong k₂ ∧
      (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a, Fa⟩) (Y := ⟨b, F₁⟩) f Vf) ≫ k₁ =
        k₀ ≫ homMk (X := ⟨p, Q⟩) (Y := ⟨q, Q₁⟩) c β' ∧
      (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b, F₁⟩) (Y := ⟨a, Fa⟩) g Vg) ≫ k₂ =
        k₁ ≫ homMk (X := ⟨q, Q₁⟩) (Y := ⟨p, Q⟩) c' ε' ∧
      Q ◁ K ≫ (ρ_ Q).hom = (α_ _ _ _).inv ≫ β' ▷ c' ≫ ε' ∧
      ∀ {X : p ⟶ q} (γ : G ≫ X ≅ G') {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ ε →
        ∃ γ' : Q ≫ X ≅ Q₁, Q ◁ β₀ ≫ γ'.hom = β' ∧
          Q ◁ δ₀ ≫ (ρ_ Q).hom = (α_ _ _ _).inv ≫ γ'.hom ▷ c' ≫ ε' := by
  obtain ⟨hf', hg', hfg, F₁, Vf, Vg, hVf, hVg⟩ := exists_cutValues hW hP hf hg hl hu' hue' hV
  obtain ⟨H, -, i₀, i₁, i₂, hi, hi'⟩ := exists_repinnedSquares hF hW _ y h
    (fun j ↦ (LaxSpan.read_boxValue W m κ j).1) (fun j ↦ (LaxSpan.read_boxValue W m κ j).2)
    hyt hys e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁ hu' hue' hf' hg' hfg hVf hVg
  obtain ⟨k₀, k₁, k₂, hk₀, hk₁, hk₂, hm, hm'⟩ :=
    exists_imageSquares Φ H i₀ i₁ i₂ hi hi' hl₀ hl₁ hl₂ hsq₁ hsq₂
  exact ⟨F₁, Vf, Vg, Φ.map H ≫ G, Φ.map H ≫ G', _, _, k₀, k₁, k₂, hVf, hVg, hk₀, hk₁, hk₂, hm,
    hm', precomp_paste (Φ.map H) β ε K hK, fun γ ↦ precomp_factor (Φ.map H) γ⟩

end FusionFieldTheory.Extension
