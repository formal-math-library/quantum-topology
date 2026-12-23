/-
Categories and products of categories as displayed categories with given restrictions.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivFib
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GivenZero
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Move
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ProductReadings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExistence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Skeleton

/-!
# Categories and products of categories as displayed categories

Every category is read from a displayed category over `⟨1⟩`, and every product of two categories
from one over `⟨2⟩`. These can be chosen such that the restrictions of the products along the three
maps `⟨2⟩ ⟶ ⟨1⟩` are the displayed categories chosen for the factors and the total category, on the
nose: equivalences of skeletal displayed categories are isomorphisms, and along these a displayed
category can be moved.

## Main results

* `FurtherProofs.CatC.Displayed.exists_rexPoints`
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion
open TensorCat (foldMorphism)

namespace FurtherProofs.CatC.Displayed

section General

variable {m m' : SegalGamma} {P : Type} [Preorder P] {V V' : Displayed m P}

/-- Isomorphisms that keep scalars are equivalences. -/
theorem isEquiv_of_isIso (F : V ⟶ V') [IsIso F]
    (hF : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : V.Ob i r) (z : ℂ),
      F.map (V.scal x z) = V'.scal (F.obj x) z) : IsEquiv F where
  bijective := map_bijective (asIso F)
  exists_iso y := ⟨(inv F).obj y,
    ⟨eqToIso (congrArg (fun G : Map V' V' => G.obj y) (IsIso.inv_hom_id F))⟩⟩
  map_scal := hF

theorem isEquiv_eqToHom (h : V = V') : IsEquiv (eqToHom h) := by
  subst h
  exact isEquiv_of_isIso (𝟙 V) fun _ _ => rfl

theorem IsSkeletal.restrict (hV : V.IsSkeletal) (f : m ⟶ m') :
    (V.restrict f OrderHom.id).IsSkeletal :=
  fun {i k r x y} ⟨e⟩ => hV (i := i) (k := k) (r := f ≫ r) (x := x) (y := y)
    ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

theorem IsSkeletal.of_isIso (hV : V'.IsSkeletal) (F : V ⟶ V') [IsIso F] : V.IsSkeletal :=
  fun {i k r x y} ⟨e⟩ => by
    have h : F.obj x = F.obj y := hV ⟨(Map.fib F i r).mapIso e⟩
    have := congrArg (fun z => (inv F).obj z) h
    exact ((congrArg (fun G : Map V V => G.obj x) (IsIso.hom_inv_id F)).symm.trans this).trans
      (congrArg (fun G : Map V V => G.obj y) (IsIso.hom_inv_id F))

end General

/-- Any two skeletal families without members are isomorphic. -/
theorem IsRexFamily.exists_isIso_zero {V V' : Displayed (0 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) (h : V.IsSkeletal) (h' : V'.IsSkeletal) :
    ∃ F : V ⟶ V', IsRexMap F ∧ IsIso F := by
  obtain ⟨F, hF, -⟩ := hV.exists_map hV' (fun j => j.elim0) (fun j => j.elim0) fun j => j.elim0
  exact ⟨F, hF, (hV.isEquiv hV' hF fun j => j.elim0).isIso h h'⟩

/-- Categories are read from displayed categories with a given restriction to `⟨0⟩`. -/
theorem exists_rexPoint {Z : Displayed (0 : ℕ) (Fin 1)} (hZ : Z.IsRexFamily) (hZ' : Z.IsSkeletal)
    (A : CatCObj) : ∃ (V : Displayed (1 : ℕ) (Fin 1)) (ε : V.cat ⥤ A), V.IsRexFamily ∧
      V.IsSkeletal ∧ V.restrict (toZero (1 : ℕ)) OrderHom.id = Z ∧ IsReading ε := by
  obtain ⟨V₀, hV₀, h₀⟩ := exists_isRexFamily 1 fun _ => A
  have h₁ : SegalGamma.segalMorphism 1 0 = 𝟙 _ := hom_ext_one rfl
  obtain ⟨ε, hε⟩ : ∃ ε : V₀.Fib 0 (𝟙 _) ⥤ A, IsReading ε := h₁ ▸ h₀ 0
  obtain ⟨V, F, hF, hV'⟩ := exists_isSkeletal V₀
  have hV := hV₀.of_isEquiv hF
  obtain ⟨G, hG, _⟩ := (hV.restrict (toZero (1 : ℕ))).exists_isIso_zero hZ
    (hV'.restrict (toZero (1 : ℕ))) hZ'
  let e (_ : Unit) : V.restrict (toZero (1 : ℕ)) OrderHom.id ≅ Z := asIso G
  obtain ⟨h, -⟩ := exists_move_restrict e (fun _ => hG.map_scal) (fun s t _ => by
    obtain rfl : s = t := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j : Fin 1 => by
      obtain rfl := Subsingleton.elim j 0
      exact s.hom.map_point.trans t.hom.map_point.symm))
    rfl) ()
  have he := isEquiv_of_isIso (moveMap e) (moveMap_scal e)
  exact ⟨move e, Map.fib (moveMap e) 0 _ ⋙ Map.fib F 0 _ ⋙ ε, hV.of_isEquiv he,
    hV'.of_isIso (moveMap e), h, (hε.of_isEquiv hF (Iso.refl _)).of_isEquiv he (Iso.refl _)⟩

private theorem segalMorphism_one_zero :
    SegalGamma.segalMorphism 1 = fun _ => @CategoryStruct.id SegalGamma _ (1 : ℕ) :=
  funext fun j => hom_ext_one (by
    obtain rfl := Subsingleton.elim j 0
    rfl)

/-- Categories that are read as the same category are isomorphic, by a functor that is given over
`⟨0⟩`. -/
theorem IsRexFamily.exists_isIso_one {V V' : Displayed (1 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) (hs : V.IsSkeletal) (hs' : V'.IsSkeletal) {A : CatCObj}
    {ε : V.cat ⥤ A} (hε : IsReading ε) {δ : V'.cat ⥤ A} (hδ : IsReading δ)
    (G : RexHom (V.restrict (toZero (1 : ℕ)) OrderHom.id)
      (V'.restrict (toZero (1 : ℕ)) OrderHom.id)) :
    ∃ F : V ⟶ V', IsRexMap F ∧ IsIso F ∧
      (restrictFunctor (toZero (1 : ℕ)) OrderHom.id).map F = G.map ∧
        Nonempty (Map.fib F 0 (𝟙 _) ⋙ δ ≅ ε) := by
  have := hε.isEquivalence
  have := hδ.isEquivalence
  have h := hV.exists_map hV'
  rw [segalMorphism_one_zero] at h
  obtain ⟨F, hF, hF'⟩ := h (fun _ => ε ⋙ δ.inv) (fun _ => inferInstance) fun _ x z =>
    δ.map_injective (by simp [hε.map_scal, hδ.map_scal, Functor.asEquivalence])
  obtain ⟨F', ⟨i⟩, hF''⟩ := hV.exists_map_eq hV' ⟨F, hF⟩ G
  let e : Map.fib F'.map 0 (𝟙 _) ⋙ δ ≅ ε :=
    Functor.isoWhiskerRight (RexHom.functor.mapIso i.symm ≪≫ (hF' 0).some) δ ≪≫
      Functor.isoWhiskerLeft ε δ.asEquivalence.counitIso
  have : (Map.fib F'.map 0 (𝟙 _)).IsEquivalence := by
    have := Functor.isEquivalence_of_iso e.symm
    exact Functor.isEquivalence_of_comp_right _ δ
  have h' := hV.isEquiv hV' F'.isRexMap
  rw [segalMorphism_one_zero] at h'
  exact ⟨F'.map, F'.isRexMap, (h' fun _ => this).isIso hs hs', hF'', ⟨e⟩⟩

/-- Products are read from displayed categories with given restrictions. -/
theorem exists_rexProduct {Z : Displayed (0 : ℕ) (Fin 1)} (hZ : Z.IsRexFamily) (hZ' : Z.IsSkeletal)
    {A : Fin 3 → CatCObj} {O : Fin 3 → Displayed (1 : ℕ) (Fin 1)} (hO : ∀ a, (O a).IsRexFamily)
    (hO' : ∀ a, (O a).IsSkeletal) (h₀ : ∀ a, (O a).restrict (toZero (1 : ℕ)) OrderHom.id = Z)
    {δ : ∀ a, (O a).cat ⥤ A a} (hδ : ∀ a, IsReading (δ a)) {W : Displayed (2 : ℕ) (Fin 1)}
    (hW : W.IsRexFamily) (hW' : W.IsSkeletal) {ε : ∀ a, W.Fib 0 (legs a) ⥤ A a}
    (hε : ∀ a, IsReading (ε a)) :
    ∃ (T : Displayed (2 : ℕ) (Fin 1)) (F : T ⟶ W) (h : ∀ a, T.restrict (legs a) OrderHom.id = O a),
      IsEquiv F ∧ ∀ a, Nonempty (Map.fib F 0 (legs a) ⋙ ε a ≅
        Map.fib (eqToHom (h a)) 0 (𝟙 _) ⋙ δ a) := by
  obtain ⟨G, hG, _⟩ := (hW.restrict (toZero (2 : ℕ))).exists_isIso_zero hZ
    (hW'.restrict (toZero (2 : ℕ))) hZ'
  have key (a : Fin 3) := (hW.restrict (legs a)).exists_isIso_one (hO a) (hW'.restrict (legs a))
    (hO' a) (ε := ε a) ⟨(hε a).isEquivalence, (hε a).map_scal⟩ (hδ a)
    ⟨G ≫ eqToHom (h₀ a).symm, hG.comp (isEquiv_eqToHom (h₀ a).symm).isRexMap⟩
  choose F hF hF' hF'' e using key
  let i (a : Fin 3) : W.restrict (legs a) OrderHom.id ≅ O a := asIso (F a)
  have h := exists_move_restrict_legs i (fun a => (hF a).map_scal) fun a b => heq_of_eq
    (Naming.ofIso_eq (W := W.restrict (toZero (2 : ℕ)) OrderHom.id) _ _ ((h₀ a).trans (h₀ b).symm)
      ((congrArg (· ≫ eqToHom _) (hF'' a)).trans (((Category.assoc _ _ _).trans
        (congrArg (G ≫ ·) (eqToHom_trans _ _))).trans (hF'' b).symm)))
  choose h h' using h
  refine ⟨move i, moveMap i, h, isEquiv_of_isIso (moveMap i) (moveMap_scal i), fun a => ?_⟩
  rw [← h' a]
  exact ⟨Functor.isoWhiskerLeft (Map.fib (moveMap i) 0 (legs a)) (e a).some.symm⟩

/-- Categories and products of categories are points whose restrictions are the given ones. -/
theorem exists_rexPoints :
    ∃ (o : CatCObj → Displayed (1 : ℕ) (Fin 1)) (ε : ∀ A, (o A).cat ⥤ A)
      (t : CatCProducts → Displayed (2 : ℕ) (Fin 1))
      (h₁ : ∀ τ, (t τ).restrict (SegalGamma.segalMorphism 2 0) OrderHom.id = o τ.1)
      (h₂ : ∀ τ, (t τ).restrict (SegalGamma.segalMorphism 2 1) OrderHom.id = o τ.2.1)
      (h₃ : ∀ τ, (t τ).restrict foldMorphism OrderHom.id = o τ.2.2.1),
      (∀ A, (o A).IsRexFamily ∧ IsReading (ε A)) ∧ ∀ τ, (t τ).IsRexFamily ∧
        IsProductReading (V := t τ) (τ := τ) (Map.fib (eqToHom (h₁ τ)) 0 (𝟙 _) ⋙ ε τ.1)
          (Map.fib (eqToHom (h₂ τ)) 0 (𝟙 _) ⋙ ε τ.2.1)
          (Map.fib (eqToHom (h₃ τ)) 0 (𝟙 _) ⋙ ε τ.2.2.1) := by
  obtain ⟨Z₀, hZ₀, -⟩ := exists_isRexFamily 0 fun j => j.elim0
  obtain ⟨Z, F₀, hF₀, hZ'⟩ := exists_isSkeletal Z₀
  have hZ := hZ₀.of_isEquiv hF₀
  choose o ε ho ho' h₀ hε using exists_rexPoint hZ hZ'
  have key (τ : CatCProducts) : ∃ (T : Displayed (2 : ℕ) (Fin 1))
      (h₁ : T.restrict (SegalGamma.segalMorphism 2 0) OrderHom.id = o τ.1)
      (h₂ : T.restrict (SegalGamma.segalMorphism 2 1) OrderHom.id = o τ.2.1)
      (h₃ : T.restrict foldMorphism OrderHom.id = o τ.2.2.1), T.IsRexFamily ∧
        IsProductReading (V := T) (τ := τ) (Map.fib (eqToHom h₁) 0 (𝟙 _) ⋙ ε τ.1)
          (Map.fib (eqToHom h₂) 0 (𝟙 _) ⋙ ε τ.2.1)
          (Map.fib (eqToHom h₃) 0 (𝟙 _) ⋙ ε τ.2.2.1) := by
    obtain ⟨W₀, hW₀, hW₀'⟩ := exists_isRexFamily 2 ![τ.1, τ.2.1]
    obtain ⟨W, F, hF, hW'⟩ := exists_isSkeletal W₀
    have hW := hW₀.of_isEquiv hF
    obtain ⟨ε₁, h₁⟩ := hW₀' 0
    obtain ⟨ε₂, h₂⟩ := hW₀' 1
    obtain ⟨ε₃, h⟩ := hW.exists_isProductReading (τ := τ) (h₁.of_isEquiv hF (Iso.refl _))
      (h₂.of_isEquiv hF (Iso.refl _))
    let A : Fin 3 → CatCObj := ![τ.1, τ.2.1, τ.2.2.1]
    let δ : ∀ a, W.Fib 0 (legs a) ⥤ A a
      | 0 => Map.fib F 0 _ ⋙ ε₁
      | 1 => Map.fib F 0 _ ⋙ ε₂
      | 2 => ε₃
    obtain ⟨T, G, hT, hG, e⟩ := exists_rexProduct hZ hZ' (fun a => ho (A a)) (fun a => ho' (A a))
      (fun a => h₀ (A a)) (fun a => hε (A a)) hW hW' (ε := δ) (by
        intro a
        fin_cases a
        exacts [h.first, h.second, h.total])
    exact ⟨T, hT 0, hT 1, hT 2, hW.of_isEquiv hG, h.of_isEquiv hG (e 0).some (e 1).some (e 2).some⟩
  choose t h₁ h₂ h₃ ht using key
  exact ⟨o, ε, t, h₁, h₂, h₃, fun A => ⟨ho A, hε A⟩, ht⟩

end FurtherProofs.CatC.Displayed
