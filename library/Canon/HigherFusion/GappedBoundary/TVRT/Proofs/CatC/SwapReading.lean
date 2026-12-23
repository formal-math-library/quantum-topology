/-
The exchange of the two factors of a product of displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexReadings

/-!
# Exchange of the factors of a product

The exchange of the two points of `⟨2⟩` exchanges the two factors of the product that a displayed
category over `⟨2⟩` stands for.

## Main results

* `FurtherProofs.CatC.Displayed.nonempty_pushFunctor`: functors that move objects exist.
* `FurtherProofs.CatC.Displayed.IsProductReading.swap`
-/

open CategoryTheory HigherCat HigherFusion
open TensorCat (foldMorphism swapMorphism)

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma}

/-- If cocartesian morphisms move all objects, then a functor does. -/
theorem nonempty_pushFunctor {P : Type} [Preorder P] {W : Displayed m P} {i j : P} {h : i ≤ j}
    {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (H : ∀ x : W.Ob i r, ∃ (y : W.Ob j (r ≫ g)) (a : W.Hom h g x y), W.IsCocart a) :
    Nonempty (W.PushFunctor h r g) := by
  choose y a ha using H
  have inj {x : W.Ob i r} {z : W.Ob j (r ≫ g)} {b c : W.Hom le_rfl (r := r ≫ g) (𝟙 l) (y x) z}
      (e : (W.comp (a x) b : W.Hom h g x z) = W.comp (a x) c) : b = c :=
    (ha x le_rfl (𝟙 l) z).1 e
  have key (x x' : W.Ob i r) (b : W.Hom le_rfl (𝟙 k) x x') :
      ∃ c : W.Hom le_rfl (r := r ≫ g) (𝟙 l) (y x) (y x'),
        (W.comp (a x) c : W.Hom h g x (y x')) = W.comp b (a x') :=
    (ha x le_rfl (𝟙 l) (y x')).2 (W.comp b (a x') : W.Hom h g x (y x'))
  choose f hf using key
  exact ⟨{
    functor :=
      { obj := y
        map := f _ _
        map_id := fun x => inj ((hf x x (W.id x)).trans ((W.id_comp _).trans (W.comp_id _).symm))
        map_comp := fun {x x' x''} b c => inj ((hf x x'' (W.comp b c)).trans
          ((W.assoc b c (a x'')).trans ((comp_congr_right b (hf x' x'' c)).symm.trans
            ((W.assoc b (a x') (f x' x'' c)).symm.trans
              ((comp_congr (hf x x' b) (f x' x'' c)).symm.trans
                (W.assoc (a x) (f x x' b) (f x' x'' c))))))) }
    arrow := a
    isCocart := ha
    naturality := fun b => (hf _ _ b).symm }⟩

/-- A reading of the objects over a map to `⟨1⟩` is one of the restriction along this map. -/
theorem isReading_eqToHom_comp_iff {V : Displayed m (Fin 1)} {r : m ⟶ (1 : ℕ)}
    {X : Displayed (1 : ℕ) (Fin 1)} (h : V.restrict r OrderHom.id = X) {A : CatCObj}
    {ε : X.cat ⥤ A} :
    IsReading (V := V) (r := r) (Map.fib (eqToHom h) 0 (𝟙 _) ⋙ ε) ↔ IsReading ε := by
  subst h
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- If `s ≫ t = u`, then the functors that move the objects over `u` give functors that move the
objects over `s`: these are first moved along `t`. -/
theorem exists_pushFunctor_restrict {k k' : SegalGamma} {V : Displayed m (Fin 1)} {s : m ⟶ k}
    {t : k ⟶ k'} {u : m ⟶ k'} (hu : s ≫ t = u) (hV : V.IsRexFamily) :
    ∃ S : V.Fib 0 s ⥤ V.Fib 0 u, ∀ {r : k' ⟶ (1 : ℕ)} {r' : k ⟶ (1 : ℕ)} (_ : t ≫ r = r')
      (π : V.PushFunctor (le_refl 0) u r)
      (h : (V.restrict s OrderHom.id).restrict r' OrderHom.id = V.restrict (u ≫ r) OrderHom.id),
      ∃ π' : (V.restrict s OrderHom.id).PushFunctor (le_refl 0) (𝟙 k) r',
        π'.functor ⋙ Map.fib (eqToHom h) 0 (𝟙 _) = S ⋙ π.functor := by
  subst hu
  obtain ⟨σ⟩ := nonempty_pushFunctor (h := le_refl 0) (r := s) (hV.exists_isCocart t)
  refine ⟨σ.functor, fun {r r'} hr π h => ?_⟩
  subst hr
  exact ⟨(σ.comp π).restrict s OrderHom.id, rfl⟩

/-- The exchange of the two points is its own inverse. -/
theorem swapMorphism_comp_self : swapMorphism ≫ swapMorphism = 𝟙 _ := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j : Fin 3 => ?_))
  fin_cases j <;> rfl

/-- Exchange of the points of `⟨2⟩` exchanges the factors of a product. -/
theorem IsProductReading.swap {V : Displayed (2 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    {τ : CatCProducts} {X₁ X₂ X₃ : Displayed (1 : ℕ) (Fin 1)}
    {h₁ : V.restrict (SegalGamma.segalMorphism 2 0) OrderHom.id = X₁}
    {h₂ : V.restrict (SegalGamma.segalMorphism 2 1) OrderHom.id = X₂}
    {h₃ : V.restrict foldMorphism OrderHom.id = X₃} {ε₁ : X₁.cat ⥤ τ.1} {ε₂ : X₂.cat ⥤ τ.2.1}
    {ε₃ : X₃.cat ⥤ τ.2.2.1}
    (h : IsProductReading (V := V) (τ := τ) (Map.fib (eqToHom h₁) 0 (𝟙 _) ⋙ ε₁)
      (Map.fib (eqToHom h₂) 0 (𝟙 _) ⋙ ε₂) (Map.fib (eqToHom h₃) 0 (𝟙 _) ⋙ ε₃))
    (T' : CatCProduct τ.2.1 τ.1 τ.2.2.1) (e : τ.2.2.2.1.flip ≅ T'.1)
    (h₁' : (V.restrict swapMorphism OrderHom.id).restrict (SegalGamma.segalMorphism 2 0)
      OrderHom.id = X₂)
    (h₂' : (V.restrict swapMorphism OrderHom.id).restrict (SegalGamma.segalMorphism 2 1)
      OrderHom.id = X₁)
    (h₃' : (V.restrict swapMorphism OrderHom.id).restrict foldMorphism OrderHom.id = X₃) :
    IsProductReading (V := V.restrict swapMorphism OrderHom.id)
      (τ := ⟨τ.2.1, τ.1, τ.2.2.1, T'⟩) (Map.fib (eqToHom h₁') 0 (𝟙 _) ⋙ ε₂)
      (Map.fib (eqToHom h₂') 0 (𝟙 _) ⋙ ε₁) (Map.fib (eqToHom h₃') 0 (𝟙 _) ⋙ ε₃) := by
  refine ⟨(isReading_eqToHom_comp_iff h₁').2 ((isReading_eqToHom_comp_iff h₂).1 h.second),
    (isReading_eqToHom_comp_iff h₂').2 ((isReading_eqToHom_comp_iff h₁).1 h.first),
    (isReading_eqToHom_comp_iff h₃').2 ((isReading_eqToHom_comp_iff h₃).1 h.total), ?_⟩
  subst h₁ h₂ h₃
  obtain ⟨π₁, π₂, π₃, ⟨i⟩⟩ := h.exists_iso
  obtain ⟨S, hS⟩ := exists_pushFunctor_restrict swapMorphism_comp_self hV
  obtain ⟨π₂', e₂⟩ := hS TensorCat.swapMorphism_comp_segalMorphism_one π₂ h₁'
  obtain ⟨π₁', e₁⟩ := hS TensorCat.swapMorphism_comp_segalMorphism_zero π₁ h₂'
  obtain ⟨π₃', e₃⟩ := hS TensorCat.swapMorphism_comp_foldMorphism π₃ h₃'
  let M := τ.2.2.2.1
  let F := (S ⋙ π₂.functor ⋙ ε₂).prod' (S ⋙ π₁.functor ⋙ ε₁)
  have i₁ : F ⋙ Functor.uncurry.obj T'.1 ≅ F ⋙ CategoryTheory.Prod.swap _ _ ⋙
      Functor.uncurry.obj M :=
    Functor.isoWhiskerLeft F (Functor.uncurry.mapIso e.symm ≪≫ Functor.uncurryObjFlip M)
  have i₂ : F ⋙ CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj M ≅ S ⋙ π₃.functor ⋙ ε₃ :=
    Functor.isoWhiskerLeft S i
  have h₂ : π₂'.functor ⋙ Map.fib (eqToHom h₁') 0 (𝟙 _) ⋙ ε₂ = S ⋙ π₂.functor ⋙ ε₂ :=
    congrArg (· ⋙ ε₂) e₂
  have h₁ : π₁'.functor ⋙ Map.fib (eqToHom h₂') 0 (𝟙 _) ⋙ ε₁ = S ⋙ π₁.functor ⋙ ε₁ :=
    congrArg (· ⋙ ε₁) e₁
  have h₃ : S ⋙ π₃.functor ⋙ ε₃ = π₃'.functor ⋙ Map.fib (eqToHom h₃') 0 (𝟙 _) ⋙ ε₃ :=
    congrArg (· ⋙ ε₃) e₃.symm
  have i₀ := eqToIso (congrArg₂ (fun A B => Functor.prod' A B ⋙ Functor.uncurry.obj T'.1) h₂ h₁)
  exact ⟨π₂', π₁', π₃', ⟨i₀ ≪≫ i₁ ≪≫ i₂ ≪≫ eqToIso h₃⟩⟩

end FurtherProofs.CatC.Displayed
