/-
The 1-morphisms of a symmetric monoidal 2-category over finite pointed sets as families.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringImages
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Folds of strings

In a diagram of 2-categories over Segal's category `Γ` whose edges over `⟨k⟩` are families of edges
over `⟨1⟩` the images along a map `⟨k⟩ ⟶ ⟨1⟩` multiply the members of a family that the map does not
forget.

## Main results

* `FurtherProofs.CatC.StringBicat.isFold`
-/

open CategoryTheory HigherCat Bicategory

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}

section

variable [HasEdgeFamilies Q]

/-- A map of edges is an isomorphism if its members are. -/
private theorem isIso_of_push {m : ℕ} {g g' : Simplices Q 1 m}
    (h : (vertex 0).obj g = (vertex 0).obj g') (h' : (vertex 1).obj g = (vertex 1).obj g')
    (φ : g ⟶ g') (hφ : ∀ j, IsIso ((Images.push (SegalGamma.segalMorphism m j)).map φ)) :
    IsIso φ := by
  obtain ⟨ψ, hψ, -⟩ := HasEdgeFamilies.existsUnique_hom h.symm h'.symm
    fun j => inv ((Images.push (SegalGamma.segalMorphism m j)).map φ)
  exact ⟨ψ, (HasEdgeFamilies.existsUnique_hom rfl rfl fun j => 𝟙 _).unique
    (fun j => by simp [hψ]) fun j => by simp, (HasEdgeFamilies.existsUnique_hom rfl rfl
      fun j => 𝟙 _).unique (fun j => by simp [hψ]) fun j => by simp⟩

end

/-- Maps that forget everything run through `⟨0⟩`. -/
private theorem exists_comp_eq {m k : ℕ} {s : @Quiver.Hom SegalGamma _ m k}
    (hs : ∀ i : Fin m, s.hom.toFun i.succ = 0) :
    ∃ (f : @Quiver.Hom SegalGamma _ m (0 : ℕ)) (g : @Quiver.Hom SegalGamma _ (0 : ℕ) k),
      f ≫ g = s :=
  ⟨SegalGamma.ofFun fun _ => 0, SegalGamma.ofFun fun _ => 0, SegalGamma.hom_ext
    (Fin.cases s.hom.map_point.symm fun i => (hs i).symm)⟩

private theorem segalMorphism_succ {k : ℕ} (i j : Fin k) :
    (SegalGamma.segalMorphism k j).hom.toFun i.succ = (if i = j then 1 else 0 : Fin 2) := by
  change (if i.succ.val = j.succ.val then 1 else 0 : Fin 2) = _
  simp [Fin.ext_iff]

namespace StringBicat

variable [IsStringGamma Q]

/-- The 1-morphisms over `⟨k⟩` are families of 1-morphisms over `⟨1⟩`, of which a map
`⟨k⟩ ⟶ ⟨1⟩` multiplies those that it does not forget. -/
theorem isFold [HasEdgeFamilies Q] {b : ∀ k, StringBicat Q k}
    (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l) {k : SegalGamma}
    (g : k ⟶ (1 : ℕ)) : IsFold (b k) (b (1 : ℕ)) {j : Fin k | g.hom.toFun j.succ ≠ 0}
      (fun j => pushFunctor (SegalGamma.segalMorphism k j)) (pushFunctor g) where
  unit j := hb _
  fold_unit := hb g
  isEquivalence {x y x' y'} hx hy :=
    { faithful := ⟨fun {u w f f'} h =>
        (HasEdgeFamilies.existsUnique_hom (u.source.trans w.source.symm)
          (u.target.trans w.target.symm) _).unique (fun j => congrFun h j) fun j => rfl⟩
      full := ⟨fun {u w} f => by
        obtain ⟨v, hv, -⟩ := HasEdgeFamilies.existsUnique_hom (u.source.trans w.source.symm)
          (u.target.trans w.target.symm) f
        exact ⟨v, funext hv⟩⟩
      essSurj := ⟨fun f => by
        obtain ⟨u, hu, hu', e⟩ := HasEdgeFamilies.exists_edge x y (fun j => (f j).val)
          (fun j => (f j).source.trans (hx j).symm) fun j => (f j).target.trans (hy j).symm
        exact ⟨⟨u, hu, hu'⟩, ⟨Pi.isoMk fun j => isoMk (e j).some⟩⟩⟩ }
  isIso_map {x y x' y'} hx hy x₁ y₁ hx₁ hy₁ u w φ h := by
    let κ : k ⟶ k := SegalGamma.ofFun fun j : Fin k => if g.hom.toFun j.succ = 0 then 0 else j.succ
    have hκ : ∀ (i : Fin k) {l : ℕ} (s : @Quiver.Hom SegalGamma _ k l), (κ ≫ s).hom.toFun i.succ =
        if g.hom.toFun i.succ = 0 then (0 : Fin (l + 1)) else s.hom.toFun i.succ := fun i l s => by
      change s.hom.toFun (if g.hom.toFun i.succ = 0 then 0 else i.succ) = _
      split_ifs
      · exact s.hom.map_point
      · rfl
    have hκg : κ ≫ g = g := SegalGamma.hom_ext (Fin.cases rfl fun i => by
      rw [hκ]
      split_ifs with h
      · exact h.symm
      · rfl)
    have h1 : IsIso ((Images.push κ).map (show u.val ⟶ w.val from φ)) :=
      isIso_of_push (g := (Images.push κ).obj u.val) (g' := (Images.push κ).obj w.val)
        (congrArg (Images.push κ).obj (u.source.trans w.source.symm))
        (congrArg (Images.push κ).obj (u.target.trans w.target.symm)) _ fun j => by
        change IsIso ((Images.push (κ ≫ SegalGamma.segalMorphism k j)).map
          (show u.val ⟶ w.val from φ))
        by_cases hj : g.hom.toFun j.succ = 0
        · obtain ⟨f, f', hf⟩ := exists_comp_eq (s := κ ≫ SegalGamma.segalMorphism k j) fun i => by
            rw [hκ, segalMorphism_succ]
            split_ifs with h h'
            · rfl
            · exact (h (h' ▸ hj)).elim
            · rfl
          have : IsIso ((Images.push f).map (show u.val ⟶ w.val from φ)) :=
            isIso_of_push (g := (Images.push f).obj u.val) (g' := (Images.push f).obj w.val)
              (congrArg (Images.push f).obj (u.source.trans w.source.symm))
              (congrArg (Images.push f).obj (u.target.trans w.target.symm)) _ fun j => j.elim0
          rw [← hf]
          exact inferInstanceAs (IsIso ((Images.push f').map ((Images.push f).map
            (show u.val ⟶ w.val from φ))))
        · have : κ ≫ SegalGamma.segalMorphism k j = SegalGamma.segalMorphism k j :=
            SegalGamma.hom_ext (Fin.cases rfl fun i => by
              rw [hκ, segalMorphism_succ]
              split_ifs with h h'
              · exact (hj (h' ▸ h)).elim
              · rfl
              · rfl
              · rfl)
          rw [this]
          obtain ⟨ψ, h, h'⟩ := h j hj
          exact ⟨ψ, h, h'⟩
    have h2 : IsIso ((Images.push (κ ≫ g)).map (show u.val ⟶ w.val from φ)) :=
      inferInstanceAs (IsIso ((Images.push g).map ((Images.push κ).map
        (show u.val ⟶ w.val from φ))))
    rw [hκg] at h2
    obtain ⟨ψ, h, h'⟩ := h2
    exact ⟨ψ, h, h'⟩
  exists_slot j hj := by
    let ι : @Quiver.Hom SegalGamma _ (1 : ℕ) k := SegalGamma.ofFun fun _ : Fin 1 => j.succ
    have h1 : ∀ {s : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}, s = 𝟙 _ →
        Nonempty ((pushFunctor s).functor (hb s) (hb s) ≅ 𝟭 (b (1 : ℕ) ⟶ b (1 : ℕ))) := by
      rintro _ rfl
      exact ⟨Iso.refl _⟩
    have h2 : ∀ u w : b (0 : ℕ) ⟶ b (0 : ℕ), ∃ v : u ⟶ w, ∀ v', v' = v := fun u w => by
      obtain ⟨v, -, hv⟩ := HasEdgeFamilies.existsUnique_hom (m := 0)
        (u.source.trans w.source.symm) (u.target.trans w.target.symm) fun j => j.elim0
      exact ⟨v, fun v' => hv v' fun j => j.elim0⟩
    choose v hv using h2
    have h3 : ∀ {u w : b (0 : ℕ) ⟶ b (0 : ℕ)} (a a' : u ⟶ w), a = a' := fun a a' =>
      (hv _ _ a).trans (hv _ _ a').symm
    have h4 : ∀ {s : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)},
        (∃ (f : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ))
          (f' : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)), f ≫ f' = s) →
        Nonempty ((pushFunctor s).functor (hb s) (hb s) ≅
          (Functor.const (b (1 : ℕ) ⟶ b (1 : ℕ))).obj (𝟙 (b (1 : ℕ)))) := by
      rintro _ ⟨f, f', rfl⟩
      have e : (pushFunctor f).functor (hb f) (hb f) ≅
          (Functor.const (b (1 : ℕ) ⟶ b (1 : ℕ))).obj (𝟙 (b (0 : ℕ))) :=
        NatIso.ofComponents (fun u => ⟨v _ _, v _ _, h3 _ _, h3 _ _⟩) fun _ => h3 _ _
      exact ⟨Functor.isoWhiskerRight e ((pushFunctor f').functor (hb f') (hb f')) ≪≫
        NatIso.ofComponents (fun _ => (pushFunctor f').idIso (hb f')) fun _ => by simp⟩
    have h5 : ∀ {s : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}, s.hom.toFun 1 = 1 → s = 𝟙 _ :=
      fun {s} hs => SegalGamma.hom_ext (Fin.cases s.hom.map_point fun i => by
        obtain rfl := Subsingleton.elim i 0
        exact hs)
    exact ⟨(pushFunctor ι).functor (hb ι) (hb ι), h1 (s := ι ≫ SegalGamma.segalMorphism k j)
        (h5 ((segalMorphism_succ j j).trans (if_pos rfl))),
      fun i hi => h4 (s := ι ≫ SegalGamma.segalMorphism k i) (exists_comp_eq fun _ =>
        (segalMorphism_succ j i).trans (if_neg hi.symm)),
      h1 (s := ι ≫ g) (h5 ((by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) _ hj))⟩

end StringBicat

end FurtherProofs.CatC
