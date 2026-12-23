import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.FactorizationHomology.MfldOperad.Sanity

/-!
# Restriction to disks of symmetric monoidal functors with values in sets

A symmetric monoidal functor from finitary manifolds with disjoint union to sets with disjoint
union restricts to a symmetric monoidal functor on disks.  An edge `e` of `DiskOp n` that is
coCartesian over the nerve of pointed finite sets is compared with the edge of the morphism
from its source to the family of disjoint unions, which lies in `DiskOp n` and is coCartesian
in `MfldOp n`: the universal property of `e` gives a morphism back, which is a section of the
comparison morphism after applying the functor, because the target is the nerve of a category.
A morphism whose composite with a morphism that has a retraction is coCartesian is coCartesian.

## Main results

* `InfinityCat.isCoCartesianEdge_nerveMap_mk₁_of_retraction`: over the nerve of a category, an
  edge whose composite with the edge of a morphism that has a retraction is coCartesian is
  coCartesian.
* `FactorizationHomology.isCoCartesianEdge_comp_app_of_isSymMonFunctor`: a symmetric monoidal
  functor from finitary manifolds to sets sends coCartesian edges to coCartesian edges, along
  any map to `MfldOp n` through which disjoint unions and certain `2`-simplices lift.
* `FactorizationHomology.isSymMonFunctor_ι_comp_typeFam`: the restriction to disks of such a
  functor is a symmetric monoidal functor.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace InfinityCat

/-- Let `P : E ⥤ B` be a functor and let `a`, `b` be composable morphisms of `E` such that `b`
has a retraction `c`.  If the composite `a ≫ b` is coCartesian over `B`, in the sense that
every morphism `g` out of its source whose image factors as `P (a ≫ b) ≫ w` factors uniquely
as `(a ≫ b) ≫ h` with `P h = w`, then `a` is coCartesian over `B` in the same sense. -/
theorem existsUnique_comp_eq_of_retraction {E B : Type*} [Category E] [Category B] (P : E ⥤ B)
    {x₀ x₁ x₂ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₁) (hbc : b ≫ c = 𝟙 x₁)
    (hab : ∀ ⦃z : E⦄ (g : x₀ ⟶ z) (w : P.obj x₂ ⟶ P.obj z), P.map (a ≫ b) ≫ w = P.map g →
      ∃! h : x₂ ⟶ z, P.map h = w ∧ (a ≫ b) ≫ h = g)
    ⦃z : E⦄ (g : x₀ ⟶ z) (w : P.obj x₁ ⟶ P.obj z) (hw : P.map a ≫ w = P.map g) :
    ∃! h : x₁ ⟶ z, P.map h = w ∧ a ≫ h = g := by
  have hPbc : P.map b ≫ P.map c = 𝟙 (P.obj x₁) := by
    rw [← P.map_comp, hbc, P.map_id]
  obtain ⟨h', ⟨hh'₁, hh'₂⟩, huniq⟩ := hab g (P.map c ≫ w) (by
    rw [P.map_comp, Category.assoc, ← Category.assoc (P.map b), hPbc, Category.id_comp, hw])
  refine ⟨b ≫ h', ⟨?_, ?_⟩, fun h₂ ⟨hh₂₁, hh₂₂⟩ => ?_⟩
  · rw [P.map_comp, hh'₁, ← Category.assoc, hPbc, Category.id_comp]
  · rw [← Category.assoc, hh'₂]
  · have hch : c ≫ h₂ = h' := huniq _ ⟨by rw [P.map_comp, hh₂₁], by
      rw [Category.assoc, ← Category.assoc b c h₂, hbc, Category.id_comp, hh₂₂]⟩
    rw [← hch, ← Category.assoc, hbc, Category.id_comp]

/-- Let `a`, `b` be composable morphisms of a category `E` over `B` such that `b` has a
retraction.  If the edge of the composite `a ≫ b` is coCartesian for the map of nerves, then so
is the edge of `a`. -/
theorem isCoCartesianEdge_nerveMap_mk₁_of_retraction {E B : Type u} [Category.{v} E]
    [Category.{v} B] (P : E ⥤ B) {x₀ x₁ x₂ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₁)
    (hbc : b ≫ c = 𝟙 x₁)
    (hab : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (a ≫ b))) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ a) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff P a).2 (existsUnique_comp_eq_of_retraction P a b c hbc
    ((isCoCartesianEdge_nerveMap_mk₁_iff P (a ≫ b)).1 hab))

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

/-- Let `j : K ⟶ MfldOp n` be a map through which the morphisms from a family to the families
of disjoint unions of its members lift, as do the `2`-simplices of `MfldOp n` whose two edges
out of the first vertex lift.  Then a symmetric monoidal functor from finitary manifolds with
disjoint union to sets with disjoint union sends every edge of `K` that is coCartesian over
the nerve of pointed finite sets to a coCartesian edge of the finite families of types. -/
theorem isCoCartesianEdge_comp_app_of_isSymMonFunctor {K : SSet.{1}} (j : K ⟶ MfldOp.{0} n)
    (hj₁ : ∀ (k : K _⦋0⦌) (X : MfldOp.Fam.{0} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)),
      j.app _ k = (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X) →
      ∃ g : K _⦋1⦌, K.δ 1 g = k ∧ j.app _ g =
        (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (MfldOp.Fam.pushHom X α)))
    (hj₂ : ∀ (s : (MfldOp.{0} n) _⦋2⦌) (a b : K _⦋1⦌), (MfldOp.{0} n).δ 2 s = j.app _ a →
      (MfldOp.{0} n).δ 1 s = j.app _ b →
      ∃ t : K _⦋2⦌, K.δ 2 t = a ∧ K.δ 1 t = b ∧ j.app _ t = s)
    (Φ : MfldOp.{0} n ⟶ nerve TypeFam) (hΦ : IsSymMonFunctor (MfldOp.proj n) TypeFam.proj Φ)
    (e : K _⦋1⦌) (he : IsCoCartesianEdge (j ≫ MfldOp.proj n) e) :
    IsCoCartesianEdge TypeFam.proj ((j ≫ Φ).app _ e) := by
  obtain ⟨X, Y, φ, hφ⟩ : ∃ (X Y : MfldOp.Fam.{0} n) (φ : X ⟶ Y), j.app _ e =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ (j.app _ e)⟩
  let α : FinPtd.of.{1} X.1 ⟶ FinPtd.of Y.1 := MfldOp.Fam.Hom.index φ
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := MfldOp.Fam.existsUnique_pushHom_comp_eq X α (β := some) φ
    (fun i => (Option.bind_fun_some _).symm)
  -- the morphism to the family of disjoint unions, as an edge of `K` out of the source of `e`
  have hsrc : j.app _ (K.δ 1 e) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X) := by
    rw [SSet.δ_naturality_apply, hφ]
    exact MfldOp.δ_one_ofNerve_app_mk₁ φ
  obtain ⟨g, hg1, hg2⟩ := hj₁ (K.δ 1 e) X α hsrc
  have hpe : (j ≫ MfldOp.proj n).app _ e = ComposableArrows.mk₁ α := by
    change (MfldOp.proj n).app _ (j.app _ e) = _
    rw [hφ]
    exact MfldOp.proj_app_edge φ
  have hpg : (j ≫ MfldOp.proj n).app _ g = ComposableArrows.mk₁ α := by
    change (MfldOp.proj n).app _ (j.app _ g) = _
    rw [hg2]
    exact MfldOp.proj_app_edge _
  -- the factorisation of that morphism through `e`
  obtain ⟨σ, hσ2, hσ1, hστ⟩ := he.exists_two_simplex g hg1
    (ComposableArrows.mk₂ α (𝟙 _)) ((nerve.δ₂_mk₂_eq _ _).trans hpe.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (Category.comp_id _)).trans hpg.symm))
  -- the two other faces of the `3`-simplex that compares the factorisations
  obtain ⟨σ₁, hσ₁2, hσ₁1, hσ₁⟩ := hj₂ ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ (MfldOp.Fam.pushHom X α) ψ)) g e
    ((MfldOp.δ_two_ofNerve_app_mk₂ _ _).trans hg2.symm)
    ((MfldOp.δ_one_ofNerve_app_mk₂ _ _).trans ((congrArg _ (congrArg _ hψ₂)).trans hφ.symm))
  obtain ⟨σ₂, hσ₂2, hσ₂1, hσ₂⟩ := hj₂ ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ φ (𝟙 Y))) e e
    ((MfldOp.δ_two_ofNerve_app_mk₂ _ _).trans hφ.symm)
    ((MfldOp.δ_one_ofNerve_app_mk₂ _ _).trans
      ((congrArg _ (congrArg _ (Category.comp_id φ))).trans hφ.symm))
  obtain ⟨ρ, -, hρ2, hρ3, -⟩ := he.exists_three_simplex σ₁ σ₂ σ hσ2 (hσ₂2.trans hσ2.symm)
    (hσ₁2.trans hσ1.symm) (hσ₁1.trans hσ₂1.symm) (ComposableArrows.mk₃ α (𝟙 _) (𝟙 _))
    (by
      change _ = (MfldOp.proj n).app _ (j.app _ σ₁)
      rw [hσ₁, MfldOp.proj_app_ofNerve_app_mk₂, hψ₁]
      exact (nerve_δ₁_mk₃ _ _ _).trans
        (congrArg (fun f => ComposableArrows.mk₂ f (𝟙 (FinPtd.of.{1} Y.1))) (Category.comp_id α)))
    (by
      change _ = (MfldOp.proj n).app _ (j.app _ σ₂)
      rw [hσ₂, MfldOp.proj_app_ofNerve_app_mk₂]
      exact (nerve_δ₂_mk₃ _ _ _).trans
        (congrArg (ComposableArrows.mk₂ α) (Category.comp_id (𝟙 (FinPtd.of.{1} Y.1)))))
    ((nerve_δ₃_mk₃ _ _ _).trans hστ.symm)
  -- the image of the `3`-simplex is a chain of three morphisms of families of types
  obtain ⟨x₀, x₁, x₂, x₃, a, b, c, hρ⟩ := ComposableArrows.mk₃_surjective ((j ≫ Φ).app _ ρ)
  have hσ' : (j ≫ Φ).app _ σ = ComposableArrows.mk₂ a b := by
    have h := SSet.δ_naturality_apply (j ≫ Φ) (3 : Fin 4) ρ
    rw [hρ3, hρ] at h
    exact h.trans (nerve_δ₃_mk₃ _ _ _)
  have hσ₂' : (j ≫ Φ).app _ σ₂ = ComposableArrows.mk₂ a (b ≫ c) := by
    have h := SSet.δ_naturality_apply (j ≫ Φ) (2 : Fin 4) ρ
    rw [hρ2, hρ] at h
    exact h.trans (nerve_δ₂_mk₃ _ _ _)
  -- the image of `e` is the edge of `a`, the image of the edge to the disjoint unions is `a ≫ b`
  have he' : (j ≫ Φ).app _ e = ComposableArrows.mk₁ a := by
    have h := SSet.δ_naturality_apply (j ≫ Φ) (2 : Fin 3) σ
    rw [hσ2, hσ'] at h
    exact h.trans (nerve.δ₂_mk₂_eq _ _)
  have hg' : (j ≫ Φ).app _ g = ComposableArrows.mk₁ (a ≫ b) := by
    have h := SSet.δ_naturality_apply (j ≫ Φ) (1 : Fin 3) σ
    rw [hσ1, hσ'] at h
    exact h.trans (nerve.δ₁_mk₂_eq _ _)
  have hco : IsCoCartesianEdge TypeFam.proj (ComposableArrows.mk₁ (a ≫ b)) := by
    rw [← hg']
    change IsCoCartesianEdge TypeFam.proj (Φ.app _ (j.app _ g))
    rw [hg2]
    exact hΦ.2 _ (MfldOp.isCoCartesianEdge_pushHom X α)
  -- the last edge of the second face is the image of a degenerate edge: `b ≫ c` is an identity
  have hdeg : (j ≫ Φ).app _ (K.δ 0 σ₂) = ComposableArrows.mk₁ (b ≫ c) := by
    have h := SSet.δ_naturality_apply (j ≫ Φ) (0 : Fin 3) σ₂
    rw [hσ₂'] at h
    exact h.trans (nerve.δ₀_mk₂_eq _ _)
  have hdeg' : j.app _ (K.δ 0 σ₂) = (MfldOp.{0} n).σ 0
      ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)) := by
    rw [SSet.δ_naturality_apply, hσ₂]
    exact ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)) (0 : Fin 3)
      (ComposableArrows.mk₂ φ (𝟙 Y))).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq φ (𝟙 Y)))).trans
      ((congrArg _ (nerve.σ₀_mk₀_eq Y).symm).trans
        (SSet.σ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)) (0 : Fin 1)
          (ComposableArrows.mk₀ Y)))
  obtain ⟨Z, hZ⟩ := ComposableArrows.mk₀_surjective
    (Φ.app _ ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)))
  have hbc' : ComposableArrows.mk₁ (b ≫ c) = ComposableArrows.mk₁ (𝟙 Z) := by
    rw [← hdeg]
    change Φ.app _ (j.app _ (K.δ 0 σ₂)) = _
    rw [hdeg']
    exact (SSet.σ_naturality_apply Φ (0 : Fin 1) _).trans
      ((congrArg _ hZ).trans (nerve.σ₀_mk₀_eq Z))
  obtain ⟨h₁, h₃, hbc⟩ := (mk₁_eq_mk₁_iff _ _).1 hbc'
  subst h₁ h₃
  simp only [eqToHom_refl, Category.comp_id] at hbc
  rw [he']
  exact isCoCartesianEdge_nerveMap_mk₁_of_retraction TypeFam.index a b c hbc hco

/-- The restriction to disks of a symmetric monoidal functor from finitary manifolds with
disjoint union to sets with disjoint union is a symmetric monoidal functor. -/
theorem isSymMonFunctor_ι_comp_typeFam (Φ : MfldOp.{0} n ⟶ nerve TypeFam)
    (hΦ : IsSymMonFunctor (MfldOp.proj n) TypeFam.proj Φ) :
    IsSymMonFunctor ((DiskOp.{0} n).ι ≫ MfldOp.proj n) TypeFam.proj ((DiskOp.{0} n).ι ≫ Φ) := by
  refine ⟨by rw [Category.assoc, hΦ.1], fun e he => ?_⟩
  refine isCoCartesianEdge_comp_app_of_isSymMonFunctor (DiskOp.{0} n).ι (fun k X l α hk => ?_)
    (fun s a b ha hb => ?_) Φ hΦ e he
  · have hk' : k.1 = (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌)
        (nerveEquiv.symm X) := hk
    exact ⟨⟨_, mem_diskOp_ofNerve_app_mk₁_pushHom
        ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X))
        (hk' ▸ k.2) α⟩,
      Subtype.ext ((MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom X α)).trans hk'.symm), rfl⟩
  · exact ⟨⟨s, mem_diskOp_of_δ_mem s (ha ▸ a.2) (hb ▸ b.2)⟩, Subtype.ext ha, Subtype.ext hb, rfl⟩

end FactorizationHomology
