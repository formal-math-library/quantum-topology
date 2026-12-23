import Canon.Bridge.Proofs.FactorizationHomology.Properties.SymMon
import Canon.Lemmas.FactorizationHomology.Properties.UnionsOfCubes

/-!
# Symmetric monoidal maps on the families of unions of cubes

The morphism to the unions of cubes is exact.  So the restriction to the families of unions of
cubes of a map on framed manifolds that sends exact morphisms to coCartesian edges is symmetric
monoidal.

## Main results

* `FactorizationHomology.FrOp.isSymMonFunctor_cubeFamilies_of_isExact`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace RectFam

/-- The inclusion of the mapping spaces sends the vertex of a morphism to that of its morphism
of families. -/
theorem homMap_app_homEquiv' {a b : RectFam.{w} n} (f : a ⟶ b) :
    (TopCat.toSSet.map (homMap a b)).app (op ⦋0⦌) (SimplicialCategory.homEquiv' a b f) =
      SimplicialCategory.homEquiv' a.1 b.1 f.1 := by
  rw [homEquiv'_eq, FrFam.homEquiv'_eq]
  rfl

end RectFam

namespace FrOp

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} {F : FrOp.{w} n ⟶ V}

/-- If a map over pointed finite sets sends exact morphisms to coCartesian edges, its restriction
to the families of unions of cubes is symmetric monoidal. -/
theorem isSymMonFunctor_cubeFamilies_of_isExact (hq : InnerFibration q)
    (hF : F ≫ q = proj.{w} n)
    (h : ∀ (X Y : FrFam.{w} n) (f : X ⟶ Y), FrFam.Hom.IsExact f →
      IsCoCartesianEdge q (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    IsSymMonFunctor (cubeFamilies.proj.{w} n) q ((cubeFamilies.{w} n).ι ≫ F) := by
  refine ⟨by rw [Category.assoc, hF], fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((RectFam.nerveIso.{w} (n := n)).hom.app (op ⦋1⦌)))).2 ε
  obtain ⟨a, b, f, rfl⟩ : ∃ (a b : RectFam.{w} n) (f : a ⟶ b),
      T = (CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ T⟩
  have hεf : ε.1 = (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := by
    rw [← hT]
    exact RectFam.nerveMap_app_edge f
  obtain ⟨N, e, he, hex, hstr⟩ :=
    RectFam.exists_isExact_rect a (l := b.1.card) (FrFam.Hom.index f.1)
  let A := InfinityCat.fullSubcomplex (SimplicialNerve (RectFam.{w} n)) Set.univ
  have : IsIso A.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => Set.mem_univ _⟩, rfl⟩⟩
  have hpb : IsPullback (A.ι ≫ RectFam.nerveIso.hom)
      (A.ι ≫ RectFam.proj.{w} (n := n)) (cubeFamilies.proj.{w} n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id, Category.assoc, RectFam.nerveIso_hom_comp_proj]⟩
  have hf := IsCoCartesianEdge.of_isPullback hpb
    (e := (⟨_, fun _ => Set.mem_univ _⟩ : (A : SSet.{w}) _⦋1⦌)) (hT ▸ hε)
  obtain ⟨g, g', γ₁, γ₂, hfac, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (RectFam.index.{w} n) RectFam.isConstantOnEdges_index RectFam.proj (fun _ _ => rfl)
      Set.univ e hstr f (𝟙 _) (𝟙 _) (Category.comp_id _) (Category.comp_id _)
      ((Category.comp_id _).trans he) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hf
  have hδ : ∀ {c d : RectFam.{w} n} (γ : (SimplicialCategory.sHom c d) _⦋1⦌) (k : Fin 2)
      (u : c ⟶ d), (SimplicialCategory.sHom c d).δ k γ = SimplicialCategory.homEquiv' c d u →
      (SimplicialCategory.sHom c.1 d.1).δ k ((TopCat.toSSet.map (RectFam.homMap c d)).app _ γ) =
        SimplicialCategory.homEquiv' c.1 d.1 u.1 := fun {c d} γ k u hu =>
    ((SSet.δ_naturality_apply (TopCat.toSSet.map (RectFam.homMap c d)) k γ).symm).trans
      ((congrArg _ hu).trans (RectFam.homMap_app_homEquiv' u))
  have hd : ∀ k : Fin 3,
      V.δ k (F.app _ ((ofNerve n).app (op ⦋2⦌) (ComposableArrows.mk₂ e.1 g.1))) =
        F.app _ ((ofNerve n).app (op ⦋1⦌) ((nerve _).δ k (ComposableArrows.mk₂ e.1 g.1))) :=
    fun k => ((SSet.δ_naturality_apply F k _).symm).trans
      (congrArg _ (SSet.δ_naturality_apply (ofNerve.{w} n) k _).symm)
  have key := IsCoCartesianEdge.comp_triangle hq
    (F.app _ ((ofNerve n).app (op ⦋2⦌) (ComposableArrows.mk₂ e.1 g.1))) ?_ ?_
  · rw [hd 1, nerve.δ₁_mk₂_eq] at key
    have hfac' : e.1 ≫ g.1 = f.1 := congrArg Subtype.val hfac
    rw [hfac', ← hεf] at key
    exact key
  · rw [hd 2, nerve.δ₂_mk₂_eq]
    exact h _ _ e.1 hex
  · rw [hd 0, nerve.δ₀_mk₂_eq]
    have k₁ := hδ γ₁ (1 : Fin 2) (𝟙 (RectFam.cubes N)) h₁
    have k₁' := hδ γ₁ (0 : Fin 2) (g ≫ g') h₁'
    have k₂ := hδ γ₂ (1 : Fin 2) (𝟙 b) h₂
    have k₂' := hδ γ₂ (0 : Fin 2) (g' ≫ g) h₂'
    have hequiv := isEquivalenceEdge_app_of_homotopyInverse (F := F) (X := (RectFam.cubes N).1)
      (Y := b.1) g.1 g'.1
      ((TopCat.toSSet.map (RectFam.homMap _ _)).app _ γ₁)
      ((TopCat.toSSet.map (RectFam.homMap _ _)).app _ γ₂) k₁ k₁' k₂ k₂'
    exact isCoCartesianEdge_of_isEquivalenceEdge hq hequiv

end FrOp

end FactorizationHomology
