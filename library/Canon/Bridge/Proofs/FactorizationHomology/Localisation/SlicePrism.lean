/-
Simplices of a fat slice given by prisms.
-/
import Canon.Lemmas.InfinityCat.OverSliceCone

/-!
# Prisms and simplices of the fat slice over a vertex

A map out of `Δ[n] ⊗ Δ[1]` constant at `x` over the vertex `1` is an `n`-simplex of the fat slice
over `x`, every simplex of the slice is one, and monotone maps of the vertices give maps of
prisms.

* `FactorizationHomology.Bridge.sliceSimplex`, `exists_eq_sliceSimplex`, `map_sliceSimplex`.
* `forget_app_sliceSimplex`, `cocone_app_sliceSimplex`: its values.
* `prismMap`: the map `Δ[n] ⊗ Δ[1] ⟶ Δ[m]` of a monotone map of vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {W : SSet.{u}} {n m : ℕ}

/-- The map between standard simplices of a monotone map of a product. -/
def prismMap (f : Fin (n + 1) × Fin 2 →o Fin (m + 1)) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m] where
  app d := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (f.comp ((stdSimplex.objEquiv x.1).toOrderHom.prod (stdSimplex.objEquiv x.2).toOrderHom)))
  naturality d d' g := by
    ext x
    rfl

/-- The bottom of a prism. -/
theorem ι₀_prismMap (f : Fin (n + 1) × Fin 2 →o Fin (m + 1)) :
    (ι₀ : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1]) ≫ prismMap f =
      stdSimplex.map (SimplexCategory.Hom.mk (f.comp (OrderHom.id.prod (OrderHom.const _ 0)))) := by
  ext d x
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl)

/-- The top of a prism. -/
theorem ι₁_prismMap (f : Fin (n + 1) × Fin 2 →o Fin (m + 1)) :
    (ι₁ : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1]) ≫ prismMap f =
      stdSimplex.map (SimplexCategory.Hom.mk (f.comp (OrderHom.id.prod (OrderHom.const _ 1)))) := by
  ext d x
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl)

theorem whiskerRight_prismMap {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n⦌) (f : Fin (n + 1) × Fin 2 →o Fin (m + 1)) :
    (stdSimplex.map g ▷ (Δ[1] : SSet.{u})) ≫ prismMap f =
      prismMap (f.comp (g.toOrderHom.prodMap OrderHom.id)) := by
  ext d x
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl)

theorem prismMap_comp {l : ℕ} (f : Fin (n + 1) × Fin 2 →o Fin (m + 1)) (g : ⦋m⦌ ⟶ ⦋l⦌) :
    (prismMap f : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ _) ≫ stdSimplex.map g =
      prismMap (g.toOrderHom.comp f) := by
  ext d x
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ rfl)

theorem const_eq_yonedaEquiv_symm (x : W _⦋0⦌) :
    (yonedaEquiv.symm x : Δ[0] ⟶ W) = const x :=
  ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const x)).symm

variable (x : W _⦋0⦌) (G : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ W) (hG : ι₁ ≫ G = const x)

/-- The simplex of the fat slice over `x` of a prism. -/
def sliceSimplex : (altSliceOver (yonedaEquiv.symm x)) _⦋n⦌ :=
  ⟨⟨(fst _ _ ▷ Δ[1]) ≫ G, ι₀ ≫ G⟩, by
    constructor
    · exact ι₀_comp_assoc _ _
    · change ι₁ ≫ (fst _ _ ▷ Δ[1]) ≫ G = snd _ _ ≫ yonedaEquiv.symm x
      rw [ι₁_comp_assoc, hG, comp_const, const_eq_yonedaEquiv_symm, comp_const]⟩

theorem sliceSimplex_congr {G' : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ W} {hG' : ι₁ ≫ G' = const x}
    (h : G = G') : sliceSimplex x G hG = sliceSimplex x G' hG' := by
  subst h
  rfl

include hG in
theorem ι₁_whiskerRight {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n⦌) :
    ι₁ ≫ (stdSimplex.map g ▷ Δ[1]) ≫ G = const x := by
  rw [ι₁_comp_assoc, hG, comp_const]

/-- Operators act on prisms. -/
theorem map_sliceSimplex {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n⦌) :
    (altSliceOver (yonedaEquiv.symm x)).map g.op (sliceSimplex x G hG) =
      sliceSimplex x ((stdSimplex.map g ▷ Δ[1]) ≫ G) (ι₁_whiskerRight x G hG g) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((stdSimplex.map g ▷ Δ[0]) ▷ Δ[1]) ≫ (fst _ _ ▷ Δ[1]) ≫ G =
      (fst _ _ ▷ Δ[1]) ≫ (stdSimplex.map g ▷ Δ[1]) ≫ G
    rw [← MonoidalCategory.comp_whiskerRight_assoc, whiskerRight_fst,
      MonoidalCategory.comp_whiskerRight_assoc]
  · exact (ι₀_comp_assoc (stdSimplex.map g) G).symm

/-- The projection of the simplex of a prism. -/
theorem forget_app_sliceSimplex :
    (altSliceOver.forget (yonedaEquiv.symm x)).app _ (sliceSimplex x G hG) =
      yonedaEquiv (ι₀ ≫ G) :=
  rfl

/-- The tautological cocone on the simplex of a prism. -/
theorem cocone_app_sliceSimplex (e : (Δ[1] : SSet.{u}).obj (op ⦋n⦌)) :
    (altSliceOver.cocone x).app _ ((sliceSimplex x G hG, e) :
      (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]).obj (op ⦋n⦌)) =
      G.app _ ((stdSimplex.objEquiv.symm (𝟙 ⦋n⦌), e) : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj (op ⦋n⦌)) :=
  rfl

/-- Every simplex of the slice is that of a prism. -/
theorem exists_eq_sliceSimplex (s : (altSliceOver (yonedaEquiv.symm x)) _⦋n⦌) :
    ∃ (G : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ W) (hG : ι₁ ≫ G = const x),
      s = sliceSimplex x G hG := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  have hid : fst (Δ[n] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) =
      𝟙 _ := by
    ext d y
    rfl
  have hv : ι₀ ≫ (lift (𝟙 (Δ[n] : SSet.{u})) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]) ≫ G =
      v := by
    rw [ι₀_comp_assoc, show ι₀ ≫ G = fst _ _ ≫ v from h₀, lift_fst_assoc, Category.id_comp]
  refine ⟨(lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]) ≫ G, ?_,
    Subtype.ext (Prod.ext ?_ hv.symm)⟩
  · rw [ι₁_comp_assoc, show ι₁ ≫ G = snd _ _ ≫ yonedaEquiv.symm x from h₁, lift_snd_assoc,
      const_eq_yonedaEquiv_symm, comp_const]
  · change G = _ ≫ _
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hid, MonoidalCategory.id_whiskerRight,
      Category.id_comp]

/-- The vertex of an edge is the simplex of its prism. -/
theorem coneVertex_eq_sliceSimplex (ε : W _⦋1⦌) (hε : W.δ 0 ε = x)
    (hG' : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm ε = const x) :
    altSliceOver.coneVertex x ε hε = sliceSimplex x (snd _ _ ≫ yonedaEquiv.symm ε) hG' := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (whiskerRight_snd_assoc _ _ _).symm
  · exact (const_eq_yonedaEquiv_symm (W.δ 1 ε)).trans (ι₀_snd_yonedaEquiv_symm ε).symm

end FactorizationHomology.Bridge

end
