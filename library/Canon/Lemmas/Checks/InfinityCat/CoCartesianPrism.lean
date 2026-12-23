import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# CoCartesian edges are the edges along which prisms lift

For an inner fibration `p`, an edge `e` is `p`-coCartesian exactly when a homotopy on the boundary
of a simplex of positive dimension, whose component at the vertex `0` is `e`, extends to the
simplex, over a given homotopy in the base and from a given simplex at its start (Lurie, *Higher
topos theory*, Proposition 2.4.1.8).

## Main results

* `Checks.CoCartesianPrism.isCoCartesianEdge_iff_liftsPrisms`: the characterisation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat SSet.Subcomplex FoundationalLemmas.Cofinal

namespace Checks.CoCartesianPrism

variable {X S : SSet.{u}}

/-- For every `n ≥ 1`, each map from the union of `{0} × Δ[n]` and `Δ[1] × ∂Δ[n]` to `X`, over a
map from `Δ[1] × Δ[n]` to `S`, whose restriction to the edge over the vertex `0` of `Δ[n]` is `e`,
extends to `Δ[1] × Δ[n]` over `S`. -/
def LiftsPrisms (p : X ⟶ S) (e : X _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (f : (unionProd Λ[1, 0] ∂Δ[n + 1] : SSet.{u}) ⟶ X) (g : Δ[1] ⊗ Δ[n + 1] ⟶ S),
    f ≫ p = (unionProd Λ[1, 0] ∂Δ[n + 1]).ι ≫ g →
    SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫
      unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ f) = e →
    ∃ h : Δ[1] ⊗ Δ[n + 1] ⟶ X, (unionProd Λ[1, 0] ∂Δ[n + 1]).ι ≫ h = f ∧ h ≫ p = g

variable {p : X ⟶ S} {e : X _⦋1⦌}

/-- Prisms lift along a coCartesian edge. -/
theorem liftsPrisms_of_isCoCartesianEdge [InnerFibration p] (he : IsCoCartesianEdge p e) :
    LiftsPrisms p e :=
  fun n f g hfg hf => exists_lift_prism_zero n f g hfg fun m _ => hf ▸ he.liftsInitialHorn m

/-- Prisms lift along the edges of a pullback that lie over an edge along which they lift. -/
theorem LiftsPrisms.of_isPullback {X' S' : SSet.{u}} {q : X' ⟶ S'} {t' : X' ⟶ X} {t : S' ⟶ S}
    (sq : IsPullback t' q p t) {e : X' _⦋1⦌} (he : LiftsPrisms p (t'.app _ e)) :
    LiftsPrisms q e := by
  intro n f g hfg hf
  obtain ⟨h, hh, hp⟩ := he n (f ≫ t') (g ≫ t)
    (by rw [Category.assoc, sq.w, reassoc_of% hfg])
    (by rw [← hf, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, Category.assoc])
  refine ⟨sq.lift h g hp, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hh]
  · rw [Category.assoc, sq.lift_snd, hfg]

/-- The lifting of prisms for a homotopy on the boundary and a simplex at its start. -/
theorem LiftsPrisms.exists_lift (he : LiftsPrisms p e) {n : ℕ}
    (a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X) (w : Δ[n + 1] ⟶ X) (v : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (haw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ a = ∂Δ[n + 1].ι ≫ w)
    (hav : a ≫ p = Δ[1] ◁ ∂Δ[n + 1].ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v)
    (ha : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫ a) = e) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ X, Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l = w ∧ l ≫ p = v := by
  obtain ⟨u, hu₁, hu₂, huv⟩ := exists_desc_unionProd ∂Δ[n + 1] 0 horn_one_zero_ι a w v haw hav hwv
  obtain ⟨l, hlu, hlv⟩ := he n u v huv (by rw [hu₁, ha])
  refine ⟨l, ?_, ?_, hlv⟩
  · rw [← unionProd.ι₁_ι_assoc, hlu, hu₁]
  · have h := lift (const hornZeroVertex) (𝟙 (Δ[n + 1] : SSet.{u})) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← hlu, unionProd.ι₂_ι_assoc,
      lift_whiskerRight_assoc, const_comp] at h
    exact h

/-- Over a quasicategory a horn with first edge `e` has a filler when prisms lift along `e`: the
simplex is contracted into the horn, and the contraction is lifted. -/
theorem LiftsPrisms.exists_filler [Quasicategory S] [InnerFibration p] {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S) (h : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ)
    (he : LiftsPrisms p (σ₀.app _ (hornInitialEdge n))) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  let r : (Δ[1] : SSet.{u}) ⊗ Δ[n + 2] ⟶ Δ[n + 2] :=
    (β_ _ _).hom ≫ pullBackHomotopy (0 : Fin (n + 3))
  let rA : (Δ[1] : SSet.{u}) ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ Λ[n + 2, 0].ι ≫ r) (by
      rintro d _ ⟨z, rfl⟩
      exact pullBackHomotopy_mem_horn 0 (Fin.last_pos) (z.2.1, z.1) (Or.inr z.2.2))
  let r₀ : (Δ[n + 2] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r) (by
      rintro d _ ⟨z, rfl⟩
      exact pullBackHomotopy_mem_horn 0 (Fin.last_pos) (z, _) (Or.inl fun k => rfl))
  have hvert : ∀ b : (Δ[n + 2] : SSet.{u}) _⦋0⦌, b ∈ Λ[n + 2, 0].obj (op ⦋0⦌) := fun b => by
    rw [horn_obj_zero]
    trivial
  -- prisms lift along the components of the contraction at the vertices `0` and `1`
  have hedge : ∀ y : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, y.1 0 = 0 ∨ y.1 0 = 1 →
      LiftsPrisms p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ rA ≫ σ₀)) := fun y hy => by
    have hval : ∀ k : Fin 2, (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ rA)).1 k =
        if k = 0 then pullBack 0 (y.1 0) else y.1 0 := fun k => rfl
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rcases hy with hy | hy
    · have h0 : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ rA) =
          (Λ[n + 2, 0] : SSet.{u}).σ 0 y := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun k => ?_)
        rw [hval, hy]
        exact (by split <;> rfl : _ = (0 : Fin (n + 3))).trans
          (hy.symm.trans (congrArg (fun i => y.1 i) (Subsingleton.elim (0 : Fin 1) _)))
      rw [h0]
      exact liftsPrisms_of_isCoCartesianEdge (isCoCartesianEdge_of_invStruct p
        ⟨(Edge.InvStruct.invStructId (σ₀.app _ y)).ofEq (σ_naturality_apply σ₀ 0 y).symm⟩)
    · have h1 : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ rA) = hornInitialEdge n := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun k => ?_)
        rw [hval, hy]
        fin_cases k <;> rfl
      rw [h1]
      exact he
  have hrA : rA ≫ Λ[n + 2, 0].ι = Δ[1] ◁ Λ[n + 2, 0].ι ≫ r := Subcomplex.lift_ι _ _
  have hr₀ : r₀ ≫ Λ[n + 2, 0].ι = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r :=
    Subcomplex.lift_ι _ _
  have hw : (r₀ ≫ σ₀) ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ r ≫ τ := by
    rw [Category.assoc, h, reassoc_of% hr₀]
  obtain ⟨l, hl₁, hl₀, hl⟩ := exists_lift_homotopy_of_cells (p := p) 0 Λ[n + 2, 0] hvert (rA ≫ σ₀)
    (r₀ ≫ σ₀) (r ≫ τ) (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ₀) ((cancel_mono Λ[n + 2, 0].ι).1 ?_)
      rw [Category.assoc, hrA, Category.assoc, hr₀]
      rfl) (by
      rw [Category.assoc, h, reassoc_of% hrA]) fun m b hb hbA a ha₀ hav hvert => by
      refine LiftsPrisms.exists_lift (hedge _ ?_) a (SSet.yonedaEquiv.symm b ≫ r₀ ≫ σ₀)
        (Δ[1] ◁ SSet.yonedaEquiv.symm b ≫ r ≫ τ) ha₀ ?_ ?_ (congrArg _ (hvert 0))
      · have hb' : Set.range (stdSimplex.asOrderHom b) ∪ {0} = Set.univ := not_not.1 hbA
        obtain ⟨j, hj⟩ | h10 := (hb' ▸ Set.mem_univ (1 : Fin (n + 3)) :
          1 ∈ Set.range (stdSimplex.asOrderHom b) ∪ {0})
        · have h01 : b 0 ≤ b j := (stdSimplex.asOrderHom b).monotone (Fin.zero_le j)
          have h1 : (b 0).1 ≤ 1 := h01.trans (hj : b j = 1).le
          exact (Nat.le_one_iff_eq_zero_or_eq_one.1 h1).imp Fin.ext Fin.ext
        · exact absurd h10 (by simp)
      · rw [hav, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      · rw [Category.assoc, hw, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
          comp_lift, comp_const, Category.comp_id]
  have hr₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ r = 𝟙 (Δ[n + 2] : SSet.{u}) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun _ => rfl)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have hl' := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫= hl₁
    rw [lift_whiskerLeft_assoc, Category.id_comp] at hl'
    refine (Eq.trans ?_ hl').trans ?_
    · rfl
    · have hrA₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ rA = 𝟙 _ :=
        (cancel_mono Λ[n + 2, 0].ι).1 (congrArg (Λ[n + 2, 0].ι ≫ ·) hr₁)
      rw [reassoc_of% hrA₁]
  · rw [Category.assoc, hl, reassoc_of% hr₁]

/-- For an inner fibration, the coCartesian edges are the edges along which prisms lift. -/
theorem isCoCartesianEdge_iff_liftsPrisms (hp : InnerFibration p) :
    IsCoCartesianEdge p e ↔ LiftsPrisms p e := by
  refine ⟨fun he => liftsPrisms_of_isCoCartesianEdge he, fun he n σ₀ τ h hσ => ?_⟩
  have sq := IsPullback.of_hasPullback p τ
  have : InnerFibration (pullback.snd p τ) := ⟨MorphismProperty.of_isPullback sq hp.mem⟩
  have := ChainColimit.quasicategory_stdSimplex.{u} (n + 2)
  obtain ⟨σ, hσ₁, hσ₂⟩ := LiftsPrisms.exists_filler (p := pullback.snd p τ)
    (pullback.lift σ₀ Λ[n + 2, 0].ι h) (𝟙 _) (by rw [pullback.lift_snd, Category.comp_id])
    (.of_isPullback sq (by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst, hσ]
      exact he))
  refine ⟨σ ≫ pullback.fst p τ, ?_, ?_⟩
  · rw [reassoc_of% hσ₁, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, reassoc_of% hσ₂]

end Checks.CoCartesianPrism
