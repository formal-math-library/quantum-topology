/-
Collars over unions of cubes.
-/
import Canon.Lemmas.ChainFactorization.CollarFamilies
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion

/-!
# Collars over a union of cubes

The collar over a union of cubes is the union of the collars over its parts, so the passage to
collars takes the morphisms to unions of cubes to exact morphisms of families of framed manifolds.

## Main results

* `ChainFactorization.Collar.hasSmoothInverse_emb_inclCubes`: the embedding of the collar over a
  part has a smooth inverse.
* `ChainFactorization.Collar.isUnion_emb_inclCubes`: the collars over the parts make the collar
  over the union their union.
-/

open Topology FactorizationHomology CategoryTheory
open scoped unitInterval ContDiff

noncomputable section

namespace ChainFactorization.Collar

open SliceExtension

variable {d n : ℕ} (h : d ≤ n)

section Part

variable {J : Type*} {k : J → ℕ} {N : ℕ} (e : (Σ i, Fin (k i)) ≃ Fin N) (i : J)

open Classical in
/-- A point of the collar over a union, moved to the collar over the part `i`. -/
def backVal (x : Fin n → ℝ) : Fin n → ℝ :=
  if hx : ∃ a : Fin (k i), coords h x - shift d (e ⟨i, a⟩ : ℕ) ∈ Cube (d + 1) then
    place (coords h x - (shift d (e ⟨i, hx.choose⟩ : ℕ) - shift d (hx.choose : ℕ))) x
  else 0

/-- Near a point over the cube `e ⟨i, a⟩` the move back is the translation to the cube `a`. -/
theorem eventually_backVal_eq {x : Fin n → ℝ} (hx : rest d n x ≠ 0) {a : Fin (k i)}
    (ha : coords h x - shift d (e ⟨i, a⟩ : ℕ) ∈ Cube (d + 1)) :
    backVal h e i =ᶠ[𝓝 x] fun y =>
      place (coords h y - (shift d (e ⟨i, a⟩ : ℕ) - shift d (a : ℕ))) y := by
  have h₁ : ∀ᶠ y in 𝓝 x, coords h y - shift d (e ⟨i, a⟩ : ℕ) ∈ Cube (d + 1) :=
    ((contDiffAt_coords h hx).continuousAt.sub continuousAt_const).eventually
      ((RectMap.isOpen_cube _).mem_nhds ha)
  filter_upwards [h₁] with y hy
  have hy' : ∃ b : Fin (k i), coords h y - shift d (e ⟨i, b⟩ : ℕ) ∈ Cube (d + 1) := ⟨a, hy⟩
  rw [backVal, dif_pos hy']
  have hb : hy'.choose = a :=
    eq_of_heq (Sigma.mk.inj (e.injective (eq_of_sub_shift_mem hy'.choose_spec hy))).2
  rw [hb]

/-- The embedding of the collar over a part of a union of cubes has a smooth inverse. -/
theorem hasSmoothInverse_emb_inclCubes :
    (collarEmbedding h (Emb1.inclCubes (n := d + 1) e i)).HasSmoothInverse := by
  intro r U f g hU hf hg hr
  choose p hp using hr
  let back : U → (collar h (k i)).support := fun y => p y
  let q : U → (collar h N).support := g
  have hq : ∀ y, map (Emb1.inclCubes (n := d + 1) e i).map (back y) = q y := hp
  have hv : ∀ y : U, (f y).2 = val h N (q y) := fun y => (congrArg Prod.snd (hg y)).symm
  have hcp : ∀ y, cubePoint h N (q y) =
      (e ⟨i, (cubePoint h (k i) (back y)).1⟩, (cubePoint h (k i) (back y)).2) := fun y => by
    rw [← hq, cubePoint_map]
    rfl
  have hc : ∀ y, coords h (val h N (q y)) -
      shift d (e ⟨i, (cubePoint h (k i) (back y)).1⟩ : ℕ) =
        ((cubePoint h (k i) (back y)).2 : Fin (d + 1) → ℝ) := fun y => by
    rw [← shift_add_cubePoint (q y), hcp, add_sub_cancel_left]
  have hne : ∀ y, rest d n (val h N (q y)) ≠ 0 := fun y => rest_val_ne_zero _
  have hG : ∀ y, coords h (val h N (q y)) -
      (shift d (e ⟨i, (cubePoint h (k i) (back y)).1⟩ : ℕ) -
        shift d ((cubePoint h (k i) (back y)).1 : ℕ)) = coords h (val h (k i) (back y)) := fun y => by
    rw [← shift_add_cubePoint (back y), ← hc y]
    abel
  have hback : ∀ y, val h (k i) (back y) =
      place (coords h (val h (k i) (back y))) (val h N (q y)) := fun y => by
    rw [← hq y, map_apply, val_mk, place_place _ _ (rest_val_ne_zero _), place_coords]
  have hev : ∀ y, backVal h e i =ᶠ[𝓝 (val h N (q y))] fun z => place (coords h z -
      (shift d (e ⟨i, (cubePoint h (k i) (back y)).1⟩ : ℕ) -
        shift d ((cubePoint h (k i) (back y)).1 : ℕ))) z := fun y =>
    eventually_backVal_eq h e i (hne y) (by rw [hc]; exact (cubePoint h (k i) (back y)).2.2)
  have hsmooth : ∀ y, ContDiffAt ℝ ∞ (backVal h e i) (val h N (q y)) := fun y =>
    (contDiffAt_place (hne y) ((contDiffAt_coords h (hne y)).sub contDiffAt_const))
      |>.congr_of_eventuallyEq (hev y)
  have hval : ∀ y, backVal h e i (val h N (q y)) = val h (k i) (back y) := fun y => by
    rw [(hev y).eq_of_nhds, hG, ← hback]
  have hderiv : ∀ y, HasFDerivAt (backVal h e i)
      ((((path (Emb1.inclCubes (n := d + 1) e i).map (Emb1.inclCubes (n := d + 1) e i).path
        (back y, 1))⁻¹ : GLn n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (val h N (q y)) := fun y => by
    have hd := (hasFDerivAt_coords h (hne y)).sub_const
      (shift d (e ⟨i, (cubePoint h (k i) (back y)).1⟩ : ℕ) -
        shift d ((cubePoint h (k i) (back y)).1 : ℕ))
    have hd' := hasFDerivAt_place (hne y) (L := 1)
      (hd.congr_fderiv (ContinuousLinearMap.id_comp _).symm)
    refine (hd'.congr_of_eventuallyEq (hev y)).congr_fderiv ?_
    have h₁ : -(coords h (val h N (q y)) -
        (shift d (e ⟨i, (cubePoint h (k i) (back y)).1⟩ : ℕ) -
          shift d ((cubePoint h (k i) (back y)).1 : ℕ))) 0 =
        logRadius d (val h (k i) (back y)) := by
      rw [hG]
      simp [coords]
    rw [h₁, radialCLM_one, mul_one, path_apply, show (Emb1.inclCubes (n := d + 1) e i).path
      (cubePoint h (k i) (back y), 1) = 1 from rfl, map_one, mul_one, mul_inv_rev, inv_inv,
      Set.Icc.coe_one, one_mul, one_mul, hq, Units.val_mul]
    rfl
  refine ⟨back, 0, fun y => (0, backVal h e i (f y).2), fun y hy => ?_, fun y => ⟨hp y, ?_, ?_⟩⟩
  · have he₀ : ContDiffAt ℝ ∞ (backVal h e i) ((fun y' => (f y').2) y) := by
      dsimp only
      rw [hv ⟨y, hy⟩]
      exact hsmooth ⟨y, hy⟩
    exact ((contDiffAt_const (c := (0 : Fin 0 → ℝ))).prodMk
      (he₀.comp y (hf.contDiffAt (hU.mem_nhds hy)).snd)).contDiffWithinAt
  · rw [toInf_zero]
    dsimp only
    rw [hv y, hval]
    exact Prod.ext (mem_support_collar.1 (back y).2).1 rfl
  · intro v w hw
    obtain ⟨⟨-, -, hw⟩, -⟩ := mem_graph_collar.1 hw
    have hd₁ := ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd
    have he₁ : HasFDerivAt (backVal h e i)
        ((((path (Emb1.inclCubes (n := d + 1) e i).map (Emb1.inclCubes (n := d + 1) e i).path
          (back y, 1))⁻¹ : GLn n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
        ((fun y' => (f y').2) (y : Fin n → ℝ)) := by
      dsimp only
      rw [hv y]
      exact hderiv y
    have hd : HasFDerivAt (fun y' => ((0 : Fin 0 → ℝ), backVal h e i (f y').2))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
          (((((path (Emb1.inclCubes (n := d + 1) e i).map
              (Emb1.inclCubes (n := d + 1) e i).path (back y, 1))⁻¹ : GLn n)) :
            (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
              ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y.1 := by
      have hd₂ := HasFDerivAt.comp y.1 he₁ hd₁
      exact (hasFDerivAt_const (0 : Fin 0 → ℝ) y.1).prodMk hd₂
    rw [hd.fderiv, toInf_zero]
    exact mem_graph_collar.2 ⟨⟨(mem_support_collar.1 (back y).2).1, rfl, by
      simp only [hw]
      rfl⟩, val_mem (back y)⟩

/-- The collar over a union of cubes is the union of the collars over its parts. -/
theorem isUnion_emb_inclCubes [Finite J] :
    Emb1.IsUnion fun j => collarEmbedding h (Emb1.inclCubes (n := d + 1) e j) where
  disjoint j j' hne := disjoint_range_emb ((Emb1.isUnion_inclCubes (n := d + 1) e).disjoint j j' hne)
  exists_map_eq q := by
    obtain ⟨j, a, ha⟩ := (Emb1.isUnion_inclCubes (n := d + 1) e).exists_map_eq (cubePoint h N q)
    refine ⟨j, mk a q, ?_⟩
    change map _ (mk a q) = q
    rw [map_apply, cubePoint_mk, mk_mk, ha, mk_cubePoint]
  hasSmoothInverse j := hasSmoothInverse_emb_inclCubes h e j

end Part

section Families

variable {X Y : CubeObj.Families (d + 1)} {α : Fin X.1 → Option (Fin Y.1)}
  (e : ∀ j, (Σ i : {i // α i = some j}, Fin (X.2 i.1).down) ≃ Fin (Y.2 j).down)

/-- The family of collars over a morphism to unions of cubes is exact. -/
theorem isExact_famFunctor_map_unionHom
    (F : X ⟶ Y)
    (hF : CubeObj.toRectHom F =
      RectFam.unionHom (k := fun i => (X.2 i).down) (N := fun j => (Y.2 j).down) e) :
    FrFam.Hom.IsExact ((famFunctor h).map F) := by
  have hslot : ∀ i, CubeObj.toSlot (F.1 i) =
      RectFam.unionSlot (k := fun i => (X.2 i).down) (N := fun j => (Y.2 j).down) e i := fun i =>
    congrArg (fun f => f.1.1 i) hF
  have hidx : ∀ i : Fin X.1, FrFam.Hom.index ((famFunctor h).map F) i = α i := fun i => by
    refine (congrFun (index_famFunctor_map h F) i).trans (Eq.trans ?_ ((congrArg FrFam.Slot.index
      (hslot i)).trans
      (RectFam.index_unionSlot (k := fun i => (X.2 i).down) (N := fun j => (Y.2 j).down) e i)))
    change Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i) = _
    rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  intro j
  have hemb : ∀ (i : Fin X.1) (hi : FrFam.Hom.index ((famFunctor h).map F) i = some j),
      FrFam.Hom.emb ((famFunctor h).map F) hi =
        collarEmbedding h (Emb1.inclCubes (e j) ⟨i, (hidx i).symm.trans hi⟩) := fun i hi => by
    refine FrFam.Hom.emb_eq _ ?_
    change slotMap h (F.1 i) = _
    have hs := (hslot i).trans (RectFam.unionSlot_of_some (k := fun i => (X.2 i).down)
      (N := fun j => (Y.2 j).down) e ((hidx i).symm.trans hi))
    rcases hc : F.1 i with c | ⟨j', f⟩
    · rw [hc] at hs
      exact (Sum.inl_ne_inr hs).elim
    · rw [hc] at hs
      obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj hs)
      exact congrArg (fun g => (Sum.inr ⟨j', collarEmbedding h g⟩ :
        FrFam.Slot (Sum.inr (collar h (X.2 i).down) : Piece n) (famObj h Y))) (eq_of_heq hf)
  have hu := isUnion_emb_inclCubes h (e j)
  refine ⟨FrFam.Hom.disjoint_emb _, fun z => ?_, fun i => ?_⟩
  · exact (hu.exists_map_eq z).elim fun ⟨i, hi⟩ ⟨p, hp⟩ => ⟨⟨i, (hidx i).trans hi⟩, p,
      (congrArg (fun g => g.map p) (hemb i ((hidx i).trans hi))).trans hp⟩
  · exact (hemb i.1 i.2).symm ▸ hu.hasSmoothInverse _

end Families

end ChainFactorization.Collar
