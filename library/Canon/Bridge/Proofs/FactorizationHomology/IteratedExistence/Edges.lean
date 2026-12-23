import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Cubes
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal

/-!
# Inert maps of grids give coCartesian edges of cubes

Over an inert map every box of the target contains exactly one box of the source.  The map of
cubes is then the renaming of cubes followed by rectilinear maps of each cube to itself, which
are homotopic to the identities, so its edge is coCartesian.

## Main results

* `FactorizationHomology.Iterated.isCoCartesianEdge_boxCubes`
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace RectFam

/-- A family of single cubes. -/
abbrev ones (m : ℕ) : RectFam.{w} n := cubes fun _ : Fin m => 1

/-- Rectilinear maps of the cubes of a family, each to itself. -/
def rectEndo {l : ℕ} (ρ : Fin l → RectMap n) : ones.{w} (n := n) l ⟶ ones l :=
  ⟨⟨fun j => Sum.inr ⟨j, Emb1.ofRect (ρ j)⟩,
    fun _ _ _ _ _ hne h h' => (hne ((congrArg Sigma.fst (Sum.inr.inj h)).trans
      (congrArg Sigma.fst (Sum.inr.inj h')).symm)).elim⟩, fun j => Emb1.isRect_ofRect (ρ j)⟩

theorem rectEndo_one (l : ℕ) :
    rectEndo.{w} (fun _ : Fin l => (RectMap.one : RectMap n)) = 𝟙 (ones l) :=
  Subtype.ext (Subtype.ext (funext fun j =>
    congrArg (fun e => (Sum.inr ⟨j, e⟩ : FrFam.Slot _ (ones.{w} (n := n) l).1))
      Emb1.ofRect_one))

/-- Rectilinear maps of cubes to themselves are joined to the identity. -/
theorem joined_rectEndo {l : ℕ} (ρ : Fin l → RectMap n) :
    Joined (𝟙 (ones.{w} (n := n) l)) (rectEndo ρ) := by
  refine ⟨⟨⟨fun t => rectEndo fun j => RectMap.lerp RectMap.one (ρ j) t, ?_⟩, ?_, ?_⟩⟩
  · refine ((continuous_pi fun j => ?_).subtype_mk _).subtype_mk _
    have hc : Continuous fun t => (⟨j, Emb1.ofRect (RectMap.lerp RectMap.one (ρ j) t)⟩ :
        Σ q : Fin l, Emb1 (Sum.inl 1 : Piece n) ((cubesFam.{w} fun _ : Fin l => 1).piece q)) :=
      continuous_sigmaMk.comp (Emb1.continuous_ofRect.comp (RectMap.continuous_lerp _ _))
    exact (continuous_inr (X := PUnit.{1})).comp hc
  · exact (congrArg rectEndo (funext fun _ => RectMap.lerp_zero _ _)).trans (rectEndo_one l)
  · exact congrArg rectEndo (funext fun _ => RectMap.lerp_one _ _)

variable {m l : ℕ} (α : Fin m → Option (Fin l))

/-- A morphism of families of single cubes by rectilinear maps, along a map of pointed sets with
one point over each point, gives a coCartesian edge. -/
theorem isCoCartesianEdge_of_existsUnique (hα : ∀ j, ∃! i, α i = some j)
    (ρ : Fin m → Fin l → RectMap n) (f : ones.{w} (n := n) m ⟶ ones l)
    (hf : ∀ i, f.1.1 i = FrFam.Slot.ofOption (α i) fun j => some (Emb1.ofRect (ρ i j)))
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n) ⟨_, hm⟩ := by
  choose pre hpre huniq using hα
  let u : ∀ j, Unique (Σ _ : {i // α i = some j}, Fin 1) := fun j =>
    ⟨⟨⟨⟨pre j, hpre j⟩, 0⟩⟩, fun ⟨⟨i, hi⟩, c⟩ => by
      obtain rfl := huniq j i hi
      rw [Subsingleton.elim c 0]
      rfl⟩
  let e : ∀ j, (Σ i : {i // α i = some j}, Fin ((fun _ : Fin m => 1) i.1)) ≃
      Fin ((fun _ : Fin l => 1) j) := fun j =>
    @Equiv.ofUnique _ _ (u j) _
  have hincl : ∀ j i, Emb1.inclCubes (n := n) (e j) i = Emb1.id _ := fun j i =>
    Emb1.eq_of_isRect_of_map_eq (Emb1.isRect_inclCubes _ _) (IsRectPair.id 1)
      (ContinuousMap.ext fun p => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)
  let g : ones.{w} (n := n) l ⟶ ones l := rectEndo fun j => ρ (pre j) j
  have hfac : f = unionHom (k := fun _ => 1) (N := fun _ => 1) e ≫ g := by
    refine Subtype.ext (Subtype.ext (funext fun i => (hf i).trans ?_))
    change _ = FrFam.Slot.comp g.1.1 (unionSlot (k := fun _ => 1) (N := fun _ => 1) e i)
    rcases hi : α i with _ | j
    · have h0 := (index_unionSlot.{w} (n := n) (k := fun _ => 1) (N := fun _ => 1) e i).trans hi
      rcases hs : unionSlot.{w} (n := n) (k := fun _ => 1) (N := fun _ => 1) e i with v | s
      · rfl
      · rw [hs] at h0
        exact (Option.some_ne_none _ h0).elim
    · obtain rfl := huniq j i hi
      refine Eq.trans ?_ (congrArg (FrFam.Slot.comp g.1.1)
        (unionSlot_of_some (k := fun _ => 1) (N := fun _ => 1) e hi)).symm
      refine Eq.trans ?_ (FrFam.Slot.comp_inr_inr (Y := cubesFam fun _ => 1) g.1.1 j _ rfl).symm
      rw [hincl]
      exact (FrFam.Slot.ofOption_some_of_eq_some rfl).trans (congrArg
        (fun ε => (Sum.inr ⟨j, ε⟩ : FrFam.Slot (Sum.inl 1 : Piece n)
          (cubesFam.{w} fun _ : Fin l => 1))) (Emb1.comp_id (Emb1.ofRect (ρ (pre j) j))).symm)
  have : ∀ a b : RectFam.{w} n, KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  obtain ⟨γ, hγ, hγ'⟩ := (exists_edge_toSSet_iff_joined
    (TopCat.of (ones.{w} (n := n) l ⟶ ones l)) (𝟙 _) g).2 (joined_rectEndo _)
  rw [← homEquiv'_eq] at hγ hγ'
  have hh : CoherentNerve.IsHomotopyCoCartesian (index.{w} n)
      (unionHom (k := fun _ => 1) (N := fun _ => 1) e ≫ g) :=
    (isStrictlyCoCartesian_unionHom (k := fun _ => 1) (N := fun _ => 1) e
      ).isHomotopyCoCartesian_comp (index.{w} n) isConstantOnEdges_index g (𝟙 _) γ hγ
        (hγ'.trans (congrArg _ (Category.comp_id g).symm))
        γ hγ (hγ'.trans (congrArg _ (Category.id_comp g).symm))
  rw [← hfac] at hh
  have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian (index.{w} n)
    isConstantOnEdges_index proj (fun _ _ => rfl) f hh
  have he : nerveIso.hom.app _
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (⟨_, hm⟩ : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌) := Subtype.ext (nerveMap_app_edge f)
  rw [← he]
  refine IsCoCartesianEdge.of_isPullback (p := proj) (t := nerveIso.inv) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨?_⟩) ?_
  · rw [Category.comp_id, ← nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc]
  · rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
    exact h

end RectFam

namespace Iterated

/-- Under an inert map every cell of the target covers exactly one cell. -/
theorem existsUnique_cutCell {X Y : DeltaN.{w} n} (θ : X ⟶ Y)
    (h : ∀ k (j : Fin (X.shape k).len),
      ((θ k).toOrderHom j.succ : ℕ) = ((θ k).toOrderHom j.castSucc : ℕ) + 1)
    (d : DeltaN.Cell X.shape) : ∃! c, DeltaN.cutCell θ c = some d := by
  refine ⟨fun k => ⟨((θ k).toOrderHom (d k).castSucc : ℕ), ?_⟩,
    (DeltaN.cutCell_eq_some_iff _ _ _).2 fun k => ⟨le_of_eq (Fin.ext rfl), ?_⟩, fun c hc => ?_⟩
  · have := h k (d k)
    have : ((θ k).toOrderHom (d k).succ : ℕ) < (Y.shape k).len + 1 :=
      ((θ k).toOrderHom (d k).succ).isLt
    omega
  · exact (Fin.le_def.2 (h k (d k)).ge)
  · funext k
    obtain ⟨h₁, h₂⟩ := (DeltaN.cutCell_eq_some_iff _ _ _).1 hc k
    have h₃ := h k (d k)
    rw [Fin.le_def, Fin.val_castSucc] at h₁
    rw [Fin.le_def, Fin.val_succ] at h₂
    exact Fin.ext (show (c k : ℕ) = ((θ k).toOrderHom (d k).castSucc : ℕ) by omega)

/-- An inert map of grids of boxes goes to a coCartesian edge of families of cubes. -/
theorem isCoCartesianEdge_boxCubes {X Y : BoxGrid n} (f : X ⟶ Y)
    (hf : Canon.MultiSimplex.IsInert f.1) :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n)
      ((boxCubes.{w} n).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))) := by
  let φ := (toCubeGrid.{w} n).map f
  have hr := CubeGrid.isRectilinear_cubesMap φ
  have hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ ((CubeGrid.toCubes n).map φ)) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies _ (fun _ => ⟨1, rfl⟩) (fun _ => ⟨1, rfl⟩) hr
  have he : (boxCubes.{w} n).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) = ⟨_, hm⟩ :=
    Subtype.ext (congrArg ((FrOp.ofNerve n).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((CubeGrid.toCubes n).map φ)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  rw [he]
  refine RectFam.isCoCartesianEdge_of_existsUnique (Grid.cells.map φ) (fun i' => ?_)
    (fun (i : Fin (DeltaN.numCells ((toCubeGrid.{w} n).obj X).shape))
        (j : Fin (DeltaN.numCells ((toCubeGrid.{w} n).obj Y).shape)) =>
      RectMap.rel (((toCubeGrid.{w} n).obj X).cellLo i) (((toCubeGrid.{w} n).obj X).cellHi i)
        (((toCubeGrid.{w} n).obj Y).cellLo j) (((toCubeGrid.{w} n).obj Y).cellHi j))
    ⟨_, hr⟩ (fun _ => rfl) hm
  obtain ⟨c, hc, huniq⟩ := existsUnique_cutCell φ.1.left hf
    ((DeltaN.cellEquiv _).symm i')
  refine ⟨DeltaN.cellEquiv _ c, ?_, fun i hi => ?_⟩
  · change (DeltaN.cutCell φ.1.left _).map _ = some i'
    refine (congrArg (Option.map (DeltaN.cellEquiv _)) ((congrArg (DeltaN.cutCell φ.1.left)
      ((DeltaN.cellEquiv _).symm_apply_apply c)).trans hc)).trans ?_
    exact congrArg some ((DeltaN.cellEquiv _).apply_symm_apply i')
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 (show
      (DeltaN.cutCell φ.1.left ((DeltaN.cellEquiv _).symm i)).map _ = some i' from hi)
    have h := huniq _ (hd.trans (congrArg some ((DeltaN.cellEquiv _).symm_apply_apply d).symm))
    exact ((DeltaN.cellEquiv _).apply_symm_apply i).symm.trans (congrArg _ h)

end Iterated

end FactorizationHomology
