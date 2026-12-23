import Canon.DGGPR.StateSpace.Proofs.RedToBlue.AgreeOutside
import Canon.Lemmas.DGGPR.Bichrome.LabelledGraphs
import Canon.Lemmas.RibbonGraph.PointwiseColours

/-!
# Labels for the cycles of two graphs that differ in a cube

Two graphs with red edges of two kinds agree outside a cube, where only edges of the kind `0` and
blue ones pass. The first becomes a bichrome graph with all these edges red, the second when those
of the kind `0` get the label `P`. The cycles of the kind `1` are the same for both, and each gets a
label of its own, as does the cycle of the kind `0` of the first graph. The graphs with these labels
agree outside the cube.

## Main results

* `DGGPR.AreCycles.snoc`: one more red cycle.
* `DGGPR.exists_lifted_pair`: the two graphs with labels.
-/

open CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB Set
open DefectTQFT.RT (Recolour.closed Recolour.figure_diagram)

universe v u

noncomputable section

namespace DGGPR

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

namespace AreCycles

variable {D : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {m : ℕ}
  {Z : Fin m → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles D.figure Z)

include hZ

/-- **One more red cycle.** -/
theorem snoc {D' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    {R : Set (ℝ × ℝ × ℝ)} (hR : _root_.IsPreconnected R) (hne : R.Nonempty) (hc : IsClosed R)
    (hd : Disjoint (redPart D.figure) R) (h : redPart D'.figure = redPart D.figure ∪ R) :
    AreCycles D'.figure (Fin.snoc Z R : Fin (m + 1) → _) := by
  have hD : IsClosed (redPart D.figure) := (isCompact_colourPart D _).isClosed
  obtain ⟨x, hx⟩ := hne
  refine ⟨Fin.snoc_injective_of_injective hZ.1 ?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact disjoint_left.1 hd (hZ.eq_connectedComponentIn (j := j) (p := x) (hj ▸ hx)).1 hx
  · rw [h, image_union, image_congr fun p hp => connectedComponentIn_union_of_disjoint hD hc hd hp,
      ← hZ.2, union_comm (redPart D.figure), image_congr fun p hp =>
        (connectedComponentIn_union_of_disjoint hc hD hd.symm hp).trans
          (hR.connectedComponentIn hp), Nonempty.image_const ⟨x, hx⟩]
    ext S
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => exact .inr (Fin.snoc_last (α := fun _ => Set (ℝ × ℝ × ℝ)) _ _)
      | cast j => exact .inl ⟨j, (Fin.snoc_castSucc (α := fun _ => Set (ℝ × ℝ × ℝ)) _ _ _).symm⟩
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨j.castSucc, Fin.snoc_castSucc (α := fun _ => Set (ℝ × ℝ × ℝ)) _ _ _⟩
      · exact ⟨Fin.last m, Fin.snoc_last (α := fun _ => Set (ℝ × ℝ × ℝ)) _ _⟩

/-- Functions that have one value on each red cycle. -/
theorem isCycleLabel {L : Type*} {l : ℝ × ℝ × ℝ → L} {c : Fin m → L}
    (h : ∀ j, ∀ p ∈ Z j, l p = c j) : IsCycleLabel D l := fun p hp q hq => by
  obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
  exact (h j q (hj ▸ hq)).trans (h j p (hj ▸ mem_connectedComponentIn hp)).symm

/-- The red cycles have numbers, and the other points have one number more. -/
theorem exists_number : ∃ ν : ℝ × ℝ × ℝ → Fin (m + 1),
    (∀ j, ∀ p ∈ Z j, ν p = j.castSucc) ∧ ∀ p ∉ redPart D.figure, ν p = Fin.last m := by
  classical
  refine ⟨fun p => if h : ∃ j, p ∈ Z j then h.choose.castSucc else Fin.last m,
    fun j p hp => ?_, fun p hp => dif_neg fun ⟨j, hj⟩ => hp (hZ.eq_connectedComponentIn hj).1⟩
  have h : ∃ j, p ∈ Z j := ⟨j, hp⟩
  exact (dif_pos h).trans (congrArg Fin.castSucc (hZ.eq_of_mem h.choose_spec hp))

end AreCycles

/-- **Labels for the cycles of two graphs that differ in a cube.** -/
theorem exists_lifted_pair [Nontrivial C]
    {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)} {P : C}
    {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y}
    (hE : ∀ a, ∀ z ∈ (E a).figure.1, z.2.2.2 = red C 0 ∨ ∃ W : C, z.2.2.2 = blue W)
    {G : Fin 2 → Diagram (Boundary.empty : Boundary (LabelColour (Fin 2) C)) Boundary.empty}
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hG : SurfaceDiagram.IsCubePicture ε (fun a => (E a).figure) fun a => (G a).toSurface)
    (hcol : ∀ a r, (∃ j, (G a).colouring.ribbon r = red C j) ∨
      ∃ W : C, (G a).colouring.ribbon r = blue W)
    (hne : (colourPart (G 0) (red C 0)).Nonempty)
    (hconn : _root_.IsPreconnected (colourPart (G 0) (red C 0)))
    (h₀ : IsBichrome i (relabelled (fun X _ => X) (G 0)))
    (h₁ : IsBichrome i (relabelled (fun X => ![P, X]) (G 1))) :
    ∃ (m : ℕ) (Z₀ : Fin (m + 1) → Set (ℝ × ℝ × ℝ)) (Z₁ : Fin m → Set (ℝ × ℝ × ℝ))
      (l : ℝ × ℝ × ℝ → (Fin (m + 1) → C) → C)
      (hl : IsCycleLabel (relabelled (fun X _ => X) (G 0)) l)
      (D : Diagram (Boundary.empty : Boundary (LabelColour (Fin (m + 1)) C)) Boundary.empty),
      AreCycles (relabelled (fun X _ => X) (G 0)).figure Z₀ ∧
      AreCycles (relabelled (fun X => ![P, X]) (G 1)).figure Z₁ ∧
      (∀ j, ∀ p ∈ Z₀ j, l p = fun x => x j) ∧
      SurfaceDiagram.IsCubePicture ε
        (fun a => mapSpaceFigure
          (relabel fun (x : Fin (m + 1) → C) (_ : Fin 2) => x (Fin.last m)) (E a).figure)
        (fun a => ((![h₀.lift (A' := Boundary.empty) (B' := Boundary.empty) hl
          ⟨fun _ => P, (image_empty _).symm⟩ ⟨fun _ => P, (image_empty _).symm⟩, D] :
            Fin 2 → _) a).toSurface) ∧
      (relabelled (fun X => ![P, X]) (G 1)).figure = mapSpaceFigure
        (relabel fun (Y : C) => (Fin.snoc (fun _ => Y) P : Fin (m + 1) → C)) D.figure ∧
      ∀ x : Fin m → C, IsLabelled (relabelled (fun X => ![P, X]) (G 1)).figure Z₁ x (mapSpaceFigure
        ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨Fin.snoc x P⟩) D.figure) := by
  classical
  have hA := agreeOutside_of_isCubePicture hE hG
  have hs : ∀ X : C, (fun _ => X : Fin 2 → C) 1 = X := fun _ => rfl
  have hs' : ∀ X : C, ![P, X] 1 = X := fun _ => rfl
  -- the cycles of the kind `1`, and the one of the kind `0`
  set R₁ := colourPart (G 1) (red C 1) with hR₁
  set R₀ := colourPart (G 0) (red C 0)
  have hB₁ : redPart (relabelled (fun X => ![P, X]) (G 1)).figure = R₁ := by
    rw [redPart_relabelled (hcol 1)]
    ext p
    refine ⟨?_, fun hp => ⟨1, fun _ => rfl, hp⟩⟩
    rintro ⟨j, hj, hp⟩
    fin_cases j
    · obtain ⟨W, hW⟩ := exists_ne P
      exact (hW (hj W).symm).elim
    · exact hp
  have hB₀ : redPart (relabelled (fun X _ => X) (G 0)).figure = R₁ ∪ R₀ := by
    rw [redPart_relabelled (hcol 0), hR₁, hA.colourPart_eq 1 0]
    ext p
    refine ⟨?_, fun hp => hp.elim (fun hp => ⟨1, fun _ => rfl, hp⟩)
      fun hp => ⟨0, fun _ => rfl, hp⟩⟩
    rintro ⟨j, -, hp⟩
    fin_cases j
    · exact .inr hp
    · exact .inl hp
  have hd : Disjoint R₁ R₀ := hA.disjoint_colourPart hs hs' h₀ h₁ (fun _ => rfl) fun _ => rfl
  obtain ⟨m, Z, hZ⟩ := exists_areCycles (relabelled (fun X => ![P, X]) (G 1))
  have hZ₀ : AreCycles (relabelled (fun X _ => X) (G 0)).figure (Fin.snoc Z R₀ : Fin (m + 1) → _) :=
    hZ.snoc hconn hne (isCompact_colourPart _ _).isClosed (hB₁ ▸ hd) (hB₁.symm ▸ hB₀)
  -- the labels
  obtain ⟨ν, hν, hν'⟩ := hZ.exists_number
  rw [hB₁] at hν'
  have hν₀ (j : Fin (m + 1)) (p) (hp : p ∈ (Fin.snoc Z R₀ : Fin (m + 1) → Set _) j) : ν p = j := by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last (α := fun _ => Set (ℝ × ℝ × ℝ))] at hp
      exact hν' p (disjoint_right.1 hd hp)
    | cast j =>
      rw [Fin.snoc_castSucc (α := fun _ => Set (ℝ × ℝ × ℝ))] at hp
      exact hν j p hp
  let l : ℝ × ℝ × ℝ → (Fin (m + 1) → C) → C := fun p y => y (ν p)
  have hl₀ : IsCycleLabel (relabelled (fun X _ => X) (G 0)) l :=
    hZ₀.isCycleLabel (c := fun j y => y j) fun j p hp => funext fun y => congrArg y (hν₀ j p hp)
  have hl₁ : IsCycleLabel (relabelled (fun X => ![P, X]) (G 1)) l :=
    hZ.isCycleLabel (c := fun j y => y j.castSucc) fun j p hp =>
      funext fun y => congrArg y (hν j p hp)
  let t : Fin 2 → ℝ × ℝ × ℝ → (Fin (m + 1) → C) → Fin 2 → C :=
    ![fun p y _ => l p y, fun p y => if p ∈ R₁ then ![P, l p y] else fun _ => l p y]
  have ht : ∀ p ∈ R₁, t 1 p = fun y => ![P, l p y] := fun p hp => funext fun y => if_pos hp
  have ht' : ∀ a, ∀ p ∉ R₁, t a p = fun y _ => y (Fin.last m) := Fin.forall_fin_two.2
    ⟨fun p hp => funext fun y => funext fun _ => congrArg y (hν' p hp),
      fun p hp => funext fun y => (if_neg hp).trans (funext fun _ => congrArg y (hν' p hp))⟩
  -- the second graph with labels
  let q₀ : unitSquare := ⟨0, zero_mem_unitSquare⟩
  have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨D, hD⟩ := (G 1).exists_figure_pointwise (F := relabel) isStrictOnObjects_relabel (t 1)
    (fun r s hs₁ => by
      rcases hcol 1 r with ⟨j, hj⟩ | ⟨W, hW⟩
      · fin_cases j
        · have key : ∀ s ∈ Icc (0 : ℝ) 1, (G 1).strand r s ∉ R₁ := fun s hs₂ hp => by
            have e := hA.relabel_edge hs hs' h₀ h₁
              ⟨r, s, hs₂, 1, one_pos, 1, one_pos, 0, rfl⟩ hp
            refine DGGPR.red_ne_blue P (Eq.trans ?_ (e.trans ?_))
            · exact ((congrArg (relabel fun X _ => X).obj hj).trans (relabel_red fun _ => rfl)).symm
            · exact (congrArg (relabel fun X => ![P, X]).obj hj).trans
                (relabel_red_eq_blue fun _ => rfl)
          rw [ht' 1 _ (key s hs₁), ht' 1 _ (key 0 hs0)]
        · have hm : ∀ s ∈ Icc (0 : ℝ) 1, (G 1).strand r s ∈ R₁ := fun s hs =>
            ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hj, .inl rfl⟩
          have hr : (relabelled (fun X => ![P, X]) (G 1)).colouring.ribbon r =
              BichromeColour.red C :=
            (congrArg (relabel fun X => ![P, X]).obj hj).trans (relabel_red fun _ => rfl)
          have e : l ((G 1).strand r s) = l ((G 1).strand r 0) := hl₁.strand hr hs₁ hs0
          rw [ht _ (hm s hs₁), ht _ (hm 0 hs0), e]
      · rw [hW]
        rfl)
    (fun c q hq => by
      have key : ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, (G 1).plaque c q ∈ R₁ →
          (G 1).plaque c q' ∈ R₁ := fun q hq q' hq' hp =>
        (hA.relabel_coupon hs hs' h₀ h₁ ⟨c, rfl⟩ hp ⟨⟨q, hq⟩, rfl⟩).2.1 ⟨⟨q', hq'⟩, rfl⟩
      by_cases hp : (G 1).plaque c q ∈ R₁
      · obtain ⟨top, b, hb, hr⟩ := exists_red_leg (D := relabelled (fun X => ![P, X]) (G 1)) hq
          (hB₁.symm ▸ hp)
        have e : l ((G 1).plaque c q) = l ((G 1).plaque c 0) :=
          hl₁.plaque hb hr hq zero_mem_unitSquare
        rw [ht _ hp, ht _ (key q hq 0 zero_mem_unitSquare hp), e]
      · rw [ht' 1 _ hp, ht' 1 _ fun h => hp (key 0 zero_mem_unitSquare q hq h)]) q₀
  have hx : ∀ (x : Fin m → C) (p : ℝ × ℝ × ℝ), t 1 p (Fin.snoc x P) = ![P, l p (Fin.snoc x P)] :=
    fun x p => by
      by_cases hp : p ∈ R₁
      · exact congrFun (ht p hp) _
      · have e : (Fin.snoc x P : Fin (m + 1) → C) (Fin.last m) = P :=
          Fin.snoc_last (α := fun _ => C) _ _
        rw [ht' 1 p hp, show l p (Fin.snoc x P) = P from (congrArg _ (hν' p hp)).trans e]
        exact funext (Fin.forall_fin_two.2 ⟨e, e⟩)
  refine ⟨m, Fin.snoc Z R₀, Z, l, hl₀, D, hZ₀, hZ, fun j p hp => funext fun y =>
    congrArg y (hν₀ j p hp), ?_, ?_, fun x => ?_⟩
  · -- the picture in the cube
    refine hG.recolour (fun a p => (relabel (t a p)).obj)
      (fun a w => (relabel (t a (w q₀))).mapArrow.obj) (Fin.forall_fin_two.2 ⟨?_, hD⟩) ?_ ?_ ?_
    · refine (h₀.figure_lift hl₀ _ _ q₀).trans ?_
      rw [Recolour.figure_diagram]
      simp only [mapSpaceFigure, image_image]
      refine Prod.ext (image_congr fun z _ => ?_) (image_congr fun w _ => ?_)
      · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Discrete.functor_ext fun _ => rfl)))
      · exact Prod.ext rfl (discreteArrow_ext fun _ => rfl)
    · intro a
      refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
      · rw [ht' a _ fun hp => hA.notMem hp
          ((congrArg Prod.fst (hG.inside_eq a)).superset ⟨z, hz, rfl⟩).2]
      · rw [ht' a _ fun hp => hA.notMem hp (mem_image_of_mem ε (interior_subset
          (openCube_subset_interior_cube
            (RibbonDiagramB.mem_openCube_of_mem_figure_snd (E a) hw q₀))))]
    · intro a b z hz hzQ
      have key : ∀ a, (relabel (t a z.1)).obj z.2.2.2 = (relabel (t 0 z.1)).obj z.2.2.2 := by
        refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
        by_cases hp : z.1 ∈ R₁
        · have e := hA.relabel_edge hs hs' h₀ h₁ (hA.edge a 1 z hz hzQ) hp
          rw [ht _ hp]
          exact Discrete.functor_ext fun y =>
            (congrArg (fun c : BichromeColour C => c.obj ⟨l z.1 y⟩) e).symm
        · rw [ht' 1 _ hp, ht' 0 _ hp]
      exact (key a).trans (key b).symm
    · intro a b w hw hwQ
      have key : ∀ a, (relabel (t a (w.1 q₀))).mapArrow.obj w.2 =
          (relabel (t 0 (w.1 q₀))).mapArrow.obj w.2 := by
        refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
        by_cases hp : w.1 q₀ ∈ R₁
        · have e := (hA.relabel_coupon hs hs' h₀ h₁ ((hA.coupon a 1 w hw).resolve_left
            fun h => hwQ q₀ (h ⟨q₀, rfl⟩)).2 hp ⟨q₀, rfl⟩).1
          rw [ht _ hp]
          exact discreteArrow_ext fun y => (congrArg (fun c : Arrow (BichromeColour C) =>
            Arrow.mk (c.hom.app ⟨l (w.1 q₀) y.as⟩)) e).symm
        · rw [ht' 1 _ hp, ht' 0 _ hp]
      exact (key a).trans (key b).symm
  · -- the second graph
    refine (Supplements.Bichrome.figure_eq_of_lift h₁ hl₁ (A' := Boundary.empty)
      (B' := Boundary.empty) ⟨fun _ => P, (image_empty _).symm⟩ ⟨fun _ => P, (image_empty _).symm⟩
      (s := fun Y => Fin.snoc (fun _ => Y) P) fun p hp Y => ?_).trans ?_
    · obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
      exact (congrArg (Fin.snoc (fun _ => Y) P : Fin (m + 1) → C)
        (hν j p (hj ▸ mem_connectedComponentIn hp))).trans
          (Fin.snoc_castSucc (α := fun _ => C) _ _ _)
    · rw [hD, h₁.figure_lift hl₁ _ _ q₀, Recolour.figure_diagram]
      simp only [mapSpaceFigure, image_image]
      refine Prod.ext (image_congr fun z _ => ?_) (image_congr fun w _ => ?_)
      · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Discrete.functor_ext fun Y =>
          congrArg (fun a => z.2.2.2.obj ⟨a⟩) (hx (fun _ => Y) z.1).symm)))
      · exact Prod.ext rfl (discreteArrow_ext fun Y =>
          congrArg (fun a => Arrow.mk (w.2.hom.app ⟨a⟩)) (hx (fun _ => Y.as) (w.1 q₀)).symm)
  · -- the labelled graphs
    refine h₁.isLabelled_of_lift (A' := Boundary.empty) (B' := Boundary.empty) hl₁
      ⟨fun _ => P, (image_empty _).symm⟩ ⟨fun _ => P, (image_empty _).symm⟩ hZ
      (a := Fin.snoc x P) (fun j p hp => ?_) ?_
    · exact (congrArg (Fin.snoc x P : Fin (m + 1) → C) (hν j p hp)).trans
        (Fin.snoc_castSucc (α := fun _ => C) _ _ _)
    · rw [hD, h₁.figure_lift hl₁ _ _ q₀, Recolour.figure_diagram]
      simp only [mapSpaceFigure, image_image]
      refine Prod.ext (image_congr fun z _ => ?_) (image_congr fun w _ => ?_)
      · exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (congrArg (fun a => z.2.2.2.obj ⟨a⟩) (hx x z.1))))
      · exact Prod.ext rfl (congrArg (fun a => Arrow.mk (w.2.hom.app ⟨a⟩)) (hx x (w.1 q₀)))

end DGGPR

end
