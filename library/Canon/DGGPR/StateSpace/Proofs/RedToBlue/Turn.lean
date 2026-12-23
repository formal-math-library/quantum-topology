import Canon.DGGPR.Proofs.Local.StrandPair
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Family
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.IsTurn
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.NoRed
import Canon.Lemmas.DGGPR.Bichrome.Cycles

/-!
# The red cycles of a bichrome cobordism turn blue one by one

In a bichrome cobordism with a blue edge of a projective colour in every component, every red cycle
passes beside such an edge after a deformation, and turns blue there. So all do, one by one.

## Main results

* `DGGPR.BichromeCobordism.exists_isTurn`: one more cycle turns blue.
* `DGGPR.BichromeCobordism.exists_blue_of_isTurn`: all of them.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (mapFigure)
open DefectTQFT.RT

noncomputable section

universe w v u

namespace DGGPR

open BichromeColour Spanning

variable {C : Type u} [Category.{v} C]

/-- A red edge of the kind `0` and a blue edge with the label `V`, both directed up. -/
abbrev turnRow (V : C) : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool) :=
  .tensor (.of (LabelColour.red C 0, true)) (.of (LabelColour.blue V, true))

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {S S' : DecoratedSurface C}

namespace BichromeCobordism

/-- Every component of the bichrome cobordism `M` contains a blue edge of a projective colour. -/
def HasProjectiveEdges (M : BichromeCobordism i S S') : Prop :=
  ∀ x : M.toDecorated.toBordismB.carrier, ∃ z ∈ M.toDecorated.graph.figure.1,
    z.1 ∈ connectedComponent x ∧ ∃ V : C, Projective V ∧ z.2.2.2 = blue V

/-- Diffeomorphic cobordisms have projective edges in the same way. -/
theorem HasProjectiveEdges.congr {M N : BichromeCobordism i S S'} (hM : M.HasProjectiveEdges)
    (h : M.toDecorated.IsDiffeomorphic N.toDecorated) : N.HasProjectiveEdges := by
  obtain ⟨ψ, -, hf, -⟩ := h
  intro x
  obtain ⟨z, hz, hc, V, hV, e⟩ := hM (ψ.symm x)
  have hc' := ψ.continuous.mapsTo_connectedComponent _ hc
  rw [ψ.apply_symm_apply] at hc'
  exact ⟨_, (congrArg Prod.fst hf).subset (mem_image_of_mem _ hz), hc', V, hV, e⟩

/-- The red part of the bichrome cobordism `M` is a union of at most `n` connected sets. -/
def HasRedPieces (M : BichromeCobordism i S S') (n : ℕ) : Prop :=
  ∃ s : Finset (Set M.toDecorated.toBordismB.carrier), s.card ≤ n ∧
    (∀ Z ∈ s, _root_.IsPreconnected Z) ∧
    ⋃₀ (s : Set (Set M.toDecorated.toBordismB.carrier)) = M.redPart

variable [Nontrivial C]

/-- **One more red cycle turns blue.** -/
theorem exists_isTurn (M : BichromeCobordism i S S') (hM : M.HasProjectiveEdges)
    (hred : M.redPart.Nonempty) :
    ∃ V, Projective V ∧
      ∀ (P : C) (E : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V)),
        (∀ z ∈ (columnFigure E).1, z.2.2.2 = LabelColour.red C 0 ∨
          ∃ V, z.2.2.2 = LabelColour.blue V) →
        (∀ w ∈ E.figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f) →
        ∃ M₁ : BichromeCobordism i S S', IsTurn P ![.id _, E] M M₁ ∧ M₁.HasProjectiveEdges ∧
          ∀ n, M.HasRedPieces (n + 1) → M₁.HasRedPieces n := by
  classical
  obtain ⟨x, z, hz, hzr, -⟩ := hred
  obtain ⟨h, ρ, s, hs, -, hρ⟩ := M.toDecorated.graph.exists_strand_of_mem_figure hz
  have hs' := Ioo_subset_Icc_self hs
  have hρr : M.toDecorated.graph.diagram.colouring.ribbon ρ = red C := hρ.trans hzr
  have hx₀ : M.toDecorated.graph.chart h (M.toDecorated.graph.diagram.strand ρ s) ∈ M.redPart :=
    (M.isBichrome.colourPart_figure h).superset (mem_image_of_mem _ (strand_mem_redPart hρr hs'))
  set x₀ := M.toDecorated.graph.chart h (M.toDecorated.graph.diagram.strand ρ s) with hx₀'
  obtain ⟨z', hz', hz'c, V, hV, hz'V⟩ := hM x₀
  obtain ⟨_, ρ', s', hs'₁, hc, hρ'⟩ := M.toDecorated.graph.exists_strand_of_mem_figure hz'
  let κ : M.toDecorated.toBordismB.carrier → Fin 2 := fun y =>
    if y ∈ connectedComponentIn M.redPart x₀ then 0 else 1
  have hκ : ∀ x ∈ M.redPart, ∀ y ∈ connectedComponentIn M.redPart x, κ y = κ x := by
    intro x hx y hy
    have : y ∈ connectedComponentIn M.redPart x₀ ↔ x ∈ connectedComponentIn M.redPart x₀ :=
      ⟨fun h => connectedComponentIn_eq h ▸ connectedComponentIn_eq hy ▸
        mem_connectedComponentIn hx, fun h => connectedComponentIn_eq h ▸ hy⟩
    simp only [κ, this]
  have hl := M.isCycleLabel h (l := fun x (X : Fin 2 → C) => X (κ x))
    fun x hx y hy => by rw [hκ x hx y hy]
  have hκ₀ : κ x₀ = 0 := if_pos (mem_connectedComponentIn hx₀)
  have hcol : (M.lift hl).graph.diagram.colouring.ribbon ρ = LabelColour.red C 0 := by
    have e : (fun X : Fin 2 → C => X (κ (M.toDecorated.graph.chart h
        (M.toDecorated.graph.diagram.strand ρ 0)))) = fun X => X 0 :=
      (hl.strand hρr ⟨le_rfl, zero_le_one⟩ hs').trans
        (by simp only [Function.comp_apply, ← hx₀', hκ₀])
    exact (congrArg₂ (fun l c => (relabel l).obj c) e hρr).trans (LabelColour.relabel_kind 0)
  have hcol' : (M.lift hl).graph.diagram.colouring.ribbon ρ' = LabelColour.blue V :=
    congrArg (relabel _).obj (hρ'.trans hz'V)
  obtain ⟨B, χ, N, rest, n, hfam⟩ := isCubeFamily_pair (M.lift hl) h (ρ := ρ) (ρ' := ρ')
    (fun e => red_ne_blue V (hρr.symm.trans (e ▸ hρ'.trans hz'V))) hs hs'₁
    (((connectedComponent_eq hz'c).trans (connectedComponent_eq hc)).subset mem_connectedComponent)
  rw [hcol, hcol'] at hfam
  refine ⟨V, hV, fun P E hE hE' => ?_⟩
  obtain ⟨W, hW, -⟩ := exists_isCubeFamilyIn_of_row hfam fun _ : Unit => E
  have hU : IsCubeFamilyIn ![M.lift hl, W ()] ![RibbonDiagramB.id _, E]
      B χ N rest n :=
    ⟨hW.isOpen, hW.column_subset, hW.contMDiffOn, hW.injOn, hW.preservesAt, hW.rest_ribbons,
      hW.rest_coupons, fun a => by
        fin_cases a
        · exact hW.member none
        · exact hW.member (some ())⟩
  have hlab : ∀ x, (∀ X, ![P, X] (κ x) = X) ∨ ∃ Q, ∀ X, ![P, X] (κ x) = Q := fun x => by
    by_cases hx : x ∈ connectedComponentIn M.redPart x₀
    · exact .inr ⟨P, fun X => by simp only [κ, if_pos hx]; rfl⟩
    · exact .inl fun X => by simp only [κ, if_neg hx]; rfl
  have hE₁ : ∀ z ∈ (columnFigure E).1, ∃ V, (relabel fun X => ![P, X]).obj z.2.2.2 = blue V :=
    fun z hz => by
      rcases hE z hz with h | ⟨V, h⟩
      · exact ⟨P, h ▸ LabelColour.relabel_red_eq_blue fun _ => rfl⟩
      · exact ⟨V, h ▸ LabelColour.relabel_blue _ V⟩
  let M₁ : BichromeCobordism i S S' := ⟨(W ()).read fun X => ![P, X],
    isBichrome_read_of_isCubeFamilyIn (a := 0) (b := 1) hU
      (M.isBichrome_read_lift hl fun p => hlab _) hE₁ hE'⟩
  obtain ⟨ψ₀, h₀⟩ : ∃ ψ : (M.lift hl).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      B.carrier, (M.lift hl).graph.figure.map ψ = rest ⊔
        Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id (turnRow V))) :=
    have ⟨ψ, _, _, h⟩ := hU.member 0
    ⟨ψ, h⟩
  obtain ⟨ψ₁, h₁⟩ : ∃ ψ : (W ()).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      B.carrier, (W ()).graph.figure.map ψ = rest ⊔
        Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E) :=
    have ⟨ψ, _, _, h⟩ := hU.member 1
    ⟨ψ, h⟩
  have hM' : ∀ z ∈ (M.lift hl).graph.figure.1, (∃ j, z.2.2.2 = LabelColour.red C j) ∨
      ∃ V, z.2.2.2 = LabelColour.blue V := fun z hz =>
    (M.colour_lift hl hz).imp_left fun h => ⟨_, h⟩
  have hW : ∀ z ∈ (W ()).graph.figure.1, (∃ j, z.2.2.2 = LabelColour.red C j) ∨
      ∃ V, z.2.2.2 = LabelColour.blue V := fun z hz => by
    rcases (congrArg Prod.fst h₁).subset (mem_image_of_mem _ hz) with hr | ⟨w, hw, e⟩
    · obtain ⟨z₀, hz₀, e⟩ := (congrArg Prod.fst h₀).superset (.inl hr)
      have e' : z₀.2.2.2 = z.2.2.2 := congrArg (fun z : Σ x : B.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × LabelColour (Fin 2) C =>
          z.2.2.2) e
      exact e' ▸ hM' z₀ hz₀
    · have e' : w.2.2.2 = z.2.2.2 := congrArg (fun z : Σ x : B.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × LabelColour (Fin 2) C =>
          z.2.2.2) e
      exact e' ▸ (hE w hw).imp_left fun h => ⟨0, h⟩
  refine ⟨M₁, ⟨![M.lift hl, W ()], ⟨_, χ, N, rest, _, hU⟩, Fin.forall_fin_two.2 ⟨hM', hW⟩, ?_, ?_,
    Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, BordismFigure.map_id_eq _, rfl⟩,
    fun x => ?_, fun n ⟨t, htn, ht, htM⟩ => ?_⟩
  · show _root_.IsPreconnected (BordismFigure.colourPart (M.lift hl).graph.figure _)
    have e : {x ∈ M.redPart | κ x = 0} = connectedComponentIn M.redPart x₀ := Set.ext fun y =>
      ⟨fun ⟨_, h⟩ => by_contra fun hy => by simp [κ, hy] at h, fun hy =>
        ⟨connectedComponentIn_subset _ _ hy, if_pos hy⟩⟩
    rw [M.colourPart_lift hκ hl, e]
    exact isPreconnected_connectedComponentIn
  · exact ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq _).trans (M.figure_read_lift hl fun _ _ => rfl), rfl⟩
  · obtain ⟨z, hz, hzc, V', hV', hzV⟩ := hM (ψ₀.symm (ψ₁ x))
    have hz₁ : (⟨z.1, z.2.1, z.2.2.1, LabelColour.blue V'⟩ : Σ x : M.toDecorated.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × LabelColour (Fin 2) C) ∈
        (M.lift hl).graph.figure.1 := by
      refine (congrArg Prod.fst (M.figure_lift hl ⟨0, zero_mem_unitSquare⟩)).superset ⟨z, hz, ?_⟩
      exact congrArg (fun c => (⟨z.1, z.2.1, z.2.2.1, c⟩ : Σ x : M.toDecorated.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × LabelColour (Fin 2) C))
        (congrArg (relabel fun X : Fin 2 → C => X (κ z.1)).obj hzV)
    obtain ⟨z₂, hz₂, hcol₂, hc₂⟩ := exists_mem_figure_of_row hU (o := 0) rfl 1
      ((congrArg Prod.fst h₀).subset (mem_image_of_mem _ hz₁))
    obtain ⟨z₃, hz₃, rfl⟩ := (congrArg Prod.fst h₁).superset hz₂
    refine ⟨_, (congrArg Prod.fst ((W ()).figure_read fun X => ![P, X])).superset
      (mem_image_of_mem _ hz₃), ?_, V', hV', ?_⟩
    · have e₁ := ψ₀.continuous.mapsTo_connectedComponent _ hzc
      rw [ψ₀.apply_symm_apply] at e₁
      have e₂ := ψ₁.symm.continuous.mapsTo_connectedComponent _ (connectedComponent_eq e₁ ▸ hc₂)
      rw [ψ₁.symm_apply_apply] at e₂
      exact (congrArg connectedComponent (ψ₁.symm_apply_apply x)).subset e₂
    · exact congrArg (relabel fun X => ![P, X]).obj hcol₂
  · have hpart : ψ₁ '' M₁.redPart = ψ₀ '' {x ∈ M.redPart | κ x = 1} := by
      have e : M₁.redPart = BordismFigure.colourPart (W ()).graph.figure (LabelColour.red C 1) := by
        refine (congrArg (BordismFigure.colourPart · (red C)) ((W ()).figure_read _)).trans
          (BordismFigure.colourPart_mapFigure _ fun z hz => ?_)
        rcases hW z hz with ⟨j, hj⟩ | ⟨V, hV⟩
        · rw [hj]
          fin_cases j
          · exact iff_of_false (fun h => red_ne_blue P (h.symm.trans
              (LabelColour.relabel_red_eq_blue fun _ => rfl)))
              fun h => zero_ne_one (LabelColour.red_injective h)
          · exact iff_of_true (LabelColour.relabel_red fun _ => rfl) rfl
        · rw [hV]
          exact iff_of_false (fun h => red_ne_blue V h.symm)
            fun h => LabelColour.red_ne_blue 1 V h.symm
      have hid : ∀ z ∈ (columnFigure (RibbonDiagramB.id (turnRow V))).1,
          z.2.2.2 ≠ LabelColour.red C 1 := fun z hz => by
        rw [columnFigure_id_pair] at hz
        rcases hz with ⟨t, -, x, -, y, -, w, rfl⟩ | ⟨t, -, x, -, y, -, w, rfl⟩
        · exact fun h => zero_ne_one (LabelColour.red_injective h)
        · exact fun h => LabelColour.red_ne_blue 1 V h.symm
      have hne : ∀ z ∈ (columnFigure E).1, z.2.2.2 ≠ LabelColour.red C 1 := fun z hz h => by
        rcases hE z hz with h' | ⟨V, h'⟩
        · exact zero_ne_one (LabelColour.red_injective (h'.symm.trans h))
        · exact LabelColour.red_ne_blue 1 V (h.symm.trans h')
      rw [e]
      refine (BordismFigure.colourPart_map ψ₁.injective (W ()).graph.figure _).symm.trans ?_
      refine ((congrArg (BordismFigure.colourPart · _) h₁).trans
        (hU.colourPart_sup (o := 1) hne)).trans ?_
      refine ((congrArg (BordismFigure.colourPart · _) h₀).trans
        (hU.colourPart_sup (o := 0) hid)).symm.trans ?_
      refine (BordismFigure.colourPart_map ψ₀.injective (M.lift hl).graph.figure _).trans ?_
      exact congrArg (ψ₀ '' ·) (M.colourPart_lift hκ hl 1)
    obtain ⟨t', hcard, hpre, he⟩ := exists_card_lt_diff_component ht (htM.superset hx₀)
    rw [htM] at he
    have hdiff : {x ∈ M.redPart | κ x = 1} = ⋃₀ ↑t' := he ▸ Set.ext fun y =>
      and_congr_right fun _ => ⟨fun h hy => by simp [κ, hy] at h, fun hy => if_neg hy⟩
    obtain ⟨t₁, hcard₁, hpre₁, he₁⟩ :=
      exists_card_le_image hpre (ψ₁.symm.continuous.comp ψ₀.continuous).continuousOn
    refine ⟨t₁, Nat.lt_succ_iff.1 ((hcard₁.trans_lt hcard).trans_le htn), hpre₁, he₁.trans ?_⟩
    refine (congrArg (ψ₁.symm ∘ ψ₀ '' ·) hdiff.symm).trans ((image_comp ψ₁.symm ψ₀ _).trans ?_)
    exact (congrArg (ψ₁.symm '' ·) hpart.symm).trans (ψ₁.symm_image_image _)

/-- The red part is a finite union of connected sets. -/
theorem exists_hasRedPieces (M : BichromeCobordism i S S') : ∃ n, M.HasRedPieces n := by
  by_cases h : M.toDecorated.graph.nhd.Nonempty
  · have hfin := finite_range (redPiece (D := M.toDecorated.graph.diagram))
    have e : ⋃₀ (hfin.toFinset : Set (Set (ℝ × ℝ × ℝ))) =
        DGGPR.redPart M.toDecorated.graph.diagram.figure := by
      rw [hfin.coe_toFinset, sUnion_range, redPart_eq_iUnion]
    obtain ⟨s, -, hs, e'⟩ := exists_card_le_image (s := hfin.toFinset) (fun Z hZ => by
      obtain ⟨r, rfl⟩ := hfin.mem_toFinset.1 hZ
      exact isPreconnected_redPiece r) (e ▸ (M.toDecorated.graph.contMDiffOn_chart
        h).continuousOn.mono M.isBichrome.redPart_subset_nhd)
    exact ⟨_, s, le_rfl, hs, e'.trans (e ▸ (M.isBichrome.colourPart_figure h).symm)⟩
  · refine ⟨0, ∅, le_rfl, by simp, ?_⟩
    rw [Finset.coe_empty, sUnion_empty]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro x ⟨z, hz, -⟩
    exact h ((M.toDecorated.graph.mem_figure_fst_iff z).1 hz).1

/-- **All red cycles turn blue.** A relation between bichrome cobordisms which contains the
diffeomorphic ones and, for each projective `V`, the turning of one cycle beside `V` with some label
and some expression contains a blue cobordism for each one. -/
theorem exists_blue_of_isTurn {r : BichromeCobordism i S S' → BichromeCobordism i S S' → Prop}
    (hr : ∀ M N, M.toDecorated.IsDiffeomorphic N.toDecorated → r M N)
    (htrans : ∀ M N K, r M N → r N K → r M K)
    (hturn : ∀ V, Projective V → ∃ (P : C)
      (E : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V)),
      (∀ z ∈ (columnFigure E).1, z.2.2.2 = LabelColour.red C 0 ∨
        ∃ V, z.2.2.2 = LabelColour.blue V) ∧
      (∀ w ∈ E.figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f) ∧
      ∀ M M₁ : BichromeCobordism i S S', M.HasProjectiveEdges → M₁.HasProjectiveEdges →
        IsTurn P ![.id _, E] M M₁ → r M M₁)
    {M : BichromeCobordism i S S'} (hM : M.HasProjectiveEdges) :
    ∃ N : DecoratedCobordism S S', (ofBlue i N).HasProjectiveEdges ∧ r M (ofBlue i N) := by
  obtain ⟨n, hn⟩ := M.exists_hasRedPieces
  induction n generalizing M with
  | zero =>
    obtain ⟨s, hs, -, e⟩ := hn
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    obtain ⟨N, hN⟩ := M.exists_blue (e.symm.trans (by simp))
    exact ⟨N, hM.congr hN, hr _ _ hN⟩
  | succ n ih =>
    rcases M.redPart.eq_empty_or_nonempty with h | h
    · obtain ⟨N, hN⟩ := M.exists_blue h
      exact ⟨N, hM.congr hN, hr _ _ hN⟩
    · obtain ⟨V, hV, H⟩ := M.exists_isTurn hM h
      obtain ⟨P, E, hE, hE', hEr⟩ := hturn V hV
      obtain ⟨M₁, h₁, hM₁, hn₁⟩ := H P E hE hE'
      obtain ⟨N, hN, hrN⟩ := ih hM₁ (hn₁ n hn)
      exact ⟨N, hN, htrans _ _ _ (hEr _ _ hM hM₁ h₁) hrN⟩

end BichromeCobordism

end DGGPR

end
