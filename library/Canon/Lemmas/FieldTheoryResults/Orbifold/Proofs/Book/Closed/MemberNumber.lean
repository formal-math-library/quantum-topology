/-
The numbers of a book with combinations of graphs in members at the seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookPlans
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.AnomalyValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SimpleFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.PlacedMembers

/-!
# The numbers of members at the seam

Every family of operators on the slots of a member, at the duals of the simple objects, is the
family of a combination of graphs in the member.  When thin members stand at separated windows
of the seam of an open book, the combination of the numbers of the closed manifold with the
graphs in all the members is the surgery sum of the braid followed by the operators of the
members on their windows.

## Main definitions

* `FieldTheoryResults.Orbifold.IsMemberCombination`: a combination of figures in a member with a family of
  operators.

## Main results

* `FieldTheoryResults.Orbifold.exists_memberCombination`: every family has such a combination.
* `FieldTheoryResults.Orbifold.eventually_sum_closedValue_members`: **the numbers of a book with members**.
-/

open Set Filter Topology Function Manifold CategoryTheory MonoidalCategory TensorCat RibbonGraphB
  DGGPR
open RibbonDiagramB (signedObj)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart straightPoint straightDomain BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots bookWord bookSchedule)
open ReshetikhinTuraev (Component anomalyFactor)
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A combination of figures in a member with given operators.**  The figures `G` come from
figures `T` beside the slot lines on the screen of the member, carried along by every extension
of a map of the member to space, and for every colouring of the slots by simple objects the
combination `c` of the values of diagrams showing them is `F`. -/
def IsMemberCombination (hθ : TensorCat.IsRibbon θ) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] (ι : W → EuclideanSpace ℝ (Fin 3)) (g : ℕ)
    (F : ∀ x : Fin g → TensorCat.SimpleClass C, slotsObj (fun j => ((x j).outᘁ : C)) ⟶
      slotsObj fun j => ((x j).outᘁ : C))
    {N : ℕ} (c : Fin N → k) (G : Fin N → BordismFigure C W) : Prop :=
  ∃ (δ X₀ X₁ : ℝ) (T : Fin N → Figure C)
    (E : Fin N → ∀ x : Fin g → TensorCat.SimpleClass C,
      Diagram (slotBoundary fun j => (x j).out) (slotBoundary fun j => (x j).out)),
    0 < δ ∧ (-1 < X₀ ∧ X₁ < g ∧ X₀ < X₁) ∧ (∀ j : Fin g, (j : ℝ) ∈ Ioo X₀ X₁) ∧
    (∀ i, ∃ K, IsCompact K ∧ K ⊆ openCube ∧ LiesIn (T i) K ∧ ∀ p ∈ K,
      memberPlace g δ p ∈ range ι ∧ (pageInv g (p.1, p.2.1)).1 ∈ Ioo X₀ X₁ ∧
        (p.1, p.2.1) ∉ range fun j : Fin g => seamPlace g (.inr j)) ∧
    (∀ i {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
      (j : W → M) (e : EuclideanSpace ℝ (Fin 3) → M),
      MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j → e ∘ ι = j →
        (G i).map j = Figure.image (𝓡∂ (2 + 1)) (e ∘ memberPlace g δ) (T i)) ∧
    (∀ i x, (E i x).figure = T i ⊔ (slotBoundary fun j => (x j).out).cylinder) ∧
    ∀ x, F x = ∑ i, c i • ((slotBoundaryIso fun j => (x j).out).inv ≫
      (E i x).presentedVal hθ (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
        (slotBoundaryIso fun j => (x j).out).hom)

/-- **Every family of operators on the slots of a member is that of a combination of graphs
in it**, when the member contains for short times a rectangle without boxes about the slots. -/
theorem exists_memberCombination [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]
    (hθ : IsModular k θ) {S₁ S₂ : DecoratedSurface C} (hS₁ : S₁.marks = ∅) (hS₂ : S₂.marks = ∅)
    {W : BordismB S₁.surface S₂.surface} [Nonempty W.carrier]
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (hι : Injective ι)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOι : O ⊆ range ι)
    (hloc : ∀ z, ι z ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι z ∧
      W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι z)
    {g : ℕ} {δ X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ} (hδ : 0 < δ) (hr₁ : 0 ≤ r₁ ∧ Y₀ < -r₁ ∧ r₁ < Y₁)
    (hr₂ : 0 ≤ r₂ ∧ r₂ < 1 / 2) (hX₀₁ : -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g)
    (hY₀₁ : -1 ≤ Y₀ ∧ Y₁ ≤ 1) (hslot : ∀ j : Fin g, X₀ < j - r₂ ∧ (j : ℝ) + r₂ < X₁)
    (hbox : ∀ x : EuclideanSpace ℝ (Fin 3),
      x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
      (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - j|) → x ∈ O)
    (F : ∀ x : Fin g → TensorCat.SimpleClass C, slotsObj (fun j => ((x j).outᘁ : C)) ⟶
      slotsObj fun j => ((x j).outᘁ : C)) :
    ∃ (N : ℕ) (c : Fin N → k) (G : Fin N → CobordismGraph (S := S₁) (S' := S₂) W),
      IsMemberCombination hθ.1.2 ι g F c fun i => (G i).figure := by
  have := hθ.1.1
  have hdual : ∀ a : TensorCat.SimpleClass C,
      Nonempty ((SimpleClass.dual k a).out ≅ (a.outᘁ : C)) :=
    fun a => SimpleClass.nonempty_dual_out_iso k a _
  have hsimple : ∀ a : TensorCat.SimpleClass C, Simple (signedObj (a.out, false)) :=
    fun a => Simple.of_iso (hdual a).some.symm
  -- ends strictly inside the rectangle
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), X₀ + η < X₁ - η ∧
      ∀ j : Fin g, X₀ + η < j - r₂ ∧ (j : ℝ) + r₂ < X₁ - η := by
    have hl : Tendsto (fun η : ℝ => X₀ + η) (𝓝[>] 0) (𝓝 X₀) :=
      (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    have hu : Tendsto (fun η : ℝ => X₁ - η) (𝓝[>] 0) (𝓝 X₁) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    exact (hl.eventually_lt hu hX₀₁.2.1).and (eventually_all.2 fun j =>
      (hl.eventually_lt_const (hslot j).1).and (hu.eventually_const_lt (hslot j).2))
  obtain ⟨η, ⟨hη₀₁, hη₂⟩, hη₀⟩ := (hη.and self_mem_nhdsWithin).exists
  obtain ⟨N, c, T, G, E, hK, hG, hE, hF⟩ := exists_memberFamily hθ
    (fun a : TensorCat.SimpleClass C => a.out)
    (fun a b hab => ⟨fun e => hab ((SimpleClass.dual_involutive k).injective
      (SimpleClass.eq_of_nonempty_out_iso
        ⟨(hdual a).some ≪≫ e ≪≫ (hdual b).some.symm⟩))⟩)
    hS₁ hS₂ hι hO hOι hloc hδ (X₀ := X₀ + η) (X₁ := X₁ - η) hr₁ hr₂
    ⟨by linarith [show (0 : ℝ) < η from hη₀], hη₀₁, by linarith [show (0 : ℝ) < η from hη₀]⟩
    hY₀₁ hη₂
    (fun x hx₁ hx₀ => hbox x hx₁ ⟨by linarith [hx₀.1, show (0 : ℝ) < η from hη₀],
      by linarith [hx₀.2, show (0 : ℝ) < η from hη₀]⟩)
    (fun col => (slotBoundaryIso fun j => (col j).out).hom ≫ F col ≫
      (slotBoundaryIso fun j => (col j).out).inv)
  have hη₀ : 0 < η := hη₀
  refine ⟨N, c, G, δ, X₀ + η, X₁ - η, T, E, hδ, ⟨by linarith, by linarith, hη₀₁⟩,
    fun j => ⟨by linarith [(hη₂ j).1, hr₂.1], by linarith [(hη₂ j).2, hr₂.1]⟩, fun i => ?_,
    fun i => (hG i).2.2, hE, fun x => ?_⟩
  · obtain ⟨K, hKc, hKo, hT, hp⟩ := hK i
    refine ⟨K, hKc, hKo, hT, fun p hpK => ⟨hOι (hp p hpK).1, ?_, (hp p hpK).2.2⟩⟩
    have h := congrArg Complex.re (windowPoint_eq_seamPage (g := g) (a := 0) δ p)
    simp [windowPoint, seamPage, scaleNormal] at h
    rw [h]
    exact (hp p hpK).2.1
  · have h := congrArg (fun e => (slotBoundaryIso fun j => (x j).out).inv ≫ e ≫
      (slotBoundaryIso fun j => (x j).out).hom) (hF x)
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {H : Type w'} [Group H]
  {φ : FundamentalGroup.Concat Y y ≃* H} {r : k}
  {I : Type w} {A : I → BordismB.ExtendedSurface}
  {N : ∀ a, BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty (A a)} {m : I → ℕ}
  {ι : ∀ a, (N a).toBordismB.carrier → EuclideanSpace ℝ (Fin 3)}

open scoped Classical in
/-- **The numbers of an open book with combinations of graphs in its members.**  For thin enough
copies of the members at separated windows of the seam, the combination over choices of a graph
in every member of the numbers of the closed manifold is the anomaly factor times the surgery
sum over simple objects of the braid followed by the operators of the members, in the order of
their windows. -/
theorem eventually_sum_closedValue_members [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]
    (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (Z : RTTheory k θ r)
    (hι : ∀ a w, scaleNormal 0 (ι a w) ∈ holedRect (m a)) {l : FreeMagma (Option I)}
    {X : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
    [ConnectedSpace X.toBordismB.carrier] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {t : Fin n → H} {d : Component w → H} {f : C(X.toBordismB.carrier, Y)}
    (P : Presentation φ w t d X.toBordismB.orientation f)
    {a g : ListLeaf l → ℕ} (ha : ∀ i, a i + m i.label ≤ n) (hga : ∀ i, a i + g i ≤ n)
    (hsep : ∀ i i', i ≠ i' → a i + g i < a i' ∨ a i' + g i' < a i)
    (F : ∀ i, ∀ x : Fin (g i) → TensorCat.SimpleClass C,
      slotsObj (fun j => ((x j).outᘁ : C)) ⟶ slotsObj fun j => ((x j).outᘁ : C))
    {num : ListLeaf l → ℕ} (c : ∀ i, Fin (num i) → k)
    (G : ∀ i : ListLeaf l, Fin (num i) → BordismFigure C (N i.label).toBordismB.carrier)
    (hG : ∀ i, IsMemberCombination hθ.1.2 (ι i.label) (g i) (F i) (c i) (G i)) :
    ∃ ec : Fin P.m ≃ Component w,
      (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j₁ : (listFilling N l).toBordismB.carrier → X.toBordismB.carrier,
        MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ →
        (∀ i x, j₁ (ListLeaf.map N l i x) =
          P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε (ι i.label x))))) →
      ∀ T₁ : (∀ i, Fin (num i)) → CobordismGraph
          (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := DecoratedSurface.empty) X.toBordismB,
        (∀ f, (T₁ f).figure = (leafFigure N l fun i => G i (f i)).map j₁) →
      ∀ {q : ℕ} (e : Fin q ≃ ListLeaf l), StrictMono (a ∘ e) →
        ∑ f : ∀ i, Fin (num i), (∏ i, c i (f i)) * closedValue Z.map Z.unit
            (⟨X.toBordismB, T₁ f, X.weight⟩ :
              DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
                DecoratedSurface.empty) =
          anomalyFactor k θ r X.weight * (ReshetikhinTuraev.surgeryFactor k θ r
              (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ
                (eqToHom (congrArg slotsObj
                    (slotColours_symm ec fun j => (col j).out)).symm ≫
                  slotBraid w (slotColours ec fun j => (col j).out) ≫
                  windowsOp (a ∘ e) (g ∘ e) (fun i => n - g (e i) - a (e i))
                    (fun i => by have := hga (e i); simp only [comp_apply]; omega)
                    (slotColours ec fun j => (col j).out)
                    fun i => F (e i) fun j => col (ec.symm (Component.mk w
                      ⟨j + a (e i), by have := hga (e i); have := j.isLt; omega⟩))))) := by
  have := hθ.1.1
  obtain ⟨s, plan, -, hchoice⟩ := Cell.exists_bookChoices w
  obtain ⟨Ch⟩ := hchoice 1 one_pos
  obtain ⟨hZc, hZd⟩ := isCompact_iUnion_seamPage a (fun i => m i.label) ha
  obtain ⟨ec, E, t₂, hec, ht₂, hinv⟩ := exists_isGraphInvariant_slotClosure hθ hr P Ch hZc hZd
  refine ⟨ec, hec, ?_⟩
  choose δ X₀ X₁ T Ed hδ hX hslot hK hmap hEd hF using hG
  choose K hKc hKo hKT hKp using hK
  filter_upwards [eventually_all.2 fun f : ∀ i, Fin (num i) =>
    eventually_exists_placedMembers hι P ha E ht₂ g hδ (fun i => T i (f i))
      (K := fun i => K i (f i)) fun i =>
        ⟨hKc i (f i), hKo i (f i), hKT i (f i), fun p hp => (hKp i (f i) p hp).1⟩]
    with ε hε j₁ hj hplace T₁ hT₁ q e he
  have hlt : ∀ i i', i < i' → a (e i) + g (e i) < a (e i') := fun i i' h =>
    (hsep _ _ (e.injective.ne h.ne)).resolve_right (by
      have : a (e i) < a (e i') := he h
      omega)
  have hm : ∀ i, (n - g (e i) - a (e i)) + g (e i) + a (e i) = n := fun i => by
    have := hga (e i)
    omega
  let col' := fun (col : Fin P.m → TensorCat.SimpleClass C) (s : Fin n) =>
    (col (ec.symm (Component.mk w s))).out
  -- the operators of the chosen graphs
  let W := fun col : Fin P.m → TensorCat.SimpleClass C => slotColours ec fun j => (col j).out
  let sl : ∀ i, Fin (g i) → Fin n := fun i j => ⟨j + a i, by have := hga i; omega⟩
  let x := fun (col : Fin P.m → TensorCat.SimpleClass C) i (j : Fin (g i)) =>
    col (ec.symm (Component.mk w (sl i j)))
  let val : ∀ col i, Fin (num i) → (slotsObj (fun j => W col (sl i j)) ⟶
      slotsObj fun j => W col (sl i j)) := fun col i b =>
    (slotBoundaryIso fun j => (x col i j).out).inv ≫
      (Ed i b (x col i)).presentedVal hθ.1.2 (slotBoundary_isCentred _) (slotBoundary_isCentred _) ≫
      (slotBoundaryIso fun j => (x col i j).out).hom
  let op : ∀ col, (∀ i : Fin q, slotsObj (fun j => W col (sl (e i) j)) ⟶
      slotsObj fun j => W col (sl (e i) j)) → k := fun col u => endScalar k (ribbonTrace θ
    (eqToHom (congrArg slotsObj (slotColours_symm ec fun j => (col j).out)).symm ≫
      slotBraid w (W col) ≫
      windowsOp (a ∘ e) (g ∘ e) (fun i => n - g (e i) - a (e i)) hm (W col) u))
  -- the number of one choice of graphs
  have hval : ∀ f : ∀ i, Fin (num i), closedValue Z.map Z.unit
      (⟨X.toBordismB, T₁ f, X.weight⟩ :
        DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) =
      anomalyFactor k θ r X.weight * (ReshetikhinTuraev.surgeryFactor k θ r
          (ReshetikhinTuraev.braidClosureValue.signature w) P.m *
        ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
          op col fun i => val col (e i) (f (e i))) := fun f => by
    obtain ⟨Θ, t₀, len, hΘ, ht, hwin, hfig⟩ :=
      hε f j₁ hj hplace (fun i => G i (f i)) fun i => @hmap i (f i)
    let F₀ : Figure C := ⨆ i, (T i (f i)).map (windowSlab (g i) (a i) (t₀ i) (len i))
    have hF₀ : LiesIn F₀ (⋃ i, windowSlab (g i) (a i) (t₀ i) (len i) '' K i (f i)) :=
      LiesIn.iSup fun i => (hKT i (f i)).map _
    have hslab : ∀ p : ℝ × ℝ × ℝ, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ u ∈ F₀.2, ∃ y, u.1 y = p) →
        p.2.2 ∈ Icc t₂ E.margin ∧
          straightPoint p ∈ ⋃ i : ListLeaf l, seamPage (a i) '' holedRect (m i.label) := by
      intro p hp
      have hp' : p ∈ ⋃ i, windowSlab (g i) (a i) (t₀ i) (len i) '' K i (f i) := by
        rcases hp with ⟨z, hz, rfl⟩ | ⟨u, hu, y, rfl⟩
        exacts [hF₀.1 z hz, hF₀.2 u hu y]
      obtain ⟨i, p₀, hp₀, rfl⟩ := mem_iUnion.1 hp'
      obtain ⟨-, h₀, h₁⟩ := hKo i (f i) hp₀
      obtain ⟨hlen, hlo, hhi⟩ := ht i
      refine ⟨⟨?_, ?_⟩, by simpa [windowSlab, straightPoint] using hwin i p₀ hp₀⟩ <;>
        simp only [windowSlab]
      · linarith [mul_lt_mul_of_pos_left h₁ hlen]
      · linarith [mul_pos hlen h₀]
    choose Dg hDg hDv using fun col => exists_membersSeam hθ.1.2 E ht₂.2 (a ∘ e) (g ∘ e)
      (fun i => n - g (e i) - a (e i)) hm (col' col) (X₀ := fun i => X₀ (e i))
      (X₁ := fun i => X₁ (e i)) (fun i => hX (e i)) (fun i => hslot (e i))
      (fun i i' h => by
        have : (a (e i) : ℝ) + g (e i) + 1 ≤ a (e i') := by exact_mod_cast hlt i i' h
        simp only [comp_apply]
        linarith [(hX (e i)).2.1, (hX (e i')).1])
      (t₀ := fun i => t₀ (e i)) (l := fun i => len (e i)) (fun i => ht (e i)) hZc hZd
      (T := fun i => T (e i) (f (e i))) (K := fun i => K (e i) (f (e i)))
      (fun i => ⟨hKc _ _, hKo _ _, hKT _ _, fun p hp => (hKp _ _ p hp).2⟩)
      (fun i => hwin (e i)) (fun i => Ed (e i) (f (e i)) (x col (e i)))
      (fun i => hEd (e i) (f (e i)) (x col (e i)))
    let X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := ⟨X.toBordismB, T₁ f, X.weight⟩
    have hX' : ConnectedSpace X'.toBordismB.carrier := ‹ConnectedSpace X.toBordismB.carrier›
    obtain ⟨T₀, hT₀, -⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X' hX'
    have hfig₀ : (T₀.mapDiffeomorph Θ hΘ).figure = X'.graph.figure.map Θ := by
      show BordismFigure.map Θ T₀.figure = _
      rw [hT₀]
    refine (closedValue_eq_anomalyFactor_mul Z X' hX' Θ hΘ hfig₀
      (hinv F₀ hslab _ (hfig₀.trans ((congrArg (BordismFigure.map Θ) (hT₁ f)).trans hfig)) Dg
        fun col => (hDg col).trans ?_)).trans ?_
    · exact congrArg (fun F' : Figure C => F'.map (seamBox E t₂) ⊔ _)
        (e.iSup_comp (g := fun i => (T i (f i)).map (windowSlab (g i) (a i) (t₀ i) (len i))))
    · simp only [op, W]
      congr! 6 with col
      refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) ?_)
      exact hDv col
  -- linearity in each operator
  have hlin : ∀ col, ∑ f : ∀ i, Fin (num i), (∏ i, c i (f i)) *
      op col (fun i => val col (e i) (f (e i))) = op col fun i => F (e i) (x col (e i)) := by
    intro col
    have hs := isSlotPlacement_windowsOp (C := C) (k := k) (a ∘ e) (g ∘ e)
      (fun i => n - g (e i) - a (e i)) hm fun i i' h => .inl (hlt i i' h).le
    let Λ : MultilinearMap k (fun i => slotsObj (fun j => W col (sl (e i) j)) ⟶
        slotsObj fun j => W col (sl (e i) j)) k :=
      { toFun := op col
        map_update_add' := fun {inst} u i z z' => by
          rw [Subsingleton.elim inst (instDecidableEqFin q)]
          simp only [op]
          erw [hs.map_update_add (W col) u i z z']
          simp only [Preadditive.comp_add, ribbonTrace_add, endScalar_add IsFusion.unit_end]
        map_update_smul' := fun {inst} u i b z => by
          rw [Subsingleton.elim inst (instDecidableEqFin q)]
          simp only [op]
          erw [hs.map_update_smul (W col) u i b z]
          simp only [Linear.comp_smul, ribbonTrace_smul, endScalar_smul IsFusion.unit_end,
            smul_eq_mul] }
    show _ = Λ fun i => F (e i) (x col (e i))
    rw [funext fun i => hF (e i) (x col (e i))]
    refine Eq.trans ?_ (Λ.map_sum fun i b => c (e i) b • val col (e i) b).symm
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun i => Fin (num i)) e.symm) _ _ fun f => ?_
    rw [Λ.map_smul_univ, smul_eq_mul, ← e.prod_comp fun i => c i (f i)]
    rfl
  simp only [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  change _ = _ * (_ * (_ * op col fun i => F (e i) (x col (e i))))
  simp only [← hlin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

end FieldTheoryResults.Orbifold

end
