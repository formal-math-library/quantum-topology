/-
Paragraphs with closed pieces split off, in the model of an input of the circle.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Signature.ReachedSplit
import Canon.Lemmas.BordismPresentation.Signature.Shift.Split

/-!
# Paragraphs with closed pieces split off

Every bordism is a reached one with connected closed manifolds added, and in the model of an
input of the circle every class is the value of a paragraph.  So a paragraph, tensored with the
identity of the unit, has the value of a paragraph of reached class tensored with a composite of
endomorphisms of the unit of connected closed class, equal classes by equal paragraphs.

## Main results

* `BordismB.TwoBordism.equiv_addClosed_sum`: a closed manifold moves between the summands.
* `BordismB.TwoBordism.Class.vcomp_mk_addClosed`: composition with a closed manifold adds it.
* `BordismPresentation.Signature.IsConnectedClass c`: a class of connected bordisms.
* `BordismPresentation.Signature.exists_split_paragraph`: the split form.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.TwoBordism

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

section

variable {S T : BordismB M N} {S' T' : BordismB M' N'} (C : Type) [TopologicalSpace C] [T2Space C]
  [CompactSpace C] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) C]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C)

/-- A closed manifold moves from the first summand of a disjoint union to the second. -/
theorem equiv_addClosed_sum (W : TwoBordism S T) (V : TwoBordism S' T') :
    ((W.addClosed C o).sum V).Equiv (W.sum (V.addClosed C o)) := by
  let f : ((W.addClosed C o).sum V).carrier → (W.sum (V.addClosed C o)).carrier :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl)
  let g : (W.sum (V.addClosed C o)).carrier → ((W.addClosed C o).sum V).carrier :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  have hbij : Bijective f :=
    ⟨LeftInverse.injective (g := g) (by rintro ((a | a) | a) <;> rfl),
      RightInverse.surjective (g := g) (by rintro (a | a | a) <;> rfl)⟩
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f := by
    rintro ((a | a) | a) <;>
      [refine isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inl_iff.1 ?_);
       refine isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_comp_inr_iff.1 ?_);
       refine isLocalDiffeomorphAt_comp_inr_iff.1 ?_] <;>
      repeat first
        | exact (Diffeomorph.refl _ _ _).isLocalDiffeomorph _
        | refine isLocalDiffeomorphAt_inl_comp_iff.2 ?_
        | refine isLocalDiffeomorphAt_inr_comp_iff.2 ?_
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · refine (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨(Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩, ?_⟩
    · exact Manifold.Orientation.preserves_inl _ _
    · exact (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
        (Manifold.Orientation.preserves_inr _ _)
    · exact (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
        (Manifold.Orientation.preserves_inl _ _)
  · rintro ⟨t, x | x⟩ - <;> rfl
  · rintro ⟨t, x | x⟩ - <;> rfl
  · rintro ⟨t, x⟩ -
    rcases h : cylinderSumDiffeomorph M M' x with y | y <;>
      simp [sum, addClosed, h, f, Manifold.sumCollar] <;> rfl
  · rintro ⟨t, x⟩ -
    rcases h : cylinderSumDiffeomorph N N' x with y | y <;>
      simp [sum, addClosed, h, f, Manifold.sumCollar] <;> rfl

end

section

variable {S : BordismB M N} [IsEmpty M.carrier] [IsEmpty N.carrier] [IsEmpty S.carrier]
  (C : Type) [TopologicalSpace C] [T2Space C]
  [CompactSpace C] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) C]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ C]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) C)

/-- The composite with a closed manifold as an endomorphism of a bordism without points adds
that manifold. -/
theorem Class.vcomp_mk_addClosed (V : TwoBordism S S) :
    (Class.mk V).vcomp (Class.mk ((TwoBordism.cylinder S).addClosed C o)) =
      Class.mk (V.addClosed C o) := by
  have : IsEmpty (TwoBordism.cylinder S).carrier := ⟨fun z => IsEmpty.false z.2⟩
  refine (Class.IsVComp.eq_vcomp ⟨V, _, _, Sum.inl, Sum.elim isEmptyElim Sum.inr, rfl, rfl, rfl,
    ?_, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
    fun u => u, fun u => u, 1, one_pos, fun _ _ x => isEmptyElim x, fun _ _ y =>
      isEmptyElim y⟩).symm
  refine ⟨⟨continuous_inl, continuous_sum_dom.2 ⟨continuous_of_const fun a => isEmptyElim a,
    continuous_inr⟩⟩, ⟨Sum.inl_injective, ?_⟩, ⟨eq_univ_of_forall ?_, ?_⟩, fun a _ => ?_,
    ?_, fun y => isEmptyElim y, isFaceCollar_of_isEmpty _, isFaceCollar_of_isEmpty _⟩
  · rintro (a | a) (b | b) h
    all_goals first | exact isEmptyElim a | exact isEmptyElim b |
      exact congrArg Sum.inr (Sum.inr_injective h)
  · rintro (a | a)
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨.inr a, rfl⟩]
  · rintro a (b | b)
    · exact isEmptyElim b
    · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun ⟨y, _⟩ => isEmptyElim y⟩
  · exact ⟨isLocalDiffeomorphAt_inl_comp_iff.2
      ((Diffeomorph.refl _ _ _).isLocalDiffeomorph a), Manifold.Orientation.preserves_inl _ _ a⟩
  · rintro (b | b) -
    · exact isEmptyElim b
    · refine ⟨isLocalDiffeomorphAt_comp_inr_iff.1 (isLocalDiffeomorphAt_inr_comp_iff.2
        ((Diffeomorph.refl _ _ _).isLocalDiffeomorph b)), ?_⟩
      exact ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2
        ⟨fun a => isEmptyElim a, Manifold.Orientation.preserves_inr _ _⟩) (Sum.inr b)

end

end BordismB.TwoBordism

namespace BordismPresentation.Signature

open CategoryTheory Bicategory BordismB BordismPresentation.Model
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- A class of connected bordisms. -/
def IsConnectedClass {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (c : TwoBordism.Class S T) : Prop :=
  ∃ V : TwoBordism S T, TwoBordism.Class.mk V = c ∧ ConnectedSpace V.carrier

/-- The disjoint union of a split bordism with a bordism without points is that of its reached
part with the latter followed by the closed components. -/
theorem IsReachedSplit.exists_sum_eq {m : ℕ} {M N M' N' : ClosedOrientedManifold m}
    {S T : BordismB M N} {E : BordismB M' N'} [IsEmpty M'.carrier] [IsEmpty N'.carrier]
    [IsEmpty E.carrier] {Y : TwoBordism S T} (hY : IsReachedSplit Y) :
    ∃ (W : TwoBordism S T) (l : List (TwoBordism.Class E E)), IsReached W ∧
      (∀ c ∈ l, IsConnectedClass c) ∧
      ∀ v : TwoBordism.Class E E, (TwoBordism.Class.mk Y).sum v =
        (TwoBordism.Class.mk W).sum (l.foldr (fun c w => w.vcomp c) v) := by
  induction hY with
  | @reached W hW => exact ⟨W, [], hW, by simp, fun _ => rfl⟩
  | @add Y' C _ _ _ _ _ _ _ o _ ih =>
    obtain ⟨W, l, hW, hl, hsum⟩ := ih
    have : IsEmpty (TwoBordism.cylinder E).carrier := ⟨fun z => IsEmpty.false z.2⟩
    refine ⟨W, l ++ [TwoBordism.Class.mk ((TwoBordism.cylinder E).addClosed C o)], hW, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hl c hc
      refine ⟨_, (List.mem_singleton.1 hc).symm, ?_⟩
      exact (show Surjective (Sum.inr : C → (TwoBordism.cylinder E).carrier ⊕ C) from fun
        | .inl z => isEmptyElim z
        | .inr z => ⟨z, rfl⟩).connectedSpace continuous_inr
    · intro v
      obtain ⟨V, rfl⟩ := TwoBordism.Class.exists_rep v
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil,
        TwoBordism.Class.vcomp_mk_addClosed, ← hsum, TwoBordism.Class.sum_mk,
        TwoBordism.Class.sum_mk]
      exact Quotient.sound (TwoBordism.equiv_addClosed_sum C o Y' V)

variable {I : BuildInput} (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree)

include hI in
/-- **The split form.**  Tensored with the identity of the unit, every paragraph has the value of a
paragraph of reached class tensored with a composite of endomorphisms of the unit of connected
closed class, in which pieces of one class are one paragraph. -/
theorem exists_split_paragraph
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g) :
    ∃ (q₀ : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g) (k : ℕ)
      (r : Fin k → Paragraph anomalyFreeModularPresentation.{0}.gen₂
        (unitSentence anomalyFreeModularPresentation.{0})
        (unitSentence anomalyFreeModularPresentation.{0})),
      (modelOfData.{1, 1, 1, 0} I.data hA).paragraph
          (p.tensor (.idCell (unitSentence anomalyFreeModularPresentation.{0}))) =
        (modelOfData.{1, 1, 1, 0} I.data hA).paragraph
          (q₀.tensor (closedProduct (List.ofFn r))) ∧
      (∃ W, TwoBordism.Class.mk W =
          (modelOfData.{1, 1, 1, 0} I.data hA).paragraph q₀ ∧ IsReached W) ∧
      (∀ i, IsConnectedClass
        ((modelOfData.{1, 1, 1, 0} I.data hA).paragraph (r i))) ∧
      ∀ i j, (modelOfData.{1, 1, 1, 0} I.data hA).paragraph (r i) =
        (modelOfData.{1, 1, 1, 0} I.data hA).paragraph (r j) → r i = r j := by
  set φ := modelOfData.{1, 1, 1, 0} I.data hA
  have full := fun {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    (f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b) x =>
    Generation.exists_paragraph_eq_builtModel hI hA f g x
  let E := φ.sentence (unitSentence anomalyFreeModularPresentation.{0})
  have hE : IsEmpty (BordismB.carrier E) := Oriented.CobBicat.isEmpty_id_emptyObj 1
  have hM : IsEmpty (φ.word (.unit : FreeMonoidalCategory
      anomalyFreeModularPresentation.{0}.gen₀)).as.carrier := ⟨fun x => x.elim⟩
  obtain ⟨X, hX⟩ := TwoBordism.Class.exists_rep (φ.paragraph p)
  obtain ⟨Y, hY, hXY⟩ := exists_isReachedSplit_equiv X
  obtain ⟨W, l, hW, hl, hsum⟩ := hY.exists_sum_eq (E := E)
  choose q₀ hq₀ using full f g (TwoBordism.Class.mk W)
  choose q hq using fun c => full (unitSentence _) (unitSentence _) c
  refine ⟨q₀, l.length, fun i => q (l.get i), ?_, ⟨W, hq₀.symm, hW⟩,
    fun i => ?_, fun i j h => ?_⟩
  · have hv : φ.paragraph (closedProduct (List.ofFn fun i => q (l.get i))) =
        l.foldr (fun c w => w.vcomp c) (TwoBordism.Class.id E) :=
      (paragraph_closedProduct φ _).trans <| (congrArg (List.prod (α := End E)) <|
        (List.map_ofFn ..).trans <|
        (congrArg List.ofFn (funext fun i => hq _)).trans (List.ofFn_get l)).trans rfl
    exact (congrArg (fun x => TwoBordism.Class.sum x (TwoBordism.Class.id E))
        (hX.symm.trans (Quotient.sound hXY))).trans
      ((hsum _).trans (congrArg₂ TwoBordism.Class.sum hq₀.symm hv.symm))
  · exact (congrArg IsConnectedClass (hq _)).mpr (hl _ (l.get_mem i))
  · exact congrArg q ((hq _).symm.trans (h.trans (hq _)))

end BordismPresentation.Signature
