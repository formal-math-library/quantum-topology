/-
The diagram of an increasing sequence of open sets of a manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.AlgebraExists
import Canon.Lemmas.Topology.Conical.ParacompactOpens

/-!
# Increasing sequences of open submanifolds

An increasing sequence of open sets of a `B`-manifold gives, with the restricted structures and
the inclusions, a sequence of objects over it with these images, related by embeddings.

## Main results

* `BManifold.exists_exhaustionDiagram`
* `BManifold.IsContinuous.exists_isColimitCocone`: continuous functors along such a sequence
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set
open Topology.SnglrFam (SendsPoint HomSimplex)

noncomputable section

namespace BManifold

/-- The stages of a sequence, as a category with small sets of morphisms. -/
private def Stage : Type 1 :=
  ULift.{1} ℕ

private instance : Category.{0} Stage :=
  uliftCategory ℕ

/-- The stages of a sequence as those of the nerve of the lifted natural numbers. -/
private def toStage : ULift.{1} ℕ ⥤ Stage where
  obj k := (ULift.up k.down : ULift.{1} ℕ)
  map {k l} a := homOfLE (X := ℕ) (show k.down ≤ l.down from leOfHom (X := ULift.{1} ℕ) a)

/-- The map of nerves of `toStage`. -/
private def stageNerve : nerve (ULift.{1} ℕ) ⟶ nerve Stage where
  app _ := ↾fun σ => σ ⋙ toStage
  naturality _ _ _ := rfl

section

variable {X : SnglrInfty} {V : ℕ → Set X.space.carrier} (hV : ∀ j, IsOpen (V j))
include hV

/-- A member of a sequence of open sets as an open submanifold. -/
private def stagePiece (j : ℕ) : SnglrInfty :=
  haveI := X.space.paracompactSpace_opens ⟨V j, hV j⟩
  X.space.openSubspace (hV j)

/-- The inclusion of a member in the manifold. -/
private def stageIncl (j : ℕ) : stagePiece hV j ⟶ X :=
  haveI := X.space.paracompactSpace_opens ⟨V j, hV j⟩
  ⟨fun z => (Subtype.val z.2 : X.space.carrier),
    isOpenEmbeddingFamily_of_charts (X := (stagePiece hV j).space) (Y := X.space) (Fin 0 → ℝ)
      ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
      (hV j).isOpenEmbedding_subtypeVal (fun _ _ h => h) fun x => by
        obtain ⟨φ, hφ, hx, -, hX⟩ := X.space.exists_chart_openSubspace
          (hV j) x (N := Set.univ) isOpen_univ trivial
        exact ⟨φ, hφ, hx, hX⟩⟩

variable (hm : Monotone V)
include hm

/-- The inclusion of a member in a later one. -/
private def stageMap {i j : ℕ} (h : i ≤ j) : stagePiece hV i ⟶ stagePiece hV j :=
  haveI := X.space.paracompactSpace_opens ⟨V i, hV i⟩
  haveI := X.space.paracompactSpace_opens ⟨V j, hV j⟩
  ⟨fun z => (Set.inclusion (hm h) z.2 : V j),
    isOpenEmbeddingFamily_of_charts (X := (stagePiece hV i).space) (Y := (stagePiece hV j).space)
      (Fin 0 → ℝ) ⟨⟨Set.inclusion (hm h), continuous_inclusion _⟩, ContinuousMap.id _, fun _ => rfl⟩
      rfl (IsOpenEmbedding.of_comp _ (hV j).isOpenEmbedding_subtypeVal
        (hV i).isOpenEmbedding_subtypeVal) (fun _ _ h => h) fun x => by
        obtain ⟨φ, hφ, hx, -, hX⟩ := X.space.exists_chart_openSubspace
          (hV i) x (N := Set.univ) isOpen_univ trivial
        exact ⟨φ, hφ, hx, X.space.mem_charts_openSubspace (hV j) hX⟩⟩

/-- The members as one-member families with the inclusions. -/
private def stageFamilies : Stage ⥤ SnglrFam where
  obj k := SnglrFam.single (stagePiece hV k.down)
  map {k l} a := ChainFactorization.oneMemberHom (stageMap hV hm (leOfHom (X := ℕ) a))
  map_id k := SnglrFam.HomSimplex.ext' rfl fun i j h h' => by
    obtain rfl : i = j := Option.some_injective _ h'
    exact Subtype.ext (funext fun z => rfl)
  map_comp {k l m} a b := SnglrFam.HomSimplex.ext' rfl fun i p h h' => by
    obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (SnglrFam.compMap_eq
      (ChainFactorization.oneMemberHom (stageMap hV hm (leOfHom (X := ℕ) a)))
      (ChainFactorization.oneMemberHom (stageMap hV hm (leOfHom (X := ℕ) b)))
      (i := (0 : Fin 1)) (j := (0 : Fin 1)) (l := (0 : Fin 1)) h' rfl rfl).symm
    exact Subtype.ext (funext fun z => rfl)

end

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- An increasing sequence of open sets of a `B`-manifold gives a sequence of objects over it with
these images, by embeddings. -/
theorem exists_exhaustionDiagram [IsManifoldProperty P] (V : ℕ → Set (memberSpace N).space.carrier)
    (hV : ∀ j, IsOpen (V j)) (hm : Monotone V) :
    ∃ d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm N),
      (∀ k, overRange N (d.app _ (nerveEquiv.symm (ULift.up k))) =
        Sigma.mk (onlyMember N) '' V k) ∧
      IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫
        (underlying (mfldTensor.proj B P)).ι) := by
  let leg : stageFamilies hV hm ⟶ (Functor.const Stage).obj (familyOf N.1) :=
    { app := fun k => toMemberHom N (stageIncl hV k.down)
      naturality := fun U U' a => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine SnglrFam.HomSimplex.ext' rfl fun i l h h' => ?_
        obtain rfl := eq_onlyMember N l
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine (SnglrFam.compMap_eq ((stageFamilies hV hm).map a)
          (toMemberHom N (stageIncl hV U'.down))
          (i := (0 : Fin 1)) (j := (0 : Fin 1)) h rfl rfl).trans ?_
        exact Subtype.ext (funext fun z => rfl) }
  obtain ⟨d, -, hd, hs⟩ := exists_overDiagram N leg (ULift.up 0 : ULift.{1} ℕ) (fun _ => rfl)
    fun U i => exists_index_toMemberHom N _ i
  obtain ⟨s, hs⟩ := hs
  refine ⟨stageNerve ≫ d, fun k => ?_, (stageNerve ▷ Δ[1]) ≫ s, ?_⟩
  · have e : stageNerve.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up.{1} k) :
          ComposableArrows (ULift.{1} ℕ) 0) =
        (nerveEquiv.symm ((ULift.up k : ULift.{1} ℕ) : Stage) : ComposableArrows Stage 0) :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
        Subsingleton.helim (congrArg₂ Quiver.Hom rfl rfl) _ _
    show overRange N (d.app _ (stageNerve.app _ _)) = _
    rw [e]
    refine (hd ((ULift.up k : ULift.{1} ℕ) : Stage)).trans ?_
    ext p
    obtain ⟨x, rfl⟩ := exists_eq_point N p
    refine (exists_sendsPoint_toMemberHom_iff N (stageIncl hV k) x).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, z.2, rfl⟩
    · obtain ⟨y, hy, hyx⟩ := h
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hyx).2
      exact ⟨⟨y, hy⟩, rfl⟩
  · have h := congrArg (fun t => (stageNerve ▷ Δ[1]) ≫ t) hs
    simp only [← Category.assoc] at h ⊢
    rw [comp_whiskerRight]
    exact h

/-- A continuous functor sends every increasing sequence of open submanifolds that cover a
`B`-manifold to a sequence whose colimit is its value on the manifold. -/
theorem IsContinuous.exists_isColimitCocone [IsManifoldProperty P] {C : SSet.{1}}
    {q : C ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ C} (hF : IsContinuous B q F)
    {V : ℕ → Set (memberSpace N).space.carrier} (hV : ∀ j, IsOpen (V j)) (hm : Monotone V)
    (hc : ⋃ j, V j = Set.univ) :
    ∃ (d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm N))
      (h : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}))
      (x : (underlying q : SSet.{1}) _⦋0⦌),
      (∀ k, overRange N (d.app _ (nerveEquiv.symm (ULift.up k))) =
        Sigma.mk (onlyMember N) '' V k) ∧
      h ≫ (underlying q).ι = (d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫
        (underlying (mfldTensor.proj B P)).ι ≫ F ∧
      x.1 = F.app _ N.1 ∧ IsColimitCocone h x := by
  obtain ⟨d, hd, he⟩ := exists_exhaustionDiagram N V hV hm
  obtain ⟨h, x, hh⟩ := hF N d (fun j k hjk => by
    simpa only [hd] using Set.image_mono (hm hjk)) (by
    simp only [hd, ← Set.image_iUnion, hc]
    exact Set.eq_univ_of_forall fun p => by
      obtain ⟨y, rfl⟩ := exists_eq_point N p
      exact ⟨y, trivial, rfl⟩) he
  exact ⟨d, h, x, hd, hh⟩

end BManifold

end
