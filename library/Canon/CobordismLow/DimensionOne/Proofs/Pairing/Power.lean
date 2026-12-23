import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.PairingClass
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Powers of targets, and targets as symmetric monoidal Segal spaces

Maps into the power of a diagram by a simplicial set form the power of the space of maps, so
powers of targets are targets.  Restriction into a target along any local map is a weak equivalence,
so a target satisfies the Segal conditions in both of its directions.

## Main results

* `CobordismLow.DimensionOne.IsTarget.power`: powers of targets are targets.
* `CobordismLow.DimensionOne.IsTarget.isWeakEquivalence_precomp`: local maps restrict to weak
  equivalences of maps into a target.
* `CobordismLow.DimensionOne.IsTarget.isHomotopyPullback_precomp`: pushouts followed by local
  monomorphisms restrict to homotopy pullbacks.
* `CobordismLow.DimensionOne.IsTarget.isSymmetricMonoidal`: targets are symmetric monoidal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G X Y : Diagram}

namespace IsTarget

variable (hG : IsTarget G)

include hG

/-- A power of a target is a target. -/
theorem power (K : SSet.{0}) : IsTarget (G ⋙ ihom K) where
  fibrant := isInjectivelyFibrant_power K hG.fibrant
  rlp {X Y} α _ h := by
    refine ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff (Arrow.isoMk
      (powerMapIso G K Y) (powerMapIso G K X) (precomp_powerMapIso G K α).symm)).2 ?_
    intro A B i hi
    have : Mono i := hi
    have : Mono (K ◁ i) := ⟨fun g g' e ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using e =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono i).1 (by simpa using e =≫ CartesianMonoidalCategory.snd _ _))⟩
    exact ((ihom.adjunction K).hasLiftingProperty_iff i (mapSpace.precomp α G)).1
      (hG.rlp α h (K ◁ i) (MorphismProperty.monomorphisms.infer_property _))

/-- Restriction into a target along a local monomorphism is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_mono (α : X ⟶ Y) [Mono α] (h : IsLocal α) :
    Canon.IsWeakEquivalence (mapSpace.precomp α G) :=
  .of_rlp (hG.rlp α h)

/-- Restriction into a target along a local map is a weak equivalence. -/
theorem isWeakEquivalence_precomp (α : X ⟶ Y) (h : IsLocal α) :
    Canon.IsWeakEquivalence (mapSpace.precomp α G) := by
  let a : SimplexCategoryᵒᵖ := op ⦋0⦌
  let β := (Functor.const SimplexCategoryᵒᵖ).map α
  let s := (DiagonalCylinder.source β).app a
  let j := (pushout.inr (DiagonalCylinder.startMap _) β).app a
  let r := (DiagonalCylinder.retract β).app a
  have hsr : s ≫ r = α := NatTrans.congr_app (DiagonalCylinder.source_retract β) a
  have hjr : j ≫ r = 𝟙 Y :=
    NatTrans.congr_app (pushout.inr_desc _ _ _ : pushout.inr _ _ ≫ DiagonalCylinder.retract β = _) a
  have hj : IsLocal j :=
    (DiagonalCylinder.isLocal_start X).of_isPushout (DiagonalCylinder.isPushout_app β a).flip
  have hr : IsLocal r := hj.of_comp_left (hjr.symm ▸ isLocal_of_isIso (𝟙 Y))
  have hs : IsLocal s := hr.of_comp_right (hsr.symm ▸ h)
  have hrw : Canon.IsWeakEquivalence (mapSpace.precomp r G) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (hG.isWeakEquivalence_precomp_of_mono j hj)).1 ?_
    refine (congrArg Canon.IsWeakEquivalence (?_ : mapSpace.precomp r G ≫ mapSpace.precomp j G =
      𝟙 (mapSpace Y G))).mpr (Canon.IsWeakEquivalence.id _)
    exact (Canon.mapSpace.precomp_comp j r G).symm.trans
      ((congrArg (fun t ↦ mapSpace.precomp t G) hjr).trans (Canon.mapSpace.precomp_id Y G))
  rw [← hsr, Canon.mapSpace.precomp_comp]
  exact hrw.comp (hG.isWeakEquivalence_precomp_of_mono s hs)

/-- The levels of a target are Kan complexes. -/
theorem kanComplex_obj (d : Index) : SSet.KanComplex (G.obj d) :=
  have := hG.kanComplex (corep d)
  isFibrant_of_fibration (evalLevel G d).inv

/-- A pushout square along a monomorphism, followed by a local monomorphism, restricts to a
homotopy pullback square of the spaces of maps into a target. -/
theorem isHomotopyPullback_precomp {A B C P : Diagram} {i : A ⟶ B} {j : A ⟶ C} {iB : B ⟶ P}
    {iC : C ⟶ P} (sq : IsPushout i j iB iC) [Mono j] (e : P ⟶ Y) [Mono e] (he : IsLocal e) :
    IsHomotopyPullback (mapSpace.precomp (iC ≫ e) G) (mapSpace.precomp (iB ≫ e) G)
      (mapSpace.precomp j G) (mapSpace.precomp i G) := by
  have := hG.fibration_precomp j
  have hk := hG.kanComplex
  have := hk A
  have := hk B
  have := hk C
  have pb := (Canon.mapSpace.isPullback_precomp sq G).flip
  have w : mapSpace.precomp (iC ≫ e) G ≫ mapSpace.precomp j G =
      mapSpace.precomp (iB ≫ e) G ≫ mapSpace.precomp i G := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ← Category.assoc,
      ← Category.assoc, sq.w]
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w ((Bridge.isWeakEquivalence_iff _).1 ?_)
  have := Bridge.isIso_fibreProductComparison (mapSpace.precomp j G) (mapSpace.precomp i G)
  have hl : Canon.IsWeakEquivalence (hoPullback.lift pb.w) := by
    rw [← Bridge.lift_fibreProductComparison _ _ pb.w]
    exact (Canon.isWeakEquivalence_pullback_lift _ _ pb).comp (Canon.IsWeakEquivalence.of_isIso _)
  have hlift : hoPullback.lift w = mapSpace.precomp e G ≫ hoPullback.lift pb.w := by
    apply hoPullback.hom_ext <;>
      simp only [Category.assoc, hoPullback.lift_fst, hoPullback.lift_snd, hoPullback.lift_path,
        Canon.mapSpace.precomp_comp]
  exact hlift ▸ (hG.isWeakEquivalence_precomp_of_mono e he).comp hl

/-- The levels of a target at a number of labels form a Segal space. -/
theorem isSegalSpace_levels (r : ℕ) : IsSegalSpace (constIndex.op ⋙ atLabels G r) := by
  refine ⟨fun n ↦ hG.kanComplex_obj _, fun m n ↦ ?_⟩
  let id' := Function.Embedding.refl (Fin r)
  let vA : Fin (m + 1) ↪o Fin (m + n + 1) := Fin.castLEOrderEmb (by omega)
  let vB := lastVertices m n
  let i₀ : Fin (0 + 1) ↪o Fin (m + 1) :=
    OrderEmbedding.ofStrictMono (fun _ ↦ Fin.last m) fun a b h ↦
      absurd (Fin.ext (by omega) : a = b) h.ne
  let i₁ : Fin (0 + 1) ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono (fun _ ↦ 0) fun a b h ↦ absurd (Fin.ext (by omega) : a = b) h.ne
  let gA := SimplexCategory.subinterval (n := m + n) 0 m (by omega)
  let gB := SimplexCategory.subinterval (n := m + n) m n le_rfl
  let cA := SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)
  let cB := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  have hW {q : ℕ} (v : Fin (q + 1) ↪o Fin (m + n + 1))
      (hv : (∀ i, (v i).val ≤ m) ∨ ∀ i, m ≤ (v i).val) :
      ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (z : ((corep (Index.mk r q)).obj d).obj l),
        (part (twoIntervals r m n)).Mem (((faceMap v id').app d).app l z) := fun {d l} z ↦ by
    refine (congrArg (· ∈ twoIntervals r m n) (face_faceHom_comp (d := d) v id' z)).mpr ?_
    refine hv.imp (fun h a ha ↦ ?_) fun h a ha ↦ ?_ <;>
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact h b
  let jA := Sub.lift (faceMap vA id') _ (hW vA (Or.inl fun i ↦ Fin.is_le i))
  let jB := Sub.lift (faceMap vB id') _ (hW vB (Or.inr fun i ↦ Nat.le_add_left m i.val))
  have : Mono (faceMap i₀ id') := by
    have : ∀ d l, Mono (((faceMap i₀ id').app d).app l) := fun d l ↦
      (mono_iff_injective _).2 fun _ _ e ↦ faceHom_comp_injective (d := d) i₀ id' e
    have : ∀ d, Mono ((faceMap i₀ id').app d) := fun d ↦ NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have eA : faceHom vA id' = vertexIndex r gA := faceHom_refl vA gA fun _ ↦ rfl
  have eB : faceHom vB id' = vertexIndex r gB := faceHom_refl vB gB fun _ ↦ rfl
  have e₀ : faceHom i₀ id' = vertexIndex r cA := faceHom_refl i₀ cA fun _ ↦ rfl
  have e₁ : faceHom i₁ id' = vertexIndex r cB := faceHom_refl i₁ cB fun _ ↦ rfl
  have hcomm : faceHom vA id' ≫ faceHom i₀ id' = faceHom vB id' ≫ faceHom i₁ id' := by
    rw [eA, eB, e₀, e₁, vertexIndex_comp, vertexIndex_comp]
    exact congrArg (vertexIndex r) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Fin.ext (Nat.zero_add m).symm)))
  have sq : IsPushout (faceMap i₁ id') (faceMap i₀ id') jB jA := by
    refine Sub.isPushout_of_app ((cancel_mono (part (twoIntervals r m n)).ι).1 ?_) fun d l ↦ ?_
    · change corepMap _ ≫ corepMap _ = corepMap _ ≫ corepMap _
      rw [corepMap_comp, corepMap_comp, hcomm]
    have : Mono ((jB.app d).app l) := (mono_iff_injective _).2 fun _ _ e ↦
      faceHom_comp_injective (d := d) vB id' (congrArg Subtype.val e)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun y y' _ _ e ↦
      faceHom_comp_injective (d := d) vA id' (congrArg Subtype.val e)
    · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x x' e ↦
        faceHom_comp_injective (d := d) i₁ id' e.1, fun b a e ↦ ?_⟩
      · ext z
        refine Subtype.ext ?_
        change faceHom vB id' ≫ faceHom i₁ id' ≫ z = faceHom vA id' ≫ faceHom i₀ id' ≫ z
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (z : Index.mk r 0 ⟶ d)) hcomm.symm).trans (Category.assoc _ _ _))
      · have e' : faceHom vB id' ≫ b = faceHom vA id' ≫ a := congrArg Subtype.val e
        have hf : (face (d := d) a).1.map vA.toEmbedding = (face (d := d) b).1.map vB.toEmbedding :=
          (congrArg Prod.fst (face_faceHom_comp (d := d) vA id' a)).symm.trans
            ((congrArg (fun f ↦ (face (d := d) f).1) e'.symm).trans
              (congrArg Prod.fst (face_faceHom_comp (d := d) vB id' b)))
        obtain ⟨z, hz⟩ := exists_faceHom_comp (d := d) i₀ id' (f := a) ⟨fun i hi ↦
          Finset.mem_map.2 ⟨0, Finset.mem_univ _, Fin.ext (le_antisymm
            (mem_map_lastVertices.1 (Finset.map_subset_map.2 (Finset.subset_univ _)
              (hf ▸ Finset.mem_map_of_mem _ hi))) (Fin.is_le i))⟩,
          fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
        refine ⟨z, faceHom_comp_injective (d := d) vB id' ?_, hz⟩
        change faceHom vB id' ≫ faceHom i₁ id' ≫ z = faceHom vB id' ≫ b
        rw [e', ← Category.assoc, ← hcomm, Category.assoc]
        exact congrArg (faceHom vA id' ≫ ·) hz
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      rcases z.2 with h | h
      · obtain ⟨y, hy⟩ := exists_faceHom_comp (d := d) vA id' (f := z.1) ⟨fun a ha ↦
          Finset.mem_map.2 ⟨⟨a.val, Nat.lt_succ_of_le (h a ha)⟩, Finset.mem_univ _, rfl⟩,
          fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
        exact Or.inr ⟨y, Subtype.ext hy⟩
      · obtain ⟨y, hy⟩ := exists_faceHom_comp (d := d) vB id' (f := z.1)
          ⟨fun a ha ↦ mem_map_lastVertices.2 (h a ha),
            fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
        exact Or.inl ⟨y, Subtype.ext hy⟩
  let e := (part (twoIntervals r m n)).ι
  have w : mapSpace.precomp (jA ≫ e) G ≫ mapSpace.precomp (faceMap i₀ id') G =
      mapSpace.precomp (jB ≫ e) G ≫ mapSpace.precomp (faceMap i₁ id') G := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ← Category.assoc,
      ← Category.assoc, sq.w]
  have h := hG.isHomotopyPullback_precomp sq e (isLocal_twoIntervals r m n)
  have hev (d : Index) : HigherCat.IsWeakEquivalence (evalLevel G d).hom :=
    isWeakEquivalence_of_isIso _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hev _) (hev _) (hev _) (hev _)
    ?_ ?_ ?_ ?_ w ?_).1 h
  · rw [show jA ≫ e = corepMap (vertexIndex r gA) from congrArg corepMap eA]
    exact precomp_evalLevel G _
  · rw [show jB ≫ e = corepMap (vertexIndex r gB) from congrArg corepMap eB]
    exact precomp_evalLevel G _
  · rw [show faceMap i₀ id' = corepMap (vertexIndex r cA) from congrArg corepMap e₀]
    exact precomp_evalLevel G _
  · rw [show faceMap i₁ id' = corepMap (vertexIndex r cB) from congrArg corepMap e₁]
    exact precomp_evalLevel G _
  · refine ((atLabels G r).map_comp _ _).symm.trans (Eq.trans ?_ ((atLabels G r).map_comp _ _))
    exact congrArg (atLabels G r).map (Quiver.Hom.unop_inj (funext fun _ ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ Fin.ext (Nat.zero_add m).symm))))

/-- A target is a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal : IsSymmetricMonoidal (Functor.curry.obj G) := by
  refine ⟨fun m ↦ ⟨fun i k ↦ ?_, fun i k j ↦ ?_⟩, fun m k ↦ ?_⟩
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op (NatIso.pi'
      (Fin.cases (Iso.refl _) fun j ↦ j.elim0) : sliceFunctor 0 k ≅ constIndex))
        (atLabels G m)) (hG.isSegalSpace_levels m)
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have : IsIso ((freezeFunctor 0 k).map (toZero j)) := by
      rw [show (freezeFunctor 0 k).map (toZero j) = eqToHom (funext fun x ↦ by
        obtain rfl := Fin.fin_one_eq_zero x
        rfl) from funext fun x ↦ by
          obtain rfl := Fin.fin_one_eq_zero x
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
              Subsingleton.elim (α := Fin 1) _ _))]
      infer_instance
    exact isWeakEquivalence_of_isIso ((atLabels G m).map ((freezeFunctor 0 k).map (toZero j)).op)
  · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = (Index.mk m k₀).2 :=
      ⟨(k.unop 0).len, congrArg op (funext fun x ↦ by obtain rfl := Fin.fin_one_eq_zero x; rfl)⟩
    let F := sigmaDesc fun β : Fin m ↦ corepMap (segalIndex m k₀ β)
    let κ := Pi.lift fun β : Fin m ↦
      mapSpace.precomp (sigmaι (X := fun _ : Fin m ↦ corep (Index.mk 1 k₀)) β) G
    have : IsIso κ := isIso_mapSpace_sigma _ G
    have h : Canon.IsWeakEquivalence ((evalLevel G (Index.mk m k₀)).inv ≫ mapSpace.precomp F G ≫ κ ≫
        Limits.Pi.map fun _ ↦ (evalLevel G (Index.mk 1 k₀)).hom) :=
      (Canon.IsWeakEquivalence.of_isIso _).comp
        ((hG.isWeakEquivalence_precomp F (isLocal_sigmaDesc_segal m fun _ ↦ ⦋k₀⦌)).comp
          ((Canon.IsWeakEquivalence.of_isIso κ).comp
            (Canon.isWeakEquivalence_piMap _ fun _ ↦ Canon.IsWeakEquivalence.of_isIso _)))
    refine (Bridge.isWeakEquivalence_iff _).1 ((congrArg Canon.IsWeakEquivalence ?_).mp h)
    refine Pi.hom_ext _ _ fun β ↦ ?_
    simp only [κ, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
    exact (precomp_evalLevel G (segalIndex m k₀ β)).trans (congrArg (_ ≫ ·)
      (Pi.lift_π (fun β : Fin m ↦ ((Functor.curry.obj G).map
        (SegalGamma.segalMorphism m β)).app (Index.mk m k₀).2) β).symm)

end IsTarget

end CobordismLow.DimensionOne
