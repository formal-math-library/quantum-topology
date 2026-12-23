import Canon.Bridge.Proofs.InfinityCat.BarContraction.Squares
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence

/-!
# The bar construction with a regular module as a shifted module

For a monoidal functor `f : A ⟶ B` an object `(b, a₁, …, aₙ, a)` of the bar construction of `B`
and of `A` acting on itself is an object `(b, a₁, …, aₙ, a)` over `[n + 1]` of `B`, as right
tensored over `A`: the objects of the bar construction with a square on their images are
trivially fibred over both.

## Main definitions

* `InfinityCat.exteriorSquares.topSide`: the side of a square through its whole family.
* `InfinityCat.functorBar.shift`: the shifted object of an object with a square.

## Main results

* `InfinityCat.functorBar.rlp_shift`: the shift is a trivial fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace exteriorSquares

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} (hE : IsCoCartesianFibration qE)
include hE

/-- The sides through the whole family of squares are right marked arrows. -/
theorem range_topSide_le : Subcomplex.range ((rightSelfTensored (selfTensored.toBase qE)).ι ≫
    (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE)) ≤ rightSelfTensored qE := by
  refine rightSelfTensored.range_le _ ?_ fun y => ?_
  · simp only [Category.assoc, reassoc_of% (map_arrowEnd (selfTensored.source qE) 1),
      ← Functor.map_comp, selfTensored.source_comp]
    rw [Functor.map_comp, reassoc_of% rightSelfTensored.ι_map]
    refine (congrArg (rightSelfTensored.toBase (selfTensored.toBase qE) ≫ ·)
      NDelta.markedFirstArrow_map_addMarked).trans ?_
    simp only [rightSelfTensored.toBase, rightSelfTensored.toOperad, Category.assoc]
  · simp only [NatTrans.comp_app_apply, ihomEdge_map_app]
    exact selfTensored.isCoCartesianEdge_source hE (rightSelfTensored.isCoCartesianEdge_vertex y)

/-- The side of a square through its whole family, which forgets its first entry. -/
noncomputable def topSide :
    (rightSelfTensored (selfTensored.toBase qE) : SSet.{u}) ⟶ rightSelfTensored qE :=
  Subcomplex.lift _ (range_topSide_le hE)

/-- The side through the whole family, as an edge. -/
theorem topSide_ι : topSide hE ≫ (rightSelfTensored qE).ι =
    (rightSelfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.source qE) :=
  Subcomplex.lift_ι _ _

/-- The side through the whole family ends at the source of the side without the first entry. -/
theorem topSide_toOperad : topSide hE ≫ rightSelfTensored.toOperad qE =
    rightSelfTensored.toOperad (selfTensored.toBase qE) ≫ selfTensored.source qE := by
  rw [rightSelfTensored.toOperad, reassoc_of% topSide_ι hE, map_arrowEnd,
    rightSelfTensored.toOperad, Category.assoc]

end exteriorSquares

namespace functorBar

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {β : functorBar qB p f (𝟙 A) ⟶ exteriorSquares.pairs qB}
  (hβ : β ≫ exteriorSquares.pairsToArrows qB = functorBar.sides qB p f (𝟙 A) (𝟙 B) f)

section
include hβ

/-- The first side of the images is the module. -/
theorem barPairs_fst : β ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ := by
  rw [← cancel_mono (rightSelfTensored qB).ι]
  have h := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hβ
  simp only [exteriorSquares.pairsToArrows, functorBar.sides, rightModuleOfFunctor.arrow,
    Category.assoc, lift_fst] at h
  erw [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id] at h
  simpa only [Category.assoc] using h

/-- The second side of the images is the image of the family. -/
theorem barPairs_snd : β ≫ pullback.snd _ _ ≫ (selfTensored qB).ι =
    pullback.snd _ _ ≫ pullback.snd _ _ ≫ (selfTensored p).ι ≫
      (ihom (Δ[1] : SSet.{u})).map f := by
  simpa only [exteriorSquares.pairsToArrows, functorBar.sides, leftModuleOfFunctor.arrow,
    Category.assoc, lift_snd] using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hβ

variable (hB : IsCoCartesianFibration qB) (hf : IsMonoidalFunctor p qB f)

omit hβ in
/-- The algebra part of a shifted object: the family with the marked entry. -/
noncomputable abbrev algebraShift : pullback β (exteriorSquares.toPairs hB) ⟶ A :=
  pullback.fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source p

/-- The algebra part and the side through the whole family agree in `B`. -/
theorem algebraShift_comp : algebraShift hB ≫ f = (pullback.snd β _ ≫
    exteriorSquares.topSide hB) ≫ rightSelfTensored.toOperad qB := by
  have h : β ≫ pullback.snd _ _ ≫ selfTensored.source qB =
      pullback.snd _ _ ≫ pullback.snd _ _ ≫ selfTensored.source p ≫ f := by
    rw [selfTensored.source, reassoc_of% barPairs_snd hβ, map_arrowEnd]
    simp only [selfTensored.source, Category.assoc]
  simp only [Category.assoc]
  rw [exteriorSquares.topSide_toOperad hB, ← exteriorSquares.toPairs_snd hB, Category.assoc,
    ← pullback.condition_assoc, h]

omit hβ in
/-- An object of the bar construction with a square lies over its base with the marked vertex
added. -/
theorem algebraShift_base : algebraShift hB ≫ p =
    (pullback.fst β (exteriorSquares.toPairs hB) ≫ barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))) ≫ NDelta.addMarked := by
  simp only [barToBase, Category.assoc, selfTensored.source_comp]
  refine congrArg (pullback.fst β _ ≫ ·) ?_
  rw [pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f), selfTensored.toBase]
  simp only [leftModuleOfFunctor.toAlgebra, Category.assoc]
  refine congrArg (pullback.snd _ _ ≫ ·) ?_
  rw [← pullback.condition_assoc (f := 𝟙 A), Category.id_comp]

/-- The object over `[n + 1]` of `B`, as right tensored over `A`, of an object with a square. -/
noncomputable def shift : pullback β (exteriorSquares.toPairs hB) ⟶
    pullback (rightModuleOfFunctor.toAlgebra qB f ≫ p) (nerveMap DeltaN.addMarked.{u}.op) :=
  pullback.lift (pullback.lift (algebraShift hB)
      (pullback.snd _ _ ≫ exteriorSquares.topSide hB) (algebraShift_comp hβ hB))
    (pullback.fst _ _ ≫ barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (by
      change _ ≫ pullback.fst _ _ ≫ p = _
      exact (pullback.lift_fst_assoc _ _ _ _).trans (algebraShift_base hB))

/-- The shift keeps the base. -/
theorem shift_snd : shift hβ hB ≫ pullback.snd _ _ = pullback.fst _ _ ≫
    barToBase p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra p (𝟙 A)) :=
  pullback.lift_snd _ _ _

/-- The algebra part of the shift. -/
theorem shift_fst_fst :
    shift hβ hB ≫ pullback.fst _ _ ≫ pullback.fst _ _ = algebraShift hB :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- The edge of the shift. -/
theorem shift_fst_snd :
    shift hβ hB ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ exteriorSquares.topSide hB :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

include hf in
/-- The whole family of a square lies over the base of its object of the bar construction. -/
theorem snd_toBase : pullback.snd β (exteriorSquares.toPairs hB) ≫
      rightSelfTensored.toBase (selfTensored.toBase qB) = shift hβ hB ≫ pullback.snd _ _ := by
  refine (congrArg (pullback.snd β _ ≫ ·) (exteriorSquares.toPairs_toBase hB).symm).trans ?_
  rw [shift_snd, ← pullback.condition_assoc]
  refine congrArg (pullback.fst β _ ≫ ·) ?_
  change β ≫ pullback.snd _ _ ≫ (selfTensored qB).ι ≫ arrowEnd B 1 ≫ qB = _
  rw [reassoc_of% barPairs_snd hβ, reassoc_of% (map_arrowEnd f 1), hf.1, barToBase,
    pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f)]
  refine congrArg (pullback.snd _ _ ≫ ·) ?_
  simp only [leftModuleOfFunctor.toAlgebra]
  exact ((pullback.condition_assoc (f := 𝟙 A) (g := selfTensored.toOperad p) p).trans
    (congrArg (pullback.snd _ _ ≫ ·) (Category.assoc _ _ _))).symm.trans
      (congrArg (pullback.fst _ _ ≫ ·) (Category.id_comp p))

include hf in
/-- **The shift is a trivial fibration.** -/
theorem rlp_shift (hp : IsCoCartesianFibration p) : trivialFibrations (shift hβ hB) := by
  intro K' K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let M := Subcomplex.range i
  let a' : (M : SSet.{u}) ⟶ pullback β (exteriorSquares.toPairs hB) :=
    inv (Subcomplex.toRange i) ≫ a
  have ha' : a' ≫ shift hβ hB = M.ι ≫ b := by
    rw [Category.assoc, sq.w, IsIso.inv_comp_eq, ← Category.assoc, Subfunctor.toRange_ι]
  suffices h : ∃ l, M.ι ≫ l = a' ∧ l ≫ shift hβ hB = b by
    obtain ⟨l, h₁, h₂⟩ := h
    exact ⟨⟨⟨l, by rw [← Subfunctor.toRange_ι i, Category.assoc, h₁, IsIso.hom_inv_id_assoc],
      h₂⟩⟩⟩
  let cA : K ⟶ A := b ≫ pullback.fst _ _ ≫ pullback.fst _ _
  let τ : K ⟶ (rightSelfTensored qB : SSet.{u}) := b ≫ pullback.fst _ _ ≫ pullback.snd _ _
  let t : K ⟶ NDelta.{u} 1 := b ≫ pullback.snd _ _
  have hb₁ : M.ι ≫ cA = a' ≫ algebraShift hB := by
    rw [← shift_fst_fst hβ hB, reassoc_of% ha']
  have hb₂ : M.ι ≫ τ = a' ≫ pullback.snd _ _ ≫ exteriorSquares.topSide hB := by
    rw [← shift_fst_snd hβ hB, reassoc_of% ha']
  have hb₃ : M.ι ≫ t = a' ≫ pullback.fst _ _ ≫ barToBase p
      (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra p (𝟙 A)) := by
    exact ((reassoc_of% ha') (pullback.snd _ _)).symm.trans
      (congrArg (a' ≫ ·) (shift_snd hβ hB))
  have hcA : cA ≫ p = t ≫ NDelta.addMarked := by
    simp only [cA, t, rightModuleOfFunctor.toAlgebra]
    exact congrArg (b ≫ ·) pullback.condition
  -- the family with the marked entry left out
  let r : (M : SSet.{u}) ⟶ (selfTensored p : SSet.{u}) :=
    a' ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _
  obtain ⟨l, hl, hlb, hls⟩ := selfTensored.exists_extension hp M.ι r t cA
    (by
      rw [hb₃, selfTensored.toBase, barToBase]
      simp only [r, Category.assoc]
      refine congrArg (a' ≫ pullback.fst _ _ ≫ ·) ?_
      rw [pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f)]
      simp only [leftModuleOfFunctor.toAlgebra]
      refine congrArg (pullback.snd _ _ ≫ ·) ?_
      rw [← pullback.condition_assoc (f := 𝟙 A), Category.id_comp])
    hcA
    (by simp only [hb₁, r, Category.assoc])
  -- its image
  let k₂ := l ≫ (selfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map f
  have hk₂ : Subcomplex.range k₂ ≤ selfTensored qB := by
    refine selfTensored.range_le k₂ ?_ fun y => ?_
    · simp only [k₂, Category.assoc, ← Functor.map_comp, hf.1,
        reassoc_of% (map_arrowEnd f 1)]
      rw [selfTensored.ι_map, selfTensored.toBase, selfTensored.toOperad]
      simp only [Category.assoc]
    · simp only [k₂, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hf.2 _ (selfTensored.isCoCartesianEdge_vertex _)
  let σ₁ : K ⟶ (selfTensored qB : SSet.{u}) := Subcomplex.lift k₂ hk₂
  obtain ⟨k, hk, hk₁, hks⟩ := exteriorSquares.exists_extension hB M
    (a' ≫ pullback.snd _ _) σ₁ τ
    (by
      rw [selfTensored.source, ← Category.assoc σ₁, Subcomplex.lift_ι]
      simp only [k₂, Category.assoc, map_arrowEnd]
      rw [← Category.assoc (selfTensored p).ι, ← selfTensored.source, reassoc_of% hls]
      simp only [τ, cA, Category.assoc, pullback.condition])
    (by
      rw [← cancel_mono (selfTensored qB).ι]
      simp only [Category.assoc, σ₁, Subcomplex.lift_ι, k₂]
      rw [reassoc_of% hl, ← exteriorSquares.toPairs_snd hB]
      simp only [r, Category.assoc]
      rw [← pullback.condition_assoc, barPairs_snd hβ])
    (by rw [reassoc_of% hb₂, exteriorSquares.topSide_ι, Category.assoc])
  -- the object of the bar construction
  let aA : K ⟶ A := l ≫ selfTensored.toOperad p
  let kP : K ⟶ exteriorSquares.pairs qB := k ≫ exteriorSquares.toPairs hB
  have hkP₂ : kP ≫ pullback.snd _ _ = σ₁ := by
    rw [Category.assoc, exteriorSquares.toPairs_snd, hk₁]
  let R : K ⟶ rightModuleOfFunctor qB f := pullback.lift aA (kP ≫ pullback.fst _ _) (by
    refine Eq.trans ?_ ((congrArg (kP ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm).symm
    rw [hkP₂, selfTensored.toOperad, ← Category.assoc σ₁, Subcomplex.lift_ι]
    simp only [aA, k₂, selfTensored.toOperad, Category.assoc, map_arrowEnd])
  let L : K ⟶ leftModuleOfFunctor p (𝟙 A) := pullback.lift aA l (Category.comp_id _)
  let bb : K ⟶ functorBar qB p f (𝟙 A) := pullback.lift R L (by
    simp only [R, L, rightModuleOfFunctor.toAlgebra, leftModuleOfFunctor.toAlgebra,
      pullback.lift_fst])
  have hbb : bb ≫ β = kP := by
    refine exteriorSquares.pairs_hom_ext ?_
    rw [Category.assoc, hβ]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [functorBar.sides, exteriorSquares.pairsToArrows, Category.assoc, lift_fst,
        rightModuleOfFunctor.arrow, bb, R,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
      erw [(ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id]
    · simp only [functorBar.sides, exteriorSquares.pairsToArrows, Category.assoc, lift_snd,
        leftModuleOfFunctor.arrow, bb, L, pullback.lift_snd_assoc]
      rw [reassoc_of% hkP₂, Subcomplex.lift_ι]
  refine ⟨pullback.lift bb k hbb, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
    · simp only [bb, R, aA, Category.assoc, pullback.lift_fst]
      rw [reassoc_of% hl, selfTensored.toOperad]
      simp only [r, Category.assoc]
      refine congrArg (a' ≫ pullback.fst _ _ ≫ ·) ?_
      refine Eq.trans ?_ (pullback.condition (f := rightModuleOfFunctor.toAlgebra qB f)).symm
      refine congrArg (pullback.snd _ _ ≫ ·) ?_
      rw [← selfTensored.toOperad, ← pullback.condition, Category.comp_id]
      rfl
    · simp only [bb, R, kP, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]
      rw [reassoc_of% hk, ← barPairs_fst hβ, pullback.condition_assoc]
    · simp only [bb, L, aA, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst]
      rw [reassoc_of% hl]
      simp only [r, Category.assoc]
      refine congrArg (a' ≫ pullback.fst _ _ ≫ ·) ?_
      rw [← pullback.condition, Category.comp_id]
    · simp only [bb, L, Category.assoc, pullback.lift_snd]
      rw [hl]
  · rw [Category.assoc, pullback.lift_snd, hk]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc]
      refine (congrArg (pullback.lift bb k hbb ≫ ·) (shift_fst_fst hβ hB)).trans ?_
      simp only [algebraShift, pullback.lift_fst_assoc, bb, L, pullback.lift_snd_assoc, hls, cA]
    · rw [← cancel_mono (rightSelfTensored qB).ι]
      simp only [Category.assoc]
      refine (congrArg (pullback.lift bb k hbb ≫ ·)
        ((reassoc_of% shift_fst_snd hβ hB) _)).trans ?_
      rw [pullback.lift_snd_assoc, exteriorSquares.topSide_ι, hks]
      simp only [τ, Category.assoc]
  · rw [Category.assoc, shift_snd]
    refine (pullback.lift_fst_assoc bb k hbb _).trans ?_
    refine ((pullback.lift_fst_assoc R L _ _).trans (pullback.lift_fst_assoc _ _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans hlb

end

end functorBar

end InfinityCat
