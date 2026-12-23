import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SimplicialCategory

noncomputable section

namespace SSet.PairingSanity

lemma simplex_eq_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) {n : ℕ} (a b : X _⦋n⦌) :
    a = b :=
  yonedaEquiv.symm.injective (hX.hom_ext _ _)

def isTerminal_tensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun A => lift (hX.from A) (hY.from A))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

def isTerminal_ihom (K : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom K).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _)) (fun _ m => by
    rw [← curry_uncurry m]; exact congrArg curry (hX.hom_ext _ _))

def isTerminal_pullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (hX : IsTerminal X)
    (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun A => pullback.lift (hX.from A) (hY.from A) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

def isTerminal_stdSimplex_zero_op : IsTerminal (Δ[0] : SSet.{u}).op :=
  IsTerminal.ofUniqueHom
    (fun A => opFunctorCompOpFunctorIso.inv.app A ≫
      opFunctor.map (stdSimplex.isTerminalObj₀.from _))
    (fun _ _ => by
      ext n x
      exact opObjEquiv.injective (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

def isTerminal_edgewiseSubdivision_zero : IsTerminal (edgewiseSubdivision.obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0),
      fun _ _ _ => by ext; exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩)
    (fun _ _ => by ext n x; exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

def isTerminal_op {X : SSet.{u}} (hX : IsTerminal X) : IsTerminal X.op :=
  IsTerminal.ofUniqueHom
    (fun A => opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (hX.from _))
    (fun _ _ => by
      ext n x
      exact opObjEquiv.injective (simplex_eq_of_isTerminal hX _ _))

lemma qcat_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : Quasicategory X :=
  (quasicategory_iff_of_isTerminal (𝟙 X) hX).2 ⟨innerFibrations.id_mem _⟩

def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ n (x : X.obj n), x ∈ A.obj n) : IsTerminal A.toSSet :=
  IsTerminal.ofUniqueHom
    (fun Y => Subcomplex.lift (hX.from Y) (by rintro n _ ⟨y, rfl⟩; exact hA _ _))
    (fun _ _ => by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _)

lemma isIso_of_isTerminal {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsIso f :=
  ⟨⟨hX.from Y, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

lemma trivialFibration_of_isTerminal {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsTerminal X)
    (hY : IsTerminal Y) : trivialFibrations f := by
  have := isIso_of_isTerminal f hX hY
  intro _ _ _ _
  exact HasLiftingProperty.of_right_iso _ _

lemma isHomTerminal_of_isTerminal {Q : SSet.{u}} (hQ : IsTerminal Q) (v : Q _⦋0⦌) :
    IsHomTerminal Q v := fun _ =>
  trivialFibration_of_isTerminal _ (isTerminal_pullback _ _ (isTerminal_ihom _ hQ)
    stdSimplex.isTerminalObj₀ (isTerminal_tensor hQ hQ)) isTerminalTensorUnit

lemma isHomInitial_of_isTerminal {Q : SSet.{u}} (hQ : IsTerminal Q) (v : Q _⦋0⦌) :
    IsHomInitial Q v := fun _ =>
  trivialFibration_of_isTerminal _ (isTerminal_pullback _ _ (isTerminal_ihom _ hQ)
    stdSimplex.isTerminalObj₀ (isTerminal_tensor hQ hQ)) isTerminalTensorUnit

lemma isFinalInFiber_of_isTerminal {M C : SSet.{u}} (p : M ⟶ C) (hM : IsTerminal M)
    (hC : IsTerminal C) (m : M _⦋0⦌) : IsFinalInFiber p m := by
  have hF : IsTerminal (fiber p (p.app _ m)) :=
    isTerminal_pullback _ _ hM stdSimplex.isTerminalObj₀ hC
  exact ⟨yonedaEquiv (hF.from _), simplex_eq_of_isTerminal hM _ _,
    isHomTerminal_of_isTerminal hF _⟩

lemma exists_vertex_of_trivialFibration {X Y : SSet.{u}} {p : X ⟶ Y} (hp : trivialFibrations p)
    (y : Y _⦋0⦌) : ∃ x, p.app _ x = y := by
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
      (yonedaEquiv.symm y) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (show Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι from inferInstance)
  exact ⟨yonedaEquiv sq.lift, by rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩

lemma mem_fullSubcomplex_zero {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S x := by
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simpa using h

lemma mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion,
    Set.mem_image] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

lemma mem_largestWith_one_vertex {X : SSet.{u}} {R : X _⦋1⦌ → Prop} {v : X _⦋0⦌} :
    v ∈ (Subcomplex.largestWith X 1 R).obj (op ⦋0⦌) ↔ R (X.map (SimplexCategory.σ 0).op v) := by
  refine ⟨fun h => mem_largestWith ((Subcomplex.largestWith X 1 R).map _ h), fun h => ?_⟩
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋1⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (SimplexCategory.σ 0)]

lemma rightHornInclusions_horn (n : ℕ) (k : Fin (n + 1)) :
    rightHornInclusions.{u} Λ[n + 1, k.succ].ι :=
  (MorphismProperty.iSup_iff _ _).2 ⟨n, MorphismProperty.ofHoms.mk k⟩

lemma evalAt_naturality {K M E : SSet.{u}} (p : M ⟶ E) (k : K _⦋0⦌) :
    evalAt M k ≫ p = (ihom K).map p ≫ evalAt E k := by
  simp only [evalAt, Category.assoc, ← ihom.ev_naturality]
  simp only [← Category.assoc]
  congr 1

lemma curry_snd_evalAt {K E : SSet.{u}} (k : K _⦋0⦌) :
    curry (snd K E) ≫ evalAt E k = 𝟙 E := by
  have h : curry (snd K E) ≫ lift (const k) (𝟙 _) = lift (const k) (𝟙 E) ≫ K ◁ curry (snd K E) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [evalAt, ← Category.assoc, h, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    lift_snd]

/-- Source and target of a vertical arrow have the same image under `p`. -/
lemma verticalArrows_ev_comp {M E : SSet.{u}} (p : M ⟶ E) :
    verticalArrows.ev p 0 ≫ p = verticalArrows.ev p 1 ≫ p := by
  have h (i : Fin 2) : verticalArrows.ev p i ≫ p = pullback.snd _ _ := by
    rw [verticalArrows.ev, Category.assoc, evalAt_naturality, ← Category.assoc,
      pullback.condition, Category.assoc, curry_snd_evalAt, Category.comp_id]
  rw [h, h]

def isTerminal_underSlice {X : SSet.{u}} (hX : IsTerminal X) (x : X _⦋0⦌) :
    IsTerminal (underSlice x) :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨fun _ => ↾fun _ => ⟨hX.from _, hX.hom_ext _ _⟩,
      fun _ _ _ => by ext; exact Subtype.ext (hX.hom_ext _ _)⟩)
    (fun _ _ => by ext n a; exact Subtype.ext (hX.hom_ext _ _))

lemma isIso_reductionProj_of_isTerminal {M C D : SSet.{u}} (pC : M ⟶ C) (pD : M ⟶ D)
    (hM : IsTerminal M) (hC : IsTerminal C) (hD : IsTerminal D) :
    IsIso (reductionProj pC pD) := by
  have hVC : IsTerminal (verticalArrows pC) :=
    isTerminal_pullback _ _ (isTerminal_ihom _ hM) hC (isTerminal_ihom _ hC)
  have hVD : IsTerminal (verticalArrows pD) :=
    isTerminal_pullback _ _ (isTerminal_ihom _ hM) hD (isTerminal_ihom _ hD)
  exact isIso_of_isTerminal _
    (isTerminal_toSSet (isTerminal_pullback _ _ hVC hVD hM) _
      fun _ _ _ => ⟨isHomInitial_of_isTerminal hD _, isHomInitial_of_isTerminal hC _⟩)
    (isTerminal_tensor (isTerminal_toSSet hM _ fun _ _ _ => isHomInitial_of_isTerminal hD _)
      (isTerminal_toSSet hM _ fun _ _ _ => isHomInitial_of_isTerminal hC _))

/-- Every pairing is a vertex of `CPair`: the constant simplicial functor at `P`. -/
def pairingVertex (P : Pairing.{u}) : cPair.{u} _⦋0⦌ where
  obj _ := P
  map _ _ := toUnit _ ≫ eId SSet P
  map_id _ := by
    rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    have h₁ : _ ◁ eId SSet P ≫ eComp SSet P P P = (ρ_ _).hom :=
      (Iso.inv_comp_eq _).1 (e_comp_id SSet P P) |>.trans (Category.comp_id _)
    rw [← tensorHom_comp_tensorHom, Category.assoc,
      MonoidalCategory.tensorHom_def (eId SSet P) (eId SSet P), Category.assoc, h₁,
      rightUnitor_naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ eId SSet P) (toUnit_unique _ _)

/-- The one-point quasi-category `N(*)`. -/
abbrev ptQ : QCat.{u} := ⟨nerve (Discrete PUnit.{u + 1}), inferInstance⟩

/-- The empty quasi-category `N(∅)`. -/
abbrev emptyQ : QCat.{u} := ⟨nerve (Discrete PEmpty.{u + 1}), inferInstance⟩

/-- The quasi-category `Δ¹ = N({0 < 1})`. -/
abbrev arrQ : QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩

lemma pt_ext {X : SSet.{u}} (f g : X ⟶ nerve (Discrete PUnit.{u + 1})) : f = g := by
  ext n x

lemma empty_elim {n : ℕ} (x : (nerve (Discrete PEmpty.{u + 1})) _⦋n⦌) : False :=
  ((show ComposableArrows (Discrete PEmpty.{u + 1}) n from x).obj 0).as.elim

/-- The vertex of the point. -/
def ptv : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌ := ComposableArrows.mk₀ ⟨PUnit.unit⟩

/-- The vertex `1` of `Δ¹`. -/
def oneV : (nerve (ULift.{u} (Fin 2))) _⦋0⦌ := ComposableArrows.mk₀ ⟨1⟩

/-- The span `Δ¹ ← {1} → *`: the inclusion of the terminal vertex, a left but not a right
fibration. -/
def vertexSpan : DiagramCategory QCat.KanCore.{u} PairingShape.{u} :=
  AsSmall.down ⋙ span (X := (ptQ : QCat.KanCore.{u})) (Y := (arrQ : QCat.KanCore.{u}))
    (Z := (ptQ : QCat.KanCore.{u})) ⟨const oneV⟩ ⟨𝟙 _⟩

lemma horn_one_one_apply {m : SimplexCategoryᵒᵖ} (x : Δ[1].obj m) (hx : x ∈ Λ[1, 1].obj m)
    (j : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom x j = 1 := by
  rw [mem_horn_iff] at hx
  by_contra hne
  apply hx
  rw [Set.eq_univ_iff_forall]
  intro a
  fin_cases a
  · left
    refine ⟨j, ?_⟩
    revert hne
    generalize stdSimplex.asOrderHom x j = b
    fin_cases b <;> simp
  · right
    rfl

/-- The empty pairing `∅ ← ∅ → ∅`. -/
def emptyPairing : Pairing.{u} :=
  ⟨(Functor.const PairingShape.{u}).obj (emptyQ : QCat.KanCore.{u}), fun _ _ _ hi => by
    rw [rightHornInclusions, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact ⟨fun {_ g} _ => (empty_elim (n := 0)
      ((g ≫ fst _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).elim⟩⟩

/-- The base point of the join slice `X_{x/}`: the constant map `Δ⁰ ⋆ Δ⁰ → X` at `x`. -/
def underSliceBase {X : SSet.{u}} (x : X _⦋0⦌) : (underSlice x) _⦋0⦌ :=
  ⟨const x, comp_const _ _⟩

/-- `Δ[0]` as a quasi-category. -/
def pt : QCat.KanCore.{u} :=
  (⟨Δ[0], (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.id_mem _⟩⟩ : QCat.{u})

/-- The point pairing `Δ[0] ← Δ[0] → Δ[0]`. -/
def ptPairing : Pairing.{u} :=
  ⟨(Functor.const PairingShape.{u}).obj pt, by
    have := isIso_of_isTerminal (lift
      (((Functor.const PairingShape.{u}).obj pt).map (AsSmall.up.map WalkingSpan.Hom.fst)).hom
      (((Functor.const PairingShape.{u}).obj pt).map (AsSmall.up.map WalkingSpan.Hom.snd)).hom)
      stdSimplex.isTerminalObj₀
      (isTerminal_tensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀)
    exact MorphismProperty.rlp_of_isIso _ _⟩

/-- The identity span `C ← C × D → D` of quasi-categories. -/
def prodSpan (C D : SSet.{u}) [Quasicategory C] [Quasicategory D] [Quasicategory (C ⊗ D)] :
    DiagramCategory QCat.KanCore.{u} PairingShape.{u} :=
  AsSmall.down ⋙ span (C := QCat.KanCore.{u}) (X := (⟨C ⊗ D, inferInstance⟩ : QCat.{u}))
    (Y := (⟨C, inferInstance⟩ : QCat.{u})) (Z := (⟨D, inferInstance⟩ : QCat.{u}))
    (ObjectProperty.homMk (fst C D)) (ObjectProperty.homMk (snd C D))

/-- Lurie's `TwArr(C) = (sd_e C)ᵒᵖ → C`. -/
abbrev twArrToSelf (C : SSet.{u}) : (edgewiseSubdivision.obj C).op ⟶ C :=
  opFunctor.map (edgewiseSubdivision.toOp C) ≫ opFunctorCompOpFunctorIso.hom.app C

/-- Lurie's `TwArr(C) = (sd_e C)ᵒᵖ → Cᵒᵖ`. -/
abbrev twArrToOp (C : SSet.{u}) : (edgewiseSubdivision.obj C).op ⟶ C.op :=
  opFunctor.map (edgewiseSubdivision.toSelf C)

/-- The twisted arrow span `C ← TwArr(C) → Cᵒᵖ`. -/
def twArrSpan (C : SSet.{u}) [Quasicategory C] [Quasicategory C.op]
    [Quasicategory (edgewiseSubdivision.obj C).op] :
    DiagramCategory QCat.KanCore.{u} PairingShape.{u} :=
  AsSmall.down ⋙ span (C := QCat.KanCore.{u})
    (X := (⟨(edgewiseSubdivision.obj C).op, inferInstance⟩ : QCat.{u}))
    (Y := (⟨C, inferInstance⟩ : QCat.{u})) (Z := (⟨C.op, inferInstance⟩ : QCat.{u}))
    (ObjectProperty.homMk (twArrToSelf C)) (ObjectProperty.homMk (twArrToOp C))

instance quasicategory_stdSimplex_zero : Quasicategory (Δ[0] : SSet.{u}) :=
  qcat_of_isTerminal stdSimplex.isTerminalObj₀

instance quasicategory_stdSimplex_zero_op : Quasicategory (Δ[0] : SSet.{u}).op :=
  qcat_of_isTerminal isTerminal_stdSimplex_zero_op

instance quasicategory_twArr_zero : Quasicategory (edgewiseSubdivision.obj (Δ[0] : SSet.{u})).op :=
  qcat_of_isTerminal (isTerminal_op isTerminal_edgewiseSubdivision_zero)

/-- The identity `C × D → C × D` is a pairing of `C` with `D` (the trivial pairing).
Catalogue: ht-def-pairing-of-categories. -/
theorem isPairing_prodSpan (C D : SSet.{u}) [Quasicategory C] [Quasicategory D]
    [Quasicategory (C ⊗ D)] : IsPairing (prodSpan C D) := by
  change rightHornInclusions.rlp (lift (fst C D) (snd C D))
  rw [lift_fst_snd]
  exact MorphismProperty.rlp_of_isIso _ _

/-- The twisted arrow span `Δ[0] ← TwArr(Δ[0]) → Δ[0]ᵒᵖ` is a pairing (HA Example 5.2.1.7 at
`C = Δ[0]`).
Catalogue: ht-def-pairing-of-categories. -/
theorem isPairing_twArrSpan_pt : IsPairing (twArrSpan (Δ[0] : SSet.{u})) := by
  change rightHornInclusions.rlp (lift (twArrToSelf (Δ[0] : SSet.{u})) (twArrToOp _))
  have := isIso_of_isTerminal (lift (twArrToSelf (Δ[0] : SSet.{u})) (twArrToOp _))
    (isTerminal_op isTerminal_edgewiseSubdivision_zero)
    (isTerminal_tensor stdSimplex.isTerminalObj₀ isTerminal_stdSimplex_zero_op)
  exact MorphismProperty.rlp_of_isIso _ _

/-- The projection of a pairing lifts against the extreme right horns `Λ[n + 1, n + 1]`.
Catalogue: ht-def-pairing-of-categories. -/
theorem hasLiftingProperty_last (P : Pairing.{u}) (n : ℕ) :
    HasLiftingProperty Λ[n + 1, Fin.last (n + 1)].ι (lift P.projLeft P.projRight) := by
  have := P.property _ (rightHornInclusions_horn n (Fin.last n))
  rwa [Fin.succ_last] at this

/-- The span `Δ¹ ← {1} → *` is not a pairing: `{1} ⊆ Δ¹` (a left fibration) does not lift the
edge `0 → 1` against `Λ[1, 1] ⊆ Δ¹`.
Catalogue: ht-def-pairing-of-categories. -/
theorem not_isPairing_vertexSpan : ¬ IsPairing vertexSpan.{u} := by
  intro h
  have hl := h _ (rightHornInclusions_horn 0 0)
  let e : Δ[1] ⟶ nerve (ULift.{u} (Fin 2)) := (stdSimplex.isoNerve.{u} 1).hom
  have sq : CommSq (const ptv) Λ[1, 1].ι
      (lift (vertexSpan.{u}.map (AsSmall.up.map WalkingSpan.Hom.fst)).hom
        (vertexSpan.{u}.map (AsSmall.up.map WalkingSpan.Hom.snd)).hom)
      (lift e (const ptv)) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext
    · ext m ⟨x, hx⟩
      refine CategoryTheory.Functor.ext (fun j => ?_) (fun _ _ _ => Subsingleton.elim _ _)
      exact congrArg ULift.up (horn_one_one_apply x hx j).symm
    · exact pt_ext _ _
  obtain ⟨⟨l, -, hl2⟩⟩ := hl.sq_hasLift sq
  have h2 := congrArg (· ≫ fst _ _) hl2
  simp only [Category.assoc, lift_fst] at h2
  have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  have h4 : (1 : Fin 2) = 0 := congrArg (fun y => ULift.down
    ((show ComposableArrows (ULift.{u} (Fin 2)) 0 from y).obj 0)) h3
  exact absurd h4 (by decide)

/-- Every object of `CPair` is a pairing.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
theorem cPair_vertex_isPairing (v : cPair.{u} _⦋0⦌) : IsPairing (v.obj ⟨⟨0⟩⟩).obj :=
  (v.obj ⟨⟨0⟩⟩).property

/-- An edge of `CPair` is a morphism of pairings: `γ` lies over `α` (`λ'_C ∘ γ = α ∘ λ_C`).
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
theorem cPair_edge_over (s : cPair.{u} _⦋1⦌) :
    Pairing.totalMap (cPair.edgeHom s) ≫ (s.obj ⟨⟨1⟩⟩).projLeft =
      (s.obj ⟨⟨0⟩⟩).projLeft ≫
        ((cPair.edgeHom s).hom.app (AsSmall.up.obj WalkingSpan.left)).hom :=
  (congrArg (fun h => h.hom)
    ((cPair.edgeHom s).hom.naturality (AsSmall.up.map WalkingSpan.Hom.fst))).symm

/-- `edgeHom` of the degenerate edge at a vertex `v` of `CPair` is the identity of `v`.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
theorem cPair_edgeHom_degenerate (v : cPair.{u} _⦋0⦌) :
    cPair.edgeHom (cPair.{u}.map (SimplexCategory.σ 0).op v) = 𝟙 (v.obj ⟨⟨0⟩⟩) := by
  apply (homEquiv' _ _).injective
  erw [cPair.edgeHom, Equiv.apply_symm_apply]
  have hsub : ∀ (x y : (nerve ((⟨⟨0⟩⟩ : SimplicialThickening (ULift (Fin 1))) ⟶ ⟨⟨0⟩⟩)) _⦋0⦌),
      x = y := fun x y => ComposableArrows.ext₀ (SimplicialThickening.hom_ext _ _ _ _ fun t => by
        obtain ⟨t⟩ := t
        obtain rfl : t = 0 := Subsingleton.elim _ _
        exact ⟨fun _ => (y.obj 0).left, fun _ => (x.obj 0).left⟩)
  change (v.map _ _).app _ ((nerveMap _).app _ _) = _
  refine (congrArg (fun x => (v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app (op ⦋0⦌) x) (hsub _
    (homEquiv' (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ (𝟙 _)))).trans ?_
  simp only [homEquiv', Equiv.trans_apply, eHomEquiv_id]
  exact congrArg (SSet.unitHomEquiv _) (v.map_id _)

/-- Every pairing is an object of `CPair`.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
theorem exists_cPair_vertex (P : Pairing.{u}) : ∃ v : cPair.{u} _⦋0⦌, v.obj ⟨⟨0⟩⟩ = P :=
  ⟨pairingVertex P, rfl⟩

/-- Instance `D` terminal (e.g. `D = Δ[0]`): for the identity pairing
`C × D → C × D` every object is left universal (its `λ_C`-fibre is a point).
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem idPairing_isFinalInFiber_of_isTerminal (C D : SSet.{u}) [Quasicategory C]
    [Quasicategory D] [Quasicategory (C ⊗ D)] (hD : IsTerminal D) (m : (C ⊗ D) _⦋0⦌) :
    IsFinalInFiber (Pairing.projLeft ⟨prodSpan C D, isPairing_prodSpan C D⟩) m := by
  change IsFinalInFiber (fst C D) m
  have key : ∀ (A : SSet.{u}) (f : A ⟶ fiber (fst C D) ((fst C D).app _ m)),
      f ≫ pullback.fst _ _ ≫ fst C D = const ((fst C D).app _ m) := fun A f => by
    rw [pullback.condition, ← Category.assoc, comp_const]
  have uniq : ∀ (A : SSet.{u}) (f g : A ⟶ fiber (fst C D) ((fst C D).app _ m)), f = g :=
    fun A f g => pullback.hom_ext
      (CartesianMonoidalCategory.hom_ext _ _ (by simp only [Category.assoc, key])
        (hD.hom_ext _ _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hF : IsTerminal (fiber (fst C D) ((fst C D).app _ m)) :=
    IsTerminal.ofUniqueHom
      (fun A => pullback.lift (lift (const ((fst C D).app _ m)) (hD.from A))
        (stdSimplex.isTerminalObj₀.from A) (by rw [lift_fst, comp_const]))
      (fun A f => uniq A f _)
  have hc : yonedaEquiv.symm m ≫ fst C D = 𝟙 Δ[0] ≫ const ((fst C D).app _ m) :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp,
      yonedaEquiv_const])
  refine ⟨yonedaEquiv (pullback.lift _ _ hc), ?_, isHomTerminal_of_isTerminal hF _⟩
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- A vertex final in its fibre receives a map from every vertex of that fibre.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem isFinalInFiber_maps_in {M C : SSet.{u}} (p : M ⟶ C) (m : M _⦋0⦌)
    (h : IsFinalInFiber p m) : ∃ m' : (fiber p (p.app _ m)) _⦋0⦌,
      (pullback.fst _ _ : fiber p _ ⟶ M).app _ m' = m ∧
        ∀ w, Nonempty ((homSpace (fiber p (p.app _ m)) w m') _⦋0⦌) := by
  obtain ⟨m', hm, ht⟩ := h
  refine ⟨m', hm, fun w => ?_⟩
  obtain ⟨x, -⟩ := exists_vertex_of_trivialFibration (ht w) (yonedaEquiv (toUnit Δ[0]))
  exact ⟨x⟩

/-- The point pairing is left and right representable.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem ptPairing_representable :
    ptPairing.{u}.IsLeftRepresentable ∧ ptPairing.{u}.IsRightRepresentable :=
  ⟨fun c => ⟨c, rfl, isFinalInFiber_of_isTerminal _ stdSimplex.isTerminalObj₀
      stdSimplex.isTerminalObj₀ _⟩,
    fun d => ⟨d, rfl, isFinalInFiber_of_isTerminal _ stdSimplex.isTerminalObj₀
      stdSimplex.isTerminalObj₀ _⟩⟩

/-- `λ` is left representable iff every object of `C` is the image of an object of `M_L`.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem isLeftRepresentable_iff (P : Pairing.{u}) : P.IsLeftRepresentable ↔
    ∀ c, ∃ m ∈ P.leftUniversal.obj (op ⦋0⦌), P.projLeft.app _ m = c := by
  simp only [Pairing.IsLeftRepresentable, Pairing.leftUniversal, mem_fullSubcomplex_zero]
  exact forall_congr' fun _ => exists_congr fun _ => and_comm

/-- An edge of `CPairR` is a right representable morphism of right representable pairings.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem cPairR_edge {s : cPair.{u} _⦋1⦌} (h : s ∈ cPairR.obj (op ⦋1⦌)) :
    (s.obj ⟨⟨0⟩⟩).IsRightRepresentable ∧ (s.obj ⟨⟨1⟩⟩).IsRightRepresentable ∧
      Pairing.IsRightRepresentableHom (cPair.edgeHom s) :=
  mem_largestWith h

/-- A right representable pairing, e.g. the point pairing, is an object of `CPairR`.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem pairingVertex_mem_cPairR {P : Pairing.{u}} (hP : P.IsRightRepresentable) :
    pairingVertex P ∈ cPairR.obj (op ⦋0⦌) := by
  refine mem_largestWith_one_vertex.2 ⟨hP, hP, ?_⟩
  rw [cPair_edgeHom_degenerate]
  exact fun _ hm => hm

/-- The point pairing is an object of `CPairR`.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem ptPairing_mem_cPairR : pairingVertex ptPairing.{u} ∈ cPairR.obj (op ⦋0⦌) :=
  pairingVertex_mem_cPairR ptPairing_representable.2

/-- A pairing that is not right representable is not an object of `CPairR`.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem not_mem_cPairR {v : cPair.{u} _⦋0⦌} (h : ¬ (v.obj ⟨⟨0⟩⟩).IsRightRepresentable) :
    v ∉ cPairR.obj (op ⦋0⦌) :=
  fun hv => h (mem_largestWith_one_vertex.1 hv).1

/-- The identity morphism of a pairing is right representable.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem isRightRepresentableHom_id (P : Pairing.{u}) :
    Pairing.IsRightRepresentableHom (𝟙 P) := fun _ hm => hm

/-- A right representable morphism restricts to `M_R → M'_R` on objects.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
theorem IsRightRepresentableHom.mapsTo {P Q : Pairing.{u}} {f : P ⟶ Q}
    (hf : Pairing.IsRightRepresentableHom f) {m : P.total _⦋0⦌}
    (hm : m ∈ P.rightUniversal.obj (op ⦋0⦌)) :
    (Pairing.totalMap f).app _ m ∈ Q.rightUniversal.obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 (hf m (mem_fullSubcomplex_zero.1 hm))

/-- A pairing with a duality functor is left representable.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
theorem DualityFunctor.isLeftRepresentable {P : Pairing.{u}} (F : P.DualityFunctor) :
    P.IsLeftRepresentable := fun c => ⟨F.univ c, F.projLeft_univ c, F.univ_final c⟩

/-- The duality functor of the point pairing. -/
def ptDuality : ptPairing.{u}.DualityFunctor where
  toFun := stdSimplex.isTerminalObj₀.from _
  univ c := c
  univ_final _ := isFinalInFiber_of_isTerminal _ stdSimplex.isTerminalObj₀
    stdSimplex.isTerminalObj₀ _
  projLeft_univ _ := simplex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _
  projRight_univ _ := simplex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _
  apex := Δ[0]
  toTotal := isTerminal_stdSimplex_zero_op.from _
  toComma := (isTerminal_pullback _ _ isTerminal_edgewiseSubdivision_zero
    isTerminal_stdSimplex_zero_op stdSimplex.isTerminalObj₀).from _
  toTotal_mem := trivialFibration_of_isTerminal _ stdSimplex.isTerminalObj₀
    isTerminal_stdSimplex_zero_op
  toComma_mem := trivialFibration_of_isTerminal _ stdSimplex.isTerminalObj₀
    (isTerminal_pullback _ _ isTerminal_edgewiseSubdivision_zero
      isTerminal_stdSimplex_zero_op stdSimplex.isTerminalObj₀)
  toTotal_left := isTerminal_stdSimplex_zero_op.hom_ext _ _
  toTotal_right := isTerminal_stdSimplex_zero_op.hom_ext _ _

/-- The point pairing has a duality functor, whose value on the point is the point.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
theorem ptPairing_dualityFunctor :
    ∃ F : ptPairing.{u}.DualityFunctor, F.univ (stdSimplex.obj₀Equiv.symm 0) =
      stdSimplex.obj₀Equiv.symm 0 :=
  ⟨ptDuality, rfl⟩

/-- Representing comparison, from the comma to `M`: every vertex of `sd_e D ×_D Cᵒᵖ` over
`(C, D)`, i.e. every edge `D → D_λ C` of `D`, is realised by an object `m` of `M` with
`λ_C m = C` and `λ_D m = D`.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
theorem DualityFunctor.exists_total_of_comma {P : Pairing.{u}} (F : P.DualityFunctor)
    (x : (dualityComma F.toFun) _⦋0⦌) (c : P.left _⦋0⦌) (d : P.right _⦋0⦌)
    (hc : (pullback.snd _ _ : dualityComma F.toFun ⟶ _).app _ x = opObjEquiv.symm c)
    (hd : (pullback.fst _ _ ≫ edgewiseSubdivision.toOp P.right).app _ x = opObjEquiv.symm d) :
    ∃ m : P.total _⦋0⦌, P.projLeft.app _ m = c ∧ P.projRight.app _ m = d := by
  obtain ⟨w, rfl⟩ := exists_vertex_of_trivialFibration F.toComma_mem x
  have hl : (F.toTotal ≫ opFunctor.map P.projLeft).app _ w =
      (F.toComma ≫ pullback.snd _ _).app _ w := by rw [F.toTotal_left]
  have hr : (F.toTotal ≫ opFunctor.map P.projRight).app _ w =
      (F.toComma ≫ pullback.fst _ _ ≫ edgewiseSubdivision.toOp P.right).app _ w := by
    rw [F.toTotal_right]
  simp only [NatTrans.comp_app_apply, opFunctor_map] at hl hr hc hd
  exact ⟨opObjEquiv (F.toTotal.app _ w), opObjEquiv.symm.injective (hl.trans hc),
    opObjEquiv.symm.injective (hr.trans hd)⟩

/-- Representing comparison, from `M` to the comma: every object `m` of `M` yields a vertex of
`sd_e D ×_D Cᵒᵖ` over `(λ_C m, λ_D m)`, i.e. an edge `λ_D m → D_λ (λ_C m)` of `D`.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
theorem DualityFunctor.exists_comma_of_total {P : Pairing.{u}} (F : P.DualityFunctor)
    (m : P.total _⦋0⦌) : ∃ x : (dualityComma F.toFun) _⦋0⦌,
      (pullback.snd _ _ : dualityComma F.toFun ⟶ _).app _ x =
          opObjEquiv.symm (P.projLeft.app _ m) ∧
        (pullback.fst _ _ ≫ edgewiseSubdivision.toOp P.right).app _ x =
          opObjEquiv.symm (P.projRight.app _ m) := by
  obtain ⟨w, hw⟩ := exists_vertex_of_trivialFibration F.toTotal_mem (opObjEquiv.symm m)
  have hl : (F.toTotal ≫ opFunctor.map P.projLeft).app _ w =
      (F.toComma ≫ pullback.snd _ _).app _ w := by rw [F.toTotal_left]
  have hr : (F.toTotal ≫ opFunctor.map P.projRight).app _ w =
      (F.toComma ≫ pullback.fst _ _ ≫ edgewiseSubdivision.toOp P.right).app _ w := by
    rw [F.toTotal_right]
  simp only [NatTrans.comp_app_apply, opFunctor_map, hw, Equiv.apply_symm_apply] at hl hr
  exact ⟨F.toComma.app _ w, hl.symm, hr.symm⟩

/-- A weakly reduced pairing has initial objects in `C` and in `D`.
Catalogue: ht-def-weakly-reduced-pairing-of-categories. -/
theorem IsWeaklyReduced.hasInitial {P : Pairing.{u}} (h : P.IsWeaklyReduced) :
    (∃ c, IsHomInitial P.left c) ∧ ∃ d, IsHomInitial P.right d := by
  obtain ⟨m, -, hc, hd⟩ := h
  exact ⟨⟨_, hc⟩, ⟨_, hd⟩⟩

/-- The point pairing is weakly reduced.
Catalogue: ht-def-weakly-reduced-pairing-of-categories. -/
theorem ptPairing_isWeaklyReduced : ptPairing.{u}.IsWeaklyReduced :=
  ⟨stdSimplex.obj₀Equiv.symm 0, isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _,
    isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _,
    isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _⟩

/-- The empty pairing is not weakly reduced (`M` has no object).
Catalogue: ht-def-weakly-reduced-pairing-of-categories. -/
theorem not_isWeaklyReduced_emptyPairing : ¬ emptyPairing.{u}.IsWeaklyReduced :=
  fun ⟨m, _⟩ => empty_elim m

/-- In a reduced pairing every object of `C` lifts to the fibre `M ×_D {1_D}`.
Catalogue: ht-def-reduced-pairing-of-categories. -/
theorem IsReduced.lift_left {P : Pairing.{u}} (h : P.IsReduced) :
    ∃ d, IsHomInitial P.right d ∧ ∀ c, ∃ x : (fiber P.projRight d) _⦋0⦌,
      P.projLeft.app _ ((pullback.fst _ _ : fiber P.projRight d ⟶ P.total).app _ x) = c := by
  obtain ⟨-, d, -, hd, h₁, -⟩ := h
  exact ⟨d, hd, fun c => exists_vertex_of_trivialFibration h₁ c⟩

/-- The point pairing is reduced.
Catalogue: ht-def-reduced-pairing-of-categories. -/
theorem ptPairing_isReduced : ptPairing.{u}.IsReduced :=
  ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0,
    isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _,
    isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _,
    trivialFibration_of_isTerminal _ (isTerminal_pullback _ _ stdSimplex.isTerminalObj₀
      stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀) stdSimplex.isTerminalObj₀,
    trivialFibration_of_isTerminal _ (isTerminal_pullback _ _ stdSimplex.isTerminalObj₀
      stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀) stdSimplex.isTerminalObj₀⟩

/-- The twisted arrow pairing of `Δ[0]`, which has a zero object, is reduced (HA Example 5.2.4.4
at `C = Δ[0]`).
Catalogue: ht-def-reduced-pairing-of-categories. -/
theorem isReduced_twArr_pt :
    Pairing.IsReduced ⟨twArrSpan (Δ[0] : SSet.{u}), isPairing_twArrSpan_pt⟩ := by
  have hM := isTerminal_op (isTerminal_edgewiseSubdivision_zero.{u})
  have hC := (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))
  have hD := (isTerminal_stdSimplex_zero_op : IsTerminal (Δ[0] : SSet.{u}).op)
  refine ⟨yonedaEquiv (hC.from _), yonedaEquiv (hD.from _), isHomInitial_of_isTerminal hC _,
    isHomInitial_of_isTerminal hD _, ?_, ?_⟩
  · exact trivialFibration_of_isTerminal _
      (isTerminal_pullback _ _ hM stdSimplex.isTerminalObj₀ hD) hC
  · exact trivialFibration_of_isTerminal _
      (isTerminal_pullback _ _ hM stdSimplex.isTerminalObj₀ hC) hD

/-- An edge of `CPair^red` is a reduced morphism between weakly reduced pairings.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem cPairRed_edge {s : cPair.{u} _⦋1⦌} (h : s ∈ cPairRed.obj (op ⦋1⦌)) :
    (s.obj ⟨⟨0⟩⟩).IsWeaklyReduced ∧ (s.obj ⟨⟨1⟩⟩).IsWeaklyReduced ∧
      Pairing.IsReducedHom (cPair.edgeHom s) :=
  mem_largestWith h.1

/-- The point pairing is an object of `CPair^red`.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem ptPairing_mem_cPairRed : pairingVertex ptPairing.{u} ∈ cPairRed.obj (op ⦋0⦌) := by
  refine ⟨mem_largestWith_one_vertex.2 ⟨ptPairing_isWeaklyReduced, ptPairing_isWeaklyReduced,
    ?_⟩, mem_fullSubcomplex_zero.2 ptPairing_isReduced⟩
  rw [cPair_edgeHom_degenerate]
  exact fun _ hm => hm

/-- A pairing that is not weakly reduced, e.g. the empty one, is not an object of `CPair^wred`.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem emptyPairing_not_mem_cPairWRed :
    pairingVertex emptyPairing.{u} ∉ cPairWRed.obj (op ⦋0⦌) :=
  fun hv => not_isWeaklyReduced_emptyPairing (mem_largestWith_one_vertex.1 hv).1

/-- The identity morphism of a pairing is reduced.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem isReducedHom_id (P : Pairing.{u}) : Pairing.IsReducedHom (𝟙 P) := fun _ hm => hm

/-- A reduced morphism out of a weakly reduced pairing hits an initial object of `M'`.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem IsReducedHom.initial {P Q : Pairing.{u}} {f : P ⟶ Q} (hf : Pairing.IsReducedHom f)
    (hP : P.IsWeaklyReduced) : ∃ m, IsHomInitial Q.total ((Pairing.totalMap f).app _ m) := by
  obtain ⟨m, hm, -⟩ := hP
  exact ⟨m, hf m hm⟩

/-- A vertex lies in `C⋆` iff its image in `D` is initial.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem mem_reductionFactor {M D : SSet.{u}} (p : M ⟶ D) (m : M _⦋0⦌) :
    m ∈ (reductionFactor p).obj (op ⦋0⦌) ↔ IsHomInitial D (p.app _ m) :=
  mem_fullSubcomplex_zero

/-- The image under `p` of a vertical arrow is the constant arrow at its point of `E`.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem verticalArrows_degenerate {M E : SSet.{u}} (p : M ⟶ E) :
    pullback.fst _ _ ≫ (ihom Δ[1]).map p =
      (pullback.snd _ _ : verticalArrows p ⟶ E) ≫ curry (snd Δ[1] E) :=
  pullback.condition

/-- `γ : M⋆ → M` lies over `λ_C × λ_D`: `λ_C ∘ γ = λ_C ∘ λ⋆_C` (Construction 5.2.4.12).
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem reductionToTotal_left {M C D : SSet.{u}} (pC : M ⟶ C) (pD : M ⟶ D) :
    reductionToTotal pC pD ≫ pC = reductionProj pC pD ≫ fst _ _ ≫ Subcomplex.ι _ ≫ pC := by
  have h := congrArg (fun f => (reductionTotal pC pD).ι ≫ pullback.fst _ _ ≫ f)
    (verticalArrows_ev_comp pC)
  rw [reductionProj, lift_fst_assoc]
  exact h.symm

/-- `γ : M⋆ → M` lies over `λ_C × λ_D`: `λ_D ∘ γ = λ_D ∘ λ⋆_D` (Construction 5.2.4.12).
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem reductionToTotal_right {M C D : SSet.{u}} (pC : M ⟶ C) (pD : M ⟶ D) :
    reductionToTotal pC pD ≫ pD = reductionProj pC pD ≫ snd _ _ ≫ Subcomplex.ι _ ≫ pD := by
  have h := congrArg (fun f => (reductionTotal pC pD).ι ≫ pullback.snd _ _ ≫ f)
    (verticalArrows_ev_comp pD)
  have hc : (reductionTotal pC pD).ι ≫ pullback.fst _ _ ≫ verticalArrows.ev pC 1 ≫ pD =
      (reductionTotal pC pD).ι ≫ pullback.snd _ _ ≫ verticalArrows.ev pD 1 ≫ pD := by
    rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc]
  rw [reductionProj, lift_snd_assoc]
  exact hc.trans h.symm

/-- For the point span `Δ[0] ← Δ[0] → Δ[0]`, `λ⋆ : M⋆ → C⋆ × D⋆` is an isomorphism (all three are
points).
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem isIso_reductionProj_pt :
    IsIso (reductionProj (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))) := by
  have hV : IsTerminal (verticalArrows (𝟙 (Δ[0] : SSet.{u}))) :=
    isTerminal_pullback _ _ (isTerminal_ihom _ stdSimplex.isTerminalObj₀)
      stdSimplex.isTerminalObj₀ (isTerminal_ihom _ stdSimplex.isTerminalObj₀)
  have hF : IsTerminal (reductionFactor (𝟙 (Δ[0] : SSet.{u}))).toSSet :=
    isTerminal_toSSet stdSimplex.isTerminalObj₀ _
      fun _ _ _ => isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _
  exact isIso_of_isTerminal _
    (isTerminal_toSSet (isTerminal_pullback _ _ hV hV stdSimplex.isTerminalObj₀) _
      fun _ _ _ => ⟨isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _,
        isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _⟩)
    (isTerminal_tensor hF hF)

/-- `X_{x/} → Y_{g(x)/}` preserves base points.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
theorem underSliceMap_base {X Y : SSet.{u}} (g : X ⟶ Y) (x : X _⦋0⦌) :
    (underSliceMap g x).app _ (underSliceBase x) = underSliceBase (g.app _ x) :=
  Subtype.ext (const_comp _ _)

/-- The base point of `M_{1_M/}` lies in the factor `C^red` of `λ^red` iff the base point of
`D_{1_D/}` is initial.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
theorem underSliceBase_mem_pointedReduction_left (P : Pairing.{u}) (m : P.total _⦋0⦌) :
    underSliceBase m ∈ (reductionFactor (underSliceMap P.projRight m)).obj (op ⦋0⦌) ↔
      IsHomInitial (underSlice (P.projRight.app _ m)) (underSliceBase (P.projRight.app _ m)) := by
  rw [mem_reductionFactor, underSliceMap_base]

/-- The `C^red`-component of `λ^red` consists of cones whose image in `D_{1_D/}` is initial.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
theorem pointedReduction_left (P : Pairing.{u}) (m : P.total _⦋0⦌) (x) :
    IsHomInitial (underSlice (P.projRight.app _ m)) ((underSliceMap P.projRight m).app _
      ((P.pointedReduction m ≫ fst _ _ ≫ Subcomplex.ι _).app _ x)) :=
  mem_fullSubcomplex_zero.1 ((P.pointedReduction m ≫ fst _ _).app _ x).2

/-- For the point pairing `Δ[0] ← Δ[0] → Δ[0]` at its vertex, `λ^red` is an isomorphism (all
coslices are points).
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
theorem isIso_pointedReduction_pt :
    IsIso (ptPairing.{u}.pointedReduction (stdSimplex.obj₀Equiv.symm 0)) :=
  isIso_reductionProj_of_isTerminal _ _
    (isTerminal_underSlice stdSimplex.isTerminalObj₀ _)
    (isTerminal_underSlice stdSimplex.isTerminalObj₀ _)
    (isTerminal_underSlice stdSimplex.isTerminalObj₀ _)

/-- The two legs of `λ^red : M⋆_{1_M/} → C⋆_{1_C/} × D⋆_{1_D/}` send a diagram `C → M ← D` of
the coslice pairing to the source `C` of its `λ_C`-vertical arrow and the source `D` of its
`λ_D`-vertical arrow.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
theorem pointedReduction_fst_snd (P : Pairing.{u}) (m : P.total _⦋0⦌) :
    P.pointedReduction m ≫ fst _ _ ≫ Subcomplex.ι _ =
        (reductionTotal (underSliceMap P.projLeft m) (underSliceMap P.projRight m)).ι ≫
          pullback.fst _ _ ≫ verticalArrows.ev (underSliceMap P.projLeft m) 0 ∧
      P.pointedReduction m ≫ snd _ _ ≫ Subcomplex.ι _ =
        (reductionTotal (underSliceMap P.projLeft m) (underSliceMap P.projRight m)).ι ≫
          pullback.snd _ _ ≫ verticalArrows.ev (underSliceMap P.projRight m) 0 :=
  ⟨by rw [Pairing.pointedReduction, reductionProj, lift_fst_assoc]; exact Subcomplex.lift_ι _ _,
    by rw [Pairing.pointedReduction, reductionProj, lift_snd_assoc]; exact Subcomplex.lift_ι _ _⟩

/-- The vertex `i` of `Δ[1]`. -/
abbrev arrV (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

theorem arr_hom_ext {Y : SSet.{u}} {n : ℕ} {f g : Y ⟶ Δ[n]}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y
  induction d using Opposite.rec with | op d => ?_
  apply SSet.stdSimplex.ext
  intro k
  have := congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => s 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

theorem arr_vertex_prod_eq {W : SSet.{u}} (i : Fin 2) (w : W _⦋0⦌) :
    ((stdSimplex.obj₀Equiv.symm i, w) : ((Δ[1] : SSet.{u}) ⊗ W) _⦋0⦌) =
      (lift (const (arrV i)) (𝟙 W)).app _ w := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun k => ?_) rfl
  fin_cases k
  rfl

theorem comp_ihom_eval {K W X : SSet.{u}} (g : W ⟶ (ihom K).obj X) (v : K _⦋0⦌) :
    g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev K).app X = lift (const v) (𝟙 W) ≫ uncurry g := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

theorem arr_homSpace_eval {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (z : W ⟶ homSpace Δ[1] a b) :
    lift (const (arrV 0)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const a ∧
      lift (const (arrV 1)) (𝟙 W) ≫ uncurry (z ≫ pullback.fst _ _) = const b := by
  rw [← comp_ihom_eval, ← comp_ihom_eval]
  exact ⟨z ≫= pullback.condition_assoc (fst _ _), z ≫= pullback.condition_assoc (snd _ _)⟩

theorem arr_homSpace_hom_ext {W : SSet.{u}} {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (x y : W ⟶ homSpace Δ[1] a b) : x = y := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply arr_hom_ext
  rintro ⟨p, w⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  rw [arr_vertex_prod_eq]
  fin_cases i
  · exact congrArg (fun f => f.app _ w) ((arr_homSpace_eval x).1.trans (arr_homSpace_eval y).1.symm)
  · exact congrArg (fun f => f.app _ w) ((arr_homSpace_eval x).2.trans (arr_homSpace_eval y).2.symm)

theorem arr_const_app {X : SSet.{u}} (i : Fin 2) (x : X _⦋0⦌) :
    (const (arrV i) : X ⟶ Δ[1]).app _ x = arrV i :=
  SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl

/-- A map into a mapping space of `Δ[1]` from a self-map with the given endpoints. -/
def arrHomSpaceLift (W : SSet.{u}) {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (m : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (h0 : m.app _ (arrV 0) = a) (h1 : m.app _ (arrV 1) = b) :
    W ⟶ homSpace Δ[1] a b :=
  pullback.lift (curry (fst _ _ ≫ m)) (stdSimplex.isTerminalObj₀.from W) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const, comp_ihom_eval,
        uncurry_curry, lift_fst_assoc, const_comp, h0]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const, comp_ihom_eval,
        uncurry_curry, lift_fst_assoc, const_comp, h1])

theorem trivialFibrations_toUnit_of_terminal {X : SSet.{u}} (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal (toUnit X) hX isTerminalTensorUnit
  MorphismProperty.rlp_of_isIso _ _

/-- The vertex `1` of `Δ[1]` is final. -/
theorem isHomTerminal_arrV_one : IsHomTerminal (Δ[1] : SSet.{u}) (arrV 1) := by
  intro w
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases j
  · exact trivialFibrations_toUnit_of_terminal (IsTerminal.ofUniqueHom
      (fun W => arrHomSpaceLift W (𝟙 _) rfl rfl) (fun _ _ => arr_homSpace_hom_ext _ _))
  · exact trivialFibrations_toUnit_of_terminal (IsTerminal.ofUniqueHom
      (fun W => arrHomSpaceLift W (const (arrV 1)) (arr_const_app _ _) (arr_const_app _ _))
      (fun _ _ => arr_homSpace_hom_ext _ _))

/-- A map `f : X ⟶ Y` induces maps of mapping spaces. -/
def homSpaceFunctorial {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

theorem isIso_homSpaceFunctorial {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    IsIso (homSpaceFunctorial f a b) := by
  unfold homSpaceFunctorial
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

theorem trivialFibrations_toUnit_of_isoInv {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

theorem isHomTerminal_of_iso_hom {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomTerminal P v) : IsHomTerminal Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  have := isIso_homSpaceFunctorial e.hom w v
  exact trivialFibrations_toUnit_of_isoInv (asIso (homSpaceFunctorial e.hom w v)) (h w)

/-- A map `Δ[1] ⟶ Δ[1]` is monotone on vertices. -/
theorem arr_map_mono (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    stdSimplex.obj₀Equiv (g.app _ (arrV 0)) ≤ stdSimplex.obj₀Equiv (g.app _ (arrV 1)) := by
  obtain ⟨f, rfl⟩ := stdSimplex.map_surjective g
  exact f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)

/-- Restricting `U : Δ[1] ⊗ Δ[0] ⟶ M` along `Δ[1] ≅ Δ[1] ⊗ Δ[0]`, at the vertex `i`. -/
theorem arr_lift_app {M : SSet.{u}} (U : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ M) (i : Fin 2) :
    (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ U).app _ (arrV i) =
      (lift (const (arrV i)) (𝟙 Δ[0]) ≫ U).app _ (stdSimplex.obj₀Equiv.symm 0) := by
  have e : const (arrV i) ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ U =
      lift (const (arrV i)) (𝟙 Δ[0]) ≫ U := by
    rw [← Category.assoc]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, lift_fst, Category.comp_id])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← e]
  exact (congrArg (fun x => (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ U).app _ x)
    (arr_const_app i (stdSimplex.obj₀Equiv.symm 0))).symm

/-- Evaluation at a vertex `k` of a vertex `y` of `M^K`, through `uncurry`. -/
theorem evalAt_app_eq {K M : SSet.{u}} (k : K _⦋0⦌) (y : ((ihom K).obj M) _⦋0⦌) :
    (evalAt M k).app _ y =
      (lift (const k) (𝟙 Δ[0]) ≫ uncurry (yonedaEquiv.symm y)).app _
        (stdSimplex.obj₀Equiv.symm 0) := by
  rw [show stdSimplex.obj₀Equiv.symm 0 = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) from
    simplex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _, ← yonedaEquiv_comp, Category.id_comp,
    ← comp_ihom_eval, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- `Map(1, 0)` in `Δ[1]` has no vertex. -/
theorem arr_homSpace_one_zero {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (ha : a = arrV 1) (hb : b = arrV 0)
    (z : (homSpace Δ[1] a b) _⦋0⦌) : False := by
  subst ha hb
  have h := arr_homSpace_eval (yonedaEquiv.symm z)
  let g : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _)
  have hg (i : Fin 2) : g.app _ (arrV i) =
      ((lift (const (arrV i)) (𝟙 Δ[0])) ≫ uncurry (yonedaEquiv.symm z ≫ pullback.fst _ _)).app _
        (stdSimplex.obj₀Equiv.symm 0) :=
    arr_lift_app _ i
  have h0 := hg 0
  have h1 := hg 1
  rw [h.1, arr_const_app] at h0
  rw [h.2, arr_const_app] at h1
  have := arr_map_mono g
  rw [h0, h1] at this
  exact absurd this (by decide)

/-- Over a terminal base, a final vertex of `M` is final in its fibre. -/
theorem isFinalInFiber_of_terminal_base {M C : SSet.{u}} (p : M ⟶ C) (hC : IsTerminal C)
    {m : M _⦋0⦌} (hm : IsHomTerminal M m) : IsFinalInFiber p m := by
  have : IsIso (const (X := Δ[0]) (p.app _ m)) :=
    isIso_of_isTerminal _ stdSimplex.isTerminalObj₀ hC
  refine ⟨(inv (pullback.fst p (const (X := Δ[0]) (p.app _ m)))).app _ m, ?_,
    isHomTerminal_of_iso_hom (asIso (pullback.fst _ _)).symm hm⟩
  change NatTrans.app (inv (pullback.fst p (const (X := Δ[0]) (p.app _ m))) ≫
    pullback.fst p (const (X := Δ[0]) (p.app _ m))) _ m = m
  rw [IsIso.inv_hom_id]
  rfl

/-- Evaluating `curry (fst ≫ e)` at a vertex `k` gives the vertex `e(k)`. -/
theorem curry_fst_evalAt {M : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ M) (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    curry (fst Δ[1] Δ[0] ≫ e) ≫ evalAt M k = const (e.app _ k) := by
  rw [evalAt, comp_ihom_eval, uncurry_curry, lift_fst_assoc, const_comp]

/-- `homSpace X x y` is the space of maps FROM `x` TO `y`: every simplex of it is an arrow of `X`
whose evaluation at the vertex `0` of `Δ¹` (its source) is `x` and at the vertex `1` (its target)
is `y`.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem homSpace_source_target (X : SSet.{u}) (x y : X _⦋0⦌) :
    (pullback.fst _ _ : homSpace X x y ⟶ _) ≫ evalAt X (stdSimplex.obj₀Equiv.symm 0) = const x ∧
      (pullback.fst _ _ : homSpace X x y ⟶ _) ≫ evalAt X (stdSimplex.obj₀Equiv.symm 1) =
        const y := by
  have h := (pullback.condition : (pullback.fst _ _ : homSpace X x y ⟶ _) ≫ _ =
    pullback.snd _ _ ≫ _)
  refine ⟨?_, ?_⟩
  · have h0 := h =≫ fst X X
    simp only [Category.assoc] at h0
    exact h0
  · have h1 := h =≫ snd X X
    simp only [Category.assoc] at h1
    exact h1

/-- Literature value (`1` is the final object of `Δ¹ = N({0 < 1})`, `0` is not), read through the
pairing `Δ¹ → Δ⁰ × Δ¹`, whose `λ_C` is the map `Δ¹ → Δ⁰`: its vertex `1` is final in its fibre and
its vertex `0` is not (`Map(1, 0)` is empty).
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem isFinalInFiber_stdSimplex_one :
    IsFinalInFiber (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm 1) ∧
      ¬ IsFinalInFiber (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm 0) := by
  refine ⟨isFinalInFiber_of_terminal_base _ stdSimplex.isTerminalObj₀ isHomTerminal_arrV_one,
    fun ⟨m', hm', ht⟩ => ?_⟩
  have : IsIso (const (X := Δ[0]) ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app _
      (stdSimplex.obj₀Equiv.symm 0))) :=
    isIso_of_isTerminal _ stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀
  let w := (inv (pullback.fst (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    (const (X := Δ[0]) ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app _
      (stdSimplex.obj₀Equiv.symm 0))))).app _ (arrV 1)
  have hw : (pullback.fst _ _ : fiber (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) _ ⟶ _).app
      _ w = arrV 1 := by
    change NatTrans.app (inv (pullback.fst (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (const (X := Δ[0]) ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app _
        (stdSimplex.obj₀Equiv.symm 0)))) ≫ pullback.fst _ _) _ (arrV 1) = arrV 1
    rw [IsIso.inv_hom_id]
    rfl
  obtain ⟨z, -⟩ := exists_vertex_of_trivialFibration (ht w) (yonedaEquiv (toUnit Δ[0]))
  exact arr_homSpace_one_zero hw hm' ((homSpaceFunctorial (pullback.fst _ _) w m').app _ z)

/-- Edge of the regime: weak reducedness is not assumed, so every morphism out of the empty
pairing (whose `M` has no initial object) is reduced.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem isReducedHom_of_emptyPairing :
    ∀ (Q : Pairing.{u}) (f : emptyPairing.{u} ⟶ Q), Pairing.IsReducedHom f :=
  fun _ _ m _ => (empty_elim m).elim

/-- Toward the print's parenthesis: for a reduced morphism out of a weakly reduced pairing, `α`
and `β` send the images `1_C`, `1_D` of an initial object `1_M` to the images in `C'`, `D'` of
the initial object `γ(1_M)` of `M'`.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
theorem IsReducedHom.legs_initial {P Q : Pairing.{u}} {f : P ⟶ Q}
    (hf : Pairing.IsReducedHom f) (hP : P.IsWeaklyReduced) :
    ∃ m, IsHomInitial P.left (P.projLeft.app _ m) ∧ IsHomInitial P.right (P.projRight.app _ m) ∧
      IsHomInitial Q.total ((Pairing.totalMap f).app _ m) ∧
      (f.hom.app (AsSmall.up.obj WalkingSpan.left)).hom.app _ (P.projLeft.app _ m) =
        Q.projLeft.app _ ((Pairing.totalMap f).app _ m) ∧
      (f.hom.app (AsSmall.up.obj WalkingSpan.right)).hom.app _ (P.projRight.app _ m) =
        Q.projRight.app _ ((Pairing.totalMap f).app _ m) := by
  obtain ⟨m, hm, hc, hd⟩ := hP
  have hl : P.projLeft ≫ (f.hom.app (AsSmall.up.obj WalkingSpan.left)).hom =
      Pairing.totalMap f ≫ Q.projLeft :=
    congrArg (fun h => h.hom) (f.hom.naturality (AsSmall.up.map WalkingSpan.Hom.fst))
  have hr : P.projRight ≫ (f.hom.app (AsSmall.up.obj WalkingSpan.right)).hom =
      Pairing.totalMap f ≫ Q.projRight :=
    congrArg (fun h => h.hom) (f.hom.naturality (AsSmall.up.map WalkingSpan.Hom.snd))
  exact ⟨m, hc, hd, hf m hm, congrArg (fun g => g.app _ m) hl, congrArg (fun g => g.app _ m) hr⟩

/-- A vertex of `verticalArrows p` given by an edge `e` of `M` with degenerate `p`-image:
`ev p 0` is the source `e(0)` and `ev p 1` the target `e(1)`.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem verticalArrows_ev_of_edge {M E : SSet.{u}} (p : M ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ M)
    (z : E _⦋0⦌) (he : e ≫ p = const z) :
    ∃ x : (verticalArrows p) _⦋0⦌,
      (pullback.fst _ _ : verticalArrows p ⟶ _).app _ x = yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ e)) ∧
      (verticalArrows.ev p 0).app _ x = e.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      (verticalArrows.ev p 1).app _ x = e.app _ (stdSimplex.obj₀Equiv.symm 1) := by
  have hc : curry (fst Δ[1] Δ[0] ≫ e) ≫ (ihom Δ[1]).map p =
      yonedaEquiv.symm z ≫ curry (snd Δ[1] E) := by
    rw [← curry_natural_right, ← curry_natural_left, Category.assoc, he, comp_const,
      whiskerLeft_snd, yonedaEquiv_symm_zero, comp_const]
  have hev (i : Fin 2) : (verticalArrows.ev p i).app _ (yonedaEquiv (pullback.lift _ _ hc)) =
      e.app _ (stdSimplex.obj₀Equiv.symm i) := by
    rw [verticalArrows.ev, ← yonedaEquiv_comp, pullback.lift_fst_assoc, curry_fst_evalAt,
      yonedaEquiv_const]
  exact ⟨yonedaEquiv (pullback.lift _ _ hc),
    by rw [← yonedaEquiv_comp, pullback.lift_fst], hev 0, hev 1⟩

/-- Order value on `Δ¹` over a point: the vertical arrow `0 → 1` has source `0` under `ev · 0` and
target `1` under `ev · 1`; and no vertical arrow has `ev · 0 = 1` and `ev · 1 = 0`.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
theorem verticalArrows_ev_stdSimplex_one :
    (∃ x : (verticalArrows (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) _⦋0⦌,
      (verticalArrows.ev _ 0).app _ x = stdSimplex.obj₀Equiv.symm 0 ∧
        (verticalArrows.ev _ 1).app _ x = stdSimplex.obj₀Equiv.symm 1) ∧
    ¬ ∃ x : (verticalArrows (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) _⦋0⦌,
      (verticalArrows.ev _ 0).app _ x = stdSimplex.obj₀Equiv.symm 1 ∧
        (verticalArrows.ev _ 1).app _ x = stdSimplex.obj₀Equiv.symm 0 := by
  refine ⟨?_, fun ⟨x, h0, h1⟩ => ?_⟩
  · obtain ⟨x, -, h0, h1⟩ := verticalArrows_ev_of_edge
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact ⟨x, h0, h1⟩
  · let g : (Δ[1] : SSet.{u}) ⟶ Δ[1] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (yonedaEquiv.symm ((pullback.fst _ _ : verticalArrows
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ⟶ _).app _ x))
    have hg (i : Fin 2) : g.app _ (arrV i) =
        (verticalArrows.ev (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) i).app _ x :=
      (arr_lift_app _ i).trans (evalAt_app_eq _ _).symm
    have := arr_map_mono g
    rw [hg, hg, h0, h1] at this
    exact absurd this (by decide)

/-- If `(p_C, p_D) : M ⟶ C × D` lifts against the right horns and `D` is a quasi-category, every
fibre `M ×_C {c}` of `p_C` is a quasi-category: fill the horn in `D`, then lift against the pair.
-/
theorem quasicategory_fiber_of_rlp {M C D : SSet.{u}} [Quasicategory D] (pC : M ⟶ C) (pD : M ⟶ D)
    (h : rightHornInclusions.rlp (lift pC pD)) (c : C _⦋0⦌) : Quasicategory (fiber pC c) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨g, hg⟩ := Quasicategory.hornFilling' (σ₀ ≫ pullback.fst _ _ ≫ pD) h0 hn
    obtain ⟨k, rfl⟩ : ∃ k : Fin (n + 2), k.succ = i := Fin.exists_succ_eq.2 (ne_of_gt h0)
    have hl := h _ (rightHornInclusions_horn (n + 1) k)
    have hc : σ₀ ≫ pullback.fst _ _ ≫ pC = const c := by
      rw [pullback.condition, ← Category.assoc, comp_const]
    have sq : CommSq (σ₀ ≫ pullback.fst _ _) Λ[n + 2, k.succ].ι (lift pC pD) (lift (const c) g) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, lift_fst, comp_const, hc])
        (by simp only [Category.assoc, lift_snd, hg])⟩
    have hσ : sq.lift ≫ pC = (stdSimplex.isTerminalObj₀.from _) ≫ const c := by
      have := congrArg (· ≫ fst C D) sq.fac_right
      simp only [Category.assoc, lift_fst] at this
      rw [this, comp_const]
    refine ⟨pullback.lift sq.lift (stdSimplex.isTerminalObj₀.from _) hσ,
      pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    rw [Category.assoc, pullback.lift_fst, sq.fac_left]

/-- The fibres of `λ_C` and of `λ_D` of a pairing are quasi-categories.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
theorem quasicategory_fiber_proj (P : Pairing.{u}) (c : P.left _⦋0⦌) (d : P.right _⦋0⦌) :
    Quasicategory (fiber P.projLeft c) ∧ Quasicategory (fiber P.projRight d) := by
  have : Quasicategory P.right := (P.obj.obj (AsSmall.up.obj WalkingSpan.right)).property
  have : Quasicategory P.left := (P.obj.obj (AsSmall.up.obj WalkingSpan.left)).property
  exact ⟨quasicategory_fiber_of_rlp P.projLeft P.projRight P.property c,
    quasicategory_fiber_of_rlp P.projRight P.projLeft P.swap.property d⟩

end SSet.PairingSanity
