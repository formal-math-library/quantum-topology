import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure
import Canon.Lemmas.CobordismProgram.HalfDualizable.TwoObjectsMap
import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowEdges
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.ArrowPaths
import Canon.Lemmas.HigherCat.TwoFold.Lines

/-!
# Right adjoints may be conjugated by isomorphisms of their ends

Let `X` be a 2-uple simplicial space with Kan complexes as levels, and let its truncation be
complete.  The two evaluations of the space of paths in `X` are trivial fibrations at every level,
so both of them preserve and reflect right adjoints.  By completeness, every isomorphism of the
homotopy category is the start of a morphism of paths whose end is an identity.  Hence right
adjoints are stable under conjugation by isomorphisms, and half dualizability does not depend on
the symmetric monoidal structure that the `Γ`-object induces on the homotopy category.

## Main results

* `CobordismProgram.exists_pathUple_iso`: isomorphisms are starts of morphisms of paths that end at
  identities.
* `CobordismProgram.isRightAdjointHom_map_iff`: maps that lift against monomorphisms at every level
  preserve and reflect right adjoints.
* `CobordismProgram.isRightAdjointHom_conj`: right adjoints may be conjugated by isomorphisms of
  their ends.
* `CobordismProgram.isHalfDualizable_iff_of_comparisons`: half dualizability in an arbitrary induced
  symmetric monoidal structure.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  MorphismProperty
open HigherCat.NUpleSimplicialSpace (truncation objMap curryMap homSpaceMap homSpaceMapOfEq
  objPoint_comp_curryMap pathUple)

noncomputable section

namespace CobordismProgram

section Equivalence

universe v v' u u'
variable {P : Type u} [Category.{v} P] {D : Type u'} [Category.{v'} D] (F₀ F₁ : P ⥤ D) [F₀.Full]
  (R : ∀ {a b : D}, (a ⟶ b) → (b ⟶ a) → Prop)

/-- A relation between opposite morphisms that two functors read in the same way is stable under
the isomorphisms that the second functor makes trivial. -/
theorem related_conj
    (hR : ∀ {γ δ : P} (f : γ ⟶ δ) (g : δ ⟶ γ), R (F₀.map f) (F₀.map g) ↔ R (F₁.map f) (F₁.map g))
    (hpath : ∀ {x y : D} (i : x ≅ y), ∃ (γ δ : P) (k : γ ≅ δ) (hx : F₀.obj γ = x)
      (hy : F₀.obj δ = y) (h : F₁.obj γ = F₁.obj δ),
      F₀.map k.hom = eqToHom hx ≫ i.hom ≫ eqToHom hy.symm ∧ F₁.map k.hom = eqToHom h)
    {a b a' b' : D} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b} {g : b ⟶ a} (h : R f g) :
    R (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) := by
  obtain ⟨γ', γ, k, rfl, rfl, e, hk, hk'⟩ := hpath i
  obtain ⟨δ, δ', l, rfl, rfl, e', hl, hl'⟩ := hpath j
  obtain rfl : F₀.mapIso k = i := Iso.ext (by simpa using hk)
  obtain rfl : F₀.mapIso l = j := Iso.ext (by simpa using hl)
  obtain ⟨f, rfl⟩ := F₀.map_surjective f
  obtain ⟨g, rfl⟩ := F₀.map_surjective g
  have key : ∀ {a b a' b' : D} (e : a' = a) (e' : b = b') (f : a ⟶ b) (g : b ⟶ a), R f g →
      R (eqToHom e ≫ f ≫ eqToHom e') (eqToHom e'.symm ≫ g ≫ eqToHom e.symm) := by
    rintro a b _ _ rfl rfl f g h
    simpa using h
  have hk₁ : F₁.map k.inv = eqToHom e.symm := by
    rw [← cancel_epi (F₁.map k.hom), ← F₁.map_comp, k.hom_inv_id, hk', eqToHom_trans, F₁.map_id]
    rfl
  have hl₁ : F₁.map l.inv = eqToHom e'.symm := by
    rw [← cancel_epi (F₁.map l.hom), ← F₁.map_comp, l.hom_inv_id, hl', eqToHom_trans, F₁.map_id]
    rfl
  have h₁ := key e e' _ _ ((hR f g).1 h)
  rw [← hk', ← hl', ← hk₁, ← hl₁, ← F₁.map_comp, ← F₁.map_comp, ← F₁.map_comp,
    ← F₁.map_comp] at h₁
  simpa using (hR _ _).2 h₁

end Equivalence

section Paths

open FurtherTheory.FusionLoops.HigherFusion (exists_pathPoint_of_arrow exists_pathUple_arrow
  zeroObjOf objZero_zeroObjOf)
open FurtherTheory.FusionLoops.HigherCat (isCompleteSegalSpace_zeroSlice π₀_mk_eq_of_homMk_eq)
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (hoCat.homMk_comp_of_isComposite
  hoCat.exists_eq_homMk_of_isSegalSpace)
open FurtherTheory.FusionLoops.FusionFieldTheory.Dualizable (arrowClass_id arrowClass_homMk)
open _root_.TensorCat.TCPresentation (homSpaceArrow)

universe u

/-- The edge of an arrow of a complete fold Segal space is invertible when its class is an
isomorphism. -/
theorem isInvertible_homSpaceArrow {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (f : (X.homSpace x y).Obj)
    [IsIso (hoCat.homMk f)] :
    IsInvertible X.zeroSlice (objMap (homSpaceArrow X x y) f) := by
  have hS : IsSegalSpace X.zeroSlice := (isCompleteSegalSpace_zeroSlice hX).1
  obtain ⟨g, hg⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hS (inv (hoCat.homMk f))
  have comp : ∀ {p q : X.Obj} (a : (X.homSpace p q).Obj) (b : (X.homSpace q p).Obj),
      hoCat.homMk a ≫ hoCat.homMk b = 𝟙 (hoCat.mk p) →
        IsComposite X.zeroSlice (x := X.objZero p) (y := X.objZero q) (z := X.objZero p)
          (SSet.π₀.mk a) (SSet.π₀.mk b)
          (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero p))) := by
    intro p q a b hab
    obtain ⟨c, hc, -⟩ := SegalComposition.existsUnique hS (x := X.objZero p) (y := X.objZero q)
      (z := X.objZero p) (SSet.π₀.mk a) (SSet.π₀.mk b)
    obtain ⟨c, rfl⟩ : ∃ c' : (X.homSpace p p).Obj, SSet.π₀.mk c' = c := SSet.π₀.mk_surjective c
    have hid : hoCat.homMk c = hoCat.homMk (X.idHom p) :=
      (hoCat.homMk_comp_of_isComposite X a b c hc).symm.trans
        (hab.trans (hoCat.homMk_idHom p).symm)
    have e := (π₀_mk_eq_of_homMk_eq hX hid).trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint p))
    exact e ▸ hc
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, h⟩ := exists_pathPoint_of_arrow f
  have hf : (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice (objMap (homSpaceArrow X x y) f) p q
      hp₀ hp₁ hq₀ hq₁) : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌) = f :=
    (congrArg SSet.yonedaEquiv h).symm.trans (SSet.yonedaEquiv.apply_symm_apply f)
  refine (isInvertible_iff_pathPoint X.zeroSlice hS.1 (objMap (homSpaceArrow X x y) f) p q hp₀ hp₁
    hq₀ hq₁).2 ?_
  rw [hf]
  exact ⟨⟨SSet.π₀.mk g, comp f g (by rw [← hg, IsIso.hom_inv_id])⟩,
    ⟨SSet.π₀.mk g, comp g f (by rw [← hg, IsIso.inv_hom_id])⟩⟩

/-- The class of an image with named ends. -/
theorem homMk_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (a : (X.homSpace x y).Obj) :
    hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) a) =
      eqToHom (congrArg hoCat.mk hx.symm) ≫ (hoCat.map f).map (hoCat.homMk a) ≫
        eqToHom (congrArg hoCat.mk hy) := by
  subst hx hy
  exact (hoCat.map_map_homMk f a).symm.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every isomorphism of the homotopy category of a complete Segal space is the start of a morphism
of paths that ends at an identity. -/
theorem exists_pathUple_iso {T : NUpleSimplicialSpace.{u} 1} (hT : IsCompleteNFoldSegal T)
    [(hoCat.map (pathUple.ev T 1)).ReflectsIsomorphisms] {x y : hoCat T} (i : x ≅ y) :
    ∃ (γ δ : hoCat (pathUple T)) (k : γ ≅ δ) (hx : (hoCat.map (pathUple.ev T 0)).obj γ = x)
      (hy : (hoCat.map (pathUple.ev T 0)).obj δ = y)
      (h : (hoCat.map (pathUple.ev T 1)).obj γ = (hoCat.map (pathUple.ev T 1)).obj δ),
      (hoCat.map (pathUple.ev T 0)).map k.hom = eqToHom hx ≫ i.hom ≫ eqToHom hy.symm ∧
        (hoCat.map (pathUple.ev T 1)).map k.hom = eqToHom h := by
  have hS := isCompleteSegalSpace_zeroSlice hT
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 y
  obtain ⟨f, hf⟩ := hoCat.exists_homMk_eq hS.1 i.hom
  have : IsIso (hoCat.homMk f) := hf ▸ inferInstance
  obtain ⟨z, hz⟩ := exists_π₀_mk_σ_eq hS (isInvertible_homSpaceArrow hT f)
  obtain ⟨q, rfl⟩ : ∃ q, T.objZero q = z := ⟨zeroObjOf T z, objZero_zeroObjOf z⟩
  have hid : SSet.π₀.mk (objMap (homSpaceArrow T q q) (T.idHom q)) =
      SSet.π₀.mk ((T.zeroSlice.σ 0).app (op ⦋0⦌) (T.objZero q)) :=
    (arrowClass_homMk hT (T.idHom q)).symm.trans
      ((congrArg _ (hoCat.homMk_idHom q)).trans (arrowClass_id hT q))
  obtain ⟨γ, δ, h₀, g₀, h₁, g₁, k, hk₀, hk₁⟩ := exists_pathUple_arrow (fun M => hT.2.1 M.unop) f
    (T.idHom q) (hz.symm.trans hid.symm)
  have e₀ := homMk_homSpaceMapOfEq (pathUple.ev T 0) h₀ g₀ k
  have e₁ := homMk_homSpaceMapOfEq (pathUple.ev T 1) h₁ g₁ k
  rw [hk₀, hf] at e₀
  rw [hk₁, hoCat.homMk_idHom] at e₁
  have key : ∀ {D : Type u} [Category.{u} D] {a b a' b' : D} (ha : a' = a) (hb : b = b')
      {m : a ⟶ b} {m' : a' ⟶ b'}, m' = eqToHom ha ≫ m ≫ eqToHom hb →
        m = eqToHom ha.symm ≫ m' ≫ eqToHom hb.symm := by
    rintro D _ a b _ _ rfl rfl m m' rfl
    simp
  have h : (hoCat.map (pathUple.ev T 1)).obj (hoCat.mk γ) =
      (hoCat.map (pathUple.ev T 1)).obj (hoCat.mk δ) := congrArg hoCat.mk (h₁.trans g₁.symm)
  have e₁' : (hoCat.map (pathUple.ev T 1)).map (hoCat.homMk k) = eqToHom h :=
    (key _ _ e₁).trans (by simp; rfl)
  have : IsIso ((hoCat.map (pathUple.ev T 1)).map (hoCat.homMk k)) := by
    rw [e₁']
    infer_instance
  have : IsIso (hoCat.homMk k) := isIso_of_reflects_iso _ (hoCat.map (pathUple.ev T 1))
  exact ⟨_, _, asIso (hoCat.homMk k), congrArg hoCat.mk h₀, congrArg hoCat.mk g₀, _, key _ _ e₀,
    e₁'⟩

end Paths

section Map

variable {X X' : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ X')
  (hφ : ∀ M, (monomorphisms SSet.{0}).rlp (φ.app M))
include hφ

/-- Every arrow between images is the image of an arrow. -/
theorem exists_homSpaceMap_eq {a b : ((truncation 1 1).obj X).Obj}
    (f : (((truncation 1 1).obj X').homSpace (objMap ((truncation 1 1).map φ) a)
      (objMap ((truncation 1 1).map φ) b)).Obj) :
    ∃ f' : (((truncation 1 1).obj X).homSpace a b).Obj,
      objMap (homSpaceMap ((truncation 1 1).map φ) a b) f' = f := by
  let F := (truncation 1 1).map φ
  have e₁ : lift (((truncation 1 1).obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (((truncation 1 1).obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
          ((curryMap F).app (op ⦋0⦌) ⊗ₘ (curryMap F).app (op ⦋0⦌)) =
      (curryMap F).app (op ⦋1⦌) ≫
        lift (((truncation 1 1).obj X').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (((truncation 1 1).obj X').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp
  have e₂ : lift (((truncation 1 1).obj X).objPoint a) (((truncation 1 1).obj X).objPoint b) ≫
        ((curryMap F).app (op ⦋0⦌) ⊗ₘ (curryMap F).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (((truncation 1 1).obj X').objPoint (objMap F a))
        (((truncation 1 1).obj X').objPoint (objMap F b)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact TrivialFibration.exists_app_eq (p := (homSpaceMap F a b).app (op (zeroIndex 0)))
    (hoPullback.rlp_monomorphisms_map _ _ _ (congr_app e₁ _) (congr_app e₂ _) (hφ _)
      (TrivialFibration.rlp_id _) (TrivialFibration.rlp_tensorHom (hφ _) (hφ _))) f

/-- A map that lifts against monomorphisms at every level and is faithful on homotopy categories
preserves and reflects right adjoints. -/
theorem isRightAdjointHom_map_iff [(hoCat.map ((truncation 1 1).map φ)).Faithful]
    {a b : hoCat ((truncation 1 1).obj X)} (f : a ⟶ b) (g : b ⟶ a) :
    IsRightAdjointHom X' ((hoCat.map ((truncation 1 1).map φ)).map f)
        ((hoCat.map ((truncation 1 1).map φ)).map g) ↔
      IsRightAdjointHom X f g := by
  constructor
  · rintro ⟨l', r', hl, hr, h⟩
    obtain ⟨l, rfl⟩ := exists_homSpaceMap_eq φ hφ l'
    obtain ⟨r, rfl⟩ := exists_homSpaceMap_eq φ hφ r'
    exact ⟨l, r, (hoCat.map ((truncation 1 1).map φ)).map_injective
      ((hoCat.map_map_homMk _ l).trans hl), (hoCat.map ((truncation 1 1).map φ)).map_injective
        ((hoCat.map_map_homMk _ r).trans hr), (isRightAdjointArrow_map_iff φ hφ rfl rfl l r).1 h⟩
  · rintro ⟨l, r, rfl, rfl, h⟩
    exact ⟨_, _, (hoCat.map_map_homMk _ l).symm, (hoCat.map_map_homMk _ r).symm,
      (isRightAdjointArrow_map_iff φ hφ rfl rfl l r).2 h⟩

end Map

section Conjugation

open HomotopicalAlgebra SSet.modelCategoryQuillen

/-- The evaluation of paths in a Kan complex lifts against monomorphisms. -/
theorem rlp_pathSpace_ev (Z : SSet.{0}) [SSet.KanComplex Z] (i : Fin 2) :
    (monomorphisms SSet.{0}).rlp (pathSpace.ev Z i) := by
  intro P Q j hj
  have := kanComplex_pathSpace Z
  have := fibration_lift_pathSpace_ev Z
  have := fibration_fst Z Z
  have := fibration_snd Z Z
  have : Fibration (pathSpace.ev Z i) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [← lift_fst (pathSpace.ev Z 0) (pathSpace.ev Z 1)]
      infer_instance
    · rw [← lift_snd (pathSpace.ev Z 0) (pathSpace.ev Z 1)]
      infer_instance
  have : Mono j := hj
  exact hasLiftingProperty_of_fibration_of_isWeakEquivalence (isWeakEquivalence_pathSpace_ev _ i) j

/-- **Right adjoints may be conjugated by isomorphisms of their ends.** -/
theorem isRightAdjointHom_conj {X : NUpleSimplicialSpace.{0} 2}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (hT : IsCompleteNFoldSegal ((truncation 1 1).obj X))
    {a b a' b' : hoCat ((truncation 1 1).obj X)} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b} {g : b ⟶ a}
    (h : IsRightAdjointHom X f g) :
    IsRightAdjointHom X (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) := by
  have hφ : ∀ i M, (monomorphisms SSet.{0}).rlp ((pathUple.ev X i).app M) := fun i M =>
    have := kX M
    rlp_pathSpace_ev (X.obj M) i
  let T := (truncation 1 1).obj X
  have kT : ∀ M, SSet.KanComplex (T.obj M) := fun M => kX _
  have hw : ∀ i M, IsWeakEquivalence ((pathUple.ev T i).app M) := fun i M =>
    isWeakEquivalence_pathSpace_ev (T.obj M) i
  have kP := NUpleSimplicialSpace.kanComplex_pathUple kT
  have hP : IsSegalSpace (pathUple T).zeroSlice := (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerRight (curryMap (pathUple.ev T 0))
      ((evaluation _ _).obj (op (zeroIndex 0)))) (fun _ => hw 0 _) (fun _ => kP _) fun _ => kT _).2
        (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal hT.1)
  have hE : ∀ i, (hoCat.map (pathUple.ev T i)).IsEquivalence := fun i =>
    BraidedDualizability.FFT.isEquivalence_hoCatMap _ (hw i) kP kT hP
  have : ∀ i, (hoCat.map ((truncation 1 1).map (pathUple.ev X i))).Faithful := fun i =>
    (hE i).faithful
  have := hE 0
  have := hE 1
  exact related_conj (hoCat.map (pathUple.ev T 0)) (hoCat.map (pathUple.ev T 1))
    (fun f g => IsRightAdjointHom X f g)
    (fun f g => (isRightAdjointHom_map_iff (pathUple.ev X 0) (hφ 0) f g).trans
      (isRightAdjointHom_map_iff (pathUple.ev X 1) (hφ 1) f g).symm)
    (fun i => exists_pathUple_iso hT i) i j h

/-- Half dualizability reads the same in every symmetric monoidal structure that the `Γ`-object
induces on the homotopy category. -/
theorem isHalfDualizable_iff_of_comparisons {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    [m : MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) :=
  isHalfDualizable_iff_of_inducedComparisons hC
    (isRightAdjointHom_conj (fun M => (hC.2 (1 : ℕ)).2.1 M.unop)
      ((isSymmetricMonoidalComplete_truncationOne hC).2 (1 : ℕ))) h x

end Conjugation

end CobordismProgram
