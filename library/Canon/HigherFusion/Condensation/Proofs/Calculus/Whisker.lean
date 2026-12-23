import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.HigherFusion.Condensation.Proofs.Calculus.Degeneracy

/-!
# Null squares on spaces of arrows under composition with a fixed arrow

Let `a : H ⊗ Q ⟶ R` and `a' : H ⊗ Q' ⟶ R'` commute with `φ` and `φ₂`. If the square formed on
spaces of arrows at an arrow `g` of `H` is null, so is the one at a composite of `g` with a fixed
arrow, on either side: degenerate witnesses in `Q` carry the square to the spaces of composition
witnesses, whose two edges are a null map and the given one.

## Main results

* `HigherFusion.Condensation.IsNullSquare.homAct_compComposite_of_second`
* `HigherFusion.Condensation.IsNullSquare.homAct_compComposite_of_first`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

section Lift

variable {P P' Q Q' X X' Y Y' : NUpleSimplicialSpace.{u} n} {φ : Q ⟶ Q'} {ψ₀ : P ⟶ P'}
  {ψ₁ : X ⟶ X'} {ψ₂ : Y ⟶ Y'} {s : Q ⟶ P} {s' : Q' ⟶ P'} {b : Q ⟶ Y} {b' : Q' ⟶ Y'}
  {c : P ⟶ X} {c' : P' ⟶ X'}

/-- The projection away from a levelwise contractible factor is a levelwise weak equivalence. -/
theorem isWeakEquivalence_snd_app_of_toPoint (t : P ⟶ (Functor.const _).obj Δ[0])
    (ht : ∀ K, IsWeakEquivalence (t.app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((snd P Y).app K) := by
  have : IsIso (snd (Δ[0] : SSet.{u}) (Y.obj K)) :=
    ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  have e : (snd P Y).app K = (t.app K ▷ Y.obj K) ≫ snd Δ[0] (Y.obj K) :=
    (whiskerRight_snd (t.app K) (Y.obj K)).symm
  rw [e]
  exact (IsWeakEquivalence.tensor_right (Y.obj K) (ht K)).comp (isWeakEquivalence_of_isIso _)

/-- A null square stays null when paired with a square through levelwise contractible spaces. -/
theorem IsNullSquare.lift_of_contractible (hn : IsNullSquare φ ψ₂ b b')
    (hs : s ≫ ψ₀ = φ ≫ s') (hc : c ≫ ψ₁ = ψ₀ ≫ c') (hb : b ≫ ψ₂ = φ ≫ b')
    (kP : ∀ K, SSet.KanComplex (P.obj K)) (kP' : ∀ K, SSet.KanComplex (P'.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (kY' : ∀ K, SSet.KanComplex (Y'.obj K))
    (t : P ⟶ (Functor.const _).obj Δ[0]) (ht : ∀ K, IsWeakEquivalence (t.app K))
    (t' : P' ⟶ (Functor.const _).obj Δ[0]) (ht' : ∀ K, IsWeakEquivalence (t'.app K)) :
    IsNullSquare φ (ψ₁ ⊗ₘ ψ₂) (lift (s ≫ c) b) (lift (s' ≫ c') b') := by
  have e : lift s b ≫ (ψ₀ ⊗ₘ ψ₂) = φ ≫ lift s' b' := by rw [lift_map, comp_lift, hs, hb]
  have kPY : ∀ {A B : NUpleSimplicialSpace.{u} n}, (∀ K, SSet.KanComplex (A.obj K)) →
      (∀ K, SSet.KanComplex (B.obj K)) → ∀ K, SSet.KanComplex ((A ⊗ B).obj K) := fun kA kB K => by
    have := kA K
    have := kB K
    exact kanComplex_tensor _ _
  have h : IsNullSquare φ (ψ₀ ⊗ₘ ψ₂) (lift s b) (lift s' b') := by
    refine IsNullSquare.of_postcomp (w := snd P Y) (w' := snd P' Y') (φ₃ := ψ₂) ?_ e (by simp)
      (kPY kP kY) (kPY kP' kY') kY kY' (isWeakEquivalence_snd_app_of_toPoint t ht)
      (isWeakEquivalence_snd_app_of_toPoint t' ht')
    rwa [lift_snd, lift_snd]
  have h' := h.postcomp e (φ₃ := ψ₁ ⊗ₘ ψ₂) (c := c ▷ Y) (c' := c' ▷ Y')
    (by ext : 1 <;> simp [hc])
  rwa [lift_whiskerRight, lift_whiskerRight] at h'

/-- The symmetric form of `lift_of_contractible`. -/
theorem IsNullSquare.lift_of_contractible_right (hn : IsNullSquare φ ψ₂ b b')
    (hs : s ≫ ψ₀ = φ ≫ s') (hc : c ≫ ψ₁ = ψ₀ ≫ c') (hb : b ≫ ψ₂ = φ ≫ b')
    (kP : ∀ K, SSet.KanComplex (P.obj K)) (kP' : ∀ K, SSet.KanComplex (P'.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (kY' : ∀ K, SSet.KanComplex (Y'.obj K))
    (t : P ⟶ (Functor.const _).obj Δ[0]) (ht : ∀ K, IsWeakEquivalence (t.app K))
    (t' : P' ⟶ (Functor.const _).obj Δ[0]) (ht' : ∀ K, IsWeakEquivalence (t'.app K)) :
    IsNullSquare φ (ψ₂ ⊗ₘ ψ₁) (lift b (s ≫ c)) (lift b' (s' ≫ c')) := by
  have h := (hn.lift_of_contractible hs hc hb kP kP' kY kY' t ht t' ht').postcomp
    (φ₃ := ψ₂ ⊗ₘ ψ₁) (c := lift (snd X Y) (fst X Y)) (c' := lift (snd X' Y') (fst X' Y'))
    (by rw [lift_map, comp_lift, Category.assoc, hc, reassoc_of% hs, hb])
    (by ext : 1 <;> simp)
  simpa only [comp_lift, lift_fst, lift_snd] using h

/-- Evaluation after a product of two maps is evaluation at the image. -/
theorem lift_toObj_comp_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') (a : X' ⊗ Y' ⟶ P) (h : X.Obj) :
    lift (toObj Y h) (𝟙 Y) ≫ (f ⊗ₘ g) ≫ a = g ≫ actionAt a (objMap f h) := by
  rw [actionAt, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [lift_map, comp_lift, comp_toObj, toObj_comp]
  simp

end Lift

variable {H Q Q' R R' : NUpleSimplicialSpace.{u} (n + 1)} {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'}
  {a : H ⊗ Q ⟶ R} {a' : H ⊗ Q' ⟶ R'}

/-- The objects named by the two rows of a square of maps out of products correspond. -/
theorem objMap_square (w : a ≫ φ₂ = (H ◁ φ) ≫ a') {x : H.Obj} {p : Q.Obj} {p' : Q'.Obj}
    {s : R.Obj} {s' : R'.Obj} (hp : objMap φ p = p') (hs : objMap a (objPair x p) = s)
    (hs' : objMap a' (objPair x p') = s') : objMap φ₂ s = s' := by
  subst hp hs hs'
  exact congrArg (fun f => objMap f (objPair x p)) w

/-- The square of the Segal maps of a map of (n+1)-uple simplicial spaces. -/
theorem compEdges_square {x y z : R.Obj} {x' y' z' : R'.Obj} (hx : objMap φ₂ x = x')
    (hy : objMap φ₂ y = y') (hz : objMap φ₂ z = z') :
    R.compEdges x y z ≫ (homSpaceMapOfEq φ₂ hx hy ⊗ₘ homSpaceMapOfEq φ₂ hy hz) =
      compSpaceMapOfEq φ₂ hx hy hz ≫ R'.compEdges x' y' z' := by
  rw [compEdges, compEdges, lift_map, comp_lift, compSpaceMapOfEq_comp_compFirst,
    compSpaceMapOfEq_comp_compSecond]

variable (w : a ≫ φ₂ = (H ◁ φ) ≫ a') (hQ : IsNFoldSegal Q) (hQ' : IsNFoldSegal Q')
  (hR : IsNFoldSegal R) (hR' : IsNFoldSegal R')
  {x y z : H.Obj} (τ : (H.compSpace x y z).Obj) {p q : Q.Obj} {p' q' : Q'.Obj}
  (hp : objMap φ p = p') (hq : objMap φ q = q')

include w hQ hQ' hR hR'

/-- If the square at the second edge of a witness is null, so is the square at its composite. -/
theorem IsNullSquare.homAct_compComposite_of_second
    (hn : IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl))
      (actionAt (homAct a (x := y) (y := z) (p := p) (q := q) rfl rfl)
        (objMap (H.compSecond x y z) τ))
      (actionAt (homAct a' (x := y) (y := z) (p := p') (q := q') rfl rfl)
        (objMap (H.compSecond x y z) τ))) :
    IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl))
      (actionAt (homAct a (x := x) (y := z) (p := p) (q := q) rfl rfl)
        (objMap (H.compComposite x y z) τ))
      (actionAt (homAct a' (x := x) (y := z) (p := p') (q := q') rfl rfl)
        (objMap (H.compComposite x y z) τ)) := by
  let D := degenerateLeft Q p q ≫
    actionAt (compAct a (x := x) (y := y) (z := z) (p := p) (q := p) (r := q) rfl rfl rfl) τ
  let D' := degenerateLeft Q' p' q' ≫
    actionAt (compAct a' (x := x) (y := y) (z := z) (p := p') (q := p') (r := q') rfl rfl rfl) τ
  have hD : D ≫ compSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hp rfl rfl)
      (objMap_square w hq rfl rfl) = homSpaceMapOfEq φ hp hq ≫ D' := by
    rw [Category.assoc, actionAt_square (compAct_square w hp hp hq rfl rfl rfl _ _ _ rfl rfl rfl),
      ← Category.assoc, degenerateLeft_naturality φ hp hq, Category.assoc]
  have e₁ : D ≫ R.compFirst _ _ _ = homSource Q p q ≫
      (nearIdHom Q p ≫ actionAt (homAct a rfl rfl) (objMap (H.compFirst x y z) τ)) := by
    rw [← Category.assoc, ← degenerateLeft_comp_compFirst, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compFirst]
  have e₁' : D' ≫ R'.compFirst _ _ _ = homSource Q' p' q' ≫
      (nearIdHom Q' p' ≫ actionAt (homAct a' rfl rfl) (objMap (H.compFirst x y z) τ)) := by
    rw [← Category.assoc, ← degenerateLeft_comp_compFirst, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compFirst]
  have e₂ : D ≫ R.compSecond _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compSecond x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compSecond,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compSecond,
      Category.id_comp]
  have e₂' : D' ≫ R'.compSecond _ _ _ =
      actionAt (homAct a' rfl rfl) (objMap (H.compSecond x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compSecond,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compSecond,
      Category.id_comp]
  have e₃ : D ≫ R.compComposite _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compComposite,
      Category.id_comp]
  have e₃' : D' ≫ R'.compComposite _ _ _ =
      actionAt (homAct a' rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateLeft_comp_compComposite,
      Category.id_comp]
  have hnull : IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hp rfl rfl) ⊗ₘ
        homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl))
      (D ≫ R.compEdges _ _ _) (D' ≫ R'.compEdges _ _ _) := by
    rw [compEdges, compEdges, comp_lift, comp_lift, e₁, e₁', e₂, e₂']
    refine hn.lift_of_contractible (homSource_naturality φ hp hq) ?_
      (actionAt_square (homAct_square w hp hq rfl rfl _ _ rfl rfl) _)
      (kanComplex_nearObj_obj hQ.kanComplex_level p)
      (kanComplex_nearObj_obj hQ'.kanComplex_level p')
      (kanComplex_homSpace_obj hR.kanComplex_level _ _)
      (kanComplex_homSpace_obj hR'.kanComplex_level _ _)
      (nearObjToPoint Q p) (isWeakEquivalence_nearObjToPoint_app p)
      (nearObjToPoint Q' p') (isWeakEquivalence_nearObjToPoint_app p')
    rw [Category.assoc, actionAt_square (homAct_square w hp hp rfl rfl _ _ rfl rfl),
      ← Category.assoc, nearIdHom_naturality φ hp, Category.assoc]
  have h := (hnull.of_postcomp hD (compEdges_square _ _ _)
    (kanComplex_compSpace_obj hR.kanComplex_level _ _ _)
    (kanComplex_compSpace_obj hR'.kanComplex_level _ _ _)
    (kanComplex_homSpace_tensor hR _ _ _) (kanComplex_homSpace_tensor hR' _ _ _)
    (isWeakEquivalence_compEdges_app hR _ _ _)
    (isWeakEquivalence_compEdges_app hR' _ _ _)).postcomp hD
      (compSpaceMapOfEq_comp_compComposite φ₂ _ _ _).symm
  rwa [e₃, e₃'] at h

/-- If the square at the first edge of a witness is null, so is the square at its composite. -/
theorem IsNullSquare.homAct_compComposite_of_first
    (hn : IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl))
      (actionAt (homAct a (x := x) (y := y) (p := p) (q := q) rfl rfl)
        (objMap (H.compFirst x y z) τ))
      (actionAt (homAct a' (x := x) (y := y) (p := p') (q := q') rfl rfl)
        (objMap (H.compFirst x y z) τ))) :
    IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl))
      (actionAt (homAct a (x := x) (y := z) (p := p) (q := q) rfl rfl)
        (objMap (H.compComposite x y z) τ))
      (actionAt (homAct a' (x := x) (y := z) (p := p') (q := q') rfl rfl)
        (objMap (H.compComposite x y z) τ)) := by
  let D := degenerateRight Q p q ≫
    actionAt (compAct a (x := x) (y := y) (z := z) (p := p) (q := q) (r := q) rfl rfl rfl) τ
  let D' := degenerateRight Q' p' q' ≫
    actionAt (compAct a' (x := x) (y := y) (z := z) (p := p') (q := q') (r := q') rfl rfl rfl) τ
  have hD : D ≫ compSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl)
      (objMap_square w hq rfl rfl) = homSpaceMapOfEq φ hp hq ≫ D' := by
    rw [Category.assoc, actionAt_square (compAct_square w hp hq hq rfl rfl rfl _ _ _ rfl rfl rfl),
      ← Category.assoc, degenerateRight_naturality φ hp hq, Category.assoc]
  have e₁ : D ≫ R.compFirst _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compFirst x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compFirst,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compFirst,
      Category.id_comp]
  have e₁' : D' ≫ R'.compFirst _ _ _ =
      actionAt (homAct a' rfl rfl) (objMap (H.compFirst x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compFirst,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compFirst,
      Category.id_comp]
  have e₂ : D ≫ R.compSecond _ _ _ = homTarget Q p q ≫
      (nearIdHom Q q ≫ actionAt (homAct a rfl rfl) (objMap (H.compSecond x y z) τ)) := by
    rw [← Category.assoc, ← degenerateRight_comp_compSecond, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compSecond]
  have e₂' : D' ≫ R'.compSecond _ _ _ = homTarget Q' p' q' ≫
      (nearIdHom Q' q' ≫ actionAt (homAct a' rfl rfl) (objMap (H.compSecond x y z) τ)) := by
    rw [← Category.assoc, ← degenerateRight_comp_compSecond, Category.assoc, Category.assoc,
      ← lift_toObj_comp_tensorHom, actionAt, Category.assoc, compAct_comp_compSecond]
  have e₃ : D ≫ R.compComposite _ _ _ =
      actionAt (homAct a rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compComposite,
      Category.id_comp]
  have e₃' : D' ≫ R'.compComposite _ _ _ =
      actionAt (homAct a' rfl rfl) (objMap (H.compComposite x y z) τ) := by
    rw [Category.assoc, actionAt, Category.assoc, compAct_comp_compComposite,
      lift_toObj_comp_tensorHom, ← Category.assoc, degenerateRight_comp_compComposite,
      Category.id_comp]
  have hnull : IsNullSquare (homSpaceMapOfEq φ hp hq)
      (homSpaceMapOfEq φ₂ (objMap_square w hp rfl rfl) (objMap_square w hq rfl rfl) ⊗ₘ
        homSpaceMapOfEq φ₂ (objMap_square w hq rfl rfl) (objMap_square w hq rfl rfl))
      (D ≫ R.compEdges _ _ _) (D' ≫ R'.compEdges _ _ _) := by
    rw [compEdges, compEdges, comp_lift, comp_lift, e₁, e₁', e₂, e₂']
    refine hn.lift_of_contractible_right (homTarget_naturality φ hp hq) ?_
      (actionAt_square (homAct_square w hp hq rfl rfl _ _ rfl rfl) _)
      (kanComplex_nearObj_obj hQ.kanComplex_level q)
      (kanComplex_nearObj_obj hQ'.kanComplex_level q')
      (kanComplex_homSpace_obj hR.kanComplex_level _ _)
      (kanComplex_homSpace_obj hR'.kanComplex_level _ _)
      (nearObjToPoint Q q) (isWeakEquivalence_nearObjToPoint_app q)
      (nearObjToPoint Q' q') (isWeakEquivalence_nearObjToPoint_app q')
    rw [Category.assoc, actionAt_square (homAct_square w hq hq rfl rfl _ _ rfl rfl),
      ← Category.assoc, nearIdHom_naturality φ hq, Category.assoc]
  have h := (hnull.of_postcomp hD (compEdges_square _ _ _)
    (kanComplex_compSpace_obj hR.kanComplex_level _ _ _)
    (kanComplex_compSpace_obj hR'.kanComplex_level _ _ _)
    (kanComplex_homSpace_tensor hR _ _ _) (kanComplex_homSpace_tensor hR' _ _ _)
    (isWeakEquivalence_compEdges_app hR _ _ _)
    (isWeakEquivalence_compEdges_app hR' _ _ _)).postcomp hD
      (compSpaceMapOfEq_comp_compComposite φ₂ _ _ _).symm
  rwa [e₃, e₃'] at h

end HigherFusion.Condensation
