import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherFusion.Condensation.Completeness
import Canon.HigherFusion.Condensation.Proofs.Calculus.Whisker

/-!
# The retract lemma for condensations

Let maps `a : H ⊗ Q ⟶ R` and `a' : H ⊗ Q' ⟶ R'` commute with `φ : Q ⟶ Q'` and `φ₂ : R ⟶ R'`,
let the object `u` of `H` condense onto `e`, and let the values of `a` and `a'` at `e` be
equivalences. If the square of the values at `u` is null, for instance because it factors through
an equivalence, then `φ` and `φ₂` are equivalences, as retracts of an equivalence. Splittings of
condensations enter only through the property that a fully faithful map out of `R` into a
condensation complete space of condensates of its image is essentially surjective, at every level
of arrows.

## Main definitions

* `HigherFusion.Condensation.IsAbsolute R`: that property of `R`.

## Main results

* `HigherFusion.Condensation.isDwyerKanEquivalence_of_isNullSquare`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Every fully faithful map out of `R` into a complete, condensation complete space all of whose
objects are condensates of objects of the image is a Dwyer–Kan equivalence, and the same holds for
the spaces of arrows of `R`, recursively. -/
def IsAbsolute : {n : ℕ} → NUpleSimplicialSpace.{u} n → Prop
  | 0, _ => True
  | n + 1, R =>
    (∀ (R' : NUpleSimplicialSpace.{u} (n + 1)) (f : R ⟶ R'), IsCompleteNFoldSegal R' →
      IsCondensationComplete R' → (∀ x x', IsDwyerKanEquivalence (homSpaceMap f x x')) →
      (∀ y, ∃ x, Condenses R' (objMap f x) y) → IsDwyerKanEquivalence f) ∧
    ∀ x y, IsAbsolute (R.homSpace x y)

variable {n : ℕ}

/-- The value of an evaluated map at an object is its value at the pair. -/
theorem objMap_actionAt {H Q R : NUpleSimplicialSpace.{u} (n + 1)} (a : H ⊗ Q ⟶ R) (h : H.Obj)
    (p : Q.Obj) : objMap (actionAt a h) p = objMap a (objPair h p) :=
  congrArg (fun c => objMap a (objPair c p)) (objMap_toObj h p)

/-- An arrow condenses along a map of one variable at a fixed object of the other. -/
theorem condenses_objMap_objPair {H Q R : NUpleSimplicialSpace.{u} (n + 1)} (a : H ⊗ Q ⟶ R)
    {u e : H.Obj} (q : Q.Obj) (h : Condenses H u e) :
    Condenses R (objMap a (objPair u q)) (objMap a (objPair e q)) := by
  have k := condenses_map (lift (𝟙 H) (toObj H q) ≫ a) h
  have e₁ : ∀ x : H.Obj, objMap (lift (𝟙 H) (toObj H q) ≫ a) x = objMap a (objPair x q) :=
    fun x => congrArg (fun c => objMap a (objPair x c)) (objMap_toObj q x)
  rwa [e₁, e₁] at k

/-- A map is a Dwyer–Kan equivalence on a space of arrows, whatever the names of the images of
the two objects. -/
theorem isDwyerKanEquivalence_homSpaceMap_of_homSpaceMapOfEq
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {x y : X.Obj} {x' y' : Y.Obj}
    {hx : objMap f x = x'} {hy : objMap f y = y'}
    (h : IsDwyerKanEquivalence (homSpaceMapOfEq f hx hy)) :
    IsDwyerKanEquivalence (homSpaceMap f x y) := by
  subst hx hy
  exact h

/-- For a single space, a null square at an object with invertible values makes the map an
equivalence. -/
theorem isWeakEquivalence_of_isNullSquare {Q Q' R R' : NUpleSimplicialSpace.{u} 0} {φ : Q ⟶ Q'}
    {φ₂ : R ⟶ R'} {b : Q ⟶ R} {b' : Q' ⟶ R'} (w : b ≫ φ₂ = φ ≫ b')
    (hn : IsNullSquare φ φ₂ b b') [SSet.KanComplex (Q.obj (op (zeroIndex 0)))]
    [SSet.KanComplex (Q'.obj (op (zeroIndex 0)))] [SSet.KanComplex (R.obj (op (zeroIndex 0)))]
    [SSet.KanComplex (R'.obj (op (zeroIndex 0)))]
    (hb : IsWeakEquivalence (b.app (op (zeroIndex 0))))
    (hb' : IsWeakEquivalence (b'.app (op (zeroIndex 0)))) :
    IsWeakEquivalence (φ.app (op (zeroIndex 0))) := by
  have inj : ∀ {T : SSet.{u}} {f g : T ⟶ Q.obj _},
      HomotopyClass.mk (f ≫ φ.app _) = HomotopyClass.mk (g ≫ φ.app _) →
        HomotopyClass.mk f = HomotopyClass.mk g := fun {T f g} h =>
    (bijective_postcomp_of_isWeakEquivalence hb T).1
      (by simpa only [HomotopyClass.postcomp_mk] using hn.1 T f g h)
  have surj : ∀ {T : SSet.{u}} (y : T ⟶ Q'.obj _), ∃ q : T ⟶ Q.obj _,
      HomotopyClass.mk (q ≫ φ.app _) = HomotopyClass.mk y := fun {T} y => by
    obtain ⟨f, hf⟩ := hn.2 T y
    obtain ⟨c, hc⟩ := (bijective_postcomp_of_isWeakEquivalence hb T).2 (HomotopyClass.mk f)
    obtain ⟨q, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨q, (bijective_postcomp_of_isWeakEquivalence hb' T).1 ?_⟩
    have e : φ.app (op (zeroIndex 0)) ≫ b'.app _ = b.app _ ≫ φ₂.app _ :=
      (NatTrans.congr_app w _).symm
    simp only [HomotopyClass.postcomp_mk, Category.assoc, e]
    refine Eq.trans ?_ hf
    simpa only [Category.assoc] using
      HomotopyClass.mk_comp_congr_left (hc.trans rfl) (φ₂.app _)
  obtain ⟨v, hv⟩ := surj (𝟙 (Q'.obj (op (zeroIndex 0))))
  refine isWeakEquivalence_of_homotopyInverse _ v (inj ?_) hv
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using
    HomotopyClass.mk_comp_congr_right (φ.app (op (zeroIndex 0))) hv

/-- **Retract lemma.** If `u` condenses onto `e`, the values of `a` and `a'` at `e` are
Dwyer–Kan equivalences and the square of their values at `u` is null, then `φ` and `φ₂` are
Dwyer–Kan equivalences. -/
theorem isDwyerKanEquivalence_of_isNullSquare : ∀ {n : ℕ}
    {H Q Q' R R' : NUpleSimplicialSpace.{u} n} {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {a : H ⊗ Q ⟶ R}
    {a' : H ⊗ Q' ⟶ R'}, a ≫ φ₂ = (H ◁ φ) ≫ a' → IsNFoldSegal H →
    (∀ K, SSet.KanComplex (H.obj K)) → IsCompleteNFoldSegal Q → IsCompleteNFoldSegal Q' →
    IsCompleteNFoldSegal R → IsCompleteNFoldSegal R' → IsAbsolute R → IsCondensationComplete R' →
    ∀ {u e : H.Obj}, Condenses H u e → IsDwyerKanEquivalence (actionAt a e) →
    IsDwyerKanEquivalence (actionAt a' e) → IsNullSquare φ φ₂ (actionAt a u) (actionAt a' u) →
    IsDwyerKanEquivalence φ ∧ IsDwyerKanEquivalence φ₂
  | 0, H, Q, Q', R, R', φ, φ₂, a, a', w, _, kH, hQ, hQ', hR, hR', _, _, u, e, hue, ha, ha', hn => by
    obtain ⟨γ⟩ := hue
    have := hQ.2.1 (zeroIndex 0)
    have := hQ'.2.1 (zeroIndex 0)
    have := hR.2.1 (zeroIndex 0)
    have := hR'.2.1 (zeroIndex 0)
    have hφ : IsDwyerKanEquivalence φ := isWeakEquivalence_of_isNullSquare (actionAt_square w e)
      (hn.actionAt_congr w kH (fun K => hR.2.1 K.unop) (fun K => hR'.2.1 K.unop)
        (SSet.π₀.sound γ)) ha ha'
    exact ⟨hφ, ha.of_comp_left_of_isCompleteNFoldSegal
      ((actionAt_square w e).symm ▸ hφ.comp_of_isNFoldSegal ha' hR'.1) hQ.1 hR hR'⟩
  | n + 1, H, Q, Q', R, R', φ, φ₂, a, a', w, hH, kH, hQ, hQ', hR, hR', hA, hc, u, e, hue, ha,
      ha', hn => by
    obtain ⟨t, c⟩ := hue.some
    obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := exists_compSpace_idHom_right hH (objMap (H.compFirst e u e) t)
    have kR : ∀ x y K, SSet.KanComplex ((R.homSpace x y).obj K) :=
      kanComplex_homSpace_obj hR.1.kanComplex_level
    have kR' : ∀ x y K, SSet.KanComplex ((R'.homSpace x y).obj K) :=
      kanComplex_homSpace_obj hR'.1.kanComplex_level
    have key : ∀ p q : Q.Obj, IsDwyerKanEquivalence (homSpaceMap φ p q) ∧
        IsDwyerKanEquivalence (homSpaceMap φ₂ (objMap a (objPair e p))
          (objMap a (objPair e q))) := by
      intro p q
      have hw : ∀ x y : H.Obj, homAct a (x := x) (y := y) (p := p) (q := q) rfl rfl ≫
          homSpaceMapOfEq φ₂ (objMap_square w rfl rfl rfl) (objMap_square w rfl rfl rfl) =
          (H.homSpace x y ◁ homSpaceMapOfEq φ rfl rfl) ≫ homAct a' rfl rfl := fun x y =>
        homAct_square w rfl rfl rfl rfl _ _ rfl rfl
      have h₀ := hn.2.2 p q _ _ _ _ _ _ rfl rfl (objMap_actionAt a u p) (objMap_actionAt a u q)
        (objMap_square w rfl rfl rfl) (objMap_square w rfl rfl rfl)
        (objMap_actionAt a' u _) (objMap_actionAt a' u _)
      rw [homSpaceMapOfEq_actionAt a rfl rfl, homSpaceMapOfEq_actionAt a' rfl rfl] at h₀
      have h₁ := IsNullSquare.homAct_compComposite_of_second w hQ.1 hQ'.1 hR.1 hR'.1 τ rfl rfl
        (h₀.actionAt_congr (hw u u) (kanComplex_homSpace_obj hH.kanComplex_level u u) (kR _ _)
          (kR' _ _) hτ₂.symm)
      have h₂ := IsNullSquare.homAct_compComposite_of_first w hQ.1 hQ'.1 hR.1 hR'.1 t rfl rfl
        (h₁.actionAt_congr (hw e u) (kanComplex_homSpace_obj hH.kanComplex_level e u) (kR _ _)
          (kR' _ _) hτ₃)
      obtain ⟨h₃, h₄⟩ := isDwyerKanEquivalence_of_isNullSquare (hw e e) (hH.homSpace e e)
        (kanComplex_homSpace_obj hH.kanComplex_level e e)
        (isCompleteNFoldSegal_homSpace hQ p q) (isCompleteNFoldSegal_homSpace hQ' _ _)
        (isCompleteNFoldSegal_homSpace hR _ _) (isCompleteNFoldSegal_homSpace hR' _ _) (hA.2 _ _)
        (hc.1 _ _)
        ⟨c⟩
        (homSpaceMapOfEq_actionAt a rfl rfl (objMap_actionAt a e p) (objMap_actionAt a e q) ▸
          ha.homSpaceMapOfEq _ _)
        (homSpaceMapOfEq_actionAt a' rfl rfl (objMap_actionAt a' e _) (objMap_actionAt a' e _) ▸
          ha'.homSpaceMapOfEq _ _) h₂
      exact ⟨h₃, isDwyerKanEquivalence_homSpaceMap_of_homSpaceMapOfEq h₄⟩
    have hφ₂ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap φ₂ x y) := by
      intro x y
      obtain ⟨p, hp⟩ := ha.1 x
      obtain ⟨q, hq⟩ := ha.1 y
      rw [objMap_actionAt] at hp hq
      exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (@isDwyerKanEquivalence_iff_of_levelwise n)
        φ₂ hR.1 hR'.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hR _ _).1 hp)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hR _ _).1 hq)).1 (key p q).2
    have hφ₂' : IsDwyerKanEquivalence φ₂ := hA.1 R' φ₂ hR' hc hφ₂ fun y => by
      obtain ⟨z, hz⟩ := ha'.1 y
      obtain ⟨x, hx⟩ := hn.2.1 z
      rw [objMap_actionAt] at hz hx
      exact ⟨x, condenses_congr hR'.1 hR'.1.kanComplex_level hx.symm
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hR' _ _).1 hz)
        (condenses_objMap_objPair a' z hue)⟩
    refine ⟨⟨fun y => ?_, fun p q => (key p q).1⟩, hφ₂'⟩
    obtain ⟨x, hx⟩ := hφ₂'.1 (objMap (actionAt a' e) y)
    obtain ⟨q, hq⟩ := ha.1 x
    refine ⟨q, ha'.isEquivalentObj_of_map_of_isNFoldSegal hQ'.1 hR'.1 ?_⟩
    have ew : objMap φ₂ (objMap (actionAt a e) q) = objMap (actionAt a' e) (objMap φ q) :=
      congrArg (fun f => objMap f q) (actionAt_square w e)
    rw [← ew]
    exact (IsEquivalentObj.map φ₂ hq).trans_of_isNFoldSegal hR'.1 hx

end HigherFusion.Condensation
