/-
The fold of pairs of 1-morphisms between labels of two circles, at induced functors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.InducedHorizontal
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelFold

/-!
# The fold of pairs of 1-morphisms

Between two labels of two circles the 1-morphisms are pairs of 1-morphisms between their
projections, so the fold is a functor of the pair, which commutes with composition. Where the
projections are moved by invertible arrows to the short sides of witnesses of composites, the fold
of a label moves to the long side, so the fold takes the bimodule functors of a pair to one they
induce on the composites.

* `FusionFieldTheory.Handles.exists_pairTransfer`: transfers to functors of pairs.
* `FusionFieldTheory.Handles.isEquivalence_homPair_proj`: arrows of two labels are pairs.
* `FusionFieldTheory.Handles.exists_inducedFold`: **its values at induced functors.**
-/

universe w u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Core Dualizable Colour TensorCat
open CobordismLow.DimensionTwo.DualPart

section Pairs

/-- Two maps that are levelwise pairs have pairs as arrows. -/
theorem isEquivalence_homPair_of_pi {X Y : NUpleSimplicialSpace.{u} 2} (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) (φ : Fin 2 → (X ⟶ Y))
    (h : ∀ M, IsWeakEquivalence (Limits.Pi.lift fun β => (φ β).app M)) (z z' : X.Obj) :
    (homPair (φ 0) (φ 1) z z').IsEquivalence :=
  isEquivalence_prod'_map (hX.homSpace z z') (hY.homSpace _ _) (hY.homSpace _ _)
    (homSpaceMap (φ 0) z z') (homSpaceMap (φ 1) z z') fun K => by
      have key := isWeakEquivalence_pi_lift_homSpaceMapOfEq_app φ (x := z) (x' := z')
        (y := fun β => objMap (φ β) z) (y' := fun β => objMap (φ β) z') (fun _ => rfl)
        (fun _ => rfl)
        (fun M => hX.1.kanComplex_obj (Fin.last _) M.unop)
        (fun _ M => hY.1.kanComplex_obj (Fin.last _) M.unop) h K
      exact isWeakEquivalence_lift_of_pi_lift
        (fun β => (homSpaceMapOfEq (φ β) (rfl : objMap (φ β) z = _)
          (rfl : objMap (φ β) z' = _)).app K) key

/-- A commuting square pushed along a natural isomorphism. -/
theorem map_comp_inv_app_comp {P Q R : Type*} [Category* P] [Category* Q] [Category* R] {G : P ⥤ Q}
    {M : Q ⥤ R} {N : P ⥤ R} (η : G ⋙ M ≅ N) {z z' : P} {w w' : Q} {d : z ⟶ z'} {U : w ⟶ w'}
    {u : G.obj z ⟶ w} {u' : G.obj z' ⟶ w'} (h : G.map d ≫ u' = u ≫ U) :
    N.map d ≫ η.inv.app z' ≫ M.map u' = (η.inv.app z ≫ M.map u) ≫ M.map U := by
  rw [← Category.assoc, η.inv.naturality, Category.assoc, Category.assoc, ← M.map_comp, ← h,
    M.map_comp]
  rfl

/-- An arrow over an arrow, up to isomorphism, has its class as image. -/
theorem map_homMk_of_iso {X Y : NUpleSimplicialSpace.{u} 2} (hY : IsCompleteNFoldSegal Y)
    {φ : X ⟶ Y} {v v' : X.Obj} {d : (X.homSpace v v').Obj}
    {x : (Y.homSpace (objMap φ v) (objMap φ v')).Obj}
    (i : hoCat.mk (objMap (homSpaceMap φ v v') d) ≅ hoCat.mk x) :
    (hoCat.map φ).map (hoCat.homMk d) = hoCat.homMk x :=
  (hoCat.map_map_homMk _ d).trans (hoCat.homMk_congr (Quot.sound (isEquivalentObj_of_hoCat_iso
    (isCompleteNFoldSegal_homSpace hY _ _) i)))

/-- A square that commutes after a faithful functor to pairs commutes. -/
theorem comp_eq_comp_of_pair {P Q R S : Type*} [Category* P] [Category* Q] [Category* R]
    [Category* S] {G : P ⥤ Q} {F₁ : Q ⥤ R} {F₂ : Q ⥤ S} [(F₁.prod' F₂).Faithful] {N₁ : P ⥤ R}
    {N₂ : P ⥤ S} (η₁ : G ⋙ F₁ ≅ N₁) (η₂ : G ⋙ F₂ ≅ N₂) {z z' : P} {w w' : Q} {d : z ⟶ z'}
    {U : w ⟶ w'} {u : G.obj z ⟶ w} {u' : G.obj z' ⟶ w'} {a : N₁.obj z ⟶ F₁.obj w}
    {a' : N₁.obj z' ⟶ F₁.obj w'} {b : N₂.obj z ⟶ F₂.obj w} {b' : N₂.obj z' ⟶ F₂.obj w'}
    (hu : (F₁.prod' F₂).map u = Prod.mkHom (η₁.hom.app z ≫ a) (η₂.hom.app z ≫ b))
    (hu' : (F₁.prod' F₂).map u' = Prod.mkHom (η₁.hom.app z' ≫ a') (η₂.hom.app z' ≫ b'))
    (h₁ : N₁.map d ≫ a' = a ≫ F₁.map U) (h₂ : N₂.map d ≫ b' = b ≫ F₂.map U) :
    G.map d ≫ u' = u ≫ U := by
  refine (F₁.prod' F₂).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, hu, hu']
  refine Prod.ext ?_ ?_
  · change F₁.map (G.map d) ≫ η₁.hom.app z' ≫ a' = (η₁.hom.app z ≫ a) ≫ F₁.map U
    rw [← Category.assoc, show F₁.map (G.map d) ≫ η₁.hom.app z' = η₁.hom.app z ≫ N₁.map d from
      η₁.hom.naturality d, Category.assoc, h₁, Category.assoc]
  · change F₂.map (G.map d) ≫ η₂.hom.app z' ≫ b' = (η₂.hom.app z ≫ b) ≫ F₂.map U
    rw [← Category.assoc, show F₂.map (G.map d) ≫ η₂.hom.app z' = η₂.hom.app z ≫ N₂.map d from
      η₂.hom.naturality d, Category.assoc, h₂, Category.assoc]

/-- Every 1-morphism is an arrow. -/
theorem exists_arr_iso {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X) {p q : X.Obj}
    (F : pt hX p ⟶ pt hX q) : ∃ c, Nonempty (arr hX c ≅ F) := by
  obtain ⟨c, hc⟩ := exists_arrFunctor_obj_eq hX p q F
  exact ⟨c, ⟨eqToIso hc⟩⟩

/-- An invertible arrow cancels from a class. -/
theorem exists_conjArrow {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X)
    {p q r : X.Obj} {a : (X.homSpace q r).Obj} (ha : IsIso (hoCat.homMk a))
    (φ : hoCat.mk p ⟶ hoCat.mk r) :
    ∃ x : (X.homSpace p q).Obj, hoCat.homMk x ≫ hoCat.homMk a = φ := by
  obtain ⟨x, hx⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1
    (φ ≫ @CategoryTheory.inv _ _ _ _ _ ha)
  exact ⟨x, by rw [hx, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

variable {V K A B C : NUpleSimplicialSpace.{u} 2} (hA : IsCompleteNFoldSegal A)
  (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C) {α : V ⟶ A} {β : V ⟶ B}
  {γ : V ⟶ C} {f : K ⟶ A} {s : K ⟶ B} {m : K ⟶ C}
  (hV : ∀ v v', (homPair α β v v').IsEquivalence) (hK : ∀ w w', (homPair f s w w').IsEquivalence)
  (G : hoCat V ⥤ hoCat K) (w₁ : G ⋙ hoCat.map f ≅ hoCat.map α)
  (w₂ : G ⋙ hoCat.map s ≅ hoCat.map β) (w₃ : G ⋙ hoCat.map m ≅ hoCat.map γ)
  [((hoCat.map f).prod' (hoCat.map s)).IsEquivalence]

omit hV hK in
/-- A functor of pairs at a pair of arrows is the third map at an arrow over it. -/
theorem nonempty_pairFunctor_arr_iso (hV : ∀ v v', (homPair α β v v').IsEquivalence) {v v' : V.Obj}
    {d : (V.homSpace v v').Obj} {x : (A.homSpace (objMap α v) (objMap α v')).Obj}
    {y : (B.homSpace (objMap β v) (objMap β v')).Obj}
    (i : (homPair α β v v').obj (hoCat.mk d) ≅ (hoCat.mk x, hoCat.mk y)) :
    Nonempty ((arrBifunctor hA hB hC α β γ (pairFunctor α β γ hV) v v').obj (arr hA x, arr hB y) ≅
      arr hC (objMap (homSpaceMap γ v v') d)) := by
  obtain ⟨ψ⟩ := nonempty_arrBifunctor_iso hA hB hC α β γ (pairFunctor α β γ hV) (v := v) (v' := v')
    _ _ (pairFunctorIso α β γ hV v v')
  exact ⟨(arrBifunctor hA hB hC α β γ (pairFunctor α β γ hV) v v').mapIso
    (((arrFunctor hA _ _).prod (arrFunctor hB _ _)).mapIso i.symm) ≪≫ ψ.app (hoCat.mk d)⟩

include G w₁ w₂ w₃ in
/-- Let witnesses be pairs and have, naturally, two maps as short and a third as long side. Then
invertible arrows to the short sides of witnesses give ones to their long sides, along which the
two functors of pairs agree. -/
theorem exists_pairArrows {κ : Type} (z : κ → V.Obj) (w : κ → K.Obj)
    (a : ∀ i, (A.homSpace (objMap α (z i)) (objMap f (w i))).Obj)
    (b : ∀ i, (B.homSpace (objMap β (z i)) (objMap s (w i))).Obj)
    (ha : ∀ i, IsIso (hoCat.homMk (a i))) (hb : ∀ i, IsIso (hoCat.homMk (b i))) :
    ∃ c : ∀ i, (C.homSpace (objMap γ (z i)) (objMap m (w i))).Obj,
      (∀ i, IsIso (hoCat.homMk (c i))) ∧
      ∀ i j x y f' g, hoCat.homMk x ≫ hoCat.homMk (a j) = hoCat.homMk (a i) ≫ hoCat.homMk f' →
        hoCat.homMk y ≫ hoCat.homMk (b j) = hoCat.homMk (b i) ≫ hoCat.homMk g →
        ∃ h' h, hoCat.homMk h' ≫ hoCat.homMk (c j) = hoCat.homMk (c i) ≫ hoCat.homMk h ∧
          Nonempty ((arrBifunctor hA hB hC α β γ (pairFunctor α β γ hV) (z i) (z j)).obj
            (arr hA x, arr hB y) ≅ arr hC h') ∧
          Nonempty ((arrBifunctor hA hB hC f s m (pairFunctor f s m hK) (w i) (w j)).obj
            (arr hA f', arr hB g) ≅ arr hC h) := by
  let Q := (hoCat.map f).prod' (hoCat.map s)
  let t : ∀ i, Q.obj (G.obj (hoCat.mk (z i))) ≅ Q.obj (hoCat.mk (w i)) := fun i =>
    Iso.prod (w₁.app (hoCat.mk (z i)) ≪≫ @asIso _ _ _ _ (hoCat.homMk (a i)) (ha i))
      (w₂.app (hoCat.mk (z i)) ≪≫ @asIso _ _ _ _ (hoCat.homMk (b i)) (hb i))
  let ζ : ∀ i, G.obj (hoCat.mk (z i)) ≅ hoCat.mk (w i) := fun i => Q.preimageIso (t i)
  let ρ : ∀ i, (hoCat.map γ).obj (hoCat.mk (z i)) ≅ (hoCat.map m).obj (hoCat.mk (w i)) :=
    fun i => (w₃.app _).symm ≪≫ (hoCat.map m).mapIso (ζ i)
  choose c hc using fun i => hoCat.exists_homMk_eq hC.1.isSegalSpace_zeroSlice
    (x := objMap γ (z i)) (y := objMap m (w i)) (ρ i).hom
  refine ⟨c, fun i => hc i ▸ (ρ i).isIso_hom, fun i j x y f' g hx hy => ?_⟩
  have := hV (z i) (z j)
  obtain ⟨d, hd⟩ := hoCat.mk_bijective.2 ((homPair α β (z i) (z j)).objPreimage
    (hoCat.mk x, hoCat.mk y))
  let id' : (homPair α β (z i) (z j)).obj (hoCat.mk d) ≅ (hoCat.mk x, hoCat.mk y) :=
    (homPair α β (z i) (z j)).mapIso (eqToIso hd) ≪≫
      (homPair α β (z i) (z j)).objObjPreimageIso _
  have := hK (w i) (w j)
  obtain ⟨U, hU⟩ := hoCat.mk_bijective.2 ((homPair f s (w i) (w j)).objPreimage
    (hoCat.mk f', hoCat.mk g))
  let iU : (homPair f s (w i) (w j)).obj (hoCat.mk U) ≅ (hoCat.mk f', hoCat.mk g) :=
    (homPair f s (w i) (w j)).mapIso (eqToIso hU) ≪≫
      (homPair f s (w i) (w j)).objObjPreimageIso _
  have c₀ := map_homMk_of_iso hA ((CategoryTheory.Prod.fst _ _).mapIso id')
  have c₁ := map_homMk_of_iso hB ((CategoryTheory.Prod.snd _ _).mapIso id')
  have U₀ := map_homMk_of_iso hA ((CategoryTheory.Prod.fst _ _).mapIso iU)
  have U₁ := map_homMk_of_iso hB ((CategoryTheory.Prod.snd _ _).mapIso iU)
  have hsq : G.map (hoCat.homMk d) ≫ (ζ j).hom = (ζ i).hom ≫ hoCat.homMk U :=
    comp_eq_comp_of_pair w₁ w₂ (Functor.map_preimage _ _) (Functor.map_preimage _ _)
      ((congrArg (· ≫ hoCat.homMk (a j)) c₀).trans (hx.trans (congrArg (_ ≫ ·) U₀.symm)))
      ((congrArg (· ≫ hoCat.homMk (b j)) c₁).trans (hy.trans (congrArg (_ ≫ ·) U₁.symm)))
  refine ⟨objMap (homSpaceMap γ (z i) (z j)) d, objMap (homSpaceMap m (w i) (w j)) U, ?_,
    nonempty_pairFunctor_arr_iso hA hB hC hV id', nonempty_pairFunctor_arr_iso hA hB hC hK iU⟩
  rw [hc, hc]
  exact (congrArg (· ≫ (ρ j).hom) (hoCat.map_map_homMk γ d).symm).trans
    ((map_comp_inv_app_comp w₃ hsq).trans
      (congrArg ((ρ i).hom ≫ ·) (hoCat.map_map_homMk _ U)))

include hA hB hC G w₁ w₂ w₃ in
/-- Transfers to the sides of witnesses, moved along invertible arrows: where composition of the
witnesses takes related 1-morphisms to a related one, so does the functor of pairs. -/
theorem exists_pairTransfer {κ : Type} {T₁ T₂ T₃ : Type*} [Bicategory T₁] [Bicategory T₂]
    [Bicategory T₃] {q₁ : κ → T₁} {q₂ : κ → T₂} {q₃ : κ → T₃} (z : κ → V.Obj) (w : κ → K.Obj)
    (a : ∀ i, (A.homSpace (objMap α (z i)) (objMap f (w i))).Obj)
    (b : ∀ i, (B.homSpace (objMap β (z i)) (objMap s (w i))).Obj)
    (ha : ∀ i, IsIso (hoCat.homMk (a i))) (hb : ∀ i, IsIso (hoCat.homMk (b i)))
    (Φ₁ : HomTransfer q₁ fun i => pt hA (objMap f (w i)))
    (Φ₂ : HomTransfer q₂ fun i => pt hB (objMap s (w i)))
    (Φ₃ : HomTransfer q₃ fun i => pt hC (objMap m (w i)))
    (rel : ∀ i j, (q₁ i ⟶ q₁ j) → (q₂ i ⟶ q₂ j) → (q₃ i ⟶ q₃ j) → Prop)
    (hrel : ∀ i j F F' H, rel i j F F' H →
      Nonempty ((arrBifunctor hA hB hC f s m (pairFunctor f s m hK) (w i) (w j)).obj
        ((Φ₁.equiv i j).functor.obj F, (Φ₂.equiv i j).functor.obj F') ≅
          (Φ₃.equiv i j).functor.obj H)) :
    ∃ (Ψ₁ : HomTransfer q₁ fun i => pt hA (objMap α (z i)))
      (Ψ₂ : HomTransfer q₂ fun i => pt hB (objMap β (z i)))
      (Ψ₃ : HomTransfer q₃ fun i => pt hC (objMap γ (z i))),
      (∀ i j F, IsConjugate ((Ψ₁.equiv i j).functor.obj F) ((Φ₁.equiv i j).functor.obj F)) ∧
      (∀ i j F, IsConjugate ((Ψ₂.equiv i j).functor.obj F) ((Φ₂.equiv i j).functor.obj F)) ∧
      ∀ i j F F' H, rel i j F F' H →
        Nonempty ((arrBifunctor hA hB hC α β γ (pairFunctor α β γ hV) (z i) (z j)).obj
          ((Ψ₁.equiv i j).functor.obj F, (Ψ₂.equiv i j).functor.obj F') ≅
            (Ψ₃.equiv i j).functor.obj H) := by
  obtain ⟨c, hc, hsq⟩ := exists_pairArrows hA hB hC hV hK G w₁ w₂ w₃ z w a b ha hb
  obtain ⟨Ψ₁, h₁, c₁⟩ := exists_conjTransfer hA Φ₁ a ha
  obtain ⟨Ψ₂, h₂, c₂⟩ := exists_conjTransfer hB Φ₂ b hb
  obtain ⟨Ψ₃, h₃, -⟩ := exists_conjTransfer hC Φ₃ c hc
  refine ⟨Ψ₁, Ψ₂, Ψ₃, c₁, c₂, fun i j F F' H hFH => ?_⟩
  obtain ⟨f', ⟨f₀⟩⟩ := exists_arr_iso hA ((Φ₁.equiv i j).functor.obj F)
  obtain ⟨g, ⟨g₀⟩⟩ := exists_arr_iso hB ((Φ₂.equiv i j).functor.obj F')
  obtain ⟨x, hx⟩ := exists_conjArrow hA (ha j) (hoCat.homMk (a i) ≫ hoCat.homMk f')
  obtain ⟨y, hy⟩ := exists_conjArrow hB (hb j) (hoCat.homMk (b i) ≫ hoCat.homMk g)
  obtain ⟨h', h, hh, ⟨v'⟩, ⟨v⟩⟩ := hsq i j x y f' g hx hy
  obtain ⟨i₁⟩ := h₁ i j F f' x ⟨f₀.symm⟩ hx
  obtain ⟨i₂⟩ := h₂ i j F' g y ⟨g₀.symm⟩ hy
  obtain ⟨r⟩ := hrel i j F F' H hFH
  obtain ⟨i₃⟩ := h₃ i j H h h'
    ⟨r.symm ≪≫ Functor.mapIso _ (Iso.prod f₀.symm g₀.symm) ≪≫ v⟩ hh
  exact ⟨Functor.mapIso _ (Iso.prod i₁ i₂) ≪≫ v' ≪≫ i₃.symm⟩

end Pairs

section Fold

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The arrows between two labels of two circles are pairs. -/
theorem isEquivalence_homPair_proj (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj)
    (z z' : ((A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj) :
    (homPair (labelHubMap e (SegalGamma.segalMorphism 2 0))
      (labelHubMap e (SegalGamma.segalMorphism 2 1)) z z').IsEquivalence :=
  isEquivalence_homPair_of_pi ((hA.1 _).homSpace _ _) ((hA.1 _).homSpace _ _)
    (fun β => labelHubMap e (SegalGamma.segalMorphism 2 β))
    (fun K => (IsSymmetricMonoidal.loopGamma (n := 2) (k := 1) hA e).2 2 K) z z'

/-- Induced functors at witnesses over an object named otherwise. -/
theorem exists_inducedHorizontal_at (P : TCPresentation k A) {x : (A.obj (1 : ℕ)).Obj}
    (hx : P.obj (FinTensorCat.vect k) = x) {κ : Type}
    {M N R : κ → FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    (c : ∀ i, FinBimodCat.Composite (M i) (N i) (R i))
    (L : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) →
      ((A.obj (1 : ℕ)).homSpace x x).Obj)
    (hL : ∀ M, L M ≍ P.one M) :
    ∃ (w : κ → ((A.obj (1 : ℕ)).compSpace x x x).Obj)
      (Φ₁ : HomTransfer M fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compFirst x x x) (w i)))
      (Φ₂ : HomTransfer N fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compSecond x x x) (w i)))
      (Φ₃ : HomTransfer R fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap ((A.obj (1 : ℕ)).compComposite x x x) (w i))),
      (∀ i, Nonempty (hoCat.mk (L (M i)) ≅
        hoCat.mk (objMap ((A.obj (1 : ℕ)).compFirst x x x) (w i)))) ∧
      (∀ i, Nonempty (hoCat.mk (L (N i)) ≅
        hoCat.mk (objMap ((A.obj (1 : ℕ)).compSecond x x x) (w i)))) ∧
      (∀ (i j : κ) (F : M i ⟶ M j)
        (f : (((A.obj (1 : ℕ)).homSpace x x).homSpace (L (M i)) (L (M j))).Obj), f ≍ P.two F →
        IsConjugate ((Φ₁.equiv i j).functor.obj F)
          (Colour.arr (isCompleteNFoldSegal_homSpace P.complete x x) f)) ∧
      (∀ (i j : κ) (F : N i ⟶ N j)
        (f : (((A.obj (1 : ℕ)).homSpace x x).homSpace (L (N i)) (L (N j))).Obj), f ≍ P.two F →
        IsConjugate ((Φ₂.equiv i j).functor.obj F)
          (Colour.arr (isCompleteNFoldSegal_homSpace P.complete x x) f)) ∧
      ∀ (i j : κ) (F : M i ⟶ M j) (G : N i ⟶ N j) (H : R i ⟶ R j),
        (c i).IsInduced (c j) F G H →
          Nonempty ((horizontalArr P.complete (w i) (w j)).obj
              ((Φ₁.equiv i j).functor.obj F, (Φ₂.equiv i j).functor.obj G) ≅
            (Φ₃.equiv i j).functor.obj H) := by
  subst hx
  obtain rfl : L = P.one := funext fun M => eq_of_heq (hL M)
  obtain ⟨w, Φ₁, Φ₂, Φ₃, hM, hN, c₁, c₂, h⟩ := exists_inducedHorizontal P c
  refine ⟨w, Φ₁, Φ₂, Φ₃, hM, hN, fun i j F f hf => ?_, fun i j F f hf => ?_, h⟩ <;>
    rw [eq_of_heq hf]
  exacts [c₁ i j F, c₂ i j F]

/-- **The fold at induced functors.** Labels of two circles whose projections are the labels of
the parts of composites give transfers under which the fold takes bimodule functors of the parts
to the functors they induce. -/
theorem exists_inducedFold (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
    (hobj : P.obj (FinTensorCat.vect k) = gammaBase A e (1 : ℕ)) {κ : Type}
    {M N R : κ → FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    (c : ∀ i, FinBimodCat.Composite (M i) (N i) (R i))
    (L : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) →
      ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
    (hL : ∀ M, L M ≍ P.one M)
    (z : κ → ((A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj)
    (hM : ∀ i, Nonempty (hoCat.mk (objMap (labelHubMap e (SegalGamma.segalMorphism 2 0)) (z i)) ≅
      hoCat.mk (L (M i))))
    (hN : ∀ i, Nonempty (hoCat.mk (objMap (labelHubMap e (SegalGamma.segalMorphism 2 1)) (z i)) ≅
      hoCat.mk (L (N i)))) :
    ∃ (Ψ₁ : HomTransfer M fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap (labelHubMap e (SegalGamma.segalMorphism 2 0)) (z i)))
      (Ψ₂ : HomTransfer N fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap (labelHubMap e (SegalGamma.segalMorphism 2 1)) (z i)))
      (Ψ₃ : HomTransfer R fun i => pt (isCompleteNFoldSegal_homSpace P.complete _ _)
        (objMap (labelHubMap e SegalGamma.fold) (z i))),
      (∀ (i j : κ) (F : M i ⟶ M j)
        (f : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
          (L (M i)) (L (M j))).Obj), f ≍ P.two F →
        IsConjugate ((Ψ₁.equiv i j).functor.obj F)
          (Colour.arr (isCompleteNFoldSegal_homSpace P.complete _ _) f)) ∧
      (∀ (i j : κ) (F : N i ⟶ N j)
        (f : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
          (L (N i)) (L (N j))).Obj), f ≍ P.two F →
        IsConjugate ((Ψ₂.equiv i j).functor.obj F)
          (Colour.arr (isCompleteNFoldSegal_homSpace P.complete _ _) f)) ∧
      ∀ (i j : κ) (F : M i ⟶ M j) (G : N i ⟶ N j) (H : R i ⟶ R j),
        (c i).IsInduced (c j) F G H →
          Nonempty ((arrBifunctor _ _ _ (labelHubMap e (SegalGamma.segalMorphism 2 0))
              (labelHubMap e (SegalGamma.segalMorphism 2 1)) (labelHubMap e SegalGamma.fold)
              (pairFunctor _ _ _ (isEquivalence_homPair_proj P.monoidal.1 e)) (z i) (z j)).obj
              ((Ψ₁.equiv i j).functor.obj F, (Ψ₂.equiv i j).functor.obj G) ≅
            (Ψ₃.equiv i j).functor.obj H) := by
  obtain ⟨w, Φ₁, Φ₂, Φ₃, hM', hN', c₁, c₂, hval⟩ := exists_inducedHorizontal_at P hobj c L hL
  let u := gammaBase A e (1 : ℕ)
  have hH := isCompleteNFoldSegal_homSpace P.complete u u
  obtain ⟨G, ⟨w₁⟩, ⟨w₂⟩, ⟨w₃⟩⟩ := exists_foldWitness (n := 1) P.monoidal.1 (fun m => P.monoidal.2 m) e
  have : ((hoCat.map ((A.obj (1 : ℕ)).compFirst u u u)).prod'
      (hoCat.map ((A.obj (1 : ℕ)).compSecond u u u))).IsEquivalence :=
    isEquivalence_prod'_map (P.complete.1.compSpace u u u) hH.1 hH.1 _ _
      fun K => Colour.isWeakEquivalence_compEdges_app P.complete u u u K
  let a := fun i => (hM i).some ≪≫ (hM' i).some
  let b := fun i => (hN i).some ≪≫ (hN' i).some
  choose a' ha' using fun i => hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hH).1 (a i).hom
  choose b' hb' using fun i => hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hH).1 (b i).hom
  obtain ⟨Ψ₁, Ψ₂, Ψ₃, d₁, d₂, h⟩ := exists_pairTransfer hH hH hH
    (isEquivalence_homPair_proj P.monoidal.1 e)
    (Colour.isEquivalence_witnessHomPair P.complete u u u) G w₁ w₂ w₃ z w a' b'
    (fun i => ha' i ▸ (a i).isIso_hom) (fun i => hb' i ▸ (b i).isIso_hom) Φ₁ Φ₂ Φ₃
    (fun i j F F' H => (c i).IsInduced (c j) F F' H) hval
  exact ⟨Ψ₁, Ψ₂, Ψ₃, fun i j F f hf => (d₁ i j F).trans (c₁ i j F f hf),
    fun i j F f hf => (d₂ i j F).trans (c₂ i j F f hf), h⟩

end Fold

end FusionFieldTheory.Handles
