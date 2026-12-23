import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EdgeGroupoid
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignSpace

/-!
# The exchange of two points gives a loop

Let a `Γ`-object of simplicial sets map to one that is weakly equivalent to the sign Picard
groupoid. Two entries of a triple that go to odd components can be exchanged along paths; folding
the triple turns the exchange into a loop, whose sign is `1`, so that the loop is not trivial.

## Main results

* `CobordismGeneral.exists_loop_sign`: the loop.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismGeneral

/-- The exchange of the first two of three points. -/
def swapFirst : @Quiver.Hom SegalGamma _ (3 : ℕ) (3 : ℕ) :=
  InducedCategory.homMk { toFun := (![0, 2, 1, 3] : Fin 4 → Fin 4), map_point := rfl }

/-- The map sending all three points to the one point. -/
def foldAll : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk { toFun := (![0, 1, 1, 1] : Fin 4 → Fin 2), map_point := rfl }

/-- Folding forgets the exchange. -/
theorem swapFirst_comp_foldAll : swapFirst ≫ foldAll = foldAll := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> rfl

/-- The exchange trades the first two projections and keeps the third. -/
theorem swapFirst_comp_segalMorphism (i : Fin 3) :
    swapFirst ≫ SegalGamma.segalMorphism 3 i =
      SegalGamma.segalMorphism 3 (Equiv.swap 0 1 i) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Vertices in one component are joined in the edge groupoid. -/
theorem nonempty_hom_of_π₀_eq {X : SSet.{0}} {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Nonempty (edgeVertex x ⟶ edgeVertex y) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b r =>
    obtain ⟨r⟩ := r
    exact ⟨nerve.homEquiv (r.map (edgeUnit X))⟩
  | refl a => exact ⟨𝟙 _⟩
  | symm a b _ ih => exact ih.map fun p => Groupoid.inv p
  | trans a b c _ _ ih ih' => exact ih.elim fun p => ih'.map fun q => p ≫ q

/-- A map of simplicial sets sends the object at a vertex to the object at its image. -/
theorem edgeMap_obj {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (edgeMap f).obj (edgeVertex x) = edgeVertex (f.app (op ⦋0⦌) x) := by
  have h : f ≫ edgeUnit Y = edgeUnit X ≫ nerveMap (edgeMap f) :=
    (edgeHomEquiv_edgeMap_comp f (𝟭 _)).symm.trans (edgeHomEquiv_comp (𝟭 _) (edgeMap f))
  exact (congrArg (fun t => ((t.app (op ⦋0⦌)) x).obj 0) h).symm

namespace SignWord

/-- A morphism from an odd triple to its exchange gets the sign `1` more when folded. -/
theorem foldAll_swapFirst {w : SignWord 3} (h₀ : parityVec w.letters 0 = 1)
    (h₁ : parityVec w.letters 1 = 1) (e : w ⟶ w.recolour swapFirst.hom.toFun) :
    Hom.sign ((push foldAll.hom.toFun).map e) 0 =
      Hom.sign e 0 + Hom.sign e 1 + Hom.sign e 2 + 1 := by
  have key : w.inversions foldAll.hom.toFun 0 +
      (w.recolour swapFirst.hom.toFun).inversions foldAll.hom.toFun 0 = 1 := by
    rw [inversions, inversions, recolour, pairSum_filterMap, ← pairSum_add,
      pairSum_eq_pairForm (by decide) (by decide)]
    have : parityVec w.letters = ![1, 1, parityVec w.letters 2] := by
      funext j
      fin_cases j <;> simp [h₀, h₁]
    rw [this]
    generalize parityVec w.letters 2 = z
    revert z
    decide
  simp [push, pushHom, gammaPush, foldAll, Fin.sum_univ_three] at key ⊢
  rw [← key]

/-- The folded sign of a morphism from an odd triple to its exchange, in terms of its entries. -/
theorem sign_foldAll_of_eq {w w' : SignWord 3} (h₀ : parityVec w.letters 0 = 1)
    (h₁ : parityVec w.letters 1 = 1) (e : w ⟶ w') (h : w' = w.recolour swapFirst.hom.toFun) :
    Hom.sign ((push foldAll.hom.toFun).map e) 0 =
      Hom.sign ((push (SegalGamma.segalMorphism 3 0).hom.toFun).map e) 0 +
        Hom.sign ((push (SegalGamma.segalMorphism 3 1).hom.toFun).map e) 0 +
          Hom.sign ((push (SegalGamma.segalMorphism 3 2).hom.toFun).map e) 0 + 1 := by
  subst h
  rw [sign_push_segalMorphism, sign_push_segalMorphism, sign_push_segalMorphism]
  exact foldAll_swapFirst h₀ h₁ e

end SignWord

/-- The functor of edge groupoids of the sign groupoid is the groupoid itself. -/
theorem edgeMap_comp_edgeLift_id {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    edgeMap (signNerveGamma.map f) ⋙ edgeLift (𝟙 (nerve (SignWord k))) =
      edgeLift (𝟙 (nerve (SignWord m))) ⋙ SignWord.push f.hom.toFun :=
  (edgeLift_comp (A := SignWord k) (nerveMap (SignWord.push f.hom.toFun)) (𝟙 _)).symm.trans
    ((congrArg (edgeLift (A := SignWord k))
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
        (edgeLift_comp_nerveMap (A := SignWord m) (B := SignWord k) (𝟙 _) _))

/-- The value of a functor to the group of two elements on a morphism. -/
def loopSign {A : Type*} [Category A] (D : A ⥤ SingleObj (Multiplicative (ZMod 2))) {x y : A}
    (f : x ⟶ y) : ZMod 2 :=
  Multiplicative.toAdd (show Multiplicative (ZMod 2) from D.map f)

/-- The values of a functor to the group of two elements add along composites. -/
theorem loopSign_comp {A : Type*} [Category A] (D : A ⥤ SingleObj (Multiplicative (ZMod 2)))
    {x y z : A} (f : x ⟶ y) (g : y ⟶ z) : loopSign D (f ≫ g) = loopSign D f + loopSign D g :=
  (congrArg (fun p => Multiplicative.toAdd (show Multiplicative (ZMod 2) from p))
    (D.map_comp f g)).trans (add_comm _ _)

/-- Identities have value `0`. -/
theorem loopSign_id {A : Type*} [Category A] (D : A ⥤ SingleObj (Multiplicative (ZMod 2)))
    (x : A) : loopSign D (𝟙 x) = 0 :=
  congrArg (fun p => Multiplicative.toAdd (show Multiplicative (ZMod 2) from p)) (D.map_id x)

/-- Transports have value `0`. -/
theorem loopSign_eqToHom {A : Type*} [Category A] (D : A ⥤ SingleObj (Multiplicative (ZMod 2)))
    {x y : A} (h : x = y) : loopSign D (eqToHom h) = 0 := by
  subst h
  exact loopSign_id D x

/-- Equal functors have equal values. -/
theorem loopSign_map_congr {C A : Type*} [Category C] [Category A]
    (D : A ⥤ SingleObj (Multiplicative (ZMod 2))) {F F' : C ⥤ A} (h : F = F') {x y : C}
    (f : x ⟶ y) : loopSign D (F.map f) = loopSign D (F'.map f) := by
  subst h
  rfl

/-- The sign as a functor to the group of two elements. -/
def signFunctor : SignWord 1 ⥤ SingleObj (Multiplicative (ZMod 2)) where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd (SignWord.Hom.sign f 0)
  map_id _ := rfl
  map_comp f g := congrArg Multiplicative.ofAdd
    ((congrFun (SignWord.sign_comp f g) 0).trans (add_comm _ _))

/-- The sign of a word transposed to the edge groupoid of its nerve. -/
abbrev signEdge : EdgeGroupoid (nerve (SignWord 1)) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  edgeLift (𝟙 (nerve (SignWord 1))) ⋙ signFunctor

/-- A functor carried along an equivalence changes its values on images by a coboundary. -/
theorem loopSign_inv_comp {A A' : Type*} [Category A] [Category A'] (W : A ⥤ A') [W.IsEquivalence]
    (D : A ⥤ SingleObj (Multiplicative (ZMod 2))) {x y : A} (f : x ⟶ y) :
    loopSign (W.inv ⋙ D) (W.map f) = loopSign D f +
      loopSign D (W.asEquivalence.unitIso.hom.app x) +
        loopSign D (W.asEquivalence.unitIso.hom.app y) := by
  have n : loopSign D _ = loopSign D _ :=
    congrArg (fun p => loopSign D p) (W.asEquivalence.unitIso.hom.naturality f)
  rw [loopSign_comp, loopSign_comp] at n
  change loopSign D f + _ = _ + loopSign (W.inv ⋙ D) (W.map f) at n
  rw [add_assoc, add_comm (loopSign D (W.asEquivalence.unitIso.hom.app x)), ← add_assoc, n,
    add_comm (loopSign D _), add_assoc, CharTwo.add_self_eq_zero, add_zero]

section Naturality

variable {F F' : SegalGamma ⥤ SSet.{0}} (α : F ⟶ F') {m k l : ℕ}
  (f : @Quiver.Hom SegalGamma _ m k) (g : @Quiver.Hom SegalGamma _ k l)

/-- Natural maps give commuting functors of edge groupoids. -/
theorem edgeMap_naturality :
    edgeMap (F.map f) ⋙ edgeMap (α.app k) = edgeMap (α.app m) ⋙ edgeMap (F'.map f) :=
  ((edgeMap_comp _ _).symm.trans (congrArg edgeMap (α.naturality f))).trans (edgeMap_comp _ _)

/-- The functors of edge groupoids of a diagram compose. -/
theorem edgeMap_map_comp :
    edgeMap (F.map f) ⋙ edgeMap (F.map g) = edgeMap (F.map (f ≫ g)) :=
  (edgeMap_comp _ _).symm.trans (congrArg edgeMap (F.map_comp f g).symm)

end Naturality

variable {B G : SegalGamma ⥤ SSet.{0}}

/-- The coboundary by which the transported sign differs from the sign. -/
abbrev signShift (w : signNerveGamma ⟶ G) [(edgeMap (w.app (1 : ℕ))).IsEquivalence]
    (x : EdgeGroupoid (nerve (SignWord 1))) : ZMod 2 :=
  loopSign signEdge ((edgeMap (w.app (1 : ℕ))).asEquivalence.unitIso.hom.app x)

/-- The transported sign, on the edge groupoid of the model. -/
abbrev modelSign (w : signNerveGamma ⟶ G) [(edgeMap (w.app (1 : ℕ))).IsEquivalence] :
    EdgeGroupoid (G.obj (1 : ℕ)) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  (edgeMap (w.app (1 : ℕ))).inv ⋙ signEdge

/-- The transported sign of the image of a morphism of triples under a map to one point. -/
theorem loopSign_modelSign_map (w : signNerveGamma ⟶ G) [(edgeMap (w.app (1 : ℕ))).IsEquivalence]
    (f : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)) {q q' : EdgeGroupoid (nerve (SignWord 3))}
    (t : q ⟶ q') :
    loopSign (modelSign w) ((edgeMap (G.map f)).map ((edgeMap (w.app (3 : ℕ))).map t)) =
      SignWord.Hom.sign
          ((SignWord.push f.hom.toFun).map ((edgeLift (𝟙 (nerve (SignWord 3)))).map t)) 0 +
        signShift w ((edgeMap (signNerveGamma.map f)).obj q) +
          signShift w ((edgeMap (signNerveGamma.map f)).obj q') := by
  refine (loopSign_map_congr _ (edgeMap_naturality w f) t).symm.trans ?_
  refine (loopSign_inv_comp (edgeMap (w.app (1 : ℕ))) signEdge
    ((edgeMap (signNerveGamma.map f)).map t)).trans ?_
  refine congrArg (· + _ + _) ?_
  exact loopSign_map_congr signFunctor (edgeMap_comp_edgeLift_id f) t

/-- The transported sign of the image of an exchange. -/
theorem loopSign_modelSign_exchange (β : B ⟶ G) (w : signNerveGamma ⟶ G)
    [(edgeMap (w.app (1 : ℕ))).IsEquivalence] (f : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ))
    {u u' : EdgeGroupoid (B.obj (3 : ℕ))} {q : EdgeGroupoid (nerve (SignWord 3))} (e : u ⟶ u')
    (κ : (edgeMap (w.app (3 : ℕ))).obj q ≅ (edgeMap (β.app (3 : ℕ))).obj u)
    (h : (edgeMap (β.app (3 : ℕ))).obj u' =
      (edgeMap (G.map swapFirst)).obj ((edgeMap (β.app (3 : ℕ))).obj u))
    (h' : (edgeMap (G.map swapFirst)).obj ((edgeMap (w.app (3 : ℕ))).obj q) =
      (edgeMap (w.app (3 : ℕ))).obj ((edgeMap (signNerveGamma.map swapFirst)).obj q)) :
    loopSign (modelSign w) ((edgeMap (G.map f)).map (κ.hom ≫ (edgeMap (β.app (3 : ℕ))).map e ≫
        eqToHom h ≫ (edgeMap (G.map swapFirst)).map κ.inv ≫ eqToHom h')) =
      loopSign (modelSign w) ((edgeMap (G.map f)).map κ.hom) +
        loopSign (edgeMap (β.app (1 : ℕ)) ⋙ modelSign w) ((edgeMap (B.map f)).map e) +
          loopSign (modelSign w) ((edgeMap (G.map (swapFirst ≫ f))).map κ.hom) := by
  simp only [Functor.map_comp, eqToHom_map, loopSign_comp, loopSign_eqToHom, zero_add, add_zero]
  rw [← add_assoc]
  refine congrArg₂ (fun x y => x + y) (congrArg₂ (fun x y => x + y) rfl ?_) ?_
  · exact (loopSign_map_congr _ (edgeMap_naturality β f) e).symm
  · refine (loopSign_map_congr _ (edgeMap_map_comp swapFirst f) κ.inv).trans ?_
    refine (CharTwo.add_eq_zero.1 ?_).symm
    refine (loopSign_comp _ _ _).symm.trans ?_
    refine (congrArg (fun p => loopSign _ p) (((edgeMap _).map_comp κ.hom κ.inv).symm.trans
      ((congrArg (fun p => (edgeMap _).map p) κ.hom_inv_id).trans
        ((edgeMap _).map_id _)))).trans ?_
    exact loopSign_id _ _

/-- An entry that is joined to the letter has odd parity. -/
theorem parityVec_eq_one_of_hom (w : signNerveGamma ⟶ G) [(edgeMap (w.app (1 : ℕ))).IsEquivalence]
    {q : EdgeGroupoid (nerve (SignWord 3))} (i : Fin 3)
    (p : (edgeMap (G.map (SegalGamma.segalMorphism 3 i))).obj ((edgeMap (w.app (3 : ℕ))).obj q) ⟶
      edgeVertex ((w.app (1 : ℕ)).app (op ⦋0⦌) (signVertex (⟨[0]⟩ : SignWord 1)))) :
    parityVec ((edgeLift (𝟙 (nerve (SignWord 3)))).obj q).letters i = 1 := by
  obtain ⟨r, -⟩ := (edgeMap (w.app (1 : ℕ))).map_surjective
    (eqToHom (Functor.congr_obj (edgeMap_naturality w (SegalGamma.segalMorphism 3 i)) q) ≫ p ≫
      eqToHom (edgeMap_obj (w.app (1 : ℕ)) (signVertex (⟨[0]⟩ : SignWord 1))).symm)
  have hpar := SignWord.Hom.parity ((edgeLift (𝟙 (nerve (SignWord 1)))).map r)
  have hobj : (edgeLift (𝟙 (nerve (SignWord 1)))).obj 
      (edgeVertex (signVertex (⟨[0]⟩ : SignWord 1))) =
      ⟨[0]⟩ :=
    congrArg (fun t => ((t.app (op ⦋0⦌)) (signVertex (⟨[0]⟩ : SignWord 1))).obj 0)
      (edgeUnit_comp_nerveMap_edgeLift (𝟙 (nerve (SignWord 1))))
  have hq := Functor.congr_obj (edgeMap_comp_edgeLift_id (SegalGamma.segalMorphism 3 i)) q
  rw [← SignWord.parityVec_segalMorphism 3 i]
  exact (congrArg (fun w : SignWord 1 => parityVec w.letters 0) hq).symm.trans
    ((congrFun hpar 0).trans (congrArg (fun w : SignWord 1 => parityVec w.letters 0) hobj))

/-- **The exchange of two odd points folds to a loop with sign `1`.** -/
theorem exists_loop_sign (β : B ⟶ G) (w : signNerveGamma ⟶ G)
    (hw : ∀ m : ℕ, IsWeakEquivalence (w.app m)) (u : (B.obj (3 : ℕ)) _⦋0⦌)
    (hu : ∀ i : Fin 3, i ≠ 2 → SSet.π₀.mk ((β.app (1 : ℕ)).app (op ⦋0⦌)
        ((B.map (SegalGamma.segalMorphism 3 i)).app (op ⦋0⦌) u)) =
      SSet.π₀.mk ((w.app (1 : ℕ)).app (op ⦋0⦌) (signVertex (⟨[0]⟩ : SignWord 1))))
    (e : edgeVertex u ⟶ edgeVertex ((B.map swapFirst).app (op ⦋0⦌) u))
    (h : ∀ D : EdgeGroupoid (B.obj (1 : ℕ)) ⥤ SingleObj (Multiplicative (ZMod 2)),
      loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 0))).map e) +
          loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 1))).map e) = 0 ∧
        loopSign D ((edgeMap (B.map (SegalGamma.segalMorphism 3 2))).map e) = 0) :
    ∃ D : EdgeGroupoid (B.obj (1 : ℕ)) ⥤ SingleObj (Multiplicative (ZMod 2)),
      loopSign D ((edgeMap (B.map foldAll)).map e) ≠ 0 := by
  have hW₁ := isEquivalence_edgeMap (hw 1)
  have hW₃ := isEquivalence_edgeMap (hw 3)
  refine ⟨edgeMap (β.app (1 : ℕ)) ⋙ modelSign w, fun hd => ?_⟩
  obtain ⟨q, ⟨κ⟩⟩ := hW₃.essSurj.mem_essImage ((edgeMap (β.app (3 : ℕ))).obj (edgeVertex u))
  have hb : (edgeMap (β.app (3 : ℕ))).obj (edgeVertex ((B.map swapFirst).app (op ⦋0⦌) u)) =
      (edgeMap (G.map swapFirst)).obj ((edgeMap (β.app (3 : ℕ))).obj (edgeVertex u)) :=
    (congrArg _ (edgeMap_obj _ u).symm).trans
      (Functor.congr_obj (edgeMap_naturality β swapFirst) (edgeVertex u))
  obtain ⟨t, ht⟩ := (edgeMap (w.app (3 : ℕ))).map_surjective
    (κ.hom ≫ (edgeMap (β.app (3 : ℕ))).map e ≫ eqToHom hb ≫
      (edgeMap (G.map swapFirst)).map κ.inv ≫
        eqToHom (Functor.congr_obj (edgeMap_naturality w swapFirst) q).symm)
  have key (f : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)) := by
    have h1 := loopSign_modelSign_map w f t
    rw [ht, loopSign_modelSign_exchange β w f e κ hb,
      show (edgeMap (signNerveGamma.map f)).obj ((edgeMap (signNerveGamma.map swapFirst)).obj q) =
        (edgeMap (signNerveGamma.map (swapFirst ≫ f))).obj q from
      Functor.congr_obj (edgeMap_map_comp swapFirst f) q] at h1
    exact h1
  have odd (i : Fin 3) (hi : i ≠ 2) :
      parityVec ((edgeLift (𝟙 (nerve (SignWord 3)))).obj q).letters i = 1 := by
    obtain ⟨p⟩ := nonempty_hom_of_π₀_eq (hu i hi)
    refine parityVec_eq_one_of_hom w i
      ((edgeMap (G.map (SegalGamma.segalMorphism 3 i))).map κ.hom ≫ eqToHom ?_ ≫ p)
    exact (Functor.congr_obj (edgeMap_naturality β _) (edgeVertex u)).symm.trans
      ((congrArg _ (edgeMap_obj _ u)).trans (edgeMap_obj _ _))
  have hsw := SignWord.sign_foldAll_of_eq (odd 0 (by decide)) (odd 1 (by decide))
    ((edgeLift (𝟙 (nerve (SignWord 3)))).map t)
    (Functor.congr_obj (edgeMap_comp_edgeLift_id swapFirst) q)
  obtain ⟨h01, h2⟩ := h (edgeMap (β.app (1 : ℕ)) ⋙ modelSign w)
  have k0 := key (SegalGamma.segalMorphism 3 0)
  have k1 := key (SegalGamma.segalMorphism 3 1)
  have k2 := key (SegalGamma.segalMorphism 3 2)
  have kμ := key foldAll
  rw [swapFirst_comp_segalMorphism] at k0 k1 k2
  rw [swapFirst_comp_foldAll] at kμ
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at k0 k1 k2
  grind

end CobordismGeneral
