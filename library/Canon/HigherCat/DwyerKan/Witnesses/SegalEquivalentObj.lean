import Canon.HigherCat.CompositionFunctor
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HomSpaceKan

/-!
# Equivalent objects of n-fold Segal spaces

In an n-fold Segal space, complete or not, equivalence of objects is an equivalence relation and
a Dwyer–Kan equivalence between two n-fold Segal spaces reflects it. The two statements are
proved together by induction on `n`: they make composition of the classes of arrows well
defined, one level down, because the space of composition witnesses maps by a levelwise weak
homotopy equivalence, which is a Dwyer–Kan equivalence, to the product of two spaces of arrows.

## Main statements

* `HigherCat.IsEquivalentObj.trans_of_isNFoldSegal`
* `HigherCat.IsDwyerKanEquivalence.isEquivalentObj_of_map_of_isNFoldSegal`
* `HigherCat.equivalence_isEquivalentObj`
* `HigherCat.IsDwyerKanEquivalence.bijective_quot_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The levels of an (n+1)-fold Segal space are Kan complexes. -/
theorem IsNFoldSegal.kanComplex_level {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex (X.obj K) :=
  hX.1.kanComplex_obj 0 K.unop

/-- The levels `X_{m, 0, …, 0}` of an (n+1)-fold Segal space form a Segal space. -/
theorem IsNFoldSegal.isSegalSpace_zeroSlice {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) : IsSegalSpace X.zeroSlice := by
  rw [← slice_zero_zeroIndex]
  exact hX.1 0 _

/-- The composition witnesses over three objects of an (n+1)-fold Segal space form an n-fold
Segal space. -/
theorem IsNFoldSegal.compSpace {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (x y z : X.Obj) : IsNFoldSegal (X.compSpace x y z) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋2⦌)
    (isNFoldSegal_tensor (hX.curry_obj ⦋0⦌)
      (isNFoldSegal_tensor (hX.curry_obj ⦋0⦌) (hX.curry_obj ⦋0⦌)))
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The levels of the space of composition witnesses over three objects are Kan complexes when
those of the space are. -/
theorem kanComplex_compSpace_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y z : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((X.compSpace x y z).obj K) := by
  have : SSet.KanComplex ((X.curry _⦋2⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

/-- Two objects of the space of arrows of an (n+1)-fold Segal space in one path component have
the same class. -/
theorem quot_mk_homSpace_eq_of_π₀_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) {x y : X.Obj} {p q : (X.homSpace x y).Obj}
    (h : (SSet.π₀.mk p : SSet.π₀ ((X.homSpace x y).obj (op (zeroIndex n)))) = SSet.π₀.mk q) :
    Quot.mk (IsEquivalentObj (X.homSpace x y)) p = Quot.mk _ q := by
  have := kanComplex_homSpace_obj hX.kanComplex_level x y (op (zeroIndex n))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  exact Quot.sound (isEquivalentObj_of_edge _ e)

/-- The class of a composite arrow depends only on the classes of the two arrows composed, in an
(n+1)-fold Segal space, once equivalence of objects is transitive and is reflected by
Dwyer–Kan equivalences one level down. -/
theorem quot_mk_compComposite_eq_of
    (hT : ∀ W : NUpleSimplicialSpace.{u} n, IsNFoldSegal W →
      ∀ {a b c : W.Obj}, IsEquivalentObj W a b → IsEquivalentObj W b c → IsEquivalentObj W a c)
    (hR : ∀ {V W : NUpleSimplicialSpace.{u} n} (f : V ⟶ W), IsDwyerKanEquivalence f →
      IsNFoldSegal V → IsNFoldSegal W →
      ∀ {a b : V.Obj}, IsEquivalentObj W (objMap f a) (objMap f b) → IsEquivalentObj V a b)
    {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) {x y z : X.Obj}
    (t t' : (X.compSpace x y z).Obj)
    (h₁ : Quot.mk (IsEquivalentObj (X.homSpace x y)) (objMap (X.compFirst x y z) t) =
      Quot.mk _ (objMap (X.compFirst x y z) t'))
    (h₂ : Quot.mk (IsEquivalentObj (X.homSpace y z)) (objMap (X.compSecond x y z) t) =
      Quot.mk _ (objMap (X.compSecond x y z) t')) :
    Quot.mk (IsEquivalentObj (X.homSpace x z)) (objMap (X.compComposite x y z) t) =
      Quot.mk _ (objMap (X.compComposite x y z) t') := by
  have heqv : ∀ a b : X.Obj, Equivalence (IsEquivalentObj (X.homSpace a b)) := fun a b =>
    ⟨IsEquivalentObj.refl _, IsEquivalentObj.symm, hT _ (hX.homSpace a b)⟩
  have hw : ∀ K, IsWeakEquivalence ((X.compEdges x y z).app K) := fun K => by
    let S := X.curry ⋙ (evaluation _ _).obj K
    have h : IsSegalSpace S := hX.1.isSegalSpace_curry_comp_evaluation K.unop
    let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
      (X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
    have := h.1 0
    have := h.1 1
    have := h.1 2
    have key : IsWeakEquivalence (lift (compSpace.first S (p x) (p y) (p z))
        (compSpace.second S (p x) (p y) (p z))) :=
      isWeakEquivalence_lift_hoPullback_map_δ S h.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
    exact key
  have kT : ∀ K, SSet.KanComplex ((X.homSpace x y ⊗ X.homSpace y z).obj K) := fun K =>
    have := kanComplex_homSpace_obj hX.kanComplex_level x y K
    have := kanComplex_homSpace_obj hX.kanComplex_level y z K
    kanComplex_tensor _ _
  have e : IsEquivalentObj (X.homSpace x y ⊗ X.homSpace y z) (objMap (X.compEdges x y z) t)
      (objMap (X.compEdges x y z) t') :=
    (isEquivalentObj_tensor_iff _ _ _ _ _ _).2
      ⟨((heqv x y).quot_mk_eq_iff _ _).1 h₁, ((heqv y z).quot_mk_eq_iff _ _).1 h₂⟩
  exact Quot.sound (IsEquivalentObj.map (X.compComposite x y z)
    (hR (X.compEdges x y z) (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (kanComplex_compSpace_obj hX.kanComplex_level x y z) kT hw)
      (hX.compSpace x y z) (isNFoldSegal_tensor (hX.homSpace x y) (hX.homSpace y z)) e))

/-- Composable arrows of an (n+1)-fold Segal space are the two short edges of a composition
witness, up to path components. -/
theorem exists_compSpace_π₀_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    {x y z : X.Obj} (p : (X.homSpace x y).Obj) (q : (X.homSpace y z).Obj) :
    ∃ t : (X.compSpace x y z).Obj,
      (SSet.π₀.mk (objMap (X.compFirst x y z) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) = SSet.π₀.mk p ∧
      (SSet.π₀.mk (objMap (X.compSecond x y z) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))) = SSet.π₀.mk q := by
  obtain ⟨w, ⟨t, e₁, e₂, -⟩, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    hX.isSegalSpace_zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
    (SSet.π₀.mk p) (SSet.π₀.mk q)
  exact ⟨t, e₁, e₂⟩

/-- Associativity of composition in an (n+1)-fold Segal space, on path components: if `tP`
composes two arrows, `tQ` their composite with a third, `tR` the second with the third, and `tS`
the first with that, then `tQ` and `tS` have composite arrows in one path component. -/
theorem π₀_mk_compComposite_assoc {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    {a b c d : X.Obj} (tP : (X.compSpace a b c).Obj) (tQ : (X.compSpace a c d).Obj)
    (tR : (X.compSpace b c d).Obj) (tS : (X.compSpace a b d).Obj)
    (h₁ : (SSet.π₀.mk (objMap (X.compFirst a c d) tQ) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero c))) =
        SSet.π₀.mk (objMap (X.compComposite a b c) tP))
    (h₂ : (SSet.π₀.mk (objMap (X.compSecond a b c) tP) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero c))) =
        SSet.π₀.mk (objMap (X.compFirst b c d) tR))
    (h₃ : (SSet.π₀.mk (objMap (X.compSecond a c d) tQ) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero c) (X.objZero d))) =
        SSet.π₀.mk (objMap (X.compSecond b c d) tR))
    (h₄ : (SSet.π₀.mk (objMap (X.compFirst a b d) tS) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) =
        SSet.π₀.mk (objMap (X.compFirst a b c) tP))
    (h₅ : (SSet.π₀.mk (objMap (X.compSecond a b d) tS) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero d))) =
        SSet.π₀.mk (objMap (X.compComposite b c d) tR)) :
    (SSet.π₀.mk (objMap (X.compComposite a b d) tS) :
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero d))) =
        SSet.π₀.mk (objMap (X.compComposite a c d) tQ) := by
  obtain ⟨u, hu⟩ : ∃ u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b)),
      SSet.π₀.mk (objMap (X.compFirst a b c) tP) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero c)),
      SSet.π₀.mk (objMap (X.compFirst b c d) tR) = v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero c) (X.objZero d)),
      SSet.π₀.mk (objMap (X.compSecond b c d) tR) = w := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero c)),
      SSet.π₀.mk (objMap (X.compComposite a b c) tP) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero d)),
      SSet.π₀.mk (objMap (X.compComposite a c d) tQ) = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero d)),
      SSet.π₀.mk (objMap (X.compComposite b c d) tR) = r := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero d)),
      SSet.π₀.mk (objMap (X.compComposite a b d) tS) = q' := ⟨_, rfl⟩
  have hP : IsComposite X.zeroSlice u v p := ⟨tP, hu, h₂.trans hv, hp⟩
  have hQ : IsComposite X.zeroSlice p w q := ⟨tQ, h₁.trans hp, h₃.trans hw, hq⟩
  have hR : IsComposite X.zeroSlice v w r := ⟨tR, hv, hw, hr⟩
  have hS : IsComposite X.zeroSlice u r q' := ⟨tS, h₄.trans hu, h₅.trans hr, hq'⟩
  exact hq'.trans (((existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    hX.isSegalSpace_zeroSlice u r).unique hS
      (isComposite_assoc_of_isSegalSpace X.zeroSlice hX.isSegalSpace_zeroSlice hP hQ hR)).trans
    hq.symm)

/-- The identity arrow is a left unit, on path components, for the composition of an
(n+1)-fold Segal space. -/
theorem exists_compSpace_idHom_left {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    {a b : X.Obj} (p : (X.homSpace a b).Obj) :
    ∃ t : (X.compSpace a a b).Obj,
      (SSet.π₀.mk (objMap (X.compFirst a a b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero a))) =
          SSet.π₀.mk (X.idHom a) ∧
      (SSet.π₀.mk (objMap (X.compSecond a a b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p ∧
      (SSet.π₀.mk (objMap (X.compComposite a a b) t) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) = SSet.π₀.mk p := by
  obtain ⟨t, e₁, e₂, e₃⟩ := isComposite_idPoint_left X.zeroSlice
    (hX.isSegalSpace_zeroSlice.1 0) (x := X.objZero a) (y := X.objZero b) (SSet.π₀.mk p)
  exact ⟨t, e₁.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint a)).symm, e₂, e₃⟩

/-- Composition of the classes of arrows is associative and unital enough for equivalence of
objects to compose: if `t₁` exhibits a pair of arrows between `a` and `b` with composite an
identity, `t₂` such a pair between `b` and `c`, and `t₁₂`, `t₂₁` compose them, then the two
composites between `a` and `c` compose to the identity of `a`. -/
theorem exists_compSpace_quot_mk_eq_idHom
    (hT : ∀ W : NUpleSimplicialSpace.{u} n, IsNFoldSegal W →
      ∀ {a b c : W.Obj}, IsEquivalentObj W a b → IsEquivalentObj W b c → IsEquivalentObj W a c)
    (hR : ∀ {V W : NUpleSimplicialSpace.{u} n} (f : V ⟶ W), IsDwyerKanEquivalence f →
      IsNFoldSegal V → IsNFoldSegal W →
      ∀ {a b : V.Obj}, IsEquivalentObj W (objMap f a) (objMap f b) → IsEquivalentObj V a b)
    {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) {a b c : X.Obj}
    (t₁ : (X.compSpace a b a).Obj) (t₂ : (X.compSpace b c b).Obj)
    (t₁₂ : (X.compSpace a b c).Obj) (t₂₁ : (X.compSpace c b a).Obj)
    (i₁ : Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t₁) =
      Quot.mk _ (X.idHom a))
    (i₂ : Quot.mk (IsEquivalentObj (X.homSpace b b)) (objMap (X.compComposite b c b) t₂) =
      Quot.mk _ (X.idHom b))
    (a₁ : Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b c) t₁₂) =
      Quot.mk _ (objMap (X.compFirst a b a) t₁))
    (a₂ : Quot.mk (IsEquivalentObj (X.homSpace b c)) (objMap (X.compSecond a b c) t₁₂) =
      Quot.mk _ (objMap (X.compFirst b c b) t₂))
    (b₁ : Quot.mk (IsEquivalentObj (X.homSpace c b)) (objMap (X.compFirst c b a) t₂₁) =
      Quot.mk _ (objMap (X.compSecond b c b) t₂))
    (b₂ : Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond c b a) t₂₁) =
      Quot.mk _ (objMap (X.compSecond a b a) t₁)) :
    ∃ t : (X.compSpace a c a).Obj,
      Quot.mk (IsEquivalentObj (X.homSpace a c)) (objMap (X.compFirst a c a) t) =
      Quot.mk _ (objMap (X.compComposite a b c) t₁₂) ∧
      Quot.mk (IsEquivalentObj (X.homSpace c a)) (objMap (X.compSecond a c a) t) =
      Quot.mk _ (objMap (X.compComposite c b a) t₂₁) ∧
      Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a c a) t) =
      Quot.mk _ (X.idHom a) := by
  have hs := fun {x y : X.Obj} {p q : (X.homSpace x y).Obj} =>
    quot_mk_homSpace_eq_of_π₀_mk_eq hX (x := x) (y := y) (p := p) (q := q)
  have huniq := fun {x y z : X.Obj} (s s' : (X.compSpace x y z).Obj) =>
    quot_mk_compComposite_eq_of hT hR hX s s'
  obtain ⟨t, e₁, e₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite a b c) t₁₂)
    (objMap (X.compComposite c b a) t₂₁)
  refine ⟨t, hs e₁, hs e₂, ?_⟩
  obtain ⟨tA, eA₁, eA₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compSecond a b c) t₁₂)
    (objMap (X.compFirst c b a) t₂₁)
  obtain ⟨tB, eB₁, eB₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite b c b) tA)
    (objMap (X.compSecond c b a) t₂₁)
  obtain ⟨tC, eC₁, eC₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compSecond a b c) t₁₂)
    (objMap (X.compComposite c b a) t₂₁)
  obtain ⟨tF, eF₁, eF₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst a b c) t₁₂)
    (objMap (X.compComposite b c a) tC)
  obtain ⟨tI, eI₁, eI₂, eI₃⟩ := exists_compSpace_idHom_left hX (objMap (X.compSecond c b a) t₂₁)
  have eC := π₀_mk_compComposite_assoc hX tA tB t₂₁ tC eB₁ eA₂ eB₂ (eC₁.trans eA₁.symm) eC₂
  have eF := π₀_mk_compComposite_assoc hX t₁₂ t tC tF e₁ eC₁.symm (e₂.trans eC₂.symm) eF₁ eF₂
  have hA : Quot.mk (IsEquivalentObj (X.homSpace b b)) (objMap (X.compComposite b c b) tA) =
      Quot.mk _ (X.idHom b) :=
    (huniq tA t₂ ((hs eA₁).trans a₂) ((hs eA₂).trans b₁)).trans i₂
  have hB : Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compComposite b b a) tB) =
      Quot.mk _ (objMap (X.compSecond c b a) t₂₁) :=
    (huniq tB tI ((hs eB₁).trans (hA.trans (hs eI₁).symm))
      ((hs eB₂).trans (hs eI₂).symm)).trans (hs eI₃)
  exact (hs eF).symm.trans ((huniq tF t₁ ((hs eF₁).trans a₁)
    ((hs eF₂).trans ((hs eC).trans (hB.trans b₂)))).trans i₁)

/-- In an n-fold Segal space equivalence of objects is transitive, and a Dwyer–Kan equivalence
of n-fold Segal spaces reflects it. -/
theorem isEquivalentObj_trans_and_of_map : ∀ n : ℕ,
    (∀ X : NUpleSimplicialSpace.{u} n, IsNFoldSegal X →
      ∀ {x y z : X.Obj}, IsEquivalentObj X x y → IsEquivalentObj X y z → IsEquivalentObj X x z) ∧
    (∀ {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y), IsDwyerKanEquivalence f →
      IsNFoldSegal X → IsNFoldSegal Y →
      ∀ {x x' : X.Obj}, IsEquivalentObj Y (objMap f x) (objMap f x') → IsEquivalentObj X x x')
  | 0 => ⟨fun _ _ _ _ _ h h' => Eq.trans h h',
      fun _ hf _ _ _ _ h => (IsWeakEquivalence.bijective_mapπ₀ hf).1 h⟩
  | n + 1 => by
    obtain ⟨hT, hR⟩ := isEquivalentObj_trans_and_of_map n
    have huniq := fun {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) {x y z : X.Obj}
      (t t' : (X.compSpace x y z).Obj) => quot_mk_compComposite_eq_of hT @hR hX t t'
    constructor
    · intro X hX x y z hxy hyz
      have hs := fun {a b : X.Obj} {p q : (X.homSpace a b).Obj} =>
        quot_mk_homSpace_eq_of_π₀_mk_eq hX (x := a) (y := b) (p := p) (q := q)
      obtain ⟨_, _, ⟨t₁, rfl, rfl, h3⟩, ⟨t₁', g1, g2, g3⟩⟩ := hxy
      obtain ⟨_, _, ⟨t₂, rfl, rfl, h6⟩, ⟨t₂', g4, g5, g6⟩⟩ := hyz
      obtain ⟨s, es₁, es₂⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst x y x) t₁)
        (objMap (X.compFirst y z y) t₂)
      obtain ⟨s', es₁', es₂'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compSecond y z y) t₂)
        (objMap (X.compSecond x y x) t₁)
      exact ⟨Quot.mk _ (objMap (X.compComposite x y z) s),
        Quot.mk _ (objMap (X.compComposite z y x) s'),
        exists_compSpace_quot_mk_eq_idHom hT @hR hX t₁ t₂ s s' h3 h6 (hs es₁) (hs es₂) (hs es₁')
          (hs es₂'),
        exists_compSpace_quot_mk_eq_idHom hT @hR hX t₂' t₁' s' s g6 g3 ((hs es₁').trans g4.symm)
          ((hs es₂').trans g1.symm)
          ((hs es₁).trans g2.symm) ((hs es₂).trans g5.symm)⟩
    · intro X Y f hf hX hY x x' h
      have key : ∀ (a b : X.Obj) (p : (X.homSpace a b).Obj) (q : (X.homSpace b a).Obj)
          (t' : (Y.compSpace (objMap f a) (objMap f b) (objMap f a)).Obj),
          Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compFirst _ _ _) t') =
            Quot.mk _ (objMap (homSpaceMap f a b) p) →
          Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compSecond _ _ _) t') =
            Quot.mk _ (objMap (homSpaceMap f b a) q) →
          Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compComposite _ _ _) t') =
            Quot.mk _ (Y.idHom (objMap f a)) →
          ∃ t : (X.compSpace a b a).Obj,
            Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) =
              Quot.mk _ p ∧
            Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) =
              Quot.mk _ q ∧
            Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t) =
              Quot.mk _ (X.idHom a) := by
        intro a b p q t' h1 h2 h3
        obtain ⟨t, e₁, e₂⟩ := exists_compSpace_π₀_mk_eq hX p q
        have e₁' := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₁
        have e₂' := quot_mk_homSpace_eq_of_π₀_mk_eq hX e₂
        refine ⟨t, e₁', e₂', Quot.sound (hR _ (hf.2 a a) (hX.homSpace a a) (hY.homSpace _ _) ?_)⟩
        have heY : Equivalence (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f a))) :=
          ⟨IsEquivalentObj.refl _, IsEquivalentObj.symm, hT _ (hY.homSpace _ _)⟩
        refine (heY.quot_mk_eq_iff _ _).1 ?_
        rw [objMap_homSpaceMap_idHom]
        refine Eq.trans ?_ h3
        refine Eq.trans (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
          (compSpaceMap_comp_compComposite f a b a)).symm) ?_
        refine huniq hY (objMap (compSpaceMap f a b a) t) t' ?_ ?_
        · refine (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
            (compSpaceMap_comp_compFirst f a b a))).trans (Eq.trans ?_ h1.symm)
          exact congrArg (Quot.map (objMap (homSpaceMap f a b))
            fun _ _ => IsEquivalentObj.map _) e₁'
        · refine (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
            (compSpaceMap_comp_compSecond f a b a))).trans (Eq.trans ?_ h2.symm)
          exact congrArg (Quot.map (objMap (homSpaceMap f b a))
            fun _ _ => IsEquivalentObj.map _) e₂'
      obtain ⟨u', v', ⟨t₁, h1, h2, h3⟩, ⟨t₂, h1', h2', h3'⟩⟩ := h
      obtain ⟨u, rfl⟩ := (hf.2 x x').surjective_quot_map u'
      obtain ⟨v, rfl⟩ := (hf.2 x' x).surjective_quot_map v'
      obtain ⟨p, rfl⟩ := Quot.exists_rep u
      obtain ⟨q, rfl⟩ := Quot.exists_rep v
      exact ⟨Quot.mk _ p, Quot.mk _ q, key x x' p q t₁ h1 h2 h3, key x' x q p t₂ h1' h2' h3'⟩

/-- In an n-fold Segal space equivalence of objects is transitive. -/
theorem IsEquivalentObj.trans_of_isNFoldSegal {X : NUpleSimplicialSpace.{u} n}
    (hX : IsNFoldSegal X) {x y z : X.Obj} (h : IsEquivalentObj X x y)
    (h' : IsEquivalentObj X y z) : IsEquivalentObj X x z :=
  (isEquivalentObj_trans_and_of_map n).1 X hX h h'

/-- Equivalence of the objects of an n-fold Segal space is an equivalence relation. -/
theorem equivalence_isEquivalentObj {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X) :
    Equivalence (IsEquivalentObj X) :=
  ⟨IsEquivalentObj.refl X, IsEquivalentObj.symm, IsEquivalentObj.trans_of_isNFoldSegal hX⟩

/-- A Dwyer–Kan equivalence of n-fold Segal spaces reflects equivalence of objects. -/
theorem IsDwyerKanEquivalence.isEquivalentObj_of_map_of_isNFoldSegal
    {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f)
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) {x x' : X.Obj}
    (h : IsEquivalentObj Y (objMap f x) (objMap f x')) : IsEquivalentObj X x x' :=
  (isEquivalentObj_trans_and_of_map n).2 f hf hX hY h

/-- A Dwyer–Kan equivalence of n-fold Segal spaces is a bijection on the classes of objects up
to equivalence. -/
theorem IsDwyerKanEquivalence.bijective_quot_map {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsDwyerKanEquivalence f) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) :
    Function.Bijective (Quot.map (objMap f) fun _ _ h => IsEquivalentObj.map f h) := by
  refine ⟨fun a b h => ?_, hf.surjective_quot_map⟩
  induction a using Quot.ind with | _ x => ?_
  induction b using Quot.ind with | _ x' => ?_
  exact Quot.sound (hf.isEquivalentObj_of_map_of_isNFoldSegal hX hY
    (((equivalence_isEquivalentObj hY).quot_mk_eq_iff _ _).1 h))

end HigherCat
