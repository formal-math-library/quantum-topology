import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Coherent
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignSpace
import Canon.CobordismGeneral.Rotation
import Canon.CobordismGeneral.Rotation.Proofs.SignReading
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValued
import Canon.Lemmas.HigherCat.HoCatLine

/-!
# The signs of a field theory with values in the sign groupoids

A coherent family with values in the nerves of the sign groupoids gives the numbers of a sign
reading: the parities of its values, their signs on paths, and the signs of the morphisms along the
arrows, with the inversions of the source added.

## Main definitions

* `CobordismGeneral.Rotation.signReading hφ`: the reading of a coherent family.
* `CobordismGeneral.Rotation.theoryReading Z`: the reading of a field theory.

## Main results

* `CobordismGeneral.Rotation.sign_valueOnObjects`: the sign of the path a theory makes of a path
  of objects is the reading of that path.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat SSet

noncomputable section

namespace CobordismGeneral.Rotation

open NerveFamily

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Families with values in the nerves of the sign groupoids. -/
abbrev SignFamily (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : Type :=
  CoherentFamily (Functor.uncurry.obj A)
    ((CategoryTheory.Prod.fst SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙ signGammaCat) ⋙
      nerveFunctor) Δ[0]

/-- The vertex of the parameters. -/
abbrev parameterVertex : (Δ[0] : SSet.{0}) _⦋0⦌ := chainVertex 0 0

variable (φ : SignFamily A)

/-- The value of the family on an object. -/
def valueWord (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((Functor.uncurry.obj A).obj d) _⦋0⦌) : SignWord d.1 :=
  valueObj (componentMap φ d) (x, parameterVertex)

/-- The sign of the value of the family on a path. -/
def valueSign (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (e : ((Functor.uncurry.obj A).obj d) _⦋1⦌) : Fin d.1 → ZMod 2 :=
  SignWord.Hom.sign
    (((componentMap φ d).app _ (e, (Edge.id parameterVertex).edge) :
      ComposableArrows (SignWord d.1) 1).hom)

/-- Morphisms with equal endpoints that agree up to them have the same signs. -/
theorem sign_eq_of_heq {m : ℕ} {u v u' v' : SignWord m} (hu : u = u') (hv : v = v')
    {e : u ⟶ v} {e' : u' ⟶ v'} (h : HEq e e') :
    SignWord.Hom.sign e = SignWord.Hom.sign e' := by
  subst hu hv
  rw [eq_of_heq h]

/-- The signs do not change under a change of the endpoints by equalities. -/
theorem sign_eqToHom_comp {m : ℕ} {u u' v : SignWord m} (h : u = u') (e : u' ⟶ v) :
    SignWord.Hom.sign (eqToHom h ≫ e) = SignWord.Hom.sign e := by
  subst h
  simp

/-- The morphism of the family on an edge has the sign of that edge. -/
theorem sign_valueHom {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {x y : ((Functor.uncurry.obj A).obj d) _⦋0⦌}
    (E : Edge (X := (Functor.uncurry.obj A).obj d) x y) :
    SignWord.Hom.sign (m := d.1)
      (valueHom (componentMap φ d) (prodEdge E (Edge.id parameterVertex))) =
      valueSign φ d E.edge :=
  sign_eq_of_heq (valueObj_src _ (prodEdge E (Edge.id parameterVertex))).symm
    (valueObj_tgt _ (prodEdge E (Edge.id parameterVertex))).symm (valueHom_heq _ _)

variable {φ} (hφ : φ.IsCoherent)

/-- The sign of the family along an arrow, the inversions of the source word added. -/
def arrowSign {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    {x : ((Functor.uncurry.obj A).obj d) _⦋0⦌} {y : ((Functor.uncurry.obj A).obj d') _⦋0⦌}
    (h : ((Functor.uncurry.obj A).map g).app _ x = y) : Fin d'.1 → ZMod 2 :=
  SignWord.Hom.sign (m := d'.1) (transport hφ g h parameterVertex) +
    (valueWord φ d x).inversions g.1.hom.toFun

include hφ in
/-- The parities of the value on the image of an object. -/
theorem parityVec_valueWord {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    {x : ((Functor.uncurry.obj A).obj d) _⦋0⦌} {y : ((Functor.uncurry.obj A).obj d') _⦋0⦌}
    (h : ((Functor.uncurry.obj A).map g).app _ x = y) :
    parityVec (valueWord φ d' y).letters =
      gammaPush g.1.hom.toFun (parityVec (valueWord φ d x).letters) :=
  (SignWord.Hom.parity (m := d'.1) (transport hφ g h parameterVertex)).symm.trans
    (SignWord.parityVec_recolour _ _)

/-- The sign along an arrow depends only on the arrow and the image. -/
theorem arrowSign_congr {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {g g' : d ⟶ d'}
    (hg : g = g') {x : ((Functor.uncurry.obj A).obj d) _⦋0⦌}
    {y y' : ((Functor.uncurry.obj A).obj d') _⦋0⦌}
    (h : ((Functor.uncurry.obj A).map g).app _ x = y)
    (h' : ((Functor.uncurry.obj A).map g').app _ x = y') :
    arrowSign hφ g h = arrowSign hφ g' h' := by
  subst hg
  obtain rfl := h.symm.trans h'
  rfl

/-- The signs along a composite of arrows. -/
theorem arrowSign_comp {d d' d'' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    (g' : d' ⟶ d'') {x : ((Functor.uncurry.obj A).obj d) _⦋0⦌}
    {y : ((Functor.uncurry.obj A).obj d') _⦋0⦌} {z : ((Functor.uncurry.obj A).obj d'') _⦋0⦌}
    (hy : ((Functor.uncurry.obj A).map g).app _ x = y)
    (hz : ((Functor.uncurry.obj A).map g').app _ y = z)
    (hxz : ((Functor.uncurry.obj A).map (g ≫ g')).app _ x = z) :
    arrowSign hφ (g ≫ g') hxz = gammaPush g'.1.hom.toFun (arrowSign hφ g hy) +
      arrowSign hφ g' hz +
      signCocycle g.1.hom.toFun g'.1.hom.toFun (parityVec (valueWord φ d x).letters) := by
  have h := (congrArg (SignWord.Hom.sign (m := d''.1))
    (transport_comp hφ g g' hy hz hxz parameterVertex)).trans
      (sign_eqToHom_comp (m := d''.1) _ _)
  funext t
  have hc := congrFun (signCocycle_eq g.1.hom.toFun g'.1.hom.toFun g'.1.hom.map_point
    (w := valueWord φ d x) rfl) t
  have ht := congrFun h t
  change gammaPush g'.1.hom.toFun
        (SignWord.Hom.sign (m := d'.1) (transport hφ g hy parameterVertex)) t +
      (((valueWord φ d x).recolour g.1.hom.toFun).inversions g'.1.hom.toFun t +
        (valueWord φ d' y).inversions g'.1.hom.toFun t) +
      SignWord.Hom.sign (m := d''.1) (transport hφ g' hz parameterVertex) t = _ at ht
  simp only [arrowSign, gammaPush_add, Pi.add_apply]
  rw [hc, ← ht, show (g ≫ g').1.hom.toFun = g'.1.hom.toFun ∘ g.1.hom.toFun from rfl]
  grind

/-- The signs of the image of a path. -/
theorem valueSign_map {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    {x x' : ((Functor.uncurry.obj A).obj d) _⦋0⦌} {y y' : ((Functor.uncurry.obj A).obj d') _⦋0⦌}
    (e : Edge (X := (Functor.uncurry.obj A).obj d) x x')
    (e' : Edge (X := (Functor.uncurry.obj A).obj d') y y')
    (he : ((Functor.uncurry.obj A).map g).app _ e.edge = e'.edge)
    (hy : ((Functor.uncurry.obj A).map g).app _ x = y)
    (hy' : ((Functor.uncurry.obj A).map g).app _ x' = y') :
    valueSign φ d' e'.edge = gammaPush g.1.hom.toFun (valueSign φ d e.edge) +
      arrowSign hφ g hy + arrowSign hφ g hy' := by
  have h := congrArg (SignWord.Hom.sign (m := d'.1))
    (transport_natural hφ g e e' he hy hy' (Edge.id parameterVertex))
  rw [← sign_valueHom, ← sign_valueHom]
  funext t
  have ht := congrFun h t
  change gammaPush g.1.hom.toFun
        (SignWord.Hom.sign (m := d.1)
          (valueHom (componentMap φ d) (prodEdge e (Edge.id parameterVertex)))) t +
      ((valueWord φ d x).inversions g.1.hom.toFun t +
        (valueWord φ d x').inversions g.1.hom.toFun t) +
      SignWord.Hom.sign (m := d'.1) (transport hφ g hy' parameterVertex) t =
    SignWord.Hom.sign (m := d'.1) (transport hφ g hy parameterVertex) t +
      SignWord.Hom.sign (m := d'.1)
        (valueHom (componentMap φ d') (prodEdge e' (Edge.id parameterVertex))) t at ht
  simp only [arrowSign, Pi.add_apply]
  grind

variable (φ) in
/-- A degenerate path has sign zero. -/
theorem valueSign_degenerate (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((Functor.uncurry.obj A).obj d) _⦋0⦌) :
    valueSign φ d (((Functor.uncurry.obj A).obj d).σ 0 x) = 0 := by
  have h := sign_valueHom φ (Edge.id (X := (Functor.uncurry.obj A).obj d) x)
  rw [Edge.id_edge] at h
  rw [← h]
  exact congrArg _ (valueHom_id (componentMap φ d) (x, parameterVertex))

variable (φ) in
/-- The signs of the sides of a triangle of paths. -/
theorem valueSign_triangle (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (σ : ((Functor.uncurry.obj A).obj d) _⦋2⦌) :
    valueSign φ d (((Functor.uncurry.obj A).obj d).δ 1 σ) =
      valueSign φ d (((Functor.uncurry.obj A).obj d).δ 2 σ) +
        valueSign φ d (((Functor.uncurry.obj A).obj d).δ 0 σ) := by
  let X := (Functor.uncurry.obj A).obj d
  let a : Edge (X := X) (X.δ 1 (X.δ 2 σ)) (X.δ 0 (X.δ 2 σ)) := Edge.mk' (X.δ 2 σ)
  let b : Edge (X := X) (X.δ 0 (X.δ 2 σ)) (X.δ 0 (X.δ 0 σ)) :=
    Edge.mk (X.δ 0 σ) (congrArg (fun g => g σ) (congrArg ConcreteCategory.hom
      (X.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)))).symm rfl
  let c : Edge (X := X) (X.δ 1 (X.δ 2 σ)) (X.δ 0 (X.δ 0 σ)) :=
    Edge.mk (X.δ 1 σ) (congrArg (fun g => g σ) (congrArg ConcreteCategory.hom
      (X.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := 1) le_rfl))).symm
      (congrArg (fun g => g σ) (congrArg ConcreteCategory.hom
      (X.δ_comp_δ_self (n := 0) (i := (0 : Fin 2))))).symm
  have s : Edge.CompStruct a b c := Edge.CompStruct.mk σ rfl rfl rfl
  have h := congrArg (SignWord.Hom.sign (m := d.1)) (valueHom_comp (componentMap φ d)
    (prodCompStruct s (Edge.CompStruct.idCompId parameterVertex)))
  funext t
  have ht := congrFun h t
  have ha := congrFun (sign_valueHom φ a) t
  have hb := congrFun (sign_valueHom φ b) t
  have hc := congrFun (sign_valueHom φ c) t
  change SignWord.Hom.sign (m := d.1)
      (valueHom (componentMap φ d) (prodEdge a (Edge.id parameterVertex))) t +
    SignWord.Hom.sign (m := d.1)
      (valueHom (componentMap φ d) (prodEdge b (Edge.id parameterVertex))) t =
    SignWord.Hom.sign (m := d.1)
      (valueHom (componentMap φ d) (prodEdge c (Edge.id parameterVertex))) t at ht
  rw [ha, hb, hc] at ht
  exact ht.symm

/-- Along a map of colours an arrow acts by that map. -/
theorem uncurry_map_gamma {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (K : (Fin n → SimplexCategory)ᵒᵖ) {q : SimplexCategoryᵒᵖ} (x : ((A.obj m).obj K).obj q) :
    ((Functor.uncurry.obj A).map ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K))).app q x =
      ((A.map f).app K).app q x := by
  simp

/-- Along a map of indices an arrow acts by that map. -/
theorem uncurry_map_index (m : ℕ) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (u : K ⟶ K')
    {q : SimplexCategoryᵒᵖ} (x : ((A.obj m).obj K).obj q) :
    ((Functor.uncurry.obj A).map
        ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))).app q x =
      ((A.obj m).map u).app q x := by
  simp

/-- Nothing is inverted when one of two steps is the identity on colours. -/
theorem signCocycle_index {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0)
    (p : Fin m → ZMod 2) : signCocycle id f p = 0 ∧ signCocycle f id p = 0 := by
  constructor <;> funext t
  · rw [congrFun (signCocycle_eq id f hf (w := wordOfParity p) (parityVec_wordOfParity p)) t]
    simp [SignWord.inversions_id, SignWord.recolour_id, gammaPush, CharTwo.add_self_eq_zero]
  · rw [congrFun (signCocycle_eq f id rfl (w := wordOfParity p) (parityVec_wordOfParity p)) t]
    simp [SignWord.inversions_id, gammaPush_id, CharTwo.add_self_eq_zero]

/-- The sign along an identity is zero. -/
theorem arrowSign_id {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    (x : ((Functor.uncurry.obj A).obj d) _⦋0⦌)
    (h : ((Functor.uncurry.obj A).map (𝟙 d)).app _ x = x) : arrowSign hφ (𝟙 d) h = 0 := by
  have hc := arrowSign_comp hφ (𝟙 d) (𝟙 d) h h (by simp)
  rw [arrowSign_congr hφ (Category.comp_id (𝟙 d)) _ h] at hc
  funext t
  have ht := congrFun hc t
  simp only [Pi.add_apply, show (𝟙 d : d ⟶ d).1.hom.toFun = id from rfl, gammaPush_id,
    (signCocycle_index (m := d.1) id rfl _).1, Pi.zero_apply] at ht
  change _ = (0 : ZMod 2)
  grind

/-- **The sign reading of a coherent family.** -/
def signReading : SignReading (Q := (Fin n → SimplexCategory)ᵒᵖ) A where
  parity {m K} x := parityVec (valueWord φ ((m, K) : SegalGamma × _) x).letters
  val {m K} e := valueSign φ ((m, K) : SegalGamma × _) e
  gammaTurn {m k} f {K} x := arrowSign hφ
    ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K)) (uncurry_map_gamma f K x)
  indexTurn {m K K'} u x := arrowSign hφ
    ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))
    (uncurry_map_index m u x)
  parity_gamma {m k} f {K} x := parityVec_valueWord hφ
    ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K)) (uncurry_map_gamma f K x)
  parity_index {m K K'} u x := (parityVec_valueWord hφ
    ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))
    (uncurry_map_index m u x)).trans (gammaPush_id _)
  parity_edge {m K} e := SignWord.Hom.parity (m := m)
    (valueHom (componentMap φ ((m, K) : SegalGamma × _))
      (prodEdge (Edge.mk' (X := (A.obj m).obj K) e) (Edge.id parameterVertex)))
  val_degenerate {m K} x := valueSign_degenerate φ ((m, K) : SegalGamma × _) x
  val_triangle {m K} σ := valueSign_triangle φ ((m, K) : SegalGamma × _) σ
  val_gamma {m k} f {K} e := valueSign_map hφ
    ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K)) (Edge.mk' (X := (A.obj m).obj K) e)
    ((Edge.mk' (X := (A.obj m).obj K) e).map ((A.map f).app K))
    (uncurry_map_gamma f K e) (uncurry_map_gamma f K _) (uncurry_map_gamma f K _)
  val_index {m K K'} u e := by
    refine (valueSign_map hφ
      ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))
      (Edge.mk' (X := (A.obj m).obj K) e)
      ((Edge.mk' (X := (A.obj m).obj K) e).map ((A.obj m).map u))
      (uncurry_map_index m u e) (uncurry_map_index m u _) (uncurry_map_index m u _)).trans ?_
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (gammaPush_id _) rfl) rfl
  gammaTurn_comp {m k l} f g {K} x :=
    (arrowSign_congr hφ (Prod.ext rfl (Category.comp_id _).symm) _ (by simp)).trans
      (arrowSign_comp hφ ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K))
        ((g, 𝟙 K) : ((k, K) : SegalGamma × _) ⟶ (l, K)) (uncurry_map_gamma f K x)
        (uncurry_map_gamma g K _) (by simp))
  gammaTurn_id {m K} x := by
    have h : ((Functor.uncurry.obj A).map (𝟙 ((m, K) : SegalGamma × _))).app _ x = x := by
      simp
    exact (arrowSign_congr hφ rfl _ h).trans (arrowSign_id hφ (d := ((m, K) : SegalGamma × _)) x h)
  indexTurn_comp {m K K' K''} u v x := by
    refine ((arrowSign_congr hφ (Prod.ext (Category.comp_id _).symm rfl) _ (by simp)).trans
      (arrowSign_comp hφ
        ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))
        ((@CategoryStruct.id SegalGamma _ m, v) : ((m, K') : SegalGamma × _) ⟶ (m, K''))
        (uncurry_map_index m u x) (uncurry_map_index m v _) (by simp))).trans ?_
    rw [show (@CategoryStruct.id SegalGamma _ m).hom.toFun = id from rfl, gammaPush_id,
      (signCocycle_index id rfl _).1, add_zero]
  turn_comm {m k} f {K K'} u x := by
    have h₁ := arrowSign_comp hφ ((f, 𝟙 K) : ((m, K) : SegalGamma × _) ⟶ (k, K))
      ((@CategoryStruct.id SegalGamma _ k, u) : ((k, K) : SegalGamma × _) ⟶ (k, K'))
      (uncurry_map_gamma f K x) (uncurry_map_index k u _) (by simp)
    have h₂ := arrowSign_comp hφ
      ((@CategoryStruct.id SegalGamma _ m, u) : ((m, K) : SegalGamma × _) ⟶ (m, K'))
      ((f, 𝟙 K') : ((m, K') : SegalGamma × _) ⟶ (k, K'))
      (uncurry_map_index m u x) (uncurry_map_gamma f K' _) (by
        have hc := ConcreteCategory.congr_hom (congr_app ((A.map f).naturality u) (op ⦋0⦌)) x
        simp
        exact hc.symm)
    dsimp only at h₁ h₂
    rw [show (@CategoryStruct.id SegalGamma _ k).hom.toFun = id from rfl, gammaPush_id,
      (signCocycle_index _ f.hom.map_point _).2, add_zero] at h₁
    rw [show (@CategoryStruct.id SegalGamma _ m).hom.toFun = id from rfl,
      (signCocycle_index _ f.hom.map_point _).1, add_zero] at h₂
    rw [← h₁, ← h₂]
    exact arrowSign_congr hφ (Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.id_comp u).trans (Category.comp_id u).symm)) _ _

omit hφ in
/-- The sign reading of a field theory with values in the sign target. -/
def theoryReading (Z : (symmMonoidalFun A (constTarget n signNerveGamma)).Obj) :
    SignReading (Q := (Fin n → SimplexCategory)ᵒᵖ) A :=
  signReading (theoryFamily_isCoherent (P := signGammaCat) Z)

section Theory

variable (Z : (symmMonoidalFun A (constTarget n signNerveGamma)).Obj)

/-- The sign of the path that a theory makes of a path of objects is the reading of that path. -/
theorem sign_valueOnObjects (e : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋1⦌) :
    SignWord.Hom.sign
        (((valueOnObjects Z).app (op ⦋1⦌) e : ComposableArrows (SignWord 1) 1).hom) =
      (theoryReading Z).val e := by
  refine congrArg (fun a : ComposableArrows (SignWord 1) 1 => SignWord.Hom.sign a.hom) ?_
  refine congrArg ((Z.1 0 (ComposableArrows.mk₀
    (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _))).app (op ⦋1⦌)) ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  all_goals exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- The parities of the value of a theory at an object are the reading of that object. -/
theorem parityVec_valueOnObjects (x : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) :
    parityVec (nerveEquiv ((valueOnObjects Z).app (op ⦋0⦌) x) : SignWord 1).letters =
      (theoryReading Z).parity x := by
  refine congrArg (fun a : ComposableArrows (SignWord 1) 0 => parityVec (nerveEquiv a).letters) ?_
  refine congrArg ((Z.1 0 (ComposableArrows.mk₀
    (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _))).app (op ⦋0⦌)) ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  all_goals exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

end Theory

end CobordismGeneral.Rotation
