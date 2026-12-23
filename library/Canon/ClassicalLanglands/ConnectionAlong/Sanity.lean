import Canon.ClassicalLanglands.ConnectionAlong
import Canon.ClassicalLanglands.ConnectionAlong.Witnesses.BaseChange
import Canon.ClassicalLanglands.ConnectionAlong.Witnesses.RelativeConnection
import Canon.Lemmas.ClassicalLanglands.VectorField.Glue
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.ConnectionAction
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Tests for connections along a factor

For smooth `X` over a field of characteristic zero a connection along `X` is the same as one
relative to `S` in the usual form, in which all relative vector fields act. If `S` is the point, a
module with such a connection comes from a `D`-module.

The connections on the functions of the line relative to the point are the `d + a dx`, whereas
`d + x dy` is none on the plane. The spectrum of the dual numbers has the vector field `ε d/dε` and
the connections `d` and `d + dε` on its functions. The functions on the diagonal of its square have
no connection relative to the second factor. The horizontal maps from the trivial connection are the
horizontal sections, but a map that sends horizontal sections to horizontal sections need not be
horizontal. The identity is horizontal only from a connection to itself, and after a change of the
base the inverse image of functions is so if and only if it is on the function `1`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  DerivedGeometry

namespace ClassicalLanglands.ConnectionAlongSanity

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The structure sheaf. -/
abbrev functionsModule (X : Over (Spec (CommRingCat.of k))) : X.left.Modules :=
  SheafOfModules.unit X.left.ringCatSheaf

/-- A section of the structure sheaf as a function. -/
abbrev toFun {V : X.left.Opens} (s : Γ(functionsModule X, V)) : Γ(X.left, V) := s

lemma pullSection_id {U V : X.left.Opens} (h : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) : pullSection (𝟙 X) h a = restrictSections X (show V ≤ U from h) a := by
  change ((𝟙 X.left : X.left ⟶ X.left).appLE U V h).hom a =
    (X.left.presheaf.map (homOfLE (show V ≤ U from h)).op).hom a
  simp [Scheme.Hom.appLE]
  rfl

lemma add_apply {V : X.left.Opens} (P Q : vectorFields X V) (a : Γ(X.left, V)) :
    vectorFieldApply (P + Q) a = vectorFieldApply P a + vectorFieldApply Q a :=
  rfl

lemma smul_apply {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) (P : vectorFields X U)
    (x : Γ(X.left, V)) : vectorFieldApply (restrictVectorField h (a • P)) x =
      restrictSections X h a * vectorFieldApply (restrictVectorField h P) x :=
  rfl

/-- All vector fields kill the functions pulled back along `q`. -/
def KillsConstants (q : X ⟶ S) : Prop :=
  ∀ (V : X.left.Opens) (W : S.left.Opens) (hW : V ≤ q.left ⁻¹ᵁ W) (r : Γ(S.left, W))
    (P : vectorFields X V), vectorFieldApply P (pullSection q hW r) = 0

lemma apply_lie {V : X.left.Opens} (P Q : vectorFields X V) (a : Γ(X.left, V)) :
    vectorFieldApply ⁅P, Q⁆ a =
      vectorFieldApply P (vectorFieldApply Q a) - vectorFieldApply Q (vectorFieldApply P a) :=
  rfl

/-- The operator `v + v(f)` on functions. -/
def gaugeApply (f : Γ(X.left, ⊤)) {V : X.left.Opens} (P : vectorFields X V) (s : Γ(X.left, V)) :
    Γ(X.left, V) :=
  vectorFieldApply P s + vectorFieldApply P (restrictSections X le_top f) * s

/-- The connection `d + df` on the structure sheaf. -/
def gauge {q : X ⟶ S} (hq : KillsConstants q) (f : Γ(X.left, ⊤))
    (hS : IsPullback (𝟙 X.left) q.left X.hom S.hom := by exact IsPullback.id_horiz _) :
    ConnectionAlong (𝟙 X) q (functionsModule X) where
  isPullback := hS
  act {U V} h := AddMonoidHom.mk' (fun P => AddMonoidHom.mk'
      (fun s => (gaugeApply f (restrictVectorField (show V ≤ U from h) P) (toFun s) :
        Γ(functionsModule X, V)))
      fun s t => show gaugeApply f _ (toFun s + toFun t) = gaugeApply f _ _ + gaugeApply f _ _ by
        simp only [gaugeApply, map_add, mul_add]; abel)
    fun P Q => AddMonoidHom.ext fun s =>
      show gaugeApply f (restrictVectorField _ P + restrictVectorField _ Q) (toFun s) =
        gaugeApply f (restrictVectorField _ P) (toFun s) +
          gaugeApply f (restrictVectorField _ Q) (toFun s) by
        simp only [gaugeApply, add_apply, add_mul]; abel
  act_map {U V V'} h i P s := by
    change restrictSections X i (gaugeApply f _ (toFun s)) =
      gaugeApply f _ (restrictSections X i (toFun s))
    simp only [gaugeApply, map_add, map_mul, restrictSections_vectorFieldApply,
      restrictVectorField_trans, restrictSections_restrictSections]
  act_restrict hU h P s := rfl
  act_smul {U V} h a P s := by
    change gaugeApply f _ (toFun s) = pullSection (𝟙 X) h a * gaugeApply f _ (toFun s)
    rw [pullSection_id h a]
    simp only [gaugeApply, smul_apply]
    ring
  act_leibniz {U V} h a P s := by
    change gaugeApply f _ (pullSection (𝟙 X) h a * toFun s) =
      pullSection (𝟙 X) h (vectorFieldApply P a) * toFun s +
        pullSection (𝟙 X) h a * gaugeApply f _ (toFun s)
    simp only [gaugeApply, pullSection_id h, vectorFieldApply_mul,
      restrictSections_vectorFieldApply]
    ring
  act_const {U V W} h hW r P s := by
    change gaugeApply f _ (pullSection q hW r * toFun s) =
      pullSection q hW r * gaugeApply f _ (toFun s)
    simp only [gaugeApply, vectorFieldApply_mul, hq V W hW r]
    ring
  act_lie {U V} h P Q s := by
    change gaugeApply f (restrictVectorField _ ⁅P, Q⁆) (toFun s) =
      gaugeApply f _ (gaugeApply f _ (toFun s)) - gaugeApply f _ (gaugeApply f _ (toFun s))
    simp only [gaugeApply, restrictVectorField_lie, apply_lie, map_add, vectorFieldApply_mul]
    ring

lemma gauge_act {q : X ⟶ S} (hq : KillsConstants q) (f : Γ(X.left, ⊤))
    {hS : IsPullback (𝟙 X.left) q.left X.hom S.hom} {U V : X.left.Opens}
    (h : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(functionsModule X, V)) :
    toFun ((gauge hq f hS).act h P s) =
      gaugeApply f (restrictVectorField (show V ≤ U from h) P) (toFun s) :=
  rfl

lemma toFun_smul {V : X.left.Opens} (a : Γ(X.left, V)) (s : Γ(functionsModule X, V)) :
    toFun (a • s) = a * toFun s :=
  rfl

lemma apply_restrict_self {V : X.left.Opens} (P : vectorFields X V) (a : Γ(X.left, V)) :
    vectorFieldApply (restrictVectorField le_rfl P) a = vectorFieldApply P a :=
  rfl

lemma apply_one {V : X.left.Opens} (P : vectorFields X V) :
    vectorFieldApply P (1 : Γ(X.left, V)) = 0 := by
  have h := vectorFieldApply_mul P 1 1
  simp only [one_mul] at h
  simpa using h

/-- If a function of `X` acts in the same way through both projections of `X ×_k X`, its derivatives
kill the sections. -/
theorem smul_eq_zero_of_smul_eq {Z : Over (Spec (CommRingCat.of k))} {p q : Z ⟶ X}
    {N : Z.left.Modules} (C : ConnectionAlong p q N) {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (h' : V ≤ q.left ⁻¹ᵁ U) (a : Γ(X.left, U))
    (H : ∀ t : Γ(N, V), pullSection p h a • t = pullSection q h' a • t) (P : vectorFields X U)
    (s : Γ(N, V)) : pullSection p h (vectorFieldApply P a) • s = 0 :=
  right_eq_add.1 ((((H _).trans (C.act_const h h' a P s).symm).trans
    (congrArg _ (H s).symm)).trans (C.act_leibniz h a P s))

/-- The functions on the diagonal, as a module on the square. -/
abbrev diagonalModule (X : Over (Spec (CommRingCat.of k))) : (X ⊗ X).left.Modules :=
  (Scheme.Modules.pushforward (lift (𝟙 X) (𝟙 X)).left).obj (functionsModule X)

/-- The part of the diagonal in an open of the square, as an open of `X`. -/
abbrev diagonalPart (V : (X ⊗ X).left.Opens) : X.left.Opens := (lift (𝟙 X) (𝟙 X)).left ⁻¹ᵁ V

/-- A section of the functions on the diagonal as a function. -/
abbrev onDiagonal {V : (X ⊗ X).left.Opens} (s : Γ(diagonalModule X, V)) :
    Γ(X.left, diagonalPart V) := s

lemma diagonalPart_le {p : X ⊗ X ⟶ X} (hp : lift (𝟙 X) (𝟙 X) ≫ p = 𝟙 X)
    {U : X.left.Opens} {V : (X ⊗ X).left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) : diagonalPart V ≤ U := by
  intro x hx
  have := h hx
  change (lift (𝟙 X) (𝟙 X) ≫ p).left x ∈ U at this
  rwa [hp] at this

/-- On the diagonal both projections give the same functions. -/
lemma pullSection_smul_diagonal {p : X ⊗ X ⟶ X} (hp : lift (𝟙 X) (𝟙 X) ≫ p = 𝟙 X)
    {U : X.left.Opens} {V : (X ⊗ X).left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U))
    (s : Γ(diagonalModule X, V)) : onDiagonal (pullSection p h a • s) =
      restrictSections X (diagonalPart_le hp h) a * onDiagonal s := by
  have e : (p.left.appLE U V h ≫ (lift (𝟙 X) (𝟙 X)).left.app V).hom a =
      restrictSections X (diagonalPart_le hp h) a := by
    have e' : (lift (𝟙 X) (𝟙 X)).left ≫ p.left = 𝟙 X.left := congrArg CommaMorphism.left hp
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [e']
    exact pullSection_id (diagonalPart_le hp h) a
  exact congrArg (· * onDiagonal s) e

/-- The whole space lies over itself. -/
lemma top_le : (⊤ : X.left.Opens) ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ ⊤ := fun _ _ => trivial

/-- An open lies over itself. -/
lemma le_self (V : X.left.Opens) : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V := fun _ hx => hx

lemma pullSection_self {V : X.left.Opens} (a : Γ(X.left, V)) :
    pullSection (𝟙 X) (le_self V) a = a :=
  (pullSection_id (le_self V) a).trans (restrictSections_self X V a)

/-- A function as a section of the structure sheaf. -/
abbrev ofFun {V : X.left.Opens} (a : Γ(X.left, V)) : Γ(functionsModule X, V) := a

section Functions

variable {q : X ⟶ S} (C : ConnectionAlong (𝟙 X) q (functionsModule X))

/-- The value of a connection on the functions, in terms of that on `1`. -/
lemma act_eq_add {V : X.left.Opens} (P : vectorFields X V) (a : Γ(X.left, V)) :
    toFun (C.act (le_self V) P (ofFun a)) =
      vectorFieldApply P a + a * toFun (C.act (le_self V) P (ofFun 1)) := by
  have h : ofFun a = pullSection (𝟙 X) (le_self V) a • ofFun 1 :=
    ((toFun_smul _ _).trans ((mul_one _).trans (pullSection_self a))).symm
  exact (congrArg (fun s => toFun (C.act (le_self V) P s)) h).trans
    ((congrArg toFun (C.act_leibniz (le_self V) a P (ofFun 1))).trans (congrArg₂ (· + ·)
      ((toFun_smul _ _).trans ((mul_one _).trans (pullSection_self _)))
      ((toFun_smul _ _).trans (congrArg (· * _) (pullSection_self a)))))

lemma act_restrict_one {V : X.left.Opens} (D : vectorFields X ⊤) :
    C.act (le_self V) (restrictVectorField le_top D) (ofFun 1) =
      restrictModuleSection (functionsModule X) le_top (C.act (le_self ⊤) D (ofFun 1)) :=
  (C.act_restrict le_top (le_self V) D (ofFun 1)).trans (Eq.trans
    (congrArg (C.act _ D) (map_one (restrictSections X (le_top : V ≤ ⊤))).symm)
    (C.act_map (le_self ⊤) le_top D (ofFun 1)).symm)

/-- If a vector field generates all others, a connection on the functions is determined by the image
of `1` along this field. -/
lemma ext_of_generator {C C' : ConnectionAlong (𝟙 X) q (functionsModule X)} (D : vectorFields X ⊤)
    (hD : ∀ (V : X.left.Opens) (P : vectorFields X V),
      ∃ b : Γ(X.left, V), P = b • restrictVectorField le_top D)
    (h : C.act (le_self ⊤) D (ofFun 1) = C'.act (le_self ⊤) D (ofFun 1)) : C = C' := by
  refine connectionAlong_ext fun U V hV P s => ?_
  refine (hD V (restrictVectorField hV P)).elim fun b hb => ?_
  let F (t : Γ(functionsModule X, ⊤)) : Γ(functionsModule X, V) :=
    pullSection (𝟙 X) (le_self V) b • ofFun (vectorFieldApply (restrictVectorField le_top D)
      (toFun s) + toFun s * toFun (restrictModuleSection (functionsModule X) le_top t))
  have e (C : ConnectionAlong (𝟙 X) q (functionsModule X)) :
      C.act hV P s = F (C.act (le_self ⊤) D (ofFun 1)) :=
    ((C.act_restrict hV (le_self V) P s).symm.trans (congrArg (fun P => C.act _ P s) hb)).trans
      ((C.act_smul (le_self V) b _ s).trans (congrArg (_ • ·) ((act_eq_add C _ _).trans
        (congrArg (fun t => _ + toFun s * t) (act_restrict_one C D)))))
  exact (e C).trans ((congrArg F h).trans (e C').symm)

/-- The images of `1` form a closed one-form. -/
lemma apply_act_one (P Q : vectorFields X ⊤) :
    vectorFieldApply P (toFun (C.act (le_self _) Q (ofFun 1))) -
      vectorFieldApply Q (toFun (C.act (le_self _) P (ofFun 1))) =
        toFun (C.act (le_self _) ⁅P, Q⁆ (ofFun 1)) := by
  refine Eq.trans ?_ (congrArg toFun (C.act_lie (le_self _) P Q (ofFun 1)).symm)
  have h (a b a' b' : Γ(X.left, ⊤)) : a' - b' = a' + a * b - (b' + b * a) := by ring
  exact (h _ _ _ _).trans (congrArg₂ (· - ·) (act_eq_add C P _) (act_eq_add C Q _)).symm

/-- The identity of the functions, as a map to their direct image along the identity. -/
def idToPushforward (X : Over (Spec (CommRingCat.of k))) : functionsModule X ⟶
    (Scheme.Modules.pushforward (𝟙 X : X ⟶ _).left).obj (functionsModule X) :=
  (Scheme.Modules.pushforwardId _).inv.app _

lemma act_eq_of_isHorizontal {C C' : ConnectionAlong (𝟙 X) q (functionsModule X)}
    (h : IsHorizontal C C' (𝟙 X) (Category.id_comp _) (idToPushforward X)) {V : X.left.Opens}
    (P : vectorFields X V) (s : Γ(functionsModule X, V)) :
    C.act (le_self V) P s = C'.act (le_self V) P s :=
  h.2 V V (le_self V) P s

/-- The horizontal maps from the trivial connection are the horizontal sections. -/
theorem isHorizontal_iff (hq : KillsConstants q) (hS : IsPullback (𝟙 X.left) q.left X.hom S.hom)
    {N : X.left.Modules} (C : ConnectionAlong (𝟙 X) q N)
    (φ : functionsModule X ⟶ (Scheme.Modules.pushforward (𝟙 X : X ⟶ X).left).obj N) :
    IsHorizontal (gauge hq 0 hS) C (𝟙 X) (Category.id_comp _) φ ↔
      ∀ (U : X.left.Opens) (P : vectorFields X U),
        C.act (le_self U) P ((φ.app U).hom (ofFun 1)) = 0 := by
  let one (V : X.left.Opens) : Γ(N, V) := (φ.app V).hom (ofFun 1)
  have hg {U V : X.left.Opens} (hV : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U) (P : vectorFields X U)
      (s : Γ(functionsModule X, V)) : (gauge hq 0 hS).act hV P s =
        ofFun (vectorFieldApply (restrictVectorField hV P) (toFun s)) := by
    refine (gauge_act hq 0 hV P s).trans ?_
    rw [gaugeApply, map_zero, map_zero, zero_mul, add_zero]
    rfl
  have hφ {V : X.left.Opens} (a : Γ(X.left, V)) : (φ.app V).hom (ofFun a) = a • one V := by
    have h : ((𝟙 X : X ⟶ X).left.app V).hom a = a := rfl
    exact (congrArg (φ.app V).hom (mul_one a).symm).trans ((φ.app_smul a (ofFun 1)).trans
      (congrArg (· • one V) h))
  constructor
  · intro h U P
    exact (h.2 U U (le_self U) P (ofFun 1)).symm.trans ((congrArg _ ((hg _ P _).trans
      (apply_one _))).trans (map_zero (φ.app U).hom))
  · refine fun h => ⟨⟨𝟙 S, (Category.id_comp q).trans (Category.comp_id q).symm⟩,
      fun U V hV P s => ?_⟩
    let P' := restrictVectorField (show V ≤ U from hV) P
    have e : C.act (le_self V) P' (toFun s • one V) = vectorFieldApply P' (toFun s) • one V :=
      (congrArg (fun a : Γ(X.left, V) => C.act (le_self V) P' (a • one V))
        (pullSection_self _)).symm.trans ((C.act_leibniz (le_self V) (toFun s) P' (one V)).trans
          ((congrArg₂ (· + ·) (congrArg (· • one V) (pullSection_self _))
            ((congrArg (_ • ·) (h V P')).trans (smul_zero _))).trans (add_zero _)))
    exact (congrArg _ (hg hV P s)).trans ((hφ _).trans (e.symm.trans
      ((C.act_restrict hV (le_self V) P _).trans (congrArg (C.act _ P) (hφ (toFun s)).symm))))

end Functions

/-- The base point. -/
def base (K : Type u) [Field K] : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 _)

section Point

variable {K : Type u} [Field K]

/-- The structure map to the point. -/
abbrev toPoint (X : Over (Spec (CommRingCat.of K))) : X ⟶ base K :=
  Over.homMk X.hom (Category.comp_id _)

/-- The vector fields kill the constants. -/
lemma killsConstants_toPoint (X : Over (Spec (CommRingCat.of K))) : KillsConstants (toPoint X) := by
  intro V W hW r P
  rcases eq_or_ne W ⊥ with rfl | hW0
  · obtain rfl : V = ⊥ := le_bot_iff.1 (hW.trans (by simp))
    exact Subsingleton.elim _ _
  · obtain rfl : W = ⊤ := by
      refine top_le_iff.1 fun x _ => ?_
      obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty W).1 hW0
      rwa [show x = y from @Subsingleton.elim (PrimeSpectrum K) _ x y]
    have hr : pullSection (toPoint X) hW r =
        algebraMap K Γ(X.left, V) ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom r) := by
      change (X.hom.appLE ⊤ V hW).hom r = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        X.hom.appLE ⊤ V hW).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom r)
      exact (congrArg _ ((Scheme.ΓSpecIso
        (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm_apply_apply r)).symm
    rw [hr, Algebra.algebraMap_eq_smul_one, map_smul, apply_one, smul_zero]

lemma isPullback_toPoint (X : Over (Spec (CommRingCat.of K))) :
    IsPullback (𝟙 X.left) (toPoint X).left X.hom (base K).hom :=
  IsPullback.id_horiz _

end Point

section DualNumbers

variable (K : Type u) [Field K]

/-- The spectrum of the dual numbers. -/
def tangentPoint : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))

/-- The structure map. -/
def toBase : tangentPoint K ⟶ base K := Over.homMk (tangentPoint K).hom (Category.comp_id _)

instance subsingleton_tangentPoint : Subsingleton (PrimeSpectrum (DualNumber K)) := by
  refine ⟨fun p q => ?_⟩
  have key : ∀ r : PrimeSpectrum (DualNumber K),
      r.asIdeal = IsLocalRing.maximalIdeal (DualNumber K) := fun r => by
    refine le_antisymm (IsLocalRing.le_maximalIdeal r.2.ne_top) ?_
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_le, Set.singleton_subset_iff]
    exact (r.2.mem_or_mem (x := DualNumber.eps) (y := DualNumber.eps) (by
      rw [DualNumber.eps_mul_eps]; exact r.asIdeal.zero_mem)).elim id id
  exact PrimeSpectrum.ext ((key p).trans (key q).symm)

lemma eq_bot_or_eq_top (V : (tangentPoint K).left.Opens) : V = ⊥ ∨ V = ⊤ := by
  have : Subsingleton (tangentPoint K).left := subsingleton_tangentPoint K
  rcases V.carrier.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext h)
  · exact Or.inr (top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hx)

/-- The functions on the tangent point. -/
def functionsEquiv : Γ((tangentPoint K).left, ⊤) ≃+* DualNumber K :=
  (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).commRingCatIsoToRingEquiv

lemma functionsEquiv_algebraMap (c : K) :
    functionsEquiv K (algebraMap K Γ((tangentPoint K).left, ⊤) c) =
      algebraMap K (DualNumber K) c := by
  change (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))).appLE ⊤ ⊤ _) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom).hom c = _
  have e : (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))).appLE ⊤ ⊤ le_rfl =
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [Category.assoc, e, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- The coordinate on the tangent point. -/
def eps : Γ((tangentPoint K).left, ⊤) := (functionsEquiv K).symm DualNumber.eps

/-- The derivation `ε d/dε`. -/
def euler : Derivation K Γ((tangentPoint K).left, ⊤) Γ((tangentPoint K).left, ⊤) :=
  Derivation.mk'
    { toFun := fun x => (functionsEquiv K).symm (TrivSqZeroExt.inr (functionsEquiv K x).snd)
      map_add' := fun x y => by
        apply (functionsEquiv K).injective
        simp [TrivSqZeroExt.ext_iff]
      map_smul' := fun c x => by
        apply (functionsEquiv K).injective
        simp [Algebra.smul_def, functionsEquiv_algebraMap, TrivSqZeroExt.algebraMap_eq_inl,
          TrivSqZeroExt.ext_iff] }
    fun x y => by
      apply (functionsEquiv K).injective
      simp [TrivSqZeroExt.ext_iff]
      ring

lemma euler_eps : euler K (eps K) = eps K := by
  apply (functionsEquiv K).injective
  simp [euler, eps]

lemma eps_ne_zero : eps K ≠ 0 := fun h => by
  have := congrArg (fun x => (functionsEquiv K x).snd) h
  simp [eps] at this

open Classical in
/-- The vector field `ε d/dε`. -/
theorem exists_euler : ∃ P : vectorFields (tangentPoint K) ⊤,
    vectorFieldApply P (eps K) = eps K := by
  let d : ∀ W : (tangentPoint K).left.Opens, IsAffineOpen W → W ≤ ⊤ →
      Derivation K Γ((tangentPoint K).left, W) Γ((tangentPoint K).left, W) :=
    fun W _ _ => if h : W = ⊤ then h ▸ euler K else 0
  obtain ⟨P, hP⟩ := exists_vectorField_of_affine ⊤ d fun W W' hW hW' hWU h s => by
    rcases eq_bot_or_eq_top K W' with rfl | rfl
    · exact Subsingleton.elim _ _
    · obtain rfl := top_le_iff.1 h
      rw [restrictSections_self, restrictSections_self]
  have : IsAffine (tangentPoint K).left := inferInstanceAs (IsAffine (Spec _))
  refine ⟨P, (hP ⊤ (isAffineOpen_top _) le_rfl (eps K)).trans ?_⟩
  simp [d, euler_eps]

lemma killsConstants : KillsConstants (toBase K) := killsConstants_toPoint (tangentPoint K)

lemma isPullback_toBase : IsPullback (𝟙 (tangentPoint K).left) (toBase K).left (tangentPoint K).hom
    (base K).hom :=
  isPullback_toPoint (tangentPoint K)

/-- The trivial connection of the tangent point. -/
abbrev trivialConnection :
    ConnectionAlong (𝟙 (tangentPoint K)) (toBase K) (functionsModule (tangentPoint K)) :=
  gauge (killsConstants K) 0 (isPullback_toBase K)

/-- The connection `d + dε`. -/
abbrev twistedConnection :
    ConnectionAlong (𝟙 (tangentPoint K)) (toBase K) (functionsModule (tangentPoint K)) :=
  gauge (killsConstants K) (eps K) (isPullback_toBase K)

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The trivial connection differentiates functions: `ε d/dε` sends `ε` to `ε`, which is not
zero. -/
theorem trivialConnection_eps : ∃ P : vectorFields (tangentPoint K) ⊤,
    toFun ((trivialConnection K).act (U := ⊤) (V := ⊤) top_le P (eps K)) = eps K ∧
      eps K ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_euler K
  refine ⟨P, (gauge_act _ _ _ _ _).trans ?_, eps_ne_zero K⟩
  rw [gaugeApply, apply_restrict_self, apply_restrict_self, map_zero, map_zero, zero_mul,
    add_zero]
  exact hP

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- In the connection `d + dε` the section `1` goes to `ε`. -/
theorem twistedConnection_one : ∃ P : vectorFields (tangentPoint K) ⊤,
    toFun ((twistedConnection K).act (U := ⊤) (V := ⊤) top_le P
      (1 : Γ((tangentPoint K).left, ⊤))) = eps K := by
  obtain ⟨P, hP⟩ := exists_euler K
  refine ⟨P, (gauge_act _ _ _ _ _).trans ?_⟩
  rw [gaugeApply, apply_restrict_self, apply_restrict_self, restrictSections_self, hP]
  exact (congrArg₂ (· + ·) (apply_one P) (mul_one (eps K))).trans (zero_add _)

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- No connection on the functions kills every section: the Leibniz rule forbids it. -/
theorem connection_ne_zero
    (C : ConnectionAlong (𝟙 (tangentPoint K)) (toBase K) (functionsModule (tangentPoint K))) :
    ∃ (P : vectorFields (tangentPoint K) ⊤) (s : Γ(functionsModule (tangentPoint K), ⊤)),
      C.act (U := ⊤) (V := ⊤) top_le P s ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_euler K
  by_contra h
  push Not at h
  let one : Γ(functionsModule (tangentPoint K), ⊤) := (1 : Γ((tangentPoint K).left, ⊤))
  have e := congrArg toFun (C.act_leibniz (U := ⊤) (V := ⊤) top_le (eps K) P one)
  rw [h P, h P, smul_zero, add_zero, toFun_smul, hP, pullSection_id top_le,
    restrictSections_self] at e
  exact eps_ne_zero K ((mul_one (eps K)).symm.trans e.symm)

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- Linearity over the functions of the second factor is a condition: the functions on the diagonal
of the square of the tangent point have no connection relative to it. -/
theorem isEmpty_diagonal :
    IsEmpty (ConnectionAlong (fst (tangentPoint K) (tangentPoint K))
      (snd (tangentPoint K) (tangentPoint K)) (diagonalModule (tangentPoint K))) := ⟨fun C => by
  obtain ⟨P, hP⟩ := exists_euler K
  let one : Γ(diagonalModule (tangentPoint K), ⊤) := (1 : Γ((tangentPoint K).left, ⊤))
  have h : (⊤ : (tangentPoint K ⊗ tangentPoint K).left.Opens) ≤
    (fst (tangentPoint K) (tangentPoint K)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h' : (⊤ : (tangentPoint K ⊗ tangentPoint K).left.Opens) ≤
    (snd (tangentPoint K) (tangentPoint K)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have e := congrArg onDiagonal (smul_eq_zero_of_smul_eq C h h' (eps K) (fun t =>
    (pullSection_smul_diagonal (lift_fst _ _) _ _ t).trans
      (pullSection_smul_diagonal (lift_snd _ _) _ _ t).symm) P one)
  have e' := (pullSection_smul_diagonal (lift_fst _ _) h (vectorFieldApply P (eps K)) one).symm
  exact eps_ne_zero K (hP.symm.trans ((mul_one _).symm.trans (e'.trans e)))⟩

/-- The tangent point is not the product of the point with itself, so that its modules have no
connection along one of two equal maps to the point relative to the other. -/
theorem isEmpty_toBase (N : (tangentPoint K).left.Modules) :
    IsEmpty (ConnectionAlong (toBase K) (toBase K) N) := ⟨fun C => by
  have : IsIso (base K).hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (toBase K).left := C.isPullback.isIso_fst_of_isIso
  obtain ⟨c, hc⟩ := ((isIso_SpecMap_iff (f := CommRingCat.ofHom (algebraMap K (DualNumber K)))).1
    this).surjective DualNumber.eps
  exact zero_ne_one (congrArg TrivSqZeroExt.snd hc)⟩

/-- The identity is horizontal from a connection to itself. -/
theorem id_isHorizontal :
    IsHorizontal (trivialConnection K) (trivialConnection K) (𝟙 (tangentPoint K))
      (Category.id_comp _) (idToPushforward _) :=
  ⟨⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm⟩, fun _ _ _ _ _ => rfl⟩

/-- The identity is not horizontal from the trivial connection to `d + dε`. -/
theorem id_not_isHorizontal :
    ¬ IsHorizontal (trivialConnection K) (twistedConnection K) (𝟙 (tangentPoint K))
      (Category.id_comp _) (idToPushforward _) := fun h => by
  obtain ⟨P, hP⟩ := exists_euler K
  have e := h.2 ⊤ ⊤ top_le P (1 : Γ((tangentPoint K).left, ⊤))
  change gaugeApply 0 (restrictVectorField le_rfl P) (1 : Γ((tangentPoint K).left, ⊤)) =
    gaugeApply (eps K) (restrictVectorField le_rfl P) (1 : Γ((tangentPoint K).left, ⊤)) at e
  simp only [gaugeApply, apply_restrict_self, apply_one, map_zero, zero_add, mul_one,
    restrictSections_self, hP] at e
  exact eps_ne_zero K e.symm

/-- The diagonal of the square of the tangent point lies over no map of the bases, so that no map
along it is horizontal. -/
theorem not_isHorizontal_diagonal {N : (tangentPoint K ⊗ tangentPoint K).left.Modules}
    {N' : (tangentPoint K).left.Modules}
    (C : ConnectionAlong (fst (tangentPoint K) (tangentPoint K))
      (snd (tangentPoint K) (tangentPoint K)) N)
    (C' : ConnectionAlong (𝟙 (tangentPoint K)) (toBase K) N')
    (φ : N ⟶ (Scheme.Modules.pushforward (lift (𝟙 (tangentPoint K)) (𝟙 _)).left).obj N') :
    ¬ IsHorizontal C C' (lift (𝟙 (tangentPoint K)) (𝟙 _)) (lift_fst _ _) φ := fun h => by
  obtain ⟨⟨b, hb⟩, -⟩ := h
  obtain ⟨P, hP⟩ := exists_euler K
  have e : pullSection (toBase K) (U := ⊤) (V := ⊤) (fun _ _ => trivial)
      (pullSection b (U := ⊤) (V := ⊤) (fun _ _ => trivial) (eps K)) = eps K := by
    have e' : (toBase K).left ≫ b.left = 𝟙 (tangentPoint K).left :=
      congrArg CommaMorphism.left (hb.symm.trans (lift_snd _ _))
    refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (toBase K).left b.left
      ⊤ ⊤ ⊤ _ _) (eps K)).trans ?_
    simp only [e']
    exact (pullSection_id top_le (eps K)).trans (restrictSections_self _ _ _)
  exact eps_ne_zero K (hP.symm.trans ((congrArg (vectorFieldApply P) e.symm).trans
    (killsConstants K ⊤ ⊤ _ _ P)))

end DualNumbers

section AffineSpace

variable (K : Type u) [Field K]

lemma isAffineOpen_affineSpace (n : ℕ) : IsAffineOpen (⊤ : (affineSpaceOver K n).left.Opens) :=
  have : IsAffine (affineSpaceOver K n).left := inferInstanceAs (IsAffine (Spec _))
  isAffineOpen_top _

variable [CharZero K]

/-- The coordinate vector fields of affine space. -/
abbrev partialField (n : ℕ) (i : Fin n) : vectorFields (affineSpaceOver K n) ⊤ :=
  coordinateField (isAffineOpen_affineSpace K n) (affineSpaceCoordinates K n) le_rfl i

/-- The coordinate vector fields act as the partial derivatives. -/
lemma partialField_apply (n : ℕ) (i : Fin n) (p : MvPolynomial (Fin n) K) :
    vectorFieldApply (partialField K n i) (functionsOnSpec K _ p) =
      functionsOnSpec K _ (MvPolynomial.pderiv i p) := by
  have h := vectorFieldApply_coordinateField (isAffineOpen_affineSpace K n)
    (affineSpaceCoordinates K n) le_rfl i (functionsOnSpec K _ p)
  rw [restrictSections_self, restrictSections_self] at h
  exact h.trans (affineSpaceCoordinates_deriv K n i p)

/-- Every function on the line is a derivative. -/
lemma exists_partialField_eq (a : Γ((affineSpaceOver K 1).left, ⊤)) :
    ∃ f, vectorFieldApply (partialField K 1 0) f = a := by
  obtain ⟨p, rfl⟩ := (functionsOnSpec K (MvPolynomial (Fin 1) K)).surjective a
  suffices h : ∃ q, MvPolynomial.pderiv 0 q = p by
    obtain ⟨q, rfl⟩ := h
    exact ⟨functionsOnSpec K _ q, partialField_apply K 1 0 q⟩
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    refine ⟨MvPolynomial.monomial (m + Finsupp.single 0 1) (r / (m 0 + 1)), ?_⟩
    rw [MvPolynomial.pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply,
      Finsupp.single_eq_same]
    push_cast
    rw [div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero (R := K) (m 0))]
  | add p q hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    exact ⟨p' + q', by rw [map_add, hp, hq]⟩

/-- The coordinate vector field generates the vector fields of the line. -/
lemma exists_eq_smul_partialField (V : (affineSpaceOver K 1).left.Opens)
    (P : vectorFields (affineSpaceOver K 1) V) : ∃ b : Γ((affineSpaceOver K 1).left, V),
      P = b • restrictVectorField le_top (partialField K 1 0) :=
  ⟨vectorFieldApply P (coordinateOn (affineSpaceCoordinates K 1) le_top 0),
    (eq_sum_coordinateField (isAffineOpen_affineSpace K 1)
      (affineSpaceCoordinates K 1) le_top P).trans ((Fin.sum_univ_one _).trans (congrArg _
        (restrictVectorField_coordinateField (isAffineOpen_affineSpace K 1)
          (affineSpaceCoordinates K 1) le_rfl le_top 0).symm))⟩

/-- The connections on the functions of the line relative to the point are the `d + a dx`. -/
theorem existsUnique_line (a : Γ((affineSpaceOver K 1).left, ⊤)) :
    ∃! C : ConnectionAlong (𝟙 (affineSpaceOver K 1)) (toPoint (affineSpaceOver K 1))
      (functionsModule (affineSpaceOver K 1)),
      toFun (C.act (le_self _) (partialField K 1 0) (ofFun 1)) = a := by
  refine (exists_partialField_eq K a).elim fun f hf => ?_
  have hC : toFun ((gauge (killsConstants_toPoint _) f (isPullback_toPoint _)).act (le_self _)
      (partialField K 1 0) (ofFun 1)) = a :=
    (congrArg₂ (· + ·) (apply_one (partialField K 1 0)) ((mul_one _).trans
      ((congrArg _ (restrictSections_self _ ⊤ f)).trans hf))).trans (zero_add a)
  exact ⟨_, hC, fun C' hC' => ext_of_generator (partialField K 1 0)
    (exists_eq_smul_partialField K) (hC'.trans hC.symm)⟩

/-- On the plane `d + x dy` is no connection relative to the point, as it is not flat. -/
theorem not_exists_plane : ¬ ∃ C : ConnectionAlong (𝟙 (affineSpaceOver K 2))
    (toPoint (affineSpaceOver K 2)) (functionsModule (affineSpaceOver K 2)),
    toFun (C.act (le_self _) (partialField K 2 0) (ofFun 1)) = 0 ∧
      toFun (C.act (le_self _) (partialField K 2 1) (ofFun 1)) =
        (affineSpaceCoordinates K 2).coord 0 := by
  rintro ⟨C, h0, h1⟩
  have hx : vectorFieldApply (partialField K 2 0) ((affineSpaceCoordinates K 2).coord 0) = 1 := by
    have h := vectorFieldApply_coordinateField_coordinateOn (isAffineOpen_affineSpace K 2)
      (affineSpaceCoordinates K 2) le_rfl 0 0
    rwa [if_pos rfl, coordinateOn, restrictSections_self] at h
  have e := apply_act_one C (partialField K 2 0) (partialField K 2 1)
  have e0 : vectorFieldApply (partialField K 2 0) (toFun (C.act (le_self _) (partialField K 2 1)
    (ofFun 1))) = 1 := (congrArg _ h1).trans hx
  have e1 : vectorFieldApply (partialField K 2 1) (toFun (C.act (le_self _) (partialField K 2 0)
    (ofFun 1))) = 0 := (congrArg _ h0).trans (map_zero _)
  have hb : ⁅partialField K 2 0, partialField K 2 1⁆ = 0 :=
    vectorFieldBracket_coordinateField _ _ _ _ _
  have e2 : toFun (C.act (le_self _) ⁅partialField K 2 0, partialField K 2 1⁆ (ofFun 1)) = 0 :=
    (congrArg (fun P => C.act (le_self _) P (ofFun 1)) hb).trans
      (DFunLike.congr_fun (map_zero (C.act (le_self _))) (ofFun 1))
  have : Nontrivial Γ((affineSpaceOver K 2).left, ⊤) :=
    (functionsOnSpec K (MvPolynomial (Fin 2) K)).injective.nontrivial
  exact one_ne_zero ((sub_zero _).symm.trans
    ((congrArg₂ (· - ·) e0 e1).symm.trans (e.trans e2)))

omit [CharZero K] in
/-- No fraction `p / q` of polynomials but zero is minus its derivative. -/
lemma eq_zero_of_mul_eq {p q : MvPolynomial (Fin 1) K} (hq : q ≠ 0)
    (h : p * q = p * MvPolynomial.pderiv 0 q - q * MvPolynomial.pderiv 0 p) : p = 0 := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he (f : MvPolynomial (Fin 1) K) :
      e (MvPolynomial.pderiv 0 f) = Polynomial.derivative (e f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [e]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hX : e (MvPolynomial.X 0) = Polynomial.X := by simp [e]
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, map_add, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, map_mul, map_one, hf, hX, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_comm Polynomial.X, add_comm]
  by_contra hp
  have hw : e p * e q = Polynomial.wronskian (e p) (e q) := by
    rw [← map_mul, h, map_sub, map_mul, map_mul, he, he, Polynomial.wronskian, mul_comm (e q)]
  have hd := Polynomial.degree_wronskian_lt_add (a := e p) (b := e q)
    (by simpa using hp) (by simpa using hq)
  rw [← hw, Polynomial.degree_mul] at hd
  exact lt_irrefl _ hd

lemma mul_eq_of_apply_eq_neg {A B : Type*} [CommRing A] [CommRing B] {r : A →+* B}
    (hr : Function.Injective r) {D : A → A} {D' : B → B} (hD : ∀ a, r (D a) = D' (r a))
    (hm : ∀ x y, D' (x * y) = x * D' y + y * D' x) {a b : A} {t : B} (hab : r a = r b * t)
    (ht : D' t = -t) : a * b = a * D b - b * D a := by
  have h : r (D a) = t * r (D b) - r a := by
    rw [hD, hab, hm, ht, hD, mul_neg, neg_add_eq_sub]
  apply hr
  rw [map_mul, map_sub, map_mul, map_mul, h, hab]
  ring

/-- The connection `d + dx` on the functions of the line has no horizontal section but zero. -/
lemma eq_zero_of_act_eq_zero {C : ConnectionAlong (𝟙 (affineSpaceOver K 1))
      (toPoint (affineSpaceOver K 1)) (functionsModule (affineSpaceOver K 1))}
    (hC : toFun (C.act (le_self _) (partialField K 1 0) (ofFun 1)) = 1)
    {V : (affineSpaceOver K 1).left.Opens} (s : Γ(functionsModule (affineSpaceOver K 1), V))
    (hs : C.act (le_self V) (restrictVectorField le_top (partialField K 1 0)) s = 0) : s = 0 := by
  let X := affineSpaceOver K 1
  let D (V : X.left.Opens) : vectorFields X V := restrictVectorField le_top (partialField K 1 0)
  have h1 : vectorFieldApply (D V) (toFun s) = -toFun s := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans (congrArg _ ?_)
      ((act_eq_add C (D V) (toFun s)).symm.trans hs))
    refine (mul_one (toFun s)).symm.trans (congrArg (toFun s * ·) ?_)
    exact ((congrArg toFun (act_restrict_one C (partialField K 1 0))).trans
      ((congrArg (restrictSections X le_top) hC).trans (map_one _))).symm
  rcases eq_or_ne V ⊥ with rfl | hV
  · exact Subsingleton.elim (α := Γ((affineSpaceOver K 1).left, ⊥)) _ _
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty V).1 hV
  obtain ⟨g, hg, hxg⟩ := (isAffineOpen_affineSpace K 1).exists_basicOpen_le ⟨x, hx⟩ trivial
  have : IsIntegral X.left := inferInstanceAs (IsIntegral (Spec _))
  have : Nonempty (X.left.basicOpen g) := ⟨⟨x, hxg⟩⟩
  let r : Γ(X.left, ⊤) →+* Γ(X.left, X.left.basicOpen g) := (restrictSections X le_top).toRingHom
  let t : Γ(X.left, X.left.basicOpen g) := restrictSections X hg (toFun s)
  have ht : vectorFieldApply (D _) t = -t :=
    (restrictSections_vectorFieldApply hg (D V) (toFun s)).symm.trans
      ((congrArg _ h1).trans (map_neg _ _))
  obtain ⟨n, a, ha⟩ :=
    exists_eq_pow_mul_of_isAffineOpen X.left ⊤ (isAffineOpen_affineSpace K 1) g t
  have hab : r a = r (g ^ n) * t := ha.trans (congrArg (· * t) (map_pow r g n).symm)
  have e := mul_eq_of_apply_eq_neg (map_injective_of_isIntegral X.left (homOfLE le_top))
    (r := r) (D := vectorFieldApply (partialField K 1 0)) (D' := vectorFieldApply (D _))
    (restrictSections_vectorFieldApply le_top _) (vectorFieldApply_mul _) hab ht
  have hu : IsUnit (r (g ^ n)) := by
    rw [map_pow]
    exact (X.left.toRingedSpace.isUnit_res_basicOpen g).pow n
  suffices h : t = 0 from map_injective_of_isIntegral X.left (homOfLE hg)
    (h.trans (map_zero (restrictSections X hg)).symm)
  refine hu.mul_left_cancel (hab.symm.trans (Eq.trans ?_ (mul_zero _).symm))
  obtain ⟨p, rfl⟩ := (functionsOnSpec K (MvPolynomial (Fin 1) K)).surjective a
  obtain ⟨q, hq⟩ := (functionsOnSpec K (MvPolynomial (Fin 1) K)).surjective (g ^ n)
  rw [← hq] at e hu
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [map_zero, map_zero, isUnit_zero_iff] at hu
    exact (mul_one _).symm.trans ((congrArg (_ * ·) hu.symm).trans (mul_zero _))
  · rw [partialField_apply, partialField_apply, ← map_mul, ← map_mul, ← map_mul, ← map_sub] at e
    rw [eq_zero_of_mul_eq K hq0 ((functionsOnSpec K _).injective e), map_zero, map_zero]

/-- A map that sends horizontal sections to horizontal sections need not be horizontal: on the line
the connection `d + dx` has no horizontal section but zero, and the identity from it to `d` is not
horizontal. -/
theorem exists_not_isHorizontal :
    ∃ C C' : ConnectionAlong (𝟙 (affineSpaceOver K 1)) (toPoint (affineSpaceOver K 1))
        (functionsModule (affineSpaceOver K 1)),
      (∀ (U V : (affineSpaceOver K 1).left.Opens)
        (h : V ≤ (𝟙 (affineSpaceOver K 1) : affineSpaceOver K 1 ⟶ _).left ⁻¹ᵁ U)
        (s : Γ(functionsModule (affineSpaceOver K 1), V)),
        (∀ P : vectorFields (affineSpaceOver K 1) U, C.act h P s = 0) → s = 0) ∧
      ¬ IsHorizontal C C' (𝟙 (affineSpaceOver K 1)) (Category.id_comp _)
        (idToPushforward (affineSpaceOver K 1)) := by
  have : Nontrivial Γ((affineSpaceOver K 1).left, ⊤) :=
    (functionsOnSpec K (MvPolynomial (Fin 1) K)).injective.nontrivial
  exact (existsUnique_line K 1).exists.elim fun C hC => (existsUnique_line K 0).exists.elim
    fun C' hC' => ⟨C, C', fun U V h s hs => eq_zero_of_act_eq_zero K hC s
      ((C.act_restrict h (le_self V) (restrictVectorField le_top (partialField K 1 0)) s).trans
        (hs _)), fun h =>
      one_ne_zero (hC.symm.trans ((act_eq_of_isHorizontal h _ _).trans hC'))⟩

end AffineSpace

section DModules

variable {K : Type u} [Field K] {X S : Over (Spec (CommRingCat.of K))}

/-- A connection on a module on `X` as an action of the vector fields. -/
def toFlatConnection {q : X ⟶ S} {N : X.left.Modules} (C : ConnectionAlong (𝟙 X) q N) :
    FlatConnection N where
  app U v hv := C.act (le_self U) ⟨v, hv⟩
  res i v hv s :=
    (C.act_map (le_self _) i ⟨v, hv⟩ s).trans (C.act_restrict i (le_self _) ⟨v, hv⟩ _).symm
  app_add hv hw s := DFunLike.congr_fun (map_add (C.act (le_self _)) ⟨_, hv⟩ ⟨_, hw⟩) s
  app_mulOn a v hv s := (C.act_smul (le_self _) a ⟨v, hv⟩ s).trans
    (congrArg (· • _) (pullSection_self a))
  leibniz {W v} hv a s := (congrArg (fun a : Γ(X.left, W) => C.act (le_self W) ⟨v, hv⟩ (a • s))
    (pullSection_self a)).symm.trans ((C.act_leibniz (le_self W) a ⟨v, hv⟩ s).trans
      (congrArg₂ (· + ·) (congrArg (· • s) (pullSection_self _))
        (congrArg (· • _) (pullSection_self a))))
  flat hv hw s := (C.act_lie (le_self _) ⟨_, hv⟩ ⟨_, hw⟩ s).symm

/-- A connection relative to the point on a module on a smooth scheme comes from a `D`-module. -/
theorem exists_dModule [CharZero K] [Smooth X.hom] {N : X.left.Modules}
    (C : ConnectionAlong (𝟙 X) (toPoint X) N) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : (forgetAction X).obj M ≅ N),
      ∀ (U : X.left.Opens) (P : vectorFields X U) (s : DSections M U),
        (e.hom.app U).hom (vectorFieldSMul M P s) = C.act (le_self U) P ((e.hom.app U).hom s) :=
  ⟨(toFlatConnection C).toDModule, (toFlatConnection C).forgetIso,
    fun _ P s => (toFlatConnection C).act_vectorField P.2 s⟩

end DModules

section General

variable {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules}

/-- The difference of two connections is linear over the functions of `X`. -/
theorem sub_linear (C C' : ConnectionAlong p q N) {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(X.left, U)) (P : vectorFields X U) (s : Γ(N, V)) :
    C.act h P (pullSection p h a • s) - C'.act h P (pullSection p h a • s) =
      pullSection p h a • (C.act h P s - C'.act h P s) :=
  (congrArg₂ (· - ·) (C.act_leibniz h a P s) (C'.act_leibniz h a P s)).trans
    ((add_sub_add_left_eq_sub _ _ _).trans (smul_sub _ _ _).symm)

/-- The curvature vanishes. -/
theorem curvature (C : ConnectionAlong p q N) {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (P Q : vectorFields X U) (s : Γ(N, V)) :
    C.act h P (C.act h Q s) = C.act h Q (C.act h P s) + C.act h ⁅P, Q⁆ s :=
  (sub_eq_iff_eq_add.1 (C.act_lie h P Q s).symm).trans (add_comm _ _)

end General

section BaseChange

variable {Z S' : Over (Spec (CommRingCat.of k))}

/-- The identity is horizontal only from a connection to itself. -/
theorem isHorizontal_id_iff {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules}
    (C C' : ConnectionAlong p q N) :
    IsHorizontal C C' (𝟙 Z) (Category.id_comp p)
      ((Scheme.Modules.pushforwardId Z.left).inv.app N) ↔ C = C' := by
  refine ⟨fun h => connectionAlong_ext h.2, ?_⟩
  rintro rfl
  exact ⟨⟨𝟙 S, (Category.id_comp q).trans (Category.comp_id q).symm⟩, fun _ _ _ _ _ => rfl⟩

/-- A map of modules over one product is horizontal exactly if it commutes with the covariant
derivatives. -/
theorem isHorizontal_comp_pushforwardId_iff {p : Z ⟶ X} {q : Z ⟶ S} {N N' : Z.left.Modules}
    (C : ConnectionAlong p q N) (C' : ConnectionAlong p q N') (φ : N ⟶ N') :
    IsHorizontal C C' (𝟙 Z) (Category.id_comp p)
        (φ ≫ (Scheme.Modules.pushforwardId Z.left).inv.app N') ↔
      ∀ (U : X.left.Opens) (V : Z.left.Opens) (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U)
        (s : Γ(N, V)), (φ.app V).hom (C.act h P s) = C'.act h P ((φ.app V).hom s) :=
  ⟨fun h => h.2, fun h => ⟨⟨𝟙 S, (Category.id_comp q).trans (Category.comp_id q).symm⟩, h⟩⟩

/-- The inverse image of functions. -/
def pullFunctions (g : Z ⟶ X) :
    functionsModule X ⟶ (Scheme.Modules.pushforward g.left).obj (functionsModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit _

/-- After a change of the base the inverse image of functions is horizontal if and only if it is so
on the function `1`. -/
theorem isHorizontal_pullFunctions_iff (b : S' ⟶ S)
    (C : ConnectionAlong (fst X S) (snd X S) (functionsModule (X ⊗ S)))
    (C' : ConnectionAlong (fst X S') (snd X S') (functionsModule (X ⊗ S'))) :
    IsHorizontal C C' (X ◁ b) (whiskerLeft_fst X b) (pullFunctions (X ◁ b)) ↔
      ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
        (P : vectorFields X U), pullSection (X ◁ b) le_rfl (toFun (C.act h P (ofFun 1))) =
          toFun (C'.act (preimage_whisker_le h) P (ofFun 1)) := by
  have h1 (V : (X ⊗ S).left.Opens) : ((pullFunctions (X ◁ b)).app V).hom (ofFun 1) = ofFun 1 :=
    map_one ((X ◁ b).left.app V).hom
  have hp {V : (X ⊗ S).left.Opens} (s : Γ(functionsModule (X ⊗ S), V)) :
      toFun (((pullFunctions (X ◁ b)).app V).hom s) = pullSection (X ◁ b) le_rfl (toFun s) := by
    change ((X ◁ b).left.app V).hom _ = ((X ◁ b).left.appLE V _ le_rfl).hom _
    rw [Scheme.Hom.app_eq_appLE]
  constructor
  · intro h U V hV P
    exact (hp _).symm.trans ((congrArg toFun (h.2 U V hV P (ofFun 1))).trans
      (congrArg (fun s => toFun (C'.act (preimage_whisker_le hV) P s)) (h1 V)))
  · refine fun h => ⟨⟨b, whiskerLeft_snd X b⟩, fun U V hV P s => ?_⟩
    have e : horizontalDefect C C' (pullFunctions (X ◁ b)) P V hV (ofFun 1) = 0 :=
      sub_eq_zero.2 ((congrArg (C'.act (preimage_whisker_le hV) P) (h1 V)).trans
        ((h U V hV P).symm.trans (hp _).symm))
    have e' := horizontalDefect_smul C C' (pullFunctions (X ◁ b)) P hV (toFun s) (ofFun 1)
    rw [e, smul_zero] at e'
    exact (sub_eq_zero.1 ((congrArg (horizontalDefect C C' (pullFunctions (X ◁ b)) P V hV)
      (mul_one (toFun s)).symm).trans e')).symm

end BaseChange

section Relative

/-- A relative connection in the usual form, in which all vector fields relative to `S` act by the
Leibniz rule on all functions, restricts to exactly one connection along `X`. -/
theorem existsUnique_restriction {N : (X ⊗ S).left.Modules}
    (D : RelativeConnection (snd X S) N) :
    ∃! C : ConnectionAlong (fst X S) (snd X S) N, IsRestriction D C :=
  existsUnique_connectionAlong D

/-- For smooth `X` over a field of characteristic zero the two notions agree: a connection along `X`
extends in exactly one way to all relative vector fields. -/
theorem existsUnique_extension {K : Type u} [Field K] [CharZero K]
    {X S : Over (Spec (CommRingCat.of K))} [Smooth X.hom] {N : (X ⊗ S).left.Modules}
    (C : ConnectionAlong (fst X S) (snd X S) N) :
    ∃! D : RelativeConnection (snd X S) N, IsRestriction D C :=
  existsUnique_relativeConnection C

end Relative

end ClassicalLanglands.ConnectionAlongSanity

end
