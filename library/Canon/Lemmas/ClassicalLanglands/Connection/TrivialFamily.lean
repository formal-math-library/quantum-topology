import Canon.ClassicalLanglands.ConnectionAlong
import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The connections `d + df` relative to a point, and the multiplicative group

For a scheme `A` over a field and a global function `f`, the connection `d + df` on the structure
sheaf of `A × pt`. On the multiplicative group the Euler field `T d/dT` separates these
connections, and the base field itself has no vector fields.

## Main results

* `ClassicalLanglands.TrivialFamily.connection`: the connection.
* `ClassicalLanglands.TrivialFamily.eq_zero_of_deriv_eq`: the separation on `Gm`.
* `ClassicalLanglands.TrivialFamily.vectorField_point`: no vector fields over a point.
* `ClassicalLanglands.TrivialFamily.exists_cover`: two proper opens covering `Gm`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  DerivedGeometry

namespace ClassicalLanglands.TrivialFamily

attribute [local instance] sectionsAlgebra

section Functions

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))}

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

lemma vectorField_add_apply {V : X.left.Opens} (P Q : vectorFields X V) (a : Γ(X.left, V)) :
    vectorFieldApply (P + Q) a = vectorFieldApply P a + vectorFieldApply Q a :=
  rfl

lemma vectorField_smul_apply {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) (P : vectorFields X U)
    (x : Γ(X.left, V)) : vectorFieldApply (restrictVectorField h (a • P)) x =
      restrictSections X h a * vectorFieldApply (restrictVectorField h P) x :=
  rfl

lemma apply_lie {V : X.left.Opens} (P Q : vectorFields X V) (a : Γ(X.left, V)) :
    vectorFieldApply ⁅P, Q⁆ a =
      vectorFieldApply P (vectorFieldApply Q a) - vectorFieldApply Q (vectorFieldApply P a) :=
  rfl

/-- The operator `v + v(f)` on functions. -/
def gaugeApply (f : Γ(X.left, ⊤)) {V : X.left.Opens} (P : vectorFields X V) (s : Γ(X.left, V)) :
    Γ(X.left, V) :=
  vectorFieldApply P s + vectorFieldApply P (restrictSections X le_top f) * s

lemma apply_one {V : X.left.Opens} (P : vectorFields X V) :
    vectorFieldApply P (1 : Γ(X.left, V)) = 0 := by
  have h := vectorFieldApply_mul P 1 1
  simp only [one_mul] at h
  simpa using h

lemma pullSection_comp (f : Z ⟶ Y) (g : Y ⟶ X) {U : X.left.Opens} {V : Y.left.Opens}
    {W : Z.left.Opens} (h : V ≤ g.left ⁻¹ᵁ U) (h' : W ≤ f.left ⁻¹ᵁ V)
    (h'' : W ≤ (f ≫ g).left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    pullSection f h' (pullSection g h a) = pullSection (f ≫ g) h'' a := by
  change ((g.left.appLE U V h) ≫ f.left.appLE V W h').hom a = _
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

lemma pullSection_congr {f g : Y ⟶ X} (e : f = g) {U : X.left.Opens} {V : Y.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) (h' : V ≤ g.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    pullSection f h a = pullSection g h' a := by
  subst e; rfl

lemma pullSection_restrict (f : Y ⟶ X) {U U' : X.left.Opens} {V : Y.left.Opens} (i : U' ≤ U)
    (h : V ≤ f.left ⁻¹ᵁ U') (h' : V ≤ f.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    pullSection f h (restrictSections X i a) = pullSection f h' a := by
  change (X.left.presheaf.map (homOfLE i).op ≫ f.left.appLE U' V h).hom a = _
  rw [Scheme.Hom.map_appLE]

lemma restrict_pullSection (f : Y ⟶ X) {U : X.left.Opens} {V V' : Y.left.Opens} (i : V' ≤ V)
    (h : V ≤ f.left ⁻¹ᵁ U) (h' : V' ≤ f.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    restrictSections Y i (pullSection f h a) = pullSection f h' a := by
  change (f.left.appLE U V h ≫ Y.left.presheaf.map (homOfLE i).op).hom a = _
  rw [Scheme.Hom.appLE_map]

end Functions

section Field

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))}

/-- The base point. -/
abbrev point (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) := 𝟙_ _

instance : Subsingleton (point k).left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

lemma eq_bot_or_eq_top_of_point (W : (point k).left.Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases W.carrier.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext h)
  · exact Or.inr (top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hx)

/-- Vector fields kill the functions that come from the base field. -/
lemma killsPoint (A : Over (Spec (CommRingCat.of k))) (V : A.left.Opens)
    (W : (point k).left.Opens) (hW : V ≤ (toUnit A : A ⟶ point k).left ⁻¹ᵁ W)
    (r : Γ((point k).left, W)) (P : vectorFields A V) :
    vectorFieldApply P (pullSection (toUnit A) hW r) = 0 := by
  rcases eq_bot_or_eq_top_of_point W with rfl | rfl
  · obtain rfl : V = ⊥ := le_bot_iff.1 hW
    exact Subsingleton.elim _ _
  · have hr : pullSection (toUnit A : A ⟶ point k) hW r =
        algebraMap k Γ(A.left, V) ((Scheme.ΓSpecIso (CommRingCat.of k)).hom r) := by
      change ((toUnit A : A ⟶ point k).left.appLE ⊤ V hW).hom r =
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ A.hom.appLE ⊤ V _).hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r))
      exact (congrArg _ ((Scheme.ΓSpecIso
        (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm_apply_apply r)).symm
    rw [hr, Algebra.algebraMap_eq_smul_one, map_smul, apply_one, smul_zero]

/-- The inverse of the projection `A × pt ⟶ A`. -/
abbrev incl (A : Over (Spec (CommRingCat.of k))) : A ⟶ A ⊗ point k := lift (𝟙 A) (toUnit A)

lemma fst_incl : fst A (point k) ≫ incl A = 𝟙 (A ⊗ point k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact toUnit_unique _ _

/-- The open of `A` below an open of `A × pt`. -/
abbrev below (V : (A ⊗ point k).left.Opens) : A.left.Opens := (incl A).left ⁻¹ᵁ V

lemma below_le {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
    (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U) : below V ≤ U := fun x hx => by
  have e : incl A ≫ fst A (point k) = 𝟙 A := lift_fst _ _
  have := h hx
  change ((incl A ≫ fst A (point k)).left) x ∈ U at this
  rwa [e] at this

lemma le_fst_below (V : (A ⊗ point k).left.Opens) :
    V ≤ (fst A (point k)).left ⁻¹ᵁ below V := fun x hx => by
  change ((fst A (point k) ≫ incl A).left) x ∈ V
  rw [fst_incl]
  exact hx

/-- A function on an open of `A × pt` as a function below. -/
abbrev push {V : (A ⊗ point k).left.Opens} : Γ((A ⊗ point k).left, V) →+* Γ(A.left, below V) :=
  pullSection (incl A) le_rfl

/-- A function below as a function on an open of `A × pt`. -/
abbrev back {V : (A ⊗ point k).left.Opens} : Γ(A.left, below V) →+* Γ((A ⊗ point k).left, V) :=
  pullSection (fst A (point k)) (le_fst_below V)

lemma back_push {V : (A ⊗ point k).left.Opens} (s : Γ((A ⊗ point k).left, V)) :
    back (push s) = s :=
  have h : V ≤ (fst A (point k) ≫ incl A).left ⁻¹ᵁ V := by rw [fst_incl]; exact fun _ hx => hx
  (pullSection_comp _ _ _ _ h s).trans ((pullSection_congr fst_incl h (fun _ hx => hx) s).trans
    ((pullSection_id _ s).trans (restrictSections_self _ _ _)))

lemma push_back {V : (A ⊗ point k).left.Opens} (a : Γ(A.left, below V)) :
    push (back (V := V) a) = a :=
  have e : incl A ≫ fst A (point k) = 𝟙 A := lift_fst _ _
  have h : below V ≤ (incl A ≫ fst A (point k)).left ⁻¹ᵁ below V := by
    rw [e]; exact fun _ hx => hx
  (pullSection_comp _ _ _ _ h a).trans ((pullSection_congr e h (fun _ hx => hx) a).trans
    ((pullSection_id _ a).trans (restrictSections_self _ _ _)))

lemma push_fst {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
    (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U) (a : Γ(A.left, U)) :
    push (pullSection (fst A (point k)) h a) = restrictSections A (below_le h) a := by
  rw [← pullSection_restrict (fst A (point k)) (below_le h) (le_fst_below V) h a]
  exact push_back _

lemma push_map {V V' : (A ⊗ point k).left.Opens} (i : V' ≤ V) (s : Γ((A ⊗ point k).left, V)) :
    push (restrictSections (A ⊗ point k) i s) =
      restrictSections A ((incl A).left.preimage_mono i) (push s) := by
  rw [pullSection_restrict _ i le_rfl ((incl A).left.preimage_mono i),
    restrict_pullSection _ _ le_rfl ((incl A).left.preimage_mono i)]

lemma back_map {V V' : (A ⊗ point k).left.Opens} (i : V' ≤ V) (a : Γ(A.left, below V)) :
    restrictSections (A ⊗ point k) i (back a) =
      back (restrictSections A ((incl A).left.preimage_mono i) a) := by
  rw [restrict_pullSection _ i (le_fst_below V) (i.trans (le_fst_below V)),
    pullSection_restrict _ _ _ (i.trans (le_fst_below V))]

/-- The covariant derivative of `d + df` on `A`. -/
abbrev gaugeOn (f : Γ(A.left, ⊤)) {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
    (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U) (P : vectorFields A U) (a : Γ(A.left, below V)) :
    Γ(A.left, below V) :=
  gaugeApply f (restrictVectorField (below_le h) P) a

section Laws

variable (f : Γ(A.left, ⊤)) {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
  (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U)

/-- The covariant derivative of `d + df` on `A × pt`. -/
def deriv (P : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) : Γ((A ⊗ point k).left, V) :=
  back (gaugeOn f h P (push s))

lemma deriv_add (P : vectorFields A U) (s t : Γ((A ⊗ point k).left, V)) :
    deriv f h P (s + t) = deriv f h P s + deriv f h P t := by
  refine (congrArg back ?_).trans (map_add back _ _)
  simp only [gaugeApply, map_add, mul_add]; abel

lemma add_deriv (P Q : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) :
    deriv f h (P + Q) s = deriv f h P s + deriv f h Q s := by
  refine (congrArg back ?_).trans (map_add back _ _)
  change gaugeApply f (restrictVectorField (below_le h) P + restrictVectorField (below_le h) Q)
    (push s) = _
  simp only [gaugeApply, vectorField_add_apply, add_mul]; abel

lemma deriv_map {V' : (A ⊗ point k).left.Opens} (i : V' ≤ V) (P : vectorFields A U)
    (s : Γ((A ⊗ point k).left, V)) :
    restrictSections _ i (deriv f h P s) = deriv f (i.trans h) P (restrictSections _ i s) := by
  refine (back_map i _).trans (congrArg back ?_)
  rw [gaugeOn, gaugeOn, push_map i]
  simp only [gaugeApply, map_add, map_mul, restrictSections_vectorFieldApply,
    restrictVectorField_trans, restrictSections_restrictSections]

lemma fun_mul_deriv (a : Γ((A ⊗ point k).left, V)) (P : vectorFields A U)
    (s : Γ((A ⊗ point k).left, V)) :
    a * deriv f h P s = back (push a * gaugeOn f h P (push s)) :=
  ((map_mul back _ _).trans (congrArg (· * _) (back_push a))).symm

lemma smul_deriv (a : Γ(A.left, U)) (P : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) :
    deriv f h (a • P) s = pullSection _ h a * deriv f h P s := by
  refine Eq.trans (congrArg back ?_) (fun_mul_deriv f h _ P s).symm
  rw [push_fst]
  simp only [gaugeOn, gaugeApply, vectorField_smul_apply]
  ring

lemma deriv_leibniz (a : Γ(A.left, U)) (P : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) :
    deriv f h P (pullSection _ h a * s) =
      pullSection _ h (vectorFieldApply P a) * s + pullSection _ h a * deriv f h P s := by
  have e : pullSection (fst A (point k)) h (vectorFieldApply P a) * s =
      back (push (pullSection (fst A (point k)) h (vectorFieldApply P a)) * push s) :=
    ((map_mul back _ _).trans (congrArg₂ (· * ·) (back_push _) (back_push s))).symm
  rw [fun_mul_deriv f h _ P s, e]
  refine Eq.trans (congrArg back ?_) (map_add back _ _)
  rw [gaugeOn, gaugeOn, map_mul, push_fst, push_fst]
  simp only [gaugeApply, vectorFieldApply_mul, restrictSections_vectorFieldApply]
  ring

lemma deriv_const {W : (point k).left.Opens} (hW : V ≤ (snd A (point k)).left ⁻¹ᵁ W)
    (r : Γ((point k).left, W)) (P : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) :
    deriv f h P (pullSection _ hW r * s) = pullSection _ hW r * deriv f h P s := by
  have hW' : below V ≤ (toUnit A : A ⟶ point k).left ⁻¹ᵁ W := by
    rw [show (toUnit A : A ⟶ point k) = incl A ≫ snd A (point k) from (lift_snd _ _).symm]
    exact (incl A).left.preimage_mono hW
  have e : push (pullSection (snd A (point k)) hW r) = pullSection (toUnit A) hW' r :=
    (pullSection_comp _ _ hW le_rfl ((incl A).left.preimage_mono hW) r).trans
      (pullSection_congr (lift_snd _ _) _ hW' r)
  refine Eq.trans (congrArg back ?_) (fun_mul_deriv f h _ P s).symm
  rw [gaugeOn, gaugeOn, map_mul, e]
  simp only [gaugeApply, vectorFieldApply_mul, killsPoint A _ W hW' r]
  ring

lemma deriv_lie (P Q : vectorFields A U) (s : Γ((A ⊗ point k).left, V)) :
    deriv f h ⁅P, Q⁆ s = deriv f h P (deriv f h Q s) - deriv f h Q (deriv f h P s) := by
  refine Eq.trans (congrArg back ?_) (map_sub back _ _)
  rw [deriv, deriv, push_back, push_back]
  simp only [gaugeOn, gaugeApply, restrictVectorField_lie, apply_lie, map_add,
    vectorFieldApply_mul]
  ring

end Laws

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The connection `d + df` relative to the base point. -/
def connection (f : Γ(A.left, ⊤)) :
    ConnectionAlong (fst A (point k)) (snd A (point k)) (functionsModule (A ⊗ point k)) where
  isPullback := IsPullback.of_hasPullback _ _
  act {_ V} h := AddMonoidHom.mk' (fun P => AddMonoidHom.mk'
      (fun s => (deriv f h P (toFun s) : Γ(functionsModule (A ⊗ point k), V)))
      fun s t => deriv_add f h P (toFun s) (toFun t))
    fun P Q => AddMonoidHom.ext fun s => add_deriv f h P Q (toFun s)
  act_map h i P s := deriv_map f h i P (toFun s)
  act_restrict _ _ _ _ := rfl
  act_smul h a P s := smul_deriv f h a P (toFun s)
  act_leibniz h a P s := deriv_leibniz f h a P (toFun s)
  act_const h hW r P s := deriv_const f h hW r P (toFun s)
  act_lie h P Q s := deriv_lie f h P Q (toFun s)

variable (A)

lemma push_one_gauge (f : Γ(A.left, ⊤)) {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
    (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U) (P : vectorFields A U) :
    deriv f h P 1 = pullSection _ h (vectorFieldApply P (restrictSections A le_top f)) := by
  rw [← back_push (pullSection (fst A (point k)) h
    (vectorFieldApply P (restrictSections A le_top f))), push_fst]
  refine congrArg back ?_
  rw [gaugeOn, map_one]
  simp only [gaugeApply, apply_one, zero_add,
    restrictSections_vectorFieldApply, restrictSections_restrictSections]
  exact _root_.mul_one _

/-- Pulling functions back identifies the structure sheaves. -/
lemma isIso_unitHom {Y Z : Scheme.{u}} (g : Z ⟶ Y) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (Scheme.Modules.unitToPushforward g)) :=
  (Scheme.Modules.pullbackUnitIso g).isIso_hom

lemma whisker_id (Y : Over (Spec (CommRingCat.of k))) : A ◁ 𝟙 Y = 𝟙 (A ⊗ Y) := by
  simp

lemma whisker_pull_deriv (f : Γ(A.left, ⊤)) {U : A.left.Opens} {V : (A ⊗ point k).left.Opens}
    (h : V ≤ (fst A (point k)).left ⁻¹ᵁ U)
    (h' : (A ◁ 𝟙 (point k)).left ⁻¹ᵁ V ≤ (fst A (point k)).left ⁻¹ᵁ U) (P : vectorFields A U)
    (x : Γ((A ⊗ point k).left, V)) :
    pullSection (A ◁ 𝟙 (point k)) le_rfl (deriv f h P x) =
      deriv f h' P (pullSection (A ◁ 𝟙 (point k)) le_rfl x) := by
  have e := whisker_id A (point k)
  have hV : (A ◁ 𝟙 (point k)).left ⁻¹ᵁ V ≤ V := by rw [e]; exact fun _ hx => hx
  have key : ∀ y : Γ((A ⊗ point k).left, V),
      pullSection (A ◁ 𝟙 (point k)) le_rfl y = restrictSections (A ⊗ point k) hV y := fun y =>
    (pullSection_congr e le_rfl hV y).trans (pullSection_id _ y)
  rw [key, key, deriv_map]

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
lemma unitHom_app {X' Y' : Over (Spec (CommRingCat.of k))} (g : Y' ⟶ X') (V : X'.left.Opens)
    (s : Γ(functionsModule X', V)) :
    toFun (X := Y') ((Scheme.Modules.Hom.app (Scheme.Modules.unitToPushforward g.left) V).hom s) =
      pullSection g le_rfl (toFun s) := by
  change (g.left.app V).hom _ = (g.left.appLE V _ le_rfl).hom _
  rw [Scheme.Hom.app_eq_appLE]

end Field

section ZeroGroup

variable {k : Type u} [Field k]

/-- The base field has no vector fields. -/
lemma vectorField_point {U : (point k).left.Opens} (P : vectorFields (point k) U) : P = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun s => ?_))
  have e : (toUnit (point k) : point k ⟶ point k) = 𝟙 _ := toUnit_unique _ _
  have hW : V.1 ≤ (toUnit (point k) : point k ⟶ point k).left ⁻¹ᵁ V.1 := by
    rw [e]; exact fun _ hx => hx
  have hs : pullSection (toUnit (point k)) hW s = s :=
    (pullSection_congr e hW (fun _ hx => hx) s).trans
      ((pullSection_id _ s).trans (restrictSections_self _ _ _))
  exact (congrArg (P.1.1 V) hs).symm.trans
    (killsPoint (point k) V.1 V.1 hW s (restrictVectorField V.2 P))

variable (T : Over (Spec (CommRingCat.of k)))

/-- The zero connection along the zero group. -/
def zeroConnection : ConnectionAlong (fst (point k) T) (snd (point k) T)
    (functionsModule (point k ⊗ T)) where
  isPullback := IsPullback.of_hasPullback _ _
  act h := 0
  act_map h i P s := map_zero _
  act_restrict _ _ _ _ := rfl
  act_smul h a P s := (smul_zero _).symm
  act_leibniz {U V} h a P s := by
    rw [vectorField_point P]
    change (0 : Γ(functionsModule (point k ⊗ T), V)) =
      pullSection _ h (0 : Γ((point k).left, U)) • s + pullSection _ h a •
        (0 : Γ(functionsModule (point k ⊗ T), V))
    rw [map_zero, zero_smul, smul_zero, add_zero]
  act_const h hW r P s := (smul_zero _).symm
  act_lie h P Q s := (sub_zero _).symm

end ZeroGroup

/-- The pushforward along an isomorphism is an equivalence. -/
lemma isEquivalence_pushforward {X Y : Scheme.{u}} (e : X ≅ Y) :
    (Scheme.Modules.pushforward e.hom).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward e.hom)
    (Scheme.Modules.pushforward e.inv)
    ((Scheme.Modules.pushforwardId X).symm ≪≫ Scheme.Modules.pushforwardCongr e.hom_inv_id.symm ≪≫
      (Scheme.Modules.pushforwardComp e.hom e.inv).symm)
    (Scheme.Modules.pushforwardComp e.inv e.hom ≪≫
      Scheme.Modules.pushforwardCongr e.inv_hom_id ≪≫
      Scheme.Modules.pushforwardId Y)).isEquivalence_functor

/-- Along an isomorphism a map is invertible if its adjoint is. -/
lemma isIso_of_isIso_adjoint {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] {M : Y.Modules}
    {N : X.Modules} (f : M ⟶ (Scheme.Modules.pushforward e).obj N)
    (hf : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction e).homEquiv _ _).symm f)) :
    IsIso f := by
  have := isEquivalence_pushforward (asIso e)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction e
  have : (Scheme.Modules.pushforward e).IsEquivalence := isEquivalence_pushforward (asIso e)
  rw [← (adj.homEquiv M N).apply_symm_apply f, Adjunction.homEquiv_unit]
  exact inferInstance

section MultiplicativeGroup

open LaurentPolynomial

variable (k : Type u) [Field k]

/-- The multiplicative group over a field. -/
abbrev gm : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k))

/-- The weights `n aₙ` of a Laurent polynomial. -/
def eulerLinear : LaurentPolynomial k →ₗ[k] LaurentPolynomial k where
  toFun x := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset x.coeff.support (fun n : ℤ => (n : k) * x.coeff n) fun n hn =>
      Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hn))
  map_add' x y := LaurentPolynomial.ext fun n => by simp [mul_add]
  map_smul' c x := LaurentPolynomial.ext fun n => by simp [mul_left_comm]

lemma coeff_eulerLinear (x : LaurentPolynomial k) (n : ℤ) :
    (eulerLinear k x).coeff n = (n : k) * x.coeff n :=
  rfl

lemma eulerLinear_single (n : ℤ) (a : k) :
    eulerLinear k (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n ((n : k) * a) := by
  refine LaurentPolynomial.ext fun m => ?_
  rw [coeff_eulerLinear, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases h : n = m
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The Euler derivation `T d/dT`. -/
def eulerDerivation : Derivation k (LaurentPolynomial k) (LaurentPolynomial k) :=
  Derivation.mk' (eulerLinear k) fun x y => by
    induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, smul_eq_mul]; ring
    | C_mul_T n a =>
      induction y using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, smul_eq_mul]; ring
      | C_mul_T m b =>
        simp only [← LaurentPolynomial.single_eq_C_mul_T, smul_eq_mul,
          AddMonoidAlgebra.single_mul_single, eulerLinear_single, add_comm m n,
          ← AddMonoidAlgebra.single_add, Int.cast_add]
        congr 1
        ring

lemma eulerDerivation_apply (x : LaurentPolynomial k) (n : ℤ) :
    (eulerDerivation k x).coeff n = (n : k) * x.coeff n :=
  rfl

lemma eulerDerivation_T : eulerDerivation k (T 1) = T 1 := by
  refine (eulerLinear_single k 1 1).trans ?_
  rw [Int.cast_one, _root_.mul_one]
  rfl

/-- A Laurent polynomial whose logarithmic derivative is a non-zero multiple of `T` is zero. -/
lemma eq_zero_of_euler {c : k} (hc : c ≠ 0) (x : LaurentPolynomial k)
    (h : eulerDerivation k x = LaurentPolynomial.C c * (T 1 * x)) : x = 0 := by
  by_contra hx
  have hs : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun e =>
    hx (LaurentPolynomial.ext fun a => by simp [e])
  set m := x.coeff.support.max' hs
  have hm : x.coeff m ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs)
  have hm' : x.coeff (m + 1) = 0 := Finsupp.notMem_support_iff.1 fun hmem => by
    have := Finset.le_max' _ _ hmem; omega
  have e := congrArg (fun p : LaurentPolynomial k => p.coeff (1 + m)) h
  simp only [eulerDerivation_apply] at e
  rw [← _root_.mul_assoc, ← LaurentPolynomial.single_eq_C_mul_T, add_comm 1 m, hm', mul_zero,
    add_comm m 1, AddMonoidAlgebra.coeff_single_mul_add] at e
  exact mul_ne_zero hc hm e.symm

/-- The functions on the multiplicative group. -/
def laurentEquiv : LaurentPolynomial k ≃+* Γ((gm k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).symm.commRingCatIsoToRingEquiv

/-- The coordinate of the multiplicative group. -/
abbrev coord : Γ((gm k).left, ⊤) := laurentEquiv k (T 1)

lemma laurentEquiv_C (c : k) :
    laurentEquiv k (LaurentPolynomial.C c) = algebraMap k Γ((gm k).left, ⊤) c := by
  have e : (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  change (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))).appLE ⊤ ⊤ le_top).hom c
  rw [e, Scheme.ΓSpecIso_inv_naturality]

/-- The derivation `T d/dT` of the functions on the multiplicative group. -/
def eulerFunctions : Derivation k Γ((gm k).left, ⊤) Γ((gm k).left, ⊤) :=
  Derivation.mk'
    { toFun := fun a => laurentEquiv k (eulerDerivation k ((laurentEquiv k).symm a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        simp only [Algebra.smul_def, RingHom.id_apply, ← laurentEquiv_C, map_mul,
          RingEquiv.symm_apply_apply, Derivation.leibniz]
        rw [show eulerDerivation k (LaurentPolynomial.C c) = 0 from
          (eulerDerivation k).map_algebraMap c]
        simp }
    fun a b => by
      simp [Derivation.leibniz]

theorem exists_euler : ∃ P : vectorFields (gm k) ⊤, ∀ a,
    vectorFieldApply P a = eulerFunctions k a := by
  have : IsAffine (gm k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (LaurentPolynomial k))))
  obtain ⟨P, hP, hD⟩ := exists_extension (isAffineOpen_top _) (eulerFunctions k)
  exact ⟨⟨P, fun W a b => hP W a b⟩, hD⟩

/-- The vector field `T d/dT`. -/
def euler : vectorFields (gm k) ⊤ := (exists_euler k).choose

lemma euler_apply (x : LaurentPolynomial k) :
    vectorFieldApply (euler k) (laurentEquiv k x) = laurentEquiv k (eulerDerivation k x) :=
  ((exists_euler k).choose_spec _).trans
    (congrArg (fun y => laurentEquiv k (eulerDerivation k y)) ((laurentEquiv k).symm_apply_apply x))

/-- On `Gm` a function with Euler derivative a non-zero multiple of `T` times itself vanishes. -/
lemma eq_zero_of_euler_apply {c : k} (hc : c ≠ 0) (a : Γ((gm k).left, ⊤))
    (h : vectorFieldApply (euler k) a = algebraMap k _ c * (coord k * a)) : a = 0 := by
  obtain ⟨x, rfl⟩ := (laurentEquiv k).surjective a
  rw [euler_apply, ← laurentEquiv_C, ← map_mul, ← map_mul] at h
  rw [eq_zero_of_euler k hc x ((laurentEquiv k).injective h), map_zero]

lemma eq_zero_of_deriv {c : k} (hc : c ≠ 0) (f : Γ((gm k).left, ⊤))
    {V : (gm k ⊗ point k).left.Opens} (hV : V = ⊤) (s : Γ((gm k ⊗ point k).left, V))
    (h : deriv f (show V ≤ (fst (gm k) (point k)).left ⁻¹ᵁ ⊤ from fun _ _ => trivial) (euler k) s =
      0)
    (hf : vectorFieldApply (euler k) f = algebraMap k _ c * coord k) : s = 0 := by
  subst hV
  have h' := congrArg push h
  rw [deriv, push_back, map_zero] at h'
  let a : Γ((gm k).left, ⊤) := push s
  have ha : vectorFieldApply (euler k) a + vectorFieldApply (euler k) f * a = 0 := by
    exact (congrArg (fun b : Γ((gm k).left, ⊤) => vectorFieldApply (euler k) a +
      vectorFieldApply (euler k) b * a) (restrictSections_self (gm k) ⊤ f).symm).trans h'

  rw [hf] at ha
  have h0 : a = 0 := eq_zero_of_euler_apply k (neg_ne_zero.2 hc) a (by
    rw [map_neg]; linear_combination ha)
  exact (back_push s).symm.trans ((congrArg back h0).trans (map_zero _))

lemma euler_coord : vectorFieldApply (euler k) (coord k) = algebraMap k _ 1 * coord k := by
  rw [euler_apply, eulerDerivation_T, map_one, _root_.one_mul]

/-- The functions on the base point are non-trivial. -/
lemma nontrivial_top {W : (point k).left.Opens} (hW : W = ⊤) : Nontrivial Γ((point k).left, W) := by
  subst hW
  exact (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial

/-- A section on which `d + df` acts by a different multiple of `T` vanishes. -/
lemma eq_zero_of_deriv_eq {c d : k} (hcd : c - d ≠ 0) (f : Γ((gm k).left, ⊤))
    (s : Γ((gm k ⊗ point k).left, ⊤))
    (hV : (⊤ : (gm k ⊗ point k).left.Opens) ≤ (fst (gm k) (point k)).left ⁻¹ᵁ ⊤)
    (h : deriv f hV (euler k) s =
      pullSection (fst (gm k) (point k)) hV (algebraMap k _ d * coord k) * s)
    (hf : vectorFieldApply (euler k) f = algebraMap k _ c * coord k) : s = 0 := by
  have h' : gaugeOn f hV (euler k) (push s) =
      restrictSections (gm k) (below_le hV) (algebraMap k _ d * coord k) * push s := by
    have e := congrArg push h
    rw [deriv, push_back, map_mul, push_fst] at e
    exact e
  let a : Γ((gm k).left, ⊤) := push s
  have ha : vectorFieldApply (euler k) a + vectorFieldApply (euler k) f * a =
      (algebraMap k _ d * coord k) * a :=
    ((congrArg (fun b : Γ((gm k).left, ⊤) => vectorFieldApply (euler k) a +
      vectorFieldApply (euler k) b * a) (restrictSections_self (gm k) ⊤ f).symm).trans h').trans
        (congrArg (· * a) (restrictSections_self (gm k) ⊤ _))
  rw [hf] at ha
  have h0 : a = 0 := eq_zero_of_euler_apply k (neg_ne_zero.2 hcd) a (by
    rw [map_neg, map_sub]; linear_combination ha)
  exact (back_push s).symm.trans ((congrArg back h0).trans (map_zero _))

lemma coord_ne_zero : coord k ≠ 0 := fun h => by
  have h' : (T 1 : LaurentPolynomial k) = 0 := (laurentEquiv k).injective (h.trans (map_zero _).symm)
  have := congrArg (fun p : LaurentPolynomial k => p.coeff 1) h'
  simp at this

lemma not_isUnit_T_sub (c : kˣ) :
    ¬ IsUnit ((T 1 : LaurentPolynomial k) - LaurentPolynomial.C (c : k)) := fun h => by
  have e := h.map (LaurentPolynomial.eval₂ (RingHom.id k) c)
  rw [map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C] at e
  simp at e

/-- In characteristic other than two `Gm` is covered by two proper opens. -/
lemma exists_cover [NeZero (2 : k)] : ∃ W : ULift.{u} Bool → (gm k).left.Opens,
    (∀ i, W i ≠ ⊤) ∧ (⊤ : (gm k).left.Opens) ≤ iSup W := by
  let c : ULift.{u} Bool → kˣ := fun i => if i.down then 1 else -1
  let f : ULift.{u} Bool → Γ((gm k).left, ⊤) := fun i =>
    laurentEquiv k (T 1 - LaurentPolynomial.C (c i : k))
  refine ⟨fun i => (gm k).left.basicOpen (f i), fun i e => ?_, ?_⟩
  · have hu : IsUnit (f i) := by
      have hr : IsUnit (restrictSections (gm k) (le_top : (gm k).left.basicOpen (f i) ≤ ⊤) (f i)) :=
        RingedSpace.isUnit_res_basicOpen _ (f i)
      have h2 := hr.map (restrictSections (gm k) e.ge)
      rwa [restrictSections_restrictSections, restrictSections_self] at h2
    have h3 := hu.map (laurentEquiv k).symm
    rw [RingEquiv.symm_apply_apply] at h3
    exact not_isUnit_T_sub k _ h3
  · have : IsAffine (gm k).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (LaurentPolynomial k))))
    have hs : Ideal.span (Set.range f) = ⊤ := by
      refine (Ideal.eq_top_iff_one _).2 ?_
      have h2 : algebraMap k Γ((gm k).left, ⊤) (1 / 2) * (f ⟨false⟩ - f ⟨true⟩) = 1 := by
        simp only [f, c, ← laurentEquiv_C, ← map_sub, ← map_mul]
        refine (congrArg (laurentEquiv k) ?_).trans (map_one _)
        simp only [Bool.false_eq_true, if_false, if_true, Units.val_neg, Units.val_one, map_neg,
          map_one, sub_neg_eq_add, add_sub_sub_cancel, one_add_one_eq_two]
        rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero, map_one]
      rw [← h2]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span ⟨_, rfl⟩)
        (Ideal.subset_span ⟨_, rfl⟩))
    have := ((isAffineOpen_top (gm k).left).iSup_basicOpen_eq_self_iff (s := Set.range f)).2 hs
    rw [iSup_range'] at this
    exact this.ge

end MultiplicativeGroup

end ClassicalLanglands.TrivialFamily

end
