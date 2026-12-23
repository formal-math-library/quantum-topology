import Canon.Lemmas.ComplementaryLemmas.HomotopyLimit.Families
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Homotopy limits over a category with an initial object

For a diagram of quasicategories on a category with an initial object, evaluation at that object is
a trivial fibration from the homotopy limit to the value there.  A strict cone with apex `A` has a
comparison map from `A` to the homotopy limit, by constant families.

## Main results

* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_eval`: evaluation at an initial object.
* `ComplementaryLemmas.HomotopyLimit.exists_comparison`: the comparison map of a strict cone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Monadicity
open Export (relativeNerve)

namespace ComplementaryLemmas.HomotopyLimit

variable {J : Type u} [SmallCategory J] {D : J ⥤ SSet.{u}} {K : SSet.{u}}

variable (D) in
/-- The inclusion of the homotopy limit into the Bousfield-Kan end. -/
noncomputable def incl : homotopyLimit D ⟶ end_ (bkDiagram D) :=
  (homotopyLimitSubcomplex D).ι

instance : Mono (incl D) :=
  inferInstanceAs (Mono (homotopyLimitSubcomplex D).ι)

/-- Maps to the homotopy limit land in it. -/
theorem range_comp_incl_le (k : K ⟶ homotopyLimit D) :
    Subcomplex.range (k ≫ incl D) ≤ homotopyLimitSubcomplex D := by
  rintro n _ ⟨a, rfl⟩
  exact (k.app n a).2

/-- Maps that land in the homotopy limit factor through it. -/
theorem exists_comp_incl_eq (f : K ⟶ end_ (bkDiagram D))
    (hf : Subcomplex.range f ≤ homotopyLimitSubcomplex D) :
    ∃ k : K ⟶ homotopyLimit D, k ≫ incl D = f :=
  ⟨Subcomplex.lift f hf, Subcomplex.lift_ι f hf⟩

variable (D) in
/-- The value of a point of the homotopy limit at an object. -/
noncomputable def eval (i : J) : homotopyLimit D ⟶ D.obj i :=
  lift (const (ComposableArrows.mk₀ (Over.mk (𝟙 i)) : (nerve (Over i)) _⦋0⦌)) (𝟙 _) ≫
    MonoidalClosed.uncurry (incl D ≫ proj D i)

/-- The value at an object, by families. -/
theorem comp_eval_app (k : K ⟶ homotopyLimit D) (i : J) (n : SimplexCategory) (a : K.obj (op n)) :
    (k ≫ eval D i).app (op n) a =
      (ofEnd (k ≫ incl D)).val n ((const (objVertex i) : K ⟶ nerve J).app (op n) a, a) := by
  have h : (k ≫ eval D i).app (op n) a = (component (ofEnd (k ≫ incl D)) i).app (op n)
      ((const (ComposableArrows.mk₀ (Over.mk (𝟙 i)) : (nerve (Over i)) _⦋0⦌)).app (op n) a, a) := by
    rw [component_ofEnd, Category.assoc, MonoidalClosed.uncurry_natural_left]
    rfl
  refine h.trans ?_
  exact congrArg (fun g : D.obj i ⟶ D.obj i => g.app (op n) _) (D.map_id i)

/-- The family of the map of a family is this family. -/
theorem ofHom_eq {b : K ⟶ nerve J} {φ : Family b D} {σ : K ⟶ relativeNerve D}
    (h : σ ≫ Export.relativeNerve.proj D = b) (e : σ = φ.toHom) : Family.ofHom σ h = φ := by
  subst e
  exact Family.ofHom_toHom φ

/-- **Evaluation at an initial object is a trivial fibration.** -/
theorem trivialFibrations_eval (hD : ∀ j, Quasicategory (D.obj j)) {i : J} (hi : IsInitial i) :
    trivialFibrations (eval D i) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro k b w
  have hv : IsStronglyInitial (X := nerve J) (objVertex i) := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial hi n σ hσ
  obtain ⟨c, hc₀, hc₁, hcv⟩ := hv.exists_contraction
  have hq : IsCoCartesianFibration (Export.relativeNerve.proj D) := by
    have := isCoCartesianFibration_proj_comp hD (𝟙 (nerve J))
    rwa [Category.comp_id] at this
  have huv : lift (const (objVertex i)) (𝟙 K) ≫ (ofEnd (k ≫ incl D)).toHom =
      j ≫ b ≫ valueIncl D i := by
    rw [← Category.assoc j, ← w.w]
    refine Monadicity.hom_ext (b := const (objVertex i)) ?_ ?_ fun n a => ?_
    · rw [Category.assoc, Family.toHom_proj, lift_fst]
    · rw [Category.assoc, valueIncl_proj, comp_const]
    · refine (congrArg (fun φ : Family (fst (nerve J) K) D => φ.val n
        ((const (objVertex i) : K ⟶ nerve J).app (op n) a, a)) (Family.ofHom_toHom _)).trans ?_
      refine (comp_eval_app k i n a).symm.trans ?_
      exact (congrArg (fun φ : Family (const (objVertex i) : D.obj i ⟶ nerve J) D => φ.val n
        ((k ≫ eval D i).app (op n) a)) (Family.ofHom_toHom (constFamily D i))).symm
  have hedge (e : (nerve J) _⦋1⦌) (a : K _⦋0⦌) : IsCoCartesianEdge (Export.relativeNerve.proj D)
      ((ofEnd (k ≫ incl D)).toHom.app _ (e, K.σ 0 a)) := by
    refine isCoCartesianEdge_proj hD _ ?_
    have h := (range_le_homotopyLimitSubcomplex_iff _).1 (range_comp_incl_le k) e a
    rw [← Family.ofHom_toHom (ofEnd (k ≫ incl D))] at h
    exact h
  obtain ⟨u, hu, hju, hiu, he⟩ := hq.exists_family_extension_of_contraction hc₀ hc₁ hcv j (fst _ _)
    (ofEnd (k ≫ incl D)).toHom (b ≫ valueIncl D i)
    (by rw [Family.toHom_proj, whiskerLeft_fst])
    (by rw [Category.assoc, valueIncl_proj, comp_const, lift_fst]) huv hedge
  let ψ : Family (fst (nerve J) L) D := Family.ofHom u hu
  obtain ⟨l, hl⟩ := exists_comp_incl_eq (toEnd ψ) ((range_le_homotopyLimitSubcomplex_iff _).2
    fun e a => by
      rw [ofEnd_toEnd]
      exact isInvertibleEdge_lastValue hD (he e a) _)
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [← cancel_mono (incl D), Category.assoc, hl]
    refine (comp_toEnd j ψ (ofEnd (k ≫ incl D)) fun n a => ?_).trans (toEnd_ofEnd _)
    have h := ofHom_eq ((Category.assoc _ _ _).trans ((congrArg _ hu).trans
      (whiskerLeft_fst _ _))) hju
    exact (congrArg (fun φ : Family (fst (nerve J) K) D => φ.val n a) h).symm
  · ext n a
    refine (comp_eval_app l i n.unop a).trans ?_
    rw [hl, ofEnd_toEnd]
    have key (σ : L ⟶ relativeNerve D)
        (h : σ ≫ Export.relativeNerve.proj D = const (objVertex i)) (e : σ = b ≫ valueIncl D i) :
        (Family.ofHom σ h).val n.unop a = b.app n a := by
      subst e
      exact congrArg (fun φ : Family (const (objVertex i) : D.obj i ⟶ nerve J) D =>
        φ.val n.unop (b.app n a)) (Family.ofHom_toHom (constFamily D i))
    exact key _ (by rw [Category.assoc, hu, lift_fst]) hiu

variable {A : SSet.{u}}

/-- **The comparison map.** A strict cone on a diagram has a map from its apex to the homotopy limit
whose components are constant at the values of the legs. -/
theorem exists_comparison (p : ∀ x, A ⟶ D.obj x)
    (hp : ∀ {x y : J} (g : x ⟶ y), p x ≫ D.map g = p y) :
    ∃ c : A ⟶ homotopyLimit D, ∀ x, c ≫ (homotopyLimitSubcomplex D).ι ≫ end_.π (bkDiagram D) x =
      p x ≫ MonoidalClosed.curry (snd (nerve (Over x)) (D.obj x)) := by
  let φ := family (K := A) (D := D) (fun x => snd (nerve (Over x)) A ≫ p x) fun g => by
    rw [Category.assoc, hp, whiskerRight_snd_assoc]
  obtain ⟨c, hc⟩ := exists_comp_incl_eq (toEnd φ) ((range_le_homotopyLimitSubcomplex_iff _).2
    fun e a => by
      rw [ofEnd_toEnd]
      exact ⟨(Edge.InvStruct.invStructId ((p _).app _ a)).ofEq
        (σ_naturality_apply (p (e.obj (Fin.last 1))) 0 a).symm⟩)
  refine ⟨c, fun x => ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ proj D x) hc).trans ?_)
  rw [toEnd_proj, component_family, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]

end ComplementaryLemmas.HomotopyLimit
