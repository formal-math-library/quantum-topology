import Canon.Bridge.Proofs.InfinityCat.Sifted.NerveUnderCocones
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceCriterion
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveFibration
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveUnder
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# The elements of a diagram of spaces that turns coproducts into products are sifted

Let `P` be a diagram of Kan complexes on a category with binary coproducts which sends them to
products up to weak equivalence.  Over the base the relative nerves of `P` under two objects and
under their coproduct retract to the values of `P`, so the projection of the contravariant
relative nerve has the diagonal property, and the relative nerve is sifted.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15 (proof).

## Main results

* `InfinityCat.relativeContravariantNerve.isWeakEquivalence_desc_underCone`
* `InfinityCat.relativeContravariantNerve.isSifted`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.relativeContravariantNerve

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {P : Iᵒᵖ ⥤ SSet.{u}}

/-- A simplex over a pulled back diagram is a simplex and a chain over the same chain. -/
theorem map_proj_injective (F : J ⥤ I) (m : SimplexCategoryᵒᵖ) :
    Function.Injective fun s : (relativeContravariantNerve (F.op ⋙ P)).obj m =>
      ((map F (𝟙 (F.op ⋙ P))).app m s, (proj (F.op ⋙ P)).app m s) := by
  rintro ⟨c, f, hf⟩ ⟨c', f', hf'⟩ h
  obtain ⟨h₁, rfl : c = c'⟩ := Prod.ext_iff.1 h
  refine ContravariantNerveSimplex.ext rfl (heq_of_eq ?_)
  exact eq_of_heq (ContravariantNerveSimplex.ext_iff.1 h₁).2

/-- A simplex over a chain comes from the pulled back diagram along a lift of the chain. -/
theorem exists_map_eq (F : J ⥤ I) {m : SimplexCategoryᵒᵖ} (d : ComposableArrows J m.unop.len)
    (σ : (relativeContravariantNerve P).obj m) (h : d ⋙ F = (proj P).app m σ) :
    ∃ s : (relativeContravariantNerve (F.op ⋙ P)).obj m,
      (map F (𝟙 (F.op ⋙ P))).app m s = σ ∧ (proj (F.op ⋙ P)).app m s = d := by
  obtain ⟨c, f, hf⟩ := σ
  obtain rfl : d ⋙ F = c := h
  exact ⟨{ chain := d, family := f, compat := hf }, rfl, rfl⟩

/-- Chains under a coproduct are determined by their restrictions to the summands. -/
theorem underCoproductChain_ext {a b c : I} {l : a ⟶ c} {r : b ⟶ c}
    (hc : IsColimit (BinaryCofan.mk l r))
    {n : ℕ} {s t : ComposableArrows (Under c) n} (hl : s ⋙ Under.map l = t ⋙ Under.map l)
    (hr : s ⋙ Under.map r = t ⋙ Under.map r) : s = t := by
  have hf : s ⋙ Under.forget c = t ⋙ Under.forget c :=
    congrArg (· ⋙ Under.forget a) hl
  have ho : ∀ i, s.obj i = t.obj i := fun i => by
    have key : ∀ {x : I} (k : x ⟶ c), s ⋙ Under.map k = t ⋙ Under.map k →
        k ≫ (s.obj i).hom ≫ eqToHom (Functor.congr_obj hf i) = k ≫ (t.obj i).hom := by
      intro x k hk
      have e : ∀ {p q : Under x} (h : p = q), p.hom ≫ eqToHom (congrArg (·.right) h) = q.hom := by
        rintro p _ rfl
        exact Category.comp_id _
      exact (Category.assoc _ _ _).symm.trans (e (Functor.congr_obj hk i))
    refine StructuredArrow.obj_ext _ _ (Functor.congr_obj hf i) ?_
    exact BinaryCofan.IsColimit.hom_ext hc (key l hl) (key r hr)
  refine CategoryTheory.Functor.ext ho fun i j f => ?_
  ext
  have := Functor.congr_hom hf f
  simpa using this

/-- Chains under two objects over the same chain come from one under their coproduct. -/
theorem exists_underChain {a b c : I} {l : a ⟶ c} {r : b ⟶ c}
    (hc : IsColimit (BinaryCofan.mk l r)) {n : ℕ} (s : ComposableArrows (Under a) n)
    (t : ComposableArrows (Under b) n) (h : s ⋙ Under.forget a = t ⋙ Under.forget b) :
    ∃ w : ComposableArrows (Under c) n, w ⋙ Under.map l = s ∧ w ⋙ Under.map r = t := by
  let e : ∀ i, (t.obj i).right = (s.obj i).right := fun i => (Functor.congr_obj h i).symm
  let u : ∀ i, c ⟶ (s.obj i).right := fun i =>
    hc.desc (BinaryCofan.mk (s.obj i).hom ((t.obj i).hom ≫ eqToHom (e i)))
  have hl : ∀ i, l ≫ u i = (s.obj i).hom := fun i => hc.fac _ ⟨WalkingPair.left⟩
  have hr : ∀ i, r ≫ u i = (t.obj i).hom ≫ eqToHom (e i) := fun i =>
    hc.fac _ ⟨WalkingPair.right⟩
  have hw : ∀ {i j} (f : i ⟶ j), (t.map f).right ≫ eqToHom (e j) =
      eqToHom (e i) ≫ (s.map f).right := fun {i j} f => by
    have := Functor.congr_hom h f
    have key : ∀ {p q p' q' : I} (g : p ⟶ q) (g' : p' ⟶ q') (ep : p' = p) (eq' : q = q'),
        g' = eqToHom ep ≫ g ≫ eqToHom eq' → g ≫ eqToHom eq' = eqToHom ep.symm ≫ g' := by
      rintro p q _ _ g g' rfl rfl rfl
      simp
    exact key (t.map f).right (s.map f).right (e i).symm (e j) this
  have hu : ∀ {i j} (f : i ⟶ j), u i ≫ (s.map f).right = u j := fun {i j} f => by
    refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · change l ≫ u i ≫ (s.map f).right = l ≫ u j
      rw [reassoc_of% hl i, hl j, Under.w]
    · change r ≫ u i ≫ (s.map f).right = r ≫ u j
      rw [reassoc_of% hr i, hr j, ← hw f, ← Category.assoc, Under.w]
  refine ⟨
    { obj := fun i => Under.mk (u i)
      map := fun f => Under.homMk (s.map f).right (hu f)
      map_id := fun i => Under.UnderMorphism.ext (congrArg (·.right) (s.map_id i))
      map_comp := fun f g => Under.UnderMorphism.ext (congrArg (·.right) (s.map_comp f g)) },
    ?_, ?_⟩
  · refine CategoryTheory.Functor.ext
      (fun i => StructuredArrow.obj_ext _ _ rfl ((Category.comp_id _).trans (hl i))) fun i j f => ?_
    ext
    change (s.map f).right = _
    simp only [Under.comp_right, Under.eqToHom_right]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine CategoryTheory.Functor.ext (fun i => StructuredArrow.obj_ext _ _ (e i).symm ?_)
      fun i j f => ?_
    · refine (congrArg (· ≫ eqToHom (e i).symm) (hr i)).trans ?_
      simp
    · ext
      change (s.map f).right = _
      simp only [Under.comp_right, Under.eqToHom_right]
      have key : ∀ {p q p' q' : I} (g : p ⟶ q) (g' : p' ⟶ q') (ep : p' = p) (eq' : q = q'),
          g ≫ eqToHom eq' = eqToHom ep.symm ≫ g' → g' = eqToHom ep ≫ g ≫ eqToHom eq' := by
        rintro p q _ _ g g' rfl rfl hg
        simpa using hg.symm
      exact key _ _ _ _ (hw f)

variable (P) in
/-- The retraction to the value at an object is a weak equivalence. -/
theorem isWeakEquivalence_desc_underCone (a : I) :
    Canon.IsWeakEquivalence (desc (underCone P a)) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_underCone P a
  refine Canon.IsWeakEquivalence.of_homotopy_inverse _
    (inclusion (underDiagram P a) (Under.mk (𝟙 a))) (Homotopy.ofCylinder H h₀ h₁) ?_
  exact (congrArg (fun f => Homotopy f (𝟙 (P.obj (op a)))) (inclusion_desc_underCone P a)).mpr
    (Homotopy.constant _)

variable (P) in
/-- The simplices under an object, as pairs of a simplex and a cocone over the same chain. -/
def underComparison (a : I) : relativeContravariantNerve (underDiagram P a) ⟶
    (baseChange.complex (coconeSpace_o.apex (nervePoint a)) (proj P) : SSet.{u}) :=
  Subcomplex.lift (lift (underForget P a) (proj (underDiagram P a) ≫ underCocones a)) (by
    rintro m - ⟨s, rfl⟩
    rfl)

variable (P) in
theorem bijective_underComparison (a : I) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((underComparison P a).app m) := by
  refine ⟨fun s t h => map_proj_injective (Under.forget a) m ?_, fun ⟨⟨σ, x⟩, hσ⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    exact Prod.ext h₁ (injective_underCocones a m h₂)
  · obtain ⟨d, rfl⟩ := surjective_underCocones a m x
    obtain ⟨s, hs, hd⟩ := exists_map_eq (P := P) (Under.forget a) d σ hσ.symm
    exact ⟨s, Subtype.ext (Prod.ext hs (congrArg ((underCocones a).app m) hd))⟩

variable {a b c : I} (l : a ⟶ c) (r : b ⟶ c)

variable (P) in
/-- The simplices under a coproduct, as simplices with cocones under both summands. -/
def bothComparison : relativeContravariantNerve (underDiagram P c) ⟶
    (baseChange.both (nervePoint a) (nervePoint b) (proj P) : SSet.{u}) :=
  Subcomplex.lift (lift (underRestrict r ≫ underComparison P b)
      (proj (underDiagram P c) ≫ nerveMap (Under.map l) ≫ underCocones a)) (by
    rintro m - ⟨s, rfl⟩
    rfl)

theorem bothComparison_diagonalMap :
    bothComparison P l r ≫ baseChange.diagonalMap (nervePoint a) (nervePoint b) (proj P) =
      lift (underRestrict l ≫ underComparison P a) (underRestrict r ≫ underComparison P b) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Eq.refl ((underComparison P a).app m ((underRestrict l).app m s),
      (underComparison P b).app m ((underRestrict r).app m s))

variable {l r} in
theorem bijective_bothComparison (hc : IsColimit (BinaryCofan.mk l r)) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((bothComparison P l r).app m) := by
  refine ⟨fun s t h => map_proj_injective (Under.forget c) m ?_, fun ⟨⟨z, x⟩, hx⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h₁)
    exact Prod.ext h₃ (underCoproductChain_ext hc (injective_underCocones a m h₂)
      (injective_underCocones b m h₄))
  · obtain ⟨⟨σ, y⟩, hy⟩ := z
    obtain ⟨d, rfl⟩ := surjective_underCocones a m x
    obtain ⟨d', rfl⟩ := surjective_underCocones b m y
    obtain ⟨w, hl, hr⟩ := exists_underChain hc d d' (hx.symm.trans hy)
    obtain ⟨s, hs, hw⟩ := exists_map_eq (P := P) (Under.forget c) w σ
      ((congrArg (· ⋙ Under.forget b) hr).trans hy.symm)
    refine ⟨s, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hs ?_)) ?_)⟩
    · exact congrArg ((underCocones b).app m) ((congrArg (· ⋙ Under.map r) hw).trans hr)
    · exact congrArg ((underCocones a).app m) ((congrArg (· ⋙ Under.map l) hw).trans hl)

/-- **Sifted elements.** The contravariant relative nerve of a diagram of Kan complexes that
turns binary coproducts into products up to weak equivalence is sifted, if it is not empty. -/
theorem isSifted (hP : ∀ i, KanComplex (P.obj i))
    (hI : ∀ a b : I, ∃ (c : I) (l : a ⟶ c) (r : b ⟶ c),
      Nonempty (IsColimit (BinaryCofan.mk l r)) ∧
        Canon.IsWeakEquivalence (lift (P.map l.op) (P.map r.op)))
    (hne : Nonempty ((relativeContravariantNerve P) _⦋0⦌)) :
    IsSifted (relativeContravariantNerve P) := by
  have hd : IsDiagonalEquivalence (proj P) := fun x y => by
    obtain ⟨a, rfl⟩ : ∃ a, nervePoint a = x :=
      ⟨nerveEquiv (SSet.yonedaEquiv x),
        (congrArg SSet.yonedaEquiv.symm (nerveEquiv.symm_apply_apply _)).trans
          (SSet.yonedaEquiv.symm_apply_apply x)⟩
    obtain ⟨b, rfl⟩ : ∃ b, nervePoint b = y :=
      ⟨nerveEquiv (SSet.yonedaEquiv y),
        (congrArg SSet.yonedaEquiv.symm (nerveEquiv.symm_apply_apply _)).trans
          (SSet.yonedaEquiv.symm_apply_apply y)⟩
    obtain ⟨c, l, r, ⟨hc⟩, hw⟩ := hI a b
    have : ∀ d : I, IsIso (underComparison P d) := fun d => by
      have := fun m => (isIso_iff_bijective _).2 (bijective_underComparison P d m)
      exact NatIso.isIso_of_isIso_app _
    have : IsIso (bothComparison P l r) := by
      have := fun m => (isIso_iff_bijective _).2 (bijective_bothComparison (P := P) hc m)
      exact NatIso.isIso_of_isIso_app _
    rw [← Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (bothComparison P l r)), bothComparison_diagonalMap,
      show lift (underRestrict l ≫ underComparison P a) (underRestrict r ≫ underComparison P b) =
        lift (underRestrict l) (underRestrict r) ≫
          (underComparison P a ⊗ₘ underComparison P b) by simp,
      Canon.IsWeakEquivalence.comp_iff_left ((Canon.IsWeakEquivalence.of_isIso _).tensorHom
        (Canon.IsWeakEquivalence.of_isIso _)),
      ← Canon.IsWeakEquivalence.comp_iff_left ((isWeakEquivalence_desc_underCone P a).tensorHom
        (isWeakEquivalence_desc_underCone P b))]
    have e : lift (underRestrict l) (underRestrict r) ≫
        (desc (underCone P a) ⊗ₘ desc (underCone P b)) =
          desc (underCone P c) ≫ lift (P.map l.op) (P.map r.op) := by
      simp [underRestrict_desc, CartesianMonoidalCategory.comp_lift]
    rw [e]
    exact (isWeakEquivalence_desc_underCone P c).comp hw
  have h := hd.isSifted_of_rightFibration (hasLiftingProperty_horn_proj P hP) hne
  exact ⟨h.1, (Export.isCofinal_iff_o _).2 h.2⟩

end InfinityCat.relativeContravariantNerve

end
