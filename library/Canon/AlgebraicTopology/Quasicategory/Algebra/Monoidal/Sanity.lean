import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.InfinityCat.TrivialOverAssociative
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.MonoidalSanity

/-- The standard ordering `[0, 1]` is recorded in order (`x ⊗ y`, `x` first).
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem ofOrdering_tensor_fibre :
    (Ass.ofOrdering (m := 2) [0, 1] (by decide)).fibre 0 = [0, 1] := rfl

/-- `[0, 1]` and `[1, 0]` name different maps of `Assoc^⊗` over the same fold `⟨2⟩ → ⟨1⟩`.
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem ofOrdering_ne_swap :
    Ass.ofOrdering (m := 2) [0, 1] (by decide) ≠ Ass.ofOrdering (m := 2) [1, 0] (by decide) ∧
      ∀ x, (Ass.ofOrdering (m := 2) [0, 1] (by decide)).toFinPointed.hom.toFun x =
        (Ass.ofOrdering (m := 2) [1, 0] (by decide)).toFinPointed.hom.toFun x :=
  ⟨fun h => absurd (congrArg (fun f => f.fibre 0) h) (by decide), by decide⟩

/-- The tensor product of any `T` lies over the standard ordering `[0, 1]`, not `[1, 0]`.
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem tensor_over_standard_ordering {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) : ∃ H, IsCocartesianTransportOver q
      (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) T.pair (T.tensor ≫ monoidalι q) H :=
  T.transport_tensor

/-- The unit lies over `[] : ⟨0⟩ → ⟨1⟩`, an active map (a nullary operation).
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem unit_over_empty_ordering {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) : (∃ e : C _⦋1⦌, q.app _ (C.δ 1 e) = assVertex 0 ∧
      C.δ 0 e = (monoidalι q).app _ T.unit ∧
      q.app _ e = assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil) ∧ IsCocartesianEdge q e) ∧
      FinPointed.IsActive (Ass.ofOrdering (m := 0) [] List.nodup_nil).toFinPointed :=
  ⟨T.unit_transport, by unfold FinPointed.IsActive; decide⟩

/-- Degenerate case: the empty simplicial set over `N(Assoc^⊗)` carries no unit and tensor product
(its fibre over `⟨1⟩` has no vertex to serve as `1`).
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem isEmpty_monoidalTensorUnit_bot :
    IsEmpty (MonoidalTensorUnit (⊥ : assNerve.{u}.Subcomplex).ι) := by
  refine ⟨fun T => ?_⟩
  have := ((monoidalι _).app _ T.unit).2
  simp at this

/-- `pair(x, y)` lies in `C^⊗_⟨2⟩`: `pair ≫ q` is constant at `⟨2⟩` (the source of the coCartesian
transport over `[0] : ⟨2⟩ → ⟨1⟩`).
Catalogue: ht-con-monoidal-product-and-unit-object. -/
theorem MonoidalTensorUnit.pair_comp {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) : T.pair ≫ q = const (assVertex 2) := by
  obtain ⟨H, h₀, -, hq, -⟩ := T.transport_fst
  rw [← h₀, Category.assoc, hq, lift_snd_assoc, const_comp]
  congr 1

/-- Every edge is coCartesian for an identity map (the horn's lift is the base simplex). -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- Degenerate case: the empty simplicial set over `N(Assoc^⊗)` is not a monoidal ∞-category
(it has no unit: the fibre over `⟨0⟩` is empty).
Catalogue: ht-def-monoidal-category. -/
theorem not_isMonoidalInfinityCategory_empty :
    ¬ IsMonoidalInfinityCategory (⊥ : assNerve.{u}.Subcomplex).ι := by
  rintro ⟨_, ⟨_, _, _, h4⟩, _⟩
  obtain ⟨x, _⟩ := h4 0 (fun i => i.elim0) (fun i => i.elim0)
  simpa using x.2

/-- The terminal case: the identity of `N(Assoc^⊗)` is a monoidal ∞-category exactly when `Assoc^⊗` is
an ∞-operad (the identity is a coCartesian fibration and preserves inert edges).
Catalogue: ht-def-monoidal-category. -/
theorem isMonoidalInfinityCategory_id_iff :
    IsMonoidalInfinityCategory (𝟙 assNerve.{u}) ↔ IsInfinityOperad assProj.{u} := by
  refine ⟨fun h => by simpa using h.2.1, fun h => ⟨⟨?_, fun x g hg => ⟨g, ?_, rfl,
    isCocartesianEdge_id g⟩⟩, by simpa using h, fun e he => by simpa using he⟩⟩
  · exact MorphismProperty.id_mem _ _
  · simpa using hg

/-- The inverse of an invertible object is invertible (the definition is two-sided).
Catalogue: ht-def-invertible-object-picard-groupoid. -/
theorem IsInvertibleObject.inverse_invertible {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) {c : (monoidalUnderlying q) _⦋0⦌} (hc : IsInvertibleObject T c) :
    ∃ d, IsInvertibleObject T d ∧ Nonempty (hoObj (T.tensor.app _ (c, d)) ≅ hoObj T.unit) := by
  obtain ⟨d, h₁, h₂⟩ := hc
  exact ⟨d, ⟨c, h₂, h₁⟩, h₁⟩

/-- Every object of the Picard subcategory `C⁰` is invertible.
Catalogue: ht-def-invertible-object-picard-groupoid. -/
theorem isInvertibleObject_of_mem_picard {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) {c : (monoidalUnderlying q) _⦋0⦌}
    (hc : c ∈ (picardSubcategory T).obj (op ⦋0⦌)) : IsInvertibleObject T c := by
  simpa using hc (𝟙 _)

/-- Invariance: invertibility of an object transfers from `c` to `c'` along an isomorphism
`hoObj c ≅ hoObj c'` in `hC`.
Catalogue: ht-def-invertible-object-picard-groupoid. -/
theorem IsInvertibleObject.of_iso {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) {c c' : (monoidalUnderlying q) _⦋0⦌}
    (e : hoObj c ≅ hoObj c') (hc : IsInvertibleObject T c) : IsInvertibleObject T c' := by
  obtain ⟨d, ⟨i₁⟩, ⟨i₂⟩⟩ := hc
  have hr : ∀ x, (hoFunctor.map (lift (𝟙 _) (const d) ≫ T.tensor)).toFunctor.obj (hoObj x) =
      hoObj (T.tensor.app _ (x, d)) := fun x => by
    have : (lift (𝟙 _) (const d) ≫ T.tensor).app _ x = T.tensor.app _ (x, d) := by
      show T.tensor.app _ (x, (const d).app _ x) = _
      rw [const_app, Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _)]
      simp
    exact congrArg hoObj this
  have hl : ∀ x, (hoFunctor.map (lift (const d) (𝟙 _) ≫ T.tensor)).toFunctor.obj (hoObj x) =
      hoObj (T.tensor.app _ (d, x)) := fun x => by
    have : (lift (const d) (𝟙 _) ≫ T.tensor).app _ x = T.tensor.app _ (d, x) := by
      show T.tensor.app _ ((const d).app _ x, x) = _
      rw [const_app, Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _)]
      simp
    exact congrArg hoObj this
  exact ⟨d, ⟨eqToIso (hr c').symm ≪≫
      ((hoFunctor.map (lift (𝟙 _) (const d) ≫ T.tensor)).toFunctor.mapIso e).symm ≪≫
        eqToIso (hr c) ≪≫ i₁⟩,
    ⟨eqToIso (hl c').symm ≪≫
      ((hoFunctor.map (lift (const d) (𝟙 _) ≫ T.tensor)).toFunctor.mapIso e).symm ≪≫
        eqToIso (hl c) ≪≫ i₂⟩⟩

/-- Two universal arrows from `F` to the same object have isomorphic sources. -/
theorem iso_of_bijective {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x x' : A} {y : B}
    {e : F.obj x ⟶ y} {e' : F.obj x' ⟶ y}
    (u : ∀ E, Function.Bijective fun f : E ⟶ x => F.map f ≫ e)
    (u' : ∀ E, Function.Bijective fun f : E ⟶ x' => F.map f ≫ e') : Nonempty (x ≅ x') := by
  obtain ⟨f, hf⟩ := (u x').2 e'
  obtain ⟨g, hg⟩ := (u' x).2 e
  have hf' : F.map f ≫ e = e' := hf
  have hg' : F.map g ≫ e' = e := hg
  refine ⟨⟨g, f, (u x).1 ?_, (u' x').1 ?_⟩⟩
  · change F.map (g ≫ f) ≫ e = F.map (𝟙 x) ≫ e
    rw [F.map_comp, F.map_id, Category.assoc, hf', hg', Category.id_comp]
  · change F.map (f ≫ g) ≫ e' = F.map (𝟙 x') ≫ e'
    rw [F.map_comp, F.map_id, Category.assoc, hg', hf', Category.id_comp]

/-- Internal homs are unique: two internal homs `d^c` are equivalent in every `h(C^K)`.
Catalogue: ht-def-internal-hom-object. -/
theorem IsInternalHom.unique {C : SSet.{u}} {q : C ⟶ assNerve.{u}} (T : MonoidalTensorUnit q)
    {c d h h' : (monoidalUnderlying q) _⦋0⦌} {ev : Edge ((tensorRight T c).app _ h) d}
    {ev' : Edge ((tensorRight T c).app _ h') d} (H : IsInternalHom T c d h ev)
    (H' : IsInternalHom T c d h' ev') (K : SSet.{u}) :
    Nonempty (hoObj ((curry (snd K (monoidalUnderlying q))).app _ h) ≅
      hoObj ((curry (snd K (monoidalUnderlying q))).app _ h')) := by
  obtain ⟨_, u⟩ := H K
  obtain ⟨_, u'⟩ := H' K
  exact iso_of_bijective _ u u'

/-- Every map `E ⊗ c → d` (in `h(C^K)`) factors through `ev` (existence of transposes).
Catalogue: ht-def-internal-hom-object. -/
theorem IsInternalHom.exists_transpose {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) {c d h : (monoidalUnderlying q) _⦋0⦌}
    {ev : Edge ((tensorRight T c).app _ h) d} (H : IsInternalHom T c d h ev) (K : SSet.{u})
    (E : hoFunctor.obj ((ihom K).obj (monoidalUnderlying q)))
    (φ : (hoFunctor.map ((ihom K).map (tensorRight T c))).toFunctor.obj E ⟶
      hoObj ((curry (snd K (monoidalUnderlying q))).app _ d)) :
    ∃ (hK : _) (f : E ⟶ hoObj ((curry (snd K (monoidalUnderlying q))).app _ h)),
      (hoFunctor.map ((ihom K).map (tensorRight T c))).toFunctor.map f ≫ eqToHom hK ≫
        Truncated.HomotopyCategory.homMk (ev.map (curry (snd K _))).toTruncated = φ := by
  obtain ⟨hK, u⟩ := H K
  obtain ⟨f, hf⟩ := (u E).2 φ
  exact ⟨hK, f, hf⟩

/-- Variance: `tensorRight T c` is `x ↦ x ⊗ c` on vertices (`c` on the right).
Catalogue: ht-def-internal-hom-object. -/
theorem tensorRight_app {C : SSet.{u}} {q : C ⟶ assNerve.{u}} (T : MonoidalTensorUnit q)
    (c x : (monoidalUnderlying q) _⦋0⦌) :
    (tensorRight T c).app _ x = T.tensor.app _ (x, c) := by
  show T.tensor.app _ (x, (const c).app _ x) = _
  rw [const_app, Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _)]
  simp

/-- Non-vacuity: the `∃ hK` conjunct of `IsInternalHom` always holds (`(- ⊗ c)_*` commutes with
the constant-diagram functor on vertices), so it does not make the predicate vacuously false.
Catalogue: ht-def-internal-hom-object. -/
theorem hK_holds {C : SSet.{u}} {q : C ⟶ assNerve.{u}} (T : MonoidalTensorUnit q)
    (c h : (monoidalUnderlying q) _⦋0⦌) (K : SSet.{u}) :
    (hoFunctor.map ((ihom K).map (tensorRight T c))).toFunctor.obj
        (hoObj ((curry (snd K (monoidalUnderlying q))).app _ h)) =
      hoObj ((curry (snd K (monoidalUnderlying q))).app _ ((tensorRight T c).app _ h)) := by
  have : curry (snd K (monoidalUnderlying q)) ≫ (ihom K).map (tensorRight T c) =
      tensorRight T c ≫ curry (snd K (monoidalUnderlying q)) := by
    rw [← curry_natural_right, ← curry_natural_left]; rfl
  exact congrArg hoObj (congrArg (fun g => g.app (op ⦋0⦌) h) this)

/-- The fibre over `⟨1⟩` of the identity of `N(Assoc^⊗)` (a point). -/
abbrev terminalFibre : SSet.{u} := monoidalUnderlying (𝟙 assNerve.{u})

/-- Vertices of `N(Assoc^⊗)` are determined by their object. -/
theorem assNerve_vertex_ext {a b : assNerve.{u} _⦋0⦌} (h : a.down.obj 0 = b.down.obj 0) : a = b :=
  ULift.ext _ _ (ComposableArrows.ext₀ h)

/-- For the identity of `N(Assoc^⊗)`, the fibre inclusion is constant at `⟨1⟩`. -/
theorem monoidalι_id : monoidalι (𝟙 assNerve.{u}) = const (assVertex 1) := by
  have h := pullback.condition (f := 𝟙 assNerve.{u}) (g := const (X := Δ[0]) (assVertex 1))
  rw [Category.comp_id] at h
  rw [monoidalι, h, comp_const]

/-- The fibre of the identity of `N(Assoc^⊗)` is terminal. -/
def isTerminalTerminalFibre : IsTerminal (terminalFibre.{u}) :=
  IsTerminal.ofUniqueHom
    (fun X => pullback.lift (const (assVertex 1)) (stdSimplex.isTerminalObj₀.from X)
      (by rw [Category.comp_id, comp_const]))
    (fun _ f => pullback.hom_ext
      (by rw [pullback.lift_fst]; exact (congrArg (f ≫ ·) monoidalι_id).trans (comp_const _ _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

instance : Subsingleton (terminalFibre.{u} _⦋0⦌) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (isTerminalTerminalFibre.hom_ext _ _)⟩

/-- The unique vertex of the terminal fibre. -/
def terminalFibreVertex : terminalFibre.{u} _⦋0⦌ := yonedaEquiv (isTerminalTerminalFibre.from Δ[0])

/-- Over the identity of `N(Assoc^⊗)`, `snd ≫ yonedaEquiv.symm g` is a coCartesian transport
over `g` between the constant maps at `⟨m⟩` and `⟨1⟩`. -/
theorem exists_cocartesianTransportOver_id {A : SSet.{u}} {m : ℕ} (g : Ass.Hom m 1)
    (F₀ F₁ : A ⟶ assNerve.{u}) (h₀ : F₀ = const (assVertex m)) (h₁ : F₁ = const (assVertex 1)) :
    ∃ H, IsCocartesianTransportOver (𝟙 assNerve.{u}) (assEdge g) F₀ F₁ H := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm (assEdge g), ?_, ?_, by rw [Category.comp_id], fun a =>
    isCocartesianEdge_id _⟩
  · rw [lift_snd_assoc, const_comp, h₀]
    exact congrArg _ (assNerve_vertex_ext rfl)
  · rw [lift_snd_assoc, const_comp, h₁]
    exact congrArg _ (assNerve_vertex_ext rfl)

/-- The terminal case `𝟙 N(Assoc^⊗)` carries a unit and tensor product: the unit is the unique
vertex of the fibre, `pair` is constant at `⟨2⟩`, the tensor is `fst`, and every transport is
`snd ≫ yonedaEquiv.symm g`. -/
def tensorUnitId : MonoidalTensorUnit (𝟙 assNerve.{u}) where
  unit := terminalFibreVertex
  unit_transport := ⟨assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil),
    assNerve_vertex_ext rfl, by rw [monoidalι_id, const_app]; exact assNerve_vertex_ext rfl, rfl,
    isCocartesianEdge_id _⟩
  pair := const (assVertex 2)
  tensor := fst _ _
  transport_fst := exists_cocartesianTransportOver_id _ _ _ rfl (by rw [monoidalι_id, comp_const])
  transport_snd := exists_cocartesianTransportOver_id _ _ _ rfl (by rw [monoidalι_id, comp_const])
  transport_tensor :=
    exists_cocartesianTransportOver_id _ _ _ rfl (by rw [monoidalι_id, comp_const])

/-- Terminal case of ⸢`1` is invertible⸣: over `tensorUnitId` every vertex, in
particular `tensorUnitId.unit`, is invertible (the fibre has one vertex).
Catalogue: ht-def-invertible-object-picard-groupoid. -/
theorem isInvertibleObject_id (c : terminalFibre.{u} _⦋0⦌) : IsInvertibleObject tensorUnitId c :=
  ⟨c, ⟨eqToIso (congrArg hoObj (Subsingleton.elim _ _))⟩,
    ⟨eqToIso (congrArg hoObj (Subsingleton.elim _ _))⟩⟩

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Degenerate (terminal) case: over `tensorUnitId` every `(c, d, h, ev)` is an internal hom
(every `h(C^K)` is the terminal category).
Catalogue: ht-def-internal-hom-object. -/
theorem isInternalHom_id (c d h : terminalFibre.{u} _⦋0⦌)
    (ev : Edge ((tensorRight tensorUnitId c).app _ h) d) :
    IsInternalHom tensorUnitId c d h ev := by
  intro K
  refine ⟨hK_holds tensorUnitId c h K, fun E => ?_⟩
  let Y := (ihom K).obj terminalFibre.{u}
  have hT : IsTerminal Y := isTerminalTerminalFibre.isTerminalObj (ihom K) _
  have h₀ : Unique (Y _⦋0⦌) :=
    { default := yonedaEquiv (hT.from _)
      uniq := fun _ => yonedaEquiv.symm.injective (hT.hom_ext _ _) }
  have h₁ : Subsingleton (Y _⦋1⦌) := ⟨fun _ _ => yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have : Unique (((SSet.truncation 2).obj Y) _⦋0⦌₂) := h₀
  have : Subsingleton (((SSet.truncation 2).obj Y) _⦋1⦌₂) := h₁
  have so : Subsingleton (hoFunctor.obj ((ihom K).obj terminalFibre.{u})) :=
    inferInstanceAs (Subsingleton ((SSet.truncation 2).obj Y).HomotopyCategory)
  have sh : ∀ x y : hoFunctor.obj ((ihom K).obj terminalFibre.{u}), Subsingleton (x ⟶ y) :=
    fun x y => Truncated.HomotopyCategory.subsingleton_hom _ x y
  exact ⟨fun a b _ => (sh _ _).elim a b, fun _ =>
    ⟨eqToHom (so.elim _ _), (sh _ _).elim _ _⟩⟩

/-- Agreement: a semisimplicial object of the nerve of a category `D` is a functor
`Δ_sᵒᵖ ⥤ D`, i.e. a semisimplicial object of `D` in the 1-categorical sense.
Catalogue: ht-def-semisimplicial-object. -/
theorem semiSimplicialObjectIn_nerve (D : Type u) [Category.{u} D] :
    Nonempty (SemiSimplicialObjectIn (nerve D) ≃
      (Cat.of (AsSmall.{u} SemiSimplexCategoryᵒᵖ) ⟶ Cat.of D)) :=
  ⟨(nerveFunctor.fullyfaithful.homEquiv (X := Cat.of (AsSmall.{u} SemiSimplexCategoryᵒᵖ))
    (Y := Cat.of D)).symm⟩

/-- Degenerate case: the point `Δ[0]` has exactly one semisimplicial object.
Catalogue: ht-def-semisimplicial-object. -/
theorem semiSimplicialObjectIn_point : Subsingleton (SemiSimplicialObjectIn Δ[0]) :=
  ⟨fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The Segal face `{1, 2} ↪ [3]` is the inclusion of consecutive vertices `1, 2`.
Catalogue: ht-def-nonunital-monoid-object. -/
theorem semiSimplexSegalInclusion_three_one :
    SemiSimplexCategory.homEquiv (semiSimplexSegalInclusion 3 1) 0 = 1 ∧
      SemiSimplexCategory.homEquiv (semiSimplexSegalInclusion 3 1) 1 = 2 := ⟨rfl, rfl⟩

/-- Degenerate case `n = 0`: for a nonunital monoid object, `X[0]` is final (the empty product).
Catalogue: ht-def-nonunital-monoid-object. -/
theorem IsNonunitalMonoidObject.zero_final {C : SSet.{u}}
    {X : SemiSimplicialObjectIn C} (hX : IsNonunitalMonoidObject X) :
    IsProductCone ((AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map X).toFunctor).mapCone
      (Fan.mk (op ⦋0⦌ₛ) fun k : Fin 0 => (semiSimplexSegalInclusion 0 k).op)) :=
  hX 0

/-- Every vertex of `Mon^nu(C)` is a nonunital monoid object.
Catalogue: ht-def-nonunital-monoid-object. -/
theorem isNonunitalMonoidObject_of_mem {C : SSet.{u}} {F}
    (hF : F ∈ (nonunitalMonoidObjects C).obj (op ⦋0⦌)) :
    IsNonunitalMonoidObject (homOfVertex F) := by
  simpa using hF (𝟙 _)

/-- In a category with (at most) one object and subsingleton hom-sets, every cone is a
limit cone. -/
def isLimitOfSubsingleton {J A : Type*} [Category J] [Category A] [Subsingleton A]
    [∀ x y : A, Subsingleton (x ⟶ y)] {F : J ⥤ A} (c : Cone F) : IsLimit c where
  lift _ := eqToHom (Subsingleton.elim _ _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Instance: the unique semisimplicial object of the point `Δ[0]` is a nonunital monoid object
(every `h(Δ[0]^K)` is the terminal category).
Catalogue: ht-def-nonunital-monoid-object. -/
theorem isNonunitalMonoidObject_point (X : SemiSimplicialObjectIn (Δ[0] : SSet.{u})) :
    IsNonunitalMonoidObject X := by
  intro n K
  let Y := (ihom K).obj (Δ[0] : SSet.{u})
  have hT : IsTerminal Y := stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _
  have h₀ : Unique (Y _⦋0⦌) :=
    { default := yonedaEquiv (hT.from _)
      uniq := fun _ => yonedaEquiv.symm.injective (hT.hom_ext _ _) }
  have h₁ : Subsingleton (Y _⦋1⦌) := ⟨fun _ _ => yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have : Unique (((SSet.truncation 2).obj Y) _⦋0⦌₂) := h₀
  have : Subsingleton (((SSet.truncation 2).obj Y) _⦋1⦌₂) := h₁
  let : Subsingleton (hoFunctor.obj Y) :=
    inferInstanceAs (Subsingleton ((SSet.truncation 2).obj Y).HomotopyCategory)
  let : ∀ x y : hoFunctor.obj Y, Subsingleton (x ⟶ y) := fun x y =>
    Truncated.HomotopyCategory.subsingleton_hom _ x y
  exact ⟨isLimitOfSubsingleton _⟩

/-- Non-instance: the constant semisimplicial object at `true` of the nerve of the discrete
category on `Bool` is not a nonunital monoid object (`X[0] = true` is not final: there is no
morphism `false ⟶ true`, detected in `h(C^{Δ[0]})` by evaluation).
Catalogue: ht-def-nonunital-monoid-object. -/
theorem not_isNonunitalMonoidObject_const :
    ¬ IsNonunitalMonoidObject (C := nerve (Discrete (ULift.{u} Bool)))
      (nerveMap ((Functor.const _).obj ⟨⟨true⟩⟩)) := by
  intro h
  obtain ⟨hl⟩ := h 0 Δ[0]
  let N := nerve (Discrete (ULift.{u} Bool))
  let ev : (ihom Δ[0]).obj N ⟶ N :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev Δ[0]).app N
  have hev : curry (snd Δ[0] N) ≫ ev = 𝟙 N := by
    have : curry (snd Δ[0] N) ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from N) (𝟙 N) ≫ (Δ[0] ◁ curry (snd Δ[0] N)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    simp only [ev, ← Category.assoc, this]
    rw [Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]
  have hv : ∀ v, ev.app _ ((curry (snd Δ[0] N)).app _ v) = v := fun v => by
    simpa using congrArg (fun g : N ⟶ N => g.app (op ⦋0⦌) v) hev
  let G := Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map ev)
  let E : hoFunctor.obj ((ihom Δ[0]).obj N) :=
    hoObj ((curry (snd Δ[0] N)).app _ (nerveEquiv.symm ⟨⟨false⟩⟩))
  have h' := Discrete.eq_of_hom
    (G.map (hl.lift ⟨E, ⟨fun k => k.as.elim0, fun k => k.as.elim0⟩⟩))
  change (nerveEquiv (C := Discrete (ULift.{u} Bool)) (ev.app (op ⦋0⦌)
      ((curry (snd Δ[0] N)).app _ (nerveEquiv.symm ⟨⟨false⟩⟩)))).as =
    (nerveEquiv (C := Discrete (ULift.{u} Bool)) (ev.app (op ⦋0⦌) ((curry (snd Δ[0] N)).app _
      ((nerveMap ((Functor.const (AsSmall SemiSimplexCategoryᵒᵖ)).obj ⟨⟨true⟩⟩)).app _
        (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌ₛ))))))).as at h'
  rw [hv] at h'
  erw [hv] at h'
  have h'' : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ := h'
  simp at h''

/-- `δ⁰ : [1] → [2]` (image `{1, 2}`) is inert: it is `subinterval 1 1`.
Catalogue: ht-def-inert-morphism-2. -/
theorem isInert_delta_zero : SimplexCategory.IsInert (SimplexCategory.δ (n := 1) 0) :=
  ⟨1, le_rfl, by ext i; fin_cases i <;> rfl⟩

/-- Non-instance: `δ¹ : [1] → [2]` (image `{0, 2}`, the active map) is not inert.
Catalogue: ht-def-inert-morphism-2. -/
theorem not_isInert_delta_one : ¬ SimplexCategory.IsInert (SimplexCategory.δ (n := 1) 1) := by
  rintro ⟨j, h, hj⟩
  have h0 : (0 : ℕ) = 0 + j := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 0 : Fin 3) : ℕ)) hj
  have h1 : (2 : ℕ) = 1 + j := congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => ((g.toOrderHom 1 : Fin 3) : ℕ)) hj
  omega

/-- The vertex `[0]` of `N(Δᵒᵖ)`. -/
abbrev deltaOpVertexZero : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))

/-- Non-instance: for `q : Δ[1] ⟶ N(Δᵒᵖ)` constant at `[0]`, the edge `0 ⟶ 1` lies over the inert
identity of `[0]` but is not `q`-coCartesian (the horn `Λ[2, 0]` with edges `0 ⟶ 1`, `0 ⟶ 0` has
no filler: `Δ[1]` has no edge `1 ⟶ 0`), so it is not inert.
Catalogue: ht-def-inert-morphism-2. -/
theorem not_isPlanarInertEdge_const :
    IsInertDeltaOpEdge ((const (X := Δ[1]) deltaOpVertexZero.{u}).app _
        (stdSimplex.edge 1 0 1 (Fin.zero_le _))) ∧
      ¬ IsPlanarInertEdge (const (X := Δ[1]) deltaOpVertexZero.{u})
        (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  refine ⟨⟨0, le_rfl, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩, fun ⟨_, h⟩ => ?_⟩
  have hw : stdSimplex.{u}.δ (1 : Fin 2) ≫
      yonedaEquiv.symm (stdSimplex.edge.{u} 1 0 1 (by decide)) =
      stdSimplex.{u}.δ 1 ≫ yonedaEquiv.symm (stdSimplex.edge.{u} 1 0 0 le_rfl) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (by decide)
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨l, hl, -⟩⟩ := h 0 (horn₂₀.isPushout.desc _ _ hw) (const deltaOpVertexZero)
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply])
    ⟨by rw [comp_const, comp_const]⟩
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective l
  have h₁ := horn₂₀.isPushout.inl_desc _ _ hw
  have h₂ := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₂
  have a₁ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₁)
  have a₂ := congr_arg (fun t => t 1) (yonedaEquiv.symm.injective h₂)
  change s 1 = 1 at a₁
  change s 2 = 0 at a₂
  have := stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
  simp only [a₁, a₂] at this
  exact absurd this (by decide)

/-- Inert edges of a planar ∞-operad are coCartesian.
Catalogue: ht-def-inert-morphism-2. -/
theorem IsPlanarInertEdge.isCocartesian {O : SSet.{u}}
    {q : O ⟶ uliftFunctor.obj (nerve SimplexCategoryᵒᵖ)} {e : O _⦋1⦌}
    (he : IsPlanarInertEdge q e) : IsCocartesianEdge q e := he.2

/-- Over the identity of `N(Δᵒᵖ)` (every edge coCartesian) an edge is inert exactly when the map
of `Δ` it names is inert.
Catalogue: ht-def-inert-morphism-2. -/
theorem isPlanarInertEdge_id_iff
    (e : (uliftFunctor.obj (nerve SimplexCategoryᵒᵖ) : SSet.{u}) _⦋1⦌) :
    IsPlanarInertEdge (𝟙 _) e ↔ SimplexCategory.IsInert e.down.hom.unop :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_id e⟩⟩

/-- `BM` has a single vertex.
Catalogue: ht-con-classifying-space-of-a-monoid. -/
theorem monoidClassifyingSpace_vertex (M : Type u) [Monoid M] :
    Subsingleton ((monoidClassifyingSpace M) _⦋0⦌) :=
  ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

/-- The edges of `BM` are the elements of `M`: an edge is determined by, and may be any, `m ∈ M`.
Catalogue: ht-con-classifying-space-of-a-monoid. -/
theorem monoidClassifyingSpace_edge_bijective (M : Type u) [Monoid M] :
    Function.Bijective fun f : (monoidClassifyingSpace M) _⦋1⦌ => (f.hom : M) :=
  ⟨fun _ _ h => ComposableArrows.ext₁ rfl rfl (by simpa using h), fun m =>
    ⟨ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) m, rfl⟩⟩

end SSet.MonoidalSanity

/-- Monoid objects of `Set` (in its cartesian structure) are exactly ordinary monoids.
Catalogue: ht-def-monoid-object. -/
theorem CategoryTheory.monObj_type_test : Nonempty (Mon (Type u) ≌ MonCat.{u}) :=
  ⟨monTypeEquivalenceMon⟩

namespace HSpace.MonoidalSanity

open ContinuousMap

/-- Equal maps are homotopic rel any set. -/
theorem homotopicRel_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ∀ x, f x = g x) (S : Set X) : f.HomotopicRel g S :=
  ContinuousMap.ext h ▸ HomotopicRel.refl f

/-- Homotopic maps into a discrete space are equal. -/
theorem eq_of_homotopicRel_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f g : C(X, Y)} {S : Set X} (h : f.HomotopicRel g S) : f = g := by
  obtain ⟨H⟩ := h
  ext x
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t => H (t, x)) (by fun_prop) (x := 0) (y := 1)
  simpa using this

/-- The H-space of a discrete unital magma. -/
@[instance_reducible]
def discreteHSpace (X : Type) [TopologicalSpace X] [DiscreteTopology X] (m : X → X → X) (e : X)
    (h₁ : ∀ x, m e x = x) (h₂ : ∀ x, m x e = x) : HSpace X where
  hmul := ⟨fun p => m p.1 p.2, continuous_of_discreteTopology⟩
  e := e
  hmul_e_e := h₁ e
  eHmul := (HomotopyRel.refl _ _).cast rfl (by ext1; apply h₁)
  hmulE := (HomotopyRel.refl _ _).cast rfl (by ext1; apply h₂)

/-- `(ℕ, +, 0)` with the discrete topology. -/
@[instance_reducible]
def natAddHSpace : HSpace ℕ := discreteHSpace ℕ (· + ·) 0 zero_add add_zero

/-- A non-associative unital magma on `ℕ`: `a · b = 0` for `a, b ≠ 0`. -/
def magmaOp (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else 0

/-- The discrete H-space of `magmaOp`. -/
@[instance_reducible]
def magmaHSpace : HSpace ℕ :=
  discreteHSpace ℕ magmaOp 0 (fun x => by simp [magmaOp])
    (fun x => by by_cases hx : x = 0 <;> simp [magmaOp, hx])

/-- A topological group is an H-group, with `χ` the inversion.
Catalogue: ht-def-h-group. -/
theorem topologicalGroup_isHGroup (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : HSpace.IsHGroup G :=
  ⟨homotopicRel_of_eq (fun p => mul_assoc p.1 p.2.1 p.2.2) _, ⟨fun x => x⁻¹, continuous_inv⟩,
    inv_one, homotopicRel_of_eq (fun x => mul_inv_cancel x) _,
    homotopicRel_of_eq (fun x => inv_mul_cancel x) _⟩

/-- Non-instance: the discrete monoid `ℕ` is homotopy associative but not an H-group.
Catalogue: ht-def-h-group. -/
theorem nat_isHomotopyAssociative_not_isHGroup :
    @HSpace.IsHomotopyAssociative ℕ _ natAddHSpace ∧ ¬ @HSpace.IsHGroup ℕ _ natAddHSpace := by
  refine ⟨homotopicRel_of_eq (fun p => Nat.add_assoc p.1 p.2.1 p.2.2) _, ?_⟩
  rintro ⟨_, χ, _, h, _⟩
  have := congrArg (fun f : C(ℕ, ℕ) => f 1) (eq_of_homotopicRel_discrete h)
  change 1 + χ 1 = 0 at this
  omega

/-- Non-instance: a discrete non-associative unital magma is not homotopy associative.
Catalogue: ht-def-h-group. -/
theorem magma_not_isHomotopyAssociative : ¬ @HSpace.IsHomotopyAssociative ℕ _ magmaHSpace := by
  intro h
  have := congrArg (fun f : C(ℕ × ℕ × ℕ, ℕ) => f (1, 1, 2)) (eq_of_homotopicRel_discrete h)
  change magmaOp (magmaOp 1 1) 2 = magmaOp 1 (magmaOp 1 2) at this
  simp [magmaOp] at this

end HSpace.MonoidalSanity

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Monoidal

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}

theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

/-- Simplices of `N(∫F)` are determined by their image in `N(C)` and their first vertex. -/
theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(C)` to `N(∫F)` with prescribed first vertex. -/
def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp, by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(C)` (ulifted). -/
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(C)` is coCartesian (it is a left fibration). -/
theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp [SimplexCategory.δ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements

/-- Summing `ℕ`-labels along the ordered fibres of a map of `Assoc^⊗`. -/
def push {m n : ℕ} (f : Ass.Hom m n) (s : Fin m → ℕ) (j : Fin n) : ℕ := ((f.fibre j).map s).sum

/-- The monoid `(ℕ, +)` as a functor `Assoc^⊗ ⥤ Set`, `⟨n⟩ ↦ ℕⁿ`. -/
def sumFunctor : Assoc ⥤ Type where
  obj n := Fin (show ℕ from n) → ℕ
  map f := TypeCat.ofHom (push f)
  map_id n := by
    ext s j
    change (([j] : List (Fin _)).map s).sum = s j
    simp
  map_comp f g := by
    ext s k
    change (((Ass.Hom.fibre g k).flatMap (Ass.Hom.fibre f)).map s).sum =
      ((Ass.Hom.fibre g k).map (push f s)).sum
    induction Ass.Hom.fibre g k with
    | nil => rfl
    | cons j l ih => simp [List.flatMap_cons, ih, push]

/-- `(ℕ, +)^⊗ = N(∫ F)`. -/
abbrev natTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve sumFunctor.Elements)

/-- `(ℕ, +)^⊗ ⟶ N(Assoc^⊗)`. -/
abbrev natProj : natTotal ⟶ assNerve.{0} := elemProj sumFunctor

/-- The empty object over `⟨0⟩`. -/
def emptyObj : sumFunctor.Elements := ⟨show Assoc from (0 : ℕ), show Fin 0 → ℕ from Fin.elim0⟩

/-- The object `a ∈ ℕ` of the underlying category, over `⟨1⟩`. -/
def unitObj (a : ℕ) : sumFunctor.Elements := ⟨show Assoc from (1 : ℕ), show Fin 1 → ℕ from fun _ => a⟩

/-- The object `(a, b)` over `⟨2⟩`. -/
def pairObj (a b : ℕ) : sumFunctor.Elements := ⟨show Assoc from (2 : ℕ), show Fin 2 → ℕ from ![a, b]⟩

/-- The sum of the entries of an object. -/
def total (e : sumFunctor.Elements) : ℕ := ∑ i : Fin (show ℕ from e.1), e.2 i

theorem total_unitObj (a : ℕ) : total (unitObj a) = a := by
  change ∑ _i : Fin 1, a = a
  simp

theorem eq_unitObj (e : sumFunctor.Elements) (h : e.1 = show Assoc from (1 : ℕ)) :
    e = unitObj (total e) := by
  obtain ⟨X, a⟩ := e
  change X = (1 : ℕ) at h
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  fin_cases i
  exact (Fin.sum_univ_one (a : Fin 1 → ℕ)).symm

/-- The constant simplicial set on `ℕ`. -/
abbrev natConst : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj ℕ

/-- The constant `k`-simplex at an object. -/
def constSimplex (e : sumFunctor.Elements) (k : SimplexCategoryᵒᵖ) : natTotal.obj k :=
  ULift.up ((Functor.const _).obj e)

/-- `ℕ ⟶ (ℕ, +)^⊗`, `a ↦ a ∈ C^⊗_⟨1⟩`. -/
def unitMap : natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun a => constSimplex (unitObj a) k
  naturality _ _ _ := rfl

theorem fst_underlying (k : SimplexCategoryᵒᵖ) (u : (monoidalUnderlying natProj).obj k) :
    (monoidalι natProj).app k u =
      constSimplex (unitObj (total (((monoidalι natProj).app k u).down.obj 0))) k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natProj)
    (g := const (X := Δ[0]) (assVertex.{0} 1)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact eq_unitObj _ (Functor.congr_obj hc 0)

/-- The edge of `(ℕ, +)^⊗` named by a morphism. -/
abbrev edgeOf {x y : sumFunctor.Elements} (f : x ⟶ y) : natTotal _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

theorem edgeOf_app_zero {x y : sumFunctor.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app k a) =
        constSimplex x k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 0

theorem edgeOf_app_one {x y : sumFunctor.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]).app k a) =
        constSimplex y k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 1

theorem edgeOf_proj {x y : sumFunctor.Elements} (f : x ⟶ y) :
    natProj.app _ (edgeOf f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π sumFunctor) f)

/-- `ρ : C ⟶ ℕ`: the underlying category of `(ℕ, +)^⊗` is the discrete category on `ℕ`. -/
def under : monoidalUnderlying natProj ⟶ natConst where
  app k := TypeCat.ofHom fun u => total (((monoidalι natProj).app k u).down.obj 0)
  naturality k k' θ := by
    ext u
    change total (((monoidalι natProj).app k' ((monoidalUnderlying natProj).map θ u)).down.obj 0)
      = total (((monoidalι natProj).app k u).down.obj 0)
    rw [NatTrans.naturality_apply, fst_underlying k u]
    exact total_unitObj _

theorem monoidalι_eq : monoidalι natProj = under ≫ unitMap := by
  ext k u
  exact fst_underlying k u

/-- `ℕ ⟶ C`, `a ↦ a`. -/
def unitPt : natConst ⟶ monoidalUnderlying natProj :=
  pullback.lift unitMap (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

/-- `(a, b) ↦ (a, b) ∈ C^⊗_⟨2⟩`. -/
def objMap (o : ℕ → ℕ → sumFunctor.Elements) : natConst ⊗ natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun (x : ℕ × ℕ) => constSimplex (o x.1 x.2) k
  naturality _ _ _ := rfl

/-- `(a, b) ↦ a + b`. -/
def addMap : natConst ⊗ natConst ⟶ natConst where
  app _ := TypeCat.ofHom fun (x : ℕ × ℕ) => x.1 + x.2
  naturality _ _ _ := rfl

/-- `(a, b) ↦ a + b ∈ C`. -/
def tensorMap : natConst ⊗ natConst ⟶ monoidalUnderlying natProj := addMap ≫ unitPt

/-- The homotopy `(ℕ × ℕ) × Δ¹ ⟶ C^⊗` whose edge at `(a, b)` is `ε a b`. -/
def transMap (ε : ℕ → ℕ → natTotal _⦋1⦌) : (natConst ⊗ natConst) ⊗ Δ[1] ⟶ natTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (ε ((fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _).app k x)
      ((fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _).app k x))).app k
      ((snd (natConst ⊗ natConst) Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _) θ x
    have h2 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _) θ x
    have h3 := NatTrans.naturality_apply (snd (natConst ⊗ natConst) Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (ε _ _)).app k' _ = natTotal.map θ _
    erw [h1, h2, h3]
    exact NatTrans.naturality_apply _ θ _

theorem transMap_zero {src tgt : ℕ → ℕ → sumFunctor.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap src := by
  ext k x
  exact edgeOf_app_zero (φ _ _) k x

theorem transMap_one {src tgt : ℕ → ℕ → sumFunctor.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap tgt := by
  ext k x
  exact edgeOf_app_one (φ _ _) k x

theorem transMap_proj {src tgt : ℕ → ℕ → sumFunctor.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : Ass.Hom m n) (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = assEdge g) :
    transMap (fun a b => edgeOf (φ a b)) ≫ natProj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (assEdge g) := by
  have h (a b : ℕ) : SSet.yonedaEquiv.symm (edgeOf (φ a b)) ≫ natProj =
      SSet.yonedaEquiv.symm (assEdge g) := by
    rw [yonedaEquiv_symm_comp, hg]
  ext k x
  exact congrArg (fun f => f.app k ((snd (natConst ⊗ natConst) Δ[1]).app k x)) (h _ _)

theorem lift_const_lift {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) (v : Δ[1] _⦋0⦌) :
    lift (𝟙 A) (const v) ≫ lift (fst _ _ ≫ L) (snd _ _) = L ≫ lift (𝟙 _) (const v) := by
  ext : 1 <;> simp

/-- The coCartesian transport along `φ`, pulled back along `L`. -/
theorem transport {src tgt : ℕ → ℕ → sumFunctor.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : Ass.Hom m n) (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = assEdge g)
    {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) :
    IsCocartesianTransportOver natProj (assEdge g) (L ≫ objMap src) (L ≫ objMap tgt)
      (lift (fst _ _ ≫ L) (snd _ _) ≫ transMap (fun a b => edgeOf (φ a b))) := by
  refine ⟨?_, ?_, ?_, fun _ => isCocartesianEdge_elemProj _⟩
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_zero]
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_one]
  · rw [Category.assoc, transMap_proj φ g hg, ← Category.assoc, lift_snd]

/-- The nullary operation `() ⟶ 0` over the empty ordering `⟨0⟩ → ⟨1⟩`. -/
def unitHom : emptyObj ⟶ unitObj 0 :=
  ⟨Ass.ofOrdering (m := 0) [] List.nodup_nil, by
    funext j
    rfl⟩

/-- `[0] : (a, b) ⟶ a` over `⟨2⟩ → ⟨1⟩`. -/
def fstHom (a b : ℕ) : pairObj a b ⟶ unitObj a :=
  ⟨Ass.ofOrdering (m := 2) [0] (List.nodup_singleton _), by
    funext j
    change (([0] : List (Fin 2)).map ![a, b]).sum = a
    simp⟩

/-- `[1] : (a, b) ⟶ b` over `⟨2⟩ → ⟨1⟩`. -/
def sndHom (a b : ℕ) : pairObj a b ⟶ unitObj b :=
  ⟨Ass.ofOrdering (m := 2) [1] (List.nodup_singleton _), by
    funext j
    change (([1] : List (Fin 2)).map ![a, b]).sum = b
    simp⟩

/-- The multiplication `[0, 1] : (a, b) ⟶ a + b` over the standard ordering. -/
def addHom (a b : ℕ) : pairObj a b ⟶ unitObj (a + b) :=
  ⟨Ass.ofOrdering (m := 2) [0, 1] (by decide), by
    funext j
    change (([0, 1] : List (Fin 2)).map ![a, b]).sum = a + b
    simp⟩

/-- `(x, y) ↦ (ρ x, ρ y)`. -/
abbrev underPair : monoidalUnderlying natProj ⊗ monoidalUnderlying natProj ⟶
    natConst ⊗ natConst :=
  lift (fst _ _ ≫ under) (snd _ _ ≫ under)

/-- The unit and tensor product of the discrete monoidal category `(ℕ, +)^⊗ ⟶ N(Assoc^⊗)`
(Lurie, Higher Algebra, Remark 4.1.1.12): the unit is `0`, the target of `() ⟶ 0` over the empty
ordering; `pair(a, b) = (a, b) ∈ C^⊗_⟨2⟩`; `a ⊗ b = a + b`, over the ordering `[0, 1]`. -/
def natMonoidalTensorUnit : MonoidalTensorUnit natProj where
  unit := unitPt.app _ (0 : ℕ)
  unit_transport := ⟨edgeOf unitHom, ULift.ext _ _ (ComposableArrows.ext₀ rfl), by
      have := congrArg (fun φ => φ.app (op ⦋0⦌) (0 : ℕ))
        (pullback.lift_fst (f := natProj) (g := const (X := Δ[0]) (assVertex.{0} 1))
          unitMap (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl))
      refine Eq.trans ?_ this.symm
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl),
    edgeOf_proj _, isCocartesianEdge_elemProj _⟩
  pair := underPair ≫ objMap pairObj
  tensor := underPair ≫ tensorMap
  transport_fst := ⟨_, by
    have h := transport fstHom (Ass.ofOrdering (m := 2) [0] (List.nodup_singleton _))
      (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [monoidalι_eq]
    ext k x
    rfl⟩
  transport_snd := ⟨_, by
    have h := transport sndHom (Ass.ofOrdering (m := 2) [1] (List.nodup_singleton _))
      (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [monoidalι_eq]
    ext k x
    rfl⟩
  transport_tensor := ⟨_, by
    have h := transport addHom (Ass.ofOrdering (m := 2) [0, 1] (by decide))
      (fun a b => edgeOf_proj _) underPair
    convert h using 1
    rw [Category.assoc, tensorMap, Category.assoc, unitPt, pullback.lift_fst]
    ext k x
    rfl⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Monoidal

end

namespace SSet.MonoidalSanity

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative

/-- The vertex `⟨n⟩` of `N(Assoc^⊗)` lies over the vertex `⟨n⟩` of `N(Fin∗)`, the pointed set with
`n` points besides the base point. -/
theorem assProj_app_assVertex (n : ℕ) :
    assProj.{u}.app _ (assVertex n) = finStarVertex n :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of a morphism `f : ⟨m⟩ → ⟨n⟩` of `Assoc^⊗` starts at the vertex `⟨m⟩` and ends at the
vertex `⟨n⟩`. -/
theorem assNerve_δ_assEdge {m n : ℕ} (f : Ass.Hom m n) :
    assNerve.{u}.δ 1 (assEdge f) = assVertex m ∧ assNerve.{u}.δ 0 (assEdge f) = assVertex n :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The edge of `f` lies over the edge of `N(Fin∗)` given by the pointed map under `f`. -/
theorem assProj_app_assEdge {m n : ℕ} (f : Ass.Hom m n) :
    assProj.{u}.app _ (assEdge f) = finStarEdge f.toFinPointed :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- Different morphisms of `Assoc^⊗` give different edges: an edge remembers the linear orders on
the fibres, not only the pointed map. -/
theorem assEdge_injective {m n : ℕ} : Function.Injective (assEdge.{u} (m := m) (n := n)) := by
  intro f g h
  have h1 : ComposableArrows.mk₁ (X₀ := show Assoc from m) (X₁ := show Assoc from n) f =
      ComposableArrows.mk₁ (X₀ := show Assoc from m) (X₁ := show Assoc from n) g :=
    congrArg (fun e : assNerve.{u} _⦋1⦌ => e.down) h
  have h2 : (⟨m, n, f⟩ : Σ a b : Assoc, (a ⟶ b)) = ⟨m, n, g⟩ :=
    congrArg (fun F : ComposableArrows Assoc 1 =>
      (⟨F.left, F.right, F.hom⟩ : Σ a b : Assoc, (a ⟶ b))) h1
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2

/-- The two folds `⟨2⟩ → ⟨1⟩`, with the orders `0 < 1` and `1 < 0`, give two edges of `N(Assoc^⊗)`
over one edge of `N(Fin∗)`. -/
theorem assEdge_ofOrdering_ne_swap :
    assEdge.{u} (Ass.ofOrdering (m := 2) [0, 1] (by decide)) ≠
        assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide)) ∧
      assProj.{u}.app _ (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) =
        assProj.app _ (assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide))) := by
  have h : (Ass.ofOrdering (m := 2) [0, 1] (by decide)).toFinPointed =
      (Ass.ofOrdering (m := 2) [1, 0] (by decide)).toFinPointed :=
    congrArg FinPointed.ofPartial (funext (by decide))
  exact ⟨fun h => ofOrdering_ne_swap.1 (assEdge_injective h),
    by rw [assProj_app_assEdge, assProj_app_assEdge, h]⟩

/-- The nerve of the identity functor of `Assoc^⊗`, into the universe of `assNerve`. -/
def pointProj : nerve Assoc ⟶ assNerve.{0} where
  app _ := TypeCat.ofHom ULift.up

/-- Example: `N(Assoc^⊗)` over itself is a monoidal ∞-category, the one with a single object (its
underlying ∞-category, the fibre over `⟨1⟩`, is a point). -/
theorem isMonoidalInfinityCategory_pointProj : IsMonoidalInfinityCategory pointProj :=
  PtUnderlying.isMonoidal_assQ

/-- Non-example: an ∞-operad over `Assoc^⊗` need not be monoidal. The trivial ∞-operad maps to
`Assoc^⊗` and keeps inert edges inert, but it has no tensor product, for want of an edge over the
multiplication `⟨2⟩ → ⟨1⟩`. -/
theorem exists_infinityOperad_over_assoc_not_monoidal :
    ∃ (C : SSet.{u}) (q : C ⟶ assNerve.{u}), IsInfinityOperad (q ≫ assProj) ∧
      (∀ e, IsInertOver (q ≫ assProj) e → IsInertOver assProj (q.app _ e)) ∧
      ¬ IsMonoidalInfinityCategory q :=
  ⟨_, trivToAss, by rw [trivToAss_comp_assProj]; exact arrowsSubcomplex.isInfinityOperad_ι_inert,
    isInertOver_trivToAss, fun h => not_isCocartesianFibration_trivToAss h.1⟩

/-- Example: the truth values with conjunction. `BoolAss.qA` is the nerve of the functor
`Bool^⊗ ⥤ Assoc^⊗` from the category of tuples `(⟨n⟩, (c₁, …, cₙ))` of truth values, whose
coCartesian transport along a fold takes the conjunction; it is a monoidal ∞-category with
underlying category the poset `false ≤ true`. -/
theorem isMonoidalInfinityCategory_bool : IsMonoidalInfinityCategory BoolAss.qA :=
  BoolAss.isMonoidal_qA

end SSet.MonoidalSanity
