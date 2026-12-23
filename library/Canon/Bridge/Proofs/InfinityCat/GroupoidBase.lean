import Canon.Bridge.Proofs.FactorizationHomology.Finality.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Groupoid

/-!
# Weak equivalences over the nerve of a groupoid

Over a simplex of the base the part over the last vertex is a deformation retract of the whole as
soon as homotopies lift; this holds for Kan fibrations, and for nerves of functors to groupoids
which lift isomorphisms.  So a map from the nerve of such a category to the total space of a Kan
fibration, over the nerve of the groupoid, is a weak equivalence as soon as it is one on the part
over every object.

## Main definitions

* `SSet.fibreNerve`: the nerve of a fibre category, as the part over a vertex.
* `SSet.overLast`: the inclusion of the part over the last vertex of a simplex.
* `CategoryTheory.Functor.LiftsIsos`: isomorphisms lift.

## Main results

* `Canon.IsWeakEquivalence.of_overLast`
* `Canon.IsWeakEquivalence.of_liftsIsos`, `Canon.IsWeakEquivalence.of_liftsIsos_of_fibreNerve`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace CategoryTheory.Functor

variable {X G : Type} [Category.{0} X] [Category.{0} G]

/-- Every isomorphism of the base starting at the image of an object is the image of one starting
at that object. -/
def LiftsIsos (π : X ⥤ G) : Prop :=
  ∀ (x : X) (g : G) (e : π.obj x ≅ g),
    ∃ (y : X) (i : x ≅ y) (h : π.obj y = g), π.map i.hom ≫ eqToHom h = e.hom

/-- A functor conjugated by identities is itself. -/
theorem copyObj_eq_self (F : X ⥤ G) (obj : X → G) (e : ∀ x, F.obj x ≅ obj x)
    (ho : ∀ x, obj x = F.obj x) (he : ∀ x, (e x).hom = eqToHom (ho x).symm) :
    F.copyObj obj e = F := by
  have hi : ∀ x, (e x).inv = eqToHom (ho x) := fun x => by
    rw [Iso.inv_eq_inv (e x) (eqToIso (ho x).symm) |>.2 (he x)]
    rfl
  refine Functor.ext ho fun a b f => ?_
  show (e a).inv ≫ F.map f ≫ (e b).hom = _
  rw [hi, he]
  rfl

end CategoryTheory.Functor

namespace SSet

variable {P S : SSet.{u}}

/-- The last vertex of a simplex. -/
abbrev lastPointOf {n : ℕ} (t : S _⦋n⦌) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op t

/-- The part of a pullback to a simplex which lies over the last vertex, as a part of the
pullback. -/
def overLast (p : P ⟶ S) {n : ℕ} (t : S _⦋n⦌) :
    (overSimplex p (lastPointOf t) : SSet.{u}) ⟶ (overSimplex p t : SSet.{u}) :=
  Subcomplex.lift ((overSimplex p (lastPointOf t)).ι ≫ lastPoint n ▷ P) (by
    rintro l - ⟨z, rfl⟩
    refine Eq.trans ?_ z.2
    exact S.map_comp_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
      (stdSimplex.objEquiv z.1.1).op t)

/-- Pushing the last vertex to the last vertex moves nothing. -/
theorem pushLast_app_const {n : ℕ} {l : SimplexCategoryᵒᵖ} (a : (Δ[0] : SSet.{u}).obj l)
    (e : (Δ[1] : SSet.{u}).obj l) :
    (pushLast.{u} n).app l ((lastPoint.{u} n).app l a, e) = (lastPoint.{u} n).app l a := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  show (if _ then _ else Fin.last n) = Fin.last n
  split_ifs <;> rfl

/-- A homotopy which lifts the push of a simplex to its last vertex deforms the pullback to the
part over the last vertex. -/
theorem isWeakEquivalence_overLast {p : P ⟶ S} {n : ℕ} (t : S _⦋n⦌)
    (G : (overSimplex p t : SSet.{u}) ⊗ Δ[1] ⟶ (overSimplex p t : SSet.{u}))
    (h₀ : ι₀ ≫ G = 𝟙 _)
    (hG : G ≫ (overSimplex p t).ι ≫ fst _ _ =
      ((overSimplex p t).ι ≫ fst _ _) ▷ Δ[1] ≫ pushLast n) :
    Canon.IsWeakEquivalence (overLast p t) := by
  let O := overSimplex p t
  let O' := overSimplex p (lastPointOf t)
  have hG' : ∀ (l) (q : ((O : SSet.{u}) ⊗ Δ[1]).obj l),
      (G.app l q).1.1 = (pushLast.{u} n).app l (q.1.1.1, q.2) := fun l q ↦ by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hG l) q
    exact h
  have mem : ∀ {l} (w : (O : SSet.{u}).obj l) (a : (Δ[0] : SSet.{u}).obj l),
      w.1.1 = (lastPoint.{u} n).app l a → (a, w.1.2) ∈ O'.obj l := by
    intro l w a ha
    have h := w.2
    change S.map (stdSimplex.objEquiv w.1.1).op t = p.app l w.1.2 at h
    rw [ha] at h
    refine Eq.trans ?_ h
    exact (S.map_comp_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
      (stdSimplex.objEquiv a).op t).symm
  have hone : ∀ (l) (z : (O : SSet.{u}).obj l),
      ((ι₁ ≫ G).app l z).1.1 =
        (lastPoint.{u} n).app l ((stdSimplex.isTerminalObj₀.from (O : SSet.{u})).app l z) := by
    intro l z
    refine (hG' l (ι₁.app l z)).trans (stdSimplex.objEquiv.injective ?_)
    ext i : 3
    show (if (1 : Fin 2) = 0 then (stdSimplex.objEquiv z.1.1).toOrderHom i else Fin.last n) = _
    exact if_neg (by decide)
  let r : (O : SSet.{u}) ⟶ (O' : SSet.{u}) :=
    Subcomplex.lift (lift (stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ G ≫ O.ι ≫ snd _ _)) (by
      rintro l - ⟨z, rfl⟩
      exact mem ((ι₁ ≫ G).app l z) _ (hone l z))
  have hr : r ≫ overLast p t = ι₁ ≫ G := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (Prod.ext (hone l z).symm rfl)
  let H : (O' : SSet.{u}) ⊗ Δ[1] ⟶ (O' : SSet.{u}) :=
    Subcomplex.lift (lift (stdSimplex.isTerminalObj₀.from _)
      (overLast p t ▷ _ ≫ G ≫ O.ι ≫ snd _ _)) (by
      rintro l - ⟨⟨z, e⟩, rfl⟩
      refine mem (G.app l ((overLast p t).app l z, e)) _ ?_
      refine (hG' l _).trans ?_
      refine (pushLast_app_const z.1.1 e).trans (congrArg _ ?_)
      exact eq_of_stdSimplex_zero _ _)
  have hH₀ : ι₀ ≫ H = 𝟙 _ := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (Prod.ext (eq_of_stdSimplex_zero _ _) ?_)
    exact congrArg (fun w ↦ w.1.2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ l) ((overLast p t).app l z))
  have hH₁ : ι₁ ≫ H = overLast p t ≫ r := rfl
  exact .of_isHomotopic (g := r) (.symm (.of_homotopy H hH₀ hH₁))
    (.symm (.of_homotopy G h₀ hr.symm))

/-- A homotopy lifts along a Kan fibration from any lift of its start. -/
theorem exists_lift_homotopy_start {E B A : SSet.{u}} (p : E ⟶ B) [Fibration p] (e : A ⟶ E)
    (H : A ⊗ Δ[1] ⟶ B) (w : e ≫ p = ι₀ ≫ H) :
    ∃ G : A ⊗ Δ[1] ⟶ E, ι₀ ≫ G = e ∧ G ≫ p = H := by
  obtain ⟨y, hy, hy'⟩ := Canon.exists_lift_edgeHom ((ihom A).map p) (Canon.homVertexEquiv e) 1
    (curry H) (by rw [Canon.δ_one_curry, Canon.homVertexEquiv_postcomp, w])
  refine ⟨uncurry y, Canon.homVertexEquiv.injective ?_, ?_⟩
  · rw [← Canon.δ_one_curry, curry_uncurry, hy]
  · rw [← uncurry_natural_right, hy', uncurry_curry]

/-- Over a simplex a Kan fibration deforms to the part over the last vertex. -/
theorem isWeakEquivalence_overLast_of_fibration (p : P ⟶ S) [Fibration p] {n : ℕ}
    (t : S _⦋n⦌) : Canon.IsWeakEquivalence (overLast p t) := by
  let O := overSimplex p t
  let q : (O : SSet.{u}) ⟶ Δ[n] := O.ι ≫ fst _ _
  let H : (O : SSet.{u}) ⊗ Δ[1] ⟶ S := q ▷ _ ≫ pushLast n ≫ yonedaEquiv.symm t
  have hq : ι₀ ≫ q ▷ _ ≫ pushLast n = q := by
    rw [ι₀_comp_assoc]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply stdSimplex.objEquiv.injective
    ext i : 3
    show (if (0 : Fin 2) = 0 then (stdSimplex.objEquiv (q.app l z)).toOrderHom i
      else Fin.last n) = _
    exact if_pos rfl
  have w : (O.ι ≫ snd _ _) ≫ p = ι₀ ≫ H := by
    rw [show ι₀ ≫ H = q ≫ yonedaEquiv.symm t from
      ((congrArg (· ≫ yonedaEquiv.symm t) hq) :)]
    exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm
  obtain ⟨G', hG'₀, hG'⟩ := exists_lift_homotopy_start p (O.ι ≫ snd _ _) H w
  let G : (O : SSet.{u}) ⊗ Δ[1] ⟶ (O : SSet.{u}) :=
    Subcomplex.lift (lift (q ▷ _ ≫ pushLast n) G') (by
      rintro l - ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG' l) z).symm)
  have hGι : G ≫ O.ι = lift (q ▷ _ ≫ pushLast n) G' := Subcomplex.lift_ι _ _
  refine isWeakEquivalence_overLast t G ?_
    (by rw [← Category.assoc, hGι, CartesianMonoidalCategory.lift_fst])
  rw [← cancel_mono O.ι, Category.assoc, hGι, CartesianMonoidalCategory.comp_lift, hq, hG'₀,
    Category.id_comp]
  exact CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.lift_fst _ _)
    (CartesianMonoidalCategory.lift_snd _ _)

end SSet

namespace Canon.IsWeakEquivalence

variable {B C S : SSet.{u}}

/-- A map over a base is a weak equivalence when it is one over every vertex and, over every
simplex, both sides deform to the part over the last vertex. -/
theorem of_overLast (f : C ⟶ B) (π : B ⟶ S)
    (hC : ∀ {n : ℕ} (t : S _⦋n⦌), IsWeakEquivalence (SSet.overLast (f ≫ π) t))
    (hB : ∀ {n : ℕ} (t : S _⦋n⦌), IsWeakEquivalence (SSet.overLast π t))
    (h : ∀ v : S _⦋0⦌, IsWeakEquivalence (SSet.overSimplexMap f π v)) :
    IsWeakEquivalence f :=
  of_overSimplex f π fun {n} t ↦ by
    refine (comp_iff_right (hC t)).1 ?_
    have e : SSet.overLast (f ≫ π) t ≫ SSet.overSimplexMap f π t =
        SSet.overSimplexMap f π (SSet.lastPointOf t) ≫ SSet.overLast π t := rfl
    rw [e]
    exact (h _).comp (hB t)

end Canon.IsWeakEquivalence

namespace SSet

variable {X G : Type} [Category.{0} X] [Category.{0} G]

/-- An object as a vertex of the nerve. -/
abbrev groupoidNerveVertex (g : G) : (nerve G) _⦋0⦌ :=
  ComposableArrows.mk₀ g

/-- The nerve of the fibre of a functor over an object, in the part over the vertex of a map equal
to its nerve. -/
def fibreNerve {π : X ⥤ G} {q : nerve X ⟶ nerve G} (hq : q = nerveMap π) (g : G) :
    nerve (π.Fiber g) ⟶ (overSimplex q (groupoidNerveVertex g) : SSet.{0}) :=
  Subcomplex.lift
    (lift (stdSimplex.isTerminalObj₀.from _) (nerveMap Functor.Fiber.fiberInclusion)) (by
      subst hq
      rintro l - ⟨F, rfl⟩
      let F' : ComposableArrows (π.Fiber g) l.unop.len := F
      show _ = (F' ⋙ Functor.Fiber.fiberInclusion) ⋙ π
      rw [Functor.assoc, Functor.Fiber.fiberInclusion_comp_eq_const]
      rfl)

/-- The part of the nerve of a functor over a vertex is the nerve of the fibre. -/
instance isIso_fibreNerve {π : X ⥤ G} {q : nerve X ⟶ nerve G} (hq : q = nerveMap π) (g : G) :
    IsIso (fibreNerve hq g) := by
  subst hq
  have : ∀ l, IsIso ((fibreNerve (π := π) rfl g).app l) :=
    fun l ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · intro F F' h
    let F₁ : ComposableArrows (π.Fiber g) l.unop.len := F
    let F₂ : ComposableArrows (π.Fiber g) l.unop.len := F'
    have h' : F₁ ⋙ Functor.Fiber.fiberInclusion = F₂ ⋙ Functor.Fiber.fiberInclusion :=
      congrArg (fun z ↦ z.1.2) h
    show F₁ = F₂
    refine CategoryTheory.Functor.ext
      (fun k ↦ Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h' k))
      fun a b f ↦ Functor.Fiber.fiberInclusion.map_injective ?_
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h' f
  · rintro ⟨⟨a, F⟩, hz⟩
    let F₁ : ComposableArrows X l.unop.len := F
    let c : ComposableArrows G l.unop.len :=
      (nerve G).map (stdSimplex.objEquiv a).op (groupoidNerveVertex g)
    have hc : c = (Functor.const _).obj g := rfl
    have hF : F₁ ⋙ π = (Functor.const _).obj g := (hc.symm.trans hz).symm
    exact ⟨Functor.Fiber.inducedFunctor hF, Subtype.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl)⟩

end SSet

namespace CategoryTheory.Functor.LiftsIsos

variable {X G : Type} [Category.{0} X] [Category.{0} G] [IsGroupoid G] {π : X ⥤ G}

/-- An arrow of the base lifts from an object over its source, and an identity lifts by the
identity. -/
theorem exists_lift (hπ : π.LiftsIsos) {n : ℕ} (t : ComposableArrows G n) (x : X)
    {i j : Fin (n + 1)} (hij : i ≤ j) (hx : t.obj i = π.obj x) :
    ∃ (y : X) (u : x ≅ y) (hy : t.obj j = π.obj y),
      eqToHom hx ≫ π.map u.hom = t.map (homOfLE hij) ≫ eqToHom hy ∧
        (i = j → ∃ h : x = y, u.hom = eqToHom h) := by
  by_cases h : i = j
  · subst h
    exact ⟨x, Iso.refl x, hx, by simp, fun _ ↦ ⟨rfl, rfl⟩⟩
  · obtain ⟨y, u, hy, hu⟩ := hπ x _ (eqToIso hx.symm ≪≫ asIso (t.map (homOfLE hij)))
    refine ⟨y, u, hy.symm, ?_, fun e ↦ absurd e h⟩
    rw [← cancel_mono (eqToHom hy)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hu]
    simp

/-- Over a simplex of the nerve of the groupoid, the nerve of a functor which lifts isomorphisms
deforms to the part over the last vertex. -/
theorem isWeakEquivalence_overLast (hπ : π.LiftsIsos) {n : ℕ} (t : (nerve G : SSet.{0}) _⦋n⦌) :
    Canon.IsWeakEquivalence (SSet.overLast (nerveMap π) t) := by
  let t' : ComposableArrows G n := t
  choose y u hy hu hid using fun (x : X) (i j : Fin (n + 1)) (hij : i ≤ j)
    (hx : t'.obj i = π.obj x) ↦ hπ.exists_lift t' x hij hx
  let O := SSet.overSimplex (nerveMap π) t
  let θ : ∀ {l : SimplexCategoryᵒᵖ}, (Δ[n] : SSet.{0}).obj l → (l.unop ⟶ ⦋n⦌) := fun a ↦
    SSet.stdSimplex.objEquiv a
  let θ' : ∀ {l : SimplexCategoryᵒᵖ}, (Δ[n] : SSet.{0}).obj l × (Δ[1] : SSet.{0}).obj l →
      (l.unop ⟶ ⦋n⦌) := fun a ↦ θ ((SSet.pushLast.{0} n).app _ a)
  have hle : ∀ {l : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{0}).obj l)
      (e : (Δ[1] : SSet.{0}).obj l) (k : Fin (l.unop.len + 1)),
      (θ a).toOrderHom k ≤ (θ' (a, e)).toOrderHom k := by
    intro l a e k
    show _ ≤ ite _ _ _
    split_ifs
    · exact le_rfl
    · exact Fin.le_last _
  -- the objects and arrows of the lifted simplex
  have hobj : ∀ {l : SimplexCategoryᵒᵖ} (z : (O : SSet.{0}).obj l) (k : Fin (l.unop.len + 1)),
      t'.obj ((θ z.1.1).toOrderHom k) = π.obj ((z.1.2 : ComposableArrows X l.unop.len).obj k) :=
    fun z k ↦
    Functor.congr_obj z.2 k
  let moved : ∀ {l : SimplexCategoryᵒᵖ} (z : (O : SSet.{0}).obj l)
      (e : (Δ[1] : SSet.{0}).obj l), ComposableArrows X l.unop.len := fun {l} z e ↦
    (z.1.2 : ComposableArrows X l.unop.len).copyObj
      (fun k ↦ y _ _ _ (hle z.1.1 e k) (hobj z k)) fun k ↦ u _ _ _ (hle z.1.1 e k) (hobj z k)
  have hmem : ∀ {l : SimplexCategoryᵒᵖ} (z : (O : SSet.{0}).obj l)
      (e : (Δ[1] : SSet.{0}).obj l),
      ((SSet.pushLast.{0} n).app l (z.1.1, e), (moved z e : (nerve X).obj l)) ∈ O.obj l := by
    intro l z e
    let F : ComposableArrows X l.unop.len := z.1.2
    refine Functor.ext (fun k ↦ hy _ _ _ (hle z.1.1 e k) (hobj z k)) fun a b f ↦ ?_
    let ua := u _ _ _ (hle z.1.1 e a) (hobj z a)
    let ub := u _ _ _ (hle z.1.1 e b) (hobj z b)
    let ha := hy _ _ _ (hle z.1.1 e a) (hobj z a)
    let hb := hy _ _ _ (hle z.1.1 e b) (hobj z b)
    let st := homOfLE ((θ z.1.1).toOrderHom.monotone (leOfHom f))
    let st' := homOfLE ((θ' (z.1.1, e)).toOrderHom.monotone (leOfHom f))
    have hF : eqToHom (hobj z a) ≫ π.map (F.map f) = t'.map st ≫ eqToHom (hobj z b) := by
      have h : t'.map st =
          eqToHom (hobj z a) ≫ π.map (F.map f) ≫ eqToHom (hobj z b).symm :=
        Functor.congr_hom z.2 f
      rw [h]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have key : t'.map st' = eqToHom ha ≫ π.map (ua.inv ≫ F.map f ≫ ub.hom) ≫ eqToHom hb.symm := by
      rw [← cancel_epi (t'.map (homOfLE (hle z.1.1 e a))), ← cancel_mono (eqToHom hb)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc (t'.map _) (eqToHom ha), ← hu, Category.assoc, ← π.map_comp,
        Iso.hom_inv_id_assoc, π.map_comp, ← Category.assoc (eqToHom _), hF, Category.assoc, hu,
        ← t'.map_comp_assoc, ← t'.map_comp_assoc]
      rfl
    exact key
  let M : (O : SSet.{0}) ⊗ Δ[1] ⟶ (O : SSet.{0}) :=
    { app := fun l ↦ ↾fun q ↦
        ⟨((SSet.pushLast.{0} n).app l (q.1.1.1, q.2), moved q.1 q.2), hmem q.1 q.2⟩
      naturality := fun l l' φ ↦ ConcreteCategory.hom_ext _ _ fun q ↦
        Subtype.ext (Prod.ext rfl rfl) }
  refine SSet.isWeakEquivalence_overLast t M ?_ rfl
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext ?_ ?_)
  · apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    show (if (0 : Fin 2) = 0 then (θ z.1.1).toOrderHom i else Fin.last n) = _
    exact if_pos rfl
  · have he : ∀ e : (Δ[1] : SSet.{0}).obj l,
        (∀ k, SSet.stdSimplex.asOrderHom e k = 0) →
          moved z e = (z.1.2 : ComposableArrows X l.unop.len) := fun e he ↦ by
      have h : ∀ k, (θ z.1.1).toOrderHom k = (θ' (z.1.1, e)).toOrderHom k := fun k ↦
        (if_pos (he k)).symm
      choose ho hh using fun k ↦ hid _ _ _ (hle z.1.1 e k) (hobj z k) (h k)
      exact Functor.copyObj_eq_self _ _ _ (fun k ↦ (ho k).symm) hh
    exact he _ fun _ ↦ rfl

end CategoryTheory.Functor.LiftsIsos

namespace Canon.IsWeakEquivalence

/-- **Weak equivalences over the nerve of a groupoid.** Let `π` be a functor to a groupoid which
lifts isomorphisms and `p` a Kan fibration over the nerve of the groupoid. A map over it from the
nerve of the source is a weak equivalence if it is one over every object. -/
theorem of_liftsIsos {X G : Type} [Category.{0} X] [Category.{0} G] [IsGroupoid G] {π : X ⥤ G}
    (hπ : π.LiftsIsos) {Y : SSet.{0}} {p : Y ⟶ nerve G} [Fibration p] {f : nerve X ⟶ Y}
    (w : f ≫ p = nerveMap π)
    (h : ∀ v : (nerve G : SSet.{0}) _⦋0⦌, IsWeakEquivalence (SSet.overSimplexMap f p v)) :
    IsWeakEquivalence f :=
  of_overLast f p (fun {n} t ↦ by rw [w]; exact hπ.isWeakEquivalence_overLast t)
    (fun t ↦ SSet.isWeakEquivalence_overLast_of_fibration p t) h

/-- The criterion read on the fibre categories: it suffices that the nerve of each fibre maps by
a weak equivalence to the fibre of the fibration. -/
theorem of_liftsIsos_of_fibreNerve {X G : Type} [Category.{0} X] [Category.{0} G] [IsGroupoid G]
    {π : X ⥤ G} (hπ : π.LiftsIsos) {Y : SSet.{0}} {p : Y ⟶ nerve G} [Fibration p]
    {f : nerve X ⟶ Y} (w : f ≫ p = nerveMap π)
    (h : ∀ g : G, IsWeakEquivalence
      (SSet.fibreNerve w g ≫ SSet.overSimplexMap f p (SSet.groupoidNerveVertex g))) :
    IsWeakEquivalence f := by
  refine of_liftsIsos hπ w fun v ↦ ?_
  obtain ⟨g, rfl⟩ := ComposableArrows.mk₀_surjective v
  exact (comp_iff_right (of_isIso (SSet.fibreNerve w g))).1 (h g)

end Canon.IsWeakEquivalence

end
