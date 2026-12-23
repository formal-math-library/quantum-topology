import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.Segal.PointsLift
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre

/-!
# Stars whose rays split a fibre

Finitely many morphisms out of one object form a star.  In a coCartesian fibration they split the
fibre over this object exactly when marked maps extend stably from the leaves of the star.

In an infinity-category with `m + 1` compatible tensor products the fibre over an object is split by
the cells of the coordinates after the first one.

## Main definitions and results

* `Checks.MoritaMapping.starOf`: the star of finitely many morphisms
* `Checks.MoritaMapping.splitsFibre_of_isStablyExtendable`
* `Checks.MoritaMapping.splitsFibre_tailHom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat InfinityCat SatakeTheory

noncomputable section

namespace Checks.MoritaMapping

section Star

variable {O : Type u} [Category.{0} O] {M : SSet.{u}} {q : M ⟶ nerve O} {n : ℕ} {X : O}
  {Y : Fin n → O}

/-- The star of finitely many morphisms out of one object. -/
def starOf (f : ∀ i, X ⟶ Y i) : Star.{u} n ⟶ nerve O where
  app _ := ↾fun x => (x : ComposableArrows _ _) ⋙
    WidePushoutShape.wideSpan X (fun i : ULift.{u} (Fin n) => Y i.down) fun i => f i.down

/-- The image of a star under a functor. -/
theorem starOf_comp {O' : Type u} [Category.{0} O'] (f : ∀ i, X ⟶ Y i) (G : O ⥤ O') :
    starOf f ≫ nerveMap G = starOf fun i => G.map (f i) := by
  have h : WidePushoutShape.wideSpan X (fun i : ULift.{u} (Fin n) => Y i.down)
      (fun i => f i.down) ⋙ G = WidePushoutShape.wideSpan (G.obj X) (fun i => G.obj (Y i.down))
        fun i => G.map (f i.down) := by
    refine CategoryTheory.Functor.hext (fun i => by cases i <;> rfl) ?_
    rintro (_ | i) _ (_ | j)
    exacts [heq_of_eq (G.map_id _), HEq.rfl, heq_of_eq (G.map_id _)]
  ext d x
  exact congrArg (fun F => (x : ComposableArrows _ _) ⋙ F) h

/-- A star of identities is constant. -/
theorem starOf_id (n : ℕ) (X : O) :
    (starOf fun _ : Fin n => 𝟙 X) = SSet.const (nerveEquiv.symm X) := by
  have h : WidePushoutShape.wideSpan X (fun _ : ULift.{u} (Fin n) => X) (fun _ => 𝟙 X) =
      (Functor.const _).obj X := by
    refine CategoryTheory.Functor.hext (fun i => by cases i <;> rfl) ?_
    rintro (_ | i) _ (_ | j)
    exacts [HEq.rfl, HEq.rfl, HEq.rfl]
  ext d x
  refine (congrArg (fun F => (x : ComposableArrows _ _) ⋙ F) h).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- A ray of the star is the given morphism. -/
theorem starOf_rayEdge (f : ∀ i, X ⟶ Y i) (i : Fin n) :
    ((Star.rayEdge i).map (starOf f)).edge = (nerve.edgeMk (f i)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (WidePushoutShape.wideSpan X (fun i : ULift.{u} (Fin n) => Y i.down)
    fun i => f i.down).map ((Star.rayEdge i).edge : ComposableArrows _ 1).hom = _
  rw [Subsingleton.elim ((Star.rayEdge i).edge : ComposableArrows _ 1).hom
    (WidePushoutShape.Hom.init (⟨i⟩ : ULift.{u} (Fin n)))]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- If marked maps extend stably from the leaves of the star, the morphisms split the fibre. -/
theorem splitsFibre_of_isStablyExtendable (hq : IsCoCartesianFibration q) (f : ∀ i, X ⟶ Y i)
    (h : IsStablyExtendable q (Star.points Star.leaf) Set.univ (starOf f)) : SplitsFibre q f := by
  let w := starOf f
  have hl := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hq.1 h
  have hc := Star.trivialFibrations_evalVertex_centre (w := w) hq
  have := hq.1
  let s := trivialFibrationSection hc
  have hs : s ≫ Star.evalVertex q w (Star.centre n) = 𝟙 _ := trivialFibrationSection_comp hc
  let F₀ (i : Fin n) := s ≫ Star.evalVertex q w (Star.leaf i)
  have hF₀ : ∀ i, IsAssociatedFunctor q ((Star.rayEdge i).map w) (F₀ i) := fun i => by
    refine ⟨Star.alongRay (Star.family s) i,
      ⟨?_, Star.isCoCartesianEdge_component_family s i⟩, ?_, ?_⟩
    · rw [Category.assoc, Star.family_comp, lift_fst_assoc, Category.assoc]
      congr 1
    · rw [Star.ι₀_alongRay, ← Star.comp_evalVertex_ι, reassoc_of% hs]
    · rw [Star.ι₁_alongRay, ← Star.comp_evalVertex_ι, Category.assoc]
  have hE₀ : IsEquivalence (Pi.lift F₀) := by
    have e : s ≫ Star.evalLeaves q w = Pi.lift F₀ :=
      Pi.hom_ext _ _ fun i => by rw [Star.evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π]
    exact e ▸ isEquivalence_spanMap hc hl
  clear_value F₀
  revert F₀
  suffices H : ∀ {v : (nerve O) _⦋0⦌} {c : Fin n → (nerve O) _⦋0⦌} (e : ∀ i, Edge v (c i))
      (F₀ : ∀ i, (fibre q v : SSet.{u}) ⟶ fibre q (c i)), v = nerveEquiv.symm X →
      (∀ i, c i = nerveEquiv.symm (Y i)) → (∀ i, (e i).edge = (nerve.edgeMk (f i)).edge) →
      (∀ i, IsAssociatedFunctor q (e i) (F₀ i)) → IsEquivalence (Pi.lift F₀) →
      SplitsFibre q f by
    intro F₀ hF₀ hE₀
    exact H _ F₀ (ComposableArrows.ext₀ rfl) (fun i => ComposableArrows.ext₀ rfl)
      (starOf_rayEdge f) hF₀ hE₀
  intro v c e F₀ hv hc' he h₁ h₂
  subst hv
  obtain rfl : c = fun i => nerveEquiv.symm (Y i) := funext hc'
  obtain rfl : e = fun i => nerve.edgeMk (f i) := funext fun i => Edge.ext (he i)
  exact ⟨F₀, h₁, h₂⟩

/-- The numbering of the morphisms does not matter. -/
theorem splitsFibre_of_equiv {J J' : Type} {Z : J' → O} {f : ∀ j, X ⟶ Z j} (c : J ≃ J')
    (h : SplitsFibre q fun i => f (c i)) : SplitsFibre q f := by
  obtain ⟨F, hF, hE⟩ := h
  let P (j : J') := (fibre q (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (Z j))
  let F' : ∀ j, P j := Equiv.piCongrLeft P c F
  have hF' : ∀ i, F' (c i) = F i := Equiv.piCongrLeft_apply_apply P c F
  refine ⟨F', c.surjective.forall.2 fun i => (hF' i).symm ▸ hF i, ?_⟩
  have e : Pi.lift F' = (Iso.refl _).hom ≫ Pi.lift F ≫
      (Pi.reindex c fun j => (fibre q (nerveEquiv.symm (Z j)) : SSet.{u})).hom := by
    refine Pi.hom_ext _ _ (c.surjective.forall.2 fun i => ?_)
    rw [Iso.refl_hom, Category.id_comp, Category.assoc, Pi.reindex_hom_π, Pi.lift_π, hF']
    exact (Pi.lift_π F i).symm
  exact e ▸ hE.iso_comp_iso _ _

/-- If the morphisms split the fibre, marked maps extend stably from the leaves of the star. -/
theorem isStablyExtendable_starOf (hq : IsCoCartesianFibration q) {f : ∀ i, X ⟶ Y i}
    (h : SplitsFibre q f) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ (starOf f) :=
  h.isStablyExtendable hq (ComposableArrows.ext₀ rfl) (fun _ => ComposableArrows.ext₀ rfl)
    (starOf_rayEdge f)

end Star

section Cells

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)}

/-- The first coordinate of an object followed by intervals. -/
def headRow (a : SimplexCategory) (m : ℕ) : Fin (m + 1) → SimplexCategory :=
  Fin.cons a fun _ => ⦋1⦌

/-- A cell of the coordinates after the first one, as a morphism that is the identity in the first
coordinate. -/
def tailHom (a : SimplexCategory) (I : Fin m → SimplexCategory) (c : DeltaN.Cell I) :
    DeltaN.of.{u} (headRow a m) ⟶ DeltaN.of (Fin.cons a I) :=
  Fin.cons (𝟙 a) fun k => SimplexCategory.mkOfSucc (c k)

/-- A cell is a cell of the first coordinate with one of the others. -/
def consCell (a : SimplexCategory) (I : Fin m → SimplexCategory) :
    (Σ _ : DeltaN.Cell I, DeltaN.Cell (headRow a m)) ≃ DeltaN.Cell (Fin.cons a I) where
  toFun x := Fin.cons (x.2 0) x.1
  invFun c := ⟨fun k => c k.succ, Fin.cons (c 0) fun _ => (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨c, j⟩
    refine congrArg (Sigma.mk c) (funext (Fin.cases rfl fun k => ?_))
    exact Subsingleton.elim (α := Fin 1) _ _
  right_inv c := funext (Fin.cases rfl fun k => rfl)

/-- The fibre over an object is split by the cells of the coordinates after the first one. -/
theorem splitsFibre_tailHom (hp : IsDeltaMonoidal (m + 1) p) (a : SimplexCategory)
    (I : Fin m → SimplexCategory) {ι : Type} (c : ι ≃ DeltaN.Cell I) :
    SplitsFibre (O := (DeltaN.{u} (m + 1))ᵒᵖ) p fun i => (tailHom.{u} a I (c i)).op :=
  SplitsFibre.of_comp hp.isCoCartesianFibration (fun _ => hp.segal (headRow a m))
    (hp.segal (Fin.cons a I)) ((Equiv.sigmaCongrLeft c).trans (consCell a I))
    (fun _ => Iso.refl _) fun ⟨i, j⟩ => by
      refine Quiver.Hom.unop_inj (funext (Fin.cases ?_ fun k => ?_))
      · exact (Category.id_comp (SimplexCategory.mkOfSucc (j 0))).trans (Category.comp_id _).symm
      · have h : SimplexCategory.mkOfSucc (j k.succ : Fin 1) = 𝟙 ⦋1⦌ := by
          rw [Subsingleton.elim (α := Fin 1) (j k.succ) 0]
          ext i
          fin_cases i <;> rfl
        exact ((Category.id_comp _).trans (Category.id_comp _).symm).trans
          (congrArg (· ≫ SimplexCategory.mkOfSucc (c i k)) h.symm)

end Cells

end Checks.MoritaMapping

end
