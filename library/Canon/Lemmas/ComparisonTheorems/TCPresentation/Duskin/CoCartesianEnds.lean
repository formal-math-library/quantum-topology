/-
Chains of modifications are determined at the source of coCartesian 1-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.CoCartesianCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.Degeneracy

/-!
# Chains of modifications and coCartesian 1-cells

Composition with a 1-cell whose edge is coCartesian in every row of a bicategory is faithful on all
2-cells.  So a chain of modifications between transformations of two diagrams is determined by its
2-cells at a vertex from which coCartesian 1-cells lead to the others.

* `ComparisonTheorems.TCPresentation.whiskerLeft_injective`: composition is faithful.
* `ComparisonTheorems.TCPresentation.Chains.ext_of_injective`: the diagram of a chain of modifications is
  determined at one vertex.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite InfinityCat
open MonoidalCategoryStruct (tensorObj)
open SSet.stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation

/-- Functors with the same values are equal if their composites with a faithful functor are. -/
theorem functor_eq_of_comp_faithful {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} {Φ : D ⥤ E} (hΦ : ∀ {X Y : D} (f g : X ⟶ Y), Φ.map f = Φ.map g → f = g)
    (h : ∀ X, F.obj X = G.obj X) (H : F ⋙ Φ = G ⋙ Φ) : F = G := by
  refine CategoryTheory.Functor.ext h fun X Y f => hΦ _ _ ?_
  rw [Φ.map_comp, Φ.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom H f

section

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {P : Pseudofunctor B (LocallyDiscrete D)} {x y z : B}

/-- Composition with a 1-cell is faithful on 2-cells if the edge of the constant chain on it is
coCartesian. -/
theorem whiskerLeft_injective {e : x ⟶ y}
    (he : IsCoCartesianEdge ((rowsProj P).app (op fun _ => ⦋1⦌) :
      duskinNerve (Chains B ⦋1⦌) ⟶ nerve D) (cellEdge (Chains.const ⦋1⦌ e)))
    {g g' : y ⟶ z} : Function.Injective fun η : g ⟶ g' => e ◁ η := by
  intro η η' h
  let x₁ : Chains B ⦋1⦌ := x
  let y₁ : Chains B ⦋1⦌ := y
  let z₁ : Chains B ⦋1⦌ := z
  let e₁ : x₁ ⟶ y₁ := (Functor.const (Fin 2)).obj e
  let c (a : y ⟶ z) : y₁ ⟶ z₁ := (Functor.const (Fin 2)).obj a
  let F : y₁ ⟶ z₁ := ComposableArrows.mk₁ η
  let F' : y₁ ⟶ z₁ := ComposableArrows.mk₁ η'
  have key : ∀ {a : y ⟶ z} (θ : a ≅ a), e ◁ θ.hom = 𝟙 _ → θ.hom = 𝟙 a := by
    intro a θ hθ
    let θ' : c a ≅ c a := (Functor.const (Fin 2)).mapIso θ
    have := whiskerLeftIso_injective (e := e₁) he (a₁ := θ') (a₂ := Iso.refl _)
      (Iso.ext (NatTrans.ext (funext fun i => hθ.trans (Bicategory.whiskerLeft_id _ _).symm)))
    exact congrArg (fun θ : c a ≅ c a => NatTrans.app θ.hom (0 : Fin 2)) this
  have hm {η : g ⟶ g'} : (𝟙 e ▷ g ≫ e ◁ η : e ≫ g ⟶ e ≫ g') = e ◁ η := by simp
  let κ : e₁ ≫ F ≅ e₁ ≫ F' :=
    ComposableArrows.isoMk₁ (Iso.refl (e ≫ g)) (Iso.refl (e ≫ g')) (by
      change (𝟙 e ▷ g ≫ e ◁ η) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 e ▷ g ≫ e ◁ η')
      rw [hm, hm, Category.comp_id, Category.id_comp]
      exact h)
  obtain ⟨θ, hθ⟩ := exists_whiskerLeftIso_eq (e := e₁) he (g := F) (g' := F')
    ((rowsProj_app_cellEdge P (op fun _ => ⦋1⦌) F).trans
      (rowsProj_app_cellEdge P (op fun _ => ⦋1⦌) F').symm) κ
  have hθ' (i : Fin 2) : e ◁ NatTrans.app θ.hom i = NatTrans.app κ.hom i :=
    congrArg (fun κ : e₁ ≫ F ≅ e₁ ≫ F' => NatTrans.app κ.hom i) hθ
  have h₀ : NatTrans.app θ.hom (0 : Fin 2) = 𝟙 g :=
    key (show g ≅ g from ((evaluation (Fin 2) (y ⟶ z)).obj 0).mapIso θ) (hθ' 0)
  have h₁ : NatTrans.app θ.hom (1 : Fin 2) = 𝟙 g' :=
    key (show g' ≅ g' from ((evaluation (Fin 2) (y ⟶ z)).obj 1).mapIso θ) (hθ' 1)
  have := NatTrans.naturality θ.hom (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  rw [h₀, h₁] at this
  exact (Category.comp_id η).symm.trans (this.trans (Category.id_comp η'))

/-- Composition with a 1-cell of a chain whose edge is coCartesian is faithful on 2-cells, if there
are enough universal 1-cells. -/
theorem whiskerLeft_injective_of_row
    (h : ∀ (x : B) {m : D} (φ : (P.obj x).as ⟶ m), ∃ (y : B) (e : x ⟶ y),
      ComposableArrows.mk₁ (baseMap P e) = ComposableArrows.mk₁ φ ∧ IsUniversalCell (baseMap P) e)
    {l : (Fin 1 → SimplexCategory)ᵒᵖ} {F : Fin ((l.unop 0).len + 1) ⥤ (x ⟶ y)}
    (hF : IsCoCartesianEdge ((rowsProj P).app l : duskinNerve (Chains B (l.unop 0)) ⟶ nerve D)
      (cellEdge (B := Chains B (l.unop 0)) (x := x) (y := y) F))
    (i : Fin ((l.unop 0).len + 1)) {g g' : y ⟶ z} :
    Function.Injective fun η : g ⟶ g' => F.obj i ◁ η := by
  let f : l ⟶ op fun _ => ⦋1⦌ := Quiver.Hom.op fun j =>
    SimplexCategory.const ⦋1⦌ (l.unop 0) i ≫ eqToHom (congrArg l.unop (Subsingleton.elim 0 j))
  refine whiskerLeft_injective (P := P) ?_
  have : ((rows B).map f).app _ (cellEdge (B := Chains B (l.unop 0)) (x := x) (y := y) F) =
      cellEdge (Chains.const ⦋1⦌ (F.obj i)) := by
    refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
    · fin_cases i <;> rfl
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
      exact heq_of_eq (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
        heq_of_eq (F.map_id i))
  exact this ▸ isCoCartesianEdge_rows_map P h f _ hF

end

namespace Chains

variable {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- The composite of a chain with a constant chain. -/
theorem hcomp_const {x y z : B} (a : x ⟶ y) (g : Fin (l.len + 1) ⥤ (y ⟶ z)) :
    Published.HigherCategory.ChainCategory.hcomp ((Functor.const _).obj a) g = g ⋙ precomp z a :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j u => heq_of_eq (by
    change 𝟙 a ▷ g.obj i ≫ a ◁ g.map u = a ◁ g.map u
    simp)

/-- The inverses of equal isomorphisms between equal 1-cells. -/
theorem symm_heq_of_eq {x y z : B} {a : x ⟶ y} {g g' : y ⟶ z} {h : x ⟶ z} (hg : g = g')
    {α : a ≫ g ≅ h} {α' : a ≫ g' ≅ h} (H : α ≍ α') : α.symm ≍ α'.symm := by
  subst hg H
  rfl

/-- The value of a diagram of chains on the second short edge of a triangle is determined by the
other two and by the diagrams at all places, if the value on the first short edge is a constant
chain composition with which is faithful. -/
theorem hcomp_cancel_of_injective {x y z x' y' z' : Chains B l} (hx : x = x') (hy : y = y')
    (hz : z = z') {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} {h' : x' ⟶ z'}
    (hf : f ≍ f') (hh : h ≍ h') {θ : f ≫ g ≅ h} {θ' : f' ≫ g' ≅ h'}
    (hg : ∀ i : Fin (l.len + 1), g.obj i ≍ g'.obj i)
    (H : ∀ i : Fin (l.len + 1), θ.app i ≍ θ'.app i) {a : x'.as ⟶ y'.as}
    (ha : f' = (Functor.const _).obj a)
    (hi : ∀ p q : y'.as ⟶ z'.as, Function.Injective fun η : p ⟶ q => a ◁ η) : g ≍ g' := by
  subst hx hy hz hf hh ha
  have hg' (i) : g.obj i = g'.obj i := eq_of_heq (hg i)
  refine heq_of_eq (functor_eq_of_comp_faithful (Φ := precomp z.as a) (fun _ _ h => hi _ _ h) hg'
    ?_)
  refine (hcomp_const a g).symm.trans (Eq.trans ?_ (hcomp_const a g'))
  exact functor_eq_of_iso θ.symm θ'.symm (fun i => congrArg (a ≫ ·) (hg' i).symm)
    fun i => symm_heq_of_eq (hg' i) (H i)

/-- Diagrams of chains on `K ⊗ Δ[1] ⊗ L` with the same diagrams at all places and the same
restrictions to the ends of `Δ[1]` are equal if every vertex of `K` is the end of an edge on which
they have, at the start of `Δ[1]`, a constant chain composition with which is faithful, and over the
source of which they have the same chains. -/
theorem ext_of_injective {K L : SSet.{u}}
    {H H' : Diagram (tensorObj (tensorObj K Δ[1]) L) (Chains B l)} (h : ∀ i, eval i H = eval i H')
    (h₀ : H.comap (MonoidalCategoryStruct.whiskerRight ι₀ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₀ L))
    (h₁ : H.comap (MonoidalCategoryStruct.whiskerRight ι₁ L) =
      H'.comap (MonoidalCategoryStruct.whiskerRight ι₁ L))
    (hm : ∀ (x : K _⦋0⦌) (t : L _⦋0⦌), ∃ (x₀ : K _⦋0⦌) (e : Edge x₀ x)
      (a : (H'.obj ((x₀, obj₀Equiv.symm 0), t)).as ⟶ (H'.obj ((x, obj₀Equiv.symm 0), t)).as),
      H'.map (prodEdge (prodEdge e (.id (obj₀Equiv.symm 0))) (.id t)) =
          (Functor.const _).obj a ∧
        (∀ {z : B} (p q : (H'.obj ((x, obj₀Equiv.symm 0), t)).as ⟶ z),
          Function.Injective fun η : p ⟶ q => a ◁ η) ∧
        H.map (prodEdge (prodEdge (.id x₀) edge₁) (.id t)) ≍
          H'.map (prodEdge (prodEdge (.id x₀) edge₁) (.id t))) : H = H' := by
  refine ext_of_ends h h₀ h₁ fun x t => ?_
  obtain ⟨x₀, e, a, ha, hi, hm⟩ := hm x t
  have h₂ : H.map (prodEdge (prodEdge e edge₁) (.id t)) ≍
      H'.map (prodEdge (prodEdge e edge₁) (.id t)) :=
    map_heq_of_compStruct h (prodTriangle (prodTriangle (.idComp e) (.compId edge₁)) (.idComp _))
      hm (map_heq_of_comap_ι₁ h₁ e (.id t))
  let T := prodTriangle (prodTriangle (.compId e) (.idComp edge₁)) (.idComp (.id t))
  exact hcomp_cancel_of_injective (obj_eq h _) (obj_eq h _) (obj_eq h _)
    (map_heq_of_comap_ι₀ h₀ e (.id t)) h₂ (θ := H.comp T) (θ' := H'.comp T)
    (fun i => congr_arg_heq (fun Z : Diagram _ B => Z.map _) (h i))
    (fun i => congr_arg_heq (fun Z : Diagram _ B => Z.comp T) (h i)) ha hi

end Chains

end ComparisonTheorems.TCPresentation
