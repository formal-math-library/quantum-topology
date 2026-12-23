import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Arrows
import Canon.Lemmas.Checks.FunctorSpace.Monomorphisms
import Canon.Lemmas.Checks.HigherCat.ArrowSpaces
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FibrantSheaf
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex
import Canon.Lemmas.InfinityCat.Boundary

/-!
# The arrows of a Segal space are those of its first row

The simplices of a fixed dimension of the levels of a simplicial space form a simplicial set, a row.
The spaces of arrows of the rows of a Segal space with fibrant restrictions form a bisimplicial set
that does not depend on either degree, up to weak equivalence. In one direction it is the space of
arrows of the Segal space, in the other one that of its first row. So a map of such Segal spaces is
fully faithful exactly when the map of the first rows is.

## Main definitions

* `AdditionalLemmas.SegalCompletion.arrowRows`: the spaces of arrows of the rows.

## Main results

* `AdditionalLemmas.SegalCompletion.isWeakEquivalence_diag_map_iff`: the diagonal of a map of
  bisimplicial sets that do not depend on the degree.
* `AdditionalLemmas.SegalCompletion.isWeakEquivalence_mapSpace_map_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat.underVertex (cons hom_ext_cons tailFace tailFace_eq_δ)
open HigherCat HigherFusion CobordismProgram.Bisimplicial Checks.FunctorSpace
open FurtherTheory.AnimatedEquivalence (diagConst diagFlip anodyneExtensions_firstVertex)
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace AdditionalLemmas.SegalCompletion

/-- The values of a bisimplicial set in degree `0`, as degenerate simplices of the diagonal. -/
def toDiag : (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) ⟶ diag where
  app V := (diagConst _).inv ≫ diag.map
    (coneOfDiagramInitial (initialOpOfTerminal SimplexCategory.isTerminalZero) V).π
  naturality _ _ α := SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) a) x).symm

/-- The degenerate simplices are the whole diagonal up to weak equivalence, if the bisimplicial set
does not depend on the degree. -/
theorem isWeakEquivalence_toDiag {V : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (h : ∀ n : ℕ, IsWeakEquivalence (V.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) :
    IsWeakEquivalence (toDiag.app V) := by
  refine (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_diag_map _ fun a =>
    (h a.unop.len).of_comp_right ?_)
  change IsWeakEquivalence (V.map _ ≫ V.map _)
  rw [← V.map_comp, (initialOpOfTerminal SimplexCategory.isTerminalZero).hom_ext (_ ≫ _) (𝟙 _),
    V.map_id]
  exact isWeakEquivalence_id _

/-- The diagonal of a map of bisimplicial sets that do not depend on the degree is a weak
equivalence exactly when the map is one in degree `0`. -/
theorem isWeakEquivalence_diag_map_iff {V W : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : V ⟶ W)
    (h : ∀ n : ℕ, IsWeakEquivalence (V.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op))
    (h' : ∀ n : ℕ, IsWeakEquivalence (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) :
    IsWeakEquivalence (diag.map α) ↔ IsWeakEquivalence (α.app (op ⦋0⦌)) :=
  have e := congrArg IsWeakEquivalence (toDiag.naturality α)
  ⟨fun hα => (isWeakEquivalence_toDiag h').of_comp_right
      (e.mpr ((isWeakEquivalence_toDiag h).comp hα)),
    fun hα => (isWeakEquivalence_toDiag h).of_comp_left
      (e.mp (hα.comp (isWeakEquivalence_toDiag h')))⟩

section Arrows

variable {S T : SSet.{u}} {x z : S _⦋0⦌} {x' z' : T _⦋0⦌}

/-- The vertices on which `arrowsMap` depends can be replaced by equal ones. -/
theorem isWeakEquivalence_arrowsMap_congr (p : S ⟶ T) {x₁ z₁ : S _⦋0⦌} (ex : x = x₁) (ez : z = z₁)
    (hx : p.app _ x = x') (hz : p.app _ z = z') : IsWeakEquivalence (arrowsMap p hx hz) ↔
      IsWeakEquivalence (arrowsMap p (x := x₁) (z := z₁) rfl rfl) := by
  subst ex ez hx hz
  rfl

/-- An isomorphism in front of a map does not change whether it is a weak equivalence on all spaces
of arrows. -/
theorem forall_isWeakEquivalence_arrowsMap_comp_iff {R : SSet.{u}} (f : R ⟶ S) [IsIso f]
    (p : S ⟶ T) : (∀ x z, IsWeakEquivalence (arrowsMap (f ≫ p) (x := x) (z := z) rfl rfl)) ↔
      ∀ x z, IsWeakEquivalence (arrowsMap p (x := x) (z := z) rfl rfl) := by
  have hf : ∀ x z, IsWeakEquivalence (arrowsMap f (x := x) (z := z) rfl rfl) := fun x z =>
    isWeakEquivalence_of_rlp_monomorphisms (rlp_arrowsMap (fun _ _ _ _ => inferInstance) _ _)
  have hs : Function.Surjective (f.app (op ⦋0⦌)) := fun y =>
    ⟨(inv f).app _ y, ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f) _) y⟩
  refine ⟨fun h x z => ?_, fun h x z => (hf x z).comp (h _ _)⟩
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨z, rfl⟩ := hs z
  exact (hf x z).of_comp_left (h x z)

end Arrows

variable {Y Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The degenerate simplex on a vertex of the first space, as a vertex of a row. -/
def rowVertex (x : (Y.obj (op ⦋0⦌)) _⦋0⦌) (l : SimplexCategoryᵒᵖ) :
    (Y.flip.obj l).obj (op ⦋0⦌) :=
  (Y.obj (op ⦋0⦌)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x

/-- The rows map these vertices to each other. -/
theorem map_rowVertex (x : (Y.obj (op ⦋0⦌)) _⦋0⦌) {l k : SimplexCategoryᵒᵖ} (g : l ⟶ k) :
    (Y.flip.map g).app (op ⦋0⦌) (rowVertex x l) = rowVertex x k :=
  ((Y.obj (op ⦋0⦌)).map_comp_apply _ _ x).symm

/-- The spaces of arrows of the rows of a simplicial space. -/
def arrowRows (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj l := (arrows (S := Y.flip.obj l) (rowVertex x l) (rowVertex z l) : SSet.{u})
  map {l k} g := arrowsMap (S := Y.flip.obj l) (T := Y.flip.obj k) (Y.flip.map g)
    (map_rowVertex x g) (map_rowVertex z g)
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (Subtype.ext ((Y.obj _).map_id_apply _ _))
  map_comp _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (Subtype.ext ((Y.obj _).map_comp_apply _ _ _))

/-- The map of the spaces of arrows of the rows that a map of simplicial spaces induces. -/
def arrowRowsMap (φ : Y ⟶ Z) (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) : arrowRows x z ⟶
    arrowRows ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) where
  app l := arrowsMap (S := Y.flip.obj l) (T := Z.flip.obj l) (((flipFunctor _ _ _).map φ).app l)
    (NatTrans.naturality_apply (φ.app (op ⦋0⦌)) _ x)
    (NatTrans.naturality_apply (φ.app (op ⦋0⦌)) _ z)
  naturality _ _ g := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (Subtype.ext (NatTrans.naturality_apply (φ.app _) g σ.1.1))

/-- The rows of a simplicial space are the maps from the simplices to its levels. -/
def rowIso (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (k : ℕ) :
    Y ⋙ coyoneda.obj (op Δ[k]) ≅ Y.flip.obj (op ⦋k⦌) :=
  NatIso.ofComponents (fun _ => SSet.yonedaEquiv.toIso) fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => SSet.yonedaEquiv_comp _ _

/-- The first vertex of the rows of a simplicial space with fibrant restrictions is a trivial
fibration. -/
theorem rlp_flip_map (hY : HasFibrantRestrictions Y) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (X := Y.flip.obj (op ⦋n⦌))
      (Y := Y.flip.obj (op ⦋0⦌)) (Y.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  let j := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let i : Arrow.mk (Functor.whiskerLeft Y (coyoneda.map j.op)) ≅
    Arrow.mk (Y.flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
      Arrow.isoMk (rowIso Y n) (rowIso Y 0) (SSet.hom_ext fun m =>
        ConcreteCategory.hom_ext _ _ fun g =>
          (NatTrans.naturality_apply (g : Δ[n] ⟶ Y.obj m) _ _).symm)
  refine (MorphismProperty.arrow_mk_iso_iff _ i).1 fun S T α hα => ?_
  have : Mono α := hα
  have := fibration_res hY α
  exact (hasLiftingProperty_res_iff α j).1 (anodyneExtensions_firstVertex n _
    ((fibration_iff _).1 this))

/-- The first vertex of the spaces of arrows of the rows is a trivial fibration. -/
theorem rlp_arrowRows_map (hY : HasFibrantRestrictions Y) (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((arrowRows x z).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  rlp_arrowsMap (rlp_flip_map hY n) (map_rowVertex x _) (map_rowVertex z _)

/-- A simplex of a Segal space with fibrant restrictions is its first edge and the face opposite to
the first vertex, up to a contractible choice. -/
theorem exists_extension (hY : HasFibrantRestrictions Y) (hS : IsSegalSpace Y) {m : ℕ}
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j] {a : K ⟶ Y.obj (op ⦋m + 1⦌)} {b : L ⟶ Y.obj (op ⦋m + 1⦌)}
    (h₁ : a ≫ Y.map (cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op =
      j ≫ b ≫ Y.map (cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op)
    (h₂ : a ≫ Y.map (tailFace ⦋m⦌).op = j ≫ b ≫ Y.map (tailFace ⦋m⦌).op) :
    ∃ t : L ⟶ Y.obj (op ⦋m + 1⦌), j ≫ t = a ∧
      t ≫ Y.map (cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op =
        b ≫ Y.map (cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op ∧
      t ≫ Y.map (tailFace ⦋m⦌).op = b ≫ Y.map (tailFace ⦋m⦌).op := by
  let r : Y.obj (op ⦋m + 1⦌) ⟶ shapeSpace (splitShape (n := m + 1) 1 ∅).toFunctor Y :=
    (shapeSpace.evalIso _ Y).inv ≫ shapeSpace.res (splitShape 1 ∅).ι Y
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r :=
    (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 (rlp_res_splitShape_empty hY hS 1)
  have := hr j (MorphismProperty.monomorphisms.infer_property j)
  have sq : CommSq a j r (b ≫ r) := ⟨by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun k =>
      shapeSpace.hom_ext fun d y => ?_
    obtain ⟨⟨f⟩, hf⟩ := y
    have key : ∀ {n : ℕ} (g : d.unop ⟶ ⦋n⦌) (i : ⦋n⦌ ⟶ ⦋m + 1⦌), g ≫ i = f.unop →
        a ≫ Y.map i.op = j ≫ b ≫ Y.map i.op →
          (Y.map f).app l (a.app l k) = (Y.map f).app l (b.app l (j.app l k)) := fun g i e h => by
      rw [← Quiver.Hom.op_unop f, ← e, op_comp, Y.map_comp]
      exact congrArg ((Y.map g.op).app l) (ConcreteCategory.congr_hom (NatTrans.congr_app h l) k)
    obtain h | h | ⟨_, h, _⟩ := hf
    · refine key (f.unop ≫ cons (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)) _ ?_ h₁
      ext t : 3
      have ht := h t
      change (cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).toOrderHom
        ((cons (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).toOrderHom (f.unop.toOrderHom t)) = _
      revert ht
      refine Fin.cases (fun _ => rfl) (fun i hi => ?_) (f.unop.toOrderHom t)
      exact (Fin.succ_le_succ_iff.1 hi).antisymm (Fin.zero_le _) ▸ rfl
    · refine key (SimplexCategory.factor_δ f.unop 0) _ ?_ h₂
      rw [tailFace_eq_δ]
      exact SimplexCategory.factor_δ_spec _ _ fun t e => absurd (h t) (by simp [e])
    · exact h.elim⟩
  have h : ∀ {k : ℕ} (f : ⦋k⦌ ⟶ ⦋m + 1⦌),
      ((∀ t, f.toOrderHom t ≤ 1) ∨ ∀ t, 1 ≤ f.toOrderHom t) →
        sq.lift ≫ Y.map f.op = b ≫ Y.map f.op := fun {k} f hf => by
    let y : (splitShape.{u} (n := m + 1) 1 ∅).toFunctor.obj (op ⦋k⦌) :=
      ⟨ULift.up f.op, hf.imp_right Or.inl⟩
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => congrArg
      (shapeSpace.value · y) (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right l) s)
  refine ⟨sq.lift, sq.fac_left, h _ (Or.inl (Fin.cases (Fin.zero_le _) fun _ => le_rfl)),
    h _ (Or.inr fun t => ?_)⟩
  exact Fin.succ_le_succ_iff.2 (Fin.zero_le t)

/-- The arrows of the rows, as simplices of one level. -/
def columnι (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) (m : ℕ) :
    (arrowRows x z).flip.obj (op ⦋m⦌) ⟶ Y.obj (op ⦋m + 1⦌) where
  app l := ↾fun σ => σ.1.1

/-- The face opposite to the first vertex is constant. -/
theorem columnι_comp_tailFace (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) (m : ℕ) :
    columnι x z m ≫ Y.map (tailFace ⦋m⦌).op =
      SSet.const z ≫ Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ => σ.2

/-- The first edge of the simplices of the spaces of arrows of the rows is a trivial fibration. -/
theorem rlp_flip_arrowRows_map (hY : HasFibrantRestrictions Y) (hS : IsSegalSpace Y)
    (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) (m : ℕ) : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (X := (arrowRows x z).flip.obj (op ⦋m⦌)) (Y := (arrowRows x z).flip.obj (op ⦋0⦌))
        ((arrowRows x z).flip.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) := by
  intro K L j hj
  have : Mono j := hj
  refine ⟨fun {top bot} sq => ?_⟩
  let c := cons (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
  let ρ := cons (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)
  have e₁ : Y.map ρ.op ≫ Y.map c.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp, show c ≫ ρ = 𝟙 _ from
      hom_ext_cons rfl (Fin.cases rfl fun i => i.elim0), op_id, Y.map_id]
  have e₂ : columnι x z 0 ≫ Y.map ρ.op ≫ Y.map (tailFace ⦋m⦌).op =
      SSet.const z ≫ Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op := by
    rw [← Y.map_comp, ← op_comp, show tailFace ⦋m⦌ ≫ ρ =
      SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ tailFace ⦋0⦌ from rfl, op_comp, Y.map_comp,
      reassoc_of% columnι_comp_tailFace x z 0, ← Y.map_comp, ← op_comp]
    rfl
  obtain ⟨t, ht, h₁, h₂⟩ := exists_extension hY hS j (a := top ≫ columnι x z m)
    (b := bot ≫ columnι x z 0 ≫ Y.map ρ.op) (by
      simp only [Category.assoc]
      rw [e₁, Category.comp_id, ← reassoc_of% sq.w]
      rfl) (by
      simp only [Category.assoc]
      rw [e₂, columnι_comp_tailFace]
      simp only [SSet.const_comp, SSet.comp_const])
  simp only [Category.assoc] at h₁ h₂
  rw [e₁, Category.comp_id] at h₁
  rw [e₂] at h₂
  let w : L ⟶ (arrowRows x z).flip.obj (op ⦋m⦌) :=
    { app := fun l => ↾fun s => ⟨⟨t.app l s, (congrArg (fun g => (g.app l (t.app l s)))
          (Y.map_comp c.op (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0).op)).trans
            ((congrArg ((Y.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0).op).app l)
              (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) s)).trans
                (bot.app l s).1.2)⟩,
        by exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l) s⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun s =>
        Subtype.ext (Subtype.ext (NatTrans.naturality_apply t f s)) }
  refine ⟨⟨⟨w, ?_, ?_⟩⟩⟩
  · exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s =>
      Subtype.ext (Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app ht l) s))
  · exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s =>
      Subtype.ext (Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) s))

/-- The pair of the source and the target is a fibration. -/
theorem fibration_ends (hY : HasFibrantRestrictions Y) : Fibration
    (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide, fibration_iff]
  intro K L j hj
  refine ⟨fun {a b} sq => ?_⟩
  have := (hasLiftingProperty_res_iff _ j).1
    ((fibration_iff _).1 (fibration_res hY (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) j hj)
  let v : Fin 2 → (L ⟶ Y.obj (op ⦋0⦌)) := ![b ≫ snd _ _, b ≫ fst _ _]
  have hv : ∀ i, j ≫ v i = a ≫ Y.map (SimplexCategory.δ i).op := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (sq.w_assoc (snd _ _)).symm.trans (congrArg (a ≫ ·) (lift_snd _ _))
    · exact (sq.w_assoc (fst _ _)).symm.trans (congrArg (a ≫ ·) (lift_fst _ _))
  obtain ⟨σ, hσ⟩ := SSet.boundary.exists_desc₁ (X := Y ⋙ coyoneda.obj (op L))
    fun i => SSet.yonedaEquiv.symm (v i)
  have sq' : CommSq σ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      (Functor.whiskerLeft Y (coyoneda.map j.op)) (SSet.yonedaEquiv.symm a) := ⟨by
    refine SSet.boundary.hom_ext fun i => ?_
    rw [← Category.assoc, hσ, SSet.boundary.ι_ι_assoc, SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm (hv i)).trans
      (SSet.yonedaEquiv_symm_naturality_left _ _).symm⟩
  have ht : ∀ i, SSet.yonedaEquiv sq'.lift ≫ Y.map (SimplexCategory.δ i).op = v i := fun i => by
    refine (SSet.stdSimplex.yonedaEquiv_δ_comp sq'.lift i).symm.trans ?_
    rw [← SSet.boundary.ι_ι_assoc, sq'.fac_left, hσ, Equiv.apply_symm_apply]
  refine ⟨⟨⟨SSet.yonedaEquiv sq'.lift, ?_, ?_⟩⟩⟩
  · exact (SSet.yonedaEquiv_comp sq'.lift (Functor.whiskerLeft Y (coyoneda.map j.op))).symm.trans
      ((congrArg SSet.yonedaEquiv sq'.fac_right).trans (Equiv.apply_symm_apply _ _))
  · ext : 1
    · rw [Category.assoc, lift_fst, ht]
      rfl
    · rw [Category.assoc, lift_snd, ht]
      rfl

/-- The arrows of the rows in degree `0` are the arrows with the given ends. -/
theorem isPullback_columnι (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) :
    IsPullback (columnι x z 0) (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (lift (SSet.const x) (SSet.const z)) := by
  have hz : ∀ (q) (a : (Y.obj (op ⦋1⦌)).obj q),
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app q a = rowVertex z q ↔
        (Y.map (tailFace ⦋0⦌).op).app q a =
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app q (rowVertex z q) := fun q a => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id, Y.map_id,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = tailFace ⦋0⦌ by decide]
    rfl
  refine IsPullback.of_forall_isPullback_app fun q => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext σ
    exact Prod.ext σ.1.2 ((hz q _).2 σ.2)
  · rintro σ τ ⟨h, -⟩
    exact Subtype.ext (Subtype.ext h)
  · intro a b h
    exact ⟨⟨⟨a, congrArg Prod.fst h⟩, (hz q a).1 (congrArg Prod.snd h)⟩, rfl,
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The map of the first rows that a map of simplicial spaces induces. -/
abbrev firstRowMap (φ : Y ⟶ Z) : Y.flip.obj (op ⦋0⦌) ⟶ Z.flip.obj (op ⦋0⦌) :=
  ((flipFunctor _ _ _).map φ).app (op ⦋0⦌)

/-- **The arrows of a Segal space are those of its first row.** A map of Segal spaces with fibrant
restrictions is a weak equivalence on the arrows from `x` to `z` exactly when the map of the first
rows, which are quasicategories, is one. -/
theorem isWeakEquivalence_mapSpace_map_iff (hY : HasFibrantRestrictions Y) (hYS : IsSegalSpace Y)
    (hZ : HasFibrantRestrictions Z) (hZS : IsSegalSpace Z) (φ : Y ⟶ Z)
    (x z : (Y.obj (op ⦋0⦌)) _⦋0⦌) : IsWeakEquivalence (mapSpace.map φ x z) ↔ IsWeakEquivalence
      (arrowsMap (S := Y.flip.obj _) (firstRowMap φ) (x := x) (z := z) rfl rfl) := by
  let α := arrowRowsMap φ x z
  let β := (flipFunctor _ _ _).map α
  have hc : ∀ {V : SimplexCategoryᵒᵖ ⥤ SSet.{u}}, HasFibrantRestrictions V →
      ∀ x z : (V.obj (op ⦋0⦌)) _⦋0⦌,
        IsWeakEquivalence (hoPullback.lift (isPullback_columnι x z).w) := fun hV x z =>
    have := fibration_ends hV
    Checks.ArrowSpaces.isWeakEquivalence_fibre x z (isPullback_columnι x z)
  have hsq : hoPullback.lift (isPullback_columnι x z).w ≫ mapSpace.map φ x z =
      β.app (op ⦋0⦌) ≫ hoPullback.lift (isPullback_columnι _ _).w := by
    have e : columnι x z 0 ≫ φ.app (op ⦋1⦌) = β.app (op ⦋0⦌) ≫ columnι _ _ 0 :=
      SSet.hom_ext fun _ => rfl
    refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
    exact hoPullback.lift_congr _ e (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ : IsWeakEquivalence (mapSpace.map φ x z) ↔ IsWeakEquivalence (β.app (op ⦋0⦌)) :=
    ⟨fun h => (hc hZ _ _).of_comp_right (hsq ▸ (hc hY x z).comp h),
      fun h => (hc hY x z).of_comp_left (hsq ▸ h.comp (hc hZ _ _))⟩
  have h₂ := isWeakEquivalence_diag_map_iff β
    (fun n => isWeakEquivalence_of_rlp_monomorphisms (rlp_flip_arrowRows_map hY hYS x z n))
    fun n => isWeakEquivalence_of_rlp_monomorphisms (rlp_flip_arrowRows_map hZ hZS _ _ n)
  have h₃ := isWeakEquivalence_diag_map_iff α
    (fun n => isWeakEquivalence_of_rlp_monomorphisms (rlp_arrowRows_map hY x z n))
    fun n => isWeakEquivalence_of_rlp_monomorphisms (rlp_arrowRows_map hZ _ _ n)
  have e : diag.map α = (diagFlip _).inv ≫ diag.map β ≫ (diagFlip _).hom :=
    SSet.hom_ext fun _ => rfl
  have hv : ∀ x : (Y.obj (op ⦋0⦌)) _⦋0⦌, rowVertex x (op ⦋0⦌) = x := fun x => by
    rw [rowVertex, SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const _ _ _) (𝟙 _)]
    exact (Y.obj _).map_id_apply _ x
  have h₄ : IsWeakEquivalence (α.app (op ⦋0⦌)) ↔ _ :=
    isWeakEquivalence_arrowsMap_congr (firstRowMap φ) (hv x) (hv z)
      (NatTrans.naturality_apply (φ.app _) _ x) (NatTrans.naturality_apply (φ.app _) _ z)
  rw [← h₄, h₁, ← h₂, ← h₃, e]
  exact ⟨fun h => (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _)),
    fun h => (isWeakEquivalence_of_isIso _).of_comp_right
      ((isWeakEquivalence_of_isIso _).of_comp_left h)⟩

end AdditionalLemmas.SegalCompletion
