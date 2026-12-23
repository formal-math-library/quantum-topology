import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Tensor
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# The plane of a `Γ`-object in which duals of objects are read

For a `Γ`-object `Y` of `(m + 1)`-uple simplicial spaces the cells that decide duals of objects
form the bisimplicial space whose level `(a, b)` is the level `(b, 0, …, 0)` of `Y⟨a⟩`. When the
values of `Y` satisfy the Segal condition in the first direction and `Y⟨k⟩` is levelwise the
power of `Y⟨1⟩`, this bisimplicial space is pinned: its row of objects is thin, and cells over
triangles and tetrahedra correspond to the tuples of cells over their spines.

## Main definitions and results

* `HigherCat.Bridge.deloopingPlane`, `HigherCat.Bridge.deloopingPlaneIso`
* `HigherCat.Bridge.isPinned_deloopingPlane`
* `HigherCat.Bridge.admitsAdjointCells_of_deloopingPlane`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable {m : ℕ} (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1))

/-- The bisimplicial space with level `(a, b)` the level `(b, 0, …, 0)` of `Y⟨a⟩`. -/
def deloopingPlane : SimplicialObject (SimplicialObject SSet.{u}) :=
  SegalGamma.ofSimplex ⋙ Y ⋙
    (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex (m + 1))).op

/-- The indices of the cells of dimension one split off their first entry. -/
theorem cellIndexFunctor_one_eq (n : ℕ) :
    cellIndexFunctor 1 (n + 2) =
      (𝟭 SimplexCategory).prod (sliceFunctor 0 (zeroIndex (n + 1))) ⋙ consFunctor (n + 1) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [cellIndexFunctor, Functor.pi'_eval]
    simp only [Fin.val_succ]
    induction j using Fin.cases with
    | zero => rfl
    | succ l =>
      simp only [Fin.val_succ]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl

/-- The cells of dimension one of the delooping of `Y`, read in the values of `Y`. -/
noncomputable def deloopingPlaneIso : (deloopingSpace Y).cells 1 ≅ deloopingPlane Y :=
  haveI e : (deloopingSpace Y).cells 1 = Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      ((𝟭 SimplexCategory).prod (sliceFunctor 0 (zeroIndex (m + 1))) ⋙ consFunctor (m + 1)).op ⋙
      deloopingSpace Y) := by
    unfold NUpleSimplicialSpace.cells
    rw [← cellIndexFunctor_one_eq]
  eqToIso e ≪≫ NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (Y.map (SegalGamma.ofSimplex.map (𝟙 a))).app _ ≫ (Y.obj _).map _ = _
    rw [SegalGamma.ofSimplex.map_id, Y.map_id]
    exact Category.id_comp _)) (by
    intro a a' h
    refine NatTrans.ext (funext fun b => ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (Y.map (SegalGamma.ofSimplex.map h)).app _ ≫ (Y.obj _).map _ = _
    refine Eq.trans (congrArg _ ?_) (Category.comp_id _)
    refine Eq.trans (congrArg _ ?_) ((Y.obj _).map_id _)
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    exact congrArg (fun t => t j) ((sliceFunctor 0 (zeroIndex (m + 1))).map_id _))

/-- Adjoints in the plane give duals of objects. -/
theorem admitsAdjointCells_of_deloopingPlane (hY : ∀ p k, SSet.KanComplex ((Y.obj p).obj k))
    (h : AdmitsAdjointCells (deloopingPlane Y)) :
    AdmitsAdjointCells ((deloopingSpace Y).cells 1) :=
  (admitsAdjointCells_iff_of_isWeakEquivalence (deloopingPlaneIso Y).hom (fun _ _ => hY _ _)
    (fun _ _ => hY _ _) (fun _ _ => isWeakEquivalence_of_isIso _)).2 h

section Pinned

variable {Z : SimplicialObject SSet.{u}} {ι : Type} [Finite ι] {V : ι → SimplicialObject SSet.{u}}

/-- Maps exhibiting a Segal space as a finite product identify path components of mapping
spaces with tuples of them. -/
theorem bijective_mapπ₀_mapSpace_of_pi_lift (hZ : IsSegalSpace Z) (hV : ∀ i, IsSegalSpace (V i))
    (p : ∀ i, Z ⟶ V i) (h : ∀ b, IsWeakEquivalence (Pi.lift fun i => (p i).app b))
    (x y : (Z _⦋0⦌) _⦋0⦌) :
    Function.Bijective fun (c : SSet.π₀ (mapSpace Z x y)) i =>
      SSet.mapπ₀ (mapSpace.map (p i) x y) c :=
  have := HoPoint.isEquivalence_pi' hZ hV p h
  ((Functor.FullyFaithful.ofFullyFaithful (HoPoint.piFunctor hZ hV p)).homEquiv
    (X := (⟨x⟩ : HoPoint hZ)) (Y := ⟨y⟩)).bijective

/-- A bijection onto the families on two indices is one onto the pairs. -/
theorem bijective_pair_of_bool {A : Type*} {C : Bool → Type*} {f : A → ∀ b, C b}
    (hf : Function.Bijective f) : Function.Bijective fun a => (f a false, f a true) :=
  (show Function.Bijective fun v : ∀ b, C b => (v false, v true) from
    ⟨fun v w e => funext fun b => by
      cases b
      exacts [congrArg Prod.fst e, congrArg Prod.snd e],
    fun w => ⟨fun b => Bool.rec w.1 w.2 b, rfl⟩⟩).comp hf

omit [Finite ι] in
/-- Equal families of maps give weak equivalences into the product together. -/
theorem isWeakEquivalence_pi_lift_of_eq {K : SSet.{u}} {F : ι → SSet.{u}} {f g : ∀ i, K ⟶ F i}
    (e : f = g) (h : IsWeakEquivalence (Pi.lift f)) : IsWeakEquivalence (Pi.lift g) :=
  e ▸ h

variable (hU : ∀ p, IsNUpleSegal (Y.obj p))
  (hY : ∀ (p : ℕ) k, IsWeakEquivalence
    (Pi.lift fun β : Fin p => (Y.map (SegalGamma.segalMorphism p β)).app k))

include hU hY

/-- Two complementary intervals split the values. -/
theorem isWeakEquivalence_pi_lift_subinterval (k l : ℕ) (b : (Fin (m + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i : Bool => (Y.map (match i with
      | false =>
        SegalGamma.ofSimplex.map (SimplexCategory.subinterval (n := k + l) 0 k (by omega)).op
      | true => SegalGamma.ofSimplex.map (SimplexCategory.subinterval (n := k + l) k l le_rfl).op :
      @Quiver.Hom SegalGamma _ ((k + l : ℕ)) ((cond i l k : ℕ)))).app b) := by
  let B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0 :=
    Y ⋙ (Functor.whiskeringLeft _ _ _).obj ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj b)
  have hB : IsSymmetricMonoidal B := ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun p _ => hY p b⟩
  refine hB.isWeakEquivalence_pi_lift_map_app
    (fun p _ => (hU p).kanComplex_obj 0 b.unop) (fun i => cond i l k) _ (sigmaBoolFinEquiv k l)
    ?_ (op fun i => i.elim0)
  rintro (_ | _) γ
  · exact (ofSimplex_map_subinterval_comp_segalMorphism 0 k _ γ).trans
      (congrArg _ (sigmaBoolFinEquiv_false k l γ).symm)
  · exact (ofSimplex_map_subinterval_comp_segalMorphism k l _ γ).trans
      (congrArg _ (sigmaBoolFinEquiv_true k l γ).symm)

/-- The plane is pinned. -/
theorem isPinned_deloopingPlane : IsPinned (deloopingPlane Y) := by
  have hS : ∀ a, IsSegalSpace ((deloopingPlane Y).obj a) := fun a =>
    hU (SegalGamma.ofSimplex.obj a) 0 _
  have split : ∀ (k l : ℕ) (s t : levelPoint (deloopingPlane Y) (k + l)),
      Function.Bijective fun c =>
        (SSet.mapπ₀ (mapSpace.map ((deloopingPlane Y).map
            (SimplexCategory.subinterval (n := k + l) 0 k (by omega)).op) s t) c,
          SSet.mapπ₀ (mapSpace.map ((deloopingPlane Y).map
            (SimplexCategory.subinterval (n := k + l) k l le_rfl).op) s t) c) := fun k l s t => by
    refine bijective_pair_of_bool (bijective_mapπ₀_mapSpace_of_pi_lift
      (V := fun i : Bool => (deloopingPlane Y) _⦋cond i l k⦌) (hS _) (fun _ => hS _)
      (fun i => match i with
        | false => (deloopingPlane Y).map
            (SimplexCategory.subinterval (n := k + l) 0 k (by omega)).op
        | true => (deloopingPlane Y).map
            (SimplexCategory.subinterval (n := k + l) k l le_rfl).op) (fun b => ?_) s t)
    have h := isWeakEquivalence_pi_lift_subinterval Y hU hY k l
      (op ((sliceFunctor 0 (zeroIndex (m + 1))).obj b.unop))
    exact isWeakEquivalence_pi_lift_of_eq (funext fun i => by cases i <;> rfl) h
  refine ⟨fun a => hS _, fun x y => ?_, fun s t => ?_, fun s t => ?_⟩
  · refine ⟨fun c c' => (bijective_mapπ₀_mapSpace_of_pi_lift (V := fun _ : Fin 0 =>
      (deloopingPlane Y) _⦋1⦌) (hS _) (fun _ => hS _)
      (fun β : Fin 0 => β.elim0) (fun b => ?_) x y).1 (funext fun β => β.elim0)⟩
    have h := hY 0 (op ((sliceFunctor 0 (zeroIndex (m + 1))).obj b.unop))
    exact isWeakEquivalence_pi_lift_of_eq (funext fun β : Fin 0 => β.elim0) h
  · have h := split 1 1 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
        SimplexCategory.δ (2 : Fin 3) by decide,
      show SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
        SimplexCategory.δ (0 : Fin 3) by decide] at h
  · have h := split 1 2 s t
    rwa [show SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) =
        SimplexCategory.mkOfLe (n := 3) 0 1 (by decide) by decide,
      show SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl =
        SimplexCategory.δ (0 : Fin 4) by decide] at h

end Pinned

end HigherCat.Bridge
