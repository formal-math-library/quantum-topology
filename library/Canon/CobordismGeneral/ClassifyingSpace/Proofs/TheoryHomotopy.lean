import Canon.CobordismGeneral.ClassifyingSpace.Proofs.TheoryNerve
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValuedChange
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Homotopic theories read on the diagonal

An edge of parameters of a coherent family gives natural isomorphisms between the maps of
diagonals at its two ends. So theories in one component of the space of theories give isomorphic
maps of diagonals.

## Main results

* `CobordismGeneral.diagonalNerve_comap`
* `CobordismGeneral.exists_natIso_theoryNerve`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace CobordismGeneral

open HigherCat NerveFamily

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {P : SegalGamma ⥤ Cat.{0, 0}}

/-- Inverses of morphisms equal up to endpoints are equal up to endpoints. -/
theorem inv_heq_inv {C : Type} [SmallCategory C] {a b a' b' : C} (f : a ⟶ b) (f' : a' ⟶ b')
    [IsIso f] [IsIso f'] (ha : a = a') (hb : b = b') (h : HEq f f') : HEq (inv f) (inv f') := by
  subst ha hb
  obtain rfl := eq_of_heq h
  rfl

/-- A conjugate of a morphism by equalities, from equality up to endpoints. -/
theorem eq_conj_of_heq {C : Type} [SmallCategory C] {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f f') :
    f = eqToHom ha ≫ f' ≫ eqToHom hb.symm := by
  subst ha hb
  simpa using eq_of_heq h

variable [∀ m, IsGroupoid (P.obj m)]

section Comap

variable {K K' : SSet.{0}}
  {φ : CoherentFamily (Functor.uncurry.obj A) (levelCat n P ⋙ nerveFunctor) K} (hφ : φ.IsCoherent)

include hφ

/-- The map of diagonals of a reparametrised family. -/
theorem diagonalNerve_comap (κ : K' ⟶ K) (m : SegalGamma) :
    diagonalNerve (hφ.comap κ) m = classifyingDiagonal (A.obj m) ◁ κ ≫ diagonalNerve hφ m := by
  refine hom_ext_of_valueHom (fun z => ?_) fun {z z'} c => ?_
  · exact (valueObj_diagonalNerve (hφ.comap κ) z.1 z.2).trans
      (valueObj_diagonalNerve hφ z.1 (κ.app _ z.2)).symm
  · obtain ⟨x, k⟩ := z
    obtain ⟨x', k'⟩ := z'
    suffices hpair : ∀ (e : Edge x x') (u : Edge k k'),
        HEq (valueHom (diagonalNerve (hφ.comap κ) m) (prodEdge e u))
          (valueHom (classifyingDiagonal (A.obj m) ◁ κ ≫ diagonalNerve hφ m) (prodEdge e u)) by
      have hc : prodEdge (c.map (fst (classifyingDiagonal (A.obj m)) K'))
          (c.map (snd (classifyingDiagonal (A.obj m)) K')) = c := Edge.ext rfl
      exact hc ▸ hpair _ _
    intro e u
    refine (valueHom_diagonalNerve (hφ.comap κ) e u).trans (HEq.trans ?_
      (valueHom_diagonalNerve hφ e (u.map κ)).symm)
    have hk : ∀ i : Fin 2, κ.app (op ⦋0⦌) (K'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u.edge) =
        K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (u.map κ).edge := fun i =>
      NatTrans.naturality_apply κ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u.edge
    have hobj : ∀ (L : (Fin n → SimplexCategory)ᵒᵖ) (a : ((A.obj m).obj L) _⦋0⦌) (i : Fin 2),
        valueObj (familyLevel (φ.comap κ) m L)
            (a, K'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op u.edge) =
          valueObj (familyLevel φ m L)
            (a, K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (u.map κ).edge) := fun L a i =>
      congrArg (fun z => valueObj (familyLevel φ m L) (a, z)) (hk i)
    have hcross : ∀ {a : ((A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌}
        {b : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌}
        (v : op (fun _ : Fin n => ⦋1⦌) ⟶ op (zeroIndex n))
        (hv : ((A.obj m).map v).app _ a = b) (l : K' _⦋0⦌) (l' : K _⦋0⦌) (_ : κ.app _ l = l'),
        HEq (levelCross (hφ.comap κ) v hv l) (levelCross hφ v hv l') := by
      rintro a b v hv l _ rfl
      exact (eqToHom_comp_heq _ _).trans
        ((transport_comap_heq hφ κ _ _ l).trans (eqToHom_comp_heq _ _).symm)
    unfold conjHom
    refine heq_comp (hobj _ _ 0) (hobj _ _ 0) (hobj _ _ 1)
      (inv_heq_inv _ _ (hobj _ _ 0) (hobj _ _ 0) (hcross _ _ _ _ (hk 0)))
      (heq_comp (hobj _ _ 0) (hobj _ _ 1) (hobj _ _ 1) ?_ (hcross _ _ _ _ (hk 1)))
    refine (valueHom_heq _ _).trans (HEq.trans ?_ (valueHom_heq _ _).symm)
    exact congr_arg_heq (fun z => ((componentMap φ (m, op fun _ : Fin n => ⦋1⦌)).app (op ⦋1⦌)
      ((InfinityCat.edgeOf (A := (A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) e.edge _ _
        (Fin.zero_le (1 : Fin 2))).edge, z) : ComposableArrows (P.obj m) 1).hom)
      (NatTrans.naturality_apply κ (SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _)).op u.edge)

end Comap

/-- The ends of an edge of theories give maps of diagonals with natural transformations between
them. -/
theorem exists_natTrans_of_simplex
    (ψ : (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).core _⦋1⦌) :
    ∃ θ : ∀ m x, valueObj (theoryNerve ((symmMonoidalFun A _).core.δ 1 ψ) m) x ⟶
        valueObj (theoryNerve ((symmMonoidalFun A _).core.δ 0 ψ) m) x,
      ∀ m {x y : (classifyingDiagonal (A.obj m)) _⦋0⦌} (e : Edge x y),
        valueHom (theoryNerve ((symmMonoidalFun A _).core.δ 1 ψ) m) e ≫ θ m y =
          θ m x ≫ valueHom (theoryNerve ((symmMonoidalFun A _).core.δ 0 ψ) m) e := by
  let φ : CoherentFamily (Functor.uncurry.obj A) (levelCat n P ⋙ nerveFunctor) Δ[1] :=
    (ψ.1.precomp (withCell A)).postcomp (toLevelNerve P)
  have hφ : φ.IsCoherent := (ψ.2.precomp _).postcomp _
  let w : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun i =>
    (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋0⦌) (chainVertex 0 0)
  let u : Edge (w 1) (w 0) := (stdEdge (n := 1) (i := 0) (j := 1) (Fin.zero_le _)).ofEq
    (by ext r; fin_cases r; rfl) (by ext r; fin_cases r; rfl)
  have hN : ∀ (i : Fin 2) (m : SegalGamma),
      theoryNerve ((symmMonoidalFun A _).core.δ i ψ) m =
        lift (𝟙 _) (SSet.const (w i)) ≫ diagonalNerve hφ m := fun i m => by
    show lift (𝟙 _) (SSet.const (chainVertex 0 0)) ≫
      diagonalNerve (hφ.comap (SSet.stdSimplex.map (SimplexCategory.δ i))) m = _
    rw [diagonalNerve_comap]
    ext q x
    exact congrArg (fun z => (diagonalNerve hφ m).app q (x, z))
      (NatTrans.naturality_apply (SSet.stdSimplex.map (SimplexCategory.δ i)) _ (chainVertex 0 0))
  have hO : ∀ i m x, valueObj (theoryNerve ((symmMonoidalFun A _).core.δ i ψ) m) x =
      valueObj (diagonalNerve hφ m) (x, w i) := fun i m x =>
    (congrArg (valueObj · x) (hN i m)).trans
      (congrArg (fun z => valueObj (diagonalNerve hφ m) (x, z))
      (show (SSet.const (w i) : classifyingDiagonal (A.obj m) ⟶ Δ[1]).app (op ⦋0⦌) x = w i by
        simp [SSet.const]))
  have hH : ∀ i m {x y} (e : Edge x y),
      HEq (valueHom (theoryNerve ((symmMonoidalFun A _).core.δ i ψ) m) e)
        (valueHom (diagonalNerve hφ m) (prodEdge e (Edge.id (w i)))) := fun i m {x y} e => by
    refine (valueHom_heq _ _).trans (HEq.trans ?_ (valueHom_heq _ _).symm)
    rw [hN]
    rfl
  refine ⟨fun m x => eqToHom (hO 1 m x) ≫
    valueHom (diagonalNerve hφ m) (prodEdge (Edge.id x) u) ≫ eqToHom (hO 0 m x).symm,
    fun m {x y} e => ?_⟩
  have hn := (valueHom_comp (diagonalNerve hφ m) (prodCompStruct (Edge.CompStruct.compId e)
    (Edge.CompStruct.idComp u))).trans (valueHom_comp (diagonalNerve hφ m)
      (prodCompStruct (Edge.CompStruct.idComp e) (Edge.CompStruct.compId u))).symm
  rw [eq_conj_of_heq (hO 1 m x) (hO 1 m y) (hH 1 m e),
    eq_conj_of_heq (hO 0 m x) (hO 0 m y) (hH 0 m e)]
  simp [reassoc_of% hn]

/-- Theories in one component give maps of diagonals with natural transformations between
them. -/
theorem exists_natIso_theoryNerve
    {Z Z' : (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).Obj}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A (constTarget n (P ⋙ nerveFunctor))).core) Z =
      SSet.π₀.mk Z') :
    ∃ θ : ∀ m x, valueObj (theoryNerve Z m) x ⟶ valueObj (theoryNerve Z' m) x,
      ∀ m {x y : (classifyingDiagonal (A.obj m)) _⦋0⦌} (e : Edge x y),
        valueHom (theoryNerve Z m) e ≫ θ m y = θ m x ≫ valueHom (theoryNerve Z' m) e := by
  replace h := (SSet.π₀.mk_eq_mk_iff _ _).1 h
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    obtain ⟨ψ, rfl, rfl⟩ := e
    exact exists_natTrans_of_simplex ψ
  | refl a => exact ⟨fun m x => 𝟙 _, fun m _ _ e => by simp⟩
  | symm a b _ ih =>
    obtain ⟨θ, hθ⟩ := ih
    refine ⟨fun m x => inv (θ m x), fun m x y e => ?_⟩
    rw [IsIso.comp_inv_eq, Category.assoc, hθ, IsIso.inv_hom_id_assoc]
  | trans a b c _ _ ih ih' =>
    obtain ⟨θ, hθ⟩ := ih
    obtain ⟨θ', hθ'⟩ := ih'
    refine ⟨fun m x => θ m x ≫ θ' m x, fun m x y e => ?_⟩
    rw [← Category.assoc, hθ, Category.assoc, hθ', Category.assoc]

end CobordismGeneral
