import Canon.CobordismLurie.SimplexSpace
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingPi
import Canon.Lemmas.HigherCat.SegalAssoc

/-!
# Spines of simplices over given objects

For an (n+1)-fold Segal space the spaces of simplices over given objects are n-fold Segal spaces,
and the map from such a space to the product of the spaces of arrows along its spine is a weak
homotopy equivalence in every level.

## Main results

* `CobordismLurie.isNFoldSegal_simplexSpace`
* `CobordismLurie.isWeakEquivalence_spine`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat

namespace CobordismLurie

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Powers of an n-fold Segal space are n-fold Segal spaces. -/
theorem isNFoldSegal_tuplePow {M : NUpleSimplicialSpace.{u} n} (h : IsNFoldSegal M) :
    ∀ N : ℕ, IsNFoldSegal (tuplePow M N)
  | 0 => h
  | N + 1 => isNFoldSegal_tensor h (isNFoldSegal_tuplePow h N)

/-- The levels of powers of a diagram of Kan complexes are Kan complexes. -/
theorem kanComplex_tuplePow {M : NUpleSimplicialSpace.{u} n}
    (h : ∀ K, SSet.KanComplex (M.obj K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ∀ N : ℕ, SSet.KanComplex ((tuplePow M N).obj K)
  | 0 => h K
  | N + 1 =>
    have := h K
    have := kanComplex_tuplePow h K N
    kanComplex_tensor (M.obj K) ((tuplePow M N).obj K)

/-- The simplices over given objects of an (n+1)-fold Segal space form an n-fold Segal space. -/
theorem isNFoldSegal_simplexSpace (hX : IsNFoldSegal X) {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    IsNFoldSegal (simplexSpace X v) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋N⦌)
    (isNFoldSegal_tuplePow (hX.curry_obj ⦋0⦌) N)
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The levels of an (n+1)-fold Segal space are Kan complexes. -/
theorem kanComplex_curry_obj (hX : IsNFoldSegal X) (a : SimplexCategory)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((X.curry.obj (op a)).obj K) :=
  hX.1.kanComplex_obj 0 _

/-- The levels of the spaces of simplices over given objects are Kan complexes. -/
theorem kanComplex_simplexSpace (hX : IsNFoldSegal X) {N : ℕ} (v : Fin (N + 1) → X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((simplexSpace X v).obj K) := by
  have := kanComplex_curry_obj hX ⦋N⦌ K
  have := kanComplex_tuplePow (kanComplex_curry_obj hX ⦋0⦌) K N
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback ((vertexTuple X N).app K) ((objTuple X v).app K)

/-- The first edge and the rest of the spine: a simplex over given objects is, up to weak
equivalence, its first edge and the face opposite its first vertex. -/
theorem isWeakEquivalence_head_tail (hX : IsNFoldSegal X) {N : ℕ}
    (v : Fin (N + 3) → X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (head : LabelledSimplex.pair (v 0) (v 1) ⟶ ⟨N + 2, v⟩)
    (hhead : head.1 = SimplexCategory.mkOfLe 0 1 (Fin.zero_le _))
    (tail : (⟨N + 1, fun i => v i.succ⟩ : LabelledSimplex X.Obj) ⟶ ⟨N + 2, v⟩)
    (htail : tail.1 = SimplexCategory.δ 0) :
    IsWeakEquivalence
      (lift ((simplexMap X head).app K) ((simplexMap X tail).app K)) := by
  let S : SimplicialObject SSet.{u} := X.curry ⋙ (evaluation _ _).obj K
  have hS : IsSegalSpace S := hX.1.isSegalSpace_curry_comp_evaluation K.unop
  have sq : ∀ (L : ℕ) (hL : 1 + (N + 1) = L), IsHomotopyPullback
      (S.map (SimplexCategory.subinterval (n := L) 0 1 (by omega)).op)
      (S.map (SimplexCategory.subinterval (n := L) 1 (N + 1) (by omega)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋N + 1⦌ 0).op) := by
    rintro L rfl
    exact hS.2 1 (N + 1)
  have hsq := sq (N + 2) (by omega)
  have e₁ : SimplexCategory.subinterval (n := N + 2) 0 1 (by omega) = head.1 := by
    rw [hhead]
    ext i
    fin_cases i <;> rfl
  have e₂ : SimplexCategory.subinterval (n := N + 2) 1 (N + 1) (by omega) = tail.1 := by
    rw [htail]
    ext i
    show (i : ℕ) + 1 = ((Fin.succAbove 0 i : Fin (N + 3)) : ℕ)
    rw [Fin.succAbove_zero_apply, Fin.val_succ]
  rw [e₁, e₂] at hsq
  let W := (X.curry _⦋N + 2⦌).obj K
  have : SSet.KanComplex W := kanComplex_curry_obj hX _ K
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kanComplex_curry_obj hX _ K
  have : SSet.KanComplex ((X.curry _⦋N + 1⦌).obj K) := kanComplex_curry_obj hX _ K
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kanComplex_curry_obj hX _ K
  have : SSet.KanComplex ((tuplePow (X.curry _⦋0⦌) N).obj K) :=
    kanComplex_tuplePow (kanComplex_curry_obj hX ⦋0⦌) K N
  have : SSet.KanComplex (S _⦋1⦌) := hS.1 1
  have : SSet.KanComplex (S _⦋N + 1⦌) := hS.1 _
  have : SSet.KanComplex (S _⦋0⦌) := hS.1 0
  have : SSet.KanComplex (S.obj (op ⦋(⟨N + 2, v⟩ : LabelledSimplex X.Obj).len⦌)) := hS.1 _
  have hlift := hsq.isWeakEquivalence_lift
  have f₁ : (vertexTuple X 1).app K ≫ snd _ _ =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op :=
    congrArg (fun t : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ => t.app K)
      (lift_snd (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op))
  have f₂ : (vertexTuple X (N + 1)).app K ≫ fst _ _ =
      S.map (SimplexCategory.const ⦋0⦌ ⦋N + 1⦌ 0).op :=
    congrArg (fun t : X.curry _⦋N + 1⦌ ⟶ X.curry _⦋0⦌ => t.app K)
      (lift_fst (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋N + 1⦌ 0).op)
        (tupleLift fun i : Fin (N + 1) =>
          X.curry.map (SimplexCategory.const ⦋0⦌ ⦋N + 1⦌ i.succ).op))
  have key : ∀ {f g} (hf : (vertexTuple X 1).app K ≫ snd _ _ = f)
      (hg : (vertexTuple X (N + 1)).app K ≫ fst _ _ = g)
      {w : S.map head.1.op ≫ f = S.map tail.1.op ≫ g},
      IsWeakEquivalence (hoPullback.lift w) →
      IsWeakEquivalence
        (lift ((simplexMap X head).app K) ((simplexMap X tail).app K)) := by
    intro f g hf hg w hw
    subst hf hg
    have hv₀ : head.1.toOrderHom 0 = 0 := by rw [hhead]; rfl
    have hv₁ : head.1.toOrderHom 1 = 1 := by rw [hhead]; rfl
    have hv₂ : ∀ i, tail.1.toOrderHom i = i.succ := fun i => by
      rw [htail]
      exact Fin.succAbove_zero_apply i
    have p₁ : (tupleLift fun i => tuplePr (X.curry _⦋0⦌) (head.1.toOrderHom i)) =
        lift (fst (X.curry _⦋0⦌) (X.curry _⦋0⦌ ⊗ tuplePow (X.curry _⦋0⦌) N))
          (snd _ _ ≫ fst _ _) := by
      refine tuple_hom_ext (N := 1) fun i => ?_
      rw [tupleLift_pr]
      fin_cases i
      · exact (congrArg (tuplePr (N := N + 2) _) hv₀).trans (lift_fst _ _).symm
      · refine (congrArg (tuplePr (N := N + 2) _) hv₁).trans ?_
        show snd _ _ ≫ fst _ _ = lift _ _ ≫ snd _ _ ≫ 𝟙 _
        rw [Category.comp_id, lift_snd]
    have p₂ : (tupleLift fun i => tuplePr (X.curry _⦋0⦌) (tail.1.toOrderHom i)) =
        snd (X.curry _⦋0⦌) (tuplePow (X.curry _⦋0⦌) (N + 1)) := by
      refine tuple_hom_ext fun i => ?_
      rw [tupleLift_pr, hv₂ i]
      rfl
    have q₁ := (congrArg (fun t => (vertexTuple X (N + 2)).app K ≫ t.app K) p₁.symm).trans
        (congrArg (fun t => t.app K) (vertexTuple_comp X head.1))
    have q₂ := (congrArg (fun t => (vertexTuple X (N + 2)).app K ≫ t.app K) p₂.symm).trans
        (congrArg (fun t => t.app K) (vertexTuple_comp X tail.1))
    have r₁ := (congrArg (fun t => (objTuple X v).app K ≫ t.app K) p₁.symm).trans
        (congrArg (fun t => t.app K) (objTuple_comp X head))
    have r₂ := (congrArg (fun t => (objTuple X v).app K ≫ t.app K) p₂.symm).trans
        (congrArg (fun t => t.app K) (objTuple_comp X tail))
    have h := isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift
      (A := (X.curry _⦋0⦌).obj K) (M := (X.curry _⦋0⦌).obj K)
      (C := (tuplePow (X.curry _⦋0⦌) N).obj K)
      (e₁ := (vertexTuple X 1).app K) (e₂ := (vertexTuple X (N + 1)).app K)
      (d₁ := S.map head.1.op) (d₂ := S.map tail.1.op) (v := (vertexTuple X (N + 2)).app K)
      hw q₁ q₂ (b := (objTuple X v).app K) (b₁ := (objTuple X ![v 0, v 1]).app K)
      (b₂ := (objTuple X fun i => v i.succ).app K) r₁ r₂
    have E₁ := hoPullback.map_congr (α := (X.curry.map head.1.op).app K) (β := 𝟙 _)
      (congrArg (fun t => t.app K) (vertexTuple_comp X head.1))
      (congrArg (fun t => t.app K) (objTuple_comp X head)) rfl rfl
      (congrArg (fun t => t.app K) p₁)
    have E₂ := hoPullback.map_congr (α := (X.curry.map tail.1.op).app K) (β := 𝟙 _)
      (congrArg (fun t => t.app K) (vertexTuple_comp X tail.1))
      (congrArg (fun t => t.app K) (objTuple_comp X tail)) rfl rfl
      (congrArg (fun t => t.app K) p₂)
    exact (congrArg₂ (fun a b => IsWeakEquivalence (lift a b)) E₁ E₂).mpr h
  exact key f₁ f₂ hlift

/-- Adding a first factor to a finite product of Kan complexes keeps weak homotopy equivalences
into it. -/
theorem isWeakEquivalence_pi_lift_cons {Z Z' : SSet.{u}} {m : ℕ} {F : Fin (m + 1) → SSet.{u}}
    (h₀ : Z ⟶ F 0) (p : Z ⟶ Z') (q : ∀ i : Fin m, Z' ⟶ F i.succ) (f : ∀ i, Z ⟶ F i)
    (hf₀ : f 0 = h₀) (hf : ∀ i, f i.succ = p ≫ q i) [SSet.KanComplex Z']
    [∀ i, SSet.KanComplex (F i)] (hp : IsWeakEquivalence (lift h₀ p))
    (hq : IsWeakEquivalence (Pi.lift q)) : IsWeakEquivalence (Pi.lift f) := by
  have := kanComplex_pi fun i : Fin m => F i.succ
  let split : (∏ᶜ F) ⟶ F 0 ⊗ ∏ᶜ fun i : Fin m => F i.succ :=
    lift (Pi.π F 0) (Pi.lift fun i => Pi.π F i.succ)
  let glue : (F 0 ⊗ ∏ᶜ fun i : Fin m => F i.succ) ⟶ ∏ᶜ F :=
    Pi.lift (Fin.cases (fst _ _) fun i => snd _ _ ≫ Pi.π (fun i : Fin m => F i.succ) i)
  have : IsIso glue := ⟨split, by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [split, glue]
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [split, glue], by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, glue]⟩
  have e : Pi.lift f = lift h₀ p ≫ (𝟙 (F 0) ⊗ₘ Pi.lift q) ≫ glue := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [glue, hf₀]
    · simp [glue, hf j]
  rw [e]
  exact hp.comp ((isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_id _) hq).comp
    (isWeakEquivalence_of_isIso glue))

/-- The spine of simplices over given objects is a weak homotopy equivalence in every level. -/
theorem isWeakEquivalence_spine (hX : IsNFoldSegal X) :
    ∀ (N : ℕ) (v : Fin (N + 1) → X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun i : Fin N =>
        (simplexMap X ((⟨N, v⟩ : LabelledSimplex X.Obj).spineEdge i)).app K) := by
  intro N
  induction N with
  | zero =>
    intro v K
    have := kanComplex_curry_obj hX ⦋0⦌ K
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
    have hid : (vertexTuple X 0).app K = 𝟙 _ := by
      show (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app K = _
      rw [SimplexCategory.const_eq_id, op_id, X.curry.map_id]
      rfl
    have hs : IsWeakEquivalence (hoPullback.snd ((vertexTuple X 0).app K)
        ((objTuple X v).app K)) :=
      isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
        (by rw [hid]; exact isWeakEquivalence_id _) _
    rw [show (Pi.lift fun i : Fin 0 =>
        (simplexMap X ((⟨0, v⟩ : LabelledSimplex X.Obj).spineEdge i)).app K) =
      hoPullback.snd ((vertexTuple X 0).app K) ((objTuple X v).app K) ≫
        Pi.lift (fun i : Fin 0 => i.elim0) from Limits.Pi.hom_ext _ _ fun i => i.elim0]
    exact hs.comp (isWeakEquivalence_pi_lift_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      (fun i : Fin 0 => i.elim0) _)
  | succ N ih =>
    intro v K
    rcases N with _ | N
    · have := kanComplex_simplexSpace hX v K
      have h1 : ∀ i : Fin 1, IsIso
          ((simplexMap X ((⟨1, v⟩ : LabelledSimplex X.Obj).spineEdge i)).app K) := fun i => by
        obtain rfl := Subsingleton.elim i 0
        let back : (⟨1, v⟩ : LabelledSimplex X.Obj) ⟶ LabelledSimplex.pair (v 0) (v 1) :=
          ⟨𝟙 _, fun j => match j with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl⟩
        have hb₁ : back ≫ (⟨1, v⟩ : LabelledSimplex X.Obj).spineEdge 0 = 𝟙 _ :=
          LabelledSimplex.ext_pos fun j => match j with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
        have hb₂ : (⟨1, v⟩ : LabelledSimplex X.Obj).spineEdge 0 ≫ back = 𝟙 _ :=
          LabelledSimplex.ext_pos fun j => match j with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => rfl
        refine ⟨(simplexMap X back).app K, ?_, ?_⟩
        · rw [← NatTrans.comp_app, ← simplexMap_comp, hb₁, simplexMap_id]
          rfl
        · rw [← NatTrans.comp_app, ← simplexMap_comp, hb₂, simplexMap_id]
          rfl
      have e : (Pi.lift fun i : Fin 1 =>
          (simplexMap X ((⟨1, v⟩ : LabelledSimplex X.Obj).spineEdge i)).app K) ≫ Pi.π _ 0 =
          (simplexMap X ((⟨1, v⟩ : LabelledSimplex X.Obj).spineEdge 0)).app K := Pi.lift_π _ _
      have := h1 0
      have : IsIso (Pi.π (fun i : Fin 1 => (simplexSpace X (LabelledSimplex.pair (v i.castSucc)
          (v i.succ)).vert).obj K) 0) :=
        ⟨Pi.lift fun i => eqToHom (by rw [Subsingleton.elim i 0]),
          Limits.Pi.hom_ext _ _ fun i => by
            obtain rfl := Subsingleton.elim i 0
            simp, by simp⟩
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
        (Pi.π (fun i : Fin 1 => (simplexSpace X (LabelledSimplex.pair (v i.castSucc)
          (v i.succ)).vert).obj K) 0)) ?_
      rw [e]
      exact isWeakEquivalence_of_isIso _
    · let head : LabelledSimplex.pair (v 0) (v 1) ⟶ ⟨N + 2, v⟩ :=
        (⟨N + 2, v⟩ : LabelledSimplex X.Obj).edge 0 1 (Fin.zero_le _) rfl rfl
      let tail : (⟨N + 1, fun i => v i.succ⟩ : LabelledSimplex X.Obj) ⟶ ⟨N + 2, v⟩ :=
        ⟨SimplexCategory.δ 0, fun i => congrArg v (Fin.succAbove_zero_apply i)⟩
      have := kanComplex_simplexSpace hX (fun i => v i.succ) K
      have : ∀ i : Fin (N + 2), SSet.KanComplex ((simplexSpace X
          (LabelledSimplex.pair (v i.castSucc) (v i.succ)).vert).obj K) := fun i =>
        kanComplex_simplexSpace hX _ K
      let f : ∀ i : Fin (N + 2), (simplexSpace X v).obj K ⟶ (simplexSpace X
          (LabelledSimplex.pair (v i.castSucc) (v i.succ)).vert).obj K := fun i =>
        (simplexMap X ((⟨N + 2, v⟩ : LabelledSimplex X.Obj).spineEdge i)).app K
      let q : ∀ i : Fin (N + 1), (simplexSpace X fun j => v j.succ).obj K ⟶ (simplexSpace X
          (LabelledSimplex.pair (v i.succ.castSucc) (v i.succ.succ)).vert).obj K := fun i =>
        (simplexMap X
          ((⟨N + 1, fun i => v i.succ⟩ : LabelledSimplex X.Obj).spineEdge i)).app K
      have h0 : f 0 = (simplexMap X head).app K := rfl
      have hs : ∀ i : Fin (N + 1), f i.succ = (simplexMap X tail).app K ≫ q i := fun i => by
        have hc : ((⟨N + 1, fun i => v i.succ⟩ : LabelledSimplex X.Obj).spineEdge i ≫ tail :
            LabelledSimplex.pair (v i.succ.castSucc) (v i.succ.succ) ⟶ ⟨N + 2, v⟩) =
            (⟨N + 2, v⟩ : LabelledSimplex X.Obj).spineEdge i.succ :=
          LabelledSimplex.ext_pos fun j => match j with
            | ⟨0, _⟩ => Fin.succAbove_zero_apply _
            | ⟨1, _⟩ => Fin.succAbove_zero_apply _
        show (simplexMap X _).app K = _
        rw [← hc, simplexMap_comp]
        rfl
      exact isWeakEquivalence_pi_lift_cons _ ((simplexMap X tail).app K) q f h0 hs
        (isWeakEquivalence_head_tail hX v K head rfl tail rfl) (ih (fun i => v i.succ) K)

end CobordismLurie
