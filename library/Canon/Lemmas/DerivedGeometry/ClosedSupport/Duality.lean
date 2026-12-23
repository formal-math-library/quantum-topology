import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.BaseChange
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Transpose

/-!
# Dual pairs of semifree modules along a map of dg algebras

Maps out of a semifree module are values on its generators compatible with the differentials.  A
matrix `a` from the generators of a module `x` over `A` to those of a module `D` over `R` turns
values on the generators of `D` in a module `N` over `S` into values on the generators of `x` in
`N ⊗ C`, for a square `R → S`, `A → C`.  Such operations compose, and for an odd cell the matrix
`i ↦ P i + e Q i` gives a bijection.

* `DerivedGeometry.SemifreeModule.IsValues`: values compatible with the differentials.
* `DerivedGeometry.SemifreeModule.dualValues`: the operation of a matrix.
* `DerivedGeometry.SemifreeModule.IsDualOver`: the operation is a bijection for every `N`.
* `DerivedGeometry.SemifreeModule.IsDualOver.comp`: composition.
* `DerivedGeometry.IsOddCell.isDualOver`: odd cells.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace SemifreeModule

variable {R A S C B B' : DGAlgCat.{u} k}

/-- Values on generators of degrees `deg` with differentials `δ` that give a map into the module
on generators of degrees `degN` with differentials `δN`. -/
def IsValues {ι σ : Type u} (deg : ι → ℤ) (δ : ι → ι →₀ S.carrier) (degN : σ → ℤ)
    (δN : σ → σ →₀ S.carrier) (v : ι → σ →₀ S.carrier) : Prop :=
  ∀ i, (∀ j, v i j ∈ S.deg (deg i - degN j)) ∧
    extendD S δN (v i) = Finsupp.linearCombination S.carrier v (δ i)

/-- The values of a map out of a semifree module. -/
theorem isValues_hom (M N : SemifreeModule S) (g : M.toDGModule ⟶ N.toDGModule) :
    IsValues M.degree M.differential N.degree N.differential fun i => g.toLinearMap (M.gen i).val :=
  fun i => ⟨g.map_mem (M.gen_mem i), M.d_apply_gen g i⟩

/-- The operation of the matrix `a` on values, over a square with sides `φ'` and `χ`. -/
noncomputable def dualValues {ι κ σ : Type u} (a : ι → κ →₀ A.carrier) (φ' : S ⟶ C) (χ : A ⟶ C)
    (u : κ → σ →₀ S.carrier) (i : ι) : σ →₀ C.carrier :=
  Finsupp.linearCombination C.carrier (fun s => (u s).mapRange φ'.toAlgHom (map_zero _))
    ((a i).mapRange χ.toAlgHom (map_zero _))

/-- The matrix `a` gives for every `N` a bijection of values over the square of `ψ`, `φ'`, `χ`. -/
def IsDualOver (x : SemifreeModule A) (D : SemifreeModule R) (a : x.basis → D.basis →₀ A.carrier)
    (ψ : R ⟶ S) (φ' : S ⟶ C) (χ : A ⟶ C) : Prop :=
  ∀ N : SemifreeModule S, Set.BijOn (fun u => dualValues a φ' χ u)
    {u | IsValues D.degree (fun s => (D.differential s).mapRange ψ.toAlgHom (map_zero _))
      N.degree N.differential u}
    {w | IsValues x.degree (fun i => (x.differential i).mapRange χ.toAlgHom (map_zero _))
      N.degree (fun j => (N.differential j).mapRange φ'.toAlgHom (map_zero _)) w}

theorem mapRange_linearCombination {ι σ : Type u} (φ : A ⟶ B) (w : ι → σ →₀ A.carrier)
    (z : ι →₀ A.carrier) :
    (Finsupp.linearCombination A.carrier w z).mapRange φ.toAlgHom (map_zero _) =
      Finsupp.linearCombination B.carrier (fun i => (w i).mapRange φ.toAlgHom (map_zero _))
        (z.mapRange φ.toAlgHom (map_zero _)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add (map_add φ.toAlgHom), hx, hy,
      Finsupp.mapRange_add (map_add φ.toAlgHom), map_add]
  | single i c =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact Finsupp.ext fun j => map_mul φ.toAlgHom c (w i j)

theorem mapRange_mapRange {σ : Type u} (φ : A ⟶ B) (φ' : B ⟶ C) (x : σ →₀ A.carrier) :
    (x.mapRange φ.toAlgHom (map_zero _)).mapRange φ'.toAlgHom (map_zero _) =
      x.mapRange (φ ≫ φ').toAlgHom (map_zero _) :=
  Finsupp.ext fun _ => rfl

/-- The matrix of a composite. -/
noncomputable def compMatrix {ι κ μ : Type u} (φ : B ⟶ A) (a : ι → κ →₀ A.carrier)
    (b : κ → μ →₀ B.carrier) (i : ι) : μ →₀ A.carrier :=
  Finsupp.linearCombination A.carrier (fun s => (b s).mapRange φ.toAlgHom (map_zero _)) (a i)

/-- The operation of a composite matrix. -/
theorem dualValues_compMatrix {ι κ μ σ : Type u} {a : ι → κ →₀ A.carrier}
    {b : κ → μ →₀ B.carrier} {φ : B ⟶ A} {φ₁ : S ⟶ B'} {φ₂ : B' ⟶ C} {χ₁ : B ⟶ B'} {χ : A ⟶ C}
    (h : φ ≫ χ = χ₁ ≫ φ₂) (u : μ → σ →₀ S.carrier) :
    dualValues (compMatrix φ a b) (φ₁ ≫ φ₂) χ u =
      dualValues a φ₂ χ (dualValues b φ₁ χ₁ u) := by
  funext i
  have hb (s : κ) : (dualValues b φ₁ χ₁ u s).mapRange φ₂.toAlgHom (map_zero _) =
      Finsupp.linearCombination C.carrier
        (fun t => (u t).mapRange (φ₁ ≫ φ₂).toAlgHom (map_zero _))
        (((b s).mapRange φ.toAlgHom (map_zero _)).mapRange χ.toAlgHom (map_zero _)) := by
    rw [mapRange_mapRange φ χ, h, ← mapRange_mapRange χ₁ φ₂, dualValues, mapRange_linearCombination]
    simp only [mapRange_mapRange]
  show Finsupp.linearCombination C.carrier (fun t => (u t).mapRange (φ₁ ≫ φ₂).toAlgHom (map_zero _))
      ((Finsupp.linearCombination A.carrier (fun s => (b s).mapRange φ.toAlgHom (map_zero _))
        (a i)).mapRange χ.toAlgHom (map_zero _)) =
    Finsupp.linearCombination C.carrier
      (fun s => (dualValues b φ₁ χ₁ u s).mapRange φ₂.toAlgHom (map_zero _))
      ((a i).mapRange χ.toAlgHom (map_zero _))
  rw [mapRange_linearCombination, funext hb, Finsupp.linearCombination_linearCombination]

/-- **Dual pairs compose.** -/
theorem IsDualOver.comp {x : SemifreeModule A} {M : SemifreeModule B} {D : SemifreeModule R}
    {a : x.basis → M.basis →₀ A.carrier} {b : M.basis → D.basis →₀ B.carrier} {φ : B ⟶ A}
    {ψ : R ⟶ S} {φ₁ : S ⟶ B'} {χ₁ : B ⟶ B'} {φ₂ : B' ⟶ C} {χ : A ⟶ C}
    (h : φ ≫ χ = χ₁ ≫ φ₂) (hb : IsDualOver M D b ψ φ₁ χ₁) (ha : IsDualOver x M a χ₁ φ₂ χ) :
    IsDualOver x D (compMatrix φ a b) ψ (φ₁ ≫ φ₂) χ := fun N => by
  let δN : N.basis → N.basis →₀ B'.carrier :=
    fun j => (N.differential j).mapRange φ₁.toAlgHom (map_zero _)
  have e : (fun j => (δN j).mapRange φ₂.toAlgHom (map_zero _)) =
      fun j => (N.differential j).mapRange (φ₁ ≫ φ₂).toAlgHom (map_zero _) :=
    funext fun j => mapRange_mapRange φ₁ φ₂ (N.differential j)
  have h₂ : Set.BijOn (fun u => dualValues a φ₂ χ u)
      {u | IsValues M.degree (fun s => (M.differential s).mapRange χ₁.toAlgHom (map_zero _))
        N.degree δN u}
      {w | IsValues x.degree (fun i => (x.differential i).mapRange χ.toAlgHom (map_zero _))
        N.degree (fun j => (δN j).mapRange φ₂.toAlgHom (map_zero _)) w} :=
    ha (N.baseChange φ₁)
  rw [e] at h₂
  exact (Set.BijOn.comp h₂ (hb N)).congr fun u _ => (dualValues_compMatrix h u).symm

/-- The identity matrix is dual over the identity. -/
theorem isDualOver_id (x : SemifreeModule A) (ψ : A ⟶ S) :
    IsDualOver x x (fun i => Finsupp.single i 1) ψ (𝟙 S) ψ := fun N => by
  have h : ∀ u : x.basis → N.basis →₀ S.carrier,
      dualValues (fun i => Finsupp.single i (1 : A.carrier)) (𝟙 S) ψ u = u := fun u => by
    funext i
    rw [dualValues, Finsupp.mapRange_single, map_one, Finsupp.linearCombination_single, one_smul]
    exact Finsupp.ext fun _ => rfl
  have hid : ∀ j, (N.differential j).mapRange (𝟙 S : S ⟶ S).toAlgHom (map_zero _) = N.differential j :=
    fun j => Finsupp.ext fun _ => rfl
  simp only [hid]
  exact (Set.bijOn_id _).congr fun u _ => (h u).symm

end SemifreeModule

namespace IsOddCell

open SemifreeModule

variable {R A S C : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier} {e : A.carrier}
  {φ' : S ⟶ C} {f' : S.carrier} {e' : C.carrier} (h : IsOddCell φ f e)
  (h' : IsOddCell φ' f' e') {ψ : R ⟶ S} {χ : A ⟶ C}

variable (e) in
/-- The matrix `i ↦ P i + e Q i`. -/
noncomputable def unitMatrix (ι : Type u) (i : ι) : ι ⊕ ι →₀ A.carrier :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) e

theorem dualValues_unitMatrix (he : χ.toAlgHom e = e') {ι σ : Type u}
    (u : ι ⊕ ι → σ →₀ S.carrier) :
    dualValues (unitMatrix e ι) φ' χ u =
      fun i => combine (φ := φ') (e := e') (u (Sum.inl i)) (u (Sum.inr i)) := by
  funext i
  rw [dualValues, unitMatrix, Finsupp.mapRange_add (map_add χ.toAlgHom), map_add,
    Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, map_one, one_smul, he]
  rfl

include h' in
/-- **An odd cell gives dual pairs.** -/
theorem isDualOver (hsq : φ ≫ χ = ψ ≫ φ') (he : χ.toAlgHom e = e') (x : SemifreeModule A) :
    IsDualOver x (h.restriction x) (unitMatrix e x.basis) ψ φ' χ := fun N => by
  let δ : x.basis → x.basis →₀ C.carrier :=
    fun i => (x.differential i).mapRange χ.toAlgHom (map_zero _)
  have hδ (s : x.basis ⊕ x.basis) : h'.restrictionD δ s =
      (h.restrictionD x.differential s).mapRange ψ.toAlgHom (map_zero _) :=
    h.restrictionD_baseChange h' hsq he x.differential s
  refine Set.BijOn.congr (f₁ := fun (u : x.basis ⊕ x.basis → N.basis →₀ S.carrier) i =>
    combine (φ := φ') (e := e') (u (Sum.inl i)) (u (Sum.inr i))) ?_
      fun u _ => (dualValues_unitMatrix he u).symm
  refine ⟨fun u hu i => ⟨h'.combine_mem N.degree (hu (Sum.inl i)).1 (hu (Sum.inr i)).1, ?_⟩,
    fun u _ u' _ he' => funext fun s => ?_, fun w hw => ?_⟩
  · exact h'.extendD_combine δ N.differential u
      (fun s => (hu s).2.trans (congrArg (Finsupp.linearCombination S.carrier u) (hδ s).symm)) i
  · rcases s with i | i
    · exact (h'.fstMap_combine _ _).symm.trans ((congrArg h'.fstMap (congrFun he' i)).trans
        (h'.fstMap_combine _ _))
    · exact (h'.sndMap_combine _ _).symm.trans ((congrArg h'.sndMap (congrFun he' i)).trans
        (h'.sndMap_combine _ _))
  · refine ⟨Sum.elim (fun i => h'.fstMap (w i)) (fun i => h'.sndMap (w i)), fun s => ⟨?_, ?_⟩,
      funext fun i => h'.finsupp_ext (h'.fstMap_combine _ _) (h'.sndMap_combine _ _)⟩
    · rcases s with i | i
      · exact fun j => h'.fst_mem ((hw i).1 j)
      · intro j
        show h'.snd _ ∈ S.deg (x.degree i - 1 - N.degree j)
        rw [sub_right_comm]
        exact h'.snd_mem ((hw i).1 j)
    · exact (h'.extendD_parts δ N.differential w (fun i => (hw i).2) s).trans
        (congrArg (Finsupp.linearCombination S.carrier _) (hδ s))

end IsOddCell

end DerivedGeometry
