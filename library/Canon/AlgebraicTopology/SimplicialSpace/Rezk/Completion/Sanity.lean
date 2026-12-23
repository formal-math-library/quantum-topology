import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Completion
import Canon.AlgebraicTopology.Quasicategory.NGroupoid
import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed.FunctorCategory SSet CategoryTheory.SimplicialObject

namespace RezkCompletionSanity

/-- The empty simplicial space. -/
abbrev emptySpace : SimplicialObject SSet.{0} :=
  (Functor.const _).obj ((Functor.const _).obj PEmpty)

/-- The one-point simplicial space. -/
abbrev pointSpace : SimplicialObject SSet.{0} :=
  (Functor.const _).obj ((Functor.const _).obj PUnit)

/-- The two-point simplicial space, constant in both directions. -/
abbrev boolSpace : SimplicialObject SSet.{0} :=
  (Functor.const _).obj ((Functor.const _).obj (ULift Bool))

/-- The constant map `∗ ⟶ {true, false}` at `true`. -/
def toTrue : pointSpace ⟶ boolSpace :=
  (Functor.const _).map ((Functor.const _).map (TypeCat.ofHom fun _ => ULift.up true))

/-- The unique map `{true, false} ⟶ ∗`. -/
def boolToPoint : boolSpace ⟶ pointSpace :=
  (Functor.const _).map ((Functor.const _).map (TypeCat.ofHom fun _ => PUnit.unit))

/-- The two-letter word `ab` in the nerve of `I[1]`. -/
def word (a b : Fin 2) : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋1⦌ :=
  Codiscrete.equivFun.symm ![ULift.up a, ULift.up b]

theorem isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) :=
  fun _ _ => ⟨fun g => ⟨g, by simpa using Relation.EqvGen.refl g⟩, fun _ _ h => by simpa using h⟩

/-- The points of `E_1` are the four words `xx, xy, yx, yy` (`F(1)_1` has three).
Catalogue: ht-not-e-m-discnerve-i-m. -/
theorem card_codiscreteSpace_one_points :
    Nat.card (((codiscreteSpace.{0}.obj ⦋1⦌).obj (op ⦋1⦌)) _⦋0⦌) = 4 := by
  have e : ((codiscreteSpace.{0}.obj ⦋1⦌).obj (op ⦋1⦌)) _⦋0⦌ ≃ (Fin 2 → ULift.{0} (Fin 2)) :=
    Codiscrete.equivFun
  rw [Nat.card_congr e]
  simp

/-- `E(0)` is a point: its space of objects has exactly one point.
Catalogue: ht-not-e-m-discnerve-i-m. -/
theorem card_codiscreteSpace_zero_points :
    Nat.card (((codiscreteSpace.{0}.obj ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) = 1 := by
  have e : ((codiscreteSpace.{0}.obj ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌ ≃ (Fin 1 → ULift.{0} (Fin 1)) :=
    Codiscrete.equivFun
  rw [Nat.card_congr e]
  simp

/-- `E(1) ≈ F(1)`: the word `yx` is not in `E(1)`.
Catalogue: ht-con-filtration-e-k-of-e-discnerve-i-1. -/
theorem word_one_zero_not_mem_isoFiltration_one :
    word 1 0 ∉ (isoFiltration.{0} 1).obj (op ⦋1⦌) := by
  rw [isoFiltration, Subcomplex.mem_ofSimplex_obj_iff]
  rintro ⟨g, hg⟩
  have h0 : (g.toOrderHom 0).val % 2 = 1 :=
    congrArg (fun s => (Codiscrete.equivFun s 0).down.val) hg
  have h1 : (g.toOrderHom 1).val % 2 = 0 :=
    congrArg (fun s => (Codiscrete.equivFun s 1).down.val) hg
  have hm : (g.toOrderHom 0).val ≤ (g.toOrderHom 1).val := g.toOrderHom.monotone (by decide)
  have : (g.toOrderHom 1).val < 2 := (g.toOrderHom 1).isLt
  omega

/-- The word `yx` is in `E(2)`: it is the face `d₀(xyx)`.
Catalogue: ht-con-filtration-e-k-of-e-discnerve-i-1. -/
theorem word_one_zero_mem_isoFiltration_two : word 1 0 ∈ (isoFiltration.{0} 2).obj (op ⦋1⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨SimplexCategory.δ 0, Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl)⟩

/-- The isomorphism `E = discnerve I[1] ≅ coherentIso` of codiscrete nerves induced by
`Fin 2 ≃ ULift Bool`, `0 = x ↦ false`. -/
noncomputable def eIso : codiscreteSimplex.{u}.obj ⦋1⦌ ⟶ coherentIso.{u} :=
  nerveMap (Codiscrete.functorOfFun fun i => ULift.up (decide (i.down.val = 1)))

/-- The inverse of `eIso`. -/
noncomputable def eIsoInv : coherentIso.{u} ⟶ codiscreteSimplex.{u}.obj ⦋1⦌ :=
  nerveMap (Codiscrete.functorOfFun fun b => ULift.up (if b.down then (1 : Fin 2) else 0))

theorem eIso_eIsoInv : eIso.{u} ≫ eIsoInv = 𝟙 _ := by
  ext n x
  apply Codiscrete.equivFun.injective
  funext j
  change ULift.up (if decide ((Codiscrete.equivFun x j).down.val = 1) then (1 : Fin 2) else 0) =
    Codiscrete.equivFun x j
  obtain ⟨⟨a, ha⟩⟩ := Codiscrete.equivFun x j
  rcases a with _ | _ | a
  · rfl
  · rfl
  · exact absurd ha (by simp)

theorem eIsoInv_eIso : eIsoInv.{u} ≫ eIso = 𝟙 _ := by
  ext n x j
  change decide ((if (Codiscrete.equivFun x j).down then (1 : Fin 2) else 0).val = 1) =
    (Codiscrete.equivFun x j).down
  cases (Codiscrete.equivFun x j).down <;> rfl

/-- Agreement: across `eIso`, `E(k)` is `NGroupoid`'s `coherentIso.ePlus k` (Riehl–Verity's
`E⁺ₖ ⊂ 𝕀`).
Catalogue: ht-con-filtration-e-k-of-e-discnerve-i-1. -/
theorem isoFiltration_eq_ePlus (k : ℕ) :
    (isoFiltration.{u} k).image eIso = coherentIso.ePlus k := by
  rw [isoFiltration, Subcomplex.image_ofSimplex, coherentIso.ePlus]
  congr 1
  apply Codiscrete.equivFun.injective
  funext j
  apply ULift.ext
  change decide (j.val % 2 = 1) = (false ^^ (j.val % 2 == 1))
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> rw [h] <;> rfl

/-- `σ_2 : F(2) ⟶ E` sends the top simplex `ι` to the alternating word `xyx`.
Catalogue: ht-con-the-subobject-h-k-f-k. -/
theorem alternatingMap_two_top :
    Codiscrete.equivFun (((alternatingMap.{0} 2).app (op ⦋2⦌)).app (op ⦋0⦌)
      (by exact SSet.yonedaEquiv (X := Δ[2]) (n := ⦋2⦌) (𝟙 _))) =
      ![ULift.up 0, ULift.up 1, ULift.up 0] :=
  funext fun i => by fin_cases i <;> rfl

theorem not_face_le_sSup {n : ℕ} (S : Finset (Fin (n + 1))) {m : ℕ} (x : (Δ[n] : SSet.{0}) _⦋m⦌)
    (hx : stdSimplex.face.{0} S = Subcomplex.ofSimplex x) :
    ¬ stdSimplex.face.{0} S ≤ sSup {A | ¬ stdSimplex.face.{0} S ≤ A} := by
  intro h
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA⟩ := (Subcomplex.ofSimplex_le_iff x _).1 (hx.symm.le.trans h)
  exact hA (hx.le.trans ((Subcomplex.ofSimplex_le_iff x A).2 hxA))

/-- Rezk's description of `H(k)`: Mathlib's horn `Λ[k, 0]` is the largest subcomplex of `Δ[k]` not
containing the face `d₀ι = {1, …, k}` (at `k = 0` both sides are `⊥`).
Catalogue: ht-con-the-subobject-h-k-f-k. -/
theorem horn_eq_sSup (k : ℕ) :
    (Λ[k, 0] : (Δ[k] : SSet.{u}).Subcomplex) = sSup {A | ¬ stdSimplex.face {0}ᶜ ≤ A} := by
  cases k with
  | zero =>
    have h0 : ({0}ᶜ : Finset (Fin 1)) = ∅ := by decide
    have hS : {A | ¬ stdSimplex.face {0}ᶜ ≤ A} = (∅ : Set (Δ[0] : SSet.{u}).Subcomplex) := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [h0, stdSimplex.face_empty]
      exact bot_le
    rw [hS, sSup_empty, eq_bot_iff]
    intro m s hs
    exact hs (Set.eq_univ_of_forall fun j => Or.inr (Fin.ext (Nat.lt_one_iff.1 j.isLt)))
  | succ k =>
    have hS : {A | ¬ stdSimplex.face {0}ᶜ ≤ A} =
        Set.Iic (Λ[k + 1, 0] : (Δ[k + 1] : SSet.{u}).Subcomplex) := by
      ext A
      exact (subcomplex_le_horn_iff A 0).symm
    rw [hS]
    exact le_antisymm (le_sSup (Set.mem_Iic.2 le_rfl)) (sSup_le fun _ h => h)

/-- `H(k + 1)` does not contain the face `d₀ι = {1, …, k + 1}`.
Catalogue: ht-con-the-subobject-h-k-f-k. -/
theorem not_face_le_rezkH (k : ℕ) :
    ¬ stdSimplex.face {0}ᶜ ≤ stdSimplex.rezkH.{0} (k + 1) :=
  (subcomplex_le_horn_iff _ 0).1 le_rfl

/-- The edges `{0, 1}` and `{0, 2}` of `Δ[2]` lie in `H(2) = Λ[2, 0]`.
Catalogue: ht-con-the-subobject-h-k-f-k. -/
theorem edges_mem_rezkH_two :
    stdSimplex.edge 2 0 1 (by decide) ∈ (stdSimplex.rezkH.{0} 2).obj (op ⦋1⦌) ∧
      stdSimplex.edge 2 0 2 (by decide) ∈ (stdSimplex.rezkH.{0} 2).obj (op ⦋1⦌) := by
  refine ⟨face_le_horn (2 : Fin 3) 0 (by decide) _ ?_, face_le_horn (1 : Fin 3) 0 (by decide) _ ?_⟩
  all_goals simp only [stdSimplex.mem_face_iff]
  all_goals decide

/-- `C(3)` does not contain the face `d₀d₀ι = {2, 3}`.
Catalogue: ht-con-the-subobject-c-k-f-k-and-the-decomposition-h-k-c-k-d-1-f-k. -/
theorem not_face_le_rezkC_three : ¬ stdSimplex.face {0, 1}ᶜ ≤ stdSimplex.rezkC.{0} 3 :=
  not_face_le_sSup _ _ (stdSimplex.face_eq_ofSimplex _ 1
    (Finset.orderIsoOfFin ({0, 1}ᶜ : Finset (Fin 4)) (by decide)))

/-- The edge `{1, 2}` of `Δ[3]` (which contains `1`) lies in `C(3)`.
Catalogue: ht-con-the-subobject-c-k-f-k-and-the-decomposition-h-k-c-k-d-1-f-k. -/
theorem edge_mem_rezkC_three :
    stdSimplex.edge 3 1 2 (by decide) ∈ (stdSimplex.rezkC.{0} 3).obj (op ⦋1⦌) := by
  refine ⟨_, ⟨stdSimplex.face {0, 1, 2}, ?_, rfl⟩, ?_⟩
  all_goals simp only [Set.mem_ofPred_eq, stdSimplex.face_le_face_iff, stdSimplex.mem_face_iff]
  all_goals decide

/-- Degenerate case: `C(1) = ⊥` (the face `{0, 1}ᶜ` is empty).
Catalogue: ht-con-the-subobject-c-k-f-k-and-the-decomposition-h-k-c-k-d-1-f-k. -/
theorem rezkC_one : stdSimplex.rezkC.{u} 1 = ⊥ := by
  have h0 : ({0, 1}ᶜ : Finset (Fin 2)) = ∅ := by decide
  have hS : {A | ¬ stdSimplex.face {0, 1}ᶜ ≤ A} = (∅ : Set (Δ[1] : SSet.{u}).Subcomplex) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rw [h0, stdSimplex.face_empty]
    exact bot_le
  rw [stdSimplex.rezkC, hS, sSup_empty]

/-- For `X` empty there is no `γ : F(1) ⟶ X`, so `Map_sS(X, W)_hoequiv` is everything.
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
theorem hoEquivFunctionComplex_empty (W : SimplicialObject SSet.{0}) :
    hoEquivFunctionComplex emptySpace W = ⊤ := by
  have : IsEmpty (representableSpace.{0}.obj ⦋1⦌ ⟶ emptySpace) :=
    ⟨fun γ => PEmpty.elim (((γ.app (op ⦋0⦌)).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌))⟩
  simp [hoEquivFunctionComplex]

theorem codiscrete_eq {n : ℕ} {s t : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋n⦌}
    (h : ∀ i, Codiscrete.equivFun s i = Codiscrete.equivFun t i) : s = t :=
  Codiscrete.equivFun.injective (funext h)

/-- Every edge of `E = discnerve I[1]` is a homotopy equivalence: `E_hoequiv = E_1`. -/
theorem hoEquivSpace_codiscrete : (codiscreteSpace.{0}.obj ⦋1⦌).hoEquivSpace = ⊤ := by
  set E := codiscreteSpace.{0}.obj ⦋1⦌
  have key : ∀ p : (E _⦋1⦌) _⦋0⦌, ∃ h : p ∈ (E.mappingSpace ((E.δ 1).app _ p)
      ((E.δ 0).app _ p)).obj (op ⦋0⦌), E.IsHomotopyEquivalence ⟨p, h⟩ := by
    intro p
    have mem : ∀ q : (E _⦋1⦌) _⦋0⦌, q ∈ (E.mappingSpace ((E.δ 1).app _ q)
        ((E.δ 0).app _ q)).obj (op ⦋0⦌) := fun q => by
      simp only [SimplicialObject.mappingSpace, Subfunctor.min_obj, Set.mem_inter_iff,
        Subcomplex.preimage_obj, Set.mem_preimage]
      exact ⟨Subcomplex.mem_ofSimplex_obj _, Subcomplex.mem_ofSimplex_obj _⟩
    let a := Codiscrete.equivFun (p : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋1⦌) 0
    let b := Codiscrete.equivFun (p : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋1⦌) 1
    let q : (E _⦋1⦌) _⦋0⦌ :=
      (Codiscrete.equivFun.symm ![b, a] : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋1⦌)
    have hq₁ : (E.δ 1).app _ q = (E.δ 0).app _ p := codiscrete_eq fun i => by fin_cases i; rfl
    have hq₀ : (E.δ 0).app _ q = (E.δ 1).app _ p := codiscrete_eq fun i => by fin_cases i; rfl
    let f : (E.mappingSpace ((E.δ 0).app _ p) ((E.δ 1).app _ p) : SSet) _⦋0⦌ :=
      ⟨q, hq₁ ▸ hq₀ ▸ mem q⟩
    let g : (E.mappingSpace ((E.δ 1).app _ p) ((E.δ 0).app _ p) : SSet) _⦋0⦌ := ⟨p, mem p⟩
    refine ⟨mem p, ⟨f, E.idPoint _, ⟨⟨(Codiscrete.equivFun.symm ![b, a, b] :
      (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋2⦌), ?_, ?_, ?_⟩⟩, rfl⟩,
        ⟨f, E.idPoint _, ⟨⟨(Codiscrete.equivFun.symm ![a, b, a] :
      (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋2⦌), ?_, ?_, ?_⟩⟩, rfl⟩⟩
    all_goals exact codiscrete_eq fun i => by fin_cases i <;> rfl
  exact eq_top_iff.2 fun n σ _ j p _ => key p

/-- For `W = E`, a groupoid, `Map_sS(X, E)_hoequiv` is all of `Map_sS(X, E)`.
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
theorem hoEquivFunctionComplex_codiscrete (X : SimplicialObject SSet.{0}) :
    hoEquivFunctionComplex X (codiscreteSpace.obj ⦋1⦌) = ⊤ :=
  eq_top_iff.2 (le_iInf fun γ => by
    rw [hoEquivSpace_codiscrete]
    exact fun _ _ _ => Set.mem_univ _)

/-- `1^* = 1` on `Map_sS(X, W)`. -/
theorem functionComplex_pre_id (X W : SimplicialObject SSet.{u}) :
    functionComplex.pre (𝟙 X) W = 𝟙 (functionComplex X W) := by
  simp only [functionComplex.pre, MonoidalClosed.pre_id, NatTrans.id_app]
  rfl

/-- Universe 0, where a fresh synthesis of `MonoidalClosed SSet.{0}` differs from the module's
instance: every point `x` of the named mapping space `Map_sS(X, E) = functionComplex X E` is a
member of `Map_sS(X, E)_hoequiv` (`E` is a groupoid).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
theorem mem_hoEquivFunctionComplex_codiscrete (X : SimplicialObject SSet.{0})
    (x : (functionComplex X (codiscreteSpace.obj ⦋1⦌)) _⦋0⦌) :
    x ∈ (hoEquivFunctionComplex X (codiscreteSpace.obj ⦋1⦌)).obj (op ⦋0⦌) := by
  rw [hoEquivFunctionComplex_codiscrete]
  exact Set.mem_univ x

/-- The point of `Map_sS(X, W) = (W^X)_0` classifying `g : X × ∗ ⟶ W` (the curried map at the
unique point of the unit). For `g = ρ_X` it is the point classifying `1_X`. -/
noncomputable def curryPoint {X W : SimplicialObject SSet.{u}} (g : X ⊗ 𝟙_ _ ⟶ W) :
    (functionComplex X W) _⦋0⦌ :=
  (((MonoidalClosed.curry g).app (op ⦋0⦌)).app (op ⦋0⦌)) PUnit.unit

/-- `mapSpaceEval` sends the point classifying `g : F(k) × ∗ ⟶ W` to `g(ι, ∗)`. -/
theorem mapSpaceEval_curryPoint {W : SimplicialObject SSet.{u}} (k : ℕ)
    (g : representableSpace.obj ⦋k⦌ ⊗ 𝟙_ _ ⟶ W) :
    (mapSpaceEval W k).app (op ⦋0⦌) (curryPoint g) =
      (g.app (op ⦋k⦌)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (X := Δ[k]) (n := ⦋k⦌) (𝟙 _), PUnit.unit) := by
  set c := MonoidalClosed.curry g
  have h₁ := congrArg (fun φ => (φ.app (op ⦋k⦌)).app (op ⦋0⦌)
    (SSet.yonedaEquiv (X := Δ[k]) (n := ⦋k⦌) (𝟙 _), PUnit.unit)) (MonoidalClosed.uncurry_curry g)
  have h₂ := congrArg (fun φ => (φ.app (op ⦋0⦌)) PUnit.unit)
    (c.naturality (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op)
  simp only [MonoidalClosed.uncurry_eq] at h₁
  rw [← h₁]
  dsimp only at h₂
  simp only [mapSpaceEval, curryPoint]
  exact congrArg (fun z => (((ihom.ev (representableSpace.{u}.obj ⦋k⦌)).app W).app (op ⦋k⦌)).app
    (op ⦋0⦌) (SSet.yonedaEquiv (X := Δ[k]) (n := ⦋k⦌) (𝟙 _), z)) h₂.symm

/-- The top simplex `ι` of `F(1)` is not in `F(1)_hoequiv`: it has no homotopy inverse, since
`map_{F(1)}(1, 0)` is empty (an edge `1 → 0` of `Δ[1]` would be a decreasing map). -/
theorem not_mem_hoEquivSpace_representable_one :
    (SSet.yonedaEquiv (X := Δ[1]) (n := ⦋1⦌) (𝟙 _) : (representableSpace.{u}.obj ⦋1⦌) _⦋1⦌ _⦋0⦌) ∉
      (representableSpace.{u}.obj ⦋1⦌).hoEquivSpace.obj (op ⦋0⦌) := by
  set ι : ((representableSpace.{u}.obj ⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    SSet.yonedaEquiv (X := Δ[1]) (n := ⦋1⦌) (𝟙 _)
  intro h
  obtain ⟨hι, ⟨f, _, _, _⟩, _⟩ := h 0 ι rfl
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₀, hg₀⟩⟩ := f.2
  have e₁ := congrArg (fun s : Δ[1] _⦋0⦌ => (stdSimplex.objEquiv s).toOrderHom 0) hg₁
  have e₀ := congrArg (fun s : Δ[1] _⦋0⦌ => (stdSimplex.objEquiv s).toOrderHom 0) hg₀
  have e₁' : (stdSimplex.objEquiv (f.1 : Δ[1] _⦋1⦌)).toOrderHom 0 = 1 := e₁.symm
  have e₀' : (stdSimplex.objEquiv (f.1 : Δ[1] _⦋1⦌)).toOrderHom 1 = 0 := e₀.symm
  have := (stdSimplex.objEquiv (f.1 : Δ[1] _⦋1⦌)).toOrderHom.monotone (Fin.zero_le 1)
  rw [e₁', e₀'] at this
  exact absurd this (by decide)

/-- Proper case `X = W = F(1)`: the point of `Map_sS(F(1), F(1))` classifying `1_{F(1)}` is not in
`Map_sS(F(1), F(1))_hoequiv`, since for `γ = 1` its image under `mapSpaceEval` is `ι`, which is not
in `F(1)_hoequiv` (`map_{F(1)}(1, 0)` is empty).
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
theorem idPoint_not_mem_hoEquivFunctionComplex :
    curryPoint (ρ_ (representableSpace.{u}.obj ⦋1⦌)).hom ∉
      (hoEquivFunctionComplex (representableSpace.obj ⦋1⦌)
        (representableSpace.obj ⦋1⦌)).obj (op ⦋0⦌) := by
  intro h
  rw [hoEquivFunctionComplex, Subfunctor.iInf_obj, Set.mem_iInter] at h
  have h' := h (𝟙 _)
  simp only [functionComplex_pre_id, Category.id_comp, Subcomplex.preimage_obj,
    Set.mem_preimage] at h'
  rw [mapSpaceEval_curryPoint] at h'
  exact not_mem_hoEquivSpace_representable_one h'

/-- `Map_sS(F(1), F(1))_hoequiv` is a proper subspace of `Map_sS(F(1), F(1))`.
Catalogue: ht-def-the-hoequiv-subspace-of-a-mapping-space-map-ss-x-w. -/
theorem hoEquivFunctionComplex_representable_one_ne_top :
    hoEquivFunctionComplex (representableSpace.{u}.obj ⦋1⦌) (representableSpace.obj ⦋1⦌) ≠ ⊤ :=
  fun h => idPoint_not_mem_hoEquivFunctionComplex (h ▸ Set.mem_univ _)

theorem map_const_apply (W : SimplicialObject SSet.{u}) {m : ℕ} (a b : ⦋m⦌ ⟶ ⦋0⦌)
    (y : (W _⦋0⦌) _⦋0⦌) : (W.map a.op).app _ y = (W.map b.op).app _ y := by
  rw [SimplexCategory.isTerminalZero.hom_ext a b]

theorem map_map_apply (W : SimplicialObject SSet.{u}) {j k m : ℕ} (a : ⦋k⦌ ⟶ ⦋j⦌)
    (b : ⦋m⦌ ⟶ ⦋k⦌) {n : SimplexCategoryᵒᵖ} (y : (W _⦋j⦌).obj n) :
    (W.map b.op).app _ ((W.map a.op).app _ y) = (W.map (b ≫ a).op).app _ y := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- Every map is categorically homotopic to itself (the constant homotopy `U × E ⟶ U ⟶ V`).
Catalogue: ht-def-categorical-homotopy-between-maps-of-segal-spaces. -/
theorem categoricalHomotopy_refl {U V : SimplicialObject SSet.{u}} (f : U ⟶ V) :
    Nonempty (CategoricalHomotopy f f) :=
  ⟨⟨fst _ _ ≫ f, by simp, by simp⟩⟩

/-- Categorically homotopic maps into the discrete two-point space agree on points (`E` is
connected, so both ends see the same point).
Catalogue: ht-def-categorical-homotopy-between-maps-of-segal-spaces. -/
theorem categoricalHomotopy_boolSpace {U : SimplicialObject SSet.{0}} {f g : U ⟶ boolSpace}
    (H : CategoricalHomotopy f g) (a : (U _⦋0⦌) _⦋0⦌) :
    (f.app (op ⦋0⦌)).app (op ⦋0⦌) a = (g.app (op ⦋0⦌)).app (op ⦋0⦌) a := by
  let E := codiscreteSpace.{0}.obj ⦋1⦌
  let pt : ((codiscreteSpace.{0}.obj ⦋0⦌) _⦋0⦌) _⦋0⦌ :=
    (Codiscrete.equivFun.symm ![ULift.up 0] : (codiscreteSimplex.{0}.obj ⦋0⦌) _⦋0⦌)
  let e : (E _⦋1⦌) _⦋0⦌ := (word 0 1 : _)
  let a₁ : (U _⦋1⦌) _⦋0⦌ := (U.map (SimplexCategory.σ 0).op).app _ a
  have h₀ : (H.hom.app (op ⦋0⦌)).app (op ⦋0⦌)
      (a, ((codiscreteSpace.map (SimplexCategory.δ 1)).app _).app _ pt) =
      (f.app (op ⦋0⦌)).app (op ⦋0⦌) a :=
    congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (a, pt)) H.hom_zero
  have h₁ : (H.hom.app (op ⦋0⦌)).app (op ⦋0⦌)
      (a, ((codiscreteSpace.map (SimplexCategory.δ 0)).app _).app _ pt) =
      (g.app (op ⦋0⦌)).app (op ⦋0⦌) a :=
    congrArg (fun φ => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (a, pt)) H.hom_one
  have n₁ : (H.hom.app (op ⦋0⦌)).app (op ⦋0⦌)
      ((U.map (SimplexCategory.δ 1).op).app _ a₁, (E.map (SimplexCategory.δ 1).op).app _ e) =
      (H.hom.app (op ⦋1⦌)).app (op ⦋0⦌) (a₁, e) :=
    congrArg (fun φ => (φ.app (op ⦋0⦌)) (a₁, e)) (H.hom.naturality (SimplexCategory.δ 1).op)
  have n₀ : (H.hom.app (op ⦋0⦌)).app (op ⦋0⦌)
      ((U.map (SimplexCategory.δ 0).op).app _ a₁, (E.map (SimplexCategory.δ 0).op).app _ e) =
      (H.hom.app (op ⦋1⦌)).app (op ⦋0⦌) (a₁, e) :=
    congrArg (fun φ => (φ.app (op ⦋0⦌)) (a₁, e)) (H.hom.naturality (SimplexCategory.δ 0).op)
  have ha : ∀ i : Fin 2, (U.map (SimplexCategory.δ i).op).app (op ⦋0⦌) a₁ = a := fun i => by
    simp only [a₁]
    rw [map_map_apply, SimplexCategory.isTerminalZero.hom_ext
      (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have e₁ : (E.map (SimplexCategory.δ 1).op).app _ e =
      ((codiscreteSpace.map (SimplexCategory.δ 1)).app _).app _ pt :=
    codiscrete_eq fun i => by fin_cases i; rfl
  have e₀ : (E.map (SimplexCategory.δ 0).op).app _ e =
      ((codiscreteSpace.map (SimplexCategory.δ 0)).app _).app _ pt :=
    codiscrete_eq fun i => by fin_cases i; rfl
  rw [ha, e₁] at n₁
  rw [ha, e₀] at n₀
  rw [← h₀, ← h₁, n₁, n₀]

/-- The space `E = discnerve I[1]`. -/
abbrev eSpace : SimplicialObject SSet.{0} := codiscreteSpace.{0}.obj ⦋1⦌

/-- The contracting function on objects of `I[1]`: `(a, x) ↦ a`, `(a, y) ↦ x` (`x = 0`). -/
def contractVertex (a b : ULift.{0} (Fin 2)) : ULift.{0} (Fin 2) :=
  if b.down = 0 then a else ULift.up 0

/-- `(σ, τ) ↦ (j ↦ c (σ j) (τ j))` on `n`-simplices of the nerve of `I[1]`. -/
def contractSimplex {n : ℕ} (σ τ : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋n⦌) :
    (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋n⦌ :=
  Codiscrete.equivFun.symm fun j =>
    contractVertex (Codiscrete.equivFun σ j) (Codiscrete.equivFun τ j)

/-- The contraction `H : E × E ⟶ E` as a map of simplicial spaces. -/
def contractHom : eSpace ⊗ eSpace ⟶ eSpace where
  app n :=
    { app := fun _ => TypeCat.ofHom fun p =>
        contractSimplex (n := n.unop.len) p.1 p.2
      naturality := fun _ _ _ => rfl }
  naturality := fun _ _ _ => by
    ext m p
    apply Codiscrete.equivFun.injective
    rfl

/-- The constant map `E ⟶ E` at the object `x = 0`, induced by `[1] ⟶ [1]`, `i ↦ 0`. -/
def constX : eSpace ⟶ eSpace :=
  codiscreteSpace.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)

theorem contractVertex_δ_one (a : ULift.{0} (Fin 2)) (k : Fin 1) :
    contractVertex a (ULift.up ((SimplexCategory.δ 1).toOrderHom k)) = a := by
  fin_cases k; rfl

theorem contractVertex_δ_zero (a : ULift.{0} (Fin 2)) (k : Fin 1) :
    contractVertex a (ULift.up ((SimplexCategory.δ 0).toOrderHom k)) = ULift.up 0 := by
  fin_cases k; rfl

/-- The contraction of `E`: a categorical homotopy from `1_E` to the constant map at `x`,
`H(a, x) = a`, `H(a, y) = x`. The end maps differ (`constX_ne_id`), so `H` is not constant.
See more: Rezk, A model for the homotopy theory of homotopy theory, §13.1, unnumbered (p. 29).
Catalogue: ht-def-categorical-homotopy-between-maps-of-segal-spaces. -/
def contractionHomotopy : CategoricalHomotopy (𝟙 eSpace) constX where
  hom := contractHom
  hom_zero := by
    ext n m p
    apply Codiscrete.equivFun.injective
    funext j
    exact contractVertex_δ_one _ _
  hom_one := by
    ext n m p
    apply Codiscrete.equivFun.injective
    funext j
    exact contractVertex_δ_zero (Codiscrete.equivFun p.1 j) (Codiscrete.equivFun p.2 j).down

/-- The constant map at `x` is not the identity of `E`: it sends the object `y` to `x`. -/
theorem constX_ne_id : constX ≠ 𝟙 eSpace := fun h => by
  have := congrArg (fun φ : eSpace ⟶ eSpace => Codiscrete.equivFun
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)
      (Codiscrete.equivFun.symm ![ULift.up 1] : (codiscreteSimplex.{0}.obj ⦋1⦌) _⦋0⦌)) 0) h
  exact absurd (congrArg ULift.down this) (by decide)

/-- Identities are categorical equivalences.
Catalogue: ht-def-categorical-equivalence-of-segal-spaces. -/
theorem isCategoricalEquivalence_id (U : SimplicialObject SSet.{u}) :
    IsCategoricalEquivalence (𝟙 U) :=
  ⟨𝟙 U, 𝟙 U, ⟨⟨fst _ _, by simp, by simp⟩⟩, ⟨⟨fst _ _, by simp, by simp⟩⟩⟩

/-- The point `true : ∗ ⟶ {true, false}` is not a categorical equivalence, though it has a
retraction: no `f` has `f ≫ true ∼ 1`.
Catalogue: ht-def-categorical-equivalence-of-segal-spaces. -/
theorem not_isCategoricalEquivalence_toTrue : ¬ IsCategoricalEquivalence toTrue := by
  rintro ⟨f, _, ⟨H⟩, _⟩
  have := categoricalHomotopy_boolSpace H (ULift.up false)
  exact Bool.noConfusion (congrArg ULift.down this)

/-- The identity of any simplicial space is a Dwyer–Kan equivalence.
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
theorem isDwyerKanEquivalence_id (U : SimplicialObject SSet.{u}) :
    IsDwyerKanEquivalenceSSet (𝟙 U) := by
  refine ⟨fun x x' => ?_, fun y => ⟨y, U.idPoint y, ?_⟩⟩
  · have : mappingSpaceMap (𝟙 U) x x' = 𝟙 _ := by ext; rfl
    rw [this]
    exact isWeakEquivalence_id _
  · let k : (U _⦋2⦌) _⦋0⦌ := (U.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ y
    have hk : ∀ i : Fin 3, (U.δ i).app _ k = (U.idPoint y).1 := fun i => by
      simp only [SimplicialObject.δ, SimplicialObject.idPoint, SimplicialObject.σ, k]
      rw [map_map_apply]
      exact map_const_apply _ _ _ _
    exact ⟨⟨U.idPoint y, U.idPoint y, ⟨⟨k, hk 2, hk 0, hk 1⟩⟩, rfl⟩,
      ⟨U.idPoint y, U.idPoint y, ⟨⟨k, hk 2, hk 0, hk 1⟩⟩, rfl⟩⟩

/-- A map from the empty simplicial space to the point is not a Dwyer–Kan equivalence (it is
not essentially surjective), although every mapping-space map is the identity of `∅`.
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
theorem not_isDwyerKanEquivalence_empty (f : emptySpace ⟶ pointSpace) :
    ¬ IsDwyerKanEquivalenceSSet f := fun h => by
  obtain ⟨x, _⟩ := h.2 PUnit.unit
  exact PEmpty.elim x

/-- The empty simplicial set is a Kan complex: no horn `Λ[n + 1, i]` is empty. -/
theorem kanComplex_empty :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{u}) := by
  rw [KanComplex.iff]
  intro n i f _
  have hne : (if i = 0 then 1 else 0 : Fin (n + 2)) ≠ i := by
    split_ifs with h0
    · subst h0
      exact Fin.zero_lt_one.ne'
    · exact Ne.symm h0
  exact PEmpty.elim ((f _ hne).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- A map from a simplicial set with no vertex to one with a vertex is not a weak equivalence:
against the empty Kan complex `K`, there is a map `X ⟶ K` but no map `Y ⟶ K`. -/
theorem not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ SSet.IsWeakEquivalence f := by
  intro h
  let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty
  have : KanComplex K := kanComplex_empty
  let g : X ⟶ K :=
    { app := fun n => TypeCat.ofHom fun x =>
        hX.elim (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)
      naturality := fun m _ _ => by
        ext x
        exact hX.elim (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x) }
  obtain ⟨k, _⟩ := (h K).1 g
  exact PEmpty.elim (k.app _ y)

/-- `Map_sS(B, W)` has no vertex when `B` has a vertex `b` and `W` has none: evaluating a vertex
at `b` would give a vertex of `W`. -/
theorem isEmpty_functionComplex {B W : SimplicialObject SSet.{u}} (b : (B _⦋0⦌) _⦋0⦌)
    (hW : IsEmpty ((W _⦋0⦌) _⦋0⦌)) : IsEmpty ((functionComplex B W) _⦋0⦌) :=
  ⟨fun x => hW.elim ((((ihom.ev B).app W).app (op ⦋0⦌)).app (op ⦋0⦌) (b, x))⟩

/-- A weighted limit of the empty simplicial space by a weight with a simplex is empty. -/
theorem isEmpty_weightedLim_emptySpace {V : SimplexCategoryᵒᵖ ⥤ Type} {j : SimplexCategoryᵒᵖ}
    (x : V.obj j) [HasWeightedLimit V emptySpace] (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((V.weightedLimObjObj emptySpace).obj k) :=
  ⟨fun s ↦ PEmpty.elim ((V.weightedLimObjObjπ emptySpace x).app k s)⟩

/-- A map out of an empty simplicial set is a Kan fibration. -/
theorem rlp_J_of_isEmpty {E B : SSet.{0}} (f : E ⟶ B) (h : ∀ k, IsEmpty (E.obj k)) :
    SSet.modelCategoryQuillen.J.rlp f := by
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t _} _ ↦ ?_⟩
  have hne : (if k = 0 then 1 else 0 : Fin (n + 2)) ≠ k := by
    split_ifs with h0
    · subst h0
      exact Fin.zero_lt_one.ne'
    · exact Ne.symm h0
  exact (h _).elim (t.app _ (SSet.horn.face k _ hne))

/-- The empty simplicial space is Reedy fibrant: every matching map `∅ ⟶ M_m ∅` is a map out of
the empty simplicial set. -/
theorem isReedyFibrantSpace_emptySpace : emptySpace.IsReedyFibrantSpace := by
  rintro _ _ _ ⟨m⟩
  exact ⟨inferInstance, inferInstance, rlp_J_of_isEmpty _
    (isEmpty_weightedLim_emptySpace (SSet.stdSimplex.obj₀Equiv.symm 0))⟩

/-- `f^* : Map_sS(∗, ∅) ⟶ Map_sS(∅, ∅)` for `f : ∅ ⟶ ∗` is not a weak equivalence:
`Map_sS(∗, ∅)` is empty and `Map_sS(∅, ∅)` has a vertex. -/
theorem not_isWeakEquivalence_pre_emptySpace (f : emptySpace ⟶ pointSpace) :
    ¬ SSet.IsWeakEquivalence (functionComplex.pre f emptySpace) :=
  not_isWeakEquivalence_of_isEmpty _
    (isEmpty_functionComplex (B := pointSpace) PUnit.unit ⟨fun x => PEmpty.elim x⟩)
    (curryPoint (fst emptySpace (𝟙_ _)))

/-- The map `{true, false} ⟶ ∗` is essentially surjective but not a Dwyer–Kan equivalence: the
mapping-space clause fails, `map_U(true, false) = ∅ ⟶ map_∗(∗, ∗)` is not a weak equivalence
(the target has the vertex `idPoint`).
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
theorem not_isDwyerKanEquivalence_boolToPoint : ¬ IsDwyerKanEquivalenceSSet boolToPoint := by
  rintro ⟨h, -⟩
  refine not_isWeakEquivalence_of_isEmpty _ ?_ (pointSpace.idPoint PUnit.unit)
    (h (ULift.up true) (ULift.up false))
  refine ⟨fun p => ?_⟩
  obtain ⟨p, h₁, h₀⟩ := p
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₀, hg₀⟩ := h₀
  have e₁ : (ULift.up true : ULift Bool) = p := hg₁
  have e₀ : (ULift.up false : ULift Bool) = p := hg₀
  have e : (ULift.up true : ULift Bool) = ULift.up false := e₁.trans e₀.symm
  exact Bool.noConfusion (congrArg ULift.down e)

section

variable {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)

/-- Degenerate case `f = 1_A`: the `1_A`-local objects are exactly the Reedy fibrant ones.
Catalogue: ht-def-local-object-bousfield-localization-2. -/
theorem isLocal_id_iff (W : SimplicialObject SSet.{u}) :
    IsLocal (𝟙 A) W ↔ W.IsReedyFibrantSpace := by
  simp only [IsLocal, functionComplex_pre_id, and_iff_left_iff_imp]
  exact fun _ => isWeakEquivalence_id _

/-- The empty simplicial space is Reedy fibrant but not `f`-local for `f : ∅ ⟶ ∗`: the mapping
space clause fails, `f^* : Map_sS(∗, ∅) = ∅ ⟶ Map_sS(∅, ∅) = ∗` is not a weak equivalence.
Catalogue: ht-def-local-object-bousfield-localization-2. -/
theorem not_isLocal_emptySpace (f : emptySpace ⟶ pointSpace) :
    emptySpace.IsReedyFibrantSpace ∧ ¬ IsLocal f emptySpace :=
  ⟨isReedyFibrantSpace_emptySpace, fun h => not_isWeakEquivalence_pre_emptySpace f h.2⟩

/-- `f` itself is an `f`-local weak equivalence.
Catalogue: ht-def-local-equivalence-bousfield-localization. -/
theorem localWeakEquivalences_self : localWeakEquivalences f f :=
  fun _ h => h.2

/-- Identities are `f`-local weak equivalences.
Catalogue: ht-def-local-equivalence-bousfield-localization. -/
theorem localWeakEquivalences_id (X : SimplicialObject SSet.{u}) :
    localWeakEquivalences f (𝟙 X) := fun _ _ => by
  rw [functionComplex_pre_id]
  exact isWeakEquivalence_id _

/-- `∅ ⟶ ∗` is not a `1_∗`-local weak equivalence: `W = ∅` is `1_∗`-local (`isLocal_id_iff`, it is
Reedy fibrant) and `Map_sS(∗, ∅) = ∅ ⟶ Map_sS(∅, ∅) = ∗` is not a weak equivalence.
Catalogue: ht-def-local-equivalence-bousfield-localization. -/
theorem not_localWeakEquivalences_id_emptySpace (g : emptySpace ⟶ pointSpace) :
    ¬ localWeakEquivalences (𝟙 pointSpace) g := fun h =>
  not_isWeakEquivalence_pre_emptySpace g
    (h emptySpace ((isLocal_id_iff (A := pointSpace) emptySpace).2 isReedyFibrantSpace_emptySpace))

/-- If `f` is an inclusion, it lifts against every `f`-local fibration.
Catalogue: ht-def-fibration-in-a-bousfield-localization-of-a-model-category. -/
theorem hasLiftingProperty_of_localFibrations [Mono f] {X Y : SimplicialObject SSet.{u}}
    (p : X ⟶ Y) (hp : localFibrations f p) : HasLiftingProperty f p :=
  hp f ⟨inferInstanceAs (Mono f), localWeakEquivalences_self f⟩

/-- Isomorphisms are `f`-local fibrations.
Catalogue: ht-def-fibration-in-a-bousfield-localization-of-a-model-category. -/
theorem localFibrations_of_isIso {X Y : SimplicialObject SSet.{u}} (p : X ⟶ Y) [IsIso p] :
    localFibrations f p :=
  fun _ _ _ _ => inferInstance

end

/-- The localizing map `g` is a weak equivalence in the complete Segal space model
structure.
Catalogue: ht-con-model-category-of-complete-segal-spaces-rezk. -/
theorem completeSegalModel_we_completeSegalMap :
    completeSegalModel.{u}.2.1 completeSegalMap :=
  fun _ h => h.2

/-- Monomorphisms of simplicial spaces are stable under coproducts indexed by a small type (they
are levelwise, and so in `SSet`). -/
instance isStableUnderCoproductsOfShape_monomorphisms (J : Type) :
    (MorphismProperty.monomorphisms (SimplicialObject SSet.{u})).IsStableUnderCoproductsOfShape J :=
  inferInstanceAs
    ((MorphismProperty.monomorphisms (_ ⥤ SSet.{u})).IsStableUnderCoproductsOfShape J)

/-- The localizing map `g = ∐ᵢ φ_i ⊔ x` is a monomorphism (Rezk localizes at an inclusion): it is a
coproduct of the inclusions `φ_i : G(i) ⟶ F(i)` and `x : E(0) ⟶ E`.
Catalogue: ht-con-model-category-of-complete-segal-spaces-rezk. -/
theorem mono_completeSegalMap : Mono completeSegalMap.{u} := by
  have h₁ : ∀ i, Mono (segalCoreSpaceι.{u} i) := fun i => by
    have : ∀ n m, Mono (((segalCoreSpaceι.{u} i).app n).app m) := fun n m =>
      (mono_iff_injective _).2 fun a b h => Subtype.ext h
    have : ∀ n, Mono ((segalCoreSpaceι.{u} i).app n) := fun n => NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have h₂ : Mono (codiscreteSpace.{u}.map (SimplexCategory.δ (1 : Fin 2))) := by
    have : ∀ n m,
        Mono (((codiscreteSpace.{u}.map (SimplexCategory.δ (1 : Fin 2))).app n).app m) :=
      fun n m => (mono_iff_injective _).2 fun a b h =>
        Codiscrete.equivFun.injective (funext fun j => by
          have := congrArg (fun s => (Codiscrete.equivFun s j).down) h
          exact ULift.ext _ _
            ((SimplexCategory.mono_iff_injective (f := SimplexCategory.δ (1 : Fin 2))).1
              inferInstance this))
    have : ∀ n, Mono ((codiscreteSpace.{u}.map (SimplexCategory.δ (1 : Fin 2))).app n) :=
      fun n => NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have h₃ : Mono (Limits.Sigma.map fun i => segalCoreSpaceι.{u} i) := inferInstance
  unfold completeSegalMap
  exact MorphismProperty.colimMap (W := MorphismProperty.monomorphisms _) _ (by
    rintro ⟨j⟩
    cases j
    · exact h₃
    · exact h₂)

/-- Every fibration `q` of the complete Segal space structure (in particular `X ⟶ ∗` for `X`
fibrant) has the right lifting property against the localizing map `g`, which is a cofibration
(`mono_completeSegalMap`) and a weak equivalence.
Catalogue: ht-con-model-category-of-complete-segal-spaces-rezk. -/
theorem completeSegalModel_cof_fib {X Y : SimplicialObject SSet.{u}} (q : X ⟶ Y)
    (hq : completeSegalModel.{u}.2.2 q) : HasLiftingProperty completeSegalMap q :=
  hq _ ⟨mono_completeSegalMap, fun _ h => h.2⟩

/-- Statement (not proved here; Rezk, Proposition 9.1): a Reedy fibrant `W` is `f`-local whenever
every `f.app n` is a weak equivalence (`f` a Reedy weak equivalence).
Catalogue: ht-def-local-object-bousfield-localization-2. -/
def isLocal_test_statement : Prop :=
  ∀ {A B : SimplicialObject SSet.{u}} (f : A ⟶ B), (∀ n, SSet.IsWeakEquivalence (f.app n)) →
    ∀ W : SimplicialObject SSet.{u}, W.IsReedyFibrantSpace → IsLocal f W

/-- Statement (unproved; Rezk, Remark 7.8): for every small category `C`, some map
`discnerve C ⟶ N C` into the classifying diagram of the nerve is a Dwyer–Kan equivalence.
Catalogue: ht-def-dwyer-kan-equivalence-2. -/
def dwyerKan_test_statement : Prop :=
  ∀ (C : Type u) [SmallCategory C], ∃ φ : discreteNerve.obj (Cat.of C) ⟶
    (nerve C).classifyingDiagram, IsDwyerKanEquivalenceSSet φ

end RezkCompletionSanity
