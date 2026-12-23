import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Universal
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Operation

/-!
# The free algebra over an operad as a wedge of powers

For a spectrum `X` that is tested by compact Hausdorff spaces the free `C`-algebra on `X` is
`⋁ C(n) ⋉ X^(n) / Σₙ`.

## Main statements

* `ComplementaryLemmas.Wedge.existsUnique_freeAlgebra`: the universal property of the wedge.
-/

universe u

open CategoryTheory CoordinateFree
open ComplementaryLemmas.SmashFamily (level_one)
open CoordinateFree.IndexingSet (imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- For a fixed point `t` a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` is continuous along compact Hausdorff
spaces. -/
theorem continuous_map_const {T : Type u} [TopologicalSpace T] {n : ℕ}
    {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}
    {X : Fin n → Prespectrum.{u, u} (allLevels U)}
    {Y : Prespectrum.{u, u} (allLevels U)} (θ : SmashFamily ξ X Y) (t : T)
    {V W} (hW : W.1 = (imageLevel (ξ t) V).1) {P : Type u} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] (x : C(P, ∀ i, (X i).space (V i))) : Continuous fun p => θ.map t V W hW (x p) := by
  obtain rfl : W = imageLevel (ξ t) V := Subtype.ext hW
  let f (p : P) : {p : P × (imageLevel (ξ t) V).1 // (p.2 : U) ∈ (imageLevel (ξ t) V).1ᗮ} :=
    ⟨(p, 0), zero_mem _⟩
  have hf : Continuous f := (continuous_id.prodMk continuous_const).subtype_mk _
  refine ((θ.continuous_map P (.const P t) V _ (fun _ => le_rfl) x).comp
    (OnePoint.continuous_coe.comp hf)).congr fun p => ?_
  exact Y.structureMap_self _ _

variable {C : OperadOverL.{u, u} U} {X : Spectrum.{u, u} (allLevels U)}

/-- The point `(1; x)` of the wedge. -/
def onePoint (V) (x : X.obj.space V) : (wedge C X).obj.space V :=
  (unit C X 1).map C.one (fun _ => V) V (level_one C V) fun _ => x

theorem onePoint_structureMap (V W) (h : V.1 ≤ W.1) (x : X.obj.space V)
    (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) : onePoint (C := C) W (X.obj.structureMap V W h (x, a)) =
      (wedge C X).obj.structureMap V W h (onePoint V x, a) := by
  induction a using OnePoint.rec with
  | infty =>
    rw [X.obj.structureMap_infty, (wedge C X).obj.structureMap_infty]
    exact (unit C X 1).map_base C.one _ _ _ _ 0 rfl
  | coe a =>
    exact (unit C X 1).map_structureMap C.one (fun _ => V) (fun _ => W) (fun _ => h) V W
      (level_one C V) (level_one C W) h (fun _ => x) (fun _ => a) a
        (C.aug_one (WithLp.toLp 2 fun _ => (a : U))).symm

variable (C) in
/-- The map of spectra `x ↦ (1; x)` from `X` to the wedge, for `X` tested by compact Hausdorff
spaces. -/
def oneHom (hX : IsTested X.obj) : X ⟶ wedge C X :=
  ObjectProperty.homMk
    { map := fun V => ⟨onePoint V, hX (wedge C X) onePoint
        (fun _ => (unit C X 1).map_base C.one _ _ _ _ 0 rfl) onePoint_structureMap
        (fun V _ _ _ _ z => continuous_map_const (unit C X 1) C.one (level_one C V)
          ⟨fun p _ => z p, continuous_pi fun _ => z.continuous⟩) V⟩
      map_base := fun _ => (unit C X 1).map_base C.one _ _ _ _ 0 rfl
      map_structureMap := fun V W h p => onePoint_structureMap V W h p.1 p.2 }

variable {θ : ∀ k, SmashFamily (C.aug k) (fun _ => (wedge C X).obj) (wedge C X).obj}

/-- `θ(c; (1; x₁), …, (1; xₙ)) = (c; x₁, …, xₙ)`. -/
theorem extend_onePoint (h : ExtendsComp θ) {n : ℕ} (c : C.ops n) (p : Fin n → LevelPoint X.obj) :
    (θ n).onPoints c (fun i => ⟨(p i).1, onePoint (p i).1 (p i).2⟩) =
      (unit C X n).onPoints c p := by
  have e (q : LevelPoint X.obj) : (⟨q.1, onePoint q.1 q.2⟩ : LevelPoint (wedge C X).obj) =
      (unit C X 1).onPoints C.one fun _ => q :=
    ((unit C X 1).onPoints_eq C.one (fun _ => q) (level_one C q.1)).symm
  simp only [e]
  have := h (fun _ => 1) c (fun _ => C.one) fun m => p (finSigmaFinEquiv.symm m).1
  rw [C.comp_one, onPoints_relabel (unit_isInvariant C X)] at this
  simpa using this

/-- The free `C`-algebra on a spectrum `X` that is tested by compact Hausdorff spaces is the wedge
of the powers of `X`: a sequence `g` of invariant maps `C(n) ⋉ X^(n) → Y` comes from exactly one map
of spectra on the free `C`-algebra. -/
theorem existsUnique_freeAlgebra (T : OperadMonad.{u, u, u} C) (hX : IsTested X.obj)
    {Y : Spectrum.{u, u} (allLevels U)} {g : Families C X Y.obj} (hg : IsInvariant g) :
    ∃! φ : T.toMonad.obj X ⟶ Y, ∀ {n : ℕ} (c : C.ops n) (V : Fin n → allLevels U) W hW
      (x : ∀ i, X.obj.space (V i)),
        φ.hom.map W (((T.action X).family n).map c V W hW fun i =>
          (T.toMonad.η.app X).hom.map (V i) (x i)) = (g n).map c V W hW x := by
  obtain ⟨θ, h⟩ := exists_extendsComp C X
  obtain ⟨φ, ⟨hφ, hφη⟩, -⟩ := T.universal (wedgeAction h) (oneHom C hX)
  have hη (V) (x : X.obj.space V) :
      φ.hom.map V ((T.toMonad.η.app X).hom.map V x) = onePoint V x :=
    congrArg (fun f : X ⟶ wedge C X => f.hom.map V x) hφη
  have key {n : ℕ} (c : C.ops n) (V : Fin n → allLevels U) W hW
      (x : ∀ i, X.obj.space (V i)) : (φ ≫ desc g hg).hom.map W (((T.action X).family n).map c V W hW
        fun i => (T.toMonad.η.app X).hom.map (V i) (x i)) = (g n).map c V W hW x := by
    refine (congrArg ((desc g hg).hom.map W) ?_).trans (desc_unit g hg c V W hW x)
    refine (hφ c V W hW _).trans ?_
    refine (congrArg ((θ n).map c V W hW) (funext fun i => hη (V i) (x i))).trans ?_
    exact (θ n).map_eq_of_onPoints hW ((extend_onePoint h c fun i => ⟨V i, x i⟩).trans
      ((unit C X n).onPoints_eq c (fun i => ⟨V i, x i⟩) hW))
  exact ⟨_, key, fun ψ hψ => freeAlgebra_hom_ext T fun c V W hW x =>
    (hψ c V W hW x).trans (key c V W hW x).symm⟩

end ComplementaryLemmas.Wedge
