import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedKoszulDual

/-!
# The Koszul dual is exact

A map of graded modules over a polynomial algebra that keeps the degrees gives a map of Koszul
duals, family by family.  A short exact sequence of graded modules gives one that is exact in each
degree: homogeneous elements in the image of such a map have homogeneous preimages.

## Main results

* `DerivedGeometry.SupportConditions.ExteriorAction.homOfLinearMap`;
* `DerivedGeometry.SupportConditions.PolyGrading.koszulDualMap`;
* `DerivedGeometry.SupportConditions.PolyGrading.exists_koszulDualMap_eq`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.SupportConditions

variable (k : Type u) [CommRing k] {C : Type u} [CommRing C] [Algebra k C]

namespace ExteriorAction

variable {E : Type u} [AddCommGroup E] [Module C E] [Module k E] [IsScalarTower k C E]
  {V W : Type u} [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
  {K : ExteriorAction C E V} {L : ExteriorAction C E W}

omit [Module k E] [IsScalarTower k C E] in
/-- A linear map that commutes with the operators commutes with the action. -/
theorem map_act (f : V →ₗ[C] W) (hγ : ∀ v x, f (K.γ v x) = L.γ v (f x))
    (a : ExteriorAlgebra C E) (x : V) : f (K.act a x) = L.act a (f x) := by
  induction a using ExteriorAlgebra.induction generalizing x with
  | algebraMap r => simp
  | ι v => rw [act_ι, act_ι, hγ]
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- A linear map of degree zero that commutes with the differentials and the operators, as a map
of dg modules. -/
noncomputable def homOfLinearMap (f : V →ₗ[C] W) (hdeg : ∀ {n x}, x ∈ K.deg n → f x ∈ L.deg n)
    (hd : ∀ x, f (K.d x) = L.d (f x)) (hγ : ∀ v x, f (K.γ v x) = L.γ v (f x)) :
    K.toDGModule k ⟶ L.toDGModule k where
  toLinearMap :=
    letI := (K.toDGModule k).module
    letI := (L.toDGModule k).module
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => map_act f hγ a x }
  map_mem := hdeg
  map_d := hd

end ExteriorAction

namespace PolyGrading

variable {n : ℕ} {N N' N'' : Type u}
  [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N]
  [AddCommGroup N'] [Module C N'] [Module (MvPolynomial (Fin n) C) N']
  [IsScalarTower C (MvPolynomial (Fin n) C) N']
  [AddCommGroup N''] [Module C N''] [Module (MvPolynomial (Fin n) C) N'']
  [IsScalarTower C (MvPolynomial (Fin n) C) N'']
  {G : PolyGrading C n N} {G' : PolyGrading C n N'} {G'' : PolyGrading C n N''}

omit [IsScalarTower C (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N'] in
/-- A homogeneous element in the image of a map that keeps the degrees has a preimage of the same
degree. -/
theorem exists_piece_map_eq {F : Type*} [FunLike F N N'] [AddMonoidHomClass F N N'] (φ : F)
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) {m : ℤ} {w : N'} (hw : w ∈ G'.piece m)
    (h : w ∈ Set.range φ) : ∃ v ∈ G.piece m, φ v = w := by
  classical
  let _ := G.isInternal.chooseDecomposition
  let _ := G'.isInternal.chooseDecomposition
  obtain ⟨v, rfl⟩ := h
  have key : ∀ v, (decompose G'.piece (φ v) m : N') = φ (decompose G.piece v m : N) := fun v => by
    induction v using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | @homogeneous j a =>
      rcases eq_or_ne j m with rfl | hj
      · rw [decompose_of_mem_same _ (hφ j _ a.2), decompose_of_mem_same _ a.2]
      · rw [decompose_of_mem_ne _ (hφ j _ a.2) hj, decompose_of_mem_ne _ a.2 hj, map_zero]
  exact ⟨_, (decompose G.piece v m).2, (key v).symm.trans (decompose_of_mem_same _ hw)⟩

/-- The map of Koszul duals given by a map of graded modules that keeps the degrees. -/
noncomputable def koszulDualMap (φ : N →ₗ[MvPolynomial (Fin n) C] N')
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) : G.koszulDual k ⟶ G'.koszulDual k :=
  ExteriorAction.homOfLinearMap k ((φ.compLeft (Finset (Fin n))).restrictScalars C)
    (fun hx => compLeft_mem G φ hφ hx)
    (fun η => (compLeft_differential_vectorAction φ η 0).1)
    (fun v η => (compLeft_differential_vectorAction φ η v).2)

theorem koszulDualMap_apply (φ : N →ₗ[MvPolynomial (Fin n) C] N')
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) (η : Finset (Fin n) → N) :
    (koszulDualMap k φ hφ).toLinearMap η = fun s => φ (η s) :=
  rfl

/-- An injective map gives an injective map of Koszul duals. -/
theorem injective_koszulDualMap {φ : N →ₗ[MvPolynomial (Fin n) C] N'}
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) (h : Function.Injective φ) :
    Function.Injective (koszulDualMap k φ hφ).toLinearMap :=
  fun _ _ e => funext fun s => h (congrFun e s)

/-- A homogeneous family with values in the image comes from a homogeneous family. -/
theorem exists_koszulDualMap_eq {φ : N →ₗ[MvPolynomial (Fin n) C] N'}
    (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m) {d : ℤ} {η : Finset (Fin n) → N'}
    (hη : η ∈ (G'.koszulDual k).deg d) (h : ∀ s, η s ∈ Set.range φ) :
    ∃ ξ ∈ (G.koszulDual k).deg d, (koszulDualMap k φ hφ).toLinearMap ξ = η := by
  choose ξ hξ hξη using fun s => exists_piece_map_eq (G := G) (G' := G') φ hφ (hη s) (h s)
  exact ⟨ξ, hξ, funext hξη⟩

/-- **The Koszul dual of a short exact sequence of graded modules is short exact in every
degree.** -/
theorem koszulDualMap_shortExact {φ : N →ₗ[MvPolynomial (Fin n) C] N'}
    {ψ : N' →ₗ[MvPolynomial (Fin n) C] N''} (hφ : ∀ m, ∀ v ∈ G.piece m, φ v ∈ G'.piece m)
    (hψ : ∀ m, ∀ v ∈ G'.piece m, ψ v ∈ G''.piece m) (hinj : Function.Injective φ)
    (hexact : Function.Exact φ ψ) (hsurj : Function.Surjective ψ) :
    Function.Injective (koszulDualMap k φ hφ).toLinearMap ∧
      koszulDualMap k φ hφ ≫ koszulDualMap k ψ hψ = 0 ∧
      (∀ d, ∀ z ∈ (G''.koszulDual k).deg d, ∃ y ∈ (G'.koszulDual k).deg d,
        (koszulDualMap k ψ hψ).toLinearMap y = z) ∧
      ∀ d, ∀ y ∈ (G'.koszulDual k).deg d, (koszulDualMap k ψ hψ).toLinearMap y = 0 →
        ∃ x ∈ (G.koszulDual k).deg d, (koszulDualMap k φ hφ).toLinearMap x = y :=
  ⟨injective_koszulDualMap k hφ hinj,
    DGModule.hom_ext fun η => funext fun s => hexact.apply_apply_eq_zero (η s),
    fun _ _ hz => exists_koszulDualMap_eq k hψ hz fun _ => hsurj _,
    fun _ _ hy hy0 => exists_koszulDualMap_eq k hφ hy fun s => (hexact _).1 (congrFun hy0 s)⟩

end PolyGrading

end DerivedGeometry.SupportConditions
