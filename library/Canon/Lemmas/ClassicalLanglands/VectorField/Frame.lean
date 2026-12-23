import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Frame
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.ClassicalLanglands.VectorField.Invariant
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The invariant frame of the vector fields of a group scheme

A group scheme over a field, locally of finite type, has global vector fields `P₁, …, Pₙ` whose
restrictions to every open `U` are a basis of the vector fields on `U` over the functions. For a
commutative group they commute. So de Rham complexes on it are iterated cones of `n` commuting
operators.

## Main results

* `ClassicalLanglands.exists_globalFrame`: the frame.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TrivSqZeroExt
  TensorProduct

open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The group structure of the vector fields on an open, found at once. -/
@[implicit_reducible]
def vectorFieldsGroup (G : Over (Spec (CommRingCat.of k))) (U : G.left.Opens) :
    AddCommGroup (vectorFields G U) :=
  inferInstance

attribute [local instance 2000] vectorFieldsGroup

/-- The evaluation of a vector field on an affine open as a derivation. -/
def vectorFieldDerivation {U : G.left.Opens} (P : vectorFields G U) :
    Derivation k Γ(G.left, U) Γ(G.left, U) :=
  Derivation.mk' (P.1.1 ⟨U, le_rfl⟩) fun a b => by
    rw [vectorFields_leibniz P ⟨U, le_rfl⟩ a b]
    rfl

/-- On an affine open a vector field is determined by its derivation. -/
theorem vectorFieldDerivation_injective {U : G.left.Opens} (hU : IsAffineOpen U) :
    Function.Injective (vectorFieldDerivation (G := G) (U := U)) := fun _ _ h =>
  Subtype.ext <| evalOperators_injective G hU <| Subtype.ext <| LinearMap.ext fun a =>
    DFunLike.congr_fun h a

/-- The evaluation of a combination of restrictions of global vector fields. -/
theorem sum_restrictVectorField_apply {n : ℕ} (P : Fin n → vectorFields G ⊤) {U : G.left.Opens}
    (a : Fin n → Γ(G.left, U)) (W : {V : G.left.Opens // V ≤ U}) (s : Γ(G.left, W.1)) :
    (∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i)).1.1 W s =
      ∑ i, restrictSections G W.2 (a i) * (P i).1.1 ⟨W.1, le_top⟩ s := by
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
  rfl

/-- Let `Φ` send functions `a₁, …, aₙ` on an open to a vector field there that acts as `∑ aᵢ Pᵢ`.
If on every affine open `Φ` gives each derivation once, then on every open it gives each vector
field once. -/
theorem bijective_of_affine {n : ℕ} {P : Fin n → vectorFields G ⊤}
    {Φ : ∀ U : G.left.Opens, (Fin n → Γ(G.left, U)) → vectorFields G U}
    (hΦ : ∀ (U : G.left.Opens) (a : Fin n → Γ(G.left, U)) (W : {V : G.left.Opens // V ≤ U})
      (s : Γ(G.left, W.1)), (Φ U a).1.1 W s =
        ∑ i, restrictSections G W.2 (a i) * (P i).1.1 ⟨W.1, le_top⟩ s)
    (haff : ∀ W : G.left.Opens, IsAffineOpen W →
      Function.Bijective fun a => vectorFieldDerivation (Φ W a))
    (U : G.left.Opens) : Function.Bijective (Φ U) := by
  refine ⟨fun a a' h => funext fun i => eq_of_forall_affine fun W hWU hW => ?_, fun Q => ?_⟩
  · have h' := congrArg (fun Q => vectorFieldDerivation (restrictVectorField hWU Q)) h
    refine congrFun ((haff W hW).1 (a₁ := fun i => restrictSections G hWU (a i))
      (a₂ := fun i => restrictSections G hWU (a' i)) ?_) i
    refine Eq.trans ?_ (h'.trans ?_) <;> refine Derivation.ext fun s => ?_
    · refine (hΦ W _ ⟨W, le_rfl⟩ s).trans (Eq.trans ?_ (hΦ U a ⟨W, hWU⟩ s).symm)
      simp only [restrictSections_self]
    · refine (hΦ U a' ⟨W, hWU⟩ s).trans (Eq.trans ?_ (hΦ W _ ⟨W, le_rfl⟩ s).symm)
      simp only [restrictSections_self]
  · let I := {W : G.left.Opens // IsAffineOpen W ∧ W ≤ U}
    choose c hc using fun W : I => (haff W.1 W.2.1).2
      (vectorFieldDerivation (restrictVectorField W.2.2 Q))
    have hcQ : ∀ (W : I), Φ W.1 (c W) = restrictVectorField W.2.2 Q :=
      fun W => vectorFieldDerivation_injective W.2.1 (hc W)
    have hcompat : ∀ (W : I) (W' : G.left.Opens) (hW' : IsAffineOpen W') (h : W' ≤ W.1) i,
        restrictSections G h (c W i) = c ⟨W', hW', h.trans W.2.2⟩ i := fun W W' hW' h i =>
      congrFun ((haff W' hW').1 (a₁ := fun i => restrictSections G h (c W i)) (by
        dsimp only
        rw [hcQ ⟨W', hW', h.trans W.2.2⟩]
        refine Derivation.ext fun s => ?_
        have e := congrArg (fun Q : vectorFields G W.1 => Q.1.1 ⟨W', h⟩ s) (hcQ W)
        refine (hΦ W' _ ⟨W', le_rfl⟩ s).trans (Eq.trans ?_ ((hΦ W.1 _ ⟨W', h⟩ s).symm.trans e))
        simp only [restrictSections_self])) i
    have hglue : ∀ i, ∃ t : Γ(G.left, U), ∀ W : I, restrictSections G W.2.2 t = c W i := fun i => by
      refine (G.left.sheaf.existsUnique_gluing' (fun W : I => W.1) U (fun W => homOfLE W.2.2)
        (fun x hx => ?_) (fun W => c W i) fun W W' => ?_).exists
      · obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.1 G.left.isBasis_affineOpens hx
        exact Opens.mem_iSup.2 ⟨⟨W, hW, hWU⟩, hxW⟩
      · change restrictSections G (inf_le_left : W.1 ⊓ W'.1 ≤ W.1) _ =
          restrictSections G (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1) _
        refine eq_of_forall_affine fun W'' h hW'' => ?_
        rw [restrictSections_restrictSections, restrictSections_restrictSections,
          hcompat W W'' hW'', hcompat W' W'' hW'']
    choose t ht using hglue
    refine ⟨t, vectorFields_ext_affine fun W hWU hW s => ?_⟩
    have e := congrArg (fun Q : vectorFields G W => Q.1.1 ⟨W, le_rfl⟩ s) (hcQ ⟨W, hW, hWU⟩)
    refine (hΦ U t ⟨W, hWU⟩ s).trans (Eq.trans ?_ ((hΦ W _ ⟨W, le_rfl⟩ s).symm.trans e))
    simp only [restrictSections_self, ← ht _ ⟨W, hW, hWU⟩]

/-- Global vector fields which give a basis of the derivations of every affine open give a basis
of the vector fields on every open. -/
theorem globalFrame_bijective_of_affine {n : ℕ} (P : Fin n → vectorFields G ⊤)
    (haff : ∀ W : G.left.Opens, IsAffineOpen W → Function.Bijective fun a : Fin n → Γ(G.left, W) =>
      vectorFieldDerivation (∑ i, a i • restrictVectorField (le_top : W ≤ ⊤) (P i)))
    (U : G.left.Opens) : Function.Bijective fun a : Fin n → Γ(G.left, U) =>
      ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i) :=
  bijective_of_affine (fun _ a => sum_restrictVectorField_apply P a) haff U

variable [GrpObj G]

/-- The cotangent space at the identity has a finite basis, seen in some affine chart. -/
theorem exists_cotangentChart [LocallyOfFiniteType G.hom] :
    ∃ (U : G.left.Opens) (hU : IsAffineOpen U) (ε : Γ(G.left, U) →ₐ[k] k) (n : ℕ),
      letI := ε.toRingHom.toAlgebra
      Nonempty (Module.Basis (Fin n) k (k ⊗[Γ(G.left, U)] Ω[Γ(G.left, U)⁄k])) ∧
        (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ε).op ≫ affineChart hU = 1 := by
  let x : (Spec (CommRingCat.of k)) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨U, (hU : IsAffineOpen U), rfl⟩, hxU, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G).left x))
      isOpen_univ
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hU
    (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G) fun y => by
      rwa [show y = x from @Subsingleton.elim (PrimeSpectrum k) _ y x]
  let := φ.hom.toRingHom.toAlgebra
  have hft : (G.hom.appLE ⊤ U (le_top.trans_eq G.hom.preimage_top.symm)).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE G.hom (isAffineOpen_top _) hU _
  have : Algebra.FiniteType k Γ(G.left, U) := RingHom.finiteType_algebraMap.1 <|
    hft.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact ⟨U, hU, φ.hom, _, ⟨Module.finBasis k _⟩, hφ⟩

/-- On an affine open the derivations are the combinations of the invariant ones. -/
theorem invariant_bijective_affine {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
    [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
    (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G)
    [IsOpenImmersion j₀.left] (h₀ : chartPoint k B₀ j₀ = 1) (P : Fin n → vectorFields G ⊤)
    (hP : ∀ (i : Fin n) (W : G.left.Opens) (hW : IsAffineOpen W) (s : Γ(G.left, W)),
      haveI := isOpenImmersion_affineChart hW
      (P i).1.1 ⟨W, le_top⟩ s = invariantDerivation (B := Γ(G.left, W)) (affineChart hW)
        (tangentOfDerivation j₀ h₀ (cotangentCoord b i)) s)
    {W : G.left.Opens} (hW : IsAffineOpen W) :
    Function.Bijective fun a : Fin n → Γ(G.left, W) =>
      vectorFieldDerivation (∑ i, a i • restrictVectorField (le_top : W ≤ ⊤) (P i)) := by
  let φ : B₀ →ₐ[k] Γ(G.left, W) :=
    (Algebra.ofId k Γ(G.left, W)).comp (IsScalarTower.toAlgHom k B₀ k)
  let : Algebra B₀ Γ(G.left, W) := φ.toRingHom.toAlgebra
  have : IsScalarTower k B₀ Γ(G.left, W) := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower B₀ k Γ(G.left, W) := IsScalarTower.of_algebraMap_eq' rfl
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, W))) ⟶ G := affineChart hW
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hW
  have h := invariantDerivation_sum_bijective b j j₀ h₀ Γ(G.left, W)
  convert h using 1
  funext a
  refine Derivation.ext fun s => ?_
  refine (sum_restrictVectorField_apply P a ⟨W, le_rfl⟩ s).trans ?_
  rw [derivation_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictSections_self, hP i W hW s]
  exact mul_comm _ _

/-- Global vector fields restricting to a basis of the vector fields on every open, commuting if
the group is commutative. -/
theorem exists_globalFrame [LocallyOfFiniteType G.hom] :
    ∃ (n : ℕ) (P : Fin n → vectorFields G ⊤),
      (∀ U : G.left.Opens, Function.Bijective fun a : Fin n → Γ(G.left, U) =>
        ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i)) ∧
      (IsCommMonObj G → ∀ i j, vectorFieldBracket (P i) (P j) = 0) := by
  obtain ⟨U₀, hU₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := G)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(G.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U₀))) ⟶ G :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(G.left, U₀) j₀ = 1 := hε
  let v := fun i => tangentOfDerivation j₀ h₀ (cotangentCoord b i)
  choose P hP using fun i => exists_invariantVectorField (v i)
  refine ⟨n, P, fun U => ?_, fun _ i j => lie_eq_zero_of_invariant (v i) (v j) (hP i) (hP j)⟩
  exact globalFrame_bijective_of_affine P
    (fun W hW => invariant_bijective_affine b j₀ h₀ P hP hW) U

end ClassicalLanglands

end
