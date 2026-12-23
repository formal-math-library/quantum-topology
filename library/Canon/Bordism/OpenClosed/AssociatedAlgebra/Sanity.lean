/-
Tests of the algebra associated to an open-closed TQFT.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra.Sanity
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.GeneratorValues
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.Reconstruction
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The associated algebra: tests

The associated algebra is determined up to isomorphism, and the trivial theory has the scalars
with unit forms. The data of a theory with an associated algebra are multiplicative along the
zipper, central, cyclic and satisfy the Cardy condition, and the algebra of square matrices comes from a theory whose open product
does not commute.
-/

namespace OpenClosedTQFT.AssociatedAlgebraSanity

open CategoryTheory MonoidalCategory Module OpenClosedWord

universe u

noncomputable section Tests

variable {k : Type u} [Field k] (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k))
  (K L : OpenClosed.KnowledgeableAlgebra.{u, u} k)

theorem unique_up_to_iso (hK : HasAssociatedAlgebra Z K) (hL : HasAssociatedAlgebra Z L) :
    Nonempty (K.Iso L) := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hK
  obtain ⟨φ', ψ', g1, g2, g3, g4, g5, g6, g7, -⟩ := hL
  refine ⟨{
    closedEquiv := AlgEquiv.ofLinearEquiv (φ.symm.trans φ') ?_ fun a b => ?_
    openEquiv := AlgEquiv.ofLinearEquiv (ψ.symm.trans ψ') ?_ fun a b => ?_
    form_closedEquiv := fun c => ?_
    openCounit_openEquiv := fun a => ?_
    toOpen_comm := fun c => ?_ }⟩
  · rw [LinearEquiv.trans_apply, (φ.symm_apply_eq).2 h2.symm, g2]
  · obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    rw [← h1]
    simp [g1]
  · rw [LinearEquiv.trans_apply, (ψ.symm_apply_eq).2 h5.symm, g5]
  · obtain ⟨x, rfl⟩ := ψ.surjective a
    obtain ⟨y, rfl⟩ := ψ.surjective b
    rw [← h4]
    simp [g4]
  · obtain ⟨x, rfl⟩ := φ.surjective c
    simp [h3, g3]
  · obtain ⟨x, rfl⟩ := ψ.surjective a
    simp [h6, g6]
  · obtain ⟨x, rfl⟩ := φ.surjective c
    simp [← h7, g7]

theorem of_iso (i : K.Iso L) (hK : HasAssociatedAlgebra Z K) : HasAssociatedAlgebra Z L := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hK
  refine ⟨φ.trans i.closedEquiv.toLinearEquiv, ψ.trans i.openEquiv.toLinearEquiv, ?_⟩
  refine ⟨fun x y => by simp [h1], by simp [h2], fun x => by simp [i.form_closedEquiv, h3],
    fun a b => by simp [h4], by simp [h5], fun a => by simp [i.openCounit_openEquiv, h6],
    fun x => by simp [h7, i.toOpen_comm],
    fun a => by simp [h8, toClosed_equiv i]⟩

theorem finite_closed (hK : HasAssociatedAlgebra Z K) : FiniteDimensional k ((ofFiniteDimensional Z).obj circle) := by
  obtain ⟨φ, -⟩ := hK
  have := K.closedAlgebra.isFrobeniusForm.finite
  exact Module.Finite.equiv φ.symm

theorem finrank_open (hK : HasAssociatedAlgebra Z K) :
    finrank k ((ofFiniteDimensional Z).obj interval) = finrank k K.openAlgebra := by
  obtain ⟨-, ψ, -⟩ := hK
  exact ψ.finrank_eq

theorem closedMul_comm (hK : HasAssociatedAlgebra Z K) (x y : (ofFiniteDimensional Z).obj circle) :
    (ofFiniteDimensional Z).closedMul x y = (ofFiniteDimensional Z).closedMul y x := by
  obtain ⟨φ, -, h1, -⟩ := hK
  exact φ.injective (by rw [h1, h1, mul_comm])

theorem closedToOpen_closedUnit (hK : HasAssociatedAlgebra Z K) :
    (ofFiniteDimensional Z).closedToOpen (ofFiniteDimensional Z).closedUnit =
      (ofFiniteDimensional Z).openUnit := by
  obtain ⟨φ, ψ, -, h2, -, -, h5, -, h7, -⟩ := hK
  exact ψ.injective (by rw [h7, h2, map_one, h5])

/-- The zipper is multiplicative on the states. -/
theorem closedToOpen_closedMul (hK : HasAssociatedAlgebra Z K)
    (x y : (ofFiniteDimensional Z).obj circle) :
    (ofFiniteDimensional Z).closedToOpen ((ofFiniteDimensional Z).closedMul x y) =
      (ofFiniteDimensional Z).openMul ((ofFiniteDimensional Z).closedToOpen x)
        ((ofFiniteDimensional Z).closedToOpen y) := by
  obtain ⟨φ, ψ, h1, -, -, h4, -, -, h7, -⟩ := hK
  exact ψ.injective (by rw [h7, h1, map_mul, h4, h7, h7])

theorem form_one_eq_closedCounit (hK : HasAssociatedAlgebra Z K) :
    K.closedAlgebra.form 1 =
      (ofFiniteDimensional Z).closedCounit (ofFiniteDimensional Z).closedUnit := by
  obtain ⟨φ, -, -, h2, h3, -⟩ := hK
  rw [← h2, h3]

theorem openCounit_one_eq (hK : HasAssociatedAlgebra Z K) :
    K.openCounit 1 = (ofFiniteDimensional Z).openCounit (ofFiniteDimensional Z).openUnit := by
  obtain ⟨-, ψ, -, -, -, -, h5, h6, -⟩ := hK
  rw [← h5, h6]

/-- The open-to-closed map of the algebra is adjoint to the zipper on the states. -/
theorem cozipper_adjoint (hK : HasAssociatedAlgebra Z K) (a : (ofFiniteDimensional Z).obj interval)
    (c : (ofFiniteDimensional Z).obj circle) :
    (ofFiniteDimensional Z).closedCounit ((ofFiniteDimensional Z).closedMul
        (((ofFiniteDimensional Z).map cozipperHom).hom a) c) =
      (ofFiniteDimensional Z).openCounit ((ofFiniteDimensional Z).openMul a
        ((ofFiniteDimensional Z).closedToOpen c)) := by
  obtain ⟨φ, ψ, h1, -, h3, h4, -, h6, h7, h8⟩ := hK
  rw [← h3, h1, h8, K.adjoint_spec, ← h7, ← h4, h6]

/-- The zipper has central values and the open form is cyclic. -/
theorem central_and_cyclic (hK : HasAssociatedAlgebra Z K)
    (c : (ofFiniteDimensional Z).obj circle) (a b : (ofFiniteDimensional Z).obj interval) :
    (ofFiniteDimensional Z).openMul ((ofFiniteDimensional Z).closedToOpen c) a =
        (ofFiniteDimensional Z).openMul a ((ofFiniteDimensional Z).closedToOpen c) ∧
      (ofFiniteDimensional Z).openCounit ((ofFiniteDimensional Z).openMul a b) =
        (ofFiniteDimensional Z).openCounit ((ofFiniteDimensional Z).openMul b a) := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hK
  exact ⟨ψ.injective (by rw [h4, h4, h7, K.central]),
    (IsDataIso.mk h1 h2 h3 h4 h5 h6 h7).openCounit_comm a b⟩

/-- The Cardy condition holds with the image of the zipper read backwards as the adjoint map. -/
theorem cardy (hK : HasAssociatedAlgebra Z K) (n : ℕ)
    (e : Basis (Fin n) k ((ofFiniteDimensional Z).obj interval)) :
    ∃ e' : Basis (Fin n) k ((ofFiniteDimensional Z).obj interval),
      (∀ i j, (ofFiniteDimensional Z).openCounit ((ofFiniteDimensional Z).openMul (e' i) (e j)) =
        if i = j then 1 else 0) ∧
      ∀ a, (ofFiniteDimensional Z).closedToOpen (((ofFiniteDimensional Z).map cozipperHom).hom a) =
        ∑ j, (ofFiniteDimensional Z).openMul ((ofFiniteDimensional Z).openMul (e j) a) (e' j) := by
  have hadj := cozipper_adjoint Z K hK
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hK
  exact (IsDataIso.mk h1 h2 h3 h4 h5 h6 h7).cardy _ hadj n e

/-- Every knowledgeable Frobenius algebra is associated to some theory. -/
theorem exists_theory : ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
    HasAssociatedAlgebra Z K :=
  exists_hasAssociatedAlgebra_of_isFree
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) ((Category.id_comp _).trans (Category.comp_id _))
    planarGenerators.isFree K

/-- The associated algebra carries the whole theory, the two comultiplications with it: two
theories with the same algebra are isomorphic by a monoidal natural isomorphism. -/
theorem determines_theory {Z' : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k)}
    (hZ : HasAssociatedAlgebra Z K) (hZ' : HasAssociatedAlgebra Z' K) : Nonempty (Z ≅ Z') :=
  nonempty_iso_of_hasAssociatedAlgebra
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) planarGenerators.isFree hZ hZ'

/-- The scalars with forms `1` and `1`. -/
def scalars : OpenClosed.KnowledgeableAlgebra.{u, u} k where
  closedAlgebra :=
    { carrier := k
      form := LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx =>
        hI x hx⟩ }
  openAlgebra := k
  openCounit := LinearMap.id
  isNondegenerateTrace :=
    { map_commutator := fun a b => by simp [mul_comm]
      bijective := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩ }
  toOpen := AlgHom.id k k
  central c a := mul_comm _ _
  toClosed := LinearMap.id
  adjoint_spec a c := rfl
  cardy n e e' h a := by
    have hn : n = 1 := by
      have := finrank_eq_card_basis e
      rw [finrank_self, Fintype.card_fin] at this
      exact this.symm
    subst hn
    have h0 : e 0 * e' 0 = 1 := by simpa using h 0 0
    change a = ∑ j, e j * a * e' j
    rw [Fin.sum_univ_one]
    linear_combination (-a) * h0

/-- The trivial theory. -/
def trivialTheory (k : Type u) [Field k] :
    BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k) :=
  ⟨𝟙_ (CompactOrientedCurve ⥤ FGModuleCat.{u} k), inferInstance⟩

theorem trivialTheory_hasAssociatedAlgebra :
    HasAssociatedAlgebra (trivialTheory k) scalars :=
  ⟨LinearEquiv.refl k k, LinearEquiv.refl k k, fun _ _ => rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem trivialTheory_not_hasAssociatedAlgebra (h : finrank k K.openAlgebra ≠ 1) :
    ¬ HasAssociatedAlgebra (trivialTheory k) K := fun hK =>
  h ((finrank_open (trivialTheory k) K hK).symm.trans (finrank_self k))

/-- No open states, and the closed scalars with form `t` times the identity. -/
def closedScalars (t : k) (ht : t ≠ 0) : OpenClosed.KnowledgeableAlgebra.{u, u} k where
  closedAlgebra :=
    { carrier := k
      form := t • LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        simpa [ht] using hI x hx⟩ }
  openAlgebra := Fin 0 → k
  openCounit := 0
  isNondegenerateTrace :=
    { map_commutator := fun _ _ => rfl
      bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun f =>
        ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩ }
  toOpen := AlgHom.pi (A := fun _ : Fin 0 => k) fun i => i.elim0
  central _ _ := Subsingleton.elim _ _
  toClosed := 0
  adjoint_spec a c := by
    change t * ((0 : k) * c) = 0
    rw [zero_mul, mul_zero]
  cardy _ _ _ _ _ := Subsingleton.elim _ _

/-- Beside the trivial theory: for every `t ≠ 0` a theory without open states whose sphere has the
value `t`, and its algebra is not that of the trivial theory. -/
theorem exists_theory_sphere (t : k) (ht : t ≠ 0) :
    ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
      HasAssociatedAlgebra Z (closedScalars t ht) ∧
        finrank k ((ofFiniteDimensional Z).obj interval) = 0 ∧
          (ofFiniteDimensional Z).closedCounit (ofFiniteDimensional Z).closedUnit = t ∧
            ¬ HasAssociatedAlgebra (trivialTheory k) (closedScalars t ht) := by
  obtain ⟨Z, hZ⟩ := exists_theory (closedScalars t ht)
  have h0 : finrank k (closedScalars t ht).openAlgebra = 0 := by
    show finrank k (Fin 0 → k) = 0
    simp
  refine ⟨Z, hZ, (finrank_open Z _ hZ).trans h0,
    (form_one_eq_closedCounit Z _ hZ).symm.trans (mul_one t), ?_⟩
  exact trivialTheory_not_hasAssociatedAlgebra _ (by omega)

/-- The two by two matrices are associated to a theory whose open product does not commute. -/
theorem exists_theory_matrices :
    ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{0} ℂ),
      HasAssociatedAlgebra Z (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero) ∧
        finrank ℂ ((ofFiniteDimensional Z).obj interval) = 4 ∧
          ∃ a b, (ofFiniteDimensional Z).openMul a b ≠ (ofFiniteDimensional Z).openMul b a := by
  obtain ⟨Z, hZ⟩ := exists_theory (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero)
  refine ⟨Z, hZ, (finrank_open Z _ hZ).trans
    (OpenClosed.KnowledgeableAlgebraSanity.finrank_matrices 2 1 one_ne_zero), ?_⟩
  obtain ⟨φ, ψ, -, -, -, h4, -⟩ := hZ
  let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  refine ⟨ψ.symm x, ψ.symm y, fun h => ?_⟩
  have h' := congrArg ψ h
  rw [h4, h4] at h'
  erw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h'
  have h2 : (x * y) 0 0 = (y * x) 0 0 := congrFun₂ h' 0 0
  simp [x, y, Matrix.mul_apply] at h2

/-- With open form `s` and closed form `s ^ 2` on the scalars, the zipper read backwards sends the
open unit to `s⁻¹` times the closed unit, whereas the zipper sends the units to each other. -/
theorem exists_theory_cozipper_unit (s : ℂ) (hs : s ≠ 0) :
    ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{0} ℂ),
      HasAssociatedAlgebra Z (scalarData s hs) ∧
        ((ofFiniteDimensional Z).map cozipperHom).hom (ofFiniteDimensional Z).openUnit =
            s⁻¹ • (ofFiniteDimensional Z).closedUnit ∧
          (ofFiniteDimensional Z).closedToOpen (ofFiniteDimensional Z).closedUnit =
            (ofFiniteDimensional Z).openUnit := by
  obtain ⟨Z, hZ⟩ := exists_theory (scalarData s hs)
  refine ⟨Z, hZ, ?_, closedToOpen_closedUnit Z _ hZ⟩
  obtain ⟨φ, ψ, -, h2, -, -, h5, -, -, h8⟩ := hZ
  exact φ.injective (by rw [h8, h5, map_smul, h2]; rfl)

end Tests

end OpenClosedTQFT.AssociatedAlgebraSanity
