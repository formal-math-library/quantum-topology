import Canon.AlgebraicGeometry.Perverse.HomologyManifold
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.ZMod.Basic

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace HomologyManifoldSanity

/-- Locally constant of finite type (`Canon.AlgebraicGeometry.Perverse.Lisse`) implies locally
constant, for étale sheaves of `ℤ/ℓ^m`-modules. -/
theorem isLocallyConstant_of_isLocallyConstantFinite {X : AlgebraicGeometry.Scheme.{0}}
    {ℓ m : ℕ} (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod (ℓ ^ m))))
    (h : F.IsLocallyConstantFinite) : F.IsLocallyConstant := by
  intro U
  obtain ⟨S, hS, hF⟩ := h U
  exact ⟨S, hS, fun V f hf => by
    obtain ⟨M, -, hM⟩ := hF f hf
    exact ⟨M, hM⟩⟩

/-- Every section of a locally constant `ℤ/ℓ^m`-sheaf is killed by `ℓ^m`. -/
theorem pow_smul_eq_zero {X : AlgebraicGeometry.Scheme.{0}} {ℓ m : ℕ}
    (F : X.LocallyConstantEtaleSheaf ℓ m) (U : X.Etaleᵒᵖ) (x : F.obj.obj.obj U) :
    (ℓ ^ m) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ m)), ZMod.natCast_self, zero_smul]

/-- There are no maps `1 ⟶ 0` in the poset `0 ≤ 1`. -/
instance : Subsingleton (((1 : Fin 2) ⟶ 0) →₀ ZMod 2) :=
  ⟨fun _ _ => Finsupp.ext fun x => absurd (leOfHom x) (by decide)⟩

/-- The presheaf `U ↦ ℤ/2[Hom(U, 0)]` on the poset `0 ≤ 1`: `ℤ/2` at `0`, zero at `1`. -/
def toyPresheaf : (Fin 2)ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2) :=
  yoneda.obj (0 : Fin 2) ⋙ ModuleCat.free (ZMod 2)

/-- `toyPresheaf` as a sheaf for the trivial topology. -/
def toySheaf : Sheaf (⊥ : GrothendieckTopology (Fin 2)) (ModuleCat.{0} (ZMod 2)) :=
  ⟨toyPresheaf, Presheaf.isSheaf_bot _⟩

/-- For the trivial topology on the poset `0 ≤ 1`, the sheaf which is `ℤ/2` at `0` and zero at `1`
is not locally constant (only the maximal sieve covers `1`). -/
theorem not_isLocallyConstant_toySheaf : ¬ toySheaf.IsLocallyConstant := by
  intro h
  obtain ⟨S, hS, hF⟩ := h 1
  rw [GrothendieckTopology.bot_covering] at hS
  obtain ⟨M, ⟨e⟩⟩ := hF (𝟙 (1 : Fin 2)) (by rw [hS]; trivial)
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  let g : Over.mk f ⟶ Over.mk (𝟙 (1 : Fin 2)) := Over.homMk f
  let P := (Functor.const (Fin 2)ᵒᵖ).obj M
  have := isIso_toSheafify (⊥ : GrothendieckTopology (Fin 2)) (Presheaf.isSheaf_bot P)
  have nat := (toSheafify (⊥ : GrothendieckTopology (Fin 2)) P).naturality f.op
  have hmap : (sheafify (⊥ : GrothendieckTopology (Fin 2)) P).map f.op =
      inv ((toSheafify ⊥ P).app (op 1)) ≫ (toSheafify ⊥ P).app (op 0) := by
    rw [eq_comm, IsIso.inv_comp_eq, ← nat]
    exact (Category.id_comp _).symm
  have hC : IsIso ((((constantSheaf ⊥ (ModuleCat.{0} (ZMod 2))).obj M).over 1).obj.map g.op) := by
    change IsIso ((sheafify (⊥ : GrothendieckTopology (Fin 2)) P).map f.op)
    rw [hmap]
    infer_instance
  have hF' : IsIso ((toySheaf.over 1).obj.map g.op) :=
    (NatIso.isIso_map_iff ((sheafToPresheaf _ _).mapIso e) g.op).2 hC
  change IsIso (toyPresheaf.map f.op) at hF'
  have h1 : IsZero (toyPresheaf.obj (op 1)) :=
    ModuleCat.isZero_of_subsingleton (ModuleCat.of (ZMod 2) (((1 : Fin 2) ⟶ 0) →₀ ZMod 2))
  have h0 : IsZero (toyPresheaf.obj (op 0)) := h1.of_iso (asIso (toyPresheaf.map f.op)).symm
  have := ModuleCat.subsingleton_of_isZero h0
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ZMod 2))
    (this.elim (Finsupp.single (𝟙 (0 : Fin 2)) 1 : ((0 : Fin 2) ⟶ 0) →₀ ZMod 2) 0)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {k : Type u} [Field k]

/-- The complex with `F` in every degree and zero differentials. -/
def constComplex (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) :
    CochainComplex ((TopCat.of M).Sheaf (ModuleCat.{u} k)) ℤ where
  X _ := F
  d _ _ := 0

/-- A nonzero constructible sheaf repeated in every degree with zero differentials is not an
object of `Sh^naive`: its cohomology is unbounded. -/
theorem not_mem_constComplex (F : (TopCat.of M).Sheaf (ModuleCat.{u} k)) (hF : ¬ IsZero F)
    (_hc : TopCat.Sheaf.IsWhitneyConstructible (I := I) F) :
    ¬ TopCat.Sheaf.boundedWhitneyConstructibleComplexes I M k (constComplex F) := by
  rintro ⟨⟨a, b, ha, -⟩, -⟩
  have hex : (constComplex F).ExactAt (a - 1) :=
    ((constComplex F).isGE_iff a).1 ha (a - 1) (by omega)
  exact hF (ShortComplex.Exact.isZero_of_both_zeros hex rfl rfl)

/-- Every acyclic complex is an object of `Sh^naive`, given that zero sheaves are constructible:
the condition is on cohomology, not on the terms. -/
theorem mem_of_exactAt (h0 : ∀ G : (TopCat.of M).Sheaf (ModuleCat.{u} k), IsZero G →
      TopCat.Sheaf.IsWhitneyConstructible (I := I) G)
    (K : CochainComplex ((TopCat.of M).Sheaf (ModuleCat.{u} k)) ℤ) (hK : ∀ i, K.ExactAt i) :
    TopCat.Sheaf.boundedWhitneyConstructibleComplexes I M k K :=
  ⟨⟨0, 0, (K.isGE_iff 0).2 fun i _ => hK i, (K.isLE_iff 0).2 fun i _ => hK i⟩,
    fun i => h0 _ (hK i).isZero_homology⟩

end HomologyManifoldSanity
