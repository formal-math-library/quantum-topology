import Canon.AlgebraicGeometry.Group.Affine.Examples
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Split tori in general linear groups

A criterion for a morphism of affine group schemes to be a closed embedding, and the dimensions of
the split tori in `GL(n)` over a field in which `2` is not zero: the diagonal matrices are a split
torus of dimension `n`, and there is none of larger dimension, since a commutative group of
involutions in `GL(n)` has at most `2 ^ n` elements.

## Main results

* `ComplementaryLemmas.InnerTwist.isClosedEmbedding_of_forall`: the criterion.
* `ComplementaryLemmas.InnerTwist.card_le_two_pow`: commutative groups of involutions.
* `ComplementaryLemmas.InnerTwist.isClosedEmbedding_diagonalHom`: the torus of diagonal matrices.
* `ComplementaryLemmas.InnerTwist.le_of_closedSubgroup_generalLinear`: the bound for the split tori.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme

namespace ComplementaryLemmas.InnerTwist

section ClosedEmbedding

variable {k : Type u} [CommRing k] {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]

/-- A morphism `f` is a closed embedding if a point of `H` over `A` comes from a subalgebra as soon
as its image in `G` does. -/
theorem isClosedEmbedding_of_forall (f : H ⟶ G)
    (hf : ∀ {S A : CommAlgCat.{u} k} (j : S ⟶ A), Function.Injective j.hom →
      ∀ (h : H.obj A) (g : G.obj S), (G.map j).hom g = (f.app A).hom h →
        ∃ h' : H.obj S, (H.map j).hom h' = h) :
    AffineGroupScheme.IsClosedEmbedding f := by
  let cH := (H ⋙ forget GrpCat).corepresentableBy
  let cG := (G ⋙ forget GrpCat).corepresentableBy
  let c := comorphism (Functor.whiskerRight f (forget GrpCat))
  let S : CommAlgCat.{u} k := .of k c.hom.range
  let j : S ⟶ (H ⋙ forget GrpCat).coreprX := CommAlgCat.ofHom c.hom.range.val
  let c' : (G ⋙ forget GrpCat).coreprX ⟶ S := CommAlgCat.ofHom c.hom.rangeRestrict
  have hc : c' ≫ j = c := rfl
  obtain ⟨h', hh'⟩ := hf j Subtype.val_injective (cH.homEquiv (𝟙 _)) (cG.homEquiv c') <| by
    refine (cG.homEquiv_comp j c').symm.trans ?_
    rw [hc]
    exact Equiv.apply_symm_apply _ _
  have he : cH.homEquiv.symm h' ≫ j = 𝟙 _ := cH.homEquiv.injective <| by
    rw [cH.homEquiv_comp, Equiv.apply_symm_apply]
    exact hh'
  intro a
  obtain ⟨b, hb⟩ := ((cH.homEquiv.symm h').hom a).2
  exact ⟨b, hb.trans (congrArg (fun e => e.hom a) he)⟩

end ClosedEmbedding

section Involutions

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A commutative group of involutions of a vector space of dimension `n` has at most `2 ^ n`
elements. -/
theorem card_le_two_pow {G : Type*} [CommGroup G] (h2 : (2 : K) ≠ 0)
    (f : G →* End K V) (hf : Function.Injective f) (hG : ∀ g : G, g * g = 1) :
    Nat.card G ≤ 2 ^ finrank K V := by
  classical
  have hsq (g : G) (v : V) : f g (f g v) = v := by
    rw [← End.mul_apply, ← map_mul, hG, map_one, End.one_apply]
  have hcomm (g h : G) : Commute (f g) (f h) := by
    rw [commute_iff_eq, ← map_mul, mul_comm, map_mul]
  have hss (g : G) : (f g).IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ 2 - Polynomial.C 1)
      (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast h2) one_ne_zero).squarefree ?_
    ext v
    simp [pow_two, hsq]
  have heig (g : G) (μ : K) {v : V} (hv : v ∈ (f g).maxGenEigenspace μ) : f g v = μ • v := by
    rw [(hss g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hv
    exact End.mem_eigenspace_iff.1 hv
  let W (χ : G → K) : Submodule K V := ⨅ g, (f g).maxGenEigenspace (χ g)
  have hW (χ : G → K) {v : V} (hv : v ∈ W χ) (g : G) : f g v = χ g • v :=
    heig g _ ((Submodule.mem_iInf _).1 hv g)
  have hind : iSupIndep W := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    fun g h φ => End.mapsTo_maxGenEigenspace_of_comm (hcomm h g) φ
  have htop : ⨆ χ, W χ = ⊤ := by
    refine End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
      (fun g h φ => End.mapsTo_maxGenEigenspace_of_comm (hcomm h g) φ) fun g => ?_
    rw [eq_top_iff]
    intro v _
    have h1 : v + f g v ∈ (f g).maxGenEigenspace 1 :=
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (by
        rw [map_add, hsq, one_smul, add_comm]))
    have h1' : v - f g v ∈ (f g).maxGenEigenspace (-1) :=
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (by
        rw [map_sub, hsq, neg_one_smul, neg_sub]))
    have e : v = (2 : K)⁻¹ • ((v + f g v) + (v - f g v)) := by
      rw [add_add_sub_cancel, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.mem_iSup_of_mem 1 h1)
      (Submodule.mem_iSup_of_mem (-1) h1'))
  let _ : Fintype {χ // W χ ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  have hsign (χ : G → K) (hχ : W χ ≠ ⊥) (g : G) : χ g = 1 ∨ χ g = -1 := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hχ
    have h := hsq g v
    rw [hW _ hv, map_smul, hW _ hv, smul_smul] at h
    exact mul_self_eq_one_iff.1 (smul_left_injective K hv0 (h.trans (one_smul K v).symm))
  have hinj : Function.Injective fun (g : G) (χ : {χ // W χ ≠ ⊥}) => decide (χ.1 g = 1) := by
    intro g h hgh
    refine hf (LinearMap.eqLocus_eq_top.1 (eq_top_iff.2 (htop.ge.trans (iSup_le fun χ v hv => ?_))))
    rw [LinearMap.mem_eqLocus, hW _ hv, hW _ hv]
    by_cases hχ : W χ = ⊥
    · rw [hχ, Submodule.mem_bot] at hv
      rw [hv, smul_zero, smul_zero]
    · have hd : χ g = 1 ↔ χ h = 1 := decide_eq_decide.1 (congrFun hgh ⟨χ, hχ⟩)
      rcases hsign χ hχ g with hg | hg
      · rw [hg, hd.1 hg]
      · rcases hsign χ hχ h with hh | hh
        · rw [hh, hd.2 hh]
        · rw [hg, hh]
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact Nat.pow_le_pow_right two_pos hind.subtype_ne_bot_le_finrank

/-- A commutative group of involutions in `GL(n)` has at most `2 ^ n` elements. -/
theorem card_le_two_pow_of_generalLinear {n : ℕ} {G : Type*} [CommGroup G] (h2 : (2 : K) ≠ 0)
    (f : G →* Matrix.GeneralLinearGroup (Fin n) K) (hf : Function.Injective f)
    (hG : ∀ g : G, g * g = 1) :
    Nat.card G ≤ 2 ^ n := by
  have h := card_le_two_pow (V := Fin n → K) h2
    (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp ((Units.coeHom _).comp f))
    (Matrix.toLinAlgEquiv'.injective.comp (Units.val_injective.comp hf)) hG
  rwa [finrank_fin_fun] at h

end Involutions

section GeneralLinear

/-- The coordinate ring of `GL(n)`. -/
def generalLinearCorep (k : Type u) [CommRing k] (n : ℕ) :
    (generalLinear k n ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (Module.GeneralLinearBasis.CoordRing k n)) where
  homEquiv {R} := ⟨fun f => Module.GeneralLinearBasis.points k n R f.hom,
    fun g => CommAlgCat.ofHom ((Module.GeneralLinearBasis.points k n R).symm g),
    fun f => CommAlgCat.hom_ext ((Module.GeneralLinearBasis.points k n R).symm_apply_apply f.hom),
    fun g => (Module.GeneralLinearBasis.points k n R).apply_symm_apply g⟩
  homEquiv_comp _ _ := Units.ext rfl

instance (k : Type u) [CommRing k] (n : ℕ) :
    (generalLinear k n ⋙ forget GrpCat).IsCorepresentable :=
  (generalLinearCorep k n).isCorepresentable

/-- The diagonal matrices with units on the diagonal. -/
def diagonalUnits (n : ℕ) (R : Type*) [CommRing R] : (Fin n → Rˣ) →* GL (Fin n) R :=
  (Units.map (Matrix.diagonalRingHom (Fin n) R).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin n => R)).symm.toMonoidHom

/-- The diagonal matrices in `GL(n)`. -/
def diagonalHom (k : Type u) [CommRing k] (n : ℕ) : splitTorus k n ⟶ generalLinear k n where
  app R := GrpCat.ofHom (diagonalUnits n R)
  naturality R S f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext ?_)
    exact (Matrix.diagonal_map (n := Fin n) (f := f.hom) (map_zero f.hom)).symm

/-- The diagonal matrices form a split torus of dimension `n` in `GL(n)`. -/
theorem isClosedEmbedding_diagonalHom (k : Type u) [CommRing k] (n : ℕ) :
    AffineGroupScheme.IsClosedEmbedding (diagonalHom k n) := by
  refine isClosedEmbedding_of_forall _ fun {S A} j hj h g hg => ?_
  have e (i : Fin n) : j.hom (g.1 i i) = (h i).1 :=
    (congrArg (fun x : GL (Fin n) A => x.1 i i) hg).trans (Matrix.diagonal_apply_eq _ _)
  have e' (i : Fin n) : j.hom (g⁻¹.1 i i) = (h i)⁻¹.1 :=
    (congrArg (fun x : GL (Fin n) A => x⁻¹.1 i i) hg).trans (Matrix.diagonal_apply_eq _ _)
  have e1 (i : Fin n) : g.1 i i * g⁻¹.1 i i = 1 := hj <| by
    rw [map_mul, e, e', Units.mul_inv, map_one]
  refine ⟨fun i => ⟨g.1 i i, g⁻¹.1 i i, e1 i, (mul_comm _ _).trans (e1 i)⟩, ?_⟩
  exact funext fun i => Units.ext (e i)

/-- The involutions in a split torus of dimension `m`. -/
theorem le_of_injective_splitTorus {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n m : ℕ}
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (T : ClosedSubgroup G) (e : T.group ≅ splitTorus K m)
    (hG : ∀ f : (Fin m → ℤˣ) →* G.obj (.of K K), Function.Injective f → 2 ^ m ≤ 2 ^ n) :
    m ≤ n := by
  let R : CommAlgCat.{u} K := .of K K
  let s : (Fin m → ℤˣ) →* (Fin m → Kˣ) := (Units.map (Int.castRingHom K).toMonoidHom).compLeft _
  have hs : Function.Injective s := by
    suffices h : Function.Injective (Units.map (Int.castRingHom K).toMonoidHom) from h.comp_left
    intro a b hab
    have h : ((a : ℤ) : K) = ((b : ℤ) : K) := congrArg Units.val hab
    have h' : (-1 : K) ≠ 1 := fun h => h2 (by rw [← one_add_one_eq_two]; nth_rw 1 [← h]; ring)
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · exact absurd (by simpa using h.symm) h'
    · exact absurd (by simpa using h) h'
    · rfl
  have he : Function.Injective (e.inv.app R).hom := fun x y hxy => by
    have := congrArg (e.hom.app R).hom hxy
    rwa [← GrpCat.comp_apply, ← GrpCat.comp_apply, Iso.inv_hom_id_app, GrpCat.id_apply,
      GrpCat.id_apply] at this
  have := hG ((T.ι.app R).hom.comp ((e.inv.app R).hom.comp s))
    ((T.isClosedEmbedding.injective_app R).comp (he.comp hs))
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 this

/-- A split torus in `GL(n)` has dimension at most `n`. -/
theorem le_of_closedSubgroup_generalLinear {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n m : ℕ}
    (T : ClosedSubgroup (generalLinear K n)) (e : T.group ≅ splitTorus K m) : m ≤ n := by
  refine le_of_injective_splitTorus h2 T e fun f hf => ?_
  have h := card_le_two_pow_of_generalLinear h2 f hf fun g => funext fun i => Int.units_mul_self _
  rwa [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_units_int] at h

end GeneralLinear

end ComplementaryLemmas.InnerTwist
