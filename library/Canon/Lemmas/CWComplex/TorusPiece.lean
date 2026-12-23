/-
Based complexes of the circle and the torus for the gluing of torsions.
-/
import Canon.Lemmas.CWComplex.CoveringBaseChange
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.Torsion.ConeTorsion
import Canon.Lemmas.Torsion.ExtendScalarsComp
import Canon.Lemmas.Torsion.ThreeTerm
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The circle and the torus as pieces of a gluing

Let `q : F → A` be a covering with commutative group `G`, where `A` is the product of the circle
or of the torus with a contractible space, as for a solid torus.  Through a lift of the universal
covering of `A` the group ring complexes of the line and of the plane become based free complexes
over `ℤ[G]` with a map to the singular chains of `F` bijective on homology.  Their torsion after a
homomorphism `φ` to a field is `(φ t - 1)⁻¹` for the circle, `t` the monodromy of the generator,
and `-1` for the torus unless `φ` is trivial on both monodromies.  These are the inputs of
`Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_div_of_shortExact` for tori and solid tori.

## Main results

* `GroupRing.exists_resolution_infiniteCyclic`, `GroupRing.exists_resolution_latticeTwo`: the
  free resolutions of `ℤ` and their torsions.
* `Topology.RelCWComplex.exists_circlePiece`, `Topology.RelCWComplex.exists_torusPiece`: the
  based complexes of the two pieces.
-/

open CategoryTheory Topology

universe u

/-- A quotient covering map stays one when the group is replaced by an isomorphic group. -/
theorem IsQuotientCoveringMap.compHom_mulEquiv {E X G G' : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [Group G'] {p : E → X}
    (hp : IsQuotientCoveringMap p G) (f : G' ≃* G) :
    @IsQuotientCoveringMap E X _ _ p G' _ (MulAction.compHom E f.toMonoidHom) := by
  let _ := MulAction.compHom E f.toMonoidHom
  exact
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_smul := fun g => hp.continuous_const_smul (f g)
      apply_eq_iff_mem_orbit := by
        intro a b
        rw [hp.apply_eq_iff_mem_orbit]
        constructor
        · rintro ⟨g, hg⟩
          refine ⟨f.symm g, ?_⟩
          change f (f.symm g) • b = a
          rw [f.apply_symm_apply]
          exact hg
        · rintro ⟨g, hg⟩
          exact ⟨f g, hg⟩
      disjoint := fun e => by
        obtain ⟨U, hU, hd⟩ := hp.disjoint e
        exact ⟨U, hU, fun g hg => f.injective ((hd (f g) hg).trans (map_one f).symm)⟩ }

/-- The componentwise action of a product of monoids on a product. -/
@[reducible]
def MulAction.prodMap (G G' E E' : Type*) [Monoid G] [Monoid G'] [MulAction G E] [MulAction G' E'] :
    MulAction (G × G') (E × E') where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul G x.1) (one_smul G' x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

/-- The product of two quotient covering maps is a quotient covering map for the product group. -/
theorem IsQuotientCoveringMap.prodMap {E X G E' X' G' : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [TopologicalSpace E'] [TopologicalSpace X']
    [Group G'] [MulAction G' E'] {p : E → X} {p' : E' → X'} (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') :
    @IsQuotientCoveringMap (E × E') (X × X') _ _ (Prod.map p p') (G × G') _
      (MulAction.prodMap G G' E E') := by
  let _ := MulAction.prodMap G G' E E'
  exact
    { toIsQuotientMap := (hp.isOpenQuotientMap.prodMap hp'.isOpenQuotientMap).isQuotientMap
      continuous_const_smul := fun g =>
        ((hp.continuous_const_smul g.1).comp continuous_fst).prodMk
          ((hp'.continuous_const_smul g.2).comp continuous_snd)
      apply_eq_iff_mem_orbit := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        rw [Prod.map_apply, Prod.map_apply, Prod.ext_iff]
        constructor
        · rintro ⟨h, h'⟩
          obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h
          obtain ⟨g', hg'⟩ := hp'.apply_eq_iff_mem_orbit.1 h'
          exact ⟨(g, g'), Prod.ext hg hg'⟩
        · rintro ⟨g, hg⟩
          exact ⟨hp.apply_eq_iff_mem_orbit.2 ⟨g.1, congrArg Prod.fst hg⟩,
            hp'.apply_eq_iff_mem_orbit.2 ⟨g.2, congrArg Prod.snd hg⟩⟩
      disjoint := by
        rintro ⟨e, e'⟩
        obtain ⟨U, hU, hd⟩ := hp.disjoint e
        obtain ⟨U', hU', hd'⟩ := hp'.disjoint e'
        refine ⟨U ×ˢ U', prod_mem_nhds hU hU', ?_⟩
        rintro ⟨g, g'⟩ ⟨_, ⟨⟨x, x'⟩, hx, rfl⟩, hx'⟩
        exact Prod.ext (hd g ⟨_, ⟨x, hx.1, rfl⟩, hx'.1⟩) (hd' g' ⟨_, ⟨x', hx.2, rfl⟩, hx'.2⟩) }

namespace Torsion

/-- **The torsion of the complex of a square torus**: `K → K² → K` with matrices `(x y)` and
`(-y, x)` has torsion `-1` unless `x = y = 0`. -/
theorem acyclicTorsion_matrixComplex_square {K : Type u} [Field K]
    (M : ∀ i, Matrix (Fin (Nat.choose 2 i)) (Fin (Nat.choose 2 (i + 1))) K)
    (hM : ∀ i, M i * M (i + 1) = 0) {x y : K}
    (h₀ : M 0 = (!![x, y] : Matrix (Fin 1) (Fin 2) K))
    (h₁ : M 1 = (!![-y; x] : Matrix (Fin 2) (Fin 1) K)) (hxy : x ≠ 0 ∨ y ≠ 0) :
    acyclicTorsion (matrixComplex M hM) (matrixBasis M hM fun _ => Equiv.refl _) = -1 := by
  have hN : ∀ i, 3 < i → Nat.choose 2 i = 0 := fun i hi => Nat.choose_eq_zero_of_lt (by omega)
  have hsurj : Function.Surjective (M 0).mulVec := by
    rw [h₀]
    intro v
    rcases hxy with h | h
    · refine ⟨![v (0 : Fin 1) / x, 0], funext fun i => ?_⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show ∑ j : Fin 2,
        (!![x, y] : Matrix (Fin 1) (Fin 2) K) 0 j * (![v (0 : Fin 1) / x, 0] : Fin 2 → K) j = _
      simp [Fin.sum_univ_two, mul_div_cancel₀ _ h]
    · refine ⟨![0, v (0 : Fin 1) / y], funext fun i => ?_⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show ∑ j : Fin 2,
        (!![x, y] : Matrix (Fin 1) (Fin 2) K) 0 j * (![0, v (0 : Fin 1) / y] : Fin 2 → K) j = _
      simp [Fin.sum_univ_two, mul_div_cancel₀ _ h]
  have hinj : Function.Injective (M 2).mulVec := fun a b _ => funext fun j => Fin.elim0 j
  have key := fun (s₁ : Fin (Nat.choose 2 0) → Fin (Nat.choose 2 1))
      (s₂ : Fin 1 → Fin (Nat.choose 2 2)) =>
    acyclicTorsion_matrixComplex_mul_det_mul_det M hM hN (r := 1) rfl rfl hsurj hinj s₁ s₂
  generalize acyclicTorsion (matrixComplex M hM) (matrixBasis M hM fun _ => Equiv.refl _) = τ
    at key ⊢
  simp only [h₀, h₁] at key
  have key' : ∀ (s₁ : Fin 1 → Fin 2) (u : Fin 0 → Fin 1 → K),
      u = (fun a i => M 2 i a) →
      τ * ((!![x, y] : Matrix (Fin 1) (Fin 2) K).submatrix id s₁).det *
          (appendSingleMatrix (p := 0) (q := 1) (n := 1) rfl u ![(0 : Fin 1)]).det =
        (appendSingleMatrix (p := 1) (q := 1) (n := 2) rfl
          (fun a i => (!![-y; x] : Matrix (Fin 2) (Fin 1) K) i (![(0 : Fin 1)] a)) s₁).det :=
    fun s₁ u hu => hu ▸ key s₁ ![(0 : Fin 1)]
  rcases hxy with h | h
  · have e : τ * x = -x := by
      simpa [appendSingleMatrix, Matrix.det_fin_two, Fin.addCases]
        using key' ![(0 : Fin 2)] _ rfl
    exact mul_right_cancel₀ h (by linear_combination e)
  · have e : τ * y = -y := by
      simpa [appendSingleMatrix, Matrix.det_fin_two, Fin.addCases]
        using key' ![(1 : Fin 2)] _ rfl
    exact mul_right_cancel₀ h (by linear_combination e)

end Torsion

namespace GroupRing

variable {π : Type u} [CommGroup π]

/-- A sequence of matrices over a group ring whose sequences of coordinates, augmented at the one
coordinate of degree `0`, is exact resolves `ℤ`. -/
theorem exists_augmentation_coordComplex {N : ℕ → ℕ}
    (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) (MonoidAlgebra ℤ π))
    (hM : ∀ i, M i * M (i + 1) = 0) (i₀ : Fin (N 0)) (hi₀ : ∀ i, i = i₀)
    (h₀ : ∀ x, GroupAlgebra.aug ℤ π ((M 0).mulVec x i₀) = 0)
    (hk : ∀ r, GroupAlgebra.aug ℤ π r = 0 → ∃ w, (M 0).mulVec w i₀ = r)
    (hex : ∀ n z, (M n).mulVec z = 0 → ∃ w, (M (n + 1)).mulVec w = z) :
    ∃ ε : (Torsion.coordComplex M hM).X 0 →+ ℤ,
      (∀ r x, ε (r • x) = GroupAlgebra.aug ℤ π r * ε x) ∧
      (∀ x, ε (((Torsion.coordComplex M hM).d 1 0).hom x) = 0) ∧
      (∀ x, ε x = 0 → ∃ w, ((Torsion.coordComplex M hM).d 1 0).hom w = x) ∧
      (∃ x, ε x = 1) ∧
      ∀ n z, ((Torsion.coordComplex M hM).d (n + 1) n).hom z = 0 →
        ∃ w, ((Torsion.coordComplex M hM).d (n + 2) (n + 1)).hom w = z := by
  refine ⟨{ toFun := fun x => GroupAlgebra.aug ℤ π (x i₀)
            map_zero' := map_zero _
            map_add' := fun _ _ => map_add _ _ _ },
    fun r x => map_mul (GroupAlgebra.aug ℤ π) _ _, fun x => ?_, fun x hx => ?_,
    ⟨fun _ => 1, map_one (GroupAlgebra.aug ℤ π)⟩, fun n z hz => ?_⟩
  · exact (congrArg (GroupAlgebra.aug ℤ π)
      (congrFun (Torsion.coordComplex_d_hom M hM 0 x) i₀)).trans (h₀ x)
  · obtain ⟨w, hw⟩ := hk _ hx
    refine ⟨w, (Torsion.coordComplex_d_hom M hM 0 w).trans (funext fun i => ?_)⟩
    rw [hi₀ i]
    exact hw
  · obtain ⟨w, hw⟩ := hex n z ((Torsion.coordComplex_d_hom M hM n z).symm.trans hz)
    exact ⟨w, (Torsion.coordComplex_d_hom M hM (n + 1) w).trans hw⟩

/-- **The resolution of the infinite cyclic group**, with its torsion. -/
theorem exists_resolution_infiniteCyclic {a : π} (ha : Function.Bijective fun k : ℤ => a ^ k) :
    ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ)
      (b : ∀ n, Module.Basis (Fin (Nat.choose 1 n)) (MonoidAlgebra ℤ π) (P.X n))
      (ε : P.X 0 →+ ℤ),
      (∀ r x, ε (r • x) = GroupAlgebra.aug ℤ π r * ε x) ∧
      (∀ x, ε ((P.d 1 0).hom x) = 0) ∧ (∀ x, ε x = 0 → ∃ w, (P.d 1 0).hom w = x) ∧
      (∃ x, ε x = 1) ∧
      (∀ n z, (P.d (n + 1) n).hom z = 0 → ∃ w, (P.d (n + 2) (n + 1)).hom w = z) ∧
      ∀ {K : Type u} [Field K] (ψ : MonoidAlgebra ℤ π →+* K),
        Torsion.acyclicTorsion (ExtendScalars.complex ψ P) (fun n => ExtendScalars.basis ψ (b n)) =
          (ψ (MonoidAlgebra.of ℤ π a) - 1)⁻¹ := by
  have hinf : ¬ IsOfFinOrder a := injective_zpow_iff_not_isOfFinOrder.1 ha.1
  set α := MonoidAlgebra.of ℤ π a - 1 with hα
  have hα₀ : α ∈ nonZeroDivisors (MonoidAlgebra ℤ π) :=
    of_sub_one_mem_nonZeroDivisors (R := ℤ) hinf
  let M : ∀ i, Matrix (Fin (Nat.choose 1 i)) (Fin (Nat.choose 1 (i + 1))) (MonoidAlgebra ℤ π) :=
    fun i => match i with
    | 0 => (!![α] : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ π))
    | _ + 1 => 0
  have hN : ∀ i, 2 ≤ i → Nat.choose 1 i = 0 := fun i hi => Nat.choose_eq_zero_of_lt (by omega)
  have hM : ∀ i, M i * M (i + 1) = 0 := fun i => Matrix.mul_zero _
  have hd₀ : ∀ x : Fin 1 → MonoidAlgebra ℤ π,
      (!![α] : Matrix (Fin 1) (Fin 1) _).mulVec x 0 = α * x 0 := fun x => by
    simp [Matrix.mulVec, dotProduct]
  have h₀ : ∀ x : Fin 1 → MonoidAlgebra ℤ π,
      GroupAlgebra.aug ℤ π ((!![α] : Matrix (Fin 1) (Fin 1) _).mulVec x 0) = 0 := fun x => by
    rw [hd₀, map_mul, hα, map_sub, map_one, MonoidAlgebra.of_apply, GroupAlgebra.aug_single,
      sub_self, zero_mul]
  have hk : ∀ r, GroupAlgebra.aug ℤ π r = 0 → ∃ w : Fin 1 → MonoidAlgebra ℤ π,
      (!![α] : Matrix (Fin 1) (Fin 1) _).mulVec w 0 = r := fun r hr => by
    obtain ⟨c, hc⟩ := of_sub_one_dvd_of_aug_eq_zero (g := a) (fun g => ha.2 g) hr
    exact ⟨fun _ => c, (hd₀ _).trans hc.symm⟩
  have hex₀ : ∀ z : Fin 1 → MonoidAlgebra ℤ π,
      (!![α] : Matrix (Fin 1) (Fin 1) _).mulVec z = 0 → z = 0 := fun z hz => by
    funext i
    rw [Subsingleton.elim i 0]
    have h : α * z 0 = 0 := (hd₀ z).symm.trans (congrFun hz 0)
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hα₀).1 h
  obtain ⟨ε, hε, hεd, hεk, hεs, hex⟩ := exists_augmentation_coordComplex M hM (0 : Fin 1)
    (fun i => Subsingleton.elim (α := Fin 1) i 0) h₀ hk (fun n z hz => ⟨0, by
      rw [Matrix.mulVec_zero]
      cases n with
      | zero => exact (hex₀ z hz).symm
      | succ k => exact funext fun i => (Fin.cast (hN (k + 1 + 1) (by omega)) i).elim0⟩)
  refine ⟨Torsion.coordComplex M hM, Torsion.coordBasis M hM, ε, hε, hεd, hεk, hεs, hex,
    fun {K} _ ψ => ?_⟩
  rw [(Torsion.acyclicTorsion_extendScalars_eq_matrixComplex ψ _ (Torsion.coordBasis M hM) 1
    (fun i hi => hN i hi)).2, Torsion.acyclicTorsion_matrixComplex _ _ _ hN rfl]
  congr 1
  rw [Torsion.basisMatrix_coordComplex]
  refine (Matrix.det_fin_one _).trans ?_
  show ψ α = _
  rw [hα, map_sub, map_one]

/-- **The resolution of the free abelian group of rank two**, with its torsion. -/
theorem exists_resolution_latticeTwo {a b : π}
    (hab : Function.Bijective fun k : ℤ × ℤ => a ^ k.1 * b ^ k.2) :
    ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ)
      (c : ∀ n, Module.Basis (Fin (Nat.choose 2 n)) (MonoidAlgebra ℤ π) (P.X n))
      (ε : P.X 0 →+ ℤ),
      (∀ r x, ε (r • x) = GroupAlgebra.aug ℤ π r * ε x) ∧
      (∀ x, ε ((P.d 1 0).hom x) = 0) ∧ (∀ x, ε x = 0 → ∃ w, (P.d 1 0).hom w = x) ∧
      (∃ x, ε x = 1) ∧
      (∀ n z, (P.d (n + 1) n).hom z = 0 → ∃ w, (P.d (n + 2) (n + 1)).hom w = z) ∧
      ∀ {K : Type u} [Field K] (ψ : MonoidAlgebra ℤ π →+* K),
        ψ (MonoidAlgebra.of ℤ π a) ≠ 1 ∨ ψ (MonoidAlgebra.of ℤ π b) ≠ 1 →
        Torsion.acyclicTorsion (ExtendScalars.complex ψ P) (fun n => ExtendScalars.basis ψ (c n)) =
          -1 := by
  set α := MonoidAlgebra.of ℤ π a - 1 with hα
  set β := MonoidAlgebra.of ℤ π b - 1 with hβ
  have hainf : ¬ IsOfFinOrder a := injective_zpow_iff_not_isOfFinOrder.1 fun k l h => by
    simpa using hab.1 (a₁ := (k, 0)) (a₂ := (l, 0)) (by simpa using h)
  -- the quotient by the powers of `a` is infinite cyclic, generated by the class of `b`
  let Q := π ⧸ Subgroup.zpowers a
  have hbgen : ∀ g : Q, g ∈ Subgroup.zpowers ((QuotientGroup.mk b : Q)) := by
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨⟨k, l⟩, rfl⟩ := hab.2 g
    refine ⟨l, ?_⟩
    have : (QuotientGroup.mk (a ^ k) : Q) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨k, rfl⟩
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow] at this ⊢
    rw [this, one_mul]
  have hbinf : ¬ IsOfFinOrder ((QuotientGroup.mk b : Q)) := by
    rw [isOfFinOrder_iff_zpow_eq_one]
    rintro ⟨n, hn, h⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    exact hn (congrArg Prod.snd (hab.1 (a₁ := (m, 0)) (a₂ := (0, n)) (by simpa using hm))).symm
  set ρ := MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (Subgroup.zpowers a))
  have hρα : ρ α = 0 := by
    have : (QuotientGroup.mk a : Q) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers a)
    rw [hα, map_sub, map_one, MonoidAlgebra.of_apply]
    simp [ρ, this, MonoidAlgebra.one_def]
  have hρβ : ρ β = MonoidAlgebra.of ℤ Q (QuotientGroup.mk b) - 1 := by
    rw [hβ, map_sub, map_one, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]
    simp [ρ, Q]
  have hα₀ : α ∈ nonZeroDivisors (MonoidAlgebra ℤ π) :=
    of_sub_one_mem_nonZeroDivisors (R := ℤ) hainf
  have hβ₀ : ρ β ∈ nonZeroDivisors (MonoidAlgebra ℤ Q) := by
    rw [hρβ]
    exact of_sub_one_mem_nonZeroDivisors (R := ℤ) hbinf
  have hρs : Function.Surjective ρ := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero ρ⟩
    | add y z hy hz =>
      obtain ⟨y, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hz
      exact ⟨y + z, map_add ρ y z⟩
    | single g r =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      exact ⟨MonoidAlgebra.single g r, by simp [ρ]⟩
  let M : ∀ i, Matrix (Fin (Nat.choose 2 i)) (Fin (Nat.choose 2 (i + 1))) (MonoidAlgebra ℤ π) :=
    fun i => match i with
    | 0 => (!![α, β] : Matrix (Fin 1) (Fin 2) (MonoidAlgebra ℤ π))
    | 1 => (!![-β; α] : Matrix (Fin 2) (Fin 1) (MonoidAlgebra ℤ π))
    | _ + 2 => 0
  have hN : ∀ i, 2 < i → Nat.choose 2 i = 0 := fun i hi => Nat.choose_eq_zero_of_lt hi
  have hM₀ : (!![α, β] : Matrix (Fin 1) (Fin 2) (MonoidAlgebra ℤ π)) *
      (!![-β; α] : Matrix (Fin 2) (Fin 1) (MonoidAlgebra ℤ π)) = 0 := by
    ext1 i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM : ∀ i, M i * M (i + 1) = 0 := fun i => match i with
    | 0 => hM₀
    | _ + 1 => Matrix.mul_zero _
  have hd₀ : ∀ x : Fin 2 → MonoidAlgebra ℤ π,
      (!![α, β] : Matrix (Fin 1) (Fin 2) _).mulVec x 0 = α * x 0 + β * x 1 := fun x => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have haug : ∀ g : π, GroupAlgebra.aug ℤ π (MonoidAlgebra.of ℤ π g - 1) = 0 := fun g => by
    rw [map_sub, map_one, MonoidAlgebra.of_apply, GroupAlgebra.aug_single, sub_self]
  have h₀ : ∀ x : Fin 2 → MonoidAlgebra ℤ π,
      GroupAlgebra.aug ℤ π ((!![α, β] : Matrix (Fin 1) (Fin 2) _).mulVec x 0) = 0 := fun x => by
    rw [hd₀, map_add, map_mul, map_mul, hα, hβ, haug, haug, zero_mul, zero_mul, add_zero]
  have hk : ∀ r, GroupAlgebra.aug ℤ π r = 0 → ∃ w : Fin 2 → MonoidAlgebra ℤ π,
      (!![α, β] : Matrix (Fin 1) (Fin 2) _).mulVec w 0 = r := fun r hr => by
    obtain ⟨s', hs'⟩ := of_sub_one_dvd_of_aug_eq_zero hbgen (s := ρ r)
      ((GroupAlgebra.aug_mapDomain (k := ℤ) (QuotientGroup.mk' (Subgroup.zpowers a)) r).trans hr)
    obtain ⟨s, rfl⟩ := hρs s'
    obtain ⟨c, hc⟩ := of_sub_one_dvd_of_mapDomain_eq_zero a (r - β * s)
      (show ρ (r - β * s) = 0 by rw [map_sub, map_mul, hρβ]; exact sub_eq_zero.2 hs')
    refine ⟨![c, s], (hd₀ _).trans ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα, ← hc, sub_add_cancel]
  have hex₀ : ∀ z : Fin 2 → MonoidAlgebra ℤ π,
      (!![α, β] : Matrix (Fin 1) (Fin 2) _).mulVec z = 0 →
      ∃ w : Fin 1 → MonoidAlgebra ℤ π, (!![-β; α] : Matrix (Fin 2) (Fin 1) _).mulVec w = z :=
    fun z hz => by
    have h : α * z 0 + β * z 1 = 0 := (hd₀ z).symm.trans (congrFun hz 0)
    have h' : ρ (z 1) = 0 := by
      have h2 := congrArg ρ h
      rw [map_add, map_mul, map_mul, hρα, zero_mul, zero_add, map_zero] at h2
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hβ₀).1 h2
    obtain ⟨s, hs⟩ := of_sub_one_dvd_of_mapDomain_eq_zero a (z 1) h'
    rw [← hα] at hs
    have h0 : α * (z 0 + β * s) = 0 := by
      rw [hs] at h
      linear_combination h
    have h0' := (mul_left_mem_nonZeroDivisors_eq_zero_iff hα₀).1 h0
    refine ⟨fun _ => s, funext fun i => ?_⟩
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
      linear_combination -h0'
    · simp [Matrix.mulVec, dotProduct, hs]
  have hex₁ : ∀ z : Fin 1 → MonoidAlgebra ℤ π,
      (!![-β; α] : Matrix (Fin 2) (Fin 1) _).mulVec z = 0 → z = 0 := fun z hz => by
    funext i
    rw [Subsingleton.elim i 0]
    refine (mul_left_mem_nonZeroDivisors_eq_zero_iff hα₀).1 (?_ : α * z 0 = 0)
    simpa [Matrix.mulVec, dotProduct] using congrFun hz 1
  obtain ⟨ε, hε, hεd, hεk, hεs, hex⟩ := exists_augmentation_coordComplex M hM (0 : Fin 1)
    (fun i => Subsingleton.elim (α := Fin 1) i 0) h₀ hk (fun n => match n with
      | 0 => hex₀
      | 1 => fun z hz => ⟨0, (Matrix.mulVec_zero _).trans (hex₁ z hz).symm⟩
      | k + 2 => fun z _ => ⟨0, funext fun i =>
          (Fin.cast (hN (k + 2 + 1) (by omega)) i).elim0⟩)
  refine ⟨Torsion.coordComplex M hM, Torsion.coordBasis M hM, ε, hε, hεd, hεk, hεs, hex,
    fun {K} _ ψ hψ => ?_⟩
  rw [(Torsion.acyclicTorsion_extendScalars_eq_matrixComplex ψ _ (Torsion.coordBasis M hM) 2
    hN).2]
  refine Torsion.acyclicTorsion_matrixComplex_square _ _ (x := ψ α) (y := ψ β) ?_ ?_ ?_
  · rw [Torsion.basisMatrix_coordComplex]
    show (!![α, β] : Matrix (Fin 1) (Fin 2) _).map ψ = _
    ext1 i j
    fin_cases i; fin_cases j <;> rfl
  · rw [Torsion.basisMatrix_coordComplex]
    show (!![-β; α] : Matrix (Fin 2) (Fin 1) _).map ψ = _
    ext1 i j
    fin_cases j; fin_cases i
    · exact map_neg ψ β
    · rfl
  · rwa [hα, hβ, map_sub, map_sub, map_one, sub_ne_zero, sub_ne_zero]

end GroupRing

namespace Topology.RelCWComplex

variable {A F G : Type u} [TopologicalSpace A] [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {q : F → A} {D : Type u} [TopologicalSpace D] [ContractibleSpace D]
  [LocallyPathConnectedSpace D]

/-- A based resolution over the group of a contractible covering gives a based model of every
covering of the base, with the torsions of the resolution. -/
theorem exists_model_of_resolution {E π : Type u} [TopologicalSpace E] [ContractibleSpace E]
    [LocallyPathConnectedSpace E] [CommGroup π] [MulAction π E] {p : E → A}
    (hp : IsQuotientCoveringMap p π) (hq : IsQuotientCoveringMap q G) {N : ℕ → ℕ} {m : ℕ}
    (hN : ∀ i, m < i → N i = 0) {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ π)) ℕ}
    (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ π) (P.X n))
    (ε : P.X 0 →+ ℤ) (hε : ∀ r x, ε (r • x) = GroupAlgebra.aug ℤ π r * ε x)
    (hεd : ∀ x, ε ((P.d 1 0).hom x) = 0) (hεk : ∀ x, ε x = 0 → ∃ w, (P.d 1 0).hom w = x)
    (hεs : ∃ x, ε x = 1)
    (hex : ∀ n z, (P.d (n + 1) n).hom z = 0 → ∃ w, (P.d (n + 2) (n + 1)).hom w = z) :
    ∃ (θ : π →* G) (L : C(E, F)), (∀ x, q (L x) = p x) ∧
      (∀ (g : π) (x : E), L (g • x) = θ g • L x) ∧
      ∃ (P' : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (b' : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (P'.X n))
        (g : P' ⟶ equivariantSingularComplex ℤ F G),
        ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          Torsion.acyclicTorsion (ExtendScalars.complex φ P')
              (fun n => ExtendScalars.basis φ (b' n)) =
            Torsion.acyclicTorsion
              (ExtendScalars.complex (φ.comp (MonoidAlgebra.mapDomainRingHom ℤ θ)) P)
              (fun n =>
                ExtendScalars.basis (φ.comp (MonoidAlgebra.mapDomainRingHom ℤ θ)) (b n)) := by
  have := hp.toContinuousConstSMul
  obtain ⟨θ, L, hL, hθ⟩ := exists_equivariant_lift hp hq
  obtain ⟨g, hgi, hgs⟩ := exists_quasiIso_extendScalars_of_contractibleSpace hp hq θ L hL hθ b ε
    hε hεd hεk hεs hex
  refine ⟨θ, L, hL, hθ, _, fun n => ExtendScalars.basis _ (b n), g, hgi, hgs, fun {K} _ φ => ?_⟩
  exact (ExtendScalars.acyclicTorsion_complex_comp (MonoidAlgebra.mapDomainRingHom ℤ θ) φ P
    (fun n => ExtendScalars.basis _ (b n))
    (fun n => ExtendScalars.basis _ (b n)) (fun i j => b i j)
    (fun i j => ExtendScalars.basis_apply _ (b i) j)
    (fun i j => ExtendScalars.basis_apply _ (b i) j) m hN).symm

/-- **The circle piece.**  For a covering `F → A` with commutative group `G` of `A ≅ S¹ × D`, `D`
contractible, there are the monodromy `t` of the circle, a lift of `ℝ × D` equivariant along it
and a based free complex of length one mapping bijectively on homology to the chains of `F`, of
torsion `(φ t - 1)⁻¹`. -/
theorem exists_circlePiece (hq : IsQuotientCoveringMap q G) (e : A ≃ₜ UnitAddCircle × D) :
    ∃ (t : G) (L : C(ℝ × D, F)), (∀ x d, e (q (L (x, d))) = ((x : UnitAddCircle), d)) ∧
      (∀ x d, L (1 + x, d) = t • L (x, d)) ∧
      ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (b : ∀ n, Module.Basis (Fin (Nat.choose 1 n)) (MonoidAlgebra ℤ G) (P.X n))
        (g : P ⟶ equivariantSingularComplex ℤ F G),
        ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          Torsion.acyclicTorsion (ExtendScalars.complex φ P)
              (fun n => ExtendScalars.basis φ (b n)) =
            (φ (MonoidAlgebra.of ℤ G t) - 1)⁻¹ := by
  let π := ULift.{u} (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
  let _ : MulAction π ℝ := MulAction.compHom ℝ MulEquiv.ulift.toMonoidHom
  let _ := MulAction.prodLeft π ℝ D
  have hp := ((UnitAddCircle.isQuotientCoveringMap_coe.compHom_mulEquiv
    (G' := π) MulEquiv.ulift).prodMap_id D).homeomorph_comp e.symm
  let f : Multiplicative ℤ ≃* π := UnitAddCircle.deckEquiv.trans MulEquiv.ulift.symm
  let a : π := f (Multiplicative.ofAdd 1)
  have ha : Function.Bijective fun k : ℤ => a ^ k := by
    have h : (fun k : ℤ => a ^ k) = f ∘ Multiplicative.ofAdd := funext fun k => by
      rw [Function.comp_apply,
        show a ^ k = f (Multiplicative.ofAdd 1 ^ k) from (map_zpow f _ k).symm,
        ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [h]
    exact f.bijective.comp Multiplicative.ofAdd.bijective
  obtain ⟨P, b, ε, hε, hεd, hεk, hεs, hex, hτ⟩ := GroupRing.exists_resolution_infiniteCyclic ha
  obtain ⟨θ, L, hL, hθ, P', b', g, hgi, hgs, hτ'⟩ := exists_model_of_resolution hp hq (m := 1)
    (fun i hi => Nat.choose_eq_zero_of_lt hi) b ε hε hεd hεk hεs hex
  refine ⟨θ a, L, fun x d => ?_, fun x d => ?_, P', b', g, hgi, hgs, fun {K} _ φ => ?_⟩
  · rw [hL]
    exact e.apply_symm_apply _
  · rw [← hθ]
    congr 1
    refine Prod.ext ?_ rfl
    change 1 + x = UnitAddCircle.deck 1 • x
    rw [UnitAddCircle.deck_smul, Int.cast_one]
  · rw [hτ' φ, hτ]
    simp [MonoidAlgebra.of_apply]

/-- **The torus piece.**  For a covering `F → A` with commutative group `G` of
`A ≅ (S¹ × S¹) × D`, `D` contractible, there are the monodromies `s`, `t` of the two circles, a
lift of `(ℝ × ℝ) × D` equivariant along them and a based free complex of length two mapping
bijectively on homology to the chains of `F`, of torsion `-1` unless `φ s = φ t = 1`. -/
theorem exists_torusPiece (hq : IsQuotientCoveringMap q G)
    (e : A ≃ₜ (UnitAddCircle × UnitAddCircle) × D) :
    ∃ (s t : G) (L : C((ℝ × ℝ) × D, F)),
      (∀ x y d, e (q (L ((x, y), d))) = (((x : UnitAddCircle), (y : UnitAddCircle)), d)) ∧
      (∀ x y d, L ((1 + x, y), d) = s • L ((x, y), d)) ∧
      (∀ x y d, L ((x, 1 + y), d) = t • L ((x, y), d)) ∧
      ∃ (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (b : ∀ n, Module.Basis (Fin (Nat.choose 2 n)) (MonoidAlgebra ℤ G) (P.X n))
        (g : P ⟶ equivariantSingularComplex ℤ F G),
        ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          φ (MonoidAlgebra.of ℤ G s) ≠ 1 ∨ φ (MonoidAlgebra.of ℤ G t) ≠ 1 →
          Torsion.acyclicTorsion (ExtendScalars.complex φ P)
            (fun n => ExtendScalars.basis φ (b n)) = -1 := by
  let π := ULift.{u} (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
  let _ : MulAction π ℝ := MulAction.compHom ℝ MulEquiv.ulift.toMonoidHom
  let _ := MulAction.prodMap π π ℝ ℝ
  let _ := MulAction.prodLeft (π × π) (ℝ × ℝ) D
  have h₁ := UnitAddCircle.isQuotientCoveringMap_coe.compHom_mulEquiv (G' := π) MulEquiv.ulift
  have hp := ((h₁.prodMap h₁).prodMap_id D).homeomorph_comp e.symm
  let f : Multiplicative ℤ ≃* π := UnitAddCircle.deckEquiv.trans MulEquiv.ulift.symm
  let a : π := f (Multiplicative.ofAdd 1)
  have hz : ∀ k : ℤ, a ^ k = f (Multiplicative.ofAdd k) := fun k => by
    rw [show a ^ k = f (Multiplicative.ofAdd 1 ^ k) from (map_zpow f _ k).symm,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hab : Function.Bijective fun k : ℤ × ℤ => ((a, 1) : π × π) ^ k.1 * (1, a) ^ k.2 := by
    have h : (fun k : ℤ × ℤ => ((a, 1) : π × π) ^ k.1 * (1, a) ^ k.2) =
        Prod.map (f ∘ Multiplicative.ofAdd) (f ∘ Multiplicative.ofAdd) := funext fun k => by
      refine Prod.ext ?_ ?_ <;> simp [hz]
    rw [h]
    exact (f.bijective.comp Multiplicative.ofAdd.bijective).prodMap
      (f.bijective.comp Multiplicative.ofAdd.bijective)
  obtain ⟨P, b, ε, hε, hεd, hεk, hεs, hex, hτ⟩ := GroupRing.exists_resolution_latticeTwo hab
  obtain ⟨θ, L, hL, hθ, P', b', g, hgi, hgs, hτ'⟩ := exists_model_of_resolution hp hq (m := 2)
    (fun i hi => Nat.choose_eq_zero_of_lt hi) b ε hε hεd hεk hεs hex
  refine ⟨θ (a, 1), θ (1, a), L, fun x y d => ?_, fun x y d => ?_, fun x y d => ?_, P', b', g,
    hgi, hgs, fun {K} _ φ hφ => ?_⟩
  · rw [hL]
    exact e.apply_symm_apply _
  · rw [← hθ]
    congr 1
    refine Prod.ext (Prod.ext ?_ (one_smul π y).symm) rfl
    change 1 + x = UnitAddCircle.deck 1 • x
    rw [UnitAddCircle.deck_smul, Int.cast_one]
  · rw [← hθ]
    congr 1
    refine Prod.ext (Prod.ext (one_smul π x).symm ?_) rfl
    change 1 + y = UnitAddCircle.deck 1 • y
    rw [UnitAddCircle.deck_smul, Int.cast_one]
  · rw [hτ' φ, hτ]
    simpa [MonoidAlgebra.of_apply] using hφ

end Topology.RelCWComplex
