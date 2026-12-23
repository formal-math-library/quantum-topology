import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystem
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Presentation
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem
import Canon.Lemmas.RingTheory.TensorLocalizationAway

/-!
# The functions on the first factor act on the Čech system

The functions on `pos S` act on the value at `S` of the Čech system of a module, compatibly with
the restrictions and commuting with the functions on `V`.  For a coherent module the restriction
to a set inside whose open is cut out by one function is the localisation at that function, and
the values are finitely generated under both rings.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.cechModule`: the action.
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.exists_cechRes_eq`,
  `IsCoherent.exists_pow_smul_eq_zero`: localisation.
* `AlgebraicGeometry.GradedRingDiagram.IsCoherent.exists_cech_generators`: finiteness.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T) (V : Q)
  (M : (X.prod Y).Modules)

variable (X Y) in
/-- The functions on `U` as functions on `U × V`. -/
abbrev fstRing (U : P) : X.ring U →+* (X.prod Y).ring (U, V) :=
  (Algebra.TensorProduct.includeLeft : X.ring U →ₐ[ℂ] X.ring U ⊗[ℂ] Y.ring V).toRingHom

/-- The value of the Čech system of `M` at `S`. -/
abbrev cechObj (S : Finset ι) : ModuleCat.{0} (Y.ring V) :=
  ((cechSystem (X := X) (Y := Y) pos hpos V).obj M).obj S

/-- The functions on `pos S` act on the value at `S`. -/
@[reducible]
def cechModule (S : Finset ι) : Module (X.ring (pos S)) (cechObj pos hpos V M S) :=
  letI : Module (X.ring (pos S)) (Tot M (pos S, V)) :=
    Module.compHom (Tot M (pos S, V)) (fstRing X Y V (pos S))
  show Module (X.ring (pos S)) (PLift S.Nonempty → Tot M (pos S, V)) from inferInstance

attribute [local instance] cechModule

variable {pos hpos V M}

theorem valueAt_smul_fst {S : Finset ι} (r : X.ring (pos S)) (x : cechObj pos hpos V M S)
    (hS : S.Nonempty) : valueAt (r • x) hS = fstRing X Y V (pos S) r • valueAt x hS :=
  rfl

theorem valueAt_smul_snd {S : Finset ι} (b : Y.ring V) (x : cechObj pos hpos V M S)
    (hS : S.Nonempty) : valueAt (b • x) hS = sndRing X Y V (pos S) b • valueAt x hS :=
  rfl

variable (hpos V M) in
theorem smulCommClass_cechObj (S : Finset ι) :
    SMulCommClass (X.ring (pos S)) (Y.ring V) (cechObj pos hpos V M S) :=
  ⟨fun a b x => valueAt_ext fun hS => by
    rw [valueAt_smul_fst, valueAt_smul_snd, valueAt_smul_snd, valueAt_smul_fst, smul_comm]⟩

variable (hpos V M) in
theorem algebraMap_smul_cechObj (S : Finset ι) (a : ℂ) (x : cechObj pos hpos V M S) :
    algebraMap ℂ (X.ring (pos S)) a • x = algebraMap ℂ (Y.ring V) a • x := by
  refine valueAt_ext fun hS => ?_
  rw [valueAt_smul_fst, valueAt_smul_snd]
  congr 1
  show algebraMap ℂ (X.ring (pos S)) a ⊗ₜ[ℂ] (1 : Y.ring V) =
    (1 : X.ring (pos S)) ⊗ₜ[ℂ] algebraMap ℂ (Y.ring V) a
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem valueAt_res {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : cechObj pos hpos V M S) :
    valueAt (GradedCech.res ((cechSystem (X := X) (Y := Y) pos hpos V).obj M) h x) hT =
      totRes M (pair_le pos hpos V hS h) (valueAt x hS) :=
  cechTrans_apply pos hpos V M h hS hT x

theorem res_fstRing {U U' : P} (h : ((U, V) : P × Q) ≤ (U', V)) (r : X.ring U) :
    (X.prod Y).res h (fstRing X Y V U r) = fstRing X Y V U' (X.res h.1 r) := by
  refine (Algebra.TensorProduct.map_tmul _ _ r (1 : Y.ring V)).trans ?_
  rw [map_one]
  rfl

/-- Restriction is semilinear for the action of the first factor. -/
theorem res_smul_cechObj {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty) (r : X.ring (pos S))
    (x : cechObj pos hpos V M S) :
    GradedCech.res ((cechSystem (X := X) (Y := Y) pos hpos V).obj M) h (r • x) =
      X.res (hpos hS h) r • (show cechObj pos hpos V M T from
        GradedCech.res ((cechSystem (X := X) (Y := Y) pos hpos V).obj M) h x) := by
  refine valueAt_ext fun hT => ?_
  refine (valueAt_res h hS hT _).trans ?_
  rw [valueAt_smul_fst, LinearMap.map_smulₛₗ]
  refine (congrArg₂ (· • ·) (res_fstRing (pair_le pos hpos V hS h) r)
    (valueAt_res h hS hT x).symm).trans ?_
  exact (valueAt_smul_fst _ _ hT).symm

/-- The functions on `U × V` localised at one function of the first factor. -/
theorem isLocalization_away_fstRing {U U' : P} (h : ((U, V) : P × Q) ≤ (U', V)) (g : X.ring U)
    (hg : letI := (X.res h.1).toRingHom.toAlgebra; IsLocalization.Away g (X.ring U')) :
    letI := ((X.prod Y).res h).toRingHom.toAlgebra
    IsLocalization.Away (fstRing X Y V U g) ((X.prod Y).ring (U', V)) := by
  refine Algebra.TensorProduct.isLocalizationAway_map (X.res h.1) (Y.res h.2) g 1 hg ?_
  let := (Y.res h.2).toRingHom.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
    (Function.bijective_iff_has_inverse.2
      ⟨id, fun y => Y.res_self V y, fun y => Y.res_self V y⟩)

namespace IsCoherent

/-- Everything over a smaller open comes from the larger one up to a power of the function
cutting it out. -/
theorem exists_cechRes_eq (hM : IsCoherent M) {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty)
    (g : X.ring (pos S))
    (hg : letI := (X.res (hpos hS h)).toRingHom.toAlgebra; IsLocalization.Away g (X.ring (pos T)))
    (x : cechObj pos hpos V M T) :
    ∃ (r : ℕ) (y : cechObj pos hpos V M S),
      GradedCech.res ((cechSystem (X := X) (Y := Y) pos hpos V).obj M) h y =
        X.res (hpos hS h) g ^ r • x := by
  have hle := pair_le pos hpos V hS h
  have := hM.isLocalizedModule_totRes hle _ (isLocalization_away_fstRing hle g hg)
  obtain ⟨⟨y, _, r, rfl⟩, hy⟩ := IsLocalizedModule.surj
    (Submonoid.powers (fstRing X Y V (pos S) g)) (totResHom M hle).hom
      (valueAt x (hS.mono h))
  refine ⟨r, fun _ => y, valueAt_ext fun hT => ?_⟩
  refine (valueAt_res h hS hT _).trans (hy.symm.trans ?_)
  rw [valueAt_smul_fst, map_pow, ← res_fstRing hle, ← map_pow]
  rfl

/-- What restricts to zero is killed by a power of the function cutting out the smaller open. -/
theorem exists_pow_smul_eq_zero (hM : IsCoherent M) {S T : Finset ι} (h : S ⊆ T)
    (hS : S.Nonempty) (g : X.ring (pos S))
    (hg : letI := (X.res (hpos hS h)).toRingHom.toAlgebra; IsLocalization.Away g (X.ring (pos T)))
    (y : cechObj pos hpos V M S)
    (hy : GradedCech.res ((cechSystem (X := X) (Y := Y) pos hpos V).obj M) h y = 0) :
    ∃ r : ℕ, g ^ r • y = 0 := by
  have hle := pair_le pos hpos V hS h
  have := hM.isLocalizedModule_totRes hle _ (isLocalization_away_fstRing hle g hg)
  have h0 : (totResHom M hle).hom (valueAt y hS) = (totResHom M hle).hom 0 := by
    rw [map_zero]
    exact (valueAt_res h hS (hS.mono h) y).symm.trans
      (congrArg (fun z => valueAt z (hS.mono h)) hy)
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := IsLocalizedModule.exists_of_eq
    (S := Submonoid.powers (fstRing X Y V (pos S) g)) (f := (totResHom M hle).hom) h0
  refine ⟨r, valueAt_ext fun _ => ?_⟩
  rw [valueAt_smul_fst, map_pow]
  exact hr.trans (smul_zero _)

/-- The values are finitely generated under both rings. -/
theorem exists_cech_generators (hM : IsCoherent M) (j : ι) :
    ∃ (s : ℕ) (y : Fin s → cechObj pos hpos V M {j}),
      ∀ p : Submodule (Y.ring V) (cechObj pos hpos V M {j}), (∀ i, y i ∈ p) →
        (∀ (a : X.ring (pos {j})), ∀ z ∈ p, a • z ∈ p) → p = ⊤ := by
  have := hM.finite_tot (pos {j}, V)
  obtain ⟨s, y, hy⟩ := Module.Finite.exists_fin
    (R := (X.prod Y).ring (pos {j}, V)) (M := Tot M (pos {j}, V))
  let q : Tot M (pos {j}, V) → cechObj pos hpos V M {j} := fun z _ => z
  refine ⟨s, fun i => q (y i), fun p hp hstab => Submodule.eq_top_iff'.2 fun x => ?_⟩
  have hq (a : X.ring (pos {j})) (b : Y.ring V) (z : Tot M (pos {j}, V)) :
      q ((show (X.prod Y).ring (pos {j}, V) from a ⊗ₜ[ℂ] b) • z) = b • a • q z := by
    refine valueAt_ext fun h => ?_
    rw [valueAt_smul_snd, valueAt_smul_fst, ← mul_smul]
    refine congrArg (· • z) ?_
    show _ = ((1 : X.ring (pos {j})) ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] (1 : Y.ring V))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hmul (z : Tot M (pos {j}, V)) (hz : q z ∈ p) (c : (X.prod Y).ring (pos {j}, V)) :
      q (c • z) ∈ p := by
    induction c using prod_induction with
    | htmul i k a _ b _ => exact (hq a b z).symm ▸ p.smul_mem b (hstab a _ hz)
    | hadd u v hu hv =>
      exact (congrArg q (add_smul (show (X.prod Y).ring (pos {j}, V) from u)
        (show (X.prod Y).ring (pos {j}, V) from v) z)).symm ▸ p.add_mem hu hv
  have key (z : Tot M (pos {j}, V)) : q z ∈ p := by
    have hz : z ∈ Submodule.span ((X.prod Y).ring (pos {j}, V)) (Set.range y) := by
      rw [hy]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hp i
    | zero => exact p.zero_mem
    | add u v _ _ hu hv => exact p.add_mem hu hv
    | smul c z _ hz => exact hmul z hz c
  have hx : x = q (valueAt x (Finset.singleton_nonempty j)) := valueAt_ext fun _ => rfl
  rw [hx]
  exact key _

end IsCoherent

end AlgebraicGeometry.GradedRingDiagram
