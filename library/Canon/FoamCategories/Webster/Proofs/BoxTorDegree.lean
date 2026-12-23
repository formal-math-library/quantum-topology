/-
The one degree of Tor between the modules of the two boxes.
-/
import Canon.FoamCategories.Webster.Proofs.CapTor
import Canon.FoamCategories.Webster.Proofs.CutPairing
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxEuler
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagBox

/-!
# Tor between the modules of the two boxes

Let `L` be the module of the box of `(λ, λ*)` and `M` a module of that block that lives on the
triples with all black strands on the right of both red strands, where it has the graded
dimensions of the box of the reversed cap. A resolution of `L` cut at `g = 2ρ^∨(λ)` stays exact
below the cut after tensoring with `M`, and its cycles at `g` form one line, in the degree
`D ⟨λ, 2ρ⟩`: this is what a zigzag leaves (compare Webster, Proposition 7.22).

## Main results

* `FloerLinks.Webster.isExactBelow_of_torVanishes`: exactness below the cut from `Tor`.
* `FloerLinks.Webster.exists_boxCutResolution`: the line and its degree.
* `FloerLinks.Webster.exists_boxCutResolution_point`: the same over the ground field.
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite
open scoped LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open RightGradedModuleCat.GradedBimodule (tensorDeg)

section Scalar

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] (H : Type u)
  [AddCommGroup H] [Module A H]

/-- A scalar acting on a module. -/
def leftScalar (r : k) : H →ₗ[A] H where
  toFun x := algebraMap k A r • x
  map_add' x y := smul_add _ x y
  map_smul' a x := by
    show algebraMap k A r • a • x = a • algebraMap k A r • x
    rw [smul_smul, smul_smul, Algebra.commutes]

/-- A module killed by a two-sided ideal with semisimple quotient has at most the projective
dimension of that quotient. -/
theorem hasProjectiveDimensionLT_of_torsion {A : Type u} [Ring A] (J : Ideal A) [J.IsTwoSided]
    [IsSemisimpleRing (A ⧸ J)] (n : ℕ) (hJ : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ J)) n)
    (H : Type u) [AddCommGroup H] [Module A H] (htor : Module.IsTorsionBySet A H J) :
    HasProjectiveDimensionLT (ModuleCat.of A H) n := by
  let : Module (A ⧸ J) H := htor.module
  have : IsScalarTower A (A ⧸ J) H := htor.isScalarTower
  have : Module.Projective (A ⧸ J) H := Module.projective_of_isSemisimpleRing _ _
  exact hasProjectiveDimensionLT_of_projective_quotient J n hJ H

end Scalar

section Exact

variable {A : Type u} [Ring A] {H : Type u} [AddCommGroup H] [Module A H]

/-- Where the `Tor` of the resolved module vanishes the resolution stays exact. -/
theorem exact_map_of_torVanishes : ∀ (q : ℕ) {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    {T : ℕ → Type u} [∀ q, AddCommGroup (T q)] [∀ q, Module Aᵐᵒᵖ (T q)] (e : T 0 →ₗ[Aᵐᵒᵖ] M)
    (d : ∀ q, T (q + 1) →ₗ[Aᵐᵒᵖ] T q), Function.Surjective e → Function.Exact (d 0) e →
    (∀ q, Function.Exact (d (q + 1)) (d q)) → (∀ i, i ≤ q → Module.Projective Aᵐᵒᵖ (T i)) →
    TorVanishes A M q H →
    Function.Exact (BalancedTensorProduct.map (d (q + 1)) (LinearMap.id : H →ₗ[A] H))
      (BalancedTensorProduct.map (d q) LinearMap.id) := by
  intro q
  induction q with
  | zero =>
    intro M _ _ T _ _ e d he h0 hd hp hT
    have := hp 0 le_rfl
    let i := (LinearMap.ker e).subtype
    let d' := (d 0).codRestrict (LinearMap.ker e) fun x => h0.apply_apply_eq_zero x
    have hd' : Function.Surjective d' := fun y =>
      ((h0 y.1).1 y.2).imp fun x hx => Subtype.ext hx
    have hex : Function.Exact (d 1) d' := fun x => by
      rw [← hd 0 x, Subtype.ext_iff]
      rfl
    have hinj := injective_map_of_torOneVanishes (N := H) (LinearMap.ker e).injective_subtype
      (LinearMap.exact_subtype_ker_map e) he hT
    intro z
    have h1 : BalancedTensorProduct.map (d 0) (LinearMap.id : H →ₗ[A] H) z =
        BalancedTensorProduct.map i LinearMap.id (BalancedTensorProduct.map d' LinearMap.id z) :=
      (map_id_map_id (A := A) (H := H) i (f := d') z).symm
    have h2 := BalancedTensorProduct.exact_map_left (N := H) hex hd' z
    refine Iff.trans ⟨fun hz => ?_, fun hz => ?_⟩ h2
    · exact hinj ((h1.symm.trans hz).trans
        (map_zero (BalancedTensorProduct.map i (LinearMap.id : H →ₗ[A] H))).symm)
    · exact h1.trans ((congrArg _ hz).trans (map_zero _))
  | succ q ih =>
    intro M _ _ T _ _ e d he h0 hd hp hT
    have := hp 0 (Nat.zero_le _)
    exact ih (T := fun q => T (q + 1))
      ((d 0).codRestrict (LinearMap.ker e) fun x => h0.apply_apply_eq_zero x)
      (fun q => d (q + 1)) (fun y => ((h0 y.1).1 y.2).imp fun x hx => Subtype.ext hx)
      (fun x => by rw [← hd 0 x, Subtype.ext_iff]; rfl) (fun q => hd (q + 1))
      (fun i hi => hp (i + 1) (Nat.succ_le_succ hi))
      ((torVanishes_succ_iff_left (LinearMap.ker e).injective_subtype
        (LinearMap.exact_subtype_ker_map e) he q).1 hT)

variable {k : Type v} [CommRing k] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {N : RightGradedModuleCat 𝒜 ℤ} {t : ℕ}

/-- A cut resolution stays exact below the cut where the `Tor` of the resolved module
vanishes. -/
theorem isExactBelow_of_torVanishes (R : RightCutResolution N t)
    (htor : ∀ n, n + 1 < t → TorVanishes A N n H)
    (h0 : 0 < t → Subsingleton (BalancedTensorProduct A N H)) : R.IsExactBelow H :=
  ⟨fun ht z => (BalancedTensorProduct.exact_map_left (N := H) R.exact_aug R.surjective_aug z).1
      ((h0 ht).elim _ _),
    fun q hq => exact_map_of_torVanishes (T := fun i => (R.term i).carrier) q R.aug.1
      (fun i => (R.d i).1) R.surjective_aug R.exact_aug R.exact
      (fun i hi => R.projective i (by omega)) (htor q hq)⟩

end Exact

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  [NeZero D] {w : List I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A scalar on a tensor product with a module is the scalar on that module. -/
theorem smul_eq_map_leftScalar {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (M X : Mod C Q D ls ν) (r : k)
    (z : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
      M.obj.carrier) :
    algebraMap k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)) r •
        (show ((tensorWith (moduleBimodule M)).obj X).obj.carrier from z) =
      (show ((tensorWith (moduleBimodule M)).obj X).obj.carrier from
        BalancedTensorProduct.map LinearMap.id (leftScalar M.obj.carrier r) z) :=
  DFunLike.congr_fun (RightGradedModuleCat.GradedBimodule.balanced_ext
    (f := show BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
        M.obj.carrier →+ ((tensorWith (moduleBimodule M)).obj X).obj.carrier from
      DistribSMul.toAddMonoidHom ((tensorWith (moduleBimodule M)).obj X).obj.carrier
        (algebraMap k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)) r))
    (g := show BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
        M.obj.carrier →+ ((tensorWith (moduleBimodule M)).obj X).obj.carrier from
      BalancedTensorProduct.map (LinearMap.id :
        (asRightModule X).carrier →ₗ[(TensorProductAlgebra Q ls ν)ᵐᵒᵖ] (asRightModule X).carrier)
        (leftScalar M.obj.carrier r))
    fun x m => algebraMap_smul_tmul (moduleBimodule M) X x m r) z

/-- The part of degree `j` of a vector, as a linear map. -/
abbrev emptyPart (W : Mod C Q D (noLabels I) (0 : Multiset I)) (j : ℤ) :
    W.obj.carrier →+ pieceSubspace C Q D (noLabels I) (noTriple I) j W :=
  ((pieceπ C Q D (noLabels I) (noTriple I) j).app W).hom.toAddMonoidHom

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The part of degree `j` of a vector is its component. -/
theorem emptyPart_apply (W : Mod C Q D (noLabels I) (0 : Multiset I)) (j : ℤ)
    (x : W.obj.carrier) :
    (emptyPart W j x).1 = GradedModule.component W.obj.isInternal j x := by
  show TensorProductAlgebra.idem Q (noLabels I) (noTriple I) •
    GradedModule.component W.obj.isInternal j x = _
  rw [idem_eq_one, one_smul]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A vector all whose parts vanish is zero. -/
theorem eq_zero_of_emptyPart (W : Mod C Q D (noLabels I) (0 : Multiset I)) (x : W.obj.carrier)
    (hx : ∀ j, emptyPart W j x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component W.obj.isInternal x
  refine hs.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [← emptyPart_apply, hx]
  rfl

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Cycles are the vectors whose parts are cycles. -/
theorem mem_ker_iff_forall_mem_cutCycles (M : Mod C Q D ls ν) (Y : ℕ → Mod C Q D ls ν)
    (f : ∀ q, Y (q + 1) ⟶ Y q) (q : ℕ)
    (z : ((tensorWith (moduleBimodule M)).obj (Y (q + 1))).obj.carrier) :
    BalancedTensorProduct.map (asRightLinear (f q))
        (LinearMap.id : M.obj.carrier →ₗ[TensorProductAlgebra Q ls ν] M.obj.carrier) z = 0 ↔
      ∀ j, emptyPart _ j z ∈ cutCycles M Y f j (q + 1) := by
  let F := (tensorWith (moduleBimodule M)).map (f q)
  have hd : F.hom.1 z = BalancedTensorProduct.map (asRightLinear (f q)) LinearMap.id z :=
    tensorWith_map_apply (moduleBimodule M) (f q) z
  have hmap : ∀ j, ((piece C Q D (noLabels I) (noTriple I) j).map F).hom
      (emptyPart _ j z) = emptyPart _ j (F.hom.1 z) := fun j => by
    have h := (pieceπ C Q D (noLabels I) (noTriple I) j).naturality F
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) z).symm
  refine ⟨fun hz j => ?_, fun hz => hd.symm.trans (eq_zero_of_emptyPart _ _ fun j => ?_)⟩
  · refine (hmap j).trans (((congrArg (emptyPart _ j) (hd.trans hz))).trans
      ?_)
    exact map_zero _
  · exact (hmap j).symm.trans (hz j)

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Homogeneous subspaces that are a line in one degree and nothing in the others cut out a
line. -/
theorem exists_line_of_finrank (M : Mod C Q D ls ν) (X : Mod C Q D ls ν)
    (S : ∀ j, Submodule k (pieceSubspace C Q D (noLabels I) (noTriple I) j
      ((tensorWith (moduleBimodule M)).obj X))) (a : ℤ)
    (hS : ∀ j, Module.finrank k (S j) = if j = a then 1 else 0) :
    ∃ z₀, z₀ ∈ tensorDeg (moduleBimodule M) (asRightModule X) a ∧ z₀ ≠ 0 ∧
      ∀ z : ((tensorWith (moduleBimodule M)).obj X).obj.carrier,
        (∀ j, emptyPart _ j z ∈ S j) ↔
          ∃ r : k, z = BalancedTensorProduct.map LinearMap.id
            (leftScalar M.obj.carrier r) z₀ := by
  have hfinite : ∀ j, Module.Finite k (pieceSubspace C Q D (noLabels I) (noTriple I) j
      ((tensorWith (moduleBimodule M)).obj X)) := fun j => finite_pieceSubspace _ j _
  obtain ⟨⟨z₀, hz₀⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 ((hS a).trans (if_pos rfl))
  refine ⟨z₀.1, z₀.2.1, fun h => hne (Subtype.ext (Subtype.ext h)), fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := hspan ⟨_, hz a⟩
    refine ⟨r, Eq.trans ?_ (smul_eq_map_leftScalar M X r z₀.1)⟩
    refine Eq.trans ?_ (congrArg (fun x => x.1.1) hr).symm
    rw [emptyPart_apply]
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
      ((tensorWith (moduleBimodule M)).obj X).obj.isInternal z
    refine hs.symm.trans ?_
    have hoff : ∀ j, j ≠ a → GradedModule.component
        ((tensorWith (moduleBimodule M)).obj X).obj.isInternal j z = 0 := fun j hj => by
      rw [← emptyPart_apply]
      have h : (⟨_, hz j⟩ : S j) = 0 :=
        (Module.finrank_zero_iff.1 ((hS j).trans (if_neg hj))).elim _ _
      exact congrArg (fun x => x.1.1) h
    refine Finset.sum_eq_single _ (fun j _ hj => hoff j hj) fun hmem => ?_
    refine (congrArg _ (hs.symm.trans (Finset.sum_eq_zero fun j hj => hoff j ?_))).trans
      (map_zero _)
    rintro rfl
    exact hmem hj
  · rintro ⟨r, rfl⟩ j
    refine (congrArg (emptyPart ((tensorWith (moduleBimodule M)).obj X) j)
      (smul_eq_map_leftScalar M X r z₀.1)) ▸ ?_
    have hr : emptyPart ((tensorWith (moduleBimodule M)).obj X) j
        (algebraMap k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)) r •
          ofVector z₀.1) =
          r • emptyPart _ j z₀.1 :=
      map_smul ((pieceπ C Q D (noLabels I) (noTriple I) j).app _).hom r _
    refine hr ▸ ?_
    refine Submodule.smul_mem _ r ?_
    by_cases hj : j = a
    · subst hj
      have h : emptyPart _ j z₀.1 = z₀ := Subtype.ext
        ((emptyPart_apply _ _ _).trans (GradedModule.component_of_mem _ z₀.2.1))
      exact (congrArg (· ∈ S j) h).mpr hz₀
    · have h : emptyPart _ j z₀.1 = 0 := Subtype.ext
        ((emptyPart_apply _ _ _).trans (GradedModule.component_of_mem_ne _ z₀.2.1 (Ne.symm hj)))
      exact (congrArg (· ∈ S j) h).mpr (zero_mem _)

include hQ in
omit [NeZero D] in
/-- A module killed by the triples with a black strand on the left of the right red strand has
projective dimension at most the number of black strands. -/
theorem hasProjectiveDimensionLT_of_killed (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (lam : I → ℕ) (M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam))
    (hkill : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) ≠ 0 → ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0) :
    HasProjectiveDimensionLT ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q
      ![lam, dualWeight C w lam] (content C w lam)).obj M)
      (Multiset.card (content C w lam) + 1) := by
  have := isSemisimpleRing_quotient_rankIdeal hQ.out hC hw lam
  exact hasProjectiveDimensionLT_of_torsion
    (lastRedIdeal Q ![lam, dualWeight C w lam] (content C w lam)
      (Multiset.card (content C w lam))) _
    (hasProjectiveDimensionLT_quotient_ideal
      (lastRedStratification Q ![lam, dualWeight C w lam]
        (hasLastRedBases _ hQ.out (content C w lam))) _ (Nat.le_succ _)) M.obj.carrier
    fun x a => lastRedIdeal_smul_eq_zero lam hkill a.2 x

/-- **A cut resolution of the box leaves one line against the reversed box**, in the degree
`D ⟨λ, 2ρ⟩`. -/
theorem exists_boxCutResolution (hN : C.IsNormalized) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index) (lam : I → ℕ)
    (M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam))
    (hkill : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) ≠ 0 → ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0)
    (hdim : ∀ (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam))
      (t : StendhalTriple ![dualWeight C w lam, dualWeight C w (dualWeight C w lam)]
        (content C w (dualWeight C w lam))),
      (s.kappa 1 : ℕ) = 0 → (t.kappa 0 : ℕ) = 0 →
      (t.kappa 1 : ℕ) = Multiset.card (content C w (dualWeight C w lam)) →
      List.ofFn t.seq.1 = List.ofFn s.seq.1 →
      pieceSeries s M = pieceSeries t (boxObj C D Q w (dualWeight C w lam))) :
    ∃ R : RightCutResolution (asRightModule (boxObj C D Q w lam)) (twoRhoCheck C w lam),
      IsTorAcyclic (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
        (R.term (twoRhoCheck C w lam)) M.obj.carrier ∧
      R.IsExactBelow M.obj.carrier ∧
      ∃ z₀ ∈ tensorDeg (moduleBimodule M) (R.term (twoRhoCheck C w lam))
          ((D : ℤ) * twoRho C w lam),
        z₀ ≠ 0 ∧ ∀ z, z ∈ R.cycles M.obj.carrier (twoRhoCheck C w lam) ↔
          ∃ r : k, z = BalancedTensorProduct.map LinearMap.id
            (leftScalar M.obj.carrier r) z₀ := by
  classical
  obtain ⟨S, ⟨col⟩⟩ := exists_stData_colouring C hC hN hw
  set A := TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam)
  obtain ⟨htor, hsub⟩ := torVanishes_box (C := C) (D := D) hC hw lam M.obj.carrier hkill
  obtain ⟨d, hd, c, hcM, hc⟩ := exists_pairingClass _ M
    (hasProjectiveDimensionLT_of_killed hC hw lam M hkill)
  obtain ⟨Y, f, ε, hε, hfε, hf, hzero, hproj, Z, hZ, hZe⟩ :=
    exists_cutSyzygies M d c hc (twoRhoCheck C w lam) (boxObj C D Q w lam) htor
  set g := twoRhoCheck C w lam
  let R : RightCutResolution (asRightModule (boxObj C D Q w lam)) g :=
    { term := fun q => asRightModule (Y q)
      d := fun q => asRightHom (f q)
      aug := asRightHom ε
      surjective_aug := hε
      exact_aug := hfε
      exact := hf
      subsingleton := hzero
      projective := fun q hq => projective_asRightModule (hproj q hq) }
  -- the Euler characteristic
  obtain ⟨b, hbL, hb⟩ := exists_boxEulerPairing Q col hD lam
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  have hpair : (if g = 0 then 0 else d * tensorPairing M (boxObj C D Q w lam)) = 0 := by
    split_ifs with hg
    · rfl
    · have : Subsingleton ((tensorWith (moduleBimodule M)).obj
          (boxObj C D Q w lam)).obj.carrier := hsub (Nat.pos_of_ne_zero hg)
      refine mul_eq_zero_of_right _ (qSeries_ext fun j => ?_)
      rw [tensorPairing, coeff_pieceSeries]
      have h : pieceSubspace C Q D (noLabels I) (noTriple I) j
          ((tensorWith (moduleBimodule M)).obj (boxObj C D Q w lam)) = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun x _ => this.elim (ofVector x) 0
      have h' : Module.finrank k (pieceSubspace C Q D (noLabels I) (noTriple I) j
          ((tensorWith (moduleBimodule M)).obj (boxObj C D Q w lam))) = 0 := by rw [h, finrank_bot]
      exact congrArg Nat.cast h'
  have hval : algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w lam) *
      ∑ t, b t * pieceSeries t M = 1 := by
    refine hb _ (fun t ht => ?_) fun t ht => ?_
    · refine qSeries_ext fun j => ?_
      rw [coeff_pieceSeries]
      have h : pieceSubspace C Q D _ t j M = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun x hx => hx.2.symm.trans (hkill t ht (ofVector x))
      have h' : Module.finrank k (pieceSubspace C Q D _ t j M) = 0 := by rw [h, finrank_bot]
      exact congrArg Nat.cast h'
    · have hcard : (content C w (dualWeight C w lam)) = content C w lam :=
        content_dualWeight hw lam
      obtain ⟨t', h0, h1, hl⟩ : ∃ t' : StendhalTriple
          ![dualWeight C w lam, dualWeight C w (dualWeight C w lam)]
          (content C w (dualWeight C w lam)), (t'.kappa 0 : ℕ) = 0 ∧
          (t'.kappa 1 : ℕ) = Multiset.card (content C w (dualWeight C w lam)) ∧
          List.ofFn t'.seq.1 = List.ofFn t.seq.1 := by
        rw [hcard]
        exact ⟨⟨t.seq, ⟨![0, Fin.last _], by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp_all⟩⟩, rfl, rfl, rfl⟩
      rw [hdim t t' ht h0 h1 hl]
      have h := pieceSeries_boxObj_eq_endLow (Q := Q) col (lam, false) hD t' h0 h1
      rw [hl] at h
      exact h
  have hchi : ∑ u, c u * pieceSeries u (boxObj C D Q w lam) =
      d * ∑ u, b u * pieceSeries u M := by
    simp only [hbL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_left_comm d, hcM t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [gram_comm u t]; ring
  have hZ0 : Z = QSeries.single ((D : ℤ) * twoRho C w lam) 1 := by
    refine mul_left_cancel₀ hd ?_
    rw [hZe, hpair, sub_zero, hchi, mul_left_comm]
    refine congrArg (d * ·) ?_
    have h := congrArg (algebraMap ℤ[T;T⁻¹] QSeries)
      (cupFactor_mul_inv (C := C) (w := w) (D := D) lam)
    rw [map_mul, map_one] at h
    have hX : ∑ u, b u * pieceSeries u M = algebraMap ℤ[T;T⁻¹] QSeries
        ((((g : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
          LaurentPolynomial.T (-((D : ℤ) * twoRho C w lam))) := by
      refine mul_left_cancel₀ (left_ne_zero_of_mul (hval.trans_ne one_ne_zero)) ?_
      exact hval.trans h.symm
    rw [hX, map_mul, map_intCast, algebraMap_T_eq_single, neg_neg, ← mul_assoc]
    have hsign : ((-1 : QSeries) ^ g) * (((g : ℤ).negOnePow : ℤ) : QSeries) = 1 := by
      rcases Nat.even_or_odd g with hg | hg
      · rw [hg.neg_one_pow, Int.negOnePow_even _ ((Int.even_coe_nat g).2 hg)]
        simp
      · rw [hg.neg_one_pow, Int.negOnePow_odd _ ((Int.odd_coe_nat g).2 hg)]
        simp
    rw [hsign, one_mul]
  -- the line
  have hfin : ∀ j, Module.finrank k (cutCycles M Y f j g) =
      if j = (D : ℤ) * twoRho C w lam then 1 else 0 := fun j => by
    have h := hZ j
    rw [hZ0] at h
    rw [show QSeries.coeff (QSeries.single ((D : ℤ) * twoRho C w lam) 1) j =
      if j = (D : ℤ) * twoRho C w lam then 1 else 0 from
        HahnSeries.coeff_single.trans (by split_ifs <;> rfl)] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  refine ⟨R, ?_, isExactBelow_of_torVanishes R (fun n hn => htor n (by omega)) hsub, ?_⟩
  · exact R.isTorAcyclic_term_iff.2 fun p => htor (p + g) (by omega)
  obtain ⟨z₀, hz₀, hne, hline⟩ := exists_line_of_finrank M (Y g) (cutCycles M Y f · g) _ hfin
  have hcyc : ∀ q (y : ((tensorWith (moduleBimodule M)).obj (Y q)).obj.carrier),
      (show BalancedTensorProduct A (R.term q) M.obj.carrier from y) ∈ R.cycles M.obj.carrier q ↔
        ∀ j, emptyPart _ j y ∈ cutCycles M Y f j q := by
    rintro (_ | q) y
    · exact ⟨fun _ _ => trivial, fun _ => trivial⟩
    · exact mem_ker_iff_forall_mem_cutCycles M Y f q y
  exact ⟨z₀, hz₀, hne, fun z => (hcyc _ z).trans (hline z)⟩

section Point

variable {k : Type v} [Field k] {A : Type (max u v)} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

attribute [local instance] tensorRightModule in
/-- A scalar of the point on a tensor product is the scalar on the module. -/
theorem op_smul_eq_map_leftScalar (M : GradedModuleCatB 𝒜) (X : RightGradedModuleCat 𝒜 ℤ)
    (c : (ULift.{u} k)ᵐᵒᵖ)
    (z : BalancedTensorProduct A X.carrier (pointBimodule M).carrier) :
    c • z = BalancedTensorProduct.map LinearMap.id (leftScalar M.carrier c.unop.down) z :=
  rfl

end Point

attribute [local instance] tensorRightModule in
/-- The cut resolution of the box in the form that a zigzag inside a box consumes: against the
module as a bimodule to the ground field, the cycles at the cut are the line through a vector
of degree `D ⟨λ, 2ρ⟩`. -/
theorem exists_boxCutResolution_point (hN : C.IsNormalized) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hD : (D : ℤ) = C.index) (lam : I → ℕ)
    (M : Mod C Q D ![lam, dualWeight C w lam] (content C w lam))
    (hkill : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) ≠ 0 → ∀ x : M.obj.carrier, TensorProductAlgebra.idem Q _ s • x = 0)
    (hdim : ∀ (s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam))
      (t : StendhalTriple ![dualWeight C w lam, dualWeight C w (dualWeight C w lam)]
        (content C w (dualWeight C w lam))),
      (s.kappa 1 : ℕ) = 0 → (t.kappa 0 : ℕ) = 0 →
      (t.kappa 1 : ℕ) = Multiset.card (content C w (dualWeight C w lam)) →
      List.ofFn t.seq.1 = List.ofFn s.seq.1 →
      pieceSeries s M = pieceSeries t (boxObj C D Q w (dualWeight C w lam))) :
    ∃ R : RightCutResolution (asRightModule (boxObj C D Q w lam)) (twoRhoCheck C w lam),
      IsTorAcyclic (TensorProductAlgebra Q ![lam, dualWeight C w lam] (content C w lam))
        (R.term (twoRhoCheck C w lam)) M.obj.carrier ∧
      R.IsExactBelow M.obj.carrier ∧
      ∃ z₀ : BalancedTensorProduct (TensorProductAlgebra Q ![lam, dualWeight C w lam]
          (content C w lam)) (R.term (twoRhoCheck C w lam)) (pointBimodule M.obj).carrier,
        z₀ ∈ tensorDeg (pointBimodule M.obj) (R.term (twoRhoCheck C w lam))
          ((D : ℤ) * twoRho C w lam) ∧ z₀ ≠ 0 ∧
        ∀ y, y ∈ R.cycles (pointBimodule M.obj).carrier (twoRhoCheck C w lam) ↔
          ∃ c : (ULift.{u} k)ᵐᵒᵖ, c • z₀ = y := by
  obtain ⟨R, hR, hex, z₀, hdeg, hne, hline⟩ :=
    exists_boxCutResolution hN hC hw hD lam M hkill hdim
  refine ⟨R, hR, hex, z₀, hdeg, hne, fun y => (hline y).trans
    ⟨fun ⟨r, hr⟩ => ⟨op ⟨r⟩, ?_⟩, fun ⟨c, hc⟩ => ⟨c.unop.down, ?_⟩⟩⟩
  · exact (op_smul_eq_map_leftScalar M.obj (R.term _) _ z₀).trans hr.symm
  · exact hc.symm.trans (op_smul_eq_map_leftScalar M.obj (R.term _) c z₀)

end FloerLinks.Webster

end
