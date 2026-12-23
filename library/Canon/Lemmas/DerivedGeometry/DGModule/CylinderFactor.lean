import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Mapping cylinders of semifree modules

A map `g : L ⟶ N` of semifree modules factors through its mapping cylinder, the cone of
`x ↦ g x - x` from `L` to `L ⊕ N`: the inclusion of `L` sends generators to generators,
injectively, and the projection to `N` is a quasi-isomorphism, being inverse to the inclusion of
`N` up to chain homotopy.

## Main results

* `DerivedGeometry.SemifreeModule.d_linearCombination_twist`: homotopies given on generators;
* `DerivedGeometry.DGModule.quasiIsomorphisms_of_chainHomotopy`;
* `DerivedGeometry.SemifreeModule.exists_cylinder`: the factorisation, with both ends in
  `exists_cylinder_ends`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A map with a section, inverse to it up to chain homotopy, is a quasi-isomorphism. -/
theorem DGModule.quasiIsomorphisms_of_chainHomotopy {M N : DGModule A} (r : M ⟶ N) (j : N ⟶ M)
    (hj : j ≫ r = 𝟙 N) (h : M.carrier →+ M.carrier)
    (hmem : ∀ n, ∀ x ∈ M.deg n, h x ∈ M.deg (n + 1))
    (hd : ∀ x, M.d (h x) + h (M.d x) = x - j.toLinearMap (r.toLinearMap x)) :
    DGModule.quasiIsomorphisms A r := by
  have hjr : ∀ y, r.toLinearMap (j.toLinearMap y) = y := fun y =>
    congrArg (fun t : N ⟶ N => t.toLinearMap y) hj
  intro n
  refine ⟨fun y hy => ⟨j.toLinearMap y, DGModule.map_mem_cycles j hy, ?_⟩, fun x hx hb => ?_⟩
  · rw [hjr, sub_self]
    exact zero_mem _
  · have e : x = j.toLinearMap (r.toLinearMap x) + M.d (h x) := by
      have hx0 : M.d x = 0 := hx.2
      have := hd x
      rw [hx0, map_zero, add_zero] at this
      rw [this, add_sub_cancel]
    rw [e]
    exact add_mem (DGModule.map_mem_boundaries j hb) ⟨h x, hmem n x hx.1, rfl⟩

namespace SemifreeModule

variable {M : SemifreeModule A} {P : DGModule A}

/-- A degree one map given on the generators has as its commutator with the differentials the
linear map with the commutators at the generators as values. -/
theorem d_linearCombination_twist (v : M.basis → P.carrier) (x : M.basis →₀ A.carrier) :
    P.d (Finsupp.linearCombination A.carrier v (x.mapRange (Twist.twist A) (map_zero _))) +
      Finsupp.linearCombination A.carrier v
        ((extendD A M.differential x).mapRange (Twist.twist A) (map_zero _)) =
    Finsupp.linearCombination A.carrier (fun i => P.d (v i) +
      Finsupp.linearCombination A.carrier v
        ((M.differential i).mapRange (Twist.twist A) (map_zero _))) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add (Twist.twist A)), map_add, map_add, map_add,
      Finsupp.mapRange_add (map_add (Twist.twist A)), map_add, map_add, ← hx, ← hy]
    abel
  | single i a =>
    have htt : Twist.twist A (Twist.twist A a) = a := by
      rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
    have hs : (Twist.twist A a • M.differential i).mapRange (Twist.twist A) (map_zero _) =
        a • (M.differential i).mapRange (Twist.twist A) (map_zero _) := by
      ext j
      rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul, smul_eq_mul, Twist.twist_mul, htt]
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, extendD_single,
      Finsupp.mapRange_add (map_add (Twist.twist A)), Finsupp.mapRange_single, hs, map_add,
      Finsupp.linearCombination_single, LinearMap.map_smul, Finsupp.linearCombination_single,
      P.d_smul_twist, htt, smul_add,
      show Twist.twist A (A.d a) = -A.d (Twist.twist A a) by rw [Twist.d_twist, neg_neg], neg_smul]
    abel

section Cylinder

variable {L N : SemifreeModule A}

/-- The two summands of the cylinder. -/
abbrev cylinderEnds (L N : SemifreeModule A) : ULift.{u} Bool → SemifreeModule A
  | ⟨true⟩ => L
  | ⟨false⟩ => N

/-- The generators of the cylinder. -/
abbrev CylinderBasis (L N : SemifreeModule A) : Type u :=
  (Σ b : ULift.{u} Bool, (cylinderEnds L N b).basis) ⊕ L.basis

/-- The generators of the end `N`. -/
abbrev cylinderRight (i : N.basis) : CylinderBasis L N := .inl ⟨⟨false⟩, i⟩

/-- The generators of the end `L`. -/
abbrev cylinderLeft (i : L.basis) : CylinderBasis L N := .inl ⟨⟨true⟩, i⟩

/-- The homotopy on generators: it moves the end `L` to the shifted copy of `L`. -/
noncomputable def cylinderHomotopy : CylinderBasis L N → (CylinderBasis L N →₀ A.carrier)
  | .inl ⟨⟨true⟩, i⟩ => -Finsupp.single (.inr i) 1
  | _ => 0

theorem linearCombination_cylinderHomotopy_right (y : N.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapDomain cylinderRight y) = 0 := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ => smul_zero _

theorem linearCombination_cylinderHomotopy_left (y : L.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapDomain cylinderLeft y) = -Finsupp.mapDomain Sum.inr y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [Finsupp.mapDomain_add, map_add, hy, hz, Finsupp.mapDomain_add, neg_add]
  | single i a =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    show a • -(Finsupp.single _ (1 : A.carrier)) = _
    rw [smul_neg, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem linearCombination_cylinderHomotopy_inr (y : L.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapDomain Sum.inr y) = 0 := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ => smul_zero _

/-- The map whose cone is the cylinder of `g`. -/
noncomputable abbrev cylinderMap (g : L.toDGModule ⟶ N.toDGModule) :
    L.toDGModule ⟶ (sigma (cylinderEnds L N)).toDGModule :=
  g ≫ sigmaIncl (cylinderEnds L N) ⟨false⟩ - sigmaIncl (cylinderEnds L N) ⟨true⟩

theorem genValue_cylinderMap (g : L.toDGModule ⟶ N.toDGModule) (i : L.basis) :
    Finsupp.mapDomain Sum.inl (genValue (cylinderMap g) i) =
      Finsupp.mapDomain cylinderRight (show N.basis →₀ A.carrier from g.toLinearMap (L.gen i).val) -
        (Finsupp.single (cylinderLeft i) 1 : CylinderBasis L N →₀ A.carrier) := by
  have e : (show (Σ b : ULift.{u} Bool, (cylinderEnds L N b).basis) →₀ A.carrier from
      genValue (cylinderMap g) i) =
      Finsupp.mapDomain (Sigma.mk (β := fun b => (cylinderEnds L N b).basis) ⟨false⟩)
        (show N.basis →₀ A.carrier from g.toLinearMap (L.gen i).val) -
      Finsupp.single (⟨⟨true⟩, i⟩ : Σ b : ULift.{u} Bool, (cylinderEnds L N b).basis) 1 :=
    congrArg₂ (· - ·)
      (mapBasis_apply (M := N) (M' := sigma (cylinderEnds L N))
        (Sigma.mk (β := fun b => (cylinderEnds L N b).basis) ⟨false⟩) (fun _ => rfl) (fun _ => rfl) _)
      (sigmaIncl_gen (cylinderEnds L N) ⟨true⟩ i)
  refine (congrArg (Finsupp.mapDomain Sum.inl) e).trans ?_
  rw [Finsupp.mapDomain_sub, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single]
  rfl

/-- The homotopy on the differential of a generator of the end `L`. -/
theorem linearCombination_cylinderHomotopy_differential (y : L.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain Sum.inl (Finsupp.mapDomain
        (Sigma.mk (β := fun b => (cylinderEnds L N b).basis) ⟨true⟩) y))) =
      -coneShift (N := sigma (cylinderEnds L N)) y := by
  rw [← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A))]
  exact linearCombination_cylinderHomotopy_left _

/-- The homotopy on the differential of a shifted generator. -/
theorem linearCombination_cylinderHomotopy_shift (y : N.basis →₀ A.carrier) (i : L.basis)
    (z : L.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain cylinderRight y -
        Finsupp.single (cylinderLeft i) 1 -
          (show CylinderBasis L N →₀ A.carrier from coneShift (N := sigma (cylinderEnds L N)) z))) =
      Finsupp.single (Sum.inr i) 1 := by
  show Finsupp.linearCombination A.carrier cylinderHomotopy
    (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain cylinderRight y -
      Finsupp.single (cylinderLeft i) 1 -
        Finsupp.mapDomain Sum.inr (Finsupp.mapRange (Twist.twist A) (map_zero _) z))) = _
  rw [Finsupp.mapRange_sub (map_sub (Twist.twist A)), Finsupp.mapRange_sub (map_sub (Twist.twist A)),
    map_sub, map_sub, Finsupp.mapRange_single,
    Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one, one_smul,
    ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A)),
    ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A)),
    linearCombination_cylinderHomotopy_right, linearCombination_cylinderHomotopy_inr,
    Finsupp.linearCombination_single]
  show 0 - (1 : A.carrier) • -(Finsupp.single (Sum.inr i) (1 : A.carrier)) - 0 = _
  rw [one_smul, zero_sub, neg_neg, sub_zero]

/-- The commutator of the homotopy and the differential at a generator of the end `L`. -/
theorem cylinder_commutator_left (g : L.toDGModule ⟶ N.toDGModule) (i : L.basis) :
    -(show CylinderBasis L N →₀ A.carrier from (cone (cylinderMap g)).differential
        (Sum.inr i : CylinderBasis L N)) +
      Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain Sum.inl (Finsupp.mapDomain
          (Sigma.mk (β := fun b => (cylinderEnds L N b).basis) ⟨true⟩) (L.differential i)))) =
      Finsupp.single (cylinderLeft i) 1 -
        Finsupp.mapDomain cylinderRight (show N.basis →₀ A.carrier from
          g.toLinearMap (L.gen i).val) := by
  have e : (show CylinderBasis L N →₀ A.carrier from (cone (cylinderMap g)).differential
      (Sum.inr i : CylinderBasis L N)) =
      Finsupp.mapDomain cylinderRight (show N.basis →₀ A.carrier from
        g.toLinearMap (L.gen i).val) - Finsupp.single (cylinderLeft i) 1 -
      (show CylinderBasis L N →₀ A.carrier from
        coneShift (N := sigma (cylinderEnds L N)) (L.differential i)) := by
    exact congrArg (fun t : CylinderBasis L N →₀ A.carrier => t -
      (show CylinderBasis L N →₀ A.carrier from
        coneShift (N := sigma (cylinderEnds L N)) (L.differential i))) (genValue_cylinderMap g i)
  rw [e]
  refine (congrArg (fun t : CylinderBasis L N →₀ A.carrier => _ + t)
    (linearCombination_cylinderHomotopy_differential _)).trans ?_
  exact (fun a b c : CylinderBasis L N →₀ A.carrier => show -(a - b - c) + -c = b - a by abel)
    _ _ _

/-- The commutator of the homotopy and the differential at a shifted generator. -/
theorem cylinder_commutator_shift (g : L.toDGModule ⟶ N.toDGModule) (i : L.basis) :
    Finsupp.linearCombination A.carrier (cylinderHomotopy (L := L) (N := N))
      (Finsupp.mapRange (Twist.twist A) (map_zero _) (show CylinderBasis L N →₀ A.carrier from
        (cone (cylinderMap g)).differential (Sum.inr i : CylinderBasis L N))) =
      Finsupp.single (Sum.inr i) 1 := by
  refine Eq.trans ?_ (linearCombination_cylinderHomotopy_shift (N := N)
    (show N.basis →₀ A.carrier from g.toLinearMap (L.gen i).val) i (L.differential i))
  exact congrArg (fun t => Finsupp.linearCombination A.carrier cylinderHomotopy
    (Finsupp.mapRange (Twist.twist A) (map_zero _) t))
    (congrArg (fun t : CylinderBasis L N →₀ A.carrier => t -
      (show CylinderBasis L N →₀ A.carrier from
        coneShift (N := sigma (cylinderEnds L N)) (L.differential i))) (genValue_cylinderMap g i))

/-- The boundary of a shifted generator of a cone, together with the image of its boundary. -/
theorem d_coneShiftGen (g : L.toDGModule ⟶ N.toDGModule) (i : L.basis) :
    (cone g).toDGModule.d ((cone g).gen (Sum.inr i : N.basis ⊕ L.basis)).val +
      Finsupp.linearCombination A.carrier
        (fun l => ((cone g).gen (Sum.inr l : N.basis ⊕ L.basis)).val)
        ((L.differential i).mapRange (Twist.twist A) (map_zero _)) =
      (g ≫ coneIncl g).toLinearMap (L.gen i).val := by
  have hv : ∀ y : L.basis →₀ A.carrier, Finsupp.linearCombination A.carrier
      (fun l => (Finsupp.single (Sum.inr l) 1 : N.basis ⊕ L.basis →₀ A.carrier)) y =
        Finsupp.mapDomain Sum.inr y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapDomain_add]
    | single l a => simp [Finsupp.smul_single]
  have e : (Finsupp.mapDomain Sum.inl (genValue g i) - coneShift (L.differential i) :
        N.basis ⊕ L.basis →₀ A.carrier) +
      Finsupp.linearCombination A.carrier
        (fun l => (Finsupp.single (Sum.inr l) 1 : N.basis ⊕ L.basis →₀ A.carrier))
        ((L.differential i).mapRange (Twist.twist A) (map_zero _)) =
      Finsupp.mapDomain Sum.inl (genValue g i) := by
    rw [hv]
    exact sub_add_cancel _ _
  refine Eq.trans ?_ (e.trans (mapBasis_apply (M := N) (M' := cone g) Sum.inl (fun _ => rfl)
    (fun _ => rfl) (genValue g i)).symm)
  exact congrArg₂ (α := (cone g).toDGModule.carrier) (β := (cone g).toDGModule.carrier) (· + ·)
    ((cone g).d_gen (Sum.inr i : N.basis ⊕ L.basis)) rfl

/-- **Mapping cylinders, with both ends.**  A map `g : L ⟶ N` factors as an inclusion of cells,
with quotient the cone of `g`, followed by a quasi-isomorphism with a section which is an inclusion
of cells as well. -/
theorem exists_cylinder_ends (g : L.toDGModule ⟶ N.toDGModule) :
    ∃ (K : SemifreeModule A) (h : L.basis → K.basis) (_ : Function.Injective h)
      (hdeg : ∀ i, K.degree (h i) = L.degree i)
      (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
      (h' : N.basis → K.basis) (_ : Function.Injective h')
      (hdeg' : ∀ i, K.degree (h' i) = N.degree i)
      (hδ' : ∀ i, K.differential (h' i) = Finsupp.mapDomain h' (N.differential i))
      (r : K.toDGModule ⟶ N.toDGModule),
      mapBasis h hdeg hδ ≫ r = g ∧ mapBasis h' hdeg' hδ' ≫ r = 𝟙 _ ∧
        DGModule.quasiIsomorphisms A r ∧
          ∃ (p : K.toDGModule ⟶ (cone g).toDGModule) (e : (cone g).basis → K.basis),
            IsCellQuotient (mapBasis h hdeg hδ) p h e := by
  let X := cylinderEnds L N
  let u := cylinderMap g
  let q : (sigma X).toDGModule ⟶ N.toDGModule := sigmaDesc X fun
    | ⟨true⟩ => g
    | ⟨false⟩ => 𝟙 _
  have hqN : sigmaIncl X ⟨false⟩ ≫ q = 𝟙 _ := sigmaIncl_desc X _ ⟨false⟩
  have hqL : sigmaIncl X ⟨true⟩ ≫ q = g := sigmaIncl_desc X _ ⟨true⟩
  have hnull : IsNullHomotopy u q fun _ => (0 : N.toDGModule.carrier) := by
    refine ⟨fun _ => zero_mem _, fun i => ?_⟩
    rw [map_zero, zero_add]
    refine Eq.trans ?_ (congrArg (fun t : L.toDGModule ⟶ N.toDGModule => t.toLinearMap (L.gen i).val)
      (show (0 : L.toDGModule ⟶ N.toDGModule) = u ≫ q by
        simp only [u, cylinderMap, Preadditive.sub_comp, Category.assoc]
        erw [hqN, hqL, Category.comp_id, sub_self]))
    rw [DGModule.zero_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun _ _ => smul_zero _
  let K := cone u
  let h : L.basis → K.basis := cylinderLeft
  have hinj : Function.Injective h := fun a b e =>
    eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective e)).2
  have hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i) := fun i =>
    (Finsupp.mapDomain_comp (f := fun i => (⟨⟨true⟩, i⟩ : (sigma X).basis)) (g := Sum.inl)
      (v := L.differential i)).symm
  let r : K.toDGModule ⟶ N.toDGModule := coneLift u q (fun _ => 0) hnull
  let h' : N.basis → K.basis := cylinderRight
  have hinj' : Function.Injective h' := fun a b e =>
    eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective e)).2
  have hδ' : ∀ i, K.differential (h' i) = Finsupp.mapDomain h' (N.differential i) := fun i =>
    (Finsupp.mapDomain_comp (f := fun i => (⟨⟨false⟩, i⟩ : (sigma X).basis)) (g := Sum.inl)
      (v := N.differential i)).symm
  let p₀ : (sigma X).toDGModule ⟶ (cone g).toDGModule := sigmaDesc X fun
    | ⟨true⟩ => 0
    | ⟨false⟩ => coneIncl g
  have hpN : sigmaIncl X ⟨false⟩ ≫ p₀ = coneIncl g := sigmaIncl_desc X _ ⟨false⟩
  have hpL : sigmaIncl X ⟨true⟩ ≫ p₀ = 0 := sigmaIncl_desc X _ ⟨true⟩
  let v₀ : L.basis → (cone g).toDGModule.carrier := fun i =>
    ((cone g).gen (Sum.inr i : N.basis ⊕ L.basis)).val
  have hp : IsNullHomotopy u p₀ v₀ := by
    refine ⟨fun i => (cone g).gen_mem (Sum.inr i : N.basis ⊕ L.basis), fun i =>
      (d_coneShiftGen g i).trans (congrArg (fun t : L.toDGModule ⟶ (cone g).toDGModule =>
        t.toLinearMap (L.gen i).val) (show g ≫ coneIncl g = u ≫ p₀ from ?_))⟩
    simp only [u, cylinderMap, Preadditive.sub_comp, Category.assoc]
    erw [hpN, hpL]
    exact (sub_zero _).symm
  refine ⟨K, h, hinj, fun _ => rfl, hδ, h', hinj', fun _ => rfl, hδ', r, ?_, ?_, ?_,
    coneLift u p₀ v₀ hp, Sum.elim (fun j => cylinderRight j) Sum.inr,
    { injective := hinj
      injective_section := by
        rintro (a | a) (b | b) e
        exacts [congrArg Sum.inl (hinj' e), (nomatch e), (nomatch e),
          congrArg Sum.inr (Sum.inr_injective e)]
      range_section := by
        ext b
        refine ⟨?_, fun hb => ?_⟩
        · rintro ⟨a | a, rfl⟩ ⟨l, hl⟩
          exacts [(nomatch (Sigma.mk.inj_iff.1 (Sum.inl_injective hl)).1), (nomatch hl)]
        · rcases b with ⟨⟨_ | _⟩, j⟩ | l
          exacts [⟨Sum.inl j, rfl⟩, absurd ⟨j, rfl⟩ hb, ⟨Sum.inr l, rfl⟩]
      degree := fun _ => rfl
      degree_section := by rintro (a | a) <;> rfl
      map_gen := mapBasis_gen (M := L) (M' := K) _ _ _
      proj_incl := fun l => (K.lift_gen _ _ _ _).trans ((congrArg p₀.toLinearMap
        (sigmaIncl_gen X ⟨true⟩ l)).symm.trans ((congrArg (fun t => t.toLinearMap (L.gen l).val)
          hpL).trans (DGModule.zero_apply _)))
      proj_gen := by
        rintro (a | a)
        · exact (K.lift_gen _ _ _ _).trans ((congrArg p₀.toLinearMap
            (sigmaIncl_gen X ⟨false⟩ a)).symm.trans ((congrArg (fun t => t.toLinearMap (N.gen a).val)
              hpN).trans (mapBasis_gen (M := N) (M' := cone g) _ _ _ a)))
        · exact K.lift_gen _ _ _ _ }⟩
  · have e : mapBasis (M := L) (M' := K) h (fun _ => rfl) hδ = sigmaIncl X ⟨true⟩ ≫ coneIncl u :=
      L.hom_ext fun i => by
        rw [DGModule.comp_apply]
        exact (mapBasis_gen _ _ _ i).trans (((congrArg _ (sigmaIncl_gen X ⟨true⟩ i)).trans
          (mapBasis_gen (M := sigma X) (M' := K) _ _ _ _)).symm)
    rw [e, Category.assoc, coneIncl_coneLift, hqL]
  · have e : mapBasis (M := N) (M' := K) h' (fun _ => rfl) hδ' = sigmaIncl X ⟨false⟩ ≫ coneIncl u :=
      N.hom_ext fun i => by
        rw [DGModule.comp_apply]
        exact (mapBasis_gen _ _ _ i).trans (((congrArg _ (sigmaIncl_gen X ⟨false⟩ i)).trans
          (mapBasis_gen (M := sigma X) (M' := K) _ _ _ _)).symm)
    rw [e, Category.assoc, coneIncl_coneLift, hqN]
  let v : CylinderBasis L N → K.toDGModule.carrier := cylinderHomotopy
  let j : N.toDGModule ⟶ K.toDGModule := sigmaIncl X ⟨false⟩ ≫ coneIncl u
  let H : K.toDGModule.carrier →+ K.toDGModule.carrier :=
    (Finsupp.linearCombination A.carrier v).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Twist.twist A))
  refine DGModule.quasiIsomorphisms_of_chainHomotopy r j
    (by rw [Category.assoc, coneIncl_coneLift, hqN]) H (fun n x hx => ?_) fun x => ?_
  · show Finsupp.linearCombination A.carrier v
      (Finsupp.mapRange (Twist.twist A) (map_zero _) x) ∈ _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun p _ => ?_
    have hv : v p ∈ K.toDGModule.deg (K.degree p + 1) := by
      rcases p with ⟨⟨_ | _⟩, i⟩ | i
      · exact zero_mem _
      · exact neg_mem (K.gen_mem (Sum.inr i : CylinderBasis L N))
      · exact zero_mem _
    have := K.toDGModule.smul_mem (Twist.twist_mem (hx p)) hv
    rwa [show n - K.degree p + (K.degree p + 1) = n + 1 by ring] at this
  refine (d_linearCombination_twist (M := K) (P := K.toDGModule) v x).trans ?_
  refine LinearMap.congr_fun (g := LinearMap.id - (r ≫ j).toLinearMap)
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_) x
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  show _ = (K.gen p).val - j.toLinearMap (r.toLinearMap (K.gen p).val)
  have hrj : ∀ i : (sigma X).basis,
      r.toLinearMap (K.gen (Sum.inl i : (sigma X).basis ⊕ L.basis)).val =
        q.toLinearMap ((sigma X).gen i).val := fun i => (K.lift_gen _ _ _ _)
  have hjN : ∀ y : N.basis →₀ A.carrier, j.toLinearMap y = Finsupp.mapDomain cylinderRight y :=
    fun y => ((congrArg (coneIncl u).toLinearMap
      (mapBasis_apply (M' := sigma X) _ _ _ _)).trans
        (mapBasis_apply (M := sigma X) (M' := K) _ _ _ _)).trans Finsupp.mapDomain_comp.symm
  rcases p with ⟨⟨_ | _⟩, i⟩ | i
  · -- a generator of `N`
    have e : q.toLinearMap ((sigma X).gen (⟨⟨false⟩, i⟩ : (sigma X).basis)).val = (N.gen i).val :=
      (congrArg q.toLinearMap (sigmaIncl_gen X ⟨false⟩ i)).symm.trans
        (congrArg (fun t => t.toLinearMap (N.gen i).val) hqN)
    refine Eq.trans ?_ (sub_eq_zero.2 ?_).symm
    · show K.toDGModule.d 0 + Finsupp.linearCombination A.carrier v
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain Sum.inl
          (Finsupp.mapDomain (Sigma.mk (β := fun b => (cylinderEnds L N b).basis) ⟨false⟩)
            (N.differential i)))) = 0
      rw [map_zero, zero_add, ← Finsupp.mapDomain_comp,
        ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A))]
      exact linearCombination_cylinderHomotopy_right _
    · refine Eq.symm ((congrArg j.toLinearMap ((hrj ⟨⟨false⟩, i⟩).trans e)).trans ((hjN _).trans ?_))
      exact Finsupp.mapDomain_single
  · -- a generator of `L`
    have e : q.toLinearMap ((sigma X).gen (⟨⟨true⟩, i⟩ : (sigma X).basis)).val =
        g.toLinearMap (L.gen i).val :=
      (congrArg q.toLinearMap (sigmaIncl_gen X ⟨true⟩ i)).symm.trans
        (congrArg (fun t => t.toLinearMap (L.gen i).val) hqL)
    have ed : K.toDGModule.d (-(K.gen (Sum.inr i : CylinderBasis L N)).val) =
        -(show CylinderBasis L N →₀ A.carrier from K.differential
          (Sum.inr i : CylinderBasis L N)) :=
      (map_neg K.toDGModule.d _).trans
        (congrArg Neg.neg (K.d_gen (Sum.inr i : CylinderBasis L N)))
    refine Eq.trans ?_ (congrArg₂ (· - ·) rfl
      ((congrArg j.toLinearMap ((hrj ⟨⟨true⟩, i⟩).trans e)).trans (hjN _))).symm
    exact (congrArg₂ (α := K.toDGModule.carrier) (β := K.toDGModule.carrier) (· + ·) ed rfl).trans
      (cylinder_commutator_left g i)
  · -- a shifted generator
    have e : r.toLinearMap (K.gen (Sum.inr i : CylinderBasis L N)).val = 0 := K.lift_gen _ _ _ _
    refine Eq.trans ?_ (congrArg₂ (· - ·) rfl ((congrArg j.toLinearMap e).trans (map_zero _))).symm
    exact (congrArg₂ (α := K.toDGModule.carrier) (β := K.toDGModule.carrier) (· + ·)
      (map_zero K.toDGModule.d) (cylinder_commutator_shift g i)).trans
        ((zero_add _).trans (sub_zero _).symm)

/-- **Mapping cylinders.**  A map factors as an inclusion of cells followed by a
quasi-isomorphism. -/
theorem exists_cylinder (g : L.toDGModule ⟶ N.toDGModule) :
    ∃ (K : SemifreeModule A) (h : L.basis → K.basis) (_ : Function.Injective h)
      (hdeg : ∀ i, K.degree (h i) = L.degree i)
      (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
      (r : K.toDGModule ⟶ N.toDGModule),
      mapBasis h hdeg hδ ≫ r = g ∧ DGModule.quasiIsomorphisms A r := by
  obtain ⟨K, h, hinj, hdeg, hδ, -, -, -, -, r, hr, -, hq, -⟩ := exists_cylinder_ends g
  exact ⟨K, h, hinj, hdeg, hδ, r, hr, hq⟩

end Cylinder

end SemifreeModule

end DerivedGeometry
