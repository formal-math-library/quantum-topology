import Canon.Lemmas.DerivedGeometry.DGHom.RestrictionComposites
import Canon.Lemmas.DerivedGeometry.DGModule.CoherentDevissage
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ZeroHomologyMaps
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.FlatLocality
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.RingTheory.PrimeDevissage

/-!
# Torsion for functions on the singularities

Let `g` be a homogeneous function on the singularities of a quasi-smooth algebra `R`, which acts on
the classes of maps out of a coherent module `P` by composition with an endomorphism `τ`.  Powers of
`g` kill the classes of maps from `P` to all coherent modules if they kill those to the residue
fields of `H₀(R)`: by induction on the support, since `g` acts on a finite module over an algebra of
finite type.

## Main results

* `DerivedGeometry.DG.isTorsionTarget_restrictScalars`,
  `DerivedGeometry.DGModule.isTorsionTarget_quotient_ker`: the residue fields, by base change.
* `DerivedGeometry.DG.isTorsionTarget_of_isCoherent`
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule DG CommDGAlgCat

section

variable {k : Type u} [CommRing k] {R K : CommDGAlgCat.{u} k}

/-- Composition after a class of degree zero is linear. -/
theorem DGModule.homComp_smul_right {P V W : DGModule R.obj} (f : homHomology V W 0)
    (r : R.zeroHomology) {n : ℤ} (y : homHomology P V n) :
    homComp (add_zero n) f (r • y) = r • homComp (add_zero n) f y := by
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective r
  rw [smul_homHomology, smul_homHomology, ← scalarCycle_comm, ← scalarCycle_comm,
    homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n)]

variable [Fact (IsSemifree R)] {P W : SemifreeModule R.obj} {g : SingularityRing R} {d : ℤ}
  {τ : homHomology P.toDGModule P.toDGModule d}

section

variable (hτ : ∀ (n : ℤ) (y : homHomology P.toDGModule W.toDGModule n),
    g • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) n y =
      DirectSum.of _ (d + n) (homComp rfl y τ))

include hτ

/-- The classes killed by powers of a function that acts by composition with `τ` are the torsion
classes. -/
theorem DG.isTorsionClass_iff {n : ℤ} (y : homHomology P.toDGModule W.toDGModule n) :
    IsTorsionClass τ y ↔
      ∃ e : ℕ, g ^ e • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) n y = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
    | of_comp y _ ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨e + 1, by rw [pow_succ, mul_smul, hτ, he]⟩
  · rintro ⟨e, he⟩
    induction e generalizing n with
    | zero =>
      rw [pow_zero, one_smul] at he
      rw [DirectSum.of_injective (β := fun m => homHomology P.toDGModule W.toDGModule m) n
        (he.trans (map_zero _).symm)]
      exact .zero n
    | succ e ih =>
      rw [pow_succ, mul_smul, hτ] at he
      exact .of_comp y (ih _ he)

/-- All classes of maps are torsion when powers of the function kill the total module. -/
theorem DG.isTorsionTarget_iff :
    IsTorsionTarget τ W.toDGModule ↔ ∀ x : TotalHom P W, ∃ e : ℕ, g ^ e • x = 0 := by
  refine ⟨fun h x => ?_, fun h n y => (isTorsionClass_iff hτ y).2 (h _)⟩
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, smul_zero _⟩
  | of n y => exact (isTorsionClass_iff hτ y).1 (h n y)
  | add x y hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨f, hf⟩ := hy
    exact ⟨e + f, by rw [smul_add, pow_add, mul_smul _ _ y, hf, mul_comm, mul_smul, he, smul_zero,
      smul_zero, add_zero]⟩

/-- If an element of `H₀(R)` is injective on a module and the classes of maps into the quotient
are torsion, it is surjective up to torsion on the classes of maps into the module. -/
theorem DG.exists_pow_smul_eq_algebraMap_smul [Fact (IsSemifree R)] (hA : ∀ m < 0, R.obj.deg m = ⊥) {U V : Type u}
    [AddCommGroup U] [Module R.zeroHomology U] [AddCommGroup V] [Module R.zeroHomology V]
    {p : homCycles W.toDGModule (ofZeroHomology hA U) 0} (hp : IsQuasiIsoMap p)
    {a : R.zeroHomology} (ha : Function.Injective (a • LinearMap.id : U →ₗ[R.zeroHomology] U))
    {q : U →ₗ[R.zeroHomology] V} (hq : Function.Surjective q)
    (haq : Function.Exact (a • LinearMap.id : U →ₗ[R.zeroHomology] U) q)
    (hV : IsTorsionTarget τ (ofZeroHomology hA V)) (x : TotalHom P W) :
    ∃ (e : ℕ) (x' : TotalHom P W), g ^ e • x = algebraMap _ (SingularityRing R) a • x' := by
  have key {n : ℤ} (z : homHomology P.toDGModule (ofZeroHomology hA V) n)
      (hz : IsTorsionClass τ z) (y : homHomology P.toDGModule W.toDGModule n)
      (hy : homComp (add_zero n) (homClass (zeroHomologyCycle hA q))
        (homComp (add_zero n) (homClass p) y) = z) :
      ∃ (e : ℕ) (x : TotalHom P W),
        g ^ e • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) n y =
          algebraMap _ (SingularityRing R) a • x := by
    induction hz with
    | zero n =>
      obtain ⟨w, hw⟩ := SemifreeModule.exists_zeroHomologyCycle_comp_eq hA ha hq haq hy
      obtain ⟨w, rfl⟩ := (SemifreeModule.homComp_bijective (F := P) hp _).2 w
      refine ⟨0, DirectSum.of _ _ w, ?_⟩
      rw [pow_zero, one_smul, algebraMap_smul_of]
      refine congrArg _ ((SemifreeModule.homComp_bijective (F := P) hp _).1 ?_)
      rw [← hw, ← smul_eq_zeroHomologyCycle_comp, homComp_smul_right]
    | of_comp z _ ih =>
      obtain ⟨e, x, hx⟩ := ih (homComp rfl y τ) (by
        rw [homComp_assoc rfl (add_zero _) (add_zero _) rfl,
          homComp_assoc rfl (add_zero _) (add_zero _) rfl, hy])
      exact ⟨e + 1, x, by rw [pow_succ, mul_smul, hτ, hx]⟩
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by rw [smul_zero, smul_zero]⟩
  | of n y => exact key _ (hV n _) y rfl
  | add x y hx hy =>
    obtain ⟨e, x', he⟩ := hx
    obtain ⟨f, y', hf⟩ := hy
    refine ⟨e + f, g ^ f • x' + g ^ e • y', ?_⟩
    rw [smul_add, smul_add, pow_add, mul_smul _ _ y, hf, mul_comm, mul_smul, he, smul_comm (g ^ f),
      smul_comm (g ^ e)]

end

/-- If base change takes a power of a function on the identity to zero, the classes of maps into
restrictions of scalars are torsion. -/
theorem DG.isTorsionTarget_restrictScalars
    (hτ : ∀ (n : ℤ) (y : homHomology P.toDGModule P.toDGModule n),
      g • DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) n y =
        DirectSum.of _ (d + n) (homComp rfl y τ)) (v : R ⟶ K) {n : ℕ}
    (h : totalHomBaseChange v P (g ^ n • DirectSum.of
      (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule)) = 0)
    (N : DGModule K.obj) : IsTorsionTarget τ (N.restrictScalars v.hom) := by
  have key (n : ℕ) : ∃ (l : ℤ) (s : homHomology P.toDGModule P.toDGModule l),
      g ^ n • DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
        (homId P.toDGModule) = DirectSum.of _ l s ∧ ∀ (W : DGModule R.obj) {m j : ℤ} (h : l + m = j)
          (y : homHomology P.toDGModule W m), IsTorsionClass τ (homComp h y s) →
            IsTorsionClass τ y := by
    induction n with
    | zero =>
      refine ⟨0, homId _, by rw [pow_zero, one_smul], fun W m j h y hy => ?_⟩
      obtain rfl : m = j := (zero_add m).symm.trans h
      induction y using QuotientAddGroup.induction_on with
      | H y => exact hy
    | succ n ih =>
      obtain ⟨l, s, h1, h2⟩ := ih
      refine ⟨d + l, homComp rfl s τ, by rw [pow_succ', mul_smul, h1, hτ], fun W m j h y hy =>
        h2 W rfl y (.of_comp _ ?_)⟩
      obtain rfl : d + (l + m) = j := (add_assoc d l m).symm.trans h
      rwa [homComp_assoc rfl rfl h rfl] at hy
  obtain ⟨l, s, h1, h2⟩ := key n
  rw [h1, totalHomBaseChange_of] at h
  refine fun m y => h2 _ rfl y ?_
  rw [SemifreeModule.homComp_eq_zero_of_baseChange v (DirectSum.of_injective
    (β := fun m => homHomology (P.baseChange v.hom).toDGModule (P.baseChange v.hom).toDGModule m) l
      (h.trans (map_zero _).symm))]
  exact .zero _

/-- The classes of maps into a residue field of `H₀(R)` are torsion if those into an algebra over
it with homology in degree zero alone are so. -/
theorem DGModule.isTorsionTarget_quotient_ker (hA : ∀ m < 0, R.obj.deg m = ⊥) (v : R ⟶ K)
    [Nontrivial K.zeroHomology] (hK : ∀ i ≠ 0, (DGModule.self K.obj).HomologyVanishes i)
    (h : IsTorsionTarget τ ((DGModule.self K.obj).restrictScalars v.hom)) {m : Ideal R.zeroHomology}
    [m.IsMaximal] (hm : m ≤ RingHom.ker (zeroHomologyMap v)) :
    IsTorsionTarget τ (ofZeroHomology hA (R.zeroHomology ⧸ m)) := by
  let N := (DGModule.self K.obj).restrictScalars v.hom
  obtain ⟨T, π, hπ⟩ := exists_semifree_resolution N
  have hq := hπ.quasiIsomorphisms
  have hp : IsQuasiIsoMap (homCycleOfHom π) :=
    isQuasiIsoMap_of_homology _ (fun n => (hq n).1) fun n => (hq n).2
  obtain ⟨p, hp'⟩ := SemifreeModule.exists_isQuasiIsoMap_ofZeroHomology hA (M := T) fun i hi =>
    HomologyVanishes.of_injOn (N := N) π (hq i).2 (hK i hi)
  have hL := (SemifreeModule.isTorsionTarget_iff_of_quasiIso hp').1
    ((SemifreeModule.isTorsionTarget_iff_of_quasiIso hp).2 h)
  -- the homology of the resolution is a nonzero module killed by the maximal ideal
  have hm0 (a : R.zeroHomology) (ha : a ∈ m) (x : T.toDGModule.homology 0) : a • x = 0 := by
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨w, hw, hwa⟩ := Ideal.Quotient.eq_zero_iff_mem.1 (hm ha)
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      ((hq 0).2 _ (Subtype.prop _) ?_))
    have hy := map_mem_cycles π x.2
    let y : (DGModule.self K.obj).carrier := π.toLinearMap x.1
    refine ⟨w • y, (DGModule.self K.obj).smul_mem (m := 1) (n := 0) hw hy.1, ?_⟩
    refine ((DGModule.self K.obj).d_smul y hw).trans ?_
    rw [show (DGModule.self K.obj).d y = 0 from hy.2, smul_zero, smul_zero, add_zero, hwa]
    exact (π.toLinearMap.map_smul a.1 x.1).symm
  have : Nontrivial (T.toDGModule.homology 0) := by
    by_contra hT
    rw [not_nontrivial_iff_subsingleton] at hT
    obtain ⟨x, hx, hx1⟩ := (hq 0).1 (1 : K.obj.carrier)
      ⟨SetLike.one_mem_graded K.obj.deg, (zeroCycles K).one_mem.2⟩
    have h0 := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1
      (Subsingleton.elim (QuotientAddGroup.mk ⟨x, hx⟩ : T.toDGModule.homology 0) 0))
    obtain ⟨w, hw, hw1⟩ := sub_mem (map_mem_boundaries π h0) hx1
    exact one_ne_zero (α := K.zeroHomology) (Ideal.Quotient.eq_zero_iff_mem.2
      ⟨w, hw, hw1.trans (sub_sub_cancel (show K.obj.carrier from π.toLinearMap x) 1)⟩)
  obtain ⟨i, r, hir⟩ := Ideal.exists_retraction_quotient hm0
  refine hL.of_retract (add_zero 0) (homClass (zeroHomologyCycle hA i))
    (homClass (zeroHomologyCycle hA r)) ?_
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => LinearMap.congr_fun hir x))

end

section

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (hR : IsSemifree R)
  [Algebra.FiniteType k R.zeroHomology] (hA : (differentials R).IsPerfectOfTorAmplitude 0 1)

include hR hA in
/-- The functions on the singularities are an algebra of finite type over `H₀(R)`. -/
theorem DG.finiteType_singularityRing [Fact (IsSemifree R)] : Algebra.FiniteType R.zeroHomology (SingularityRing R) := by
  classical
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨s, hs⟩ := (finite_degreeTwoClass G hA).fg_top
  exact ⟨⟨s.image _, by rw [Finset.coe_image]; exact SymmetricAlgebra.adjoin_image_eq_top hs⟩⟩

variable [Fact (IsSemifree R)] {P : SemifreeModule R.obj} (hP : P.toDGModule.IsCoherent)
  {g : SingularityRing R} {d : ℤ} {τ : homHomology P.toDGModule P.toDGModule d}
  (hτ : ∀ (W : SemifreeModule R.obj) (n : ℤ) (y : homHomology P.toDGModule W.toDGModule n),
    g • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) n y =
      DirectSum.of _ (d + n) (homComp rfl y τ))

include hA hP hτ

/-- The classes of maps into the quotient by a prime are torsion if those into the finite modules
with smaller support are so, and, for a maximal ideal, if they are so. -/
theorem DG.isTorsionTarget_quotient_of_isPrime (p : Ideal R.zeroHomology) [p.IsPrime]
    (hmax : p.IsMaximal → IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot (R.zeroHomology ⧸ p)))
    (h : ∀ (V : Type u) [AddCommGroup V] [Module R.zeroHomology V] [Module.Finite R.zeroHomology V],
      (∀ b ∈ p, ∀ v : V, b • v = 0) → ∀ a ∉ p, (∀ v : V, a • v = 0) →
        IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot V)) :
    IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot (R.zeroHomology ⧸ p)) := by
  let V := R.zeroHomology ⧸ p
  let N := ofZeroHomology hR.deg_eq_bot V
  obtain ⟨T, π, hπ⟩ := exists_semifree_resolution N
  have hq := hπ.quasiIsomorphisms
  have hp : IsQuasiIsoMap (homCycleOfHom π) :=
    isQuasiIsoMap_of_homology _ (fun n => (hq n).1) fun n => (hq n).2
  refine (SemifreeModule.isTorsionTarget_iff_of_quasiIso hp).1 fun n y =>
    (isTorsionClass_iff (hτ T) y).2 ?_
  have hN : N.IsCoherent := isCoherent_ofZeroHomology hR.deg_eq_bot
  have := finite_totalHom_of_isCoherent hR hA hP (hN.of_quasiIso π hq)
  have : IsJacobsonRing R.zeroHomology := isJacobsonRing_of_finiteType (A := k)
  have := finiteType_singularityRing hR hA
  have h0 (a : R.zeroHomology) (ha : a ∈ p) (v : V) : a • v = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact Ideal.Quotient.eq_zero_iff_mem.2 (p.mul_mem_right b ha)
  refine Module.exists_pow_smul_eq_zero_of_surjective (A := R.zeroHomology) (p := p)
    (fun a ha x => ?_) (fun hpm => (isTorsionTarget_iff (hτ T)).1
      ((SemifreeModule.isTorsionTarget_iff_of_quasiIso hp).2 (hmax hpm))) (fun a ha x => ?_) _
  · induction x using DirectSum.induction_on with
    | zero => exact smul_zero _
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | of n y =>
      have h1 : a • y = 0 := (SemifreeModule.homComp_bijective (F := P) hp n).1 (by
        rw [homComp_smul_right, map_zero, smul_eq_zeroHomologyCycle_comp,
          show (a • LinearMap.id : V →ₗ[R.zeroHomology] V) = 0 from LinearMap.ext (h0 a ha),
          show homClass (zeroHomologyCycle hR.deg_eq_bot (0 : V →ₗ[R.zeroHomology] V)) = 0 from
            congrArg homClass (Subtype.ext rfl), map_zero, AddMonoidHom.zero_apply])
      rw [algebraMap_smul_of, h1, map_zero]
  · let f : V →ₗ[R.zeroHomology] V := a • LinearMap.id
    have hq0 (b : R.zeroHomology) (hb : ∀ v : V, b • v ∈ f.range) (w : V ⧸ f.range) :
        b • w = 0 := by
      obtain ⟨v, rfl⟩ := f.range.mkQ_surjective w
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hb v)
    refine exists_pow_smul_eq_algebraMap_smul (hτ T) hR.deg_eq_bot hp
      ((injective_iff_map_eq_zero f).2 fun v hv => ?_) f.range.mkQ_surjective
      (LinearMap.exact_map_mkQ_range f) (h (V ⧸ f.range)
        (fun b hb => hq0 b fun v => (h0 b hb v).symm ▸ zero_mem _) a ha (hq0 a fun v => ⟨v, rfl⟩)) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((‹p.IsPrime›.mem_or_mem
      (Ideal.Quotient.eq_zero_iff_mem.1 hv)).resolve_left ha)

variable (hmax : ∀ m : Ideal R.zeroHomology, m.IsMaximal →
  IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot (R.zeroHomology ⧸ m)))

include hmax

/-- The classes of maps into the finite modules over `H₀(R)` are torsion if those into the residue
fields are so. -/
theorem DG.isTorsionTarget_ofZeroHomology (V : Type u) [AddCommGroup V] [Module R.zeroHomology V]
    [Module.Finite R.zeroHomology V] : IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot V) := by
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  refine IsNoetherianRing.induction_on_quotient_prime
    (P := fun V _ _ => IsTorsionTarget τ (ofZeroHomology hR.deg_eq_bot V))
    (fun V _ _ _ => .ofZeroHomology_of_subsingleton hR.deg_eq_bot)
    (fun U V W _ _ _ _ _ _ f g hf hg hfg hU hW =>
      .ofZeroHomology_of_exact hR.deg_eq_bot hf hg hfg hU hW)
    (fun p hp h => isTorsionTarget_quotient_of_isPrime hR hA hP hτ p (hmax p) h) V

/-- The classes of maps into coherent modules are torsion if those into the residue fields are
so. -/
theorem DG.isTorsionTarget_of_isCoherent {W : SemifreeModule R.obj}
    (hW : W.toDGModule.IsCoherent) : IsTorsionTarget τ W.toDGModule := by
  refine SemifreeModule.prop_of_isCoherent hR.deg_eq_bot
    (Q := fun W => IsTorsionTarget τ W.toDGModule) (fun f hf h => ?_) (fun hq hL hP => ?_)
    (fun M m hM hfin => ?_) hW
  · exact (SemifreeModule.isTorsionTarget_iff_of_quasiIso (isQuasiIsoMap_of_homology
      (homCycleOfHom f) (fun n => (hf n).1) fun n => (hf n).2)).1 h
  · exact SemifreeModule.isTorsionTarget_of_exact (f := homCycleOfHom _) (g := homCycleOfHom _)
      hq.incl_injective (fun n z hz => hq.exists_proj_eq hz)
      (fun n y hy h => hq.exists_eq_incl_apply h hy) hL hP
  · obtain ⟨i, r, hri, hir⟩ := SemifreeModule.exists_shiftCycles M (-m)
    have hri' : homComp (neg_add_cancel (-m)) (homClass r) (homClass i) = homId _ :=
      congrArg homClass (Subtype.ext (AddMonoidHom.ext hri))
    obtain ⟨p, hp⟩ := SemifreeModule.exists_isQuasiIsoMap_ofZeroHomology hR.deg_eq_bot
      (M := M.shift (-m)) fun j hj => (hM _ (by omega)).of_retract (neg_add_cancel (-m)) i r hri'
    have : Module.Finite R.zeroHomology ((M.shift (-m)).toDGModule.homology 0) :=
      (hasFiniteHomology_iff_finite 0).1 (HasFiniteHomology.of_retract (neg_add_cancel (-m)) i r
        hri' (by rwa [neg_neg, zero_add]))
    exact ((SemifreeModule.isTorsionTarget_iff_of_quasiIso hp).2
      (isTorsionTarget_ofZeroHomology hR hA hP hτ hmax _)).of_retract (add_neg_cancel (-m))
        (homClass r) (homClass i) (congrArg homClass (Subtype.ext (AddMonoidHom.ext hir)))

end

end DerivedGeometry
