/-
The planar algebra of a multiplicative invariant of networks, after V. F. R. Jones, Planar
algebras I, Proposition 1.24.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.Extension
import Canon.Lemmas.PlanarAlgebra.ThroughString
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.PlanarAlgebra.InvariantIdeal

/-!
# The planar algebra of an invariant of networks

An invariant of labelled planar networks that is multiplicative on connected components and not
zero on the two closed strings is the partition function of a planar algebra: divide the formal
combinations of tangles by those on which the invariant vanishes however they are closed up.
Conversely the partition function of a planar algebra is such an invariant.  So the conditions on
the two spaces of closed networks in the definition of a planar algebra are exactly what gives a
partition function on networks of either shading.

## Main definitions and results

* `Checks.PlanarAlgebra.IsMultiplicative`: multiplicative invariants of networks.
* `Checks.PlanarAlgebra.exists_isPlanar_of_isMultiplicative`: the planar algebra of an invariant.
* `Checks.PlanarAlgebra.isMultiplicative_partitionFunction`: conversely a partition function is
  such an invariant.
-/

open PlanarAlgebraB

namespace Checks.PlanarAlgebra

universe u w

variable {L : ℕ → Type u} {K : Type w}

/-- An invariant of labelled networks with outer region of either shading is multiplicative: the
value of a network that has a network `w` in one of its regions, shaded as the outer region of `w`,
is the value of `w` times the value of the network without it. -/
def IsMultiplicative [CommRing K] (Z : ∀ s, TangleB L s 0 0 → K) : Prop :=
  ∀ (s : Bool) (u v w : List (Slice L)) (c p : ℕ) (hu : Valid s 0 u c) (hv : Valid s c v 0)
    (hw : Valid (shade s p) 0 w 0) (h : Valid s 0 (u ++ w.map (Slice.shift p) ++ v) 0), p ≤ c →
      Z s (TangleB.ofWord (u ++ w.map (Slice.shift p) ++ v) h) =
        Z (shade s p) (TangleB.ofWord w hw) * Z s (TangleB.ofWord (u ++ v) (hu.append hv))

/-- The value of an invariant on a list of slices, for two names of the shading of the outer
region. -/
theorem ofWord_congr_shade (Z : ∀ s, TangleB L s 0 0 → K) {s s' : Bool} (e : s = s')
    {w w' : List (Slice L)} (e' : w = w') (h : Valid s 0 w 0) (h' : Valid s' 0 w' 0) :
    Z s (TangleB.ofWord w h) = Z s' (TangleB.ofWord w' h') := by
  subst e e'
  rfl

namespace IsMultiplicative

section CommRing

variable [CommRing K] {Z : ∀ s, TangleB L s 0 0 → K} (hZ : IsMultiplicative Z)

include hZ

/-- A network put into an annular tangle. -/
theorem act (A : AnnularTangle L 0 0) (N : TangleB L false 0 0) :
    Z false (A.act N) = Z false N * Z false (A.act 1) := by
  obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
  obtain ⟨w, hw, rfl⟩ := N.exists_ofWord
  obtain ⟨h, e⟩ := hA w hw
  obtain ⟨h₁, e₁⟩ := hA [] rfl
  rw [e, show (1 : TangleB L false 0 0) = TangleB.ofWord [] rfl from rfl, e₁,
    hZ false u v w c p hu hv (hs.symm ▸ hw) h hp]
  congr 1
  · exact ofWord_congr_shade Z hs rfl _ _
  · exact ofWord_congr_shade Z rfl (by simp) _ _

/-- A network with shaded outer region put on the right of the string of an annular tangle. -/
theorem act_addStrandLeft (A : AnnularTangle L 1 0) (N : TangleB L true 0 0) :
    Z false (A.act N.addStrandLeft) = Z true N * Z false (A.act 1) := by
  obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
  obtain ⟨w, hw, rfl⟩ := N.exists_ofWord
  have hw' : Valid false 1 (w.map (Slice.shift 1)) 1 := hw.shift_left 1
  have hs' : shade false (p + 1) = true := by rw [shade, hs]; rfl
  obtain ⟨h, e⟩ := hA _ hw'
  obtain ⟨h₁, e₁⟩ := hA [] rfl
  have e' : u ++ (w.map (Slice.shift 1)).map (Slice.shift p) ++ v =
      u ++ w.map (Slice.shift (p + 1)) ++ v := by rw [map_shift_map_shift]
  rw [show (TangleB.ofWord w hw).addStrandLeft = TangleB.ofWord _ hw' from rfl, e,
    show (1 : TangleB L false 1 1) = TangleB.ofWord [] rfl from rfl, e₁,
    ofWord_congr_shade Z rfl e' h (e' ▸ h),
    hZ false u v w c (p + 1) hu hv (hs'.symm ▸ hw) (e' ▸ h) hp]
  congr 1
  · exact ofWord_congr_shade Z hs' rfl _ _
  · exact ofWord_congr_shade Z rfl (by simp) _ _

end CommRing

section Field

variable [Field K] {Z : ∀ s, TangleB L s 0 0 → K} (hZ : IsMultiplicative Z)

include hZ

/-- The empty network has the value one. -/
theorem map_one {s : Bool} (h : Z s (TangleB.closeRight 1) ≠ 0) : Z s 1 = 1 := by
  have h' := hZ s [Slice.cap 0] [Slice.cup 0] [] 2 0 ⟨le_rfl, rfl⟩ ⟨le_rfl, rfl⟩ rfl
    ⟨le_rfl, le_rfl, rfl⟩ (by omega)
  exact (mul_eq_right₀ h).1 h'.symm

end Field

end IsMultiplicative

/-! ### The ideal of an invariant -/

section Ideal

variable [CommRing K] (ζ : TangleB L false 0 0 → K)

/-- Surrounding twice is surrounding once. -/
theorem mapDomain_mapDomain {G H J : Type*} (f : G → H) (g : H → J) (x : MonoidAlgebra K G) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) =
      MonoidAlgebra.mapDomain (fun X => g (f X)) x := by
  ext
  simp [← Finsupp.mapDomain_comp, Function.comp_def]

/-- The linear extension of an invariant. -/
theorem constr_of (N : TangleB L false 0 0) :
    (MonoidAlgebra.basis (TangleB L false 0 0) K).constr K ζ (MonoidAlgebra.of K _ N) = ζ N := by
  rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- The ideals of an invariant are stable under annular tangles. -/
theorem mapDomain_act_mem {j k : ℕ} (A : AnnularTangle L j k)
    {x : MonoidAlgebra K (TangleB L false j j)} (hx : x ∈ invariantIdeal K ζ j) :
    MonoidAlgebra.mapDomain A.act x ∈ invariantIdeal K ζ k := fun B => by
  obtain ⟨C, hC⟩ := AnnularTangle.exists_comp B A
  rw [mapDomain_mapDomain, ← show C.act = fun X => B.act (A.act X) from funext hC]
  exact hx C

/-- All combinations of tangles in the ideals of an invariant. -/
def idealRelations : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)) :=
  {x | x.2 ∈ invariantIdeal K ζ x.1}

/-- The quotient by these combinations is the quotient by the ideals. -/
theorem mk_idealRelations_eq_zero_iff {k : ℕ} (x : MonoidAlgebra K (TangleB L false k k)) :
    Presented.mk K (idealRelations ζ) k x = 0 ↔ x ∈ invariantIdeal K ζ k := by
  rw [Presented.mk_eq_zero_iff]
  constructor
  · intro h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨j, r, A, hr, rfl⟩
    exact mapDomain_act_mem ζ A hr
  · intro h
    obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := L) k
    refine Submodule.subset_span ⟨k, x, A, h, ?_⟩
    rw [show A.act = id from funext hA]
    ext
    simp

/-- A tangle whose closures have the values of the closures of `1` times a scalar is that scalar in
the quotient. -/
theorem mk_of_eq_algebraMap {k : ℕ} {T : TangleB L false k k} {c : K}
    (h : ∀ A : AnnularTangle L k 0, ζ (A.act T) = c * ζ (A.act 1)) :
    Presented.mk K (idealRelations ζ) k (MonoidAlgebra.of K _ T) = algebraMap K _ c := by
  rw [← (Presented.mk K (idealRelations ζ) k).commutes c, ← sub_eq_zero, ← map_sub,
    mk_idealRelations_eq_zero_iff]
  intro A
  have e : ∀ S : TangleB L false k k, MonoidAlgebra.mapDomainLinearMap K K A.act
      (MonoidAlgebra.of K _ S) = MonoidAlgebra.of K _ (A.act S) := fun S =>
    MonoidAlgebra.mapDomain_single
  refine (congrArg _ ((MonoidAlgebra.mapDomainLinearMap K K A.act).map_sub _ _)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_sub, map_smul,
    ← map_one (MonoidAlgebra.of K (TangleB L false k k)), e, e, constr_of, constr_of, h,
    smul_eq_mul, sub_self]

end Ideal

/-! ### The planar algebra of an invariant -/

section Planar

variable [Field K] {Z : ∀ s, TangleB L s 0 0 → K}

/-- A combination of tangles lies in the ideal of a multiplicative invariant as soon as it does so
with one more string. -/
theorem IsMultiplicative.mem_of_addStrand_mem (hZ : IsMultiplicative Z)
    (hloop : Z false (TangleB.closeRight 1) ≠ 0) :
    ∀ {k : ℕ} {x : MonoidAlgebra K (TangleB L false k k)},
      MonoidAlgebra.mapDomain TangleB.addStrand x ∈ invariantIdeal K (Z false) (k + 1) →
        x ∈ invariantIdeal K (Z false) k
  | k + 1, x, hx => by
    obtain ⟨A, hA⟩ := exists_ofEmpty_act_addStrand (L := L) k
    have h := mapDomain_act_mem (Z false) (ofEmpty A) hx
    rw [mapDomain_mapDomain, show (fun X : TangleB L false (k + 1) (k + 1) =>
      (ofEmpty A).act X.addStrand) = id from funext hA] at h
    rwa [show MonoidAlgebra.mapDomain id x = x by ext; simp] at h
  | 0, x, hx => fun A => by
    obtain ⟨C, hC⟩ := AnnularTangle.exists_act_eq_closeRight (L := L) 0
    obtain ⟨A', hA'⟩ := AnnularTangle.exists_comp A C
    have h := hx A'
    have key : ∀ N : TangleB L false 0 0, Z false (A'.act N.addStrand) =
        Z false (TangleB.closeRight 1) * Z false (A.act N) := by
      intro N
      have hN : Z false N.addStrand.closeRight = Z false N * Z false (TangleB.closeRight 1) := by
        obtain ⟨w, hw, rfl⟩ := N.exists_ofWord
        have hv : Valid false 0 ([Slice.cap 0] ++ w.map (Slice.shift 0) ++ [Slice.cup 0]) 0 := by
          rw [map_shift_zero]
          exact ⟨le_rfl, (hw.add_right 2).append ⟨le_rfl, rfl⟩⟩
        refine Eq.trans ?_ (hZ false [Slice.cap 0] [Slice.cup 0] w 2 0 ⟨le_rfl, rfl⟩ ⟨le_rfl, rfl⟩
          hw hv (by omega))
        exact ofWord_congr_shade Z rfl (by rw [map_shift_zero]; rfl) _ _
      rw [hA', hC, hZ.act, hZ.act A N, hN]
      ring
    have hlin : ∀ y : MonoidAlgebra K (TangleB L false 0 0),
        (MonoidAlgebra.basis (TangleB L false 0 0) K).constr K (Z false)
          (MonoidAlgebra.mapDomain A'.act (MonoidAlgebra.mapDomain TangleB.addStrand y)) =
        Z false (TangleB.closeRight 1) *
          (MonoidAlgebra.basis (TangleB L false 0 0) K).constr K (Z false)
            (MonoidAlgebra.mapDomain A.act y) := by
      intro y
      induction y using MonoidAlgebra.induction_on with
      | of N =>
        simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
        rw [← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, constr_of, constr_of, key]
      | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, map_add, ha, hb, mul_add]
      | smul r a ha =>
        simp only [MonoidAlgebra.mapDomain_smul, map_smul, ha, smul_eq_mul, mul_left_comm]
    exact (mul_eq_zero.1 ((hlin x).symm.trans h)).resolve_left hloop

/-- **Proposition 1.24.** An invariant of labelled networks that is multiplicative on connected
components and not zero on the two closed strings is the partition function of a planar algebra that
is non-degenerate: the quotient of the formal combinations of tangles by those on which the
invariant vanishes however they are closed up. -/
theorem exists_isPlanar_of_isMultiplicative (hZ : IsMultiplicative Z)
    (hloop : ∀ s, Z s (TangleB.closeRight 1) ≠ 0) :
    ∃ Φ : Presentation K L (fun k => Presented K (idealRelations (Z false)) k)
        (Presented.incl K (idealRelations (Z false))),
      Φ.IsPlanar ∧ Φ.IsNondegenerate ∧
        (∀ (s : Bool) (N : TangleB L s 0 0),
          Φ.partitionFunction s (MonoidAlgebra.of K _ N) = Z s N) ∧
        ∀ (k : ℕ) (x : MonoidAlgebra K (TangleB L false k k)),
          Φ.toFun k x = 0 ↔ x ∈ invariantIdeal K (Z false) k := by
  have h₀ : ∀ N : TangleB L false 0 0, Presented.mk K (idealRelations (Z false)) 0
      (MonoidAlgebra.of K _ N) = algebraMap K _ (Z false N) := fun N =>
    mk_of_eq_algebraMap (Z false) fun A => hZ.act A N
  have h₁ : ∀ N : TangleB L true 0 0, Presented.mk K (idealRelations (Z false)) 1
      (MonoidAlgebra.of K _ N.addStrandLeft) = algebraMap K _ (Z true N) := fun N =>
    mk_of_eq_algebraMap (Z false) fun A => hZ.act_addStrandLeft A N
  have hincl : ∀ k, Function.Injective (Presented.incl K (idealRelations (Z false)) k) := by
    intro k
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := Presented.mk_surjective K _ k y
    exact (mk_idealRelations_eq_zero_iff (Z false) x).2 (hZ.mem_of_addStrand_mem (hloop false)
      ((mk_idealRelations_eq_zero_iff (Z false)
        (MonoidAlgebra.mapDomain TangleB.addStrand x)).1 hy))
  let Φ : Presentation K L (fun k => Presented K (idealRelations (Z false)) k)
      (Presented.incl K (idealRelations (Z false))) :=
    { toFun := Presented.mk K _
      surjective := Presented.mk_surjective K _
      incl_injective := hincl
      map_addStrand := fun k T => (Presented.incl_mk_of_tangle K _ k T).symm
      annular := fun j k A x hx => (mk_idealRelations_eq_zero_iff (Z false) _).2
        (mapDomain_act_mem (Z false) A ((mk_idealRelations_eq_zero_iff (Z false) x).1 hx)) }
  obtain ⟨I, hI⟩ := AnnularTangle.exists_act_eq_self (L := L) 0
  have hid : ∀ x : MonoidAlgebra K (TangleB L false 0 0), MonoidAlgebra.mapDomain I.act x = x :=
    fun x => by rw [show I.act = id from funext hI]; ext; simp
  have hn₀ : Nontrivial (Presented K (idealRelations (Z false)) 0) := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    have h' := (mk_idealRelations_eq_zero_iff (Z false) 1).1 ((map_one (Φ.toFun 0)).trans h) I
    rw [hid, ← map_one (MonoidAlgebra.of K _), constr_of, hZ.map_one (hloop false)] at h'
    exact one_ne_zero h'
  have hn₁ : Nontrivial (Presented K (idealRelations (Z false)) 1) := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    obtain ⟨C, hC⟩ := AnnularTangle.exists_act_eq_closeRight (L := L) 0
    have h' := (mk_idealRelations_eq_zero_iff (Z false) 1).1 ((map_one (Φ.toFun 1)).trans h) C
    rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply, constr_of,
      hC] at h'
    exact hloop false h'
  refine ⟨Φ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun k x => mk_idealRelations_eq_zero_iff (Z false) x⟩
  · refine Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨x, rfl⟩ := Φ.surjective 0 y
    induction x using MonoidAlgebra.induction_on with
    | of N => exact Algebra.mem_bot.2 ⟨_, (h₀ N).symm⟩
    | add a b ha hb => exact (map_add (Φ.toFun 0) a b) ▸ add_mem (ha trivial) (hb trivial)
    | smul r a ha => exact (map_smul (Φ.toFun 0) r a) ▸ Subalgebra.smul_mem _ (ha trivial) r
  · exact Φ.finrank_straight_one_one (fun N => Algebra.mem_bot.2 ⟨_, (h₀ N).symm⟩)
      fun N => Algebra.mem_bot.2 ⟨_, (h₁ N).symm⟩
  · exact (h₀ _).trans_ne (by simpa using hloop false)
  · exact (h₁ _).trans_ne (by simpa using hloop true)
  · intro k x hx
    refine (mk_idealRelations_eq_zero_iff (Z false) x).2 fun A => ?_
    have h := (mk_idealRelations_eq_zero_iff (Z false) _).1 (hx A) I
    rwa [hid] at h
  · rintro (_ | _) N
    · exact Φ.partitionFunction_false_eq (algebraMap K _).injective _ _ (h₀ N)
    · refine Φ.partitionFunction_true_eq (algebraMap K _).injective _ _ ?_
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      exact h₁ N

/-- **Proposition 1.23.** The partition function of a planar algebra is multiplicative on connected
components, for networks with outer region of either shading, and it is not zero on the two closed
strings. -/
theorem isMultiplicative_partitionFunction {P : ℕ → Type*} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
    {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    IsMultiplicative (fun s N => Φ.partitionFunction s (MonoidAlgebra.of K (TangleB L s 0 0) N)) ∧
      ∀ s, Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closeRight 1)) ≠ 0 := by
  refine ⟨?_, hΦ.loopParameter_ne_zero⟩
  rintro (_ | _) u v w c p hu hv hw h hp
  · have e := hΦ.toFun_ofWord_network rfl hu hv hp hw h
    rw [hΦ.toFun_zero, hΦ.toFun_zero, Algebra.smul_def, ← map_mul] at e
    exact hΦ.algebraMap_injective_zero e
  · have e : (u ++ w.map (Slice.shift p) ++ v).map (Slice.shift 1) =
        u.map (Slice.shift 1) ++ w.map (Slice.shift (1 + p)) ++ v.map (Slice.shift 1) := by
      rw [List.map_append, List.map_append, map_shift_map_shift]
    have h' := hΦ.toFun_ofWord_network (k := 1) (shade_add false 1 p) (hu.shift_left 1)
      (hv.shift_left 1) (by omega) hw (e ▸ h.shift_left 1)
    have key : ∀ (n : List (Slice L)) (hn : Valid true 0 n 0), Φ.toFun 1 (MonoidAlgebra.of K _
        (TangleB.ofWord (n.map (Slice.shift 1)) (hn.shift_left 1))) =
          algebraMap K (P 1)
            (Φ.partitionFunction true (MonoidAlgebra.of K _ (TangleB.ofWord n hn))) := by
      intro n hn
      rw [← hΦ.toFun_one, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single]
      rfl
    refine hΦ.algebraMap_injective_one ?_
    rw [map_mul, ← Algebra.smul_def, ← key, ← key]
    refine Eq.trans ?_ (h'.trans ?_)
    · exact congrArg (fun T => Φ.toFun 1 (MonoidAlgebra.of K _ T)) (TangleB.ofWord_congr e _ _)
    · refine congrArg₂ _ rfl (congrArg (fun T => Φ.toFun 1 (MonoidAlgebra.of K _ T))
        (TangleB.ofWord_congr (by rw [List.map_append]) _ _))

end Planar

end Checks.PlanarAlgebra
